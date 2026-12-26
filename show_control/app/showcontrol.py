#!/usr/bin/env python3
"""
Show Control - automations and a status dashboard for an FPP light show.

Watches Falcon Player (FPP), every pixel controller, and smart-home devices
(garage door, outside lights, ...). Runs your own rules when things change,
and serves a phone-friendly dashboard plus a JSON feed for home-screen widgets.

Pure Python 3 standard library. Run:
    python3 showcontrol.py                 # uses config.json next to this file
    python3 showcontrol.py --config my.json
    python3 showcontrol.py --demo          # fake show data, to try it out
Then open http://<this-computer>:8088
"""

import argparse
import base64
import hashlib
import hmac
import copy
import datetime as dt
import json
import os
import platform
import random
import re
import subprocess
import sys
import threading
import time
import traceback
import urllib.error
import urllib.parse
import urllib.request
from collections import deque
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

HERE = os.path.dirname(os.path.abspath(__file__))
VERSION = "1.58"


# --------------------------------------------------------------------------
# Small helpers
# --------------------------------------------------------------------------

def now():
    return time.time()


def log(msg):
    stamp = dt.datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    print(f"[{stamp}] {msg}", flush=True)


# Talk to LAN devices directly, never through a system proxy.
LAN = urllib.request.build_opener(urllib.request.ProxyHandler({}))


def http_json(url, method="GET", body=None, headers=None, timeout=4):
    """GET/POST JSON. Returns parsed JSON (or raw text) or raises."""
    data = None
    hdrs = {"Accept": "application/json"}
    if headers:
        hdrs.update(headers)
    if body is not None:
        if isinstance(body, (dict, list)):
            data = json.dumps(body).encode()
            hdrs.setdefault("Content-Type", "application/json")
        else:
            data = str(body).encode()
    req = urllib.request.Request(url, data=data, method=method, headers=hdrs)
    opener = LAN if not url.startswith("https://") else urllib.request.build_opener()
    with opener.open(req, timeout=timeout) as resp:
        raw = resp.read().decode("utf-8", "replace")
    try:
        return json.loads(raw) if raw.strip() else None
    except ValueError:
        return raw


def icmp_ping(host, timeout=1):
    """True if host answers a ping."""
    if platform.system().lower().startswith("win"):
        cmd = ["ping", "-n", "1", "-w", str(int(timeout * 1000)), host]
    elif platform.system() == "Darwin":
        cmd = ["ping", "-c", "1", "-t", str(max(1, int(timeout))), host]
    else:
        cmd = ["ping", "-c", "1", "-W", str(max(1, int(timeout))), host]
    try:
        r = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                           timeout=timeout + 2)
        return r.returncode == 0
    except Exception:
        return False


def http_alive(url, timeout=2):
    try:
        req = urllib.request.Request(url, method="GET")
        with LAN.open(req, timeout=timeout):
            return True
    except urllib.error.HTTPError:
        return True  # it answered, even if with an error page
    except Exception:
        return False


def parse_hhmm(s):
    h, m = s.strip().split(":")
    return dt.time(int(h), int(m))


def dig(obj, path):
    """Read a dotted path like 'data.state' out of nested JSON."""
    for part in str(path).split("."):
        if isinstance(obj, dict):
            obj = obj.get(part)
        elif isinstance(obj, list) and part.isdigit():
            idx = int(part)
            obj = obj[idx] if idx < len(obj) else None
        else:
            return None
    return obj


def norm(s):
    return str(s).strip().lower() if s is not None else ""


# --------------------------------------------------------------------------
# State: everything we know about the show right now
# --------------------------------------------------------------------------

class ShowState:
    def __init__(self):
        self.lock = threading.RLock()
        self.fpp = {"online": False, "status": "offline", "playlist": "", "sequence": "",
                    "song": "", "time_remaining": "", "sensors": {}, "mode": "",
                    "next_playlist": "", "next_start": "", "volume": None}
        self.controllers = {}   # name -> {online, host, since, last_seen, detail}
        self.devices = {}       # name -> {state, kind, entity, since, online}
        self.sun = None         # "up" / "down" from Home Assistant's sun.sun
        self.show_hours = False  # from sunset until tonight's show has ended
        self.cameras = []       # [{entity, name, state}] from Home Assistant
        self.switches = []      # [[entity, name, state]] every Home Assistant switch, for linking by hand
        self.links = {}         # name -> entity picked by hand on the dashboard
        self.events = deque(maxlen=1500)
        self.nights = []   # saved show-night records, newest first
        self.rf_today = None   # live Remote Falcon counter for the current show day
        self.weather = None    # tonight's forecast and any weather warnings
        self.rf_ok = None      # True once the Remote Falcon plugin status has been read
        self.rf_error = ""
        self.week = None       # last-7-nights roll-up
        self.season = None     # whole-season roll-up
        self.rf_exclude = ["Christmas PSA"]
        self.rule_info = {}     # name -> {last_fired, fire_count, enabled}
        self.updated = 0

    def event(self, kind, text):
        with self.lock:
            self.events.appendleft({"t": now(), "kind": kind, "text": text})
        log(f"{kind}: {text}")

    def snapshot(self):
        with self.lock:
            return {
                "version": VERSION,
                "updated": self.updated,
                "fpp": copy.deepcopy(self.fpp),
                "controllers": copy.deepcopy(self.controllers),
                "devices": copy.deepcopy(self.devices),
                "sun": self.sun,
                "cameras": copy.deepcopy(self.cameras),
                "switches": copy.deepcopy(self.switches),
                "links": dict(self.links),
                "events": list(self.events)[:50],
                "rules": copy.deepcopy(self.rule_info),
                "nights": copy.deepcopy(self.nights[:30]),
                "rf_today": (copy.deepcopy(self.rf_today)
                             if self.rf_today and self.rf_today.get("day") == Monitor.show_day() else None),
                "rf_ok": self.rf_ok,
                "weather": copy.deepcopy(self.weather),
                "rf_error": self.rf_error,
                "week": copy.deepcopy(self.week),
                "season": copy.deepcopy(self.season),
                "rf_exclude": list(self.rf_exclude),
            }


# --------------------------------------------------------------------------
# Sources: FPP, controllers, smart-home devices
# --------------------------------------------------------------------------

class FPPSource:
    def __init__(self, cfg):
        self.host = (cfg or {}).get("host", "")
        self.base = self.host if self.host.startswith("http") else f"http://{self.host}"

    def poll(self):
        if not self.host:
            return None
        st = http_json(f"{self.base}/api/fppd/status")
        if not isinstance(st, dict):
            raise ValueError("unexpected FPP status reply")
        pl = st.get("current_playlist") or {}
        sensors, sensor_types = {}, {}
        for s in st.get("sensors") or []:
            label = str(s.get("label", "")).strip().rstrip(":").strip()
            if label:
                sensors[label] = s.get("value")
                sensor_types[label] = s.get("valueType", "")
        nxt = st.get("next_playlist") or {}
        sch = st.get("scheduler") or {}
        snp = sch.get("nextPlaylist") or {}
        scp = sch.get("currentPlaylist") or {}
        return {
            "online": True,
            "status": norm(st.get("status_name") or "unknown"),
            "playlist": pl.get("playlist", "") if isinstance(pl, dict) else "",
            "sequence": st.get("current_sequence", "") or "",
            "song": st.get("current_song", "") or "",
            "time_remaining": st.get("time_remaining", "") or "",
            "seconds_played": _num(st.get("seconds_played")),
            "seconds_remaining": _num(st.get("seconds_remaining")),
            "sensors": sensors,
            "sensor_types": sensor_types,
            "mode": st.get("mode_name", ""),
            "next_playlist": nxt.get("playlist", "") if isinstance(nxt, dict) else "",
            "next_start": nxt.get("start_time", "") if isinstance(nxt, dict) else "",
            "next_start_ts": _num(snp.get("scheduledStartTime")) or None,
            "scheduled_end_ts": _num(scp.get("scheduledEndTime")) or None,
            "scheduled_end_str": scp.get("scheduledEndTimeStr", "") or "",
            "volume": st.get("volume"),
        }

    def multisync_systems(self):
        """Controllers FPP has discovered on the network (Falcon, Kulp, ESPixelStick, other FPPs)."""
        data = http_json(f"{self.base}/api/fppd/multiSyncSystems")
        systems = data.get("systems", []) if isinstance(data, dict) else (data or [])
        return systems

    def command(self, command, args=None):
        return http_json(f"{self.base}/api/command", method="POST",
                         body={"command": command, "args": [str(a) for a in (args or [])]})


class HomeAssistant:
    def __init__(self, cfg):
        cfg = cfg or {}
        self.url = cfg.get("url", "").rstrip("/")
        self.token = cfg.get("token", "")
        sup = os.environ.get("SUPERVISOR_TOKEN")
        if sup and (not self.token or cfg.get("use_addon_access", True)):
            # Running as a Home Assistant add-on: no long-lived token needed.
            self.url, self.token = "http://supervisor/core", sup

    @property
    def enabled(self):
        return bool(self.url and self.token)

    def _h(self):
        return {"Authorization": f"Bearer {self.token}"}

    def state(self, entity):
        d = http_json(f"{self.url}/api/states/{entity}", headers=self._h())
        return d.get("state") if isinstance(d, dict) else None

    def state_full(self, entity):
        d = http_json(f"{self.url}/api/states/{entity}", headers=self._h())
        return d if isinstance(d, dict) else None

    def forecast(self, entity, kind="hourly"):
        d = http_json(f"{self.url}/api/services/weather/get_forecasts?return_response", method="POST",
                      body={"entity_id": entity, "type": kind}, headers=self._h(), timeout=10)
        resp = (d or {}).get("service_response") or {} if isinstance(d, dict) else {}
        return ((resp.get(entity) or {}).get("forecast")) or []

    def camera_image(self, entity):
        req = urllib.request.Request(f"{self.url}/api/camera_proxy/{entity}", headers=self._h())
        with LAN.open(req, timeout=10) as r:
            return r.read(), r.headers.get("Content-Type", "image/jpeg")

    def camera_stream(self, entity):
        req = urllib.request.Request(f"{self.url}/api/camera_proxy_stream/{entity}", headers=self._h())
        return LAN.open(req, timeout=15)

    def all_states(self):
        d = http_json(f"{self.url}/api/states", headers=self._h(), timeout=8)
        return d if isinstance(d, list) else []

    def set_state(self, entity, state, attributes):
        return http_json(f"{self.url}/api/states/{entity}", method="POST",
                         body={"state": state, "attributes": attributes}, headers=self._h(), timeout=6)

    def call(self, service, entity=None, data=None):
        domain, svc = service.split(".", 1)
        body = dict(data or {})
        if entity:
            body["entity_id"] = entity
        return http_json(f"{self.url}/api/services/{domain}/{svc}", method="POST",
                         body=body, headers=self._h())


# --------------------------------------------------------------------------
# Remote Falcon (viewer requests and votes)
# --------------------------------------------------------------------------

def _b64url(b):
    return base64.urlsafe_b64encode(b).rstrip(b"=").decode()


def seq_name(item):
    """Best-effort display name for a sequence entry from Remote Falcon."""
    if isinstance(item, str):
        return item
    if not isinstance(item, dict):
        return "?"
    for k in ("sequence", "sequenceName"):
        v = item.get(k)
        if isinstance(v, dict):
            return v.get("displayName") or v.get("name") or "?"
        if isinstance(v, str) and v:
            return v
    return item.get("displayName") or item.get("name") or "?"


class RemoteFalcon:
    def __init__(self, cfg):
        cfg = cfg or {}
        self.token = cfg.get("access_token", "")
        self.secret = cfg.get("secret_key", "")
        self.base = cfg.get("url", "https://remotefalcon.com/remote-falcon-external-api").rstrip("/")

    @property
    def enabled(self):
        return bool(self.token and self.secret)

    def jwt(self):
        head = _b64url(json.dumps({"alg": "HS256", "typ": "JWT"}, separators=(",", ":")).encode())
        body = _b64url(json.dumps({"accessToken": self.token}, separators=(",", ":")).encode())
        sig = hmac.new(self.secret.encode(), f"{head}.{body}".encode(), hashlib.sha256).digest()
        return f"{head}.{body}.{_b64url(sig)}"

    def show_details(self):
        return http_json(f"{self.base}/showDetails", headers={"Authorization": f"Bearer {self.jwt()}"},
                         timeout=10)


# --------------------------------------------------------------------------
# Matching controllers to the smart plugs that power them
# --------------------------------------------------------------------------

NOT_A_PLUG = {"led", "auto", "child", "lock", "update", "firmware", "notification"}


def tokens(name):
    return re.findall(r"[a-z0-9]+", str(name).lower())


def match_plug(controller, switches):
    """Find the switch whose name contains the controller's name as whole words.
    switches: list of (entity_id, friendly_name). Returns (entity_id or None, note)."""
    want = tokens(controller)
    if not want:
        return None, "no name"
    best, best_extra, tie = None, None, False
    for entity, fname in switches:
        have = tokens(fname)
        if NOT_A_PLUG & set(have):
            continue
        n = len(want)
        if any(have[i:i + n] == want for i in range(len(have) - n + 1)):
            extra = len(have) - n
        elif set(want) <= set(have):
            extra = len(have) - n + 0.5   # same words, different order: weaker match
        else:
            continue
        if best_extra is None or extra < best_extra:
            best, best_extra, tie = entity, extra, False
        elif extra == best_extra:
            tie = True
    if tie:
        return None, "more than one plug matches this name"
    return best, ("" if best else "no plug with this name")


# --------------------------------------------------------------------------
# Conditions (used by rule "when" and "only_if")
# --------------------------------------------------------------------------

def check(cond, st, ctx):
    """Evaluate a condition dict against the show state. ctx collects details for messages."""
    if cond is None:
        return True
    if isinstance(cond, list):
        return all(check(c, st, ctx) for c in cond)
    if "all" in cond:
        return all(check(c, st, ctx) for c in cond["all"])
    if "any" in cond:
        return any(check(c, st, ctx) for c in cond["any"])
    if "not" in cond:
        return not check(cond["not"], st, {})

    if "controller" in cond:
        want = norm(cond.get("is", "offline"))
        name = cond["controller"]
        names = list(st.controllers) if norm(name) in ("any", "*") else [name]
        hits = []
        for n in names:
            c = st.controllers.get(n)
            if c is None:
                continue
            is_on = c.get("online") or c.get("expected_restart")
            if (want == "online" and is_on) or (want == "offline" and not is_on):
                hits.append(n)
        if norm(name) == "all":
            ok = bool(st.controllers) and all(
                (want == "online") == bool(c.get("online")) for c in st.controllers.values())
            hits = list(st.controllers) if ok else []
        if hits:
            ctx["controller"] = ", ".join(hits)
            return True
        return False

    if "controllers_offline_at_least" in cond:
        down = [n for n, c in st.controllers.items() if not c.get("online")]
        if len(down) >= int(cond["controllers_offline_at_least"]):
            ctx["controller"] = ", ".join(down)
            ctx["count"] = len(down)
            return True
        return False

    if "fpp" in cond:
        want = norm(cond["fpp"])
        if want == "offline":
            return not st.fpp.get("online")
        if want == "online":
            return bool(st.fpp.get("online"))
        return st.fpp.get("online") and norm(st.fpp.get("status")) == want

    if "playlist" in cond:
        cur = st.fpp.get("playlist", "")
        want = cond["playlist"]
        ok = bool(cur) and (norm(want) in ("any", "*") or norm(cur) == norm(want))
        ok = ok and norm(st.fpp.get("status")) == "playing"
        if ok:
            ctx["playlist"] = cur
        return ok

    if "sequence" in cond:
        cur = st.fpp.get("sequence", "")
        ok = bool(cur) and norm(cond["sequence"]) in norm(cur)
        if ok:
            ctx["sequence"] = cur
        return ok

    if "device" in cond and norm(cond["device"]) in ("any", "*"):
        want = cond.get("is", "off")
        want = [norm(w) for w in (want if isinstance(want, list) else [want])]
        group = norm(cond.get("group", ""))
        hits = [(n, d.get("state")) for n, d in st.devices.items()
                if (not group or norm(d.get("group")) == group) and norm(d.get("state")) in want
                and not (d.get("lead_in_wait") and norm(d.get("state")) == "off")]
        if hits:
            ctx["device"] = ", ".join(n for n, _ in hits)
            ctx["state"] = ", ".join(sorted({str(v) for _, v in hits}))
            ctx["detail"] = ", ".join(f"{n} is {v}" for n, v in hits)
            return True
        return False

    if "device" in cond:
        d = st.devices.get(cond["device"])
        if not d:
            return False
        if "above" in cond or "below" in cond:
            try:
                v = float(d.get("state"))
            except (TypeError, ValueError):
                return False
            ok = ("above" not in cond or v > float(cond["above"])) and \
                 ("below" not in cond or v < float(cond["below"]))
            if ok:
                ctx["value"] = v
        else:
            want = cond.get("is", "on")
            want = want if isinstance(want, list) else [want]
            ok = norm(d.get("state")) in [norm(w) for w in want]
        if ok:
            ctx["device"] = cond["device"]
            ctx["state"] = d.get("state")
        return ok

    if "sensor" in cond:
        v = st.fpp.get("sensors", {}).get(cond["sensor"])
        try:
            v = float(v)
        except (TypeError, ValueError):
            return False
        ok = True
        if "above" in cond:
            ok = ok and v > float(cond["above"])
        if "below" in cond:
            ok = ok and v < float(cond["below"])
        if ok:
            ctx["sensor"] = cond["sensor"]
            ctx["value"] = round(v, 1)
        return ok

    if "show_hours" in cond:  # {"show_hours": true} = from sunset until tonight's show ends
        return bool(st.show_hours) == bool(cond["show_hours"])

    if "sun" in cond:  # {"sun": "down"} = after sunset, before sunrise (Home Assistant sun.sun)
        return st.sun is not None and norm(cond["sun"]) == st.sun

    if "time" in cond:  # true during that one minute
        t = parse_hhmm(cond["time"])
        n = dt.datetime.now()
        return n.hour == t.hour and n.minute == t.minute

    if "between" in cond:  # ["16:30", "23:00"], wraps past midnight
        a, b = (parse_hhmm(x) for x in cond["between"])
        t = dt.datetime.now().time()
        return (a <= t < b) if a <= b else (t >= a or t < b)

    if "weekday" in cond:  # ["fri","sat"]
        days = [norm(x)[:3] for x in cond["weekday"]]
        return dt.datetime.now().strftime("%a").lower() in days

    if "date_between" in cond:  # ["11-25", "01-06"] month-day, wraps new year
        a, b = cond["date_between"]
        today = dt.datetime.now().strftime("%m-%d")
        return (a <= today <= b) if a <= b else (today >= a or today <= b)

    raise ValueError(f"unknown condition: {cond}")


# --------------------------------------------------------------------------
# Actions
# --------------------------------------------------------------------------

class Actions:
    def __init__(self, cfg, st, fpp, ha, demo=None):
        self.cfg = cfg
        self.st = st
        self.fpp = fpp
        self.ha = ha
        self.demo = demo
        self.power_cycle_fn = lambda name, why: None
        self.hold_fn = lambda message, title, priority: False   # True = held for a combined alert
        self.entity_for = lambda dev: dev.get("entity")

    def fill(self, text, ctx):
        out = str(text)
        for k, v in ctx.items():
            out = out.replace("{" + k + "}", str(v))
        return out.replace("{time}", dt.datetime.now().strftime("%-I:%M %p")
                           if os.name != "nt" else dt.datetime.now().strftime("%I:%M %p"))

    def run(self, actions, ctx, rule_name=""):
        for a in actions or []:
            try:
                self.run_one(a, ctx, rule_name)
            except Exception as e:
                self.st.event("error", f"{rule_name}: action {a} failed: {e}")

    def run_one(self, a, ctx, rule_name):
        if "wait_seconds" in a:
            time.sleep(float(a["wait_seconds"]))
        elif "notify" in a:
            self.notify(self.fill(a["notify"], ctx), a.get("title", "Show Control"),
                        a.get("priority"))
        elif "fpp_command" in a:
            args = [self.fill(x, ctx) for x in a.get("args", [])]
            if self.demo:
                self.demo.command(a["fpp_command"], args)
            else:
                self.fpp.command(a["fpp_command"], args)
            self.st.event("action", f"{rule_name}: FPP '{a['fpp_command']}' {args or ''}".strip())
        elif "ha_service" in a:
            if self.demo:
                self.demo.ha_call(a["ha_service"], a.get("entity"))
            else:
                self.ha.call(a["ha_service"], a.get("entity"), a.get("data"))
            self.st.event("action", f"{rule_name}: {a['ha_service']} {a.get('entity', '')}")
        elif "device" in a:  # {"device": "Porch Lights", "set": "on"}
            self.set_device(a["device"], a.get("set", "on"))
            self.st.event("action", f"{rule_name}: {a['device']} -> {a.get('set', 'on')}")
        elif "webhook" in a:
            body = a.get("body") or {"rule": rule_name, **{k: str(v) for k, v in ctx.items()}}
            if isinstance(body, dict):
                body = {k: self.fill(v, ctx) if isinstance(v, str) else v for k, v in body.items()}
            http_json(a["webhook"], method=a.get("method", "POST"), body=body)
            self.st.event("action", f"{rule_name}: webhook sent")
        elif "power_cycle" in a:
            names = [n.strip() for n in self.fill(a["power_cycle"], ctx).split(",") if n.strip()]
            for n in names:
                self.power_cycle_fn(n, f"rule '{rule_name}'")
        elif "log" in a:
            self.st.event("rule", self.fill(a["log"], ctx))
        else:
            raise ValueError("unknown action")

    def set_device(self, name, value):
        dev = next((d for d in self.cfg.get("devices", []) if d["name"] == name), None)
        if not dev:
            raise ValueError(f"no device named {name}")
        value = norm(value)
        if self.demo:
            self.demo.set_device(name, value)
            return
        entity = self.entity_for(dev)
        if entity and self.ha.enabled:
            domain = entity.split(".")[0]
            if domain == "cover":
                svc = {"open": "cover.open_cover", "closed": "cover.close_cover",
                       "close": "cover.close_cover"}.get(value)
            else:
                svc = {"on": f"{domain}.turn_on", "off": f"{domain}.turn_off",
                       "toggle": f"{domain}.toggle"}.get(value)
            if not svc:
                raise ValueError(f"can't set {name} to {value}")
            self.ha.call(svc, entity)
        elif dev.get("set_url"):
            url = dev["set_url"].replace("{value}", urllib.parse.quote(value))
            http_json(url, method=dev.get("set_method", "POST"))
        else:
            raise ValueError(f"{name} has no way to be switched (needs an entity or set_url)")

    def notify(self, message, title="Show Control", priority=None, force=False):
        if not force and self.hold_fn(message, title, priority):
            self.st.event("notify", f"{title}: {message} (held for the show-start alert)")
            return
        n = self.cfg.get("notify", {})
        sent = []
        if n.get("ntfy_topic"):
            server = n.get("ntfy_server", "https://ntfy.sh").rstrip("/")
            hdrs = {"Title": title}
            if priority:
                hdrs["Priority"] = str(priority)
            req = urllib.request.Request(f"{server}/{n['ntfy_topic']}", data=message.encode(),
                                         headers=hdrs, method="POST")
            urllib.request.urlopen(req, timeout=8).read()
            sent.append("ntfy")
        if n.get("pushover_token") and n.get("pushover_user"):
            body = urllib.parse.urlencode({"token": n["pushover_token"], "user": n["pushover_user"],
                                           "title": title, "message": message}).encode()
            urllib.request.urlopen("https://api.pushover.net/1/messages.json", data=body,
                                   timeout=8).read()
            sent.append("pushover")
        if n.get("ha_notify_service") and self.ha.enabled and not self.demo:
            self.ha.call(n["ha_notify_service"], None, {"title": title, "message": message})
            sent.append("home assistant")
        if n.get("webhook"):
            http_json(n["webhook"], method="POST", body={"title": title, "message": message})
            sent.append("webhook")
        self.st.event("notify", f"{message}" + (f" (via {', '.join(sent)})" if sent else
                                                " (no notifier set up, logged only)"))


# --------------------------------------------------------------------------
# Rules engine
# --------------------------------------------------------------------------

class Rule:
    def __init__(self, d):
        self.d = d
        self.name = d.get("name") or json.dumps(d.get("when"))
        self.enabled = d.get("enabled", True)
        self.when = d["when"]
        self.only_if = d.get("only_if")
        self.for_seconds = float(d.get("for_seconds", 0))
        self.cooldown = float(d.get("cooldown_minutes", 0)) * 60
        self.repeat = float(d.get("repeat_minutes", 0)) * 60  # re-fire while still true
        self.do = d.get("do", [])
        self.do_after = d.get("when_cleared", [])  # actions when the condition goes away
        self.true_since = None
        self.fired = False
        self.last_fired = 0
        self.fire_count = 0


class RuleEngine:
    def __init__(self, rules_cfg, st, actions):
        self.rules = [Rule(r) for r in rules_cfg]
        self.st = st
        self.actions = actions
        self.started = now()
        for r in self.rules:
            st.rule_info[r.name] = {"enabled": r.enabled, "last_fired": 0, "fire_count": 0,
                                    "description": r.d.get("description", "")}

    def set_enabled(self, name, enabled):
        for r in self.rules:
            if r.name == name:
                r.enabled = enabled
                with self.st.lock:
                    self.st.rule_info[name]["enabled"] = enabled
                return True
        return False

    def evaluate(self):
        t = now()
        for r in self.rules:
            if not r.enabled:
                continue
            ctx = {"rule": r.name}
            try:
                active = check(r.when, self.st, ctx)
            except Exception as e:
                self.st.event("error", f"rule '{r.name}': {e}")
                continue
            if not active:
                if r.fired and r.do_after:
                    self._fire(r, r.do_after, {"rule": r.name}, cleared=True)
                r.true_since = None
                r.fired = False
                continue
            if r.true_since is None:
                r.true_since = t
            held = t - r.true_since
            if held < r.for_seconds:
                continue
            due = (not r.fired) or (r.repeat and t - r.last_fired >= r.repeat)
            if not due:
                continue
            if r.cooldown and t - r.last_fired < r.cooldown and not r.fired:
                r.fired = True  # skip this episode
                continue
            try:
                if not check(r.only_if, self.st, ctx):
                    continue
            except Exception as e:
                self.st.event("error", f"rule '{r.name}' only_if: {e}")
                continue
            r.fired = True
            r.last_fired = t
            r.fire_count += 1
            with self.st.lock:
                self.st.rule_info[r.name].update(last_fired=t, fire_count=r.fire_count)
            self._fire(r, r.do, ctx)

    def _fire(self, r, actions, ctx, cleared=False):
        self.st.event("rule", f"'{r.name}' {'cleared' if cleared else 'triggered'}")
        threading.Thread(target=self.actions.run, args=(actions, ctx, r.name), daemon=True).start()


# --------------------------------------------------------------------------
# Monitor: polls everything on a loop
# --------------------------------------------------------------------------

class Monitor:
    def __init__(self, cfg, st, demo=None):
        self.cfg = cfg
        self.st = st
        self.demo = demo
        self.fpp = FPPSource(cfg.get("fpp"))
        self.ha = HomeAssistant(cfg.get("home_assistant"))
        self.actions = Actions(cfg, st, self.fpp, self.ha, demo)
        self.actions.hold_fn = self.hold_for_digest
        self.actions.power_cycle_fn = self.recover
        self.dev_entity = {}       # device name -> entity found by name
        self.actions.entity_for = lambda dev: dev.get("entity") or self.dev_entity.get(dev["name"])
        self.pc = cfg.get("power_cycle", {})
        self.plugs = {}            # controller name -> switch entity
        self.plug_notes = {}
        self.last_plug_match = 0
        self.cycling = set()
        self.cfg = cfg
        self.migrate_rules()
        rules = list(cfg.get("rules", [])) + self.auto_power_cycle_rules()
        self.engine = RuleEngine(rules, st, self.actions)
        self.interval = float(cfg.get("poll_seconds", 10))
        self.miss_limit = int(cfg.get("offline_after_misses", 2))
        self.misses = {}
        self.discovered = []
        self.last_discover = 0
        self.wake = threading.Event()
        self.night_cfg = cfg.get("show_night", {})
        self.night = None   # tracks one night's show: start, first sequence, checks
        self.state_path = cfg.get("_state_path")
        self.done = self.load_done()   # checks already run per show day, plus the Remote Falcon counter
        rt = self.done.get("rf_today")
        self.st.rf_today = rt if isinstance(rt, dict) and rt.get("day") == self.show_day() else None
        if self.st.rf_today:   # drop anything that's now excluded (e.g. the PSA), recount
            rt = self.st.rf_today
            rt["songs"] = {k: v for k, v in (rt.get("songs") or {}).items() if not self.rf_excluded(k)}
            rt["recent"] = [r for r in rt.get("recent") or [] if not self.rf_excluded(r.get("song"))]
            rt["picks"] = sum(rt["songs"].values())
            top = max(rt["songs"].items(), key=lambda kv: kv[1]) if rt["songs"] else (None, 0)
            rt["top"], rt["top_count"] = top
        self.post_due = None
        self.ignored_play = None
        self.serial = {}    # per serial check: online_since, last_check, problem
        self.last_publish = 0
        self.weather_last = 0
        self.weather_entity = None
        self.weather_ok = None
        self.last_relay = 0
        self.relay_sig = None
        self.relay_ok = None
        self.published_ok = None
        self.history_path = os.path.join(os.path.dirname(self.state_path), "show-nights.json") if self.state_path else None
        self.st.nights = self.load_nights()
        self.st.week = self.compute_week()
        self.st.season = self.compute_season()
        self.st.rf_exclude = (self.cfg.get("remote_falcon") or {}).get("exclude", ["Christmas PSA"])
        try:
            self.recover_requests()
        except Exception as e:
            self.st.event("error", f"Couldn't recover older request counts: {e}")
        self.late_night = None
        saved = self.done.get("night")
        if isinstance(saved, dict) and saved.get("start") and not self.demo:
            if self.show_day(saved["start"]) == self.show_day():
                saved["idle_since"] = None
                saved["restored"] = True
                self.night = saved            # Show Control restarted mid-show: pick the night back up
            else:
                self.late_night = saved       # a show ended while Show Control was down: summarize it now
        self.rf = RemoteFalcon(cfg.get("remote_falcon"))
        self.rf_last = 0
        self.rf_log_ok = None
        self.rf_log_last = 0
        self.rf_ok = None

    # ---- power cycling ----
    def auto_power_cycle_rules(self):
        pc = self.pc
        if not pc.get("enabled"):
            return []
        skip = {norm(x) for x in pc.get("skip", [])}
        only = {"playlist": "any"} if pc.get("only_while_playing", True) else None
        rules = []
        for c in self.cfg.get("controllers", []):
            name = c["name"]
            if norm(name) in skip or c.get("power_cycle") is False:
                continue
            rules.append({
                "name": f"Power-cycle {name}",
                "description": (f"If {name} is down {int(pc.get('after_seconds', 120))}s "
                                f"{'once the show is playing' if only else ''}, "
                                f"reboot it, then cycle its plug if needed").replace("  ", " "),
                "when": {"controller": name, "is": "offline"},
                "for_seconds": pc.get("after_seconds", 120),
                "only_if": only,
                "cooldown_minutes": pc.get("cooldown_minutes", 30),
                "do": [{"power_cycle": name}],   # soft reboot first, then plug
                "when_cleared": [{"notify": f"{name} is back online"}],
            })
        return rules

    def match_plugs(self, force=False):
        if not (self.demo or self.ha.enabled):
            return
        if not force and now() - self.last_plug_match < 300:
            return
        self.last_plug_match = now()
        try:
            if self.demo:
                states = self.demo.all_states()
            else:
                states = self.ha.all_states()
        except Exception as e:
            self.st.event("error", f"Couldn't list Home Assistant plugs: {e}")
            return
        switches = [(s["entity_id"], (s.get("attributes") or {}).get("friendly_name", s["entity_id"]))
                    for s in states if str(s.get("entity_id", "")).startswith("switch.")]
        sensors_all = [(s["entity_id"], (s.get("attributes") or {}).get("friendly_name", s["entity_id"]),
                        (s.get("attributes") or {}).get("device_class"))
                       for s in states if str(s.get("entity_id", "")).startswith("binary_sensor.")]
        doorish = [(e, n) for e, n, dc in sensors_all if dc in ("door", "opening", "garage_door")]
        binaries = doorish or [(e, n) for e, n, dc in sensors_all]
        plug_state = {s["entity_id"]: s.get("state") for s in states}
        links = self.done.get("links") or {}
        self.st.links = dict(links)
        self.st.switches = sorted([[e, n, plug_state.get(e)] for e, n in switches], key=lambda x: str(x[1]).lower())
        cam_cfg = self.cfg.get("cameras", "all")
        if cam_cfg:
            cams = [{"entity": s["entity_id"],
                     "name": (s.get("attributes") or {}).get("friendly_name", s["entity_id"]),
                     "state": s.get("state"),
                     "live_only": str((s.get("attributes") or {}).get("frontend_stream_type", "")).lower() == "web_rtc"}
                    for s in states if str(s.get("entity_id", "")).startswith("camera.")]
            if isinstance(cam_cfg, list):   # only the listed ones, in that order
                pick = []
                for want in cam_cfg:
                    for c in cams:
                        if norm(want) in (norm(c["entity"]), norm(c["name"])) and c not in pick:
                            pick.append(c)
                cams = pick
            hide = {norm(x) for x in self.cfg.get("hide_cameras", [])}
            cams = [c for c in cams if not any(h and (h in norm(c["entity"]) or h in norm(c["name"])) for h in hide)]
            live_names = [norm(x) for x in self.cfg.get("live_only_cameras", [])]
            for c in cams:
                if any(h and (h in norm(c["entity"]) or h in norm(c["name"])) for h in live_names):
                    c["live_only"] = True
            ha_url = str((self.cfg.get("home_assistant") or {}).get("url", "")).rstrip("/")
            for c in cams:
                c["ha_link"] = ha_url if ha_url.startswith("http") and "supervisor" not in ha_url else ""
            if [c["entity"] for c in cams] != [c["entity"] for c in self.st.cameras]:
                self.st.event("camera", f"Found {len(cams)} camera{'s' if len(cams) != 1 else ''}"
                              + (": " + ", ".join(c["name"] for c in cams) if cams else ""))
            self.st.cameras = cams
        for d in self.cfg.get("devices", []):
            if d.get("entity") or not d.get("match"):
                continue
            label = d["match"] if isinstance(d["match"], str) else d["name"]
            if links.get(d["name"]):
                ent, note = links[d["name"]], ""
            else:
                if d.get("domain") == "binary_sensor":
                    want_dc = d.get("device_class")
                    want_dc = [want_dc] if isinstance(want_dc, str) else want_dc
                    cands = [(e, n) for e, n, dc in sensors_all if dc in want_dc] if want_dc else binaries
                    ent, note = match_plug(label, cands or [(e, n) for e, n, dc in sensors_all])
                else:
                    ent, note = match_plug(label, switches)
            if ent != self.dev_entity.get(d["name"]):
                self.st.event("plug", f"{d['name']} is {ent}" if ent else
                              f"No Home Assistant switch found for {d['name']} ({note})")
            if ent:
                self.dev_entity[d["name"]] = ent
        for c in self.controller_list():
            name = c["name"]
            if links.get(name):
                ent, note = links[name], ""
            elif c.get("plug"):
                ent, note = c["plug"], ""
            elif self.pc.get("auto_match_plugs", True):
                ent, note = match_plug(name, switches)
            else:
                ent, note = None, "no plug set"
            if ent != self.plugs.get(name) or note != self.plug_notes.get(name):
                if ent:
                    self.st.event("plug", f"{name} is powered by {ent}")
                else:
                    self.st.event("plug", f"No plug found for {name} ({note})")
            self.plugs[name] = ent
            self.plug_notes[name] = note
            with self.st.lock:
                cur = self.st.controllers.get(name)
                if cur is not None:
                    cur["plug"] = ent
                    cur["plug_state"] = plug_state.get(ent) if ent else None

    def soft_reboot(self, name):
        """Ask FPP on the controller to reboot itself. True if the request was accepted."""
        c = next((x for x in self.controller_list() if x["name"] == name), None)
        if not c or not c.get("fpp"):
            return False
        if self.demo:
            return self.demo.soft_reboot(name)
        try:
            http_json(f"http://{c['host']}/api/system/reboot", timeout=5)
            return True
        except urllib.error.HTTPError:
            return True   # it answered; FPP often drops the connection as it goes down
        except Exception:
            return False

    def show_running(self):
        f = self.st.fpp
        return bool(f.get("online")) and norm(f.get("status")) == "playing"

    def recover(self, name, why="rule"):
        """Soft reboot through FPP first; cut power at the plug only if that fails.
        Automatic recovery only ever happens while the show is playing."""
        if name in self.cycling:
            return False
        if why != "dashboard" and not self.show_running():
            self.st.event("power", f"Not rebooting {name}: the show isn't playing")
            return False
        if self.pc.get("soft_reboot_first", True) and self.soft_reboot(name):
            wait = float(self.pc.get("soft_reboot_wait_seconds", 120))
            self.st.event("power", f"Asked {name} to reboot itself (from {why}); "
                                   f"waiting up to {int(wait)}s before cutting power")
            end = now() + wait
            time.sleep(min(20, wait))
            while True:
                if (self.st.controllers.get(name) or {}).get("online"):
                    self.actions.notify(f"{name} wasn't responding, so I rebooted it. It's back online.",
                                        "Controller rebooted")
                    return True
                if now() >= end:
                    break
                time.sleep(min(5, max(0.5, end - now())))
            if why != "dashboard" and not self.show_running():
                self.st.event("power", f"{name} still down, but the show has ended, so leaving its power alone")
                return False
            self.st.event("power", f"{name} didn't come back after a reboot, so cutting power next")
        else:
            self.st.event("power", f"{name} can't be reached for a soft reboot, so cutting power")
        return self.power_cycle(name, why)

    def power_cycle(self, name, why="dashboard"):
        if why != "dashboard" and not self.show_running():
            self.st.event("power", f"Not power-cycling {name}: the show isn't playing")
            return False
        ent = self.plugs.get(name)
        if not ent:
            why_not = self.plug_notes.get(name) or "no plug known"
            self.st.event("error", f"Can't power-cycle {name}: {why_not}")
            if why != "dashboard":
                self.actions.notify(f"{name} is down and I couldn't power-cycle it ({why_not}).",
                                    "Power cycle failed")
            return False
        if name in self.cycling:
            return False
        pstate = (self.st.controllers.get(name) or {}).get("plug_state")
        if norm(pstate) in ("unavailable", "unknown"):
            self.st.event("error", f"Can't power-cycle {name}: its plug {ent} is {pstate}")
            self.actions.notify(f"{name} is offline, but its plug is {pstate} in Home Assistant, "
                                f"so I couldn't power-cycle it.", "Power cycle failed")
            return False
        self.cycling.add(name)
        try:
            off = float(self.pc.get("off_seconds", 15))
            self.st.event("power", f"Power-cycling {name} ({ent}), from {why}")
            if self.demo:
                self.demo.ha_call("switch.turn_off", ent)
            else:
                self.ha.call("switch.turn_off", ent)
            time.sleep(off)
            if self.demo:
                self.demo.ha_call("switch.turn_on", ent)
            else:
                self.ha.call("switch.turn_on", ent)
            self.actions.notify(f"{name} was offline, so I power-cycled it. Give it a minute to boot.",
                                "Power cycle")
            return True
        except Exception as e:
            self.st.event("error", f"Power-cycling {name} failed: {e}")
            try:
                self.actions.notify(f"Tried to power-cycle {name} but it failed: {e}", "Power cycle failed")
            except Exception:
                pass
            return False
        finally:
            self.cycling.discard(name)

    # ---- polling ----
    def poll_fpp(self):
        if self.demo:
            info = self.demo.fpp()
        else:
            try:
                info = self.fpp.poll()
            except Exception:
                info = {"online": False, "status": "offline"}
        if info is None:
            return
        prev = self.st.fpp
        with self.st.lock:
            merged = dict(prev)
            merged.update(info)
            if not info.get("online"):
                merged.update(status="offline", playlist="", sequence="", time_remaining="")
            self.st.fpp = merged
        # Remember the next scheduled show, so the countdown survives restarts while FPP is off
        if merged.get("online") and merged.get("next_start_ts"):
            ns = {"ts": merged["next_start_ts"], "playlist": merged.get("next_playlist", ""),
                  "start": merged.get("next_start", "")}
            if self.done.get("next_show") != ns:
                self.mark_done("next_show", ns)
        elif not merged.get("online") and not merged.get("next_start_ts"):
            ns = self.done.get("next_show")
            if not (isinstance(ns, dict) and (ns.get("ts") or 0) > now()):
                ns = self.fallback_next_show()
            if isinstance(ns, dict) and (ns.get("ts") or 0) > now():
                with self.st.lock:
                    self.st.fpp.update(next_start_ts=ns["ts"], next_playlist=ns.get("playlist", ""),
                                       next_start=ns.get("start", ""))
        if prev.get("online") != merged.get("online") and self.st.updated:
            self.st.event("fpp", "FPP is " + ("back online" if merged["online"] else "OFFLINE"))
        elif prev.get("status") != merged.get("status") and self.st.updated:
            self.st.event("fpp", f"FPP {merged['status']}" +
                          (f": {merged['playlist']}" if merged.get("playlist") else ""))

    def controller_list(self):
        items = list(self.cfg.get("controllers", []))
        if self.cfg.get("discover_from_fpp") and not self.demo:
            if now() - self.last_discover > 300:
                try:
                    self.discovered = self.fpp.multisync_systems()
                except Exception:
                    pass
                self.last_discover = now()
            known = {c.get("host") for c in items}
            for s in self.discovered:
                addr = s.get("address") or s.get("IP")
                if addr and addr not in known and not addr.startswith("127."):
                    items.append({"name": s.get("hostname") or addr, "host": addr,
                                  "check": "ping", "discovered": True,
                                  "model": s.get("type") or s.get("typeName", "")})
                    known.add(addr)
        return items

    def check_controller(self, c):
        """Returns (healthy, health) where health is ok / unresponsive / offline."""
        if self.demo:
            return self.demo.controller(c["name"])
        method = c.get("check", "ping")
        host = c["host"]
        if method == "http":
            url = host if host.startswith("http") else f"http://{host}/"
            reach = http_alive(url)
        elif method == "both":
            reach = icmp_ping(host) or http_alive(f"http://{host}/")
        else:
            reach = icmp_ping(host) or (c.get("http_fallback", True) and http_alive(f"http://{host}/"))
        if not reach:
            return False, "offline"
        if c.get("fpp"):
            # On the network, but is FPP itself answering?
            try:
                st = http_json(f"http://{host}/api/fppd/status", timeout=4)
                if not isinstance(st, dict):
                    return False, "unresponsive"
            except Exception:
                return False, "unresponsive"
        return True, "ok"

    def poll_controllers(self):
        items = self.controller_list()
        results = {}

        def worker(c):
            try:
                r = self.check_controller(c)
                results[c["name"]] = r if isinstance(r, tuple) else (bool(r), "ok" if r else "offline")
            except Exception:
                results[c["name"]] = (False, "offline")

        threads = [threading.Thread(target=worker, args=(c,), daemon=True) for c in items]
        for t in threads:
            t.start()
        for t in threads:
            t.join(8)

        t = now()
        with self.st.lock:
            for c in items:
                name = c["name"]
                alive, health = results.get(name, (False, "offline"))
                # require N misses in a row before calling it offline (avoids flapping)
                self.misses[name] = 0 if alive else self.misses.get(name, 0) + 1
                cur = self.st.controllers.get(name)
                if cur is None:
                    online = alive or self.misses[name] < self.miss_limit
                    self.st.controllers[name] = {"online": online, "host": c.get("host"),
                                                 "since": t, "last_seen": t if alive else 0,
                                                 "model": c.get("model", ""),
                                                 "group": c.get("group", ""),
                                                 "discovered": c.get("discovered", False),
                                                 "plug": self.plugs.get(name),
                                                 "fpp": bool(c.get("fpp")),
                                                 "health": health if online else "offline"}
                    continue
                if alive:
                    cur["last_seen"] = t
                online = cur["online"]
                if alive and not online:
                    cur.update(online=True, since=t, health="ok")
                    self.st.event("controller", f"{name} is back online")
                elif not alive and online and self.misses[name] >= self.miss_limit:
                    cur.update(online=False, since=t, health=health)
                    if health == "unresponsive":
                        self.st.event("controller", f"{name} is on the network but FPP stopped responding")
                elif not alive and not online:
                    cur["health"] = health
                    self.st.event("controller", f"{name} went OFFLINE")

    def poll_sun(self):
        prev = self.st.sun
        try:
            if self.demo:
                sun = "down" if not (7 <= dt.datetime.now().hour < 17) else "up"
            elif self.ha.enabled:
                raw = self.ha.state("sun.sun")
                sun = {"above_horizon": "up", "below_horizon": "down"}.get(raw)
            else:
                return
        except Exception:
            return
        self.st.sun = sun
        if prev and sun and prev != sun:
            self.st.event("sun", "Sunset" if sun == "down" else "Sunrise")

    # ---- weather guard ----
    RAINY = {"rainy", "pouring", "lightning", "lightning-rainy", "hail", "snowy", "snowy-rainy"}

    def poll_weather(self):
        """Check tonight's hourly forecast for the show window: rain, wind, freezing temps."""
        wc = self.cfg.get("weather", {})
        if wc.get("enabled", True) is False:
            return
        t = now()
        if t - self.weather_last < float(wc.get("check_minutes", 15)) * 60:
            return
        self.weather_last = t
        try:
            if self.demo:
                sunset = t + 3600
                unit, wunit = "°F", "mph"
                fc = [{"datetime": dt.datetime.fromtimestamp(sunset + h * 3600).isoformat(), "temperature": 34 - h,
                       "precipitation_probability": [10, 20, 60, 70, 30, 10][h], "condition": "rainy" if h in (2, 3) else "cloudy",
                       "wind_speed": 8 + h * 3, "wind_gust_speed": 14 + h * 5} for h in range(6)]
                entity = "weather.demo"
                cur = {"cond": "cloudy", "temp": 36, "humidity": 82, "wind": 7}
            elif self.ha.enabled:
                entity = wc.get("entity") or self.weather_entity
                if not entity:
                    entity = next((s["entity_id"] for s in self.ha.all_states()
                                   if str(s.get("entity_id", "")).startswith("weather.")), None)
                    self.weather_entity = entity
                if not entity:
                    return
                w = self.ha.state_full(entity) or {}
                attrs = w.get("attributes") or {}
                unit = attrs.get("temperature_unit", "°F")
                wunit = attrs.get("wind_speed_unit", "mph")
                sun = self.ha.state_full("sun.sun") or {}
                ns = (sun.get("attributes") or {}).get("next_setting")
                sunset = dt.datetime.fromisoformat(ns.replace("Z", "+00:00")).timestamp() if ns else t
                if sun.get("state") == "below_horizon":
                    sunset = min(sunset, t)   # the show may already be on
                fc = self.ha.forecast(entity, "hourly")
                cur = {"cond": w.get("state"), "temp": attrs.get("temperature"), "humidity": attrs.get("humidity"),
                       "wind": attrs.get("wind_speed"), "feels": attrs.get("apparent_temperature")}
            else:
                return
        except Exception as e:
            if self.weather_ok is not False:
                self.st.event("system", f"Couldn't read the weather forecast: {e}")
            self.weather_ok = False
            return
        self.weather_ok = True
        hours = float(wc.get("show_hours", 5))
        rain_pct = float(wc.get("rain_chance", 50))
        cold = float(wc.get("freeze_below", 32 if "F" in unit else 0))
        windy = float(wc.get("wind_above", 25 if "mph" in wunit else 40))

        def ts(f):
            try:
                return dt.datetime.fromisoformat(str(f.get("datetime")).replace("Z", "+00:00")).timestamp()
            except ValueError:
                return 0
        window = [f for f in fc if sunset - 1800 <= ts(f) <= sunset + hours * 3600]
        issues = []
        def span(fs):
            a = dt.datetime.fromtimestamp(ts(fs[0])).strftime("%-I %p")
            b = dt.datetime.fromtimestamp(ts(fs[-1]) + 3600).strftime("%-I %p")
            return f"{a}–{b}"
        wet = [f for f in window if (f.get("precipitation_probability") or 0) >= rain_pct or norm(f.get("condition")) in self.RAINY]
        if wet:
            pk = max((f.get("precipitation_probability") or 0) for f in wet)
            kind = "snow" if any("snow" in norm(f.get("condition")) for f in wet) else "rain"
            issues.append(f"{kind} likely {span(wet)}" + (f" ({int(pk)}%)" if pk else ""))
        gust = [f for f in window if max(f.get("wind_gust_speed") or 0, f.get("wind_speed") or 0) >= windy]
        if gust:
            g = max(max(f.get("wind_gust_speed") or 0, f.get("wind_speed") or 0) for f in gust)
            issues.append(f"wind up to {int(g)} {wunit} {span(gust)}")
        freeze = [f for f in window if f.get("temperature") is not None and f["temperature"] <= cold]
        if freeze:
            lo = min(f["temperature"] for f in freeze)
            issues.append(f"down to {lo:g}{unit}")
        first = window[0] if window else (fc[0] if fc else {})
        summary = ""
        if first:
            summary = (f"{first.get('temperature', '?')}{unit}, {str(first.get('condition', '')).replace('-', ' ')}"
                       + (f", wind {int(first.get('wind_speed') or 0)} {wunit}" if first.get("wind_speed") is not None else ""))
        self.st.weather = {"entity": entity, "summary": summary, "issues": issues, "sunset": sunset,
                           "hours": [{"t": ts(f), "temp": f.get("temperature"), "rain": f.get("precipitation_probability"),
                                      "wind": f.get("wind_speed"), "cond": f.get("condition")} for f in window],
                           "unit": unit, "wind_unit": wunit, "updated": t, "now": cur,
                           "later": [{"t": ts(f), "temp": f.get("temperature"), "rain": f.get("precipitation_probability"),
                                      "cond": f.get("condition")} for f in fc[:8]]}
        # one heads-up per show day, a while before sunset
        warn_at = sunset - float(wc.get("warn_minutes_before_sunset", 90)) * 60
        if issues and t >= warn_at and t <= sunset + hours * 3600 and self.done.get("weather") != self.show_day():
            self.mark_done("weather")
            msg = "Weather tonight: " + "; ".join(issues) + "."
            self.st.event("weather", msg)
            self.actions.notify(msg, "Weather alert", "high")

    def poll_devices(self):
        self.poll_sun()
        for d in self.cfg.get("devices", []):
            name = d["name"]
            state, ok = None, True
            try:
                entity = d.get("entity") or self.dev_entity.get(name)
                if self.demo:
                    state = self.demo.device(name)
                elif d.get("match") and not entity:
                    state, ok = "not found", False
                elif entity and self.ha.enabled:
                    state = self.ha.state(entity)
                elif d.get("url"):
                    res = http_json(d["url"], headers=d.get("headers"))
                    state = dig(res, d["json_path"]) if d.get("json_path") else res
                elif d.get("ping"):
                    state = "online" if icmp_ping(d["ping"]) else "offline"
                if isinstance(state, bool):
                    state = "on" if state else "off"
                if d.get("map") and state is not None:
                    state = d["map"].get(str(state), state)
                if norm(state) in ("unavailable", "unknown"):
                    ok = False
            except Exception:
                ok, state = False, "unavailable"
            with self.st.lock:
                cur = self.st.devices.get(name)
                if cur is None:
                    self.st.devices[name] = {"state": state, "kind": d.get("kind", "other"),
                                             "since": now(), "online": ok,
                                             "group": d.get("group", "Around the house"),
                                             "note": d.get("note", ""),
                                             "switchable": bool(entity or d.get("set_url")) and d.get("domain", "switch") == "switch",
                                             "matchable": bool(d.get("match")) and not d.get("entity") and d.get("domain", "switch") == "switch",
                                             "entity": entity}
                    continue
                cur["switchable"] = bool(entity or d.get("set_url")) and d.get("domain", "switch") == "switch"
                cur["matchable"] = bool(d.get("match")) and not d.get("entity") and d.get("domain", "switch") == "switch"
                cur["entity"] = entity
                if norm(cur["state"]) != norm(state):
                    self.st.event("device", f"{name}: {cur['state']} -> {state}")
                    cur.update(state=state, since=now())
                cur["online"] = ok

    # ---- one night's show: pre-show check + summary ----
    @staticmethod
    def show_day(t=None):
        # A "show day" runs noon to noon, so a show that runs past midnight counts as one night
        return (dt.datetime.fromtimestamp(t or now()) - dt.timedelta(hours=12)).date().isoformat()

    def load_nights(self):
        try:
            with open(self.history_path, encoding="utf-8") as fh:
                d = json.load(fh)
            return d if isinstance(d, list) else []
        except Exception:
            return []

    def record_night(self, day=None, **fields):
        """Add to tonight's saved record (one per show day), keeping the last 60 nights."""
        day = day or self.show_day()
        with self.st.lock:
            rec = next((r for r in self.st.nights if r.get("day") == day), None)
            if rec is None:
                rec = {"day": day}
                self.st.nights.insert(0, rec)
            rec.update(fields)
            self.st.nights.sort(key=lambda r: r.get("day", ""), reverse=True)
            del self.st.nights[int(self.night_cfg.get("keep_nights", 400)):]
            data = copy.deepcopy(self.st.nights)
        self.st.week = self.compute_week()
        self.st.season = self.compute_season()
        if self.history_path and not self.demo:
            try:
                tmp = self.history_path + ".tmp"
                with open(tmp, "w", encoding="utf-8") as fh:
                    json.dump(data, fh, indent=1)
                os.replace(tmp, self.history_path)
            except Exception as e:
                self.st.event("system", f"Couldn't save show history: {e}")

    def compute_week(self, end_day=None):
        """Roll up the last 7 show days (ending today, or end_day) from the saved night records."""
        end = dt.date.fromisoformat(end_day or self.show_day())
        start = end - dt.timedelta(days=6)
        with self.st.lock:
            ns = [n for n in self.st.nights if n.get("lines") and start.isoformat() <= n.get("day", "") <= end.isoformat()]
        def tally(key):
            out = {}
            for n in ns:
                for x in n.get(key) or []:
                    out[x] = out.get(x, 0) + 1
            return dict(sorted(out.items(), key=lambda kv: -kv[1]))
        songs = {}
        for n in ns:
            for k, v in ((n.get("rf") or {}).get("songs") or {}).items():
                if not self.rf_excluded(k):
                    songs[k] = songs.get(k, 0) + v
        mins = sum(int((n.get("end", 0) - n.get("start", 0)) / 60) for n in ns if n.get("start"))
        week = {
            "from": start.isoformat(), "to": end.isoformat(), "shows": len(ns),
            "clean": sum(1 for n in ns if n.get("clean")),
            "songs": sum(n.get("songs") or 0 for n in ns),
            "hours": round(mins / 60, 1),
            "picks": sum(songs.values()),
            "top_requests": [[k, v] for k, v in sorted(songs.items(), key=lambda kv: -kv[1])[:15]],
            "drops": tally("drops"), "reboots": tally("reboots"), "cycles": tally("cycles"),
            "nights": [{"day": n["day"], "songs": n.get("songs") or 0,
                        "picks": sum(v for k, v in ((n.get("rf") or {}).get("songs") or {}).items() if not self.rf_excluded(k)),
                        "clean": n.get("clean")} for n in sorted(ns, key=lambda n: n["day"])],
        }
        return week

    def requests_between(self, start, end):
        """Remote Falcon picks between two show days (inclusive), from saved nights plus tonight's live count."""
        today = self.show_day()
        with self.st.lock:
            ns = [n for n in self.st.nights if start <= n.get("day", "") <= end and n.get("day") != today]
            rt = copy.deepcopy(self.st.rf_today) if self.st.rf_today and self.st.rf_today.get("day") == today else None
        songs, per_night, mode, hours = {}, [], None, {}
        for n in sorted(ns, key=lambda n: n["day"]):
            rf = n.get("rf") or {}
            kept = {k: v for k, v in (rf.get("songs") or {}).items() if not self.rf_excluded(k)}
            for k, v in kept.items():
                songs[k] = songs.get(k, 0) + v
            mode = rf.get("mode") or mode
            for h, v in (rf.get("hours") or {}).items():
                hours[h] = hours.get(h, 0) + v
            if n.get("lines"):
                per_night.append({"day": n["day"], "picks": sum(kept.values())})
        if rt and start <= today <= end:
            kept = {k: v for k, v in (rt.get("songs") or {}).items() if not self.rf_excluded(k)}
            for k, v in kept.items():
                songs[k] = songs.get(k, 0) + v
            mode = rt.get("mode") or mode
            for h, v in (rt.get("hours") or {}).items():
                hours[h] = hours.get(h, 0) + v
            per_night.append({"day": today, "picks": sum(kept.values()), "live": True})
        return {"from": start, "to": end, "picks": sum(songs.values()), "shows": len(per_night),
                "mode": mode, "hours": hours, "songs": sorted(([k, v] for k, v in songs.items()), key=lambda kv: -kv[1]),
                "nights": per_night}

    def compute_season(self):
        """Whole-season roll-up (Nov 1 to Jan 31) from the saved nights."""
        today = dt.date.fromisoformat(self.show_day())
        y = today.year if today.month >= 8 else today.year - 1
        start, end = dt.date(y, 11, 1).isoformat(), dt.date(y + 1, 1, 31).isoformat()
        with self.st.lock:
            ns = [n for n in self.st.nights if n.get("lines") and start <= n.get("day", "") <= end]
        songs = {}
        for n in ns:
            for k, v in ((n.get("rf") or {}).get("songs") or {}).items():
                if not self.rf_excluded(k):
                    songs[k] = songs.get(k, 0) + v
        mins = sum(int((n.get("end", 0) - n.get("start", 0)) / 60) for n in ns if n.get("start"))
        rel = []
        for c in self.cfg.get("controllers", []):
            nm = c["name"]
            bad = sum(1 for n in ns if nm in (n.get("drops") or []))
            drops = sum((n.get("drops") or []).count(nm) for n in ns)
            rel.append({"name": nm, "nights_ok": len(ns) - bad, "drops": drops,
                        "pct": round(100 * (len(ns) - bad) / len(ns)) if ns else 100})
        rel.sort(key=lambda r: (-r["pct"], r["drops"], r["name"]))
        def picks(n):
            return sum(v for k, v in ((n.get("rf") or {}).get("songs") or {}).items() if not self.rf_excluded(k))
        busiest = max(ns, key=picks, default=None)
        return {
            "season": str(y), "from": start, "to": end, "shows": len(ns),
            "first": min((n["day"] for n in ns), default=None), "last": max((n["day"] for n in ns), default=None),
            "hours": round(mins / 60, 1), "songs": sum(n.get("songs") or 0 for n in ns),
            "picks": sum(songs.values()), "clean": sum(1 for n in ns if n.get("clean")),
            "top_songs": [[k, v] for k, v in sorted(songs.items(), key=lambda kv: -kv[1])[:10]],
            "reliability": rel,
            "busiest": {"day": busiest["day"], "picks": picks(busiest)} if busiest else None,
        }

    def week_text(self, w):
        fmt = lambda d: dt.date.fromisoformat(d).strftime("%b %-d")
        if not w["shows"]:
            return f"{fmt(w['from'])} to {fmt(w['to'])}: no shows recorded."
        parts = [f"{fmt(w['from'])} to {fmt(w['to'])}: {w['shows']} show{'s' if w['shows'] != 1 else ''}, "
                 f"{w['hours']} hours, {w['songs']} songs."]
        if w["picks"]:
            top = w["top_requests"][0]
            parts.append(f"{w['picks']} viewer requests, most picked {top[0]} ×{top[1]}.")
        parts.append(f"{w['clean']} of {w['shows']} nights clean.")
        if w["drops"]:
            parts.append("Drops: " + ", ".join(f"{k} ×{v}" if v > 1 else k for k, v in w["drops"].items()) + ".")
        if w["cycles"]:
            parts.append("Power cycles: " + ", ".join(f"{k} ×{v}" if v > 1 else k for k, v in w["cycles"].items()) + ".")
        return " ".join(parts)

    def maybe_weekly(self):
        nc = self.night_cfg
        if not nc.get("weekly_summary", True):
            return
        nowdt = dt.datetime.fromtimestamp(now())
        wd = int(nc.get("weekly_day", 0))          # 0 = Monday
        hr = int(nc.get("weekly_hour", 9))
        tag = nowdt.strftime("%G-W%V")
        if nowdt.weekday() != wd or nowdt.hour < hr or self.done.get("weekly") == tag:
            return
        self.mark_done("weekly", tag)
        last = (nowdt.date() - dt.timedelta(days=1)).isoformat()   # the week that just ended
        w = self.compute_week(last)
        if not w["shows"]:
            return
        self.st.event("show", "Weekly summary: " + self.week_text(w))
        self.actions.notify(self.week_text(w), "This week's shows")

    def fallback_next_show(self):
        """FPP is powered off during the day, so use the usual start time from config
        (show_night.usual_start, e.g. {"time": "17:01", "days": ["Sun", "Mon", ...]})."""
        us = self.night_cfg.get("usual_start") or {}
        try:
            hh, mm = [int(x) for x in str(us.get("time", "")).split(":")[:2]]
        except ValueError:
            return None
        names = ["mon", "tue", "wed", "thu", "fri", "sat", "sun"]
        days = {names.index(str(x).lower()[:3]) for x in us.get("days", names) if str(x).lower()[:3] in names}
        base = dt.datetime.now()
        for i in range(8):
            c = (base + dt.timedelta(days=i)).replace(hour=hh, minute=mm, second=0, microsecond=0)
            if c.weekday() in days and c.timestamp() > now():
                pl = (self.night_cfg.get("playlists") or [""])[0]
                return {"ts": c.timestamp(), "playlist": pl,
                        "start": c.strftime("%a %b %-d @ %-I:%M %p") + " (usual time)"}
        return None

    def load_done(self):
        try:
            with open(self.state_path, encoding="utf-8") as fh:
                return json.load(fh)
        except Exception:
            return {}

    def mark_done(self, which, value=None):
        self.done[which] = value if value is not None else self.show_day()
        self.save_state()

    def save_state(self):
        if self.state_path and not self.demo:
            try:
                with open(self.state_path, "w", encoding="utf-8") as fh:
                    json.dump(self.done, fh)
            except Exception as e:
                self.st.event("system", f"Couldn't save show-night state: {e}")

    OLD_CONFIG_DIRS = ("/addon_configs/local_show_control",)   # the pre-GitHub local add-on

    @staticmethod
    def merge_rf(a, b):
        """Combine two request tallies for the same night. If they overlap (same picks seen by
        both), keep the larger count per song instead of adding them up."""
        if not a:
            return copy.deepcopy(b)
        if not b:
            return copy.deepcopy(a)
        ta = {round(float(r.get("t", 0))) for r in a.get("recent") or []}
        tb = {round(float(r.get("t", 0))) for r in b.get("recent") or []}
        overlap = bool(ta & tb)
        out = {"mode": a.get("mode") or b.get("mode")}
        for key in ("songs", "hours"):
            m = dict(a.get(key) or {})
            for k, v in (b.get(key) or {}).items():
                m[k] = max(m.get(k, 0), v) if overlap else m.get(k, 0) + v
            out[key] = m
        out["picks"] = sum(out["songs"].values())
        return out

    def archive_rf_day(self, rt, note):
        """Put a day's request counter into that night's saved record (so Week, Month and
        Season keep it) when the night itself was never summarized."""
        if not rt or not rt.get("day") or not rt.get("songs"):
            return False
        day = rt["day"]
        kept = {"mode": rt.get("mode"), "songs": dict(rt.get("songs") or {}), "hours": dict(rt.get("hours") or {}),
                "recent": list(rt.get("recent") or [])}
        kept["picks"] = sum(kept["songs"].values())
        with self.st.lock:
            rec = next((r for r in self.st.nights if r.get("day") == day), None)
        if rec and rec.get("rf") and sum((rec["rf"].get("songs") or {}).values()) >= kept["picks"]:
            return False
        rf = self.merge_rf(rec.get("rf") if rec else None, kept)
        rf.pop("recent", None)
        fields = {"rf": rf}
        if not rec or not rec.get("lines"):
            ts = [r["t"] for r in kept["recent"] if r.get("t")]
            fields.update(playlist=(rec or {}).get("playlist") or "Christmas 2026", recovered=True,
                          lines=[note, f"{rf['picks']} viewer requests saved."])
            if ts and not (rec or {}).get("start"):
                fields.update(start=min(ts), end=max(ts))
        self.record_night(day=day, **fields)
        return True

    def recover_requests(self):
        """Older versions kept tonight's requests only in the live counter, and moving to the
        GitHub add-on started a fresh config folder. Pull back anything that was left behind."""
        if self.demo or not self.state_path:
            return
        today = self.show_day()
        found = []
        # 1. the old local add-on's folder (read-only), if Home Assistant shares it with us
        for old in self.OLD_CONFIG_DIRS:
            if not os.path.isdir(old) or os.path.realpath(old) == os.path.realpath(os.path.dirname(self.state_path)):
                continue
            try:
                with open(os.path.join(old, "show-nights.json"), encoding="utf-8") as fh:
                    for rec in json.load(fh):
                        with self.st.lock:
                            mine = next((r for r in self.st.nights if r.get("day") == rec.get("day")), None)
                        if mine is None:
                            self.record_night(**rec); found.append(rec.get("day"))
                        elif rec.get("rf") and not mine.get("rf"):
                            self.record_night(day=rec["day"], rf=rec["rf"]); found.append(rec.get("day"))
            except FileNotFoundError:
                pass
            try:
                with open(os.path.join(old, ".show-night-state.json"), encoding="utf-8") as fh:
                    ort = (json.load(fh) or {}).get("rf_today")
                if isinstance(ort, dict) and ort.get("day"):
                    mine = self.done.get("rf_today")
                    if isinstance(mine, dict) and mine.get("day") == ort["day"]:
                        merged = self.merge_rf(mine, ort)
                        merged.update(day=ort["day"], recent=(mine.get("recent") or []) + (ort.get("recent") or []))
                        ort = merged
                    if ort["day"] == today:
                        self.done["rf_today"] = ort
                    elif self.archive_rf_day(ort, "Recovered from the old Show Control add-on."):
                        found.append(ort["day"])
            except FileNotFoundError:
                pass
            break
        # 2. our own counter from an earlier night that never got its summary saved
        rt = self.done.get("rf_today")
        if isinstance(rt, dict) and rt.get("day") and rt["day"] != today:
            if self.archive_rf_day(rt, "The summary wasn't saved that night; request counts recovered."):
                found.append(rt["day"])
        if isinstance(self.done.get("rf_today"), dict) and self.done["rf_today"].get("day") == today:
            self.st.rf_today = self.done["rf_today"]
        if found:
            self.save_state()
            days = ", ".join(sorted(set(d for d in found if d)))
            self.st.event("system", f"Recovered saved show data for {days}")

    FRONT_DOOR = {"name": "Front Door", "kind": "door", "match": "Front Door", "domain": "binary_sensor",
                  "map": {"on": "open", "off": "closed"}, "group": "Around the house"}
    FRONT_DOOR_RULE = {"name": "Front door left open during the show", "when": {"device": "Front Door", "is": "open"},
                       "for_seconds": 300, "only_if": {"show_hours": True},
                       "do": [{"notify": "Front door has been open 5 minutes and the show is on", "title": "Front door open"}],
                       "description": "Alert if the front door is open 5 minutes between sunset and the end of the show"}

    SMOKE = {"name": "Garage Smoke Detector", "kind": "smoke", "match": "Garage Smoke Detector", "domain": "binary_sensor",
             "device_class": ["smoke", "safety"], "map": {"on": "SMOKE", "off": "clear"}, "group": "Around the house"}
    SMOKE_RULE = {"name": "Smoke in the garage", "when": {"device": "Garage Smoke Detector", "is": "SMOKE"},
                  "for_seconds": 0, "repeat_minutes": 5,
                  "do": [{"notify": "SMOKE detected by the Garage Smoke Detector!", "title": "🔥 Garage smoke alarm",
                          "priority": "high"}],
                  "when_cleared": [{"notify": "Garage Smoke Detector is clear again"}],
                  "description": "Always on, day or night: alert right away if the garage smoke detector trips"}

    def migrate_rules(self):
        """Older configs alerted about the garage any time the sun was down (even at 7 AM).
        Limit that rule to show hours: sunset until tonight's show ends. Also add the front door."""
        if self.cfg.get("show_name", "My Light Show") == "My Light Show":   # Chris's show name (2026-12-21)
            self.cfg["show_name"] = "Lights In The Canyon"
        self.cfg.setdefault("show_night", {}).setdefault(
            "usual_start", {"time": "17:01", "days": ["Sun", "Mon", "Tue", "Wed", "Thu"]})
        devs = self.cfg.setdefault("devices", [])
        for d in devs:   # Walmart Tree's plug is a power supply for show gear, not a light (Chris, 2026-12-20)
            if d.get("name") == "Walmart Tree" and d.get("group") == "Lights":
                d.update(group="Show gear", kind="power")
        if not any(d.get("name") == "Front Door" for d in devs):
            i = next((k + 1 for k, d in enumerate(devs) if d.get("name") == "Garage Door"), 0)
            devs.insert(i, dict(self.FRONT_DOOR))
        if not any(d.get("name") == "Garage Smoke Detector" for d in devs):
            i = next((k + 1 for k, d in enumerate(devs) if d.get("name") == "Front Door"), 0)
            devs.insert(i, json.loads(json.dumps(self.SMOKE)))
        rules = self.cfg.setdefault("rules", [])
        if not any(r.get("name") == self.SMOKE_RULE["name"] for r in rules):
            rules.insert(0, json.loads(json.dumps(self.SMOKE_RULE)))
        if not any(r.get("name") == self.FRONT_DOOR_RULE["name"] for r in rules):
            i = next((k + 1 for k, r in enumerate(rules) if "Garage" in r.get("name", "")), len(rules))
            rules.insert(i, json.loads(json.dumps(self.FRONT_DOOR_RULE)))
        for r in self.cfg.get("rules", []):
            if r.get("name") == "Garage left open after sunset" and r.get("only_if") == {"sun": "down"}:
                r["name"] = "Garage left open during the show"
                r["only_if"] = {"show_hours": True}
                r["description"] = "Alert if the garage door is open 5 minutes between sunset and the end of the show"

    def digest_window(self):
        return float(self.night_cfg.get("start_digest_minutes", 3)) * 60

    def hold_for_digest(self, message, title, priority):
        """At the start of the show lots of things settle at once. Collect those alerts and send
        them as one message when the window ends. Smoke alarms always go out right away."""
        n = self.night
        if not n or n.get("digest_sent") or self.digest_window() <= 0:
            return False
        if now() - n["start"] >= self.digest_window():
            return False
        if "smoke" in f"{title} {message}".lower():
            return False
        n.setdefault("held", []).append({"t": now(), "title": title, "message": message,
                                         "high": str(priority) in ("high", "urgent", "max", "5", "4")})
        self.save_night(n)
        return True

    def send_digest(self):
        n = self.night
        if not n or n.get("digest_sent") or now() - n["start"] < self.digest_window():
            return
        n["digest_sent"] = True
        held = n.pop("held", [])
        self.save_night(n)
        if not held:
            return
        if len(held) == 1:
            self.actions.notify(held[0]["message"], held[0]["title"], "high" if held[0]["high"] else None, force=True)
            return
        lines, seen = [], set()
        for h in held:
            line = h["message"] if h["title"] in ("Show Control", "") or h["message"].startswith(h["title"]) \
                else f"{h['title']}: {h['message']}"
            if line not in seen:
                seen.add(line)
                lines.append("• " + line)
        mins = int(self.digest_window() // 60)
        self.actions.notify(f"{len(lines)} updates from the first {mins} minutes:\n" + "\n".join(lines),
                            "Show started", "high" if any(h["high"] for h in held) else None, force=True)

    def save_night(self, n):
        self.done["night"] = ({k: v for k, v in n.items() if k != "idle_since"} if n else None)
        self.save_state()

    def restart_names(self):
        return set(self.night_cfg.get("expected_restarts", ["FPP Projector"]))

    def expected_restart(self, name):
        """Some controllers reboot on purpose at the start of the show (the projector Pi restarts
        so the projector sees the HDMI output). Don't flag or 'fix' that during the first minutes."""
        n = self.night
        if not n:
            return False
        if name in self.waits_for() and self.waiting_on_network(name):
            return True
        if name not in self.restart_names():
            return False
        return now() - n["start"] < float(self.night_cfg.get("expected_restart_minutes", 15)) * 60

    def waits_for(self):
        """Controllers that can't connect until another device is up (K4 is on Wi-Fi from the
        Outside Eero Extender, which only powers on with the show)."""
        return self.night_cfg.get("wait_for", {"K4": "Outside Eero Extender"})

    def waiting_on_network(self, name):
        """At the start of the show, give a controller time to join after the device it depends on
        comes up: no recovery or alerts until that device has been on for a few minutes
        (wait_for_minutes, default 10), and never longer than wait_for_max_minutes (default 30)."""
        n = self.night
        if not n or now() - n["start"] >= float(self.night_cfg.get("wait_for_max_minutes", 30)) * 60:
            return False
        d = self.st.devices.get(self.waits_for().get(name, ""))
        if d is None:
            return False
        if not d.get("online") or norm(d.get("state")) != "on":
            return True
        return now() - max(d.get("since") or 0, n["start"]) < float(self.night_cfg.get("wait_for_minutes", 10)) * 60

    def update_show_hours(self):
        """Show hours = sunset until tonight's show ends (not the early morning)."""
        day = self.show_day()
        with self.st.lock:
            ended = any(n.get("day") == day and n.get("lines") for n in self.st.nights)
        evening = self.st.sun == "down" and dt.datetime.now().hour >= 12
        self.st.show_hours = self.night is not None or (evening and not ended)

    def track_night(self):
        nc = self.night_cfg
        f = self.st.fpp
        t = now()
        try:
            self.update_show_hours()
        except Exception:
            pass
        with self.st.lock:
            for nm, c in self.st.controllers.items():
                c["expected_restart"] = self.expected_restart(nm)
            # gear the playlist only switches on after its lead-in (the FM transmitter): don't flag it until then
            nl = self.night
            lead_max = float(nc.get("lead_in_max_minutes", 30)) * 60
            for nm in nc.get("on_after_lead_in", ["FM Transmitter"]):
                d = self.st.devices.get(nm)
                if d is None:
                    continue
                if nl is not None and norm(d.get("state")) == "on":
                    nl.setdefault("lead_done", []).append(nm) if nm not in nl.get("lead_done", []) else None
                d["lead_in_wait"] = bool(nl is not None and nm not in nl.get("lead_done", [])
                                         and t - nl["start"] < lead_max)
        nn = self.night
        if nn and not nn.get("restart_checked") and t - nn["start"] >= float(nc.get("expected_restart_minutes", 15)) * 60:
            nn["restart_checked"] = True
            for nm in self.restart_names():
                c = self.st.controllers.get(nm)
                if c is not None and not c.get("online"):
                    self.st.event("controller", f"{nm} didn't come back after its scheduled restart")
                    self.actions.notify(f"{nm} didn't come back after its scheduled restart at the start of the show.",
                                        f"{nm} still down", "high")
        try:
            self.send_digest()
        except Exception as e:
            self.st.event("system", f"Couldn't send the show-start alert: {e}")
        playing = f.get("online") and f.get("status") == "playing"
        # Only the real show counts: a single test sequence or another playlist doesn't start a show night
        show_lists = [norm(x) for x in (nc.get("playlists") or self.cfg.get("quick_playlists") or [])]
        if self.late_night:
            n0, self.late_night = self.late_night, None
            self.save_night(None)
            if nc.get("summary", True) and not any(x.get("day") == self.show_day(n0["start"]) and x.get("lines")
                                                   for x in self.st.nights):
                threading.Thread(target=self.safe_summary, args=(n0, n0.get("last_t")), daemon=True).start()
        # Only the real show playlist STARTS a show night. Once it's going, anything FPP plays
        # (Remote Falcon requests run as their own playlists) keeps it going; only idle/off ends it.
        if playing and self.night is None and show_lists and norm(f.get("playlist")) not in show_lists:
            if self.ignored_play != f.get("playlist"):
                self.ignored_play = f.get("playlist")
                self.st.event("show", f"Not treating '{f.get('playlist') or f.get('sequence') or 'test'}' as the show "
                                      f"(no pre-show check or summary)")
            playing = False
        n = self.night
        if playing:
            seq = f.get("sequence") or ""
            if n is None:
                n = self.night = {"start": t, "first_seq": seq, "last_seq": seq, "songs": 1 if seq else 0,
                                  "checked": False, "idle_since": None, "playlist": f.get("playlist", "")}
                self.post_due = None
                with self.st.lock:   # same show day already summarized (ended early by mistake)? carry on from it
                    rec = next((r for r in self.st.nights if r.get("day") == self.show_day() and r.get("start")), None)
                if rec and rec["start"] < t:
                    n["start"] = rec["start"]
                    n["songs"] += int(rec.get("songs") or 0)
                    if rec.get("rf"):
                        n["rfp"] = {"picks": rec["rf"].get("picks", 0), "songs": dict(rec["rf"].get("songs") or {}),
                                    "hours": dict(rec["rf"].get("hours") or {}), "mode": rec["rf"].get("mode"),
                                    "last": None, "prime": True}
                    n["checked"] = True
                self.st.event("show", f"Show started: {n['playlist'] or 'playlist'}")
                self.save_night(n)
            n["idle_since"] = None
            if seq and seq != n["last_seq"]:
                n["songs"] += 1
                n["last_seq"] = seq
                n["last_t"] = t
                self.save_night(n)
                if not n["first_seq"]:
                    n["first_seq"] = seq
            if not n["checked"] and self.done.get("pre_show") == self.show_day():
                n["checked"] = True   # already checked tonight (e.g. Show Control restarted mid-show)
            if not n["checked"] and nc.get("pre_show_check", True):
                # once the first sequence starts, give controllers a moment to come up, then check
                if t - n["start"] >= float(nc.get("pre_show_delay_seconds", 60)):
                    n["checked"] = True
                    self.mark_done("pre_show")
                    threading.Thread(target=self.pre_show_check, daemon=True).start()
            rfc = self.cfg.get("remote_falcon", {})
            if t - self.rf_last >= float(nc.get("remote_falcon_poll_seconds", 15)):
                if rfc.get("use_fpp_plugin", True) and self.fpp.host and not self.demo:
                    self.rf_last = t
                    threading.Thread(target=self.poll_rf_plugin, args=(n,), daemon=True).start()
                elif self.rf.enabled:
                    self.rf_last = t
                    threading.Thread(target=self.poll_remote_falcon, args=(n,), daemon=True).start()
        elif n is None and self.post_due and t >= self.post_due:
            self.post_due = None
            self.mark_done("post_show")
            threading.Thread(target=self.post_show_check, daemon=True).start()
        elif n is not None:
            # FPP is idle (or the player itself was switched off): the show is over once it stays that way
            if n["idle_since"] is None:
                n["idle_since"] = t
            end_ts = f.get("scheduled_end_ts")
            if f.get("online") and end_ts and t < end_ts and norm(f.get("status")) not in ("idle", "stopped"):
                n["idle_since"] = t   # still inside the scheduled show (e.g. paused between items)
            elif t - n["idle_since"] >= float(nc.get("end_after_seconds", 180)):
                self.night = None
                self.save_night(None)
                if nc.get("post_show_check", True) and self.done.get("post_show") != self.show_day():
                    self.post_due = t + float(nc.get("post_show_delay_seconds", 600))
                if nc.get("summary", True):
                    end = n["idle_since"]
                    if n.get("restored") and n.get("last_t") and end - n["last_t"] > 900:
                        end = n["last_t"] + 300   # picked back up after the show had already ended
                    threading.Thread(target=self.safe_summary, args=(n, end), daemon=True).start()

    RF_LOG_LINE = re.compile(r"^(\d{4}-\d{2}-\d{2} \d{1,2}:\d{2}:\d{2} [AP]M): "
                             r"(?:Queuing|Playing) (requested|winning) sequence (.+?) at index", re.I)

    def poll_rf_log(self):
        """Count tonight's viewer requests from the Remote Falcon plugin's own log on FPP.
        Every request it queues is logged with a time, so this catches every pick, survives
        restarts and updates, and can rebuild a count that was missed."""
        rfc = self.cfg.get("remote_falcon", {})
        if self.demo or not self.fpp.host or rfc.get("use_plugin_log", True) is False:
            return
        t = now()
        if t - getattr(self, "rf_log_last", 0) < float(rfc.get("log_poll_seconds", 30)):
            return
        self.rf_log_last = t
        text = None
        for d in ("logs", "Logs"):
            try:
                url = f"{self.fpp.base}/api/file/{d}/plugin-remote-falcon.log?tail={int(rfc.get('log_tail_lines', 4000))}"
                req = urllib.request.Request(url, headers={"Accept": "text/plain"})
                with LAN.open(req, timeout=8) as resp:
                    text = resp.read().decode("utf-8", "replace")
                if text and "<html" not in text[:200].lower():
                    break
                text = None
            except Exception:
                text = None
        if text is None:
            if self.rf_log_ok is not False:
                self.st.event("system", "Remote Falcon log not readable on FPP; counting from the plugin status instead")
            self.rf_log_ok = False
            return
        if self.rf_log_ok is not True:
            self.st.event("system", "Counting Remote Falcon requests from the plugin's log on FPP")
        self.rf_log_ok = True
        day = self.show_day()
        day_start = dt.datetime.combine(dt.date.fromisoformat(day), dt.time(12, 0)).timestamp()
        songs, hours, recent, mode = {}, {}, [], None
        for line in text.splitlines():
            m = self.RF_LOG_LINE.match(line.strip())
            if not m:
                continue
            try:
                ts = dt.datetime.strptime(m.group(1), "%Y-%m-%d %I:%M:%S %p").timestamp()
            except ValueError:
                continue
            if ts < day_start or ts > t + 600:
                continue
            name = re.sub(r"\.fseq$", "", m.group(3).strip(), flags=re.I)
            if self.rf_excluded(name):
                continue
            mode = "voting" if m.group(2).lower() == "winning" else "jukebox"
            songs[name] = songs.get(name, 0) + 1
            hr = dt.datetime.fromtimestamp(ts).strftime("%H")
            hours[hr] = hours.get(hr, 0) + 1
            recent.insert(0, {"t": ts, "song": name})
        picks = sum(songs.values())
        with self.st.lock:
            old = self.st.rf_today if (self.st.rf_today or {}).get("day") == day else None
            if old and old.get("picks", 0) > picks and old.get("source") != "log":
                return   # the log was trimmed; keep the bigger live count
            prev = old.get("picks", 0) if old else 0
            top = max(songs.items(), key=lambda kv: kv[1]) if songs else (None, 0)
            rt = self.st.rf_today = {"day": day, "picks": picks, "songs": songs, "hours": hours,
                                     "recent": recent[:10], "mode": mode or (old or {}).get("mode"),
                                     "top": top[0], "top_count": top[1], "source": "log"}
            self.done["rf_today"] = copy.deepcopy(rt)
        n = self.night
        if n is not None:
            n["rfp"] = {"picks": picks, "songs": dict(songs), "hours": dict(hours), "mode": rt["mode"],
                        "last": None, "from_log": True}
        if picks != prev:
            self.save_state()
            for r in reversed(recent[:max(0, picks - prev)]):
                self.st.event("request", f"Viewer pick tonight: {r['song']}")
        self.st.rf_ok = True
        self.st.rf_error = ""

    def poll_rf_plugin(self, n):
        """Read the Remote Falcon FPP plugin's own status page on the player (read-only,
        no API keys). Each viewer request or vote winner that FPP plays shows up as a new
        'lastInsert' entry."""
        url = f"{self.fpp.base}/plugin.php?plugin=remote-falcon&page=status.php&nopage=1"
        try:
            d = http_json(url, timeout=5)
            if not isinstance(d, dict) or not d.get("ok"):
                raise ValueError(d.get("error") if isinstance(d, dict) else "no status page")
        except Exception as e:
            if self.rf_ok is not False:
                self.st.event("error", f"Remote Falcon plugin status not readable on FPP ({e}). "
                                       f"Updating the Remote Falcon plugin in FPP may fix this.")
            self.rf_ok = self.st.rf_ok = False
            self.st.rf_error = f"Can't read the Remote Falcon plugin on FPP ({e})"
            return
        if self.rf_ok is not True:
            self.st.event("system", "Reading Remote Falcon plugin status on FPP; counting viewer picks")
        self.rf_ok = self.st.rf_ok = True
        self.st.rf_error = ""
        status = d.get("status") or {}
        if self.rf_log_ok:
            return   # the plugin log is the better source and already counts everything
        rf = n.setdefault("rfp", {"picks": 0, "songs": {}, "last": None, "mode": None})
        rf["mode"] = status.get("viewerControlMode") or rf["mode"]
        ins = status.get("lastInsert") or {}
        key = (ins.get("at"), ins.get("sequence"))
        try:
            at = float(ins.get("at") or 0)
        except (TypeError, ValueError):
            at = 0
        # FPP's clock may differ from ours a little; count anything since shortly before the show started
        if rf.pop("prime", False):   # carried over from earlier tonight: don't recount the last pick
            rf["last"] = key
        if ins.get("ok") and ins.get("sequence") and key != rf["last"] and at >= n["start"] - 120:
            name = re.sub(r"\.fseq$", "", str(ins["sequence"]), flags=re.I)
            if self.rf_excluded(name):
                rf["last"] = key
                return
            rf["picks"] += 1
            rf["songs"][name] = rf["songs"].get(name, 0) + 1
            hr = dt.datetime.fromtimestamp(now()).strftime("%H")
            rf.setdefault("hours", {})[hr] = rf.get("hours", {}).get(hr, 0) + 1
            self.count_rf_today(name, rf["mode"])
        rf["last"] = key

    def rf_excluded(self, song):
        """Songs FPP plays on its own (like the PSA every 5 songs) aren't viewer requests."""
        ex = [norm(x) for x in (self.cfg.get("remote_falcon") or {}).get("exclude", ["Christmas PSA"])]
        return norm(song) in ex

    def count_rf_today(self, song, mode=None):
        """Live counter of viewer picks for today's show (resets each show day, survives restarts)."""
        day = self.show_day()
        with self.st.lock:
            rt = self.st.rf_today
            old = rt if rt and rt.get("day") != day else None
            if not rt or rt.get("day") != day:
                rt = self.st.rf_today = {"day": day, "picks": 0, "songs": {}, "recent": [], "mode": mode}
            rt["picks"] += 1
            rt["songs"][song] = rt["songs"].get(song, 0) + 1
            hr = dt.datetime.fromtimestamp(now()).strftime("%H")
            rt.setdefault("hours", {})[hr] = rt.get("hours", {}).get(hr, 0) + 1
            rt["mode"] = mode or rt.get("mode")
            rt["recent"] = ([{"t": now(), "song": song}] + rt["recent"])[:10]
            top = max(rt["songs"].items(), key=lambda kv: kv[1])
            rt["top"], rt["top_count"] = top
            self.done["rf_today"] = copy.deepcopy(rt)
        self.save_state()
        if old:
            try:
                self.archive_rf_day(old, "The summary wasn't saved that night; request counts recovered.")
            except Exception:
                pass
        self.st.event("request", f"Viewer pick #{rt['picks']} tonight: {song}")

    def poll_remote_falcon(self, n):
        try:
            d = self.rf.show_details()
            if not isinstance(d, dict):
                raise ValueError("unexpected reply")
        except Exception as e:
            if self.rf_ok is not False:
                self.st.event("error", f"Remote Falcon: couldn't read requests ({e}). Check the access token and secret.")
            self.rf_ok = False
            return
        if self.rf_ok is not True:
            self.st.event("system", "Remote Falcon connected; counting requests and votes")
        self.rf_ok = True
        rf = n.setdefault("rf", {"requests": 0, "votes": 0, "songs": {}, "queue": None, "vote_total": None})
        # Requests: count entries that are new since the last look at the queue
        queue = [seq_name(x) for x in (d.get("requests") or [])]
        if rf["queue"] is not None:
            prev = rf["queue"]
            new = None
            # The queue is first-in, first-out: what's left of the old queue should lead the new one
            for k in range(len(prev) + 1):
                rest = prev[k:]
                if queue[:len(rest)] == rest:
                    new = queue[len(rest):]
                    break
            if new is None:   # order changed some other way: fall back to a plain difference
                left = list(prev)
                new = []
                for name in queue:
                    if name in left:
                        left.remove(name)
                    else:
                        new.append(name)
            for name in new:
                rf["requests"] += 1
                rf["songs"][name] = rf["songs"].get(name, 0) + 1
        else:
            for name in queue:   # first look of the night: count what's already waiting
                rf["requests"] += 1
                rf["songs"][name] = rf["songs"].get(name, 0) + 1
        rf["queue"] = queue
        # Votes: add up increases in the vote totals (a new round resets them)
        votes = d.get("votes") or []
        total = 0
        per = {}
        for v in votes:
            c = v.get("votes", 0) if isinstance(v, dict) else 0
            try:
                c = int(c)
            except (TypeError, ValueError):
                c = 0
            total += c
            per[seq_name(v)] = c
        if rf["vote_total"] is None or total < rf["vote_total"]:
            gained = total
        else:
            gained = total - rf["vote_total"]
        if gained > 0:
            rf["votes"] += gained
            last = rf.get("per", {})
            for name, c in per.items():
                inc = c - last.get(name, 0) if rf["vote_total"] is not None and total >= rf["vote_total"] else c
                if inc > 0:
                    rf["songs"][name] = rf["songs"].get(name, 0) + inc
        rf["vote_total"] = total
        rf["per"] = per

    def pre_show_check(self):
        problems = []
        with self.st.lock:
            ctrls = dict(self.st.controllers)
            devs = dict(self.st.devices)
        down = [nm for nm, c in ctrls.items() if not c.get("online") and not self.expected_restart(nm)]
        for nm in down:
            h = ctrls[nm].get("health")
            problems.append(f"{nm} {'FPP not responding' if h == 'unresponsive' else 'offline'}")
        for nm, c in ctrls.items():
            if c.get("online") and c.get("serial_problem") and not self.expected_restart(nm):
                problems.append(f"{nm}: {c['serial_problem']}")
        gear = {nm: d for nm, d in devs.items() if d.get("group") == "Show gear" and d.get("state") != "not found"}
        for nm, d in gear.items():
            if not d.get("online"):
                problems.append(f"{nm} unreachable")
            elif norm(d.get("state")) == "off" and not d.get("lead_in_wait"):
                problems.append(f"{nm} off")
        garage = None
        for nm, d in devs.items():
            if "garage" in nm.lower() and d.get("group") != "Show gear":
                garage = (nm, d)
                break
        gtxt = ""
        if garage:
            gn, gd = garage
            gs = norm(gd.get("state"))
            if not gd.get("online") or gs in ("unavailable", "unknown", "not found"):
                problems.append(f"{gn} status unknown")
            elif gs != "closed":
                problems.append(f"{gn} {gs}")
            else:
                gtxt = " Garage closed."
        fd = next(((nm, d) for nm, d in devs.items() if d.get("kind") == "door" and "front door" in nm.lower()), None)
        if fd:
            fn, fdd = fd
            fs = norm(fdd.get("state"))
            if not fdd.get("online") or fs in ("unavailable", "unknown", "not found"):
                problems.append(f"{fn} status unknown")
            elif fs != "closed":
                problems.append(f"{fn} {fs}")
            else:
                gtxt += " Front door closed."
        w = self.st.weather or {}
        if w.get("issues"):
            problems.append("Weather: " + "; ".join(w["issues"]))
        if problems:
            self.st.event("check", "Pre-show check found problems: " + ", ".join(problems))
            self.actions.notify("Pre-show check: " + "; ".join(problems), "Pre-show check", "high")
            self.record_night(pre={"t": now(), "ok": False, "items": problems})
        else:
            self.st.event("check", "Pre-show check passed")
            ok_text = (f"{len(ctrls)}/{len(ctrls)} controllers online"
                       + ((f", all {len(gear)} show gear on" if not any(d.get("lead_in_wait") for d in gear.values())
                           else ", show gear on (" + ", ".join(n for n, d in gear.items() if d.get("lead_in_wait"))
                           + " waits for the lead-in)") + "." if gear else ".") + gtxt)
            self.record_night(pre={"t": now(), "ok": True, "items": [ok_text]})
            if self.night_cfg.get("pre_show_notify_if_ok", True):
                self.actions.notify("Pre-show check passed: " + ok_text, "Pre-show check")

    def serial_problem(self, chk, host, info=None):
        """Ask FPP on a controller whether its USB serial adapter is there and the plugin uses it.
        Returns a problem description, or "" if all is well."""
        want = chk.get("device", "ttyUSB0")
        base = f"http://{host}"
        devs = http_json(f"{base}/api/channel/output/serialDevices", timeout=5)
        names = [d.get("device") if isinstance(d, dict) else str(d) for d in (devs.get("devices") or [])] \
            if isinstance(devs, dict) else []
        names = [str(n).replace("/dev/", "") for n in names if n]
        info = info if info is not None else {}
        info.update(kind=None, plugin=None, base=base, want=want)
        if want not in names:
            info["kind"] = "usb_missing"
            return (f"USB serial adapter not detected ({want} missing"
                    + (f"; only {', '.join(names)}" if names else "") + ")")
        plugin = chk.get("plugin")
        if not plugin:
            installed = http_json(f"{base}/api/plugin", timeout=5)
            match = norm(chk.get("plugin_match", "projector"))
            plugin = next((x for x in (installed or []) if match in norm(x)), None) if isinstance(installed, list) else None
        if plugin:
            setting = chk.get("setting", "DEVICE")
            r = http_json(f"{base}/api/plugin/{urllib.parse.quote(plugin)}/settings/{setting}", timeout=5)
            val = str((r or {}).get(setting, "")).replace("/dev/", "") if isinstance(r, dict) else ""
            info["plugin"], info["setting"] = plugin, setting
            if val and val != want:
                info["kind"] = "wrong_setting"
                return f"Projector plugin is set to {val} instead of {want}"
        return ""

    def poll_serial_checks(self):
        t = now()
        for chk in self.cfg.get("serial_checks", []):
            name = chk.get("controller")
            ctrl = next((c for c in self.cfg.get("controllers", []) if c.get("name") == name), None)
            if not ctrl:
                continue
            s = self.serial.setdefault(name, {"online_since": None, "last_check": 0, "problem": None, "busy": False})
            if s["busy"]:
                continue
            online = (self.st.controllers.get(name) or {}).get("online")
            if not online:
                s["online_since"] = None
                s["last_check"] = 0
                continue
            if s["online_since"] is None:
                s["online_since"] = t
            # give it a minute after it boots, then check, and re-check every so often
            if t - s["online_since"] < float(chk.get("after_boot_seconds", 60)):
                continue
            if s["last_check"] and t - s["last_check"] < float(chk.get("recheck_minutes", 10)) * 60:
                continue
            s["last_check"] = t
            s["busy"] = True
            info = {}
            try:
                problem = self.serial_problem(chk, ctrl.get("host"), info)
            except Exception as e:
                self.st.event("system", f"{name}: couldn't read serial setup ({e})")
                continue
            finally:
                s["busy"] = False
            with self.st.lock:
                if name in self.st.controllers:
                    self.st.controllers[name]["serial_problem"] = problem
            if problem and problem != s["problem"]:
                self.st.event("controller", f"{name}: {problem}")
                self.actions.notify(f"{name}: {problem}. The projector won't turn on or off until this is fixed.",
                                    "Projector serial problem", "high")
            elif not problem and s["problem"]:
                self.st.event("controller", f"{name}: serial adapter OK again")
                self.actions.notify(f"{name}: projector serial connection is OK again.", "Projector serial OK")
            s["problem"] = problem
            if problem:
                self.serial_autofix(name, chk, s, info)

    def serial_autofix(self, name, chk, s, info):
        """While the show is playing, try to fix the projector's serial port by itself:
        point the plugin back at ttyUSB0 if the adapter is there, or reboot the Pi if it isn't.
        Never after the show, at most twice a night, and 10 minutes apart."""
        if not chk.get("autofix", True) or not self.show_running() or self.expected_restart(name):
            return
        day, t = self.show_day(), now()
        if s.get("fix_day") != day:
            s["fix_day"], s["fixes"], s["last_fix"] = day, 0, 0
        if s["fixes"] >= int(chk.get("max_fixes_per_night", 2)) or t - s["last_fix"] < 600:
            return
        s["fixes"] += 1
        s["last_fix"] = t
        try:
            if info.get("kind") == "wrong_setting" and info.get("plugin"):
                http_json(f"{info['base']}/api/plugin/{urllib.parse.quote(info['plugin'])}/settings/{info['setting']}",
                          method="PUT", body=info["want"], timeout=6)
                http_json(f"{info['base']}/api/system/fppd/restart", timeout=10)
                self.st.event("power", f"{name}: set the projector plugin back to {info['want']} and restarted FPP")
                self.actions.notify(f"{name}: the projector plugin had switched ports, so I set it back to "
                                    f"{info['want']} and restarted FPP. I'll check again in a minute.", "Projector auto-fix")
                s["last_check"] = t - float(chk.get("recheck_minutes", 10)) * 60 + 60   # re-check in ~1 minute
            elif info.get("kind") == "usb_missing":
                if self.soft_reboot(name):
                    self.st.event("power", f"{name}: USB adapter missing, rebooting the Pi so it finds it again")
                    self.actions.notify(f"{name}: the projector's USB adapter wasn't detected, so I'm rebooting that Pi. "
                                        f"I'll tell you if it comes back right.", "Projector auto-fix")
        except Exception as e:
            self.st.event("error", f"{name}: projector auto-fix failed ({e})")

    def post_show_check(self):
        """After the show: every controller should be off, and the porch and driveway lights on.
        Report only; nothing is switched."""
        nc = self.night_cfg
        with self.st.lock:
            ctrls = dict(self.st.controllers)
            devs = dict(self.st.devices)
        problems = []
        still_on = [nm for nm, c in ctrls.items() if c.get("online")
                    and nm not in nc.get("post_show_ignore_controllers", [])]
        if still_on:
            problems.append("still on: " + ", ".join(still_on))
        for nm in nc.get("post_show_lights_on", ["Front Porch Lights", "Driveway Lights"]):
            d = devs.get(nm)
            if not d:
                continue
            if not d.get("online"):
                problems.append(f"{nm} unreachable")
            elif norm(d.get("state")) != "on":
                problems.append(f"{nm} {norm(d.get('state')) or 'unknown'}")
        if problems:
            self.st.event("check", "Post-show check found problems: " + "; ".join(problems))
            self.actions.notify("Post-show check: " + "; ".join(problems), "Post-show check", "high")
            self.record_night(post={"t": now(), "ok": False, "items": problems})
        else:
            self.record_night(post={"t": now(), "ok": True, "items": ["All controllers off, porch and driveway lights on."]})
            self.st.event("check", "Post-show check passed")
            self.actions.notify("Post-show check passed: all controllers off, porch and driveway lights on.",
                                "Post-show check")

    def safe_summary(self, n, end=None):
        try:
            self.night_summary(n, end)
        except Exception as e:
            self.st.event("error", f"Couldn't build the nightly summary: {e}")
            self.actions.notify(f"The show ended, but I couldn't build the summary ({e}).", "Tonight's show")

    def night_summary(self, n, end=None):
        start, end = n["start"], (end or now())
        evs = [e for e in list(self.st.events) if start <= e["t"] <= end]
        gear_names = {nm for nm, d in self.st.devices.items() if d.get("group") == "Show gear"}

        def count(items):
            out = {}
            for x in items:
                out[x] = out.get(x, 0) + 1
            return ", ".join(f"{k} ×{v}" if v > 1 else k for k, v in out.items())

        drops = [e["text"].split(" went OFFLINE")[0].split(" is on the network")[0] for e in evs
                 if e["kind"] == "controller" and ("went OFFLINE" in e["text"] or "stopped responding" in e["text"])]
        grace = float(self.night_cfg.get("expected_restart_minutes", 15)) * 60
        drops = [x for x, e in zip(drops, [e for e in evs if e["kind"] == "controller" and ("went OFFLINE" in e["text"] or "stopped responding" in e["text"])])
                 if not (x in self.restart_names() and e["t"] - start < grace)
                 and not (x in self.waits_for() and e["t"] - start < float(self.night_cfg.get("wait_for_max_minutes", 30)) * 60)]
        reboots = [e["text"][len("Asked "):].split(" to reboot")[0] for e in evs
                   if e["kind"] == "power" and e["text"].startswith("Asked ")]
        cycles = [e["text"][len("Power-cycling "):].split(" (")[0] for e in evs
                  if e["kind"] == "power" and e["text"].startswith("Power-cycling ")]
        gear = [e["text"].split(":")[0] for e in evs if e["kind"] == "device"
                and e["text"].split(":")[0] in gear_names and ("-> off" in e["text"] or "-> unavailable" in e["text"])]
        fpp_out = sum(1 for e in evs if e["kind"] == "fpp" and "OFFLINE" in e["text"])
        mins = int((end - start) / 60)
        dur = f"{mins // 60}h {mins % 60}m" if mins >= 60 else f"{mins}m"
        when = dt.datetime.fromtimestamp(end).strftime("%I:%M %p").lstrip("0")
        lines = [f"Show ended at {when} after {dur}" + (f", {n['songs']} song{'s' if n['songs'] != 1 else ''} played." if n["songs"] else ".")]
        if not (drops or reboots or cycles or gear or fpp_out):
            lines.append("Clean night: no drops, reboots or power cycles.")
        else:
            if drops:
                lines.append(f"Controller drops: {count(drops)}.")
            if reboots:
                lines.append(f"Reboots: {count(reboots)}.")
            if cycles:
                lines.append(f"Power cycles: {count(cycles)}.")
            if gear:
                lines.append(f"Show gear went off: {count(gear)}.")
            if fpp_out:
                lines.append(f"FPP went offline {fpp_out} time{'s' if fpp_out > 1 else ''}.")
        rfp = n.get("rfp")
        rf = n.get("rf")
        if rfp is not None:
            what = "vote winners" if rfp.get("mode") == "voting" else "viewer requests"
            if rfp["picks"]:
                top = sorted(rfp["songs"].items(), key=lambda kv: -kv[1])[0]
                lines.append(f"Remote Falcon: {rfp['picks']} {what if rfp['picks'] != 1 else what[:-1]} played"
                             + (f", most picked {top[0]} ×{top[1]}." if top[1] > 1 else "."))
            else:
                lines.append(f"Remote Falcon: no {what} played tonight.")
        elif rf and (rf["requests"] or rf["votes"]):
            parts = []
            if rf["requests"]:
                parts.append(f"{rf['requests']} request{'s' if rf['requests'] != 1 else ''}")
            if rf["votes"]:
                parts.append(f"{rf['votes']} vote{'s' if rf['votes'] != 1 else ''}")
            top = sorted(rf["songs"].items(), key=lambda kv: -kv[1])[:1]
            lines.append("Remote Falcon: " + " and ".join(parts)
                         + (f", most requested {top[0][0]} ×{top[0][1]}." if top else "."))
        elif rf is not None:
            lines.append("Remote Falcon: no requests tonight.")
        still = [nm for nm, c in self.st.controllers.items() if not c.get("online")]
        lines.append("Still offline: " + ", ".join(still) + "." if still else "All controllers are online now.")
        msg = " ".join(lines)
        clean = not (drops or reboots or cycles or gear or fpp_out)
        with self.st.lock:
            timeline = [{"t": e["t"], "kind": e["kind"], "text": e["text"]} for e in evs
                        if e["kind"] in ("controller", "power", "fpp", "check", "show")
                        or (e["kind"] == "device" and e["text"].split(":")[0] in gear_names)]
        self.record_night(day=self.show_day(start), start=start, end=end, playlist=n.get("playlist", ""), songs=n.get("songs", 0),
                          duration=dur, clean=clean, lines=lines,
                          drops=drops, reboots=reboots, cycles=cycles,
                          rf=({"picks": rfp["picks"], "songs": rfp["songs"], "mode": rfp.get("mode"),
                               "hours": rfp.get("hours", {})} if rfp is not None else None),
                          timeline=sorted(timeline, key=lambda e: e["t"])[-200:])
        self.st.event("show", "Nightly summary: " + msg)
        self.actions.notify(msg, "Tonight's show")

    def tick(self):
        jobs = [self.poll_fpp, self.poll_controllers, self.poll_devices, self.poll_weather, self.poll_rf_log]
        first_run = not self.st.updated
        if first_run:
            self.match_plugs(force=True)
        threads = [threading.Thread(target=j, daemon=True) for j in jobs]
        for th in threads:
            th.start()
        for th in threads:
            th.join(20)
        self.match_plugs()
        try:
            self.maybe_weekly()
        except Exception as e:
            self.st.event("error", f"weekly summary: {e}")
        if self.cfg.get("serial_checks") and not self.demo:
            threading.Thread(target=self.poll_serial_checks, daemon=True).start()
        try:
            self.track_night()
        except Exception as e:
            self.st.event("error", f"show tracking: {e}")
        first = first_run
        self.st.updated = now()
        if first:
            self.st.event("system", f"Show Control started, watching {len(self.st.controllers)} "
                                    f"controllers and {len(self.st.devices)} devices")
        self.engine.evaluate()
        if self.ha.enabled and not self.demo and now() - self.last_publish >= float(self.cfg.get("publish_seconds", 30)):
            self.last_publish = now()
            threading.Thread(target=self.publish_to_ha, daemon=True).start()
        self.maybe_push_relay()

    def push_relay(self, force=False):
        """Send the widget feed to the Cloudflare Worker relay (if set up). Pushes every 2 minutes
        during the show, every 10 minutes otherwise, and right away when the problem list changes
        (this keeps well inside Cloudflare's free tier)."""
        rc = self.cfg.get("cloud_relay") or {}
        url, key = (rc.get("url") or "").rstrip("/"), rc.get("push_key") or ""
        if not url or not key:
            return
        try:
            feed = widget_feed(self.st.snapshot(), self.cfg)
            feed.pop("devices", None); feed.pop("device_kinds", None)
            http_json(f"{url}/push", method="POST", body=feed,
                      headers={"Authorization": f"Bearer {key}"}, timeout=10)
            if not self.relay_ok:
                self.st.event("system", "Sending status to your Cloudflare relay")
            self.relay_ok = True
        except Exception as e:
            if self.relay_ok is not False:
                self.st.event("system", f"Couldn't reach the Cloudflare relay: {e}")
            self.relay_ok = False

    def maybe_push_relay(self):
        rc = self.cfg.get("cloud_relay") or {}
        if not rc.get("url") or not rc.get("push_key") or self.demo:
            return
        t = now()
        playing = self.show_running()
        every = float(rc.get("show_seconds", 120) if playing else rc.get("idle_seconds", 600))
        sig = (playing, tuple(summarize(self.st.snapshot())["problems"]))
        if sig != self.relay_sig or t - self.last_relay >= every:
            self.relay_sig = sig
            self.last_relay = t
            threading.Thread(target=self.push_relay, daemon=True).start()

    def publish_to_ha(self):
        """Mirror the widget feed into a Home Assistant sensor, so the phone widget (and HA's own
        cards) can read it from anywhere Home Assistant is reachable."""
        try:
            feed = widget_feed(self.st.snapshot(), self.cfg)
            state = feed.get("status") or "unknown"
            attrs = dict(feed, friendly_name="Show Control", icon="mdi:pine-tree")
            attrs.pop("devices", None); attrs.pop("device_kinds", None)
            self.ha.set_state(self.cfg.get("ha_sensor", "sensor.show_control"), state, attrs)
            rt = self.st.rf_today if (self.st.rf_today or {}).get("day") == self.show_day() else None
            self.ha.set_state("sensor.show_control_requests_today", (rt or {}).get("picks", 0),
                              {"friendly_name": "Remote Falcon requests today", "icon": "mdi:account-music",
                               "unit_of_measurement": "requests", "state_class": "total_increasing",
                               "top_song": (rt or {}).get("top"), "top_count": (rt or {}).get("top_count"),
                               "songs": (rt or {}).get("songs", {}), "day": self.show_day()})
            wk = self.st.week or {}
            self.ha.set_state("sensor.show_control_week", wk.get("shows", 0),
                              {"friendly_name": "Light show: last 7 days", "icon": "mdi:calendar-star",
                               "unit_of_measurement": "shows", **{k: v for k, v in wk.items() if k != "nights"},
                               "summary": self.week_text(wk) if wk else ""})
            if not self.published_ok:
                self.published_ok = True
                self.st.event("system", "Publishing status to Home Assistant as sensor.show_control")
        except Exception as e:
            if self.published_ok is not False:
                self.st.event("system", f"Couldn't publish status to Home Assistant: {e}")
            self.published_ok = False

    def run(self):
        while True:
            try:
                if self.demo:
                    self.demo.step()
                self.tick()
            except Exception:
                traceback.print_exc()
            self.wake.wait(self.interval)
            self.wake.clear()


# --------------------------------------------------------------------------
# Demo mode: a pretend show so you can try the dashboard and rules
# --------------------------------------------------------------------------

class Demo:
    def __init__(self, cfg):
        self.cfg = cfg
        self.status = "playing"
        self.playlist = "Main Show"
        self.seqs = ["Carol of the Bells.fseq", "Wizards in Winter.fseq", "Mad Russian.fseq",
                     "Feliz Navidad.fseq"]
        self.seq_i = 0
        self.remaining = 180
        self.ctrl = {c["name"]: True for c in cfg.get("controllers", [])}
        self.dev = {}
        for d in cfg.get("devices", []):
            k = d.get("kind")
            self.dev[d["name"]] = {"garage": "closed", "light": "on", "power": "on",
                                   "sensor": "21"}.get(k, "on")
        self.temp = 48.0

    def step(self):
        if self.status == "playing":
            self.remaining -= 10
            if self.remaining <= 0:
                self.seq_i = (self.seq_i + 1) % len(self.seqs)
                self.remaining = random.randint(150, 260)
        self.temp = max(40, min(80, self.temp + random.uniform(-1.5, 1.6)))
        if self.ctrl and random.random() < 0.08:
            name = random.choice(list(self.ctrl))
            self.ctrl[name] = not self.ctrl[name]
        elif self.ctrl and random.random() < 0.3:
            for n in self.ctrl:
                self.ctrl[n] = True
        if random.random() < 0.05:
            for n, d in self.dev.items():
                if d in ("open", "closed"):
                    self.dev[n] = "open" if d == "closed" else "closed"

    def fpp(self):
        m, s = divmod(max(0, self.remaining), 60)
        playing = self.status == "playing"
        return {"online": True, "status": self.status,
                "playlist": self.playlist if playing else "",
                "sequence": self.seqs[self.seq_i] if playing else "",
                "song": "", "time_remaining": f"{m:02d}:{s:02d}" if playing else "",
                "sensors": {"Temp 1": self.temp + 0.123456, "Temp 2": self.temp - 3.98765,
                            "V1": 12.04871, "V2": 11.98312, "CPU": self.temp + 6.3333},
                "sensor_types": {"Temp 1": "Temperature", "Temp 2": "Temperature",
                                 "V1": "Voltage", "V2": "Voltage", "CPU": "Temperature"},
                "mode": "player",
                "next_playlist": "Main Show", "next_start": "Tomorrow @ 17:00", "volume": 70,
                "next_start_ts": now() + 3720, "scheduled_end_ts": now() + 11400}

    def controller(self, name):
        ok = self.ctrl.get(name, True)
        return (ok, "ok" if ok else random.choice(["offline", "unresponsive"]))

    def soft_reboot(self, name):
        if random.random() < 0.5:
            self.ctrl[name] = True
        return True

    def device(self, name):
        return self.dev.get(name)

    def set_device(self, name, value):
        self.dev[name] = {"close": "closed"}.get(value, value)

    def all_states(self):
        out = [{"entity_id": "switch." + "_".join(tokens(n)), "state": "on",
                "attributes": {"friendly_name": n}} for n in self.ctrl]
        out += [{"entity_id": "switch." + "_".join(tokens(n)) + "_led", "state": "on",
                 "attributes": {"friendly_name": n + " LED"}} for n in self.ctrl]
        out += [{"entity_id": "camera.front_yard", "state": "streaming", "attributes": {"friendly_name": "Front Yard"}},
                {"entity_id": "camera.post_camera", "state": "streaming", "attributes": {"friendly_name": "Post Camera"}}]
        out += [{"entity_id": "switch." + "_".join(tokens(d.get("match") if isinstance(d.get("match"), str) else d["name"])),
                 "state": "on", "attributes": {"friendly_name": d["name"]}}
                for d in self.cfg.get("devices", []) if d.get("match")]
        return out

    def ha_call(self, service, entity):
        if service == "switch.turn_on":
            for n in self.ctrl:
                if entity == "switch." + "_".join(tokens(n)):
                    self.ctrl[n] = True

    def command(self, cmd, args):
        c = norm(cmd)
        if c.startswith("stop"):
            self.status = "idle"
        elif c.startswith("start playlist"):
            self.status = "playing"
            self.playlist = args[0] if args else self.playlist
            self.remaining = 200


# --------------------------------------------------------------------------
# Web server: dashboard, widget, JSON API
# --------------------------------------------------------------------------

def make_handler(st, mon, cfg):
    password = cfg.get("dashboard_password", "")

    class H(BaseHTTPRequestHandler):
        server_version = "ShowControl/" + VERSION

        def log_message(self, *a):
            pass

        def authed(self):
            if not password:
                return True
            q = urllib.parse.parse_qs(urllib.parse.urlparse(self.path).query)
            if q.get("key", [""])[0] == password:
                return True
            hdr = self.headers.get("Authorization", "")
            if hdr.startswith("Basic "):
                try:
                    _, pw = base64.b64decode(hdr[6:]).decode().split(":", 1)
                    return pw == password
                except Exception:
                    return False
            return False

        def send(self, code, body, ctype="application/json"):
            if isinstance(body, (dict, list)):
                body = json.dumps(body)
            data = body.encode() if isinstance(body, str) else body
            self.send_response(code)
            self.send_header("Content-Type", ctype + "; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)

        def deny(self):
            self.send_response(401)
            self.send_header("WWW-Authenticate", 'Basic realm="Show Control"')
            self.end_headers()

        def do_GET(self):
            if not self.authed():
                return self.deny()
            path = urllib.parse.urlparse(self.path).path
            if path in ("/", "/index.html"):
                return self.send(200, DASHBOARD_HTML, "text/html")
            if path == "/widget":
                return self.send(200, WIDGET_HTML, "text/html")
            if path == "/manifest.json":
                return self.send(200, MANIFEST, "application/manifest+json")
            if path == "/icon.svg":
                return self.send(200, ICON_SVG, "image/svg+xml")
            if path == "/logo.png":
                try:
                    with open(os.path.join(HERE, "show-logo.png"), "rb") as fh:
                        return self.send(200, fh.read(), "image/png")
                except OSError:
                    return self.send(200, ICON_SVG, "image/svg+xml")
            if path == "/api/status":
                snap = st.snapshot()
                snap["summary"] = summarize(snap)
                snap["show_name"] = cfg.get("show_name", "Lights In The Canyon")
                snap["quick_playlists"] = cfg.get("quick_playlists", [])
                lu = str(cfg.get("listen_url") or "https://player.pulsemesh.io").strip()
                snap["listen_url"] = lu if lu.startswith(("https://", "http://")) else ""
                # FPPMon has no published app link: default to its App Store page (which has an Open
                # button); a Shortcuts link like shortcuts://run-shortcut?name=FPPMon opens it in one tap
                store = "https://apps.apple.com/app/id6445864655"
                fu = str(cfg.get("fppmon_url") or "").strip().strip("`'\"\u201c\u201d\u2018\u2019 ").replace(" ", "%20")
                if fu.lower().startswith("shortcuts://"):
                    fu = "shortcuts://" + fu[len("shortcuts://"):]
                # never hide the button: anything that isn't a usable link falls back to the App Store page
                snap["fppmon_url"] = fu if fu.lower().startswith(("https://", "http://", "shortcuts://", "fppmon://")) else store
                return self.send(200, snap)
            if path.startswith("/api/camera/") or path.startswith("/api/camera-stream/"):
                return self.camera(path)
            if path in ("/api/check/pre", "/api/check/post"):
                return self.run_check(path)
            if path == "/api/requests":
                q = urllib.parse.parse_qs(urllib.parse.urlparse(self.path).query)
                today = mon.show_day()
                start, end = q.get("from", [today])[0], q.get("to", [today])[0]
                try:
                    dt.date.fromisoformat(start); dt.date.fromisoformat(end)
                except ValueError:
                    return self.send(400, {"error": "dates must be YYYY-MM-DD"})
                if start > end:
                    start, end = end, start
                return self.send(200, mon.requests_between(start, end))
            if path == "/api/widget":
                snap = st.snapshot()
                return self.send(200, widget_feed(snap, cfg))
            return self.send(404, {"error": "not found"})

        def run_check(self, path):
            # Called by an FPP "URL" command (GET or POST), e.g. at the start of the playlist
            which = "pre" if path.endswith("/pre") else "post"
            if which == "pre":
                mon.mark_done("pre_show")
                if mon.night is not None:
                    mon.night["checked"] = True
                st.event("check", "Pre-show check requested by FPP")
                delay = float(mon.night_cfg.get("pre_show_command_delay_seconds", 0))
                def go():
                    if delay:
                        time.sleep(delay)
                    mon.pre_show_check()
                threading.Thread(target=go, daemon=True).start()
            else:
                mon.mark_done("post_show")
                mon.post_due = None
                st.event("check", "Post-show check requested by FPP")
                threading.Thread(target=mon.post_show_check, daemon=True).start()
            return self.send(200, {"ok": True, "check": which})

        def camera(self, path):
            live = path.startswith("/api/camera-stream/")
            entity = urllib.parse.unquote(path.rsplit("/", 1)[-1])
            if entity not in {c["entity"] for c in st.cameras}:
                return self.send(404, {"error": "unknown camera"})
            if mon.demo:
                t = dt.datetime.now().strftime("%H:%M:%S")
                hue = sum(map(ord, entity)) % 360
                svg = (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 640 360">'
                       f'<defs><linearGradient id="g" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="hsl({hue},40%,22%)"/>'
                       f'<stop offset="1" stop-color="#05070d"/></linearGradient></defs><rect width="640" height="360" fill="url(#g)"/>'
                       f'<text x="20" y="40" fill="#fff" font-family="sans-serif" font-size="18">{entity} · demo · {t}</text></svg>')
                return self.send(200, svg, "image/svg+xml")
            try:
                if not live:
                    data, ctype = mon.ha.camera_image(entity)
                    self.send_response(200)
                    self.send_header("Content-Type", ctype)
                    self.send_header("Cache-Control", "no-store")
                    self.send_header("Content-Length", str(len(data)))
                    self.end_headers()
                    self.wfile.write(data)
                    return
                up = mon.ha.camera_stream(entity)
                self.send_response(200)
                self.send_header("Content-Type", up.headers.get("Content-Type", "multipart/x-mixed-replace"))
                self.send_header("Cache-Control", "no-store")
                self.end_headers()
                stop = now() + 600   # cap a live view at 10 minutes
                try:
                    while now() < stop:
                        chunk = up.read1(16384) if hasattr(up, "read1") else up.read(16384)
                        if not chunk:
                            break
                        self.wfile.write(chunk)
                finally:
                    up.close()
            except (BrokenPipeError, ConnectionResetError):
                pass
            except Exception as e:
                try:
                    self.send(502, {"error": f"camera: {e}"})
                except Exception:
                    pass

        def do_POST(self):
            if not self.authed():
                return self.deny()
            path = urllib.parse.urlparse(self.path).path
            n = int(self.headers.get("Content-Length") or 0)
            if path in ("/api/check/pre", "/api/check/post"):
                self.rfile.read(n)
                return self.run_check(path)
            try:
                body = json.loads(self.rfile.read(n) or b"{}")
            except ValueError:
                return self.send(400, {"error": "bad json"})
            try:
                if path == "/api/device":
                    mon.actions.set_device(body["name"], body["set"])
                    st.event("manual", f"{body['name']} -> {body['set']} (from dashboard)")
                elif path == "/api/fpp":
                    cmd, args = body["command"], body.get("args", [])
                    if mon.demo:
                        mon.demo.command(cmd, args)
                    else:
                        mon.fpp.command(cmd, args)
                    st.event("manual", f"FPP '{cmd}' {args or ''} (from dashboard)".strip())
                elif path == "/api/rule":
                    if not mon.engine.set_enabled(body["name"], bool(body["enabled"])):
                        return self.send(404, {"error": "no such rule"})
                    st.event("manual", f"Rule '{body['name']}' "
                                       f"{'enabled' if body['enabled'] else 'paused'}")
                elif path == "/api/link":
                    name, ent = body["name"], (body.get("entity") or "").strip()
                    known = {d["name"] for d in mon.cfg.get("devices", [])} | {c["name"] for c in mon.controller_list()}
                    if name not in known:
                        return self.send(404, {"error": "no such device"})
                    if ent and not ent.startswith("switch."):
                        return self.send(400, {"error": "pick a switch"})
                    links = dict(mon.done.get("links") or {})
                    if ent:
                        links[name] = ent
                    else:
                        links.pop(name, None)
                        mon.dev_entity.pop(name, None)
                    mon.mark_done("links", links)
                    mon.match_plugs(force=True)
                    st.event("plug", f"{name} linked to {ent} (from dashboard)" if ent else f"{name} back to automatic plug matching")
                elif path == "/api/power-cycle":
                    name = body["name"]
                    if not mon.plugs.get(name):
                        return self.send(400, {"error": f"No plug found for {name}"})
                    threading.Thread(target=mon.power_cycle, args=(name, "dashboard"),
                                     daemon=True).start()
                elif path == "/api/reboot":
                    name = body["name"]
                    if not mon.soft_reboot(name):
                        return self.send(400, {"error": f"Couldn't reach FPP on {name} to reboot it"})
                    st.event("power", f"Asked {name} to reboot itself (from dashboard)")
                elif path == "/api/test-notify":
                    mon.actions.notify("Test notification from Show Control")
                else:
                    return self.send(404, {"error": "not found"})
            except Exception as e:
                return self.send(500, {"error": str(e)})
            mon.wake.set()  # refresh right away
            time.sleep(0.3)
            return self.send(200, {"ok": True})

    return H


def summarize(snap):
    ctrls = snap["controllers"]
    up = sum(1 for c in ctrls.values() if c["online"])
    problems = []
    if not snap["fpp"].get("online"):
        problems.append("FPP offline")
    down = [n for n, c in ctrls.items() if not c["online"]]
    if down:
        problems.append(f"{len(down)} controller{'s' if len(down) > 1 else ''} offline")
    smoke = [n for n, d in snap["devices"].items() if d.get("kind") == "smoke" and norm(d.get("state")) == "smoke"]
    for n in smoke:
        problems.insert(0, f"SMOKE: {n}")
    for n, d in snap["devices"].items():
        if d.get("kind") == "garage" and norm(d.get("state")) in ("open", "opening"):
            problems.append(f"{n} open")
        if d.get("kind") == "door" and "front door" in n.lower() and norm(d.get("state")) == "open":
            problems.append(f"{n} open")
        if not d.get("online"):
            problems.append(f"{n} {'not found' if d.get('state') == 'not found' else 'unreachable'}")
        elif d.get("group") == "Show gear" and norm(d.get("state")) == "off" and not d.get("lead_in_wait"):
            problems.append(f"{n} off")
    return {"controllers_up": up, "controllers_total": len(ctrls), "problems": problems,
            "level": "bad" if (down or smoke or not snap["fpp"].get("online")) else
                     ("warn" if problems else "ok")}


def hottest_temp(fpp):
    temps = []
    for k, v in (fpp.get("sensors") or {}).items():
        typ = norm((fpp.get("sensor_types") or {}).get(k))
        if "temp" in k.lower() or typ.startswith("temp"):
            try:
                temps.append(float(v))
            except (TypeError, ValueError):
                pass
    return round(max(temps), 1) if temps else None


def _num(v):
    try:
        return float(v)
    except (TypeError, ValueError):
        return None


def widget_feed(snap, cfg):
    """Compact JSON for phone widgets (Scriptable, Home Assistant, etc.)."""
    s = summarize(snap)
    f = snap["fpp"]
    return {
        "show": cfg.get("show_name", "Lights In The Canyon"),
        "level": s["level"],
        "headline": ("Show playing" if f.get("status") == "playing" else
                     "FPP offline" if not f.get("online") else f"Show {f.get('status')}"),
        "now_playing": (f.get("sequence") or "").rsplit(".", 1)[0],
        "playlist": f.get("playlist"),
        "time_remaining": f.get("time_remaining"),
        "controllers": f"{s['controllers_up']}/{s['controllers_total']}",
        "controllers_down": [n for n, c in snap["controllers"].items() if not c["online"]],
        "devices": {n: d["state"] for n, d in snap["devices"].items()},
        "gear_on": sum(1 for d in snap["devices"].values()
                       if d.get("group") == "Show gear" and d.get("online") and norm(d.get("state")) == "on"),
        "gear_total": sum(1 for d in snap["devices"].values()
                          if d.get("group") == "Show gear" and d.get("state") != "not found"),
        "gear_off": [n for n, d in snap["devices"].items() if d.get("group") == "Show gear"
                     and d.get("state") != "not found" and not d.get("lead_in_wait")
                     and (not d.get("online") or norm(d.get("state")) != "on")],
        "garage": next((d["state"] for d in snap["devices"].values() if d.get("kind") == "garage"), None),
        "front_door": next((d["state"] for n, d in snap["devices"].items()
                            if d.get("kind") == "door" and "front door" in n.lower()), None),
        "smoke": next((d["state"] for d in snap["devices"].values() if d.get("kind") == "smoke"), None),
        "weather": ({"temp": ((snap.get("weather") or {}).get("now") or {}).get("temp"),
                     "unit": (snap.get("weather") or {}).get("unit", "°"),
                     "cond": ((snap.get("weather") or {}).get("now") or {}).get("cond"),
                     "issues": (snap.get("weather") or {}).get("issues", [])}
                    if snap.get("weather") else None),
        "hottest": hottest_temp(snap["fpp"]),
        "device_kinds": {n: d["kind"] for n, d in snap["devices"].items()},
        "problems": s["problems"],
        "updated": snap["updated"],
        "status": ("offline" if not f.get("online") else norm(f.get("status")) or "idle"),
        "progress": (round(f["seconds_played"] / (f["seconds_played"] + f["seconds_remaining"]), 3)
                     if f.get("seconds_played") is not None and f.get("seconds_remaining") is not None
                     and (f["seconds_played"] + f["seconds_remaining"]) > 0 else None),
        "seconds_remaining": f.get("seconds_remaining"),
        "next_playlist": f.get("next_playlist", ""),
        "next_start_ts": f.get("next_start_ts"),
        "scheduled_end_ts": f.get("scheduled_end_ts") if f.get("status") == "playing" else None,
        "next_start": f.get("next_start", ""),
        "ctrls": [{"name": n, "up": bool(c.get("online")),
                   "warn": bool(c.get("online") and (c.get("serial_problem") or c.get("health") == "unresponsive"))}
                  for n, c in snap["controllers"].items()],
        "requests_today": (snap.get("rf_today") or {}).get("picks", 0) if snap.get("rf_today") or snap.get("rf_ok") else None,
        "top_request": (snap.get("rf_today") or {}).get("top"),
        "lights_on": sum(1 for d in snap["devices"].values() if d.get("group") == "Lights" and norm(d.get("state")) == "on"),
        "lights_total": sum(1 for d in snap["devices"].values() if d.get("group") == "Lights" and d.get("state") != "not found"),
        "last_night": (lambda n: {"day": n.get("day"), "clean": n.get("clean"), "songs": n.get("songs"),
                                  "duration": n.get("duration"),
                                  "line": next((l for l in (n.get("lines") or [])[1:] if not l.startswith(("All controllers", "Still offline"))), "")}
                       )(snap["nights"][0]) if snap.get("nights") and snap["nights"][0].get("lines") else None,
    }


MANIFEST = json.dumps({
    "name": "Show Control", "short_name": "Show", "start_url": "./", "display": "standalone",
    "background_color": "#0b1220", "theme_color": "#0b1220",
    "icons": [{"src": "icon.svg", "sizes": "any", "type": "image/svg+xml"}],
})

ICON_SVG = """<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 100 100">
<rect width="100" height="100" rx="22" fill="#0b1220"/>
<path d="M50 14 L78 70 H22 Z" fill="#1f9d55"/><rect x="45" y="70" width="10" height="12" fill="#8a5a2b"/>
<circle cx="50" cy="14" r="6" fill="#ffd34d"/><circle cx="40" cy="46" r="4" fill="#ff4d4d"/>
<circle cx="60" cy="56" r="4" fill="#4dc3ff"/><circle cx="52" cy="36" r="3.5" fill="#ffd34d"/></svg>"""


def load_asset(name):
    with open(os.path.join(HERE, name), encoding="utf-8") as fh:
        return fh.read()


DASHBOARD_HTML = ""
WIDGET_HTML = ""


def main():
    global DASHBOARD_HTML, WIDGET_HTML
    ap = argparse.ArgumentParser(description="Show Control for FPP light shows")
    ap.add_argument("--config", default=os.environ.get("SHOW_CONTROL_CONFIG",
                                                       os.path.join(HERE, "config.json")))
    ap.add_argument("--demo", action="store_true", help="run with a pretend show")
    ap.add_argument("--port", type=int)
    ap.add_argument("--check", action="store_true", help="validate config and exit")
    args = ap.parse_args()

    cfg_path = args.config
    if args.demo and not os.path.exists(cfg_path):
        cfg_path = os.path.join(HERE, "config.example.json")
    if not os.path.exists(cfg_path):
        sys.exit(f"No config found at {cfg_path}. Copy config.example.json to config.json "
                 f"and fill it in, or try --demo.")
    with open(cfg_path, encoding="utf-8") as fh:
        cfg = json.load(fh)
    cfg["_state_path"] = os.path.join(os.path.dirname(os.path.abspath(cfg_path)), ".show-night-state.json")
    # Running as a Home Assistant add-on: secrets come from the add-on's Configuration tab
    opts_path = os.environ.get("SHOW_CONTROL_OPTIONS", "/data/options.json")
    if os.path.exists(opts_path):
        try:
            with open(opts_path, encoding="utf-8") as fh:
                opts = json.load(fh)
            if opts.get("relay_url") and opts.get("relay_push_key"):
                cfg.setdefault("cloud_relay", {})
                cfg["cloud_relay"]["url"] = opts["relay_url"].strip()
                cfg["cloud_relay"]["push_key"] = opts["relay_push_key"].strip()
            if (opts.get("listen_url") or "").strip():
                cfg["listen_url"] = opts["listen_url"].strip()
            if (opts.get("fppmon_url") or "").strip():
                cfg["fppmon_url"] = opts["fppmon_url"].strip()
            if opts.get("remote_falcon_access_token"):
                cfg.setdefault("remote_falcon", {})
                cfg["remote_falcon"]["access_token"] = opts["remote_falcon_access_token"].strip()
                cfg["remote_falcon"]["secret_key"] = (opts.get("remote_falcon_secret_key") or "").strip()
        except Exception as e:
            print(f"Couldn't read add-on options: {e}")

    # validate rules up front so typos show at startup, not at 8pm on show night
    st_probe = ShowState()
    for r in cfg.get("rules", []):
        for key in ("when", "only_if"):
            try:
                check(r.get(key), st_probe, {})
            except ValueError as e:
                sys.exit(f"Rule '{r.get('name')}' has a bad '{key}': {e}")
            except Exception:
                pass
    if args.check:
        print(f"Config OK: {len(cfg.get('controllers', []))} controllers, "
              f"{len(cfg.get('devices', []))} devices, {len(cfg.get('rules', []))} rules")
        return

    DASHBOARD_HTML = load_asset("dashboard.html")
    WIDGET_HTML = load_asset("widget.html")

    st = ShowState()
    demo = Demo(cfg) if args.demo else None
    if demo and "notify" in cfg:
        cfg = dict(cfg, notify={})  # don't send real notifications in demo mode
    mon = Monitor(cfg, st, demo)
    threading.Thread(target=mon.run, daemon=True).start()

    port = args.port or int(cfg.get("port", 8088))
    srv = ThreadingHTTPServer(("0.0.0.0", port), make_handler(st, mon, cfg))
    log(f"Show Control {VERSION} {'(DEMO) ' if demo else ''}on http://0.0.0.0:{port}")
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
