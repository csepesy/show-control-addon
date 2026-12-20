#!/command/with-contenv bashio
# Keep /config/config.json in step with the config that ships with each update,
# unless it has been edited by hand (then leave it alone and keep the new one beside it).
CFG=/config/config.json
NEW=/app/default-config.json
MARK=/config/.shipped-config.sha
new_sha=$(sha1sum "$NEW" | cut -d' ' -f1)
if [ ! -f "$CFG" ]; then
  cp "$NEW" "$CFG"; echo "$new_sha" > "$MARK"
  bashio::log.info "Created $CFG"
else
  cur_sha=$(sha1sum "$CFG" | cut -d' ' -f1)
  last_sha=$(cat "$MARK" 2>/dev/null || echo none)
  if [ "$cur_sha" != "$new_sha" ]; then
    if [ "$last_sha" = "none" ] || [ "$cur_sha" = "$last_sha" ]; then
      cp "$CFG" /config/config.backup.json
      cp "$NEW" "$CFG"; echo "$new_sha" > "$MARK"
      bashio::log.info "Updated $CFG to the new version (old one saved as config.backup.json)"
    else
      cp "$NEW" /config/config.new.json
      bashio::log.warning "$CFG was edited by hand, so I left it. The new defaults are in config.new.json"
    fi
  else
    echo "$new_sha" > "$MARK"
  fi
fi
export SHOW_CONTROL_CONFIG=$CFG
bashio::log.info "Starting Show Control"
exec python3 /app/showcontrol.py
