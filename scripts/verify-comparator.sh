#!/usr/bin/env bash
set -euo pipefail

# Judge Solution against Challenge the way Palomar does: with the `lake
# comparator` bundled in `lean-toolchain` and its independent kernels
# (NanoDa and con-ron).
repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"

for required_command in lake lean python3; do
  if ! command -v "$required_command" >/dev/null 2>&1; then
    echo "error: $required_command is required to run lake comparator" >&2
    exit 1
  fi
done

sandbox_args=()
if ! command -v bwrap >/dev/null 2>&1; then
  echo "note: bwrap not found (e.g. macOS); running with --inadvisably-no-sandbox" >&2
  sandbox_args=(--inadvisably-no-sandbox)
fi

toolchain=$(tr -d '[:space:]' < lean-toolchain)
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
  if [ ! -x "$prefix/bin/$tool" ]; then
    echo "error: toolchain $toolchain does not bundle $tool" >&2
    echo "Palomar requires leanprover/lean4:v4.35.0-rc2 or later" >&2
    exit 1
  fi
done

config=$(mktemp "${TMPDIR:-/tmp}/palomar-comparator.XXXXXX")
trap 'rm -f "$config"' EXIT
python3 - comparator.json "$config" "$prefix" <<'PY'
import json
import pathlib
import sys

source, destination, prefix = sys.argv[1:]
config = json.loads(pathlib.Path(source).read_text(encoding="utf-8"))
if not isinstance(config, dict):
    raise SystemExit(f"error: {source} must contain one JSON object")
if "external_kernels" in config:
    raise SystemExit(f"error: {source}: external_kernels is not a submitter field")
config.pop("enable_nanoda", None)
config["external_kernels"] = {
    "nanoda": [f"{prefix}/bin/nanoda_bin"],
    "con-ron": [f"{prefix}/bin/con-ron"],
}
pathlib.Path(destination).write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
PY

lake exe cache get
lake comparator "${sandbox_args[@]}" --config "$config"
