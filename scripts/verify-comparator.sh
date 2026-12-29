#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
config=$(mktemp)
trap 'rm -f "$config"' EXIT

# Palomar keeps the submitted configuration independent of local executable paths.
python3 - "$config" "$(lean --print-prefix)" <<'PY'
import json
from pathlib import Path
import sys

output, prefix = map(Path, sys.argv[1:])
config = json.loads(Path("comparator.json").read_text())
config["external_kernels"] = {
    name: [str(prefix / "bin" / executable)]
    for name, executable in [("con-ron", "con-ron"), ("nanoda", "nanoda_bin")]
}
output.write_text(json.dumps(config))
PY

lake comparator --config "$config"
