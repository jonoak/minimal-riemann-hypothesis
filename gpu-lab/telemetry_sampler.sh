#!/bin/bash
# Samples rocm-smi every ~0.25 s into results/telemetry.jsonl (epoch, use%, power W, temp C, vram bytes).
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT=${1:-"$SCRIPT_DIR/results/telemetry.jsonl"}
STOP_FILE="${STOP_FILE:-$SCRIPT_DIR/results/.stop_telemetry}"
: > "$OUT"
while [ ! -f "$STOP_FILE" ]; do
  T=$(date +%s.%N)
  J=$(rocm-smi --showuse --showpower --showtemp --showmemuse --showmeminfo vram --json 2>/dev/null | tr -d '\n')
  echo "{\"t\":$T,\"smi\":$J}" >> "$OUT"
  sleep 0.2
done
