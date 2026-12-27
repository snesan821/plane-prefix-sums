#!/usr/bin/env bash
# Use only prebuilt dependencies. Set PACKAGES to a matching .lake/packages.
set -euo pipefail
cd "$(dirname "$0")"
packages=${PACKAGES:-.lake/packages}
if [[ ! -d "$packages/mathlib/.lake/build/lib/lean/Mathlib" ]]; then
    echo "Set PACKAGES to an absolute .lake/packages path with precompiled Mathlib." >&2
    exit 1
fi
export LEAN_NUM_THREADS=1
bin=${LEAN_BIN:-$(dirname "$(command -v lean)")}
export PATH="$bin:$PATH"
nice -n 15 "$bin/lean" --version
mkdir -p .lake
build=$(mktemp -d .lake/check.XXXXXXXX)
export LEAN_PATH="$build"
for lib in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$lib"
done

# Linux reports resident size in KiB. Elsewhere the Lean heap limit still applies.
run_one() {
    local pid peak=0 rss
    nice -n 15 "$@" &
    pid=$!
    while kill -0 "$pid" 2>/dev/null; do
        if [[ -r "/proc/$pid/status" ]]; then
            rss=$(awk '/^VmRSS/ {print $2}' "/proc/$pid/status" 2>/dev/null || true)
            if (( ${rss:-0} > peak )); then peak=$rss; fi
            if (( peak > 6500000 )); then
                echo "Resident limit exceeded." >&2
                kill "$pid"
                break
            fi
        fi
        sleep 0.2
    done
    wait "$pid"
    if (( peak )); then echo "Peak sample: $peak KiB"; fi
}

modules=(Plane Region Angles Separate Gap Single Double Triple Tangent DiskFold
         Mixed MixedFold ExactPlane Printed UnitDrift Amplify Interpolate Witness Three)
for mod in "${modules[@]}"; do
    echo "Checking $mod"
    run_one "$bin/lean" -j1 -M4500 -DElab.async=false -o "$build/$mod.olean" "$mod.lean"
done
for mod in "${modules[@]}"; do
    run_one "$bin/leanchecker" -v "$mod"
done
echo "Compiled and replayed ${#modules[@]} modules. Output in $build"
