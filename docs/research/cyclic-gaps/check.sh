#!/bin/sh
set -eu

note_dir=$(cd "$1" && pwd)
topic_root=$(cd "$note_dir/../../.." && pwd)
target="$topic_root/lean/targets/proposition/Target.lean"
expected_digest=aa6ed03501778e41d6d257a8d4d44ca1bd9d1d10035e3c55b2d51acbbf083f79
actual_digest=$(LC_ALL=C shasum -a 256 "$target" | cut -d ' ' -f 1)
if [ "$actual_digest" != "$expected_digest" ]; then
    printf 'Unexpected frozen target digest %s\n' "$actual_digest" >&2
    exit 1
fi
verify_dir=$(mktemp -d)
trap 'rm -rf "$verify_dir"' EXIT
cp "$target" "$verify_dir/Target.lean"
for module in PrimeSquare Progressions Intervals CyclicGaps; do
    cp "$note_dir/$module.lean" "$verify_dir/$module.lean"
done
export LEAN_PATH="$verify_dir${LEAN_PATH:+:$LEAN_PATH}"
cd "$verify_dir"
for module in Target PrimeSquare Progressions Intervals CyclicGaps; do
    lean -j1 --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
leanchecker -v Target PrimeSquare Progressions Intervals CyclicGaps
