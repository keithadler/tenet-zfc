set -eo pipefail
mm="$RUNNER_TEMP/mm/setmm"
tz() { dotnet run --project src/TenetZfc.Cli -c Release -f net10.0 -- "$@"; }
tz library tests/fixtures/bigfuel.ndjson "$mm/set.mm" "$mm/natlib.mm" BigFuel.valid --budget 1800
grep -q '^ *lean-nat-litpow \$p' "$mm/natlib.mm" || { echo "no lean-nat-litpow in the library"; exit 1; }
if grep -q '^ *lean-nat-litdiv \$p' "$mm/natlib.mm"; then echo "the library already has lean-nat-litdiv"; exit 1; fi
tz theorem tests/fixtures/sparseland.ndjson "$mm/set.mm" "$mm/divlib.mm" SparseLand.shr --library "$mm/natlib.mm"
grep -q '^ *lean-thm-SparseLand.shr \$p' "$mm/divlib.mm" || { echo "no lean-thm-SparseLand.shr"; exit 1; }
grep -q '^\$\[ natlib.mm \$\]' "$mm/divlib.mm"
out=$(cd "$mm" && "$RUNNER_TEMP/mm/metamath" "read divlib.mm" "verify proof *" "exit")
echo "$out" | tail -2
if echo "$out" | grep -q '?Error'; then exit 1; fi
(cd "$mm" && python3 -I "$RUNNER_TEMP/mm/mmverify/mmverify.py" divlib.mm)
scripts/check-definitions java "$RUNNER_TEMP/mm/mmj2" "$mm/divlib.mm" --long-proofs-ok --all
# nat-bridge on that library cites its bridge lemmas. On main it wrote them again, and every checker refuses a
# label used twice (Mathlib's headline, whose library has them).
tz nat-bridge tests/fixtures/library.ndjson "$mm/natlib.mm" "$mm/bridgelib.mm" 2 Nat.mul_zero > "$RUNNER_TEMP/bridgelib.log"
grep -q '^ *lean-nn0-Nat.mul_zero \$p' "$mm/bridgelib.mm" || { echo "no lean-nn0-Nat.mul_zero"; exit 1; }
out=$(cd "$mm" && "$RUNNER_TEMP/mm/metamath" "read bridgelib.mm" "verify proof *" "exit")
echo "$out" | tail -2
if echo "$out" | grep -A1 '?Error'; then exit 1; fi
(cd "$mm" && python3 -I "$RUNNER_TEMP/mm/mmverify/mmverify.py" bridgelib.mm)
scripts/check-definitions java "$RUNNER_TEMP/mm/mmj2" "$mm/bridgelib.mm" --long-proofs-ok --all
rm -f "$mm/natlib.mm" "$mm/divlib.mm" "$mm/bridgelib.mm"
