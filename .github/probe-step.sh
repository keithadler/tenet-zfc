set -e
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
# An output and its library as one file, checked in two shares (headline-check.yml does this to Mathlib's
# headline). A lemma the output repeats is dropped, or refused if it says something else, and a broken proof
# fails its share and only that one.
scripts/standalone "$mm/divlib.mm" "$mm/natlib.mm" "$mm/alone.mm"
if grep -q 'natlib.mm' "$mm/alone.mm"; then echo "alone.mm still includes the library"; exit 1; fi
(cd "$mm" && python3 -I "$RUNNER_TEMP/mm/mmverify/mmverify.py" alone.mm)
shard() { (cd "$mm" && python3 -I "$GITHUB_WORKSPACE/scripts/metamath-shard" "$RUNNER_TEMP/mm/metamath" "$1" "$2" 2); }
shard alone.mm 0; shard alone.mm 1
python3 -I - "$mm" <<'PY'
import re, sys
d = sys.argv[1]; lib, out, alone = (open(f'{d}/{f}.mm').read() for f in ('natlib', 'divlib', 'alone'))
lemma = re.search(r'^ *lean-nat-litpow \$p.*?\$\.\n', lib, re.S | re.M).group(0)
open(f'{d}/again.mm', 'w').write(out + lemma)
open(f'{d}/other.mm', 'w').write(out + lemma.replace('|-', '|- -.', 1))
i = alone.index(' lean-thm-SparseLand.shr $p'); j = alone.index('$=', i); k = alone.index(')', j) + 1
while alone[k].isspace(): k += 1
open(f'{d}/broken.mm', 'w').write(alone[:k] + ('B' if alone[k] != 'B' else 'C') + alone[k + 1:])
PY
scripts/standalone "$mm/again.mm" "$mm/natlib.mm" "$mm/alone2.mm" | grep "(1 more are the library's too"
[ "$(grep -cE '^ *lean-nat-litpow \$p' "$mm/alone2.mm")" = 1 ] || { echo "lean-nat-litpow isn't there once"; exit 1; }
if scripts/standalone "$mm/other.mm" "$mm/natlib.mm" "$mm/alone2.mm"; then echo "a changed lemma was accepted"; exit 1; fi
failed=0; for i in 0 1; do shard broken.mm $i || failed=$((failed + 1)); done
[ $failed = 1 ] || { echo "$failed shares failed on one broken proof"; exit 1; }
rm -f "$mm"/{natlib,divlib,bridgelib,alone,alone2,again,other,broken}.mm
