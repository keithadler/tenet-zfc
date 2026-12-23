mm="$RUNNER_TEMP/mm/setmm"
dotnet build src/TenetZfc.Cli -c Release -f net10.0 -v q
run() { dotnet src/TenetZfc.Cli/bin/Release/net10.0/tenet-zfc.dll theorem "tests/fixtures/$1.ndjson" "$mm/set.mm" "$mm/$2.mm" "${@:3}" --lowered; }
run sparseland sparselandzfc SparseLand.div15 SparseLand.mod15 SparseLand.shr SparseLand.land_lit > "$RUNNER_TEMP/sparselandzfc.full" 2>&1 & big=$!
run families familieszfc Families.ext Families.ext_fin Families.ext_lam Families.at_three Families.psigma Families.decidable Families.gcd Families.order | cut -c1-300 | tee "$RUNNER_TEMP/familieszfc.log"
run litarith litarithzfc UInt16.toUInt64_lt | cut -c1-300 | tee "$RUNNER_TEMP/litarithzfc.log"
wait $big || { cut -c1-300 "$RUNNER_TEMP/sparselandzfc.full" | tail -20; exit 1; }
cut -c1-300 "$RUNNER_TEMP/sparselandzfc.full" | tee "$RUNNER_TEMP/sparselandzfc.log"
if grep -hE 'refused|failed|Unhandled' "$RUNNER_TEMP"/{familieszfc,litarithzfc,sparselandzfc}.log; then exit 1; fi
run families allfamilies Families.all_families > "$RUNNER_TEMP/allfamilies.log" 2>&1 || true
grep -q 'Families.all_families: refused: no bound yet for the union body' "$RUNNER_TEMP/allfamilies.log" || { echo "all_families was not refused for its family"; cut -c1-300 "$RUNNER_TEMP/allfamilies.log"; exit 1; }
for e in familieszfc:8 litarithzfc:1 sparselandzfc:4; do
  f=${e%%:*}
  labels=$(grep -oE '^ *lean-zfc-[^ ]+ \$p' "$mm/$f.mm" | awk '{print $1}')
  [ "$(echo "$labels" | wc -l)" -eq "${e##*:}" ] || { echo "$f: expected ${e##*:} plain theorems:"; echo "$labels"; exit 1; }
  out=$(cd "$mm" && "$RUNNER_TEMP/mm/metamath" "read $f.mm" "verify proof *" "exit")
  echo "$out" | tail -2
  if echo "$out" | grep -q '?Error'; then exit 1; fi
  (cd "$mm" && python3 -I "$RUNNER_TEMP/mm/mmverify/mmverify.py" $f.mm)
  scripts/check-definitions java "$RUNNER_TEMP/mm/mmj2" "$mm/$f.mm" --long-proofs-ok
  scripts/check-axioms "$RUNNER_TEMP/mm/metamath" "$mm/$f.mm" $labels
  rm -f "$mm/$f.mm"
done
