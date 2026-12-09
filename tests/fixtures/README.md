# Fixtures

The `.ndjson` exports are copied from Tenet's test fixtures (github.com/keithadler/tenet, `tests/fixtures`), which say how each was made, except `quot.ndjson`, `syntax.ndjson`, `gate.ndjson`, `lenapp.ndjson`, `tree.ndjson`, `mutual.ndjson`, `strings.ndjson`, `axioms.ndjson`, `quotthm.ndjson`, `choice.ndjson`, `rest.ndjson` and `bridges.ndjson`, `int.ndjson`, `gaps.ndjson`, `autoparam.ndjson`, `headline2.ndjson`, `headline3.ndjson`, made here with [leanout](https://github.com/keithadler/leanout):

| Export | Lean | Format |
|---|---|---|
| `Nat.add_succ.ndjson` | 4.34.0-rc2 | lean4export 3.1.0 |
| `Nat.add_succ.v3.0.ndjson` | 4.27.0-rc1 | lean4export 3.0.0 |
| `eta437.ndjson` | 4.37.0-rc1 | lean4export 3.1.0 |
| `acc436.ndjson` | 4.36.0 | lean4export 3.1.0 |
| `quot.ndjson` | 4.36.0 | leanout (`leanout Init -- Quot.sound`): the quotient block, Eq and Quot.sound |
| `gate.ndjson` | 4.36.0 | `Gate.lean` (here), compiled with `lean -o Gate.olean Gate.lean` and exported with `leanout Gate -- two_add_two`: the milestone 2 gate theorem `2 + 2 = 4` and its 22 dependencies |
| `lenapp.ndjson` | 4.36.0 | leanout (`leanout Init -- List.length_append`): `List.length_append` and its 59 dependencies, 12 of them theorems |
| `tree.ndjson` | 4.36.0 | `Tree.lean` (here), compiled with `lean -o Tree.olean Tree.lean` and exported with `leanout Tree -- Tree.rec`: a binary tree, whose `node` has two recursive fields |
| `strings.ndjson` | 4.36.0 | leanout (`leanout Init -- Lean.origin String.instInhabited instToStringBool`): definitions with string literals, and `String.ofList`, `Char.ofNat` and what they use |
| `axioms.ndjson` | 4.36.0 | leanout (`leanout Init -- Quot.lift Quot.ind propext Classical.choice Classical.choose Classical.propDecidable`): the quotient block, Init's two axioms, and definitions that use choice |
| `quotthm.ndjson` | 4.36.0 | leanout (`leanout Init -- Quot.inductionOn Quot.exists_rep Quot.liftBeta Quot.indBeta Quot.liftOn`): theorems about the quotient, for `tenet-zfc theorem` in the tower |
| `mutual.ndjson` | 4.36.0 | `Mutual.lean` (here), compiled with `lean -o Mutual.olean Mutual.lean` and exported with `leanout Mutual -- Tm.rec Args.rec Rose.rec Rose.rec_1`: a mutual block (`Tm`, `Args`) and a nested type (`Rose`, holding a `List (Rose α)`) |
| `syntax.ndjson` | 4.36.0 | leanout (`leanout Init -- Lean.Syntax`): the nested inductive `Lean.Syntax` (it holds an `Array Syntax`) with its 272 dependencies; the same file as Tenet's `tests/fixtures/nested/Lean.Syntax.ndjson` |
| `setvars.ndjson` | 4.36.0 | leanout (`leanout Init -- Lean.Grind.Config.casesOn Lean.Meta.Simp.Config.zeta`): two definitions that need more set variables than set.mm's 26 letters |
| `natadd.ndjson` | 4.36.0 | leanout (`leanout Init -- Nat.add`): `Nat.add` with `Nat`, `Nat.below`, `Nat.brecOn` and its other dependencies, for `tenet-zfc nat-bridge` |
| `theorems.ndjson` | 4.36.0 | leanout (`leanout Init -- Nat.add_zero Nat.zero_add Nat.succ_add List.length_append`): the first theorems proved through the model, for `tenet-zfc theorem` |
| `library.ndjson` | 4.36.0 | leanout (`leanout Init -- Nat.add_zero Nat.zero_add Nat.succ_add Nat.add_succ Nat.add_one Nat.succ_eq_add_one Nat.add_comm Nat.add_assoc Nat.add_left_comm Nat.add_right_comm Nat.succ_ne_zero Nat.mul_zero Nat.mul_succ Nat.zero_mul Nat.pred_succ Nat.pred_zero Nat.sub_zero Nat.succ_sub_succ Nat.le_refl List.length_nil List.length_cons List.append_nil List.nil_append List.cons_append List.append_assoc List.length_append List.map_nil List.map_cons List.length_map List.reverse_nil`): the starter library of theorems through the model (docs/milestone3.md) |
| `bridges.ndjson` | 4.36.0 | `examples/Primes.lean`, compiled with `lean -o Primes.olean Primes.lean` and exported with `leanout Primes -- Headline.Prime Headline.infinitude_of_primes Nat.lt_succ_self Nat.le.intro Nat.sub_add_cancel Nat.dvd_mul_right Nat.dvd_refl`: the primes example's cone, for the subtraction, divisibility and `Prime` bridges (`nat-bridge`, docs/bridges.md) |
| `int.ndjson` | 4.36.0 | leanout (`leanout Init -- Int.subNatNat_of_le Int.subNatNat_of_lt Nat.succ_pred_eq_of_pos Nat.le.intro Nat.sub_add_cancel Nat.sub_eq_zero_of_le Nat.lt_succ_self Int.add_zero Int.zero_add Int.neg_neg Int.mul_one Int.add_comm Int.le_refl Int.lt_irrefl Int.instLTInt Int.instLEInt Int.instNegInt Int.instAdd Int.instSub instNatCastInt Int.lt Int.mul Int.neg`): `Int` and its operations, for the `Int` bridge (`nat-bridge`, docs/bridges.md) |
| `choice.ndjson` | 4.36.0 | `Choice.lean` (here), compiled with `lean -o Choice.olean Choice.lean` and exported with `leanout Choice -- choice_pick nonempty_decidable Classical.byContradiction Classical.not_not` (leanout 0562d84): theorems whose proofs go through `Classical.choice`, for `tenet-zfc theorem` with choice's well-ordering among the hypotheses |
| `gaps.ndjson` | 4.36.0 | `Gaps.lean` (here), compiled with `lean -o Gaps.olean Gaps.lean` and exported with `leanout Gaps -- nonneg_ofNat small_cases eta_fun eta_rel Int.ofNat_le` (leanout 0562d84, on a runner): induction on indexed propositions (`Int.NonNeg`, `Small`) and η for maps, for `tenet-zfc theorem` |
| `autoparam.ndjson` | 4.36.0 | `AutoParam.lean` (here), compiled with `lean -o AutoParam.olean AutoParam.lean` and exported with `leanout AutoParam -- AutoParam.mk_one AutoParam.val_pos AutoParam.rose_leaf AutoParam.Assoc.assoc AutoParam.Assoc.use` (leanout 0562d84, on a runner, run 46376543334): a structure field with a default proof (`autoParam`) and a proof field read back (`Assoc.assoc`), for `tenet-zfc theorem` in the tower and lowered; `rose_leaf` (a nested type's constructor) is refused, not proved (docs/mathlib.md) |
| `headline2.ndjson` | 4.36.0 | `Headline2.lean` (here), compiled with `lean -o Headline2.olean Headline2.lean` and exported with `leanout Headline2 -- Headline2.rel_em Headline2.prop_family Headline2.id_lt` (leanout 0562d84, on a runner, run 46479186216): `prop_family` for `tenet-zfc theorem --lowered` (a proposition-indexed family in a weak universe); `rel_em` and `id_lt` prove on main too |
| `headline3.ndjson` | 4.36.0 | `Headline3.lean` (here), compiled with `lean -o Headline3.olean Headline3.lean` and exported with `leanout Headline3 -- Headline3.funext_prop Headline3.countUp_eq` (leanout 0562d84, on a runner, run 46795755595): `funext_prop` for `tenet-zfc theorem` in the tower and lowered; `countUp_eq` (well-founded recursion) waits on `Acc.rec` (#48) |
| `eqrec.ndjson` | 4.36.0 | `EqRec.lean` (here), compiled with `lean -o EqRec.olean EqRec.lean` and exported with `leanout EqRec -- EqRec.cast_self EqRec.subst_self` (leanout 0562d84, on a runner, run 48351500987): `Eq.rec` at a motive into data, at `Eq.{2}` (`cast`) and `Eq.{1}` (`▸` on a `Fin`), for `tenet-zfc theorem`; both refused on `main` before the fix |
| `structeta.ndjson` | 4.36.0 | `StructEta.lean` (here), compiled with `lean -o StructEta.olean StructEta.lean` and exported with `leanout StructEta -- StructEta.ofFin_toFin StructEta.pair_eta` (leanout 0562d84, on a runner, run 48355108915): η for structures in a conversion (`BitVec.ofFin x.toFin` against `x`, `(p.1, p.2)` against `p`), for `tenet-zfc theorem`; both refused on `main` before the fix |
| `structiota.ndjson` | 4.36.0 | `StructIota.lean` (here), compiled with `lean -o StructIota.olean StructIota.lean` and exported with `leanout StructIota -- StructIota.rec_var StructIota.app_var StructIota.k_var` (leanout 0562d84, on a runner, run 48380404715): η for structures in iota (`BitVec.rec` on a variable, in a conversion and as a function's type) and K (`cast h a` with `h : α = α`), for `tenet-zfc theorem`; all three refused on `main` before the fix |
| `rest.ndjson` | 4.36.0 | leanout (`leanout Init -- Empty.elim Bind.mk Iff.intro HAdd.mk List.head? IO.Error.rec`): constants the Init-wide run refused before names were escaped and before the fixes of docs/milestone3.md's "The Init-wide run, again": a name with `?`, more than 20 class variables, a field whose type binds a variable, a proof field of a ∀-statement, `outParam` in the tower, and an empty type |
| `witness.ndjson` | 4.36.0 | cut from leanout's `Init` export by `scripts/subset-export … Equivalence.mk LawfulFunctor.mk LawfulApplicative.mk LawfulBEq.mk Std.IsPreorder.mk`: structures whose computation rules need the witness's variable renamed apart (Task B) |
| `simpconfig.ndjson` | 4.36.0 | cut the same way, `Lean.Meta.Simp.Config.mk`: a 32-field structure whose computation rule ran out of memory before `define` shared subproofs (Task B) |

Each `.trace.ndjson` was made from the export beside it by Tenet's main branch (commit `125fd3d` or later), which records checking-mode inference as `Check` and recalls earlier conclusions with `"of"`:

```bash
tenet check Nat.add_succ.ndjson --trace Nat.add_succ.trace.ndjson
```

Regenerate them when the trace format changes.

`Example.lean` has no committed export: it is the README's worked example, and CI's `run-example` job compiles, exports, traces, translates and verifies it from source with `tenet-zfc run tests/fixtures/Example.lean`.
