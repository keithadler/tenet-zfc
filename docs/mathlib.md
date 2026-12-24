# Mathlib through the model (measured)

The first run of mathlib through tenet-zfc's model: tasks2.md Task C step 6 and milestone 4's gate ("mathlib's `Nat` and `Int` files in plain ZFC"), and the way to a mathlib headline. Claimed in #78. Everything below ran on GitHub's free runners (`.github/workflows/mathlib-survey.yml`); nothing was built or run on a laptop.

## Setup

- **mathlib** at tag `v4.36.0` (`fc4f59e`), the release built with Lean 4.36.0, the pinned toolchain. `lake exe cache get` fetches its build in 69 s; `lake build --no-build Mathlib.Data.Nat.Prime.Infinite` then confirms nothing is left to build.
- **leanout** (`0562d84`) under mathlib's `lake env`. Each export takes seconds and at most 2.3 GB.
- **`--names FILE`**, new for `model-survey` and `theorem-all`: count only the constants a file list declares, while the export still carries everything they use. The list comes from `scripts/mathlib-names.lean`, which prints the constants declared in given modules; these are the roots `leanout --module` exports.

### What is exported

| Target | What | Export | Declared names | Definitions counted |
|---|---|---|---|---|
| **cone** | `Nat.exists_infinite_primes` (`Mathlib/Data/Nat/Prime/Infinite.lean`) and everything it uses | 11.5 MB, 19,145 names | (all of it) | 1,178 |
| **slice** | mathlib's `Nat` and `Int` basics: the 23 files named `Init`, `Basic`, `Defs` or `Notation` under `Mathlib/Data/Nat` and `Mathlib/Data/Int`, subfolders included | 63 MB, 75,785 names | 1,587 (1,568 in the export) | 313 |
| **gate** | every file under `Mathlib/Data/Nat` and `Mathlib/Data/Int`: 123 files, milestone 4's gate | 164 MB, 183,716 names | 4,752 (4,719 in the export) | 666 |
| **headline** | `examples/MathlibPrimes.lean`: mathlib's proof restated with `Headline.Prime` (below) | 11.5 MB, 19,174 names | (all of it) | 1,180 |

The slice's 23 files: `Int.{Basic, Init, Notation}`, `Int.Cast.{Basic, Defs}`, `Int.Fib.Basic`, `Int.Order.Basic`, `Nat.{Basic, Init, Notation}`, `Nat.Cast.{Basic, Defs}`, `Nat.Cast.Order.Basic`, `Nat.Choose.Basic`, `Nat.Digits.Defs`, `Nat.Factorial.Basic`, `Nat.Factorization.{Basic, Defs}`, `Nat.Fib.Basic`, `Nat.GCD.Basic`, `Nat.NthRoot.Defs`, `Nat.Prime.{Basic, Defs}` (all under `Mathlib.Data`). A declared name missing from the export is an unsafe or partial declaration, which leanout leaves out.

## Definitions: `model-survey` (run 46341741405)

`model-survey` translates each definition in a fresh model, together with everything it uses, in the tower, and reports the first refusal of each one that fails.

| Target | Translate with everything they use | Refused | Time | Max memory |
|---|---|---|---|---|
| cone | **1,173 of 1,178 (99.6%)** | 5 | 21 s | 0.8 GB |
| slice | **313 of 313 (100%)** | 0 | 17 s | 0.7 GB |
| gate | **662 of 666 (99.4%)** | 4 | 59 s | 2.3 GB |
| headline | 1,175 of 1,180 | 5 (the cone's) | 21 s | 0.8 GB |

All 9 refusals have one reason: **a definition too large for mmj2's definition check** (the 15,000-symbol limit that `Init`'s definitions also meet, docs/milestone3.md, "Init's definitions: the leftovers"):

| Where | Definition | Symbols |
|---|---|---|
| cone | `Std.Packages.PreorderOfLEArgs.decidableLT._autoParam` | 45,595 |
| cone | `Std.Packages.PreorderOfLEArgs.le_trans._autoParam` | 30,925 |
| cone | `Std.Packages.PreorderOfLEArgs.le_refl._autoParam` | 17,641 |
| cone | `Std.Packages.LinearOrderOfLEArgs.min_eq._autoParam` | 16,735 |
| cone | `Std.Packages.LinearOrderOfLEArgs.max_eq._autoParam` | 16,725 |
| gate | `Std.DTreeMap.Internal.Impl.balance.{0,0}` (3 definitions stop here) | 15,537 |
| gate | a tactic macro rule of `Mathlib/Data/Nat/Bitwise.lean` | 39,385 |

These are `Std`'s and a tactic's, not mathlib's arithmetic: the `_autoParam`s are the default-argument tactic scripts of two structures, stored as syntax. No mathlib definition about `Nat` or `Int` is refused for a reason of its own. In particular the algebraic hierarchy the cone goes through (`Monoid`, `CommMonoid`, `Units`, `IsUnit`, `Irreducible`, `Nat.Prime`, `Nat.minFac`, `Nat.factorial`) translates.

What this doesn't say: a definition that translates hasn't been emitted and checked by the three checkers; `define-all` does that, and a theorem needs the definitions' equations as well. That is the next measurement.

## Theorems: a `theorem-all` sample (run 46347417395)

`theorem-all`, one process per 10-theorem chunk, two at a time, 120 s per theorem, citing Init's lemma library built on `main` (run 46339400062, 2,198 lemmas), in the tower; every chunk checked by metamath-exe, mmverify.py and mmj2's `definitionCheck`. The code is this branch at the time of the run: the `autoParam` typing fix, not yet the conversion fix or the proof-field fix below. 21 jobs; the run took 4 h 6 min from start to totals.

| Target | Sampled | Proved and checked | Refused | Over 120 s | Error | Crashed |
|---|---|---|---|---|---|---|
| cone | all 1,586 | **808 (50.9%)** | 208 | 206 | 248 | 116 |
| slice | every 5th: 248 of ~1,240 | **39 (15.7%)** | 101 | 34 | 60 | 14 |
| gate | every 10th: 404 of ~4,040 | **55 (13.6%)** | 188 | 60 | 85 | 16 |

All 225 chunks passed all three checkers; no checker rejected anything. The cone is mostly core Lean (`Nat`, `Int`, `List` lemmas the proof reaches), so it proves at Init's rate; the slice and the gate are mathlib's own `Nat` and `Int` lemmas, and prove at about 14–16%.

What stops the rest (first reason; "error" is a bug, not a refusal):

| Reason | cone | slice | gate | Status |
|---|---|---|---|---|
| `syl` fails reading a structure's proof field back (`Monoid.one_mul`, `Preorder.le_trans`, `Nat.cast_add`): the proposition's bound variables named differently on the two sides | 239 | 59 | 84 | **fixed here** (`MemOf`, `AlphaIn`) |
| over the 120 s budget | 206 | 34 | 60 | (#66) |
| crashed the process (memory guard) | 116 | 14 | 16 | (#66) |
| `Acc.{1}`'s recursor (well-founded recursion) | 114 | 25 | 53 | #48 (second machine) |
| "no typing rule yet for StrLit": an `autoParam`'s tactic script, through a conversion | 12 | 26 | 38 | **fixed here** (`ConvStep`) |
| `List.Perm`'s premise unfolds to `if` | 0 | 16 | 56 | open |
| a conversion the translator can't show | 15 | 13 | 14 | open |
| `Eq.{1}`/`Eq.{2}`'s recursor (indices) | 21 | 2 | 2 | open (tasks2.md item 2) |
| an instance argument of a type former typed as a type | 13 | 11 | 12 | open |
| `Nat.Internal.Linear.Poly`: a map where an application is expected | 18 | 2 | 6 | open |
| other | 15 | 7 | 9 | |

Cost: translation 32,728 s CPU for the cone, 7,011 s for the slice, 10,653 s for the gate; checking (metamath-exe + mmverify.py + definitionCheck) 43,729 s, 7,166 s and 12,599 s; outputs 757 MiB, 219 MiB and 308 MiB. Proof sizes of proved theorems: median 95,361 flat steps in the cone, 277,530 in the slice; the largest, `Int.zero_ediv`, 1.41 billion.

### Again, with the conversion and proof-field fixes (run 46378367782)

The same sample, exports and library, on `main` after #79 (both fixes in). All 225 chunks again pass all three checkers.

| Target | Proved and checked, before | after |
|---|---|---|
| cone | 808 (50.9%) | **1,011 (63.7%)** |
| slice | 39 (15.7%) | **50 (20.2%)** |
| gate | 55 (13.6%) | **68 (16.8%)** |

Errors fell from 248 / 60 / 85 (cone / slice / gate) to 1 / 2 / 2; the `syl` and StrLit reasons are gone. The theorems they freed mostly prove; the rest now meet time and memory (crashes 144 / 55 / 73, over the budget 206 / 39 / 74). After those, the first reasons are `Acc.{1}`'s recursor (119 / 24 / 55, #48), `List.Perm`'s premise unfolding to `if` (0 / 20 / 60), and "a membership the translator can't show" (5 / 25 / 31).

## The headline: mathlib's proof as `infpn` (verified with universes; plain ZFC in progress)

**Verified, with universes (22 December 2026).** `lean-infpn`, from mathlib's own proof, is `( U e. lean.-tower -> … )` with `set.mm`'s `infpn` after the arrow, token for token. The hypothesis is the model's tower of Grothendieck universes: this is not yet a theorem of plain ZFC. Run 51199245771 wrote the proof in 62 minutes, on top of a library of its cone's lemmas (run 51113898633). Run 51212953722 checked it: `scripts/standalone` puts the output and the 4,636 library lemmas it needs in one file of 1.9 GB, 4,906 theorems.

| Checker | Verdict | Time |
|---|---|---|
| metamath-exe, in six shares (`scripts/metamath-shard`) | every proof accepted | 6 to 18 min a share |
| mmverify.py | every proof from the model's first theorem on accepted | 77 min |
| mmj2 `definitionCheck` | every definition accepted; its proof check skips the proofs too long for it | 11 min |
| a broken proof step, a changed statement | refused by metamath-exe and mmverify.py, in `lean-infpn` | |

metamath-exe needs more than a runner's memory for one proof of 67 MB and one of 70 MB: with 16 GB of swap share 1 failed on the first, and passed with 56 GB (run 51214573393). `headline-check.yml` repeats all of it.

**Where plain ZFC stands.** It was blocked at `WellFounded.Nat.fix.go`, a union over a family of types (`y ` p`, a motive's values) in a weak universe. That is milestone 4's reflection case proper (docs/milestone4.md, "Where reflection is needed"): not a bound like the ones above, but a schema. The cone reaches it through `Nat.minFac`, so mathlib's headline in plain ZFC waits on reflection, or on a proof that avoids well-founded recursion (as `examples/Primes.lean`'s does).

`examples/MathlibPrimes.lean` restates mathlib's `Nat.exists_infinite_primes` at `n + 1` with `examples/Primes.lean`'s `Headline.Prime`, through mathlib's own `Nat.Prime.two_le` and `Nat.Prime.eq_one_or_self_of_dvd` (mathlib's `Nat.Prime p` is `Irreducible p` in the monoid `ℕ`; these two lemmas are its way back to the elementary statement). The mathematics is mathlib's: the file only repackages. Because the statement is `Headline.infinitude_of_primes`'s, the bridges of docs/bridges.md (`lean-nat-infprimes-stmt`, `lean-infpn-iff`) and `scripts/headline-demo` apply unchanged; `HEADLINE_DONOR=Nat.factorial_pos` gives sabotage (c) its donor proof. The `headline` job of `mathlib-survey.yml` runs the demo in the tower and with `--lowered`, on one 16 GB runner each.

What stopped it, in order, and what was done (each run on `probe/mathlib…`):

| Run | Tower | Plain ZFC (`--lowered`) | Fix |
|---|---|---|---|
| 46342697276 | crash: index out of range in `MemberUnion` (11 GB, 9 min) | "the union's variable v occurs in the hypotheses" | rename the union's variable apart in `BoundedIun` and `SubsetBound` (`AlphaIn`, `eqeltrd`, `eqsstrd`); a non-union type in `MemberUnion` is a refusal |
| 46343994550 | `Lean.Syntax.node`: its type isn't a union of 4 parts (a nested block) | no bound for a union over `NPow` with a proof field | `CtorInLemma` types a block's constructors through `BlockIotaAt`'s membership; #75 (open) bounds the proof field |
| 46345617490 | "no typing rule yet for StrLit" | the same | typing looks through `optParam`/`autoParam` (`MemCore`) |
| 46347327800, 46348985401 (`TENET_DEBUG`) | the same, from a conversion: `Monoid.npow_zero._autoParam` ← `Nat.instCommMonoid` ← `Nat.instMonoid` ← `Nat.Prime` | the same | the conversion looks through the wrappers in one step (`ConvStep`) |
| 46353258828 | over the job's 350 minutes, proving the cone in one process (no log kept) | `Nat.modCore.go` ← `Nat.modCore` ← `Nat.mod` ← `Nat.decidable_dvd` ← `Nat.minFac`: a dependent product `X_ t e. Nat ( Nat ^m ( t < v ) )` in the weak universe around `(/)` (15.3 GB, 12 min) | tower: a library of the cone's typing lemmas first (`hlib`, below); lowered: `BoundedIxp` bounds the product by `( ~P ( 2o X. Nat ) ^m Nat )` |
| 46399084353 (tower library: 923 lemmas in 37 min), 46405479335 | with the library: 4.5 min, 7.2 GB; conversion out of fuel in `Nat.sqrt.iter._proof_1` (43,649 conversions, one of them 2,028 times) | `~P ( 2o X. Nat )` not shown in the weak universe | conversions memoized by the statement they prove; `wunpw` |
| 46413444162, 46409612324 | `DecidableRel`: `( ( z ` w ) ` v )` not shown to be a proposition (3.6 min, 9.0 GB) | `Nat.modCore.go.eq_1`: a map's value at a proof, `( ( q e. ( v < x ) |-> … ) ` (/) )`, in the weak universe | a relation variable applied is in `2o` (`PropIn2o`); a map's value is bounded by its body (`fvmptss`, `BoundedMapValue`) |
| 46414726819, 46413531508 | `Nat.sqrt_isSqrt`: `( ( w e. Nat |-> w ) ` X ) e. Nat` (6.5 min, 11 GB) | `Nat.modCore.go.fuel_congr`: the bound didn't run (its variable is in the context) | `TextMem` β-reduces a map applied; `BoundedMapValue` renames apart |
| 46418089883, 46460664298 (lowered library from `set.mm`) | stopped itself at 5 h 25 min, 15.8 GB, swapping: it still proves inline every theorem of the cone the sample never proved | with its library: 1 min 16 s, 2.5 GB; `WellFounded.Nat.fix.go` ← `Nat.minFacAux`: a union over a family, `U_ p … ( ( y ` p ) ^m ( ( z ` p ) < q ) )` with `y` a motive | tower: every theorem of the cone in the library (`HLIB_LABELS=theorems`); lowered: **open, reflection** |

The `Syntax` values came from mathlib's structures with default proofs: every `Monoid` field written `npow_zero : … := by intros; rfl` is an `autoParam` whose second argument is the tactic script. Translation already looked through these wrappers (`Model.Unwrapped`); typing and conversion did not, so they typed the script. `tests/fixtures/AutoParam.lean` reproduces it in core Lean: on `main` both of its theorems crash; on this branch both prove in the tower and in plain ZFC, and pass all three checkers and `check-axioms` (CI).
