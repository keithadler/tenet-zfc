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
