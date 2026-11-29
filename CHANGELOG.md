# Changelog

All notable changes to tenet-zfc. The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org). Builds between releases carry a `-dev` version.

## Unreleased

- **Truncated subtraction, divisibility and `Prime` in `set.mm`'s words** (`nat-bridge`, tower mode; tasks2.md Task D items 2 to 4, [docs/bridges.md](docs/bridges.md)): `lean-nat-sub` makes the model's `Nat.sub` `if ( F B <_ F A , ( F A - F B ) , 0 )`, both cases from Lean's own `Nat.sub_add_cancel` and `Nat.sub_eq_zero_of_le`; `lean-nat-dvd` makes Lean's `∣` `set.mm`'s `||`; `lean-nat-prime` puts `examples/Primes.lean`'s `Prime` in `NN0`; and `lean-nat-infprimes-stmt` with `lean-infpn-iff` proves the statement of `infinitude_of_primes` equivalent to `set.mm`'s `infpn` for every `N` (`lean-infpn-s` proves it from `infpn` itself). Underneath is a recursion over Lean propositions (`=`, `≤`, `<`, `∣`, `∧`, `∨`, `→`, `∀`, `∃` over `Nat`, and anything that unfolds to them). Restated from Lean's proofs: `Nat.add_sub_cancel`, `Nat.dvd_mul_right` and `Nat.dvd_refl`, the first two next to the same statements from `set.mm`'s `pncan` and `dvdsmul1`. `Int` as `ZZ` (item 5) is still to do.
- **mmj2's definitionCheck checks a chunk's own definitions, not its library's again**: `scripts/check-definitions` follows a file's includes (other than `set.mm`) and passes the libraries' axioms to `definitionCheck` as exclusions; they were checked where the library was built. With a library, every chunk of a sample run checked the library's definitions again, and the check's total went from 16 to 32 hours (tasks2.md, item 9). The library is still read, so a chunk's broken definition, or one that defines a library's symbol again, still fails: CI checks both. `--all` checks the libraries' definitions too.
- **`theorem --lowered` and `theorem-all --lowered`**: each theorem proved in the lowered tower is written again with no universe hypothesis, as `lean-zfc-thm-…`, discharged by `lean.-wit` or, for a theorem with type parameters, by the tower around them, so `α : Type` becomes any set. All 28 theorems of the starter library lower, checked by all three checkers and `scripts/check-axioms` in CI ([docs/milestone4.md](docs/milestone4.md#theorems-in-plain-zfc-theorem---lowered-built)). Their statements are about the model; bridges turn them into `set.mm`'s vocabulary.
- **The headline in plain ZFC**: `list-bridge … List.length_append --lowered` proves `lean-zfc-ccatlen`, `set.mm`'s `ccatlen` token for token, from Lean's proof with no universe hypothesis and no `ax-groth`; all three checkers and `scripts/check-axioms` accept it, and CI's demo job checks it. Two pieces made it possible ([docs/milestone4.md](docs/milestone4.md#the-headline-in-plain-zfc-built)): a recursive type with a parameter (`List α`) is lowered, its stages bounded by the weak universe around `{ α }`, a member of every level by the reflection step; and a witness tower around any set `X` (`lean-witx-tw`, with `X` in its first level, `lean-witx-x`) discharges a hypothesis on the alphabets, which are then taken to be the words' ranges.
- **`Nat.div.go.eq_1` proves**: the unfolding of `Nat.div`'s fuel recursion at a successor, a `rfl` proof that a sixth of a sample of `Init`'s theorems stopped at (through `_sparseCasesOn`, `Nat.land` and `Nat.bitwise`). The conversion already got through `brecOn` and `casesOn`; two typing side-conditions stopped it. `UnivMem` now reduces a map applied to its arguments (a matcher's motive at its discriminants), and `(/)` is in a proposition that a variable of the context is in. `Nat.div_eq_ite` proves too, and `Nat.modCore.go`'s unfolding is passed. What follows needs `Acc.rec`, which is still refused.
- **`funext` is proved in the model directly**: two functions of the model with equal values are equal (set.mm's `eqfnfvd`). Lean's own proof goes through the quotient, and its typing lemma was refused (`can't show if ( A. x e. ( U ` (/) ) …`), so every theorem that uses `funext` was: 53 of 1,680 in a sample of `Init`, all with that one message. Listed with `propext` and `Quot.sound` in [docs/milestone3.md](docs/milestone3.md).
- **Init's lemma library**: `libraries/init-labels.txt` (the 1,635 typing lemmas a sample proved in two or more chunks), `scripts/build-library` (a group of labels per process, on top of what is built so far, with a memory guard) and `.github/workflows/library.yml`, which builds the library on a runner, uploads it and checks it with all three checkers. The first build proved 1,626 of them in about an hour: 2,197 lemmas, accepted by metamath-exe, mmverify.py and mmj2. `init-run.yml` takes `library_run` to cite a built library, and `scripts/verify-all` takes `TENET_ZFC_LIBRARY`.
- **A string literal's constants are the instances** (tower mode): `List.cons`, `List.nil` and `Char.ofNat` in a literal are `List.cons.{0}`, `List.nil.{0}` and the instantiated `Char.ofNat`, as everywhere else. They were looked up by their exported names, so `Char.ofNat` was defined through `lean.dite` when a literal was the first to need it and through `lean.dite.{1}` otherwise: 4 of 2,871 definitions repeated across a sample's chunks differed for this reason.
- **A library of lemmas** (`tenet-zfc library`, and `--library` for `theorem`, `theorem-all` and `library`): typing lemmas proved once, in a `.mm` file that includes `set.mm`, which later runs cite instead of proving again; their outputs include the library by name. Libraries stack in layers. A library whose lemma or definition differs from what a run would write is refused by name. Why: in a sample of 168 chunks, 4,221 lemmas were proved 63,445 times, and that repeated work is what runs theorems out of time and memory ([docs/milestone3.md](docs/milestone3.md#a-library-of-lemmas-built)).
- **Types the kernel reduces silently**: three gaps the #33 sample run exposed. An expected type that is a map applied to an argument (a constant motive at its index, `( ( n e. Nat |-> Nat ) ` p )`) is reduced before a map or a value is checked against it, and an application's result type is reduced the same way. A variable of an ordinary type is typed by its own hypothesis. Type inference has the recursor's computation rule, so a type computed by cases (`Nat.noConfusion`'s at two successors) is a function type; this was "can't infer a type: applying something that isn't a function".
- **`init-run.yml` in theorems mode no longer loses a job to one heavy chunk**: `scripts/theorem-chunks` stops the largest translator process before a 16 GB runner runs out of memory (a runner that does is shut down, and 27 of 38 jobs in one sample run were lost that way), logs each stop to `memory-guard.log`, and runs a chunk again until it leaves a result; `theorem-all` records the theorem in hand as a crash and goes on.
- **Theorem coverage, re-measured after #33**: on a 1,200-theorem sample, 243 proved before and 249 after. The fix removed the top blocker's refusals, and those theorems stop at the next obstacle. `docs/milestone3.md` records the comparison and withdraws the first forecast; the README's status now carries the full run's numbers (8,287 of 45,588, 6,646 checked).
- **`run` names the universe instance it proved**: a universe-polymorphic declaration is translated at one instance (every parameter at level 0 unless the name gives levels; for `Sort u`, that is `Prop`). The report used to say "proved" with no qualification; the table now says `at twice.{0} only`, the summary counts them, and `report.json` has an `instance` field. `theorem` prints the instance on a line of its own.
- **The demo tells a crash from a rejection**: `scripts/demo`'s sabotage checks count a checker's verdict (metamath-exe's `?Error` on a file it read, mmverify.py's `MMError`) or the translator's refusal as a rejection. A checker or translator that crashes, is killed, or reports a failed proof step now fails the demo instead.
- **Constants proved in the model directly** are listed in `docs/milestone3.md`: `propext`, `Quot.sound`, the quotient's built-ins, `Classical.choice`, and `Classical.em` (from #28).
- **Checker-gated tests skip instead of passing**: a test that needs `set.mm` or a checker is a `[VerifierFact]`, reported as skipped with the variables it needs, where it used to return early and count as a pass. CI's test step now sets `TENET_ZFC_JAVA` and `TENET_ZFC_MMJ2` too, so the tests' mmj2 checks run there, and `scripts/check-no-checker-skips` fails the step if any test still skips for a missing checker.
- **Lean's `<=` and `<` on `Nat` are `<_` and `<`** (`nat-bridge`, tower mode): `lean-nat-le` and `lean-nat-lt`, both directions from Lean's own `Nat.sub_add_cancel` and `Nat.le.intro` proved through the model. The restatement reads inequalities: `Nat.le_add_right` comes out as `A <_ ( A + B )`, next to the same statement from `set.mm`'s `nn0addge1`, and `Nat.lt_succ_self` as `A < ( A + 1 )` ([docs/bridges.md](docs/bridges.md)).
- **Init-wide run, complete**: all 40 chunks on GitHub's runners. 17,329 of 17,590 definitions (98.5%) translate with verified equations, and no theorem is rejected by a checker. Outputs declare spare set variables, so mmj2's `definitionCheck` can rename a definition's dummies apart; this fixes chunk 31's mmj2 error, on `Lean.Grind.Config.noConfusionType`, which uses 149 of 150 declared set variables ([docs/milestone3.md](docs/milestone3.md#the-init-wide-run-on-githubs-runners-built)).
- **`Nat.mul` is `x.`** (`nat-bridge`, tower mode, when the export has `Nat.mul`): any function with `Nat.mul`'s computation rules is `x.` through `F`. The model's `Nat.mul` satisfies them, proved from its definition. `Nat.mul_zero`, `Nat.zero_mul` and `Nat.mul_succ` are restated in `NN0` from Lean's proofs, and set.mm's `2t2e4` proves `2 * 2 = 4` in the model ([docs/bridges.md](docs/bridges.md)).
- **Init-wide run on GitHub's runners** (`.github/workflows/init-run.yml`, run by hand from the Actions tab): exports Lean's `Init`, translates every constant the model handles with `define-all` across parallel jobs, checks every chunk with all three checkers, and totals the results in the run's summary. A pull request that changes the workflow runs a small smoke version.

## [0.1.0] - 2026-11-27

The first version meant for someone else to install and use: independently checked ZFC proofs from their own Lean code, on a stated, tested fragment.

### Theorems across Init (milestone 3)

- **`theorem-all`**: every theorem of an export, or every Nth, through the model, in chunks with an outcome per theorem, CPU-time budgets and resuming ([docs/milestone3.md](docs/milestone3.md#theorems-across-init-built-theorem-all-measured-on-a-sample)).
- Fixes for the first blockers of the Init sample: Nat literals as arguments and of any size (`lean-litnat`); constructors of recursive propositions (`Nat.le.refl`, `Nat.le.step`) and induction on them (`lean-ind-Nat.le`); `Decidable`'s proof field in its recursor's typing; eliminating `Exists` and `Nonempty`; `$d` traps under binders in congruence and in instantiating a Π-proposition. Computation rules and equations declare every `$d` pair their proofs need.
- CI: `tests/fixtures/blockers.ndjson`, 39 theorems that must all prove.

### Universe elimination (milestone 4, started)

- **`--lowered`** (for `nat-bridge`): the model's universe tower is `lean.-wtower`, an increasing ω-sequence of reflecting weak universes (`lean.-wuni`), instead of Grothendieck universes. Indexed unions, which weak universes aren't closed under, are bounded: by a product for tuples, and by the reflection step `lean-wu-r` for a recursive type's stages.
- **`lean-wit-tw`**: ZFC proves a lowered tower exists (R1 at ω²·(n+1)), so a theorem whose statement doesn't mention `U` is discharged to plain ZFC. First ones: `lean-zfc-Nat.add_zero`, `|- ( A e. NN0 -> ( A + 0 ) = A )`, and `lean-zfc-Nat.zero_add`, from Lean's proofs.
- **`scripts/check-axioms`**: metamath-exe's `trace_back /axioms`, failing on `ax-groth` or a universe left in the statement; in CI.
- Each output's header says whether its theorems are plain ZFC. Design and plan: [docs/milestone4.md](docs/milestone4.md).

### Release engineering

- **`tenet-zfc run`**: one command from a Lean module, a `.lean` file or an export to checked output. It compiles the file with `lean`, exports with [leanout](https://github.com/keithadler/leanout), has [Tenet](https://github.com/keithadler/tenet) re-check and trace the theorems when Tenet is found, translates (theorems from their traces or through the model, everything else with `define`), checks every output with metamath-exe, mmverify.py and mmj2's definitionCheck, and reports each declaration as proved, refused (with the reason) or failed. Tools come from flags, environment variables or the PATH, with a message saying where to get each missing one. It writes `report.json` beside the outputs.
- **`tenet-zfc verify`**: the three checkers on existing outputs.
- **`tenet-zfc --version`**.
- **Packaging**: a `dotnet tool` package (`tenet-zfc`, for .NET 8 and 10), and self-contained single-file binaries for linux-x64, osx-arm64 and win-x64.
- **Release workflow** (`.github/workflows/release.yml`): on a `v*` tag, runs all of CI, builds the package and binaries, and creates a GitHub Release with them, the verified fixture outputs and the worked example's run attached.
- **CI**: the tool is packed, installed and run on Linux, macOS and Windows; the README's worked example (`tests/fixtures/Example.lean`) runs end to end, Lean to checked output.
- `CHANGELOG.md` and `CONTRIBUTING.md`.

### The headline demo: `List.length_append` as `ccatlen`

- **The `List`/`Word` bridge** (`tenet-zfc list-bridge`, [docs/bridges.md](docs/bridges.md#list-and-word)): a proved bijection `W` from the model's `List A` onto `set.mm`'s `Word A`, nil to `(/)` and `cons a l` to `( <" a "> ++ ( W ` l ) )`; `List.length` is `#` and `List.append` and `HAppend.hAppend` are `++` through it, with `List.length`'s and `List.append`'s computation rules proved from their definitions.
- **Two independent proofs of one ZFC statement**: Lean's `List.length_append`, proved through the model from its proof term and restated through the bridges, is `lean-ccatlen`, whose consequent is `set.mm`'s `ccatlen` token for token; `lean-ccatlen-setmm` proves the same statement from `set.mm`'s hand-written `ccatlen`. All three checkers accept both.
- **`scripts/demo`** ([docs/demo.md](docs/demo.md)) runs it end to end with sizes and times, plus sabotage checks (a corrupted proof step, `+` changed to `x.`, a broken Lean proof), each rejected. CI runs it weekly and by hand (job `demo`); the bijection alone is checked on every push.

### Milestone 3: the full kernel (in progress)

**The generic model** (`src/TenetZfc/Model.cs`, [docs/milestone3.md](docs/milestone3.md)) gives every Lean constant a `set.mm` definition computed from Lean's own, with no hand-written table, and proves its equations and computation rules. Every definition passes mmj2's `definitionCheck`.

- λ-abstraction, application and Π-types as `( x e. A |-> B )`, `( F ` A )` and `X_ x e. A B`; `Prop` as `2o`, every proof as `(/)`.
- Structures and enumerations as tagged tuples; inductive propositions as `if ( constructor applies , 1o , (/) )`.
- Recursive types (`Nat`, `List`) as least fixed points, unions of ω-chains of stages; trees, whose constructors have several recursive fields, through a one-time lemma that the stages only grow.
- Mutual and nested inductive types (`Lean.Syntax`) as one least fixed point over a tagged sum.
- Recursors through `set.mm`'s well-founded recursion (`frecs`) over smaller rank, resting on bridge lemmas that rank is well-founded and set-like (`tenet-zfc bridge`).
- Recursive propositions (`Nat.le`) as least sets of index tuples.
- `Nat` literals as decimal numerals, through `_om`; string literals as lists of characters.
- Quotients as equivalence classes, with `Quot.lift`'s computation rule; `propext` as a proof; `Classical.choice` from `set.mm`'s choice.
- Every Lean name as a token and a label: `'`, `?`, `!`, `@`, Unicode, numeric parts and `«»` are escaped one-to-one (`List.map'` → `lean.List.map-q`, `a₂` → `lean.a-u2082`); `define` takes escaped names too.
- `Acc` and other propositions whose premises are functions into them, as least fixed points (the intersection of the closed sets), with recursors into any sort by well-founded recursion over them: `WellFounded.fix` and well-founded definitions translate.
- More than 20 arguments: class variables the output declares itself (`AA1`, `AA2`, …), like the extra set variables.
- More than 26 bound variables: set variables each output declares itself (`$v`, `$f setvar`), which add no axiom.
- Proofs in Metamath's compressed format, sharing every repeated subproof: the largest outputs shrink by up to about 40 times (`--uncompressed` keeps flat proofs).
- **Universes: a tower by default.** With one universe `Nat.below` is empty, and structurally recursive functions such as `Nat.add` collapse. The model's default is an increasing sequence of Grothendieck universes, one per level, under the hypothesis `U e. lean.-tower`; no axiom is added. Each output's header states this, how many levels it uses and which declarations use each. `--single-universe` keeps the one-universe model, which quotients and choice still need.
- Coverage, measured with `tenet-zfc model-survey`: 14,105 of the 17,590 definitions in Lean 4.36's `Init` (80%) translate together with everything they use, in the tower model (13,958 in the one-universe model).
- **At scale:** `tenet-zfc define-all` translates every definition of an export in chunks (`--jobs`, `--budget` per constant, `--chunks` to resume), and `scripts/verify-all` checks every chunk with all three checkers.

**Bridges** ([docs/bridges.md](docs/bridges.md)): the model's `Nat` is proved to be `set.mm`'s `NN0`, zero to `0`, `succ` to `+ 1`, literals to numerals, and `⟦Nat.add⟧` to `+`, with no hypotheses but the tower's (`tenet-zfc nat-bridge`). Lean's `Nat.add_zero` and `Nat.zero_add`, proved through the model, are restated as `( A + 0 ) = A` and `( 0 + A ) = A`. Lean's `2 + 2 = 4`, read in the model, is proved equivalent to `set.mm`'s `( 2 + 2 ) = 4`.

**First theorems through the model** (`tenet-zfc theorem`): Lean theorems proved from their own proof terms, a proof's typing becoming membership `(/) e. ⟦P⟧` and each conversion an equation. `Nat.add_zero` and `Nat.zero_add` verify.

### Milestone 2: the bridge library

- `tenet-zfc emit` replays a Tenet trace and writes `set.mm` theorems for the theorems its translator covers: `Nat` arithmetic equations from their traces (Lean's `2 + 2 = 4` becomes `|- ( 2 + 2 ) = 4`), and induction on lists from proof terms (`List.length_append`, through `wrdind`). Statements it can't prove are cross-checked against `set.mm`, and labelled as such.
- Both verifiers accept the gate theorems in CI, on every push.

### Milestone 1: the trace

- `tenet-zfc replay` re-derives every step of a Tenet derivation trace from its rule, sharing no code with Tenet: reductions, definitional equalities, typing judgments, inductive blocks and their recursors. On all of Lean core it replays 64,045 declarations, 86 million steps, with no failures. See [docs/trace-format.md](docs/trace-format.md).
- `tenet-zfc survey` measures how much of an export the milestone 2 translator covers.

### Infrastructure

- CI on Linux, macOS and Windows, with .NET 8 and 10; set.mm, metamath-exe, mmverify.py and mmj2 pinned to exact commits, and every fixture output checked by all three.
- `scripts/check-definitions` runs mmj2's `definitionCheck` the way `set.mm`'s own scripts do.
