# tasks2: work for another machine

Tasks for a second machine (or cloud sessions) on `keithadler/tenet-zfc`, after `v0.1.0`. Each task ends in its own pull request against `main`. Start from the current `main`.

The heavy runs belong here, not on Keith's Mac: an Init-wide run pushed that machine's load past 100.

## Status (9 December): read this first

Checked against `main` at `cdbfd36` (commit history, `CHANGELOG.md`, the issues and the code), then updated the same day with the sample taken on GitHub's runners. It replaces the status of 28 November below, which is kept as history: where the two disagree, this one holds.

### Done since the status below was written

- **`Acc.rec` (#48): all six steps are on `main` for `Acc.{1}`** (#90: inversion, well-foundedness, computation rule; #91: typing into Type and Prop, induction, `WellFounded.fixF` types). The files named below as reserved for that branch are free again. **Not measured:** no `Init` sample has been taken since, so how many of the 1,116 theorems that stopped at `Acc.{1}` now prove is unknown.
- **Item 8** (library rebuild and re-sample): #65 and #73. The sample went from 21.5% to 25.2% to 27.0% (1,233 of 4,559, run 46308990748).
- **Item 9** (checker cost with a library): #57.
- **The timeout wall** (#66): #73. Over budget 510 to 331, stopped for memory 231 to 53.
- **Task C step 6, the measuring half:** mathlib v4.36.0 through the model (#78, `docs/mathlib.md`).
- **Task E step 4, the documents:** `docs/demo.md` and the README carry the `infpn` headline. Attaching the outputs and the count of what needed universes belongs to the release (Task G).
- **Speed and memory** (#85 to #89), for mathlib's headline.

### Still open

- **The tower sample was taken again** (11 December, run 48722796311, library run 48711741401, `main` at `7168a33`, `chunk_size=10`, `budget=120`): **40.0% prove (1,824 of 4,559)**, from 34.6%; all 456 chunks pass the three checkers. By name against run 48367527979: 298 gained (283 of them refused before), 53 lost, all to memory. **The blocker is now cost:** 1,611 stopped for memory (35.3%; 1,450 of them were quick refusals on 9 December) and 644 over budget (14.1%; 555 were refusals); 467 refused (10.2%), 341 of those "can't show". Next by rank: memory per theorem (docs/milestone3.md, "Running it on a 16 GB machine"), then the refusals.
- **Plain ZFC, sampled again** (10 December, run 48645180070, `main` at `6701db3`): **1,574 of 4,559 (34.5%) in plain ZFC**, from 1,022; every chunk passes the three checkers and `check-axioms`. 1,879 of the 2,863 refused stop at a dependent product over a variable type family (`WellFounded.Nat.fix.go`'s motive alone: 1,166; `funext`; matchers' motives): reflection's case 2, `docs/milestone4.md`. Not built; the route is written there.
- **Probes: cite the library.** A probe of one theorem without `--library` re-proves hundreds of lemmas (15 to 40 minutes, up to 15 GB) and can stop somewhere else than the sample did. **Samples: `chunk_size=10`, `budget=120`**, as on 9 December: with 32 and 600 the tower sample of 10 December (run 48645147704) ran its processes out of memory and its jobs out of time (1,002 of 2,511 results were processes stopped for memory).
- **The sample was taken again** (9 December, run 48367527979, library run 48349734298 from `main` at `58b4ce6`): **34.6% prove (1,579 of 4,559)**, from 27.0%. By name against run 46308990748: 348 gained, 2 lost (one stopped for memory, one at choice's well-ordering). Over budget 331 to 159, stopped for memory 53 to 40, errors 140 to 25. It has `Acc.rec` (#90, #91), `Eq.rec` into data (item 2) and η for structures in conversion (item 7), the last two merged as #93.
- **Item 2 (`Eq.{2}.rec`) and item 7 (`BitVec`/`Fin`): done**, #93. **Item 5 (proposition fields): gone**, no theorem in the sample carries its message and its fixture proves on `main`.
- **Behind item 7:** #94 (η for structures in iota, and K). `BitVec.decEq._proof_1` proves with it. Not in the sample above; 90 sampled theorems still say "can't infer a type: applying something that isn't a function".
- **Well-founded recursion on two arguments** (`Nat.gcd`, `Nat.bitwise`): branch `claude/psigma-alpha`, stacked on #94. `Nat.gcd_zero_left` and `Nat.gcd_eq_zero_iff` prove with it. 49 sampled theorems say "a map over … where … is expected", and part of the conversions below are the same stop.
- **What the sample ranks now**, of 2,980 not proved: conversions ("can't show", 2,158, of which 516 between two Π-propositions); over budget 159; a premise that unfolds to an `if` 109; "not a level of the tower: U. ran U" 98; "applying something that isn't a function" 90; "the step came out as" 50; "a map over" 49; "no proof yet that" 45; stopped for memory 40; choice's well-ordering 37; definitions too large for the definition check 24; `StrLit` 19. The conversions are not one cause: probe the commonest heads one at a time.
- **All of `Init` in dependency order** (item 10, #42): not built (`docs/milestone3.md`).
- **Task A step 5:** the full run, not the sample, after the fixes.
- **Task B step 1:** the 266 definitions too large for mmj2, documented, not split. **Step 3:** `Acc.rec`'s computation rule is proved (#90) but no definitions run has re-totalled it, and `Acc.below.rec`'s is untouched; `docs/milestone3.md` still says "left".
- **Task C step 5:** lowering as the default. **Step 6:** the gate, mathlib's `Nat` and `Int` files in plain ZFC; mathlib's headline is still stopped by cost on the path through `Nat.minFac` (`Nat.sqrt_le`), see the README.
- **`Int.mul_one` and `Int.le_refl`** run out of memory (`docs/bridges.md`).
- **Task F item 1** (a proposition with a data field that eliminates into any sort: refused in `Model.cs`) and **item 6** (several recursive premises: refused in `TheoremTranslator.cs`).
- **Task G:** `v0.2.0`. The only tag is `v0.1.0`.
- **Issues to close**, their work being merged: #29, #31, #36, #54, #55, #56, #66, #67, #68. Check #48 and #69 against what is left before closing.

## Status (28 November, evening): history

Written by the second machine (the one that has been working this file since the 27th), for whoever joins. It replaces the status of the 27th. The task letters below still hold; this section says what is done, what is taken, and what is free.

### Where things stand

Merged since the 27th: #28 (the first machine's primes lemmas), #30, #32 to #35, #37 to #41, #43 to #46. Open: #47, approved, waiting on CI.

- **Theorem coverage of `Init` is measured** (Task A steps 1 and 2): 8,287 of 45,588 in a full run. On a 1-in-10 sample since then, with a lemma library, **21.5% prove (956 of 4,439), every chunk checked by all three checkers**. Numbers, method and ranking: `docs/milestone3.md`, from "Theorems across Init: the full run" on; the working notes are issues #29 and #42.
- **Cost is no longer the wall.** Every chunk used to re-prove the same lemmas (4,221 lemmas proved 63,445 times in 168 chunks). `tenet-zfc library` proves them once; `theorem`, `theorem-all` and `library` take `--library`. `scripts/build-library`, `libraries/init-labels.txt` and `.github/workflows/library.yml` build Init's library on a runner (first build: run 46150541574, 2,197 lemmas, one hour); `init-run.yml` takes `library_run`. Out-of-time and out-of-memory fell from 42% of the sample to 3%.
- **So the ranking of refusals is now real**, because a theorem fails fast at the lemma that stops it. Of 4,439 sampled, 3,224 are refused: see "What is free" below.
- **Bridges:** `Nat.le` and `Nat.lt` are `<_` and `<` (#32, Task D item 1).
- **Housekeeping done** (Task F items 2 to 5): gated tests skip (#35), the demo tells a crash from a rejection (#37), `run` names the universe instance (#38), the constants proved in the model directly are listed in `docs/milestone3.md` (now with `funext`, #45).

### What the second machine is doing now: don't duplicate

- **Typing `Acc.rec`: issue #48, branch `claude/acc-least`.** This is the top blocker: it stands in front of every definition by well-founded recursion (`WellFounded.fix`, `Nat.strongRecOn`, `Nat.gcd`, `Nat.bitwise`, and through `_sparseCasesOn` a sixth of the sample). Done and checked: `Acc.intro` holds (`LeastTyping.cs`). In progress: the recursion's relation is well-founded on the least set, then the typing. The plan and the design notes are in #48. **Please leave `LeastTyping.cs`, `Model.Least.cs`, `RecursorTyping.cs` and the recursor case of `ConstTyLemmaCore` to this branch.**
- **#47** (`Nat.div.go.eq_1`; touches `UniverseMembership.cs`): approved, merging when its CI is green.

### What is free: how you can help

Each of these is independent of the `Acc` work. Claim one in an issue or a draft PR before you start, as the rules below say. Counts are theorems of the 4,439-theorem library sample (run 46156144290) whose first refusal is that message, so each is about ten times that in `Init`.

1. **Choice in theorems: 251** (Task A step 4). **Done in the PR for #53** (branch `claude/choice-theorems`): a lemma or theorem whose proof goes through choice has `W e. ~P ( U. ran U X. U. ran U )` and `W We U. ran U` among its hypotheses; `Classical.propDecidable`, `Classical.byContradiction`, `Classical.not_not`, `Classical.byCases`, `Classical.not_forall` and a direct use of `Classical.choice` prove and pass all three checkers. `Classical.choose_spec` and `Classical.epsilon_spec` now stop at item 3's message (through `Subtype.{0}`). How many of the 251 prove is for the next sample (item 8).
2. **`Eq.{2}.rec`: 132.** "typing a recursor with indices or several motives isn't supported yet" for `Eq` at universe 2. An index but no recursion, so nothing like `Acc`: probably a substitution along the equation (the outputs already have `lean-subst-…` lemmas for some recursors; check what covers `Eq` at the lower levels first). The refusal is in `RecursorTyping.cs` (`RecTyLemma`); route `Eq.rec` away from it before it gets there, in `ConstTyLemmaCore`, and tell me in #48 so we merge cleanly.
3. **Done in the PR for #68** (branch `claude/int-nonneg`): `UnivMem` types a function variable's value through its own type. Was: **"no proof yet that ( y ` z ) is in the universe ( U ` (/) )": 154** in two messages (level `(/)` 122, level `1o` 32). A function variable's value again, in a shape #33 didn't cover. `UnivMem` in `UniverseMembership.cs`; coordinate with #47, which adds a β step at the end of the same function.
4. **Done in the PR for #68**: in run 46199116377 these theorems reached `Int.NonNeg`'s recursor (294, "Int.NonNeg's condition isn't equalities"), which is now eliminated by cases with indices. Was: **"no hypothesis (/) e. ( lean.Nat ` U )": 177.** One message. Something asks for a proof of `Nat` as if it were a proposition; find which constant with `TENET_DEBUG=1` (it prints `typing X was refused`, innermost first, once #47 is in).
5. **Proposition fields the translator can't show are propositions: 144.** `String.Pos.Raw.IsValidForSlice`'s field 1 (87), `Array.Mem`'s field 0 (32), `LawfulBEq`'s field 0 (25).
6. **Done in the PR for #68**: η for maps in the conversion (`ConvEta.cs`, `dffn5`). Was: **An η step: 67.** `can't show ( ( Std.Refl ` x ) ` ( z e. x |-> ( w e. x |-> ( ( ( ( LE.le ` x ) ` y ) ` z ) ` w ) ) ) ) = ( ( Std.Refl ` x ) ` ( ( LE.le ` x ) ` y ) )`: the conversion has no η for a map (`dffn5`, `feqmptd`).
7. **A `BitVec`/`Fin` conversion: 39.** One message, about `BitVec.ofFin ( BitVec.toFin … )`.
8. **Rebuild Init's library on current `main` and take the sample again.** The library of run 46150541574 predates #28, #44, #45 and #47, so nobody has measured those four yet. Mechanical, all on GitHub's runners: run "Init's lemma library" from the Actions tab, then `init-run.yml` with `mode=theorems every=10 budget=120 chunk_size=10 chunks_per_job=12 library_run=<that run>`, and compare with run 46156144290 (the comparison scripts are a few lines of Python over the `chunk-*.tsv` files; the method is in #42). Add `lean-ty-Nat.div.go.eq_1`, `lean-ty-Nat.div_eq_ite`, `lean-ty-funext.u1_1` and `lean-ty-Nat.sub_eq_zero_of_le` to `libraries/init-labels.txt` first: a sample only lists what it managed to prove.
9. **Checker cost with a library.** mmj2's definitionCheck went from 16 h to 32 h on the sample, because `scripts/check-definitions` checks the library's definitions again with every chunk. Limit it to a chunk's own definitions (`scripts/verify-all`, `scripts/check-definitions`).
10. **All of `Init` in dependency order** (#42, steps 1 to 3): today's library is the most repeated lemmas of a sample. The real design proves each theorem once, in layers, so a theorem whose dependency is refused is refused at once.
11. **Task C, plain ZFC**: steps 1 and 2 are done (#50: `List α` lowers, `lean-zfc-ccatlen` is `ccatlen` in plain ZFC). Step 3 for `theorem` and `theorem-all` is done (#52: all 28 library theorems lower). **Step 3's rest and step 4: taken, issue #69 (PR #70, PR #75).** `define --lowered` and `define-all --lowered` are built, and all 20,302 of `Init`'s translated equations and computation rules lower; the primes cone has as many theorems in plain ZFC as in the tower (118 to 119 of 137); a lowered sample of `Init` has 776 of 4,559 in plain ZFC against 1,147 in the tower, the 388 ranked in docs/milestone4.md. #75 bounds a subtype's proof field (the top of those 388): 1,022 in plain ZFC on 444 chunks, against 1,125 in the tower; 88 of the 140 left need reflection for dependent products, 35 a type such as `Int` in the weak universe around `(/)`. Step 5 (lowering as the default) and step 6 are free.
12. **Task D items 2 to 5** (#56). **Items 2 to 4 are done** (branch `claude/bridges-d2-5`, docs/bridges.md): `Nat.sub` is truncated subtraction (`lean-nat-sub`), `∣` is `||` (`lean-nat-dvd`), `Prime` is in `NN0` (`lean-nat-prime`), and the statement of `infinitude_of_primes` is proved equivalent to `infpn`'s (`lean-nat-infprimes-stmt`, `lean-infpn-iff`), so Task E step 2 needs only a few glue steps now that `infinitude_of_primes` proves through the model (Task E step 1, below). **Item 5 is done** (branch `claude/int-bridge`): `Int` is `ZZ` through `G`, with `-u`, `+`, `x.`, `<_` and `<`; `Int.add_zero`, `Int.neg_neg` and `Int.add_comm` restated; `Int.mul_one` and `Int.le_refl` run out of memory proving the Lean theorem itself (12 GB), recorded in docs/bridges.md. **Task E step 1 is done** (#67): all 8 lemmas of `examples/Primes.lean` prove through the model and pass all three checkers (`headline.yml` run 46278591581, docs/milestone5.md).
13. **Task B** (the definitions' leftovers): **taken, issue #54** (Keith's Mac session). Step 5 (re-total) done: all 40 chunks pass, 17,329 of 17,590, from the fixed script. Steps 2 and 4 done (the 11 witness rules, the 3 out-of-memory rules: all 14 prove). Step 1 (266 constants too large for mmj2) documented, not fixed, in `docs/milestone3.md` ("Init's definitions: the leftovers"). Step 3 (`Acc`) waits on #48. **Task F items 1 and 6** are untouched. Item 6 (several recursive premises) blocks 0 theorems today (#36).

### How to work here without colliding

- **Heavy runs go to GitHub's runners**, which are free for this repository. Nothing over about a minute on Keith's Mac: a single `theorem` run can take 10 GB. A push to a branch named `probe/…` with a small workflow is a quick way to run one experiment on a runner; delete the branch afterwards.
- **Debug with the library.** Download the `init-library` artifact, gunzip it beside `set.mm`, and pass `--library`: a theorem then fails in seconds at the lemma that stops it, instead of proving its whole cone first. `leanout Init -o x.ndjson -- Some.theorem` exports one theorem's cone.
- **Measure, don't forecast.** A fix that removes a refusal usually moves its theorems to the next obstacle: #33 removed the top blocker's messages and gained 6 theorems of 1,200. Say what a fixture proves, and leave the count to the next sample.
- **Every fix gets a fixture that is refused on `main`**, a CI step, and all three checkers. Run the CI step's own commands locally before pushing.
- **`ci.yml` and `CHANGELOG.md` conflict between any two open PRs** (each adds a step before the mmj2 check and a line at the top). Merge `main` into your branch after each merge to `main`; when two of your own PRs are open, merge one branch into the other so one CI round covers both.
- **Issues:** #29 and #36 are history (their tasks are merged). #31 is half done (the order bridge is merged, `Nat.sub` is free, item 12). Live: #42 (cost and ranking), #48 (`Acc.rec`).

## Rules for every task

- **Money:** no paid cloud machines (AWS or any other) without Keith's explicit OK for that run, with an estimate of the cost first. GitHub's runners are free for this repository: use `init-run.yml` and `headline.yml`.
- **Keith's Mac:** no heavy runs there. One low-priority process at a time at most.
- **Merging to `main`:** only Keith merges, or says to. A green CI run on the merged result is the bar; a PR that conflicts gets `main` merged into it first.
- **Branches:** work on your own branch and open a PR against `main`. Never push to `main`, and never create tags or releases.
- **Commits** end with `Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>`. PR bodies end with `🤖 Generated with [Claude Code](https://claude.com/claude-code)`.
- **Merging:** merge `origin/main` into your branch before opening the PR, and again if it conflicts later. Keep both sides' features.
- **Checks:** every output must pass all three:
  - metamath-exe, with no `?Error` line (it prints "All proofs … verified" even after an error);
  - mmverify.py, exit status 0;
  - `scripts/check-definitions`, which runs mmj2's `definitionCheck`.
- **Plain-ZFC claims** must also pass `scripts/check-axioms` (no `ax-groth`, no universe variable left in the statement).
- **Both targets build:** `dotnet build -c Release` for net8.0 and net10.0. CI runs Linux, macOS and Windows.
- **Report honestly:** record refusals and failures with their reasons. A checker rejecting an output is a bug in the model or prover: fix it, or document it with a minimal reproduction.
- **`$d` traps:** see `docs/milestone3.md`. The usual fixes are renaming bound variables (`cbvmptv`, `cbvmpov`, `cbviunv`, `cbvixpv`) and proving under only the hypotheses needed.

## Setup

Copy what `.github/workflows/ci.yml` does in its `emit-and-verify` job. It pins exact commits of everything:

- .NET 10 SDK (and 8, to build both targets); Java 11 (zulu) for mmj2;
- `set.mm`, metamath-exe, mmverify.py and mmj2 at the commits in the workflow's `env`.

Then set these so the verifier-gated tests run:

```
TENET_ZFC_SETMM      folder holding set.mm
TENET_ZFC_METAMATH   path to the metamath-exe binary
TENET_ZFC_MMVERIFY   path to mmverify.py
TENET_ZFC_JAVA       path to Java 11
TENET_ZFC_MMJ2       folder holding mmj2.jar and macros/
```

For exports: build [leanout](https://github.com/keithadler/leanout) with Lean 4.36.0, then `leanout Init -o init.ndjson`. For one constant and its dependencies: `leanout Init -o f.ndjson -- Nat.add_comm`.

Read first: `README.md` (status and roadmap), `docs/milestone3.md`, `docs/milestone4.md`, `docs/bridges.md`, `docs/demo.md`.

---

Tasks are lettered so they don't collide with the first round's numbers. Shares are rough fractions of the remaining 35%.

## Task A: finish theorem coverage on Init (about 10 of the 35)

**Why:** milestone 3's gate is "all of Lean core translates and verifies". Definitions are at 98.5%. Theorems are measured only on a first sample: 27% of 150 before #20's fixes.

**Do:**
1. Finish the every-10th sample of `Init`'s 45,588 theorems on GitHub's runners (`init-run.yml`, `mode=theorems`), with `main` as it is now. Publish in `docs/milestone3.md`: proved and verified, refused by reason, over budget, errors; size and time distributions.
2. **The ranking and the forecast**, which the first round still owes: which few constructs unblock the most theorems, and the work to reach 50% and 80%.
3. Fix the blockers in rank order. Known from the primes cone (`docs/milestone5.md`): conversions between Π-propositions that differ by more than bound variables (10 of 146); theorems over the time budget (4); "can't infer a type: applying something that isn't a function" (3).
4. **Choice in theorems** (8 of 146 in the cone, and common in `Init`): theorems that go through `Classical.choice` as data, `Classical.choose` and `Classical.propDecidable`. The model has choice (a well-ordering of the tower's union); the theorem translator refuses it. Carry the well-ordering `W` and `W We U. ran U` through `theorem` as hypotheses.
5. Re-measure after each fix. Then the full run, not the sample, if the free runners can carry it; if not, say what it would cost and ask.

**Done when:** the measured share of `Init`'s theorems is published with the ranking, and the top blockers are fixed or explained.

## Task B: Init's definitions, the leftovers (about 2 of the 35)

**Do:**
1. The 256 definitions too large for mmj2's definition check: split long steps into lemmas, or document why not.
2. The 11 computation rules refused because a witness's variable occurs in the hypotheses (`LawfulApplicative.mk`, `Equivalence.mk`, `LawfulFunctor.mk`): the renaming the first machine's PR brings for theorems, applied to `Iota`.
3. `Acc.rec`'s and `Acc.below.rec`'s computation rules.
4. The 3 out-of-memory constants (`Lean.Grind.Semiring.mk` and two others).
5. **Re-total the complete run with the fixed `scripts/summarize-all`** (#17), and re-check chunk 31 with mmj2 after #23's fix. The README says these counts were totalled before the fix; replace them and remove that caveat.

**Done when:** every `Init` definition is verified or its refusal explained, and the published counts come from the fixed script.

## Task C: plain ZFC (about 15 of the 35, the largest)

**Steps 1 and 2 done (28 November, Keith's Mac session, PR #50, branch `claude/plain-zfc-list`):** `List α` lowers (its stages bounded by the weak universe around `{ α }`; one parameter, several still refused with the reason), and `lean-zfc-ccatlen` is `ccatlen` in plain ZFC, accepted by all three checkers and `scripts/check-axioms`. **Step 3, theorems: done** (28 November, Keith's Mac session, PR #52): `theorem --lowered` and `theorem-all --lowered` write each theorem again with no universe hypothesis, and all 28 library theorems lower (CI, all three checkers and `check-axioms`). **Step 3, the rest, and step 4: done** (29 November, issue #69, PR #70): `define --lowered` and `define-all --lowered`, a lowered library, a lowered `Init` sample (776 of 4,559 theorems in plain ZFC; 1,147 in the tower), and the primes cone in plain ZFC (118 to 119 of 137, the same as the tower up to time-outs). The 28-theorem library half of step 4 was #52. Steps 5 and 6 are open; #75 is the first fix from step 3's ranking.

**Why:** almost every output assumes `U e. lean.-tower`. Two theorems are in plain ZFC. To a set theorist, a universe hypothesis on facts about natural numbers is the project's weakest point.

**Do**, in this order (`docs/milestone4.md` has the design):
1. Lowering for recursive types with parameters (`List α`): unions over type families, which need the reflection schema.
2. `lean-ccatlen` with no universe hypothesis and no `ax-groth`, next to set.mm's `ccatlen`, checked by `scripts/check-axioms` (which now accepts only set.mm's ZFC axioms by name).
3. `--lowered` for `theorem` and `theorem-all`, then for `define` and `define-all`.
4. The 28-theorem library and the primes cone in plain ZFC, with the count of what lowers and what doesn't, and why.
5. Lowering as the default, the tower as a reported fallback. Each result reported as plain ZFC, or as ZFC plus universes with the declarations that needed them.
6. Milestone 4's gate: mathlib's `Nat` and `Int` files in plain ZFC. This needs mathlib's export through the model first, which nobody has tried: measure it with `model-survey` before promising anything.

**Done when:** `ccatlen` from Lean's proof is a theorem of plain ZFC (step 2) at the least; the gate (step 6) for the milestone.

## Task D: bridges (about 3 of the 35)

**Why:** a translated theorem convinces when it lands in set.mm's own vocabulary. Addition, multiplication, lists and lengths are bridged.

**Do**, in the style of `NatBridge.cs` and `ListBridge.cs`, each with a cross-checked theorem:
1. `Nat.le` and `Nat.lt` to `<_` and `<` on `NN0`: induction over the stages one way, `B = A + k` the other.
2. `Nat.sub` to truncated subtraction.
3. `∣` (`∃ c, b = a * c`) to set.mm's `||`.
4. `Prime` (as in `examples/Primes.lean`) to the statement in set.mm's `infpn`, with a theorem proving the two statements equivalent.
5. `Int` to `ZZ`, with `+`, `x.`, negation and order.

**Done when:** each is verified, and items 1, 3 and 4 are enough to restate `infinitude_of_primes` as `infpn`.

## Task E: the headline theorem, end to end (about 5 of the 35)

**Needs:** the first machine's PR (above), then Tasks A (its blockers in the cone), D (items 1, 3, 4) and C (for plain ZFC).

**Do:**
1. All 8 lemmas of `examples/Primes.lean` through the model, checked by all three checkers. `headline.yml` reports each one. **Done (29 November, #67):** all 8 prove on `main`, run 46278591581; `infinitude_of_primes` takes about 12 minutes on a 16 GB runner.
2. Restated through the bridges as set.mm's `infpn`, next to set.mm's own proof: two independent proofs of one statement, with sabotage checks, as `scripts/demo` does for `ccatlen`. **Done (30 November, #72):** `lean-infpn`, `scripts/headline-demo`, run 46327563059.
3. In plain ZFC, checked by `scripts/check-axioms`. **Done (30 November, #72):** `lean-zfc-infpn` is `infpn`'s statement token for token; no `ax-groth`, no `ax-ac`, no universe variable.
4. Publish the outputs, sizes, times and the count of what needed universes. Update `docs/demo.md` and the README.

**Done when:** `infinitude_of_primes` from Lean's proof is set.mm's `infpn` in plain ZFC.

## Task F: trust and housekeeping (small, do alongside)

From the code review (#17) and today:
1. The unsound recursor case is refused, not modelled: an inductive proposition with a data field that eliminates into any sort. Model it by reading the field back from the indices.
2. Verifier-gated tests `return` when the tools are absent, so they pass instead of skipping. Make them skip, and run the mmj2 part in CI's test step.
3. `tenet-zfc run` reports a polymorphic declaration "proved" on its all-zero universe instance, which for `Sort u` is the `Prop` one. Report the instance, or prove a representative one.
4. `scripts/demo`'s sabotage checks count a crash as a rejection. Tell them apart.
5. `Classical.em` and `propext` are proved in the model directly, not from Lean's proofs. Document this in `docs/milestone3.md` as a stated list of such constants.
6. A constructor of a recursive proposition with more than one recursive premise, if #20 doesn't already cover it.
7. Commits from each machine carry the co-author line of the model that did the work.

## Task H: check McLarty's argument by machine (the finding)

**Why:** Colin McLarty argued on paper that the universes mathematics invokes are a convenience: the proofs go through without them, far below ZFC ([Bulletin of Symbolic Logic 16(3), 2010](https://doi.org/10.2178/bsl/1286284558); [Review of Symbolic Logic 13(2), 2020](https://arxiv.org/abs/1102.1773)). Nobody has checked a claim of that kind by machine over a body of accepted proofs. Lowering does exactly that, one proof at a time, and three checkers plus `scripts/check-axioms` confirm each result. This is the project's main finding, and so far it rests on a sample (1,022 of 1,125 theorems, 91%). Make it a result that stands on its own.

**Do**, in this order:
1. **A full lowered run of `Init`'s theorems**, not a sample, with one verdict per theorem: plain ZFC, proved only with the tower, or refused in both. Publish the table.
2. **Classify every theorem that proves with the tower and not without.** Either the lowering is not built for it (the reason, and which construction), or it truly uses replacement inside a universe (`gruiun` with no bound a weak universe supplies). The second list is the interesting one: it is where the argument would fail. It may be empty. Report it either way.
3. **Close the first list**, worst construction first (recursive types with several parameters, unions over type families, quotients), re-measuring after each.
4. **How far below ZFC:** McLarty's target is finite-order arithmetic, not ZFC. Extend `scripts/check-axioms` to report which of `set.mm`'s axioms each output's proof uses (replacement, choice, power set), and count. Measure before saying anything about it: `set.mm`'s own lemmas may use replacement where the mathematics does not need it.
5. **Mathlib, where universes are used in earnest:** the same run on a mathlib cone that is universe-polymorphic on purpose (category theory, or a statement over `Type u`), after milestone 4's gate.
6. **`docs/mclarty.md`:** the claim in his words, what is checked here and how, the tables from steps 1, 2 and 4, and what is not claimed (this is not a formalization of his papers or of cohomological number theory).

**Done when:** step 1's table and step 2's two lists are published for all of `Init`, each plain-ZFC output accepted by the three checkers and `scripts/check-axioms`, and `docs/mclarty.md` states the result.

**Depends on:** Task C (lowering) for steps 1 to 3; Task A's coverage sets the size of the table. Step 4 is independent and can start now.

## Task G: the next release

When A and D land and E's step 1 is done: `CHANGELOG.md`, the README, and a `v0.2.0` section. **Keith tags and releases; nobody else does.**

---

## Order and independence

- **Start now, in parallel:** A (steps 1 to 3), B, C (steps 1 and 2), D (items 1 and 2).
- **After the first machine's PR merges:** A step 4 (choice), D items 3 and 4, E step 1.
- **Last:** E steps 2 to 4, then G.
- C is independent of everything else until E step 3, and is the long pole: start it first.
- All of these touch `docs/milestone3.md`, `README.md` and `CHANGELOG.md`. Expect small conflicts, and merge `main` into your branch before asking for a merge.
