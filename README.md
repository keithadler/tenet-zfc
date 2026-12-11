# tenet-zfc

[![CI](https://github.com/keithadler/tenet-zfc/actions/workflows/ci.yml/badge.svg)](https://github.com/keithadler/tenet-zfc/actions/workflows/ci.yml)
[![Release](https://img.shields.io/github/v/release/keithadler/tenet-zfc)](https://github.com/keithadler/tenet-zfc/releases/latest)
[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![.NET 8 and 10](https://img.shields.io/badge/.NET-8%20%7C%2010-512bd4)](https://dotnet.microsoft.com/)
[![Checked by metamath-exe, mmverify.py and mmj2](https://img.shields.io/badge/checked%20by-metamath--exe%20%C2%B7%20mmverify.py%20%C2%B7%20mmj2-brightgreen)](#how-it-works)
[![Target: set.mm](https://img.shields.io/badge/target-set.mm%20%28ZFC%29-orange)](https://github.com/metamath/set.mm)

**Lean 4 proofs, turned into ZFC proofs that independent Metamath checkers verify.**

Lean checks proofs in a dependent type theory. Most mathematicians name ZFC set theory as the foundation of mathematics. tenet-zfc connects the two mechanically: it takes a theorem Lean has accepted and produces a proof of the same statement from the axioms of ZFC, in Metamath's [`set.mm`](https://github.com/metamath/set.mm). There, three checkers that share no code with Lean (metamath-exe in C, mmverify.py in Python, and mmj2's definition check) verify every step.

The translator itself is not trusted. If it makes a mistake, the checkers reject the output.

## The headline: Euclid's theorem, from Lean's proof to plain ZFC

Lean's proof that there are infinitely many primes ([examples/Primes.lean](examples/Primes.lean), core Lean, no mathlib) comes out as `set.mm`'s own statement of the theorem, `infpn`, symbol for symbol, as a theorem of plain ZFC:

```
lean-zfc-infpn  $p |- ( N e. NN -> E. j e. NN ( N < j /\ A. k e. NN ( ( j / k ) e. NN -> ( k = 1 \/ k = j ) ) ) )
infpn           $p |- ( N e. NN -> E. j e. NN ( N < j /\ A. k e. NN ( ( j / k ) e. NN -> ( k = 1 \/ k = j ) ) ) )
```

- **Two independent proofs of one statement:** `lean-zfc-infpn` is translated from Lean's proof term; `infpn` is `set.mm`'s hand-written proof.
- **Plain ZFC:** `scripts/check-axioms` finds only ZF's axioms, logic and the complex-number axioms `set.mm` derives from them. No universe hypothesis, no `ax-groth`, not even the axiom of choice.
- **Checked three ways:** metamath-exe, mmverify.py and mmj2 accept the whole output (498 theorems, 31.6 MB).
- **Sabotage is caught:** a corrupted proof step and the statement changed from `<` to `<_` are rejected by both proof checkers, and a wrong Lean proof is refused by the translator.

`headline.yml` runs all of it on GitHub's runners in about 22 minutes ([docs/demo.md](docs/demo.md#the-infinitude-of-primes-infinitude_of_primes-is-infpn), [docs/milestone5.md](docs/milestone5.md)).

The same holds for Lean's `List.length_append`, which comes out as `set.mm`'s `ccatlen` in plain ZFC:

```
lean-zfc-ccatlen  $p |- ( ( S e. Word A /\ T e. Word B ) -> ( # ` ( S ++ T ) ) = ( ( # ` S ) + ( # ` T ) ) )
ccatlen           $p |- ( ( S e. Word A /\ T e. Word B ) -> ( # ` ( S ++ T ) ) = ( ( # ` S ) + ( # ` T ) ) )
```

`scripts/demo` runs that one from the Lean source to the checkers' verdicts in about 10 minutes ([docs/demo.md](docs/demo.md), [docs/milestone4.md](docs/milestone4.md#the-headline-in-plain-zfc-built)).

## The finding: the universes come out, and a machine checks it

Lean's logic assumes a tower of universes, and that is more than ZFC can prove exists: it needs inaccessible cardinals. So a Lean proof is, on its face, a proof in something stronger than ZFC.

Colin McLarty argued on paper that this strength is a convenience and not a need. The universes Grothendieck's methods invoke, and with them the published proof of Fermat's Last Theorem, can be founded far below ZFC, with no inaccessible cardinal ([*What does it take to prove Fermat's Last Theorem?*](https://doi.org/10.2178/bsl/1286284558), Bulletin of Symbolic Logic 16(3), 2010; [*The large structures of Grothendieck founded on finite-order arithmetic*](https://arxiv.org/abs/1102.1773), Review of Symbolic Logic 13(2), 2020).

**tenet-zfc checks that kind of argument mechanically, one proof at a time, on proofs Lean has accepted.** With `--lowered` it replaces each universe by a weak universe, a set ZFC proves exists, discharges the hypothesis, and hands the result to three independent checkers. `scripts/check-axioms` then confirms that no universe axiom (`ax-groth`) is used. What has come out so far, all measured:

- **Euclid's theorem** and **`List.length_append`**, from Lean's proofs, as `set.mm`'s own `infpn` and `ccatlen` in plain ZFC (above).
- **Every one of the 20,302 equations and computation rules** translated from `Init`'s definitions.
- **1,574 of 4,559 sampled `Init` theorems (34.5%) in plain ZFC** (10 December), each checked by all three checkers and by `check-axioms`; at the end of November it was 1,022, which was 91% of what proved with universes on the same chunks ([docs/milestone4.md](docs/milestone4.md#init-in-plain-zfc-the-lowered-library-and-the-sample-measured)).

So far no theorem has been found that needs its universes. The 9% that do not lower yet are refused for reasons about the lowering as built (recursive types with more than one parameter, unions over type families, quotients), not because a universe is known to be needed.

What this is not: a formalization of McLarty's papers. His subject is cohomological number theory and his target is finite-order arithmetic, far below ZFC. This is the same claim, that the universes are removable, tested by machine on a different body of mathematics (Lean's core library) and down to ZFC only.

## Where it stands

**About 80% of the way to the goal.** [v0.1.0](https://github.com/keithadler/tenet-zfc/releases/tag/v0.1.0) is released; the headline result above is new since then.

| | Milestone | Gate | Status |
|---|---|---|---|
| 1 | **Trace** | Replaying Tenet's trace re-derives every check it made, on all of Lean core | ✅ 64,045 declarations, 86 million steps, 0 failures |
| 2 | **Bridge library** | `2 + 2 = 4` and `List.length_append` translate, and the checkers accept them | ✅ verified in CI |
| 3 | **Full kernel** | All of Lean core translates and verifies | 🚧 about 80%: 98.5% of `Init`'s definitions with verified equations; theorems from their own proof terms, 40.0% of a 1-in-10 sample of `Init`, every chunk checked |
| 4 | **Universe elimination** | Mathlib's `Nat` and `Int` files come out in plain ZFC | 🚧 about 45%: every translated `Init` definition and most proved theorems lower to plain ZFC; mathlib's `Nat` and `Int` files surveyed in the tower ([docs/mathlib.md](docs/mathlib.md)), not yet in plain ZFC |
| 5 | **Headline result** | A famous theorem end to end in plain ZFC, with outputs and counts published | ✅ about 95%: `infinitude_of_primes` is `infpn` in plain ZFC (above); left: publishing the outputs with the release |

In numbers:

- **Definitions:** 17,329 of `Init`'s 17,590 (98.5%) translate with their equations verified by all three checkers, in a complete run on GitHub's runners. Every one of the 19,618 translated equations also comes out in plain ZFC (`define --lowered`).
- **Theorems:** proved from Lean's own proof terms. A full run over all 45,588 of `Init`'s theorems proved 8,287 (18.2%). Since then the measure is a 1-in-10 sample with a shared library of lemmas proved once, every chunk accepted by all three checkers. The latest (11 December 2026, run 48722796311): **1,824 of 4,559 prove (40.0%)**.

  | Sample | Proved |
  |---|---|
  | late November, the first with a lemma library | 956 of 4,439 (21.5%) |
  | 28 November | 1,147 of 4,559 (25.2%) |
  | 29 November | 1,233 of 4,559 (27.0%) |
  | 9 December, with `Acc.rec`, `Eq.rec` into data and η for structures | 1,579 of 4,559 (34.6%) |
  | 11 December, with `Nat.bitwise`, `Nat.gcd`, `List.Mem`, `List.pmap` and the fixes up to #109 | 1,824 of 4,559 (40.0%) |

  The last sample has the fixes #94 to #109. **What stops the rest changed:** on 9 December 2,756 were refused; now 467 are. The theorems that used to stop early at a missing rule now go further and run out of memory (1,611, 35.3%) or out of the 120 s budget (644, 14.1%). By name against 9 December: 298 gained, 53 lost, all 53 to memory. One fix merged after it and is not measured: η over a proposition (#110).
- **What stops the rest** (of the 2,980 not proved on 9 December): conversions the kernel does silently and the model can't yet show, 2,158, of which about 1,300 were one family, `Nat` division and modulo inside well-founded recursion, that the fixes above target; over the time budget, 159; stopped for memory, 40. Two gaps are whole features, not single fixes: **arithmetic on large number literals** (`2^16 = 65536` is one kernel step in Lean and has no counterpart here yet, which stops `UInt`, `BitVec` and much of `Fin`), and **mutual and nested inductive types in theorems** (`Lean.Syntax`).
- **Plain ZFC:** the samples above are run with the tower of universes as a hypothesis, so each of those theorems is conditional on it. The lowered samples measure how many come out with no hypothesis and no inaccessible cardinal. End of November: 1,022 theorems, against 1,125 with universes on the same chunks (91%). 10 December (run 48645180070): **1,574 of 4,559 (34.5%)**, all passing the three checkers and `check-axioms`. Of the 2,863 refused, 1,879 stop at one thing: a dependent product over a type family that is a variable, as in the motive of well-founded recursion, which a weak universe is not closed under ([docs/milestone4.md](docs/milestone4.md#where-reflection-is-needed)). The 28-theorem starter library is all plain ZFC, and so are `ccatlen` and `infpn`.
- **Bridges into `set.mm`'s vocabulary:** Lean's `+`, `*`, `-` (truncated), `≤`, `<`, `∣` and `Prime` on `Nat`, `List`/`length`/`++` as `Word`/`#`/`++`, and `Int` as `ZZ` with `+`, `*`, negation and order ([docs/bridges.md](docs/bridges.md)).
- **Cost:** translating the sample takes 16 hours of CPU, down from 28, and mmj2's definition check 15 hours, down from 32, after a shared lemma library and a faster parser.

```
lean-two_add_two $p |- ( 2 + 2 ) = 4 $=
  ( c2 c4 caddc eqid 2p2e4 co eqtr4i eqtri oveq12i ) AACFZBBJJBAAAACADZKIEHBD
  G $.
```

*Lean's `theorem two_add_two : 2 + 2 = 4 := rfl`, from its kernel trace, as a `set.mm` theorem, checked in CI on every push.*

## Why it matters

- **You don't have to trust Lean to trust a Lean proof.** Lean's kernel, [Tenet](https://github.com/keithadler/tenet) and this translator are all outside the trusted base. A result is accepted when checkers that share no code with Lean accept the proof, and mmj2's definition checker accepts every definition it introduces. A bug anywhere upstream produces a rejected proof, not a false theorem.
- **A proof checked by Lean is not yet a ZFC proof.** Lean's logic is stronger than ZFC (Carneiro, [*The Type Theory of Lean*](https://github.com/digama0/lean-type-theory), 2019). tenet-zfc produces an explicit ZFC derivation for each theorem.
- **"How much of mathematics needs more than ZFC?" becomes a measurement.** Each result is reported as plain ZFC, or as ZFC plus universes with the declarations that needed them. So far, almost everything that proves needs no universes at all.
- **Carneiro's model, run on real proofs.** The thesis proves on paper that Lean's type theory has a model in ZFC with a tower of inaccessible cardinals. tenet-zfc carries that construction out on Lean's actual library, one declaration at a time, with independent checkers verifying each result. This is case-by-case evidence, not a proof of the general theorem: a place where the model was unsound would show up as a Lean theorem whose translation the checkers reject. So far every rejection has been a bug in the translator or a construct it doesn't cover.
- **Results land in mathematicians' own vocabulary.** Through the bridges, a translated theorem can be compared with `set.mm`'s hand-written statement of the same fact, as `infpn` and `ccatlen` are. That answers the obvious question about any translator, whether it might have proved something else: a tautology or a garbled statement couldn't match `set.mm`'s.

## What works today

**Definitions.** A generic model gives every Lean constant a `set.mm` definition computed from Lean's own, with no hand-written table. Every definition passes [mmj2](https://github.com/digama0/mmj2)'s `definitionCheck`, the check `set.mm` applies to its own definitions.

| Lean | ZFC (`set.mm`) | Verified |
|---|---|---|
| `fun x => b`, application, Π-types | `( x e. A |-> B )`, `( F ` A )`, `X_ x e. A B` | definitional equations |
| `Prop`; proofs | `2o`; every proof is `(/)` (proof irrelevance) | |
| structures, enumerations (`Bool`, `Prod`, `Option`) | tagged tuples | computation rules |
| inductive propositions (`Eq`, `And`, `False`) | `if ( constructor applies , 1o , (/) )` | computation rules |
| recursive types (`Nat`, `List`, trees) | least fixed points: unions of ω-chains of stages | computation rules, e.g. `Nat.rec … (succ n) = s n (Nat.rec … n)` |
| mutual and nested types (`Lean.Syntax`) | one least fixed point over a tagged sum | computation rules |
| recursors | `set.mm`'s well-founded recursion (`frecs`) over smaller rank | via `frr2` and a one-time lemma that rank is well-founded |
| recursive propositions (`Nat.le`) | least sets of index tuples | |
| `Acc` and well-founded recursion | the intersection of every closed set (stages would need to go beyond ω); `Acc.rec` by `frecs` over it | definitional equations |
| `Nat` and string literals | decimal numerals, through `_om`; lists of characters | |
| quotients, `propext`, `Classical.choice` | equivalence classes at each level of the tower; choice from a well-ordering of the tower's union | `Quot.lift`'s computation rule, also as a conversion step; `Quot.ind`, `Quot.mk` and `Quot.lift` typed for theorems; theorems through `Classical.choice`, with the well-ordering `W` and `W We U. ran U` as hypotheses only where the proof needs them |
| more than 26 bound variables | set variables the output declares itself (`$v`, `$f setvar`), which add no axiom | definitional equations |
| more than 20 arguments | class variables the output declares itself (`AA1`, …) | computation rules |
| names with `'`, `?`, `₂`, `_@`, `«»` | escaped one-to-one into tokens and labels: `List.map'` is `lean.List.map-q` | |

On Lean 4.36's `Init`, a complete run on GitHub's runners translates **17,329 of 17,590 definitions (98.5%)** with verified equations: all 40 chunks pass all three checkers, with 19,618 equations and 684 computation rules verified and no theorem rejected by a checker ([run 46196194158](https://github.com/keithadler/tenet-zfc/actions/runs/46196194158), totalled by the fixed `scripts/summarize-all`; [docs/milestone3.md](docs/milestone3.md#the-init-wide-run-on-githubs-runners-built)). `model-survey` counts **14,091 (80%)** translating *together with everything they use*, in the tower model with quotients and choice, up from 48 when milestone 3 began. The two numbers measure different things: a definition can translate on its own while something it uses is still refused, and a theorem needs the second.

**Theorems.** `tenet-zfc theorem` proves Lean theorems from their own proof terms, through the model. A proof's typing becomes membership, `(/) e. ⟦P⟧`, and each conversion becomes an equation.

A starter library of **28 `Init` theorems about `Nat` and `List`** is proved this way, and all three checkers accept every one. Proving all 28 takes about 8 minutes of CPU in one run, which shares their lemmas.

| | Theorems | Proof terms |
|---|---|---|
| `Nat` | `add_zero`, `zero_add`, `succ_add`, `add_succ`, `add_one`, `succ_eq_add_one`, `add_comm`, `add_assoc`, `add_left_comm`, `add_right_comm`, `pred_succ`, `pred_zero`, `sub_zero`, `succ_sub_succ`, `mul_zero`, `mul_succ`, `zero_mul` | `rfl` through `Nat.add`, `Nat.sub`, `Nat.mul` and literals; structural induction (`Nat.brecOn`, matchers); rewriting (`Eq.mpr`, `congrArg`) |
| `List` | `length_nil`, `length_cons`, `length_append`, `nil_append`, `cons_append`, `append_nil`, `append_assoc`, `map_nil`, `map_cons`, `length_map`, `reverse_nil` | `rfl` through `List.length`, `List.append`, `List.map`, `List.reverse`; induction (`List.rec`) with `simp`'s proofs (`of_eq_true`, `eq_self`, `congr`) |

Two are refused, each with its reason: `Nat.succ_ne_zero` and `Nat.le_refl`. Sizes, times and reasons are in [docs/milestone3.md](docs/milestone3.md#results-a-starter-library).

**Bridges.** The model's `List A` is proved to be `set.mm`'s `Word A`, by a bijection taking nil to `(/)` and `cons a l` to `( <" a "> ++ l )`, with `List.length` as `#` and `List.append` (Lean's `++`) as `set.mm`'s `++`; through it, Lean's `List.length_append` is `set.mm`'s `ccatlen` (above). The model's `Nat` is proved to be `set.mm`'s `NN0`: zero to `0`, `succ` to `+ 1`, literals to numerals, `⟦Nat.add⟧` to `+` and `⟦Nat.mul⟧` to `x.`, with no hypotheses but the universe tower's. Lean's `Nat.add_zero` and `Nat.zero_add`, proved through the model, come out as `( A + 0 ) = A` and `( 0 + A ) = A` in `set.mm`'s arithmetic. Lean's `2 + 2 = 4`, read in the model, is proved equivalent to `set.mm`'s `( 2 + 2 ) = 4`. Truncated subtraction, `≤` and `<`, `∣` (as `||`) and `Prime` are bridged too, enough to restate `infinitude_of_primes` as `infpn`, and the model's `Int` is `set.mm`'s `ZZ`, with `+`, `x.`, negation and order. See [docs/bridges.md](docs/bridges.md).

**Proof size.** Proofs are written in Metamath's compressed format, sharing repeated subproofs. The largest outputs shrink by up to about 40 times compared with flat proofs.

**Universes.** With a single universe, `Nat.below` is empty, so `Nat.add` and every other function defined by structural recursion collapse in the model. The model's default is therefore a tower: an increasing sequence of Grothendieck universes, one per level, under the hypothesis `U e. lean.-tower`. ZFC doesn't prove such a tower exists, so every result holds in the models of ZFC that have one; no axiom is added. Each output's header states this, how many levels it uses and which declarations use each. Quotients and `Classical.choice` are in the tower too; an output that uses choice also states that it takes a well-ordering of the tower's union as a parameter. `--lowered` replaces the tower with weak universes that ZFC proves exist, so results come out in plain ZFC ([Limits](#limits)). `--single-universe` keeps the old model for comparison. See [docs/milestone3.md](docs/milestone3.md#tower-mode-as-the-default) and [quotients and choice in the tower](docs/milestone3.md#quotients-and-choice-in-the-tower-built).

## Roadmap

### Done since v0.1.0

- [x] **The headline theorem:** `infinitude_of_primes` from Lean's proof is `set.mm`'s `infpn` in plain ZFC, next to `set.mm`'s own proof, with sabotage checks ([docs/milestone5.md](docs/milestone5.md)).
- [x] **Plain ZFC for theorems and definitions:** `List α` lowered and `ccatlen` in plain ZFC; `theorem`, `theorem-all`, `define` and `define-all` take `--lowered`; every translated `Init` equation and most proved theorems lower ([docs/milestone4.md](docs/milestone4.md)).
- [x] **Theorem coverage measured and raised:** a full run over all of `Init`, then fixes in rank order, re-measured each time: choice in theorems, `Int.NonNeg` and other typing gaps, types the kernel reduces silently, a shared lemma library and a faster parser. The sample went from 21.5% to 40.0%, every chunk checked ([docs/milestone3.md](docs/milestone3.md#theorems-across-init-the-full-run-measured)).
- [x] **Well-founded recursion:** `Acc.rec` on its least fixed point, with inversion, well-foundedness, its computation rule and typing into `Type` and `Prop` ([#48](https://github.com/keithadler/tenet-zfc/issues/48)); recursion on two arguments, so `Nat.gcd`'s theorems prove; `Nat.bitwise`'s defining equation.
- [x] **Kernel reductions the model lacked:** η for structures in conversion and in iota, K, `Eq.rec` into data, a projection of a constructor, string literals as `String.ofList` of their characters.
- [x] **Bridges:** `Nat.sub`, `∣`, `Prime` and `Int` into `set.mm`'s vocabulary ([docs/bridges.md](docs/bridges.md)).
- [x] **Mathlib, first runs** (mathlib v4.36.0, [docs/mathlib.md](docs/mathlib.md)): 99–100% of the definitions translate with everything they use, in the cone of mathlib's `Nat.exists_infinite_primes`, in the 23 basic `Nat`/`Int` files and in all 123 `Nat`/`Int` files. Theorems, every chunk checked by all three checkers: 1,011 of the cone's 1,586 (63.7%, mostly core Lean the proof reaches); mathlib's own `Nat`/`Int` lemmas 20.2% and 16.8% of the two samples.
- [x] **`Init`'s definitions re-totalled** with the fixed script, and 14 more computation rules proved.
- [x] **Every output carries its source and license** ([License](#license)).

### Next

- [ ] **Release v0.2.0** with the headline outputs and the count of what needed universes attached (Task E step 4).
- [ ] **Check McLarty's argument by machine, in full** ([tasks2.md](tasks2.md#task-h-check-mclartys-argument-by-machine-the-finding), Task H): a lowered run of all of `Init`'s theorems with a verdict for each, the list of any theorem that truly needs its universes (so far none is known), and a count of which ZFC axioms each plain-ZFC output uses.
- [ ] **Arithmetic on large number literals:** Lean's kernel evaluates `2^16`, `65536 * 65536` and comparisons of such numbers in one step. Here each needs a proof, through the `Nat` bridge and `set.mm`'s decimal arithmetic. Until then `UInt8`…`UInt64`, `BitVec` and `Fin (2^n)` theorems stop.
- [ ] **Mutual and nested inductive types in theorems:** their definitions translate; their typing in proofs does not yet (`Lean.Syntax` and what is built on it).
- [ ] **A full run of `Init`'s theorems**, not a sample, after those.
- [ ] **Lowering as the default**, with the universe tower as a fallback reported per declaration.
- [ ] **Mathlib's headline:** mathlib's own proof of the infinitude of primes as `infpn` ([#78](https://github.com/keithadler/tenet-zfc/issues/78)). In the tower no refusal is left; the cone's library has been built in three stages on GitHub's runners (4,204 lemmas, as of 1 December 2026), and the headline itself is running on top of it. What's left is cost, on the path through `Nat.minFac`: the `Nat.sqrt`, `Nat.log2` and `Int` division lemmas it needs ran out of a 16 GB runner's memory. Swap proves the lighter ones (`Int.emod_self`, `Lean.Omega.Constraint.add_sat`); `Nat.sqrt_le` still runs past 2½ hours, and profiling put most of that in comparing the same terms up to bound-variable names, now being cached. In plain ZFC it stops at `WellFounded.Nat.fix`, which needs reflection (a union over a family of types in a weak universe).
- [ ] **The rest of `Init`:** the definitions too large for mmj2's check ([why](docs/milestone3.md#inits-definitions-the-leftovers-built-task-b-54)), `Int.mul_one` and `Int.le_refl` (out of memory), and the next blockers in the ranking.

Runs of this size happen on GitHub's runners: `.github/workflows/init-run.yml` translates and checks all of `Init` across parallel jobs, and `headline.yml` runs the headline demo. The plan and who is working on what are in [tasks2.md](tasks2.md).

### v0.1.0 (released 27 November 2026)

The first version someone else can install and use to get independently checked ZFC proofs from their own Lean code, on a stated, tested fragment: a generic model for every kind of Lean declaration, theorems from proof terms, the `Nat`/`NN0` and `List`/`Word` bridges with `ccatlen` as the first headline demo, tower mode as the default, CI on three platforms, `tenet-zfc run` from a Lean module to checked output, and a packaged CLI. [Release notes and binaries](https://github.com/keithadler/tenet-zfc/releases/tag/v0.1.0).

## How it works

```
 Lean ──export──▶ Tenet ──trace──▶ replay ──▶ model ──▶ set.mm proof ──▶ metamath-exe ✓
                (kernel)          (no Tenet)  (ZFC)     (.mm file)    ──▶ mmverify.py ✓
                                                                      ──▶ mmj2 definitionCheck ✓
```

1. **Export.** [leanout](https://github.com/keithadler/leanout) writes a Lean theorem and everything it depends on in kernel export format.
2. **Trace.** [Tenet](https://github.com/keithadler/tenet), an independent Lean 4 kernel, re-checks the proof and records every step: each reduction, definitional equality and typing judgment. See [the trace format](docs/trace-format.md).
3. **Replay.** This repository re-derives every recorded step from its rule, sharing no code with Tenet.
4. **Model.** Lean terms become sets, following Carneiro's model: types are sets, functions are set-theoretic functions, `Prop` is `{ (/) , 1o }`. Each Lean definition becomes a `set.mm` definition, and its equations and computation rules become theorems. See [interpretation](docs/interpretation.md) and [milestone 3](docs/milestone3.md).
5. **Emit.** The output is a `.mm` file that includes `set.mm` and adds definitions and `$p` theorems only. It adds no axioms.
6. **Check.** Both verifiers and the definition checker must accept the file.

**What you trust:** a Metamath verifier, `set.mm`'s axioms, mmj2's definition checker, and the claim that the model means what Lean means. That last part is a small set of definitions, checked against `set.mm`'s own vocabulary by bridge theorems.

**What you don't trust:** Lean, Tenet, this translator, and its type inference. A bug in any of them produces a proof the verifiers reject, not a false theorem. During development, the verifiers have caught real mistakes, including a modelling error and several distinct-variable violations.

**What the verifiers can't catch** is a definition that is well-formed but doesn't mean what Lean means, or a report that counts wrongly. Those are found by reading. An independent code review after v0.1.0 found one of each: a recursor that passed the wrong argument for one rare kind of inductive proposition, with a computation rule that verified only because its hypothesis was false, and totals that could count a theorem in a failed chunk as verified. Both are fixed in [#17](https://github.com/keithadler/tenet-zfc/pull/17); the affected construct is now refused until it is modelled properly.

## What it does and doesn't show

A Metamath check proves *the translated statement*. Whether that statement is the theorem you care about is a separate question, and often the harder one.

The translator unfolds Lean's own definitions of ℕ, ℝ, ζ and the rest into sets mechanically, so nobody has to write the Riemann Hypothesis in ZFC by hand. What it can't decide automatically is whether the resulting formula is the statement a mathematician means. Bridge theorems in `set.mm` answer that question for headline results: for example, that the model's `Nat` and its addition are `set.mm`'s `NN0` and `+`. See [Testing and trust](docs/spec.md#testing-and-trust).

## Limits

- **Never supported:** `sorry`, and `native_decide`, which trusts compiled code rather than a kernel proof. A project's own axioms can only appear as hypotheses.
- **Universes, unless lowered:** by default every output assumes a tower of Grothendieck universes, `U e. lean.-tower`, as a hypothesis; no axiom is added, and each output's header says which declarations need it. With `--lowered` ([docs/milestone4.md](docs/milestone4.md)) the tower is made of weak universes, which ZFC proves exist, and the hypothesis is discharged: that's how `infpn`, `ccatlen`, the starter library, every translated `Init` equation and most proved `Init` theorems come out in plain ZFC, each checked by `scripts/check-axioms`. Recursive types with more than one parameter, unions over type families and quotients don't lower yet. What uses `Classical.choice` takes a well-ordering `W` of the tower's union as a parameter, which ZFC can discharge (`weth`). Theorems whose proofs genuinely need a universe will stay "ZFC plus universes", and are reported as such.
- **Refused, with a reason:** what the model doesn't cover yet is reported per declaration, never translated approximately. Examples: an inductive proposition with a data field that eliminates into data; a proposition with several constructors that eliminates into any sort; universe levels above 4.
- **Most of Lean core's theorems don't go through yet:** 18% of `Init`'s 45,588 in the last full run, and 40.0% of the latest 1-in-10 sample (11 December 2026). Half of that sample (49.5%) now stops at memory or time, not at a missing rule. The 98.5% figure is definitions. Each fix moves some theorems on to their next obstacle rather than finishing them, so the rest comes in steps, measured after each one.
- **Impractical:** computation-heavy proofs such as large `decide` calls translate in principle, but each kernel evaluation step becomes explicit proof steps.
- **Not readable:** the outputs are machine-checked certificates, not mathematics to read.

## Quick start

### Install

Requirements: [.NET](https://dotnet.microsoft.com) 8 or 10 for the `dotnet tool` (the prebuilt binaries need nothing), plus the checkers: [`set.mm`](https://github.com/metamath/set.mm), [metamath-exe](https://github.com/metamath/metamath-exe), [mmverify.py](https://github.com/david-a-wheeler/mmverify.py) with Python 3, and [mmj2](https://github.com/digama0/mmj2) with Java 11. To start from Lean code you also need Lean through [elan](https://github.com/leanprover/elan), and [leanout](https://github.com/keithadler/leanout); [Tenet](https://github.com/keithadler/tenet) is optional. [CONTRIBUTING.md](CONTRIBUTING.md#set-up-the-checkers) sets them up at the versions CI pins.

```bash
# From a release: the .nupkg (or a binary for linux-x64, osx-arm64 or win-x64) is attached to each GitHub Release
dotnet tool install -g tenet-zfc --add-source <directory holding tenet-zfc.<version>.nupkg> --version <version>

# Or from source
dotnet run --project src/TenetZfc.Cli -c Release -f net10.0 -- --version
```

### One command: a Lean file to checked ZFC proofs

[`tests/fixtures/Example.lean`](tests/fixtures/Example.lean) declares an enumeration, a function on it, a polymorphic definition and a theorem:

```lean
inductive Color where
  | red | green | blue

def Color.next : Color → Color
  | .red => .green
  | .green => .blue
  | .blue => .red

def twice (f : α → α) (x : α) : α := f (f x)

theorem two_add_two : 2 + 2 = 4 := rfl
```

Tell `tenet-zfc` where the tools are, with flags or environment variables (`tenet-zfc run --help` lists them; programs on the PATH are found by themselves), and run it:

```bash
export TENET_ZFC_SETMM=~/mm/setmm TENET_ZFC_METAMATH=~/mm/metamath TENET_ZFC_MMVERIFY=~/mm/mmverify/mmverify.py \
       TENET_ZFC_MMJ2=~/mm/mmj2 TENET_ZFC_LEANOUT=~/leanout/.lake/build/bin/leanout TENET_ZFC_TENET=~/tenet/tenet
tenet-zfc run tests/fixtures/Example.lean --out example-out
```

```
tenet-zfc run: tests/fixtures/Example.lean -> example-out
  compile    lean: tests/fixtures/Example.lean -> build/Example.olean (2.7s)
  export     leanout: Example -> export.ndjson (0.8s)
  select     8 declarations: 1 theorem, 7 others
  trace      tenet: 1 theorem re-checked -> trace.ndjson (0.2s)
  replay     1 declaration, 271 steps re-derived without Tenet, 0 failures
  translate  from traces: 1 of 1 theorem -> trace-theorems.mm
  translate  define: 7 of 7 -> definitions.mm
  verify     trace-theorems.mm: metamath-exe ok (2s), mmverify.py ok (7s), mmj2 definitionCheck ok (0s)
  verify     definitions.mm: metamath-exe ok (2s), mmverify.py ok (9s), mmj2 definitionCheck ok (40s)

  declaration  kind         result      output / reason
  Color        inductive    proved      definitions.mm (through the model)
  Color.blue   constructor  proved      definitions.mm (through the model)
  Color.green  constructor  proved      definitions.mm (through the model)
  Color.next   definition   proved      definitions.mm (through the model)
  Color.rec    recursor     proved      definitions.mm (through the model)
  Color.red    constructor  proved      definitions.mm (through the model)
  twice        definition   proved      definitions.mm (through the model)  at twice.{0} only
  two_add_two  theorem      proved      trace-theorems.mm (from its trace)  |- ( 2 + 2 ) = 4

  8 proved, 0 refused, 0 failed. Outputs, logs and report.json are in example-out.
  proved: translated, and its output passed metamath-exe, mmverify.py and mmj2's definitionCheck against ~/mm/setmm/set.mm.
  at … only: 1 universe-polymorphic, translated at the one universe instance shown, not at every level.
    Unless the name gives levels, a parameter is at level 0: for a Sort u parameter, that is Prop.
```

What each step does:

1. **Compile and export.** `lean` compiles the file; leanout exports the module and everything it uses. `run` lists the declarations the module itself declares, leaving out what Lean generates around them (`casesOn`, `noConfusion`, …; `--all` keeps them, `--decl a,b` picks).
2. **Trace.** When Tenet is found, it re-checks the theorems and records its derivations; `tenet-zfc` replays them without Tenet.
3. **Translate.** Theorems the milestone 2 translator covers are proved from their traces, as statements in `set.mm`'s own vocabulary. Other theorems go through the model (`tenet-zfc theorem`), each under a time limit (`--timeout`, 30 minutes by default). Everything else goes through `define`: for a definition, its definitional equation is proved; for an inductive type, its constructors' computation rules. The model is the tower of universes by default, and each output's header states what it assumes; `--single-universe` picks the one-universe model.
4. **Verify.** Every output must pass metamath-exe, mmverify.py and mmj2's definitionCheck. The verifiers check the proofs the output adds, as `scripts/verify-all` does; `set.mm`'s own proofs are checked once, apart (CI checks `set.mm` itself with both).
5. **Report.** Each declaration is **proved** (translated, and the output passed all three checks), **refused** (outside what the translator covers, with the reason), or **failed** (a checker rejected the output, or the translator crashed: a bug to report). A universe-polymorphic declaration is translated at one instance, and the report names it: `twice` is proved as `twice.{0}`, where its `α : Sort u_1` is a proposition, not at every level. `report.json`, the outputs and every tool's log are in the `--out` directory. The exit status is 0 only when every declaration was proved (with `--no-verify`, translated).

For a module in a Lake project, run it under `lake env` so that `LEAN_PATH` reaches the project's `.olean` files: `lake env tenet-zfc run MyProject.Basic`. An existing export works too: `tenet-zfc run export.ndjson --decl Nat.add`.

### The commands underneath

```bash
# The milestone 2 gate: 2 + 2 = 4 from its trace
tenet-zfc emit tests/fixtures/gate.ndjson tests/fixtures/gate.trace.ndjson set.mm gate.mm
tenet-zfc verify gate.mm        # or: metamath "read gate.mm" "verify proof *" exit; python3 mmverify.py gate.mm

# The generic model: Nat, its constructors and recursor, and their computation rules
tenet-zfc define tests/fixtures/recursive.ndjson set.mm rec.mm Nat Nat.zero Nat.succ Nat.rec
scripts/check-definitions java path/to/mmj2 rec.mm
```

| Command | What it does |
|---|---|
| `run <Module \| File.lean \| export>` | Export, trace, translate and verify in one command, with a report on each declaration |
| `verify <out.mm>…` | Checks outputs with metamath-exe, mmverify.py and mmj2's definitionCheck |
| `replay <export> <trace>` | Re-derives every step of a Tenet trace, without Tenet |
| `emit <export> <trace> <set.mm> <out.mm>` | Writes `set.mm` theorems for the theorems the milestone 2 translator covers |
| `define <export> <set.mm> <out.mm> <name>…` | Translates constants through the generic model, with their equations and computation rules; universe parameters at 0 unless the name gives levels (`Eq.{1}`) |
| `bridge <set.mm> <out.mm>` | Writes the one-time lemmas recursive types rest on |
| `theorem <export> <set.mm> <out.mm> <name>…` | Proves Lean theorems from their proof terms, through the model, in tower mode; universe parameters are 0 unless a name gives levels (`'Quot.inductionOn.{1}'`); with `--lowered`, also each one with no universe hypothesis, as `lean-zfc-thm-…` (`theorem-all --lowered` too) |
| `nat-bridge <export> <set.mm> <out.mm> [n…] [theorem…]` | Proves that the model's `Nat` is `NN0` (zero, successor, literals, `Nat.add`), with `F ( n ) = n` for each numeral given; proves each theorem given through the model and restates it in `NN0`; with `--lowered`, also in plain ZFC, with no universe hypothesis |
| `list-bridge <export> <set.mm> <out.mm>` | Proves that the model's `List A` is `Word A`, with `List.length` as `#` and `List.append` as `++`, and restates `List.length_append` as `ccatlen`; with `--lowered`, also in plain ZFC (`lean-zfc-ccatlen`), with no universe hypothesis |
| `survey <export>`, `model-survey <export>` | Measure how much of an export translates, and what blocks the rest |

The model uses a tower of universes, one per level; add `--single-universe` anywhere for the old one-universe model. Proofs are compressed; add `--uncompressed` for flat ones.

The lower-level commands take an export and, for `emit` and `replay`, a trace. To make an export, run `leanout <Module> -o <out.ndjson>` with [leanout](https://github.com/keithadler/leanout); to make a trace, run `tenet check <export.ndjson> --trace <trace.ndjson>` with [Tenet](https://github.com/keithadler/tenet).

## Repository

```
src/TenetZfc/          the replayer, the generic model, the Metamath prover and writer
  Replay.cs …          re-derives Tenet's traces (milestone 1)
  Model.cs             the generic set-theoretic model of Lean's kernel (milestone 3)
  Recursion.cs         one-time lemmas for recursive types
  Universes.cs …       the universe tower, monomorphization (Monomorph.cs), and each output's stated assumptions
  TheoremTranslator.cs theorems through the model; DefEq.cs: definitional equations as theorems
  NatBridge.cs         bridge theorems: the model's Nat is NN0; ListBridge.cs: its List is Word
  DefineAll.cs         a whole export in chunks, for runs over all of Init
  ProofKit.cs          a small tactic layer for writing set.mm proofs in C#
  Typing.cs            type inference, for proof irrelevance
  Metamath.cs          reads set.mm, parses its syntax, assembles and compresses proofs
src/TenetZfc.Cli/      the tenet-zfc command; Run.cs is `tenet-zfc run`, Checkers.cs the three checkers
tests/                 unit tests and fixtures exported from Lean 4.36.0
examples/              Primes.lean: the candidate headline theorem, the infinitude of primes in core Lean
scripts/               check-definitions (mmj2's definitionCheck), check-axioms (plain ZFC), verify-all and
                       summarize-all (Init-wide runs), demo (the ccatlen demo with its sabotage checks)
.github/workflows/     ci.yml (every push), release.yml (on a v* tag), headline.yml (the primes proof through the model),
                       primes-cone.yml (the primes proof's cone in plain ZFC), init-run.yml and library.yml (Init-wide
                       runs, the shared lemma library), mathlib-survey.yml (mathlib through the model)
docs/                  spec, design and status
```

## Documents

- [docs/spec.md](docs/spec.md): goals, architecture, milestones and risks
- [docs/milestone3.md](docs/milestone3.md): the generic model, step by step, with measurements
- [docs/milestone4.md](docs/milestone4.md): universe elimination: what the outputs use from universes, and the plain-ZFC route
- [docs/milestone5.md](docs/milestone5.md): the headline, `infinitude_of_primes` as `infpn` in plain ZFC
- [docs/mathlib.md](docs/mathlib.md): mathlib through the model: the survey, the headline's cone, and what blocks it
- [docs/demo.md](docs/demo.md): the headline demo, `List.length_append` as `ccatlen`, with sabotage checks
- [docs/bridges.md](docs/bridges.md): bridge theorems from the model to `set.mm`'s vocabulary
- [docs/interpretation.md](docs/interpretation.md): milestone 2's interpretation and the universe question
- [docs/trace-format.md](docs/trace-format.md): Tenet's trace format, and what replay checks
- [docs/rule-map.md](docs/rule-map.md): each kernel rule and the bridge lemma it needs

## Related work

- **Mario Carneiro, *The Type Theory of Lean*** (2019): the set-theoretic model followed here, and the proof that Lean's logic is consistent relative to ZFC plus inaccessible cardinals.
- **[Metamath](https://us.metamath.org) and `set.mm`:** the ZFC library and the verifiers this project targets.
- **[Dedukti](https://deducteam.github.io) and Logipedia:** translations between proof systems through the λΠ-calculus modulo rewriting, rather than into set theory.

## License

tenet-zfc is Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

**What it writes.** Every `.mm` file tenet-zfc writes is a translation of Lean declarations, statements and proof terms, into Metamath, and each says so in a "Source and license" comment at its top. Lean core and Mathlib are Apache-2.0, which allows translating and redistributing them; doing so keeps their license: keep the attribution, ship the license with the outputs, and say they are changed (Apache-2.0, section 4). The authors of each declaration are named in its Lean file's header.

**set.mm.** The outputs include `set.mm`, which is public domain (CC0). Because their content comes from Apache-licensed sources, a translated declaration can't be contributed to `set.mm` as public domain without its authors' agreement. The bridge lemmas written by hand in this repository, which aren't translations, are Keith Adler's and could be.

Mathematical facts aren't copyrightable; whether a machine translation of a formal proof into another formal language is still the original's expression hasn't been tested in law. Following Apache-2.0's conditions makes it a non-issue either way. This section isn't legal advice.
