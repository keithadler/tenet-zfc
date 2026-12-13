# Milestone 3: from a definition table to the whole kernel

Milestone 3's gate is that all of Lean core translates and verifies. This document measures how far the milestone 2 translator is from that, and says what has to change. Step 1 of the order of work is built, so is step 2's definition checker, and step 3 has begun with non-recursive inductive types (see the end). The rest isn't yet.

## The survey

`tenet-zfc survey <export>` runs the statement translator on every theorem in an export. It reports why each refused statement was refused, and ranks the constants outside the table by how many theorems mention them. On `Init` from Lean 4.36.0 (exported by leanout):

| | Theorems |
|---|---|
| In `Init` | 45,588 |
| Statement translated by the milestone 2 table | 119 |
| Refused: a constant outside the table | 35,943 |
| Refused: a bound variable or λ applied to arguments | 7,520 |
| Refused: a proposition form outside the table (∧, ∨, ¬, ↔, ∃, ∀ over a dependent type, a predicate) | 2,006 |

The most common constants outside the table are `<` and `≤` on `Nat`, `Bool`, `Int`, `Not`, `Iff`, `Array`, `False`, subtraction, `Option`, `BitVec` and `String.Slice`.

Adding constants to the table in that order, one at a time, covers this many theorems:

| Constants added | Statements covered | Statements and proofs covered |
|---|---|---|
| 0 | 309 | 7 |
| 100 | 5,660 | 21 |
| 1,000 | 24,165 | 1,457 |
| 5,000 | 43,049 | 6,996 |
| all 37,118 | 45,588 | 45,588 |

("Covered" here means only that every constant has an entry. It's an upper bound on what would translate.)

## What this means

**The hand table can't reach the gate.** Proofs use far more constants than statements do. Even with 5,000 hand-written entries, only 6,996 theorems would have every constant in their proof translated, out of 45,588. Each entry is a claim that someone checks by hand, so tens of thousands of entries would also defeat the point of the spec's trust story ("a small, hand-checked table").

**So the translation must be generic.** Every Lean definition, inductive type and recursor gets its set-theoretic meaning computed from its own definition, following Carneiro's model, rather than looked up. That is how the spec's feature table already reads ("each Lean feature has a fixed set-theoretic meaning"); milestone 2 took the shallow shortcut because two theorems didn't need more.

**The table stays, with a different job.** An entry like `Nat.add ↦ +` becomes a proved theorem in the output, `|- ⟦Nat.add⟧ = ( x e. NN0 , y e. NN0 |-> ( x + y ) )`, rather than an assumption. Headline statements are then restated in `set.mm`'s own vocabulary through those theorems, and `set.mm`'s own versions are cross-checked against them, as `ccatlen` was. The trusted part shrinks to the definitions of the model itself.

## Design

1. **The model, once.** A `set.mm` section (written once, checked by both verifiers) that interprets the kernel's type theory:
   - `Prop` as `2o`, proofs as `(/)`;
   - Π-types as `X_` and λ as maps-to;
   - universes as `( R1 ` A )` for a limit ordinal `A` fixed per output, with the reflection argument of milestone 4 deciding `A`.
   This is the bridge library the spec's milestone 2 described in general.
2. **Inductive types as least fixed points.** Each inductive block becomes the least set closed under its constructors, built by `set.mm`'s well-founded recursion (`df-recs`/`df-rdg`). Its recursor becomes the function defined by recursion on that set, and its computation rules (the replayer's iota steps) become theorems about it. Nested and mutual blocks go through the same reduction the replayer already uses (`Nested.cs`).
3. **Definitions as definitions.** Each Lean definition `c := v` becomes a `set.mm` definition `df-lean.c $a |- lean.c = ⟦v⟧`. Unfolding a definition everywhere it is used instead would blow the output up exponentially; that is the spec's "sharing" requirement.
4. **Proofs from the trace.** Each replayed step becomes one `set.mm` step:
   - reductions and definitional equalities become equalities of interpretations, by the model's beta, delta, iota, eta and proof-irrelevance lemmas;
   - typing judgments become membership facts.
   The milestone 2 proof translator becomes the special case where every constant had a table entry.
5. **Quotients and choice.**
   - `Quot` becomes the set of equivalence classes of the smallest equivalence relation containing the given relation.
   - `Classical.choice` becomes a fixed global choice function from `set.mm`'s axiom of choice.
   Both are theorems about the model, proved once.

## The decision this needs

**Step 3 changes the output's trust story.** Milestone 2's outputs add only `$p` theorems to `set.mm`. Interpretation.md says no new definitions "until a definition checker is part of the pipeline".

Generic translation needs that checker. A definition `$a` is safe only if it is conservative: a new constant, defined once, not circular, with no free variables on the right. `set.mm` checks its own `df-` axioms this way in CI, with mmj2's `definitionCheck` macro (by Mario Carneiro).

The plan is therefore to add a third check to the pipeline: every `$a` the translator writes must pass a definition checker. It should be one the translator doesn't share code with. The candidates are mmj2's `definitionCheck`, which `set.mm` already trusts, or a small independent checker for the restricted form the translator writes: `df-lean.c $a |- lean.c = <class term over earlier constants> $.`

## Order of work

1. The model section, with its beta, Π, λ and application lemmas. Gate: `id`, `Function.comp` and `Function.const`, with their definitional equations, verify.
2. Definitions with the definition checker in CI. Gate: every non-recursive definition in `Init.Prelude` translates.
3. Inductive types and recursors. Gate: `Nat`, `Bool`, `List`, `Option` and `Prod` with their iota rules; then all inductive blocks in `Init`.
4. Proofs from traces, generically. Gate: `List.length_append` again, now through `lean.List.length` and a proved `⟦List.length⟧ = #` bridge instead of the table.
5. Quotients, choice, literals and `String`. Gate: the milestone's own, all of `Init`.

`survey` is rerun after each step and its counts recorded here.

## Step 1: the model (built)

`src/TenetZfc/Model.cs` translates any Lean term built from λ, Π, application, sorts, `let` and constants:

| Lean | `set.mm` |
|---|---|
| `fun x : A => b` | `( x e. ⟦A⟧ |-> ⟦b⟧ )` |
| `f a` | `( ⟦f⟧ ` ⟦a⟧ )` |
| `A → B` (non-dependent) | `( ⟦B⟧ ^m ⟦A⟧ )`, the functions from `⟦A⟧` to `⟦B⟧` |
| `(x : A) → B` | `X_ x e. ⟦A⟧ ⟦B⟧` |
| `Prop` | `2o` |
| any other sort | the universe `U` |
| a constant `c` | `( lean.c ` U )` |

Each definition becomes a new constant, with a syntax axiom and a definition that makes it a function of the universe:

```
$c lean.Function.comp $.
clean.Function.comp $a class lean.Function.comp $.
df-lean.Function.comp $a |- lean.Function.comp = ( u e. Univ |-> ( x e. u |-> ( y e. u |-> ( z e. u |->
    ( w e. ( z ^m y ) |-> ( v e. ( y ^m x ) |-> ( t e. x |-> ( w ` ( v ` t ) ) ) ) ) ) ) ) ) $.
```

The constants a definition uses are defined before it. Each binder gets its own set variable, so substitution never captures one, and the definition's set variables are declared distinct.

Each definition also gets its **definitional equation**, proved by one `fvmptd` step per argument. The rewriting inside a map uses the congruence prover, which now handles `|->` and functions under application (`mpteq12dv`, `fveq1d`, `fveq12d`). `tenet-zfc define` writes the definitions and their equations:

- `id`: `|- ( ( ( U e. Univ /\ A e. U ) /\ B e. A ) -> ( ( ( lean.id ` U ) ` A ) ` B ) = B )`, 716 steps;
- `Function.comp`: `( ( ( ( ( ( ( lean.Function.comp ` U ) ` A ) ` B ) ` C ) ` D ) ` E ) ` F ) = ( D ` ( E ` F ) )`, for `D e. ( C ^m B )`, `E e. ( B ^m A )` and `F e. A`, 8,274 steps;
- `Function.const`: `( ( ( ( ( lean.Function.const ` U ) ` A ) ` B ) ` C ) ` D ) = C`, 2,741 steps.

Both verifiers accept all three, and CI translates and verifies them again on every push. That meets step 1's gate.

**What step 1 leaves open:**
- **One universe for every level.** Every sort but `Prop` is the same `U`. That's sound for definitional equations, which only apply functions to their arguments. It can't state `Type u : Type (u+1)`, which needs `U e. U`; milestone 4 separates the levels.
- **What the theorems assume.** The equations assume `U e. Univ`: they hold in every Grothendieck universe, as hypotheses, with no new axiom. ZFC proves such universes exist, for example `( R1 ` om )`, the hereditarily finite sets (`set.mm`'s `omina` with `inagrud`). ZFC doesn't prove that one containing `ω` exists, so a theorem about `Nat` will need the bounded universes of milestone 4.
- **Not yet in the model:** inductive types, recursors, projections, literals, and Π-types into `Prop`, which should be propositions rather than sets of functions. Each of these is refused with its reason.

## Step 2: the definition checker (built); definitions across `Init.Prelude` (not yet)

The `df-lean.*` axioms are new `$a` statements, which both verifiers take on trust. `scripts/check-definitions` runs mmj2's `definitionCheck` on every output, the same check `set.mm`'s CI runs on its own definitions. It accepts a definition only if it is conservative:
- the symbol is new, defined once, and used by nothing earlier;
- no variable is free on the right that isn't on the left;
- every dummy variable is distinct from the others.

The script also loads the output with mmj2's LR parser, which checks that the new syntax keeps `set.mm`'s grammar unambiguous. Any error or warning fails the run.

It was checked against bad input before being trusted. Three definitions it must refuse, it refused, each for the right reason:
- a free variable, `lean.bad = ( y e. Univ |-> x )`;
- dummy variables without their `$d` conditions;
- a definition that uses its own symbol.

A test repeats the first of these, together with the translator's real output, whenever `TENET_ZFC_JAVA` and `TENET_ZFC_MMJ2` are set. CI runs the check on the model's output on every push, with mmj2 pinned to commit `c8dd055` and Java 11. The macro needs Java's Nashorn engine, which later JDKs dropped.

With this, what an output asks you to trust is the two verifiers, `set.mm`, and mmj2's definition checker. Beyond those, a translated theorem means what its Lean statement means only through the definitions, and those are now computed from Lean's own definitions rather than written by hand.

**Still to do for step 2's gate:** every non-recursive definition in `Init.Prelude` translates. That needs Π-types into `Prop` and projections at least, and it needs inductive types for most definitions, which use them.

## Step 3, first part: non-recursive inductive types (built)

`tenet-zfc model-survey` tries the model on every definition in an export and reports the first thing that stops each one. On `Init`, before this part, 48 of 17,590 definitions translated with everything they use. 13,999 stopped first at an inductive type and 1,998 at a constructor.

`Init`'s 606 inductive types break down like this:

| Shape | Count |
|---|---|
| Non-recursive, unindexed types (structures, enumerations, classes) | 392 |
| Non-recursive propositions | 140 |
| Indexed propositions (40 of them recursive) | 55 |
| Recursive types | 18 |
| Nested types | 1 |

So the first class built is the 392.

**The encoding.** A value of such a type is a tagged tuple:
- **Fields:** `a1 … ak` become nested pairs, `<. a1 , <. a2 , … <. ak , (/) >. … >. >.`.
- **Tag:** constructor *i* puts `<. 1o , … >.` around that *i* times, then `<. (/) , … >.`. Two constructors are then told apart by `1o =/= (/)` alone.
- **The type:** the union over its constructors of `U_ a1 e. T1 … { tag(a1, …) }`. It is a set by `iunexg` and `snex`, with no universe closure lemmas.
- **The recursor:** case analysis on the tag, `if ( ( 1st ` t ) = (/) , minor0 fields , if ( … ) )`, with fields read back by `1st` and `2nd`.

```
df-lean.Option $a |- lean.Option = ( u e. Univ |-> ( x e. u |->
    ( { <. (/) , (/) >. } u. U_ y e. x { <. 1o , <. (/) , <. y , (/) >. >. >. } ) ) ) $.
df-lean.Option.some $a |- lean.Option.some = ( u e. Univ |-> ( x e. u |-> ( y e. x |->
    <. 1o , <. (/) , <. y , (/) >. >. >. ) ) ) $.
```

**The computation rules.** Each constructor's computation rule (Lean's iota reduction) is a theorem: `I.rec params motive minors (c params fields) = minor_c fields`. It is proved in four steps:
1. unfold the recursor and the constructor;
2. show the constructor's tagged tuple is in the type, through the union with `elun1`/`elun2` and down its indexed unions with `ssiun2s` and `snidg`;
3. evaluate the case analysis with a small simplifier: `1st` and `2nd` of an explicit pair by `op1stg` and `op2ndg`, and an `if` on a tag by `iftrued`, or by `iffalsed` with `1n0`;
4. check that the result is exactly the minor premise applied to the fields.

For `Bool`, `Prod` and `Option`, the type, constructor and recursor definitions pass mmj2's definition check, and both verifiers accept all five computation rules and every definitional equation. CI checks them on every push.

**A `$d` problem the verifiers caught.** The first version substituted under the theorem's hypotheses. A hypothesis like `D e. X_ w e. A …` mentions the bound variable `w`, and rewriting inside a value that binds `w` needs `w` disjoint from the context. Both verifiers rejected it. Substitution now goes through `fvmptd3`, whose substitution hypothesis is closed (`x = A` alone). Sethood is proved under only the hypotheses the term uses.

**The effect.** On `Init`, 1,468 definitions now translate with everything they use, up from 48. That is translation only; proofs are made and checked per theorem.

| What stops a definition next | Definitions |
|---|---|
| `Nat` (recursive) | 5,190 |
| `List` (recursive) | 3,243 |
| `Eq` (indexed proposition) | 758 |
| `Lean.Syntax` (recursive) | 674 |
| projections | 649 |
| `Lean.ParserDescr` (recursive) | 647 |
| a structure field whose type binds a variable (`Functor.mk`) | 476 |
| `False` (proposition) | 304 |

## Step 3, second part: proofs, propositions, projections (built)

**Proof irrelevance.** Every proof now translates to `(/)`. Telling a proof from data needs a term's type, so the model has a small type inferencer of its own (`Typing.cs`): structural inference, with types normalized by beta, delta and zeta. The replayer only checks the types the trace records.

The inferencer isn't trusted. A wrong answer changes what a translated definition says, and its equations then fail to verify; it can't make a verifier accept a false theorem. Whether a definition means what the Lean one means is a separate question. It is checked, for the constants a headline statement uses, by bridge theorems such as `⟦Nat.add⟧ = +`.

A side effect: theorems used inside definitions become `(/)`, so they never need translating.

**Inductive propositions**, indexed or not, if they aren't recursive:
- **The proposition:** `( params |-> ( indices |-> if ( φ , 1o , (/) ) ) )`, where φ says some constructor applies, `E. fields ( indices = the constructor's indices )`. So `Eq α a b` is `if ( b = a , 1o , (/) )`, `And p q` is `if ( E. z e. p E. w e. q T. , 1o , (/) )`, and `False` is `(/)`.
- **Constructors:** proofs, so `(/)`.
- **A recursor that eliminates only into `Prop`:** `(/)`. Both sides of its computation rule are proofs, so there is nothing to prove.
- **A recursor that eliminates into any sort** (`Eq`, `HEq`, `And`, `True`: one constructor whose fields are proofs): the minor premise applied to `(/)` for each field. With no constructor (`False`), it is `(/)`.

Its computation rule is proved in three steps:
1. unfold the recursor at the constructor's indices;
2. show `(/)` is in the proposition by proving the constructor's case of φ (`rspcedvd` with witness `(/)`, `trud`, `eqidd`, `orcd`/`olcd`), then `iftrued` and `0lt1o`;
3. check that the result is the minor premise.

For `Eq.refl`, `HEq.refl`, `True.intro` and `And.intro`, both verifiers accept the computation rule. Every definition passes the definition check.

**Projections** out of a structure read field *i* from its tagged tuple: `1st` after *i* applications of `2nd`, on `( 2nd ` s )`.

**Also:**
- Opaque constants are defined by their checked value. Lean can't unfold them, so a Lean theorem about one uses only its type, and any value of that type is faithful.
- Binders in sibling scopes may share a set variable. A binder must still differ from every enclosing binder, which keeps substitution capture-free, and from every variable in its own domain. `mptexd`, `fvmptd3`, `iunexg` and `ixpexg` need the latter, and all three checkers caught a first version that missed it.
- Fields whose types bind variables are refused only where it matters, in the computation rule, which matches hypotheses as text.

**The effect on `Init`:** 5,362 of 17,590 definitions now translate with everything they use. That's up from 1,468 after the first part and 48 before step 3. Nearly every blocker left is a recursive type:

| What stops a definition next | Definitions |
|---|---|
| `Nat` | 4,747 |
| `List` | 2,888 |
| `Lean.Syntax` | 686 |
| `Lean.ParserDescr` | 647 |
| `Lean.Name` | 237 |
| `Nat` literals | 187 |
| `Acc` | 113 |

**Next: recursive types.** set.mm has what's needed to build a recursive type's set: `rec ( F , A )` with `rdg0` and `rdgsuc`, `frfnom`, and `omex`. The type would be the union of an ω-chain of stages, `U_ n e. om ( rec ( G , (/) ) ` n )` with `G = ( X e. _V |-> ( X u. F ( X ) ) )`. It is a set by `iunexg` and `omex`.

The recursor is the real work. Its computation rules need induction, which comes down to the recursion theorem for the type: a function on the fixed point satisfying the constructor equations exists, and it is unique. The plan is to prove that once, in a general form that each recursive type instantiates, rather than generating an induction proof per type.

## Step 3, third part: recursive types (built for finitary types)

**The recursion theorem is already in `set.mm`.** `frr2` is well-founded recursion: for a relation R that is well-founded (`Fr`) and set-like (`Se`) on A, `F = frecs ( R , A , G )` satisfies `( F ` X ) = ( X G ( F |` Pred ( R , A , X ) ) )`. So a recursive type's recursor will be `frecs` over the relation "has smaller rank":

`RankLt = { <. x , y >. | ( rank ` x ) e. ( rank ` y ) }`.

- **Se:** `exse` gives it for any set.
- **Predecessors:** a recursive field sits inside nested ordered pairs of its value, and each layer raises rank (`opi1`/`opi2`, `snid`/`prid2`, `rankelb`). So a recursive field is always a predecessor of its value, and each computation rule follows from `frr2`.
- **Fr:** a one-time lemma, proved by `tenet-zfc bridge` and checked by both verifiers in CI.

**The one-time lemma (built):**

`lean-rankfr $p |- { <. x , y >. | ( rank ` x ) e. ( rank ` y ) } Fr A`, in 1,307 steps.

The proof, for a nonempty `w`:
1. The ranks of its elements, `( rank " w )`, are a nonempty set of ordinals (`imassrn`, `rankf`, `fnimaeq0`).
2. So they have a least one (`onint`).
3. Some `v e. w` has it (`fvelimab`).
4. No `s e. w` has smaller rank (`onnmin`), so `v` is minimal.
5. `df-fr` turns that into `Fr`.

**Recursive types (built)** apply to finitary types, whose recursive fields are the type itself at its own parameters. The computation rules are proved for constructors with any number of recursive fields (trees too: see below).

| Lean | `set.mm` |
|---|---|
| the type | `U_ k e. _om ( rec ( ( X e. _V |-> ( lean.I.-step ` <. P , X >. ) ) , (/) ) ` k )`, the union of an ω-chain of stages; a set by `iunexg` and `omex` |
| the step | `X u.` every constructor's tagged tuple whose recursive fields are in `X` |
| constructors | tagged tuples, as before |
| the recursor | `( frecs ( RankLt , ⟦I params⟧ , ( a e. _V , f e. _V |-> ( lean.I.-case ` <. <. Q , a >. , f >. ) ) ) ` t )` |

**The constants on a packed argument.** The step and the case analysis are constants of their own, each a single map over a packed argument. P packs the universe and the parameters; Q packs those plus the motive and the minor premises.
- **They have no universe layer.** A definition may be a proper class, but a function value can't be. A map over `_V` reached as the value of a constant would be `(/)`. The checkers didn't flag this. Writing the proof did: it needed the step's value at the parameters to be a set.
- **They are constants at all because of `$d`.** Inline, their bound variables would land inside their own scope when a stage, or the recursion function, is substituted back in.
- **Renaming.** Where a stage or the recursion function is substituted, the wrapper's variable is renamed first (`cbvmptv`, `cbvmpov`).
- **The simplifier** reads the packed parts back with `op1stg` and `op2ndg`, including inside unions and indexed unions.

**The computation rule** of each constructor follows the plan above:
1. The value is in the type. Unfold the step at a stage, show the tagged tuple is in the next stage (`rdgsuc`), then in the union (`ssiun2s`, `peano2`). For a recursive field, take the stage it is in (`eliun`, `rexlimdva2`, with the union's variable renamed by `cbviunv`). With several, take each one's stage `m_i` and put them all in the stage `( m_1 u. m_2 u. … )` (`omun`, `ssun1`/`ssun2`, and `lean-stagess` below). This runs under only the parameters' and fields' hypotheses.
2. `frr2` unfolds the recursion once, with `lean-rankfr` for `Fr` and `exse` for `Se`.
3. `ovmpog` applies the case analysis, and the simplifier evaluates it on the tag.
4. The recursion at a recursive field is the recursor there. The field is a predecessor of the value (`elpredg`, `brabga`), since it has smaller rank (`dfopg`, `snidg`/`prid2g`, `rankelb`, `ontr1`), so `fvres` applies.

**The output** states exactly Lean's computation rules:

```
lean-Nat.succ-iota |- ( … ) -> ( ( ( ( ( lean.Nat.rec ` U ) ` A ) ` B ) ` C ) ` ( ( lean.Nat.succ ` U ) ` D ) )
                            = ( ( C ` D ) ` ( ( ( ( ( lean.Nat.rec ` U ) ` A ) ` B ) ` C ) ` D ) )
lean-List.cons-iota |- ( … ) -> ( … lean.List.rec … ` ( ( ( ( lean.List.cons ` U ) ` A ) ` E ) ` F ) )
                             = ( ( ( D ` E ) ` F ) ` ( ( ( ( ( ( lean.List.rec ` U ) ` A ) ` B ) ` C ) ` D ) ` F ) )
```

Both verifiers accept them, and the definitions pass the definition check. The proofs are long: 55,000 steps for `Nat.zero`, 122,000 for `Nat.succ` and 311,000 for `List.cons`, because the text repeats every subterm. Compressed proofs now share the repeats (see [Proof size](#proof-size-compressed-proofs-with-sharing)): `List.cons`'s rule is 5,539 steps.

**The effect on `Init`:** 6,481 of 17,590 definitions now translate with everything they use, up from 5,362.

| What stops a definition next | Definitions |
|---|---|
| recursive inductive propositions (`Nat.le` 5,634, `Acc` 124, `List.Mem` 49, …) | 5,950 |
| `Nat` literals | 2,087 |
| the nested type `Lean.Syntax` | 785 |
| running out of set variables (set.mm has 26 lowercase ones) | 222 |

### Trees: constructors with several recursive fields (built)

A constructor's value is in the stage after the one holding its recursive fields. With one recursive field that is the field's own stage. With several, say the two subtrees of a binary tree, each field is in a stage of its own, so the proof needs a common one. The stages only grow, so the union of the fields' stages holds them all. That is a second one-time lemma, written into an output the first time a constructor needs it:

```
lean-stagess.1 $e |- ( ph -> z C_ ( F ` z ) ) $.
lean-stagess $p |- ( ( ( M e. _om /\ N e. _om ) /\ N C_ M ) -> ( ph -> ( rec ( F , A ) ` N ) C_ ( rec ( F , A ) ` M ) ) ) $.
```

- **The hypothesis:** in context `ph`, the step's values contain their argument. A stage function `( X e. _V |-> ( lean.I.-step ` <. P , X >. ) )` has this, since its value at `z` is `( z u. … )` (`ssun1`). The context is the parameters' and fields' hypotheses.
- **The proof** is induction from `N` (`findsg`) on `( ph -> stage N C_ stage x )`. At `N` it is `ssid`. From `y` to `suc y`: `stage suc y` is `F` at `stage y` (`rdgsuc`), which contains `stage y` (the hypothesis at `stage y`, by `vtocl`), and `sstrd` chains the two. 1,481 steps.
- **In the computation rule:** each recursive field `r_i` is in some stage `m_i` (`eliun`). Under all of these, `b = ( ( m_1 u. m_2 ) u. … )` is in `_om` (`omun`), each `m_i C_ b` (`ssun1`, `ssun2`, `sstri`), so each `r_i` is in stage `b` (`lean-stagess`, `sseld`). The tagged tuple is then in stage `suc b` as before, and `rexlimdva2` discharges the `m_i` one at a time, innermost first.
- **The rest of the rule needs no change.** The case analysis already passes the recursion at every recursive field, and each field is a predecessor of the value on its own.

**The fixture** is `Tree.lean`, a binary tree exported with leanout (`tests/fixtures/tree.ndjson`):

```lean
inductive Tree (α : Type u) where
  | leaf : Tree α
  | node : Tree α → α → Tree α → Tree α
```

Its computation rules, with both recursive calls:

```
lean-Tree.leaf-iota |- ( … ) -> ( … lean.Tree.rec … ` ( ( lean.Tree.leaf ` U ) ` A ) ) = C
lean-Tree.node-iota |- ( … ) -> ( … lean.Tree.rec … ` ( ( ( ( ( lean.Tree.node ` U ) ` A ) ` E ) ` F ) ` G ) )
                             = ( ( ( ( ( D ` E ) ` F ) ` G ) ` ( ( ( ( ( ( lean.Tree.rec ` U ) ` A ) ` B ) ` C ) ` D ) ` E ) )
                                                         ` ( ( ( ( ( ( lean.Tree.rec ` U ) ` A ) ` B ) ` C ) ` D ) ` G ) )
```

Both verifiers accept them, and the definitions pass the definition check. Uncompressed, `Tree.leaf` takes 132,000 steps and `Tree.node` 798,000.

## Step 3, fourth part: recursive propositions and `Nat` literals (built)

**Recursive propositions.** A recursive proposition, like a recursive type, is a least fixed point. Here it is the least set of index tuples closed under the constructors, built in the same stages. The proposition is true at indices whose tuple is in that set:

```
df-lean.Nat.le $a |- lean.Nat.le = ( u e. Univ |-> ( x e. ( lean.Nat ` u ) |-> ( y e. ( lean.Nat ` u ) |->
    if ( <. y , (/) >. e. U_ z e. _om ( rec ( ( v e. _V |-> ( lean.Nat.le.-step ` <. <. u , <. x , (/) >. >. , v >. ) ) , (/) ) ` z ) , 1o , (/) ) ) ) ) $.
```

- **The step** adds each constructor's result indices over its fields. A recursive premise `I params e⃗` ranges over `if ( <. e⃗ >. e. X , 1o , (/) )`, so it holds when its own indices were in the last stage. For `Nat.le n`, the step adds `<. n , (/) >.` (`refl`), and `succ y` for each `y` already present (`step`).
- **Recursors** of recursive propositions eliminating only into `Prop` are `(/)`, and their computation rules need no proof.
- **Not yet handled:** large elimination of a recursive proposition, and premises that are functions into the proposition (`Acc`).

**`Nat` literals.** A literal is `( lean.Nat.-lit ` ( lean.Nat.-ofnum ` n ) )`, with n as `set.mm`'s decimal numeral:
- **`-ofnum`** inverts `set.mm`'s standard isomorphism from `_om` onto `NN0`, `( rec ( ( y e. _V |-> ( y + 1 ) ) , 0 ) |` _om )`.
- **`-lit`** takes the ordinal k to `Nat.succ` applied k times to `Nat.zero`, in the model's encoding.

So a literal stays as short as its decimal digits: `UInt8.size` is `… ( lean.Nat.-lit ` ( lean.Nat.-ofnum ` ; ; 2 5 6 ) ) …`. `Nat` arithmetic on literals (the kernel's GMP steps) will need bridge theorems relating `-lit` to `+` on `NN0`, as the spec planned.

**Checked:** `Nat.le`, its constructors and recursor, `Nat.lt` and `UInt8.size`. Their definitions pass the definition check, and both verifiers accept their equations, in a test and in CI.

**The effect on `Init`:** 11,780 of 17,590 definitions now translate with everything they use, up from 6,481 (two thirds of `Init`).

| What stops a definition next | Definitions |
|---|---|
| the nested type `Lean.Syntax` | 1,483 |
| running out of set variables (set.mm has 26) | 1,058 |
| string literals | 339 |
| `Acc` (a premise that is a function into `Acc`) | 325 |
| axioms (`propext`, `Classical.choice`, …) and quotients | 109 |

**Next:**
- **Nested types** (`Lean.Syntax`), through the replayer's existing reduction to a mutual block.
- **Strings**, as lists of characters.
- **Axioms**, which are milestone 3's last item: `propext` holds in the model, and `Classical.choice` comes from `set.mm`'s choice.

## Step 3, fifth part: extra set variables (built)

set.mm has 26 set variables, the lowercase letters, and 1,058 definitions in `Init` needed more: a structure with many fields, such as `Lean.Grind.Config`, binds one variable per field in its recursor, inside the motive's and the minor premise's binders.

**The output declares its own,** `xx1`, `xx2`, …, after the letters are used up. No token of `set.mm` is `xx` followed by digits. Each is declared once, at the top level, before the first definition or proof that uses it:

```
$v xx1 $.
vxx1 $f setvar xx1 $.
```

- A `$v` and a `$f` add a variable, not an axiom, so nothing new can be proved about sets.
- The prover learns each one through `Database.Extend`, as it learns the definitions.
- The rules for the letters hold for the new variables too. A binder's variable differs from every enclosing binder's and from its own domain's variables, and the `$d` lists name every set variable a definition binds.
- `frr2` and `exse` reserve none of the new variables, since no `set.mm` proof uses them, so the recursion may take them after its own pool.

**Checked:** `Lean.Grind.Config.casesOn` binds 27 new variables. Its definitional equation states them too: the minor premise ranges over a Π-type of 27 fields. `Lean.Meta.Simp.Config.zeta` binds 10. Both verifiers accept their equations (235,000 proof steps for `casesOn`), and the definitions pass the definition check, in a test and in CI (`tests/fixtures/setvars.ndjson`).

**The effect on `Init`:** 12,178 of 17,590 definitions now translate with everything they use, up from 11,780. 398 of them use the new variables, at most 77 in one definition. No definition stops for lack of set variables any more. The other 660 of the 1,058 now stop at the next blocker in their dependencies, mostly string literals.

| What stops a definition next | Definitions |
|---|---|
| the nested type `Lean.Syntax` | 1,483 |
| string literals | 996 |
| names with characters a `set.mm` token can't have (`'`, `?`, `₂`) | 750 or more |
| `Acc` (a premise that is a function into `Acc`) | 325 |
| axioms and quotients | 112 |

## Proof size: compressed proofs with sharing (built)

The writer used to write each proof as a flat list of labels, so every repeated subterm was proved again in full. It now writes Metamath's compressed format (the Metamath book, appendix B) by default:

```
lean-two_add_two $p |- ( 2 + 2 ) = 4 $=
  ( c2 c4 caddc eqid 2p2e4 co eqtr4i eqtri oveq12i ) AACFZBBJJBAAAACADZKIEHBD
  G $.
```

- **The format.** The labels in parentheses are numbered after the theorem's mandatory hypotheses. The letters are step numbers, with `A`–`T` as a last digit and `U`–`Y` as earlier digits. `Z` saves the step just made, and later steps refer to it by number.
- **The sharing.** `CompressedProof.Compress` (in `Metamath.cs`) turns the flat proof into a tree, with equal subproofs as one node. A subproof the written proof meets twice is saved with `Z` the first time and referred to after that. A subproof that repeats only inside a saved one is written once already, so it is not saved. Single steps are not saved, since a reference costs as much as the label. The labels are ordered most-used first, so they get the shortest numbers.
- **Where.** `emit`, `define` and `bridge` compress. `--uncompressed`, anywhere on the command line, writes flat proofs as before. Theorems inside the model's declarations, like `lean-rankfr`, are compressed by `Writer.Raw`.
- **Checked:** both verifiers and the definition check accept every CI output in compressed form. A test checks the step numbers against the book's table and that `Expand` inverts `Compress`. Another test checks that both verifiers accept compressed proofs and reject the same file with one letter changed.

**Sizes** of the CI outputs (bytes), flat and compressed:

| Output | Flat | Compressed | Ratio |
|---|---:|---:|---:|
| `gate` | 385 | 344 | 1.1× |
| `lenapp` | 59,251 | 3,759 | 16× |
| `model` | 54,360 | 5,159 | 11× |
| `ind` | 711,916 | 36,431 | 20× |
| `props` | 624,426 | 43,748 | 14× |
| `rec` | 2,687,598 | 66,101 | 41× |
| `natle` | 156,074 | 16,267 | 9.6× |
| `bridge` | 5,200 | 1,202 | 4.3× |

The largest proofs gain the most, because their repeats are the longest. In `rec`, steps written (labels and references to saved steps):

| Theorem | Flat steps | Compressed steps | Saved subproofs |
|---|---:|---:|---:|
| `lean-rankfr` | 1,307 | 296 | 42 |
| `lean-Nat.zero-iota` | 55,416 | 2,742 | 318 |
| `lean-Nat.succ-iota` | 121,929 | 3,935 | 453 |
| `lean-List.nil-iota` | 98,655 | 3,771 | 428 |
| `lean-List.cons-iota` | 310,983 | 5,539 | 623 |
| `lean-Nat.rec-eq` | 13,332 | 1,115 | 135 |
| `lean-List.rec-eq` | 24,459 | 1,578 | 192 |

Sharing in the text makes the proofs short, but the proof search still builds the flat proof first. The next size step is to share inside the prover too: prove a repeated equality once, as a lemma or a saved step, instead of building it again.

## Step 5, first part: strings, axioms, quotients and choice (built)

**String literals.** The kernel expands a literal to `String.ofList` applied to the list of its characters, each `Char.ofNat` of its code point (`StringToCtor` in the replayer). The model translates it to exactly that, with one helper so it stays short:

```
df-lean.String.-cons $a |- lean.String.-cons = ( u e. Univ |-> ( x e. NN0 |-> ( y e. ( ( lean.List ` u ) ` ( lean.Char ` u ) ) |->
    ( ( ( ( lean.List.cons ` u ) ` ( lean.Char ` u ) ) ` ( ( lean.Char.ofNat ` u ) ` ( lean.Nat.-lit ` ( lean.Nat.-ofnum ` x ) ) ) ) ` y ) ) ) ) $.
```

A literal is then `( ( lean.String.ofList ` u ) ` … )` over one `-cons` per character, each code point a decimal numeral as for `Nat` literals: `"leanprover/lean4"` begins `( ( ( lean.String.-cons ` u ) ` ; ; 1 0 8 ) ` …` and ends in `( ( lean.List.nil ` u ) ` ( lean.Char ` u ) )`. In Lean 4.36 `String` is a structure over UTF-8 bytes, so `String.ofList` brings in `List.utf8Encode` and `ByteArray`; all of it translates.

**Axioms.** `Define` handles `ConstKind.Axiom` and the quotient's built-in constants:
- An axiom whose type is a proposition is a proof, so its value is `(/)`: `lean.propext = ( u e. Univ |-> (/) )`. So is `Quot.ind`, and `Quot.sound` when an export has it.
- `Classical.choice` is defined relative to a well-ordering of the universe (see below).

**Constants proved in the model directly, not from Lean's proofs.** Every other theorem's proof is translated from its proof term. These have no proof term to translate (Lean's axioms and the kernel's quotient), or one that the translator sets aside. For each, the model proves its statement itself: a trusted step only in the sense that the statement is Lean's and the proof is ours, and every such proof is still checked by all three checkers.

| Constant | In Lean | In the model | Where |
|---|---|---|---|
| `propext` | axiom | `(/)`, a proof; its typing lemma proves that equivalent propositions are equal in `2o` | `ModelBuiltins.cs` (`DefineBuiltin`), `Propext.cs` (`PropextTyping`, from `lean-2oif`) |
| `Quot.sound` | axiom | `(/)`; under its binders, the two classes are equal | `QuotTyping.cs` (`QuotSoundHolds`) |
| `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` | the kernel's built-in quotient | classes of the least equivalence relation containing `r`, and the lift through a representative; `Quot.ind` is `(/)` | `ModelBuiltins.cs` (`DefineQuot`), `QuotTyping.cs` |
| `Classical.choice` | axiom | the least element in a well-ordering `W` of the universe, a parameter (below) | `ModelBuiltins.cs` (`DefineBuiltin`) |
| `Classical.em` | a theorem, proved from `Classical.choice`, `propext` and `Quot.sound` (Diaconescu) | proved directly: a proposition is `(/)` or `1o`, so `p ∨ ¬p` holds without choice. Lean's proof term is not translated | `PropRecursors.cs` (`EmTyping`), from #28 |
| `funext` | a theorem, proved through the quotient (`Quot.sound`, `Quot.liftOn`) | proved directly: the model's functions are ZFC functions on `⟦α⟧`, so two with equal values are equal (`eqfnfvd`). Lean's proof term is not translated; one conversion in it (an η step after `Quot.lift`'s computation rule) is beyond the translator | `QuotTyping.cs` (`FunextHolds`) |

A theorem that uses one of these depends on the model's proof of its statement, not on Lean's. Nothing else is special-cased by name: a new entry here needs a reason in this table.

**Quotients.** `Quot α r` is the set of classes of the least equivalence relation on `⟦α⟧` containing `r`. That relation is a helper constant: the intersection of every equivalence relation on `x` containing the pairs `r` relates, cut down to `x X. x`.

```
df-lean.Quot.-eqv $a |- lean.Quot.-eqv = ( u e. Univ |-> ( x e. u |-> ( y e. ( ( 2o ^m x ) ^m x ) |->
    ( ( x X. x ) i^i |^| { a e. ~P ( x X. x ) | ( { <. b , c >. | ( ( b e. x /\ c e. x ) /\ (/) e. ( ( y ` b ) ` c ) ) } C_ a /\ a Er x ) } ) ) ) ) $.
```

| Lean | `set.mm` |
|---|---|
| `Quot r` | `( x /. E )`, the classes |
| `Quot.mk r a` | `[ a ] E`, the class of `a` |
| `Quot.lift f h` | `ran ( p e. x |-> <. [ p ] E , ( f ` p ) >. )`, set.mm's function lift (`qliftval`): `f` on a representative |

None of it uses choice. `Quot.lift f h` is a function on the classes only when `f` respects `E`, which `h` ensures.

**The computation rule** `Quot.lift f h (Quot.mk r a) = f a` is a theorem, in 100,610 steps:

```
lean-Quot.lift-iota |- ( ( … /\ D e. ( C ^m A ) ) /\ E e. X_ v e. A X_ t e. A ( ( ( ( ( lean.Eq ` U ) ` C ) ` ( D ` v ) ) ` ( D ` t ) ) ^m ( ( B ` v ) ` t ) ) ) /\ F e. A )
    -> ( ( ( ( ( ( ( lean.Quot.lift ` U ) ` A ) ` B ) ` C ) ` D ) ` E ) ` ( ( ( ( lean.Quot.mk ` U ) ` A ) ` B ) ` F ) ) = ( D ` F ) )
```

1. Unfold `Quot.lift` and `Quot.mk`, then apply `qliftval`. It needs two facts.
2. **`E` is an equivalence relation.** It is an intersection of them, inside `x X. x` (`riiner`, with `intiin`).
3. **The lift is a function** (`qliftfund`), because `f` is constant on `E`'s classes. The kernel of `f`, `( `' f o. f )`, is an equivalence relation (`fcoinver`). It contains `r`, so it is one of those intersected, and `E` is inside it (`intss1`, `fcoinvbr`).
4. **The kernel contains `r` because of `h`.** For `r b c`, `h` at `b` and `c` (`fvixp`) maps `(/)` into `Eq β (f b) (f c)`, which is therefore nonempty. That `Eq` unfolds to `if ( ( f ` c ) = ( f ` b ) , 1o , (/) )` (`n0i`, `iffalse`).

The congruence prover learned the forms these definitions use: `/.`, `[ A ] R`, `ran`, `|^|`, `~P`, `i^i`, `X.`, `{ x e. A | }`, `{ <. x , y >. | }`, `C_`, `Er` and `-.`. Sethood learned `i^i`, `X.`, `ran`, `/.` and `[ A ] R`.

**Checked:** `Lean.origin`, `String.instInhabited` and `instToStringBool`; `propext`, `Quot`, `Quot.mk`, `Quot.ind` and `Quot.lift`; `Classical.choice`, `Classical.choose` and `Classical.propDecidable`; the quotient's computation rule; and the theorem that choice picks an element. Their definitions pass the definition check, and both verifiers accept the equations and the rule, in a test and in CI.

**`Classical.choice` takes a well-ordering of the universe.** The plan above said choice "becomes a fixed global choice function from `set.mm`'s axiom of choice". That can't be a `set.mm` definition:
- ZFC proves that choice functions exist, but no class term defines one. It is consistent with ZFC that no definable well-ordering of `V`, or even of `~P om`, exists.
- `set.mm` says as much at `gblacfnacd`, and its emulation of Hilbert's ε (`hta`) is relative to a well-ordering `R`.

So the well-ordering is a parameter, the way `hta` says to translate HOL's ε. A constant whose value uses choice, directly or through another constant, gets a second layer after the universe's:

```
df-lean.Classical.choice $a |- lean.Classical.choice = ( u e. Univ |-> ( v e. ~P ( u X. u ) |->
    ( x e. u |-> ( y e. ( ( lean.Nonempty ` u ) ` x ) |-> ( iota_ z e. x A. w e. x -. w v z ) ) ) ) ) $.
df-lean.Classical.propDecidable $a |- lean.Classical.propDecidable = ( u e. Univ |-> ( y e. ~P ( u X. u ) |->
    ( x e. 2o |-> ( ( ( ( lean.Classical.choice ` u ) ` y ) ` ( ( lean.Decidable ` u ) ` x ) ) ` (/) ) ) ) ) $.
```

- **`choice α h`** is `α`'s least element in the well-ordering `v`, Hilbert's ε as `hta` emulates it.
- **Using it.** A constant that depends on choice translates to `( ( lean.c ` u ) ` v )`, passing its own well-ordering on. One that doesn't is `( lean.c ` u )` as before, so nothing that avoids choice changes.
- **Equations** take the well-ordering as `W`, with the hypothesis `W e. ~P ( U X. U )`.
- **Choice picks an element.** This is a theorem, `lean-Classical.choice-spec`, in 7,179 steps:

  ```
  |- ( ( … /\ B e. ( ( lean.Nonempty ` U ) ` A ) ) /\ W We U ) -> ( ( ( ( lean.Classical.choice ` U ) ` W ) ` A ) ` B ) e. A )
  ```

  `α` is in the universe, so inside it (`grutr`, `trss`). It is nonempty, since `Nonempty α`'s condition holds (`n0i`, `iffalse`, `rexn0`). So `W` has a unique least element on it (`wereu`), and the definition picks that element (`riotacl`).

The trust story doesn't change: no new axiom, and the definitions pass the definition check. A theorem that uses choice holds for every well-ordering of the universe. ZFC proves that one exists (`weth`), so a closed statement can discharge `W We U` the way `hta`'s comment describes.

Not yet handled: an inductive type, or a packed helper (a recursive type's step or case analysis), whose definition depends on choice. Each is refused with the reason.

**The effect on `Init`:** 12,145 of 17,590 definitions now translate with everything they use, up from 11,780. String literals, axioms, quotients and choice no longer stop any definition.

| What stops a definition next | Definitions |
|---|---|
| the nested type `Lean.Syntax` | 1,513 |
| running out of set variables (set.mm has 26) | 1,059 |
| `Acc` (a premise that is a function into `Acc`) | 328 |
| a name a `set.mm` token can't hold (`'`, `?`, `₂`), over the 25 most common reasons | at least 786 |

Names with `'` or `?` were hidden behind string literals before. They need an escaping scheme for tokens, a small change to `Model.Token`.

**With the extra set variables too** (step 3, fifth part, merged after this part): 13,192 of 17,590 definitions translate with everything they use. No definition stops for lack of set variables or at a string literal.

| What stops a definition next | Definitions |
|---|---|
| the nested type `Lean.Syntax` | 1,513 |
| a name a `set.mm` token can't hold (`'`, `?`, `₂`), over the 25 most common reasons | at least 804 |
| `Acc` (a premise that is a function into `Acc`) | 328 |

## Step 3, sixth part: mutual and nested inductive types (built)

Before this part, 1,483 definitions in `Init` stopped at "`Lean.Syntax` is a mutual or nested inductive type". `Lean.Syntax` holds an `Array Syntax`, so it is nested.

**A block is one least fixed point over a tagged sum.** The types of a mutual block, `I_0 … I_n-1`, are built together. A nested block first goes through the kernel's reduction to a mutual block, the one the replayer already checks (`Nested.cs`, now exposed as `Replayer.AuxiliaryBlock`). For `Rose α`, which holds a `List (Rose α)`, that block is `Rose` and an auxiliary type standing for `List (Rose α)`. `Lean.Syntax`'s block has three types: `Syntax`, `Array Syntax` and `List Syntax`.

- **Elements** of the fixed point are pairs `<. ix , v >.`. Here `ix` is the type's index (`(/)`, `1o`, `2o`, `suc 2o`, …), and `v` is a tagged tuple, as for any inductive type.
- **The step**, `lean.I_0.-stepm`, adds `<. ix , tag(fields) >.` for every constructor of every type. A recursive field of type `t` ranges over `( X " { ix_t } )`, the values of type `t` in the last stage.
- **Each original type is its slice.** The fixed point is the union of its ω-chain of stages, as before:

  ```
  df-lean.Tm $a |- lean.Tm = ( u e. Univ |-> ( x e. u |->
      ( U_ y e. _om ( rec ( ( r e. _V |-> ( lean.Tm.-stepm ` <. <. u , <. x , (/) >. >. , r >. ) ) , (/) ) ` y ) " { (/) } ) ) ) $.
  ```

- **Constructors** build tagged tuples. An auxiliary type's constructors are the nested type's own (`List.nil`, `List.cons`), so a value of `List (Rose α)` is the same set whichever way it is read.
- **The recursors are one recursion.** `frecs ( RankLt , _V , H )` runs over every set. Its value at `a` is the tuple of every type's case analysis on `a`, `<. case_0 , <. case_1 , … (/) >. >.`, computed by `lean.I_0.-casem`. `I_t.rec`, and a nested block's `I.rec_k`, read component `t` at the major premise. A recursive field `r` of type `t'` gets component `t'` of the recursion at `r`.
- **Why every set.** The recursion runs over `_V` rather than the block, so its computation rules need no membership in it: `frr2` only needs `X e. _V`. That takes one new lemma, besides `lean-rankfr`:

  `lean-rankse $p |- { <. x , y >. | ( rank ` x ) e. ( rank ` y ) } Se _V`, in 550 steps. The sets of smaller rank than `z` all lie in `( R1 ` ( rank ` z ) )` (`rankr1ag`), which is a set.

**The computation rules** follow the recursive types' four steps:
1. **The value is in the major premise's type.**
   - For an original type, `<. ix , tag >.` is in a stage after every recursive field's (`eliun`, `lean-stagess`, the step, `rdgsuc`), and `elimasng` reads it back as a member of the slice.
   - For an auxiliary type, the value is the nested type's own constructor, in the nested type itself (`List.cons s l` in `List (Rose α)`), as for any recursive or non-recursive type.
2. **`frr2`** unfolds the recursion once, with `lean-rankfr` and `lean-rankse` on `_V`.
3. **The case analysis** is evaluated on the tag, and component `t` of the tuple is read off by the simplifier.
4. **The recursion at each recursive field** is component `t'` of the recursion there, which is `I_t'.rec` at it, since it has smaller rank (`elpredg`, `fvres`).

**Nested fields need a bridge.** `Rose.node a l` takes `l` in the real `List (Rose α)`, but the fixed point's step takes it from the auxiliary type's slice. So step 1 proves that every value of the nested type is a value of its auxiliary type: `⟦List (Rose α)⟧ C_ ( Fix " { 1o } )`.
- For a recursive nested type like `List`, this is induction over its stages (`finds`). Stage `(/)` is empty (`rdg0`). If stage `y` is in the slice, so is stage `suc y`: it is the step at stage `y` (`rdgsuc`), each constructor's part is in the slice (`iunssd`, `snssd`), and its recursive fields range over stage `y`.
- For a non-recursive one like `Array`, the constructors' parts are in the slice directly, and `Array Syntax`'s field of type `List Syntax` uses that type's bridge.
- The nested type's parameter (`Rose α`) is in `U`, because the field's type is the nested type applied to it (`elfvdm`, `dmmptss`). So these rules need no hypothesis beyond Lean's own.
- The block's bound variables are chosen apart from the nested types' definitions, so substituting their fields into the block's step never captures a variable.

**Checked** (`tests/fixtures/Mutual.lean`, exported to `mutual.ndjson`), in a test and in CI:
- the mutual block `Tm`/`Args`: the computation rules of `Tm.var`, `Tm.app`, `Args.nil` and `Args.cons`. `Tm.app`'s fields recurse into both types, through `Tm.rec` and `Args.rec`.
- the nested type `Rose`: `Rose.node` (through the bridge for `List (Rose α)`), and `Rose.rec_1` on `List.nil` and `List.cons`. `List.cons`'s head recurses through `Rose.rec` and its tail through `Rose.rec_1`.

Both verifiers accept them, and every definition passes the definition check. The flat proofs are long, from 319,000 steps (`Args.nil`) to 1,643,000 (`Rose.rec_1` on `List.cons`); compressed, `mutual.mm` is 267 KB. Generating them takes about 25 minutes of CPU, mostly in the prover's flat proof search. `Lean.Syntax`'s types, constructors and recursors are defined the same way (a test checks them, from `syntax.ndjson`).

**A fix on the way.** The recursors' definitional equations exposed a `$d` bug in the sethood prover. When two minor premises both bind `w` (`X_ w e. …`), a hypothesis mentioning `w` was carried under `ralrimivw` over `w`. It now drops hypotheses the term doesn't use before going under a binder.

**Not yet handled:** mutual or nested inductive propositions and indexed families, nested occurrences inside a nested type that is itself mutual, nested types with more than one parameter in computation rules (the bridge needs each parameter in `U`), and nested types that contain each other. Each is refused with the reason.

**The effect on `Init`:** 13,953 of 17,590 definitions now translate with everything they use, up from 13,192 on the same code without this part (all of PRs #1–#4 merged). No inductive type stops any definition any more. Of the 1,513 definitions `Lean.Syntax` stopped, 761 now translate; most of the others stop next at a name a token can't hold, such as `Lean.Syntax.getPos?`.

| What stops a definition next | Definitions |
|---|---|
| a name a `set.mm` token can't hold (`'`, `?`, `₂`) | at least 1,494, over the 25 most common reasons (the largest: `BitVec.extractLsb'` 373, `Lean.Syntax.getPos?` 296) |
| `Acc` (a premise that is a function into `Acc`) | 334 |

## Bridge theorems: the model's `Nat` is `NN0` (built)

`tenet-zfc nat-bridge` proves that `F = ( `' lean.Nat.-ofnum o. `' lean.Nat.-lit )` is a bijection from the model's `Nat` onto `NN0`. It takes zero to `0`, `succ` to `+ 1` and each literal to its numeral. Any function with `Nat.add`'s computation rules is `+` through `F`. Lean's `2 + 2 = 4`, read in the model, is proved equivalent to `set.mm`'s `( 2 + 2 ) = 4`. Milestone 2's table entries for `Nat` become these theorems. All three checkers accept the output, and CI runs them.

**A limit found on the way.** In the one-universe model, `⟦Nat.below⟧` is `(/)` everywhere. Its motive returns `U`, and `U e. U` is impossible. So `⟦Nat.add⟧`, compiled through `brecOn`, doesn't satisfy its own computation rules, and neither does any other structurally recursive definition. Both the motive lemma and the collapse of `Nat.below` are proved, and the bridge for `Nat.add` takes the rules as hypotheses until milestone 4 separates universe levels. See [bridges.md](bridges.md).

## Theorems through the model (built: a starter library of 28 `Nat` and `List` theorems)

Until now no Lean theorem was proved through the generic model; milestone 2's `2 + 2 = 4` and `List.length_append` went through a hand-written table. `tenet-zfc theorem <export> <set.mm> <out.mm> <name>…` (`TheoremTranslator.cs`) now proves Lean theorems from their proof terms, in the model's own terms.

### First, a gap in the model: one universe makes `Nat.add` empty

Every function `Init` defines by structural recursion went to `(/)` in the model. So `Nat.add_zero` (`n + 0 = n`) was false there for `n ≠ 0`, and `⟦Nat.add⟧ = +` couldn't be proved.

- Structural recursion compiles to `Nat.brecOn`, whose functional takes an argument of type `Nat.below motive t`.
- `Nat.below` is `Nat.rec` at the motive `fun _ => Sort (max 1 u)`, which translates to `( z e. ( lean.Nat ` u ) |-> u )`.
- The recursor's motives range over `( u ^m ( lean.Nat ` u ) )`. That motive is in it only if `u e. u`, which is false. So `⟦Nat.below⟧` is a map applied outside its domain, `(/)`.
- From there `Nat.brecOn.go`'s motive is `(/)` everywhere, its minor premise can't be in it, and `⟦Nat.brecOn …⟧ = ( 1st ` ( 2nd ` (/) ) ) = (/)`.

The cause is the one universe for every level: large elimination into `Sort (u+1)` needs `Sort u ∈ Sort (u+1)`.

### Tower mode (`Universes.cs`, `Monomorph.cs`)

The fix is the tower, now the model's default (`new Model(…)`, `define`, `nat-bridge`, `model-survey`); `--single-universe` (`tower: false`) keeps the old model for what still needs it:

- **A tower of universes.** The universe argument ranges over `lean.-tower`, a new definition:

  ```
  df-lean.-tower $a |- lean.-tower = { f | ( ( f : _om --> Univ /\ _om e. ( f ` (/) ) ) /\ A. n e. _om ( f ` n ) e. ( f ` suc n ) ) } $.
  ```

  An increasing ω-sequence of Grothendieck universes, the first containing ω. `Prop` is `2o`, and `Sort (k+1)` is `( U ` k )` for a concrete level `k`.
- **Monomorphization.** Each constant used at concrete levels becomes its own constant, `c.{l1,l2}` (labels write it `c.ul1_l2`, since labels can't hold braces). A recursor's motive level stays a parameter, and it means the whole tower, `U. ran U`. It occurs only as the motive's codomain, so one recursor per type instance serves every elimination level.
- **Π-types into `Prop` are propositions**, `if ( A. x e. ⟦A⟧ (/) e. ⟦B⟧ , 1o , (/) )`, rather than sets of functions. A proof, `(/)`, is then in a Π-proposition exactly when it holds, as it is in any other proposition.

`Nat.below.{1}`'s motive is now `( z e. ( lean.Nat ` u ) |-> ( u ` (/) ) )`, in `( U. ran u ^m ( lean.Nat ` u ) )`. The definitions pass the definition check, and the definitional equations and computation rules verify as before.

**What a theorem assumes.** `U e. lean.-tower`. ZFC doesn't prove that such a tower exists (it needs inaccessible cardinals), so, as before, a theorem holds in every model of the hypotheses. It adds no axiom.

### Tower mode as the default

Since tower mode makes structurally recursive definitions mean what Lean means, it is the default everywhere:

- **`define`** monomorphizes, then translates. A constant's universe parameters are set to 0, as the spec's universe analysis says, unless its name gives levels: `Eq.{1}` is `Eq` at `Type`. Level 0 makes a `Sort u` parameter `Prop`, so `id.{0}` is `id` on proofs and translates to `(/)`; CI asks for `id.{1}`, `Function.comp.{1,1,1}`, `Eq.{1}` and `Nonempty.{1}`. A recursor's motive level may be left out: `Eq.rec.{1}` is the recursor of `Eq.{1}`. In a shell, quote such names: bash expands `Function.comp.{1,1,1}` into three words.
- **Nested blocks.** `Monomorph` now also instantiates a nested block's auxiliary recursors: `Rose.rec_1` becomes `Rose.{0}.rec_1`, beside `Rose.{0}.rec`.
- **`nat-bridge`** runs in the tower and proves `Nat.add`'s computation rules, so `⟦Nat.add⟧ = +` has no hypotheses left ([bridges.md](bridges.md#natadds-computation-rules-proved)).
- **`model-survey`** monomorphizes each definition at level 0 before translating it (below).
- **`--single-universe`** (anywhere on the command line) gives the old model, kept for comparison. Quotients and `Classical.choice` needed it until they were brought into the tower ([below](#quotients-and-choice-in-the-tower-built)). `--tower` is still accepted, and does nothing.

Every fixture CI translates (`model`, `ind`, `props`, `rec`, `tree`, `natle`, `setvars`, `strings`, `mutual`, and since quotients and choice moved into the tower, `axioms`) passes metamath-exe, mmverify.py and mmj2's `definitionCheck` in tower mode. One instance is refused that the one-universe model translated: the computation rule of `Eq.refl.{0}` and `HEq.refl.{0}`, equality of proofs, whose field is a proof (`no hypothesis (/) e. A`). At `Eq.{1}` both translate.

### `model-survey` in the tower

`model-survey` now monomorphizes each definition at level 0, then translates it in the tower. On Lean 4.36's `Init`, **14,105 of 17,590 definitions** translate with everything they use, against 13,958 in the one-universe model on the same code before this change. That is 147 more, although the definitions that reach quotients or `Classical.choice` (95 counted first under those two reasons) are now refused. The first reasons for the rest, from the 25 most common:

| Definitions | First reason |
|---|---|
| 1,368 or more | a name with characters a `set.mm` token can't hold (`'`, `?`, `₂`): `BitVec.extractLsb'` 338, `Lean.Syntax.getPos?` 301, … |
| 268 + 9 | `Acc.intro`: a premise that is a function into the type, so its stages must go beyond ω |
| 58 + 37 | `Classical.choice`, `Quot`: not in the tower model yet |
| 56 | a constant not in the export |

The first run found a bug in the change: a nested block's auxiliary recursor (`Lean.Syntax.rec_1`, over `Array Syntax`) has computation rules on the nested type's constructors (`Array.mk`), at the levels the nesting uses, not the block's. `Monomorph` now reads those levels from the recursor's type. Before the fix the count was 12,542, with 3,253 definitions stopped there.

### Each output states its assumptions

The spec's universe-analysis stage asks every output to say which universes it uses, and which declarations need them. Each output of `define`, `theorem` and `nat-bridge` now starts with that, after its title (`Model.Assumptions`, `Writer.Assumptions`). The header of CI's `nat-bridge` output, with `Nat.add_zero` and `Nat.zero_add`:

```
$(
Assumptions (the universe analysis of docs/spec.md).
Universes: a tower U of Grothendieck universes. Each theorem has the hypothesis U e. lean.-tower: U is
an increasing omega-sequence of Grothendieck universes, the first containing omega, and Lean's Sort (k+1)
is ( U ` k ). ZFC does not prove that such a tower exists (that needs inaccessible cardinals), so each
theorem holds in every model of ZFC that has one. No axiom is added.
Levels used: 2 universes, ( U ` (/) ) to ( U ` 1o ) (Lean's Type 0 to Type 1).
( U ` (/) ) (Type 0) is used directly by: PProd.{1,1}, PProd.mk.{1,1}, PProd.{1,1}.rec, Nat.below.{1},
  Nat.brecOn.go.{1}, Nat.brecOn.{1}, Nat.casesOn.{1}, Nat.add.match_1.{1}, Eq.{1}, Eq.refl.{1}, Eq.{1}.rec,
  HAdd.{0,0,0}, HAdd.mk.{0,0,0}, HAdd.{0,0,0}.rec, HAdd.hAdd.{0,0,0}, Add.{0}, Add.mk.{0}, Add.{0}.rec,
  Add.add.{0}, instHAdd.{0}, OfNat.{0}, OfNat.mk.{0}, OfNat.{0}.rec, OfNat.ofNat.{0}, PProd.{0,1},
  PProd.mk.{0,1}, PProd.{0,1}.rec, Nat.below.{0}.
( U ` 1o ) (Type 1) is used directly by: outParam.{2}.
U. ran U, the whole tower, is the codomain of the motives of: Nat.rec, PUnit.{1}.rec, PProd.{1,1}.rec,
  PProd.rec, Eq.{1}.rec, HAdd.{0,0,0}.rec, HAdd.rec, Add.{0}.rec, Add.rec, OfNat.{0}.rec, OfNat.rec,
  PProd.{0,1}.rec.
  (a recursor's motive level is left open, so one recursor serves every elimination level)
U. ran U also stands for a universe parameter left open, in: PProd, PProd.mk, outParam, HAdd, HAdd.mk, Add,
  Add.mk, OfNat, OfNat.mk.
  (a projection names its structure without universe levels, so the structure, and what its type uses, is defined with them open)
$)
```

- **Levels used** counts the tower's levels that some definition names, `( U ` k )` for Lean's `Type k`. One level means one universe, the first, which contains ω. Here `outParam.{2}`, the identity on `Type 1` that marks an output parameter of a class, names the second level, so the output uses two. A definition counts when it uses the level directly; one that only uses other constants needs what they need.
- **The whole tower** appears where a level is left open: a recursor's motive level (one recursor serves every elimination level), and a structure that a projection names. A projection carries no universe levels, so its structure isn't monomorphized; that structure, and what its type uses (here `outParam`), is translated with its parameters ranging over the whole tower.
- A one-universe output says instead that it has the hypothesis `U e. Univ`, and that structurally recursive definitions collapse in it.

### Quotients and choice in the tower (built)

Quotients and `Classical.choice` were written for one universe: `Quot`'s relation over `U`, and a well-ordering of `U`. They are now in the tower, so every output uses the one model, and no CI fixture needs `--single-universe`.

**Quotients, at each level.** Monomorphization makes `Quot.{k}`, `Quot.mk.{k}` and `Quot.lift.{k,l}`, and each is defined at its levels. The least equivalence relation is one helper for every level: its α ranges over the tower's union, `U. ran u`, as `Quot`'s own type says before monomorphization.

```
df-lean.Quot.-eqv $a |- lean.Quot.-eqv = ( u e. lean.-tower |-> ( x e. U. ran u |-> ( y e. ( ( 2o ^m x ) ^m x ) |->
    ( ( x X. x ) i^i |^| { a e. ~P ( x X. x ) | ( { <. b , c >. | ( ( b e. x /\ c e. x ) /\ (/) e. ( ( y ` b ) ` c ) ) } C_ a /\ a Er x ) } ) ) ) ) $.
df-lean.Quot.u1 $a |- lean.Quot.{1} = ( u e. lean.-tower |-> ( x e. ( u ` (/) ) |-> ( y e. ( ( 2o ^m x ) ^m x ) |->
    ( x /. ( ( ( lean.Quot.-eqv ` u ) ` x ) ` y ) ) ) ) ) $.
```

- **Level 0.** `Quot.{0}` is a quotient of a proposition, itself a proposition. The classes of `1o` would be `{ 1o }`, which isn't in `2o`, so `Quot α r` is `α` itself. `Quot.mk.{0}` is then a proof, `(/)`, and `Quot.lift.{0,l}` is `f`.
- **`Quot.lift`'s `h`** is a proposition in the tower, `if ( A. v e. x (/) e. if ( … ) , 1o , (/) )`, not a set of functions. The computation rule reads it by instantiating each `A.` (`rspcv`, so no `$d` ties the bound variable to the context).
- **The computation rule** `Quot.lift f h (Quot.mk r a) = f a` is proved for `Quot.lift.{k,l}` with `Quot.mk.{k}`, `k, l ≥ 1`. Unfolding the helper at `A e. ( U ` k )` needs `A e. U. ran U`, which the tower gives (`( U ` k ) C_ U. ran U`).
- **`$d` lists.** The tower lemmas bring in `lean.-tower`'s bound variable `n`, so the rule's and choice's `$d` lists now also take what their proofs need (`DistinctVars.Required`).

**Typing, for theorems.** The theorem translator types each constant by a lemma. The quotient's lemmas, for `k ≥ 1` and at level 0:

| Constant | Typing |
|---|---|
| `Quot.{k}` | `( A /. R ) e. ( U ` j )`: it is inside `~P A` (`qsss`, since `R` is an equivalence relation), which is in the universe (`grupw`, `gruss`) |
| `Quot.mk.{k}` | `[ C ] R e. ( A /. R )` (`ecelqsw`), and `( A /. R )` is `⟦Quot r⟧` |
| `Quot.lift.{k,l}` | the lift is a function (`qliftfund`, because of `h`, as for the rule), from the classes to `β` (`qliftf`), so it is in `( β ^m ⟦Quot r⟧ )` (`elmapg`) |
| `Quot.ind.{k}` | a proof, so its statement must hold: `q` is a class `[ z ] R` of some `z` in `α` (`elqsi`); the hypothesis at `z` gives `β (Quot.mk r z)`, and `Quot.mk r z` unfolds to `[ z ] R`, that is `q` (`rexlimdva`) |

The computation rule is also a conversion step, as a recursor's rule at a constructor is, so `Quot.liftBeta`, which Lean proves by `rfl`, goes through. `theorem` now takes levels in a name, as `define` does: `'Quot.inductionOn.{1}'`. CI proves `Quot.inductionOn`, `Quot.exists_rep`, `Quot.liftBeta` and `Quot.indBeta` at level 0, and `Quot.inductionOn.{1}`, `Quot.liftBeta.{1,1}` and `Quot.indBeta.{1}` (`quotthm.ndjson`). `Quot.exists_rep.{1}` gets past every quotient lemma, and stops at `Exists.intro.{1}`, a constructor of a proposition with a data field, which the translator doesn't type yet.

**Choice, from one well-ordering of the tower's union.** `Classical.choice.{k}` takes a well-ordering `W` of `U. ran u`, not one per level. The union holds every level's types, and one parameter keeps the definitions as they were: a constant that depends on choice gets one layer after the universe's, `( v e. ~P ( U. ran u X. U. ran u ) |-> … )`.

```
df-lean.Classical.choice.u1 $a |- lean.Classical.choice.{1} = ( u e. lean.-tower |-> ( v e. ~P ( U. ran u X. U. ran u ) |->
    ( x e. ( u ` (/) ) |-> ( y e. ( ( lean.Nonempty.{1} ` u ) ` x ) |-> ( iota_ z e. x A. w e. x -. w v z ) ) ) ) ) $.
```

Choice picks an element given `W We U. ran U`: `α` is in its level, which is transitive, so `α C_ ( U ` k ) C_ U. ran U`, and `W` has a unique least element on it (`wereu`). `Classical.choice.{0}`, choice of a proof, is itself a proof, `(/)`. The definitions pass the definition check.

Each output that uses choice says so in its header, after the universes:

```
Choice: Classical.choice is the least element in a well-ordering W of U. ran U, the tower's union, so one
well-ordering serves every level. ZFC defines no global choice function, so W is a parameter (as set.mm's hta
emulates Hilbert's epsilon): each constant below takes W e. ~P ( U. ran U X. U. ran U ) after U, and a theorem that
needs choice to pick an element has the hypothesis W We U. ran U. ZFC proves such a W exists (weth), so no axiom is added.
Constants that take W: Classical.choice.{1}, Classical.propDecidable.
```

**Checked:** CI translates `axioms.ndjson` in the tower (`propext`, `Quot.{1}`, `Quot.mk.{1}`, `Quot.ind.{1}`, `Quot.lift.{1,1}` with its computation rule, `Quot.{0}`, `Quot.lift.{0,1}`, `Classical.choice.{1}` with its spec, `Classical.choose.{1}`, `Classical.propDecidable`), and the one-universe version beside it for comparison. Both outputs, and the quotient theorems, pass metamath-exe, mmverify.py and `scripts/check-definitions`.

**Theorems through choice** were refused until [Choice in theorems](#choice-in-theorems-built) below: they now carry `W` and `W We U. ran U` as hypotheses.

**`model-survey` in the tower, after this change:** on Lean 4.36's `Init`, **14,091 of 17,590 definitions** translate with everything they use. No definition stops at a quotient or at `Classical.choice` any more; before, 95 were counted first under those two reasons. The earlier figure, 14,105, was measured before the refusal of definitions too large for mmj2's definition check (from the Init-wide run), which now stops at least 105 among the 25 most common reasons. So the two runs aren't on the same code, and the difference isn't attributed to this change. The first reasons now:

| Definitions | First reason |
|---|---|
| 1,300 or more | a name with characters a `set.mm` token can't hold (`'`, `?`, `₂`) |
| 268 | `Acc.intro`: a premise that is a function into the type |
| 105 or more | a definition larger than mmj2's definition check can hold |

### How a theorem is proved

The model is meant to be sound for Lean's typing: if `Γ ⊢ e : T` then `⟦e⟧ ∈ ⟦T⟧`. A proof `p : P` translates to `(/)`, so translating the typing of `p` proves `(/) e. ⟦P⟧`: the statement holds in the model. The output is

```
|- ( ( U e. lean.-tower /\ A e. ⟦T1⟧ /\ … ) -> (/) e. ⟦statement⟧ )
```

with the statement's leading binders opened as hypotheses: `A e. ⟦T⟧` for data, `(/) e. ⟦P⟧` for a hypothesis.

**Typing becomes membership.**

| Lean | `set.mm` step |
|---|---|
| `f a`, `f : (x : A) → B` | `fvixp`, or `elmapi` and `ffvelcdmd` for a non-dependent arrow |
| `h a`, `h` a proof of a Π-proposition | `lean-prop` (below), then `rspcdv` |
| `fun x => b` | `ralrimiva`, then `mptelixpg` or `fmpt` and `elmapd` |
| a proof `fun x => b` | `ralrimiva`, then `lean-prop` |
| `s.i` | `lean-proj-S-i`: down the structure's unions (`eliun`, `rexlimdva`) to `s = tuple` (`elsni`) |
| a constant `c` | `lean-ty-c`, a typing lemma proved once (below) |
| a sort, a type as an argument | `UniverseMembership.cs`: closure of `( U ` k )` under pairs, singletons, unions and function spaces (`gruop`, `grusn`, `gruun`, `gruiun`, `grumap`) |
| a literal `n` | as `Nat.zero` or `Nat.succ (n-1)` (below) |

**Conversions become equations.** Where Lean checks `T ≡ T'`, the translator proves `( ph -> ⟦T⟧ = ⟦T'⟧ )` by normalizing both sides:
- beta: `fvmptd3`, with the argument's membership in the domain;
- delta: the constant's definition;
- iota: the constructor's computation rule, `lean-iota-c`;
- projections: the constructor's equation, then `op1stg` and `op2ndg`;
- Nat literals: `( lean.Nat.-lit ` ( lean.Nat.-ofnum ` 0 ) ) = ( lean.Nat.zero ` U )`, and so on, through `set.mm`'s isomorphism of `_om` and `NN0` (`om2uzf1oi`, `f1ocnvfv`, `frsuc`);
- congruence on applications, projections and Π-types (`fveq12d`, `ixpeq2dva`, `ralbidva`, `ixpconstg`).

Texts that differ only in the names of bound variables are equal by `Alpha.cs` (`cbvmptv`, `cbvixpv`, `cbviunv`, `cbvralvw` and congruence).

**Each constant is typed once**, by a lemma in the output:
- **definitions and theorems:** their value, typed;
- **constructors:** their tuple is in the type (`lean-in-c`, the first step of the computation rule's proof);
- **inductive types:** their sets are in the universe of their sort. A recursive type's stages are, by induction over ω (`finds2`);
- **recursors:** `lean-recty-I`, `⟦I params⟧ C_ { t | ( R ` t ) e. ( B ` t ) }` for the recursor `R` and motive `B`. Each stage is a subset by `finds2`; a constructor's tuple is in it by its computation rule and its minor premise's type;
- **recursors into `Prop`** (induction): `lean-ind-I`, from `lean-recty-I` with each minor premise, a proof, replaced by a witness of its data type: the map that is `(/)` everywhere. It is in that type because each motive value it lands in holds, by the minor premise;
- **`Eq.rec` into `Prop`** (substitution): `lean-subst-Eq`. The major premise holds, so `b = a`, and the motive at `b` is the motive at `a`.

Three small lemmas are proved once per output: `lean-tw` (what the tower hypothesis says) with `lean-tw-u`, `lean-tw-s` and `lean-tw-om`; `lean-prop`, `|- ( (/) e. if ( ph , 1o , (/) ) <-> ph )`; and `lean-pf`, `|- ( ( A e. 2o /\ B e. A ) -> (/) e. A )`, so that a member of a proposition makes it hold.

**Distinct variables.** Each lemma carries exactly the `$d` conditions its proof needs, computed by replaying the proof (`Distinct.cs`). A blanket `$d` over all its variables would stop the lemma being used with a term that binds one of them. Where a lemma needs a bound variable distinct from a class variable, the term is renamed apart first and brought back by alpha-equivalence. The replay also checks every step's hypotheses, so a broken proof fails where it is made, not in a verifier.

### Results: a starter library

`tests/fixtures/library.ndjson` is `leanout Init -- <the 30 names below>` (Lean 4.36.0): 30 theorems of `Init` about `Nat` and `List` with their dependencies. (`tests/fixtures/theorems.ndjson`, the first four, is kept for the older tests.) Universe-polymorphic theorems are proved at level 0, as `List.{0}`.

**28 of the 30 are proved, and all 28 pass metamath-exe, mmverify.py and mmj2's `definitionCheck`.** They were proved in one run, in the order below, so that each reuses the lemmas the ones before it wrote: 472 s of CPU (628 s on a shared, loaded machine), 3.6 GB at most, a 17.6 MB output. A theorem's time includes the lemmas it was the first to need.

| Theorem | Proof term | New lemmas (flat steps) | Theorem (flat steps) | Time |
|---|---|---|---|---|
| `Nat.add_zero` | `rfl`: `Nat.add` through `Nat.brecOn` and `Nat.rec`, the literal `0` | 45 (1,173,115) | 1,665,317 | 4.6 s |
| `Nat.zero_add` | `Nat.brecOn` into `Prop`, a matcher, `congrArg` | 16 (21,681,229) | 69,124 | 5.7 s |
| `Nat.succ_add` | `Nat.brecOn` into `Prop`, a matcher, `congrArg` | 2 (192,723,944) | 105,589 | 19.0 s |
| `Nat.add_succ` | `rfl` | 0 | 4,614,022 | 1.4 s |
| `Nat.add_one` | `rfl`, the literal `1` | 0 | 5,775,076 | 1.4 s |
| `Nat.succ_eq_add_one` | `rfl` | 0 | 5,786,035 | 0.9 s |
| `Nat.add_comm` | `Nat.brecOn` into `Prop`, a matcher, `Eq.mpr` rewrites by `Nat.succ_add`, `Nat.zero_add` | 7 (209,789,453) | 95,697 | 11.4 s |
| `Nat.add_assoc` | `Nat.brecOn` into `Prop`, a matcher, `congrArg` | 2 (259,306,760) | 216,635 | 13.1 s |
| `Nat.add_left_comm` | `Eq.mpr`, `Eq.symm` and `congrArg` rewrites by `Nat.add_assoc`, `Nat.add_comm` | 2 (380,338) | 765,024 | 0.4 s |
| `Nat.add_right_comm` | the same | 0 | 765,830 | 0.2 s |
| `Nat.pred_succ` | `rfl` | 2 (96,960) | 174,005 | 0.2 s |
| `Nat.pred_zero` | `rfl` | 0 | 159,380 | 0.1 s |
| `Nat.sub_zero` | `rfl`: `Nat.sub` | 13 (485,795) | 1,740,137 | 1.0 s |
| `Nat.succ_sub_succ` | `Nat.succ_sub_succ_eq_sub`: `Nat.rec` into `Prop`, `Nat.pred`, `congrArg` | 3 (62,648,804) | 4,224 | 173.5 s |
| `Nat.mul_zero` | `rfl`: `Nat.mul` | 12 (380,947) | 1,785,153 | 4.0 s |
| `Nat.mul_succ` | `rfl` | 0 | 5,328,171 | 7.1 s |
| `Nat.zero_mul` | `Nat.brecOn` into `Prop`, a matcher | 4 (22,957,321) | 86,827 | 21.7 s |
| `List.length_nil` | `rfl`: `List.length` through `List.rec` | 18 (2,124,991) | 2,602,126 | 16.3 s |
| `List.length_cons` | `rfl` | 4 (5,336) | 7,944,536 | 4.7 s |
| `List.length_append` | `List.rec` into `Prop`, `congr`, `of_eq_true`, `eq_self`, `Nat.succ_add`, `Nat.zero_add` | 35 (1,510,975) | 664,087,295 | 117.7 s |
| `List.nil_append` | `rfl`: `List.append` | 3 (4,002) | 3,780,365 | 2.5 s |
| `List.cons_append` | `rfl` | 4 (5,336) | 11,362,647 | 5.2 s |
| `List.append_nil` | `List.rec` into `Prop`, `congrArg`, `of_eq_true`, `eq_self` | 6 (8,004) | 21,490,119 | 6.5 s |
| `List.append_assoc` | `List.rec` into `Prop`, `congrArg`, `of_eq_true`, `eq_self` | 89 (118,726) | 217,608,137 | 78.3 s |
| `List.map_nil` | `id`, `rfl`: `List.map` | 5 (554,774) | 3,046,744 | 3.1 s |
| `List.map_cons` | `id`, `rfl` | 4 (5,336) | 9,764,298 | 2.7 s |
| `List.length_map` | `List.rec` into `Prop`, `congrArg`, `of_eq_true`, `eq_self` | 22 (29,348) | 476,337,219 | 90.4 s |
| `List.reverse_nil` | `rfl`: `List.reverse` | 7 (879,714) | 3,487,318 | 6.9 s |


"Flat steps" is the length a proof would have written out flat; the output is compressed, and shares far more (see below). `List.length_append` now goes through the model too, replacing milestone 2's hand table for it; the old path (`emit` on `lenapp.ndjson`) still works and is still checked in CI.

CI also proves `Nat.add_zero` and `Nat.zero_add` with the Nat bridge, which restates them in `NN0` (`nat-bridge … Nat.add_zero Nat.zero_add`; see [bridges.md](bridges.md#leans-theorems-restated-in-setmms-arithmetic)).

**Refused, with the reason:**
- `Nat.succ_ne_zero`: its proof (`of_eq_true`, `Nat.beq`, `False.rec`) reaches a membership whose type text is a motive applied to an argument, `( ( y e. ( lean.Bool ` U ) |-> 2o ) ` … )`, where the Lean type is already reduced to `Prop`. Conversions compare a membership's text with its Lean type up to the names of bound variables only; this one needs a beta step on the text side, with the argument's typing.
- `Nat.le_refl`: `Nat.le` is an inductive proposition with an index, translated as a least fixed point; showing a constructor's case of it (here `Nat.le.refl`) is not built yet (the cases are a union over stages, not a disjunction).

Beyond these: constants that aren't theorems; universe levels above 4; Nat literals above 10; recursors with indices or several motives (other than one-constructor propositions like `Eq`, by substitution); axioms other than `propext`; nested and mutual types (left to the model).

`propext` holds in the model and is typed by a lemma (`Propext.cs`): a proposition is `(/)` or `1o` (`lean-2oif`, `|- ( A e. 2o -> A = if ( (/) e. A , 1o , (/) ) )`), so two that hold together are equal. A member of a proposition is `(/)` (`lean-pf0`), which induction on a proposition needs (`False.rec`); a type with no constructors is empty, so its recursor's typing is `(/) C_ …` (`0ss`).

CI proves the quick 18 (everything but the induction-heavy theorems: 46 s here) into one output on every pull request and checks it with all three checkers. A separate job, `theorem-library`, proves all 28 and checks them; it runs by hand (`workflow_dispatch`) and weekly.

`Nat.add_zero`'s statement, as proved:

```
|- ( ( U e. lean.-tower /\ A e. ( lean.Nat ` U ) ) -> (/) e. ( ( ( ( lean.Eq.{1} ` U ) ` ( lean.Nat ` U ) ) `
     ( ( ( ( ( ( ( lean.HAdd.hAdd.{0,0,0} ` U ) ` ( lean.Nat ` U ) ) ` ( lean.Nat ` U ) ) ` ( lean.Nat ` U ) ) `
         ( ( ( lean.instHAdd.{0} ` U ) ` ( lean.Nat ` U ) ) ` ( lean.instAddNat ` U ) ) ) ` A ) `
       ( ( ( ( lean.OfNat.ofNat.{0} ` U ) ` ( lean.Nat ` U ) ) ` ( lean.Nat.-lit ` ( lean.Nat.-ofnum ` 0 ) ) ) `
         ( ( lean.instOfNatNat ` U ) ` ( lean.Nat.-lit ` ( lean.Nat.-ofnum ` 0 ) ) ) ) ) ) ` A ) )
```

That is, `A + 0 = A` in the model, with `+` as Lean defines it. `nat-bridge … Nat.add_zero` restates it as `( ( U e. lean.-tower /\ A e. NN0 ) -> ( A + 0 ) = A )` in `set.mm`'s arithmetic, through the bridge theorem `⟦Nat.add⟧ = +`, which tower mode made provable ([bridges.md](bridges.md#leans-theorems-restated-in-setmms-arithmetic)).

### Speed: the parser, then sharing

The first two theorems took 6 and 15 minutes. Profiling (`TENET_PROFILE=1` prints the time spent in each part, `Prof.cs`) showed that the size of the proofs was not the cost: **parsing** was, 218 of `Nat.add_zero`'s 223 seconds, in 113,607 calls. `set.mm`'s parser tried every syntax rule at every position of a term thousands of symbols long. Three changes in `Metamath.cs`:

- **The parser tries only the rules that can start where it is**: those whose first symbol is the next symbol, and those that start with a variable.
- **Every rendered subtree is a cached parse of its text.** Proofs take terms apart and put them back together all the time, and the pieces they parse again are subtrees of terms already parsed.
- **A class term that starts with `(` ends at its `)`**: a known parse of that span is looked up before parsing it.

Then, to share types between steps as Lean's kernel does:

- **Shared subproofs** (`SharedProofs.cs`, `Prover.Sharing`): each proof longer than 48 steps, and each syntax proof longer than 12, becomes one shared step `@n`, made once (equal ones are the same step). A proof is then a DAG: building one costs its distinct steps, not its flat length, and the compressor, the distinct-variable replay and the renaming of a lemma's variables all work on the DAG without expanding it. `List.length_append`'s theorem is 664 million flat steps; it is never written out flat.
- **Memberships are remembered per context**: a term typed twice under the same hypotheses (terms are hash-consed) is proved once, as Lean caches inferred types.

| | before | after |
|---|---|---|
| `Nat.add_zero` alone | 209 s (161 s CPU), 0.96 GB | 6.1 s (6.7 s CPU), 0.43 GB |
| `Nat.zero_add` alone | 304 s (311 s CPU), 3.8 GB (15 min when first measured) | 11.1 s (11.8 s CPU), 0.72 GB |
| `Nat.succ_add` | didn't finish (its `Nat.succ_add._f` typing lemma: 192.5 million flat steps) | 19 s in the library run |
| `List.length_append` | stopped after more than an hour | 118 s in the library run |

Same proofs, same outputs (both checked); measured on an Apple-silicon Mac shared with other jobs. Lemmas are shared across the theorems of one run, so a library is best proved in one command. The remaining time goes mostly to conversions (`ConvText`) and to the parses they still miss.

## The Init-wide run (built)

Until now only small fixtures had been emitted and verified; `model-survey` only checks that definitions translate, in dry-run mode. This run emits and verifies everything the model handles in `Init`.

**Universes.** The run below was made in the one-universe model, before the tower became the default. `define-all` now follows the default: each chunk monomorphizes the export afresh, defines each constant's instance with its universe parameters at 0 (`c.{0,…}`), and states its assumptions in its header. `--single-universe` reproduces the run as recorded. The counts below have not been remeasured in the tower; [the run below](#the-init-wide-run-again-built) remeasures most of them, with names escaped and `Acc`; `model-survey` in the tower gives 14,105 definitions that translate, against 13,958 in one universe ([above](#model-survey-in-the-tower)).

**The tools.**
- `tenet-zfc define-all <export> <set.mm> <outdir> [--chunk-size N] [--chunks a,b-c] [--jobs N] [--budget s]` targets every definition, opaque constant, inductive type, constructor and recursor that isn't unsafe, in export order. Each constant gets its definitional equation; each constructor also gets its recursor's computation rule. The output is a chunk per N constants. Each chunk is a standalone `.mm` that includes set.mm and defines everything its constants use (a fresh model and database per chunk), so chunks verify independently. A refusal or failure is recorded per constant in `chunk-NNNN.tsv` with its reason, and the run goes on. `--budget` caps the time per constant; the prover and the type inferencer enforce it.
- `scripts/verify-all [-j N] <outdir>` runs the three checkers on every chunk in parallel:
  - metamath-exe, `verify proof lean-*` (set.mm's own proofs are checked once, in CI);
  - mmverify.py, from the chunk's first `$p`;
  - `scripts/check-definitions`.

  It records pass or fail, size, times and failing labels per chunk. It is incremental, so a long run can be verified as its chunks appear. Fed a corrupted proof, all three checkers rejected it and the failing label was reported.
- `scripts/summarize-all <outdir>` gives the totals below.
- CI runs `define-all` and `verify-all` on `natle.ndjson`, in two chunks.

**The result.** `Init` from Lean 4.36.0, 19,885 constants in 40 chunks of 500. Every chunk passes all three checkers.

| | Constants | Translated, equation verified | Refused | Errors |
|---|---|---|---|---|
| definitions | 17,590 | 13,931 | 3,654 | 5 |
| constructors | 828 | 755 | 73 | 0 |
| recursors | 608 | 546 | 60 | 2 |
| inductive types | 606 | 545 | 61 | 0 |
| opaque constants | 253 | 181 | 72 | 0 |
| **all** | **19,885** | **15,958** | **3,920** | **7** |

- **Equations:** 15,958 emitted, 15,958 verified.
- **Computation rules:** 471 emitted, 471 verified. Another 126 constructors need none: their recursors eliminate only into `Prop`, so both sides are proofs. 149 were refused and 9 failed (below).
- **Rejected by a checker:** none. Seven computation rules, `Lean.ParserDescr`'s, have proof steps longer than mmj2 can hold. Those seven are checked by metamath-exe and mmverify.py only (see the limits below).

`model-survey` counted 12,145 definitions translating before nested and mutual types landed; with them, 13,931 now translate with a verified equation.

**Why the rest don't translate** (refusals, failures, and refused computation rules):

| Reason | Constants |
|---|---|
| the name has characters a set.mm token can't hold (`'`, `?`, `₂`, hygienic `_@`) | 3,397 |
| `Acc`, and the well-founded recursion built on it (a premise that is a function into `Acc`) | 379 |
| the definition is too large for mmj2's definition check (over 15,000 symbols) | 76 |
| a computation rule whose constructor has a proof field of a ∀-statement ("no hypothesis `(/) e. X_ …`") | 71 |
| a structure field whose type binds a variable (`Bind.mk`, `Functor.mk`) | 60 |
| more parameters or arguments than set.mm's 20 class variables (`IO.Error`) | 54 |
| over the time budget | 13 |
| `Lean.Order.iterates` (like `Acc`) | 10 |
| the empty types `Empty`, `PEmpty` and one more, and what is built on them | 24 |
| `fvmptd3: hypothesis fvmptd3.3 needs |-` (`Std.LawfulCommIdentity.mk`'s computation rule) | 1 |

The two `KeyNotFoundException`s among the errors (`Empty.rec`, `PEmpty.rec`) come from chunks made before the fix for partly translated types, below; they are refusals now.

**Bugs the run found, all fixed.** Each fix was checked by running the failing constants on `Init` again, through all three checkers.
1. **`$d` in sethood proofs.** Sibling binders may share a set variable, so a hypothesis `D e. X_ w e. …` can bind the `w` that `ralrimivw` then quantifies over. Every equation with two Π-typed arguments binding the same letter failed all three checkers: `match_1`, `casesOn`, `recOn`, `below.rec`, 18 theorems in chunk 0 alone. Main's fix proves sethood under only the hypotheses a term needs. When those bind the variable too, this branch renames it first (`cbvixpv`, `cbviunv`, `eqeltrid`).
2. **`outParam`.** The kernel strips `optParam`, `autoParam`, `outParam` and `semiOutParam` from a recursor's binder types, but a constructor keeps them, so `HAdd.mk`'s computation rule couldn't match its hypotheses. The model now translates through these identity wrappers.
3. **A recursor that ignores its value** (`PUnit.rec`): its computation rule tried to rewrite a value that doesn't occur.
4. **Partly translated types.** `Empty`'s type is written before its recursor is refused, so `Empty.rec`, and definitions using it (`Empty.elim`), referred to a constant never written: chunk 6 failed to parse. A constructor or recursor of such a type is now refused cleanly.
5. **Private names.** A recursor's type was found by reparsing its name's text, which turns numeric parts into strings, so `_private.….0.….rec` was "not in the export". That refused 106 constants.
6. **Labels.** `termExists_,_` is a valid token but not a label: theorem labels now go through `Model.LabelPart`.
7. **Definitions too large for mmj2** (`stdNext`, 33,685 symbols; `Array.binInsertAux`, 94,525): mmj2's `definitionCheck` crashed on them and checked nothing after. The model now refuses definitions over 15,000 symbols, so every definition it writes can be checked.

**Limits of the checkers at this scale.**
- **mmj2 can't hold an expression over 32,000 symbols.** Its definition check proves `|- body = body'` for a copy of the body with fresh dummy variables, hence the model's cap at 15,000 symbols. Its proof verifier hits the same limit on seven of `Lean.ParserDescr`'s computation rules (3.8 to 13.8 million steps). `check-definitions --long-proofs-ok`, which `verify-all` uses, lists those theorems instead of failing: the definition check still has to run and pass, and metamath-exe and mmverify.py check those proofs. CI calls `check-definitions` without the flag.
- **mmj2's failure popup** waited forever on a headless run. `check-definitions` now turns it off.
- **Stack overflows.** `define-all` runs each chunk on a thread with a 256 MB stack, because the prover recurses over terms and a stack overflow can't be caught. `SetVarTests` crashed the macOS test host this way until it was changed on main.

**Cost.**
- **Size.** 114.7 MiB of compressed output, 1.4 to 5.5 MiB per chunk. Each chunk repeats the definitions its constants use, so the total counts `Nat`, `List` and the rest 40 times.
- **Proof steps.** 565 million in equations and 233 million in computation rules, counted uncompressed. 53 equations have over a million steps each.
- **Translation.** About 16.8 hours summed over constants. A chunk took 6 minutes to 2¾ hours, with a median of 19 minutes, at 4 jobs. The slowest was chunk 4, under the 600 s budget and heavy load. The machine was shared with other sessions at loads from 6 to 240, so wall-clock times varied widely. Caching whole parses (main's cache, and this branch's first one) made translation about three times faster.
- **Verification**, summed over chunks: metamath-exe 2 minutes, mmverify.py 8 minutes, mmj2 84 minutes. mmj2 spends about a minute per chunk just reading and parsing set.mm, which is why chunks are large. The whole run verifies in about 25 minutes at 4 jobs.
- **Budgets.** The time budget was 600 s per constant for chunks 0–5 and 11, and 240 s for the rest. 13 constants ran out of budget, most of them computation rules of `Lean.ParserDescr` and `IO.Error`.

**To reproduce** (about five hours of translation at 4 jobs on a quiet 8-core machine, then about 25 minutes of checking):

```
tenet-zfc define-all init.ndjson set.mm out --chunk-size 500 --jobs 4 --budget 240
TENET_ZFC_SETMM=… TENET_ZFC_METAMATH=… TENET_ZFC_MMVERIFY=… TENET_ZFC_JAVA=… TENET_ZFC_MMJ2=… scripts/verify-all -j 4 out
scripts/summarize-all out
```

**What it shows.** The model is sound at scale: no checker rejected anything it wrote once the bugs above were fixed. What stops the rest is mostly not the model:
- **Names:** 3,397 constants, 17% of `Init`, have names a set.mm token can't hold. An escaping scheme in `Model.Token` would admit most of them.
- **Model features still missing:** `Acc` and well-founded recursion (389), proof fields of ∀-statements in computation rules (71), fields whose types bind variables (60), empty types (24).
- **Tool limits:** mmj2's 32,000 symbols (76 definitions), and set.mm's 20 class variables (54).

## Names: every Lean name as a token and a label (built)

The Init-wide run refused 3,397 constants, 17% of `Init`, only for their names. A set.mm math token may hold any printable ASCII character but `$`; a label only letters, digits, `-`, `_` and `.`. Lean names hold `'`, `?`, `!`, subscripts and other Unicode, the hygienic `_@`, numeric parts (`_private.Init.Data.0.…`, `_hyg.3`), and anything at all inside `«»` (parsers are named `«term_<|>_»`).

`NameEscape.Escape` (`src/TenetZfc/NameEscape.cs`) writes a name as its components joined by `.`. A numeric component is its digits. A string component keeps ASCII letters, digits and `_`, and writes every other character as `-` and a code:

| Character | Code | Example |
|---|---|---|
| `'` | `-q` | `List.map'` → `lean.List.map-q` |
| `?` | `-Q` | `GetElem?` → `lean.GetElem-Q` |
| `!` | `-B` | `Array.get!` → `lean.Array.get-B` |
| `@` | `-a` | `foo._@.Init.Core._hyg.3` → `lean.foo._-a.Init.Core._hyg.3` |
| `.` inside a component | `-d` | `«a.b»` → `lean.a-db` |
| `-` | `-m` | |
| any other UTF-16 unit | `-u` and 4 hex digits | `a₂` → `lean.a-u2082`, `«term_<|>_»` → `lean.term_-u003c-u007c-u003e_` |
| beyond U+FFFF | `-U` and 6 hex digits | |

Three kinds of string component are written whole, because something else prints the same way: the empty string is `-z`; a string that a numeric part or a level suffix would also print as (`0`, `u1`, `u0_1`) is `-n` and the string; and `Monomorph`'s level suffix stays `{0,1}` in tokens (`lean.Prod.{0,1}`, as before). Braces and commas occur in a token only there, so `Model.LabelPart` can turn the suffix into `u0_1` in labels (`df-lean.Prod.u0_1`, as before), and no real component prints as `u0_1`. A token is `lean.` and the escaped name; the labels are `c`, `df-` and the model's `lean-…-eq`, `lean-…-iota`, `lean-ind-…` and so on, around `Model.LabelOf(name)`.

**Why nothing collides.**
- Escaping is one-to-one: `NameEscape.Unescape` reads every output back to the name, and refuses anything `Escape` never writes. The tests check this on hand-picked hard names, on 20,000 random names over an alphabet of the special characters, and on every name in five fixture exports.
- No code starts with `s`, `c`, `l`, `o` or `t`, so no escaped component is `-step`, `-case`, `-lit`, `-ofnum` or `-least`, nor `lean.-tower`, the model's own tokens.
- No code starts with `e`, `i` or a digit, so an escaped name never ends in `-eq` or `-iota`, nor takes a projection's `-N`. The label families (`lean-X-eq`, `lean-ind-X`, …) therefore can't meet.
- `--` never occurs, so `define`'s labels for a nested block's auxiliary recursor, `lean-R--C-iota`, can't meet a constructor's `lean-C-iota`.
- The set variables `xxN` and their labels `vxxN` start differently from everything else.
- A Lean constant could, in principle, be named like an instance (`c.«{0}»`). `Monomorph` refuses to make an instance whose name the export already has, so that case is refused rather than merged.

**Comments.** metamath-exe accepts only printable ASCII, and a comment can't contain `$(` or `$)`. Comments now show a Lean name as Lean prints it, with any other character written `\u{…}` (`a\u{2082}`, `term_\u{24}__`).

**The CLI** takes a name as Lean prints it or as its escaped form (`'lean.List.map-q'`, `hint._-a.Init.Hints.1215944719._hygCtx._hyg.3`). Names with numeric parts can't be typed the first way, since `Terms.Of` reads every part as a string.

## `Acc` and other non-finitary propositions (built: types, constructors, recursors; not yet computation rules)

`Acc` is the second-largest blocker in the table above: 379 constants, `WellFounded.fix` and everything defined by well-founded recursion.

```lean
inductive Acc {α : Sort u} (r : α → α → Prop) : α → Prop where
  | intro (x : α) (h : (y : α) → r y x → Acc r y) : Acc r x
```

Its premise `h` is a function into `Acc`. With ω stages, `x` enters `Acc` one stage after all of its predecessors, so a relation of height ω + 1 or more, such as `<` on ω + 1, needs stages beyond ω. Iterating to a regular cardinal would work, but there is a shorter definition of the same set: the least fixed point is the intersection of every closed set (`Model.Least.cs`).

- **The step** is the one ω stages use, except that a premise mentioning the type under binders is translated with each `I params e⃗` read as `if ( <. e⃗ >. e. s , 1o , (/) )`, through a hole `( i e. _V |-> if ( <. i , (/) >. e. s , 1o , (/) ) )` applied to the indices. For `Acc`, `s` grows by every `<. x , (/) >.` with `A. y e. α ( (/) e. ( ( r ` y ) ` x ) -> <. y , (/) >. e. s )`.
- **The least set** is a constant of its own, so definitions substitute only into its application and never under its class abstraction:
  `lean.Acc.{1}.-least = ( x e. _V |-> |^| { y | ( lean.Acc.{1}.-step ` <. x , y >. ) C_ y } )`.
  Every occurrence of the type in the step is positive, so the step is monotone, and the set of all index tuples of the right types is closed. The intersection is therefore a set, and the least fixed point (Knaster–Tarski).
- **The proposition** is `if ( <. x , (/) >. e. ( lean.Acc.{1}.-least ` <. u , <. α , <. r , (/) >. >. >. ) , 1o , (/) )`, and the constructor is `(/)`.
- **The recursor.** Lean lets `Acc.rec` eliminate into any sort, because `Acc` has one constructor whose only data field, `x`, is its index. `Acc.rec` is `frecs` over the least set, along the relation from each recursive premise's indices to the constructor's:
  `R = U_ x e. α U_ y e. α U_ h e. ( ( r ` y ) ` x ) { <. <. y , (/) >. , <. x , (/) >. >. }`.
  The case analysis (`lean.Acc.{1}.-case`) reads `x` back from the index tuple, gives `(/)` for `h`, and gives the induction hypothesis `( y e. α |-> ( h e. ( ( r ` y ) ` x ) |-> ( f ` <. y , (/) >. ) ) )`. On the least set, every predecessor of a member is a member, so `R` is well-founded there and set-like (`R` is a set), and `frecs` computes `Acc.rec` on accessible elements, which are the only ones Lean can apply it to.

This covers any recursive proposition with a premise under binders, and any recursive proposition whose recursor eliminates into any sort. Finitary propositions with recursors into `Prop` (`Nat.le`) keep their ω stages, which the theorem library's proofs use.

**Verified.** The definitional equations of `Acc`, `Acc.intro`, `Acc.rec`, `WellFounded.fix`, `Nat.lt_wfRel` and `Nat.strongRecOn` (at `Type`) pass metamath-exe, mmverify.py and mmj2's definition check, and a test on the `acc436.ndjson` fixture checks them.

**Not yet: `Acc.rec`'s computation rule.** `Acc.rec F (Acc.intro x h) = F x h (fun y hy => Acc.rec F (h y hy))` follows from `frr2` once `R Fr L` and `R Se L` are proved for the least set `L`. `R Se L` holds because `R` is a set. `R Fr L` is the real lemma: if `B ⊆ L` is nonempty with no `R`-minimal element, then `L \ B` is closed under the step, so `L ⊆ L \ B` and `B` is empty. Proving it means unfolding the step inside a `Deduction` proof, which is the next piece of work. Until then `Acc.intro`'s computation rule is refused with that reason. `Lean.Order.iterates`, the other non-finitary proposition in `Init`, takes the same path, but its `sup` constructor's index is `CCPO.csup c`, which uses `Classical.choice`, and the tower model doesn't cover choice yet.

## The Init-wide run, again (built)

The run above was made in the one-universe model, before names were escaped and before `Acc`. This one is in the tower, the default, with everything above and these fixes, each found by running the refused constants of the first run again:

- **`outParam` in the tower.** The kernel strips `outParam` from recursors' binder types, so the model translates through it (fix 2 of the first run). In the tower its instance is `outParam.{2}`, which the check didn't recognise, so `HAdd.mk`'s computation rule and those of the other heterogeneous operators were refused again. The check now strips a level suffix first.
- **More than 20 arguments.** set.mm has 20 class variables, `A` to `T`. Statements with more arguments (`IO.Error.rec` and the computation rules of `IO.Error`'s 18 constructors) now use class variables of the output's own, `AA1`, `AA2`, …, declared with `$v` and `$f class` the first time they are used, as the extra set variables are. A `$f` adds no axiom.
- **Fields whose types bind variables** (`Bind.mk`, `Functor.mk`, `Pure.mk`). Their type is written once for the constructor and once inside the inductive type, with bound variables named independently, so the computation rule couldn't find a field's hypothesis by its text. It now finds it up to renaming of bound variables (`eleqtrd` with `Alpha`).
- **Proof fields of ∀-statements** (`Iff.intro`, `WellFounded.intro`): the same, for a proposition's computation rule.
- **Proofs at level 0.** `define-all` instantiates every universe parameter at 0, which puts `Prop` where Lean has `Sort u`: in `Eq.refl.{0}` and `CoeDep.mk.{0,0}` a parameter or field is then a proof, which the translation writes as `(/)` in some places but its class variable in others, so the computation rule failed (`fvmptd3`). A computation rule now takes `(/)` for such a parameter or field from the start.
- **Empty types.** A type with no constructors is `(/)`, and its recursor is `(/)`: its major premise ranges over nothing. `Empty.rec`, `PEmpty.rec`, `Empty.elim` and `absurd` translate.

Each of these is checked by a test on `tests/fixtures/rest.ndjson`, through metamath-exe and mmverify.py.

**The result (partial).** `Init` from Lean 4.36.0, in the tower model, with names escaped, `Acc`, and the fixes above. The run was stopped after 34 of its 40 chunks, chunks 0–32 and 34, which hold 17,000 of `Init`'s 19,885 constants. Chunks 33 and 35–39 are a follow-up. 29 chunks come from commit 6af3f87. Chunks 2, 4, 10, 11 and 22 failed the checkers and were translated again after the fix below, at 724b9d4, which also merges quotients and choice in the tower (#12). The 196 refusals for choice in the table therefore come from the other 29 chunks, and translating those again is part of the follow-up.

| | Constants | Translated, equation verified | Refused | Errors (time budget) |
|---|---|---|---|---|
| definitions | 14,769 | 14,366 | 391 | 12 |
| constructors | 794 | 785 | 7 | 2 |
| recursors | 594 | 590 | 4 | 0 |
| inductive types | 592 | 588 | 4 | 0 |
| opaque constants | 251 | 236 | 15 | 0 |
| **all** | **17,000** | **16,565** | **421** | **14** |

The same 34 chunks of the first run translated 13,553 constants (11,587 definitions). 3,074 more translate now: 2,780 of them were refused before only for their names, and 244 for `Acc`.

- **Equations:** 16,565 emitted, 16,565 checked by metamath-exe and mmverify.py.
- **Computation rules:** 653 emitted and checked (467 in the same chunks before); 105 need none; 13 refused, 14 over the time budget (`IO.Error`'s and `Lean.ParserDescr`'s).
- **Checkers:** 33 chunks pass all three. Chunk 31 passes metamath-exe and mmverify.py, but mmj2's `definitionCheck` stops with an internal error ("A-PR-0016 Programmer Error", `convertRPNToFormula`: "proof incomplete" at step 2217 of a justification it builds itself). The chunk's largest definition has 10,079 symbols, well under the limit, so this is not mmj2's size limit; which definition triggers it is a follow-up. 13 computation rules (`Lean.ParserDescr`'s) are too long for mmj2's proof verifier and are checked by the other two, as before.
- **The run found one more bug,** fixed: a proof field's hypothesis found up to renaming (above) can bind the variable of the ∃ that a proposition's computation rule witnesses with `(/)`, and `rspcedvd` needs them disjoint. All three checkers rejected 11 computation rules in chunks 2, 4, 10, 11 and 22 (`Std.TransCmp.mk`, `LawfulFunctor.mk`, `Equivalence.mk`, …). Those are refused now ("the witness's variable occurs in the hypotheses"); renaming the witness apart would admit them.

**Why the rest don't translate** (in these 34 chunks; refusals, errors, and refused or failed computation rules, 462 in all):

| Reason | Constants |
|---|---|
| the definition is too large for mmj2's definition check (over 15,000 symbols), now that their names translate: macro rules, parsers, `stdNext` | 218 |
| uses `Classical.choice` or `Quot` in a chunk translated before #12 brought them into the tower | 200 |
| over the time budget of 240 s | 28 |
| a computation rule whose witness's variable occurs in the hypotheses (above) | 11 |
| part of a type an earlier refusal stopped (`Std.Packages.PreorderOfLEArgs`) | 3 |
| `Acc.rec`'s and `Acc.below.rec`'s computation rules (above) | 2 |

**Cost.** 131.9 MiB of compressed output for the 34 chunks. Translation took 9.9 hours summed over constants, at 3 jobs on a machine shared with other sessions at loads up to 900. On a quiet machine the five chunks translated again took 4 minutes together. Checking took metamath-exe 70 s, mmverify.py 294 s and mmj2 48 minutes, summed over chunks.

**To reproduce:** as for the first run, with the default tower model.

**Follow-up:** chunks 33 and 35–39; the 29 chunks from 6af3f87 again, for choice and quotients; chunk 31's mmj2 error; `Acc.rec`'s computation rule.

## The Init-wide run on GitHub's runners (built)

The whole run again, on `main` at `6203d88`, on GitHub's runners (`.github/workflows/init-run.yml`, [run 46067008499](https://github.com/keithadler/tenet-zfc/actions/runs/46067008499)). Chunks of 500 constants, four chunks per job, ten jobs, a budget of 600 s per constant. Every chunk finished, so this replaces the partial runs above.

| | Count |
|---|---|
| Chunks translated and checked | 40 of 40 |
| Chunks passing all three checkers | 39 at the run; 40 with the fix below (run 46191428905, below) |
| Definitions translated with verified equations | **17,329 of 17,590 (98.5%)** |
| Constructors, recursors, inductive types, opaque constants | 824 of 828, 607 of 608, 605 of 606, 253 of 253 |
| Equations emitted and verified | 19,618 |
| Computation rules verified | 670; 134 need none (into Prop); 17 refused; 3 errors |
| Theorems a checker rejected | 0 |
| Output | 161.0 MiB compressed. Checking took metamath-exe 127 s, mmverify.py 642 s and mmj2 7,340 s, summed over chunks; translation took 2,843 s, summed over constants. |

**Why the rest aren't translated:**

| Reason | Constants |
|---|---|
| The definition has more symbols than mmj2's definition check can hold | 256 |
| A computation rule whose witness's variable occurs in the hypotheses (`LawfulApplicative.mk`, `Equivalence.mk`, `LawfulFunctor.mk`) | 11 |
| Depends on `Classical.choice` in a computation rule or a packed helper | 5 |
| Out of memory (`Lean.Grind.Semiring.mk` and two others) | 3 |
| `Acc.rec`'s and `Acc.below.rec`'s computation rules | 2 |
| `simproc` macro rules (`Lean.Parser._aux_Init_Simproc…`), one each: too large for mmj2 too, miscounted (see the re-total below) | 10 |

**Chunk 31's mmj2 error, found and fixed.** metamath-exe and mmverify.py accepted chunk 31; mmj2's `definitionCheck` stopped with "A-PR-0016 Programmer Error! … convertRPNToFormula() failed … proof incomplete". The macro was checking `df-lean.Lean.Grind.Config.noConfusionType.u0`, whose definiens uses 149 distinct set variables. To show a dummy variable is bound, the macro builds a justification theorem with every dummy renamed to an unused set variable (`getUnusedDummyVar`). The file declared 150 set variables (set.mm's 26 and 124 of its own), so the renaming ran out and passed mmj2 an incomplete formula. Now the output declares spares: when it first uses `xxN`, it declares up to `xx(2N+26)`, each a `$v` and a `$f`, which add no axiom. Chunk 31, translated again on this machine, passes all three checkers: 516 theorems; mmj2 took 67 s.

**Re-totalled with the fixed script, and chunk 31 checked in a run (28 November, Task B, #54).** The counts above were totalled before #17 fixed `scripts/summarize-all`, which could count a theorem in a failed chunk as verified. Totalled again by the fixed script, the run above (46067008499, whose artifacts are still downloadable) gives 16,865 definitions with verified equations, 19,119 equations and 655 computation rules: chunk 31 failed mmj2 in that run, so none of its theorems count. The whole run again on `main` at `29d5b5f` ([run 46191428905](https://github.com/keithadler/tenet-zfc/actions/runs/46191428905), same settings, 31 minutes of wall time) settles it: **all 40 chunks pass all three checkers, chunk 31 included** (mmj2's `definitionCheck` 172 s on it), and the fixed script counts:

| | Count |
|---|---|
| Definitions translated with verified equations | **17,329 of 17,590 (98.5%)** |
| Constructors, recursors, inductive types, opaque constants | 824 of 828, 607 of 608, 605 of 606, 253 of 253 |
| Equations emitted and verified | 19,618 of 19,618 |
| Computation rules verified | 670 of 670; 134 need none (into Prop); 17 refused; 3 errors |
| Proofs too long for mmj2's proof verifier (checked by the other two) | 13 (`Lean.ParserDescr`'s computation rules) |
| Theorems a checker rejected | 0 |
| Output | 169.3 MiB; metamath-exe 118 s, mmverify.py 587 s, mmj2 7,170 s summed over chunks; translation 4,561 s summed over constants |

The reasons, counted again: the "simproc macro rules" in the table above are refusals for size too. Their names contain `(_):=`, and `summarize-all` stripped everything from the first parenthesis as a detail, so each counted as a reason of its own; it now strips only a trailing ` (…)`. So **266 constants are too large for mmj2's definition check** (260 definitions, 4 constructors, a recursor and an inductive type), and the 261 definitions not translated are those 260 and `Lean.Order.Example.find` (choice inside a packed helper). Of the 266, **89 are over the limit themselves**; the other 177 only use one of those 89 (43 use `String.Slice.PosIterator.instIteratorSubtypePosNeEndPosOfPure`, 24 `ForwardSliceSearcher.buildTable.go._unary`). The 89 have 15,649 to 3,941,831 symbols, median 27,601; 45 are under 30,000. The computation rules not proved are the 11 witness refusals, the 3 out of memory, the 2 of `Acc`, and 5 that depend on choice (17 refused and 3 errors in the table).

**Follow-up:** the 266 constants too large for mmj2 (89 of them over the limit themselves); the witness `$d` refusals; the out-of-memory computation rules; `Acc.rec`'s computation rule.
## Init's definitions: the leftovers (built, Task B, #54)

What the complete run left, item by item. Each fix has a fixture refused on `main`, a CI step, and all three checkers.

**1. A witness's variable in the hypotheses: 11 computation rules, fixed.** A structure whose fields are propositions with an existential (`Equivalence.mk`, `LawfulFunctor.mk`, `LawfulApplicative.mk`, `LawfulBEq.mk`, `LawfulMonad.mk`, `LawfulMonadAttach.mk`, `Std.IsPreorder.mk`, `Std.IsPartialOrder.mk`, `Std.LawfulEqCmp.mk`, `Std.TransCmp.mk`, `ForwardSliceSearcher.IsTable.mk`) has a computation rule whose major premise is `(/)` in a disjunction of cases, proved by `rspcedvd` with `(/)` as each witness. `rspcedvd` needs the witness's variable disjoint from the context, and a field's hypothesis, found up to renaming, may bind the same letter: the rule was refused ("the witness's variable z occurs in the hypotheses"). `ProveWff` now renames the variable apart, as #28 did for theorems: a letter in neither the context nor the formula, `cbvrexvw` for the equivalence, the renamed formula proved, and `biimpri` back. All 11, translated on a runner ([probe run 46196181675](https://github.com/keithadler/tenet-zfc/actions/runs/46196181675)), pass metamath-exe, mmverify.py and mmj2. Fixture: `tests/fixtures/witness.ndjson` (five of them, cut from Init's export by `scripts/subset-export`), with a CI step that requires each `lean-…-iota`.

**2. Out of memory: 3 computation rules, fixed.** `Lean.Grind.Semiring.mk`, `Lean.Meta.Simp.Config.mk` and `Lean.Grind.Config.mk` are structures with 21, 32 and 48 fields. Their equations were proved; their computation rules ran a 16 GB runner out of memory. A probe on a runner reproduced it (`Simp.Config.mk`: 13.6 GB after 45 s, then the runtime's "Out of memory" abort, with no managed exception). The cause: a structure's rule is proved under a context with one hypothesis per field, so every step carries the syntax of an O(n)-conjunct formula, and each field's projection costs steps in proportion to its depth. The rule as a flat list of steps grows as about the fourth power of the fields, while the number of distinct rule applications grows as about the square:

| Constructor | Fields | Rule applications | Steps written flat |
|---|---|---|---|
| `Lean.Meta.ApplyConfig.mk` | 4 | 1,208 | 141,971 |
| `Lean.Meta.Command.ReduceConfig.mk` | 7 | 3,750 | 967,050 |
| `Lean.Try.Config.mk` | 9 | 7,003 | 2,586,169 |
| `Lean.Meta.DSimp.Config.mk` | 16 | | 30,018,567 |
| `Lean.Grind.Semiring.mk` | 21 (and a parameter) | | 595,474,979 |
| `Lean.Meta.Simp.Config.mk` | 32 | | 736,564,886 |
| `Lean.Grind.Config.mk` | 48 | | 5,074,020,183 |

`theorem` already shares subproofs (`SharedProofs`, `Prover.Sharing`): a repeated subproof, a long syntax proof above all, is one step wherever it is used, and the compressed writer works from the shared proof. `define` and `define-all` built flat lists of steps, hence the memory. They now share subproofs too when they write compressed proofs (the default; `--uncompressed` keeps flat proofs), and the `.tsv` and the console still report the flat size. On a runner: `Semiring.mk` 29 s and 2.0 GB, `Simp.Config.mk` 22 s and 0.8 GB, `Grind.Config.mk` 1 min 57 s and 2.3 GB; their outputs are 236 to 497 kB, and each passes all three checkers (metamath-exe in about 5 s: it checks a compressed proof's repeated subproofs once). `DSimp.Config.mk`, which translated before, went from 42 s to 3 s. Fixture: `tests/fixtures/simpconfig.ndjson` (`Simp.Config.mk`), with a CI step that fails past 4 GB.

**3. Too large for mmj2's definition check: 266 constants, not fixed; why.** The limit is on a definition's body, not on a proof's steps: mmj2's `definitionCheck` proves `|- body = body'` for a copy with fresh dummy variables, and mmj2 can't hold an expression over 32,000 symbols, so the model refuses a body over 15,000 symbols (no mmj2 run parameter raises the limit; `mmj2.jar`'s run parameters were searched). Splitting long proof steps into lemmas, which the task suggested, doesn't touch it. Of the 266, 89 are over the limit themselves and 177 only use one of those; the 89 have 15,649 to 3,941,831 symbols (median 27,601; 45 under 30,000, 81 under 100,000). The largest are macro rules (`_aux_Init_Data_UInt_Lemmas___macroRules_commandDeclare_uint_theorems___1`, 3.9 million) whose bodies match a whole syntax tree, and string iterators and searchers, whose bodies inline instances. Bringing them under the limit means writing part of a body as a definition of its own, and that is a change to the model, not a local one:
- the part usually mentions variables bound around it (a matcher's arms, a loop's state), so it can't be a closed constant; it would be a new class syntax with those set variables as arguments, `( lean.X.-p1 x y )`, defined by `df-…` (untested: whether mmj2's definition check accepts set-variable arguments that occur free in the definiendum);
- every proof that unfolds the body (`Unfold`, the conversions, typing, `UnivMem`) reads it as set.mm syntax and would have to unfold the part where it occurs, by its `df-` and congruence;
- the same part has to be cut the same way wherever a body is written again (monomorphized copies, libraries, chunks), or two chunks' definitions differ.

So it is left, with the numbers above for whoever takes it: one cut per body would bring the 45 under 30,000 symbols within the limit, and with them every constant that only uses them.

**4. `Acc.rec`'s and `Acc.below.rec`'s computation rules: left.** They wait on issue #48 (`Acc.rec`'s typing, the second machine's branch `claude/acc-least`), which isn't merged; its files weren't touched.

**The run after these fixes:** the whole definitions run on this branch ([run 46196194158](https://github.com/keithadler/tenet-zfc/actions/runs/46196194158), same settings, 9 minutes of wall time). All 40 chunks pass all three checkers. **17,329 of 17,590 definitions** with verified equations (the 261 others: 260 too large for mmj2, and `Lean.Order.Example.find`), 19,618 equations, and **684 computation rules verified** (670 before; 134 need none; 6 refused: the 2 of `Acc` and 4 that depend on choice; **no errors**, 3 before). Sharing changed two more things: translation took 1,910 s summed over constants (4,561 s on `main`), and **no proof is too long for mmj2's proof verifier any more** (13 of `Lean.ParserDescr`'s computation rules were, and were checked only by the other two). mmj2 took 7,042 s summed over chunks. The run's `.tsv` capped `Lean.Grind.Config.mk`'s flat size at 2,147,483,647 steps; the counts are 64-bit now, and the probe measured 5,074,020,183.

## Theorems across Init (built: `theorem-all`; measured on a sample)

Until now 28 hand-picked theorems went through the model. This section measures how many of `Init`'s 45,588 theorems do, ranks what stops the others, and fixes the cheapest blockers.

**The tools.**
- `tenet-zfc theorem-all <export> <set.mm> <outdir> [--every N] [--chunk-size N] [--chunks a,b-c] [--jobs N] [--budget s] [--heavy-steps N] [--redo]` (`TheoremAll.cs`) proves every theorem of an export, or every Nth with `--every`, through the model, as `theorem` does. It works like `define-all`:
  - **Chunks.** A chunk of N theorems is one standalone `.mm` that includes `set.mm` and writes every definition and lemma its theorems use. Within a chunk, theorems share lemmas and are proved in export order, so a theorem's dependencies come first. Chunks run in parallel (`--jobs`), each on its own thread with a 256 MB stack, sharing the export.
  - **An outcome per theorem**, in `chunk-NNNN.tsv`: `proved` (with its flat size and the lemmas it was first to need), `refused` (with the reason), `timeout`, `error` (an exception other than a refusal, or a proof whose replay fails: a translator bug, caught before anything is written), or `crash`.
  - **CPU-time budgets.** The budget counts the CPU time of the chunk's thread (`ThreadCpu.cs`: Mach's `thread_info` on macOS, `CLOCK_THREAD_CPUTIME_ID` on Linux), with wall time capped at ten times the budget. On this shared Mac, at loads of 100 to 270, a wall-clock budget of 120 s timed out `Nat.add_comm`, which takes 11 s on a quiet machine.
  - **Incremental and resumable.** A chunk whose `.tsv` exists is done; a rerun proves only the others. A crash that ends the process (a stack overflow, running out of memory) leaves `chunk-NNNN.progress` naming the theorem in hand; the next run records that theorem as a `crash` and skips it. The folder remembers the run's shape (`theorem-all.shape`), so chunks of different shapes can't be mixed.
- `scripts/verify-all` and `scripts/summarize-all` work on its folders unchanged; `summarize-all` reports theorems proved, refused, over budget and failed, ranks the blockers by construct, and gives the size and time distributions.
- `scripts/subset-export <export> <out> <names>… [--theorems-every N]` cuts the named constants and everything they use out of an export, renumbered: what `leanout Init -- <names>` writes, without Lean. The fixtures below were cut from the `Init` export this way.
- CI runs `theorem-all` and `verify-all` on `tests/fixtures/theoremall.ndjson` (23 theorems, two chunks, about a minute of proving): it fails on any `error`, `crash` or `timeout`, or unless all 23 are proved (18 before the fixes below).
- CI also runs `theorem-all` on `tests/fixtures/blockers.ndjson` (39 theorems: the ones the first blockers below stopped, with the theorems they use) and fails unless every one proves and passes all three checkers.

**Running it on a 16 GB machine.** One process with several chunk threads gets about one core: the proofs allocate heavily, and the workstation GC stops every thread while it collects. Server GC (`DOTNET_gcServer=1`) uses all the cores but lets the heap grow past physical memory (29 GB on a 16 GB Mac). What works is one process per chunk, a few at a time, each with the default GC and `DOTNET_GCConserveMemory=7`. Don't cap the heap (`DOTNET_GCHeapHardLimit`): a chunk's lemmas accumulate, so a capped chunk runs out at whichever theorem is in hand, and each resumed run records that theorem as a `crash` and fails at the next one.

### The first blockers, and their fixes

The first 150 theorems of the every-10th sample (chunks 0, 1, 3, 4, 6 and 7, from `Init.Prelude` to the `Nat` lemmas): 41 proved (27%), 104 refused and 5 errors. Five constructs stopped most of the rest, and each now has a fix:

| Blocker | Theorems of the 150 | Fix |
|---|---|---|
| A Nat literal as an argument (`OfNat.ofNat Nat 2 _`), sent to the universe prover: "not a level of the tower: `( lean.Nat ` U )`" | 28 | `TextMem` reads a literal's text back to its value and types it as a literal |
| A constructor of a recursive proposition (`Nat.le.refl`, `Nat.le.step`), tried as a disjunction of cases | 27 | The constructor's index tuple is in the least set. A recursive premise's tuple is in some stage `m`, so the constructor's is in stage `suc m`. |
| `Decidable`'s proof field (`reflects_decide : Bool.Reflects decide p`) in `Decidable.rec`'s typing: "can't discharge" | 22 | A field the computation rule doesn't mention is a proof field: it is applied as `(/)`, which holds by `lean-pf`, and the stage's variable is `(/)` by `lean-pf0` |
| Nat literals past 10, which were typed one `Nat.succ` at a time | (behind the first) | `lean-litnat`: every value of the literal map on ω is in Nat, by induction on ω; a numeral's position in ω comes from set.mm's isomorphism with `NN0` (`deccl`) |
| Induction on a recursive proposition (`Nat.le.rec`, `Nat.le.below.rec` into Prop): "a proposition with 2 constructors, recursive, isn't typed yet" | 5 (and behind the 27) | `lean-ind-I` by induction over the stages (`RecPropInduction.cs`): `Phi(k) := A. q⃗ ( <. q⃗ >. e. stage k -> ψ(q⃗) )`. A tuple in a constructor's part is its result over some fields (`eliun`, `elsni`, `opthg`), where the minor premise applies, with the induction hypothesis from `Phi(y)`. Proof-valued indices are `(/)`. |
| Eliminating `Exists` or `Nonempty` (`Exists.rec` into Prop): "condition isn't equalities" | 6 | A one-constructor proposition that isn't an equation is a case analysis with one case. Its witness is applied as itself, its proof as `(/)`, and `( p ` z )` is a proposition by `elmapi` and `ffvelcdm`. |
| `$d` violations caught before writing (errors): a hypothesis that binds the binder's own letter (`raleqbidv`), and an instance that keeps it (`rspcdv`) | 4 | Congruence proves under an alpha-variant of the hypothesis and comes back by `( h <-> h' )` (`Deduction.RenameApart`). The instance's binders avoid the quantifier's letter. |

After the fixes, `Nat.succ_mul`, `maxOn_eq_minOn`, `decide_false`, `eq_true_of_decide`, `dite_congr`, `Char.ext`, `Nat.le_refl` (refused in the starter library), `Nat.le_succ`, `Nat.lt_succ_self`, `Nat.zero_le`, `Exists.elim`, `not_exists._simp_1`, `Nat.succ_le_succ` and `Nat.le_of_lt_succ` prove, and pass all three checkers.

One fix needed a fix of its own. The renamed hypothesis brings in a `cbvmptv` step, and the computation rules declared their `$d` conditions by hand, so metamath-exe rejected `Rose.node`'s rule in `mutual.ndjson`. `Iota`, `RecursorIotas` and `Equation` now add every pair their proof's steps need (`DistinctVars.Required`).

The measured totals, the ranking and the forecast are in the next section, from the full run rather than the sample.

## Theorems across Init: the full run (measured)

All 45,588 of `Init`'s theorems (Lean 4.36.0), not a sample, through `theorem-all` at `372fae6`: #20's translator with `scripts/cloud/` added. Chunks of 10, a CPU budget of 120 s per theorem. It ran on 2 × AWS `m7a.48xlarge` spot instances, half the chunks each, about 160 processes per machine (`scripts/cloud/setup.sh` and `run.sh`). Keith OK'd the run with a cost estimate, under tasks2.md's rule on paid machines. Proving took 290 CPU-hours, about 1 h 40 min of wall time, then `scripts/verify-all` checked the chunks on the same machines (below). The run cost about $12.

| | Theorems | Share |
|---|---|---|
| **Proved** (each replayed by the translator before it is written) | **8,287** | **18.2%** |
| … of which in chunks that pass all three checkers | 6,646 | 14.6% |
| Refused, with a reason | 31,320 | 68.7% |
| Over the time budget | 4,718 | 10.3% |
| Errors (translator bugs, caught before writing) | 1,263 | 2.8% |
| Crashes | 0 | |

**Checking.** 3,382 of the 4,559 chunks were checked by metamath-exe, mmverify.py and mmj2's `definitionCheck`, and all 3,382 pass. AWS reclaimed the first half's spot instance after 1,103 of that half's 2,280 chunks were checked. Its results had already been copied off, so nothing was lost, but its other 1,177 chunks, with 1,641 of the proved theorems, haven't been through the checkers yet. Checking them takes about 2½ hours on one machine; until then they are proved by the translator, which replays every proof step and its `$d` conditions before writing, but not by the independent checkers.

Proof sizes of the proved theorems: median 33,716 flat steps, 90th percentile 5.7 million, maximum 1.4 billion (shared and compressed in the output). CPU time per proved theorem: median 1.5 s, 90th percentile 37 s, 99th percentile 105 s.

18.2% is lower than the 27% of the first 150 sampled theorems: those were `Init.Prelude` and early `Nat`, the simplest part of `Init`.

### What stops the rest, ranked

Each theorem that isn't proved is counted once, under the first thing that stopped it, so a theorem behind a fixed blocker may stop at the next one.

| Rank | Blocker | Theorems | Share of Init |
|---|---|---|---|
| 1 | **A function variable's value, not shown to be in its codomain** (fixed in #33).  `( ( z ` t ) ` (/) )`, a motive applied, in the universe `( U ` (/) )`, or `( z ` p )` in `( lean.Nat ` U )`. The context has the function's type (`z e. X_ t e. D …`), but `UnivMem` and `TextMem` never apply it; they only follow "member of a member" facts. **Three exact messages account for 13,586 theorems** (5,879, 5,159 and 2,548): a few shared typing lemmas that fail the same way in every theorem that needs them. | ~13,600 | 30% |
| 2 | Over the time budget: 4,223 in the prover (`CheckDeadline`), 495 in type inference | 4,718 | 10% |
| 3 | A conversion the translator can't show, between texts that differ by more than bound variables (`lean.Eq.{1}` 1,422, `lean.Nat` 1,139, `Std.Refl` 463) | 4,199 | 9% |
| 4 | "can't infer a type: applying something that isn't a function" | 2,508 | 5.5% |
| 5 | Choice in theorems: `Classical.propDecidable`, `Classical.choose`, and definitions through them (`Std.Slice.toList`, the `Std.Rco`/`Rcc`/… ranges, iterators) | 1,819 | 4% |
| 6 | Translator errors: `syl` (661) and `rspcdv` (261) replay mismatches, an index out of range (242), `RecTyLemma` (63) | 1,263 | 2.8% |
| 7 | Typing a recursor with indices or several motives (`Eq.{2}.rec` 684, `Acc.{1}.rec` 463, …) | 1,178 | 2.6% |
| 8 | "no hypothesis …" (`lean.Nat` 1,041) | 1,117 | 2.5% |
| 9 | Fields that are propositions the translator can't show are one (`String.Pos.Raw.IsValid` 744, `ReflBEq` 131, `Membership.mem` 99) | ~1,000 | 2% |
| 10 | Existential introduction whose witness's variable occurs in the hypotheses (the main machine's PR #28 brings the fix) | 545 | 1.2% |
| | Definitions too large for mmj2's check, steps of a recursive proposition that come out differently (`List.Sublist`, `List.Pairwise`, `List.Perm`, `List.Mem`), string literals, and a long tail | ~2,400 | 5% |

### The forecast

To reach 50%, about 14,500 more theorems have to prove; for 80%, about 28,200.

- **50% looks reachable with blockers 1 to 4**, which together stop 25,000 theorems. Blocker 1 is one construct, applying a function variable's hypothesis, and probably a day's work. Even if only half the theorems behind it then prove, that is about 6,800 (+15 points). Raising the budget and fixing the prover's slowest steps would recover much of blocker 2. Blockers 3 and 4 are case work like `Nat.le`'s this week. **Estimate: one to two weeks of translator work**, re-measured after each fix (a full run costs about $12 and two hours; the every-10th sample is free on GitHub's runners).
- **80% needs nearly every category**: choice in theorems (blocker 5), recursors with indices (7), the proposition fields (9), and the long tail, each a construct of its own. **Estimate: four to six weeks.** The uncertainty is in what the theorems behind blockers 1 to 4 run into next, which only re-measuring shows.

What the estimates rest on: this week's fixes moved the primes cone from 81 to 114 of 146, and `theoremall.ndjson` from 18 to 23 of 23, each time by a few constructs. The concentration above (three messages, 30% of Init) suggests the same here.

### Re-measured after #33: the first forecast was too optimistic

#33 fixed blocker 1. A sample of every 10th theorem, on GitHub's runners with the same 120 s budget, before and after (`init-run.yml`, runs 46111998359 and 46112000352). Only the ten shards that finished in both runs are compared, 1,200 theorems; the rest were lost to runners shut down for memory (6 of 38 jobs before, 27 of 38 after).

| | Before #33 | After #33 |
|---|---|---|
| Proved | 243 (20.3%) | 249 (20.8%) |
| Refused | 841 | 754 |
| Over the time budget | 63 | 142 |
| Errors | 53 | 55 |
| Chunks passing all three checkers | 120 of 120 | 120 of 120 |

Seven theorems gained and one lost (`Nat.shiftLeft_add`, now over the budget).

- **The fix did what it was written to do.** Blocker 1's messages went from 411 of the 1,200 to 81: "no proof yet that …" 235 → 81, "not a level of the tower" 176 → 0.
- **It bought half a point, not the 15 forecast above.** The theorems behind blocker 1 go on to the next obstacle: 178 stop at one new message, `a map over ( lean.Nat ` U ) where ( ( n e. ( lean.Nat ` U ) |-> ( lean.Nat ` U ) ) ` p ) is expected` (an expected type that is a map applied to an argument, which the kernel reduces silently), and 79 more run out of the 120 s budget.
- **What was wrong with the forecast.** The ranking counts each theorem under the first thing that stops it. That says where theorems stop, and nothing about how many obstacles lie behind the first. "Even if only half then prove" was a guess, and the measured share is about 2% (7 of the 330 theorems that left blocker 1). A hard theorem has several obstacles in a row, and the common ones (definitions by well-founded recursion, `noConfusion`, conversions) sit behind each other.
- **What to trust instead:** the proved count on a fixed sample, re-measured after each fix. The estimates above for 50% and 80% are not supported by this measurement and should be read as unknown until two or three more fixes have been measured the same way.

The next fixes, for that message and for blocker 4's ("applying something that isn't a function": type inference had no computation rule for recursors), are in #39, with the workflow change that keeps a heavy chunk from losing a job (#40).

### After #33 and #39 the cost is the blocker: every chunk proves the same lemmas

A second sample (`init-run.yml` on `main` with #39 and #40, run 46127004285; every 10th theorem, 120 s, chunks of 10): all 38 shards, 4,559 theorems, and all 456 chunks pass the three checkers. 891 proved (19.5%), 1,649 refused, 941 over the budget, 974 in a process stopped for memory, 104 errors. Against the sample from before #33, on the 32 shards both have, 3,839 theorems:

| | Before #33 | With #33 and #39 |
|---|---|---|
| Proved | 688 (17.9%) | 714 (18.6%) |
| Refused | 2,798 | 1,410 |
| Over the time budget | 241 | 821 |
| Process stopped for memory | 0 recorded (6 jobs lost) | 801 |
| Errors | 112 | 93 |
| Chunks passing all three checkers | 384 of 384 | 384 of 384 |

59 gained, 33 lost (29 of them theorems a memory stop was blamed on). The lemma counts below are from the first 168 chunks of that run.

Refusals nearly halved, and almost all of the theorems freed run out of time or memory instead. The reason is in the outputs:

- **4,221 distinct lemmas were proved 63,445 times** in the 168 chunks. `lean-ty-Nat.le_trans` is proved in 145 of them; an 89-million-step lemma, `lean-ty-Nat.eq_of_beq_eq_true._f`, in 94.
- **Typing lemmas are 96% of all proof bytes.** A typing lemma of a theorem is that theorem proved through the model, so a theorem's cost is its whole cone, proved again in every chunk that touches it. One sampled theorem, `Rat.natCast_ofNat`, proves 183 lemmas, 192 million flat steps, before its own proof.
- **Proving each lemma once would cut the outputs to 9%** (193 MB of compressed proofs instead of 2,110 MB). The top 50 lemmas are 70% of the bytes, the top 281 are 90%.
- **Statements don't depend on the chunk**: all 1,635 typing lemmas proved in more than one chunk have byte-identical statements everywhere. The exceptions are the numbered variants (`lean-iota-…-sN`, 79 labels, a per-process counter) and 4 definitions of 2,871, which name one instance two ways (`lean.dite.{1}` in 40 chunks, `lean.dite` in 4): a bug of its own.

### A library of lemmas (built)

`Init` is a library, and `theorem-all` treated every chunk as a world of its own. A **library** is a `.mm` file of typing lemmas, each proved once, that includes `set.mm`; a run given `--library` reads it after `set.mm`, cites its lemmas, and writes an output that includes the library by name, as outputs otherwise include `set.mm`.

```bash
# Prove the typing lemmas of these constants, once. Named as theorem names them, or by a lemma's label, or in @file.
tenet-zfc library export.ndjson set.mm lib1.mm Nat.succ_add 'Eq.{1}' lean-ty-Nat.add_zero
# A second layer, built on the first: lib2.mm includes lib1.mm, which includes set.mm.
tenet-zfc library export.ndjson set.mm lib2.mm Nat.add_comm --library lib1.mm
# Theorems that cite them. theorem-all takes --library too.
tenet-zfc theorem export.ndjson set.mm out.mm Nat.add_assoc Nat.add_left_comm --library lib2.mm
```

- **Nothing in the translator switches mode.** Whatever the database already holds is cited instead of written: a typing lemma is found by its label before it is proved (`ConstTyLemmaCore`), a definition or a variable declaration is not written twice (`Emit`, `EmitRaw`, `Declare`), and any other lemma that turns out to be there is dropped after it is proved (`EmitLemma`).
- **A library that disagrees is refused, by name.** If the library's lemma or definition reads differently from the one this run would write, the theorem that needs it is refused (`the library's lean-ty-Nat.succ_add states something else than Nat.succ_add's type here`). Lemmas proved against one definition don't hold of another, and nothing is patched up.
- **The checkers see the whole chain.** metamath-exe, mmverify.py and mmj2 follow the includes, so an output is checked together with its libraries and `set.mm`. A library is trusted no more than any other output.
- **Layers** are how a library is built without one process holding everything: each layer is a process of its own that reads the layers before it.

On the starter fixture: `Nat.add_comm`, `Nat.add_assoc` and `Nat.add_left_comm` write 6 proofs against a two-layer library and cite 29 typing lemmas, where `Nat.add_comm` and `Nat.add_assoc` alone wrote 75 proofs without one. All three files pass all three checkers, in CI.

**Init's library, first build** (`.github/workflows/library.yml`, run 46150541574). `libraries/init-labels.txt` lists the 1,635 typing lemmas proved in two or more of the sample's 168 chunks, the most repeated first. `scripts/build-library` proves them a group of 16 per process, each process reading what is built so far, into one file beside `set.mm`:

- 1,626 of the 1,635 proved; none over the 600 s budget, no process stopped for memory. The other 9 were recursors, whose labels (`lean-ty-List.u0.rec`) didn't map back to a constant; fixed since.
- About an hour on one 4-core runner, and four minutes to check.
- 2,197 lemmas, 32 MB compressed. metamath-exe, mmverify.py and mmj2's definitionCheck accept it.

Proved chunk by chunk, the same lemmas were proved 46,083 times in the sample. `init-run.yml` takes the build's run id (`library_run`): `theorem-all` then cites the library, and `scripts/verify-all` (`TENET_ZFC_LIBRARY`) puts it beside the chunks, where metamath-exe reads it with each chunk and mmverify.py starts at the chunk's own first proof.

**The sample with the library** (run 46156144290, against run 46127004285 without one, on the 37 shards both have, 4,439 theorems):

| | No library | With the library |
|---|---|---|
| Proved | 867 (19.5%) | 956 (21.5%) |
| Refused | 1,618 | 3,224 |
| Over the time budget | 923 | 107 |
| Process stopped for memory | 927 | 43 |
| Errors | 104 | 109 |
| Chunks passing all three checkers | 444 of 444 | 444 of 444 |
| Translator CPU | 39.5 h | 18.8 h |
| Chunk outputs | 5.8 GB | 1.1 GB |

- **The cost problem is gone**: over-budget and out-of-memory together fell from 42% of the sample to 3%, in half the CPU. 90 theorems gained, 1 lost.
- **It bought two points.** Most theorems that used to run out now reach a refusal, 1,606 more of them: they were never going to prove on this translator, and the cost was hiding why.
- **The ranking is now real**: a theorem fails fast at the lemma that actually stops it. Conversions are 2,096 of the 3,224 refusals, and five messages are 1,419 theorems, 32% of the sample: `Nat.div.go`'s unfolding at a successor (646) and `Nat.modCore.go`'s (418), both `rfl` proofs that need a structural recursion unfolded; `Nat.sub_eq_zero_of_le` and its `Int` twin (276, proved with #28); `funext` (111, proved in the model by #45); a proposition field of `String.Pos.Raw.IsValidForSlice` (87). Then choice in theorems (251), "no proof yet that ( y ` z ) is in the universe" (227), recursors with indices (210) and "no hypothesis (/) e. Nat" (177).
- **The first two are one mechanism, and the wall behind them is `Acc`.** `Nat.div.go.eq_1` is reached from any match compiled through `_sparseCasesOn` (`Nat.hasNotBit` → `Nat.land` → `Nat.bitwise` → `Nat.div_lt_self` → `Nat.div_eq_ite` → `Nat.div.go.eq_1`). The conversion already got through `brecOn` and `casesOn`; it stopped on two typing side-conditions, since fixed: `UnivMem` reduces a map applied to its arguments, and `(/)` is in a proposition that a variable of the context is in. With them, `Nat.div.go.eq_1` and `Nat.div_eq_ite` prove and pass all three checkers, and `Nat.modCore.go`'s unfolding is passed. The next lemma, `Nat.div_lt_self`, needs `WellFounded.fix`, which is `Acc.rec`: "typing a recursor with indices or several motives isn't supported yet". So the top of the ranking is really **typing `Acc.rec`**, which stands in front of every definition by well-founded recursion.
- **Costs:** the checkers read the library again with every chunk: metamath-exe went from 1.1 h to 4.8 h and mmj2 from 16 h to 32 h (mmverify.py, which starts at the chunk's own proofs, from 5.5 h to 2.7 h). 9 theorems were refused because the library, built before #44, defines `String.ofList` or `BitVec.ofNatLT` differently. One shard lost its runner.

**Not built yet:** all of `Init` in dependency order, so that a theorem whose dependency is refused is refused at once. The assumptions header of an output that cites a library covers what that output itself uses, not what the library used.

**To reproduce:** on a fresh Ubuntu 22.04 machine with enough memory for about 160 processes (`m7a.48xlarge`: 192 vCPUs, 768 GB), run `scripts/cloud/setup.sh <commit>`, then `scripts/cloud/run.sh 160 10 120 <first chunk> <last chunk>`. Each machine writes `/workspace/results.tgz`, and `scripts/summarize-all` totals the chunks. Watch memory: chunks of 50 grew to 10 GB per process. With 160 processes of chunks of 10, a machine went as low as 22 GB available, and a guard that paused new chunks below 40 GB kept it from swapping.

### Re-measured with a rebuilt library (#55)

tasks2.md, item 8. The library of run 46150541574 was built before #28, #44, #45 and #47. To measure those, `libraries/init-labels.txt` gains four lemmas that prove since then: `lean-ty-Nat.div.go.eq_1`, `lean-ty-Nat.div_eq_ite`, `lean-ty-funext.u1_1` and `lean-ty-Nat.sub_eq_zero_of_le`. Every sample only lists what it managed to prove.

**The library, rebuilt** (`library.yml`, run 46191408329, on `main` after #52): 1,637 labels proved or found, 2 skipped because their process ended with no result (`lean-ty-LawfulGetElem.getElem-Q_def.u0_0_0`, `lean-ty-getElem-Q_pos.u0_0_0`). 2,198 lemmas, 84 MiB, 75 minutes. metamath-exe, mmverify.py and mmj2's definitionCheck accept it. All four new labels prove, in 0.2 to 264 s each.

**The sample, again** (`init-run.yml`, run 46199116377: `mode=theorems every=10 budget=120 chunk_size=10 chunks_per_job=12 library_run=46191408329`). The code is `main` at #52 plus #57; #57 changes only which definitions mmj2 checks, not what is proved. #59 (choice in theorems), #60 and the bridges #61 and #64 came later and are not in it. Every one of the 456 chunks translated, and all 456 pass all three checkers. That's 12 more chunks (120 theorems) than the earlier run, which lost a shard.

| | Run 46156144290 (old library) | Run 46199116377, the same 4,439 | Run 46199116377, all 4,559 |
|---|---|---|---|
| Proved, all checked | 956 (21.5%) | 1,119 (25.2%) | 1,147 (25.2%) |
| Refused | 3,224 (72.6%) | 2,489 (56.1%) | 2,532 (55.5%) |
| Over the time budget | 107 (2.4%) | 486 (10.9%) | 510 (11.2%) |
| Process stopped (memory or stack) | 43 (1.0%) | 206 (4.6%) | 231 (5.1%) |
| Errors | 109 (2.5%) | 139 (3.1%) | 139 (3.0%) |
| mmj2 definitionCheck, summed over chunks | 32.2 h (444 chunks) | | 26.1 h (456 chunks) |

- **+3.7 points: 174 gained, 11 lost**, on the same 4,439 theorems. Before, the gained ones stopped at the `Nat` conversions of the earlier ranking (42, in three messages), at proposition fields (27), at the witness's variable in the hypotheses (17) and at `funext`'s message (15). Of the 11 lost, 9 now crash or run over the budget, and 2 hit an index error (`getElem!_pos`, `get_getElem?._proof_1`).
- **The conversions behind the old top messages are gone, and theorems run into the next obstacle.** Of the 662 theorems behind `Nat.div.go.eq_1`'s message, 621 now stop at `Acc.{1}`. Of the 418 behind `Nat.modCore.go`'s, 260 run over the 120 s budget and 55 crash. 400 refusals became timeouts and 145 became crashes: those theorems now get further and spend their budget there. So over-budget is back to 11%. A longer budget or a dependency-ordered run (item 10) would tell how many of them prove.
- **The top refusal is now `Acc.rec`**, with 835 theorems, 18% of the sample (#48). Next is a new message, "Int.NonNeg's condition isn't equalities", with 294 theorems: 170 of them were item 4's "no hypothesis (/) e. ( lean.Nat ` U )", which now reaches `Int.NonNeg`'s recursor.
- **definitionCheck with #57** summed to 26.1 h over 456 chunks against a larger library (2,198 lemmas, 1,847 axioms skipped per chunk). The old run took 32.2 h over 444 chunks: the mean per chunk fell from 261 s to 206 s. metamath-exe (4.8 h → 6.3 h) and mmverify.py (2.7 h → 4.2 h) rose with the larger chunk proofs.

The first refusals, with their counts (the 15 most common messages; the grouped ranking is in the run's summary):

| Theorems | First refusal |
|---|---|
| 835 | `Acc.{1}`: typing a recursor with indices or several motives isn't supported yet |
| 294 | `Int.NonNeg`'s condition isn't equalities: `E. y e. ( lean.Nat ` U ) v = ( ( lean.Int.ofNat ` U ) ` y )` |
| 174 | `Eq.{2}`: typing a recursor with indices or several motives isn't supported yet |
| 129 | no proof yet that `( y ` z )` is in the universe `( U ` (/) )` |
| 90 | `Classical.propDecidable` depends on `Classical.choice` (#59, merged after this run, takes on choice in theorems) |
| 81 | can't show `( ( ( lean.Std.Refl.{1} ` U ) ` x ) ` ( z e. x |-> ( w e. x |-> … LE.le … ) ) )`: η for a map |
| 65 | can't show `( ( ( lean.Nat.le ` U ) ` ( ( lean.Nat.succ ` U ) ` ( … HMod.hMod … ) ) …` |
| 53 | can't show `if ( A. w e. ( ( ( ( lean.Eq.{1} ` U ) ` ( ( lean.Fin ` U ) ` ( … HPow.hPow … ) ) …`: `BitVec`/`Fin` |
| 40 | no hypothesis that `w` and `v` have the same values on `x` |
| 37 | no proof yet that `( y ` z )` is in the universe `( U ` 1o )` |
| 35 | can't show `if ( A. v e. x (/) e. if ( A. t e. ( ( lean.List.{0} ` U ) ` x ) …` |
| 30 | `List.Mem.{0}`'s premise unfolds to `if` |
| 27 | can't show `( ( ( ( lean.Eq.{1} ` U ) ` ( lean.Bool ` U ) ) ` ( lean.Bool.true ` U ) ) ` ( lean.Bool.true ` U ) )` |
| 27 | `Eq.{1}`: typing a recursor with indices or several motives isn't supported yet |
| 24 | can't show `( ( ( lean.Fin ` U ) ` ( … HPow.hPow … ) ) …` |

Outside refusals: 510 over the budget, 231 processes stopped, 81 `syl: hypothesis syl.2 needs |-` and 47 index-out-of-range errors in the translator.

**Method** (#42): read `name`, `status` and `reason` from every `chunk-*.tsv` of the two runs' `init-run-totals` artifacts, match theorems by name, count statuses and transitions, and count each first refusal's message, cut to 110 characters. The script is in #42.

### The timeout wall (#66)

The sample of run 46199116377 had 510 theorems over the 120 s budget and 231 processes stopped. All 231 were the memory guard of `scripts/theorem-chunks`, with no stack overflows: processes of 7.0 to 12.1 GB (median 8.8 GB), two to a 16 GB runner. The timeouts were CPU-bound. 309 of the 456 chunks had at least one of either.

**Settings were not the answer.** Probe run 46278895692 ran 24 of those chunks (240 theorems) four ways:

| Processes per runner, budget | Proved | Over budget | Stopped |
|---|---|---|---|
| 2, 120 s (as run) | 41 | 31 | 30 |
| 1, 120 s | 43 | 48 | 6 |
| 2, 300 s | 44 | 9 | 41 |
| 1, 300 s | 46 | 13 | 19 |

With one process, the theorems the guard stopped run out of time instead.

**Where the time goes** (`TENET_PROFILE`, three of the chunks, each alone on a runner): parsing was 35 to 38% of the CPU, almost all cache misses of 260 to 310 symbols. Deduction proofs take `( H -> X )` apart again and again with the same long `H`. `Render` had cached `H`, but `ParseAt`'s shortcut for a span from `(` to its matching `)` covered only classes, so `H` was parsed again every time. The shortcut now covers formulas too. It applies only when no formula rule starts with a formula variable, and only when the span isn't also a known class. Measured on 20 of the chunks (probe run 46288456232), this is 15% less CPU on proved theorems and 21% less on refused ones. The library builds in 56 minutes instead of 75. But it proves the same theorems, 35 of 200. Most of a timed-out theorem's time is in `ConstMem`: proving the typing lemmas of constants the library doesn't have, inside the theorem's budget, again in every chunk.

**So the library grew.** 1,677 typing lemmas were proved in two or more chunks of run 46199116377 and missing from the library, 14,016 repeated proofs in all. `Nat.lt_of_succ_lt_succ` was proved again in 332 of the 456 chunks: the sample only reached these lemmas after #47. They are in `libraries/init-labels.txt` now. Library run 46296121377 proves all 3,314 labels (2 skipped, as before): 4,359 lemmas, 216 MiB, 123 minutes. metamath-exe and mmverify.py accept it. mmj2's `definitionCheck` ran out of its 2 GB heap and accepts it with 12 GB, peaking at 9.3 GB resident (probe run 46308996116). `scripts/check-definitions` takes `TENET_ZFC_MMJ2_HEAP`. `library.yml` checks with 12 GB, and `init-run.yml`'s chunk checks, which load the library, run two at a time with 6 GB each.

**The sample again** (run 46308990748: `main` with #59 to #64, plus this change, `library_run=46296121377`, the same inputs). All 456 chunks pass all three checkers, and no chunk check ran out of heap.

| | Run 46199116377 | Run 46308990748 |
|---|---|---|
| Proved, all checked | 1,147 (25.2%) | **1,233 (27.0%)** |
| Refused | 2,532 | 2,802 |
| Over the time budget | 510 | 331 |
| Process stopped for memory | 231 | 53 |
| Errors | 139 | 140 |
| Translator CPU | 28.4 h | 16.1 h |
| mmj2 definitionCheck, summed | 26.1 h | 14.7 h |

- 90 gained, 4 lost (all 4 stopped for memory). Of the gained, 32 had been stopped for memory and 45 were over budget. 11 had stopped at `Classical.propDecidable`: those are #59's, which this run includes.
- 213 timeouts became refusals: those theorems now fail fast at the obstacle behind the cost. 43 hit `Acc.{1}`, 42 a `Nat.le` conversion over `HMod`, 25 "not a level of the tower: U. ran U", and 22 `Int.NonNeg`.
- The top refusals: `Acc.{1}` 1,116 (#48), conversions 586, `Int.NonNeg`'s condition 324, memberships 273, `Eq.{2}` 197.

## Choice in theorems (built)

tasks2.md, Task A step 4. In the library sample (run 46156144290), 251 of 4,439 theorems stopped first at "… depends on Classical.choice; theorems through choice aren't in the translator yet": `Classical.propDecidable` 81, then `Std.Slice.toList` and the range types. The model has had choice since [step 5](#quotients-and-choice-in-the-tower-built): `Classical.choice.{k}` is the least element in a well-ordering `W` of the tower's union, a parameter, and a constant that depends on it is `( ( lean.c ` U ) ` W )`. Only the theorem translator refused it.

**What changed** (`TheoremTranslator.cs`, `UniverseMembership.cs`):

- **The hypotheses.** A typing lemma, or a theorem, whose proof goes through choice has two more hypotheses after the universe's, as definitions have the layer:
  ```
  ( ( U e. lean.-tower /\ W e. ~P ( U. ran U X. U. ran U ) ) /\ W We U. ran U )
  ```
  The first is the domain of the well-ordering's layer (the delta step of a choice-dependent constant goes through it at `W`), the second is what choice needs to pick an element. Every other lemma keeps `U e. lean.-tower` alone, so the library and the outputs of theorems that avoid choice don't change: `Classical.propComplete` (Diaconescu, but proved without choice's data) comes out exactly as on `main`.
- **Which lemmas get them** is decided by the proof, not guessed: a lemma is proved under `U e. lean.-tower`, and if a step needs one of the two (a choice-dependent constant's delta step or typing lemma, or choice's spec), it is proved again under all three. The signal (`ChoiceNeeded`) is not a refusal, so no fallback can swallow it. A theorem is handled the same way.
- **`Classical.choice.{k}` is typed** (`lean-ty-Classical.choice.u1`): at `α` and `h` it is the least element of `α` in `W`, which is in `α` by choice's spec, written into the output once as `lean-Classical.choice.u1-spec` (the theorem `define` already writes).
- **Citing a lemma** uses the lemma's own hypothesis, and a constant that depends on choice, applied, is read as `( ( lean.c ` U ) ` W )` followed by its arguments.

**Checked:** `tests/fixtures/choice.ndjson` (from `Choice.lean`) and CI's step "Prove theorems through choice, and verify": `choice_pick` (through `Classical.choice`), `nonempty_decidable`, `Classical.byContradiction` and `Classical.not_not` (through `Classical.propDecidable`), each refused on `main`, each proved with the two hypotheses; metamath-exe (no `?Error`), mmverify.py and `scripts/check-definitions` accept the output. On a probe run (46192339467), `Classical.byCases` and `Classical.not_forall` proved and passed all three checkers too, and each of the six took under 7 s on a runner. `Classical.choose_spec` and `Classical.epsilon_spec` get past choice and stop at `Subtype.{0}`'s typing: "no proof yet that ( y ` (/) ) is in the universe ( U ` (/) )", tasks2.md's item 3.

**Not measured yet:** how many of the 251 now prove. As with #33, a theorem that gets past choice may stop at its next obstacle (the two above do). That count belongs to the next sample, taken on a library rebuilt from current `main` (tasks2.md item 8).

**The trust story doesn't change:** no new axiom. A theorem through choice holds for every well-ordering `W` of the tower's union, and ZFC proves one exists (`weth`), as the output's header says.

## Induction on indexed propositions, and η for maps (built)

tasks2.md, items 3, 4 and 6, and the second-largest first refusal of run 46199116377 (issue #68).

**`Int.NonNeg`: 294 theorems.** `Int.NonNeg : Int → Prop` has one constructor, `mk (n : Nat) : NonNeg (ofNat n)`: a data field and an index. Its recursor at a motive into Prop went to the substitution lemma (`SubstRecLemma`, for `Eq`), whose condition must be equalities, and `Int.NonNeg`'s is `E. y e. ( lean.Nat ` U ) v = ( ( lean.Int.ofNat ` U ) ` y )`. The fallback, case analysis with one case (`PropCasesRecLemma`), took only propositions with no indices, so the refusal stood. Of the 294, 170 had been item 4's "no hypothesis (/) e. ( lean.Nat ` U )" before #47; item 4's message no longer occurs in the sample, so this is its fix too. With `TENET_DEBUG=1` the chain is `Int.NonNeg.casesOn`, then `Int.nonneg_def`'s matcher or `Int.decNonneg`.

**What changed** (`Induction.cs`, `PropCases.cs`): case analysis takes indices. The major premise's proposition is unfolded at the parameters and the indices; in each case, after the fields are entered (`rexlimdva`) and the minor premise is applied to them, what remains of the case is equalities, index = the constructor's (`v = ofNat n`), and the goal is rewritten along them (`IndexedCase`, as `SubstRecLemma` does for `Eq`), then closed by the minor premise. A non-recursive indexed proposition with several constructors goes the same way; it was refused before ("induction on …, a proposition with 2 constructors, isn't typed yet").

**Item 3: "no proof yet that ( y ` z ) is in the universe ( U ` (/) )" (129 + 37).** The chain is `Subtype.{1}`, `PSigma.{0,0}`, `Subtype.{2}` or `funext.{2,1}`: a function variable applied, whose type is not maps into the level asked for, but a predicate `( 2o ^m α )` (Subtype's `p val`), a dependent product, or maps into a lower level. `UnivMem` now applies such a variable by its type (`ApplyText`: `fvixp` or `ffvelcdm`) and puts the type it lands in into the level (`gruel`). Under `TENET_DEBUG` the refusal prints its context.

**Item 6: η for maps (81).** `Std.Refl (fun a b => LE.le a b)` against `Std.Refl LE.le`: the conversion had no η. As a last resort, a λ against a stuck function `f` of a Π-type on the λ's domain `D` is converted through `f = ( z e. D |-> ( f ` z ) )` (`dffn5`, from `f`'s membership: `ixpfn` or `elmapfn`), with the bodies converted under the binder (`mpteq2dva`); nested λs take one step per binder (`ConvEta.cs`).

**Checked:** `tests/fixtures/gaps.ndjson` (from `Gaps.lean`, exported on a runner) and CI's step "Prove theorems by induction on indexed propositions and by η, and verify". `nonneg_ofNat` (`Int.NonNeg.rec`), `small_cases` (a two-constructor indexed proposition), `eta_fun` and `eta_rel` (η under a predicate variable, one and two binders) are each refused on `main` (with the four messages above) and prove on the branch, and metamath-exe, mmverify.py and `scripts/check-definitions` accept the output. On a probe run against Init's library (run 46291644248, all three checkers on everything that proved), these first-refused Init theorems now prove: `Erased.mk_inj`, `Option.unattach_some`, `instDecidableEqPSigma._proof_1`, `List.dropLast_eq_dropLastTR` (item 3) and `Std.OppositeOrderInstances.instLEReflOpposite` (item 6), each in about 20 s.

**Where the rest go:** `Int.ofNat_le` and `Int.max_le` get past `Int.NonNeg` and run out of a 300 s budget in `Nat.rec` conversions (`Int.subNatNat`), so for the `Int` theorems the next obstacle is time. `String.Pos.remainingBytes_inj` gets past η and stops at the existing translator error "syl: hypothesis syl.2 needs |- …" (81 in the sample), raised in `MemOf`'s step for a proof reached through data, not in the new code. How many of the 294 + 166 + 81 prove is for the next sample.
