# Milestone 4: universe elimination

Every output of milestone 3 holds under a hypothesis, `U e. lean.-tower`: `U` is an increasing ω-sequence of Grothendieck universes, the first containing ω. ZFC doesn't prove that such a tower exists (it needs inaccessible cardinals), so the results are "ZFC plus universes", not ZFC. Milestone 4 removes the hypothesis from theorems that don't really need it ([spec](spec.md#universe-elimination)).

This document says which universe facts the outputs use, which of them plain ZFC proves, how the tower is replaced by sets ZFC proves exist, and how the final theorem is stated with no hypothesis. The first part is built: **`Nat.add_zero` and `Nat.zero_add` come out in plain ZFC**, as

```
lean-zfc-Nat.add_zero $p |- ( A e. NN0 -> ( A + 0 ) = A ) $= … $.
lean-zfc-Nat.zero_add $p |- ( A e. NN0 -> ( 0 + A ) = A ) $= … $.
```

proved from Lean's proof term through the model, with no universe hypothesis and no `ax-groth`, accepted by metamath-exe, mmverify.py and mmj2's `definitionCheck` (`nat-bridge --lowered`, below). **So is the headline**, `List.length_append` as `set.mm`'s `ccatlen`, token for token:

```
lean-zfc-ccatlen $p |- ( ( S e. Word A /\ T e. Word B ) -> ( # ` ( S ++ T ) ) = ( ( # ` S ) + ( # ` T ) ) ) $= … $.
```

(`list-bridge --lowered`, [below](#the-headline-in-plain-zfc-built)), which needed a recursive type with a parameter (`List α`) and a witness tower built around the alphabets.

## What the outputs use

The tower enters a proof in one place: membership in a level, `( ph -> X e. ( U ` K ) )`, which `UniverseMembership.cs` proves by recursion on `X`. The levels themselves are used only through three lemmas proved from the tower's definition. Tracing `lean-nn0-Nat.add_zero` back with metamath-exe (`show trace_back … /essential`) lists exactly these:

| Universe fact | `set.mm` (Grothendieck) | Where the translator needs it | ZF proves it for weak universes? |
|---|---|---|---|
| each level is a universe | `lean-tw-u`: `( U ` K ) e. Univ` | every closure step below | `( U ` K ) e. WUni` |
| `Type k : Type (k+1)` | `lean-tw-s`: `( U ` K ) e. ( U ` suc K )` | a sort used as a term; motives into `Sort` (`Nat.below`) | yes, if the tower says so |
| ω is small | `lean-tw-om`: `_om e. ( U ` (/) )` | `Nat`, literals | yes, if the tower says so |
| membership is transitive | `gruel` | a member of a type that is in the universe | `wunelss` |
| pairs, tagged tuples | `gruop` | constructors' tuples | `wunop` |
| singletons, binary unions | `grusn`, `gruun` | the stages of an inductive type | `wunsn`, `wunun` |
| function spaces | `grumap` | arrow types, motive types `( G ^m T )` | `wunmap` |
| power sets | (`grupw`, inside the lemmas above) | none directly | `wunpw` |
| **indexed unions** | **`gruiun`** | a structure's product (`PProd`: `U_ z e. x U_ w e. y { tuple }`); a recursive type's union of stages (`U_ k e. _om ( rec ( F , (/) ) ` k )`) | **no** |
| motive levels | none | a recursor's motive ranges over the whole tower, `U. ran U` (`fnfvelrn`, `elssuni`); never needs to be a member of anything | not needed |

Everything in the table but indexed unions holds in a **weak universe** (`df-wun`: a transitive nonempty set closed under `U.`, `~P` and pairs), and ZF proves weak universes exist: `( R1 ` A )` is one for every limit ordinal `A` (`r1limwun`), and every set is in one (`wunex`, `wunex3`). None of this uses `ax-groth`.

What weak universes lack is closure under replacement: from `A e. W` and `A. x e. A B e. W`, `U_ x e. A B e. W` doesn't follow. A set closed under that too is a Grothendieck universe, `R1` at an inaccessible. So `gruiun` is the whole difference between what the outputs use and what ZFC proves, and lowering is about replacing each indexed union by an argument that a weak universe supports.

In `Nat.add_zero`'s proof (with Lean's `Nat`, `PProd`, `Eq`, `HAdd`, `Add`, `OfNat`, `instHAdd`, `instAddNat`, `instOfNatNat`, `Nat.below`, `Nat.brecOn`, `Nat.add.match_1`, `outParam`), `gruiun` is used twice: `lean-ty-Nat` (the union of `Nat`'s stages) and `lean-ty-PProd.u1_1` (`PProd`'s pairs).

## Replacing the tower

### The lowered tower (built)

Two definitions, both checked by mmj2's `definitionCheck`:

```
df-lean.-wuni   $a |- lean.-wuni = { w e. WUni | A. x e. w ( R1 ` ( ( rank ` x ) +o _om ) ) e. w } $.
df-lean.-wtower $a |- lean.-wtower = { f | ( ( f : _om --> lean.-wuni /\ _om e. ( f ` (/) ) )
                                          /\ A. n e. _om ( f ` n ) e. ( f ` suc n ) ) } $.
```

`lean.-wtower` is `lean.-tower` with `Univ` replaced by `lean.-wuni`: **reflecting weak universes**, weak universes that contain, with each member `x`, the weak universe `( R1 ` ( ( rank ` x ) +o _om ) )` that `wunex3` builds around `x`. With `--lowered`, the model's universe argument ranges over `lean.-wtower` instead of `lean.-tower`; every definition, equation and lemma is otherwise the same text. The three tower lemmas are proved from the new definition word for word, with `lean.-wuni` for `Univ`, and two more say what a level is:

- `lean-wu-w`: `|- ( W e. lean.-wuni -> W e. WUni )`;
- `lean-wu-r`: `|- ( ( W e. lean.-wuni /\ X e. W ) -> ( R1 ` ( ( rank ` X ) +o _om ) ) e. W )`, the reflection step.

### Closure in a weak universe (built)

`UniverseMembership.cs` takes the weak-universe lemma for each Grothendieck one: `wunop`, `wunsn`, `wunun`, `wunxp`, `wunmap`, `wunelss` (transitivity), `wun0` and `wunom` (finite ordinals). They are in deduction form, `( ph -> U e. WUni ) ⇒ …`, so no context juggling is needed. The two kinds of indexed union are bounded instead (`BoundedIun`):

- **A union of tuples**, `U_ z e. A U_ w e. B { <. c , <. z , w >. >. }`, as structures and the constructor steps of inductive types are built. Each tuple lies in the product of its components' sets, so the union is a subset of `( { c } X. ( A X. B ) )` (`opelxpd`, `snssd`, `iunssd`). That product is a member of the level (`wunxp`, `wunsn`), and so is every subset of a member (`wunss`). No replacement: the bound is computed from the term.
- **A recursive type's union of stages**, `U_ k e. _om ( rec ( F , (/) ) ` k )`. The stages grow with `k`, and no fixed product bounds them; this is where reflection comes in. Each stage is a member of the small weak universe `( R1 ` ( ( rank ` (/) ) +o _om ) )`, by the same induction over ω as before (`finds2`), with that weak universe for the level. So the union is a subset of it (`wunelss`, `iunssd`), and it is a member of every level (`lean-wu-r` at `(/)`). So the union is a member of the level (`wunss`).

For a type without parameters, such as `Nat`, the stages are bounded by the weak universe around `(/)`. **A type with one parameter** (`List α`) is bounded by the weak universe around `{ α }`, `( R1 ` ( ( rank ` { α } ) +o _om ) )` (built): it contains `α` (`wunex3`: `{ α }` is a subset, `snidg`), so `List`'s step, `S u. ( { nil } u. U_ y e. α U_ z e. S { cons y z } )`, stays inside it by the same induction over ω, with `α`'s elements in it by transitivity (`wunelss`). It is a member of every level that has `α`, by `lean-wu-r` at `{ α }` (`wunsn`). The parameter is the one variable of the context the stage function mentions, other than the tower (`StageCore`). With several parameters it is the weak universe around `( { α } u. { β } )` (built; `elun1`, `elun2`).

**Fields of infinite types.** Every member of the weak universe around `(/)` is finite, so it can't hold the stages of a type with an `Int` in it, as `Lean.Grind.CommRing.Poly`. The types of the constructors' fields join the parameters: `Poly`'s stages are in the weak universe around a set with `( lean.Int ` U )` as a member, which each level that has `Int` contains. Only the types that the weak universe around the parameters isn't shown to contain are added (`StageCore`), so `Nat` and `List` are bounded as above. A field's type that depends on another field isn't added.

### ZFC proves a lowered tower exists (built)

`TowerWitness.cs` proves, once per output,

```
lean-wit-tw $p |- lean.-wit e. lean.-wtower $= … $.
```

for a third definition,

```
df-lean.-wit $a |- lean.-wit = ( n e. _om |-> ( R1 ` ( _om .o ( _om .o suc n ) ) ) ) $.
```

`R1` at the limit ordinals ω·(ω·(n+1)) = ω²·(n+1), written with `set.mm`'s ordinal multiplication. The lemmas:

| Lemma | Statement | From |
|---|---|---|
| `lean-wit-lim1` | `( N e. _om -> Lim ( _om .o suc N ) )` | `omsuc`, `oalimcl` |
| `lean-wit-lim` | `( N e. _om -> Lim ( _om .o ( _om .o suc N ) ) )` | `omlimcl` |
| `lean-wit-add` | `( ( ( C e. V /\ Lim C ) /\ B e. ( _om .o C ) ) -> ( B +o _om ) e. ( _om .o C ) )` | `omlim`, `eliun`, `oawordri`, `omordi`, `ontr2` |
| `lean-wit-fv` | `( N e. _om -> ( lean.-wit ` N ) = ( R1 ` ( _om .o ( _om .o suc N ) ) ) )` | `fvmpt` |
| `lean-wit-wu` | `( N e. _om -> ( R1 ` ( _om .o ( _om .o suc N ) ) ) e. lean.-wuni )` | `r1limwun`, `rankr1ai`, `lean-wit-add`, `r1ord` |
| `lean-wit-f` | `lean.-wit : _om --> lean.-wuni` | `fmpt` |
| `lean-wit-om` | `_om e. ( lean.-wit ` (/) )` | `lean-wit-add` at `(/)`, `oa0r`, `onssr1` |
| `lean-wit-s` | `A. n e. _om ( lean.-wit ` n ) e. ( lean.-wit ` suc n )` | `omordi` twice, `r1ord` |
| `lean-wit-tw` | `lean.-wit e. lean.-wtower` | `elabg` |

The one real step is `lean-wit-add`: below ω·C, for C a limit, adding ω stays below. A member `B` of `( _om .o C ) = U_ x e. C ( _om .o x )` is below some `ω·x` with `x ∈ C`, so `B + ω ⊆ ω·x + ω = ω·suc x`, and `suc x ∈ C`. Applied to `rank x`, it says that `R1 ( rank x + ω )` is a member of `R1 ( λ )` for each `x` in it: each level is reflecting.

### The theorem with no hypothesis (built)

A lowered theorem has the form `|- ( ( U e. lean.-wtower /\ ph ) -> ps )`. `U` is a class variable, so the theorem holds with `lean.-wit` for `U`; with `lean-wit-tw` and `mpan` it becomes `|- ( ph -> ps )` (`TowerWitness.Discharge`). When `U` occurs in neither `ph` nor `ps`, that is a statement of plain ZFC about `set.mm`'s own objects. `nat-bridge` already restates `Nat.add_zero` in `NN0`, `( ( U e. lean.-wtower /\ A e. NN0 ) -> ( A + 0 ) = A )`, so:

```
$ tenet-zfc nat-bridge tests/fixtures/theorems.ndjson set.mm natbridge-zfc.mm 2 Nat.add_zero --lowered
…
lean-wit-tw: |- lean.-wit e. lean.-wtower
lean-zfc-Nat.add_zero: |- ( A e. NN0 -> ( A + 0 ) = A )
```

When `U` does occur in the statement (`A e. ( lean.Nat ` U )`), discharging still gives a theorem of ZFC, about the model at `lean.-wit`; the bridges are what turn it into a statement in `set.mm`'s vocabulary. The plain theorem doesn't depend on which witness is used: any lowered tower gives the same statement.

### The headline in plain ZFC (built)

`lean-ccatlen` quantifies over a universe: its hypotheses are `A e. ( U ` (/) )` and `B e. ( U ` (/) )`, the alphabets as types of Lean's `Type`. `lean.-wit`'s first level is a fixed set, `R1 ( ω² )`, which doesn't contain arbitrary `A` and `B`, so discharging needs a tower built around them. `TowerWitness.EnsureAround` proves, for a class variable `X`, that

```
( m e. _om |-> ( R1 ` ( _om .o ( _om .o suc ( ( rank ` X ) +o m ) ) ) ) )
```

is a lowered tower (`lean-witx-tw`) whose first level contains `X` when `X` is a set (`lean-witx-x`). The proofs are `lean-wit-*`'s at the ordinal `( rank ` X ) +o m` instead of `m` (they only used that it is an ordinal: `lean-witx-lim1`, `lean-witx-lim`, `lean-witx-wu`, `lean-witx-s`, with `oasuc` for the successor), plus one new step: `rank X` is below `ω·( ω·suc rank X )` (`omword2` twice), so `X e. ( R1 ` … )` (`rankr1ag`, with `unir1`: every set is well-founded). It is the reflection argument in its simplest form, and no definition is added: the tower is written out.

Then `list-bridge --lowered`:

1. `lean-ccatlen`, from Lean's proof in the lowered tower (the same steps as the tower version; `wunun` for `gruun`);
2. `lean-zfc-ccatlen0`: `|- ( ( A e. V /\ B e. W ) -> ( ( S e. Word A /\ T e. Word B ) -> … ) )`, with `U` the tower around `{ A , B }` (`prex`, `prid1g`, `prid2g`, `wunelss`);
3. `lean-zfc-ccatlen`, at `A := ran S` and `B := ran T`: these are sets (`rnexg`), and a word over `A` is a word over its own range (`wrdf`, `ffrn`, `iswrdi`). So the alphabets need no hypothesis at all, and the statement is `ccatlen`'s.

All three checkers accept the output, and `scripts/check-axioms` lists for `lean-zfc-ccatlen` the same axioms as for `lean-zfc-Nat.add_zero` below (ZF without choice, and the complex-number axioms); `lean-witx-tw` and `lean-witx-x` rest on ZF alone. CI's demo job runs it, and checks that `check-axioms` still rejects `lean-ccatlen`.

### Theorems in plain ZFC: `theorem --lowered` (built)

`theorem … --lowered` proves each theorem in the lowered tower as usual (`lean-thm-…`, under `U e. lean.-wtower`), then writes it again with no universe hypothesis, as `lean-zfc-thm-…` (`PlainTheorem.cs`). The tower that replaces `U` depends on the theorem's type parameters, the hypotheses `A e. ( U ` (/) )`:

| Type parameters | Tower | Hypothesis becomes | Example |
|---|---|---|---|
| none | `lean.-wit` (`lean-wit-tw`) | (none) | `Nat.add_zero`: `( A e. ( lean.Nat ` lean.-wit ) -> … )` |
| one, `A` | the tower around `A` (`lean-witx-tw`; `A` is in its first level by `lean-witx-x`) | `A e. _V` | `List.length_nil`: `( A e. _V -> … )` |
| two, `A` and `B` | the tower around `{ A , B }` | `A e. _V`, `B e. _V` | `List.map_cons` |

The other hypotheses stay, with `U` replaced. So a theorem about `List α` holds for every set `α`, not only for those in some fixed level. `theorem-all --lowered` does the same per chunk, and lists each theorem's outcome in `chunk-NNNN.plain`.

These are theorems of ZFC **about the model**: their statements speak of the model's constants (`lean.Eq`, `lean.Nat`, `lean.List`) at a tower ZFC proves exists, not yet of `set.mm`'s own objects. Turning one into `set.mm`'s vocabulary is a bridge's job, as `list-bridge` does for `ccatlen`.

**All 28 theorems of the starter library lower** (CI's `theorem-library` job, run 46189945409): 17 about `Nat` discharged by `lean.-wit`, 8 about `List` by the tower around their type, and 3 about `List.map` (two types) by the tower around both. The output passes metamath-exe, mmverify.py and mmj2's `definitionCheck`, and `scripts/check-axioms` accepts every `lean-zfc-thm-…`. CI's `emit-and-verify` job runs three of them on every push, and checks that `check-axioms` still rejects the tower version.

### Definitions in plain ZFC: `define --lowered` (built)

`define … --lowered` and `define-all … --lowered` translate in the lowered tower and write each definitional equation and computation rule again with no universe hypothesis, as `lean-zfc-…-eq` and `lean-zfc-…-iota` beside `lean-…-eq` and `lean-…-iota`, through the same `PlainTheorem` as theorems. Two things differ from theorems:

- An equation states `$d` conditions written by hand (every argument apart from `U` and from the bound variables), beyond what its proof needs. The plain copy cites the equation, so it must meet all of them: `DischargeAll` takes each theorem's stated `$d` list, not only the one its proof needs. (Without it metamath-exe rejected the copies: `lean-Nat.zero-iota` requires `A` and `B` disjoint.)
- Because a type parameter `A` must stay apart from `U`, the tower around `A` can't stand for `U`. Those equations are discharged at `lean.-wit`, with the hypothesis `A e. ( lean.-wit ` (/) )`: plain ZFC, for every `A` in that fixed level rather than every set.

`define-all --lowered` adds two columns to `chunk-NNNN.tsv` (the equation in plain ZFC, and why not) and writes `chunk-NNNN.plain`. CI runs `define --lowered` on `Nat` and `List` with their constructors and recursors, and `define-all --lowered` in two chunks, through all three checkers and `check-axioms`, and checks that the tower equation fails `check-axioms`.

**`scripts/check-axioms-all`** applies `check-axioms`' rules to every plain theorem of a run folder, one metamath-exe session per chunk instead of one per theorem: the axioms (ZFC's, by name; no `ax-groth` through anything used) and the statement (no `U`, tower, `Univ` or `WUni`). `init-run.yml` runs it when a run is lowered and fails the totals on any failure; CI checks that it rejects a tower equation listed as plain.

### The primes cone in plain ZFC (measured)

`.github/workflows/primes-cone.yml` (tasks2.md Task C step 4) exports `infinitude_of_primes`' cone from `examples/Primes.lean` and runs it three ways on GitHub's runners: `theorem-all` in the Grothendieck tower, `theorem-all --lowered`, and `define-all --lowered`; every chunk through metamath-exe, mmverify.py and mmj2's `definitionCheck`, every plain theorem through `check-axioms-all`, and `scripts/compare-lowered` theorem by theorem. Today's `Primes.lean` (`Classical.em` only, no `Classical.choose`) has a cone of 137 theorems and 249 constants (milestone 5's 146 was the file before that change).

| | Run 46279329646 | Run 46284766604 | Run 46291938099 |
|---|---|---|---|
| theorems proved and checked, Grothendieck tower | 119 | 123 | 120 |
| theorems proved and checked, lowered | 119 | 118 | 118 |
| ... written with no universe hypothesis, and accepted by `check-axioms` | **119** | **118** | **118** |
| proved in the tower, not in plain ZFC | 1 (a crash) | 5 (2 crashes, 3 timeouts) | 2 (a crash, a timeout) |
| in plain ZFC, not proved in the tower | 1 (a timeout in the tower) | 0 | 0 |

**No theorem of the cone is lost to lowering.** Every difference between the two runs is a theorem near the 120-second budget or one stopped by the memory guard when two heavy chunks shared a runner (the `Nat.sub` family: `Nat.add_sub_add_left`, `Nat.sub_sub`, `Nat.mul_sub_left_distrib`), and the same theorems move between runs of the same build. The one refusal specific to the lowered tower is "quotients and choice in the lowered tower are not built yet", on `Classical.em` and `Classical.choose_spec`, which the tower refuses too ("no proof yet that ( y ` z ) is in the universe"). Not proved either way (14 to 18): `exists_prime_factor_le`, `exists_prime_factor` and `infinitude_of_primes` over the budget or crashed, the `Nat.sub` lemmas above, and the three choice theorems. Those are Task A's and Task E step 1's, not universes. Proved in plain ZFC among `Primes.lean`'s own: `fact_pos`, `dvd_fact`, `not_forall`, `not_imp` (and `fact_succ` in one run).

All 249 constants of the cone translate lowered with verified equations and computation rules. Before the `lean.-wit` fallback (run 46284766604), 211 of the 249 equations were discharged, and the 38 others were exactly the equations with a type parameter apart from `U` (`Add`, `BEq`, `LT`, `LE` and their fields at `α`). All 227 plain theorems passed `check-axioms`. After it (run 46291938099), **all 249 equations of the cone are plain ZFC**, all five chunks pass the three checkers, and every plain theorem passes `check-axioms`.

### Init in plain ZFC: the lowered library and the sample (measured)

**The definitions.** `init-run.yml` with `mode=definitions` and `lowered` (run 46299520982), all of `Init` in 40 chunks of 500: **every equation and computation rule the tower translates is plain ZFC**, 19,618 equations and 684 computation rules, 20,302 plain theorems, all 40 chunks through the three checkers and every plain theorem through `check-axioms`. The constants that don't translate are the tower run's: 266 too large for mmj2's definition check, and 7 through `Acc` or choice.

**The library.** `library.yml` with `lowered` (run 46279163277) proves Init's library in the lowered tower: 1,992 lemmas, all three checkers. 195 of the 1,641 labels are refused, against 9 in the tower: 92 at a union `U_ y e. ( lean.Nat ` U ) U_ z e. ( … lean.LT.lt … y … )`, 14 at `String.Pos.Raw`'s, 14 at `Bool.Reflects`'s, 10 because `lean.Int` isn't shown to be in the weak universe around `(/)`, and 5 at quotients.

**The sample.** `init-run.yml` with `lowered`, the same 1-in-10 sample as the tower resample (4,559 theorems, `budget=120`, `chunk_size=10`), citing that library (run 46287193972): all 456 chunks pass all three checkers, and every plain theorem passes `check-axioms`.

| | Grothendieck tower (run 46199116377) | Lowered (run 46287193972) |
|---|---|---|
| proved, all three checkers | 1,147 (25.2%) | 776 (17.0%) |
| plain ZFC: discharged, checked, `check-axioms` | none | **776 (17.0%)** |
| timeout / crash | 510 / 231 | 57 / 5 |

`scripts/compare-lowered` matches them theorem by theorem: 759 theorems prove in both, 17 prove only lowered (over the budget or crashed in the tower run), and **388 prove in the tower but not lowered**. Every one of those is refused for a reason about the lowered tower, not a time-out (2 are):

| Why the 388 don't lower | Theorems |
|---|---|
| an indexed union with no bound free of its variable: a structure whose second field ranges over a proposition depending on the first (`Fin n`, `Char`, `String.Pos`, `BitVec`, `Bool` facts), or a dependent pair | 274 |
| a dependent product `X_ z e. x ( y ` z )` or a map into a family, not shown to be in a level (the type-family case of [reflection](#where-reflection-is-needed)) | 63 |
| a parameter-free type (`lean.Int`, `lean.Int.Internal.Linear.…`) not shown to be in the weak universe around `(/)` | 35 |
| a conversion that comes out differently in the lowered tower | 10 |
| quotients in the lowered tower | 3 |
| over the budget | 2 |
| a union's variable in the hypotheses | 1 |

The first row is the next fix, and most of it is not reflection: a proposition is `(/)` or `1o`, so a proof field lies in `1o` and the union in a product.

**A subtype's proof field, bounded (built, keithadler/tenet-zfc#75).** `BoundedIun` bounds a component that ranges over a proposition depending on the union's variable by `1o` (`lean-pf0`: a member of a proposition is `(/)`), and does so only when the ordinary bound mentions that variable. The lowered library rebuilt with it (run 46299526755) proves 2,096 lemmas and refuses 89 of 1,641 labels (from 195). The sample again with that library (run 46307667693; GitHub lost the runner of one job, so 444 of 456 chunks, 4,439 theorems), compared on the same 444 chunks:

| | Grothendieck tower | Lowered, before #75 | Lowered, with #75 |
|---|---|---|---|
| proved, all three checkers | 1,125 | 756 | 1,022 |
| plain ZFC (discharged, checked, `check-axioms`) | none | 756 | **1,022 (23.0%)** |
| proved in the tower, not in plain ZFC | | 383 | 140 |
| in plain ZFC, not proved in the tower | | 14 | 37 |

Every chunk passes all three checkers and every plain theorem passes `check-axioms`. Of the 140 left: 88 stop at a dependent product or a map into a family (`X_ z e. x ( y ` z )`, reflection's case 2), 35 at a parameter-free type not shown to be in the weak universe around `(/)` (`lean.Int` and the types built on it), 7 at other unions, 3 at conversions, 3 at quotients, 3 over the budget or crashed, 1 at a union whose variable is in the hypotheses. The second is case 2 of [where reflection is needed](#where-reflection-is-needed). The lowered run has far fewer timeouts (57 against 510), but that is not a speed-up: of the 510 theorems over the budget in the tower, 477 are refused lowered, 345 of them at one of the lowered-only obstacles above, before the budget runs out.

**The sample of 10 December (measured).** The same 1-in-10 sample, lowered, on `main` at `6701db3` (run 48645180070; library run 48593216844, 4,066 lemmas; 600 s a theorem, 32 theorems a chunk):

| | Lowered, 30 November (#75) | Lowered, 10 December |
|---|---|---|
| theorems sampled | (see above) | 4,559 |
| proved, all three checkers | 1,022 | 1,574 |
| plain ZFC (discharged, checked, `check-axioms`) | 1,022 (23.0%) | **1,574 (34.5%)** |
| refused | | 2,863 |
| stopped for memory | | 112 |
| error | | 10 |

All 143 chunks pass all three checkers, and all 1,574 pass `check-axioms`. The tower sample of 9 December proved 1,579 of the same 4,559 (34.6%), with a 120 s budget and on an older commit, so the two are not a like-for-like pair. The tower sample on `main` at `7168a33` (11 December, run 48722796311, 120 s budget, chunks of 10) proved 1,824 (40.0%); the plain-ZFC sample above ran on `6701db3` with a 600 s budget and chunks of 32, so that pair is closer but still not like for like.

What stops the 2,863, by the reason given:

| Reason | Theorems |
|---|---|
| "no bound yet for the union body": a dependent product over a type family that is a variable ([reflection's case 2](#where-reflection-is-needed)) | 1,879 |
| a conversion ("can't show") | 333 |
| quotients and choice in the lowered tower, not built then (built since, not measured again) | 235 |
| a membership not shown | 118 |
| other unions with no bound (106 on `String`, 55 on `Nat`, and smaller groups) | about 200 |
| a definition too large for mmj2's definition check | 36 |

The first row is one cause. 1,166 of its theorems carry the same message, from typing `WellFounded.Nat.fix.go` (run 48721518133): its motive is a variable family `y`, and the product `X_ p e. A ( ( y ` p ) ^m … )` is not in a level for an arbitrary `y`. A weak universe is not closed under that, so the generic lemma is false there as stated and only its instances hold. The same happens at `funext` and at a matcher's motive (`List.get.match_1`). Everything on `Nat.gcd`, and so `Int` division, goes through `WellFounded.Nat.fix`. **Built, by a simpler route** (`Families.cs`): a constant whose lemma is refused for lack of a bound is typed where it is used, by its value with the arguments substituted, where the family is a particular one and its products have bounds (for `Nat.gcd` the motive is the constant `Nat`); the run prints `no lemma for every family: …` for each. `Nat.gcd`, and `funext`, `congrFun`, `PSigma` and `DecidableEq` at `Nat`, are typed this way (fixture `families.ndjson`). A theorem whose own statement quantifies over a family is still refused, until the per-theorem reflection witness is built. The table above was measured before this, and hasn't been measured again.

### Checking for `ax-groth`

`scripts/check-axioms <metamath> <out.mm> <label>…` runs metamath-exe's `show trace_back <label> /axioms`, which lists every axiom a theorem rests on through every theorem it uses, so a use of `ax-groth` anywhere below (through `grothtsk`, `inaex`, …) shows as `ax-groth`. It fails if `ax-groth` is listed, or if the statement still mentions `U`, `lean.-tower`, `lean.-wtower`, `Univ` or `WUni`. CI runs it on `lean-zfc-Nat.add_zero`, and with `--axioms-only` on `lean-wit-tw` (which names the tower by design). It also checks the check: it must fail on `lean-nn0-Nat.add_zero` (the restatement before the discharge, which has the hypothesis) and on `set.mm`'s `inaex` (proved from `ax-groth`). For `lean-zfc-Nat.add_zero` the list is

```
ax-1 ax-10 ax-11 ax-12 ax-1cn ax-1ne0 ax-1rid ax-2 ax-3 ax-4 ax-5 ax-6 ax-7 ax-8 ax-9 ax-addass ax-addcl ax-addrcl ax-cnex ax-cnre ax-distr ax-ext ax-gen ax-i2m1 ax-icn ax-inf2 ax-mp ax-mulass ax-mulcl ax-mulcom ax-mulrcl ax-nul ax-pow ax-pr ax-pre-ltadd ax-pre-lttri ax-pre-lttrn ax-pre-mulgt0 ax-reg ax-rep ax-resscn ax-rnegex ax-rrecex ax-sep ax-un
```

the axioms of ZF as `set.mm` states them (not even choice, `ax-ac`), and the complex-number axioms (`ax-1cn` …, which `set.mm` proves from ZFC's construction of the reals: they are theorems `axcnex`, `ax1cn`… restated as axioms for convenience); no `ax-groth`.

Note that the tower outputs never used `ax-groth` either: the tower was a hypothesis, not an axiom. What changes is that the hypothesis is now discharged.

## Where reflection is needed

The two bounded shapes cover structures and parameter-free recursive types. Three kinds of indexed union remain, and each needs more of the reflection principle.

1. **Recursive types with parameters** (`List α`, `Option α` nested in a recursive type): as above, `lean-wu-r` at the parameters. Built for one parameter; several are the same with the parameters tupled.
2. **Unions over a type family**, as Σ-types and dependent Π-types are built: `U_ a e. A ( B ` a )` with `B : A → Type u`. Each `( B ` a )` is in the level, but nothing bounds them uniformly: in `R1 ( ω² )` the family `n ↦ R1 ( ω·n )` over `ω` has no bound below ω². This is a genuine use of replacement. ZF proves the reflection principle for any one class function `F`: there are arbitrarily large limit ordinals `λ` with `F ( x ) ∈ R1 ( λ )` for every `x ∈ R1 ( λ )` (iterate `x ↦ sup { rank F ( y ) + 1 : y ∈ R1 ( x ) }` ω times). In `set.mm` this is one schematic theorem, with `F` a class variable in which `x` may occur free, proved once by hand: ZF proves each instance, and `set.mm`'s class variables make the instance a substitution. Per theorem, the translator then collects the finitely many families its proof unions over (each `x ↦ U_ a e. x ( B ` a )` with its parameters tupled into `x`), and chooses the levels bottom-up, `λ_0` closed under the level-0 families, `λ_1 > λ_0` under the level-1 families, and so on. A level-k family mentions only levels below k, so the choice is not circular. Then `lean-wit` becomes a per-theorem witness, still proved in ZF.
3. **Statements that quantify over a universe**, such as `List.length_append` for every `α : Type` (`lean-ccatlen` has the hypothesis `A e. ( U ` (/) )`). In a lowered tower this says "for every `α` in the first level". To state it for every set, the witness must start above a given set: `R1` at `ω·( ω·suc n +o rank A )`-style levels, so that `A e. ( lean.-wit ` (/) )`, and `Discharge` then gives `|- ( ( A e. V /\ … ) -> … )`. This is the reflection argument in its simplest form, and the route to `lean-ccatlen` in plain ZFC. **Built** ([above](#the-headline-in-plain-zfc-built)), as `( R1 ` ( _om .o ( _om .o suc ( ( rank ` X ) +o n ) ) ) )`.

What reflection can't lower is a proof that uses a universe as a set closed under replacement *for every function on it*, not just for the ones the proof names: a proof that `Type` is a model of something (a category of all small sets with all its limits, or the consistency of ZFC itself). Those stay ZFC plus universes, and the report names them.

## The per-output report

Each output's header (from milestone 3) now says whether its theorems are plain ZFC. A lowered output says that its lemmas assume `U e. lean.-wtower`, that ZFC proves a lowered tower exists (`lean-wit-tw`), how indexed unions were bounded, and lists the plain-ZFC theorems. The header of `nat-bridge … Nat.add_zero Nat.zero_add --lowered` (then the levels used, by declaration, as in milestone 3):

```
Assumptions (the universe analysis of docs/spec.md).
Universes: lowered (docs/milestone4.md). Lemmas have the hypothesis U e. lean.-wtower: U is an increasing
omega-sequence of reflecting weak universes (lean.-wuni: weak universes containing, with each member x, the
weak universe R1 at rank x + omega), the first containing omega, and Lean's Sort (k+1) is ( U ` k ). ZFC
proves such a tower exists: lean-wit-tw, for lean.-wit = R1 at the limit ordinals omega^2 (n + 1). So a
theorem whose statement doesn't mention U holds outright: the universe hypothesis is discharged.
No ax-groth: weak universes are closed under pairs, unions, power sets and function spaces, which ZF proves;
indexed unions, which they lack, were bounded (by a product of the components' sets, or, for a recursive
type's stages, by R1 at rank 0 + omega, a member of every level: the reflection step).
Plain ZFC (no universe hypothesis, no ax-groth; scripts/check-axioms checks both): 
  lean-zfc-Nat.add_zero (Nat.add_zero), lean-zfc-Nat.zero_add (Nat.zero_add).
```

A Grothendieck-tower output says instead that none of its theorems is plain ZFC, and points to `--lowered`. A lowered run that meets an indexed union it can't bound is refused with the declaration and the union, for example `no bound yet for the union body … in a weak universe (milestone 4: an indexed union needs reflection)`: that is the list of declarations that need a universe, and why.

## Measurements

On an Apple-silicon Mac shared with other long jobs (so wall times are inflated; CPU times are the comparable figure):

| Run | `$p` statements | Output | CPU |
|---|---|---|---|
| `nat-bridge … 2 4 256 Nat.add_zero` (Grothendieck tower) | 101 | 0.79 MB | 17 s |
| `nat-bridge … 2 Nat.add_zero --lowered` | 111 | 0.80 MB | 17 s |
| `nat-bridge … 2 4 256 Nat.add_zero Nat.zero_add --lowered` | 135 | 1.30 MB | 37 s (0.39 GB peak) |

| `list-bridge library.ndjson … List.length_append --lowered` | 262 | 6.9 MB | 1 to 4 minutes wall at the lowest priority, on a Mac with load averages from 14 to over 400 (not a CPU measurement) |

Lowering costs nothing measurable: the closure lemmas swap one for one, and the two bounded unions are a few steps each. The witness lemmas are proved once per output, nine theorems of 1 to 31 steps each before sharing. `Nat.zero_add` (induction through `Nat.brecOn` into `Prop`) lowered with no further change, as `lean-zfc-Nat.zero_add`: `|- ( A e. NN0 -> ( 0 + A ) = A )`. All three outputs pass metamath-exe, mmverify.py and mmj2's `definitionCheck`.

## Order of work

1. **Done:** the lowered tower, weak-universe closure, the two bounded unions, the ZFC witness, `Discharge`, `check-axioms` in CI, the header; `Nat.add_zero` and `Nat.zero_add` in plain ZFC.
2. **Done:** recursive types with one parameter (`lean-wu-r` at `{ α }`), and `list-bridge --lowered`: `List.length_append` as `ccatlen` in plain ZFC, with the tower around the alphabets (case 3 above).
3. **Done:** `theorem --lowered` and `theorem-all --lowered` (all 28 library theorems lower); `define --lowered` and `define-all --lowered` (all of `Init`'s translated definitions lower: 20,302 equations and computation rules); a lowered library and a lowered sample of `Init` (776 of 4,559 theorems in plain ZFC, against 1,147 in the tower, with the 388 ranked by reason); the primes cone (as many theorems in plain ZFC as in the tower).
4. The reflection theorem schema, proved once in `set.mm`, and per-theorem witnesses for unions over type families (case 2).
5. Make lowering the default once it covers what the tower covers, with the tower as the fallback for declarations that need it, reported per declaration.

The gate stays the spec's: mathlib's `Nat` and `Int` files in plain ZFC.

## Which axioms the plain-ZFC outputs use (measured)

Plain ZFC is the ceiling `scripts/check-axioms` enforces. How far below it the outputs sit is a separate question, and the one Colin McLarty's argument is about: his foundation for the large structures is finite-order arithmetic, far weaker than ZFC. `scripts/check-axioms` now prints, after its labels, how many of the theorems it passed rest on each set-theory axiom and on choice.

First measurement, from the 24 plain-ZFC theorems CI checks by name on `main` (run 48556704408, 10 December 2026; `lean-zfc-Nat.add_zero`, `lean-zfc-thm-List.length_nil` and the rest):

| Axiom | Theorems that rest on it |
|---|---|
| Choice (`ax-ac`, `ax-ac2`, `ax-cc`, `ax-dc`) | **0 of 24** |
| Replacement (`ax-rep`) | 24 of 24 |
| Power set (`ax-pow`) | 24 of 24 |
| Infinity (`ax-inf2`) | 24 of 24 |
| Regularity (`ax-reg`) | 24 of 24 |
| Extensionality, separation, empty set, pairing, union | 24 of 24 |

So these outputs are theorems of ZF: none uses choice. All use replacement, and that is no surprise as built: the model's types are unions of stages defined by `rec`, and the weak universes are `R1` at a limit ordinal, both of which `set.mm` builds with replacement. Whether the mathematics needs it is not shown by this count. Not measured yet: where replacement enters each proof (the model's constructions, or a `set.mm` lemma that could be avoided), and the same count over the lowered library and sample.

