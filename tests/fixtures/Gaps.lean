/-
Typing gaps of the library sample (docs/milestone3.md, "Induction on indexed propositions, and η for maps"):
- Int.NonNeg, one constructor with a data field and an index, and Small, two constructors and an index: each case of
  the condition ends in equalities between the indices and the constructor's, which the eliminator rewrites along.
- η: λ x, f x against f, under a predicate variable, so the conversion can't unfold its way around it.
Export: leanout Gaps -o gaps.ndjson -- nonneg_ofNat small_cases eta_fun eta_rel Int.ofNat_le (Lean 4.36.0).
-/
inductive Small : Nat → Prop
  | zero : Small 0
  | one : Small 1

theorem nonneg_ofNat (a : Int) (h : Int.NonNeg a) : ∃ n : Nat, a = Int.ofNat n :=
  Int.NonNeg.rec (motive := fun a _ => ∃ n : Nat, a = Int.ofNat n) (fun n => ⟨n, rfl⟩) h

theorem small_cases (n : Nat) (h : Small n) : n = 0 ∨ n = 1 :=
  Small.rec (motive := fun n _ => n = 0 ∨ n = 1) (Or.inl rfl) (Or.inr rfl) h

theorem eta_fun (P : (Nat → Nat) → Prop) (f : Nat → Nat) (h : P f) : P (fun x => f x) :=
  h

theorem eta_rel (P : (Nat → Nat → Prop) → Prop) (r : Nat → Nat → Prop) (h : P r) : P (fun a b => r a b) :=
  h
