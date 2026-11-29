/-
Induction on propositions with indices that aren't recursive (docs/milestone3.md, "Int.NonNeg and indexed cases"):
Int.NonNeg, one constructor with a data field, and Small, two constructors with none. Each case of the condition ends
in equalities between the indices and the constructor's, which the eliminator rewrites along.
Export: leanout Indexed -o indexed.ndjson -- nonneg_ofNat small_cases Int.ofNat_le (Lean 4.36.0).
-/
inductive Small : Nat → Prop
  | zero : Small 0
  | one : Small 1

theorem nonneg_ofNat (a : Int) (h : Int.NonNeg a) : ∃ n : Nat, a = Int.ofNat n :=
  Int.NonNeg.rec (motive := fun a _ => ∃ n : Nat, a = Int.ofNat n) (fun n => ⟨n, rfl⟩) h

theorem small_cases (n : Nat) (h : Small n) : n = 0 ∨ n = 1 :=
  Small.rec (motive := fun n _ => n = 0 ∨ n = 1) (Or.inl rfl) (Or.inr rfl) h
