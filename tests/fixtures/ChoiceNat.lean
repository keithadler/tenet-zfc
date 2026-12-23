/-
A theorem about Nat whose proof goes through Classical.choice (Classical.byContradiction decides the proposition with
Classical.propDecidable), though its statement doesn't mention it. The model proves it with choice's well-ordering W
among its hypotheses; `nat-bridge` restates it, with W discharged, as ( A + 0 ) = A.
Export: leanout ChoiceNat -o choicenat.ndjson -- ChoiceNat.add_zero (Lean 4.36.0).
-/
theorem ChoiceNat.add_zero (n : Nat) : n + 0 = n :=
  Classical.byContradiction fun h => h rfl
