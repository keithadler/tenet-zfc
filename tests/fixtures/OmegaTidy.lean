namespace OmegaTidy
open Lean.Omega

/-- `tidyConstraint` flips the sign of a constraint whose first coefficient is negative. Its value is a
`Lean.Omega.Coeffs`, which is `List Int` once unfolded (`Nat.sqrt.iter_sq_le`'s `omega` step). -/
theorem tidy_eval :
    tidyConstraint { lowerBound := some 1, upperBound := none } [-1, 1]
      = { lowerBound := none, upperBound := some (-1) } := rfl

end OmegaTidy
