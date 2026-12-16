namespace ListEqns
open Lean.Omega

/-! omega's coefficient arithmetic on literal lists, by `rfl`: `IntList.dot` is a `List.foldr` of a `List.zipWith`,
`IntList.add` a `List.zipWithAll` and `IntList.smul` a `List.map`, each compiled through `List.brecOn`
(`Nat.sqrt.iter_sq_le`'s `omega` steps evaluate these). -/

theorem dot_eval : IntList.dot [1, -2, 3] [2, 1, 1] = 3 := rfl

theorem add_eval : IntList.add [1, 2, 3] [4, 5, 6] = [5, 7, 9] := rfl

theorem smul_eval : IntList.smul [1, -2, 3] 2 = [2, -4, 6] := rfl

end ListEqns
