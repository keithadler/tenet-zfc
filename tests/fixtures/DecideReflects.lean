-- decide on Int and Nat literals, as omega's proof terms run it: Coeffs.isZero's instance is
-- List.decidableBAll, whose steps go through Bool.Reflects (decide (1 = 0)) (1 = 0), a function type
-- only once decide (1 = 0) is false (Int.decEq, then Nat.decEq, then Nat.beq on literals).
namespace DecideReflects
open Lean.Omega

theorem int_one_ne : decide ((1 : Int) = 0) = false := rfl

theorem bball_or : decide (Coeffs.isZero [0, 1] ∨ Coeffs.isZero []) = true := rfl

end DecideReflects
