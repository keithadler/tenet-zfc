-- Typing Expr.toPoly._sparseCasesOn_1 evaluates Nat.land 1 (15 >>> 4), whose Nat.div runs on the fuel literal 15.
namespace SparseLand

theorem uses : @Lean.Grind.CommRing.Expr.toPoly._sparseCasesOn_1.{1} = @Lean.Grind.CommRing.Expr.toPoly._sparseCasesOn_1.{1} := rfl

theorem land_lit : Nat.beq (Nat.land 1 (Nat.shiftRight 15 4)) 1 = false := rfl

theorem div15 : 15 / 2 = 7 := rfl

theorem mod15 : 15 % 4 = 3 := rfl

theorem shr : Nat.shiftRight 15 4 = 0 := rfl

end SparseLand
