-- Nat.Internal.Linear's normalizer runs on a fuel literal far above 10, as revlexWF._unary._proof_2 checks
-- 0 + 1 ≤ 1 + x by it.
namespace BigFuel
open Nat.Internal.Linear

theorem valid :
    PolyCnstr.isValid (ExprCnstr.toNormPoly ⟨false, .add (.num 0) (.num 1), .add (.num 1) (.var 0)⟩) = true := rfl

end BigFuel
