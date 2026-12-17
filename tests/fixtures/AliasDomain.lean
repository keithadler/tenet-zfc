-- A map whose binder's type is an abbreviation of the domain its type gives: Nat.Internal.Linear.Poly is
-- List (Nat × Var), and Poly.cancel's value binds a Poly where its type says List (Nat × Var).
namespace AliasDomain

abbrev P : Type := List Nat

def len : List Nat → Nat := fun (p : P) => p.length

theorem len_eval : len [1, 2] = 2 := rfl

theorem cancel_nil : Nat.Internal.Linear.Poly.cancel [] [] = ([], []) := rfl

end AliasDomain
