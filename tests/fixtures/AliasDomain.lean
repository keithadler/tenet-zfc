-- Structural recursion over an abbreviation of List: Nat.Internal.Linear.Poly is List (Nat × Var), and
-- Poly.norm.go's _f binds a Poly where List.rec's motive gives List (Nat × Var).
namespace AliasDomain

abbrev P : Type := List Nat

def sumP (p : P) : Nat :=
  match p with
  | [] => 0
  | x :: p => x + sumP p

theorem sumP_nil : sumP [] = 0 := rfl

theorem norm_nil : Nat.Internal.Linear.Poly.norm [] = [] := rfl

end AliasDomain
