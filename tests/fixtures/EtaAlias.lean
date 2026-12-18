-- η where the λ binds an abbreviation of List and the function is typed on List: Expr.denote_toPoly_go has
-- fun p : Poly => List.cons (k * v, fixedVar) p against List.cons (k * v, fixedVar).
namespace EtaAlias

abbrev P : Type := List Nat

theorem eta_cons (a : Nat) : (fun x : P => List.cons a x) = List.cons a := rfl

theorem eta_poly (k v : Nat) :
    (fun p : Nat.Internal.Linear.Poly =>
        List.cons (α := Nat × Nat.Internal.Linear.Var) (k * v, Nat.Internal.Linear.fixedVar) p) =
      List.cons (α := Nat × Nat.Internal.Linear.Var) (k * v, Nat.Internal.Linear.fixedVar) := rfl

end EtaAlias
