-- A match on a pair that isn't a constructor application: Lean's kernel takes p to (p.1, p.2) (structure eta),
-- as Nat.Internal.Linear.ExprCnstr.toNormPoly does with Poly.cancel's result.
namespace PairMatch
open Nat.Internal.Linear

structure C where
  b : Bool
  l : List Nat
  r : List Nat

def mkC (c : C) (p : List Nat × List Nat) : C :=
  let (l, r) := p
  { c with l, r }

def den (c : C) : Prop := bif c.b then c.l = c.r else c.l ≠ c.r

theorem match_fst (p : Nat × Nat) : (match p with | (a, _) => a) = p.1 := rfl

theorem mkC_l (c : C) (p : List Nat × List Nat) : (mkC c p).l = p.1 := rfl

theorem den_mkC (b : Bool) (l r : List Nat) (p : List Nat × List Nat) :
    den (mkC ⟨b, l, r⟩ p) = (bif b then p.1 = p.2 else p.1 ≠ p.2) := rfl

theorem toNormPoly_denote (ctx : Context) (e : Bool) (l r : Expr) :
    (ExprCnstr.toNormPoly ⟨e, l, r⟩).denote ctx =
      (bif e then Poly.denote_eq ctx ((Poly.cancel l.toNormPoly r.toNormPoly).1, (Poly.cancel l.toNormPoly r.toNormPoly).2)
       else Poly.denote_le ctx ((Poly.cancel l.toNormPoly r.toNormPoly).1, (Poly.cancel l.toNormPoly r.toNormPoly).2)) := rfl

end PairMatch
