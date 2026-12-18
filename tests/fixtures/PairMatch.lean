-- A match on a pair that doesn't reduce to a constructor here: Nat.Internal.Linear.ExprCnstr.toNormPoly matches on
-- Poly.cancel's result, whose fuel is a large literal. Lean's kernel takes such a pair p to (p.1, p.2) (structure eta).
namespace PairMatch
open Nat.Internal.Linear

structure C where
  b : Bool
  l : List Nat
  r : List Nat

def den (c : C) : Prop := bif c.b then c.l = c.r else c.l ≠ c.r

def go : Nat → List Nat → List Nat × List Nat
  | 0, l => (l, [])
  | _ + 1, [] => ([], [])
  | n + 1, _ :: l => go n l

def split (l : List Nat) : List Nat × List Nat := go 1000 l

def mk2 (c : C) (m : List Nat) : C :=
  let (l, r) := split m
  { c with l, r }

theorem mk2_den (b : Bool) (l r m : List Nat) :
    den (mk2 ⟨b, l, r⟩ m) = (bif b then (split m).1 = (split m).2 else (split m).1 ≠ (split m).2) := rfl

theorem toNormPoly_denote (ctx : Context) (e : Bool) (l r : Expr) :
    (ExprCnstr.toNormPoly ⟨e, l, r⟩).denote ctx =
      (bif e then Poly.denote_eq ctx ((Poly.cancel l.toNormPoly r.toNormPoly).1, (Poly.cancel l.toNormPoly r.toNormPoly).2)
       else Poly.denote_le ctx ((Poly.cancel l.toNormPoly r.toNormPoly).1, (Poly.cancel l.toNormPoly r.toNormPoly).2)) := rfl

end PairMatch
