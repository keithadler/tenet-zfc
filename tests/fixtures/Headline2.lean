/-
What the tower and the lowered tower needed next in mathlib's headline cone (docs/mathlib.md), in core Lean.
- `rel_em`: a decidable relation variable, `DecidableRel r` (mathlib's `Nat.instLinearOrder`): `r a b` is a
  proposition because `r` maps into `Prop`, which the typing showed only for constants applied.
- `prop_family`: a function on the proofs of a proposition, `(t : Nat) → t < v → Nat` (`Nat.modCore.go`'s type,
  well-founded recursion): in a weak universe, a product over a family of maps from a proposition.
- `id_lt`: the identity applied, `(fun w : Nat => w) n` (well-founded recursion's `InvImage id`, `Nat.sqrt`).
CI proves prop_family in plain ZFC (refused on main, run 46479186216); rel_em and id_lt proved on main too, in both
modes, so they don't exercise the fixes made for the same shapes in the cone (they stay as checks).
Export: leanout Headline2 -o headline2.ndjson -- Headline2.rel_em Headline2.prop_family Headline2.id_lt (Lean 4.36.0).
-/
namespace Headline2

theorem rel_em (α : Type) (r : α → α → Prop) (h : DecidableRel r) (a b : α) : r a b ∨ ¬ r a b :=
  match h a b with
  | isTrue p => Or.inl p
  | isFalse p => Or.inr p

theorem prop_family (v : Nat) (g : (t : Nat) → t < v → Nat) : g = g := rfl

theorem id_lt (n : Nat) : (fun w : Nat => w) n < n + 1 := Nat.lt_succ_self n

end Headline2
