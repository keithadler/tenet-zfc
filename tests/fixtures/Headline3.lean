/-
What mathlib's headline cone needed after the speed work (docs/mathlib.md), in core Lean.
- `funext_prop`: function extensionality over a proposition's proofs (funext.{0,1}, used by
  WellFounded.Nat.fix_eq). A variable of the domain is translated as the proof (/), so the hypothesis
  compares the values at (/), and every point of the domain is (/).
- `countUp_eq`: a definition by well-founded recursion and its unfolding equation, whose sides differ by
  wfParam (Nat.sqrt.iter.eq_def), an identity marker like optParam.
CI proves funext_prop (refused on main, run 46795755595). countUp_eq stops at Acc.rec's typing on main and here (#48).
Export: leanout Headline3 -o headline3.ndjson -- Headline3.funext_prop Headline3.countUp_eq (Lean 4.36.0).
-/
namespace Headline3

theorem funext_prop (p : Prop) (f g : p → Nat) (h : ∀ x, f x = g x) : f = g := funext h

def countUp (n : Nat) : Nat := if h : n < 5 then countUp (n + 1) else n
termination_by 5 - n

theorem countUp_eq (n : Nat) : countUp n = if h : n < 5 then countUp (n + 1) else n := countUp.eq_def n

end Headline3
