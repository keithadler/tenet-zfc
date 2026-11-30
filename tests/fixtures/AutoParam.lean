/-
What mathlib's infinitude-of-primes cone needed first (docs/mathlib.md), in core Lean.
- A structure field with a default proof is an `autoParam`, whose second argument is the tactic script as a
  `Lean.Syntax` value. Building the structure converts the proof's type against the field's `autoParam` type
  (`mk_one`), and typing the constructor types the field's `autoParam` type (`Pos.mk`). Before the fix the translator
  unfolded the wrapper and typed the script: "no typing rule yet for StrLit" (mathlib's `Monoid.npow_zero`).
- A constructor of a nested type, typed in a theorem (`rose_leaf`): on main it crashed in `MemberUnion` on the block's
  fixed-point slice (mathlib's cone reached `Lean.Syntax.node` the same way). Now its constructor is typed through the
  block's computation rule, and the theorem is refused one step later: the nested type isn't yet shown to be in the
  universe. CI proves the other two.
Export: leanout AutoParam -o autoparam.ndjson -- AutoParam.mk_one AutoParam.val_pos AutoParam.rose_leaf (Lean 4.36.0).
-/
namespace AutoParam

structure Pos where
  val : Nat
  val_pos : 0 < val := by decide

theorem mk_one : (Pos.mk 1 (Nat.zero_lt_one)).val = 1 := rfl

theorem val_pos (p : Pos) : 0 < p.val := p.val_pos

inductive Rose where
  | node : List Rose → Rose

theorem rose_leaf : Rose.node [] = Rose.node [] := rfl

end AutoParam
