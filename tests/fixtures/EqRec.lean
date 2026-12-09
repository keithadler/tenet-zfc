/-
Eq.rec at a motive into data: a value carried along an equation (cast, ▸). The recursor is its minor premise in the
model, and its typing is a substitution along the major premise's equation (Induction.cs, SubstRecTyping;
tasks2.md item 2). On main both theorems were refused: "Eq.{2}: typing a recursor with indices or several motives
isn't supported yet" (and the same for Eq.{1}).
Export: leanout EqRec -o eqrec.ndjson -- EqRec.cast_self EqRec.subst_self (Lean 4.36.0).
-/
namespace EqRec

theorem cast_self (h : Nat = Nat) (n : Nat) : cast h n = cast h n := rfl

theorem subst_self (a b : Nat) (h : a = b) (v : Fin a) : (h ▸ v : Fin b) = h ▸ v := rfl

end EqRec
