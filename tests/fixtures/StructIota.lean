/-
Two of Lean's kernel rules the translator lacked (found behind tasks2.md item 7, through BitVec.noConfusion and
eq_of_heq):
- η for structures in iota: a structure's recursor on a member that isn't a constructor (a variable) is its rule at
  the member's projections. rec_var needs it in a conversion (ConvSteps.cs, StructExpand); app_var needs it to see
  that f's type is a function type at all (Typing.cs, Whnf) and then to reduce that type.
- K: Eq.rec at a motive into data, on a proof of a = a that isn't Eq.refl, is its minor premise (ConvSteps.cs,
  KStep). k_var needs it.
On main all three were refused.
Export: leanout StructIota -o structiota.ndjson -- StructIota.rec_var StructIota.app_var StructIota.k_var (Lean 4.36.0).
-/
namespace StructIota

theorem rec_var (w : Nat) (x : BitVec w) :
    BitVec.rec (motive := fun _ => Nat) (fun n => n.val) x = x.toFin.val := rfl

theorem app_var (w : Nat) (x : BitVec w)
    (f : BitVec.rec (motive := fun _ => Type) (fun _ => Nat → Nat) x) : f 0 = f 0 := rfl

theorem k_var (α : Type) (h : α = α) (a : α) : cast h a = a := rfl

end StructIota
