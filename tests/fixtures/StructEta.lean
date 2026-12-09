/-
η for structures in a conversion: a constructor applied to a value's projections is the value (Lean's kernel has
this as a definitional rule; ConvStructEta.cs, tasks2.md item 7). On main both were refused: "can't show … =
…", at ( BitVec.ofFin ( BitVec.toFin x ) ) against x, and at ⟨p.1, p.2⟩ against p.
Export: leanout StructEta -o structeta.ndjson -- StructEta.ofFin_toFin StructEta.pair_eta (Lean 4.36.0).
-/
namespace StructEta

theorem ofFin_toFin (w : Nat) (x : BitVec w) : BitVec.ofFin x.toFin = x := rfl

theorem pair_eta (p : Nat × Nat) : (p.1, p.2) = p := rfl

end StructEta
