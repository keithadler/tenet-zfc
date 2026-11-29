/-
Theorems whose proofs go through Classical.choice (tasks2.md, Task A step 4). In the model choice is the least element
in a well-ordering W of the tower's union, a parameter (docs/milestone3.md), so each of these is proved with
W e. ~P ( U. ran U X. U. ran U ) and W We U. ran U among its hypotheses.
Export: leanout Choice -o choice.ndjson -- choice_pick nonempty_decidable Classical.byContradiction Classical.not_not
(Lean 4.36.0).
-/
theorem choice_pick (α : Type) (h : Nonempty α) : ∃ _ : α, True :=
  ⟨Classical.choice h, trivial⟩

theorem nonempty_decidable (p : Prop) : Nonempty (Decidable p) :=
  ⟨Classical.propDecidable p⟩
