/-
Recursive types in plain ZFC (theorem --lowered, docs/milestone4.md, "Fields of infinite types") whose stages need a weak
universe around more than one parameter: constructors with fields of infinite types (Int, Nat, a structure over Nat), as
Lean.Grind.CommRing.Poly and Mon have, with no parameter, with one, and with two.
Export: leanout StageFields -o stagefields.ndjson -- StageFields.poly … StageFields.both_size (Lean 4.36.0).
-/
namespace StageFields

structure Power where
  x : Nat
  k : Nat

inductive Mon where
  | unit : Mon
  | mult : Power → Mon → Mon

inductive Poly where
  | num : Int → Poly
  | add : Int → Mon → Poly → Poly

-- One parameter and an infinite field.
inductive Tagged (α : Type) where
  | leaf : Nat → Tagged α
  | node : α → Tagged α → Tagged α

-- Two parameters.
inductive Both (α β : Type) where
  | nil : Both α β
  | cons : α → β → Both α β → Both α β

def Mon.degree : Mon → Nat
  | .unit => 0
  | .mult p m => p.k + m.degree

def Poly.size : Poly → Nat
  | .num _ => 0
  | .add _ _ p => p.size + 1

def Tagged.size {α : Type} : Tagged α → Nat
  | .leaf n => n
  | .node _ t => t.size + 1

def Both.size {α β : Type} : Both α β → Nat
  | .nil => 0
  | .cons _ _ t => t.size + 1

theorem poly (p : Poly) : p = p := rfl
theorem mon (m : Mon) : m = m := rfl
theorem tagged (α : Type) (t : Tagged α) : t = t := rfl
theorem both (α β : Type) (t : Both α β) : t = t := rfl
theorem mon_degree (p : Power) (m : Mon) : (Mon.mult p m).degree = p.k + m.degree := rfl
theorem poly_size (c : Int) (m : Mon) (p : Poly) : (Poly.add c m p).size = p.size + 1 := rfl
theorem tagged_size (α : Type) (a : α) (t : Tagged α) : (Tagged.node a t).size = t.size + 1 := rfl
theorem both_size (α β : Type) (a : α) (b : β) (t : Both α β) : (Both.cons a b t).size = t.size + 1 := rfl

end StageFields
