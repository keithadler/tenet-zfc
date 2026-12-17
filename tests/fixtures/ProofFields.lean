-- A structure with two proof fields, as Units has (val_inv and inv_val): the constructor's value has (/) in
-- both places, and the recursor's stage has both fields' variables, so the two are matched together.
namespace ProofFields

structure U where
  val : Nat
  inv : Nat
  val_inv : val * inv = 1
  inv_val : inv * val = 1

def one : U := ⟨1, 1, rfl, rfl⟩

theorem one_cases : (U.casesOn (motive := fun _ => Nat) one fun v _ _ _ => v) = 1 := rfl

theorem one_inv : one.inv = 1 := rfl

end ProofFields
