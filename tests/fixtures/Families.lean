/-
Type families in plain ZFC (theorem --lowered, docs/milestone4.md, "Where reflection is needed", case 2): constants that
take a family of types (funext, congrFun, PSigma, WellFounded.Nat.fix under Nat.gcd, DecidableEq) used at particular
families, whose products a weak universe has. all_families is for every family: a weak universe isn't closed under its
products, so it has to stay refused.
Export: leanout Families -o families.ndjson -- Families.ext … Families.all_families (Lean 4.36.0).
-/
namespace Families

theorem ext (f g : Nat → Nat) (h : ∀ n, f n = g n) : f = g := funext h

theorem ext_fin (f g : (n : Nat) → Fin (n + 1)) (h : ∀ n, f n = g n) : f = g := funext h

-- The values compared are functions, with bound variables of their own.
theorem ext_lam : (fun n m : Nat => n + m) = (fun n m : Nat => n + m + 0) := funext fun _ => funext fun _ => rfl

-- The functions' own type isn't β-reduced; the equation's is.
theorem ext_redex (f g : (n : Nat) → (fun _ : Nat => Nat) n) (h : ∀ n, f n = g n) : f = g := funext h

theorem at_three (f g : Nat → Nat) (h : f = g) : f 3 = g 3 := congrFun h 3

theorem psigma (p : (_ : Nat) ×' Nat) : p = p := rfl

theorem decidable (d : DecidableEq Nat) : d = d := rfl

theorem gcd (m n : Nat) : Nat.gcd m n = Nat.gcd m n := rfl

class Order (α : Type) extends LE α, LT α where
  le_refl : ∀ a : α, a ≤ a
  le_trans : ∀ a b c : α, a ≤ b → b ≤ c → a ≤ c
  lt_iff : ∀ a b : α, a < b ↔ a ≤ b ∧ ¬ b ≤ a

theorem order (o : Order Nat) : o = o := rfl

-- A recursion by a termination proof, and the equation it satisfies: the value at a smaller argument is in the type only
-- because of the proof that it is smaller. One argument, then two (packed into a PSigma).
def down (n : Nat) : Nat := if h : n = 0 then 0 else down (n - 1)
termination_by n
decreasing_by exact Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos

theorem down_eq (n : Nat) : down n = if _h : n = 0 then 0 else down (n - 1) := by rw [down]

def move (m n : Nat) : Nat := if h : m = 0 then n else move (m - 1) (n + 1)
termination_by m
decreasing_by exact Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos

theorem move_eq (m n : Nat) : move m n = if _h : m = 0 then n else move (m - 1) (n + 1) := by rw [move]

theorem all_families (α : Type) (β : α → Type) (f g : (a : α) → β a) (h : ∀ a, f a = g a) : f = g := funext h

end Families
