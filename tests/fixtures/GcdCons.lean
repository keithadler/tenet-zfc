/-
The gcd of a list of integers on a cons, as Lean.Omega.IntList.gcd (xs.foldr (fun x g => Nat.gcd x.natAbs g) 0):
gcd (y :: w) is Nat.gcd y.natAbs (gcd w) by unfolding List.foldr once. With w bound as the abbreviation (IL,
Lean.Omega.IntList) these prove on main; bound as List Int, as in the induction of Lean.Omega.IntList.gcd_dvd, the
conversion asks for w as a member of the abbreviation, which its hypothesis states as List Int, and was refused
("not a level of the tower"): the refusal the headline stopped at. Export:
leanout GcdCons -o gcdcons.ndjson -- GcdCons.gcd_cons GcdCons.dvd_cons GcdCons.omega_gcd_cons GcdCons.gcd_cons_list
GcdCons.dvd_cons_list (Lean 4.36.0).
-/
namespace GcdCons

abbrev IL := List Int

def gcd (xs : IL) : Nat := xs.foldr (fun x g => Nat.gcd x.natAbs g) 0

theorem gcd_cons (y : Int) (w : IL) : gcd (y :: w) = Nat.gcd y.natAbs (gcd w) := rfl

theorem dvd_cons (y : Int) (w : IL) : (Nat.gcd y.natAbs (gcd w) ∣ y.natAbs) = (gcd (y :: w) ∣ y.natAbs) := rfl

theorem omega_gcd_cons (y : Int) (w : Lean.Omega.IntList) :
    Lean.Omega.IntList.gcd (y :: w) = Nat.gcd y.natAbs (Lean.Omega.IntList.gcd w) := rfl

theorem gcd_cons_list (y : Int) (w : List Int) :
    Lean.Omega.IntList.gcd (y :: w) = Nat.gcd y.natAbs (Lean.Omega.IntList.gcd w) := rfl

theorem dvd_cons_list (y : Int) (w : List Int) :
    (Nat.gcd y.natAbs (Lean.Omega.IntList.gcd w) ∣ y.natAbs) = (Lean.Omega.IntList.gcd (y :: w) ∣ y.natAbs) := rfl

end GcdCons
