/-
A motive over an abbreviation of its recursor's type, as Lean.Omega.IntList.set's (IntList := List Int): the match
on `xs : IL` is List.casesOn with a motive whose domain is IL, where the recursor's is List Nat. Its type check needs
IL unfolded. Export: leanout MotiveDom -o motivedom.ndjson -- MotiveDom.set_nil_zero MotiveDom.set_cons_succ (Lean 4.36.0).
-/
namespace MotiveDom

abbrev IL := List Nat

def set (xs : IL) (i : Nat) (y : Nat) : IL :=
  match xs, i with
  | [], 0 => [y]
  | [], (i+1) => 0 :: set [] i y
  | _ :: xs, 0 => y :: xs
  | x :: xs, (i+1) => x :: set xs i y

theorem set_nil_zero (y : Nat) : set [] 0 y = [y] := rfl

theorem set_cons_succ (x y : Nat) (xs : IL) : set (x :: xs) 1 y = x :: set xs 0 y := rfl

end MotiveDom
