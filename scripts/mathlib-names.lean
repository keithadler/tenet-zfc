-- The constants declared in the given modules, one per line, as tenet-zfc prints names (unescaped), sorted.
-- These are the roots `leanout … --module M` exports, so `tenet-zfc model-survey --names` and `theorem-all --names`
-- count a slice's own declarations and not what it imports (docs/mathlib.md).
--
-- usage, inside a Lake project whose .olean files are built:  lake env lean --run scripts/mathlib-names.lean M1 M2 …
import Lean
open Lean

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  let env ← importModules (mods.map fun m => { module := m : Import }).toArray {}
  let idxs := mods.filterMap fun m => env.header.moduleNames.findIdx? (· == m)
  if idxs.length != mods.length then
    IO.eprintln "mathlib-names: a module is not among the imports"
    return 2
  let names := (env.constants.toList.map (·.1)).filter fun n =>
    (env.getModuleIdxFor? n).any fun i => idxs.contains i.toNat
  for n in names.toArray.qsort Name.lt do
    IO.println (n.toString (escape := false))
  return 0
