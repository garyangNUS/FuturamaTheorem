/-
  FuturamaTheorem/Examples.lean
  Concrete runnable examples using #eval!
  Characters from The Prisoner of Benda:
    0=Fry, 1=Leela, 2=Amy, 3=Bender, 4=Professor, 5=Zoidberg
  Helpers: 6=Wash (x), 7=URL (y)
-/

import FuturamaTheorem.Algorithm

namespace Futurama

def characterName (n : Nat) (i : Nat) : String :=
  if i == n then "Wash (helper x)"
  else if i == n + 1 then "URL (helper y)"
  else match i with
  | 0 => "Fry"
  | 1 => "Leela"
  | 2 => "Amy"
  | 3 => "Bender"
  | 4 => "Professor"
  | 5 => "Zoidberg"
  | k => s!"Person {k}"

def showSwap (n : Nat) (p : Pair (n+2)) : String :=
  s!"  swap({characterName n p.fst.val}, {characterName n p.snd.val})"

-- Helper to build a Perm from a function on small Fin n,
-- using decide for the inv proofs.
def mkPermFin4 (f g : Fin 4 → Fin 4)
    (hleft  : ∀ x : Fin 4, g (f x) = x)
    (hright : ∀ x : Fin 4, f (g x) = x) : Perm 4 :=
  { toFun := f, invFun := g, left_inv := hleft, right_inv := hright }

def mkPermFin3 (f g : Fin 3 → Fin 3)
    (hleft  : ∀ x : Fin 3, g (f x) = x)
    (hright : ∀ x : Fin 3, f (g x) = x) : Perm 3 :=
  { toFun := f, invFun := g, left_inv := hleft, right_inv := hright }

def mkPermFin6 (f g : Fin 6 → Fin 6)
    (hleft  : ∀ x : Fin 6, g (f x) = x)
    (hright : ∀ x : Fin 6, f (g x) = x) : Perm 6 :=
  { toFun := f, invFun := g, left_inv := hleft, right_inv := hright }

-- Example 1: Amy-Bender 2-cycle on Fin 4
def ex1_perm : Perm 4 where
  toFun  | ⟨0,_⟩ => ⟨0,by omega⟩ | ⟨1,_⟩ => ⟨1,by omega⟩
         | ⟨2,_⟩ => ⟨3,by omega⟩ | ⟨3,_⟩ => ⟨2,by omega⟩
         | ⟨n+4,h⟩ => absurd h (by omega)
  invFun | ⟨0,_⟩ => ⟨0,by omega⟩ | ⟨1,_⟩ => ⟨1,by omega⟩
         | ⟨2,_⟩ => ⟨3,by omega⟩ | ⟨3,_⟩ => ⟨2,by omega⟩
         | ⟨n+4,h⟩ => absurd h (by omega)
  left_inv  := by decide
  right_inv := by decide

-- Example 2: 3-cycle Fry->Leela->Amy->Fry on Fin 3
def ex2_perm : Perm 3 where
  toFun  | ⟨0,_⟩ => ⟨1,by omega⟩ | ⟨1,_⟩ => ⟨2,by omega⟩
         | ⟨2,_⟩ => ⟨0,by omega⟩ | ⟨n+3,h⟩ => absurd h (by omega)
  invFun | ⟨0,_⟩ => ⟨2,by omega⟩ | ⟨1,_⟩ => ⟨0,by omega⟩
         | ⟨2,_⟩ => ⟨1,by omega⟩ | ⟨n+3,h⟩ => absurd h (by omega)
  left_inv  := by decide
  right_inv := by decide

-- Example 3: (Fry Leela)(Amy Bender Professor) on Fin 6
def ex3_perm : Perm 6 where
  toFun  | ⟨0,_⟩ => ⟨1,by omega⟩ | ⟨1,_⟩ => ⟨0,by omega⟩
         | ⟨2,_⟩ => ⟨3,by omega⟩ | ⟨3,_⟩ => ⟨4,by omega⟩
         | ⟨4,_⟩ => ⟨2,by omega⟩ | ⟨5,_⟩ => ⟨5,by omega⟩
         | ⟨n+6,h⟩ => absurd h (by omega)
  invFun | ⟨0,_⟩ => ⟨1,by omega⟩ | ⟨1,_⟩ => ⟨0,by omega⟩
         | ⟨2,_⟩ => ⟨4,by omega⟩ | ⟨3,_⟩ => ⟨2,by omega⟩
         | ⟨4,_⟩ => ⟨3,by omega⟩ | ⟨5,_⟩ => ⟨5,by omega⟩
         | ⟨n+6,h⟩ => absurd h (by omega)
  left_inv  := by decide
  right_inv := by decide

#eval! do
  IO.println "=== Example 1: Amy-Bender 2-cycle ==="
  let swaps := restoreAll 4 ex1_perm
  IO.println s!"Restoration swaps ({swaps.length} total):"
  for s in swaps do
    IO.println (showSwap _ s)

#eval! do
  IO.println "=== Example 2: Fry->Leela->Amy->Fry 3-cycle ==="
  let swaps := restoreAll 3 ex2_perm
  IO.println s!"Restoration swaps ({swaps.length} total):"
  for s in swaps do
    IO.println (showSwap _ s)

#eval! do
  IO.println "=== Example 3: Full episode (Fry Leela)(Amy Bender Prof) ==="
  let swaps := restoreAll 6 ex3_perm
  IO.println s!"Restoration swaps ({swaps.length} total):"
  for s in swaps do
    IO.println (showSwap _ s)
  IO.println "(Helpers: Wash=6, URL=7)"

end Futurama
