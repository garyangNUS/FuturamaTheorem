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

-- -------------------------------------------------------
-- Example 4: The ACTUAL episode permutation
-- Characters:
--   0=Amy, 1=Hermes, 2=Leela, 3=Professor, 4=Bender
--   5=Nikolai, 6=Washbucket, 7=Fry, 8=Zoidberg
-- Helpers (n=9, n+1=10): 9=Bubblegum, 10=Clyde
--
-- 7-cycle: Amy→Hermes→Leela→Professor→Bender→Nikolai→Washbucket→Amy
-- 2-cycle: Fry↔Zoidberg
-- -------------------------------------------------------

def characterNameFull (i : Nat) : String :=
  match i with
  | 0 => "Amy"
  | 1 => "Hermes"
  | 2 => "Leela"
  | 3 => "Professor"
  | 4 => "Bender"
  | 5 => "Nikolai"
  | 6 => "Washbucket"
  | 7 => "Fry"
  | 8 => "Zoidberg"
  | 9 => "Bubblegum (helper x)"
  | 10 => "Clyde (helper y)"
  | k => s!"Person {k}"

def showSwapFull (p : Pair (9 + 2)) : String :=
  s!"  swap({characterNameFull p.fst.val}, {characterNameFull p.snd.val})"

-- 7-cycle: Amy(0)→Hermes(1)→Leela(2)→Prof(3)→Bender(4)→Nikolai(5)→Washbucket(6)→Amy(0)
-- 2-cycle: Fry(7)↔Zoidberg(8)
def ex4_perm : Perm 9 where
  toFun  | ⟨0,_⟩ => ⟨1,by omega⟩ | ⟨1,_⟩ => ⟨2,by omega⟩
         | ⟨2,_⟩ => ⟨3,by omega⟩ | ⟨3,_⟩ => ⟨4,by omega⟩
         | ⟨4,_⟩ => ⟨5,by omega⟩ | ⟨5,_⟩ => ⟨6,by omega⟩
         | ⟨6,_⟩ => ⟨0,by omega⟩
         | ⟨7,_⟩ => ⟨8,by omega⟩ | ⟨8,_⟩ => ⟨7,by omega⟩
         | ⟨n+9,h⟩ => absurd h (by omega)
  invFun | ⟨0,_⟩ => ⟨6,by omega⟩ | ⟨1,_⟩ => ⟨0,by omega⟩
         | ⟨2,_⟩ => ⟨1,by omega⟩ | ⟨3,_⟩ => ⟨2,by omega⟩
         | ⟨4,_⟩ => ⟨3,by omega⟩ | ⟨5,_⟩ => ⟨4,by omega⟩
         | ⟨6,_⟩ => ⟨5,by omega⟩
         | ⟨7,_⟩ => ⟨8,by omega⟩ | ⟨8,_⟩ => ⟨7,by omega⟩
         | ⟨n+9,h⟩ => absurd h (by omega)
  left_inv  := by native_decide
  right_inv := by native_decide

#eval! do
  IO.println "=== Example 4: The ACTUAL Episode Permutation ==="
  IO.println "7-cycle: Amy→Hermes→Leela→Professor→Bender→Nikolai→Washbucket→Amy"
  IO.println "2-cycle: Fry↔Zoidberg"
  IO.println "Helpers: Bubblegum Tate (x=9), Sweet Clyde (y=10)"
  let swaps := restoreAll 9 ex4_perm
  IO.println s!"Restoration swaps ({swaps.length} total):"
  for s in swaps do
    IO.println (showSwapFull s)
  IO.println "(Two cycles = even parity, no final swap(Bubblegum,Clyde) needed)"

end Futurama
