/-
  FuturamaTheorem/SwapSequence.lean

  A swap sequence is a list of transpositions (i, j) such that no pair
  appears more than once. This encodes the machine's constraint:
  "the same pair of people cannot switch more than once."
-/

import FuturamaTheorem.Permutation

namespace Futurama

-- -------------------------------------------------------
-- Unordered pair (for the no-reuse constraint)
-- -------------------------------------------------------

/-- An unordered pair of distinct indices. -/
structure Pair (n : Nat) where
  fst : Fin n
  snd : Fin n
  ne  : fst ≠ snd

/-- Two pairs are equal as unordered pairs if they have the same elements
    in either order. -/
def Pair.matches (p q : Pair n) : Bool :=
  (p.fst == q.fst && p.snd == q.snd) ||
  (p.fst == q.snd && p.snd == q.fst)

-- -------------------------------------------------------
-- Swap sequence with no-reuse constraint
-- -------------------------------------------------------

/-- A swap sequence is a list of pairs together with a proof that
    no pair appears twice (the no-reuse constraint). -/
inductive SwapSeq (n : Nat) : List (Pair n) → Prop where
  /-- The empty sequence is always valid. -/
  | nil  : SwapSeq n []
  /-- We can prepend a pair p to a valid sequence ps, provided p does
      not (as an unordered pair) appear anywhere in ps. -/
  | cons : ∀ (p : Pair n) (ps : List (Pair n)),
      SwapSeq n ps →
      (∀ q ∈ ps, ¬ Pair.matches p q) →
      SwapSeq n (p :: ps)

/-- Apply a list of swaps (left to right) to a permutation. -/
def applySwaps (n : Nat) (ps : List (Pair n)) (f : Perm n) : Perm n :=
  ps.foldl (fun acc p => Perm.comp (swap n p.fst p.snd) acc) f

/-- The permutation induced by a swap sequence (starting from identity). -/
def seqToPerm (n : Nat) (ps : List (Pair n)) : Perm n :=
  applySwaps n ps (Perm.id n)

end Futurama
