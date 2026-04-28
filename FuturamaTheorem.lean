/-
  FuturamaTheorem.lean

  Formalisation of the Futurama Theorem (Ken Keeler, 2010)
  in Lean 4, from scratch (no Mathlib).

  Modules:
    · Permutation   — bijections on Fin n, swap transpositions
    · SwapSequence  — swap lists with the no-reuse constraint
    · Algorithm     — Keeler's restoration algorithm
    · Correctness   — proof that the algorithm works
    · Examples      — runnable #eval demonstrations
-/

import FuturamaTheorem.Permutation
import FuturamaTheorem.SwapSequence
import FuturamaTheorem.Algorithm
import FuturamaTheorem.Correctness
import FuturamaTheorem.Examples
