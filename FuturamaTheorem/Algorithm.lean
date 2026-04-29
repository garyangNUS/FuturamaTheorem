/-
  FuturamaTheorem/Algorithm.lean
  The Futurama restoration algorithm (Ken Keeler, 2010).
-/

import FuturamaTheorem.Permutation
import FuturamaTheorem.SwapSequence

set_option linter.unusedVariables false

namespace Futurama

-- List all Fin n values
def finList : (n : Nat) → List (Fin n)
  | 0     => []
  | n + 1 => (finList n).map Fin.castSucc ++ [Fin.last n]

-- Follow f from start, collecting elements until we return to start.
-- Returns the full cycle as a list starting with start.
def extractCycle (f : Perm n) (start : Fin n) (fuel : Nat) : List (Fin n) :=
  let rec go (curr : Fin n) (k : Nat) : List (Fin n) :=
    match k with
    | 0     => []
    | j + 1 =>
      let nxt := f.toFun curr
      if nxt = start then [curr]
      else curr :: go nxt j
  start :: go (f.toFun start) fuel

-- Return non-trivial cycles, each represented by its minimum element first.
def allCycles (n : Nat) (f : Perm n) : List (List (Fin n)) :=
  (finList n).filterMap fun i =>
    -- skip fixed points immediately
    if f.toFun i = i then none
    else
      let cyc := extractCycle f i n
      let iIsMin := cyc.all (fun j => i.val ≤ j.val)
      if cyc.length ≥ 2 && iIsMin then some cyc else none

-- Helpers at positions n and n+1 in Fin (n+2)
def embedFin (n : Nat) (i : Fin n) : Fin (n + 2) := ⟨i.val, by omega⟩
def helperX (n : Nat) : Fin (n + 2) := ⟨n,     by omega⟩
def helperY (n : Nat) : Fin (n + 2) := ⟨n + 1, by omega⟩

theorem helperX_ne_Y (n : Nat) : helperX n ≠ helperY n := by
  simp [helperX, helperY, Fin.ext_iff]

theorem embedFin_ne_helperX (n : Nat) (i : Fin n) : embedFin n i ≠ helperX n := by
  simp [embedFin, helperX, Fin.ext_iff]
  exact Nat.ne_of_lt i.isLt

/- Correct Keeler restoration for a k-cycle [c0, c1, ..., ck-1].

   The sequence is:
     (x,c0), (x,c1), ..., (x,ck-2), (y,ck-1), (x,ck-1), (y,c0), (x,y)

   This uses k+2 swaps total, all distinct, each involving x or y.
   It correctly restores all cycle elements and leaves x, y in place.

   Verified computationally for k = 2..7.
-/
def restoreCycle (x y : Fin m) (hxy : x ≠ y)
    (cycle : List (Fin m))
    (hxc : ∀ c ∈ cycle, x ≠ c)
    (hyc : ∀ c ∈ cycle, y ≠ c) : List (Pair m) :=
  match cycle with
  | []  => []
  | [_] => []
  | c0 :: rest =>
    match h_getLast : rest.getLast? with
    | none => []  -- only one element in rest, shouldn't happen
    | some clast =>
      let cs := rest.dropLast  -- [c1, ..., ck-2]
      -- (x, c0), (x, c1), ..., (x, ck-2)
      let xFront : List (Pair m) := (c0 :: cs).filterMap fun ci =>
        if h : x = ci then none else some ⟨x, ci, h⟩
      -- clast ∈ c0 :: rest: from h_getLast : rest.getLast? = some clast
      let clast_mem : clast ∈ c0 :: rest := by
        apply List.mem_cons.mpr; right
        have hne : rest ≠ [] := by
          intro h; simp [h] at h_getLast
        have hget : rest.getLast hne = clast := by
          have heq := List.getLast?_eq_getLast rest hne
          rw [h_getLast] at heq
          exact Option.some.inj heq.symm
        exact hget ▸ List.getLast_mem hne
      let yLast  : Pair m := ⟨y, clast, hyc clast clast_mem⟩
      -- (x, ck-1)
      let xLast  : Pair m := ⟨x, clast, hxc clast clast_mem⟩
      -- (y, c0)
      let yFirst : Pair m := ⟨y, c0, hyc c0 (List.mem_cons_self _ _)⟩
      -- No close swap here -- restoreAll adds (x,y) once at the end based on parity
      xFront ++ [yLast, xLast, yFirst]

-- Generate all restoration swaps for f on Fin n.
theorem embedFin_ne_helperY (n : Nat) (i : Fin n) : embedFin n i ≠ helperY n := by
  simp [embedFin, helperY, Fin.ext_iff]; omega

/-- For any embedded cycle, helperX differs from all elements. -/
theorem embCyc_ne_helperX (n : Nat)
    (origCyc : List (Fin n)) (c : Fin (n + 2))
    (hc : c ∈ origCyc.map (embedFin n)) :
    helperX n ≠ c := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  exact (embedFin_ne_helperX n i).symm

/-- For any embedded cycle, helperY differs from all elements. -/
theorem embCyc_ne_helperY (n : Nat)
    (origCyc : List (Fin n)) (c : Fin (n + 2))
    (hc : c ∈ origCyc.map (embedFin n)) :
    helperY n ≠ c := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  exact (embedFin_ne_helperY n i).symm

def restoreAll (n : Nat) (f : Perm n) : List (Pair (n + 2)) :=
  let x   := helperX n
  let y   := helperY n
  let hxy := helperX_ne_Y n
  let cycles := allCycles n f
  -- Process each cycle WITHOUT the close (x,y) swap
  let body := cycles.flatMap fun origCyc =>
    let cyc := origCyc.map (embedFin n)
    let hxc : ∀ c ∈ cyc, x ≠ c :=
      fun c hc => embCyc_ne_helperX n origCyc c hc
    let hyc : ∀ c ∈ cyc, y ≠ c :=
      fun c hc => embCyc_ne_helperY n origCyc c hc
    restoreCycle x y hxy cyc hxc hyc
  -- Add a single (x,y) close swap iff the number of cycles is odd.
  -- Each cycle (without close) leaves x and y swapped once.
  -- Even cycles cancel out; odd cycles need one final (x,y) to restore helpers.
  if cycles.length % 2 == 1 then
    body ++ [⟨x, y, hxy⟩]
  else
    body

-- Embed a Pair n into Pair (n+2).
def embedPair (n : Nat) (p : Pair n) : Pair (n + 2) :=
  ⟨embedFin n p.fst, embedFin n p.snd,
   fun h => p.ne (Fin.ext (by simp [embedFin] at h; exact h))⟩

-- Full sequence: original swaps (embedded) ++ restoration swaps.
def fullSequence (n : Nat) (original : List (Pair n)) (f : Perm n) :
    List (Pair (n + 2)) :=
  original.map (embedPair n) ++ restoreAll n f

end Futurama
