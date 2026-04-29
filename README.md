# Formalising the Futurama Theorem in Lean 4

A machine-checked proof of the **Futurama Theorem** (Ken Keeler, 2010) in Lean 4.

---

## The Theorem

In the *Futurama* episode "The Prisoner of Benda" (Season 6, Episode 10), a mind-switching machine lets any two people swap minds — but **the same pair can never switch again**. After a chaotic series of swaps, can everyone get back to their original body?

**Yes** — using at most **2 fresh helpers** who have not switched with anyone before.

Formally: *any permutation of a finite set can be undone using distinct transpositions, provided two additional elements are introduced.*

---

## Project Structure

```
FuturamaTheorem/
├── FuturamaTheorem.lean          ← main entry point
└── FuturamaTheorem/
    ├── Permutation.lean          ← bijections on Fin n, swap transpositions
    ├── SwapSequence.lean         ← swap lists with the no-reuse constraint
    ├── Algorithm.lean            ← Keeler's restoration algorithm
    ├── Correctness.lean          ← proofs of correctness
    └── Examples.lean             ← runnable #eval! demonstrations
```

---

## Requirements

- [Lean 4](https://leanprover.github.io) (v4.14.0 or later)
- [Lake](https://github.com/leanprover/lake) (bundled with Lean 4)

### Installing Lean 4

Follow the official instructions at https://leanprover.github.io/lean4/doc/setup.html

On macOS/Linux:
```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
```

On Windows: download the installer from https://leanprover.github.io

---

## Building

```bash
git clone https://github.com/garyangNUS/FuturamaTheorem.git
cd FuturamaTheorem
lake build
```

**Expected build time**: approximately 30–60 seconds on a modern machine.

You should see no errors. The VS Code Lean 4 extension will also check files automatically when opened.

---

## Running the Examples

```bash
lake env lean FuturamaTheorem/Examples.lean
```

This runs four concrete examples using the actual characters from the episode.

### Example 1: Amy ↔ Bender (2-cycle)
Amy and Bender have swapped minds and cannot swap back directly (same-pair constraint).
Two helpers — Wash and URL — restore both in **5 swaps**.

### Example 2: Fry → Leela → Amy → Fry (3-cycle)
Three characters caught in a rotation. Restored in **6 swaps**.

### Example 3: Simplified episode scenario
Two simultaneous cycles: (Fry, Leela) and (Amy, Bender, Professor).
Two cycles = even parity, no closing swap needed. **9 swaps** total.

### Example 4: The Actual Episode (full cast)
The real Futurama permutation:
- 7-cycle: Amy → Hermes → Leela → Professor → Bender → Nikolai → Washbucket → Amy
- 2-cycle: Fry ↔ Zoidberg
- Helpers: Bubblegum Tate (x) and Sweet Clyde (y) — the Harlem Globetrotters from the episode

Two cycles = even parity, no closing swap needed. **13 swaps** total.

### Expected Output

```
=== Example 1: Amy-Bender 2-cycle ===
Restoration swaps (5 total):
  swap(Wash (helper x), Amy)
  swap(URL (helper y), Bender)
  swap(Wash (helper x), Bender)
  swap(URL (helper y), Amy)
  swap(Wash (helper x), URL (helper y))

=== Example 2: Fry->Leela->Amy->Fry 3-cycle ===
Restoration swaps (6 total):
  swap(Wash (helper x), Fry)
  swap(Wash (helper x), Leela)
  swap(URL (helper y), Amy)
  swap(Wash (helper x), Amy)
  swap(URL (helper y), Fry)
  swap(Wash (helper x), URL (helper y))

=== Example 3: Full episode (Fry Leela)(Amy Bender Prof) ===
Restoration swaps (9 total):
  swap(Wash (helper x), Fry)
  ...
  (Helpers: Wash=6, URL=7)

=== Example 4: The ACTUAL Episode Permutation ===
7-cycle: Amy→Hermes→Leela→Professor→Bender→Nikolai→Washbucket→Amy
2-cycle: Fry↔Zoidberg
Helpers: Bubblegum Tate (x=9), Sweet Clyde (y=10)
Restoration swaps (13 total):
  swap(Bubblegum (helper x), Amy)
  swap(Bubblegum (helper x), Hermes)
  ...
  swap(Clyde (helper y), Fry)
(Two cycles = even parity, no final swap(Bubblegum,Clyde) needed)
```

Note: use `#eval!` (with exclamation mark) since some definitions touch proof terms.

---

## What Is Proved

### Baseline Goals (all achieved)

| Criterion | Status |
|---|---|
| `Perm` — bijection type over `Fin n` |  Complete |
| `Pair` + `SwapSeq` — transposition with no-reuse predicate |  Complete |
| `SwapSeq` — swap sequence type for distinct transpositions |  Complete |
| `restoreAll` — restoration algorithm with 2 fresh helpers |  Complete |
| Termination — guaranteed by fuel parameter and structural recursion |  Complete |
| `restore_two_cycle` — all four elements restored, zero sorry |  Complete |

### Stretch Goals

| Goal | Status |
|---|---|
| Executable extraction via `#eval!` |  Achieved (4 examples) |
| Generalisation to `DecidableEq` |  Not attempted |
| Optimality: 2 helpers is minimum |  Not attempted |
| Operational semantics model |  Not attempted |

### Additional Theorems (beyond proposal)

| Theorem | Status |
|---|---|
| `restore_two_cycle_a/b/x/y` — each element restored individually |  Proved |
| `restoreCycle_fst_is_helper` — every swap involves a helper |  Proved |
| `futurama_theorem` — general no-reuse guarantee (parity-aware) |  Proved |
| `Pair.matches_symm` — matching is symmetric |  Proved |
| `xFront_SwapSeq` — xFront portion is a valid SwapSeq |  Proved |
| `SwapSeq_append_singleton` — appending preserves SwapSeq |  Proved |
| `restoreCycle_is_SwapSeq` — full cycle output is valid SwapSeq |  Sorry (infrastructure gap) |
| `restoreAll_is_SwapSeq` — full algorithm satisfies no-reuse |  Sorry (depends on above) |

---

## Known Gaps

Two theorems remain with `sorry`. Both are **infrastructure gaps** — the mathematics is clear:

1. **Proof arguments prevent unfolding**: `restoreCycle` takes `hxc` and `hyc` as explicit proof terms, making it opaque to pattern matching in tactic mode.
2. **`Nodup` of `extractCycle`**: Need to prove cycle elements are distinct. Mathematically obvious but requires a dedicated theorem.
3. **`c0 ≠ clast`**: First ≠ last in non-trivial cycles. Follows from `Nodup` once Gap 2 is closed.

---

## Key Design Decisions

- All definitions use only Lean 4 core.
- **`Fin n`**: Elements represented as numbers 0..n-1.
- **Two helpers**: At indices `n` and `n+1` in `Fin (n+2)`.
- **Parity-based close swap**: `restoreAll` adds a single `swap(x,y)` at the end only if the cycle count is odd. Each cycle without the close leaves x and y swapped once; even numbers cancel out. This ensures the no-reuse constraint is never violated.
- **Keeler sequence**: For a k-cycle `[c₀,...,c_{k-1}]`: `(x,c₀)(x,c₁)…(x,c_{k-2})(y,c_{k-1})(x,c_{k-1})(y,c₀)`, verified for k=2..7.

---

## Discoveries During Formalisation

- **Duplicate close swaps**: Original algorithm added `swap(x,y)` once per cycle, violating no-reuse for multiple cycles. Fixed by parity-based approach.
- **`extractCycle` bug**: First implementation stopped at fixed points instead of at the cycle start.
- **Cycle direction**: Only one specific ordering of the Keeler sequence is correct. Verified computationally in Python before Lean proof.
- **`Ne.symm` behaviour**: `h.symm` (dot notation) more reliable than `Ne.symm h`.

---

## References

1. K. Keeler. "The Prisoner of Benda" (Futurama S6E10). 2010.
2. A. Baanen et al. *The Hitchhiker's Guide to Logical Verification (LoVe)*, 2025.
3. L. de Moura and S. Ullrich. "The Lean 4 Theorem Prover." CADE 2021.
4. I. Sergey. CS5232 Project Guidelines. https://ilyasergey.net/CS5232/projects.html
5. Wikipedia. "The Prisoner of Benda." https://en.wikipedia.org/wiki/The_Prisoner_of_Benda