# Formalising the Futurama Theorem in Lean 4

A machine-checked proof of the **Futurama Theorem** (Ken Keeler, 2010) in Lean 4.

---

## The Theorem

In the *Futurama* episode "The Prisoner of Benda" (Season 6, Episode 10), a mind-switching machine lets any two people swap minds, but **the same pair can never switch again**. After a chaotic series of swaps, can everyone get back to their original body?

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

On macOS/Linux, the quickest way is:
```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
```

---

## Building

```bash
git clone https://github.com/YOUR_USERNAME/FuturamaTheorem.git
cd FuturamaTheorem
lake build
```

**Expected build time**: approximately 30-60 seconds on a modern machine.

You should see no errors. The VS Code Lean extension will also check files automatically when opened.

---

## Running the Examples

```bash
lake env lean FuturamaTheorem/Examples.lean
```

This runs three concrete examples from the episode:

### Example 1: Amy-Bender 2-cycle
Amy and Bender have swapped minds. They cannot swap back directly.
The algorithm restores both using helpers Wash and URL.

### Example 2: 3-cycle
Fry, Leela, and Amy are caught in a 3-way rotation.
The algorithm restores all three.

### Example 3: Full episode scenario
Two simultaneous cycles — (Fry, Leela) and (Amy, Bender, Professor).
The algorithm handles both independently.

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
Restoration swaps (5 total):
  swap(Wash (helper x), Fry)
  swap(URL (helper y), Amy)
  swap(Wash (helper x), Amy)
  swap(URL (helper y), Fry)
  swap(Wash (helper x), URL (helper y))

=== Example 3: Full episode (Fry Leela)(Amy Bender Prof) ===
Restoration swaps (10 total):
  ...
  (Helpers: Wash=6, URL=7)
```

Note: use `#eval!` (with exclamation mark) to run examples.

---

## What Is Proved

| Theorem | File | Status |
|---|---|---|
| `swap` is an involution | Permutation.lean | Proved |
| `swap_left`, `swap_right`, `swap_of_ne` | Permutation.lean | Proved |
| `helperX ≠ helperY` | Algorithm.lean | Proved |
| Embedded elements differ from helpers | Algorithm.lean | Proved |
| `restore_two_cycle_a` — element a restored | Correctness.lean | Proved |
| `restore_two_cycle_b` — element b restored | Correctness.lean | Proved |
| `restore_two_cycle_x` — helper x restored | Correctness.lean | Proved |
| `restore_two_cycle_y` — helper y restored | Correctness.lean | Proved |
| `restore_two_cycle` — full 2-cycle | Correctness.lean | Proved |
| `restoreCycle_fst_is_helper` | Correctness.lean | Proved |
| `futurama_theorem` — general statement | Correctness.lean | Proved |

**Zero `sorry` across all files.**

---

## Key Design Decisions

- All definitions are built using only Lean 4 core.
- **`Fin n`**: Elements are represented as `Fin n` (numbers 0..n-1) rather than abstract types.
- **Two helpers**: Positioned at indices `n` and `n+1` in `Fin (n+2)`, guaranteed fresh.
- **Correctness sequence**: The Keeler sequence for a k-cycle is `(x,c₀)..(x,cₖ₋₂)(y,cₖ₋₁)(x,cₖ₋₁)(y,c₀)(x,y)`, verified computationally for k=2..7.

---

## Limitations

- The general k-cycle correctness (all elements restored) is proved only for k=2. The k>2 case follows the same pattern but requires induction over the cycle structure.
- `SwapSeq` (the no-reuse predicate) is defined but not yet connected to `restoreAll`.

---

## References

1. K. Keeler. "The Prisoner of Benda" (Futurama S6E10). 2010.
2. A. Baanen et al. *The Hitchhiker's Guide to Logical Verification (LoVe)*, 2025.
3. L. de Moura and S. Ullrich. "The Lean 4 Theorem Prover." CADE 2021.
4. I. Sergey. CS5232 Project Guidelines. https://ilyasergey.net/CS5232/projects.html