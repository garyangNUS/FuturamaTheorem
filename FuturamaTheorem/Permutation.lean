/-
  FuturamaTheorem/Permutation.lean

  We define permutations on Fin n
  A permutation is a bijective function on {0, 1, ..., n-1}.
  We represent it as a function together with a proof of bijectivity.
-/

namespace Futurama

-- -------------------------------------------------------
-- Permutation
-- -------------------------------------------------------

/-- A permutation on Fin n is a bijective function. -/
structure Perm (n : Nat) where
  toFun     : Fin n → Fin n
  invFun    : Fin n → Fin n
  left_inv  : ∀ x, invFun (toFun x) = x
  /- Proof: for every person, undoing the forward function gives you back the same person -/
  right_inv : ∀ x, toFun (invFun x) = x
  /- Proof: for every body, undoing the inverse function gives you back the same body -/
namespace Perm

/-- The identity permutation. -/
def id (n : Nat) : Perm n where
  toFun     := fun x => x
  invFun    := fun x => x
  left_inv  := fun _ => rfl
  right_inv := fun _ => rfl

/-- Compose two permutations: apply f first, then g. -/
def comp (g f : Perm n) : Perm n where
  toFun     := fun x => g.toFun (f.toFun x)
  invFun    := fun x => f.invFun (g.invFun x)
  left_inv  := fun x => by
    have h1 := g.left_inv (f.toFun x)
    have h2 := f.left_inv x
    simp [h1, h2]
  right_inv := fun x => by
    have h1 := f.right_inv (g.invFun x)
    have h2 := g.right_inv x
    simp [h1, h2]

/-- The inverse of a permutation. -/
def inv (f : Perm n) : Perm n where
  toFun     := f.invFun
  invFun    := f.toFun
  left_inv  := f.right_inv
  right_inv := f.left_inv

/-- A permutation is the identity if it fixes every element. -/
def isId (f : Perm n) : Prop :=
  ∀ x, f.toFun x = x

/-- Every permutation is injective. -/
theorem injective (f : Perm n) : ∀ a b, f.toFun a = f.toFun b → a = b := by
  intro a b hab
  have h1 := f.left_inv a
  have h2 := f.left_inv b
  rw [← h1, ← h2, hab]

end Perm

-- -------------------------------------------------------
-- Swap helper
-- -------------------------------------------------------

/-- The core swap function: exchanges p and q, fixes everything else. -/
private def swapFun (p q x : Fin n) : Fin n :=
  if x = p then q
  else if x = q then p
  else x

/-- swapFun is its own inverse. -/
private theorem swapFun_swapFun (p q x : Fin n) :
    swapFun p q (swapFun p q x) = x := by
  simp only [swapFun]
  by_cases h1 : x = p
  · -- x = p, so inner result is q
    simp only [h1, if_true]
    by_cases h2 : q = p
    · -- q = p: outer sees q=p, result is q, but q=p=x
      simp only [h2, if_true]
    · -- q ≠ p: outer sees if q=p (no) else if q=q (yes) → p = x
      simp only [if_neg h2, if_true]
  · -- x ≠ p
    simp only [if_neg h1]
    by_cases h2 : x = q
    · -- x = q, so inner result is p; outer: p = p → result is q = x
      simp only [h2, if_true, if_true]
    · -- x ≠ p, x ≠ q: inner result is x; outer also fixes x
      simp only [if_neg h2, if_neg h1]

-- -------------------------------------------------------
-- Swap (transposition)
-- -------------------------------------------------------

/-- swap a b exchanges a and b, fixing all other elements. -/
def swap (n : Nat) (a b : Fin n) : Perm n where
  toFun     := swapFun a b
  invFun    := swapFun a b
  left_inv  := swapFun_swapFun a b
  right_inv := swapFun_swapFun a b

/-- Applying swap twice is the identity. -/
theorem swap_swap (n : Nat) (a b x : Fin n) :
    (swap n a b).toFun ((swap n a b).toFun x) = x :=
  swapFun_swapFun a b x

/-- swap a a fixes everything. -/
theorem swap_self (n : Nat) (a x : Fin n) :
    (swap n a a).toFun x = x := by
  simp only [swap, swapFun]
  by_cases h : x = a
  · simp [h]
  · simp [h]

/-- swap fixes elements different from both a and b. -/
theorem swap_of_ne (n : Nat) (a b x : Fin n) (hxa : x ≠ a) (hxb : x ≠ b) :
    (swap n a b).toFun x = x := by
  simp [swap, swapFun, hxa, hxb]

/-- swap sends a to b. -/
theorem swap_left (n : Nat) (a b : Fin n) :
    (swap n a b).toFun a = b := by
  simp [swap, swapFun]

/-- swap sends b to a. -/
theorem swap_right (n : Nat) (a b : Fin n) :
    (swap n a b).toFun b = a := by
  simp only [swap, swapFun]
  by_cases h : b = a
  · simp [h]
  · simp [h]

end Futurama
