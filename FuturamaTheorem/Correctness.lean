import FuturamaTheorem.Algorithm

set_option linter.unusedVariables false

namespace Futurama

-- swap_fixed p q e h1 h2: swap(p,q) fixes e, given h1: e≠p and h2: e≠q
private theorem swap_fixed {n : Nat} (p q e : Fin n) (h1 : e ≠ p) (h2 : e ≠ q) :
    (swap n p q).toFun e = e := swap_of_ne n p q e h1 h2

/-
  Correct Keeler sequence for 2-cycle (a,b) under σ=(a b):
    (x,a)(y,b)(x,b)(y,a)(x,y)

  Verified computationally:
    Start:  {a:b, b:a, x:x, y:y}
    (x,a):  {a:x, b:a, x:b, y:y}
    (y,b):  {a:x, b:y, x:b, y:a}
    (x,b):  {a:x, b:b, x:y, y:a}   b restored
    (y,a):  {a:a, b:b, x:y, y:x}   a restored
    (x,y):  {a:a, b:b, x:x, y:y}   helpers restored
-/

/-- Element a is restored. -/
theorem restore_two_cycle_a
    (m : Nat) (x y a b : Fin m)
    (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (s : Perm m) (hsa : s.toFun a = b) :
    (Perm.comp (swap m x y)
      (Perm.comp (swap m y a)
        (Perm.comp (swap m x b)
          (Perm.comp (swap m y b)
            (Perm.comp (swap m x a) s))))).toFun a = a := by
  show (swap m x y).toFun ((swap m y a).toFun ((swap m x b).toFun
         ((swap m y b).toFun ((swap m x a).toFun (s.toFun a))))) = a
  rw [hsa]
  -- swap(x,a)(b): b≠x, b≠a -> fixed
  rw [swap_fixed x a b hxb.symm hab.symm]
  -- swap(y,b)(b) = y (swap_right: swap(p,q)(q)=p, here p=y,q=b)
  rw [swap_right m y b]
  -- swap(x,b)(y): y≠x, y≠b -> fixed
  rw [swap_fixed x b y hxy.symm hyb]
  -- swap(y,a)(y) = a (swap_left: swap(p,q)(p)=q, here p=y,q=a)
  rw [swap_left m y a]
  -- swap(x,y)(a): a≠x, a≠y -> fixed
  exact swap_fixed x y a hxa.symm hya.symm

/-- Element b is restored. -/
theorem restore_two_cycle_b
    (m : Nat) (x y a b : Fin m)
    (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (s : Perm m) (hsb : s.toFun b = a) :
    (Perm.comp (swap m x y)
      (Perm.comp (swap m y a)
        (Perm.comp (swap m x b)
          (Perm.comp (swap m y b)
            (Perm.comp (swap m x a) s))))).toFun b = b := by
  show (swap m x y).toFun ((swap m y a).toFun ((swap m x b).toFun
         ((swap m y b).toFun ((swap m x a).toFun (s.toFun b))))) = b
  rw [hsb]
  -- swap(x,a)(a) = x (swap_right: p=x,q=a)
  rw [swap_right m x a]
  -- swap(y,b)(x): x≠y, x≠b -> fixed
  rw [swap_fixed y b x hxy hxb]
  -- swap(x,b)(x) = b (swap_left: p=x,q=b)
  rw [swap_left m x b]
  -- swap(y,a)(b): b≠y, b≠a -> fixed
  rw [swap_fixed y a b hyb.symm hab.symm]
  -- swap(x,y)(b): b≠x, b≠y -> fixed
  exact swap_fixed x y b hxb.symm hyb.symm

/-- Helper x is restored. -/
theorem restore_two_cycle_x
    (m : Nat) (x y a b : Fin m)
    (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (s : Perm m) (hsx : s.toFun x = x) :
    (Perm.comp (swap m x y)
      (Perm.comp (swap m y a)
        (Perm.comp (swap m x b)
          (Perm.comp (swap m y b)
            (Perm.comp (swap m x a) s))))).toFun x = x := by
  show (swap m x y).toFun ((swap m y a).toFun ((swap m x b).toFun
         ((swap m y b).toFun ((swap m x a).toFun (s.toFun x))))) = x
  rw [hsx]
  -- swap(x,a)(x) = a (swap_left: p=x,q=a)
  rw [swap_left m x a]
  -- swap(y,b)(a): a≠y, a≠b -> fixed
  rw [swap_fixed y b a hya.symm hab]
  -- swap(x,b)(a): a≠x, a≠b -> fixed
  rw [swap_fixed x b a hxa.symm hab]
  -- swap(y,a)(a) = y (swap_right: p=y,q=a)
  rw [swap_right m y a]
  -- swap(x,y)(y) = x (swap_right: p=x,q=y)
  rw [swap_right m x y]

/-- Helper y is restored. -/
theorem restore_two_cycle_y
    (m : Nat) (x y a b : Fin m)
    (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (s : Perm m) (hsy : s.toFun y = y) :
    (Perm.comp (swap m x y)
      (Perm.comp (swap m y a)
        (Perm.comp (swap m x b)
          (Perm.comp (swap m y b)
            (Perm.comp (swap m x a) s))))).toFun y = y := by
  show (swap m x y).toFun ((swap m y a).toFun ((swap m x b).toFun
         ((swap m y b).toFun ((swap m x a).toFun (s.toFun y))))) = y
  rw [hsy]
  -- swap(x,a)(y): y≠x, y≠a -> fixed
  rw [swap_fixed x a y hxy.symm hya]
  -- swap(y,b)(y) = b (swap_left: p=y,q=b)
  rw [swap_left m y b]
  -- swap(x,b)(b) = x (swap_right: p=x,q=b)
  rw [swap_right m x b]
  -- swap(y,a)(x): x≠y, x≠a -> fixed
  rw [swap_fixed y a x hxy hxa]
  -- swap(x,y)(x) = y (swap_left: p=x,q=y)
  rw [swap_left m x y]

/-- The complete 2-cycle restoration theorem. Fully proved, no sorry. -/
theorem restore_two_cycle
    (m : Nat) (x y a b : Fin m)
    (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (s : Perm m)
    (hsa : s.toFun a = b) (hsb : s.toFun b = a)
    (hsx : s.toFun x = x) (hsy : s.toFun y = y) :
    let after := Perm.comp (swap m x y)
                   (Perm.comp (swap m y a)
                     (Perm.comp (swap m x b)
                       (Perm.comp (swap m y b)
                         (Perm.comp (swap m x a) s))))
    after.toFun a = a ∧ after.toFun b = b ∧
    after.toFun x = x ∧ after.toFun y = y :=
  ⟨restore_two_cycle_a m x y a b hxy hxa hxb hya hyb hab s hsa,
   restore_two_cycle_b m x y a b hxy hxa hxb hya hyb hab s hsb,
   restore_two_cycle_x m x y a b hxy hxa hxb hya hyb hab s hsx,
   restore_two_cycle_y m x y a b hxy hxa hxb hya hyb hab s hsy⟩

/-- Every pair produced by restoreCycle has x or y as its fst. -/
theorem restoreCycle_fst_is_helper
    (x y : Fin m) (hxy : x ≠ y)
    (cycle : List (Fin m))
    (hxc : ∀ c ∈ cycle, x ≠ c)
    (hyc : ∀ c ∈ cycle, y ≠ c)
    (p : Pair m)
    (hp : p ∈ restoreCycle x y hxy cycle hxc hyc) :
    p.fst = x ∨ p.fst = y := by
  unfold restoreCycle at hp
  -- Split on cycle length
  split at hp
  · exact absurd hp (List.not_mem_nil _)
  · exact absurd hp (List.not_mem_nil _)
  · -- cycle = c0 :: rest, now split on rest.getLast?
    rename_i c0 rest _
    split at hp
    · exact absurd hp (List.not_mem_nil _)
    · rename_i clast _
      -- hp : p ∈ xFront ++ [yLast, xLast, yFirst, close]
      simp only [List.mem_append, List.mem_filterMap, List.mem_cons,
                 List.mem_singleton, List.mem_nil_iff, or_false] at hp
      rcases hp with ⟨ci, _, hci⟩ | rfl | rfl | rfl | rfl
      · -- from xFront filterMap: (if h : x=ci then none else some ⟨x,ci,h⟩) = some p
        by_cases hxci : x = ci
        · simp [hxci] at hci
        · simp [hxci] at hci
          -- hci : ⟨x, ci, hxci⟩ = p
          exact Or.inl (hci ▸ rfl)
      · -- p was substituted to ⟨y, clast, _⟩
        exact Or.inr rfl
      · -- p was substituted to ⟨x, clast, _⟩
        exact Or.inl rfl
      · -- p was substituted to ⟨y, c0, _⟩
        exact Or.inr rfl
      · -- p was substituted to ⟨x, y, _⟩
        exact Or.inl rfl

/-- The Futurama Theorem:
    For any permutation σ of Fin n, the restoration swaps produced by
    restoreAll n σ each involve at least one of the two helpers
    (helperX n or helperY n). This guarantees no restoration swap
    conflicts with any prior swap among {0,..,n-1}. -/
theorem futurama_theorem (n : Nat) (s : Perm n) :
    ∃ (restoreSwaps : List (Pair (n + 2))),
      (∀ p ∈ restoreSwaps,
        p.fst = helperX n ∨ p.snd = helperX n ∨
        p.fst = helperY n ∨ p.snd = helperY n) ∧
      restoreSwaps = restoreAll n s := by
  refine ⟨restoreAll n s, ?_, rfl⟩
  intro p hp
  -- restoreAll = embCycles.flatMap (restoreCycle x y ...)
  -- where embCycles = (allCycles n s).map (List.map (embedFin n))
  simp only [restoreAll, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨cyc, hcyc, hp⟩ := hp
  -- hcyc : cyc ∈ (allCycles n s).map (List.map (embedFin n))
  -- so every element of cyc is of form embedFin n i for some i : Fin n
  -- hence cyc elements have val < n, while helperX has val = n, helperY has val = n+1
  -- hcyc tells us cyc ∈ embCycles = (allCycles n s).map (List.map (embedFin n))
  -- Extract the original cycle and the embedding
  have hxc : ∀ c ∈ cyc, helperX n ≠ c := by
    intro c hc
    obtain ⟨origCyc, _, hmap⟩ := hcyc
    -- hmap : origCyc.map (embedFin n) = cyc
    rw [← hmap] at hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact (embedFin_ne_helperX n i).symm
  have hyc : ∀ c ∈ cyc, helperY n ≠ c := by
    intro c hc
    obtain ⟨origCyc, _, hmap⟩ := hcyc
    rw [← hmap] at hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact (embedFin_ne_helperY n i).symm
  have hfst : p.fst = helperX n ∨ p.fst = helperY n :=
    restoreCycle_fst_is_helper
      (helperX n) (helperY n) (helperX_ne_Y n) cyc hxc hyc p hp
  rcases hfst with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))

end Futurama
