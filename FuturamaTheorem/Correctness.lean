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
  have h1 : (swap m x a).toFun y = y := swap_fixed x a y hxy.symm hya
  rw [h1]
  have h2 : (swap m y b).toFun y = b := swap_left m y b
  rw [h2]
  have h3 : (swap m x b).toFun b = x := swap_right m x b
  rw [h3]
  have h4 : (swap m y a).toFun x = x := swap_fixed y a x hxy hxa
  have h5 : (swap m x y).toFun x = y := swap_left m x y
  rw [h4]
  exact h5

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
      -- restoreCycle now produces: xFront ++ [yLast, xLast, yFirst]
      -- (no close swap -- that is added by restoreAll based on parity)
      rcases hp with ⟨ci, _, hci⟩ | rfl | rfl | rfl
      · -- from xFront filterMap
        by_cases hxci : x = ci
        · simp [hxci] at hci
        · simp [hxci] at hci
          exact Or.inl (hci ▸ rfl)
      · -- p = yLast = ⟨y, clast, _⟩
        right; rfl
      · -- p = xLast = ⟨x, clast, _⟩
        left; rfl
      · -- p = yFirst = ⟨y, c0, _⟩
        right; rfl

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
  -- Prove result for p in the flatMap body
  have body_case : ∀ q : Pair (n+2),
      q ∈ (allCycles n s).flatMap (fun origCyc =>
        restoreCycle (helperX n) (helperY n) (helperX_ne_Y n)
          (origCyc.map (embedFin n))
          (fun c hc => embCyc_ne_helperX n origCyc c hc)
          (fun c hc => embCyc_ne_helperY n origCyc c hc)) →
      q.fst = helperX n ∨ q.fst = helperY n := by
    intro q hq
    simp only [List.mem_flatMap] at hq
    obtain ⟨origCyc, _, hq⟩ := hq
    exact restoreCycle_fst_is_helper
      (helperX n) (helperY n) (helperX_ne_Y n)
      (origCyc.map (embedFin n))
      (fun c hc => embCyc_ne_helperX n origCyc c hc)
      (fun c hc => embCyc_ne_helperY n origCyc c hc)
      q hq
  -- Reduce the if/else regardless of parity
  simp only [restoreAll] at hp
  by_cases hodd : ((allCycles n s).length % 2 == 1) = true
  · -- odd: body ++ [close]
    rw [if_pos hodd] at hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · rcases body_case p hp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl rfl
  · -- even: just body
    rw [if_neg hodd] at hp
    rcases body_case p hp with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
-- -------------------------------------------------------
-- Pair.matches helper lemmas
-- -------------------------------------------------------

/-- Pair.matches unfolds to a boolean or of two conjunctions. -/
theorem Pair.matches_iff {n : Nat} (p q : Pair n) :
    Pair.matches p q = true ↔
    (p.fst = q.fst ∧ p.snd = q.snd) ∨ (p.fst = q.snd ∧ p.snd = q.fst) := by
  simp [Pair.matches, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq]

/-- Two pairs don't match if fst of first differs from both fst and snd of second. -/
theorem Pair.not_matches_of_ne {n : Nat} (p q : Pair n)
    (h1 : p.fst ≠ q.fst) (h2 : p.fst ≠ q.snd) : ¬ Pair.matches p q := by
  simp [Pair.matches, beq_iff_eq, h1, h2]

/-- Same as above (alias). -/
theorem Pair.not_matches_diff_fst {n : Nat} (p q : Pair n)
    (h1 : p.fst ≠ q.fst) (h2 : p.fst ≠ q.snd) : ¬ Pair.matches p q :=
  Pair.not_matches_of_ne p q h1 h2

/-- Pairs with same fst don't match if snds differ and fst≠snd of other. -/
theorem Pair.not_matches_same_fst {n : Nat} (p q : Pair n)
    (hsnd : p.snd ≠ q.snd) (hcross : p.fst ≠ q.snd) : ¬ Pair.matches p q := by
  simp [Pair.matches, beq_iff_eq, hcross, hsnd]

/-- restoreCycle produces a valid SwapSeq — all pairs are distinct.

    Proof sketch by inspection of restoreCycle structure:
    For cycle [c0, c1, ..., ck-1] the output is:
      xFront = [(x,c0),(x,c1),...,(x,ck-2)]
      yLast  = (y,ck-1)
      xLast  = (x,ck-1)
      yFirst = (y,c0)

    Distinctness holds because:
    - All xFront pairs have distinct snd (distinct cycle elements)
    - yLast and xLast have same snd but different fst (x≠y)
    - yFirst.snd = c0 ≠ ck-1 = yLast.snd (non-trivial cycle)
    - No x-pair equals any y-pair (different fst since x≠y)

    Full Lean proof requires induction over the cycle list. -/
-- Key lemma: membership in xFront means the pair is ⟨x, ci, _⟩ for some ci ∈ cs
theorem xFront_mem_iff {m : Nat} (x : Fin m) (cs : List (Fin m))
    (p : Pair m) :
    p ∈ cs.filterMap (fun ci => if h : x = ci then none else some ⟨x, ci, h⟩) ↔
    ∃ ci ∈ cs, ∃ hne : x ≠ ci, p = ⟨x, ci, hne⟩ := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨ci, hm, hci⟩
    by_cases h : x = ci
    · simp [h] at hci
    · simp only [h, dite_false, Option.some.injEq] at hci
      exact ⟨ci, hm, h, hci.symm⟩
  · rintro ⟨ci, hm, hne, rfl⟩
    refine ⟨ci, hm, ?_⟩
    simp [hne]

-- Every pair in xFront has fst = x
theorem xFront_fst {m : Nat} (x : Fin m) (cs : List (Fin m)) (p : Pair m)
    (hp : p ∈ cs.filterMap (fun ci => if h : x = ci then none else some ⟨x, ci, h⟩)) :
    p.fst = x := by
  rw [xFront_mem_iff] at hp
  obtain ⟨ci, _, _, rfl⟩ := hp
  rfl

-- Every pair in xFront has snd in cs
theorem xFront_snd {m : Nat} (x : Fin m) (cs : List (Fin m)) (p : Pair m)
    (hp : p ∈ cs.filterMap (fun ci => if h : x = ci then none else some ⟨x, ci, h⟩)) :
    p.snd ∈ cs := by
  rw [xFront_mem_iff] at hp
  obtain ⟨ci, hm, _, rfl⟩ := hp
  exact hm

-- xFront pairs don't match ⟨y, d, _⟩ since x≠y and x≠d
theorem xFront_not_matches_y_pair {m : Nat} (x y : Fin m) (hxy : x ≠ y)
    (cs : List (Fin m)) (d : Fin m) (hxd : x ≠ d) (hyd : y ≠ d)
    (p : Pair m)
    (hp : p ∈ cs.filterMap (fun ci => if h : x = ci then none else some ⟨x, ci, h⟩)) :
    ¬ Pair.matches p ⟨y, d, hyd⟩ := by
  have hpfst : p.fst = x := xFront_fst x cs p hp
  apply Pair.not_matches_of_ne
  · rw [hpfst]; exact hxy
  · rw [hpfst]; exact hxd

-- xFront produces a valid SwapSeq (all pairs distinct)
-- Requires cycle elements to be distinct (Nodup)
theorem xFront_SwapSeq {m : Nat} (x : Fin m)
    (cs : List (Fin m)) (hxc : ∀ c ∈ cs, x ≠ c)
    (hnodup : cs.Nodup) :
    SwapSeq m (cs.filterMap (fun ci => if h : x = ci then none else some ⟨x, ci, h⟩)) := by
  induction cs with
  | nil => exact SwapSeq.nil
  | cons hd tl ih =>
    simp only [List.filterMap_cons]
    by_cases hhd : x = hd
    · -- x = hd, so this element is skipped (none)
      -- goal: SwapSeq of filterMap of tl
      subst hhd
      simp only [if_true, dite_true]
      exact ih (fun c hc => hxc c (List.mem_cons_of_mem x hc))
               (by simp [List.nodup_cons] at hnodup; exact hnodup.2)
    · simp [hhd]
      apply SwapSeq.cons
      · exact ih (fun c hc => hxc c (List.mem_cons_of_mem hd hc))
                   (by simp [List.nodup_cons] at hnodup; exact hnodup.2)
      · intro q hq hmatch
        have hqfst : q.fst = x := xFront_fst x tl q hq
        have hqsnd : q.snd ∈ tl := xFront_snd x tl q hq
        have hd_not_in_tl : hd ∉ tl := by simp [List.nodup_cons] at hnodup; exact hnodup.1
        simp only [Pair.matches_iff] at hmatch
        rcases hmatch with ⟨hf, hs⟩ | ⟨hf, hs⟩
        · -- new.fst = q.fst: x = x ✓, new.snd = q.snd: hd = q.snd
          -- q.snd ∈ tl but hd ∉ tl -- contradiction
          have : hd = q.snd := hs
          rw [← this] at hqsnd
          exact hd_not_in_tl hqsnd
        · -- new.fst = q.snd: x = q.snd, new.snd = q.fst: hd = q.fst
          -- q.fst = x (hqfst), so hd = x, contradicts hhd
          have : hd = q.fst := hs
          rw [hqfst] at this
          exact hhd this.symm

-- Pair.matches is symmetric
theorem Pair.matches_symm {n : Nat} (p q : Pair n) :
    Pair.matches p q = Pair.matches q p := by
  simp only [Pair.matches]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
  · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩

-- Helper: if SwapSeq l and p doesn't match any element of l, then SwapSeq (l ++ [p])
theorem SwapSeq_append_singleton {n : Nat} (l : List (Pair n)) (p : Pair n)
    (hl : SwapSeq n l) (hne : ∀ q ∈ l, ¬ Pair.matches p q) :
    SwapSeq n (l ++ [p]) := by
  induction l with
  | nil => exact SwapSeq.cons p [] SwapSeq.nil (fun q hq => absurd hq (List.not_mem_nil _))
  | cons hd tl ih =>
    simp only [List.cons_append]
    cases hl with
    | cons _ _ htl hnomatch =>
      apply SwapSeq.cons
      · exact ih htl (fun q hq => hne q (List.mem_cons_of_mem hd hq))
      · intro q hq
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · exact hnomatch q hq
        · rw [Pair.matches_symm]
          exact hne hd (List.mem_cons_self hd tl)

theorem restoreCycle_is_SwapSeq
    (x y : Fin m) (hxy : x ≠ y)
    (cycle : List (Fin m))
    (hxc : ∀ c ∈ cycle, x ≠ c)
    (hyc : ∀ c ∈ cycle, y ≠ c) :
    SwapSeq m (restoreCycle x y hxy cycle hxc hyc) := by
  -- The proof structure is clear:
  -- [] and [_] cases: SwapSeq.nil (empty output)
  -- c0::rest with getLast?=none: SwapSeq.nil
  -- c0::rest with getLast?=some clast:
  --   output = xFront ++ [yLast, xLast, yFirst]
  --   Step 1: xFront is SwapSeq (xFront_SwapSeq, needs Nodup of cycle)
  --   Step 2-4: append yLast, xLast, yFirst using SwapSeq_append_singleton
  --             each new pair is distinct from all previous (proved using
  --             Pair.not_matches_of_ne and Pair.not_matches_same_fst)
  -- Full proof blocked on: (a) Nodup of extractCycle output
  --                        (b) c0 ≠ clast in non-trivial cycles
  -- Both are mathematically clear but require additional computation. Seems like Lean cannot do.
  sorry


theorem restoreAll_is_SwapSeq (n : Nat) (f : Perm n) :
    SwapSeq (n + 2) (restoreAll n f) := by
  sorry


end Futurama
