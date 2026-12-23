/-
The number of records of a family of integer values on a sequence of finite sets, and one
configuration for each record.  The records are counted from the last set down: the values on a
set are determined by the values on the next one and one of `2 B + 1` offsets at each point.
-/
import ArwStacks.PotentialNetCut

open ArwMonotonicity ArwDensity

namespace ArwStacks

open PotentialNetCut

/-- The number of records and one configuration for each record. -/
theorem NetRecords_of : NetRecords := by
  intro X ι _ _ n P val pred B htop hstep
  classical
  -- the record of the levels `j, ..., n`
  let r : ℕ → X → ℕ → ι → ℤ := fun j η i y =>
    if j ≤ i ∧ i ≤ n ∧ y ∈ P i then val η i y else 0
  let w : ℕ → ℕ := fun i => (2 * B i + 1) ^ (P i).card
  have hlevel : ∀ j ≤ n, (Finset.univ.image (r j)).card
      ≤ (Finset.univ.image (r (j + 1))).card * w j := by
    intro j hj
    let pred' : ι → (ι → ℤ) → ℤ := fun y v => if j < n then pred j y v else 0
    have hoff : ∀ η, ∀ y ∈ P j, |val η j y - pred' y (r (j + 1) η (j + 1))| ≤ B j := by
      intro η y hy
      by_cases h : j < n
      · have e : r (j + 1) η (j + 1) = fun x => if x ∈ P (j + 1) then val η (j + 1) x else 0 := by
          funext x
          simp only [r, le_refl, true_and, Nat.succ_le_of_lt h]
        simp only [pred', h, ite_true, e]
        exact hstep η j h y hy
      · obtain rfl : j = n := by omega
        simp only [pred', h, ite_false, sub_zero]
        exact htop η y hy
    let O : Finset (P j → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(B j : ℤ)) (B j)
    let glue : (ℕ → ι → ℤ) × (P j → ℤ) → ℕ → ι → ℤ := fun s i y =>
      if i = j then (if h : y ∈ P j then pred' y (s.1 (j + 1)) + s.2 ⟨y, h⟩ else 0) else s.1 i y
    have hsub : Finset.univ.image (r j) ⊆ (Finset.univ.image (r (j + 1)) ×ˢ O).image glue := by
      intro s hs
      obtain ⟨η, -, rfl⟩ := Finset.mem_image.1 hs
      refine Finset.mem_image.2 ⟨(r (j + 1) η,
        fun y => val η j y - pred' y (r (j + 1) η (j + 1))), ?_, ?_⟩
      · refine Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Fintype.mem_piFinset.2 fun y => Finset.mem_Icc.2 (abs_le.1 (hoff η y y.2))⟩
      · funext i y
        by_cases hi : i = j
        · subst hi
          by_cases hy : y ∈ P i
          · simp only [glue, ite_true, dite_eq_left hy]
            simp only [r, le_refl, hj, hy, and_self, ite_true]
            ring
          · simp [glue, r, hy]
        · have e : j + 1 ≤ i ↔ j ≤ i := by omega
          simp only [glue, hi, ite_false, r, e]
    have hO : O.card = w j := by
      have h1 : (Finset.Icc (-(B j : ℤ)) (B j)).card = 2 * B j + 1 := by
        rw [Int.card_Icc]; omega
      simp only [O, Fintype.card_piFinset, h1, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, w]
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, hO]
  have hcount : ∀ k ≤ n + 1, (Finset.univ.image (r (n + 1 - k))).card
      ≤ ∏ i ∈ Finset.Ico (n + 1 - k) (n + 1), w i := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero, Finset.Ico_self, Finset.prod_empty]
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      obtain ⟨η, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 hb
      funext i y
      have h : ¬ (n + 1 ≤ i ∧ i ≤ n ∧ y ∈ P i) := by omega
      simp only [r, h, ite_false]
    | succ k ih =>
      intro hk
      have e : n + 1 - k = n + 1 - (k + 1) + 1 := by omega
      have h1 := hlevel (n + 1 - (k + 1)) (by omega)
      rw [← e] at h1
      rw [Finset.prod_eq_prod_Ico_succ_bot (by omega), ← e, mul_comm (w _)]
      exact h1.trans (Nat.mul_le_mul_right _ (ih (by omega)))
  have h0 := hcount (n + 1) le_rfl
  rw [Nat.sub_self, ← Finset.range_eq_Ico] at h0
  -- one configuration for each record
  let R := Finset.univ.image (r 0)
  have hR : ∀ s : R, ∃ η, r 0 η = s.1 := fun s => by
    obtain ⟨η, -, h⟩ := Finset.mem_image.1 s.2
    exact ⟨η, h⟩
  choose rep hrep using hR
  refine ⟨R.attach.image rep, ?_, fun η => ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_attach]
    exact h0
  · let s : R := ⟨r 0 η, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    refine ⟨rep s, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), fun i hi y hy => ?_⟩
    have h := congrFun (congrFun (hrep s) i) y
    simpa only [s, r, Nat.zero_le, hi, hy, and_self, ite_true] using h

end ArwStacks
