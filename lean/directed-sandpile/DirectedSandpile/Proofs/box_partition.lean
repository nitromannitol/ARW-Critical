-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
The part of a box `W` outside a sub-box `V` is a finite disjoint union of boxes (l. 867–868):
every coordinate is cut in at most three intervals.
-/
import DirectedSandpile.Defs
import DirectedSandpile.NotBothDefs

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- The cut points of one coordinate: lower ends. -/
private def box_partition_lo (a a' b' : ℝ) : Fin 3 → ℝ := ![a, a', b']

/-- The cut points of one coordinate: upper ends. -/
private def box_partition_hi (a' b' b : ℝ) : Fin 3 → ℝ := ![a', b', b]

private theorem box_partition_le {a a' b' b : ℝ} (h1 : a ≤ a') (h2 : a' ≤ b') (h3 : b' ≤ b)
    (j : Fin 3) : box_partition_lo a a' b' j ≤ box_partition_hi a' b' b j ∧
      a ≤ box_partition_lo a a' b' j ∧ box_partition_hi a' b' b j ≤ b := by
  fin_cases j
  · exact ⟨h1, le_refl a, h2.trans h3⟩
  · exact ⟨h2, h1, h3⟩
  · exact ⟨h3, h1.trans h2, le_refl b⟩

private theorem box_partition_sum (a a' b' b : ℝ) :
    ∑ j : Fin 3, (box_partition_hi a' b' b j - box_partition_lo a a' b' j) = b - a := by
  simp [Fin.sum_univ_three, box_partition_lo, box_partition_hi]
  ring

/-- Each integer of the long interval lies in one of the three short ones, and conversely. -/
private theorem box_partition_cover {s a a' b' b : ℝ} (hs : 0 < s) (h1 : a ≤ a') (h2 : a' ≤ b')
    (h3 : b' ≤ b) (x : ℤ) :
    (⌊s * a⌋ < x ∧ x ≤ ⌊s * b⌋) ↔ ∃ j : Fin 3,
      ⌊s * box_partition_lo a a' b' j⌋ < x ∧ x ≤ ⌊s * box_partition_hi a' b' b j⌋ := by
  have f1 : ⌊s * a⌋ ≤ ⌊s * a'⌋ := Int.floor_mono (mul_le_mul_of_nonneg_left h1 hs.le)
  have f2 : ⌊s * a'⌋ ≤ ⌊s * b'⌋ := Int.floor_mono (mul_le_mul_of_nonneg_left h2 hs.le)
  have f3 : ⌊s * b'⌋ ≤ ⌊s * b⌋ := Int.floor_mono (mul_le_mul_of_nonneg_left h3 hs.le)
  simp only [Fin.exists_fin_succ, box_partition_lo, box_partition_hi, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false]
  omega

private theorem box_partition_unique {s a a' b' b : ℝ} (hs : 0 < s) (h2 : a' ≤ b') (x : ℤ)
    (j k : Fin 3)
    (hj : ⌊s * box_partition_lo a a' b' j⌋ < x ∧ x ≤ ⌊s * box_partition_hi a' b' b j⌋)
    (hk : ⌊s * box_partition_lo a a' b' k⌋ < x ∧ x ≤ ⌊s * box_partition_hi a' b' b k⌋) :
    j = k := by
  have f2 : ⌊s * a'⌋ ≤ ⌊s * b'⌋ := Int.floor_mono (mul_le_mul_of_nonneg_left h2 hs.le)
  fin_cases j <;> fin_cases k <;>
    simp [box_partition_lo, box_partition_hi] at hj hk ⊢ <;> omega

theorem box_partition (V W : Box d) (h : Box.Sub V W) :
    ∃ (n : ℕ) (Wj : Fin n → Box d),
      (∀ R : ℝ, 0 < R →
        W.lattice R = V.lattice R ∪ Finset.univ.biUnion (fun j => (Wj j).lattice R)) ∧
      (∀ R : ℝ, 0 < R → ∀ j, Disjoint (V.lattice R) ((Wj j).lattice R)) ∧
      (∀ R : ℝ, 0 < R → Pairwise fun i j => Disjoint ((Wj i).lattice R) ((Wj j).lattice R)) ∧
      W.vol = V.vol + ∑ j, (Wj j).vol := by
  classical
  obtain ⟨ht0, ht1, hx⟩ := h
  -- the three intervals in every coordinate; coordinate `0` is the time
  set lo : Fin (d + 1) → Fin 3 → ℝ :=
    Fin.cons (box_partition_lo W.t0 V.t0 V.t1) fun i => box_partition_lo (W.lo i) (V.lo i) (V.hi i)
    with hlo
  set hi : Fin (d + 1) → Fin 3 → ℝ :=
    Fin.cons (box_partition_hi V.t0 V.t1 W.t1) fun i => box_partition_hi (V.lo i) (V.hi i) (W.hi i)
    with hhi
  have hle : ∀ k j, lo k j ≤ hi k j := by
    intro k j
    refine Fin.cases ?_ (fun i => ?_) k
    · simpa [hlo, hhi] using (box_partition_le ht0 V.t_lt.le ht1 j).1
    · simpa [hlo, hhi] using (box_partition_le (hx i).1 (V.lt i).le (hx i).2 j).1
  -- the box of a choice of intervals
  let box : (c : Fin (d + 1) → Fin 3) → (∀ k, lo k (c k) < hi k (c k)) → Box d := fun c hc =>
    ⟨lo 0 (c 0), hi 0 (c 0), fun i => lo i.succ (c i.succ), fun i => hi i.succ (c i.succ),
      hc 0, fun i => hc i.succ⟩
  set S : Finset (Fin (d + 1) → Fin 3) :=
    Finset.univ.filter fun c => (∀ k, lo k (c k) < hi k (c k)) ∧ c ≠ fun _ => 1 with hS
  have hSmem : ∀ c ∈ S, (∀ k, lo k (c k) < hi k (c k)) ∧ c ≠ fun _ => 1 := by
    intro c hc
    exact (Finset.mem_filter.1 hc).2
  let e := S.equivFin
  let C : Fin S.card → (Fin (d + 1) → Fin 3) := fun j => (e.symm j).1
  have hC : ∀ j, (∀ k, lo k (C j k) < hi k (C j k)) ∧ C j ≠ fun _ => 1 :=
    fun j => hSmem _ (e.symm j).2
  -- membership in the lattice of the box of a choice
  let In : ℝ → Pt d → (Fin (d + 1) → Fin 3) → Prop := fun R z c =>
    ∀ k, ⌊(Fin.cons (R ^ 2) (fun _ => R) : Fin (d + 1) → ℝ) k * lo k (c k)⌋ <
        (Fin.cons z.1 z.2 : Fin (d + 1) → ℤ) k ∧
      (Fin.cons z.1 z.2 : Fin (d + 1) → ℤ) k ≤
        ⌊(Fin.cons (R ^ 2) (fun _ => R) : Fin (d + 1) → ℝ) k * hi k (c k)⌋
  have hmem : ∀ (U : Box d) (R : ℝ) (z : Pt d), z ∈ U.lattice R ↔
      (⌊R ^ 2 * U.t0⌋ < z.1 ∧ z.1 ≤ ⌊R ^ 2 * U.t1⌋) ∧
        ∀ i, ⌊R * U.lo i⌋ < z.2 i ∧ z.2 i ≤ ⌊R * U.hi i⌋ := by
    intro U R z
    simp [Box.lattice, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Ioc]
  have hbox : ∀ c hc R z, z ∈ (box c hc).lattice R ↔ In R z c := by
    intro c hc R z
    rw [hmem]
    simp only [In, box, Fin.forall_fin_succ (n := d), Fin.cons_zero, Fin.cons_succ]
  have hV : ∀ R z, z ∈ V.lattice R ↔ In R z (fun _ => 1) := by
    intro R z
    rw [hmem]
    simp only [In, Fin.forall_fin_succ (n := d), Fin.cons_zero, Fin.cons_succ, hlo, hhi,
      box_partition_lo, box_partition_hi, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hs : ∀ R : ℝ, 0 < R → ∀ k, 0 < (Fin.cons (R ^ 2) (fun _ => R) : Fin (d + 1) → ℝ) k := by
    intro R hR k
    refine Fin.cases ?_ (fun i => ?_) k
    · simpa using pow_pos hR 2
    · simpa using hR
  have huniq : ∀ R : ℝ, 0 < R → ∀ z c c', In R z c → In R z c' → c = c' := by
    intro R hR z c c' h1 h2
    funext k
    have h1k := h1 k
    have h2k := h2 k
    have hsk := hs R hR k
    revert h1k h2k hsk
    refine Fin.cases ?_ (fun i => ?_) k
    · intro h1k h2k hsk
      simp only [hlo, hhi, Fin.cons_zero] at h1k h2k hsk
      exact box_partition_unique hsk V.t_lt.le _ _ _ h1k h2k
    · intro h1k h2k hsk
      simp only [hlo, hhi, Fin.cons_succ] at h1k h2k hsk
      exact box_partition_unique hsk (V.lt i).le _ _ _ h1k h2k
  refine ⟨S.card, fun j => box (C j) (hC j).1, ?_, ?_, ?_, ?_⟩
  · intro R hR
    ext z
    rw [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · intro hz
      rw [hmem] at hz
      have hcov : ∀ k : Fin (d + 1), ∃ j : Fin 3,
          ⌊(Fin.cons (R ^ 2) (fun _ => R) : Fin (d + 1) → ℝ) k * lo k j⌋ <
              (Fin.cons z.1 z.2 : Fin (d + 1) → ℤ) k ∧
            (Fin.cons z.1 z.2 : Fin (d + 1) → ℤ) k ≤
              ⌊(Fin.cons (R ^ 2) (fun _ => R) : Fin (d + 1) → ℝ) k * hi k j⌋ := by
        intro k
        refine Fin.cases ?_ (fun i => ?_) k
        · simp only [hlo, hhi, Fin.cons_zero]
          exact (box_partition_cover (pow_pos hR 2) ht0 V.t_lt.le ht1 _).1 hz.1
        · simp only [hlo, hhi, Fin.cons_succ]
          exact (box_partition_cover hR (hx i).1 (V.lt i).le (hx i).2 _).1 (hz.2 i)
      choose c hc using hcov
      have hIn : In R z c := hc
      by_cases h1 : c = fun _ => 1
      · exact Or.inl ((hV R z).2 (h1 ▸ hIn))
      · refine Or.inr ?_
        have hne : ∀ k, lo k (c k) < hi k (c k) := by
          intro k
          have hk := hIn k
          have hf := lt_of_lt_of_le hk.1 hk.2
          have := Int.floor_mono.reflect_lt hf
          exact lt_of_mul_lt_mul_left this (hs R hR k).le
        have hcS : c ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hne, h1⟩
        refine ⟨e ⟨c, hcS⟩, Finset.mem_univ _, ?_⟩
        rw [hbox]
        have : C (e ⟨c, hcS⟩) = c := by simp [C]
        rw [this]; exact hIn
    · have key : ∀ c, In R z c → z ∈ W.lattice R := by
        intro c hc
        rw [hmem]
        constructor
        · have h0 := hc 0
          simp only [hlo, hhi, Fin.cons_zero] at h0
          exact (box_partition_cover (pow_pos hR 2) ht0 V.t_lt.le ht1 _).2 ⟨_, h0⟩
        · intro i
          have h0 := hc i.succ
          simp only [hlo, hhi, Fin.cons_succ] at h0
          exact (box_partition_cover hR (hx i).1 (V.lt i).le (hx i).2 _).2 ⟨_, h0⟩
      rintro (hz | ⟨j, _, hz⟩)
      · exact key _ ((hV R z).1 hz)
      · exact key _ ((hbox _ _ R z).1 hz)
  · intro R hR j
    rw [Finset.disjoint_left]
    intro z h1 h2
    exact (hC j).2 (huniq R hR z _ _ ((hbox _ _ R z).1 h2) ((hV R z).1 h1))
  · intro R hR i j hij
    rw [Finset.disjoint_left]
    intro z h1 h2
    have := huniq R hR z _ _ ((hbox _ _ R z).1 h1) ((hbox _ _ R z).1 h2)
    exact hij (e.symm.injective (Subtype.ext this))
  · set vol : (Fin (d + 1) → Fin 3) → ℝ := fun c => ∏ k, (hi k (c k) - lo k (c k)) with hvol
    have hvbox : ∀ c hc, (box c hc).vol = vol c := by
      intro c hc
      simp only [Box.vol, box, hvol, Fin.prod_univ_succ]
    have hVvol : V.vol = vol (fun _ => 1) := by
      simp only [Box.vol, hvol, Fin.prod_univ_succ, hlo, hhi, Fin.cons_zero, Fin.cons_succ,
        box_partition_lo, box_partition_hi, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hWvol : W.vol = ∑ c : Fin (d + 1) → Fin 3, vol c := by
      have h1 : ∑ c : Fin (d + 1) → Fin 3, vol c = ∏ k, ∑ j, (hi k j - lo k j) :=
        (Fintype.prod_sum fun k j => hi k j - lo k j).symm
      rw [h1, Fin.prod_univ_succ]
      simp only [Box.vol, hlo, hhi, Fin.cons_zero, Fin.cons_succ, box_partition_sum]
    have hsum : ∑ j, (box (C j) (hC j).1).vol = ∑ c ∈ S, vol c := by
      rw [← Finset.sum_coe_sort S, ← e.symm.sum_comp]
      exact Finset.sum_congr rfl fun j _ => hvbox _ _
    have h1S : (fun _ => 1 : Fin (d + 1) → Fin 3) ∉ S := fun h => (hSmem _ h).2 rfl
    rw [hsum, hVvol, hWvol, ← Finset.sum_insert h1S]
    refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_).symm
    have hc1 : c ≠ fun _ => 1 := fun h => hc (Finset.mem_insert.2 (Or.inl h))
    have : ¬ ∀ k, lo k (c k) < hi k (c k) := fun h =>
      hc (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hc1⟩))
    obtain ⟨k, hk⟩ := not_forall.1 this
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    have := le_antisymm (hle k (c k)) (not_lt.1 hk)
    rw [this, sub_self]

end DirectedSandpile
