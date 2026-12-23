import FinalRotors.G1a0

/-!
# Minimisers on the torus

They exist, their energy does not depend on the label, and a translation moves the label.
-/

namespace FinalRotors

open AlignedRotor Complex

theorem minExists_holds : minExists := by
  intro q m c hP hA
  have hq : q ≠ 0 := by
    intro h
    have h5 := hP.1
    rw [h] at h5
    have : toC 0 = 0 := by
      apply Complex.ext <;> simp [toC]
    rw [this, norm_zero] at h5
    norm_num at h5
  have hn := G1a0.nq_pos hq
  have hqc : toC q ≠ 0 := by
    intro h
    have h5 := hP.1
    rw [h, norm_zero] at h5
    norm_num at h5
  have hqb : (starRingEnd ℂ) (toC q) ≠ 0 := (map_ne_zero _).2 hqc
  set S := (G1a0.fund_finite hq).toFinset with hSdef
  have hS : ∀ x, x ∈ S ↔ x ∈ fund q := fun x => (G1a0.fund_finite hq).mem_toFinset
  have hfs : ∀ g : Z2 → ℝ, ∑ᶠ x ∈ fund q, g x = ∑ x ∈ S, g x := fun g =>
    finsum_mem_eq_finite_toFinset_sum g (G1a0.fund_finite hq)
  have hshift : ∀ (g : Z2 → ℝ), (∀ x z, g (x + mulG q z) = g x) → ∀ y, ∑ x ∈ S, g (x + y) = ∑ x ∈ S, g x := by
    intro g hg y
    have h := G1a0.sum_shift hq g hg y
    rwa [hfs, hfs] at h
  have hen : ∀ F : Fin 2 → Z2 → ℝ, energy q F = ∑ x ∈ S, (F 0 x ^ 2 + F 1 x ^ 2) := fun F => hfs _
  -- translation
  have htrans : ∀ k y F, InE q m c k F → InE q m c (k + mulG m ![y 0, -y 1]) (fun i x => F i (x + y)) ∧
      energy q (fun i x => F i (x + y)) = energy q F := by
    intro k y F h
    have hper : ∀ i x z, F i (x + mulG q z + y) = F i (x + y) := by
      intro i x z
      rw [show x + mulG q z + y = x + y + mulG q z by abel, h.per]
    have hmean : mean q (fun i x => F i (x + y)) = mean q F := by
      unfold mean
      congr 1
      rw [finsum_mem_eq_finite_toFinset_sum _ (G1a0.fund_finite hq),
        finsum_mem_eq_finite_toFinset_sum _ (G1a0.fund_finite hq), ← hSdef]
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum]
      rw [hshift (F 0) (fun x z => h.per 0 x z) y, hshift (F 1) (fun x z => h.per 1 x z) y]
    refine ⟨⟨hper, hmean.trans h.mean_zero, fun x => ?_, fun x => ?_⟩, ?_⟩
    · have e := h.sol (x + y)
      unfold divg at e ⊢
      simp only [sub_add_eq_add_sub]
      exact e
    · have e : L0 q m (x + y) + (toC k - c) / (starRingEnd ℂ) (toC q)
          = L0 q m x + (toC (k + mulG m ![y 0, -y 1]) - c) / (starRingEnd ℂ) (toC q) := by
        have h1 : toC (k + mulG m ![y 0, -y 1]) = toC k + toC m * (starRingEnd ℂ) (toC y) := by
          apply Complex.ext <;> simp [toC, mulG] <;> ring
        have h2 : toC (x + y) = toC x + toC y := by
          apply Complex.ext <;> simp [toC]
        unfold L0
        rw [h1, h2, map_add]
        ring
      have := h.cls (x + y)
      simp only at this
      rw [e] at this
      exact this
    · rw [hen, hen]
      exact hshift (fun x => F 0 x ^ 2 + F 1 x ^ 2) (fun x z => by simp only [h.per 0 x z, h.per 1 x z]) y
  -- existence
  have hex : ∀ k, ∃ F, IsMinE q m c k F := by
    intro k
    obtain ⟨F0, h0⟩ := hA k
    set E0 := energy q F0 with hE0
    set φ : Z2 → ℂ := fun x => L0 q m x + (toC k - c) / (starRingEnd ℂ) (toC q) with hφ
    set A : Set (Fin 2 → Z2 → ℝ) := {F | InE q m c k F ∧ energy q F ≤ E0} with hAdef
    set V : Fin 2 → S → Set ℝ := fun i x => (fun n : ℤ => (if i = 0 then (φ x.1).re else (φ x.1).im) + n) ''
      Set.Icc ⌊-(E0 + 1) - (if i = 0 then (φ x.1).re else (φ x.1).im)⌋
        ⌈E0 + 1 - (if i = 0 then (φ x.1).re else (φ x.1).im)⌉ with hV
    set T : Set (Fin 2 → S → ℝ) := Set.univ.pi fun i => Set.univ.pi fun x => V i x with hT
    have hTfin : T.Finite :=
      Set.Finite.pi fun i => Set.Finite.pi fun x => (Set.finite_Icc _ _).image _
    have hfin : (energy q '' A).Finite := by
      refine (hTfin.image fun g => ∑ x : S, (g 0 x ^ 2 + g 1 x ^ 2)).subset ?_
      rintro e ⟨F, ⟨hF, hle⟩, rfl⟩
      refine ⟨fun i x => F i x.1, ?_, ?_⟩
      · intro i _ x _
        have hb : F i x.1 ^ 2 ≤ E0 := by
          refine le_trans ?_ hle
          rw [hen]
          refine le_trans ?_ (Finset.single_le_sum (f := fun x => F 0 x ^ 2 + F 1 x ^ 2)
            (fun _ _ => by positivity) x.2)
          fin_cases i
          · exact le_add_of_nonneg_right (sq_nonneg _)
          · exact le_add_of_nonneg_left (sq_nonneg _)
        have habs : -(E0 + 1) ≤ F i x.1 ∧ F i x.1 ≤ E0 + 1 := by
          constructor <;> nlinarith [sq_nonneg (F i x.1 - 1), sq_nonneg (F i x.1 + 1)]
        have hc : ∃ n : ℤ, F i x.1 - (if i = 0 then (φ x.1).re else (φ x.1).im) = n := by
          have h := hF.cls x.1
          fin_cases i
          · exact h.1
          · exact h.2
        obtain ⟨n, hn⟩ := hc
        refine ⟨n, ⟨?_, ?_⟩, by simp only; linarith⟩
        · exact Int.cast_le.1 (le_trans (Int.floor_le _) (by linarith [habs.1]))
        · exact Int.cast_le.1 (le_trans (by linarith [habs.2]) (Int.le_ceil _))
      · show ∑ x : S, (F 0 x.1 ^ 2 + F 1 x.1 ^ 2) = energy q F
        rw [hen]
        exact Finset.sum_coe_sort S (fun x => F 0 x ^ 2 + F 1 x ^ 2)
    have hne : (energy q '' A).Nonempty := ⟨E0, F0, ⟨h0, le_rfl⟩, rfl⟩
    obtain ⟨e, ⟨F, hF, rfl⟩, hmin⟩ := Set.exists_min_image _ id hfin hne
    refine ⟨F, hF.1, fun F' hF' => ?_⟩
    rcases le_total (energy q F') E0 with h | h
    · exact hmin _ ⟨F', ⟨hF', h⟩, rfl⟩
    · exact le_trans hF.2 h
  -- independence of the label
  have hle : ∀ k k' F F', IsMinE q m c k F → IsMinE q m c k' F' → energy q F' ≤ energy q F := by
    intro k k' F F' h h'
    obtain ⟨u, v, huv⟩ := hP.2
    set d : GaussianInt := gi k' - gi k with hd
    set y : Z2 := ![(u * d).re, -(u * d).im] with hy
    set w : Z2 := ![(v * d).re, (v * d).im] with hw
    have hgi : ∀ z : Z2, toC z = (gi z : ℂ) := by
      intro z
      apply Complex.ext <;> simp [toC, gi, GaussianInt.toComplex_def]
    have hk' : toC k' = toC (k + mulG m ![y 0, -y 1]) + (starRingEnd ℂ) (toC q) * toC w := by
      have h1 : toC (k + mulG m ![y 0, -y 1]) = toC k + (gi m : ℂ) * ((u * d : GaussianInt) : ℂ) := by
        rw [← hgi]
        have e : ((u * d : GaussianInt) : ℂ) = toC ![(u * d).re, (u * d).im] := by
          rw [hgi]
          congr 1
        rw [e]
        apply Complex.ext <;> simp [toC, mulG, hy] <;> ring
      have h2 : toC w = ((v * d : GaussianInt) : ℂ) := by
        rw [hgi]
        congr 1
      have h3 : (starRingEnd ℂ) (toC q) = ((star (gi q) : GaussianInt) : ℂ) := by
        rw [hgi, GaussianInt.toComplex_star]
      have h4 : (u : ℂ) * (gi m : ℂ) + (v : ℂ) * ((star (gi q) : GaussianInt) : ℂ) = 1 := by
        rw [← map_mul, ← map_mul, ← map_add, huv, map_one]
      have h5 : (d : ℂ) = toC k' - toC k := by
        rw [hd, map_sub, ← hgi, ← hgi]
      rw [h1, h2, h3, map_mul, map_mul]
      linear_combination -(d : ℂ) * h4 - h5
    have ht := htrans k y F h.1
    have hin : InE q m c k' (fun i x => F i (x + y)) := by
      refine ⟨ht.1.per, ht.1.mean_zero, ht.1.sol, fun x => ?_⟩
      have h1 := ht.1.cls x
      have e : L0 q m x + (toC k' - c) / (starRingEnd ℂ) (toC q)
          = L0 q m x + (toC (k + mulG m ![y 0, -y 1]) - c) / (starRingEnd ℂ) (toC q) + toC w := by
        rw [hk']
        field_simp
        ring
      simp only at h1 ⊢
      rw [e]
      obtain ⟨⟨n0, h0⟩, ⟨n1, h1⟩⟩ := h1
      refine ⟨⟨n0 - w 0, ?_⟩, ⟨n1 - w 1, ?_⟩⟩
      · have hw : (toC w).re = (w 0 : ℝ) := rfl
        rw [Complex.add_re, hw, Int.cast_sub, ← h0]
        ring
      · have hw : (toC w).im = (w 1 : ℝ) := rfl
        rw [Complex.add_im, hw, Int.cast_sub, ← h1]
        ring
    exact le_trans (h'.2 _ hin) ht.2.le
  exact ⟨hex, fun k k' F F' h h' => le_antisymm (hle k' k F' F h' h) (hle k k' F F' h h'), htrans⟩

end FinalRotors

#print axioms FinalRotors.minExists_holds
