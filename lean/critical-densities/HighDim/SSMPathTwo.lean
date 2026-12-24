import HighDim.SSMPieces
import HighDim.PathCoeff

/-! The two-edge path of the stochastic sandpile: the families with two slots are the two
two-cycles. -/

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

/-- The probability that `r(1) > k` at one site, under the bits of the sandpile. -/
private theorem pathTwo_pathP (t : ℝ) (k : Fin 5) :
    pathP ssmSite t k = if k.val < 2 then 1 - tilt (1 / 2) t else 0 := by
  have hq := tilt_mem (s := 1 / 2) (by norm_num) (by norm_num) t
  have hm : MeasurableSet {c : ℤ → Bool | (k.val : ℤ) < cycleR c} := by
    have e : {c : ℤ → Bool | (k.val : ℤ) < cycleR c} = pathEv (fun _ b d => pathI k b d) := by
      ext c
      simp [pathEv, pathI, cycleR]
    rw [e]
    exact path_measEv _
  have hpre : (fun (h : Bool) (j : ℤ) => xor h (decide (Odd j))) ⁻¹'
        {c : ℤ → Bool | (k.val : ℤ) < cycleR c} = if k.val < 2 then {false} else ∅ := by
    have h1 : Odd (-1 : ℤ) := by decide
    have h0 : ¬ Odd (0 : ℤ) := by decide
    ext h
    cases h
    · by_cases hk : k.val < 2
      · simp [cycleR, h1, h0, hk]
        omega
      · simp [cycleR, h1, h0, hk]
        omega
    · by_cases hk : k.val < 2 <;> simp [cycleR, h1, h0, hk]
  unfold pathP ssmSite
  rw [Measure.map_apply Measurable.of_discrete hm, hpre]
  by_cases hk : k.val < 2
  · rw [ite_eq_left hk, ite_eq_left hk, coin_toReal hq.1 hq.2]
    simp
  · simp [hk]

private theorem pathTwo_sum (t : ℝ) :
    ∑ k : Fin 5 × Fin 5, pathP ssmSite t k.1 * pathP ssmSite t k.2
      = (2 * (1 - tilt (1 / 2) t)) ^ 2 := by
  have h : ∑ k : Fin 5, pathP ssmSite t k = 2 * (1 - tilt (1 / 2) t) := by
    simp only [pathTwo_pathP, Fin.sum_univ_five]
    norm_num
    ring
  rw [Fintype.sum_prod_type, sq, ← h, Finset.sum_mul_sum]

/-- B11a (l.370-373). The families with two slots on the path are the two 2-cycles. -/
theorem PathTwoSSM_holds : PathTwoSSM := by
  intro t E' hE
  have hres : pathSum t E' 2 = pathA ssmSite t pathE E' 2 4 :=
    Finset.sum_congr rfl fun F _ => path_restrict ssmSite t hE F
  rw [hres]
  set L : Finset (Finset (Spec (Fin 3) 4)) :=
    Finset.univ.image fun k : Fin 5 × Fin 5 => {pathL k.1 k.2} with hL
  set R : Finset (Finset (Spec (Fin 3) 4)) :=
    Finset.univ.image fun k : Fin 5 × Fin 5 => {pathR k.1 k.2} with hR
  set f : Finset (Spec (Fin 3) 4) → ℝ := fun F =>
    if usedEdges F ⊆ E' then cycleCo ssmSite t pathE F else 0 with hf
  have hdis : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro F h1 h2
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp h2
    have h3 := congrArg usedEdges h
    rw [(path_coL ssmSite t k.1 k.2).2.1, (path_coR ssmSite t j.1 j.2).2.1] at h3
    exact absurd h3 (by decide)
  have hmain : pathA ssmSite t pathE E' 2 4 = ∑ F ∈ L ∪ R, f F := by
    unfold pathA
    symm
    refine Finset.sum_subset ?_ ?_
    · intro F hF
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      rcases Finset.mem_union.mp hF with h | h
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
        exact (path_coL ssmSite t k.1 k.2).2.2
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
        exact (path_coR ssmSite t k.1 k.2).2.2
    · intro F hF hnot
      change f F = 0
      by_contra h
      apply hnot
      have h' : cycleCo ssmSite t pathE F ≠ 0 := by
        intro h0
        exact h (by simp only [hf, h0, ite_self])
      rcases path_pairs F (path_nonzero _ t F h').2 (Finset.mem_filter.mp hF).2 with
        ⟨k, k', rfl⟩ | ⟨k, k', rfl⟩
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(k, k'), Finset.mem_univ _, rfl⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(k, k'), Finset.mem_univ _, rfl⟩)
  have hinjL : Set.InjOn (fun k : Fin 5 × Fin 5 => ({pathL k.1 k.2} : Finset (Spec (Fin 3) 4)))
      (Finset.univ : Finset (Fin 5 × Fin 5)) := by
    intro k _ j _ h
    have h1 : pathLs k.1 k.2 = pathLs j.1 j.2 :=
      congrArg Subtype.val (Finset.singleton_injective h)
    have h2 : (0, k.1, 1) ∈ pathLs j.1 j.2 := h1 ▸ by simp [pathLs]
    have h3 : (1, k.2, 0) ∈ pathLs j.1 j.2 := h1 ▸ by simp [pathLs]
    simp [pathLs] at h2 h3
    exact Prod.ext h2 h3
  have hinjR : Set.InjOn (fun k : Fin 5 × Fin 5 => ({pathR k.1 k.2} : Finset (Spec (Fin 3) 4)))
      (Finset.univ : Finset (Fin 5 × Fin 5)) := by
    intro k _ j _ h
    have h1 : pathRs k.1 k.2 = pathRs j.1 j.2 :=
      congrArg Subtype.val (Finset.singleton_injective h)
    have h2 : (1, k.1, 2) ∈ pathRs j.1 j.2 := h1 ▸ by simp [pathRs]
    have h3 : (2, k.2, 1) ∈ pathRs j.1 j.2 := h1 ▸ by simp [pathRs]
    simp [pathRs, Fin.ext_iff] at h2 h3
    exact Prod.ext (Fin.ext h2) (Fin.ext h3)
  rw [hmain, Finset.sum_union hdis, hL, hR, Finset.sum_image hinjL, Finset.sum_image hinjR]
  have hsum : ∀ (c : Prop) [Decidable c], (∑ k : Fin 5 × Fin 5,
      if c then -(pathP ssmSite t k.1 * pathP ssmSite t k.2) else 0)
        = -(2 * (1 - tilt (1 / 2) t)) ^ 2 * (if c then 1 else 0) := by
    intro c _
    split_ifs
    · rw [Finset.sum_neg_distrib, pathTwo_sum, mul_one]
    · simp
  have eL : ∀ k : Fin 5 × Fin 5, f {pathL k.1 k.2} =
      if ({(0, 1), (1, 0)} : Finset (Fin 3 × Fin 3)) ⊆ E'
        then -(pathP ssmSite t k.1 * pathP ssmSite t k.2) else 0 := by
    intro k
    simp only [hf]
    rw [(path_coL ssmSite t k.1 k.2).1, (path_coL ssmSite t k.1 k.2).2.1]
  have eR : ∀ k : Fin 5 × Fin 5, f {pathR k.1 k.2} =
      if ({(1, 2), (2, 1)} : Finset (Fin 3 × Fin 3)) ⊆ E'
        then -(pathP ssmSite t k.1 * pathP ssmSite t k.2) else 0 := by
    intro k
    simp only [hf]
    rw [(path_coR ssmSite t k.1 k.2).1, (path_coR ssmSite t k.1 k.2).2.1]
  simp only [eL, eR]
  rw [hsum, hsum, mul_add]

end ArwHighDim
