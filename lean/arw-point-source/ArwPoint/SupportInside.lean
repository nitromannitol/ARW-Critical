/-
The lattice points over a compact subset of the limit box lie deep inside the domains: a compact set
inside an open box keeps a positive distance from its faces, and the faces converge.
-/
import ArwPoint.PiecesB

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

/-- A coordinate of a point of a compact set stays a fixed distance inside an open interval of
extended reals which contains the coordinate of every point of the set. -/
private lemma coord_margin {d : ℕ} {K : Set (E d)} (hK : IsCompact K) (hne : K.Nonempty)
    (i : Fin d) {lo hi : EReal} (h : ∀ x ∈ K, lo < ((x i : ℝ) : EReal) ∧ ((x i : ℝ) : EReal) < hi) :
    ∃ s a b t : ℝ, lo < (s : EReal) ∧ s < a ∧ b < t ∧ (t : EReal) < hi ∧
      ∀ x ∈ K, a ≤ x i ∧ x i ≤ b := by
  have hcont : ContinuousOn (fun x : E d => x i) K := by fun_prop
  obtain ⟨u, hu, humin⟩ := hK.exists_isMinOn hne hcont
  obtain ⟨v, hv, hvmax⟩ := hK.exists_isMaxOn hne hcont
  obtain ⟨s, hs, hsu⟩ := EReal.exists_between_coe_real (h u hu).1
  obtain ⟨t, hvt, ht⟩ := EReal.exists_between_coe_real (h v hv).2
  exact ⟨s, u i, v i, t, hs, EReal.coe_lt_coe_iff.1 hsu, EReal.coe_lt_coe_iff.1 hvt, ht,
    fun x hx => ⟨humin hx, hvmax hx⟩⟩

/-- The points over `K` are at distance two from the faces of the cube `(-A R, A R)^d`. -/
private lemma eventually_mem_nbox {d : ℕ} {A : ℝ} {R : ℕ → ℕ}
    (hR : Tendsto R atTop atTop) {K : Set (E d)} (hK : IsCompact K) (hne : K.Nonempty)
    (hsub : K ⊆ openCube d A) :
    ∀ᶠ k in atTop, ∀ y : Site d, scaled (R k) y ∈ K →
      y ∈ nbox (0 : Site d) (⌈A * R k⌉₊ - 2) := by
  have hRr : Tendsto (fun k => (R k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hR
  have hi : ∀ i : Fin d, ∀ᶠ k in atTop, ∀ y : Site d, scaled (R k) y ∈ K →
      (y i).natAbs ≤ ⌈A * R k⌉₊ - 2 := by
    intro i
    have hcont : ContinuousOn (fun x : E d => |x i|) K := by fun_prop
    obtain ⟨u, hu, humax⟩ := hK.exists_isMaxOn hne hcont
    have hgap : 0 < A - |u i| := sub_pos.2 (hsub hu i)
    filter_upwards [hRr.eventually_ge_atTop (2 / (A - |u i|)), hRr.eventually_gt_atTop 0]
      with k hk hk0 y hy
    have h1 : |(y i : ℝ) / R k| ≤ |u i| := humax hy
    rw [abs_div, Nat.abs_cast, div_le_iff₀ hk0] at h1
    have h2 : 2 ≤ (A - |u i|) * R k := by
      rw [div_le_iff₀ hgap] at hk
      linarith
    have h3 : (((y i).natAbs + 2 : ℕ) : ℝ) ≤ (⌈A * R k⌉₊ : ℝ) := by
      refine le_trans ?_ (Nat.le_ceil _)
      push_cast [Nat.cast_natAbs]
      nlinarith
    have := Nat.cast_le.1 h3
    omega
  filter_upwards [eventually_all.2 hi] with k hk y hy
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have := hk i y hy
  simp only [Pi.zero_apply]
  omega

theorem SupportInside_holds : SupportInside := by
  intro d A _ W R lo hi hR hfaces K hK hsub
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun _ _ hy => absurd hy (Set.notMem_empty _)
  have hbox := eventually_mem_nbox hR hK hne (hsub.trans Set.inter_subset_left)
  rcases hfaces with ⟨hW, -, -⟩ | ⟨z, n, hW, hlim⟩
  · filter_upwards [hbox] with k hk y hy
    exact ⟨hk y hy, by simp [hW], by simp [hW]⟩
  have hRr : Tendsto (fun k => (R k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hR
  have hin : ∀ i : Fin d, ∀ᶠ k in atTop, ∀ y : Site d, scaled (R k) y ∈ K →
      z k i + 2 ≤ y i ∧ y i + 2 < z k i + n k := by
    intro i
    obtain ⟨s, a, b, t, hs, hsa, hbt, ht, hab⟩ :=
      coord_margin hK hne i (fun x hx => (hsub hx).2 i)
    filter_upwards [(hlim i).1.eventually_lt_const hs, (hlim i).2.eventually_const_lt ht,
      hRr.eventually_ge_atTop (2 / (a - s)), hRr.eventually_ge_atTop (3 / (t - b)),
      hRr.eventually_gt_atTop 0] with k h1 h2 h3 h4 hk0 y hy
    rw [EReal.coe_lt_coe_iff, div_lt_iff₀ hk0] at h1
    rw [EReal.coe_lt_coe_iff, lt_div_iff₀ hk0] at h2
    rw [div_le_iff₀ (sub_pos.2 hsa)] at h3
    rw [div_le_iff₀ (sub_pos.2 hbt)] at h4
    have hy1 : a ≤ (y i : ℝ) / R k := (hab _ hy).1
    have hy2 : (y i : ℝ) / R k ≤ b := (hab _ hy).2
    rw [le_div_iff₀ hk0] at hy1
    rw [div_le_iff₀ hk0] at hy2
    constructor
    · have : ((z k i + 2 : ℤ) : ℝ) ≤ (y i : ℝ) := by
        push_cast
        nlinarith
      exact_mod_cast this
    · have : ((y i + 2 : ℤ) : ℝ) < ((z k i + n k : ℤ) : ℝ) := by
        push_cast
        nlinarith
      exact_mod_cast this
  filter_upwards [hbox, eventually_all.2 hin] with k hk hki y hy
  have hmem : ∀ w : Site d, (∀ i, z k i ≤ w i ∧ w i < z k i + n k) → w ∈ W k := by
    intro w hw
    rw [(hW k).2, Finset.mem_coe]
    refine Finset.mem_map.2 ⟨w - z k, Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_,
      sub_add_cancel _ _⟩
    have := hw i
    simp only [Pi.sub_apply]
    omega
  refine ⟨hk y hy, hmem y fun i => ?_, fun e => hmem _ fun i => ?_⟩
  · have := hki i y hy
    omega
  · have := hki i y hy
    have hstep : y i - 1 ≤ nbr y e i ∧ nbr y e i ≤ y i + 1 := by
      unfold nbr
      rcases eq_or_ne i e.1 with rfl | h
      · rw [Function.update_self]
        split_ifs <;> omega
      · rw [Function.update_of_ne h]
        omega
    omega

end ArwPoint
