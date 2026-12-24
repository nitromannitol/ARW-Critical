/-
Survival above `r_h` (l.248): the upper bound is the exit probability of the stopping time, the
lower bound follows the breadth-first exploration to the stopping time and restarts from the
exposed frontier.
-/
import HighDimSeeded.UpperPieces

open MeasureTheory Filter ArwMonotonicity ArwThreshold
open scoped ENNReal Topology

namespace ArwHighDim.Seeded

theorem SurvivalAsmStmt_holds : SurvivalAsmStmt := by
  intro hconcat hfront hbfs hexit hgood hroot lam hlam k h hk hh4 hh ε hε hτ
  have hs0 : 0 < sOf lam := div_pos hlam (by linarith)
  have hs1 : sOf lam < 1 := by
    rw [sOf, div_lt_one (by linarith)]
    linarith
  obtain ⟨hEx, hUpper⟩ := hexit lam hlam k h hk hh4 hh ε hε hτ
  obtain ⟨c, hc, hBad⟩ := hgood lam hlam k h hk hh4 hh ε hε hτ
  have hr := (hroot lam hlam h (by omega)).1
  have hsum : Tendsto (fun d => rh d lam h + ε d) atTop (𝓝 (sOf lam)) := by
    simpa using hr.add hε
  have hmem : ∀ᶠ d in atTop, 0 < d ∧ 0 < ε d ∧ rh d lam h + ε d ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [eventually_gt_atTop 0, hτ, hsum.eventually (Ioo_mem_nhds hs0 hs1)]
      with d hd ht hI
    have htau : 0 < tauOf d := by
      unfold tauOf
      have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    exact ⟨hd, lt_of_lt_of_le (pow_pos htau k) ht, hI.1.le, hI.2.le⟩
  -- the exit probability with a good frontier, divided by `ε`
  set up : ℕ → ℝ := fun d =>
    (marksLaw d lam (rh d lam h + ε d) 1).real {ω | Up k h ω} with hup
  set bad : ℕ → ℝ := fun d =>
    (marksLaw d lam (rh d lam h + ε d) 1).real {ω | Up k h ω ∧ ¬ GoodFrontier k h c ω} with hbad
  have hlow : Tendsto (fun d => up d / ε d * (1 - bad d / up d)) atTop (𝓝 (1 / sOf lam)) := by
    simpa using hEx.mul (hBad.const_sub 1)
  have hpos : ∀ᶠ d in atTop, 0 < up d / ε d :=
    hEx.eventually_const_lt (one_div_pos.2 hs0)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have hη : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ a < (1 - η) * (1 / sOf lam) := by
      have h1 : Tendsto (fun η : ℝ => (1 - η) * (1 / sOf lam)) (𝓝[>] 0) (𝓝 (1 / sOf lam)) := by
        have h2 : Continuous fun η : ℝ => (1 - η) * (1 / sOf lam) := by fun_prop
        have h3 := h2.tendsto 0
        rw [sub_zero, one_mul] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      have h4 : ∀ᶠ η : ℝ in 𝓝[>] 0, η < 1 :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
      obtain ⟨η, ⟨ha', hη1⟩, hη0⟩ :=
        (((h1.eventually_const_lt ha).and h4).and self_mem_nhdsWithin).exists
      exact ⟨η, hη0, hη1.le, ha'⟩
    obtain ⟨η, hη0, hη1, haη⟩ := hη
    filter_upwards [hmem, hpos, (hlow.const_mul (1 - η)).eventually_const_lt haη,
      hfront lam hlam k h hk hh4 hh ε hε hτ c η hc hη0] with d hd hp ha' hF
    obtain ⟨hd0, hε0, hrI⟩ := hd
    have hup0 : up d ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hp
      exact lt_irrefl _ hp
    obtain ⟨σ, N, hσ⟩ := hbfs d lam (rh d lam h + ε d) c k h hd0 hlam hrI
    have hC := hconcat d lam (rh d lam h + ε d) σ N η (Admissible d k h c) hd0 hlam hrI hη1 hF
    have hsplit : up d - bad d
        ≤ (marksLaw d lam (rh d lam h + ε d) 1).real {ω | Up k h ω ∧ GoodFrontier k h c ω} := by
      have hsub : {ω : Marks d | Up k h ω} ⊆ {ω | Up k h ω ∧ GoodFrontier k h c ω} ∪
          {ω | Up k h ω ∧ ¬ GoodFrontier k h c ω} := by
        intro ω hω
        by_cases hg : GoodFrontier k h c ω
        · exact Or.inl ⟨hω, hg⟩
        · exact Or.inr ⟨hω, hg⟩
      have hm : IsProbabilityMeasure (marksLaw d lam (rh d lam h + ε d) 1) := by
        unfold marksLaw
        infer_instance
      have := (measureReal_mono (μ := marksLaw d lam (rh d lam h + ε d) 1) hsub).trans
        (measureReal_union_le _ _)
      simp only [hup, hbad]
      linarith
    have hθ : (1 - η) * (up d - bad d) ≤ theta d lam (rh d lam h + ε d) :=
      le_trans (mul_le_mul_of_nonneg_left (hsplit.trans hσ) (by linarith)) hC
    have hid : up d / ε d * (1 - bad d / up d) = (up d - bad d) / ε d := by
      field_simp
    calc a < (1 - η) * (up d / ε d * (1 - bad d / up d)) := ha'
      _ = (1 - η) * (up d - bad d) / ε d := by rw [hid, mul_div_assoc]
      _ ≤ theta d lam (rh d lam h + ε d) / ε d := by gcongr
  · change 1 / sOf lam < b at hb
    rw [div_lt_iff₀ hs0] at hb
    have hδ : 0 < (b * sOf lam - 1) / 2 := by
      linarith
    filter_upwards [hmem, hUpper _ hδ] with d hd hU
    obtain ⟨_, hε0, _⟩ := hd
    rw [div_lt_iff₀ hε0]
    refine lt_of_le_of_lt hU ?_
    rw [div_lt_iff₀ hs0]
    nlinarith [mul_pos hε0 (sub_pos.2 hb)]

end ArwHighDim.Seeded
