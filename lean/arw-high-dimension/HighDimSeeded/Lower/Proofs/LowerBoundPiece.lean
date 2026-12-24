/-
Lower half of the seeded theorem: the lower bound on the critical density from the
susceptibility bound for one arrival at the origin (o.480).
-/
import HighDimSeeded.Lower.Pieces2

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology

namespace ArwHighDim.Seeded.Lower

theorem LowerBoundPiece_holds : LowerBoundPiece := by
  intro hsus hseed hmono hrh hsurv lam hlam q h hq hqh
  obtain ⟨C, d₀, hS⟩ := hsus lam hlam q h hq hqh
  obtain ⟨c, hc0, hc1, _, hexp⟩ := hrh lam hlam
  obtain ⟨Ce, de, he⟩ := hexp 1 h le_rfl (by omega) (by omega)
  obtain ⟨Cs, ds, hes⟩ := hexp 1 6000 le_rfl (by norm_num) (by norm_num)
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by positivity)]
    linarith
  have hu : uOf lam = 1 - sOf lam := rfl
  have hu0 : 0 < uOf lam := by rw [hu]; linarith
  have hsu : 0 < sOf lam * uOf lam := mul_pos hs0 hu0
  have hsu1 : sOf lam * uOf lam ≤ uOf lam := by
    have := mul_le_mul_of_nonneg_right hs1.le hu0.le
    linarith
  have htau : Tendsto tauOf atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).congr fun d => ?_
    unfold tauOf
    rw [div_div]
  have small : ∀ K b : ℝ, 0 < b → ∀ᶠ d in atTop, K * tauOf d ≤ b := by
    intro K b hb
    have h0 : Tendsto (fun d => K * tauOf d) atTop (𝓝 0) := by simpa using htau.const_mul K
    exact h0.eventually (Iic_mem_nhds hb)
  have hτpos : ∀ᶠ d in atTop, 0 < tauOf d := by
    filter_upwards [eventually_ge_atTop 1] with d hd
    have : (0 : ℝ) < d := by exact_mod_cast hd
    unfold tauOf
    positivity
  -- survival at some density
  have hsome : ∀ᶠ d in atTop, 0 < theta d lam (rh d lam 6000 + tauOf d) := by
    have h3 : ∀ᶠ d in atTop, tauOf d ^ 3 ≤ tauOf d := by
      filter_upwards [hτpos, small 1 1 one_pos] with d h1 h2
      exact pow_le_of_le_one h1.le (by linarith) (by norm_num)
    have h4 := hsurv lam hlam 3 6000 le_rfl (by norm_num) (by norm_num) tauOf htau h3
    filter_upwards [h4.eventually (lt_mem_nhds (one_div_pos.2 hs0)), hτpos] with d h1 h2
    exact (div_pos_iff_of_pos_right h2).1 h1
  refine ⟨max C 0, eventually_atTop.1 ?_⟩
  filter_upwards [eventually_ge_atTop d₀, eventually_ge_atTop de, eventually_ge_atTop ds,
    eventually_ge_atTop 1, hτpos, hsome, small 1 1 one_pos,
    small Ce (1 / 4) (by norm_num), small (max C 0) (1 / 4) (by norm_num),
    small Cs 1 one_pos, small 4 (sOf lam) hs0, small 4 (uOf lam) hu0]
    with d hd₀ hde hds hd1 hτ0 hθ hτ1 hCe hC hCs hτs hτu
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = tauOf d := ⟨_, rfl⟩
  rw [← hτ] at hτ0 hθ hτ1 hCe hC hCs hτs hτu ⊢
  have hq2 : τ ^ q ≤ τ * τ := by
    rw [← sq]
    exact pow_le_pow_of_le_one hτ0.le (by linarith) (by omega)
  have hCq : max C 0 * τ ^ q ≤ τ / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hq2 (le_max_right C 0)
    have h2 := mul_le_mul_of_nonneg_right hC hτ0.le
    linarith
  have hCq0 : 0 ≤ max C 0 * τ ^ q := mul_nonneg (le_max_right C 0) (pow_nonneg hτ0.le _)
  have hsuτ : sOf lam * uOf lam * τ ≤ uOf lam * τ := mul_le_mul_of_nonneg_right hsu1 hτ0.le
  have hsuτ0 : 0 ≤ sOf lam * uOf lam * τ := mul_nonneg hsu.le hτ0.le
  have huτ : uOf lam * τ ≤ τ := by
    have := mul_le_mul_of_nonneg_right (show uOf lam ≤ 1 by rw [hu]; linarith) hτ0.le
    linarith
  -- the two expansions of `r_h`
  have happ : |rh d lam h - (sOf lam + sOf lam * uOf lam * τ)| ≤ τ / 4 := by
    have h1 := he d hde
    rw [← hτ] at h1
    have h2 : |rh d lam h - (sOf lam + sOf lam * uOf lam * τ)| ≤ Ce * τ ^ 2 := by
      simpa [Finset.sum_range_succ, hc0, hc1] using h1
    have h3 := mul_le_mul_of_nonneg_right hCe hτ0.le
    rw [sq, ← mul_assoc] at h2
    linarith
  have happ' : |rh d lam 6000 - (sOf lam + sOf lam * uOf lam * τ)| ≤ τ := by
    have h1 := hes d hds
    rw [← hτ] at h1
    have h2 : |rh d lam 6000 - (sOf lam + sOf lam * uOf lam * τ)| ≤ Cs * τ ^ 2 := by
      simpa [Finset.sum_range_succ, hc0, hc1] using h1
    have h3 := mul_le_mul_of_nonneg_right hCs hτ0.le
    rw [sq, ← mul_assoc] at h2
    linarith
  have h1 := abs_le.1 happ
  have h2 := abs_le.1 happ'
  refine le_csInf ⟨rh d lam 6000 + τ, ⟨?_, ?_⟩, hθ⟩ fun ρ hρ => ?_
  · linarith [h2.1]
  · have : 2 * uOf lam * τ ≤ uOf lam := by
      have := mul_le_mul_of_nonneg_left (show 2 * τ ≤ 1 by linarith [hu ▸ hτu]) hu0.le
      linarith
    linarith [h2.2, hu ▸ this, hu ▸ hτu]
  · obtain ⟨hρI, hρθ⟩ := hρ
    by_contra hcon
    have hρlt : ρ < rh d lam h - max C 0 * τ ^ q := not_le.1 hcon
    obtain ⟨r, hr⟩ : ∃ r, r = max ρ (sOf lam - τ) := ⟨_, rfl⟩
    have hrlo : sOf lam - τ ≤ r := hr ▸ le_max_right _ _
    have hrlt : r < rh d lam h - max C 0 * τ ^ q := by
      rw [hr]
      exact max_lt hρlt (by linarith [h1.1])
    have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by linarith, ?_⟩
      rw [hr]
      exact max_le hρI.2 (by linarith)
    have hrθ : 0 < theta d lam r :=
      hρθ.trans_le (hmono d lam (by omega) hlam ρ r hρI hr01 (hr ▸ le_max_left _ _))
    have hrlt' : r < rh d lam h - C * τ ^ q := by
      have := mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hτ0.le q)
      linarith
    have habs : |r - sOf lam| ≤ 2 * τ := abs_le.2 ⟨by linarith, by linarith [h1.2]⟩
    obtain ⟨hmeas, hbound⟩ := hS d hd₀ (Finsupp.single 0 1)
    have hb := hbound r (by rw [← hτ]; exact habs) (by rw [← hτ]; exact hrlt')
    rw [← hτ] at hb
    have hE : ∫⁻ ω, (RA (Finsupp.single (0 : Site d) 1) ω : ℝ≥0∞) ∂law d lam r ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (sub_pos.2 hrlt')).ne'] at hb
      exact ENNReal.ofReal_ne_top (top_le_iff.1 hb)
    have hfin := ae_lt_top ((Measurable.of_discrete (f := fun n : ℕ∞ => (n : ℝ≥0∞))).comp hmeas) hE
    have h0 : law d lam r {ω | R ω = ⊤} = 0 := by
      refine measure_mono_null (fun ω (hω : R ω = ⊤) => ?_) (ae_iff.1 hfin)
      have h3 : RA (Finsupp.single (0 : Site d) 1) ω = ⊤ := top_le_iff.1 (hω ▸ hseed d ω)
      simp [h3]
    have : theta d lam r = 0 := by
      unfold theta
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    linarith

end ArwHighDim.Seeded.Lower

#print axioms ArwHighDim.Seeded.Lower.LowerBoundPiece_holds
