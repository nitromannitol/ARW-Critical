/-
Pulses at half of the dyadic ranges. A contact length is real, so a rational length near it is
taken at which `dz` is still at least half of `q`; the nonzero statement gives a pulse at a
rational length within a constant factor of that one.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Lengths.Statements

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Lengths

/-- A rational length near a contact length, with `dz` at least half of `q`. -/
private lemma PulsesPiece_rat {dz q : ℝ → ℝ} (hdz : ContinuousOn dz (Ioi 0))
    (hq : UnitFn dz q) {s : ℝ} (hs : 0 < s) (hcon : dz s = q s) :
    ∃ r : ℚ, s / 2 ≤ r ∧ (r : ℝ) ≤ 2 * s ∧ q r / 2 ≤ dz r := by
  have hg : ContinuousAt (fun t => dz t - q t / 2) s :=
    (hdz.continuousAt (Ioi_mem_nhds hs)).sub
      ((hq.cont.continuousAt (Ioi_mem_nhds hs)).div_const 2)
  have h0 : 0 < dz s - q s / 2 := by
    rw [hcon]
    linarith [hq.pos s hs]
  have hU : {t | 0 < dz t - q t / 2} ∩ Ioo (s / 2) (2 * s) ∈ 𝓝 s :=
    inter_mem (hg.eventually (Ioi_mem_nhds h0)) (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨r, hr1, hr2⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds hU
  rw [mem_ofPred_eq] at hr1
  exact ⟨r, hr2.1.le, hr2.2.le, by linarith⟩

theorem PulsesPiece_holds (𝓜 : Set Model) : PulsesPiece 𝓜 := by
  intro hUF hN hD hFr lam ε S hrec φ hφ Ω _ P _ F G R hfam dz hdz
  have hq : UnitFn dz (qOf dz) := hUF dz hdz.cont hdz.nonneg hdz.one hdz.le_sqrt
  obtain ⟨C, c, hC, hc, hnz⟩ := hN lam ε S hrec φ hφ Ω P F G R hfam dz hdz
  obtain ⟨C₁, hC₁, J₀, hJ⟩ :=
    hFr dz (qOf dz) hq (hD lam ε S hrec φ hφ Ω P F G R hfam dz hdz)
  have hC0 : 0 < C := one_pos.trans_le hC
  have hC₁0 : 0 < C₁ := one_pos.trans_le hC₁
  have hCC : C ≤ 2 * C₁ * C := le_mul_of_one_le_left hC0.le (by linarith)
  have hL : 1 < 2 * C₁ * C := by
    have : 1 ≤ C₁ * C := one_le_mul_of_one_le_of_one_le hC₁ hC
    linarith
  refine ⟨2 * C₁ * C, c, c, hL, hc, hc, J₀, fun J hJJ => ?_⟩
  obtain ⟨K, hK, hcard, hcontact⟩ := hJ J hJJ
  refine ⟨K, hK, hcard, fun j hj => ?_⟩
  obtain ⟨s, hs, hcon, hlow, hup⟩ := hcontact j hj
  obtain ⟨s', h1, h2, h3⟩ := PulsesPiece_rat hdz.cont hq hs hcon
  have hs'R : (0 : ℝ) < s' := (half_pos hs).trans_le h1
  have hs' : 0 < s' := by exact_mod_cast hs'R
  obtain ⟨⟨r, u, v, hr1, hr2, huv, habs, hpulse⟩, -⟩ := hnz s' hs' h3
  have hrR : (0 : ℝ) < r := (div_pos hs'R hC0).trans_le hr1
  refine ⟨r, u, v, by exact_mod_cast hrR, ?_, ?_, huv, habs.trans hCC, hpulse⟩
  · have h4 : (2 : ℝ) ^ (-(j : ℤ)) ≤ s * C₁ := (div_le_iff₀ hC₁0).1 hlow
    have h5 : (s' : ℝ) ≤ r * C := (div_le_iff₀ hC0).1 hr1
    have h6 : s ≤ 2 * (r * C) := by linarith
    rw [div_le_iff₀ (one_pos.trans hL)]
    refine h4.trans ((mul_le_mul_of_nonneg_right h6 hC₁0.le).trans_eq ?_)
    ring
  · have h4 : (s' : ℝ) ≤ 2 * (C₁ * (2 : ℝ) ^ (-(j : ℤ))) := by linarith
    refine hr2.trans ((mul_le_mul_of_nonneg_left h4 hC0.le).trans_eq ?_)
    ring

end ArwHyper.Lengths
