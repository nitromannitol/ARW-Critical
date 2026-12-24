/-
The moments of `∑ b_j M_j`: the second moment is `∑ b_j² m_j`, and the moments of order `p ≥ 2`
are bounded by a constant times the same sum.

Along the reading of the instructions the sum of the squares of the terms is `∑ b_j² u_j`. The
second moment is its mean, and `E u_j = m_j`. For `p ≥ 2` the moment is bounded by the moment of
order `p / 2` of the sum of squares and the `p`th power of the largest weight; both are bounded by
`∑ b_j² m_j`.
-/
import ArwInterface.Centered

open MeasureTheory Filter LatticeProb ArwMonotonicity ArwDensity
open scoped ENNReal Topology

namespace ArwInterface

namespace SignMom

open SignRep (sgn)
open Cent

/-- The moment of order `p` at a fixed first state and fixed additions. -/
lemma fixed_moment (hUL : UncurryLaw) (hSM : SignMean) (hRO : ReadOrder) (hU : UsedSigns)
    {p C : ℝ}
    (hBDG : ∀ (ι α : Type) [Countable ι] [DecidableEq ι] [MeasurableSpace ι]
      [MeasurableSingletonClass ι] [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
      (ν : Measure α) [IsProbabilityMeasure ν] (h : α → ℝ), (∀ a, |h a| ≤ 1) → ∫ a, h a ∂ν = 0 →
      ∀ idx : ℕ → (ι → α) → ι, IsExploration (X := fun _ => α) idx →
        ReadsOnlyRevealed (X := fun _ => α) idx →
      ∀ (w : ℕ → (ι → α) → ℝ) (B : ℝ), (∀ t, Measurable (w t)) → 0 ≤ B → (∀ t ω, |w t ω| ≤ B) →
        Predictable idx w →
      ∀ S : (ι → α) → ℝ,
        (∀ᵐ ω ∂Measure.infinitePi (fun _ : ι => ν),
          Tendsto (fun N => readSum idx h w N ω) atTop (𝓝 (S ω))) →
        ∫⁻ ω, ENNReal.ofReal (|S ω| ^ p) ∂Measure.infinitePi (fun _ : ι => ν)
          ≤ ENNReal.ofReal C *
              (∫⁻ ω, readSq idx h w ω ^ (p / 2) ∂Measure.infinitePi (fun _ : ι => ν)
                + ENNReal.ofReal (B ^ p)))
    {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (b : ℕ → ℝ) (ξ : dom n → Bool) (X : Fin n → dom n)
    (B : ℝ) (hB0 : 0 ≤ B) (hbB : ∀ j ∈ Finset.Icc 1 n, |b j| ≤ B)
    (hMm : Measurable fun ins => Msum n b (ξ, X, ins))
    (hUm : Measurable fun ins => Usum n b (ξ, X, ins)) :
    ∫⁻ ins, ENNReal.ofReal (|Msum n b (ξ, X, ins)| ^ p) ∂insLaw lam
      ≤ ENNReal.ofReal C *
          (∫⁻ ins, ENNReal.ofReal (Usum n b (ξ, X, ins)) ^ (p / 2) ∂insLaw lam
            + ENNReal.ofReal (B ^ p)) := by
  have := Ins.isProbabilityMeasure_instr hlam
  obtain ⟨idx, w, hexp, hro, hwm, hwb, hwp, hae⟩ := reading hRO hU hlam n b ξ X
  have hpres := curry_preserving hUL hlam
  have hmean : ∫ a, sgn a ∂instrLaw 1 lam = 0 := hSM lam hlam
  have hlim : ∀ᵐ ω ∂coordLaw lam,
      Tendsto (fun N => readSum idx sgn w N ω) atTop
        (𝓝 (Msum n b (ξ, X, Function.curry ω))) :=
    hae.mono fun ω h => tendsto_const_nhds.congr' (h.1.mono fun N hN => hN.symm)
  have key := hBDG Coord (Instr 1) (instrLaw 1 lam) sgn SignRep.abs_sgn_le hmean idx hexp hro w B
    hwm hB0 (hwb B hB0 hbB) hwp (fun ω => Msum n b (ξ, X, Function.curry ω)) hlim
  rw [← coordLaw] at key
  have e1 : ∫⁻ ω, ENNReal.ofReal (|Msum n b (ξ, X, Function.curry ω)| ^ p) ∂coordLaw lam
      = ∫⁻ ins, ENNReal.ofReal (|Msum n b (ξ, X, ins)| ^ p) ∂insLaw lam :=
    hpres.lintegral_comp (f := fun ins => ENNReal.ofReal (|Msum n b (ξ, X, ins)| ^ p))
      ((hMm.norm.pow_const p).ennreal_ofReal)
  have e2 : ∫⁻ ω, readSq idx sgn w ω ^ (p / 2) ∂coordLaw lam
      = ∫⁻ ins, ENNReal.ofReal (Usum n b (ξ, X, ins)) ^ (p / 2) ∂insLaw lam := by
    rw [← hpres.lintegral_comp (hUm.ennreal_ofReal.pow_const (p / 2))]
    refine lintegral_congr_ae (hae.mono fun ω h => ?_)
    change readSq idx sgn w ω ^ (p / 2)
      = ENNReal.ofReal (Usum n b (ξ, X, Function.curry ω)) ^ (p / 2)
    rw [h.2]
  rw [e1, e2] at key
  exact key

/-- `n s_j ≤ 2 m_j`. -/
lemma n_mul_s_le (n j : ℕ) (hj : j ∈ Finset.Icc 1 n) : (n : ℝ) * s n j ≤ 2 * m n j := by
  rw [Finset.mem_Icc] at hj
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
  have h2 : (j : ℝ) ≤ n := by exact_mod_cast hj.2
  unfold s m
  rcases le_total (j : ℝ) ((n : ℝ) + 1 - j) with h | h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith

lemma one_le_m (n j : ℕ) (hj : j ∈ Finset.Icc 1 n) : 1 ≤ m n j := by
  rw [Finset.mem_Icc] at hj
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
  have h2 : (j : ℝ) ≤ n := by exact_mod_cast hj.2
  unfold m
  nlinarith

end SignMom

open Cent SignMom in
/-- The model has F5. -/
theorem SignMomentsPiece_holds : SignMomentsPiece := by
  intro hF hFM hUL hSM hRO _ hU lam hlam hB hMU hC
  have hint : ∀ n, ∀ j ∈ Finset.Icc 1 n,
      Integrable (fun ω => (modelU n j ω : ℝ)) (sampleLaw lam n) :=
    fun n j hj => ((hC n).1 j hj).1
  have hmeanU : ∀ n, ∀ j ∈ Finset.Icc 1 n,
      ∫ ω, (modelU n j ω : ℝ) ∂sampleLaw lam n = m n j :=
    fun n j hj => ((hC n).1 j hj).2.1
  have hV0 : ∀ (n : ℕ) (b : ℕ → ℝ), 0 ≤ ∑ j ∈ Finset.Icc 1 n, b j ^ 2 * m n j :=
    fun n b => Finset.sum_nonneg fun j hj =>
      mul_nonneg (sq_nonneg _) (zero_le_one.trans (one_le_m n j hj))
  constructor
  · intro n b
    change Integrable (fun ω => Msum n b ω ^ 2) (sampleLaw lam n) ∧
      ∫ ω, Msum n b ω ^ 2 ∂sampleLaw lam n = ∑ j ∈ Finset.Icc 1 n, b j ^ 2 * m n j
    have h := (second hF hUL hSM hRO hU hlam hB n b (hint n)).2
    have hUi : Integrable (Usum n b) (sampleLaw lam n) :=
      integrable_finsetSum _ fun j hj => (hint n j hj).const_mul _
    have hUmean : ∫ ω, Usum n b ω ∂sampleLaw lam n
        = ∑ j ∈ Finset.Icc 1 n, b j ^ 2 * m n j := by
      unfold Usum
      rw [integral_finsetSum _ fun j hj => (hint n j hj).const_mul _]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [integral_const_mul, hmeanU n j hj]
    have hE : ∫⁻ ω, ENNReal.ofReal (Msum n b ω ^ 2) ∂sampleLaw lam n
        = ENNReal.ofReal (∑ j ∈ Finset.Icc 1 n, b j ^ 2 * m n j) := by
      rw [h, ← ofReal_integral_eq_lintegral_ofReal hUi (ae_of_all _ (Usum_nonneg n b)), hUmean]
    have hsm : AEStronglyMeasurable (fun ω => Msum n b ω ^ 2) (sampleLaw lam n) :=
      ((measurable_Msum hB n b).pow_const 2).aestronglyMeasurable
    have h0 : 0 ≤ᵐ[sampleLaw lam n] fun ω => Msum n b ω ^ 2 :=
      ae_of_all _ fun ω => sq_nonneg _
    refine ⟨(lintegral_ofReal_ne_top_iff_integrable hsm h0).1
      (by rw [hE]; exact ENNReal.ofReal_ne_top), ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae h0 hsm, hE, ENNReal.toReal_ofReal (hV0 n b)]
  · intro p hp
    obtain ⟨C₁, hC₁, hBDG⟩ := hFM p hp
    obtain ⟨C₂, hC₂⟩ := hMU (p / 2) (by linarith)
    set K : ℝ := max C₂ 0 with hK
    have hK0 : 0 ≤ K := le_max_right _ _
    have hp0 : 0 < p := by linarith
    have hA0 : 0 ≤ C₁ * ((2 * K) ^ (p / 2) + 1) :=
      mul_nonneg hC₁.le (add_nonneg (Real.rpow_nonneg (by positivity) _) zero_le_one)
    refine ⟨(C₁ * ((2 * K) ^ (p / 2) + 1)) ^ p⁻¹, fun n b => ?_⟩
    set V : ℝ := ∑ j ∈ Finset.Icc 1 n, b j ^ 2 * m n j with hV
    have hV' : 0 ≤ V := hV0 n b
    set B : ℝ := Real.sqrt V with hBdef
    have hB0 : 0 ≤ B := Real.sqrt_nonneg _
    have hbB : ∀ j ∈ Finset.Icc 1 n, |b j| ≤ B := by
      intro j hj
      refine Real.abs_le_sqrt ?_
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => b j ^ 2 * m n j)
        (fun i hi => mul_nonneg (sq_nonneg _) (zero_le_one.trans (one_le_m n i hi))) hj)
      exact le_mul_of_one_le_right (sq_nonneg _) (one_le_m n j hj)
    change MemLp (Msum n b) (ENNReal.ofReal p) (sampleLaw lam n) ∧
      eLpNorm (Msum n b) (ENNReal.ofReal p) (sampleLaw lam n)
        ≤ ENNReal.ofReal ((C₁ * ((2 * K) ^ (p / 2) + 1)) ^ p⁻¹ * B)
    obtain ⟨-, -, -, hz⟩ := probs hlam n
    have hMm := measurable_Msum hB n b
    have hUm := measurable_Usum hB n b
    -- the moment of order `p / 2` of the sum of squares
    have hp2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / 2) := ENNReal.one_le_ofReal.2 (by linarith)
    have hp20 : ENNReal.ofReal (p / 2) ≠ 0 := (zero_lt_one.trans_le hp2).ne'
    have hsq : eLpNorm (Usum n b) (ENNReal.ofReal (p / 2)) (sampleLaw lam n)
        ≤ ENNReal.ofReal (2 * K * V) := by
      have e : Usum n b = ∑ j ∈ Finset.Icc 1 n, (b j ^ 2) • fun ω => (modelU n j ω : ℝ) := by
        funext ω
        rw [Finset.sum_apply]
        rfl
      have hum : ∀ j, Measurable fun ω : Sample n => (modelU n j ω : ℝ) := fun j => by
        have hu : Measurable (modelU n j) := ((hB n).2.1 j).1
        exact (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hu
      rw [e]
      refine (eLpNorm_sum_le hp2).trans ?_
      have hterm : ∀ j ∈ Finset.Icc 1 n,
          eLpNorm ((b j ^ 2) • fun ω => (modelU n j ω : ℝ)) (ENNReal.ofReal (p / 2))
              (sampleLaw lam n)
            ≤ ENNReal.ofReal (2 * K * (b j ^ 2 * m n j)) := by
        intro j hj
        have hu : eLpNorm (fun ω => (modelU n j ω : ℝ)) (ENNReal.ofReal (p / 2))
            (sampleLaw lam n) ≤ ENNReal.ofReal (C₂ * n * s n j) := (hC₂ n j hj).2
        have hs : 0 ≤ (n : ℝ) * s n j := by
          refine mul_nonneg (Nat.cast_nonneg _) (le_min (Nat.cast_nonneg _) ?_)
          have : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hj).2
          linarith
        have h2 : C₂ * n * s n j ≤ 2 * K * m n j := by
          calc C₂ * n * s n j = C₂ * (n * s n j) := by ring
            _ ≤ K * (n * s n j) := mul_le_mul_of_nonneg_right (le_max_left _ _) hs
            _ ≤ K * (2 * m n j) := mul_le_mul_of_nonneg_left (n_mul_s_le n j hj) hK0
            _ = 2 * K * m n j := by ring
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (sq_nonneg _)]
        refine (mul_le_mul_right (hu.trans (ENNReal.ofReal_le_ofReal h2)) _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        ring
      refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_sum_of_nonneg fun j hj => mul_nonneg (mul_nonneg zero_le_two hK0)
        (mul_nonneg (sq_nonneg _) (zero_le_one.trans (one_le_m n j hj))), hV, Finset.mul_sum]
    have hsqint : ∫⁻ ω, ENNReal.ofReal (Usum n b ω) ^ (p / 2) ∂sampleLaw lam n
        ≤ ENNReal.ofReal (2 * K * V) ^ (p / 2) := by
      have h := ENNReal.rpow_le_rpow hsq (by linarith : (0 : ℝ) ≤ p / 2)
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp20 ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ p / 2), ← ENNReal.rpow_mul,
        one_div_mul_cancel (by positivity : p / 2 ≠ 0), ENNReal.rpow_one] at h
      refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h
      rw [Real.enorm_eq_ofReal (Usum_nonneg n b ω)]
      exact hUm.aestronglyMeasurable
    -- the moment of order `p` of the sum
    have hmom : ∫⁻ ω, ENNReal.ofReal (|Msum n b ω| ^ p) ∂sampleLaw lam n
        ≤ ENNReal.ofReal (C₁ * ((2 * K) ^ (p / 2) + 1) * V ^ (p / 2)) := by
      have hMp : Measurable fun ω => ENNReal.ofReal (|Msum n b ω| ^ p) :=
        (hMm.norm.pow_const p).ennreal_ofReal
      have hUp : Measurable fun ω => ENNReal.ofReal (Usum n b ω) ^ (p / 2) :=
        hUm.ennreal_ofReal.pow_const (p / 2)
      have hz' : ∀ z : (dom n → Bool) × (Fin n → dom n),
          ∫⁻ ins, ENNReal.ofReal (|Msum n b (z.1, z.2, ins)| ^ p) ∂insLaw lam
            ≤ ENNReal.ofReal C₁ *
              (∫⁻ ins, ENNReal.ofReal (Usum n b (z.1, z.2, ins)) ^ (p / 2) ∂insLaw lam
                + ENNReal.ofReal (B ^ p)) := fun z =>
        fixed_moment hUL hSM hRO hU hBDG hlam n b z.1 z.2 B hB0 hbB
          (hMm.comp (measurable_prodMk_left.comp measurable_prodMk_left))
          (hUm.comp (measurable_prodMk_left.comp measurable_prodMk_left))
      rw [lintegral_sample hlam n _ hMp]
      refine (lintegral_mono hz').trans ?_
      rw [lintegral_const_mul _ (measurable_of_finite _),
        lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
        ← lintegral_sample hlam n _ hUp]
      refine (mul_le_mul_right (add_le_add hsqint le_rfl) _).trans (le_of_eq ?_)
      have hBp : B ^ p = V ^ (p / 2) := by
        rw [hBdef, Real.sqrt_eq_rpow, ← Real.rpow_mul hV']
        congr 1
        ring
      have h2K : 0 ≤ 2 * K := by positivity
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg h2K hV') (by linarith), hBp,
        ← ENNReal.ofReal_add (Real.rpow_nonneg (mul_nonneg h2K hV') _)
          (Real.rpow_nonneg hV' _), ← ENNReal.ofReal_mul hC₁.le, Real.mul_rpow h2K hV']
      congr 1
      ring
    have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
    have hnorm : eLpNorm (Msum n b) (ENNReal.ofReal p) (sampleLaw lam n)
        ≤ ENNReal.ofReal ((C₁ * ((2 * K) ^ (p / 2) + 1)) ^ p⁻¹ * B) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hp0.le]
      have e : ∫⁻ ω, ‖Msum n b ω‖ₑ ^ p ∂sampleLaw lam n
          = ∫⁻ ω, ENNReal.ofReal (|Msum n b ω| ^ p) ∂sampleLaw lam n := by
        refine lintegral_congr fun ω => ?_
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      rw [e]
      refine (ENNReal.rpow_le_rpow hmom (by positivity)).trans (le_of_eq ?_)
      rw [one_div, ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg hA0 (Real.rpow_nonneg hV' _)) (inv_nonneg.2 hp0.le),
        Real.mul_rpow hA0 (Real.rpow_nonneg hV' _), ← Real.rpow_mul hV', hBdef,
        Real.sqrt_eq_rpow]
      congr 3
      field_simp
      exact hMm.aestronglyMeasurable
    exact ⟨hnorm.trans_lt ENNReal.ofReal_lt_top, hnorm⟩

end ArwInterface
