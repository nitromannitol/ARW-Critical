/-
The tail of the odometer of the stochastic sandpile on a lattice cube: at every site of every cube,
the probability of at least `R0^2` jumps decays exponentially in `R0`, below the critical density.
The proof follows the scales `2^j R0` and takes a union bound over them. It is adapted from the
proof for activated random walk in `lean/arw-spread/Spread/P9.lean`.
-/
import SandpileSpread.Shared
import Spread.P7
import Spread.P8
import ArwDensity.Means

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim SandpilePoint
open scoped NNReal ENNReal Classical

namespace SandpileSpread

/-- Below the critical density, the odometer of a lattice cube has an exponential tail at the
scale `R0^2`, uniformly in the cube and the site. -/
theorem BoxTailPiece_holds : BoxTailPiece := by
  intro hbasic htuple d _ hd hgrow p hp
  have hF := hbasic d
  have := arrowLaw_prob d
  have hprob : IsProbabilityMeasure (arrowMeasure d) := by
    unfold arrowMeasure
    infer_instance
  have hp' : (p : ℝ) < (rhoCS d : ℝ) := by exact_mod_cast hp
  obtain ⟨A, -, c, hc, C, h⟩ := hgrow p hp'.ne 4 (by norm_num)
  obtain ⟨C', c', hc', hsum⟩ := ArwSpread.ScaleSum_holds d (A + 1) c hc
  refine ⟨max C 0 * C', c', hc', fun V hV x R0 hR0 => ?_⟩
  choose B hBm _ hBP hB using h
  let sh : Site d → SStacks d → SStacks d := fun z ω => (shiftCfg z ω.1, shiftCfg z ω.2)
  have hshift : ∀ z : Site d, MeasurePreserving (sh z) (sLaw d p) (sLaw d p) := fun z =>
    (translate_preserving (ProbabilityTheory.poissonMeasure p) z).prod (hF.law_shift z)
  -- the bad event at scale `2^j R0` around `y`
  let E : ℕ → Site d → Set (SStacks d) := fun j y =>
    sh (x + y) ⁻¹' B (2 ^ j * R0) (Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (pow_ne_zero _ two_ne_zero) (by omega)))
  -- almost surely the odometers of `V` are finite
  have hfin : ∀ᵐ ω ∂sLaw d p, ∀ z, sOdoV d V ω z ≠ ⊤ := by
    rw [ae_all_iff]
    intro z
    have hS : MeasurableSet {ω : SStacks d | sOdoV d V ω z ≠ ⊤} :=
      (hF.meas V z (measurableSet_singleton ⊤)).compl
    refine (Measure.ae_prod_iff_ae_ae hS).2 (Filter.Eventually.of_forall fun h => ?_)
    exact (hF.finite V h).mono fun a ha => ha z
  have hsub : {ω : SStacks d | ((R0 ^ 2 : ℕ) : ℕ∞) ≤ sOdoV d V ω x}
      ≤ᵐ[sLaw d p] ⋃ j : ℕ, ⋃ y ∈ box d ((A + 1) * (2 ^ j * R0)), E j y := by
    filter_upwards [hfin] with ω hω0 hω
    change ((R0 ^ 2 : ℕ) : ℕ∞) ≤ sOdoV d V ω x at hω
    change ω ∈ ⋃ j : ℕ, ⋃ y ∈ box d ((A + 1) * (2 ^ j * R0)), E j y
    let u : Site d → ℕ := fun z => (sOdoV d V ω (z + x)).toNat
    have hu : {z | u z ≠ 0}.Finite := by
      refine (V.finite_toSet.preimage (f := fun z => z + x) (add_left_injective x).injOn).subset ?_
      intro z hz
      by_contra hzV
      exact hz (by simp [u, hF.outside V ω (z + x) (show z + x ∉ V from hzV)])
    have hu0 : R0 ^ 2 ≤ u 0 := by
      have := ENat.toNat_le_toNat hω (hω0 x)
      rw [ENat.toNat_natCast] at this
      simpa [u] using this
    obtain ⟨j, y, hy, hbig, hcap⟩ := ArwSpread.Doubling_holds d u hu A R0 hR0 hu0
    refine Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨y, hy, ?_⟩⟩
    have hR : 1 ≤ 2 ^ j * R0 := Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (pow_ne_zero _ two_ne_zero) (by omega))
    change sh (x + y) ω ∈ B (2 ^ j * R0) hR
    by_contra hnot
    set W := V.image fun w => w - (x + y) with hW
    have htr : ∀ z, sOdoV d W (sh (x + y) ω) z = sOdoV d V ω (z + (x + y)) :=
      fun z => hF.translate (x + y) V ω.1 ω.2 z
    have hfinW : ∀ z, sOdoV d W (sh (x + y) ω) z ≠ ⊤ := fun z => by
      rw [htr]
      exact hω0 _
    have hcap' : ∀ z ∈ nbox (0 : Site d) (A * (2 ^ j * R0) + 1),
        ((sOdoV d W (sh (x + y) ω) z).toNat : ℝ) ≤ 4 * ((2 ^ j * R0 : ℕ) : ℝ) ^ 2 := by
      intro z hz
      have hz' : z + y ∈ nbox y (A * (2 ^ j * R0) + 1) := by
        simp only [nbox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply, zero_sub,
          zero_add, Pi.add_apply] at hz ⊢
        intro i
        have := hz i
        omega
      have h1 : (sOdoV d V ω (z + y + x)).toNat ≤ 4 * (2 ^ j * R0) ^ 2 := hcap _ hz'
      rw [htr, show z + (x + y) = z + y + x by abel]
      exact_mod_cast h1
    have hst := htuple d hd W (isCube_image hV _) (shiftCfg (x + y) ω.1)
      (shiftCfg (x + y) ω.2) hfinW (A * (2 ^ j * R0)) (2 ^ j * R0) 4 hcap'
    refine (hB _ hR _ hnot _ hst ?_).1 hp' rfl
    have hbig' : (2 ^ j * R0) ^ 2 ≤ (sOdoV d V ω (y + x)).toNat := hbig
    change ((2 ^ j * R0 : ℕ) : ℝ) ^ 2 ≤ ((sOdoV d W (sh (x + y) ω) 0).toNat : ℝ)
    rw [htr, zero_add, add_comm x y]
    exact_mod_cast hbig'
  -- the union bound
  have hE : ∀ j y, sLaw d p (E j y)
      ≤ ENNReal.ofReal (max C 0 * Real.exp (-c * ((2 ^ j * R0 : ℕ) : ℝ))) := by
    intro j y
    have hR : 1 ≤ 2 ^ j * R0 := Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (pow_ne_zero _ two_ne_zero) (by omega))
    change sLaw d p (sh (x + y) ⁻¹' B (2 ^ j * R0) hR) ≤ _
    rw [(hshift (x + y)).measure_preimage (hBm _ hR).nullMeasurableSet]
    refine (hBP _ hR).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  let f : ℕ → ℝ := fun j => ((2 * ((A + 1) * (2 ^ j * R0)) + 1 : ℕ) : ℝ) ^ d
    * Real.exp (-c * ((2 ^ j * R0 : ℕ) : ℝ))
  obtain ⟨hs, hle⟩ := hsum R0 hR0
  have hf0 : ∀ j, 0 ≤ max C 0 * f j := fun j =>
    mul_nonneg (le_max_right _ _) (by positivity)
  have hj : ∀ j, sLaw d p (⋃ y ∈ box d ((A + 1) * (2 ^ j * R0)), E j y)
      ≤ ENNReal.ofReal (max C 0 * f j) := by
    intro j
    refine (measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun y _ => hE j y).trans_eq ?_)
    rw [Finset.sum_const, ArwDensity.card_box, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    simp only [f]
    push_cast
    ring
  calc sLaw d p {ω | ((R0 ^ 2 : ℕ) : ℕ∞) ≤ sOdoV d V ω x}
      ≤ sLaw d p (⋃ j : ℕ, ⋃ y ∈ box d ((A + 1) * (2 ^ j * R0)), E j y) :=
        measure_mono_ae hsub
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (max C 0 * f j) :=
        (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hj)
    _ = ENNReal.ofReal (∑' j : ℕ, max C 0 * f j) :=
        (ENNReal.ofReal_tsum_of_nonneg hf0 (hs.mul_left _)).symm
    _ ≤ ENNReal.ofReal (max C 0 * C' * Real.exp (-c' * (R0 : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [tsum_mul_left, mul_assoc]
        exact mul_le_mul_of_nonneg_left hle (le_max_right _ _)

end SandpileSpread
