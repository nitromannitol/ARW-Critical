/-
The walk from one particle is almost surely bounded, and its range has bounded moments, uniformly
in the dimension and the density. The marks of the tree read from the walk are independent marks,
and almost surely the range and the number of jumps of the walk are those of this tree, which is
contained in the subcritical tree of the retention bits.
-/
import HighDimSeeded.UpperReturns
import HighDimSeeded.Proofs.ReleaseFin

set_option autoImplicit false

namespace ArwHighDim.Seeded

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold ArwPoint
open scoped ENNReal

theorem WalkFiniteStmt_holds : WalkFiniteStmt := by
  intro sub marks _ range lam hlam p hp0 hp8 m
  obtain ⟨C, hC⟩ := sub lam hlam p hp0 hp8 m
  obtain ⟨C₁, hC₁⟩ := sub lam hlam p hp0 hp8 1
  refine ⟨C, fun d r hd hr => ?_⟩
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  have : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (coin r) := by
    have h : coin01 r = coin r := by
      unfold coin01
      rw [min_eq_left hr.2, max_eq_right hr.1]
    rw [← h]
    infer_instance
  have : IsProbabilityMeasure (lawK d lam r p) := by
    unfold lawK lawKV
    infer_instance
  have : IsProbabilityMeasure (marksLaw d lam r p) := by unfold marksLaw; infer_instance
  obtain ⟨hwm, hmap⟩ := marks d lam r p false hd hlam hr hp
  -- the tree of retention bits is finite, also for the marks read from the walk
  have hret : ∀ᵐ ω ∂marksLaw d lam r p, retN ω < ⊤ := by
    refine ae_lt_top ReleaseFin.measurable_retN (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (show ∫⁻ ω, retN ω ∂marksLaw d lam r p ≤ ENNReal.ofReal C₁ from ?_))
    have := (hC₁ d r ⊤ hd hr).2
    simp only [pow_one] at this
    exact this
  rw [← hmap] at hret
  have h1 := ae_of_ae_map hwm.aemeasurable hret
  -- so almost surely the range is below it and the walk is finite
  have h2 : ∀ᵐ z ∂(lawK d lam r p).prod (marksLaw d lam r p),
      (RK nbr (δ₀ d) z.1 : ℝ≥0∞) ≤ retN (walkMarks false z.1 z.2) ∧
      (RK nbr (δ₀ d) z.1 : ℝ≥0∞) < ⊤ ∧ (JK nbr (δ₀ d) z.1 : ℝ≥0∞) < ⊤ := by
    filter_upwards [h1, range d lam r p false hd hlam hr hp] with z hz hzr
    have hR : newCount false ⊤ (walkMarks false z.1 z.2) = (RK nbr (δ₀ d) z.1 : ℝ≥0∞) := hzr.1
    have hJ : jumpTotal false ⊤ (walkMarks false z.1 z.2) = (JK nbr (δ₀ d) z.1 : ℝ≥0∞) := hzr.2
    have hle := ReleaseFin.newCount_le (walkMarks false z.1 z.2)
    rw [hR] at hle
    refine ⟨hle, hle.trans_lt hz, ?_⟩
    rw [← hJ]
    exact (ReleaseFin.jumpTotal_le _).trans_lt (ENNReal.mul_lt_top (by norm_num) hz)
  have h3 := Measure.ae_ae_of_ae_prod h2
  -- every stack has infinitely many jumps
  have hjumps : ∀ᵐ κ ∂lawK d lam r p, ∀ x, {j | κ.1.2 x j ≠ none}.Infinite := by
    have h : ∀ᵐ s ∂instrMeasure d lam, ∀ x, {j | s x j ≠ none}.Infinite :=
      ae_infinite_jumps (Nat.succ_le_of_lt hd) hlam
    have : IsProbabilityMeasure (instrMeasure d lam) := by
      unfold instrMeasure
      infer_instance
    have h' : ∀ᵐ a ∂(Measure.infinitePi fun _ : Site d => coin r).prod (instrMeasure d lam),
        ∀ x, {j | a.2 x j ≠ none}.Infinite := Measure.quasiMeasurePreserving_snd.ae h
    exact Measure.quasiMeasurePreserving_fst.ae h'
  constructor
  · filter_upwards [h3, hjumps] with κ hκ hinf
    obtain ⟨ω', -, hR, hJ⟩ := hκ.exists
    refine ReleaseFin.walkBounded κ hinf (fun h => ?_) (fun h => ?_)
    · rw [h] at hR
      exact lt_irrefl _ hR
    · rw [h] at hJ
      exact lt_irrefl _ hJ
  · have hm : Measurable fun z : KEnv d × Marks d => retN (walkMarks false z.1 z.2) ^ m :=
      (ReleaseFin.measurable_retN.comp hwm).pow_const m
    have hle : ∀ᵐ κ ∂lawK d lam r p, (RK nbr (δ₀ d) κ : ℝ≥0∞) ^ m
        ≤ ∫⁻ ω', retN (walkMarks false κ ω') ^ m ∂marksLaw d lam r p := by
      filter_upwards [h3] with κ hκ
      calc (RK nbr (δ₀ d) κ : ℝ≥0∞) ^ m
          = ∫⁻ _, (RK nbr (δ₀ d) κ : ℝ≥0∞) ^ m ∂marksLaw d lam r p := by
            rw [lintegral_const, measure_univ, mul_one]
        _ ≤ _ := lintegral_mono_ae (hκ.mono fun ω' h => pow_le_pow_left' h.1 m)
    refine (lintegral_mono_ae hle).trans ?_
    rw [← lintegral_prod _ hm.aemeasurable,
      ← lintegral_map (f := fun ω => retN ω ^ m) (ReleaseFin.measurable_retN.pow_const m) hwm,
      hmap]
    exact (hC d r ⊤ hd hr).2

end ArwHighDim.Seeded
