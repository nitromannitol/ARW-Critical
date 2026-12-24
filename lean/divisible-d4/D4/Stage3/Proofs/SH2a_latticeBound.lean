/- The lattice pairings against the tests `φ_ε^x`, `0 < ε ≤ 1`, are bounded in `L²`. -/
import D4.Stage3.Pieces
import D4.Proofs.All

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The masses a test puts on finitely many cells sum in absolute value to at most `∫|φ|`. -/
private lemma SH2a_latticeBound_mass (R : ℝ) {φ : E4 → ℝ} (hφ : Integrable φ) (s : Finset Z4) :
    ∑ z ∈ s, |Sandpile.Support.cellMass R φ z| ≤ ∫ w, |φ w| := by
  have hd : (s : Set Z4).PairwiseDisjoint (Sandpile.Support.cell 4 R) := by
    intro a _ b _ hab
    refine Set.disjoint_left.2 fun w ha hb => hab (funext fun i => ?_)
    exact ((Sandpile.Support.mem_cell_iff.1 ha) i).symm.trans
      ((Sandpile.Support.mem_cell_iff.1 hb) i)
  calc ∑ z ∈ s, |Sandpile.Support.cellMass R φ z|
      ≤ ∑ z ∈ s, ∫ w in Sandpile.Support.cell 4 R z, |φ w| :=
        Finset.sum_le_sum fun z _ => abs_integral_le_integral_abs
    _ = ∫ w in ⋃ z ∈ s, Sandpile.Support.cell 4 R z, |φ w| :=
        (integral_biUnion_finset s (fun z _ => Sandpile.Support.measurableSet_cell 4 R z) hd
          fun z _ => hφ.abs.integrableOn).symm
    _ ≤ ∫ w, |φ w| :=
        setIntegral_le_integral hφ.abs (ae_of_all _ fun w => abs_nonneg _)

/-- A finite linear combination of variables with bounded second moments. -/
private lemma SH2a_latticeBound_sum {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (c : ι → ℝ) (Y : ι → Ω → ℝ) {C M : ℝ}
    (hY : ∀ z ∈ s, MemLp (Y z) 2 P ∧ ∫ ω, Y z ω ^ 2 ∂P ≤ C) (hc : ∑ z ∈ s, |c z| ≤ M) :
    MemLp (fun ω => ∑ z ∈ s, Y z ω * c z) 2 P ∧
      ∫ ω, (∑ z ∈ s, Y z ω * c z) ^ 2 ∂P ≤ M ^ 2 * |C| := by
  have hm : MemLp (fun ω => ∑ z ∈ s, Y z ω * c z) 2 P :=
    memLp_finsetSum s fun z hz => (hY z hz).1.mul_const (c z)
  refine ⟨hm, ?_⟩
  have h0 : (0 : ℝ) ≤ ∑ z ∈ s, |c z| := Finset.sum_nonneg fun z _ => abs_nonneg _
  have hM : 0 ≤ M := h0.trans hc
  have hi : ∀ z ∈ s, Integrable (fun ω => |c z| * Y z ω ^ 2) P := fun z hz =>
    (hY z hz).1.integrable_sq.const_mul _
  have hpt : ∀ ω, (∑ z ∈ s, Y z ω * c z) ^ 2 ≤ M * ∑ z ∈ s, |c z| * Y z ω ^ 2 := by
    intro ω
    have hg : ∀ z ∈ s, (0 : ℝ) ≤ |c z| * Y z ω ^ 2 := fun z _ =>
      mul_nonneg (abs_nonneg _) (sq_nonneg _)
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun z _ => abs_nonneg (c z)) hg
      fun z _ => ?_).trans (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg hg))
    rw [← mul_assoc, abs_mul_abs_self]
    exact le_of_eq (by ring)
  calc ∫ ω, (∑ z ∈ s, Y z ω * c z) ^ 2 ∂P
      ≤ ∫ ω, M * ∑ z ∈ s, |c z| * Y z ω ^ 2 ∂P :=
        integral_mono hm.integrable_sq ((integrable_finsetSum s hi).const_mul M) hpt
    _ = M * ∑ z ∈ s, |c z| * ∫ ω, Y z ω ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum s hi]
        simp only [integral_const_mul]
    _ ≤ M * ∑ z ∈ s, |c z| * |C| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz =>
          mul_le_mul_of_nonneg_left ((hY z hz).2.trans (le_abs_self C)) (abs_nonneg _)) hM
    _ ≤ M * (M * |C|) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (abs_nonneg C)) hM
    _ = M ^ 2 * |C| := by ring

theorem SH2a_latticeBound_holds : SH2a_latticeBound := by
  intro χ hχ T hT φ hφ x
  obtain ⟨M, hM⟩ := (IsCompact.isBounded hφ.2.1).exists_norm_le
  set R : ℝ := ‖x‖ + |M| with hRdef
  have hR : 0 ≤ R := add_nonneg (norm_nonneg _) (abs_nonneg _)
  obtain ⟨C, hC⟩ := L03_moments_proved χ hχ T (2 * R + 2) hT (by linarith)
  refine ⟨(∫ w, |φ w|) ^ 2 * |C|, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with N hN hN1
  intro ε hε hε1 Ω _ P _ h Fl hin
  have hN0 : 0 ≤ N := le_trans zero_le_one hN1
  set s : Finset Z4 := Fintype.piFinset fun _ => Finset.Icc (-⌈N * R⌉) ⌈N * R⌉ with hs
  have hψ : Integrable (shrink ε x φ) :=
    (isTestFn_shrink hφ hε x).1.continuous.integrable_of_hasCompactSupport
      (isTestFn_shrink hφ hε x).2.1
  have hcells : ∀ z : E4, shrink ε x φ z ≠ 0 → (fun i => ⌊N * z i⌋) ∈ s := by
    intro z hz
    have hw : ‖ε⁻¹ • (z - x)‖ ≤ M :=
      hM _ (subset_tsupport φ (right_ne_zero_of_mul hz))
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_le_iff₀ hε] at hw
    have hzx : ‖z - x‖ ≤ |M| := by
      refine hw.trans ((mul_le_mul_of_nonneg_left (le_abs_self M) hε.le).trans ?_)
      exact mul_le_of_le_one_left (abs_nonneg M) hε1
    have hzR : ‖z‖ ≤ R := by
      linarith [norm_le_norm_add_norm_sub' z x]
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h1 : |N * z i| ≤ N * R := by
      rw [abs_mul, abs_of_nonneg hN0]
      exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le z i).trans hzR) hN0
    have h2 := abs_le.1 h1
    constructor
    · rw [Int.le_floor, Int.cast_neg]
      exact (neg_le_neg (Int.le_ceil _)).trans h2.1
    · exact (Int.floor_mono h2.2).trans (Int.floor_le_ceil _)
  have hsite : ∀ z ∈ s, ‖toE z‖ ≤ (2 * R + 2) * N := by
    intro z hz
    have hK : (⌈N * R⌉ : ℝ) ≤ N * R + 1 := (Int.ceil_lt_add_one _).le
    have hK0 : (0 : ℝ) ≤ N * R + 1 := by
      have := mul_nonneg hN0 hR
      linarith
    have hi : ∀ i, (z i : ℝ) ^ 2 ≤ (N * R + 1) ^ 2 := by
      intro i
      have h := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hz i)
      have h1 : (-⌈N * R⌉ : ℝ) ≤ (z i : ℝ) := by exact_mod_cast h.1
      have h2 : (z i : ℝ) ≤ (⌈N * R⌉ : ℝ) := by exact_mod_cast h.2
      exact sq_le_sq' (by linarith) (h2.trans hK)
    have hsq : ‖toE z‖ ^ 2 ≤ (2 * (N * R + 1)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have := (sq_le_sq₀ (norm_nonneg _) (by linarith)).1 hsq
    nlinarith [this, hN1]
  have hsum : ∀ ω, latticePairing N (fun z =>
      Sval (YN χ N h Fl ω) ⌊T * N ^ 2⌋₊ z - mlat (Vsc χ N)) (shrink ε x φ) =
      ∑ z ∈ s, (Sval (YN χ N h Fl ω) ⌊T * N ^ 2⌋₊ z - mlat (Vsc χ N)) *
        Sandpile.Support.cellMass N (shrink ε x φ) z := fun ω =>
    Sandpile.Support.latticePairing_eq_sum N _ _ hψ s hcells
  have hmain := SH2a_latticeBound_sum (P := P) s (Sandpile.Support.cellMass N (shrink ε x φ))
    (fun z ω => Sval (YN χ N h Fl ω) ⌊T * N ^ 2⌋₊ z - mlat (Vsc χ N))
    (C := C) (M := ∫ w, |φ w|)
    (fun z hz => hN.1 Ω P h Fl hin z (hsite z hz))
    ((SH2a_latticeBound_mass N hψ s).trans (le_of_eq (integral_abs_shrink φ hε x)))
  dsimp only
  simp only [hsum]
  exact hmain

end D4
