-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The lower bound for the decreasing family (l.1494-1504): the lattice pairings are bounded
below in mean by the second moment of the centred value, and the removal of the barrier
passes the bound to the limit.
-/
import D4.Pieces.Removal
import D4.Pieces.Walk
import D4.Proofs.R05_pinned

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type} [MeasurableSpace Ω]

namespace R09

open R05

lemma sval_add_const (H : Z4 → ℝ) (c : ℝ) (j : ℕ) :
    ∀ x, Sval (fun y => H y + c) j x = Sval H j x + c := by
  induction j with
  | zero => intro x; simp only [sval_zero]
  | succ n ih =>
      intro x
      rw [sval_succ, sval_succ, ← max_add_add_right]
      congr 1
      have h1 : Sval (fun y => H y + c) n = fun y => Sval H n y + c := funext ih
      have h2 := walkOp_quad c 0 x
      simp only [zero_mul, add_zero] at h2
      rw [h1, walkOp_add, h2]

lemma sval_mono {H H' : Z4 → ℝ} (h : ∀ y, H y ≤ H' y) (j : ℕ) :
    ∀ x, Sval H j x ≤ Sval H' j x := by
  induction j with
  | zero => intro x; simpa only [sval_zero] using h x
  | succ n ih =>
      intro x
      rw [sval_succ, sval_succ]
      exact max_le_max (h x) (walkOp_mono ih x)

/-- A lattice field has an integrable pairing with a compactly supported function. -/
lemma pair_integrable {N : ℝ} (hN : 1 ≤ N) (f : Z4 → ℝ) {φ : E4 → ℝ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) : Integrable (fun z => embed N f z * φ z) := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  set M : ℤ := ⌈N * (R + 2)⌉ with hM
  set S : Finset Z4 := Fintype.piFinset fun _ => Finset.Icc (-M) M with hS
  set B : ℝ := ∑ x ∈ S, |f x| with hB
  have hm : Measurable fun z => embed N f z :=
    (measurable_of_countable f).comp (measurable_cell N)
  refine ((hφ.integrable_of_hasCompactSupport hs).norm.const_mul B).mono'
    (hm.mul hφ.measurable).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [norm_mul]
  by_cases hz : z ∈ tsupport φ
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 : cell N z ∈ S := by
      rw [hS, Fintype.mem_piFinset]
      intro i
      have h2 : ‖z‖ ≤ R := by simpa using hR hz
      have h3 : ‖toE (cell N z)‖ ≤ N * (R + 2) :=
        (norm_cell_le hN z).trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      have h4 : |((cell N z) i : ℝ)| ≤ (M : ℝ) := by
        refine le_trans ?_ (h3.trans (Int.le_ceil _))
        have h5 := PiLp.norm_apply_le (toE (cell N z)) i
        simpa [toE] using h5
      rw [Finset.mem_Icc]
      obtain ⟨a, b⟩ := abs_le.1 h4
      exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
    exact Finset.single_le_sum (f := fun x => |f x|) (fun x _ => abs_nonneg _) h1
  · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero, mul_zero, mul_zero]

end R09

open R05 R09

theorem R09_lower_holds (h1 : L03_moments) (h2 : R06_removeBarrier) : R09_lower := by
  intro χ hχ J Jlim hJ Ω _ P _ Nk h Fl X F Xlim D hC hPE v hv T hT φ hφ hφ0
  have hφc : Continuous φ := hφ.1.continuous
  have hφs : HasCompactSupport φ := hφ.2.1
  have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφs
  have hc := hC.coupling
  have hN1 : ∀ k, 1 ≤ Nk k := hc.one_le
  obtain ⟨R, hR⟩ := hφs.isCompact.isBounded.subset_closedBall 0
  set C0 : ℝ := max R 0 + 2 with hC0
  have hC00 : 0 < C0 := by positivity
  obtain ⟨C, hC3⟩ := h1 χ hχ T C0 hT hC00
  set C' : ℝ := (1 + max C 0) / 2 with hC'
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨C' * ∫ z, φ z, fun A => ?_⟩
  have h6 := h2 χ hχ J Jlim hJ hPE Ω P Nk h Fl X F Xlim D hC A (v A) (hv A) T hT
  obtain ⟨-, hbound, hconv⟩ := h6
  obtain ⟨hfi, hgi, hlim⟩ := hconv φ hφ
  set u : Ω → E4 → ℝ≥0∞ := fun ω x => ⨆ b, v A (b + 1) ω T x with hu
  have hum : Measurable fun p : Ω × E4 => u p.1 p.2 := by
    refine Measurable.iSup fun b => ?_
    exact (hv A (b + 1) (Nat.le_add_left 1 b)).1.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  set j : ℕ → ℕ := fun k => ⌊T * Nk k ^ 2⌋₊ with hj
  set f : ℕ → Ω → ℝ := fun k ω => latticePairing (Nk k)
    (VNA χ (Nk k) A (h k) (Fl k) ω (j k)) φ with hf
  set g : Ω → ℝ := fun ω => ∫ x, (u ω x).toReal * φ x with hg
  -- the limit pairing minus the height
  set K : Set E4 := tsupport φ with hK
  have hKc : IsCompact K := hφs.isCompact
  have hfin : ∀ᵐ ω ∂P, ∫⁻ x in K, u ω x ≠ ∞ := by
    obtain ⟨B, hB, hB'⟩ := hbound K hKc
    have hm : Measurable fun ω => ∫⁻ x in K, u ω x :=
      Measurable.lintegral_prod_right' (ν := volume.restrict K) hum
    exact (ae_lt_top hm (ne_top_of_le_ne_top hB hB')).mono fun ω hω => hω.ne
  obtain ⟨M, hM⟩ := hφc.bounded_above_of_compact_support hφs
  have hui : ∀ᵐ ω ∂P, Integrable fun x => (u ω x).toReal * φ x := by
    filter_upwards [hfin] with ω hω
    have hm : Measurable (u ω) := hum.comp measurable_prodMk_left
    have h7 : IntegrableOn (fun x => (u ω x).toReal) K :=
      integrable_toReal_of_lintegral_ne_top hm.aemeasurable hω
    have h8 : IntegrableOn (fun x => (u ω x).toReal * φ x) K :=
      h7.mul_bdd hφc.aestronglyMeasurable (ae_of_all _ hM)
    refine h8.integrable_of_forall_notMem_eq_zero fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have heq : (fun ω => ∫ x, ((u ω x).toReal - A) * φ x)
      =ᵐ[P] fun ω => g ω - (A : ℝ) * ∫ z, φ z := by
    filter_upwards [hui] with ω hω
    simp only [hg, sub_mul]
    rw [integral_sub hω (hφi.const_mul _), integral_const_mul]
  have hi : Integrable (fun ω => g ω - (A : ℝ) * ∫ z, φ z) P := hgi.sub (integrable_const _)
  refine ⟨hi.congr heq.symm, ?_⟩
  change _ ≤ ∫ ω, (∫ x, ((u ω x).toReal - A) * φ x) ∂P
  rw [integral_congr_ae heq, integral_sub hgi (integrable_const _), integral_const,
    probReal_univ, one_smul]
  -- the lattice bound
  have hlow : ∀ᶠ k in atTop, (A : ℝ) * (∫ z, φ z) - C' * (∫ z, φ z) ≤ ∫ ω, f k ω ∂P := by
    filter_upwards [hc.large.eventually hC3] with k hk
    have hlat := hc.lattice k
    set Z : Ω → Z4 → ℝ := fun ω x =>
      Sval (YN χ (Nk k) (h k) (Fl k) ω) (j k) x - mlat (Vsc χ (Nk k)) with hZ
    have hYm : ∀ x, Measurable fun ω => YN χ (Nk k) (h k) (Fl k) ω x := fun x =>
      (hlat.measurable_h _ x).add (hlat.measurable_F x)
    have hZm : ∀ x, Measurable fun ω => Z ω x := fun x =>
      (sval_measurable hYm (j k) x).sub_const _
    have hZb : ∀ z ∈ tsupport φ, MemLp (fun ω => Z ω (cell (Nk k) z)) 2 P ∧
        ∫ ω, Z ω (cell (Nk k) z) ^ 2 ∂P ≤ C := by
      intro z hz
      refine hk.1 Ω P (h k) (Fl k) hlat (cell (Nk k) z) ?_
      have h9 : ‖z‖ ≤ R := by simpa using hR hz
      refine (norm_cell_le (hN1 k) z).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [le_max_left R 0])
        (le_trans zero_le_one (hN1 k))
    have hZ1 : ∀ z ∈ tsupport φ, ∫⁻ ω, ‖Z ω (cell (Nk k) z)‖ₑ ∂P ≤ ENNReal.ofReal C' := by
      intro z hz
      obtain ⟨h9, h10⟩ := hZb z hz
      have h11 : Integrable (fun ω => Z ω (cell (Nk k) z)) P := h9.integrable one_le_two
      have h12 := h9.integrable_sq
      rw [← ofReal_integral_norm_eq_lintegral_enorm h11]
      refine ENNReal.ofReal_le_ofReal ?_
      have h13 : ∫ ω, ‖Z ω (cell (Nk k) z)‖ ∂P
          ≤ ∫ ω, (1 + Z ω (cell (Nk k) z) ^ 2) / 2 ∂P := by
        refine integral_mono h11.norm (((integrable_const 1).add h12).div_const 2) fun ω => ?_
        rw [Real.norm_eq_abs]
        nlinarith [sq_nonneg (|Z ω (cell (Nk k) z)| - 1), sq_abs (Z ω (cell (Nk k) z))]
      refine h13.trans ?_
      rw [integral_div, integral_add (integrable_const _) h12, integral_const, probReal_univ,
        one_smul, hC']
      have := le_max_left C 0
      linarith
    -- the negative part of the centred value, integrated against the test function
    set W : Ω × E4 → ℝ := fun p => Z p.1 (cell (Nk k) p.2) * φ p.2 with hW
    have hWm : Measurable W := by
      have h9 : Measurable fun q : Ω × Z4 => Z q.1 q.2 := measurable_from_prod_countable_left hZm
      exact (h9.comp (measurable_fst.prodMk ((measurable_cell _).comp measurable_snd))).mul
        (hφc.measurable.comp measurable_snd)
    have hWi : Integrable W (P.prod volume) := by
      refine ⟨hWm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm' _ hWm.enorm]
      have h9 : ∀ z, ∫⁻ ω, ‖W (ω, z)‖ₑ ∂P ≤ ENNReal.ofReal C' * ‖φ z‖ₑ := by
        intro z
        have h10 : ∀ ω, ‖W (ω, z)‖ₑ = ‖Z ω (cell (Nk k) z)‖ₑ * ‖φ z‖ₑ := fun ω => by
          simp only [hW, enorm_mul]
        simp only [h10]
        rw [lintegral_mul_const' _ _ (by simp)]
        by_cases hz : z ∈ tsupport φ
        · exact mul_le_mul' (hZ1 z hz) le_rfl
        · rw [image_eq_zero_of_notMem_tsupport hz, enorm_zero, mul_zero, mul_zero]
      refine (lintegral_mono h9).trans_lt ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφi.2
    set V : Ω → ℝ := fun ω => ∫ z, ‖W (ω, z)‖ with hV
    have hVi : Integrable V P := hWi.integral_norm_prod_left
    have hVb : ∫ ω, V ω ∂P ≤ C' * ∫ z, φ z := by
      rw [hV, integral_integral_swap (f := fun ω z => ‖W (ω, z)‖) hWi.norm,
        ← integral_const_mul]
      refine integral_mono hWi.integral_norm_prod_right (hφi.const_mul _) fun z => ?_
      by_cases hz : z ∈ tsupport φ
      · have h9 : ∀ ω, ‖W (ω, z)‖ = ‖Z ω (cell (Nk k) z)‖ * φ z := fun ω => by
          simp only [hW, norm_mul, Real.norm_of_nonneg (hφ0 z)]
        have h10 : ∫ ω, ‖Z ω (cell (Nk k) z)‖ ∂P ≤ C' := by
          have h11 : Integrable (fun ω => Z ω (cell (Nk k) z)) P :=
            (hZb z hz).1.integrable one_le_two
          have h12 := hZ1 z hz
          rw [← ofReal_integral_norm_eq_lintegral_enorm h11] at h12
          exact (ENNReal.ofReal_le_ofReal_iff hC'0).1 h12
        simp only [h9]
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right h10 (hφ0 z)
      · have h9 : ∀ ω, ‖W (ω, z)‖ = 0 := fun ω => by
          simp only [hW, image_eq_zero_of_notMem_tsupport hz, mul_zero, norm_zero]
        simp only [h9, integral_zero, image_eq_zero_of_notMem_tsupport hz, mul_zero, le_refl]
    have hpt : ∀ᵐ ω ∂P, (A : ℝ) * (∫ z, φ z) - V ω ≤ f k ω := by
      have h9 : ∀ᵐ ω ∂P, Integrable fun z => W (ω, z) := hWi.prod_right_ae
      filter_upwards [h9] with ω hω
      have hVA : ∀ x, (A : ℝ) + Z ω x ≤ VNA χ (Nk k) A (h k) (Fl k) ω (j k) x := by
        intro x
        unfold VNA
        have h10 := sval_mono (H := fun y => YN χ (Nk k) (h k) (Fl k) ω y
            + ((A : ℝ) - mlat (Vsc χ (Nk k))))
          (H' := fun y => max (YN χ (Nk k) (h k) (Fl k) ω y - mlat (Vsc χ (Nk k)) + A) 0)
          (fun y => le_trans (le_of_eq (by ring)) (le_max_left _ _)) (j k) x
        rw [sval_add_const] at h10
        refine le_trans (le_of_eq ?_) h10
        simp only [hZ]
        ring
      have h10 : Integrable fun z => (A : ℝ) * φ z - ‖W (ω, z)‖ :=
        (hφi.const_mul _).sub hω.norm
      have h11 : (A : ℝ) * (∫ z, φ z) - V ω = ∫ z, ((A : ℝ) * φ z - ‖W (ω, z)‖) := by
        rw [integral_sub (hφi.const_mul _) hω.norm, integral_const_mul]
      rw [h11]
      refine integral_mono h10 (pair_integrable (hN1 k) _ hφc hφs) fun z => ?_
      have h12 := mul_le_mul_of_nonneg_right (hVA (cell (Nk k) z)) (hφ0 z)
      have h13 : -‖W (ω, z)‖ ≤ Z ω (cell (Nk k) z) * φ z := by
        rw [Real.norm_eq_abs]
        exact neg_abs_le _
      refine le_trans ?_ (h12.trans_eq rfl)
      rw [add_mul]
      linarith
    have h14 := integral_mono_ae ((integrable_const _).sub hVi) (hfi k) hpt
    simp only [Pi.sub_apply] at h14
    rw [integral_sub (integrable_const _) hVi, integral_const, probReal_univ, one_smul] at h14
    linarith
  have h15 : Tendsto (fun k => ∫ ω, f k ω ∂P) atTop (𝓝 (∫ ω, g ω ∂P)) :=
    tendsto_integral_of_L1' g (Eventually.of_forall hfi) hlim
  have h16 := ge_of_tendsto h15 hlow
  linarith


end D4
