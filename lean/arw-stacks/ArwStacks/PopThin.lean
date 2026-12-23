/-
One head is kept with a given probability and sent to the sink otherwise. The probability of a run gets
a power of that number, the determinant is affine in it, and this gives a generating function.
-/
import ArwStacks.PopDet
import ArwStacks.PopRuns

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical

namespace ArwStacks

universe u v

namespace Tail

attribute [local instance] instOptionSpace instOptionSingle

/-! ### Uniqueness of the coefficients of a series -/

lemma coeff_zero (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1)
    (h : ∀ w : ℝ, 0 < w → w ≤ 1 / 2 → HasSum (fun n => c n * w ^ n) 0) : ∀ n, c n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hb : ∀ w : ℝ, 0 < w → w ≤ 1 / 2 → |c n| ≤ 2 * w := by
      intro w hw hw2
      have h1 : HasSum (fun j => c (j + n) * w ^ (j + n)) 0 := by
        have := (hasSum_nat_add_iff' n).2 (h w hw hw2)
        rwa [Finset.sum_eq_zero (fun j hj => by rw [ih j (Finset.mem_range.1 hj), zero_mul]),
          sub_zero] at this
      have h2 : HasSum (fun j => c (j + n) * w ^ j) 0 := by
        have h3 := h1.mul_right (w ^ n)⁻¹
        rw [zero_mul] at h3
        refine h3.congr_fun fun j => ?_
        rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hw.ne'), mul_one]
      have h4 : HasSum (fun j => c (j + 1 + n) * w ^ (j + 1)) (-(c n)) := by
        have := (hasSum_nat_add_iff' 1).2 h2
        simpa using this
      have h5 : HasSum (fun j => w * w ^ j) (w * (1 - w)⁻¹) :=
        (hasSum_geometric_of_lt_one hw.le (by linarith)).mul_left w
      have h6 : ‖-(c n)‖ ≤ w * (1 - w)⁻¹ := by
        rw [← h4.tsum_eq]
        refine tsum_of_norm_bounded h5 fun j => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hw _), pow_succ']
        exact mul_le_of_le_one_left (by positivity) (hc _)
      rw [norm_neg, Real.norm_eq_abs] at h6
      refine le_trans h6 ?_
      rw [mul_comm 2 w]
      refine mul_le_mul_of_nonneg_left ?_ hw.le
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    by_contra hne
    have hpos : 0 < |c n| := abs_pos.2 hne
    have := hb (min (1 / 2) (|c n| / 4)) (lt_min (by norm_num) (by linarith)) (min_le_left _ _)
    have h2 := min_le_right (1 / 2 : ℝ) (|c n| / 4)
    linarith

/-! ### The network of the heads, thinned at one site -/

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

/-- The law of the head of one letter. -/
noncomputable def headLaw (i : V) : PMF (Option V) := (net.p i).map (net.head i)

/-- A head at `i0` is kept with probability `w` and sent to the sink otherwise. -/
noncomputable def thinLaw (i0 : V) (w : ℝ≥0∞) (hw : w ≤ 1) : PMF (Option V) :=
  PMF.ofFintype (fun a => w * headLaw net i0 a + if a = none then 1 - w else 0) (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ none,
      ite_eq_left (Finset.mem_univ _), ← tsum_fintype (L := .unconditional _),
      (headLaw net i0).tsum_coe, mul_one, add_tsub_cancel_of_le hw])

noncomputable def thin (i0 : V) (w : ℝ≥0∞) (hw : w ≤ 1) : Net V (fun _ : V => Option V) :=
  ⟨fun i => if i = i0 then thinLaw net i0 w hw else headLaw net i, fun _ a => a⟩

omit [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma thin_some (i0 : V) (w : ℝ≥0∞) (hw : w ≤ 1) (i j : V) :
    (thin net i0 w hw).p i (some j) = (if i = i0 then w else 1) * headLaw net i (some j) := by
  change (if i = i0 then thinLaw net i0 w hw else headLaw net i) (some j) = _
  by_cases h : i = i0
  · subst h
    simp [thinLaw]
  · simp [h]

omit [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma thin_one (i0 : V) (i : V) : (thin net i0 1 le_rfl).p i = headLaw net i := by
  change (if i = i0 then thinLaw net i0 1 le_rfl else headLaw net i) = _
  by_cases h : i = i0
  · subst h
    rw [ite_eq_left rfl]
    ext a
    simp [thinLaw]
  · rw [ite_eq_right h]

omit [Fintype V] [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma headLaw_some (i j : V) : (headLaw net i (some j)).toReal = net.P i j := by
  unfold headLaw Net.P
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum, Matrix.of_apply]
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : net.head i a = some j
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ENNReal.toReal_zero]
  · intro a _
    split
    · exact (net.p i).apply_ne_top a
    · exact ENNReal.zero_ne_top

lemma thin_P (i0 : V) (w : ℝ≥0∞) (hw : w ≤ 1) (i j : V) :
    (thin net i0 w hw).P i j = (if i = i0 then w.toReal else 1) * net.P i j := by
  have h : (thin net i0 w hw).P i j = ((thin net i0 w hw).p i (some j)).toReal := by
    unfold Net.P
    rw [Matrix.of_apply]
    change ∑ a : Option V, (if a = some j then ((thin net i0 w hw).p i a).toReal else 0) = _
    rw [Finset.sum_ite_eq' Finset.univ (some j), ite_eq_left (Finset.mem_univ _)]
  rw [h, thin_some, ENNReal.toReal_mul, headLaw_some]
  split <;> simp

lemma thin_transient (h : net.Transient) (i0 : V) (w : ℝ≥0∞) (hw : w ≤ 1) :
    (thin net i0 w hw).Transient := by
  have hP0 : ∀ i j, 0 ≤ net.P i j := fun i j => by
    rw [← headLaw_some]
    exact ENNReal.toReal_nonneg
  have hQ : ∀ i j, 0 ≤ (thin net i0 w hw).P i j ∧ (thin net i0 w hw).P i j ≤ net.P i j := by
    intro i j
    have h1 : w.toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hw
    rw [thin_P]
    split
    · exact ⟨mul_nonneg ENNReal.toReal_nonneg (hP0 _ _), mul_le_of_le_one_left (hP0 _ _) h1⟩
    · rw [one_mul]
      exact ⟨hP0 _ _, le_rfl⟩
  have hpow : ∀ n i j, 0 ≤ ((thin net i0 w hw).P ^ n) i j
      ∧ ((thin net i0 w hw).P ^ n) i j ≤ (net.P ^ n) i j := by
    intro n
    induction n with
    | zero =>
      intro i j
      simp only [pow_zero, Matrix.one_apply]
      split <;> norm_num
    | succ n ih =>
      intro i j
      simp only [pow_succ, Matrix.mul_apply]
      refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (ih i l).1 (hQ l j).1,
        Finset.sum_le_sum fun l _ => ?_⟩
      exact mul_le_mul (ih i l).2 (hQ l j).2 (hQ l j).1 (le_trans (ih i l).1 (ih i l).2)
  unfold Net.Transient at h ⊢
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have h1 : Tendsto (fun n : ℕ => (net.P ^ n) i j) atTop (𝓝 0) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j
  exact squeeze_zero (fun n => (hpow n i j).1) (fun n => (hpow n i j).2) h1

/-! ### Thinning -/

lemma runWeight_thin (i0 : V) (w : ℝ≥0∞) (hw : w ≤ 1) (k : V → ℕ) :
    runWeight (thin net i0 w hw) k = w ^ k i0 * runWeight (thin net i0 1 le_rfl) k := by
  unfold runWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hR : Runs (thin net i0 w hw) k b = Runs (thin net i0 1 le_rfl) k b := rfl
  by_cases h : Runs (thin net i0 1 le_rfl) k b
  · rw [ite_eq_left h, ite_eq_left (hR ▸ h)]
    have hsome : ∀ i (n : Fin (k i)), b i n ≠ none := by
      intro i n
      have := run_some (thin net i0 1 le_rfl) (fun _ _ => rfl) h i n n.2
      rwa [ofTable_neg k b i n n.2] at this
    have hp : ∀ i (n : Fin (k i)), (thin net i0 w hw).p i (b i n)
        = (if i = i0 then w else 1) * (thin net i0 1 le_rfl).p i (b i n) := by
      intro i n
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hsome i n)
      rw [hj, thin_some, thin_some]
      simp
    simp only [hp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Finset.prod_eq_single i0]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  · rw [ite_eq_right h, ite_eq_right (hR ▸ h), mul_zero]

omit [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma acyWeight_toReal (i0 : V) (w : ℝ≥0∞) (hw : w ≤ 1) :
    (acyWeight (thin net i0 w hw)).toReal = (1 - (thin net i0 w hw).P).det := by
  set H := thin net i0 w hw with hH
  have hne : ∀ i a, H.p i a ≠ ⊤ := fun i a => (H.p i).apply_ne_top a
  have hsum : ∀ i, ∑ a, (H.p i a).toReal = 1 := by
    intro i
    rw [← ENNReal.toReal_sum fun a _ => hne i a, ← tsum_fintype (L := .unconditional _),
      (H.p i).tsum_coe, ENNReal.toReal_one]
  have hP : H.P = Matrix.of fun i j => (H.p i (some j)).toReal := by
    ext i j
    unfold Net.P
    rw [Matrix.of_apply, Matrix.of_apply]
    change ∑ a : Option V, (if a = some j then (H.p i a).toReal else 0) = _
    rw [Finset.sum_ite_eq' Finset.univ (some j), ite_eq_left (Finset.mem_univ _)]
  rw [hP, ← sum_acy (fun i a => (H.p i a).toReal) hsum]
  unfold acyWeight
  rw [ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun d _ => ?_
    have hA : H.Acyclic d ↔ Acy d := Iff.rfl
    by_cases h : Acy d
    · rw [ite_eq_left (hA.2 h), ite_eq_left h, ENNReal.toReal_prod]
    · rw [ite_eq_right (fun h' => h (hA.1 h')), ite_eq_right h, ENNReal.toReal_zero]
  · intro d _
    split
    · exact ENNReal.prod_ne_top fun i _ => hne i (d i)
    · exact ENNReal.zero_ne_top

/-- The determinant is affine in the row of `i0`. -/
lemma det_thin (h : net.Transient) (i0 : V) (w : ℝ≥0∞) (hw : w ≤ 1) :
    (1 - (thin net i0 w hw).P).det
      = (1 - net.P).det * (w.toReal + (1 - w.toReal) * net.green i0 i0) := by
  set M : Matrix V V ℝ := 1 - net.P with hM
  have hdet : M.det ≠ 0 := Stops.det_ne_zero net h
  have e : (1 - (thin net i0 w hw).P)
      = M.updateRow i0 (w.toReal • M i0 + (1 - w.toReal) • Pi.single i0 1) := by
    ext i j
    rw [Matrix.updateRow_apply, Matrix.sub_apply, thin_P]
    by_cases hi : i = i0
    · subst hi
      rw [ite_eq_left rfl, ite_eq_left rfl]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hM, Matrix.sub_apply,
        Matrix.one_apply, Pi.single_apply]
      by_cases hj : j = i
      · subst hj
        simp only [ite_true]
        ring
      · rw [ite_eq_right hj, ite_eq_right (Ne.symm hj)]
        ring
    · rw [ite_eq_right hi, ite_eq_right hi, one_mul, hM, Matrix.sub_apply]
  have hadj : (M.updateRow i0 (Pi.single i0 1)).det = M.det * net.green i0 i0 := by
    have h1 : net.green i0 i0 = M.det⁻¹ * M.adjugate i0 i0 := by
      unfold Net.green
      rw [← hM, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    rw [h1, Matrix.adjugate_apply, ← mul_assoc, mul_inv_cancel₀ hdet, one_mul]
  rw [e, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
    Matrix.updateRow_eq_self, hadj]
  ring

/-- The generating function of the number of letters popped at `i0`. -/
lemma genfun (h : net.Transient) (i0 : V) (w : ℝ≥0∞) (hw : w ≤ 1) :
    (∑' k : V → ℕ, w ^ k i0
        * (runWeight (thin net i0 1 le_rfl) k * acyWeight (thin net i0 1 le_rfl))).toReal
      * (w.toReal + (1 - w.toReal) * net.green i0 i0) = 1 := by
  set H1 := thin net i0 1 le_rfl with hH1
  set Hw := thin net i0 w hw with hHw
  set S : ℝ≥0∞ := ∑' k : V → ℕ, w ^ k i0 * runWeight H1 k with hS
  have h1 : ∀ (w' : ℝ≥0∞) (hw' : w' ≤ 1),
      (∑' k : V → ℕ, w' ^ k i0 * runWeight H1 k) * acyWeight (thin net i0 w' hw') = 1 := by
    intro w' hw'
    rw [← tsum_popsTo (thin net i0 w' hw') (thin_transient net h i0 w' hw'),
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [measure_popsTo]
    conv_rhs => rw [runWeight_thin net i0 w' hw' k]
  have hD1 : (acyWeight H1).toReal = (1 - net.P).det := by
    rw [hH1, acyWeight_toReal, det_thin net h]
    simp
  have hDw : (acyWeight Hw).toReal
      = (1 - net.P).det * (w.toReal + (1 - w.toReal) * net.green i0 i0) := by
    rw [hHw, acyWeight_toReal, det_thin net h]
  have h2 : S.toReal * (acyWeight Hw).toReal = 1 := by
    rw [← ENNReal.toReal_mul, h1 w hw, ENNReal.toReal_one]
  have h3 : ∑' k : V → ℕ, w ^ k i0 * (runWeight H1 k * acyWeight H1) = S * acyWeight H1 := by
    rw [hS, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun k => (mul_assoc _ _ _).symm
  rw [h3, ENNReal.toReal_mul, hD1, mul_assoc, ← hDw]
  exact h2

end Tail

end ArwStacks
