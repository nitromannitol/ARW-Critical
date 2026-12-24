-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Lemma threshold (l. 999–1033) and the form of monotonicity used for uniqueness
(l. 1344–1348).
-/
import DirectedSandpile.Defs
import DirectedSandpile.FbarDefs
import DirectedSandpile.Proofs.mubar_shift
import DirectedSandpile.Proofs.mubar_zero
import DirectedSandpile.Proofs.not_both_zero

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- `ε I - D` is positive semidefinite when the entries of `D` are small. -/
private lemma interior_of_strict_small (D : Matrix (Fin d) (Fin d) ℝ) (hD : D.IsSymm) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ i j, |D i j| ≤ ε / (d + 1)) : (ε • 1 - D).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.isSymm_one.smul ε).sub hD
  · rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, sub_nonneg, smul_eq_mul]
    have h1 : dotProduct x (D.mulVec x) ≤ ε / (d + 1) * (∑ i, |x i|) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      change x i * (∑ j, D i j * x j) ≤ _
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      calc x i * (D i j * x j) ≤ |x i * (D i j * x j)| := le_abs_self _
        _ = |D i j| * (|x i| * |x j|) := by rw [abs_mul, abs_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (h i j) (by positivity)
    have h2 : (∑ i, |x i|) ^ 2 ≤ d * ∑ i, x i ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |x i|)
      simpa [sq_abs] using this
    have h3 : dotProduct x x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
    have h4 : ε / (d + 1) * d ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    rw [h3]
    calc dotProduct x (D.mulVec x) ≤ ε / (d + 1) * (∑ i, |x i|) ^ 2 := h1
      _ ≤ ε / (d + 1) * (d * ∑ i, x i ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ε / (d + 1) * d * ∑ i, x i ^ 2 := by ring
      _ ≤ ε * ∑ i, x i ^ 2 :=
        mul_le_mul_of_nonneg_right h4 (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem interior_of_strict (S : Set (SymMat d × ℝ)) (hS : MonotoneConstraint S)
    (M1 M2 : SymMat d) (h1 h2 ε : ℝ) (hε : 0 < ε) (hmem : (M2, h2) ∈ S)
    (hM : (M2.1 - M1.1 - ε • 1).PosSemidef) (hh : h2 + ε ≤ h1) : (M1, h1) ∈ interior S := by
  set δ : ℝ := ε / (d + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  set U : Set (SymMat d × ℝ) :=
    {p | (∀ i j, |p.1.1 i j - M1.1 i j| < δ) ∧ |p.2 - h1| < ε} with hU
  have hUo : IsOpen U := by
    have e : U = (⋂ i, ⋂ j, {p : SymMat d × ℝ | |p.1.1 i j - M1.1 i j| < δ}) ∩
        {p | |p.2 - h1| < ε} := by
      ext p
      simp [hU]
    rw [e]
    refine (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt ?_ continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
    have hc : Continuous fun p : SymMat d × ℝ => p.1.1 i j :=
      (continuous_subtype_val.comp continuous_fst).matrix_elem i j
    exact (hc.sub continuous_const).abs
  have hUS : U ⊆ S := by
    rintro ⟨M', h'⟩ ⟨hm, hh'⟩
    refine hS M2 M' h2 h' hmem ?_ ?_
    · have hD : (ε • 1 - (M'.1 - M1.1)).PosSemidef :=
        interior_of_strict_small _ (M'.2.sub M1.2) ε hε.le fun i j => (hm i j).le
      have e : M2.1 - M'.1 = (M2.1 - M1.1 - ε • 1) + (ε • 1 - (M'.1 - M1.1)) := by abel
      rw [e]
      exact hM.add hD
    · have := (abs_lt.1 hh').1
      linarith
  exact interior_maximal hUS hUo ⟨fun i j => by simpa using hδ0, by simpa using hε⟩

theorem Fbar_threshold (hd : 1 ≤ d) (P : Measure (Config d)) (ηmin ηmax : ℤ)
    (hP : Hyp P ηmin ηmax)
    (hnb : ∀ (M : SymMat d) (h s0 s1 : ℝ), s0 < s1 →
      muBar P M h s1 = 0 ∨ muStarBar P M h s0 = 0)
    (M : SymMat d) (h : ℝ) :
    BddBelow {s : ℝ | muBar P M h s = 0} ∧ {s : ℝ | muBar P M h s = 0}.Nonempty ∧
      (∀ s, s < Fbar P M h → muBar P M h s ≠ 0 ∧ muStarBar P M h s = 0) ∧
      (∀ s, Fbar P M h < s → muBar P M h s = 0 ∧ muStarBar P M h s ≠ 0) := by
  have h3 : (0 : ℝ) < 3 * (d : ℝ) + 1 := by positivity
  have hZ : {s : ℝ | muBar P M h s = 0}.Nonempty :=
    ⟨_, (DirectedSandpile.mubar_zero P ηmin ηmax hP M h
      (((ηmax : ℝ) + Matrix.trace M.1 - (2 * (d : ℝ) + 1) * h) / (3 * (d : ℝ) + 1))).1
      (mul_div_cancel₀ _ h3.ne').ge⟩
  obtain ⟨s', hs'⟩ : ∃ s, muStarBar P M h s = 0 :=
    ⟨_, (DirectedSandpile.mubar_zero P ηmin ηmax hP M h
      (((ηmin : ℝ) - 2 * d + Matrix.trace M.1 - (2 * (d : ℝ) + 1) * h) /
        (3 * (d : ℝ) + 1))).2 (mul_div_cancel₀ _ h3.ne').le⟩
  have hanti : Antitone fun s => muBar P M h s :=
    (DirectedSandpile.mubar_shift P M h 0).2.2.1
  have hno : ∀ s0 s1, s0 < s1 → muBar P M h s0 = 0 → muStarBar P M h s1 = 0 → False :=
    fun s0 s1 hs => DirectedSandpile.not_both_zero hd P ηmin ηmax hP M h s0 s1 hs
  have hbdd : BddBelow {s : ℝ | muBar P M h s = 0} :=
    ⟨s', fun z hz => le_of_not_gt fun hlt => hno z s' hlt hz hs'⟩
  refine ⟨hbdd, hZ, fun s hs => ?_, fun s hs => ?_⟩
  · have hnz : ∀ t, t < Fbar P M h → muBar P M h t ≠ 0 :=
      fun t ht h0 => absurd (csInf_le hbdd h0) (not_le.2 ht)
    obtain ⟨s1, h1, h2⟩ := exists_between hs
    exact ⟨hnz s hs, (hnb M h s s1 h1).resolve_left (hnz s1 h2)⟩
  · obtain ⟨z, hz, hzs⟩ := exists_lt_of_csInf_lt hZ hs
    exact ⟨le_antisymm ((hanti hzs.le).trans_eq hz) zero_le, fun h0 => hno z s hzs hz h0⟩

end DirectedSandpile
