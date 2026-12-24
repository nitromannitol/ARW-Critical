-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Lemma one-event, parts (i) and (ii) (l. 1068–1089).

-/
import DirectedSandpile.Defs
import DirectedSandpile.FbarDefs
import DirectedSandpile.Proofs.Fbar_props
import DirectedSandpile.Proofs.Threshold
import DirectedSandpile.Proofs.ergodic
import DirectedSandpile.Proofs.flat_of_tendsto_zero
import DirectedSandpile.Proofs.mu_mono
import DirectedSandpile.Proofs.MuTranslate

open MeasureTheory Filter Topology
open scoped ENNReal Matrix

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- The symmetric matrix with rational entries given by the symmetric part of `A`. -/
private def one_event_mat (A : Fin d → Fin d → ℚ) : SymMat d :=
  ⟨Matrix.of fun i j => (((A i j + A j i) / 2 : ℚ) : ℝ),
    Matrix.IsSymm.ext fun i j => by simp [add_comm]⟩

/-- A quadratic form with small entries is small. -/
private lemma one_event_quad (E : Matrix (Fin d) (Fin d) ℝ) (e : ℝ) (he : 0 ≤ e)
    (hE : ∀ i j, |E i j| ≤ e) (x : Fin d → ℝ) :
    |x ⬝ᵥ (E *ᵥ x)| ≤ e * d * ∑ i, x i ^ 2 := by
  have h1 : |x ⬝ᵥ (E *ᵥ x)| ≤ e * (∑ i, |x i|) ^ 2 := by
    rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    simp only [dotProduct, Matrix.mulVec]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    have h2 := mul_le_mul_of_nonneg_right (hE i j) (abs_nonneg (x j))
    exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg (x i))).trans_eq (by ring)
  have h3 : (∑ i, |x i|) ^ 2 ≤ d * ∑ i, x i ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |x i|)
    simpa [sq_abs] using h
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h3 he)

/-- Between `M` and `M + δ I` there is a matrix with rational entries. -/
private lemma one_event_between (M : SymMat d) (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : Fin d → Fin d → ℚ, ((one_event_mat A).1 - M.1).PosSemidef ∧
      (δ • (1 : Matrix (Fin d) (Fin d) ℝ) - ((one_event_mat A).1 - M.1)).PosSemidef := by
  set e : ℝ := δ / (2 * ((d : ℝ) + 1)) with he
  have he0 : 0 < e := by rw [he]; positivity
  set B : Matrix (Fin d) (Fin d) ℝ := M.1 + (δ / 2) • 1 with hB
  have hBs : B.IsSymm := M.2.add (Matrix.isSymm_one.smul _)
  have h : ∀ i j, ∃ q : ℚ, B i j - e < q ∧ (q : ℝ) < B i j + e := fun i j =>
    exists_rat_btwn (by linarith)
  choose A hA1 hA2 using h
  refine ⟨A, ?_⟩
  set E : Matrix (Fin d) (Fin d) ℝ := (one_event_mat A).1 - B with hE
  have hEs : E.IsSymm := (one_event_mat A).2.sub hBs
  have hEe : ∀ i j, |E i j| ≤ e := by
    intro i j
    have h1 := hA1 i j
    have h2 := hA2 i j
    have h3 := hA1 j i
    have h4 := hA2 j i
    have h5 : B j i = B i j := hBs.apply i j
    have h6 : E i j = ((A i j : ℝ) + (A j i : ℝ)) / 2 - B i j := by
      simp [hE, one_event_mat]
    rw [h6, abs_le]
    constructor <;> linarith
  have hed : e * d ≤ δ / 2 := by
    rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hq : ∀ x : Fin d → ℝ, |x ⬝ᵥ (E *ᵥ x)| ≤ δ / 2 * ∑ i, x i ^ 2 := fun x =>
    (one_event_quad E e he0.le hEe x).trans
      (mul_le_mul_of_nonneg_right hed (Finset.sum_nonneg fun i _ => sq_nonneg _))
  have hxx : ∀ x : Fin d → ℝ, x ⬝ᵥ x = ∑ i, x i ^ 2 := fun x => by
    simp only [dotProduct, pow_two]
  have hherm : ∀ N : Matrix (Fin d) (Fin d) ℝ, N.IsSymm → N.IsHermitian := fun N hN =>
    Matrix.IsHermitian.ext fun i j => by simpa using hN.apply i j
  have e1 : (one_event_mat A).1 - M.1 = E + (δ / 2) • 1 := by
    rw [hE, hB]; abel
  have e2 : δ • (1 : Matrix (Fin d) (Fin d) ℝ) - ((one_event_mat A).1 - M.1)
      = (δ / 2) • 1 - E := by
    rw [e1]
    module
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hherm _ ((one_event_mat A).2.sub M.2), fun x => ?_⟩
    rw [star_trivial, e1, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hxx]
    have := (abs_le.1 (hq x)).1
    linarith
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hherm _ ((Matrix.isSymm_one.smul _).sub ((one_event_mat A).2.sub M.2)), fun x => ?_⟩
    rw [star_trivial, e2, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hxx]
    have := (abs_le.1 (hq x)).2
    linarith

/-- Lemma one-event (i) and (ii) (l. 1068–1089). -/
theorem one_event (hd : 1 ≤ d) (P : Measure (Config d)) (ηmin ηmax : ℤ) (hP : Hyp P ηmin ηmax)
    (hnb : ∀ (M : SymMat d) (h s0 s1 : ℝ), s0 < s1 →
      muBar P M h s1 = 0 ∨ muStarBar P M h s0 = 0) :
    ∀ᵐ η ∂P, OneEvent P η := by
  have hae : ∀ᵐ η ∂P, ∀ (A : Fin d → Fin d → ℚ) (h s : ℚ),
      ErgodicAt P η (one_event_mat A) h s :=
    ae_all_iff.2 fun A => ae_all_iff.2 fun h => ae_all_iff.2 fun s =>
      (ergodicAt_ae hd P ηmin ηmax hP _ _ _).1
  have hT := Fbar_threshold hd P ηmin ηmax hP hnb
  have hF := Fbar_props hd P ηmin ηmax hP hnb
  filter_upwards [hae] with η hη
  refine ⟨fun M h s hs W ε hε => ?_, fun M h s hs W ε hε => ?_⟩
  · obtain ⟨δ, hδ, hδs⟩ : ∃ δ : ℝ, 0 < δ ∧ Fbar P M h + 2 * δ < s :=
      ⟨(s - Fbar P M h) / 3, by linarith, by linarith⟩
    obtain ⟨A, hA1, hA2⟩ := one_event_between M δ hδ
    obtain ⟨h', h1, h2⟩ := exists_rat_btwn (show h - δ < h by linarith)
    obtain ⟨s', s1, s2⟩ := exists_rat_btwn (show s - δ < s by linarith)
    set N : SymMat d := one_event_mat A with hN
    have hle : Fbar P N h' ≤ Fbar P (addId M δ) (h - δ) := by
      refine hF.2.1 (addId M δ) N (h - δ) h' ?_ h1.le
      have e : (addId M δ).1 - N.1 = δ • (1 : Matrix (Fin d) (Fin d) ℝ) - (N.1 - M.1) := by
        change M.1 + δ • 1 - N.1 = _
        abel
      rw [e]; exact hA2
    have hsh : Fbar P (addId M δ) (h - δ) = Fbar P M h + δ := by
      have := hF.1 M h (-δ)
      rwa [neg_neg, sub_neg_eq_add, ← sub_eq_add_neg] at this
    have h0 : muBar P N h' s' = 0 := ((hT N h').2.2.2 s' (by linarith)).1
    have ht := (hη A h' s' W).1
    rw [← hN, h0] at ht
    refine (flat_of_tendsto_zero η M h s W).1 ?_ ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun R => zero_le) fun R => ?_
    have hmu : mu (W.lattice R) η M h s ≤ mu (W.lattice R) η N h' s' :=
      ((mu_mono (W.lattice R) η N M h' h s hA1 h2.le).1).trans
        ((mu_shift (W.lattice R) η N h' s).2.2.1 s2.le)
    change _ / _ ≤ _ / _
    gcongr
  · obtain ⟨δ, hδ, hδs⟩ : ∃ δ : ℝ, 0 < δ ∧ s + 2 * δ < Fbar P M h :=
      ⟨(Fbar P M h - s) / 3, by linarith, by linarith⟩
    obtain ⟨A, hA1, hA2⟩ := one_event_between (addId M (-δ)) δ hδ
    obtain ⟨h', h1, h2⟩ := exists_rat_btwn (show h < h + δ by linarith)
    obtain ⟨s', s1, s2⟩ := exists_rat_btwn (show s < s + δ by linarith)
    set N : SymMat d := one_event_mat A with hN
    have hle : Fbar P (addId M (-δ)) (h + δ) ≤ Fbar P N h' :=
      hF.2.1 N (addId M (-δ)) h' (h + δ) hA1 h2.le
    have hsh : Fbar P (addId M (-δ)) (h + δ) = Fbar P M h - δ := hF.1 M h δ
    have h0 : muStarBar P N h' s' = 0 := ((hT N h').2.2.1 s' (by linarith)).2
    have hMN : (M.1 - N.1).PosSemidef := by
      have e : M.1 - N.1 = δ • (1 : Matrix (Fin d) (Fin d) ℝ) - (N.1 - (addId M (-δ)).1) := by
        change _ = _ - (N.1 - (M.1 + (-δ) • 1))
        module
      rw [e]; exact hA2
    have ht := (hη A h' s' W).2
    rw [← hN, h0] at ht
    refine (flat_of_tendsto_zero η M h s W).2 ?_ ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun R => zero_le) fun R => ?_
    have hmu : muStar (W.lattice R) η M h s ≤ muStar (W.lattice R) η N h' s' :=
      ((mu_mono (W.lattice R) η M N h h' s hMN h1.le).2).trans
        ((mu_shift (W.lattice R) η N h' s).2.2.2 s1.le)
    change _ / _ ≤ _ / _
    gcongr

end DirectedSandpile
