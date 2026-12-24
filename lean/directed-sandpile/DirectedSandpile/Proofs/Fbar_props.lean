-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Fbar_props (lem:Fbar, l. 1035–1054) and SigmaBar_props (l. 1056–1064).

-/
import DirectedSandpile.Defs
import DirectedSandpile.FbarDefs
import DirectedSandpile.Proofs.Threshold
import DirectedSandpile.Proofs.mubar_mono
import DirectedSandpile.Proofs.mubar_shift

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

private lemma Fbar_props_addId (M : SymMat d) (a b : ℝ) :
    addId (addId M a) b = addId M (a + b) := by
  apply Subtype.ext
  show M.1 + a • 1 + b • 1 = M.1 + (a + b) • 1
  rw [add_smul, add_assoc]

private lemma Fbar_props_addId_zero (M : SymMat d) : addId M 0 = M := by
  apply Subtype.ext
  show M.1 + (0 : ℝ) • 1 = M.1
  rw [zero_smul, add_zero]

/-- A symmetric matrix is at most `δ I` if `δ` bounds the sum of the absolute values of its
entries. -/
private lemma Fbar_props_psd (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) (δ : ℝ)
    (h : ∑ i, ∑ j, |A i j| ≤ δ) : (δ • 1 - A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · show (δ • (1 : Matrix (Fin d) (Fin d) ℝ) - A).conjTranspose = δ • 1 - A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.isSymm_one.smul δ).sub hA
  · have hS0 : 0 ≤ ∑ k, x k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hx : ∀ k, x k ^ 2 ≤ ∑ k, x k ^ 2 := fun k =>
      Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ k)
    have hq : ∑ i, x i * ∑ j, A i j * x j ≤ δ * ∑ k, x k ^ 2 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h hS0)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 : |x i * x j| ≤ ∑ k, x k ^ 2 := by
        have hi := hx i
        have hj := hx j
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (x i - x j), sq_nonneg (x i + x j)]
      calc x i * (A i j * x j) = A i j * (x i * x j) := by ring
        _ ≤ |A i j * (x i * x j)| := le_abs_self _
        _ = |A i j| * |x i * x j| := abs_mul _ _
        _ ≤ |A i j| * ∑ k, x k ^ 2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have e : star x ⬝ᵥ ((δ • 1 - A).mulVec x) =
        δ * ∑ k, x k ^ 2 - ∑ i, x i * ∑ j, A i j * x j := by
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      congr 1
      congr 1
      exact Finset.sum_congr rfl fun k _ => (sq (x k)).symm
    rw [e]
    linarith

theorem Fbar_props (hd : 1 ≤ d) (P : Measure (Config d)) (ηmin ηmax : ℤ)
    (hP : Hyp P ηmin ηmax)
    (hnb : ∀ (M : SymMat d) (h s0 s1 : ℝ), s0 < s1 →
      muBar P M h s1 = 0 ∨ muStarBar P M h s0 = 0) :
    (∀ (M : SymMat d) (h s : ℝ), Fbar P (addId M (-s)) (h + s) = Fbar P M h - s) ∧
      (∀ (M M' : SymMat d) (h h' : ℝ), (M.1 - M'.1).PosSemidef → h ≤ h' →
        Fbar P M' h' ≤ Fbar P M h) ∧
      ∀ (M M' : SymMat d) (h h' δ : ℝ), (δ • 1 - (M'.1 - M.1)).PosSemidef →
        (δ • 1 - (M.1 - M'.1)).PosSemidef → |h' - h| ≤ δ → |Fbar P M' h' - Fbar P M h| ≤ δ := by
  have hth := fun (M : SymMat d) (h : ℝ) => Fbar_threshold hd P ηmin ηmax hP hnb M h
  -- (i)
  have h1 : ∀ (M : SymMat d) (h s : ℝ), Fbar P (addId M (-s)) (h + s) = Fbar P M h - s := by
    intro M h s
    have hshift : ∀ t : ℝ, muBar P (addId M (-s)) (h + s) t = muBar P M h (s + t) := by
      intro t
      rw [(mubar_shift P (addId M (-s)) (h + s) t).1, (mubar_shift P M h (s + t)).1,
        Fbar_props_addId, neg_add, add_assoc]
    have hg : IsGLB {t : ℝ | muBar P M h t = 0} (Fbar P M h) :=
      isGLB_csInf (hth M h).2.1 (hth M h).1
    have hg' : IsGLB {t : ℝ | muBar P (addId M (-s)) (h + s) t = 0} (Fbar P M h - s) := by
      constructor
      · intro t ht
        have ht' : muBar P M h (s + t) = 0 := (hshift t).symm.trans ht
        have := hg.1 ht'
        linarith
      · intro b hb
        have : b + s ≤ Fbar P M h := by
          refine hg.2 fun t ht => ?_
          have h2 : muBar P (addId M (-s)) (h + s) (t - s) = 0 := by
            rw [hshift, add_sub_cancel]
            exact ht
          have := hb h2
          linarith
        linarith
    exact hg'.csInf_eq (hth (addId M (-s)) (h + s)).2.1
  -- (ii)
  have h2 : ∀ (M M' : SymMat d) (h h' : ℝ), (M.1 - M'.1).PosSemidef → h ≤ h' →
      Fbar P M' h' ≤ Fbar P M h := by
    intro M M' h h' hM hh
    refine csInf_le_csInf (hth M' h').1 (hth M h).2.1 fun s hs => ?_
    have := (mubar_mono P M M' h h' s hM hh).1
    exact nonpos_iff_eq_zero.1 (this.trans (le_of_eq hs))
  -- (iii)
  have h3 : ∀ (M M' : SymMat d) (h h' δ : ℝ), (δ • 1 - (M'.1 - M.1)).PosSemidef →
      h - δ ≤ h' → Fbar P M' h' ≤ Fbar P M h + δ := by
    intro M M' h h' δ hM hh
    have hM' : ((addId M δ).1 - M'.1).PosSemidef := by
      have e : (addId M δ).1 - M'.1 = δ • 1 - (M'.1 - M.1) := by
        show M.1 + δ • 1 - M'.1 = δ • 1 - (M'.1 - M.1)
        abel
      rw [e]
      exact hM
    have h4 := h2 (addId M δ) M' (h - δ) h' hM' hh
    have h5 := h1 M h (-δ)
    rw [neg_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h5
    exact h4.trans_eq h5
  refine ⟨h1, h2, fun M M' h h' δ hM hM' hh => ?_⟩
  rw [abs_le] at hh ⊢
  have a := h3 M M' h h' δ hM (by linarith [hh.1])
  have b := h3 M' M h' h δ hM' (by linarith [hh.2])
  constructor <;> linarith

private lemma SigmaBar_props_continuous (hd : 1 ≤ d) (P : Measure (Config d)) (ηmin ηmax : ℤ)
    (hP : Hyp P ηmin ηmax)
    (hnb : ∀ (M : SymMat d) (h s0 s1 : ℝ), s0 < s1 →
      muBar P M h s1 = 0 ∨ muStarBar P M h s0 = 0) :
    Continuous fun p : SymMat d × ℝ => Fbar P p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  set g : SymMat d × ℝ → ℝ :=
    fun q => (∑ i, ∑ j, |q.1.1 i j - p.1.1 i j|) + |q.2 - p.2| with hg
  have hc : ∀ i j, Continuous fun q : SymMat d × ℝ => q.1.1 i j := fun i j =>
    (continuous_subtype_val.comp continuous_fst).matrix_elem i j
  have hgc : Continuous g := by
    rw [hg]
    refine Continuous.add ?_ ((continuous_snd.sub continuous_const).abs)
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hc i j).sub continuous_const).abs
  have hg0 : g p = 0 := by simp [hg]
  have hbound : ∀ q : SymMat d × ℝ, dist (Fbar P q.1 q.2) (Fbar P p.1 p.2) ≤ g q := by
    intro q
    have hs0 : 0 ≤ ∑ i, ∑ j, |q.1.1 i j - p.1.1 i j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    rw [Real.dist_eq]
    refine (Fbar_props hd P ηmin ηmax hP hnb).2.2 p.1 q.1 p.2 q.2 (g q) ?_ ?_ ?_
    · refine Fbar_props_psd _ (q.1.2.sub p.1.2) _ ?_
      exact le_add_of_nonneg_right (abs_nonneg _)
    · refine Fbar_props_psd _ (p.1.2.sub q.1.2) _ ?_
      have e : ∑ i, ∑ j, |(p.1.1 - q.1.1) i j| = ∑ i, ∑ j, |q.1.1 i j - p.1.1 i j| :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
      rw [e]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left hs0
  have hlim : Tendsto g (𝓝 p) (𝓝 0) := hg0 ▸ hgc.tendsto p
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) hbound hlim)

theorem SigmaBar_props (hd : 1 ≤ d) (P : Measure (Config d)) (ηmin ηmax : ℤ)
    (hP : Hyp P ηmin ηmax)
    (hnb : ∀ (M : SymMat d) (h s0 s1 : ℝ), s0 < s1 →
      muBar P M h s1 = 0 ∨ muStarBar P M h s0 = 0) :
    IsClosed (SigmaBar P) ∧ MonotoneConstraint (SigmaBar P) ∧
      interior (SigmaBar P) = {p : SymMat d × ℝ | Fbar P p.1 p.2 < 0} := by
  have hF := Fbar_props hd P ηmin ηmax hP hnb
  have hc := SigmaBar_props_continuous hd P ηmin ηmax hP hnb
  refine ⟨isClosed_le hc continuous_const, ?_, ?_⟩
  · intro M M' h h' hmem hM hh
    exact (hF.2.1 M M' h h' hM hh).trans hmem
  · refine Set.Subset.antisymm (fun p hp => ?_) ?_
    · have hle : Fbar P p.1 p.2 ≤ 0 := (interior_subset hp : p ∈ SigmaBar P)
      refine lt_of_le_of_ne hle fun h0 => ?_
      set c : ℝ → SymMat d × ℝ := fun δ => (addId p.1 δ, p.2 - δ) with hcdef
      have hcc : Continuous c := by
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_const.sub continuous_id)
        exact continuous_const.add (continuous_id.smul continuous_const)
      have hc0 : c 0 = p := by
        simp only [hcdef, Fbar_props_addId_zero, sub_zero]
      have hnhds : c ⁻¹' interior (SigmaBar P) ∈ 𝓝 (0 : ℝ) :=
        (isOpen_interior.preimage hcc).mem_nhds (show c 0 ∈ interior (SigmaBar P) by
          rw [hc0]; exact hp)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
      have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      have h4 : Fbar P (addId p.1 (ε / 2)) (p.2 - ε / 2) ≤ 0 :=
        (interior_subset (hball hmem) : c (ε / 2) ∈ SigmaBar P)
      have h5 := hF.1 p.1 p.2 (-(ε / 2))
      rw [neg_neg, ← sub_eq_add_neg, sub_neg_eq_add, h0, zero_add] at h5
      linarith
    · exact interior_maximal (fun p (hp : Fbar P p.1 p.2 < 0) => le_of_lt hp)
        (isOpen_lt hc continuous_const)

end DirectedSandpile
