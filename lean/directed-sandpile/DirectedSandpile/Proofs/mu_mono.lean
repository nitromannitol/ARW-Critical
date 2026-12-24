-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Lemma bounds (iii), monotonicity in `(M, h)` (eq. mu-monotone, l. 670–673, 705–721).
-/
import DirectedSandpile.Defs
import DirectedSandpile.Proofs.MuBasics
import DirectedSandpile.Proofs.volume_slopes_eq_sum

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- `x ↦ Q(x') - Q(x) - Nx · (x' - x)` is half the form at `x' - x`. -/
private lemma mu_mono_expand (N : Matrix (Fin d) (Fin d) ℝ) (hN : ∀ i j, N j i = N i j)
    (a b : Fin d → ℝ) :
    (1 / 2) * (∑ i, ∑ j, b i * N i j * b j) - (1 / 2) * (∑ i, ∑ j, a i * N i j * a j)
      - ∑ i, (∑ j, N i j * a j) * (b i - a i)
      = (1 / 2) * ∑ i, ∑ j, (b i - a i) * N i j * (b j - a j) := by
  have hsym : ∑ i, ∑ j, a i * N i j * b j = ∑ i, ∑ j, b i * N i j * a j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hN]
    ring
  have h1 : ∑ i, (∑ j, N i j * a j) * (b i - a i)
      = (∑ i, ∑ j, b i * N i j * a j) - ∑ i, ∑ j, a i * N i j * a j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, (b i - a i) * N i j * (b j - a j)
      = (∑ i, ∑ j, b i * N i j * b j) - (∑ i, ∑ j, b i * N i j * a j)
        - (∑ i, ∑ j, a i * N i j * b j) + ∑ i, ∑ j, a i * N i j * a j := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, hsym]
  ring

private lemma mu_mono_mu (A : Finset (Pt d)) (ζ : Pt d → ℤ) (M M' : SymMat d) (h h' s : ℝ)
    (hM : (M.1 - M'.1).PosSemidef) (hh : h ≤ h') :
    mu A ζ M' h' s ≤ mu A ζ M h s := by
  refine iSup₂_le fun f hf => ?_
  refine le_trans ?_ (le_iSup₂ (f := fun (f : Pt d → ℤ) (_ : Subsol A ζ f) =>
    volume (slopes (fun z => (f z : ℝ) - quadQ M h z + s * quadP z) A)) f hf)
  set u : Pt d → ℝ := fun z => (f z : ℝ) - quadQ M h z + s * quadP z with hu
  set u' : Pt d → ℝ := fun z => (f z : ℝ) - quadQ M' h' z + s * quadP z with hu'
  rw [DirectedSandpile.volume_slopes_eq_sum u' A, DirectedSandpile.volume_slopes_eq_sum u A]
  refine Finset.sum_le_sum fun z _ => ?_
  set N : Matrix (Fin d) (Fin d) ℝ := M.1 - M'.1 with hNdef
  have hNs : ∀ i j, N j i = N i j := fun i j => (M.2.sub M'.2).apply i j
  set q : Rd d := WithLp.toLp 2 fun i => ∑ j, N i j * (z.2 j : ℝ) with hq
  set c : ℝ := (quadQ M h z - quadQ M' h' z) - inner ℝ q (toRd z.2) with hc
  have hg : ∀ w : Pt d, quadQ M h w - quadQ M' h' w
      = (1 / 2) * (∑ i, ∑ j, (w.2 i : ℝ) * N i j * (w.2 j : ℝ)) + (h - h') * (w.1 : ℝ) := by
    intro w
    have : ∑ i, ∑ j, (w.2 i : ℝ) * N i j * (w.2 j : ℝ)
        = (∑ i, ∑ j, (w.2 i : ℝ) * M.1 i j * (w.2 j : ℝ))
          - ∑ i, ∑ j, (w.2 i : ℝ) * M'.1 i j * (w.2 j : ℝ) := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hNdef, Matrix.sub_apply]
      ring
    rw [this]
    unfold quadQ
    ring
  have hin : ∀ y : Site d, inner ℝ q (toRd y) = ∑ i, (∑ j, N i j * (z.2 j : ℝ)) * (y i : ℝ) := by
    intro y
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hq, toRd, mul_comm]
  -- the affine function lies below `g` up to the time of `z`
  have hbelow : ∀ w : Pt d, w.1 ≤ z.1 → u w + (inner ℝ q (toRd w.2) + c) ≤ u' w := by
    intro w hw
    have key : inner ℝ q (toRd w.2) - inner ℝ q (toRd z.2)
        ≤ (quadQ M h w - quadQ M' h' w) - (quadQ M h z - quadQ M' h' z) := by
      have hlin : inner ℝ q (toRd w.2) - inner ℝ q (toRd z.2)
          = ∑ i, (∑ j, N i j * (z.2 j : ℝ)) * ((w.2 i : ℝ) - (z.2 i : ℝ)) := by
        rw [hin, hin, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hpsd : 0 ≤ ∑ i, ∑ j, ((w.2 i : ℝ) - (z.2 i : ℝ)) * N i j
          * ((w.2 j : ℝ) - (z.2 j : ℝ)) := by
        have := hM.dotProduct_mulVec_nonneg (fun i => (w.2 i : ℝ) - (z.2 i : ℝ))
        simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, ← hNdef] using this
      have ht : 0 ≤ (h - h') * ((w.1 : ℝ) - (z.1 : ℝ)) := by
        have : (w.1 : ℝ) ≤ (z.1 : ℝ) := by exact_mod_cast hw
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have hex := mu_mono_expand N hNs (fun i => (z.2 i : ℝ)) (fun i => (w.2 i : ℝ))
      rw [hg, hg, hlin]
      nlinarith [hex, hpsd, ht]
    simp only [hu, hu', hc]
    linarith
  have hat : u z + (inner ℝ q (toRd z.2) + c) = u' z := by
    simp only [hu, hu', hc]
    ring
  have hsub : slopeAt u' z A ⊆ slopeAt (fun w => u w + (inner ℝ q (toRd w.2) + c)) z A := by
    rintro p ⟨h1, h2, h3⟩
    refine ⟨fun w hw ht => le_trans (hbelow w ht.le) (h1 w hw ht), ?_, fun w hw ht => ?_⟩
    · exact le_of_le_of_eq h2 hat.symm
    · have := h3 w hw ht
      have := hbelow w ht.le
      linarith
  rw [DirectedSandpile.slopeAt_add_affine] at hsub
  refine le_trans (measure_mono hsub) (le_of_eq ?_)
  have : (volume : Measure (Rd d × ℝ)).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [Set.image_add_right, measure_preimage_add_right]

theorem mu_mono (A : Finset (Pt d)) (ζ : Pt d → ℤ) (M M' : SymMat d) (h h' s : ℝ)
    (hM : (M.1 - M'.1).PosSemidef) (hh : h ≤ h') :
    mu A ζ M' h' s ≤ mu A ζ M h s ∧ muStar A ζ M h s ≤ muStar A ζ M' h' s := by
  refine ⟨mu_mono_mu A ζ M M' h h' s hM hh, ?_⟩
  rw [DirectedSandpile.muStar_eq_mu A ζ M h s, DirectedSandpile.muStar_eq_mu A ζ M' h' s]
  refine mu_mono_mu A _ (negS M') (negS M) (-h') (-h) (-s) ?_ (neg_le_neg hh)
  have : (negS M').1 - (negS M).1 = M.1 - M'.1 := by
    show -M'.1 - -M.1 = M.1 - M'.1
    abel
  rw [this]
  exact hM

end DirectedSandpile
