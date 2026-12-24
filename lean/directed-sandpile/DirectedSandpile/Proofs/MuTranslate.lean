/-
Proves mu_translate, mu_union_le, mu_shift.
-/
import DirectedSandpile.Defs
import DirectedSandpile.Proofs.MuBasics
import DirectedSandpile.Proofs.mu_mono
import DirectedSandpile.Proofs.volume_slopes_eq_sum

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

open MeasureTheory Filter Topology
open scoped ENNReal

/-- Adding `sP` is the same as replacing `M` by `M - sI` and `h` by `h + s`. -/
private lemma muBasics_quadQ_addId (M : SymMat d) (h s : ℝ) (z : Pt d) :
    quadQ (addId M (-s)) (h + s) z = quadQ M h z - s * quadP z := by
  have hrow : ∀ i, ∑ j, (z.2 i : ℝ) * (addId M (-s)).1 i j * (z.2 j : ℝ) =
      (∑ j, (z.2 i : ℝ) * M.1 i j * (z.2 j : ℝ)) - s * (z.2 i : ℝ) ^ 2 := by
    intro i
    have e : ∀ j, (z.2 i : ℝ) * (addId M (-s)).1 i j * (z.2 j : ℝ) =
        (z.2 i : ℝ) * M.1 i j * (z.2 j : ℝ) +
          (if i = j then -s * (z.2 i : ℝ) * (z.2 j : ℝ) else 0) := by
      intro j
      show (z.2 i : ℝ) * (M.1 + (-s) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j * (z.2 j : ℝ) = _
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  simp only [quadQ, quadP]
  rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Lemma bounds (iv): the parameter `s` can be absorbed into `M` and `h`, and `μ` decreases
while `μ*` increases in `s`. -/
theorem mu_shift_of (h_mu_mono : type_of% @DirectedSandpile.mu_mono)
    (A : Finset (Pt d)) (ζ : Pt d → ℤ) (M : SymMat d) (h s : ℝ) :
    mu A ζ M h s = mu A ζ (addId M (-s)) (h + s) 0 ∧
      muStar A ζ M h s = muStar A ζ (addId M (-s)) (h + s) 0 ∧
      Antitone (fun s => mu A ζ M h s) ∧ Monotone (fun s => muStar A ζ M h s) := by
  have h1 : ∀ t : ℝ, mu A ζ M h t = mu A ζ (addId M (-t)) (h + t) 0 := fun t => by
    simp only [mu, muBasics_quadQ_addId, zero_mul, add_zero, sub_add]
  have h2 : ∀ t : ℝ, muStar A ζ M h t = muStar A ζ (addId M (-t)) (h + t) 0 := fun t => by
    simp only [muStar, muBasics_quadQ_addId, zero_mul, add_zero, sub_add]
  have hpsd : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → ((addId M (-t₁)).1 - (addId M (-t₂)).1).PosSemidef := by
    intro t₁ t₂ ht
    have e : (addId M (-t₁)).1 - (addId M (-t₂)).1 =
        (t₂ - t₁) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      show M.1 + (-t₁) • (1 : Matrix (Fin d) (Fin d) ℝ) - (M.1 + (-t₂) • 1) = _
      simp only [neg_smul, sub_smul]
      abel
    rw [e]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr ht)
  refine ⟨h1 s, h2 s, fun t₁ t₂ ht => ?_, fun t₁ t₂ ht => ?_⟩
  · show mu A ζ M h t₂ ≤ mu A ζ M h t₁
    rw [h1 t₁, h1 t₂]
    exact (h_mu_mono A ζ (addId M (-t₁)) (addId M (-t₂)) (h + t₁) (h + t₂) 0 (hpsd t₁ t₂ ht)
      (by linarith)).1
  · show muStar A ζ M h t₁ ≤ muStar A ζ M h t₂
    rw [h2 t₁, h2 t₂]
    exact (h_mu_mono A ζ (addId M (-t₁)) (addId M (-t₂)) (h + t₁) (h + t₂) 0 (hpsd t₁ t₂ ht)
      (by linarith)).2

theorem mu_translate (A : Finset (Pt d)) (ζ : Pt d → ℤ) (M : SymMat d) (h s : ℝ) (y : Pt d) :
    mu (A.image (· + y)) ζ M h s = mu A (shift y ζ) M h s :=
  mu_translate_of @DirectedSandpile.slopeAt_add_affine A ζ M h s y

theorem mu_union_le (A B : Finset (Pt d)) (ζ : Pt d → ℤ) (M : SymMat d) (h s : ℝ) :
    mu (A ∪ B) ζ M h s ≤ mu A ζ M h s + mu B ζ M h s :=
  mu_union_le_of @DirectedSandpile.slopes_restrict A B ζ M h s

theorem mu_shift (A : Finset (Pt d)) (ζ : Pt d → ℤ) (M : SymMat d) (h s : ℝ) :
    mu A ζ M h s = mu A ζ (addId M (-s)) (h + s) 0 ∧
      muStar A ζ M h s = muStar A ζ (addId M (-s)) (h + s) 0 ∧
      Antitone (fun s => mu A ζ M h s) ∧ Monotone (fun s => muStar A ζ M h s) :=
  mu_shift_of @DirectedSandpile.mu_mono A ζ M h s

end DirectedSandpile
