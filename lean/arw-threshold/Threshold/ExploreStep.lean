/-
The entropy bound for the range: the bound for bits asked one at a time, applied to the
exploration of the range (l. 211-214).
-/
import Threshold.Pieces
import ArwDensity.StackProb

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

private lemma klBern_nonneg' {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ klBern p q := by
  have key : ∀ x y : ℝ, 0 < x → 0 < y → x - y ≤ x * Real.log (x / y) := by
    intro x y hx hy
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (div_pos hx hy)) hx.le
    rwa [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ hx.ne'] at h
  have h1 := key p q hp.1 hq.1
  have h2 := key (1 - p) (1 - q) (sub_pos.2 hp.2) (sub_pos.2 hq.2)
  unfold klBern
  linarith

/-- The entropy bound for the range, from the bound for adaptive questions. -/
theorem ExploreStep_holds : ExploreStep := by
  intro hA hE hM hLA hBS hG d lam hd hlam n hn r t hr ht
  obtain ⟨next, A, hsome, hnext, hsec, hlen, hdist, henv⟩ := hE hLA hBS d n hd hn
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (stacksLaw d lam) := by
    unfold stacksLaw
    infer_instance
  have key := hA (Site d) (Site d → ℕ → Instr d) (stacksLaw d lam) next n A hsome hnext hsec
    hlen hdist r t hr ht
  change klBern
      ((law d lam r).real {ω : Env d | (ω.2, answers (next ω.2) ω.1 n) ∈ A})
      ((law d lam t).real {ω : Env d | (ω.2, answers (next ω.2) ω.1 n) ∈ A})
    ≤ klBern r t * ∫ ω : Env d, ((answers (next ω.2) ω.1 n).length : ℝ) ∂law d lam r at key
  have hr' := Set.Ioo_subset_Icc_self hr
  have ht' := Set.Ioo_subset_Icc_self ht
  have hev : ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
      (law d lam ρ).real {ω : Env d | (ω.2, answers (next ω.2) ω.1 n) ∈ A}
        = Pr d lam ρ {ω | (n : ℕ∞) ≤ R ω} := by
    intro ρ hρ
    refine measureReal_congr ?_
    filter_upwards [hG d lam ρ hd hlam hρ] with ω hω
    exact propext (henv ω hω).1.symm
  rw [hev r hr', hev t ht'] at key
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (klBern_nonneg' hr ht))
  obtain ⟨hprob, hR, -⟩ := hM d lam r hd hlam hr'
  have hint : Integrable (fun ω : Env d => ((min (R ω) n).toNat : ℝ) - 1) (law d lam r) := by
    have hg : Measurable fun x : ℕ∞ => ((min x n).toNat : ℝ) - 1 := measurable_of_countable _
    refine Integrable.of_bound (hg.comp hR).aestronglyMeasurable ((n : ℝ) + 1)
      (ae_of_all _ fun ω => ?_)
    have h : (min (R ω) n).toNat ≤ n := ENat.toNat_le_of_le_natCast (min_le_right _ _)
    have h' : ((min (R ω) n).toNat : ℝ) ≤ n := by exact_mod_cast h
    have h0 : (0 : ℝ) ≤ (min (R ω) n).toNat := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => Nat.cast_nonneg _) hint ?_
  filter_upwards [hG d lam r hd hlam hr'] with ω hω
  have h := (henv ω hω).2
  have hne : min (R ω) (n : ℕ∞) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top n) (min_le_right _ _)
  rw [← ENat.natCast_toNat hne] at h
  have h' : (answers (next ω.2) ω.1 n).length + 1 ≤ (min (R ω) n).toNat := by
    exact_mod_cast h
  have h'' : ((answers (next ω.2) ω.1 n).length : ℝ) + 1 ≤ (min (R ω) n).toNat := by
    exact_mod_cast h'
  linarith

end ArwThreshold
