-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
`A ↦ μ(A, η)` is bounded, subadditive, covariant and measurable (eq. m, l. 751–756).
-/
import DirectedSandpile.Defs
import DirectedSandpile.Proofs.MuBasics
import DirectedSandpile.Proofs.mu_le_sum
import DirectedSandpile.Proofs.MuTranslate

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- A function on `clos A`, extended by zero. -/
private def mu_subaddFn_ext (A : Finset (Pt d)) (g : (clos A) → ℤ) : Pt d → ℤ :=
  fun z => if h : z ∈ clos A then g ⟨z, h⟩ else 0

private lemma mu_subaddFn_slopes_congr (u u' : Pt d → ℝ) (A : Finset (Pt d))
    (h : ∀ z ∈ clos A, u z = u' z) : slopes u A = slopes u' A := by
  refine Set.iUnion₂_congr fun z hz => ?_
  have hz' : z ∈ clos A := Finset.mem_union_left _ hz
  ext q
  simp only [slopeAt, Set.mem_ofPred_eq]
  refine and_congr (forall₂_congr fun z' hz'' => by rw [h z' hz''])
    (and_congr (by rw [h z hz']) (forall₂_congr fun z' hz'' => by rw [h z' hz'', h z hz']))

private lemma mu_subaddFn_subsol_congr (f f' : Pt d → ℤ) (A : Finset (Pt d)) (ζ : Pt d → ℤ)
    (h : ∀ z ∈ clos A, f z = f' z) (hf : Subsol A ζ f) : Subsol A ζ f' := by
  intro z hz
  have hp : ∀ w ∈ parents z, f w = f' w := fun w hw =>
    h w (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, hz, hw⟩))
  have h0 : f z = f' z := h z (Finset.mem_union_left _ hz)
  have h1 : f (z.1 - 1, z.2) = f' (z.1 - 1, z.2) := hp _ (by simp [parents])
  have h2 : nbr (fun y => f (z.1 - 1, y)) z.2 = nbr (fun y => f' (z.1 - 1, y)) z.2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha := hp (z.1 - 1, z.2 + unit i) (by
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩)
      simp)
    have hb := hp (z.1 - 1, z.2 - unit i) (by
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩)
      simp)
    simp only [ha, hb]
  have := hf z hz
  unfold T at this ⊢
  rwa [← h0, ← h1, ← h2]

private lemma mu_subaddFn_meas (A : Finset (Pt d)) (M : SymMat d) (h s : ℝ) :
    Measurable (fun η : Config d => mu A η M h s) := by
  set V : ((clos A) → ℤ) → ℝ≥0∞ := fun g =>
    volume (slopes (fun z => (mu_subaddFn_ext A g z : ℝ) - quadQ M h z + s * quadP z) A) with hV
  have key : (fun η : Config d => mu A η M h s) = fun η =>
      ⨆ g : (clos A) → ℤ,
        {η : Config d | Subsol A η (mu_subaddFn_ext A g)}.indicator (fun _ => V g) η := by
    funext η
    refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup_le fun g => ?_)
    · have he : ∀ z ∈ clos A, f z = mu_subaddFn_ext A (fun w => f w.1) z := fun z hz => by
        simp [mu_subaddFn_ext, hz]
      have hm : η ∈ {η : Config d | Subsol A η (mu_subaddFn_ext A (fun w => f w.1))} :=
        mu_subaddFn_subsol_congr f _ A η he hf
      refine le_iSup_of_le (fun w => f w.1) ?_
      rw [Set.indicator_of_mem hm]
      refine le_of_eq (congrArg volume (mu_subaddFn_slopes_congr _ _ A fun z hz => ?_))
      rw [← he z hz]
    · by_cases hm : η ∈ {η : Config d | Subsol A η (mu_subaddFn_ext A g)}
      · rw [Set.indicator_of_mem hm]
        exact le_iSup₂ (f := fun (f : Pt d → ℤ) (_ : Subsol A η f) =>
          volume (slopes (fun z => (f z : ℝ) - quadQ M h z + s * quadP z) A))
          (mu_subaddFn_ext A g) hm
      · rw [Set.indicator_of_notMem hm]
        exact zero_le
  rw [key]
  refine Measurable.iSup fun g => measurable_const.indicator ?_
  have hS : {η : Config d | Subsol A η (mu_subaddFn_ext A g)} =
      ⋂ z ∈ A, (fun η : Config d => η z) ⁻¹' {n : ℤ | 0 ≤ T (mu_subaddFn_ext A g) z + n} := by
    ext η
    simp [Subsol]
  rw [hS]
  exact Finset.measurableSet_biInter A fun z _ =>
    (measurable_pi_apply z) (MeasurableSet.of_discrete)

theorem mu_subaddFn (ηmin ηmax : ℤ) (M : SymMat d) (h s : ℝ) :
    (∀ (A : Finset (Pt d)) (η : Config d), mu A η M h s ≠ ⊤ ∧ muStar A η M h s ≠ ⊤) ∧
    ∃ C : ℝ, 0 ≤ C ∧ SubaddFn ηmin ηmax C (fun A η => (mu A η M h s).toReal) ∧
      SubaddFn ηmin ηmax C (fun A η => (muStar A η M h s).toReal) := by
  have hstar : ∀ (A : Finset (Pt d)) (η : Config d), muStar A η M h s =
      mu A (fun z => 2 * (d : ℤ) - η z) (negS M) (-h) (-s) := fun A η =>
    DirectedSandpile.muStar_eq_mu A η M h s
  have hfin : ∀ (A : Finset (Pt d)) (η : Config d) (N : SymMat d) (a b : ℝ),
      mu A η N a b ≠ ⊤ := fun A η N a b =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (DirectedSandpile.mu_le_sum A η N a b)
  have hfin' : ∀ (A : Finset (Pt d)) (η : Config d), muStar A η M h s ≠ ⊤ := fun A η => by
    rw [hstar]
    exact hfin _ _ _ _ _
  refine ⟨fun A η => ⟨hfin _ _ _ _ _, hfin' A η⟩, ?_⟩
  set B : ℝ := |(ηmin : ℝ)| + |(ηmax : ℝ)| + 2 * (d : ℝ) + |Matrix.trace M.1| +
    (2 * (d : ℝ) + 1) * |h| + (3 * (d : ℝ) + 1) * |s| with hB
  have hB0 : 0 ≤ B := by positivity
  set C : ℝ := 1 / (2 * (d : ℝ) + 1) * B ^ (d + 1) with hC
  have hC0 : 0 ≤ C := by positivity
  -- the bound of `mu_le_sum` when every term is at most `B`
  have hle : ∀ (A : Finset (Pt d)) (ζ : Pt d → ℤ) (N : SymMat d) (a b : ℝ),
      (∀ z ∈ A, (ζ z : ℝ) + Matrix.trace N.1 - (2 * (d : ℝ) + 1) * a -
        (3 * (d : ℝ) + 1) * b ≤ B) → (mu A ζ N a b).toReal ≤ C * A.card := by
    intro A ζ N a b hk
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (DirectedSandpile.mu_le_sum A ζ N a b)
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun z _ => pow_nonneg (le_max_left _ _) _))] at h1
    have h2 : (∑ z ∈ A, max 0 ((ζ z : ℝ) + Matrix.trace N.1 - (2 * (d : ℝ) + 1) * a -
        (3 * (d : ℝ) + 1) * b) ^ (d + 1)) ≤ ∑ _z ∈ A, B ^ (d + 1) :=
      Finset.sum_le_sum fun z hz =>
        pow_le_pow_left₀ (le_max_left _ _) (max_le hB0 (hk z hz)) _
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    refine le_trans h1 (le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) (le_of_eq ?_))
    rw [hC]
    ring
  have hrange : ∀ (η : Config d), Bdd ηmin ηmax η → ∀ z,
      -|(ηmin : ℝ)| ≤ (η z : ℝ) ∧ (η z : ℝ) ≤ |(ηmax : ℝ)| := by
    intro η hη z
    obtain ⟨h1, h2⟩ := hη z
    have h1' : (ηmin : ℝ) ≤ (η z : ℝ) := by exact_mod_cast h1
    have h2' : (η z : ℝ) ≤ (ηmax : ℝ) := by exact_mod_cast h2
    exact ⟨le_trans (neg_abs_le _) h1', le_trans h2' (le_abs_self _)⟩
  have htr1 := le_abs_self (Matrix.trace M.1)
  have htr2 := neg_le_abs (Matrix.trace M.1)
  have hh1 : -(2 * (d : ℝ) + 1) * h ≤ (2 * (d : ℝ) + 1) * |h| := by
    have := mul_le_mul_of_nonneg_left (neg_le_abs h) (show (0 : ℝ) ≤ 2 * (d : ℝ) + 1 by positivity)
    linarith
  have hh2 : (2 * (d : ℝ) + 1) * h ≤ (2 * (d : ℝ) + 1) * |h| :=
    mul_le_mul_of_nonneg_left (le_abs_self h) (by positivity)
  have hs1 : -(3 * (d : ℝ) + 1) * s ≤ (3 * (d : ℝ) + 1) * |s| := by
    have := mul_le_mul_of_nonneg_left (neg_le_abs s) (show (0 : ℝ) ≤ 3 * (d : ℝ) + 1 by positivity)
    linarith
  have hs2 : (3 * (d : ℝ) + 1) * s ≤ (3 * (d : ℝ) + 1) * |s| :=
    mul_le_mul_of_nonneg_left (le_abs_self s) (by positivity)
  have hd : (0 : ℝ) ≤ 2 * (d : ℝ) := by positivity
  refine ⟨C, hC0, ?_, ?_⟩
  · refine
      { meas := fun A => (mu_subaddFn_meas A M h s).ennreal_toReal
        nonneg := fun _ _ => ENNReal.toReal_nonneg
        le := fun A η hη => hle A η M h s fun z _ => ?_
        empty := fun η => ?_
        union := fun A A' η => ?_
        cov := fun y A η => ?_ }
    · have := (hrange η hη z).2
      have := abs_nonneg (ηmin : ℝ)
      linarith
    · have h0 : mu (∅ : Finset (Pt d)) η M h s = 0 := by
        have := DirectedSandpile.mu_le_sum (∅ : Finset (Pt d)) η M h s
        simpa using this
      simp [h0]
    · exact ENNReal.toReal_le_add (DirectedSandpile.mu_union_le A A' η M h s)
        (hfin _ _ _ _ _) (hfin _ _ _ _ _)
    · exact congrArg ENNReal.toReal (DirectedSandpile.mu_translate A η M h s y)
  · refine
      { meas := fun A => ?_
        nonneg := fun _ _ => ENNReal.toReal_nonneg
        le := fun A η hη => ?_
        empty := fun η => ?_
        union := fun A A' η => ?_
        cov := fun y A η => ?_ }
    · have hflip : Measurable (fun (η : Config d) (z : Pt d) => 2 * (d : ℤ) - η z) :=
        measurable_pi_iff.2 fun z =>
          (Measurable.of_discrete (f := fun n : ℤ => 2 * (d : ℤ) - n)).comp (measurable_pi_apply z)
      have := ((mu_subaddFn_meas A (negS M) (-h) (-s)).comp hflip).ennreal_toReal
      simp only [hstar]
      exact this
    · simp only [hstar]
      refine hle A _ (negS M) (-h) (-s) fun z _ => ?_
      have htr : Matrix.trace (negS M).1 = -Matrix.trace M.1 := Matrix.trace_neg _
      rw [htr]
      have h1 := (hrange η hη z).1
      have := abs_nonneg (ηmax : ℝ)
      push_cast
      linarith
    · have h0 : muStar (∅ : Finset (Pt d)) η M h s = 0 := by
        rw [hstar]
        have := DirectedSandpile.mu_le_sum (∅ : Finset (Pt d))
          (fun z => 2 * (d : ℤ) - η z) (negS M) (-h) (-s)
        simpa using this
      simp [h0]
    · simp only [hstar]
      exact ENNReal.toReal_le_add (DirectedSandpile.mu_union_le A A' _ (negS M) (-h) (-s))
        (hfin _ _ _ _ _) (hfin _ _ _ _ _)
    · simp only [hstar]
      exact congrArg ENNReal.toReal
        (DirectedSandpile.mu_translate A (fun z => 2 * (d : ℤ) - η z) (negS M) (-h) (-s) y)

end DirectedSandpile
