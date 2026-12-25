import StoredChipsThreshold.KilledWalkVisits

/-!
The characteristic function of the visits of one walk: for roots of unity `σ` of order
`a` on a finite set `V`, the mean `v x` of the product of `σ` over the visits of one walk from `x`
has norm at most `1`, is `1` outside `V`, and satisfies `v = σ (P v)` on `V`.

The implication in `ThresholdFromClaims` also takes the bound on the Green function; it is not used
here.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred poissonInput)

namespace HeightStacks.Threshold

namespace Characters

variable {d : ℕ}

/-! ### The product over the visits -/

/-- The product of `σ` over the visits of one walk from `y`. -/
noncomputable def chi [NeZero d] (V : Finset (Site d)) (σ : Site d → ℂ) (y : Site d)
    (e : DirSt d) : ℂ :=
  ∏ z ∈ V, σ z ^ (walkVisits V (Pi.single y 1) e z).toNat

lemma measurable_chi (h1 : JumpCountEquation) [NeZero d] (V : Finset (Site d)) (σ : Site d → ℂ)
    (y : Site d) :
    Measurable (chi V σ y) := by
  unfold chi
  simp only [walk_eq]
  refine Finset.measurable_prod _ fun z _ => ?_
  have hm : Measurable fun e : DirSt d => jumps V (Pi.single y 1) e (zb (d := d)) z :=
    Measurable.comp (g := fun ω : DirSt d × HtSt rule d => jumps V (Pi.single y 1) ω.1 ω.2 z)
      (f := fun e : DirSt d => (e, (zb : HtSt rule d)))
      (((h1 rule d).2.2.2.1 V (Pi.single y 1) (fun _ => 0)).1 z) measurable_prodMk_right
  exact (measurable_of_countable fun n : ℕ∞ => σ z ^ n.toNat).comp hm

lemma norm_chi [NeZero d] (V : Finset (Site d)) (σ : Site d → ℂ) (hσ : ∀ z ∈ V, ‖σ z‖ = 1)
    (y : Site d) (e : DirSt d) : ‖chi V σ y e‖ = 1 := by
  unfold chi
  rw [norm_prod]
  exact Finset.prod_eq_one fun z hz => by rw [norm_pow, hσ z hz, one_pow]

end Characters

open Characters in
/-- **`CharacterEquation`**. -/
theorem characterEquation_holds : JumpCountEquation → StoredStabilizationFinite →
    CharacterEquation := by
  intro h1 h7 d _ V a ha σ hσ
  have hprob : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  have hn : ∀ z ∈ V, ‖σ z‖ = 1 := fun z hz =>
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega : a ≠ 0)).1
      (by rw [← norm_pow, hσ z hz, norm_one])
  have hchi : ∀ y, charMean V σ y = ∫ e, chi V σ y e ∂dirLaw d := fun _ => rfl
  refine ⟨fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hchi]
    refine (norm_integral_le_of_norm_le_const (C := 1)
      (ae_of_all _ fun e => (norm_chi V σ hn x e).le)).trans ?_
    simp
  · have hfin : ∀ᵐ e ∂dirLaw d, ∀ b : Fin d × Bool, ∀ z,
        walkVisits V (Pi.single (nbr x b) 1) (after e (Pi.single x 1)) z ≠ ⊤ := by
      refine ae_all_iff.2 fun b => ae_of_ae_map (measurable_after (Pi.single x 1)).aemeasurable
        (p := fun e => ∀ z, walkVisits V (Pi.single (nbr x b) 1) e z ≠ ⊤) ?_
      rw [after_law h1 h7]
      exact (h7 d V 0 (Pi.single (nbr x b) 1)).1
    have hstep : ∀ᵐ e ∂dirLaw d,
        chi V σ x e = σ x * chi V σ (nbr x (e x 0)) (after e (Pi.single x 1)) := by
      filter_upwards [hfin] with e he
      have h1x : ∏ z ∈ V, σ z ^ (Pi.single x 1 : Site d → ℕ) z = σ x := by
        rw [Finset.prod_eq_single x]
        · rw [Pi.single_eq_same, pow_one]
        · exact fun z _ hz => by rw [Pi.single_eq_of_ne hz, pow_zero]
        · exact fun h => absurd hx h
      unfold chi
      rw [← h1x, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun z _ => ?_
      rw [walk_one h1 V x hx e z, ENat.toNat_add (ENat.natCast_ne_top _) (he _ z),
        ENat.toNat_natCast,
        pow_add]
    have hA : ∀ b : Fin d × Bool, MeasurableSet {e : DirSt d | e x 0 = b} := fun b =>
      (measurableSet_singleton b).preimage
        ((measurable_pi_apply 0).comp (measurable_pi_apply x))
    have hint : ∀ b : Fin d × Bool,
        Integrable (fun e => chi V σ (nbr x b) (after e (Pi.single x 1))) (dirLaw d) := fun b =>
      Integrable.of_bound
        ((measurable_chi h1 V σ _).comp (measurable_after _)).aestronglyMeasurable 1
        (ae_of_all _ fun e => (norm_chi V σ hn _ _).le)
    have hsplit : (fun e : DirSt d => chi V σ (nbr x (e x 0)) (after e (Pi.single x 1)))
        = fun e => ∑ b : Fin d × Bool, {e : DirSt d | e x 0 = b}.indicator
            (fun e => chi V σ (nbr x b) (after e (Pi.single x 1))) e := by
      funext e
      rw [Finset.sum_eq_single (e x 0)]
      · rw [Set.indicator_of_mem (by rfl)]
      · exact fun b _ hb => Set.indicator_of_notMem (fun h => hb h.symm) _
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [hchi, integral_congr_ae hstep, integral_const_mul, hsplit,
      integral_finsetSum _ fun b _ => (hint b).indicator (hA b)]
    congr 1
    unfold nbrAvgC
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_indicator (hA b),
      ← integral_map (measurable_after (Pi.single x 1)).aemeasurable
        (measurable_chi h1 V σ _).aestronglyMeasurable,
      first_jump h1 h7, integral_smul_measure, ← hchi, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Complex.real_smul, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    push_cast
    ring
  · have h : ∀ e, chi V σ x e = 1 := fun e => by
      unfold chi
      refine Finset.prod_eq_one fun z _ => ?_
      rw [walk_zero V (Pi.single x 1) e
        (fun w hw => Pi.single_eq_of_ne (fun h => hx (by rw [← h]; exact hw)) _) z]
      simp
    rw [hchi]
    simp [h]

end HeightStacks.Threshold
