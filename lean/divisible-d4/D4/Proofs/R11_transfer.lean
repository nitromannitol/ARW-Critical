/-
The law of the right side of the theorem is the same on every space carrying the
two fields.  It holds at finite cutoffs and passes to the two limits.
-/
import D4.Proofs.Shared.Transfer

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The limit pairing written through the pairing of `W` over a compact set. -/
private lemma R11_transfer_limit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ)
    (W : ℝ → Ω → E4 → ℝ) (T : ℝ) {K : Set E4}
    (hW : MemLp (fun q : Ω × E4 => W T q.1 q.2) 1 (P.prod (volume.restrict K)))
    {φ : E4 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hKφ : ∀ x, x ∉ K → φ x = 0) :
    ∀ᵐ ω ∂P, limitPairing P F Xlim W T φ ω =
      (∫ x in K, W T ω x * φ x) - (∫ ω', (∫ x in K, W T ω' x * φ x) ∂P)
        - Xlim φ ω - ∫ x, F x ω * φ x := by
  obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuous hφ
  have hWi : Integrable (fun q : Ω × E4 => W T q.1 q.2 * φ q.2)
      (P.prod (volume.restrict K)) :=
    (memLp_one_iff_integrable.1 hW).mul_bdd (c := C)
      (hφ.measurable.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun q => hC q.2)
  have hWi1 : Integrable (fun q : Ω × E4 => W T q.1 q.2) (P.prod (volume.restrict K)) :=
    memLp_one_iff_integrable.1 hW
  have hmean : IntegrableOn (fun x => (∫ ω', W T ω' x ∂P) * φ x) K := by
    exact hWi1.integral_prod_right.mul_bdd (c := C) hφ.aestronglyMeasurable
      (ae_of_all _ fun x => hC x)
  have hswap : ∫ x in K, (∫ ω', W T ω' x ∂P) * φ x
      = ∫ ω', (∫ x in K, W T ω' x * φ x) ∂P := by
    rw [integral_integral_swap (f := fun ω' x => W T ω' x * φ x) hWi]
    exact integral_congr_ae (ae_of_all _ fun x => (integral_mul_const _ _).symm)
  filter_upwards [hWi.prod_right_ae] with ω hω
  unfold limitPairing
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
    (f := fun x => (W T ω x - ∫ ω', W T ω' x ∂P) * φ x)
    (fun x hx => by rw [hKφ x hx, mul_zero]), ← hswap, ← integral_sub hω hmean]
  congr 2
  exact integral_congr_ae (ae_of_all _ fun x => sub_mul _ _ _)

theorem R11_transfer_holds (h1 : H07_measurable) (h2 : R16_transfer) (h3 : M04_properties)
    (h4 : S13_pinnedGrowth) : R11_transfer := by
  intro χ hχ Ω _ P _ X F hin Xlim D v W h Ω' _ P' _ X' F' hin' Xlim' D' v' W' h' T hT m φ hφt
  have hφ : ∀ i, Continuous (φ i) := fun i => (hφt i).1.continuous
  have hφc : ∀ i, HasCompactSupport (φ i) := fun i => (hφt i).2.1
  set K : Set E4 := ⋃ i, tsupport (φ i) with hKdef
  have hK : IsCompact K := isCompact_iUnion fun i => hφc i
  have hKφ : ∀ i x, x ∉ K → φ i x = 0 := fun i x hx =>
    image_eq_zero_of_notMem_tsupport fun h5 => hx (Set.mem_iUnion.2 ⟨i, h5⟩)
  obtain ⟨u, hu, ZA, hZ, hZA⟩ := Transfer_side h1 h3 h4 χ hχ Ω P X F hin Xlim D v W h
    (fun _ : Fin m => T) (fun _ => hT) φ hφ hφc K hK hKφ
  obtain ⟨u', hu', ZA', hZ', hZA'⟩ := Transfer_side h1 h3 h4 χ hχ Ω' P' X' F' hin'
    Xlim' D' v' W' h' (fun _ : Fin m => T) (fun _ => hT) φ hφ hφc K hK hKφ
  have hlp : ∀ i, ∀ᵐ ω ∂P, limitPairing P F Xlim W T (φ i) ω =
      (∫ x in K, W T ω x * φ i x) - (∫ ω', (∫ x in K, W T ω' x * φ i x) ∂P)
        - Xlim (φ i) ω - ∫ x, F x ω * φ i x := by
    obtain ⟨wA, hlim, -⟩ := h.limits T hT
    exact fun i => R11_transfer_limit F Xlim W T (hlim K hK).2.2.1 (hφ i) (hφc i) (hKφ i)
  have hlp' : ∀ i, ∀ᵐ ω ∂P', limitPairing P' F' Xlim' W' T (φ i) ω =
      (∫ x in K, W' T ω x * φ i x) - (∫ ω', (∫ x in K, W' T ω' x * φ i x) ∂P')
        - Xlim' (φ i) ω - ∫ x, F' x ω * φ i x := by
    obtain ⟨wA, hlim, -⟩ := h'.limits T hT
    exact fun i => R11_transfer_limit F' Xlim' W' T (hlim K hK).2.2.1 (hφ i) (hφc i) (hKφ i)
  -- the two positive parts of the tests
  set Φ : Fin (m + m) → E4 → ℝ :=
    Fin.append (fun i x => max (φ i x) 0) (fun i x => max (-φ i x) 0) with hΦ
  have hΦl : ∀ i x, Φ (Fin.castAdd m i) x = max (φ i x) 0 := fun i x => by
    rw [hΦ, Fin.append_left]
  have hΦr : ∀ i x, Φ (Fin.natAdd m i) x = max (-φ i x) 0 := fun i x => by
    rw [hΦ, Fin.append_right]
  have hΦc : ∀ j, Continuous (Φ j) ∧ HasCompactSupport (Φ j) := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have e : Φ (Fin.castAdd m i) = fun x => max (φ i x) 0 := funext (hΦl i)
      rw [e]
      exact ⟨(hφ i).max continuous_const,
        (hφc i).comp_left (g := fun t : ℝ => max t 0) (by simp)⟩
    · have e : Φ (Fin.natAdd m i) = fun x => max (-φ i x) 0 := funext (hΦr i)
      rw [e]
      exact ⟨(hφ i).neg.max continuous_const,
        (hφc i).comp_left (g := fun t : ℝ => max (-t) 0) (by simp)⟩
  have hΦ0 : ∀ j x, 0 ≤ Φ j x := by
    intro j x
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [hΦl]; exact le_max_right _ _
    · rw [hΦr]; exact le_max_right _ _
  have hfin : ∀ n A : ℕ, IdentDistrib
      (fun ω => (Transfer_Z φ A (fun _ => u n A ω T),
        ((fun j => ∫ x, F x ω * φ j x), (fun j => Xlim (φ j) ω))))
      (fun ω => (Transfer_Z φ A (fun _ => u' n A ω T),
        ((fun j => ∫ x, F' x ω * φ j x), (fun j => Xlim' (φ j) ω)))) P P' := by
    intro n A
    have hbn : 1 ≤ n + 1 := by omega
    have h16 := h2 χ hχ Ω P X F hin Xlim D h.scaleLimit h.barrier Ω' P' X' F' hin' Xlim' D'
      h'.scaleLimit h'.barrier (m + m) (fun _ => n + 1) (fun _ => (A : ℝ)) (fun _ => T) Φ
      (fun _ => hbn) hΦc hΦ0 m φ hφt (fun _ => u n A) (fun _ => u' n A)
      (fun _ => hu n A) (fun _ => hu' n A)
    set G : (Fin (m + m) → ℝ≥0∞) × (Fin m → ℝ) × (Fin m → ℝ) →
        (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) := fun p =>
      (fun i => (p.1 (Fin.castAdd m i)).toReal - (p.1 (Fin.natAdd m i)).toReal
        - A * ∫ x, φ i x, p.2) with hG
    have hGm : Measurable G := by
      rw [hG]
      refine Measurable.prodMk (Measurable.of_eval fun i => ?_) measurable_snd
      exact ((((measurable_pi_apply _).comp measurable_fst).ennreal_toReal).sub
        (((measurable_pi_apply _).comp measurable_fst).ennreal_toReal)).sub_const _
    have h17 := h16.comp hGm
    simp only [Function.comp_def, hG, hΦl, hΦr] at h17
    unfold Transfer_Z
    exact h17
  have hlimA : ∀ A : ℕ, IdentDistrib
      (fun ω => (ZA A ω, ((fun j => ∫ x, F x ω * φ j x), (fun j => Xlim (φ j) ω))))
      (fun ω => (ZA' A ω, ((fun j => ∫ x, F' x ω * φ j x), (fun j => Xlim' (φ j) ω)))) P P' := by
    intro A
    refine Transfer_identLimit (fun ε hε => ?_) (fun ε hε => ?_) (fun n => hfin n A)
    · simpa [Prod.edist_eq] using hZ A ε hε
    · simpa [Prod.edist_eq] using hZ' A ε hε
  have hlimW : IdentDistrib
      (fun ω => ((fun i => ∫ x in K, W T ω x * φ i x),
        ((fun j => ∫ x, F x ω * φ j x), (fun j => Xlim (φ j) ω))))
      (fun ω => ((fun i => ∫ x in K, W' T ω x * φ i x),
        ((fun j => ∫ x, F' x ω * φ j x), (fun j => Xlim' (φ j) ω)))) P P' := by
    refine Transfer_identLimit (fun ε hε => ?_) (fun ε hε => ?_) hlimA
    · simpa [Prod.edist_eq] using hZA ε hε
    · simpa [Prod.edist_eq] using hZA' ε hε
  have hmean : ∀ i, ∫ ω, (∫ x in K, W T ω x * φ i x) ∂P
      = ∫ ω, (∫ x in K, W' T ω x * φ i x) ∂P' := fun i =>
    (hlimW.comp ((measurable_pi_apply i).comp measurable_fst)).integral_eq
  set c : Fin m → ℝ := fun i => ∫ ω, (∫ x in K, W T ω x * φ i x) ∂P with hc
  set H : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) → (Fin m → ℝ) :=
    fun p i => p.1 i - c i - p.2.2 i - p.2.1 i with hH
  have hHm : Measurable H := by
    rw [hH]
    refine Measurable.of_eval fun i => ?_
    exact ((((measurable_pi_apply i).comp measurable_fst).sub_const _).sub
      ((measurable_pi_apply i).comp measurable_snd.snd)).sub
      ((measurable_pi_apply i).comp measurable_snd.fst)
  have e1 : (fun ω i => limitPairing P F Xlim W T (φ i) ω) =ᵐ[P]
      fun ω => H ((fun i => ∫ x in K, W T ω x * φ i x),
        ((fun j => ∫ x, F x ω * φ j x), (fun j => Xlim (φ j) ω))) := by
    filter_upwards [ae_all_iff.2 hlp] with ω hω
    funext i
    simp only [hH, hc, hω i]
  have e2 : (fun ω i => limitPairing P' F' Xlim' W' T (φ i) ω) =ᵐ[P']
      fun ω => H ((fun i => ∫ x in K, W' T ω x * φ i x),
        ((fun j => ∫ x, F' x ω * φ j x), (fun j => Xlim' (φ j) ω))) := by
    filter_upwards [ae_all_iff.2 hlp'] with ω hω
    funext i
    simp only [hH, hc, hω i, hmean i]
  have h18 := hlimW.comp hHm
  exact ⟨h18.aemeasurable_fst.congr e1.symm, h18.aemeasurable_snd.congr e2.symm,
    by rw [Measure.map_congr e1, Measure.map_congr e2]; exact h18.map_eq⟩

end D4
