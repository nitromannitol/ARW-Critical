-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
E12 (l.1317, l.1335): the assembly of prop:evolution.

The heat solution for `D_b` and `f` is taken once on the space of the continuous fields
(X, F, f) and pulled back to any space carrying them, so it has the same law jointly with the
lattice fields on the given space and on the representation space of E09.  On that space E10,
E11 and E13 give almost sure convergence of the tested values; they are bounded by
`(b + L) ∫ |φ|`, so the convergence is in `L¹`, and it returns to the given space by law.
-/
import D4.Pieces.Evolution
import D4.Pieces.Heat
import D4.Pieces.Scales
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import D4.Proofs.Shared.PathSpace
import D4.Proofs.Shared.EvolutionBasics
import D4.Proofs.Shared.LatticeLaw

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### The space of the fields `(X, F, f)` and the heat solution on it -/

private abbrev E12_evolutionLimit_S : Type := PathSpace_E × C(E4, ℝ)

/-- The source of eq:cutpde as a function of the point of the space. -/
private noncomputable def E12_evolutionLimit_g (J : ℝ → ℝ) (b A Cf : ℝ)
    (q : E12_evolutionLimit_S) (y : E4) (v : ℝ) : ℝ :=
  cutSource J b A (fun z => max (-Cf) (min (q.2 z) Cf)) y v

private lemma E12_evolutionLimit_g_source (J : ℝ → ℝ) (hJc : Continuous J) (hJm : Monotone J)
    (hJ0 : ∀ z, 0 ≤ J z) (b A Cf : ℝ) (hCf : 0 ≤ Cf) (q : E12_evolutionLimit_S) :
    IsSource (E12_evolutionLimit_g J b A Cf q) := by
  have hc : Continuous fun p : E4 × ℝ => E12_evolutionLimit_g J b A Cf q p.1 p.2 := by
    unfold E12_evolutionLimit_g cutSource
    fun_prop
  refine ⟨hc.measurable, fun y => (hc.comp (Continuous.prodMk_right y)).continuousOn,
    fun y u _ w _ huw => ?_, fun y v _ => mul_nonneg (Real.exp_pos _).le (hJ0 _), ?_⟩
  · unfold E12_evolutionLimit_g cutSource
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hJm (by linarith)) (hJ0 _)
      (Real.exp_pos _).le
  · refine ⟨Real.exp (2 * (A + Cf)) * J (b + (A + Cf)), 0, fun y v hv => ?_⟩
    have h1 : max (-Cf) (min (q.2 y) Cf) ≤ Cf := max_le (by linarith) (min_le_right _ _)
    rw [pow_zero, mul_one]
    unfold E12_evolutionLimit_g cutSource
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hJm (by linarith)) (hJ0 _)
      (Real.exp_pos _).le

private lemma E12_evolutionLimit_g_measurable (J : ℝ → ℝ) (hJc : Continuous J) (b A Cf : ℝ) :
    Measurable fun q : E12_evolutionLimit_S × E4 × ℝ =>
      E12_evolutionLimit_g J b A Cf q.1 q.2.1 q.2.2 := by
  have he : Continuous fun q : E12_evolutionLimit_S × E4 × ℝ => q.1.2 q.2.1 :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))
  refine Continuous.measurable ?_
  unfold E12_evolutionLimit_g cutSource
  fun_prop

/-- The joint law of any further variable `a` and the point of the space. -/
private lemma E12_evolutionLimit_law {α Ω Ω' : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {a : Ω → α} {a' : Ω' → α}
    {Z : Ω → E12_evolutionLimit_S} {Z' : Ω' → E12_evolutionLimit_S} (ha : Measurable a)
    (ha' : Measurable a') (hZ : Measurable Z) (hZ' : Measurable Z')
    (h : IdentDistrib (fun ω => (a ω, (⇑(Z ω).1.1, ⇑(Z ω).1.2, ⇑(Z ω).2)))
      (fun ω => (a' ω, (⇑(Z' ω).1.1, ⇑(Z' ω).1.2, ⇑(Z' ω).2))) P P') :
    P.map (fun ω => (a ω, Z ω)) = P'.map (fun ω => (a' ω, Z' ω)) := by
  set ι : α × E12_evolutionLimit_S → α × ((ℝ≥0 × E4 → ℝ) × (E4 → ℝ) × (E4 → ℝ)) :=
    fun t => (t.1, (⇑t.2.1.1, ⇑t.2.1.2, ⇑t.2.2)) with hι
  have hle : (inferInstance : MeasurableSpace (α × E12_evolutionLimit_S)) ≤
      MeasurableSpace.comap ι inferInstance := by
    have hid : @Measurable _ _ (MeasurableSpace.comap ι inferInstance) _
        (id : α × E12_evolutionLimit_S → α × E12_evolutionLimit_S) := by
      let _ : MeasurableSpace (α × E12_evolutionLimit_S) := MeasurableSpace.comap ι inferInstance
      have mι : Measurable ι := comap_measurable ι
      have m1 : Measurable fun t : α × E12_evolutionLimit_S => t.1 := by
        have h := measurable_fst.comp mι
        exact h
      have m2 : Measurable fun t : α × E12_evolutionLimit_S => t.2.1.1 := by
        refine ContinuousMap.measurable_iff_eval.2 fun p => ?_
        have h := (measurable_pi_apply p).comp (measurable_fst.comp (measurable_snd.comp mι))
        exact h
      have m3 : Measurable fun t : α × E12_evolutionLimit_S => t.2.1.2 := by
        refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
        have h := (measurable_pi_apply x).comp
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp mι)))
        exact h
      have m4 : Measurable fun t : α × E12_evolutionLimit_S => t.2.2 := by
        refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
        have h := (measurable_pi_apply x).comp
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp mι)))
        exact h
      exact m1.prodMk ((m2.prodMk m3).prodMk m4)
    intro s hs
    exact hid hs
  have mι : Measurable ι := by
    have e1 : Measurable fun q : C(ℝ≥0 × E4, ℝ) => (q : ℝ≥0 × E4 → ℝ) :=
      Measurable.of_eval fun p => ContinuousMap.measurable_eval p
    have e2 : Measurable fun q : C(E4, ℝ) => (q : E4 → ℝ) :=
      Measurable.of_eval fun x => ContinuousMap.measurable_eval x
    exact measurable_fst.prodMk
      ((e1.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
      ((e2.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
      (e2.comp (measurable_snd.comp measurable_snd))))
  refine Measure.ext fun s hs => ?_
  obtain ⟨t, ht, rfl⟩ := hle s hs
  rw [Measure.map_apply (f := fun ω => (a ω, Z ω)) (ha.prodMk hZ) hs,
    Measure.map_apply (f := fun ω => (a' ω, Z' ω)) (ha'.prodMk hZ') hs]
  exact h.measure_mem_eq ht

/-- The solution `v0` on the space of the fields solves eq:cutpde on every space carrying
them with the same law. -/
private lemma E12_evolutionLimit_carry {χ : ℝ → ℝ} {J : ℝ → ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → E12_evolutionLimit_S} (hZ : Measurable Z)
    {X : ℝ≥0 → E4 → Ω → ℝ} {F : E4 → Ω → ℝ} (hI : IsInput χ P X F)
    (hZ1 : ∀ ω, (Z ω).1 = PathSpace_Phi hI ω) {f : Ω → E4 → ℝ}
    (hZ2 : ∀ ω, ⇑(Z ω).2 = f ω) {b : ℕ} {D : Ω → Measure E4} (hD : IsBarrierMeasure P X b D)
    {ν : Measure E12_evolutionLimit_S} (hν : P.map Z = ν)
    {D0 : PathSpace_E → Measure E4}
    (hD0 : IsBarrierMeasure (ν.map Prod.fst) PathSpace_X0 b D0)
    (hG : ∀ᵐ q ∂(ν.map Prod.fst), GoodMeasure (D0 q)) (b' A Cf : ℝ)
    (hf : ∀ ω y, |f ω y| ≤ Cf) {v0 : E12_evolutionLimit_S → ℝ → E4 → ℝ≥0∞}
    (hv : ∀ᵐ q ∂ν, Solves (D0 q.1) (E12_evolutionLimit_g J b' A Cf q) (v0 q)) :
    ∀ᵐ ω ∂P, D ω = D0 (Z ω).1 ∧ GoodMeasure (D ω) ∧
      cutSource J b' A (f ω) = E12_evolutionLimit_g J b' A Cf (Z ω) ∧
      Solves (D ω) (cutSource J b' A (f ω)) (v0 (Z ω)) := by
  have e1 : ν.map Prod.fst = P.map (fun ω => (Z ω).1) := by
    rw [← hν, Measure.map_map measurable_fst hZ]
    rfl
  have m1 : AEMeasurable (fun ω => (Z ω).1) P := (measurable_fst.comp hZ).aemeasurable
  rw [e1] at hD0 hG
  rw [← hν] at hv
  filter_upwards [hD.locallyFinite, hD.vague, ae_of_ae_map m1 hD0.locallyFinite,
    ae_of_ae_map m1 hD0.vague, ae_of_ae_map m1 hG, ae_of_ae_map hZ.aemeasurable hv]
    with ω h1 h2 h3 h4 h5 h6
  have eD : D ω = D0 (Z ω).1 := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g => ?_
    have e : ∀ k, approxMeasure PathSpace_X0 b k (Z ω).1 = approxMeasure X b k ω := by
      intro k
      rw [hZ1 ω]
      rfl
    have h4' := h4 g g.toContinuousMap.continuous g.hasCompactSupport
    simp only [e] at h4'
    exact tendsto_nhds_unique (h2 g g.toContinuousMap.continuous g.hasCompactSupport) h4'
  have ef : cutSource J b' A (f ω) = E12_evolutionLimit_g J b' A Cf (Z ω) := by
    unfold E12_evolutionLimit_g
    have e : (fun z => max (-Cf) (min ((Z ω).2 z) Cf)) = f ω := by
      funext z
      have h := abs_le.1 (hf ω z)
      rw [hZ2 ω, min_eq_left h.2, max_eq_right h.1]
    rw [e]
  refine ⟨eD, eD ▸ h5, ef, ?_⟩
  rw [eD, ef]
  exact h6

/-! ### The tested value as a function of the lattice fields -/

/-- `M_x ≤ b` on rational times, so that it is measurable in the values of the field. -/
private def E12_evolutionLimit_below (n b : ℝ) (q : ℝ × Z4 → ℝ) (x : Z4) : Prop :=
  ∀ r : ℚ, q (max 0 (min (r : ℝ) n), x) - slope n * max 0 (min (r : ℝ) n) ≤ b

open scoped Classical in
/-- The payoff as a function of the values, cut at `C`. -/
private noncomputable def E12_evolutionLimit_payQ (n b d C : ℝ) (q : ℝ × Z4 → ℝ) (x : Z4) : ℝ :=
  if E12_evolutionLimit_below n b q x then max (min (q (n, x) - mlat n + d) C) 0 else 0

private lemma E12_evolutionLimit_payQ_bounds (n b d C : ℝ) (hC : 0 ≤ C) (q : ℝ × Z4 → ℝ)
    (x : Z4) : 0 ≤ E12_evolutionLimit_payQ n b d C q x ∧
      E12_evolutionLimit_payQ n b d C q x ≤ C := by
  unfold E12_evolutionLimit_payQ
  split_ifs
  exacts [⟨le_max_right _ _, max_le (min_le_right _ _) hC⟩, ⟨le_rfl, hC⟩]

private lemma E12_evolutionLimit_payQ_eq {Ω : Type} (n b d C : ℝ) (hn : 0 ≤ n)
    (h : ℝ → Z4 → Ω → ℝ) (ω : Ω) (x : Z4) (hc : Continuous fun s => h s x ω)
    (hC : payoff n b d h ω x ≤ C) :
    E12_evolutionLimit_payQ n b d C (fun p => h p.1 p.2 ω) x = payoff n b d h ω x := by
  have hbel : E12_evolutionLimit_below n b (fun p => h p.1 p.2 ω) x ↔ Below n b h ω x := by
    constructor
    · intro hr s hs
      have hcl : Continuous fun u : ℝ => max 0 (min u n) := by fun_prop
      have key : h (max 0 (min s n)) x ω - slope n * max 0 (min s n) ≤ b := by
        refine Rat.denseRange_cast.induction_on (p := fun u : ℝ =>
          h (max 0 (min u n)) x ω - slope n * max 0 (min u n) ≤ b) s ?_ hr
        exact isClosed_le ((hc.comp hcl).sub (continuous_const.mul hcl)) continuous_const
      rwa [min_eq_left hs.2, max_eq_right hs.1] at key
    · intro hB r
      exact hB _ ⟨le_max_left _ _, max_le hn (min_le_right _ _)⟩
  unfold payoff at hC ⊢
  unfold E12_evolutionLimit_payQ
  by_cases hB : Below n b h ω x
  · rw [ite_eq_left (hbel.2 hB), ite_eq_left hB]
    rw [ite_eq_left hB] at hC
    change max (min (h n x ω - mlat n + d) C) 0 = _
    rw [min_eq_left ((le_max_left _ _).trans hC)]
  · rw [ite_eq_right (mt hbel.1 hB), ite_eq_right hB]

private lemma E12_evolutionLimit_payQ_measurable {α : Type} [MeasurableSpace α] (n b C : ℝ)
    (d : α → ℝ) (q : α → ℝ × Z4 → ℝ) (hd : Measurable d) (hq : Measurable q) (x : Z4) :
    Measurable fun a => E12_evolutionLimit_payQ n b (d a) C (q a) x := by
  classical
  have he : ∀ p : ℝ × Z4, Measurable fun a => q a p := fun p => (measurable_pi_apply p).comp hq
  have hs : MeasurableSet {a | E12_evolutionLimit_below n b (q a) x} := by
    have e : {a | E12_evolutionLimit_below n b (q a) x} = ⋂ r : ℚ,
        {a | q a (max 0 (min (r : ℝ) n), x) - slope n * max 0 (min (r : ℝ) n) ≤ b} := by
      ext a
      simp [E12_evolutionLimit_below]
    rw [e]
    exact MeasurableSet.iInter fun r =>
      measurableSet_le ((he _).sub measurable_const) measurable_const
  unfold E12_evolutionLimit_payQ
  exact Measurable.ite hs
    (((((he _).sub measurable_const).add hd).min measurable_const).max measurable_const)
    measurable_const

private lemma E12_evolutionLimit_walk_measurable {α : Type} [MeasurableSpace α] (i : ℕ)
    (H : α → Z4 → ℝ) (hH : ∀ x, Measurable fun a => H a x) (x : Z4) :
    Measurable fun a => walkPow i (H a) x := by
  unfold walkPow pk
  simp only [Sandpile.tsum_heatKernel_mul_eq_sum]
  exact Finset.measurable_sum _ fun y _ => measurable_const.mul (hH y)

private lemma E12_evolutionLimit_Sval_measurable (h1 : E01_duhamel) {α : Type}
    [MeasurableSpace α] (H : α → Z4 → ℝ) (C : ℝ) (hH : ∀ a x, 0 ≤ H a x ∧ H a x ≤ C)
    (hm : ∀ x, Measurable fun a => H a x) (j : ℕ) :
    ∀ x, Measurable fun a => Sval (H a) j x := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro x
    have hrho : ∀ i ≤ j, ∀ y, Measurable fun a => rho (H a) i y := by
      intro i hi y
      cases i with
      | zero => exact hm y
      | succ i =>
        exact ((hm y).sub (E12_evolutionLimit_walk_measurable 1 (fun a => Sval (H a) i)
          (ih i hi) y)).max measurable_const
    have e : (fun a => Sval (H a) j x) =
        fun a => ∑ i ∈ Finset.range (j + 1), walkPow i (rho (H a) (j - i)) x :=
      funext fun a => (h1 (H a) C (hH a)).2.2.1 j x
    rw [e]
    exact Finset.measurable_sum _ fun i _ =>
      E12_evolutionLimit_walk_measurable i (fun a => rho (H a) (j - i))
        (hrho _ (Nat.sub_le _ _)) x

private lemma E12_evolutionLimit_pair_measurable {α : Type} [MeasurableSpace α] (N : ℝ)
    (H : α → Z4 → ℝ) (hm : ∀ x, Measurable fun a => H a x) {φ : E4 → ℝ} (hφ : Measurable φ) :
    Measurable fun a => latticePairing N (H a) φ := by
  have mc : Measurable (cell N) := by
    refine Measurable.of_eval fun i => ?_
    unfold cell
    exact Int.measurable_floor.comp (by fun_prop)
  have h1 : Measurable fun r : α × Z4 => H r.1 r.2 := measurable_from_prod_countable_left hm
  have h2 : Measurable fun p : α × E4 => H p.1 (cell N p.2) :=
    h1.comp (measurable_fst.prodMk (mc.comp measurable_snd))
  have h3 : Measurable (Function.uncurry fun (a : α) (z : E4) => H a (cell N z) * φ z) :=
    h2.mul (hφ.comp measurable_snd)
  exact (h3.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

private lemma E12_evolutionLimit_pair_le (N C : ℝ) (H : Z4 → ℝ) (hH : ∀ x, |H x| ≤ C)
    {φ : E4 → ℝ} (hφ : Integrable φ) : |latticePairing N H φ| ≤ C * ∫ x, |φ x| := by
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hφ.abs.const_mul C) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hH _) (abs_nonneg _)

/-! ### The assembly -/

theorem E12_evolutionLimit_holds (h1 : E01_duhamel) (h9 : E09_represent) (h10 : E10_identify)
    (h11 : E11_terminal) (h13 : E13_massBounds) (hH : H01_finitePoints) (h07 : H07_measurable)
    (h08 : H08_uniqueUpTo) (hM3 : M03_limit) (hM4 : M04_properties) : E12_evolutionLimit := by
  intro χ hχ J Jlim hJ hC Ω _ P _ Nk h Fl X F Xlim b D Cf fN f hE A T hA hT
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hCf : 0 ≤ Cf := (abs_nonneg _).trans (hE.bound_f ω0 0)
  have hbn : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  set L : ℝ := A + Cf with hLdef
  have hL : 0 ≤ L := add_nonneg hA hCf
  have hn : ∀ N : ℝ, 0 ≤ Vsc χ N := LatticeLaw_Vsc_nonneg hχ
  have hJ0 : ∀ z, 0 ≤ Jlim z := fun z => (EvolutionBasics_Jlim_bounds J Jlim χ hJ z).1
  -- the space of the fields
  have hI := hE.coupling.input
  set Z : Ω → E12_evolutionLimit_S := fun ω =>
    (PathSpace_Phi hI ω, ⟨f ω, hE.continuous_f ω⟩) with hZdef
  have hZ : Measurable Z := (PathSpace_Phi_measurable hI).prodMk
    (ContinuousMap.measurable_iff_eval.2 fun y =>
      hE.measurable_f.comp (measurable_id.prodMk measurable_const))
  set ν := P.map Z with hν
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2
    inferInstance
  have eν : ν.map Prod.fst = P.map (PathSpace_Phi hI) := by
    rw [hν, Measure.map_map measurable_fst hZ]
    rfl
  have : IsProbabilityMeasure (ν.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hI0 : IsInput χ (ν.map Prod.fst) PathSpace_X0 PathSpace_F0 := by
    rw [eν]
    exact PathSpace_input hI
  have hex : ∀ c : ℕ, ∃ D0 : PathSpace_E → Measure E4,
      1 ≤ c → IsBarrierMeasure (ν.map Prod.fst) PathSpace_X0 c D0 := by
    intro c
    by_cases hc : 1 ≤ c
    · obtain ⟨D0, hD0⟩ := hM3 χ hχ _ _ _ _ hI0 c hc
      exact ⟨D0, fun _ => hD0⟩
    · exact ⟨fun _ => 0, fun h => absurd h hc⟩
  choose D0 hD0 using hex
  have hG := (hM4 χ hχ _ _ _ _ hI0 D0 hD0).1 b hE.one_le_b
  have hD0b := hD0 b hE.one_le_b
  have hsrc := E12_evolutionLimit_g_source Jlim hJ.lim_continuous hJ.lim_monotone hJ0 b A Cf hCf
  obtain ⟨v0, v0m, v0s⟩ := h07 E12_evolutionLimit_S ν (fun q => D0 b q.1)
    (E12_evolutionLimit_g Jlim b A Cf) (hD0b.measurable.comp measurable_fst)
    (E12_evolutionLimit_g_measurable Jlim hJ.lim_continuous b A Cf)
    (by
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hG] with q hq
      exact ⟨hq, hsrc q⟩)
  have v0m' : ∀ {Ω'' : Type} [MeasurableSpace Ω''] (W : Ω'' → E12_evolutionLimit_S),
      Measurable W → Measurable fun q : Ω'' × ℝ × E4 => v0 (W q.1) q.2.1 q.2.2 := by
    intro Ω'' _ W hW
    exact v0m.comp ((hW.comp measurable_fst).prodMk measurable_snd)
  have hP := E12_evolutionLimit_carry hZ hI (fun _ => rfl) (f := f) (fun _ => rfl)
    hE.barrier hν.symm hD0b hG b A Cf hE.bound_f v0s
  refine ⟨fun ω => v0 (Z ω), v0m' Z hZ, hP.mono fun ω h => h.2.2.2, fun φ hφ => ?_⟩
  have hφc : Continuous φ := hφ.1.continuous
  have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφ.2.1
  set M : ℝ := (b + L) * ∫ x, |φ x| with hM
  -- the two tested quantities
  set g : ℕ → Ω → ℝ := fun k ω => latticePairing (Nk k)
    (fun x => Sval (evPay χ Nk h b A fN k ω) ⌊T * Nk k ^ 2⌋₊ x) φ with hg
  set I : E12_evolutionLimit_S → ℝ := fun q => ∫ x, (v0 q T x).toReal * φ x with hIdef
  have mI : Measurable I := by
    have h3 : Measurable (Function.uncurry fun (q : E12_evolutionLimit_S) (x : E4) =>
        (v0 q T x).toReal * φ x) :=
      (v0m.comp (measurable_fst.prodMk (measurable_const.prodMk
        measurable_snd))).ennreal_toReal.mul (hφc.measurable.comp measurable_snd)
    exact (h3.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  -- the same quantities as functions of the values of the lattice fields
  set HQ : ℕ → ((ℝ × Z4 → ℝ) × (Z4 → ℝ)) → Z4 → ℝ := fun k a y =>
    E12_evolutionLimit_payQ (Vsc χ (Nk k)) b (A + a.2 y) (b + L) a.1 y with hHQ
  have hHQb : ∀ k a y, 0 ≤ HQ k a y ∧ HQ k a y ≤ b + L := fun k a y =>
    E12_evolutionLimit_payQ_bounds _ _ _ _ (add_nonneg hbn hL) _ _
  have hHQm : ∀ k y, Measurable fun a => HQ k a y := fun k y =>
    E12_evolutionLimit_payQ_measurable _ _ _ _ _
      (measurable_const.add ((measurable_pi_apply y).comp measurable_snd)) measurable_fst y
  set G : ℕ → ((ℝ × Z4 → ℝ) × (Z4 → ℝ)) × E12_evolutionLimit_S → ℝ := fun k t =>
    latticePairing (Nk k) (fun x => Sval (HQ k t.1) ⌊T * Nk k ^ 2⌋₊ x) φ - I t.2 with hGdef
  have mG : ∀ k, Measurable (G k) := by
    intro k
    refine Measurable.sub ?_ (mI.comp measurable_snd)
    exact (E12_evolutionLimit_pair_measurable (Nk k)
      (fun a x => Sval (HQ k a) ⌊T * Nk k ^ 2⌋₊ x)
      (E12_evolutionLimit_Sval_measurable h1 (HQ k) (b + L) (hHQb k) (hHQm k) _)
      hφc.measurable).comp measurable_fst
  -- the true fields, on any space
  have htrue : ∀ {Ω'' : Type} (h'' : ℝ → Z4 → Ω'' → ℝ) (fN'' : Ω'' → Z4 → ℝ) (k : ℕ)
      (ω : Ω''), (∀ x, Continuous fun s => h'' s x ω) → (∀ x, |fN'' ω x| ≤ Cf) →
      HQ k ((fun p => h'' p.1 p.2 ω), fN'' ω) =
        fun y => payoff (Vsc χ (Nk k)) b (A + fN'' ω y) h'' ω y := by
    intro Ω'' h'' fN'' k ω hc hf
    funext y
    refine E12_evolutionLimit_payQ_eq _ _ _ _ (hn _) h'' ω y (hc y) ?_
    exact ((EvolutionBasics_pay h1 (Vsc χ (Nk k)) b A Cf L (hn _) hbn hL le_rfl h'' ω
      (fN'' ω) hf).1 y).2
  have hgG : ∀ k ω, g k ω - I (Z ω) = G k (((fun p => h k p.1 p.2 ω), fN k ω), Z ω) := by
    intro k ω
    simp only [hGdef, hg]
    rw [htrue (h k) (fN k) k ω (fun x => (hE.coupling.lattice k).continuous x ω)
      (hE.bound_fN k ω)]
    rfl
  have mg : ∀ k, Measurable (g k) := by
    intro k
    have ma : Measurable fun ω => ((fun p : ℝ × Z4 => h k p.1 p.2 ω), fN k ω) :=
      (Measurable.of_eval fun p => (hE.coupling.lattice k).measurable_h _ _).prodMk
        (Measurable.of_eval fun x => hE.measurable_fN k x)
    have e : g k = fun ω => G k (((fun p => h k p.1 p.2 ω), fN k ω), Z ω) + I (Z ω) :=
      funext fun ω => by rw [← hgG, sub_add_cancel]
    rw [e]
    exact ((mG k).comp (ma.prodMk hZ)).add (mI.comp hZ)
  have hgb : ∀ k ω, |g k ω| ≤ M := by
    intro k ω
    refine E12_evolutionLimit_pair_le _ _ _ (fun x => ?_) hφi
    have hb' := (EvolutionBasics_pay h1 (Vsc χ (Nk k)) b A Cf L (hn _) hbn hL le_rfl (h k) ω
      (fN k ω) (hE.bound_fN k ω)).1
    have h2 := (h1 _ _ hb').2.2.2 ⌊T * Nk k ^ 2⌋₊ x
    exact (abs_of_nonneg ((hb' x).1.trans h2.1)).le.trans h2.2.1
  -- every subsequence has a further one
  have key : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ρ : ℕ → ℕ,
      (∀ᵐ ω ∂P, |I (Z ω)| ≤ M) ∧
      Tendsto (fun k => eLpNorm (fun ω => g (σ (ρ k)) ω - I (Z ω)) 1 P) atTop (𝓝 0) := by
    intro σ hσ
    obtain ⟨τ, hτ, Ω', _, P', _, h', Fl', X', F', Xlim', D', fN', f', γ, hE', γm, hlaw, hγ⟩ :=
      h9 χ hχ J Jlim hJ hC Ω P Nk h Fl X F Xlim b D Cf fN f hE A T hA hT σ hσ
    have hid := h10 χ hχ J Jlim hJ hC Ω' P' (Nk ∘ σ ∘ τ) h' Fl' X' F' Xlim' b D' Cf fN' f' hE'
      A T hA hT γ γm hγ
    obtain ⟨τ2, hτ2, hmass⟩ := h13 χ hχ J Jlim hJ hC Ω' P' (Nk ∘ σ ∘ τ) h' Fl' X' F' Xlim' b
      D' Cf fN' f' hE' L hL id strictMono_id
    have hI' := hE'.coupling.input
    set Z' : Ω' → E12_evolutionLimit_S := fun ω =>
      (PathSpace_Phi hI' ω, ⟨f' ω, hE'.continuous_f ω⟩) with hZ'def
    have hZ' : Measurable Z' := (PathSpace_Phi_measurable hI').prodMk
      (ContinuousMap.measurable_iff_eval.2 fun y =>
        hE'.measurable_f.comp (measurable_id.prodMk measurable_const))
    have ma : ∀ k, Measurable fun ω => ((fun p : ℝ × Z4 => h (σ (τ k)) p.1 p.2 ω),
        fN (σ (τ k)) ω) := fun k =>
      (Measurable.of_eval fun p => (hE.coupling.lattice _).measurable_h _ _).prodMk
        (Measurable.of_eval fun x => hE.measurable_fN _ x)
    have ma' : ∀ k, Measurable fun ω => ((fun p : ℝ × Z4 => h' k p.1 p.2 ω), fN' k ω) :=
      fun k => (Measurable.of_eval fun p => (hE'.coupling.lattice _).measurable_h _ _).prodMk
        (Measurable.of_eval fun x => hE'.measurable_fN _ x)
    have hjoint : ∀ k, P.map (fun ω => (((fun p : ℝ × Z4 => h (σ (τ k)) p.1 p.2 ω),
          fN (σ (τ k)) ω), Z ω)) =
        P'.map (fun ω => (((fun p : ℝ × Z4 => h' k p.1 p.2 ω), fN' k ω), Z' ω)) := by
      intro k
      refine E12_evolutionLimit_law (ma k) (ma' k) hZ hZ' ?_
      have hu : Measurable fun t : (ℝ × Z4 → ℝ) × (Z4 → ℝ) × (ℝ≥0 × E4 → ℝ) × (E4 → ℝ) ×
          (E4 → ℝ) => ((t.1, t.2.1), (t.2.2.1, t.2.2.2.1, t.2.2.2.2)) := by fun_prop
      exact (hlaw k).comp hu
    have hZlaw : P'.map Z' = ν := by
      have h2 := congrArg (Measure.map Prod.snd) (hjoint 0)
      rw [Measure.map_map measurable_snd ((ma 0).prodMk hZ),
        Measure.map_map measurable_snd ((ma' 0).prodMk hZ')] at h2
      exact h2.symm
    have hP' := E12_evolutionLimit_carry hZ' hI' (fun _ => rfl) (f := f') (fun _ => rfl)
      hE'.barrier hZlaw hD0b hG b A Cf hE'.bound_f v0s
    set g' : ℕ → Ω' → ℝ := fun k ω => latticePairing (Nk (σ (τ k)))
      (fun x => Sval (evPay χ (Nk ∘ σ ∘ τ) h' b A fN' k ω) ⌊T * Nk (σ (τ k)) ^ 2⌋₊ x) φ
      with hg'
    have hg'G : ∀ k ω, g' k ω - I (Z' ω) =
        G (σ (τ k)) (((fun p => h' k p.1 p.2 ω), fN' k ω), Z' ω) := by
      intro k ω
      simp only [hGdef, hg']
      rw [htrue (h' k) (fN' k) (σ (τ k)) ω (fun x => (hE'.coupling.lattice k).continuous x ω)
        (hE'.bound_fN k ω)]
      rfl
    have hpay' : ∀ k ω, (∀ x, 0 ≤ evPay χ (Nk ∘ σ ∘ τ) h' b A fN' k ω x ∧
          evPay χ (Nk ∘ σ ∘ τ) h' b A fN' k ω x ≤ b + L) ∧
        (∀ j x, 0 ≤ rho (evPay χ (Nk ∘ σ ∘ τ) h' b A fN' k ω) j x ∧
          rho (evPay χ (Nk ∘ σ ∘ τ) h' b A fN' k ω) j x ≤
            ((b : ℝ) + L) * payoff (Vsc χ (Nk (σ (τ k)))) b (L + 1) (h' k) ω x) := by
      intro k ω
      have h2 := EvolutionBasics_pay h1 (Vsc χ (Nk (σ (τ k)))) b A Cf L (hn _) hbn hL le_rfl
        (h' k) ω (fN' k ω) (hE'.bound_fN k ω)
      exact ⟨h2.1, h2.2.1⟩
    have mg' : ∀ k, Measurable (g' k) := by
      intro k
      have e : g' k = fun ω =>
          G (σ (τ k)) (((fun p => h' k p.1 p.2 ω), fN' k ω), Z' ω) + I (Z' ω) :=
        funext fun ω => by rw [← hg'G, sub_add_cancel]
      rw [e]
      exact ((mG _).comp ((ma' k).prodMk hZ')).add (mI.comp hZ')
    have hg'b : ∀ k ω, |g' k ω| ≤ M := by
      intro k ω
      refine E12_evolutionLimit_pair_le _ _ _ (fun x => ?_) hφi
      have h2 := (h1 _ _ (hpay' k ω).1).2.2.2 ⌊T * Nk (σ (τ k)) ^ 2⌋₊ x
      exact (abs_of_nonneg (((hpay' k ω).1 x).1.trans h2.1)).le.trans h2.2.1
    have hconv : ∀ᵐ ω ∂P', Tendsto (fun k => g' (τ2 k) ω) atTop (𝓝 (I (Z' ω))) := by
      filter_upwards [hP', hγ, hid, hmass] with ω hω hγω hidω hmω
      obtain ⟨-, hgood, hef, hsol⟩ := hω
      have := hγω.1
      set S : Set (ℝ × E4) := Set.Icc 0 T ×ˢ Set.univ with hSdef
      have hSm : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
      set c : ℝ≥0 := (Real.exp (2 * L) * Jlim (b + L)).toNNReal with hc
      set dens : ℝ × E4 → ℝ≥0∞ := fun q =>
        ENNReal.ofReal (cutSource Jlim b A (f' ω) q.2 (heatOf (γ ω) q.1 q.2).toReal)
        with hdens
      have hdom : (γ ω).restrict S ≤ c • (timeSpace (D' ω)).restrict S := by
        have hle : ∀ q, dens q ≤ (c : ℝ≥0∞) := by
          intro q
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 := (abs_le.1 (hE'.bound_f ω q.2)).2
          have h3 : 0 ≤ (heatOf (γ ω) q.1 q.2).toReal := ENNReal.toReal_nonneg
          unfold cutSource
          exact mul_le_mul (Real.exp_le_exp.2 (by linarith))
            (hJ.lim_monotone (by linarith)) (hJ0 _) (Real.exp_pos _).le
        rw [hidω]
        refine (withDensity_mono (Eventually.of_forall hle)).trans_eq ?_
        rw [withDensity_const]
        rfl
      have hheat := EvolutionBasics_heat_measurable (γ ω)
      have hfin := EvolutionBasics_heat_finite hH (D' ω) hgood (γ ω) T c hdom
      -- the heat of the limit source solves the equation up to `T`
      have hsolT : SolvesUpTo T (D' ω) (cutSource Jlim b A (f' ω)) (heatOf (γ ω)) := by
        refine ⟨hheat, fun t ht x => ?_⟩
        have := hgood.1
        set B : Set (ℝ × E4) := Set.Ico 0 t ×ˢ Set.univ with hBdef
        have hBm : MeasurableSet B := measurableSet_Ico.prod MeasurableSet.univ
        have hBeq : {p : ℝ × E4 | 0 ≤ p.1 ∧ p.1 < t} = B := by
          ext p
          simp [hBdef]
        have hBS : B ⊆ S :=
          Set.prod_mono (fun s hs => ⟨hs.1, hs.2.le.trans ht⟩) subset_rfl
        set K : ℝ × E4 → ℝ≥0∞ := fun p => ENNReal.ofReal (heatKernelBM 4 (t - p.1) x p.2)
          with hK
        have mK : Measurable K :=
          ENNReal.measurable_ofReal.comp (EvolutionBasics_kernel t x)
        set V : ℝ × E4 → ℝ≥0∞ := fun p =>
          srcVal (cutSource Jlim b A (f' ω)) p.2 (heatOf (γ ω) p.1 p.2) with hV
        have mV : Measurable V := by
          have msrc : Measurable fun p : E4 × ℝ => cutSource Jlim b A (f' ω) p.1 p.2 := by
            have hJm := hJ.lim_continuous
            have hfm := hE'.continuous_f ω
            refine Continuous.measurable ?_
            unfold cutSource
            fun_prop
          refine Measurable.ite (hheat (measurableSet_singleton ∞)) measurable_const ?_
          exact ENNReal.measurable_ofReal.comp
            (msrc.comp (measurable_snd.prodMk hheat.ennreal_toReal))
        have hres : (γ ω).restrict B = ((timeSpace (D' ω)).restrict B).withDensity dens := by
          have h2 := congrArg (fun m : Measure (ℝ × E4) => m.restrict B) hidω
          simp only [restrict_withDensity hBm] at h2
          rwa [Measure.restrict_restrict_of_subset hBS,
            Measure.restrict_restrict_of_subset hBS] at h2
        have hae : dens =ᵐ[(timeSpace (D' ω)).restrict B] V := by
          have h2 : ∀ᵐ q ∂(timeSpace (D' ω)).restrict B, heatOf (γ ω) q.1 q.2 ≠ ∞ :=
            ae_mono (Measure.restrict_mono hBS le_rfl) hfin
          refine h2.mono fun q hq => ?_
          simp only [hdens, hV, srcVal, ite_eq_right hq]
        have mdens : Measurable dens := by
          have hJm := hJ.lim_continuous
          have hfm := hE'.continuous_f ω
          have h2 : Continuous fun p : E4 × ℝ => cutSource Jlim b A (f' ω) p.1 p.2 := by
            unfold cutSource
            fun_prop
          exact ENNReal.measurable_ofReal.comp
            (h2.measurable.comp (measurable_snd.prodMk hheat.ennreal_toReal))
        have hprod : (timeSpace (D' ω)).restrict B =
            (volume.restrict (Set.Ico 0 t)).prod (D' ω) := by
          rw [timeSpace, hBdef, ← Measure.prod_restrict, Measure.restrict_univ,
            Measure.restrict_restrict_of_subset Set.Ico_subset_Ici_self]
        have h3 : heatOf (γ ω) t x = ∫⁻ p, V p * K p ∂(timeSpace (D' ω)).restrict B := by
          rw [heatOf, hBeq, hres, lintegral_withDensity_eq_lintegral_mul _ mdens mK]
          refine lintegral_congr_ae (hae.mono fun p hp => ?_)
          simp only [Pi.mul_apply, hp]
        rw [h3, hprod, lintegral_prod (fun p => V p * K p) (mV.mul mK).aemeasurable,
          Measure.restrict_congr_set Ioo_ae_eq_Ico]
        refine lintegral_congr fun r => lintegral_congr fun y => ?_
        exact mul_comm _ _
      have hv : heatOf (γ ω) T = v0 (Z' ω) T := by
        funext x
        rw [hef] at hsol hsolT
        exact h08 (D' ω) hgood _ (hsrc (Z' ω)) T (v0 (Z' ω)) (heatOf (γ ω)) hsol hsolT T le_rfl x
      have hsub : Tendsto τ2 atTop atTop := hτ2.tendsto_atTop
      have h2 := (h11 (fun k => Nk (σ (τ (τ2 k))))
        (hE'.coupling.large.comp hsub) (fun k => hE'.coupling.one_le (τ2 k))
        (c • D' ω) (EvolutionBasics_good_smul _ hgood c)
        (fun k x => ((b : ℝ) + L) *
          payoff (Vsc χ (Nk (σ (τ (τ2 k))))) b (L + 1) (h' (τ2 k)) ω x) hmω
        (fun k => rho (evPay χ (Nk ∘ σ ∘ τ) h' b A fN' (τ2 k) ω))
        (fun k j x => (hpay' (τ2 k) ω).2 j x) T hT (γ ω) hγω.1
        (fun ψ hψ hψc => (hγω.2 ψ hψ hψc).comp hsub)
        (by
          have e : timeSpace (c • D' ω) = c • timeSpace (D' ω) := by
            have := hgood.1
            unfold timeSpace
            exact Measure.prod_smul_right (c : ℝ≥0∞)
          rw [e, Measure.restrict_smul]
          exact hdom) φ hφ).2
      rw [hv] at h2
      refine h2.congr fun k => ?_
      refine congrArg (fun u => latticePairing (Nk (σ (τ (τ2 k)))) u φ) (funext fun x => ?_)
      exact ((h1 _ _ (hpay' (τ2 k) ω).1).2.2.1 _ x).symm
    have hIb' : ∀ᵐ ω ∂P', |I (Z' ω)| ≤ M := by
      filter_upwards [hconv] with ω hω
      exact le_of_tendsto' hω.abs fun k => hg'b _ ω
    refine ⟨fun k => τ (τ2 k), ?_, ?_⟩
    · have hs : MeasurableSet {q : E12_evolutionLimit_S | |I q| ≤ M} :=
        measurableSet_le (continuous_abs.measurable.comp mI) measurable_const
      have h2 := (ae_map_iff hZ'.aemeasurable hs).2 hIb'
      rw [hZlaw, hν] at h2
      exact ae_of_ae_map hZ.aemeasurable h2
    have h0 : Tendsto (fun k => eLpNorm (fun ω => g' (τ2 k) ω - I (Z' ω)) 1 P') atTop (𝓝 0) := by
      have h2 : Tendsto (fun k => ∫⁻ ω, ‖g' (τ2 k) ω - I (Z' ω)‖ₑ ∂P') atTop
          (𝓝 (∫⁻ _, 0 ∂P')) := by
        refine tendsto_lintegral_of_dominated_convergence' (fun _ => ENNReal.ofReal (M + M))
          (fun k => ((mg' _).sub (mI.comp hZ')).enorm.aemeasurable) (fun k => ?_) ?_ ?_
        · filter_upwards [hIb'] with ω hω
          rw [← ofReal_norm, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add (hg'b _ ω) hω))
        · rw [lintegral_const]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
        · filter_upwards [hconv] with ω hω
          have h3 := (hω.sub_const (I (Z' ω))).enorm
          rwa [sub_self, enorm_zero] at h3
      rw [lintegral_zero] at h2
      refine h2.congr fun k => ?_
      have hm : AEStronglyMeasurable (fun ω => g' (τ2 k) ω - I (Z' ω)) P' :=
        ((mg' _).sub (mI.comp hZ')).aestronglyMeasurable
      exact (eLpNorm_one_eq_lintegral_enorm hm).symm
    refine h0.congr fun k => ?_
    have e1 : (fun ω => g' (τ2 k) ω - I (Z' ω)) = G (σ (τ (τ2 k))) ∘
        fun ω => (((fun p => h' (τ2 k) p.1 p.2 ω), fN' (τ2 k) ω), Z' ω) :=
      funext fun ω => hg'G _ ω
    have e2 : (fun ω => g (σ (τ (τ2 k))) ω - I (Z ω)) = G (σ (τ (τ2 k))) ∘
        fun ω => (((fun p => h (σ (τ (τ2 k))) p.1 p.2 ω), fN (σ (τ (τ2 k))) ω), Z ω) :=
      funext fun ω => hgG _ ω
    rw [e1, e2,
      ← eLpNorm_map_measure (mG _).aestronglyMeasurable ((ma' _).prodMk hZ').aemeasurable,
      ← eLpNorm_map_measure (mG _).aestronglyMeasurable ((ma _).prodMk hZ).aemeasurable,
      hjoint]
  -- conclusion
  have hIb : ∀ᵐ ω ∂P, |I (Z ω)| ≤ M := (key id strictMono_id).choose_spec.1
  refine ⟨fun k => Integrable.of_bound (mg k).aestronglyMeasurable M
      (Eventually.of_forall fun ω => hgb k ω),
    Integrable.of_bound (mI.comp hZ).aestronglyMeasurable M hIb, ?_⟩
  change Tendsto (fun k => eLpNorm (fun ω => g k ω - I (Z ω)) 1 P) atTop (𝓝 0)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ1, hφ1, hmono⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ρ, -, h2⟩ := key (ns ∘ φ1) hmono
  exact ⟨fun k => φ1 (ρ k), h2⟩

end D4
