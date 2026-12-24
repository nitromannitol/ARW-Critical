-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
C25 (l.1103-1109): the error of the conditional mean.  Conditionally on the fields up to time
`k` the block charges of far cubes are independent, so only near pairs of sites contribute.  The
charge is at most the payoff, which is at most `b + |d|` on the event `E_x`; stationarity moves
`x` to the origin, and eq:meso bounds the sum over the near sites.
-/
import D4.Pieces.Charge
import D4.Pieces.Heat
import D4.Pieces.Scales
import D4.Proofs.Shared.FieldShift

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### Conditional expectation given an independent variable -/

/-- If `I` and `Z` are independent, the conditional expectation of `F (I, Z)` given `Z` is
obtained by integrating out `I`. -/
private lemma C25_variance_condExp {Ω α γ : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace α] [MeasurableSpace γ] {I : Ω → α} {Z : Ω → γ}
    (mI : Measurable I) (mZ : Measurable Z) (hind : IndepFun I Z P) {F : α × γ → ℝ}
    (mF : Measurable F) {B : ℝ} (bF : ∀ p, ‖F p‖ ≤ B) :
    P[fun ω => F (I ω, Z ω)|MeasurableSpace.comap Z inferInstance]
      =ᵐ[P] fun ω => ∫ i, F (i, Z ω) ∂(P.map I) := by
  have hle : MeasurableSpace.comap Z inferInstance ≤ m0 := mZ.comap_le
  have mg : StronglyMeasurable fun z => ∫ i, F (i, z) ∂(P.map I) :=
    mF.stronglyMeasurable.integral_prod_left'
  have bg : ∀ z, ‖∫ i, F (i, z) ∂(P.map I)‖ ≤ B := fun z => by
    refine (norm_integral_le_of_norm_le_const (C := B) (ae_of_all _ fun i => bF _)).trans ?_
    simp
  have intf : Integrable (fun ω => F (I ω, Z ω)) P :=
    Integrable.of_bound (mF.comp (mI.prodMk mZ)).aestronglyMeasurable B (ae_of_all _ fun _ => bF _)
  have intg : Integrable (fun ω => ∫ i, F (i, Z ω) ∂(P.map I)) P :=
    Integrable.of_bound (mg.measurable.comp mZ).aestronglyMeasurable B (ae_of_all _ fun _ => bg _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle intf (fun s _ _ => intg.integrableOn)
    (fun s hs _ => ?_) ?_).symm
  · obtain ⟨S, hS, rfl⟩ := hs
    have hmap : P.map (fun ω => (I ω, Z ω)) = (P.map I).prod (P.map Z) :=
      (indepFun_iff_map_prod_eq_prod_map_map mI.aemeasurable mZ.aemeasurable).1 hind
    let G : α × γ → ℝ := fun p => S.indicator (fun _ => (1 : ℝ)) p.2 * F p
    have mG : Measurable G := ((measurable_const.indicator hS).comp measurable_snd).mul mF
    have intG : Integrable G ((P.map I).prod (P.map Z)) := by
      refine Integrable.of_bound mG.aestronglyMeasurable B (ae_of_all _ fun p => ?_)
      have hB : 0 ≤ B := (norm_nonneg _).trans (bF p)
      by_cases hp : p.2 ∈ S
      · simpa [G, hp] using bF p
      · simpa [G, hp] using hB
    have left : ∫ ω in Z ⁻¹' S, ∫ i, F (i, Z ω) ∂(P.map I) ∂P
        = ∫ z, S.indicator (fun z => ∫ i, F (i, z) ∂(P.map I)) z ∂(P.map Z) := by
      rw [integral_indicator hS, setIntegral_map hS mg.aestronglyMeasurable mZ.aemeasurable]
    have right : ∫ ω in Z ⁻¹' S, F (I ω, Z ω) ∂P = ∫ p, G p ∂((P.map I).prod (P.map Z)) := by
      rw [← hmap, integral_map (mI.prodMk mZ).aemeasurable mG.aestronglyMeasurable,
        ← integral_indicator (mZ hS)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      by_cases hω : Z ω ∈ S
      · simp [G, hω]
      · simp [G, hω]
    rw [left, right, integral_prod_symm G intG]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ S
    · simp [G, hz]
    · simp [G, hz]
  · exact (mg.comp_measurable (Measurable.of_comap_le le_rfl)).aestronglyMeasurable

/-- For `I1`, `I2`, `Z` independent, two functions of `(I1, Z)` and `(I2, Z)` are uncorrelated
given `Z`. -/
private lemma C25_variance_far {Ω α β γ : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {I1 : Ω → α} {I2 : Ω → β} {Z : Ω → γ} (m1 : Measurable I1) (m2 : Measurable I2)
    (mZ : Measurable Z) (h12 : IndepFun I1 I2 P) (h3 : IndepFun (fun ω => (I1 ω, I2 ω)) Z P)
    {F1 : α × γ → ℝ} {F2 : β × γ → ℝ} (mF1 : Measurable F1) (mF2 : Measurable F2) {B : ℝ}
    (bF1 : ∀ p, ‖F1 p‖ ≤ B) (bF2 : ∀ p, ‖F2 p‖ ≤ B) :
    ∫ ω, F1 (I1 ω, Z ω) * F2 (I2 ω, Z ω) ∂P =
      ∫ ω, (P[fun ω => F1 (I1 ω, Z ω)|MeasurableSpace.comap Z inferInstance]) ω *
        (P[fun ω => F2 (I2 ω, Z ω)|MeasurableSpace.comap Z inferInstance]) ω ∂P := by
  have hi1 : IndepFun I1 Z P := h3.comp measurable_fst measurable_id
  have hi2 : IndepFun I2 Z P := h3.comp measurable_snd measurable_id
  let g1 : γ → ℝ := fun z => ∫ i, F1 (i, z) ∂(P.map I1)
  let g2 : γ → ℝ := fun z => ∫ i, F2 (i, z) ∂(P.map I2)
  have mg1 : Measurable g1 := (mF1.stronglyMeasurable.integral_prod_left').measurable
  have mg2 : Measurable g2 := (mF2.stronglyMeasurable.integral_prod_left').measurable
  have r : ∫ ω, (P[fun ω => F1 (I1 ω, Z ω)|MeasurableSpace.comap Z inferInstance]) ω *
        (P[fun ω => F2 (I2 ω, Z ω)|MeasurableSpace.comap Z inferInstance]) ω ∂P
      = ∫ z, g1 z * g2 z ∂(P.map Z) := by
    rw [integral_map (f := fun z => g1 z * g2 z) mZ.aemeasurable
      (mg1.mul mg2).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [C25_variance_condExp m1 mZ hi1 mF1 bF1,
      C25_variance_condExp m2 mZ hi2 mF2 bF2] with ω e1 e2
    simp only [e1, e2, g1, g2]
  have hmap : P.map (fun ω => ((I1 ω, I2 ω), Z ω))
      = ((P.map I1).prod (P.map I2)).prod (P.map Z) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (m1.prodMk m2).aemeasurable mZ.aemeasurable).1 h3,
      (indepFun_iff_map_prod_eq_prod_map_map m1.aemeasurable m2.aemeasurable).1 h12]
  let G : (α × β) × γ → ℝ := fun p => F1 (p.1.1, p.2) * F2 (p.1.2, p.2)
  have mG : Measurable G :=
    (mF1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (mF2.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have intG : Integrable G (((P.map I1).prod (P.map I2)).prod (P.map Z)) := by
    refine Integrable.of_bound mG.aestronglyMeasurable (B * B) (ae_of_all _ fun p => ?_)
    have hB : 0 ≤ B := (norm_nonneg _).trans (bF1 (p.1.1, p.2))
    rw [norm_mul]
    exact mul_le_mul (bF1 _) (bF2 _) (norm_nonneg _) hB
  rw [r]
  calc ∫ ω, F1 (I1 ω, Z ω) * F2 (I2 ω, Z ω) ∂P
      = ∫ p, G p ∂(((P.map I1).prod (P.map I2)).prod (P.map Z)) := by
        rw [← hmap]
        exact (integral_map ((m1.prodMk m2).prodMk mZ).aemeasurable mG.aestronglyMeasurable).symm
    _ = ∫ z, g1 z * g2 z ∂(P.map Z) := by
        rw [integral_prod_symm G intG]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        exact integral_prod_mul (μ := P.map I1) (ν := P.map I2)
          (fun i => F1 (i, z)) (fun j => F2 (j, z))

/-! ### The variance of a finite sum about its conditional mean -/

private lemma C25_variance_sum {Ω ι : Type*} {G m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (S : Finset ι) (c : ι → ℝ) (hc : ∀ x, 0 ≤ c x) (q : ι → Ω → ℝ)
    (mq : ∀ x, Measurable (q x)) (q0 : ∀ x ω, 0 ≤ q x ω) {B : ℝ} (qB : ∀ x ω, q x ω ≤ B)
    (hG : G ≤ m0) (near : ι → ι → Prop) [DecidableRel near]
    (W : ι → ι → ℝ)
    (hfar : ∀ x ∈ S, ∀ y ∈ S, ¬near x y →
      ∫ ω, q x ω * q y ω ∂P = ∫ ω, (P[q x|G]) ω * (P[q y|G]) ω ∂P)
    (hnear : ∀ x ∈ S, ∀ y ∈ S, near x y → ∫ ω, q x ω * q y ω ∂P ≤ W x y) :
    ∫ ω, ((∑ x ∈ S, c x * q x ω) - (P[fun ω => ∑ x ∈ S, c x * q x ω|G]) ω) ^ 2 ∂P
      ≤ ∑ x ∈ S, ∑ y ∈ S.filter (near x), c x * c y * W x y := by
  have nq : ∀ x ω, ‖q x ω‖ ≤ B := fun x ω => by
    rw [Real.norm_of_nonneg (q0 x ω)]
    exact qB x ω
  have intq : ∀ x, Integrable (q x) P := fun x =>
    Integrable.of_bound (mq x).aestronglyMeasurable B (ae_of_all _ (nq x))
  let m : ι → Ω → ℝ := fun x => P[q x|G]
  have mm : ∀ x, AEStronglyMeasurable (m x) P := fun x =>
    (stronglyMeasurable_condExp.mono hG).aestronglyMeasurable
  have m0' : ∀ x, ∀ᵐ ω ∂P, 0 ≤ m x ω := fun x => condExp_nonneg (ae_of_all _ (q0 x))
  have nm : ∀ x, ∀ᵐ ω ∂P, ‖m x ω‖ ≤ B := by
    intro x
    have hle : m x ≤ᵐ[P] P[fun _ => B|G] :=
      condExp_mono (intq x) (integrable_const B) (ae_of_all _ (qB x))
    rw [condExp_const hG B] at hle
    filter_upwards [hle, m0' x] with ω h1 h2
    rw [Real.norm_of_nonneg h2]
    exact h1
  have intm : ∀ x, Integrable (m x) P := fun _ => integrable_condExp
  have bdd : ∀ (f g : Ω → ℝ), AEStronglyMeasurable f P → AEStronglyMeasurable g P →
      (∀ᵐ ω ∂P, ‖f ω‖ ≤ B) → (∀ᵐ ω ∂P, ‖g ω‖ ≤ B) → Integrable (fun ω => f ω * g ω) P := by
    intro f g sf sg bf bg
    refine Integrable.of_bound (sf.mul sg) (B * B) ?_
    filter_upwards [bf, bg] with ω h1 h2
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  have sq : ∀ x, AEStronglyMeasurable (q x) P := fun x => (mq x).aestronglyMeasurable
  have iqq : ∀ x y, Integrable (fun ω => q x ω * q y ω) P := fun x y =>
    bdd _ _ (sq x) (sq y) (ae_of_all _ (nq x)) (ae_of_all _ (nq y))
  have iqm : ∀ x y, Integrable (fun ω => q x ω * m y ω) P := fun x y =>
    bdd _ _ (sq x) (mm y) (ae_of_all _ (nq x)) (nm y)
  have imq : ∀ x y, Integrable (fun ω => m x ω * q y ω) P := fun x y =>
    bdd _ _ (mm x) (sq y) (nm x) (ae_of_all _ (nq y))
  have imm : ∀ x y, Integrable (fun ω => m x ω * m y ω) P := fun x y =>
    bdd _ _ (mm x) (mm y) (nm x) (nm y)
  have pull : ∀ x y, ∫ ω, q x ω * m y ω ∂P = ∫ ω, m x ω * m y ω ∂P := by
    intro x y
    have h1 : P[q x * m y|G] =ᵐ[P] P[q x|G] * m y :=
      condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp (iqm x y) (intq x)
    calc ∫ ω, q x ω * m y ω ∂P = ∫ ω, (P[q x * m y|G]) ω ∂P := (integral_condExp hG).symm
      _ = ∫ ω, m x ω * m y ω ∂P := integral_congr_ae h1
  have hsum : (P[fun ω => ∑ x ∈ S, c x * q x ω|G])
      =ᵐ[P] fun ω => ∑ x ∈ S, c x * m x ω := by
    have e : (fun ω => ∑ x ∈ S, c x * q x ω) = ∑ x ∈ S, c x • q x := by
      funext ω
      simp [Finset.sum_apply]
    rw [e]
    refine (condExp_finsetSum (fun x _ => (intq x).smul (c x)) G).trans ?_
    have h1 : ∀ᵐ ω ∂P, ∀ x ∈ S, (P[c x • q x|G]) ω = c x * m x ω := by
      rw [eventually_all_finset]
      intro x _
      filter_upwards [condExp_smul (μ := P) (c x) (q x) G] with ω hω
      simpa [m] using hω
    filter_upwards [h1] with ω hω
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl hω
  have expand : ∫ ω, ((∑ x ∈ S, c x * q x ω) - (P[fun ω => ∑ x ∈ S, c x * q x ω|G]) ω) ^ 2 ∂P
      = ∑ x ∈ S, ∑ y ∈ S, c x * c y *
          (∫ ω, q x ω * q y ω ∂P - ∫ ω, m x ω * m y ω ∂P) := by
    have e : ∀ᵐ ω ∂P,
        ((∑ x ∈ S, c x * q x ω) - (P[fun ω => ∑ x ∈ S, c x * q x ω|G]) ω) ^ 2
          = ∑ x ∈ S, ∑ y ∈ S, c x * c y *
              (q x ω * q y ω - q x ω * m y ω - m x ω * q y ω + m x ω * m y ω) := by
      filter_upwards [hsum] with ω hω
      simp only [hω]
      rw [← Finset.sum_sub_distrib, pow_two, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    have iterm : ∀ x y, Integrable (fun ω => c x * c y *
        (q x ω * q y ω - q x ω * m y ω - m x ω * q y ω + m x ω * m y ω)) P := fun x y =>
      ((((iqq x y).sub (iqm x y)).sub (imq x y)).add (imm x y)).const_mul _
    rw [integral_congr_ae e, integral_finsetSum _ fun x _ => integrable_finsetSum _
      fun y _ => iterm x y]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => iterm x y]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h3 : ∫ ω, m x ω * q y ω ∂P = ∫ ω, m x ω * m y ω ∂P :=
      calc ∫ ω, m x ω * q y ω ∂P = ∫ ω, q y ω * m x ω ∂P :=
            integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
        _ = ∫ ω, m y ω * m x ω ∂P := pull y x
        _ = ∫ ω, m x ω * m y ω ∂P := integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
    have i1 : Integrable (fun ω => q x ω * q y ω - q x ω * m y ω) P := (iqq x y).sub (iqm x y)
    have i2 : Integrable (fun ω => q x ω * q y ω - q x ω * m y ω - m x ω * q y ω) P :=
      i1.sub (imq x y)
    rw [integral_const_mul, integral_add i2 (imm x y), integral_sub i1 (imq x y),
      integral_sub (iqq x y) (iqm x y), pull x y, h3]
    ring
  rw [expand]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun y hy => ?_
  by_cases h : near x y
  · rw [ite_eq_left h]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hc x) (hc y))
    have h0 : 0 ≤ ∫ ω, m x ω * m y ω ∂P := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [m0' x, m0' y] with ω h1 h2
      exact mul_nonneg h1 h2
    have := hnear x hx y hy h
    linarith
  · rw [ite_eq_right h, hfar x hx y hy h]
    simp [m]

/-! ### The block charge as a function of the increments and of the earlier fields -/

/-- Countably many times decide `M_x ≤ b`. -/
private lemma C25_variance_dense (n : ℝ) : ∃ D : Set ℝ, D.Countable ∧ D ⊆ Set.Icc 0 n ∧
    ∀ f : ℝ → ℝ, Continuous f → ∀ c : ℝ, (∀ s ∈ D, f s ≤ c) → ∀ s ∈ Set.Icc 0 n, f s ≤ c := by
  obtain ⟨D, hDs, hDc, hDd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (Set.Icc 0 n)).exists_countable_dense_subset
  refine ⟨D, hDc, hDs, fun f hf c h s hs => ?_⟩
  have : closure D ⊆ {t | f t ≤ c} :=
    closure_minimal h (isClosed_le hf continuous_const)
  exact this (hDd hs)

private lemma C25_variance_repr {Ω : Type} (h2 : C02_bounds) {n k b d B : ℝ} (hk0 : 0 ≤ k)
    (hkn : k ≤ n) (h : ℝ → Z4 → Ω → ℝ) (hcont : ∀ x ω, Continuous fun s => h s x ω)
    (hB : ∀ ω x, payoff n b d h ω x ≤ B) (hB0 : 0 ≤ B) (Q : Finset Z4) (x : Z4) (hx : x ∈ Q) :
    ∃ F : (Set.Icc k n × Q → ℝ) × (Set.Icc (0 : ℝ) k × Z4 → ℝ) → ℝ,
      Measurable F ∧ (∀ p, ‖F p‖ ≤ B) ∧
      ∀ ω, F (fun p => h p.1 p.2 ω - h k p.2 ω, fun q => h q.1 q.2 ω)
        = charge Q (payoff n b d h ω) x := by
  classical
  obtain ⟨hbd, hlip, hmeas⟩ := h2 Q
  obtain ⟨D, hDc, hDs, hD⟩ := C25_variance_dense n
  have := hDc.to_subtype
  have hn : n ∈ Set.Icc k n := ⟨hkn, le_rfl⟩
  have hkk : k ∈ Set.Icc (0 : ℝ) k := ⟨hk0, le_rfl⟩
  let val : (Set.Icc k n × Q → ℝ) × (Set.Icc (0 : ℝ) k × Z4 → ℝ) → D → Q → ℝ := fun p s y =>
    if hs : (s : ℝ) ≤ k then p.2 (⟨s, (hDs s.2).1, hs⟩, y)
    else p.1 (⟨s, (not_le.1 hs).le, (hDs s.2).2⟩, y) + p.2 (⟨k, hkk⟩, y)
  let H : (Set.Icc k n × Q → ℝ) × (Set.Icc (0 : ℝ) k × Z4 → ℝ) → Z4 → ℝ := fun p y =>
    if hy : y ∈ Q then
      if ∀ s : D, val p s ⟨y, hy⟩ - slope n * s ≤ b then
        min (max (p.1 (⟨n, hn⟩, ⟨y, hy⟩) + p.2 (⟨k, hkk⟩, y) - mlat n + d) 0) B
      else 0
    else 0
  have mval : ∀ (s : D) (y : Q), Measurable fun p => val p s y := by
    intro s y
    by_cases hs : (s : ℝ) ≤ k
    · simp only [val, dite_eq_left hs]
      exact (measurable_pi_apply _).comp measurable_snd
    · simp only [val, dite_eq_right hs]
      exact ((measurable_pi_apply _).comp measurable_fst).add
        ((measurable_pi_apply _).comp measurable_snd)
  have mH : Measurable H := by
    refine Measurable.of_eval fun y => ?_
    by_cases hy : y ∈ Q
    · simp only [H, dite_eq_left hy]
      refine Measurable.ite ?_ ?_ measurable_const
      · rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun s =>
          measurableSet_le ((mval s _).sub_const _) measurable_const
      · have m1 : Measurable fun p : (Set.Icc k n × Q → ℝ) × (Set.Icc (0 : ℝ) k × Z4 → ℝ) =>
            p.1 (⟨n, hn⟩, ⟨y, hy⟩) + p.2 (⟨k, hkk⟩, y) :=
          ((measurable_pi_apply _).comp measurable_fst).add
            ((measurable_pi_apply _).comp measurable_snd)
        exact (((m1.sub_const _).add_const _).max measurable_const).min measurable_const
    · simp only [H, dite_eq_right hy]
      exact measurable_const
  have H0 : ∀ p y, 0 ≤ H p y ∧ H p y ≤ B := by
    intro p y
    simp only [H]
    split_ifs
    · exact ⟨le_min (le_max_right _ _) hB0, min_le_right _ _⟩
    · exact ⟨le_rfl, hB0⟩
    · exact ⟨le_rfl, hB0⟩
  refine ⟨fun p => charge Q (H p) x, ?_, fun p => ?_, fun ω => ?_⟩
  · exact (measurable_pi_apply x).comp (hmeas.comp mH)
  · obtain ⟨c0, c1⟩ := hbd (H p) x hx
    rw [Real.norm_of_nonneg c0]
    exact c1.trans (max_le (H0 p x).2 hB0)
  · set p : (Set.Icc k n × Q → ℝ) × (Set.Icc (0 : ℝ) k × Z4 → ℝ) :=
      (fun p => h p.1 p.2 ω - h k p.2 ω, fun q => h q.1 q.2 ω) with hp
    have hval : ∀ (s : D) (y : Q), val p s y = h s y ω := by
      intro s y
      by_cases hs : (s : ℝ) ≤ k
      · simp [val, dite_eq_left hs, hp]
      · simp [val, dite_eq_right hs, hp]
    have hHQ : ∀ y ∈ Q, H p y = payoff n b d h ω y := by
      intro y hy
      have hbelow : (∀ s : D, val p s ⟨y, hy⟩ - slope n * s ≤ b) ↔ Below n b h ω y := by
        constructor
        · intro hs
          refine hD (fun s => h s y ω - slope n * s)
            ((hcont y ω).sub (continuous_const.mul continuous_id)) b fun s hsD => ?_
          have := hs ⟨s, hsD⟩
          rwa [hval] at this
        · intro hs s
          rw [hval]
          exact hs s (hDs s.2)
      have hsum : p.1 (⟨n, hn⟩, ⟨y, hy⟩) + p.2 (⟨k, hkk⟩, y) = h n y ω := by
        simp [hp]
      have hpB := hB ω y
      simp only [H, dite_eq_left hy, hsum]
      unfold payoff at hpB ⊢
      by_cases hbl : Below n b h ω y
      · rw [ite_eq_left (hbelow.2 hbl), ite_eq_left hbl]
        rw [ite_eq_left hbl] at hpB
        exact min_eq_left hpB
      · rw [ite_eq_right (fun hc => hbl (hbelow.1 hc)), ite_eq_right hbl]
    have hzero : ∑ y ∈ Q, (charge Q (H p) y - charge Q (payoff n b d h ω) y) ^ 2 ≤ 0 := by
      refine (hlip (H p) (payoff n b d h ω)).trans (le_of_eq ?_)
      rw [Finset.sum_eq_zero fun y hy => by rw [hHQ y hy, sub_self, zero_pow two_ne_zero],
        mul_zero]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg
      (charge Q (H p) y - charge Q (payoff n b d h ω) y)).1
      (le_antisymm hzero (Finset.sum_nonneg fun y _ => sq_nonneg _)) x hx
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)

/-! ### Stationarity and geometry -/

/-- `P (E_x ∩ E_y) = P (E_0 ∩ E_{y-x})`. -/
private lemma C25_variance_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {χ : ℝ → ℝ} {N : ℝ} {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ}
    (hL : IsLatticeInput χ N P h Fl) (hV : 0 ≤ Vsc χ N) (b L : ℝ) (x y : Z4) :
    P {ω | Ev (Vsc χ N) b L h ω x ∧ Ev (Vsc χ N) b L h ω y} =
      P {ω | Ev (Vsc χ N) b L h ω 0 ∧ Ev (Vsc χ N) b L h ω (y - x)} := by
  obtain ⟨D, hDc, hDs, hD⟩ := C25_variance_dense (Vsc χ N)
  set n := Vsc χ N with hn
  let one : Z4 → Set (ℝ × Z4 → ℝ) := fun w =>
    (⋂ s ∈ D, {f | f (s, w) - slope n * s ≤ b}) ∩ {f | mlat n - L ≤ f (n, w)}
  have mone : ∀ w, MeasurableSet (one w) := fun w =>
    (MeasurableSet.biInter hDc fun s _ =>
      measurableSet_le ((measurable_pi_apply _).sub_const _) measurable_const).inter
      (measurableSet_le measurable_const (measurable_pi_apply _))
  have key : ∀ (z w : Z4) (ω : Ω),
      (fun p : ℝ × Z4 => h p.1 (p.2 + z) ω) ∈ one w ↔ Ev n b L h ω (w + z) := by
    intro z w ω
    simp only [one, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Ev, Below]
    refine and_congr_left' ⟨fun hs => ?_, fun hs s hsD => hs s (hDs hsD)⟩
    exact hD (fun s => h s (w + z) ω - slope n * s)
      ((hL.continuous _ ω).sub (continuous_const.mul continuous_id)) b hs
  have hid := shared_field_shift hL hV x
  have h1 : {ω | Ev n b L h ω x ∧ Ev n b L h ω y} =
      (fun ω (p : ℝ × Z4) => h p.1 (p.2 + x) ω) ⁻¹' (one 0 ∩ one (y - x)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, key, zero_add,
      sub_add_cancel]
  have h2 : {ω | Ev n b L h ω 0 ∧ Ev n b L h ω (y - x)} =
      (fun ω (p : ℝ × Z4) => h p.1 p.2 ω) ⁻¹' (one 0 ∩ one (y - x)) := by
    ext ω
    have k0 := key 0 0 ω
    have k1 := key 0 (y - x) ω
    simp only [add_zero] at k0 k1
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, k0, k1]
  rw [h1, h2]
  exact hid.measure_mem_eq ((mone 0).inter (mone (y - x)))

/-- A cube of side `M` lies within distance `2M` of each of its points. -/
private lemma C25_variance_cube (M : ℕ) (hM : 1 ≤ M) (x x' : Z4) (hx' : x' ∈ cubeOf M x) :
    ‖toE x' - toE x‖ ≤ 2 * M := by
  have hM0 : (0 : ℤ) < M := by exact_mod_cast hM
  have hcoord : ∀ i, |(x' i : ℝ) - x i| ≤ M := by
    intro i
    have h1 := Fintype.mem_piFinset.1 hx' i
    rw [Finset.mem_Ico] at h1
    beta_reduce at h1
    have h2 := Int.mul_ediv_add_emod (x i) M
    have h3 := Int.emod_nonneg (x i) hM0.ne'
    have h4 := Int.emod_lt_of_pos (x i) hM0
    have h5 : |x' i - x i| ≤ (M : ℤ) := by
      rw [abs_le]
      omega
    exact_mod_cast h5
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (?_ : _ ≤ (2 * (M : ℝ)) ^ 2)).trans_eq
    (Real.sqrt_sq (by positivity))
  have hi : ∀ i, ‖(toE x' - toE x).ofLp i‖ ^ 2 ≤ (M : ℝ) ^ 2 := by
    intro i
    have : (toE x' - toE x).ofLp i = (x' i : ℝ) - x i := by simp [toE]
    rw [this, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
  refine (Finset.sum_le_sum fun i _ => hi i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private lemma C25_variance_self (M : ℕ) (hM : 1 ≤ M) (x : Z4) : x ∈ cubeOf M x := by
  have hM0 : (0 : ℤ) < M := by exact_mod_cast hM
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_
  have h2 := Int.mul_ediv_add_emod (x i) M
  have h3 := Int.emod_nonneg (x i) hM0.ne'
  have h4 := Int.emod_lt_of_pos (x i) hM0
  beta_reduce
  omega

/-- `τ(n - k) ≤ e^{2C} N e^{-k}`. -/
private lemma C25_variance_tau (χ : ℝ → ℝ) {C c : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ N : ℝ, 1 ≤ N → |Vsc χ N - Real.log N - c| ≤ C / N ^ 2) {N k : ℝ} (hN : 1 ≤ N)
    (hk : Real.exp k ≤ N) :
    tau χ (Vsc χ N - k) ≤ Real.exp (2 * C) * N * Real.exp (-k) := by
  have hN0 : 0 < N := by linarith
  set t := Real.exp (2 * C) * N * Real.exp (-k) with ht
  have h1 : 1 ≤ N * Real.exp (-k) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
    exact hk
  have ht1 : 1 ≤ t := by
    rw [ht, mul_assoc]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by linarith)) h1
  have hsmall : ∀ u : ℝ, 1 ≤ u → |Vsc χ u - Real.log u - c| ≤ C := fun u hu =>
    (hC u hu).trans (div_le_self hC0 (one_le_pow₀ hu))
  have hlog : Real.log t = 2 * C + Real.log N - k := by
    rw [ht, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' hN0.ne', Real.log_exp, Real.log_exp]
    ring
  have hVt := abs_le.1 (hsmall t ht1)
  have hVN := abs_le.1 (hsmall N hN)
  refine csInf_le ⟨0, fun u hu => hu.1⟩ ⟨by linarith, ?_⟩
  linarith [hVt.1, hVN.2, hlog]

/-! ### The theorem -/

theorem C25_variance_holds (h1 : C24_farCubes) (h2 : P06_meso) (h3 : C02_bounds)
    (h4 : S08_variance) : C25_variance := by
  classical
  intro χ hχ M hM b d hb φ φc φs φ0
  obtain ⟨R, hR0, hR⟩ := h1 χ hχ
  obtain ⟨_, _, _, htend, _, _, C8', hC8'⟩ := h4 χ hχ
  set C8 := max C8' 0 with hC8def
  have hC8 : ∀ N : ℝ, 1 ≤ N → |Vsc χ N - Real.log N - cstar χ| ≤ C8 / N ^ 2 := fun N hN =>
    (hC8' N hN).trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  set C1 := Real.exp (2 * C8) with hC1
  have hC10 : 0 < C1 := Real.exp_pos _
  set B := b + |d| with hBdef
  have hB0 : 0 ≤ B := add_nonneg hb.le (abs_nonneg d)
  obtain ⟨A', hA'⟩ := φc.bounded_above_of_compact_support φs
  set A := max A' 0 with hAdef
  have hA0 : 0 ≤ A := le_max_right _ _
  have hA : ∀ u, φ u ≤ A := fun u =>
    ((le_abs_self _).trans (hA' u)).trans (le_max_left _ _)
  obtain ⟨r', hr'⟩ := φs.isBounded.subset_closedBall 0
  set r := max r' 0 with hrdef
  have hr0 : 0 ≤ r := le_max_right _ _
  have hr : ∀ u : E4, r < ‖u‖ → φ u = 0 := by
    intro u hu
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have := mem_closedBall_zero_iff.1 (hr' hmem)
    exact absurd (lt_of_le_of_lt (this.trans (le_max_left _ _)) hu) (lt_irrefl _)
  obtain ⟨C6', hC6'⟩ := (h2 χ hχ b |d| hb (abs_nonneg d)).1 (R * C1 + 4 * M)
  set C6 := max C6' 0 with hC6def
  have hC60 : 0 ≤ C6 := le_max_right _ _
  refine ⟨A ^ 2 * B ^ 2 * (2 * r + 3) ^ 4 * C6 * (R * C1 + 1) ^ 2, fun k => ?_⟩
  filter_upwards [hC6', eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (Real.exp (k : ℝ)),
    eventually_ge_atTop ((4 * (M : ℝ) + 1) * Real.exp (k : ℝ)),
    htend.eventually_ge_atTop (k : ℝ)] with N hP06 hN1 hNk hNM hkV
  intro Ω _ P _ h Fl hL Lam
  have hN0 : 0 < N := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set n := Vsc χ N with hn
  have hn0 : 0 ≤ n := hk0.trans hkV
  -- the payoff
  have hpay0 : ∀ ω x, 0 ≤ payoff n b d h ω x := by
    intro ω x
    unfold payoff
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  have hpay : ∀ ω x, payoff n b d h ω x ≤ B := by
    intro ω x
    unfold payoff
    split_ifs with hbl
    · refine max_le ?_ hB0
      have h5 := hbl n ⟨hn0, le_rfl⟩
      have h6 : slope n * n ≤ mlat n := by
        rcases hn0.eq_or_lt with h0 | h0
        · rw [← h0]
          simp [mlat]
        · exact le_of_eq (div_mul_cancel₀ _ h0.ne')
      have := le_abs_self d
      linarith
    · exact hB0
  have hpayE : ∀ ω x, 0 < payoff n b d h ω x → Ev n b |d| h ω x := by
    intro ω x hpos
    unfold payoff at hpos
    split_ifs at hpos with hbl
    · refine ⟨hbl, ?_⟩
      rcases lt_max_iff.1 hpos with h5 | h5
      · have := le_abs_self d
        linarith
      · exact absurd h5 (lt_irrefl _)
    · exact absurd hpos (lt_irrefl _)
  -- the sites that the test function sees
  set T : ℤ := ⌈r * N⌉ with hT
  have hT0 : 0 ≤ T := Int.ceil_nonneg (mul_nonneg hr0 hN0.le)
  set S : Finset Z4 := Fintype.piFinset fun _ => Finset.Icc (-T) T with hS
  have hout : ∀ x ∉ S, φ (N⁻¹ • toE x) = 0 := by
    intro x hx
    rw [hS, Fintype.mem_piFinset] at hx
    obtain ⟨i, hi⟩ := not_forall.1 hx
    rw [Finset.mem_Icc, ← abs_le] at hi
    have h5 : r * N < ‖toE x‖ := by
      have h6 : (T : ℝ) < |(x i : ℝ)| := by exact_mod_cast not_le.1 hi
      have h7 : |(x i : ℝ)| ≤ ‖toE x‖ := by
        have := PiLp.norm_apply_le (toE x) i
        simpa [toE, Real.norm_eq_abs] using this
      exact lt_of_le_of_lt (Int.le_ceil _) (lt_of_lt_of_le h6 h7)
    refine hr _ ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hN0.le, inv_mul_eq_div, lt_div_iff₀ hN0]
    exact h5
  have hcard : (S.card : ℝ) ≤ (2 * r + 3) ^ 4 * N ^ 4 := by
    have h5 : S.card = (2 * T + 1).toNat ^ 4 := by
      rw [hS, Fintype.card_piFinset]
      simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [show T + 1 - -T = 2 * T + 1 by ring]
    have h6 : (((2 * T + 1).toNat : ℕ) : ℝ) = 2 * (T : ℝ) + 1 := by
      have : (((2 * T + 1).toNat : ℕ) : ℤ) = 2 * T + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have h7 : (T : ℝ) ≤ r * N + 1 := (Int.ceil_lt_add_one _).le
    rw [h5, Nat.cast_pow, h6, ← mul_pow]
    refine pow_le_pow_left₀ ?_ (by nlinarith) 4
    have : (0 : ℝ) ≤ T := by exact_mod_cast hT0
    linarith
  -- the block charges
  let q : Z4 → Ω → ℝ := fun x ω => charge (cubeOf M x) (payoff n b d h ω) x
  let c : Z4 → ℝ := fun x => (N ^ 2)⁻¹ * φ (N⁻¹ • toE x)
  have hc0 : ∀ x, 0 ≤ c x := fun x => mul_nonneg (by positivity) (φ0 _)
  have hcA : ∀ x, c x ≤ (N ^ 2)⁻¹ * A := fun x =>
    mul_le_mul_of_nonneg_left (hA _) (by positivity)
  have hrepr := fun x => C25_variance_repr h3 (n := n) (k := k) (b := b) (d := d) (B := B) hk0 hkV
    h hL.continuous hpay hB0 (cubeOf M x) x (C25_variance_self M hM x)
  choose F mF bF eF using hrepr
  let I : (x : Z4) → Ω → Set.Icc (k : ℝ) n × cubeOf M x → ℝ := fun _ ω p =>
    h p.1 p.2 ω - h k p.2 ω
  let Z : Ω → Set.Icc (0 : ℝ) k × Z4 → ℝ := fun ω q => h q.1 q.2 ω
  have mI : ∀ x, Measurable (I x) := fun x => Measurable.of_eval fun p =>
    (hL.measurable_h _ _).sub (hL.measurable_h _ _)
  have mZ : Measurable Z := Measurable.of_eval fun p => hL.measurable_h _ _
  have eq : ∀ x, q x = fun ω => F x (I x ω, Z ω) := fun x => funext fun ω => (eF x ω).symm
  have mq : ∀ x, Measurable (q x) := fun x => by
    rw [eq x]
    exact (mF x).comp ((mI x).prodMk mZ)
  have qbd : ∀ x ω, 0 ≤ q x ω ∧ q x ω ≤ payoff n b d h ω x := by
    intro x ω
    obtain ⟨c0, c1⟩ := (h3 (cubeOf M x)).1 (payoff n b d h ω) x (C25_variance_self M hM x)
    exact ⟨c0, c1.trans_eq (max_eq_left (hpay0 ω x))⟩
  have q0 : ∀ x ω, 0 ≤ q x ω := fun x ω => (qbd x ω).1
  have qB : ∀ x ω, q x ω ≤ B := fun x ω => (qbd x ω).2.trans (hpay ω x)
  have hG : coarseSigma h k = MeasurableSpace.comap Z inferInstance := by
    have e : (inferInstance : MeasurableSpace (Set.Icc (0 : ℝ) k × Z4 → ℝ))
        = ⨆ a, MeasurableSpace.comap (fun f => f a) (borel ℝ) := by
      rw [← BorelSpace.measurable_eq (α := ℝ)]
      rfl
    rw [e]
    simp only [coarseSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, iSup_prod,
      iSup_subtype]
    rfl
  have hGle : coarseSigma h k ≤ ‹MeasurableSpace Ω› := by
    rw [hG]
    exact mZ.comap_le
  have hLam : Lam = fun ω => ∑ x ∈ S, c x * q x ω := by
    funext ω
    show blockPairing N M (payoff n b d h ω) φ = _
    unfold blockPairing
    rw [tsum_eq_sum (s := S) fun x hx => by rw [hout x hx, mul_zero], Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [c, q]
    ring
  have mLam : Measurable Lam := by
    rw [hLam]
    exact Finset.measurable_sum _ fun x _ => (mq x).const_mul _
  refine ⟨?_, ?_⟩
  · refine MemLp.of_bound mLam.aestronglyMeasurable (∑ x ∈ S, c x * B) (ae_of_all _ fun ω => ?_)
    have e : Lam ω = ∑ x ∈ S, c x * q x ω := congrFun hLam ω
    rw [e, Real.norm_of_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hc0 x) (q0 x ω))]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (qB x ω) (hc0 x)
  -- the radius within which two cubes are not independent
  set t := tau χ (n - k) with htdef
  set ρ := R * t + 4 * M with hρ
  have ht0 : 0 ≤ t := Real.sInf_nonneg fun u hu => hu.1
  have htN : t ≤ C1 * N * Real.exp (-(k : ℝ)) := C25_variance_tau χ (le_max_right _ _) hC8 hN1 hNk
  have hρ0 : 0 ≤ ρ := add_nonneg (mul_nonneg hR0.le ht0) (by positivity)
  have hexp1 : Real.exp (-(k : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hρC : ρ ≤ (R * C1 + 4 * M) * N := by
    have h5 : t ≤ C1 * N := htN.trans (mul_le_of_le_one_right (mul_nonneg hC10.le hN0.le) hexp1)
    have h6 : R * t ≤ R * (C1 * N) := mul_le_mul_of_nonneg_left h5 hR0.le
    have h7 : (4 * M : ℝ) * 1 ≤ 4 * M * N := mul_le_mul_of_nonneg_left hN1 (by positivity)
    rw [hρ]
    linarith
  have hρN : (1 + ρ) / N ≤ (R * C1 + 1) * Real.exp (-(k : ℝ)) := by
    have h5 : (4 * M + 1 : ℝ) ≤ N * Real.exp (-(k : ℝ)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      exact hNM
    have h6 : R * t ≤ R * (C1 * N * Real.exp (-(k : ℝ))) := mul_le_mul_of_nonneg_left htN hR0.le
    rw [div_le_iff₀ hN0, hρ]
    nlinarith
  let near : Z4 → Z4 → Prop := fun x y => ‖toE (y - x)‖ ≤ ρ
  let p : Z4 → ℝ := fun z => (P {ω | Ev n b |d| h ω 0 ∧ Ev n b |d| h ω z}).toReal
  have hfar : ∀ x ∈ S, ∀ y ∈ S, ¬near x y → ∫ ω, q x ω * q y ω ∂P
      = ∫ ω, (P[q x|coarseSigma h k]) ω * (P[q y|coarseSigma h k]) ω ∂P := by
    intro x _ y _ hxy
    have hsep : ∀ x' ∈ cubeOf M x, ∀ y' ∈ cubeOf M y,
        R * tau χ (Vsc χ N - k) < ‖toE x' - toE y'‖ := by
      intro x' hx' y' hy'
      have e : toE (y - x) = toE y - toE x := by
        ext i
        simp [toE]
      have h5 : ρ < ‖toE y - toE x‖ := by
        rw [← e]
        exact not_le.1 hxy
      have a1 := C25_variance_cube M hM x x' hx'
      have a2 := C25_variance_cube M hM y y' hy'
      have h6 : ‖toE y - toE x‖ ≤ ‖toE y' - toE y‖ + ‖toE x' - toE y'‖ + ‖toE x' - toE x‖ := by
        have : toE y - toE x = -(toE y' - toE y) - (toE x' - toE y') + (toE x' - toE x) := by
          abel
        rw [this]
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg]
      show R * t < _
      rw [hρ] at h5
      linarith
    obtain ⟨i12, i3⟩ := hR N k hN0 hk0 hkV Ω P h Fl hL (cubeOf M x) (cubeOf M y) hsep
    rw [hG, eq x, eq y]
    exact C25_variance_far (mI x) (mI y) mZ i12 i3 (mF x) (mF y) (bF x) (bF y)
  have hnear : ∀ x ∈ S, ∀ y ∈ S, near x y → ∫ ω, q x ω * q y ω ∂P ≤ B ^ 2 * p (y - x) := by
    intro x _ y _ _
    have hE : ∀ z, MeasurableSet {ω | Ev n b |d| h ω z} := by
      intro z
      obtain ⟨D, hDc, hDs, hD⟩ := C25_variance_dense n
      have e : {ω | Ev n b |d| h ω z}
          = (⋂ s ∈ D, {ω | h s z ω - slope n * s ≤ b}) ∩ {ω | mlat n - |d| ≤ h n z ω} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Ev, Below]
        refine and_congr_left' ⟨fun hs s hsD => hs s (hDs hsD), fun hs => ?_⟩
        exact hD (fun s => h s z ω - slope n * s)
          ((hL.continuous _ ω).sub (continuous_const.mul continuous_id)) b hs
      rw [e]
      exact (MeasurableSet.biInter hDc fun s _ =>
        measurableSet_le ((hL.measurable_h _ _).sub_const _) measurable_const).inter
        (measurableSet_le measurable_const (hL.measurable_h _ _))
    set E := {ω | Ev n b |d| h ω x ∧ Ev n b |d| h ω y} with hEdef
    have mE : MeasurableSet E := (hE x).inter (hE y)
    have hbound : ∀ ω, q x ω * q y ω ≤ E.indicator (fun _ => B ^ 2) ω := by
      intro ω
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω, sq]
        exact mul_le_mul (qB x ω) (qB y ω) (q0 y ω) hB0
      · rw [Set.indicator_of_notMem hω]
        have hω' : ¬(Ev n b |d| h ω x ∧ Ev n b |d| h ω y) := hω
        refine le_of_eq (mul_eq_zero.2 ?_)
        rcases not_and_or.1 hω' with h5 | h5
        · exact Or.inl (le_antisymm ((qbd x ω).2.trans
            (not_lt.1 fun hpos => h5 (hpayE ω x hpos))) (q0 x ω))
        · exact Or.inr (le_antisymm ((qbd y ω).2.trans
            (not_lt.1 fun hpos => h5 (hpayE ω y hpos))) (q0 y ω))
    have intqq : Integrable (fun ω => q x ω * q y ω) P := by
      refine Integrable.of_bound ((mq x).mul (mq y)).aestronglyMeasurable (B * B)
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (q0 x ω) (q0 y ω))]
      exact mul_le_mul (qB x ω) (qB y ω) (q0 y ω) hB0
    refine (integral_mono intqq ((integrable_const _).indicator mE) hbound).trans_eq ?_
    rw [integral_indicator_const _ mE, smul_eq_mul, mul_comm]
    congr 1
    exact congrArg ENNReal.toReal (C25_variance_shift hL hn0 b |d| x y)
  have hvar := C25_variance_sum (P := P) S c hc0 q mq q0 qB hGle near
    (fun x y => B ^ 2 * p (y - x)) hfar hnear
  have hpw : ∀ z, ‖toE z‖ ≤ ρ → p z ≤ (1 + ρ) ^ 2 / N ^ 2 *
      {y : Z4 | ‖toE y‖ ≤ (R * C1 + 4 * M) * N}.indicator (pairWeight χ N b |d| P h) z := by
    intro z hz
    rw [Set.indicator_of_mem (show z ∈ {y : Z4 | ‖toE y‖ ≤ (R * C1 + 4 * M) * N} from
      hz.trans hρC)]
    have e : (1 + ρ) ^ 2 / N ^ 2 * pairWeight χ N b |d| P h z
        = (1 + ρ) ^ 2 / (1 + ‖toE z‖) ^ 2 * p z := by
      have hN2 : N ^ 2 ≠ 0 := pow_ne_zero _ hN0.ne'
      unfold pairWeight
      rw [← hn]
      show (1 + ρ) ^ 2 / N ^ 2 * (N ^ 2 * ((1 + ‖toE z‖) ^ 2)⁻¹ * p z) = _
      rw [show (1 + ρ) ^ 2 / N ^ 2 * (N ^ 2 * ((1 + ‖toE z‖) ^ 2)⁻¹ * p z)
          = (1 + ρ) ^ 2 / (1 + ‖toE z‖) ^ 2 * p z * ((N ^ 2)⁻¹ * N ^ 2) by ring,
        inv_mul_cancel₀ hN2, mul_one]
    rw [e]
    refine le_mul_of_one_le_left ENNReal.toReal_nonneg ?_
    rw [one_le_div (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hsumz : ∀ x, ∑ y ∈ S.filter (near x), p (y - x) ≤ (1 + ρ) ^ 2 / N ^ 2 * C6 := by
    intro x
    set w := {y : Z4 | ‖toE y‖ ≤ (R * C1 + 4 * M) * N}.indicator (pairWeight χ N b |d| P h)
      with hw
    have w0 : ∀ z, 0 ≤ w z := fun z => Set.indicator_nonneg (fun u _ => by
      unfold pairWeight
      positivity) z
    have wfin : Summable w := by
      set T' : ℤ := ⌈(R * C1 + 4 * M) * N⌉ with hT'
      refine summable_of_ne_finset_zero (s := Fintype.piFinset fun _ => Finset.Icc (-T') T')
        fun z hz => ?_
      refine Set.indicator_of_notMem (fun hmem => hz ?_) _
      refine Fintype.mem_piFinset.2 fun i => ?_
      rw [Finset.mem_Icc, ← abs_le]
      have h7 : |(z i : ℝ)| ≤ ‖toE z‖ := by
        have := PiLp.norm_apply_le (toE z) i
        simpa [toE, Real.norm_eq_abs] using this
      have h8 : |(z i : ℝ)| ≤ (T' : ℝ) := (h7.trans hmem).trans (Int.le_ceil _)
      exact_mod_cast h8
    have hle : ∑ y ∈ S.filter (near x), w (y - x) ≤ C6 := by
      have h5 : ∑ y ∈ S.filter (near x), w (y - x)
          = ∑ z ∈ (S.filter (near x)).image (fun y => y - x), w z := by
        rw [Finset.sum_image fun a _ b _ hab => sub_left_injective hab]
      rw [h5]
      refine (wfin.sum_le_tsum _ fun z _ => w0 z).trans ?_
      exact (hP06 Ω P h Fl hL).trans (le_max_left _ _)
    calc ∑ y ∈ S.filter (near x), p (y - x)
        ≤ ∑ y ∈ S.filter (near x), (1 + ρ) ^ 2 / N ^ 2 * w (y - x) :=
          Finset.sum_le_sum fun y hy => hpw _ (Finset.mem_filter.1 hy).2
      _ = (1 + ρ) ^ 2 / N ^ 2 * ∑ y ∈ S.filter (near x), w (y - x) := by rw [Finset.mul_sum]
      _ ≤ (1 + ρ) ^ 2 / N ^ 2 * C6 := mul_le_mul_of_nonneg_left hle (by positivity)
  have hrow : ∀ x ∈ S, ∑ y ∈ S.filter (near x), c x * c y * (B ^ 2 * p (y - x))
      ≤ ((N ^ 2)⁻¹ * A) ^ 2 * B ^ 2 * ((1 + ρ) ^ 2 / N ^ 2 * C6) := by
    intro x _
    have h5 : ∀ y ∈ S.filter (near x), c x * c y * (B ^ 2 * p (y - x))
        ≤ ((N ^ 2)⁻¹ * A) ^ 2 * B ^ 2 * p (y - x) := by
      intro y _
      rw [mul_assoc (((N ^ 2)⁻¹ * A) ^ 2), sq ((N ^ 2)⁻¹ * A)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hcA x) (hcA y) (hc0 y) (mul_nonneg (by positivity) hA0))
        (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
    refine (Finset.sum_le_sum h5).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsumz x) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [hLam]
  refine hvar.trans ((Finset.sum_le_sum hrow).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hρN2 : ((1 + ρ) / N) ^ 2 ≤ ((R * C1 + 1) * Real.exp (-(k : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (by linarith) hN0.le) hρN 2
  have he : Real.exp (-2 * (k : ℝ)) = Real.exp (-(k : ℝ)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hN4 : N ^ 4 * ((N ^ 2)⁻¹) ^ 2 = 1 := by
    rw [inv_pow, ← pow_mul]
    exact mul_inv_cancel₀ (pow_ne_zero _ hN0.ne')
  have hrest : 0 ≤ ((N ^ 2)⁻¹ * A) ^ 2 * B ^ 2 * ((1 + ρ) ^ 2 / N ^ 2 * C6) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (by positivity) hC60)
  have hfront : 0 ≤ A ^ 2 * B ^ 2 * (2 * r + 3) ^ 4 * C6 :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)) hC60
  calc (S.card : ℝ) * (((N ^ 2)⁻¹ * A) ^ 2 * B ^ 2 * ((1 + ρ) ^ 2 / N ^ 2 * C6))
      ≤ ((2 * r + 3) ^ 4 * N ^ 4) *
          (((N ^ 2)⁻¹ * A) ^ 2 * B ^ 2 * ((1 + ρ) ^ 2 / N ^ 2 * C6)) :=
        mul_le_mul_of_nonneg_right hcard hrest
    _ = A ^ 2 * B ^ 2 * (2 * r + 3) ^ 4 * C6 * ((1 + ρ) / N) ^ 2 *
          (N ^ 4 * ((N ^ 2)⁻¹) ^ 2) := by
        rw [div_pow]
        ring
    _ = A ^ 2 * B ^ 2 * (2 * r + 3) ^ 4 * C6 * ((1 + ρ) / N) ^ 2 := by
        rw [hN4, mul_one]
    _ ≤ A ^ 2 * B ^ 2 * (2 * r + 3) ^ 4 * C6 * ((R * C1 + 1) * Real.exp (-(k : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left hρN2 hfront
    _ = A ^ 2 * B ^ 2 * (2 * r + 3) ^ 4 * C6 * (R * C1 + 1) ^ 2 * Real.exp (-2 * (k : ℝ)) := by
        rw [he]
        ring

end D4
