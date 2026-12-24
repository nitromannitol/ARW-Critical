-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
C18: the limit of the conditional expectation, eq:conditional (l.1046-1064).  The
expectation is written over the law of the coarse path at one site, which is the same
for every large `N`; then dominated convergence applies.  The cube is moved to the
origin by stationarity of the last units of variance and uniqueness of the charge.
-/
import D4.Pieces.Charge
import D4.Pieces.Scales
import D4.Pieces.Heat
import D4.Proofs.Shared.Payoff
import Sandpile.Support.Kernel

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

private theorem C18_greenM_add (x y t : Z4) : greenM (x + t) (y + t) = greenM x y := by
  unfold greenM Sandpile.green
  exact tsum_congr fun k => Sandpile.heatKernel_add_right k x y t

/-- The charge of a translated set is the translated charge. -/
private theorem C18_charge_shift (h6 : C01_charge) (Q Q0 : Finset Z4) (t : Z4)
    (ht : ∀ y, y ∈ Q ↔ y - t ∈ Q0) (H : Z4 → ℝ) (y : Z4) :
    charge Q H y = charge Q0 (fun y => H (y + t)) (y - t) := by
  obtain ⟨-, hq, -⟩ := h6 Q0 (fun y => H (y + t))
  obtain ⟨q, hqd⟩ : ∃ q, q = charge Q0 (fun y => H (y + t)) := ⟨_, rfl⟩
  rw [← hqd] at hq ⊢
  have hg : ∀ x, greenOn Q (fun y => q (y - t)) x = greenOn Q0 q (x - t) := by
    intro x
    unfold greenOn
    refine Finset.sum_nbij' (fun y => y - t) (fun y => y + t) (fun y hy => (ht y).1 hy)
      (fun y hy => (ht _).2 ?_) (fun y _ => sub_add_cancel _ _)
      (fun y _ => add_sub_cancel_right _ _) (fun y _ => ?_)
    · rwa [add_sub_cancel_right]
    · rw [← C18_greenM_add (x - t) (y - t) t, sub_add_cancel, sub_add_cancel]
  have hq' : IsCharge Q H (fun y => q (y - t)) := by
    refine ⟨fun x hx => hq.1 _ fun h => hx ((ht x).2 h), fun x hx => ?_⟩
    have := hq.2 (x - t) ((ht x).1 hx)
    dsimp only at this ⊢
    rw [sub_add_cancel] at this
    rwa [hg]
  exact (congrFun ((h6 Q H).2.2 _ hq') y).symm

/-- The law of the process of an input is invariant under translations. -/
private theorem C18_stationary {Ω : Type} [MeasurableSpace Ω] {χ : 𝓢(ℝ, ℝ)} {N : ℝ}
    {P : Measure Ω} {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ}
    (H : IsLatticeInput χ N P h Fl) (hV : 0 ≤ Vsc χ N) (t : Z4) :
    P.map (fun ω (p : ℝ × Z4) => h p.1 (p.2 + t) ω) =
      P.map (fun ω (p : ℝ × Z4) => h p.1 p.2 ω) := by
  have : IsProbabilityMeasure P := H.gaussian.isProbabilityMeasure
  have mem : ∀ s : ℝ, max 0 (min s (Vsc χ N)) ∈ Set.Icc 0 (Vsc χ N) := fun s =>
    ⟨le_max_left _ _, max_le hV (min_le_right _ _)⟩
  have key : ∀ (s s' : ℝ) (x y : Z4), ∫ ω, h s x ω * h s' y ω ∂P =
      covH χ N (max 0 (min s (Vsc χ N))) (max 0 (min s' (Vsc χ N))) x y := by
    intro s s' x y
    have e1 : h s x = h (max 0 (min s (Vsc χ N))) x := funext (H.clamp s x)
    have e2 : h s' y = h (max 0 (min s' (Vsc χ N))) y := funext (H.clamp s' y)
    rw [e1, e2]
    exact H.cov_h _ (mem s) _ (mem s') x y
  refine pathLaw_gauss_eq ((pathLaw_gaussian H).comp_right fun p : ℝ × Z4 => (p.1, p.2 + t))
    (pathLaw_gaussian H) (Measurable.of_eval fun p => H.measurable_h _ _).aemeasurable
    (Measurable.of_eval fun p => H.measurable_h _ _).aemeasurable
    (fun p => H.centred_h _ _) (fun p => H.centred_h _ _) fun p q => ?_
  rw [covariance_eq_sub (pathLaw_memLp H _ _) (pathLaw_memLp H _ _),
    covariance_eq_sub (pathLaw_memLp H _ _) (pathLaw_memLp H _ _)]
  simp only [H.centred_h, zero_mul, sub_zero, Pi.mul_apply]
  rw [key, key]
  unfold covH
  rw [add_sub_add_right_eq_sub]

/-- The payoff read from countably many times. -/
private noncomputable def C18_pay (a L u z : ℝ) (g : ℝ × Z4 → ℝ) (y : Z4) : ℝ :=
  open scoped Classical in
  if ∀ n, u + g (pathLaw_time L n, y) - a * pathLaw_time L n ≤ z then
    max (u + g (L, y) - a * L) 0 else 0

private theorem C18_pay_eq {Ω : Type} (Ψ : ℝ → Z4 → Ω → ℝ) (a u z : ℝ) {L : ℝ}
    (hL : 0 ≤ L) (ω : Ω) (y : Z4) (hc : Continuous fun s => Ψ s y ω) :
    Rpay a L u z Ψ ω y = C18_pay a L u z (fun p => Ψ p.1 p.2 ω) y := by
  unfold Rpay C18_pay
  have h := pathLaw_forall_iff hL (f := fun s => u + Ψ s y ω - a * s)
    ((continuous_const.add hc).sub (continuous_const.mul continuous_id)) z
  by_cases hA : ∀ s ∈ Set.Icc 0 L, u + Ψ s y ω - a * s ≤ z
  · rw [ite_eq_left hA, ite_eq_left (h.2 hA)]
  · rw [ite_eq_right hA, ite_eq_right (mt h.1 hA)]

private theorem C18_pay_measurable (a L z : ℝ) :
    Measurable fun p : ℝ × (ℝ × Z4 → ℝ) => C18_pay a L (z - p.1) z p.2 := by
  refine Measurable.of_eval fun y => ?_
  unfold C18_pay
  have hg : ∀ s : ℝ, Measurable fun p : ℝ × (ℝ × Z4 → ℝ) => z - p.1 + p.2 (s, y) := fun s =>
    (measurable_const.sub measurable_fst).add
      ((measurable_pi_apply (s, y)).comp measurable_snd)
  refine Measurable.ite ?_ (((hg L).sub_const _).max measurable_const) measurable_const
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun n => measurableSet_le ((hg _).sub_const _) measurable_const

private theorem C18_expInt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasGaussianLaw X P) (c : ℝ) : Integrable (fun ω => Real.exp (c * X ω)) P := by
  have h : Integrable (fun x => Real.exp (c * x)) (P.map X) := by
    rw [hX.map_eq_gaussianReal]
    exact integrable_exp_mul_gaussianReal c
  exact (integrable_map_measure h.aestronglyMeasurable hX.aemeasurable).1 h

private theorem C18_rexp : IntegrableOn (fun r : ℝ => r * Real.exp (-r)) (Set.Ioi 0) := by
  refine (Real.GammaIntegral_convergent two_pos).congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]

/-- `N² E[...]` at the barrier `β`, with `f a r` the inner expectation. -/
private noncomputable def C18_int (f : ℝ → ℝ → ℝ) (N a v β : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ),
    N ^ 2 * (Real.exp (a * (r - β) - a ^ 2 * v / 2) * killedDensity v β r * f a r)

/-- The paths below the barrier, read from countably many times. -/
private def C18_set (b k a : ℝ) : Set (ℕ → ℝ) :=
  {w | ∀ m, w m - a * pathLaw_time k m ≤ b}

private theorem C18_set_measurable (b k a : ℝ) : MeasurableSet (C18_set b k a) := by
  unfold C18_set
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun m =>
    measurableSet_le ((measurable_pi_apply m).sub_const _) measurable_const

/-- The difference between `N²` times the conditional expectation and the main term. -/
private noncomputable def C18_diff (f : ℝ → ℝ → ℝ) (b k K N a v : ℝ) : (ℕ → ℝ) → ℝ :=
  (C18_set b k a).indicator fun w =>
    C18_int f N a v (max (b + a * k - w 0) 0) -
      max (b + a * k - w 0) 0 * Real.exp (2 * w 0) * K

private theorem C18_diff_measurable {f : ℝ → ℝ → ℝ} (hf : ∀ a, Measurable (f a))
    (b k K N a v : ℝ) : Measurable (C18_diff f b k K N a v) := by
  have h1 : Measurable (C18_int f N a v) := by
    have : Measurable fun p : ℝ × ℝ => N ^ 2 *
        (Real.exp (a * (p.2 - p.1) - a ^ 2 * v / 2) * killedDensity v p.1 p.2 * f a p.2) := by
      refine ((Measurable.mul ?_ ((hf a).comp measurable_snd)).const_mul _)
      refine Measurable.mul (by fun_prop) ?_
      unfold killedDensity
      fun_prop
    exact this.stronglyMeasurable.integral_prod_right'.measurable
  have h2 : Measurable fun w : ℕ → ℝ => max (b + a * k - w 0) 0 :=
    (measurable_const.sub (measurable_pi_apply 0)).max measurable_const
  refine Measurable.indicator ((h1.comp h2).sub ((h2.mul ?_).mul_const _))
    (C18_set_measurable b k a)
  exact Real.measurable_exp.comp ((measurable_pi_apply 0).const_mul _)

private theorem C18_split (N a v β r y : ℝ) (hv : 0 < v) :
    N ^ 2 * (Real.exp (a * (r - β) - a ^ 2 * v / 2) * killedDensity v β r * y) =
      N ^ 2 * Real.exp (-a ^ 2 * v / 2) * v ^ (-(3 : ℝ) / 2) * Real.exp (a * (r - β)) *
        (v ^ ((3 : ℝ) / 2) * killedDensity v β r) * y := by
  have h : v ^ (-(3 : ℝ) / 2) * v ^ ((3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hv, show -(3 : ℝ) / 2 + 3 / 2 = 0 by ring, Real.rpow_zero]
  rw [show a * (r - β) - a ^ 2 * v / 2 = a * (r - β) + -a ^ 2 * v / 2 by ring, Real.exp_add]
  linear_combination (-(N ^ 2 * Real.exp (a * (r - β)) * Real.exp (-a ^ 2 * v / 2) *
    killedDensity v β r * y)) * h

/-- The bound of the integrand, from `k_v(β, r) ≤ (2/π)^{1/2} β r v^{-3/2}`. -/
private theorem C18_bound (h4 : P09_killedBound) {N a v β r y C : ℝ} (hv : 0 < v)
    (hβ : 0 ≤ β) (hr : 0 ≤ r) (ha : 0 ≤ a) (ha2 : a ≤ 2) (hy : 0 ≤ y)
    (hyC : y ≤ C * Real.exp (-3 * r)) :
    ‖N ^ 2 * (Real.exp (a * (r - β) - a ^ 2 * v / 2) * killedDensity v β r * y)‖ ≤
      N ^ 2 * Real.exp (-a ^ 2 * v / 2) * v ^ (-(3 : ℝ) / 2) *
        (Real.sqrt (2 / Real.pi) * β * C) * (r * Real.exp (-r)) := by
  rw [C18_split N a v β r y hv]
  obtain ⟨h0, h1⟩ := h4.1 v β r hv hβ hr
  have hp : 0 ≤ v ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hv.le _
  have hQ : 0 ≤ v ^ ((3 : ℝ) / 2) * killedDensity v β r := mul_nonneg hp h0
  have hQ' : v ^ ((3 : ℝ) / 2) * killedDensity v β r ≤ Real.sqrt (2 / Real.pi) * β * r := by
    have h : v ^ ((3 : ℝ) / 2) * v ^ (-(3 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hv, show (3 : ℝ) / 2 + -3 / 2 = 0 by ring, Real.rpow_zero]
    calc _ ≤ v ^ ((3 : ℝ) / 2) *
            (Real.sqrt (2 / Real.pi) * β * r * v ^ (-(3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left h1 hp
      _ = Real.sqrt (2 / Real.pi) * β * r * (v ^ ((3 : ℝ) / 2) * v ^ (-(3 : ℝ) / 2)) := by
          ring
      _ = _ := by rw [h, mul_one]
  have hE : Real.exp (a * (r - β)) ≤ Real.exp (2 * r) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg ha hβ, mul_nonneg (sub_nonneg.2 ha2) hr])
  have hc : 0 ≤ N ^ 2 * Real.exp (-a ^ 2 * v / 2) * v ^ (-(3 : ℝ) / 2) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (Real.rpow_nonneg hv.le _)
  rw [Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) hQ) hy)]
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hE hc) hQ' hQ
    (mul_nonneg hc (Real.exp_pos _).le)) hyC hy
    (mul_nonneg (mul_nonneg hc (Real.exp_pos _).le)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hβ) hr))).trans_eq ?_
  have he : Real.exp (-r) = Real.exp (2 * r) * Real.exp (-3 * r) := by
    rw [← Real.exp_add]
    ring_nf
  rw [he]
  ring

theorem C18_conditional_holds (h1 : C16_conditionalFormula) (h2 : C17_slope)
    (h3 : P01_normalization) (h4 : P09_killedBound) (h5 : S08_variance) (h6 : C01_charge)
    (h7 : C02_bounds) : C18_conditional := by
  intro χ hχ M hM b d L k ε hb hL hk hε Ω' _ P' _ Ψ Fl' hΨ
  obtain ⟨-, -, -, htop, -, htau, -⟩ := h5 χ hχ
  have hVL : 0 ≤ Vsc χ (tau χ L) := by
    rw [(htau L hL.le).2]
    exact hL.le
  obtain ⟨z, hz⟩ : ∃ z, z = b + d := ⟨_, rfl⟩
  -- the inner expectation at the origin cube
  obtain ⟨f, hf⟩ : ∃ f : Z4 → ℝ → ℝ → ℝ, ∀ x0 a r, f x0 a r =
      ∫ ω', charge (cube M 0) (C18_pay a L (z - r) z (fun p => Ψ p.1 p.2 ω')) x0 ∂P' :=
    ⟨_, fun _ _ _ => rfl⟩
  have hΨm : Measurable fun ω' (p : ℝ × Z4) => Ψ p.1 p.2 ω' :=
    Measurable.of_eval fun p => hΨ.measurable_h _ _
  have hfR : ∀ x0 a r,
      ∫ ω', charge (cube M 0) (Rpay a L (z - r) z Ψ ω') x0 ∂P' = f x0 a r := by
    intro x0 a r
    rw [hf]
    refine integral_congr_ae (Eventually.of_forall fun ω' => ?_)
    have : Rpay a L (z - r) z Ψ ω' = C18_pay a L (z - r) z (fun p => Ψ p.1 p.2 ω') :=
      funext fun y => C18_pay_eq Ψ a _ z hL.le ω' y (hΨ.continuous _ _)
    simp only [this]
  have hfm : ∀ x0 a, Measurable (f x0 a) := by
    intro x0 a
    rw [funext (hf x0 a)]
    have : Measurable fun p : ℝ × Ω' =>
        charge (cube M 0) (C18_pay a L (z - p.1) z (fun q => Ψ q.1 q.2 p.2)) x0 :=
      pathPay_charge_measurable h7 _ _
        ((C18_pay_measurable a L z).comp (measurable_fst.prodMk (hΨm.comp measurable_snd)))
    exact this.stronglyMeasurable.integral_prod_right'.measurable
  have hf0 : ∀ x0 a r, 0 ≤ f x0 a r := by
    intro x0 a r
    rw [hf]
    exact integral_nonneg fun _ => (pathPay_charge_bounds h7 _ _ _).1
  obtain ⟨Cf, hCf⟩ : ∃ Cf : Z4 → ℝ, ∀ x0,
      Cf x0 = Real.exp (3 * z) * ∫ ω', Real.exp (3 * Ψ L x0 ω') ∂P' := ⟨_, fun _ => rfl⟩
  have hCf0 : ∀ x0, 0 ≤ Cf x0 := by
    intro x0
    rw [hCf]
    exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hfle : ∀ x0 a r, 0 ≤ a → f x0 a r ≤ Cf x0 * Real.exp (-3 * r) := by
    intro x0 a r ha
    have hexp := C18_expInt ((pathLaw_gaussian hΨ).hasGaussianLaw_eval (t := (L, x0))) 3
    have hpt : ∀ ω', charge (cube M 0) (C18_pay a L (z - r) z (fun p => Ψ p.1 p.2 ω')) x0 ≤
        Real.exp (3 * z) * Real.exp (-3 * r) * Real.exp (3 * Ψ L x0 ω') := by
      intro ω'
      have h3e : Real.exp (3 * z) * Real.exp (-3 * r) * Real.exp (3 * Ψ L x0 ω') =
          Real.exp (3 * (z - r + Ψ L x0 ω')) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf
      rw [h3e]
      refine (pathPay_charge_bounds h7 _ _ _).2.trans (max_le ?_ (Real.exp_pos _).le)
      have ht : max (z - r + Ψ L x0 ω' - a * L) 0 ≤
          Real.exp (3 * (z - r + Ψ L x0 ω')) := by
        refine max_le ?_ (Real.exp_pos _).le
        have h1e := Real.add_one_le_exp (3 * (z - r + Ψ L x0 ω'))
        have h2e := Real.exp_pos (3 * (z - r + Ψ L x0 ω'))
        have h3a := mul_nonneg ha hL.le
        rcases le_total 0 (z - r + Ψ L x0 ω') with h | h
        · linarith
        · linarith
      unfold C18_pay
      split_ifs
      exacts [ht, (Real.exp_pos _).le]
    rw [hf, hCf]
    calc _ ≤ ∫ ω', Real.exp (3 * z) * Real.exp (-3 * r) * Real.exp (3 * Ψ L x0 ω') ∂P' :=
          integral_mono_of_nonneg
            (Eventually.of_forall fun ω' => (pathPay_charge_bounds h7 _ _ _).1)
            (hexp.const_mul _) (Eventually.of_forall hpt)
      _ = _ := by
          rw [integral_const_mul]
          ring
  -- the cube of `x` is moved to the origin
  have hshift : ∀ (x : Z4) (a r : ℝ),
      ∫ ω', charge (cubeOf M x) (Rpay a L (z - r) z Ψ ω') x ∂P' =
        f (fun i => x i % (M : ℤ)) a r := by
    intro x a r
    obtain ⟨t, ht⟩ : ∃ t : Z4, t = fun i => (M : ℤ) * (x i / (M : ℤ)) := ⟨_, rfl⟩
    have hxt : x - t = fun i => x i % (M : ℤ) := by
      funext i
      rw [ht]
      exact (Int.emod_def _ _).symm
    have hmem : ∀ y, y ∈ cubeOf M x ↔ y - t ∈ cube M 0 := by
      intro y
      simp only [cubeOf, cube, Fintype.mem_piFinset, Finset.mem_Ico, Pi.zero_apply,
        mul_zero, zero_add, Pi.sub_apply, ht]
      exact forall_congr' fun i => by omega
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : (ℝ × Z4 → ℝ) → ℝ, Φ = fun g =>
        charge (cube M 0) (C18_pay a L (z - r) z g) (fun i => x i % (M : ℤ)) := ⟨_, rfl⟩
    have hΦm : Measurable Φ := by
      rw [hΦ]
      exact pathPay_charge_measurable h7 _ _
        ((C18_pay_measurable a L z).comp (measurable_const.prodMk measurable_id))
    have hpay : ∀ ω', charge (cubeOf M x) (Rpay a L (z - r) z Ψ ω') x =
        Φ (fun p => Ψ p.1 (p.2 + t) ω') := by
      intro ω'
      rw [C18_charge_shift h6 _ _ t hmem, hxt, hΦ]
      exact congrArg (fun H => charge (cube M 0) H fun i => x i % (M : ℤ))
        (funext fun y => C18_pay_eq Ψ a _ z hL.le ω' (y + t) (hΨ.continuous _ _))
    have hmt : Measurable fun ω' (p : ℝ × Z4) => Ψ p.1 (p.2 + t) ω' :=
      Measurable.of_eval fun p => hΨ.measurable_h _ _
    rw [integral_congr_ae (Eventually.of_forall hpay), hf]
    calc ∫ ω', Φ (fun p => Ψ p.1 (p.2 + t) ω') ∂P'
        = ∫ g, Φ g ∂(P'.map fun ω' (p : ℝ × Z4) => Ψ p.1 (p.2 + t) ω') :=
          (integral_map hmt.aemeasurable hΦm.aestronglyMeasurable).symm
      _ = ∫ g, Φ g ∂(P'.map fun ω' (p : ℝ × Z4) => Ψ p.1 p.2 ω') := by
          rw [C18_stationary hΨ hVL t]
      _ = ∫ ω', Φ (fun p => Ψ p.1 p.2 ω') ∂P' :=
          integral_map hΨm.aemeasurable hΦm.aestronglyMeasurable
      _ = _ := by rw [hΦ]
  -- the law of the coarse path at one site
  obtain ⟨ΩB, _, Q, B, _, hB⟩ := LatticeProb.brownianMotionExists_holds
  have mY : AEMeasurable (fun ω n => B (pathLaw_time k n).toNNReal ω) Q :=
    AEMeasurable.of_eval fun n => hB.toIsPreBrownianReal.aemeasurable _
  have gY : IsGaussianProcess (fun n => B (pathLaw_time k n).toNNReal) Q :=
    hB.toIsPreBrownianReal.isGaussianProcess.comp_right
      fun n => (pathLaw_time k n).toNNReal
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (ℕ → ℝ),
      μ = Q.map fun ω n => B (pathLaw_time k n).toNNReal ω := ⟨_, rfl⟩
  have : IsProbabilityMeasure μ := by
    rw [hμ]
    exact (Measure.isProbabilityMeasure_map_iff mY).2 inferInstance
  have hlaw : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ) (N : ℝ), 0 < N → k ≤ Vsc χ N →
      IsLatticeInput χ N P h Fl → ∀ x : Z4,
      P.map (fun ω n => h (pathLaw_time k n) x ω) = μ := by
    intro Ω _ P _ h Fl N hN hkN hh x
    have hmem : ∀ n, pathLaw_time k n ∈ Set.Icc 0 (Vsc χ N) := fun n =>
      ⟨(pathLaw_time_mem hk n).1, (pathLaw_time_mem hk n).2.trans hkN⟩
    rw [hμ]
    refine pathLaw_gauss_eq
      ((pathLaw_gaussian hh).comp_right fun n => (pathLaw_time k n, x)) gY
      (Measurable.of_eval fun n => hh.measurable_h _ _).aemeasurable mY
      (fun n => hh.centred_h _ _) (fun n => hB.toIsPreBrownianReal.integral_eval _)
      fun n m => ?_
    rw [pathLaw_cov h5 hχ hN hh x (hmem n) (hmem m),
      hB.toIsPreBrownianReal.covariance_eval, NNReal.coe_min,
      Real.coe_toNNReal _ (hmem n).1, Real.coe_toNNReal _ (hmem m).1]
  have hw0 : HasGaussianLaw (fun w : ℕ → ℝ => w 0) μ := by
    refine ⟨(measurable_pi_apply 0).aemeasurable, ?_⟩
    rw [hμ, AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable mY]
    exact (gY.hasGaussianLaw_eval (t := 0)).isGaussian_map
  -- the constants of the main term
  obtain ⟨J, hJd⟩ : ∃ J : Z4 → ℝ, ∀ x0,
      J x0 = Jint χ (fun H => charge (cube M 0) H x0) L P' Ψ z := ⟨_, fun _ => rfl⟩
  obtain ⟨K, hKd⟩ : ∃ K : Z4 → ℝ, ∀ x0,
      K x0 = Real.exp (-2 * k) * (Real.exp (2 * d) * J x0) := ⟨_, fun _ => rfl⟩
  obtain ⟨I, hId⟩ : ∃ I : Z4 → ℝ, ∀ x0,
      I x0 = ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (2 * r) * f x0 2 r :=
    ⟨_, fun _ => rfl⟩
  have hJ : ∀ x0, J x0 = Real.sqrt (2 / Real.pi) * Real.exp (-2 * cstar χ) *
      Real.exp (2 * L) * (Real.exp (-2 * z) * I x0) := by
    intro x0
    rw [hJd, hId]
    unfold Jint
    congr 1
    rw [← (Measure.measurePreserving_sub_left volume z).setIntegral_preimage_emb
      (Homeomorph.subLeft z).measurableEmbedding]
    have : (fun r => z - r) ⁻¹' Set.Iio z = Set.Ioi 0 := by
      ext r
      simp
    rw [this, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    dsimp only
    rw [sub_sub_cancel, hfR, show -2 * (z - r) = -2 * z + 2 * r by ring, Real.exp_add]
    ring
  have hK : ∀ x0, K x0 = Real.exp (-2 * k - 2 * b + 2 * L - 2 * cstar χ) *
      Real.sqrt (2 / Real.pi) * I x0 := by
    intro x0
    have he : Real.exp (-2 * k - 2 * b + 2 * L - 2 * cstar χ) = Real.exp (-2 * k) *
        Real.exp (2 * d) * Real.exp (-2 * cstar χ) * Real.exp (2 * L) *
        Real.exp (-2 * z) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hz]
      ring_nf
    rw [hKd, hJ, he]
    ring
  -- the limits of the scales
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = Real.exp (-2 * cstar χ) * Real.exp (2 * (L + k)) :=
    ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hcd]
    positivity
  have ha : Tendsto (fun N => slope (Vsc χ N)) atTop (𝓝 2) := by
    have h0 : Tendsto (fun n : ℝ => Real.log n / n) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h1' : Tendsto (fun N => 2 - 3 / 4 * (Real.log (Vsc χ N) / Vsc χ N)) atTop
        (𝓝 (2 - 3 / 4 * 0)) := tendsto_const_nhds.sub ((h0.comp htop).const_mul _)
    rw [mul_zero, sub_zero] at h1'
    refine h1'.congr' ?_
    filter_upwards [htop.eventually_gt_atTop 0] with N hN
    unfold slope mlat
    field_simp
  have hv : Tendsto (fun N => Vsc χ N - L - k) atTop atTop := by
    have := tendsto_atTop_add_const_right atTop (-k)
      (tendsto_atTop_add_const_right atTop (-L) htop)
    simpa only [← sub_eq_add_neg] using this
  have hc : Tendsto (fun N => N ^ 2 *
      Real.exp (-(slope (Vsc χ N)) ^ 2 * (Vsc χ N - L - k) / 2) *
      (Vsc χ N - L - k) ^ (-(3 : ℝ) / 2)) atTop (𝓝 c) := by
    have hr : Tendsto (fun N => Vsc χ N / (Vsc χ N - L - k)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun N => 1 - (L + k) / Vsc χ N) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop htop)
      rw [sub_zero] at h0
      have h0' := h0.inv₀ one_ne_zero
      rw [inv_one] at h0'
      refine h0'.congr' ?_
      filter_upwards [htop.eventually_gt_atTop 0] with N hN
      rw [one_sub_div hN.ne', inv_div, sub_add_eq_sub_sub]
    have h2' : Tendsto (fun N => Real.exp (slope (Vsc χ N) ^ 2 * (L + k) / 2)) atTop
        (𝓝 (Real.exp (2 ^ 2 * (L + k) / 2))) :=
      (Real.continuous_exp.tendsto _).comp (((ha.pow 2).mul_const _).div_const _)
    have h3' := hr.rpow_const (p := (3 : ℝ) / 2) (Or.inl one_ne_zero)
    have hprod := ((h3 χ hχ).mul h2').mul h3'
    have hval : Real.exp (-2 * cstar χ) * Real.exp (2 ^ 2 * (L + k) / 2) *
        (1 : ℝ) ^ ((3 : ℝ) / 2) = c := by
      rw [Real.one_rpow, mul_one, hcd, show (2 : ℝ) ^ 2 * (L + k) / 2 = 2 * (L + k) by ring]
    rw [hval] at hprod
    refine hprod.congr' ?_
    filter_upwards [htop.eventually_gt_atTop (L + k), htop.eventually_gt_atTop 0]
      with N hN hn
    have hv0 : 0 < Vsc χ N - L - k := by linarith
    have hne : Vsc χ N ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
    rw [Real.div_rpow hn.le hv0.le, show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring,
      Real.rpow_neg hn.le, Real.rpow_neg hv0.le,
      show -(slope (Vsc χ N)) ^ 2 * (Vsc χ N - L - k) / 2 =
        -(slope (Vsc χ N)) ^ 2 * Vsc χ N / 2 + slope (Vsc χ N) ^ 2 * (L + k) / 2 by ring,
      Real.exp_add]
    field_simp
  have hev : ∀ᶠ N : ℝ in atTop, 0 < N ∧ L + k < Vsc χ N ∧ 0 ≤ slope (Vsc χ N) ∧
      slope (Vsc χ N) ≤ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), htop.eventually_gt_atTop (L + k),
      htop.eventually_ge_atTop 1,
      ha.eventually (eventually_ge_nhds (show (0 : ℝ) < 2 by norm_num))]
      with N hN hLk hn1 ha0
    refine ⟨hN, hLk, ha0, ?_⟩
    unfold slope mlat
    rw [div_le_iff₀ (lt_of_lt_of_le one_pos hn1)]
    linarith [Real.log_nonneg hn1]
  -- domination in the path
  obtain ⟨I1, hI1⟩ : ∃ I1 : ℝ, I1 = ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-r) := ⟨_, rfl⟩
  have hI10 : 0 ≤ I1 := by
    rw [hI1]
    exact setIntegral_nonneg measurableSet_Ioi fun r hr =>
      mul_nonneg (le_of_lt hr) (Real.exp_pos _).le
  obtain ⟨C1, hC1⟩ : ∃ C1 : Z4 → ℝ, ∀ x0,
      C1 x0 = (c + 1) * (Real.sqrt (2 / Real.pi) * Cf x0) * I1 := ⟨_, fun _ => rfl⟩
  have hC10 : ∀ x0, 0 ≤ C1 x0 := by
    intro x0
    rw [hC1]
    exact mul_nonneg (mul_nonneg (by linarith)
      (mul_nonneg (Real.sqrt_nonneg _) (hCf0 x0))) hI10
  have hdom : ∀ x0, Integrable (fun w : ℕ → ℝ =>
      (|b + 2 * k| + |w 0|) * (C1 x0 + |K x0| * Real.exp (2 * w 0))) μ := by
    intro x0
    have hA : MemLp (fun w : ℕ → ℝ => |b + 2 * k| + |w 0|) 2 μ := by
      have h1A := (memLp_const (μ := μ) (p := 2) |b + 2 * k|).add hw0.memLp_two.norm
      exact h1A
    have hE : MemLp (fun w : ℕ → ℝ => Real.exp (2 * w 0)) 2 μ := by
      have hm : AEStronglyMeasurable (fun w : ℕ → ℝ => Real.exp (2 * w 0)) μ :=
        (Real.measurable_exp.comp
          ((measurable_pi_apply 0).const_mul _)).aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq hm).2 ?_
      refine (C18_expInt hw0 4).congr (Eventually.of_forall fun w => ?_)
      dsimp only
      rw [sq, ← Real.exp_add]
      ring_nf
    have hB : MemLp (fun w : ℕ → ℝ => C1 x0 + |K x0| * Real.exp (2 * w 0)) 2 μ := by
      have h1B := (memLp_const (μ := μ) (p := 2) (C1 x0)).add (hE.const_mul |K x0|)
      exact h1B
    exact hA.integrable_mul hB
  have hβle : ∀ (a : ℝ), 0 ≤ a → a ≤ 2 → ∀ w : ℕ → ℝ,
      max (b + a * k - w 0) 0 ≤ |b + 2 * k| + |w 0| := by
    intro a _ ha2 w
    refine max_le ?_ (by positivity)
    have := mul_le_mul_of_nonneg_right ha2 hk
    linarith [le_abs_self (b + 2 * k), neg_le_abs (w 0)]
  -- the limit of the expectation over the path
  have hlim : ∀ x0 ∈ cube M 0, Tendsto (fun N => ∫ w, |C18_diff (f x0) b k (K x0) N
      (slope (Vsc χ N)) (Vsc χ N - L - k) w| ∂μ) atTop (𝓝 0) := by
    intro x0 hx0
    have h00 : (0 : ℝ) = ∫ _ : ℕ → ℝ, (0 : ℝ) ∂μ := by simp
    rw [h00]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun w => (|b + 2 * k| + |w 0|) * (C1 x0 + |K x0| * Real.exp (2 * w 0)))
      (Eventually.of_forall fun N =>
        (C18_diff_measurable (hfm x0) _ _ _ _ _ _).abs.aestronglyMeasurable)
      ?_ (hdom x0) (Eventually.of_forall fun w => ?_)
    · filter_upwards [hev, hc.eventually (eventually_le_nhds (lt_add_one c))]
        with N ⟨_, hLk, ha0, ha2⟩ hcN
      refine Eventually.of_forall fun w => ?_
      have hv0 : 0 < Vsc χ N - L - k := by linarith
      have hβ0 : 0 ≤ max (b + slope (Vsc χ N) * k - w 0) 0 := le_max_right _ _
      rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
      unfold C18_diff
      refine (norm_indicator_le_norm_self _ _).trans ?_
      have hG : ‖C18_int (f x0) N (slope (Vsc χ N)) (Vsc χ N - L - k)
          (max (b + slope (Vsc χ N) * k - w 0) 0)‖ ≤
          max (b + slope (Vsc χ N) * k - w 0) 0 * C1 x0 := by
        unfold C18_int
        refine (norm_integral_le_of_norm_le (C18_rexp.const_mul
          ((c + 1) * (Real.sqrt (2 / Real.pi) *
            max (b + slope (Vsc χ N) * k - w 0) 0 * Cf x0)))
          ((ae_restrict_iff' measurableSet_Ioi).2
            (Eventually.of_forall fun r hr => ?_))).trans_eq ?_
        · refine (C18_bound h4 hv0 hβ0 (le_of_lt hr) ha0 ha2 (hf0 _ _ _)
            (hfle _ _ _ ha0)).trans ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcN (mul_nonneg
              (mul_nonneg (Real.sqrt_nonneg _) hβ0) (hCf0 x0)))
            (mul_nonneg (le_of_lt hr) (Real.exp_pos _).le)
        · rw [integral_const_mul, ← hI1, hC1]
          ring
      refine (norm_sub_le _ _).trans ?_
      have hM' : ‖max (b + slope (Vsc χ N) * k - w 0) 0 * Real.exp (2 * w 0) * K x0‖ =
          max (b + slope (Vsc χ N) * k - w 0) 0 * (|K x0| * Real.exp (2 * w 0)) := by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hβ0,
          abs_of_pos (Real.exp_pos _)]
        ring
      rw [hM']
      refine (add_le_add hG le_rfl).trans ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_right (hβle _ ha0 ha2 w)
        (add_nonneg (hC10 x0) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le))
    · obtain ⟨β, hβd⟩ : ∃ β : ℝ, β = max (b + 2 * k - w 0) 0 := ⟨_, rfl⟩
      have hβ : Tendsto (fun N => max (b + slope (Vsc χ N) * k - w 0) 0) atTop (𝓝 β) := by
        rw [hβd]
        exact (((ha.mul_const k).const_add b).sub_const _).max tendsto_const_nhds
      have hβ0 : 0 ≤ β := hβd ▸ le_max_right _ _
      have hG : Tendsto (fun N => C18_int (f x0) N (slope (Vsc χ N)) (Vsc χ N - L - k)
          (max (b + slope (Vsc χ N) * k - w 0) 0)) atTop
          (𝓝 (c * Real.sqrt (2 / Real.pi) * β * Real.exp (-2 * β) * I x0)) := by
        have hval : c * Real.sqrt (2 / Real.pi) * β * Real.exp (-2 * β) * I x0 =
            ∫ r in Set.Ioi (0 : ℝ), c * Real.exp (2 * (r - β)) *
              (Real.sqrt (2 / Real.pi) * β * r) * f x0 2 r := by
          rw [hId, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
          rw [show 2 * (r - β) = 2 * r + -2 * β by ring, Real.exp_add]
          ring
        rw [hval]
        unfold C18_int
        refine tendsto_integral_filter_of_dominated_convergence
          (fun r => (c + 1) * (Real.sqrt (2 / Real.pi) * (β + 1) * Cf x0) *
            (r * Real.exp (-r))) (Eventually.of_forall fun N => ?_) ?_
          (C18_rexp.const_mul _) ((ae_restrict_iff' measurableSet_Ioi).2
            (Eventually.of_forall fun r hr => ?_))
        · refine ((Measurable.mul ?_ (hfm x0 _)).const_mul _).aestronglyMeasurable
          refine Measurable.mul (by fun_prop) ?_
          unfold killedDensity
          fun_prop
        · filter_upwards [hev, hc.eventually (eventually_le_nhds (lt_add_one c)),
            hβ.eventually (eventually_le_nhds (lt_add_one β))]
            with N ⟨_, hLk, ha0, ha2⟩ hcN hβN
          refine (ae_restrict_iff' measurableSet_Ioi).2
            (Eventually.of_forall fun r hr => ?_)
          have hv0 : 0 < Vsc χ N - L - k := by linarith
          refine (C18_bound h4 hv0 (le_max_right _ _) (le_of_lt hr) ha0 ha2 (hf0 _ _ _)
            (hfle _ _ _ ha0)).trans ?_
          refine mul_le_mul_of_nonneg_right (mul_le_mul hcN
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hβN (Real.sqrt_nonneg _)) (hCf0 x0))
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)) (hCf0 x0))
            (by linarith)) (mul_nonneg (le_of_lt hr) (Real.exp_pos _).le)
        · have hf2 : Tendsto (fun N => f x0 (slope (Vsc χ N)) r) atTop (𝓝 (f x0 2 r)) := by
            have := (h2 χ hχ L hL z r hr Ω' P' Ψ Fl' hΨ (cube M 0) x0 hx0).comp ha
            simpa only [Function.comp_def, hfR] using this
          have hkd : Tendsto (fun N => (Vsc χ N - L - k) ^ ((3 : ℝ) / 2) *
              killedDensity (Vsc χ N - L - k) (max (b + slope (Vsc χ N) * k - w 0) 0) r)
              atTop (𝓝 (Real.sqrt (2 / Real.pi) * β * r)) :=
            (h4.2 β r).comp (hv.prodMk (hβ.prodMk tendsto_const_nhds))
          have hE := (Real.continuous_exp.tendsto _).comp
            (ha.mul ((tendsto_const_nhds (x := r)).sub hβ))
          refine (((hc.mul hE).mul hkd).mul hf2).congr' ?_
          filter_upwards [hev] with N ⟨_, hLk, _, _⟩
          have hv0 : 0 < Vsc χ N - L - k := by linarith
          exact (C18_split _ _ _ _ _ _ hv0).symm
      have hM' : Tendsto (fun N => max (b + slope (Vsc χ N) * k - w 0) 0 *
          Real.exp (2 * w 0) * K x0) atTop (𝓝 (β * Real.exp (2 * w 0) * K x0)) :=
        (hβ.mul_const _).mul_const _
      have h0 : c * Real.sqrt (2 / Real.pi) * β * Real.exp (-2 * β) * I x0 -
          β * Real.exp (2 * w 0) * K x0 = 0 := by
        rcases le_total (b + 2 * k - w 0) 0 with h | h
        · rw [hβd, max_eq_right h]
          ring
        · have he : Real.exp (-2 * cstar χ) * Real.exp (2 * (L + k)) *
              Real.exp (-2 * (b + 2 * k - w 0)) =
              Real.exp (2 * w 0) * Real.exp (-2 * k - 2 * b + 2 * L - 2 * cstar χ) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            ring_nf
          rw [hβd, max_eq_left h, hcd, hK]
          linear_combination
            (Real.sqrt (2 / Real.pi) * (b + 2 * k - w 0) * I x0) * he
      have hsub := hG.sub hM'
      rw [h0] at hsub
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
        (tendsto_zero_iff_norm_tendsto_zero.1 hsub)
      rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
      exact norm_indicator_le_norm_self _ _
  have hbig : ∀ᶠ N : ℝ in atTop, ∀ x0 ∈ cube M 0, ∫ w, |C18_diff (f x0) b k (K x0) N
      (slope (Vsc χ N)) (Vsc χ N - L - k) w| ∂μ ≤ ε :=
    (Finset.eventually_all _).2 fun x0 hx0 =>
      (hlim x0 hx0).eventually (eventually_le_nhds hε)
  filter_upwards [hev, hbig] with N ⟨hN, hLk, ha0, ha2⟩ hN2
  intro Ω _ P _ h Fl hh x n a main
  have hx0 : (fun i => x i % (M : ℤ)) ∈ cube M 0 := by
    have hM0 : (0 : ℤ) < M := by exact_mod_cast hM
    simp only [cube, Fintype.mem_piFinset, Finset.mem_Ico, Pi.zero_apply, mul_zero, zero_add]
    exact fun i => ⟨Int.emod_nonneg _ hM0.ne', Int.emod_lt_of_pos _ hM0⟩
  obtain ⟨x0, hx0d⟩ : ∃ x0 : Z4, x0 = fun i => x i % (M : ℤ) := ⟨_, rfl⟩
  rw [← hx0d] at hx0
  have hW : Measurable fun ω m => h (pathLaw_time k m) x ω :=
    Measurable.of_eval fun m => hh.measurable_h _ _
  have hWμ := hlaw Ω P h Fl N hN (by linarith) hh x
  have hcond : ∀ ω, (∀ s ∈ Set.Icc 0 k, h s x ω - a * s ≤ b) ↔
      (fun m => h (pathLaw_time k m) x ω) ∈ C18_set b k a := fun ω =>
    (pathLaw_forall_iff hk (f := fun s => h s x ω - a * s)
      ((hh.continuous x ω).sub (continuous_const.mul continuous_id)) b).symm
  obtain ⟨G, hG⟩ : ∃ G : (ℕ → ℝ) → ℝ, G = (C18_set b k a).indicator fun w =>
      max (b + a * k - w 0) 0 * Real.exp (2 * w 0) * K x0 := ⟨_, rfl⟩
  have hGm : Measurable G := by
    rw [hG]
    refine Measurable.indicator (Measurable.mul_const (Measurable.mul
      ((measurable_const.sub (measurable_pi_apply 0)).max measurable_const)
      (Real.measurable_exp.comp ((measurable_pi_apply 0).const_mul _))) _)
      (C18_set_measurable b k a)
  have hmain : ∀ ω, main ω = G (fun m => h (pathLaw_time k m) x ω) := by
    intro ω
    obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, w = fun m => h (pathLaw_time k m) x ω := ⟨_, rfl⟩
    have w0 : w 0 = h k x ω := by
      rw [hw]
      rfl
    have hcw : (∀ s ∈ Set.Icc 0 k, h s x ω - a * s ≤ b) ↔ w ∈ C18_set b k a := by
      rw [hw]
      exact hcond ω
    rw [← hw, hG]
    show (open scoped Classical in
      if ∀ s ∈ Set.Icc 0 k, h s x ω - a * s ≤ b then
        (b + a * k - h k x ω) * Real.exp (2 * h k x ω - 2 * k) else 0) *
      (Real.exp (2 * d) * Jint χ (fun H => charge (cube M 0) H fun i => x i % (M : ℤ))
        L P' Ψ (b + d)) = _
    rw [← hz, ← hx0d, ← hJd]
    by_cases hA : ∀ s ∈ Set.Icc 0 k, h s x ω - a * s ≤ b
    · have hα : 0 ≤ b + a * k - h k x ω := by
        have := hA k ⟨hk, le_rfl⟩
        linarith
      rw [ite_eq_left hA, Set.indicator_of_mem (hcw.1 hA), w0, max_eq_left hα, hKd,
        show 2 * h k x ω - 2 * k = 2 * h k x ω + -2 * k by ring, Real.exp_add]
      ring
    · rw [ite_eq_right hA, Set.indicator_of_notMem (mt hcw.2 hA), zero_mul]
  have hGi : Integrable G μ := by
    refine (hdom x0).mono' hGm.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [hG]
    refine (norm_indicator_le_norm_self _ _).trans ?_
    have hβ0 : 0 ≤ max (b + a * k - w 0) 0 := le_max_right _ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hβ0, abs_of_pos (Real.exp_pos _),
      mul_assoc, mul_comm (Real.exp _)]
    exact mul_le_mul (hβle a ha0 ha2 w) (le_add_of_nonneg_left (hC10 x0))
      (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (by positivity)
  refine ⟨?_, ?_⟩
  · rw [← hWμ] at hGi
    have := (integrable_map_measure hGm.aestronglyMeasurable hW.aemeasurable).1 hGi
    exact this.congr (Eventually.of_forall fun ω => (hmain ω).symm)
  have hCE := h1 χ hχ N L k hN hL hk (show k < Vsc χ N - L by linarith) M hM b d
    Ω P h Fl hh Ω' P' Ψ Fl' hΨ x
  dsimp only at hCE
  have hdm := C18_diff_measurable (hfm x0) b k (K x0) N a (n - L - k)
  have hdiff : (fun ω => |N ^ 2 * (P[fun ω => charge (cubeOf M x)
        (payoff n b d (colPath n L h x) ω) x|coarseSigma h k]) ω - main ω|) =ᵐ[P]
      fun ω => |C18_diff (f x0) b k (K x0) N a (n - L - k)
        (fun m => h (pathLaw_time k m) x ω)| := by
    filter_upwards [hCE] with ω hω
    rw [hω, hmain ω]
    congr 1
    obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, w = fun m => h (pathLaw_time k m) x ω := ⟨_, rfl⟩
    have w0 : w 0 = h k x ω := by
      rw [hw]
      rfl
    have hcw : (∀ s ∈ Set.Icc 0 k, h s x ω - a * s ≤ b) ↔ w ∈ C18_set b k a := by
      rw [hw]
      exact hcond ω
    rw [← hw, hG]
    unfold C18_diff
    by_cases hA : ∀ s ∈ Set.Icc 0 k, h s x ω - a * s ≤ b
    · have hα : 0 ≤ b + a * k - h k x ω := by
        have := hA k ⟨hk, le_rfl⟩
        linarith
      rw [ite_eq_left hA, Set.indicator_of_mem (hcw.1 hA), Set.indicator_of_mem (hcw.1 hA), w0,
        max_eq_left hα]
      congr 1
      unfold C18_int
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      rw [← hz, hshift, ← hx0d]
    · rw [ite_eq_right hA, Set.indicator_of_notMem (mt hcw.2 hA),
        Set.indicator_of_notMem (mt hcw.2 hA), mul_zero, sub_zero]
  calc _ = ∫ ω, |C18_diff (f x0) b k (K x0) N a (n - L - k)
          (fun m => h (pathLaw_time k m) x ω)| ∂P := integral_congr_ae hdiff
    _ = ∫ w, |C18_diff (f x0) b k (K x0) N a (n - L - k) w|
          ∂(P.map fun ω m => h (pathLaw_time k m) x ω) :=
        (integral_map (f := fun w => |C18_diff (f x0) b k (K x0) N a (n - L - k) w|)
          hW.aemeasurable hdm.abs.aestronglyMeasurable).symm
    _ = ∫ w, |C18_diff (f x0) b k (K x0) N a (n - L - k) w| ∂μ := by rw [hWμ]
    _ ≤ ε := hN2 x0 hx0

end D4
