/-
Symmetry in final rotors, the half error lemma: the half-error bound from the bounds at one
vertex, by summation over the region.
At a vertex, `baseBound` where the base loss is positive for every base reference, `nearBound` and
`crudeBound` where `B_0` occurs, and else `vertexBound` at the largest `n` at which `B_n` does not occur (the
limit `n → ∞` if there is none). Then `tailBound`, and `∑ 𝓛 ≤ D_1^s / c` by `weightLower`.
-/
import FinalRotors.K2Loss
import FinalRotors.K2Discard

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

namespace K2Sum

/-- A sum over all pairs with weights between two multiples of a weight on the references. -/
private theorem weighted {w l : Z2 × Z2 → ℝ} {W : Ref → ℝ} {cw Cw : ℝ} (cw0 : 0 ≤ cw) (Cw0 : 0 ≤ Cw)
    (wz : ∀ a : Z2 × Z2, ¬ Compatible a.1 a.2 → w a = 0) (l0 : ∀ a, 0 ≤ l a)
    (W0 : ∀ a, 0 ≤ W a) (up : ∀ a : Ref, w a.1 ≤ Cw * W a) (low : ∀ a : Ref, cw * W a ≤ w a.1)
    (s : Summable fun a : Ref => W a * l a.1) :
    ENNReal.ofReal (cw * ∑' a : Ref, W a * l a.1) ≤ ∑' a : Z2 × Z2, ENNReal.ofReal (w a * l a) ∧
      ∑' a : Z2 × Z2, ENNReal.ofReal (w a * l a) ≠ ⊤ := by
  have e : ∑' a : Ref, ENNReal.ofReal (w a.1 * l a.1) = ∑' a : Z2 × Z2, ENNReal.ofReal (w a * l a) := by
    refine tsum_subtype_eq_of_support_subset (s := {a : Z2 × Z2 | Compatible a.1 a.2})
      (f := fun a : Z2 × Z2 => ENNReal.ofReal (w a * l a)) fun a ha => ?_
    by_contra h
    refine ha ?_
    show ENNReal.ofReal (w a * l a) = 0
    rw [wz a h, zero_mul, ENNReal.ofReal_zero]
  have scaled : ∀ k : ℝ, 0 ≤ k → ∑' a : Ref, ENNReal.ofReal (k * (W a * l a.1))
      = ENNReal.ofReal (k * ∑' a : Ref, W a * l a.1) := by
    intro k k0
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
      (fun a => mul_nonneg k0 (mul_nonneg (W0 a) (l0 a.1))) (s.mul_left k)]
  rw [← e]
  constructor
  · rw [← scaled cw cw0]
    refine ENNReal.tsum_le_tsum fun a => ENNReal.ofReal_le_ofReal ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (low a) (l0 a.1)
  · refine ne_top_of_le_ne_top (b := ENNReal.ofReal (Cw * ∑' a : Ref, W a * l a.1)) ENNReal.ofReal_ne_top ?_
    rw [← scaled Cw Cw0]
    refine ENNReal.tsum_le_tsum fun a => ENNReal.ofReal_le_ofReal ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (up a) (l0 a.1)

/-- The three products where the errors of the true field are bounded and those of the trial field small. -/
private theorem three (U W Y Z : Fin 4 → ℝ) (a b t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (hU : ∀ d, |U d| ≤ a) (hW : ∀ d, |W d| ≤ a) (hY : ∀ d, |Y d| ≤ b * t) (hZ : ∀ d, |Z d| ≤ b * t) :
    |∑ d, U d * Z d| + |∑ d, Y d * W d| + |∑ d, Y d * Z d| ≤ (8 * (|a| * |b|) + 4 * (|b| * |b|)) * t := by
  have four : ∀ (u v : Fin 4 → ℝ) (p q : ℝ), 0 ≤ p → (∀ d, |u d| ≤ p) → (∀ d, |v d| ≤ q) →
      |∑ d : Fin 4, u d * v d| ≤ 4 * (p * q) := by
    intro u v p q p0 hu hv
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => p * q) fun d _ => ?_).trans_eq (by simp)
    rw [abs_mul]
    exact mul_le_mul (hu d) (hv d) (abs_nonneg _) p0
  have hU' : ∀ d, |U d| ≤ |a| := fun d => (hU d).trans (le_abs_self _)
  have hW' : ∀ d, |W d| ≤ |a| := fun d => (hW d).trans (le_abs_self _)
  have bt : ∀ x : ℝ, x ≤ b * t → x ≤ |b| * t := fun x h =>
    h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) t0)
  have hY' : ∀ d, |Y d| ≤ |b| * t := fun d => bt _ (hY d)
  have hZ' : ∀ d, |Z d| ≤ |b| * t := fun d => bt _ (hZ d)
  have bt0 : 0 ≤ |b| * t := mul_nonneg (abs_nonneg _) t0
  have h1 := four U Z _ _ (abs_nonneg a) hU' hZ'
  have h2 := four Y W _ _ bt0 hY' hW'
  have h3 := four Y Z _ _ bt0 hY' hZ'
  have h4 : |b| * t * (|b| * t) ≤ |b| * |b| * t := by
    have := mul_le_mul_of_nonneg_left t1 (mul_nonneg (mul_nonneg (abs_nonneg b) (abs_nonneg b)) t0)
    linarith only [this]
  linarith only [h1, h2, h3, h4]

/-- A step moves each coordinate by at most one, so the neighbours of a box lie in a larger box. -/
private theorem box_nbr (c : ℂ) (L r : ℝ) (r0 : 0 ≤ r) (x : Z2) (hx : x ∈ boxAt c L) :
    x ∈ boxAt c (L + 2 * r + 2) ∧ ∀ d, x + step d ∈ boxAt c (L + 2 * r + 2) := by
  obtain ⟨a, b, e, f⟩ := hx
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun d => ?_⟩
  have st : ∀ i : Fin 2, (-1 : ℤ) ≤ step d i ∧ step d i ≤ 1 := by
    intro i
    fin_cases d <;> fin_cases i <;> simp [step]
  have st' : ∀ i : Fin 2, (-1 : ℝ) ≤ (step d i : ℝ) ∧ (step d i : ℝ) ≤ 1 := fun i =>
    ⟨by exact_mod_cast (st i).1, by exact_mod_cast (st i).2⟩
  have e0 : (((x + step d) 0 : ℤ) : ℝ) = (x 0 : ℝ) + (step d 0 : ℝ) := by
    rw [Pi.add_apply, Int.cast_add]
  have e1 : (((x + step d) 1 : ℤ) : ℝ) = (x 1 : ℝ) + (step d 1 : ℝ) := by
    rw [Pi.add_apply, Int.cast_add]
  have s0 := st' 0
  have s1 := st' 1
  exact ⟨by rw [e0]; linarith [s0.1], by rw [e0]; linarith [s0.2], by rw [e1]; linarith [s1.1],
    by rw [e1]; linarith [s1.2]⟩

/-- `𝓛` converges at every vertex: the loss grows at most quadratically in the distance. -/
private theorem summable_calL (hk : k1_vertex) {q m : Z2} (T : TorusFields q m) (R : RotorFields T)
    (X : Sys) (hq : q ≠ 0) (lam ζ : ℂ) (x : Z2) :
    Summable fun a : Ref => Wtail 1 ζ (toC a.1.1) * lossS T R X lam ζ x a.1.1 a.1.2 := by
  set M : ℝ := 5 + ∑ d, |stepVal X.E x d - Eref T lam ζ x (kstar ζ) d| with hM
  have M5 : 5 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have bound : ∀ (a : Ref), |lossS T R X lam ζ x a.1.1 a.1.2| ≤ 4 * M ^ 2 * (1 + ‖toC a.1.1 - ζ‖) ^ 2 := by
    intro a
    refine K2Discard.abs_loss T R X lam ζ x _ _ M M5 fun d => ?_
    set r := ‖toC a.1.1 - ζ‖ with hr
    have r0 : 0 ≤ r := norm_nonneg _
    have h1 := K2Near.abs_cur_sub hk T hq ζ x (kstar ζ) a.1.1 d
    have h2 : M0.nl (kstar ζ - a.1.1) = M0.nl (a.1.1 - kstar ζ) := by
      have e := K2Near.abs_cur_sub hk T hq ζ x a.1.1 (kstar ζ) d
      simp [M0.nl, abs_sub_comm]
    have h3 := K2Near.nl_le ζ a.1.1
    rw [← hr] at h3
    have h4 : |stepVal X.E x d - Eref T lam ζ x (kstar ζ) d| ≤ M - 5 := by
      rw [hM, add_sub_cancel_left]
      exact Finset.single_le_sum (f := fun d => |stepVal X.E x d - Eref T lam ζ x (kstar ζ) d|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ d)
    have e : stepVal X.E x d - Eref T lam ζ x a.1.1 d
        = (stepVal X.E x d - Eref T lam ζ x (kstar ζ) d)
          + (stepVal (T.E ζ (kstar ζ)) x d - stepVal (T.E ζ a.1.1) x d) := by
      unfold Eref
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_right M5 r0
    linarith only [h1, h2, h3, h4, this, r0]
  obtain ⟨S, -, hS⟩ := WtailSums.bound_Ref (γ := 1) one_pos 2
  exact (hS ζ (4 * M ^ 2) (fun a => lossS T R X lam ζ x a.1.1 a.1.2) (by positivity) bound).1

end K2Sum

open K2Sum

theorem k2_sum_holds : k2_sum := by
  intro hvert hnear hbase hcrude htail hk hwU hwL _ _ hcorr c0 Cu C hc0
  refine ⟨0, fun Cst _ hCst => ?_⟩
  obtain ⟨cw, cw0, hlow⟩ := hwL
  obtain ⟨Cw, Cw0, hup⟩ := hwU
  obtain ⟨Kn, σn, σn0, hn⟩ := hnear c0 Cu Cst hc0 hCst
  obtain ⟨Kb, σb, σb0, hb⟩ := hbase c0 Cu Cst C hc0 hCst
  obtain ⟨Kc, σc, σc0, hc⟩ := hcrude c0 Cu Cst C hc0 hCst
  obtain ⟨Kv, σv, σv0, hv⟩ := hvert c0 Cu Cst C hc0 hCst
  obtain ⟨Kt, C1, C10, σt, σt0, ht⟩ := htail c0 Cu hc0
  set A : ℝ := |Kb| + (8 * (|Kn| * |Kc|) + 4 * (|Kc| * |Kc|)) + 2 * |Kv| with hA
  have A0 : 0 ≤ A := by positivity
  refine ⟨A * (1 / cw + |Kt| + 1), C1, C10, ?_⟩
  set σ1 : ℝ := 1 / (2 * (Cst + 1)) with hσ1
  have σ10 : 0 < σ1 := by positivity
  refine ⟨min (min (min σn σb) (min σc σv)) (min (min σt σ1) 1), ?_, fun σ σ0 σle => ?_⟩
  · exact lt_min (lt_min (lt_min σn0 σb0) (lt_min σc0 σv0)) (lt_min (lt_min σt0 σ10) one_pos)
  simp only [le_min_iff] at σle
  obtain ⟨⟨⟨sn, sb⟩, sc, sv⟩, ⟨st, s1⟩, sone⟩ := σle
  obtain ⟨Qn, hn⟩ := hn σ σ0 sn
  obtain ⟨Qb, hb⟩ := hb σ σ0 sb
  obtain ⟨Qc, hc⟩ := hc σ σ0 sc
  obtain ⟨Qv, hv⟩ := hv σ σ0 sv
  obtain ⟨Qt, ht⟩ := ht σ σ0 st
  refine ⟨max (max Qn Qb) (max (max Qc Qv) Qt), fun one lam q m happ hQ T R hU => ?_⟩
  simp only [max_le_iff] at hQ
  obtain ⟨⟨qn, qb⟩, ⟨qc, qv⟩, qt⟩ := hQ
  replace hn := hn one lam q m happ qn T R hU
  replace hb := hb one lam q m happ qb T R hU
  replace hc := hc one lam q m happ qc T R hU
  replace hv := hv one lam q m happ qv T R hU
  replace ht := ht one lam q m happ qt T R hU
  intro θ c L hL X hX Ω hΩ s hs F
  have q5 : 5 ≤ ‖toC q‖ := happ.1
  have hq : q ≠ 0 := by
    rintro rfl
    have : toC (0 : Z2) = 0 := by apply Complex.ext <;> simp [toC]
    rw [this, norm_zero] at q5
    norm_num at q5
  have small : Cst * σ ^ 2 ≤ 1 / 2 := by
    have h1 : σ ^ 2 ≤ σ := by
      have := mul_le_mul_of_nonneg_left sone σ0.le
      rw [sq]; linarith only [this]
    have h2 : σ * (2 * (Cst + 1)) ≤ 1 := by
      rw [hσ1, le_div_iff₀ (by positivity)] at s1
      exact s1
    have h3 := mul_le_mul_of_nonneg_left h1 hCst
    linarith only [h2, h3, σ0]
  have t0 : 0 ≤ σ ^ 2 := sq_nonneg σ
  have t1 : σ ^ 2 ≤ 1 := pow_le_one₀ σ0.le sone
  have NN0 : 0 ≤ NN q := Complex.normSq_nonneg _
  have err : epsOf lam q m / NN q ≤ 2 * σ ^ 2 * (1 / NN q) := by
    have h1 : epsOf lam q m ≤ 2 * σ ^ 3 := happ.2.2.2.1
    have h2 : σ ^ 3 ≤ σ ^ 2 := pow_le_pow_of_le_one σ0.le sone (by norm_num)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith only [h1, h2]) NN0
  have r0 : 0 ≤ C1 * ‖toC q‖ := mul_nonneg C10 (norm_nonneg _)
  have big : ∀ x ∈ Ω, x ∈ boxAt c (L + 2 * C1 * ‖toC q‖ + 2) ∧
      ∀ d, x + step d ∈ boxAt c (L + 2 * C1 * ‖toC q‖ + 2) := by
    intro x hx
    rw [mul_assoc]
    exact box_nbr c L _ r0 x (hΩ hx)
  have loss0 : ∀ x ∈ Ω, ∀ k ℓ, 0 ≤ lossS T R X lam (zetaAt T lam θ x) x k ℓ := fun x hx k ℓ =>
    lossS_nonneg T R X hq hcorr lam θ _ x hX (big x hx).1 (big x hx).2 k ℓ
  have L0 : ∀ x ∈ Ω, 0 ≤ calL T R X lam (zetaAt T lam θ x) x := fun x hx =>
    tsum_nonneg fun a => mul_nonneg (WtailSums.nonneg _ _ _) (loss0 x hx _ _)
  have tail0 : ∀ x, 0 ≤ tailExp T R X lam (zetaAt T lam θ x) x := by
    intro x
    unfold tailExp
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  -- the bound at one vertex
  have vertex : ∀ x ∈ Ω,
      |∑ d : Fin 4, (stepVal X.E x d - Etil T Cst σ s one (zetaAt T lam θ x) x d)
          * (F.rft x d - rftil T R Cst σ s one (zetaAt T lam θ x) x d)|
        + |∑ d : Fin 4, (stepVal F.Et x d - Etil T Cst σ s one (zetaAt T lam θ x) x d)
            * ((pdir d (X.arrow x) - stepVal X.E x d / 2) - rftil T R Cst σ s one (zetaAt T lam θ x) x d)|
        + |∑ d : Fin 4, (stepVal F.Et x d - Etil T Cst σ s one (zetaAt T lam θ x) x d)
            * (F.rft x d - rftil T R Cst σ s one (zetaAt T lam θ x) x d)|
      ≤ A * σ ^ 2 * (calL T R X lam (zetaAt T lam θ x) x + tailExp T R X lam (zetaAt T lam θ x) x
          + 1 / NN q) := by
    intro x hx
    have Lx := L0 x hx
    have tx := tail0 x
    have nx : 0 ≤ 1 / NN q := one_div_nonneg.2 NN0
    set l := calL T R X lam (zetaAt T lam θ x) x with hl
    set τ := tailExp T R X lam (zetaAt T lam θ x) x with hτ
    set n := 1 / NN q with hn'
    have sum0 : 0 ≤ l + τ + n := by linarith only [Lx, tx, nx]
    have finish : ∀ k y : ℝ, 0 ≤ k → k ≤ A → 0 ≤ y → y ≤ l + τ + n → k * σ ^ 2 * y ≤ A * σ ^ 2 * (l + τ + n) :=
      fun k y _ kA y0 yle => mul_le_mul (mul_le_mul_of_nonneg_right kA t0) yle y0 (mul_nonneg A0 t0)
    have pb : |Kb| ≤ A := by
      have : 0 ≤ 8 * (|Kn| * |Kc|) + 4 * (|Kc| * |Kc|) := by positivity
      linarith only [this, hA, abs_nonneg Kv]
    have pn : 8 * (|Kn| * |Kc|) + 4 * (|Kc| * |Kc|) ≤ A := by
      linarith only [hA, abs_nonneg Kv, abs_nonneg Kb]
    have pv : 2 * |Kv| ≤ A := by
      have : 0 ≤ 8 * (|Kn| * |Kc|) + 4 * (|Kc| * |Kc|) := by positivity
      linarith only [this, hA, abs_nonneg Kb]
    by_cases zero : ∃ a0 : Ref, a0.1.1 = kstar (zetaAt T lam θ x) ∧
        lossS T R X lam (zetaAt T lam θ x) x a0.1.1 a0.1.2 = 0
    swap
    · set a0 : Ref := WtailSums.refEquiv (kstar (zetaAt T lam θ x), fun _ => false) with ha0
      have e0 : a0.1.1 = kstar (zetaAt T lam θ x) := rfl
      have pos : 0 < lossS T R X lam (zetaAt T lam θ x) x a0.1.1 a0.1.2 :=
        lt_of_le_of_ne (loss0 x hx _ _) fun h => zero ⟨a0, e0, h.symm⟩
      have h := hb θ _ X hX x (big x hx).1 (big x hx).2 s hs F a0 e0 pos
      refine h.trans ?_
      have h' : Kb * σ ^ 2 * l ≤ |Kb| * σ ^ 2 * l :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) t0) Lx
      exact h'.trans (finish _ _ (abs_nonneg _) pb Lx (by linarith only [tx, nx]))
    have atZero : AtZero T R X lam θ (boxAt c (L + 2 * C1 * ‖toC q‖ + 2)) x :=
      ⟨hX, (big x hx).1, (big x hx).2, zero⟩
    have vb : ∀ k : ℕ, ¬ Bad T R X lam (zetaAt T lam θ x) x k →
        |∑ d : Fin 4, (stepVal X.E x d - Etil T Cst σ s one (zetaAt T lam θ x) x d)
            * (F.rft x d - rftil T R Cst σ s one (zetaAt T lam θ x) x d)|
          + |∑ d : Fin 4, (stepVal F.Et x d - Etil T Cst σ s one (zetaAt T lam θ x) x d)
              * ((pdir d (X.arrow x) - stepVal X.E x d / 2) - rftil T R Cst σ s one (zetaAt T lam θ x) x d)|
          + |∑ d : Fin 4, (stepVal F.Et x d - Etil T Cst σ s one (zetaAt T lam θ x) x d)
              * (F.rft x d - rftil T R Cst σ s one (zetaAt T lam θ x) x d)|
        ≤ |Kv| * (σ ^ 2 * (Real.exp (-(k : ℝ) / 2) + l) + 2 * σ ^ 2 * n) := by
      intro k nb
      have h := hv θ _ X x k ⟨atZero, nb⟩ s hs F
      refine h.trans ?_
      have pos : 0 ≤ σ ^ 2 * ballBeta T R X lam (zetaAt T lam θ x) x k + epsOf lam q m / NN q := by
        have : 0 ≤ ballBeta T R X lam (zetaAt T lam θ x) x k := add_nonneg (Real.exp_pos _).le Lx
        exact add_nonneg (mul_nonneg t0 this) (div_nonneg (norm_nonneg _) NN0)
      refine (mul_le_mul_of_nonneg_right (le_abs_self Kv) pos).trans
        (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      exact add_le_add le_rfl err
    have last : ∀ y : ℝ, 0 ≤ y → y ≤ l + τ →
        |Kv| * (σ ^ 2 * y + 2 * σ ^ 2 * n) ≤ A * σ ^ 2 * (l + τ + n) := by
      intro y y0 yle
      have h1 : σ ^ 2 * y + 2 * σ ^ 2 * n ≤ 2 * σ ^ 2 * (l + τ + n) := by
        have h2 := mul_le_mul_of_nonneg_left yle t0
        have h3 := mul_nonneg t0 (add_nonneg Lx tx)
        linarith only [h2, h3]
      refine (mul_le_mul_of_nonneg_left h1 (abs_nonneg Kv)).trans ?_
      have h4 := mul_le_mul_of_nonneg_right pv (mul_nonneg t0 sum0)
      linarith only [h4]
    by_cases bad : ∃ k, Bad T R X lam (zetaAt T lam θ x) x k
    · classical
      have τe : τ = Real.exp (-((Nat.find bad : ℝ) - 1) / 2) := by
        rw [hτ]
        unfold tailExp
        rw [dif_pos bad]
      by_cases z : Nat.find bad = 0
      · have τ1 : 1 ≤ τ := by
          rw [τe, z]
          exact Real.one_le_exp (by norm_num)
        have near := (hn θ _ X x atZero s hs).2
        have h := three _ _ _ _ Kn Kc (σ ^ 2) t0 t1 (fun d => (near d).1) (fun d => (near d).2)
          (fun d => (hc θ s hs F x d).1) (fun d => (hc θ s hs F x d).2)
        refine h.trans ?_
        have p0 : 0 ≤ 8 * (|Kn| * |Kc|) + 4 * (|Kc| * |Kc|) := by positivity
        have h' := finish _ 1 p0 pn zero_le_one (by linarith only [τ1, Lx, nx])
        rwa [mul_one] at h'
      · obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero z
        have nb : ¬ Bad T R X lam (zetaAt T lam θ x) x k := Nat.find_min bad (by omega)
        have τk : Real.exp (-(k : ℝ) / 2) = τ := by
          rw [τe, hk']
          push_cast
          ring_nf
        refine (vb k nb).trans ?_
        rw [τk]
        exact last _ (add_nonneg tx Lx) (by linarith only [])
    · have τ0 : τ = 0 := by
        rw [hτ]
        unfold tailExp
        rw [dif_neg bad]
      have lim : Filter.Tendsto
          (fun k : ℕ => |Kv| * (σ ^ 2 * (Real.exp (-(k : ℝ) / 2) + l) + 2 * σ ^ 2 * n)) Filter.atTop
          (nhds (|Kv| * (σ ^ 2 * (0 + l) + 2 * σ ^ 2 * n))) := by
        have h : Filter.Tendsto (fun k : ℕ => Real.exp (-(k : ℝ) / 2)) Filter.atTop (nhds 0) := by
          refine Real.tendsto_exp_atBot.comp ?_
          have : Filter.Tendsto (fun k : ℕ => (k : ℝ) / 2) Filter.atTop Filter.atTop :=
            tendsto_natCast_atTop_atTop.atTop_div_const two_pos
          refine (Filter.tendsto_neg_atTop_atBot.comp this).congr fun k => ?_
          simp [neg_div]
        exact (((h.add_const l).const_mul (σ ^ 2)).add_const _).const_mul _
      have h := ge_of_tendsto' lim fun k => vb k fun hb' => bad ⟨k, hb'⟩
      refine h.trans ?_
      rw [zero_add]
      exact last l Lx (by linarith only [tx])
  -- the sum of `𝓛`
  set D1 := DsumOf T Cst σ .one one lam θ (fun ζ x k ℓ => lossS T R X lam ζ x k ℓ) Ω with hD1
  have sumL : cw * ∑ x ∈ Ω, calL T R X lam (zetaAt T lam θ x) x ≤ D1.toReal := by
    have each : ∀ x ∈ Ω,
        ENNReal.ofReal (cw * calL T R X lam (zetaAt T lam θ x) x)
          ≤ ∑' a : Z2 × Z2, ENNReal.ofReal (wt_a Cst σ .one one (zetaAt T lam θ x) a.1 a.2
              * lossS T R X lam (zetaAt T lam θ x) x a.1 a.2) ∧
        ∑' a : Z2 × Z2, ENNReal.ofReal (wt_a Cst σ .one one (zetaAt T lam θ x) a.1 a.2
          * lossS T R X lam (zetaAt T lam θ x) x a.1 a.2) ≠ ⊤ := by
      intro x hx
      obtain ⟨w, -, -, -, -, bd⟩ := hup Cst σ hCst σ0 sone small .one one (zetaAt T lam θ x)
      have up := (bd 1 (Or.inr ⟨rfl, fun h => by cases h⟩)).1
      refine weighted (w := fun a => wt_a Cst σ .one one (zetaAt T lam θ x) a.1 a.2)
        (l := fun a => lossS T R X lam (zetaAt T lam θ x) x a.1 a.2)
        (W := fun a : Ref => Wtail 1 (zetaAt T lam θ x) (toC a.1.1)) (cw := cw) (Cw := Cw) cw0.le Cw0.le
        (fun a h => (w a.1 a.2).2 h) (fun a => loss0 x hx _ _)
        (fun a => WtailSums.nonneg _ _ _) (fun a => ?_) (fun a => ?_)
        (summable_calL hk T R X hq lam _ x)
      · refine le_trans (le_add_of_nonneg_right (mul_nonneg ?_ (norm_nonneg _))) (up a.1.1 a.1.2)
        exact zero_le_one
      · exact (hlow Cst σ hCst σ0 sone small one (zetaAt T lam θ x) a.1.1 a.1.2 a.2).2.1
    have eD : D1 = ∑ x ∈ Ω, ∑' a : Z2 × Z2, ENNReal.ofReal (wt_a Cst σ .one one (zetaAt T lam θ x) a.1 a.2
        * lossS T R X lam (zetaAt T lam θ x) x a.1 a.2) :=
      Finset.tsum_subtype' Ω fun x => ∑' a : Z2 × Z2, ENNReal.ofReal
        (wt_a Cst σ .one one (zetaAt T lam θ x) a.1 a.2 * lossS T R X lam (zetaAt T lam θ x) x a.1 a.2)
    rw [eD, ENNReal.toReal_sum fun x hx => (each x hx).2, Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx =>
      (ENNReal.ofReal_le_iff_le_toReal (each x hx).2).1 (each x hx).1
  set D32 := DsumOf T Cst σ .thirtytwo one lam θ (fun ζ x k ℓ => lossF T X lam ζ x k ℓ)
    (boxAt c (L + 2 * C1 * ‖toC q‖)) with hD32
  set Rn : ℝ := (boxAt c L).ncard / NN q with hRn
  have Rn0 : 0 ≤ Rn := div_nonneg (Nat.cast_nonneg _) NN0
  have sumT : ∑ x ∈ Ω, tailExp T R X lam (zetaAt T lam θ x) x ≤ |Kt| * (D32.toReal + Rn) :=
    (ht Cst θ c L hL X hX Ω hΩ).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg ENNReal.toReal_nonneg Rn0))
  have sumN : ∑ _x ∈ Ω, 1 / NN q ≤ Rn := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, hRn]
    refine div_le_div_of_nonneg_right ?_ NN0
    have h := Set.ncard_le_ncard hΩ (boxAt_finite c L)
    rw [Set.ncard_coe_finset] at h
    exact_mod_cast h
  have sumL' : ∑ x ∈ Ω, calL T R X lam (zetaAt T lam θ x) x ≤ 1 / cw * D1.toReal := by
    rw [one_div_mul_eq_div, le_div_iff₀' cw0]
    exact sumL
  refine (Finset.sum_le_sum vertex).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e : A * (1 / cw + |Kt| + 1) * σ ^ 2 * (D1.toReal + D32.toReal + Rn)
      = A * σ ^ 2 * ((1 / cw + |Kt| + 1) * (D1.toReal + D32.toReal + Rn)) := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg A0 t0)
  have a0 : 0 ≤ D1.toReal := ENNReal.toReal_nonneg
  have b0 : 0 ≤ D32.toReal := ENNReal.toReal_nonneg
  have k0 : 0 ≤ 1 / cw := one_div_nonneg.2 cw0.le
  have m1 := mul_nonneg k0 (add_nonneg b0 Rn0)
  have m2 := mul_nonneg (abs_nonneg Kt) a0
  linarith only [sumL', sumT, sumN, m1, m2, a0, b0, Rn0]

end FinalRotors

#print axioms FinalRotors.k2_sum_holds
