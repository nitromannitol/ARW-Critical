/-
The potential of the centred Poisson field in a box is small at every point of the box, except with
exponentially small probability. The weights are the values of the Green function, which are at most
logarithmic in the side and sum to at most its square.
-/
import ArwPoint.T5Bounds
import ArwStacks.GreenBasic
import ArwDensity.StackProb
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Basic

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped ENNReal NNReal Topology Nat

namespace ArwPoint

variable {d : ℕ}

private lemma poisson_exp (p : ℝ≥0) (t : ℝ) :
    Integrable (fun n : ℕ => Real.exp (t * ((n : ℝ) - p))) (poissonMeasure p) ∧
      ∫ n : ℕ, Real.exp (t * ((n : ℝ) - p)) ∂poissonMeasure p
        = Real.exp (p * (Real.exp t - 1 - t)) := by
  have e : (fun n : ℕ => Real.exp (-p) * (p : ℝ) ^ n / n ! * Real.exp (t * ((n : ℝ) - p)))
      = fun n => Real.exp (-p - t * p) * ((p * Real.exp t) ^ n / n !) := by
    funext n
    rw [mul_pow, ← Real.exp_nat_mul, mul_sub, sub_eq_add_neg (-(p : ℝ)), Real.exp_add,
      sub_eq_add_neg (t * _), Real.exp_add, mul_comm t (n : ℝ)]
    ring
  have hs : HasSum (fun n : ℕ => Real.exp (-p) * (p : ℝ) ^ n / n ! * Real.exp (t * ((n : ℝ) - p)))
      (Real.exp (p * (Real.exp t - 1 - t))) := by
    have h := NormedSpace.expSeries_div_hasSum_exp ((p : ℝ) * Real.exp t)
    rw [← Real.exp_eq_exp_ℝ] at h
    have h2 := h.mul_left (Real.exp (-p - t * p))
    rw [← e, ← Real.exp_add] at h2
    have e2 : -(p : ℝ) - t * p + p * Real.exp t = p * (Real.exp t - 1 - t) := by ring
    rwa [e2] at h2
  have hint : Integrable (fun n : ℕ => Real.exp (t * ((n : ℝ) - p))) (poissonMeasure p) := by
    rw [integrable_poissonMeasure_iff]
    simpa only [Real.norm_eq_abs, Real.abs_exp] using hs.summable
  refine ⟨hint, ?_⟩
  rw [integral_poissonMeasure' hint]
  exact hs.tsum_eq

/-- The upper tail of a finite linear combination of a centred Poisson field. -/
lemma poisson_field_tail {ι : Type*} (p : ℝ≥0) (V : Finset ι) (w : ι → ℝ) (θ a S : ℝ)
    (hθ : 0 ≤ θ) (hw : ∀ y ∈ V, |θ * w y| ≤ 1) (hS : ∑ y ∈ V, w y ^ 2 ≤ S) :
    Measure.infinitePi (fun _ : ι => poissonMeasure p)
        {ν0 | a ≤ ∑ y ∈ V, w y * ((ν0 y : ℝ) - p)}
      ≤ ENNReal.ofReal (Real.exp (-θ * a + p * θ ^ 2 * S)) := by
  set μ := Measure.infinitePi (fun _ : ι => poissonMeasure p) with hμ
  set X : ι → (ι → ℕ) → ℝ := fun y ν0 => w y * ((ν0 y : ℝ) - p) with hX
  have hg : ∀ y, Measurable fun n : ℕ => w y * ((n : ℝ) - p) := fun y => .of_discrete
  have hind : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ : ι => poissonMeasure p)
      (X := fun y (n : ℕ) => w y * ((n : ℝ) - p)) hg
  have hm : ∀ y, Measurable (X y) := fun y => (hg y).comp (measurable_pi_apply y)
  have heval := measurePreserving_eval_infinitePi (fun _ : ι => poissonMeasure p)
  have e : ∀ (y : ι) (ν0 : ι → ℕ),
      Real.exp (θ * X y ν0) = Real.exp (θ * w y * ((ν0 y : ℝ) - p)) := fun y ν0 => by
    rw [hX, mul_assoc]
  have hint : ∀ y ∈ V, Integrable (fun ν0 => Real.exp (θ * X y ν0)) μ := by
    intro y _
    simp only [e]
    exact (heval y).integrable_comp_of_integrable (poisson_exp p (θ * w y)).1
  have hmgf : ∀ y ∈ V, mgf (X y) μ θ ≤ Real.exp (p * θ ^ 2 * w y ^ 2) := by
    intro y hy
    have h1 : mgf (X y) μ θ = Real.exp (p * (Real.exp (θ * w y) - 1 - θ * w y)) := by
      rw [mgf, ← (poisson_exp p (θ * w y)).2]
      simp only [e]
      rw [← (heval y).map_eq, integral_map (heval y).aemeasurable .of_discrete]
    rw [h1, mul_assoc, ← mul_pow]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (hw y hy))) p.coe_nonneg)
  have h := measure_ge_le_exp_mul_mgf (μ := μ) (X := ∑ y ∈ V, X y) (t := θ) a hθ
    (hind.integrable_exp_mul_sum hm hint)
  have eset : {ν0 : ι → ℕ | a ≤ ∑ y ∈ V, w y * ((ν0 y : ℝ) - p)}
      = {ν0 | a ≤ (∑ y ∈ V, X y) ν0} := by
    ext ν0
    simp only [Set.mem_ofPred_eq, Finset.sum_apply, hX]
  rw [eset, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h.trans ?_)
  rw [hind.mgf_sum hm, Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (Finset.prod_le_prod₀ (fun y _ => mgf_nonneg) hmgf).trans ?_
  rw [← Real.exp_sum, ← Finset.mul_sum]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hS (by positivity))

/-- **PoissonPot.** -/
theorem PoissonPot_holds : PoissonPot := by
  intro _ d _ hd lam hlam A hA p δ hδ
  have hd0 : d ≠ 0 := NeZero.ne d
  have : IsProbabilityMeasure (instrMeasure d lam) := by
    have := isProbabilityMeasure_instrLaw d lam (Nat.one_le_iff_ne_zero.2 hd0) hlam
    unfold instrMeasure
    infer_instance
  have : IsProbabilityMeasure (arwModel d lam).μ := this
  have : IsProbabilityMeasure (poissonInput (arwModel d lam) p) := by
    unfold poissonInput
    infer_instance
  obtain ⟨C, hC, hgreen⟩ := ArwStacks.GreenBasicAll_holds d hd
  set B : ℝ := 2 * A + 3 with hB
  have hB0 : 0 < B := by positivity
  set η : ℝ := min 1 (δ / (2 * C * (p + 1) * B ^ 2)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  set c0 : ℝ := η * δ / (4 * C * B) with hc0
  have hc00 : 0 < c0 := by positivity
  have hd1 : (0 : ℝ) < d := by positivity
  refine expSmall_of_eventually _ (c := c0 / 2) (by positivity) ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1,
    log_sq_le (2 * B) 1 (c0 / 2 / d) (by positivity) one_pos (by positivity)] with R hR1 hlog
  have hR0 : (0 : ℝ) < R := by linarith
  rw [Real.rpow_one] at hlog
  set N : ℕ := ⌈A * R⌉₊ with hN
  set V := nbox (0 : Site d) N with hV
  set m : ℕ := 2 * N + 1 with hm
  have hmB : (m : ℝ) ≤ B * R := by
    have h1 : (N : ℝ) ≤ A * R + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 := mul_le_mul_of_nonneg_left hR1 (show (0 : ℝ) ≤ 3 by norm_num)
    rw [hm, hB]
    push_cast
    nlinarith
  have hm1 : (1 : ℝ) ≤ m := by
    rw [hm]
    push_cast
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  set L : ℝ := gBound d m with hL
  have hL0 : 0 < L := by
    rw [hL]; unfold gBound
    split_ifs
    · linarith
    · exact Real.log_pos (by linarith)
  have hLR : L ≤ 2 * (B * R) := by
    rw [hL]; unfold gBound
    split_ifs
    · have : (0 : ℝ) ≤ B * R := by positivity
      linarith
    · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * m by linarith)
      linarith
  have hsub : V ⊆ ArwDensity.shift d (fun _ => -(N : ℤ)) (cube d m) := by
    intro x hx
    simp only [ArwDensity.shift, Finset.mem_map_equiv, cube, Fintype.mem_piFinset, Finset.mem_Ico]
    intro i
    have h := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hx i)
    simp only [Pi.zero_apply, zero_sub, zero_add] at h
    have e : (Equiv.addRight fun _ : Fin d => -(N : ℤ)).symm x i = x i + N := by simp
    rw [e, hm]
    omega
  obtain ⟨hpot, hG⟩ := hgreen m (by omega) _ V hsub
  -- one point and one sign
  set β : ℝ := Real.exp (-c0 * R) with hβ
  have one : ∀ (x : V) (σ : ℝ), |σ| = 1 →
      Measure.infinitePi (fun _ : Site d => poissonMeasure p)
        {ν0 | δ * (R : ℝ) ^ 2 ≤ σ * pot d V (fun z => (ν0 z : ℝ) - p) x}
      ≤ ENNReal.ofReal β := by
    intro x σ hσ
    let w : Site d → ℝ := fun y => if h : y ∈ V then σ * greenMat d V x ⟨y, h⟩ else 0
    have hw : ∀ y : V, w y = σ * greenMat d V x y := fun y => dite_eq_left y.2
    have habs : ∀ y : V, |w y| = greenMat d V x y := fun y => by
      rw [hw, abs_mul, hσ, one_mul, abs_of_nonneg (hG x y).1]
    have hle : ∀ y : V, greenMat d V x y ≤ C * L := fun y => (hG x y).2.1.trans (hG x y).2.2
    have hsum : ∑ y : V, greenMat d V x y ≤ C * (m : ℝ) ^ 2 := by
      have h := hpot x
      simpa only [pot, Matrix.mulVec, dotProduct, mul_one] using h
    set θ : ℝ := η / (C * L) with hθ
    have hθ0 : 0 ≤ θ := by positivity
    have h1 : ∀ y ∈ V, |θ * w y| ≤ 1 := by
      intro y hy
      rw [abs_mul, abs_of_nonneg hθ0, habs ⟨y, hy⟩]
      refine (mul_le_mul_of_nonneg_left (hle ⟨y, hy⟩) hθ0).trans (le_of_eq_of_le ?_ hη1)
      rw [hθ]
      exact div_mul_cancel₀ _ (by positivity)
    have h2 : ∑ y ∈ V, w y ^ 2 ≤ C * L * (C * (m : ℝ) ^ 2) := by
      rw [← Finset.sum_coe_sort V]
      refine le_trans (Finset.sum_le_sum fun y _ => ?_)
        ((Finset.mul_sum Finset.univ (fun y : V => greenMat d V x y) (C * L)).symm.le.trans
          (mul_le_mul_of_nonneg_left hsum (by positivity)))
      rw [← sq_abs, habs, sq]
      exact mul_le_mul_of_nonneg_right (hle y) (hG x y).1
    have e : ∀ ν0 : Site d → ℕ, σ * pot d V (fun z => (ν0 z : ℝ) - p) x
        = ∑ y ∈ V, w y * ((ν0 y : ℝ) - p) := by
      intro ν0
      rw [← Finset.sum_coe_sort V]
      simp only [pot, Matrix.mulVec, dotProduct, Finset.mul_sum, hw, mul_assoc]
    simp only [e]
    refine (poisson_field_tail p V w θ _ _ hθ0 h1 h2).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have e1 : -θ * (δ * (R : ℝ) ^ 2) + p * θ ^ 2 * (C * L * (C * (m : ℝ) ^ 2))
        = -(η * (δ / C) * R ^ 2 / L) + p * η ^ 2 * m ^ 2 / L := by
      rw [hθ]
      field_simp
    have h3 : p * η ^ 2 * (m : ℝ) ^ 2 ≤ η * (δ / (2 * C)) * R ^ 2 := by
      have h4 : η * (2 * C * (p + 1) * B ^ 2) ≤ δ :=
        (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      have h5 : (p : ℝ) * η * B ^ 2 ≤ δ / (2 * C) := by
        rw [le_div_iff₀ (by positivity)]
        have : 0 ≤ η * (2 * C) * B ^ 2 := by positivity
        nlinarith
      have h6 : (m : ℝ) ^ 2 ≤ B ^ 2 * R ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg m) hmB 2
      refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans ?_
      have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ η * (R : ℝ) ^ 2 by positivity)
      linarith
    have h7 : c0 * R ≤ η * (δ / (2 * C)) * R ^ 2 / L := by
      rw [le_div_iff₀ hL0]
      refine (mul_le_mul_of_nonneg_left hLR (by positivity)).trans (le_of_eq ?_)
      rw [hc0]
      field_simp
      ring
    have h8 : p * η ^ 2 * (m : ℝ) ^ 2 / L ≤ η * (δ / (2 * C)) * R ^ 2 / L :=
      div_le_div_of_nonneg_right h3 hL0.le
    have e2 : η * (δ / C) * (R : ℝ) ^ 2 / L = 2 * (η * (δ / (2 * C)) * R ^ 2 / L) := by
      field_simp
    rw [e1, e2, neg_mul]
    linarith
  -- the union over points and signs
  set F : Set (Site d → ℕ) := ⋃ x : V,
    ({ν0 | δ * (R : ℝ) ^ 2 ≤ 1 * pot d V (fun z => (ν0 z : ℝ) - p) x} ∪
      {ν0 | δ * (R : ℝ) ^ 2 ≤ (-1) * pot d V (fun z => (ν0 z : ℝ) - p) x}) with hF
  have hsubF : {ω : (Site d → ℕ) × (Site d → (arwModel d lam).α) | ¬ T2 N R p δ ω.1}
      ⊆ F ×ˢ Set.univ := by
    intro ω hω
    obtain ⟨x, hx⟩ := not_forall.1 hω
    refine ⟨Set.mem_iUnion.2 ⟨x, ?_⟩, Set.mem_univ _⟩
    rcases le_abs.1 (le_of_lt (not_le.1 hx)) with h | h
    · exact Or.inl (by simpa only [Set.mem_ofPred_eq, one_mul] using h)
    · exact Or.inr (by simpa only [Set.mem_ofPred_eq, neg_one_mul] using h)
  have hFle : Measure.infinitePi (fun _ : Site d => poissonMeasure p) F
      ≤ ENNReal.ofReal ((m : ℝ) ^ d * (2 * β)) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun x _ => (measure_union_le _ _).trans
      (add_le_add (one x 1 abs_one) (one x (-1) (by rw [abs_neg, abs_one])))).trans ?_
    have hcard : (Finset.univ : Finset V).card = m ^ d := by
      have : ∀ i : Fin d, (Finset.Icc ((0 : Site d) i - N) ((0 : Site d) i + N)).card
          = 2 * N + 1 := fun i => by
        simp only [Pi.zero_apply, Int.card_Icc]
        omega
      rw [Finset.card_univ, Fintype.card_coe, hV, nbox, Fintype.card_piFinset,
        Finset.prod_congr rfl fun i _ => this i, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hm]
    rw [Finset.sum_const, hcard, nsmul_eq_mul, ← ENNReal.ofReal_add (Real.exp_pos _).le
      (Real.exp_pos _).le, ← two_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow]
  have hcount : 2 * (m : ℝ) ^ d ≤ Real.exp (c0 / 2 * R) := by
    have h1 : 2 * (m : ℝ) ^ d ≤ (2 * B * (R : ℝ) ^ 2) ^ d := by
      have h2 : (m : ℝ) ≤ B * (R : ℝ) ^ 2 :=
        hmB.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hR1 two_ne_zero) hB0.le)
      have h3 : (2 : ℝ) ≤ 2 ^ d := le_self_pow₀ one_le_two hd0
      rw [mul_assoc, mul_pow]
      exact mul_le_mul h3 (pow_le_pow_left₀ (Nat.cast_nonneg m) h2 d) (by positivity)
        (by positivity)
    refine h1.trans (pow_le_exp (y := 2 * B * (R : ℝ) ^ 2) (by positivity) le_rfl ?_)
    have := mul_le_mul_of_nonneg_left hlog hd1.le
    refine this.trans (le_of_eq ?_)
    field_simp
  refine (measure_mono hsubF).trans ?_
  rw [poissonInput, Measure.prod_prod, measure_univ, mul_one]
  refine hFle.trans (ENNReal.ofReal_le_ofReal ?_)
  have h := mul_le_mul_of_nonneg_right hcount (Real.exp_pos (-c0 * R)).le
  rw [← Real.exp_add] at h
  have e : c0 / 2 * R + -c0 * R = -(c0 / 2) * R := by ring
  rw [e] at h
  rw [hβ]
  linarith

end ArwPoint
