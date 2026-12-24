/-
The expected supremum of the payoff is bounded uniformly in the starting vertex. The supremum
is at most a constant times the number of times at which the payoff is positive; the
probability of a positive payoff is bounded for each walk over the masses, then averaged over
the walk, and the bounds are summed over the times.
-/
import DivisibleEndpoint.Statements
import RWRS.Support.SubTrunc
import RWRS.Support.NestedLower
import RWRS.Support.VoltageIdentity
import RWRS.Support.LocalTimeMarkov
import LatticeProb.Graph.PathSpace

open MeasureTheory RWRS.Support
open scoped ENNReal

namespace DivisibleEndpoint

universe u

/-- A payoff that loses at most `K` per step: its supremum is at most `K` times the number of
times with positive payoff. -/
private lemma ofReal_le_count {f : ℕ → ℝ} {K : ℝ} (hK : 0 < K) (h0 : f 0 = 0)
    (hstep : ∀ n, f n - K ≤ f (n + 1)) (N : ℕ) :
    ENNReal.ofReal (f N)
      ≤ ENNReal.ofReal K * ∑' n : ℕ, if 0 < f (n + 1) then (1 : ℝ≥0∞) else 0 := by
  rcases le_or_gt (f N) 0 with hN | hN
  · rw [ENNReal.ofReal_of_nonpos hN]; exact zero_le
  have hN0 : N ≠ 0 := fun h => by rw [h, h0] at hN; exact lt_irrefl _ hN
  have hlow : ∀ i : ℕ, f N - i * K ≤ f (N + i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have := hstep (N + i)
      rw [← add_assoc]
      push_cast
      linarith
  set r : ℕ := ⌈f N / K⌉₊ with hr
  have hcount : (r : ℝ≥0∞) ≤ ∑' n : ℕ, if 0 < f (n + 1) then (1 : ℝ≥0∞) else 0 := by
    have hpos : ∀ i ∈ Finset.range r, 0 < f (N - 1 + i + 1) := fun i hi => by
      have h1 : (i : ℝ) * K < f N := by
        rw [← lt_div_iff₀ hK]
        exact Nat.lt_ceil.1 (Finset.mem_range.1 hi)
      rw [show N - 1 + i + 1 = N + i by omega]
      linarith [hlow i]
    refine le_trans (le_of_eq ?_)
      (ENNReal.sum_le_tsum ((Finset.range r).image fun i => N - 1 + i))
    rw [Finset.sum_image fun a _ b _ h => Nat.add_left_cancel h,
      Finset.sum_congr rfl fun i hi => ite_eq_left (hpos i hi), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  refine le_trans ?_ (mul_le_mul_right hcount _)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hK.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have := Nat.le_ceil (f N / K)
  rw [← hr, div_le_iff₀ hK] at this
  linarith

private lemma rpow_half_nat {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ ((k : ℝ) / 2) = Real.sqrt x ^ k := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  ring

variable {V : Type u} {G : SimpleGraph V} [G.LocallyFinite]

private lemma coef_nonneg (n : ℕ) (X : ℕ → V) (v : V) : 0 ≤ coef G n X v := by
  unfold coef; positivity

private lemma coef_le (hdeg : ∀ v : V, 0 < G.degree v) (n : ℕ) (X : ℕ → V) (v : V) :
    coef G n X v ≤ n := by
  classical
  have h1 : (1 : ℝ) ≤ G.degree v := by exact_mod_cast hdeg v
  have h2 : RWRS.localTime n v X ≤ n := by
    unfold RWRS.localTime
    exact le_trans (Finset.card_filter_le _ _) (le_of_eq (Finset.card_range n))
  exact le_trans (div_le_self (Nat.cast_nonneg _) h1) (by exact_mod_cast h2)

private lemma powSum_nonneg (n : ℕ) (X : ℕ → V) (k : ℕ) : 0 ≤ powSum G n X k :=
  Finset.sum_nonneg fun v _ => pow_nonneg (coef_nonneg n X v) k

private lemma powSum_le (hdeg : ∀ v : V, 0 < G.degree v) (n : ℕ) (X : ℕ → V) (k : ℕ) :
    powSum G n X k ≤ (n : ℝ) * (n : ℝ) ^ k := by
  classical
  unfold powSum
  refine le_trans (Finset.sum_le_card_nsmul _ _ ((n : ℝ) ^ k) fun v _ =>
    pow_le_pow_left₀ (coef_nonneg n X v) (coef_le hdeg n X v) k) ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast le_trans Finset.card_image_le (le_of_eq (Finset.card_range n))

private lemma phi_dependsUpTo (n : ℕ) (a2 a3 a4 a6 : ℝ) :
    LatticeProb.Graph.DependsUpTo n (fun X : ℕ → V => phi G n X a2 a3 a4 a6) := by
  classical
  intro X Y h
  have himg : (Finset.range n).image X = (Finset.range n).image Y :=
    Finset.image_congr fun k hk => h k (le_of_lt (Finset.mem_range.1 hk))
  have hL : ∀ v, coef G n X v = coef G n Y v := fun v => by
    unfold coef RWRS.localTime
    congr 3
    exact Finset.filter_congr fun k hk => by rw [h k (le_of_lt (Finset.mem_range.1 hk))]
  have hP : ∀ k, powSum G n X k = powSum G n Y k := fun k => by
    unfold powSum
    rw [himg]
    exact Finset.sum_congr rfl fun v _ => by rw [hL v]
  simp only [phi, hP]

/-- The walk integral of the sixth moment bound is its walk average. -/
private lemma lintegral_phi [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
    (hdeg : ∀ v : V, 0 < G.degree v) (x : V) (n : ℕ) {c a2 a3 a4 a6 : ℝ} (hc : 0 ≤ c)
    (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4) (h6 : 0 ≤ a6) :
    ∫⁻ X, ENNReal.ofReal (c * phi G n X a2 a3 a4 a6) ∂(RWRS.walkLaw G x)
      = ENNReal.ofReal (c * RWRS.walkExp G n x (fun X => phi G n X a2 a3 a4 a6)) := by
  classical
  have : IsProbabilityMeasure (RWRS.walkLaw G x) := by rw [walkLaw_eq_lib]; infer_instance
  have hnn : ∀ X : ℕ → V, 0 ≤ phi G n X a2 a3 a4 a6 := fun X => by
    have p2 := powSum_nonneg (G := G) n X 2
    have p4 := powSum_nonneg (G := G) n X 4
    have p6 := powSum_nonneg (G := G) n X 6
    unfold phi
    positivity
  set C : ℝ := a6 * ((n : ℝ) * (n : ℝ) ^ 6)
    + 15 * (a4 * ((n : ℝ) * (n : ℝ) ^ 4)) * (a2 * ((n : ℝ) * (n : ℝ) ^ 2))
    + 10 * (a3 * ((n : ℝ) * (n : ℝ) ^ 3)) ^ 2
    + 15 * (a2 * ((n : ℝ) * (n : ℝ) ^ 2)) ^ 3 with hC
  have hb : ∀ X : ℕ → V, ‖phi G n X a2 a3 a4 a6‖ ≤ C := fun X => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn X), hC]
    have p2 := powSum_nonneg (G := G) n X 2
    have p3 := powSum_nonneg (G := G) n X 3
    have p4 := powSum_nonneg (G := G) n X 4
    have q := powSum_le (G := G) hdeg n X
    unfold phi
    gcongr <;> exact q _
  have hdep := phi_dependsUpTo (G := G) n a2 a3 a4 a6
  have hm := LatticeProb.Graph.measurable_of_dependsUpTo hdep
  have hint : Integrable (fun X => phi G n X a2 a3 a4 a6) (RWRS.walkLaw G x) :=
    Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hb)
  have heq : RWRS.walkExp G n x (fun X => phi G n X a2 a3 a4 a6)
      = ∫ X, phi G n X a2 a3 a4 a6 ∂(RWRS.walkLaw G x) := by
    rw [walkExp_eq_lib n x, walkLaw_eq_lib]
    exact LatticeProb.Graph.walkExp_eq_integral hdeg n x _ hm C hb hdep
  rw [heq, ← integral_const_mul]
  exact (ofReal_integral_eq_lintegral_ofReal (hint.const_mul c)
    (ae_of_all _ fun X => mul_nonneg hc (hnn X))).symm

/-- **P6.** -/
theorem coreAssembly : CoreAssembly.{u} := by
  intro h2 h3 h4 h5 V G _ _ _ _ hG d hbd ν hν M m hlow hcube hm hmneg
  classical
  have := hν
  have : Countable V := countable_of_connected hG
  have hdeg : ∀ v : V, 0 < G.degree v := fun v =>
    hG.preconnected.degree_pos_of_nontrivial v
  have hdeg1 : ∀ v : V, 1 ≤ G.degree v := fun v => hdeg v
  have hd : 1 ≤ d := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    exact le_trans (hdeg v) (hbd v)
  have hz : Integrable (fun z : ℝ => z) ν := by
    refine Integrable.mono' ((integrable_const 1).add hcube) aestronglyMeasurable_id
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    show |z| ≤ 1 + |z| ^ 3
    rcases le_total |z| 1 with h | h
    · have := pow_nonneg (abs_nonneg z) 3
      linarith
    · have := le_self_pow₀ h (by norm_num : (3 : ℕ) ≠ 0)
      linarith
  have hM : 0 ≤ M := by
    have h1 : ∫ _ : ℝ, -M ∂ν ≤ ∫ z, z ∂ν := integral_mono_ae (integrable_const _) hz hlow
    rw [integral_const, probReal_univ, one_smul, hm] at h1
    linarith
  obtain ⟨C2, hC2, h2b⟩ := h2 hG d hbd
  obtain ⟨C4, hC4, h4b⟩ := h4 ν hν M m hlow hcube hm hmneg
  obtain ⟨C5, hC5, h5b⟩ := h5
  set q : ℝ := 2 * d / (-m) with hqdef
  have hq : 0 ≤ q := div_nonneg (by positivity) (neg_pos.2 hmneg).le
  set A : ℝ := max (q ^ 6 * C2 * (C4 + 2 * C4 ^ 2 + C4 ^ 3))
    (max (q ^ 6 * C2 * C4) q) with hAdef
  have hA0 : 0 ≤ A := le_trans hq (le_trans (le_max_right _ _) (le_max_right _ _))
  set P : Measure (V → ℝ) := RWRS.iidLaw V ν with hPdef
  have hPpi : P = Measure.infinitePi (fun _ : V => ν) := rfl
  have : IsProbabilityMeasure P := by rw [hPpi]; infer_instance
  have hPlow : ∀ᵐ ξ ∂P, ∀ v : V, -M ≤ ξ v := by
    refine ae_all_iff.2 fun v => ?_
    have hmp := measurePreserving_eval_infinitePi (fun _ : V => ν) v
    rw [← hPpi] at hmp
    exact hmp.quasiMeasurePreserving.ae hlow
  set T : ℕ → ℝ → ℝ≥0∞ := fun n z => ENNReal.ofReal (term (max z 0) (n + 1)) with hTdef
  have hTm : ∀ n, Measurable (T n) := fun n => by
    simp only [hTdef, term]
    fun_prop
  -- the probability of a positive payoff at time `n + 1`, uniformly in the starting vertex
  have hprob : ∀ (x : V) (n : ℕ),
      RWRS.jointLaw G ν x {z | 0 < RWRS.payoff G z.1 (n + 1) z.2}
        ≤ ENNReal.ofReal (A * ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2))
          + ENNReal.ofReal A * ∫⁻ z, T n z ∂ν := by
    intro x n
    have : IsProbabilityMeasure (RWRS.walkLaw G x) := by rw [walkLaw_eq_lib]; infer_instance
    set N : ℕ := n + 1 with hN
    have hN1 : 1 ≤ N := by omega
    set a2 := cutMoment ν N 2 with ha2
    set a3 := cutMoment ν N 3 with ha3
    set a4 := cutMoment ν N 4 with ha4
    set a6 := cutMoment ν N 6 with ha6
    have hann : ∀ k, 0 ≤ cutMoment ν N k := fun k => integral_nonneg fun z => by positivity
    set c : ℝ := (2 * d / (-m * N)) ^ 6 with hcdef
    have hc : 0 ≤ c := by
      have : (0 : ℝ) ≤ -m * N := mul_nonneg (neg_pos.2 hmneg).le (Nat.cast_nonneg _)
      exact pow_nonneg (div_nonneg (by positivity) this) 6
    set E : ℝ := excessMean ν N with hEdef
    have hS : MeasurableSet
        {z : (V → ℝ) × (ℕ → V) | 0 < RWRS.payoff G z.1 N z.2} :=
      measurableSet_lt measurable_const (measurable_payoff_prod N)
    have hE0 : 0 ≤ E := integral_nonneg fun z => le_max_right _ _
    have h1 : RWRS.jointLaw G ν x {z | 0 < RWRS.payoff G z.1 N z.2}
        ≤ ENNReal.ofReal (c * RWRS.walkExp G N x (fun X => phi G N X a2 a3 a4 a6))
          + ENNReal.ofReal (q * E) := by
      rw [RWRS.jointLaw, Measure.prod_apply_symm hS]
      refine le_trans (lintegral_mono fun X => h3 hdeg1 d hd hbd ν hν M m hlow hcube hm hmneg
        N hN1 X) ?_
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_phi hdeg x N hc (hann 2) (hann 3) (hann 4) (hann 6)]
    obtain ⟨m2, m3, m4, m6⟩ := h4b N hN1
    set I : ℝ := ∫ z, min (max z 0) (Real.sqrt N) ^ 6 ∂ν with hIdef
    have hI0 : 0 ≤ I := integral_nonneg fun z =>
      pow_nonneg (le_min (le_max_right _ _) (Real.sqrt_nonneg _)) 6
    set y : ℝ := Real.sqrt N with hydef
    have hy1 : 1 ≤ y := by
      rw [hydef, Real.one_le_sqrt]; exact_mod_cast hN1
    have hy0 : 0 < y := lt_of_lt_of_le one_pos hy1
    have hNy : (N : ℝ) = y ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
    have e7 : (N : ℝ) ^ ((7 : ℝ) / 2) = y ^ 7 := by
      exact_mod_cast rpow_half_nat (Nat.cast_nonneg N) 7
    have e9 : (N : ℝ) ^ ((9 : ℝ) / 2) = y ^ 9 := by
      exact_mod_cast rpow_half_nat (Nat.cast_nonneg N) 9
    have e3 : (N : ℝ) ^ (-(3 : ℝ) / 2) = (y ^ 3)⁻¹ := by
      rw [neg_div, Real.rpow_neg (Nat.cast_nonneg _)]
      congr 1
      exact_mod_cast rpow_half_nat (Nat.cast_nonneg N) 3
    have e5 : (N : ℝ) ^ (-(5 : ℝ) / 2) = (y ^ 5)⁻¹ := by
      rw [neg_div, Real.rpow_neg (Nat.cast_nonneg _)]
      congr 1
      exact_mod_cast rpow_half_nat (Nat.cast_nonneg N) 5
    have ec : c = q ^ 6 / y ^ 12 := by
      rw [hcdef, hqdef, ← div_div, div_pow, hNy, ← pow_mul]
    have hwalk : RWRS.walkExp G N x (fun X => phi G N X a2 a3 a4 a6)
        ≤ C2 * (C4 * I * y ^ 7 + (C4 + 2 * C4 ^ 2 + C4 ^ 3) * y ^ 9) := by
      refine le_trans (h2b x N hN1 a2 a3 a4 a6 (hann 2) (hann 3) (hann 4) (hann 6))
        (mul_le_mul_of_nonneg_left ?_ hC2)
      rw [e7, e9, show (N : ℝ) ^ 4 = y ^ 8 by rw [hNy, ← pow_mul]]
      have b6 : a6 * y ^ 7 ≤ C4 * (1 + I) * y ^ 7 :=
        mul_le_mul_of_nonneg_right m6 (by positivity)
      have b42 : a4 * a2 ≤ C4 * y * C4 :=
        mul_le_mul m4 m2 (hann 2) (mul_nonneg hC4 hy0.le)
      have b33 : a3 ^ 2 ≤ C4 ^ 2 := pow_le_pow_left₀ (hann 3) m3 2
      have b222 : a2 ^ 3 ≤ C4 ^ 3 := pow_le_pow_left₀ (hann 2) m2 3
      have bmid : (a4 * a2 + a3 ^ 2) * y ^ 8 ≤ (C4 * y * C4 + C4 ^ 2) * y ^ 8 :=
        mul_le_mul_of_nonneg_right (add_le_add b42 b33) (by positivity)
      have blast : a2 ^ 3 * y ^ 9 ≤ C4 ^ 3 * y ^ 9 :=
        mul_le_mul_of_nonneg_right b222 (by positivity)
      have h79 : y ^ 7 ≤ y ^ 9 := pow_le_pow_right₀ hy1 (by norm_num)
      have h89 : y ^ 8 ≤ y ^ 9 := pow_le_pow_right₀ hy1 (by norm_num)
      have c7 : C4 * y ^ 7 ≤ C4 * y ^ 9 := mul_le_mul_of_nonneg_left h79 hC4
      have c8 : C4 ^ 2 * y ^ 8 ≤ C4 ^ 2 * y ^ 9 := mul_le_mul_of_nonneg_left h89 (sq_nonneg _)
      nlinarith [b6, bmid, blast, c7, c8]
    have h5' : c * RWRS.walkExp G N x (fun X => phi G N X a2 a3 a4 a6) + q * E
        ≤ A * (N : ℝ) ^ (-(3 : ℝ) / 2) + A * ((N : ℝ) ^ (-(5 : ℝ) / 2) * I + E) := by
      have h6 := mul_le_mul_of_nonneg_left hwalk hc
      have h7 : c * (C2 * (C4 * I * y ^ 7 + (C4 + 2 * C4 ^ 2 + C4 ^ 3) * y ^ 9))
          = (q ^ 6 * C2 * (C4 + 2 * C4 ^ 2 + C4 ^ 3)) * (y ^ 3)⁻¹
            + (q ^ 6 * C2 * C4) * ((y ^ 5)⁻¹ * I) := by
        rw [ec]; field_simp; ring
      rw [e3, e5, mul_add A]
      have k1 : (q ^ 6 * C2 * (C4 + 2 * C4 ^ 2 + C4 ^ 3)) * (y ^ 3)⁻¹ ≤ A * (y ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have k2 : (q ^ 6 * C2 * C4) * ((y ^ 5)⁻¹ * I) ≤ A * ((y ^ 5)⁻¹ * I) :=
        mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
          (mul_nonneg (by positivity) hI0)
      have k3 : q * E ≤ A * E :=
        mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hE0
      linarith
    -- the last two terms are the integral of the term of the series
    have hIint : Integrable (fun z : ℝ => min (max z 0) (Real.sqrt N) ^ 6) ν := by
      refine Integrable.of_bound (by fun_prop) (Real.sqrt N ^ 6) (ae_of_all _ fun z => ?_)
      have h0 : 0 ≤ min (max z 0) (Real.sqrt N) := le_min (le_max_right _ _) (Real.sqrt_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 6)]
      exact pow_le_pow_left₀ h0 (min_le_right _ _) 6
    have hEint : Integrable (fun z : ℝ => max (z - Real.sqrt N) 0) ν :=
      (hz.sub (integrable_const _)).pos_part
    have hterm : ∀ z : ℝ, term (max z 0) N
        = (N : ℝ) ^ (-(5 : ℝ) / 2) * min (max z 0) (Real.sqrt N) ^ 6
          + max (z - Real.sqrt N) 0 := fun z => by
      have h0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
      unfold term
      congr 1
      rcases le_total z 0 with h | h
      · rw [max_eq_right h, max_eq_right (by linarith), max_eq_right (by linarith)]
      · rw [max_eq_left h]
    have hT : ∫⁻ z, T n z ∂ν
        = ENNReal.ofReal ((N : ℝ) ^ (-(5 : ℝ) / 2) * I + E) := by
      have hi : Integrable (fun z : ℝ => (N : ℝ) ^ (-(5 : ℝ) / 2)
          * min (max z 0) (Real.sqrt N) ^ 6 + max (z - Real.sqrt N) 0) ν :=
        (hIint.const_mul _).add hEint
      rw [hIdef, hEdef, excessMean, ← integral_const_mul,
        ← integral_add (hIint.const_mul _) hEint,
        ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => ?_)]
      · exact lintegral_congr fun z => by rw [← hterm z]
      · exact add_nonneg (mul_nonneg (by positivity)
          (pow_nonneg (le_min (le_max_right _ _) (Real.sqrt_nonneg _)) 6)) (le_max_right _ _)
    refine le_trans h1 ?_
    have hw0 : 0 ≤ RWRS.walkExp G N x (fun X => phi G N X a2 a3 a4 a6) :=
      walkExp_nonneg fun X => by
        have p2 := powSum_nonneg (G := G) N X 2
        have p4 := powSum_nonneg (G := G) N X 4
        have p6 := powSum_nonneg (G := G) N X 6
        have q2 := hann 2
        have q4 := hann 4
        have q6 := hann 6
        unfold phi
        positivity
    have hX : 0 ≤ (N : ℝ) ^ (-(5 : ℝ) / 2) * I + E :=
      add_nonneg (mul_nonneg (by positivity) hI0) hE0
    rw [hT, ← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_add (mul_nonneg hc hw0)
      (mul_nonneg hq hE0), ← ENNReal.ofReal_add (mul_nonneg hA0 (by positivity))
      (mul_nonneg hA0 hX)]
    exact ENNReal.ofReal_le_ofReal h5'
  -- the sums over the times
  set W : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal (A * ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) with hWdef
  have hW : W ≠ ⊤ := by
    have hs : Summable fun n : ℕ => A * ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) :=
      ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num))).mul_left A
    rw [hWdef, ← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hA0 (by positivity)) hs]
    exact ENNReal.ofReal_ne_top
  have hTsum : ∑' n : ℕ, ∫⁻ z, T n z ∂ν
      ≤ ENNReal.ofReal C5 * ∫⁻ z, ENNReal.ofReal (|z| ^ 3) ∂ν := by
    rw [← lintegral_tsum fun n => (hTm n).aemeasurable,
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun z => ?_
    refine le_trans (h5b (max z 0) (le_max_right _ _)) ?_
    rw [← ENNReal.ofReal_mul hC5]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC5)
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) 3
  have h3fin : ∫⁻ z, ENNReal.ofReal (|z| ^ 3) ∂ν ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => by positivity)).1
      hcube.hasFiniteIntegral).ne
  set K : ℝ := M + 1 with hKdef
  have hK : 0 < K := by linarith
  refine ⟨ENNReal.ofReal K * (W + ENNReal.ofReal A *
    (ENNReal.ofReal C5 * ∫⁻ z, ENNReal.ofReal (|z| ^ 3) ∂ν)), ?_, fun x => ?_⟩
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hW,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h3fin)⟩)
  have : IsProbabilityMeasure (RWRS.walkLaw G x) := by rw [walkLaw_eq_lib]; infer_instance
  set S : ℕ → Set ((V → ℝ) × (ℕ → V)) :=
    fun n => {z | 0 < RWRS.payoff G z.1 (n + 1) z.2} with hSdef
  have hSm : ∀ n, MeasurableSet (S n) := fun n =>
    measurableSet_lt measurable_const (measurable_payoff_prod (n + 1))
  have hae : ∀ᵐ z ∂(RWRS.jointLaw G ν x), ∀ v : V, -M ≤ z.1 v := by
    rw [RWRS.jointLaw]
    exact Measure.quasiMeasurePreserving_fst.ae hPlow
  have hsup : ∀ᵐ z ∂(RWRS.jointLaw G ν x), RWRS.supPayoff G z.1 z.2
      ≤ ENNReal.ofReal K * ∑' n : ℕ, (S n).indicator (fun _ => (1 : ℝ≥0∞)) z := by
    filter_upwards [hae] with z hz'
    refine iSup_le fun N => ?_
    have h0 : RWRS.payoff G z.1 0 z.2 = 0 := by simp [RWRS.payoff]
    have hstep : ∀ n, RWRS.payoff G z.1 n z.2 - K ≤ RWRS.payoff G z.1 (n + 1) z.2 := by
      intro n
      have h1 : (1 : ℝ) ≤ G.degree (z.2 n) := by exact_mod_cast hdeg (z.2 n)
      have h2 : -K ≤ z.1 (z.2 n) / G.degree (z.2 n) := by
        rw [le_div_iff₀ (lt_of_lt_of_le one_pos h1)]
        have := hz' (z.2 n)
        have h3 : K * 1 ≤ K * G.degree (z.2 n) := mul_le_mul_of_nonneg_left h1 hK.le
        linarith
      unfold RWRS.payoff
      rw [Finset.sum_range_succ]
      linarith
    refine le_trans (ofReal_le_count (f := fun n => RWRS.payoff G z.1 n z.2) hK h0 hstep N)
      (le_of_eq ?_)
    congr 1
  refine le_trans (lintegral_mono_ae hsup) ?_
  have hind : ∀ n, Measurable ((S n).indicator fun _ => (1 : ℝ≥0∞)) := fun n =>
    measurable_const.indicator (hSm n)
  rw [lintegral_const_mul _ (Measurable.tsum hind), lintegral_tsum fun n => (hind n).aemeasurable]
  refine mul_le_mul_right ?_ _
  calc ∑' n : ℕ, ∫⁻ z, (S n).indicator (fun _ => (1 : ℝ≥0∞)) z ∂(RWRS.jointLaw G ν x)
      = ∑' n : ℕ, RWRS.jointLaw G ν x (S n) :=
        tsum_congr fun n => lintegral_indicator_one (hSm n)
    _ ≤ ∑' n : ℕ, (ENNReal.ofReal (A * ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2))
          + ENNReal.ofReal A * ∫⁻ z, T n z ∂ν) := ENNReal.tsum_le_tsum fun n => hprob x n
    _ = W + ENNReal.ofReal A * ∑' n : ℕ, ∫⁻ z, T n z ∂ν := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_right hTsum _)

end DivisibleEndpoint
