/-
The bounded lengths (line 805): the crude estimate and a union bound over the integer inputs.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements
import PairedD1.LimitFamily.Basics
import ArwDensity.DensityConjectureFinal

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The responses of the limit family are those of the system with the balanced source. -/
lemma SmallOriginStmt_resp (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    resp lam θ ω u m a c = respS (balanced (lam.rho) θ) ω u m a c := by
  unfold resp respS outS
  split_ifs with hm
  · rfl
  · rfl

lemma SmallOriginStmt_balanced (ρ θ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (i : ℤ) :
    0 ≤ balanced ρ θ i ∧ balanced ρ θ i ≤ 1 := by
  have e : ((i : ℝ) - 1) * ρ + θ = (i : ℝ) * ρ + θ - ρ := by ring
  unfold balanced
  rw [e]
  have h2 : ⌊(i : ℝ) * ρ + θ - ρ⌋ ≤ ⌊(i : ℝ) * ρ + θ⌋ := Int.floor_le_floor (by linarith)
  have h3 : ⌊(i : ℝ) * ρ + θ - 1⌋ ≤ ⌊(i : ℝ) * ρ + θ - ρ⌋ := Int.floor_le_floor (by linarith)
  rw [Int.floor_sub_one] at h3
  omega

theorem SmallOriginStmt_holds (𝓜 : Set Model) : SmallOriginStmt 𝓜 := by
  intro coarse lam b B hcon n0 C0 hC0
  obtain ⟨hlam, hb, -, -⟩ := hcon
  obtain ⟨C, hC, hco⟩ := coarse lam hlam
  have hρ1 : lam.rho ≤ 1 := by
    exact_mod_cast lam.le_one
  set C' := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  set A := Real.log (9 * C') + 4 * Real.log ((n0 : ℝ) + 1) with hA
  have hA0 : 0 ≤ A := by
    have h1 : 0 ≤ Real.log (9 * C') := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log ((n0 : ℝ) + 1) :=
      Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
    linarith
  set E := 11 + A with hE
  set W := (n0 : ℝ) + Real.sqrt (2 * E * ((n0 : ℝ) + 1)) + E with hW
  have hW0 : 0 ≤ W := by positivity
  refine ⟨max 1 ((C * W) ^ 4), fun n Q hn hnn0 hQ hQ1 θ t ht => ?_⟩
  set q := Q n with hq
  have hq0 : 0 < q := hQ.pos n hn le_rfl
  have hQ1q : Q 1 ≤ q := by
    have h1 := (hQ.ratio 1 n le_rfl hn le_rfl).2
    have h2 : (((1 : ℕ) : ℝ) / n) ^ b ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ hb.le
      rw [div_le_one (by exact_mod_cast hn)]
      exact_mod_cast hn
    exact (div_le_one hq0).1 (h1.trans h2)
  have hqQ0 := hQ1.trans hQ1q
  rw [max_le_iff] at hqQ0
  obtain ⟨hq1, hqW⟩ := hqQ0
  set R := Real.sqrt (Real.sqrt q) with hR
  have hR4 : R ^ 4 = q := by
    rw [show R ^ 4 = (R ^ 2) ^ 2 by ring, hR, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hq0.le]
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR1 : 1 ≤ R := by
    rw [hR, Real.one_le_sqrt, Real.one_le_sqrt]
    exact hq1
  have hCWR : C * W ≤ R := by
    have h1 : 0 ≤ C * W := mul_nonneg hC.le hW0
    have h2 : ((C * W) ^ 2) ^ 2 ≤ q := by
      calc ((C * W) ^ 2) ^ 2 = (C * W) ^ 4 := by ring
        _ ≤ q := hqW
    exact Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le h2)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : (n : ℝ) ≤ n0 := by exact_mod_cast hnn0
  set D := bigD Q n with hD
  have hDe : D = ((n : ℝ) + 1) * q := by rw [hD, bigD, ← hq]
  have htD : 1 ≤ t * D := by
    rw [hDe]
    refine one_le_mul_of_one_le_of_one_le ht ?_
    exact one_le_mul_of_one_le_of_one_le (by linarith) hq1
  set Z := 9 * C' * (t * D) ^ 2 * ((n : ℝ) + 1) ^ 2 with hZ
  have hZ1 : 1 ≤ Z := by
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ?_ ?_) ?_
    · linarith
    · exact one_le_pow₀ htD
    · exact one_le_pow₀ (by linarith)
  set u := t + Real.log Z with hu
  have hZ0 : 0 ≤ Real.log Z := Real.log_nonneg hZ1
  have hu1 : 1 ≤ u := by linarith
  have huE : u ≤ t * E * R := by
    have ht0 : 0 < t := by linarith
    have hn10 : (0 : ℝ) < n + 1 := by positivity
    have hlogZ : Real.log Z = Real.log (9 * C') + 2 * Real.log t
        + 4 * Real.log ((n : ℝ) + 1) + 2 * Real.log q := by
      have hC90 : (9 * C') ≠ 0 := by positivity
      have htD0 : t * D ≠ 0 := by linarith
      rw [hZ, Real.log_mul (mul_ne_zero hC90 (pow_ne_zero 2 htD0))
        (pow_ne_zero 2 hn10.ne'), Real.log_mul hC90 (pow_ne_zero 2 htD0), Real.log_pow,
        Real.log_pow, hDe, Real.log_mul ht0.ne' (mul_ne_zero hn10.ne' hq0.ne'),
        Real.log_mul hn10.ne' hq0.ne']
      push_cast
      ring
    have h1 : Real.log t ≤ t := Real.log_le_self ht0.le
    have h2 : Real.log q ≤ 4 * R := by
      have h3 := Real.log_le_self hR0
      rw [← hR4, Real.log_pow]
      push_cast
      linarith
    have h3 : Real.log ((n : ℝ) + 1) ≤ Real.log ((n0 : ℝ) + 1) :=
      Real.log_le_log hn10 (by linarith)
    have htR : 1 ≤ t * R := one_le_mul_of_one_le_of_one_le ht hR1
    have h4 : t ≤ t * R := le_mul_of_one_le_right ht0.le hR1
    have h5 : R ≤ t * R := le_mul_of_one_le_left hR0 ht
    have h6 : A ≤ A * (t * R) := le_mul_of_one_le_right hA0 htR
    have e : t * E * R = 11 * (t * R) + A * (t * R) := by rw [hE]; ring
    rw [hu, hlogZ, e]
    linarith
  have hR3 : R ≤ R ^ 3 := le_self_pow₀ hR1 (by norm_num)
  have hthr : ∀ a c : ℤ, |(a : ℝ)| ≤ t * D → |(c : ℝ)| ≤ t * D →
      C * (n + Real.sqrt (u * (|(a : ℝ)| + |(c : ℝ)|)) + u) ≤ C0 * t * q := by
    intro a c ha hc
    have ht0 : 0 ≤ t := by linarith
    have hE0 : 0 ≤ E := by linarith
    have htR3 : 1 ≤ t * R ^ 3 := one_le_mul_of_one_le_of_one_le ht (one_le_pow₀ hR1)
    have h1 : Real.sqrt (u * (|(a : ℝ)| + |(c : ℝ)|))
        ≤ Real.sqrt (2 * E * ((n0 : ℝ) + 1)) * (t * R ^ 3) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      have h2 : |(a : ℝ)| + |(c : ℝ)| ≤ 2 * (t * D) := by linarith
      have h3 : u * (|(a : ℝ)| + |(c : ℝ)|) ≤ (t * E * R) * (2 * (t * D)) :=
        mul_le_mul huE h2 (by positivity) (by positivity)
      have h4 : (t * E * R) * (2 * (t * D))
          = 2 * E * ((n : ℝ) + 1) * (t ^ 2 * R ^ 5) := by
        rw [hDe, ← hR4]; ring
      have h5 : t ^ 2 * R ^ 5 ≤ (t * R ^ 3) ^ 2 := by
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 (by norm_num)) (sq_nonneg _)
      have h6 : 2 * E * ((n : ℝ) + 1) ≤ 2 * E * ((n0 : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact h3.trans (h4.le.trans (mul_le_mul h6 h5 (by positivity) (by positivity)))
    have h7 : (n : ℝ) ≤ n0 * (t * R ^ 3) :=
      hnn.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) htR3)
    have h8 : u ≤ E * (t * R ^ 3) := by
      refine huE.trans ?_
      have : t * E * R = E * (t * R) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR3 ht0) hE0
    have h9 : (n : ℝ) + Real.sqrt (u * (|(a : ℝ)| + |(c : ℝ)|)) + u ≤ W * (t * R ^ 3) := by
      have e : W * (t * R ^ 3) = (n0 : ℝ) * (t * R ^ 3)
          + Real.sqrt (2 * E * ((n0 : ℝ) + 1)) * (t * R ^ 3) + E * (t * R ^ 3) := by
        rw [hW]; ring
      rw [e]
      exact add_le_add (add_le_add h7 h1) h8
    calc C * (n + Real.sqrt (u * (|(a : ℝ)| + |(c : ℝ)|)) + u)
        ≤ C * (W * (t * R ^ 3)) := mul_le_mul_of_nonneg_left h9 hC.le
      _ = (C * W) * (t * R ^ 3) := by ring
      _ ≤ R * (t * R ^ 3) := mul_le_mul_of_nonneg_right hCWR (by positivity)
      _ = 1 * t * q := by rw [← hR4]; ring
      _ ≤ C0 * t * q := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0 ht0) hq0.le
  set N : ℤ := ⌊t * D⌋ with hN
  have hN0 : 0 ≤ N := Int.floor_nonneg.2 (by linarith)
  set S : Finset (ℤ × ℤ) := Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N with hS
  set bad : ℤ × ℤ → Set LineEnv := fun p =>
    {ω | C * (n + Real.sqrt (u * (|(p.1 : ℝ)| + |(p.2 : ℝ)|)) + u)
      < bigger (respS (balanced (lam.rho) θ) ω 0 n p.1 p.2
          - (((p.1 : ℝ) - p.2) / (n + 1), ((p.2 : ℝ) - p.1) / (n + 1)))} with hbad
  have hsub : {ω | ∃ a c : ℤ, |(a : ℝ)| ≤ t * D ∧ |(c : ℝ)| ≤ t * D ∧
      C0 * t * q < resAt lam θ ω 0 n a c} ⊆ ⋃ p ∈ S, bad p := by
    rintro ω ⟨a, c, ha, hc, hlt⟩
    have hmem : ∀ x : ℤ, |(x : ℝ)| ≤ t * D → x ∈ Finset.Icc (-N) N := by
      intro x hx
      rw [abs_le] at hx
      rw [Finset.mem_Icc, neg_le]
      refine ⟨Int.le_floor.2 ?_, Int.le_floor.2 hx.2⟩
      push_cast
      linarith [hx.1]
    have hp : (a, c) ∈ S := Finset.mem_product.2 ⟨hmem a ha, hmem c hc⟩
    refine Set.mem_biUnion hp ?_
    refine lt_of_le_of_lt (hthr a c ha hc) (lt_of_lt_of_eq hlt ?_)
    unfold resAt
    rw [SmallOriginStmt_resp]
    rfl
  have hcard : (S.card : ℝ) ≤ 9 * (t * D) ^ 2 := by
    have h1 : S.card = (2 * N + 1).toNat * (2 * N + 1).toNat := by
      rw [hS, Finset.card_product, Int.card_Icc]
      congr 2 <;> omega
    have h2 : (((2 * N + 1).toNat : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by
      have h3 : (((2 * N + 1).toNat : ℕ) : ℤ) = 2 * N + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h3
    have h4 : (N : ℝ) ≤ t * D := Int.floor_le _
    have h5 : (0 : ℝ) ≤ N := by exact_mod_cast hN0
    rw [h1, Nat.cast_mul, h2]
    calc (2 * (N : ℝ) + 1) * (2 * (N : ℝ) + 1) ≤ (3 * (t * D)) * (3 * (t * D)) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      _ = 9 * (t * D) ^ 2 := by ring
  calc lawLeft lam {ω | ∃ a c : ℤ, |(a : ℝ)| ≤ t * D ∧ |(c : ℝ)| ≤ t * D ∧
          C0 * t * q < resAt lam θ ω 0 n a c}
      ≤ lawLeft lam (⋃ p ∈ S, bad p) := measure_mono hsub
    _ ≤ ∑ p ∈ S, lawLeft lam (bad p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ S, ENNReal.ofReal (C * (n + 1) ^ 2 * Real.exp (-u)) :=
        Finset.sum_le_sum fun p _ => hco n hn _
          (fun i => SmallOriginStmt_balanced _ θ lam.nonneg hρ1 i) p.1 p.2 u hu1
    _ ≤ ENNReal.ofReal (Real.exp (-t)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hZpos : 0 < Z := by linarith
        have h1 : Real.exp (-u) = Real.exp (-t) / Z := by
          rw [hu, neg_add, Real.exp_add, Real.exp_neg (Real.log Z), Real.exp_log hZpos,
            div_eq_mul_inv]
        rw [h1, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hZpos]
        have h2 : (S.card : ℝ) * (C * ((n : ℝ) + 1) ^ 2) ≤ Z := by
          have h3 : C * ((n : ℝ) + 1) ^ 2 ≤ C' * ((n : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
          have h4 := mul_le_mul hcard h3 (by positivity) (by positivity)
          refine h4.trans (le_of_eq ?_)
          rw [hZ]
          ring
        calc (S.card : ℝ) * (C * ((n : ℝ) + 1) ^ 2 * Real.exp (-t))
            = ((S.card : ℝ) * (C * ((n : ℝ) + 1) ^ 2)) * Real.exp (-t) := by ring
          _ ≤ Z * Real.exp (-t) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = Real.exp (-t) * Z := by ring

end ArwHyper
