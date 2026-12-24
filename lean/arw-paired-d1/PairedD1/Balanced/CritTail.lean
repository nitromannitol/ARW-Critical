/-
Lines 764-768: the zero-input responses with the balanced source have
exponential tails on every scale above the square root. The source change under the tree law
reduces them to the zero source and two independent-walk counts; the conditioning on the arrow
at index zero costs a factor `n + 1`, absorbed by the gap between two exponents.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements
import PairedD1.LimitFamily.Basics
import ArwDensity.DensityConjectureFinal

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

theorem CritTailStmt_resp (lam : Model) (θ : ℝ) (ω : LineEnv) (n : ℕ) (hn : 0 < n) :
    resp lam θ ω 0 n 0 0 = respS (balanced (lam.rho) θ) ω 0 n 0 0 := by
  unfold resp respS outS
  rw [dite_eq_left hn, dite_eq_left hn]
  rfl

theorem CritTailStmt_sum (ρ θ : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (balanced ρ θ i : ℝ) = (⌊(n : ℝ) * ρ + θ⌋ : ℝ) - ⌊θ⌋ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have e : balanced ρ θ ((n + 1 : ℕ) : ℤ)
        = ⌊((n + 1 : ℕ) : ℝ) * ρ + θ⌋ - ⌊(n : ℝ) * ρ + θ⌋ := by
      unfold balanced
      (congr 3; push_cast; ring)
    rw [e]
    push_cast
    ring

theorem CritTailStmt_floor (ρ θ : ℝ) (n : ℕ) :
    |(⌊(n : ℝ) * ρ + θ⌋ : ℝ) - ⌊θ⌋ - n * ρ| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [Int.floor_le ((n : ℝ) * ρ + θ), Int.floor_le θ,
    Int.lt_floor_add_one ((n : ℝ) * ρ + θ), Int.lt_floor_add_one θ]

/-- The weighted sum with the weights of the right exit is within `n` of its mean. -/
theorem CritTailStmt_weighted (ρ θ : ℝ) (n : ℕ) :
    |∑ i ∈ Finset.Icc 1 n, (balanced ρ θ i : ℝ) * ((n : ℝ) + 1 - i) - ρ * n * (n + 1) / 2| ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ∑ i ∈ Finset.Icc 1 (n + 1), (balanced ρ θ i : ℝ) * (((n + 1 : ℕ) : ℝ) + 1 - i)
        = ∑ i ∈ Finset.Icc 1 n, (balanced ρ θ i : ℝ) * ((n : ℝ) + 1 - i)
          + ∑ i ∈ Finset.Icc 1 (n + 1), (balanced ρ θ i : ℝ) := by
      have h1 : ∀ i ∈ Finset.Icc 1 (n + 1), (balanced ρ θ i : ℝ) * (((n + 1 : ℕ) : ℝ) + 1 - i)
          = (balanced ρ θ i : ℝ) * ((n : ℝ) + 1 - i) + (balanced ρ θ i : ℝ) := by
        intro i _
        push_cast
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)
          (fun i => (balanced ρ θ i : ℝ) * ((n : ℝ) + 1 - i))]
      push_cast
      ring
    rw [e, CritTailStmt_sum]
    have h2 := CritTailStmt_floor ρ θ (n + 1)
    rw [abs_le] at ih h2 ⊢
    push_cast at h2 ⊢
    constructor <;> nlinarith [ih.1, ih.2, h2.1, h2.2]

/-- The two harmonic sums of the balanced source are within two of half its mean mass. -/
theorem CritTailStmt_harmonic (ρ θ : ℝ) (n : ℕ) :
    |∑ i ∈ Finset.Icc 1 n, (balanced ρ θ i : ℝ) * (1 - (i : ℝ) / (n + 1)) - ρ * n / 2| ≤ 1 ∧
    |∑ i ∈ Finset.Icc 1 n, (balanced ρ θ i : ℝ) * ((i : ℝ) / (n + 1)) - ρ * n / 2| ≤ 2 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  set A := ∑ i ∈ Finset.Icc 1 n, (balanced ρ θ i : ℝ) * ((n : ℝ) + 1 - i) with hA
  have h1 : ∑ i ∈ Finset.Icc 1 n, (balanced ρ θ i : ℝ) * (1 - (i : ℝ) / (n + 1))
      = A / (n + 1) := by
    rw [hA, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have h2 : ∑ i ∈ Finset.Icc 1 n, (balanced ρ θ i : ℝ) * ((i : ℝ) / (n + 1))
      = ∑ i ∈ Finset.Icc 1 n, (balanced ρ θ i : ℝ) - A / (n + 1) := by
    rw [← h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : |A / (n + 1) - ρ * n / 2| ≤ 1 := by
    have e : A / (n + 1) - ρ * n / 2 = (A - ρ * n * (n + 1) / 2) / (n + 1) := by
      field_simp
    rw [e, abs_div, abs_of_pos hn, div_le_one hn]
    exact (CritTailStmt_weighted ρ θ n).trans (by linarith)
  refine ⟨h1 ▸ h3, ?_⟩
  rw [h2, CritTailStmt_sum]
  have h4 := CritTailStmt_floor ρ θ n
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- A linear factor is absorbed by a stretched exponential. -/
theorem CritTailStmt_absorb (a δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, 1 ≤ x → (x + 1) * Real.exp (-(a * x ^ δ)) ≤ M := by
  set k : ℕ := ⌈δ⁻¹⌉₊ with hk
  refine ⟨2 * (k.factorial / a ^ k), by positivity, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  set y := x ^ δ with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hx hδ.le
  have h1 : x ≤ y ^ k := by
    calc x = y ^ δ⁻¹ := (Real.rpow_rpow_inv hx0 hδ.ne').symm
      _ ≤ y ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 (Nat.le_ceil _)
      _ = y ^ k := Real.rpow_natCast _ _
  have h2 := Real.pow_div_factorial_le_exp (a * y) (by positivity) k
  have h3 : y ^ k ≤ k.factorial / a ^ k * Real.exp (a * y) := by
    rw [div_le_iff₀ (by positivity), mul_pow] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

theorem CritTailStmt_holds (𝓜 : Set Model) : CritTailStmt 𝓜 := by
  intro source zeroExit treeProb
  have hexit : ZeroExit 𝓜 := zeroExit
  intro lam β hlam hβ
  set β' : ℝ := (1 / 2 + β) / 2 with hβ'
  set δ : ℝ := β - β' with hδdef
  set γ : ℝ := 2 * β - 1 with hγdef
  have hδ : 0 < δ := by rw [hδdef, hβ']; linarith
  have hγ : 0 < γ := by rw [hγdef]; linarith
  obtain ⟨c, C, hc, hC, hz⟩ := hexit lam β' hlam (by rw [hβ']; linarith)
  obtain ⟨M1, hM1, h1⟩ := CritTailStmt_absorb (c / 6) δ (by positivity) hδ
  obtain ⟨M2, hM2, h2⟩ := CritTailStmt_absorb (1 / 18) γ (by norm_num) hγ
  set c' : ℝ := min (c / 6) (1 / 18) with hc'
  have hc'0 : 0 < c' := lt_min (by positivity) (by norm_num)
  set C' : ℝ := 2 * C * M1 + 4 * M2 + Real.exp (6 * c') with hC'
  refine ⟨c', C', hc'0, by positivity, fun n hn θ t ht => ?_⟩
  by_cases ht6 : t < 6
  · have h : (1 : ℝ) ≤ C' * Real.exp (-(c' * t)) := by
      have e : (1 : ℝ) ≤ Real.exp (6 * c') * Real.exp (-(c' * t)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      refine e.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      rw [hC']
      have : 0 ≤ 2 * C * M1 + 4 * M2 := by positivity
      linarith
    exact prob_le_one.trans (ENNReal.one_le_ofReal.2 h)
  rw [not_lt] at ht6
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set ρ : ℝ := lam.rho with hρ
  have hρ1 : ρ ≤ 1 := by exact_mod_cast lam.le_one
  have hρ0 : 0 ≤ ρ := lam.nonneg
  have hh : ∀ i, 0 ≤ balanced ρ θ i ∧ balanced ρ θ i ≤ 1 := by
    intro i
    unfold balanced
    have e : (i : ℝ) * ρ + θ = ((i : ℝ) - 1) * ρ + θ + ρ := by ring
    have h3 : ⌊((i : ℝ) - 1) * ρ + θ⌋ ≤ ⌊(i : ℝ) * ρ + θ⌋ := Int.floor_le_floor (by linarith)
    have h4 : ⌊(i : ℝ) * ρ + θ⌋ ≤ ⌊((i : ℝ) - 1) * ρ + θ⌋ + 1 := by
      rw [← Int.floor_add_one]
      exact Int.floor_le_floor (by linarith)
    omega
  obtain ⟨R, W, hR, -, hresp, -, hdev⟩ := source lam hlam n hn (balanced ρ θ) hh
  set s : ℝ := t * (n : ℝ) ^ β / 3 with hs
  have hβ0 : 0 < β := by linarith
  have hnβ : 1 ≤ (n : ℝ) ^ β := Real.one_le_rpow hn1 hβ0.le
  have hs2 : 2 ≤ s := by
    have := mul_le_mul ht6 hnβ zero_le_one (by linarith : 0 ≤ t)
    rw [hs]
    linarith
  set t' : ℝ := t * (n : ℝ) ^ δ / 3 with ht'
  have hnδ : 1 ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn1 hδ.le
  have ht'1 : 1 ≤ t' := by
    have := mul_le_mul ht6 hnδ zero_le_one (by linarith : 0 ≤ t)
    rw [ht']
    linarith
  have hts : t' * (n : ℝ) ^ β' = s := by
    have e : (n : ℝ) ^ δ * (n : ℝ) ^ β' = (n : ℝ) ^ β := by
      rw [← Real.rpow_add hn0, hδdef, sub_add_cancel]
    rw [ht', hs, ← e]
    ring
  obtain ⟨hz1, hz2⟩ := hz n hn t' ht'1
  rw [hts] at hz1 hz2
  set A1 : Set LineEnv := {ω | s < |(respS 0 ω 0 n 0 0).1 - ρ * n / 2|} with hA1
  set A2 : Set LineEnv := {ω | s < |(respS 0 ω 0 n 0 0).2 - ρ * n / 2|} with hA2
  set H1 : ℝ := ∑ i ∈ Finset.Icc 1 n, (balanced ρ θ i : ℝ) * (1 - (i : ℝ) / (n + 1)) with hH1
  set H2 : ℝ := ∑ i ∈ Finset.Icc 1 n, (balanced ρ θ i : ℝ) * ((i : ℝ) / (n + 1)) with hH2
  set B1 : Set LineEnv := {ω | s < |((W ω).1 : ℝ) - H1|} with hB1
  set B2 : Set LineEnv := {ω | s < |((W ω).2 : ℝ) - H2|} with hB2
  obtain ⟨hd1, hd2⟩ := hdev s (by linarith)
  have hsub : {ω | t * (n : ℝ) ^ β < errZero lam θ ω n}
      ≤ᵐ[lawTree lam n] (R ⁻¹' A1 ∪ B1 ∪ R ⁻¹' A2 ∪ B2 : Set LineEnv) := by
    filter_upwards [hresp] with ω hω
    intro (herr : t * (n : ℝ) ^ β < errZero lam θ ω n)
    by_contra hbad
    simp only [Set.mem_union, not_or] at hbad
    obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hbad
    have m1 : |(respS 0 (R ω) 0 n 0 0).1 - ρ * n / 2| ≤ s := not_lt.1 n1
    have m2 : |((W ω).1 : ℝ) - H1| ≤ s := not_lt.1 n2
    have m3 : |(respS 0 (R ω) 0 n 0 0).2 - ρ * n / 2| ≤ s := not_lt.1 n3
    have m4 : |((W ω).2 : ℝ) - H2| ≤ s := not_lt.1 n4
    obtain ⟨g1, g2⟩ := CritTailStmt_harmonic ρ θ n
    rw [← hH1] at g1
    rw [← hH2] at g2
    have e := (CritTailStmt_resp lam θ ω n hn).trans (hω 0 0)
    have h3s : t * (n : ℝ) ^ β = 3 * s := by rw [hs]; ring
    refine absurd herr (not_lt.2 ?_)
    unfold errZero bigger
    rw [e, h3s, Prod.fst_sub, Prod.snd_sub]
    rw [abs_le] at m1 m2 m3 m4 g1 g2
    refine max_le (abs_le.2 ?_) (abs_le.2 ?_) <;> constructor <;> dsimp only <;>
      linarith [m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, g1.1, g1.2, g2.1, g2.2]
  have hpre : ∀ A : Set LineEnv, lawTree lam n (R ⁻¹' A) ≤ lawTree lam n A := by
    intro A
    have h := Measure.le_map_apply (μ := lawTree lam n) hR.measurable.aemeasurable A
    rwa [hR.map_eq] at h
  set e1 : ℝ := C * Real.exp (-(c * t')) with he1
  set e2 : ℝ := 2 * Real.exp (-(2 * s ^ 2 / n)) with he2
  have he10 : 0 ≤ e1 := by positivity
  have he20 : 0 ≤ e2 := by positivity
  have htree : lawTree lam n {ω | t * (n : ℝ) ^ β < errZero lam θ ω n}
      ≤ ENNReal.ofReal (e1 + e2 + e1 + e2) := by
    rw [ENNReal.ofReal_add (by positivity) he20, ENNReal.ofReal_add (by positivity) he10,
      ENNReal.ofReal_add he10 he20]
    refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ hd2))
    refine (measure_union_le _ _).trans (add_le_add ?_ ((hpre A2).trans hz2))
    exact (measure_union_le _ _).trans (add_le_add ((hpre A1).trans hz1) hd1)
  have hfin : ((n : ℝ) + 1) * (e1 + e2 + e1 + e2) ≤ C' * Real.exp (-(c' * t)) := by
    have g1 : Real.exp (-(c * t'))
        ≤ Real.exp (-(c / 6 * (n : ℝ) ^ δ)) * Real.exp (-(c' * t)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 : c' * t ≤ c / 6 * t * (n : ℝ) ^ δ := by
        have := mul_le_mul_of_nonneg_right (min_le_left (c / 6) (1 / 18)) (by linarith : 0 ≤ t)
        exact this.trans (le_mul_of_one_le_right (by positivity) hnδ)
      have h4 : c / 6 * (n : ℝ) ^ δ ≤ c / 6 * t * (n : ℝ) ^ δ := by
        have := le_mul_of_one_le_right (show 0 ≤ c / 6 by positivity) (by linarith : (1 : ℝ) ≤ t)
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have h5 : c * t' = c / 6 * t * (n : ℝ) ^ δ + c / 6 * t * (n : ℝ) ^ δ := by
        rw [ht']; ring
      linarith
    have g2 : Real.exp (-(2 * s ^ 2 / n))
        ≤ Real.exp (-(1 / 18 * (n : ℝ) ^ γ)) * Real.exp (-(c' * t)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hnγ : 1 ≤ (n : ℝ) ^ γ := Real.one_le_rpow hn1 hγ.le
      have h5 : 2 * s ^ 2 / n = 2 / 9 * t ^ 2 * (n : ℝ) ^ γ := by
        have e : (n : ℝ) ^ γ * n = ((n : ℝ) ^ β) ^ 2 := by
          rw [pow_two, ← Real.rpow_add hn0]
          conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn0, hγdef]
          congr 1
          ring
        rw [hs, div_pow, mul_pow, ← e]
        field_simp
        ring
      have h3 : c' * t ≤ 1 / 9 * t ^ 2 * (n : ℝ) ^ γ := by
        have h6 : c' * t ≤ 1 / 9 * t ^ 2 := by
          have := mul_le_mul_of_nonneg_right (min_le_right (c / 6) (1 / 18)) (by linarith : 0 ≤ t)
          nlinarith
        exact h6.trans (le_mul_of_one_le_right (by positivity) hnγ)
      have h4 : 1 / 18 * (n : ℝ) ^ γ ≤ 1 / 9 * t ^ 2 * (n : ℝ) ^ γ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith
      linarith
    have k1 := h1 n hn1
    have k2 := h2 n hn1
    have p1 : ((n : ℝ) + 1) * e1 ≤ C * M1 * Real.exp (-(c' * t)) := by
      calc ((n : ℝ) + 1) * e1
          ≤ ((n : ℝ) + 1) * (C * (Real.exp (-(c / 6 * (n : ℝ) ^ δ)) * Real.exp (-(c' * t)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g1 hC.le) (by positivity)
        _ = C * (((n : ℝ) + 1) * Real.exp (-(c / 6 * (n : ℝ) ^ δ))) * Real.exp (-(c' * t)) := by
            ring
        _ ≤ C * M1 * Real.exp (-(c' * t)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k1 hC.le) (Real.exp_pos _).le
    have p2 : ((n : ℝ) + 1) * e2 ≤ 2 * M2 * Real.exp (-(c' * t)) := by
      calc ((n : ℝ) + 1) * e2
          ≤ ((n : ℝ) + 1) * (2 * (Real.exp (-(1 / 18 * (n : ℝ) ^ γ)) * Real.exp (-(c' * t)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g2 (by norm_num)) (by positivity)
        _ = 2 * (((n : ℝ) + 1) * Real.exp (-(1 / 18 * (n : ℝ) ^ γ))) * Real.exp (-(c' * t)) := by
            ring
        _ ≤ 2 * M2 * Real.exp (-(c' * t)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k2 (by norm_num))
              (Real.exp_pos _).le
    have p3 : 0 ≤ Real.exp (6 * c') * Real.exp (-(c' * t)) := by positivity
    rw [hC', add_mul, add_mul]
    linarith
  refine ((treeProb lam hlam n).2 _).trans ((mul_le_mul_right htree _).trans ?_)
  have e : (n : ℝ≥0∞) + 1 = ENNReal.ofReal ((n : ℝ) + 1) := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [e, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hfin

end ArwHyper

#print axioms ArwHyper.CritTailStmt_holds
