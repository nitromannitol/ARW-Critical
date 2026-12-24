/-
Activated random walk in dimension one: the estimate about the origin at the bounded lengths
(line 517).

The crude bound is used at every integer input pair of the box, and the box holds at most
`9 t² D_n²` of them.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- A logarithm of `A` is eventually below `A`, after any two constants. -/
private lemma P1_SmallLengths_log (c₁ c₂ A : ℝ) (hc₁ : 0 ≤ c₁) (hA : 1 ≤ A)
    (h₁ : 2 * c₁ * c₂ ≤ A) (h₂ : 64 * c₁ ^ 2 ≤ A) : c₁ * (c₂ + 2 * Real.log A) ≤ A := by
  have hA0 : 0 < A := by linarith
  have hs : 0 ≤ Real.sqrt A := Real.sqrt_nonneg A
  have hss : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA0.le
  have hlog : Real.log A ≤ 2 * Real.sqrt A := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hA0)
    rw [Real.log_sqrt hA0.le] at h
    linarith
  have h8 : 8 * c₁ ≤ Real.sqrt A := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left hlog hc₁
  have h4 := mul_le_mul_of_nonneg_right h8 hs
  nlinarith

set_option maxHeartbeats 1000000 in
theorem P1_SmallLengths_holds (𝓜 : Set Model) : P1_SmallLengths 𝓜 := by
  intro _hmeas hco lam hlam β hβ hβ1 C0 θ hC0 hθ hθ1
  obtain ⟨C, hC, hcoarse⟩ := hco lam hlam
  set C' : ℝ := max C 1 with hC'
  have hCC' : C ≤ C' := le_max_left _ _
  have hC'1 : 1 ≤ C' := le_max_right _ _
  set M : ℕ := ⌈2 / θ⌉₊ with hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
    have : 0 < M := Nat.ceil_pos.2 (by positivity)
    exact_mod_cast this
  have hβ0 : 0 < β := by linarith
  set K : ℝ := ((M : ℝ) + 1) * (M : ℝ) ^ β with hK
  have hK1 : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) ^ β := Real.one_le_rpow hM1 hβ0.le
    calc (1 : ℝ) = 1 * 1 := (one_mul _).symm
      _ ≤ K := mul_le_mul (by linarith) h1 zero_le_one (by positivity)
  set L : ℝ := Real.log (9 * C' * ((M : ℝ) + 1)) + 2 * Real.log K with hL
  have hL0 : 0 ≤ L := by
    have h1 : 0 ≤ Real.log (9 * C' * ((M : ℝ) + 1)) := by
      apply Real.log_nonneg
      nlinarith
    have h2 := Real.log_nonneg hK1
    rw [hL]; linarith
  set c₁ : ℝ := 3 * C' + 18 * C' ^ 2 with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  refine ⟨max 1 (max (3 * M) (max (2 * c₁ * (3 + L)) (64 * c₁ ^ 2))), le_max_left _ _, ?_⟩
  intro A hA n hn hnθ t ht
  simp only [max_le_iff] at hA
  obtain ⟨hA1, hA3, hAc, hA64⟩ := hA
  have hnM : (n : ℝ) ≤ (M : ℝ) := hnθ.le.trans (Nat.le_ceil _)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ht0 : 0 < t := by linarith
  have hA0 : 0 < A := by linarith
  set Q : ℝ := Qs β A n with hQ
  have hQA : A ≤ Q := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ β := Real.one_le_rpow hn1 hβ0.le
    calc A = A * 1 := (mul_one A).symm
      _ ≤ Q := mul_le_mul_of_nonneg_left h1 hA0.le
  have hQ1 : 1 ≤ Q := hA1.trans hQA
  have hQ0 : 0 < Q := by linarith
  set D : ℝ := bigD (Qs β A) n with hD
  have hDQ : D = ((n : ℝ) + 1) * Q := rfl
  have hD1 : 1 ≤ D := by
    calc (1 : ℝ) = 1 * 1 := (one_mul _).symm
      _ ≤ D := by rw [hDQ]; exact mul_le_mul (by linarith) hQ1 zero_le_one (by positivity)
  have hD0 : 0 < D := by linarith
  have hDK : D ≤ K * A := by
    have h1 : (n : ℝ) ^ β ≤ (M : ℝ) ^ β := Real.rpow_le_rpow (by positivity) hnM hβ0.le
    calc D = (((n : ℝ) + 1) * (n : ℝ) ^ β) * A := by rw [hDQ, hQ]; unfold Qs; ring
      _ ≤ K * A := by
          apply mul_le_mul_of_nonneg_right _ hA0.le
          exact mul_le_mul (by linarith) h1 (by positivity) (by positivity)
  set s : ℝ := t + Real.log (9 * C' * ((n : ℝ) + 1)) + 2 * Real.log t + 2 * Real.log D with hs
  have hlogn : 0 ≤ Real.log (9 * C' * ((n : ℝ) + 1)) := by
    apply Real.log_nonneg
    nlinarith
  have hlogt : 0 ≤ Real.log t := Real.log_nonneg ht
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hts : t ≤ s := by rw [hs]; linarith
  have hs1 : 1 ≤ s := ht.trans hts
  have hs0 : 0 < s := by linarith
  set S : ℝ := 3 + L + 2 * Real.log A with hS
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hS0 : 0 < S := by rw [hS]; linarith
  have hsS : s ≤ t * S := by
    have h1 : Real.log (9 * C' * ((n : ℝ) + 1)) ≤ Real.log (9 * C' * ((M : ℝ) + 1)) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h2 : Real.log t ≤ t := Real.log_le_self ht0.le
    have h3 : Real.log D ≤ Real.log K + Real.log A := by
      rw [← Real.log_mul (by positivity) hA0.ne']
      exact Real.log_le_log hD0 hDK
    have h4 : L + 2 * Real.log A ≤ t * (L + 2 * Real.log A) :=
      le_mul_of_one_le_left (by linarith) ht
    have h5 : s ≤ 3 * t + (L + 2 * Real.log A) := by rw [hs, hL]; linarith
    rw [hS]; nlinarith
  have hcS : c₁ * S ≤ A :=
    P1_SmallLengths_log c₁ (3 + L) A hc₁0 hA1 hAc hA64
  have h3C : 3 * C' * S ≤ Q := by
    have h1 : 3 * C' * S ≤ c₁ * S :=
      mul_le_mul_of_nonneg_right (by rw [hc₁]; nlinarith) hS0.le
    exact h1.trans (hcS.trans hQA)
  have h18 : 18 * C' ^ 2 * S ≤ Q := by
    have h1 : 18 * C' ^ 2 * S ≤ c₁ * S :=
      mul_le_mul_of_nonneg_right (by rw [hc₁]; linarith) hS0.le
    exact h1.trans (hcS.trans hQA)
  have hsqrt : C' * Real.sqrt (2 * S * Q) ≤ Q / 3 := by
    have h1 : Real.sqrt (2 * S * Q) ≤ Q / (3 * C') := by
      rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_right h18 hQ0.le
      nlinarith
    calc C' * Real.sqrt (2 * S * Q) ≤ C' * (Q / (3 * C')) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Q / 3 := by field_simp
  -- the threshold of the crude bound is below the one asked for
  have hthr : ∀ a c : ℤ, |(a : ℝ)| ≤ t * D → |(c : ℝ)| ≤ t * D →
      (n : ℝ) + C * (Real.sqrt (s * (|(a : ℝ)| + |(c : ℝ)|) / ((n : ℝ) + 1)) + s)
        ≤ C0 * t * Q := by
    intro a c ha hc
    have h1 : s * (|(a : ℝ)| + |(c : ℝ)|) / ((n : ℝ) + 1) ≤ t ^ 2 * (2 * S * Q) := by
      rw [div_le_iff₀ (by positivity)]
      calc s * (|(a : ℝ)| + |(c : ℝ)|) ≤ (t * S) * (2 * (t * D)) :=
            mul_le_mul hsS (by linarith) (by positivity) (by positivity)
        _ = t ^ 2 * (2 * S * Q) * ((n : ℝ) + 1) := by rw [hDQ]; ring
    have h2 : Real.sqrt (s * (|(a : ℝ)| + |(c : ℝ)|) / ((n : ℝ) + 1))
        ≤ t * Real.sqrt (2 * S * Q) := by
      refine (Real.sqrt_le_sqrt h1).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0.le]
    have h3 : C * (Real.sqrt (s * (|(a : ℝ)| + |(c : ℝ)|) / ((n : ℝ) + 1)) + s)
        ≤ C' * (t * Real.sqrt (2 * S * Q) + t * S) :=
      mul_le_mul hCC' (add_le_add h2 hsS) (add_nonneg (Real.sqrt_nonneg _) hs0.le)
        (by positivity)
    have h4 : (n : ℝ) ≤ t * (Q / 3) := by
      have h5 : (n : ℝ) ≤ Q / 3 := by linarith
      exact h5.trans (le_mul_of_one_le_left (by positivity) ht)
    have h6 := mul_le_mul_of_nonneg_left hsqrt ht0.le
    have h7 : t * (C' * S) ≤ t * (Q / 3) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
    have h8 : t * Q ≤ C0 * t * Q :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ht0.le hC0) hQ0.le
    nlinarith
  -- the union bound over the integer inputs of the box
  set R : ℤ := ⌊t * D⌋ with hR
  have hR0 : 0 ≤ R := Int.floor_nonneg.2 (by positivity)
  have hmem : ∀ a : ℤ, |(a : ℝ)| ≤ t * D → a ∈ Finset.Icc (-R) R := by
    intro a ha
    obtain ⟨h1, h2⟩ := abs_le.1 ha
    refine Finset.mem_Icc.2 ⟨?_, Int.le_floor.2 h2⟩
    have h3 : -a ≤ R := Int.le_floor.2 (by push_cast; linarith)
    omega
  have hsub : boxBad lam 0 n 0 (t * D) (C0 * t * Q) ⊆
      ⋃ p ∈ Finset.Icc (-R) R ×ˢ Finset.Icc (-R) R,
        {ω | (n : ℝ)
            + C * (Real.sqrt (s * (|(p.1 : ℝ)| + |(p.2 : ℝ)|) / ((n : ℝ) + 1)) + s)
              < errS lam ω 0 n p.1 p.2} := by
    rintro ω ⟨a, c, ha, hc, hbad⟩
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at ha hc
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨(a, c), Finset.mem_product.2 ⟨hmem a ha, hmem c hc⟩,
      (hthr a c ha hc).trans_lt hbad⟩
  have hone : ∀ p ∈ Finset.Icc (-R) R ×ˢ Finset.Icc (-R) R,
      lawLeft lam {ω | (n : ℝ)
          + C * (Real.sqrt (s * (|(p.1 : ℝ)| + |(p.2 : ℝ)|) / ((n : ℝ) + 1)) + s)
            < errS lam ω 0 n p.1 p.2}
        ≤ ENNReal.ofReal (C' * ((n : ℝ) + 1) * Real.exp (-s)) := by
    intro p _
    refine (hcoarse n p.1 p.2 s hs1).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC' (by positivity))
      (Real.exp_pos _).le
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum hone).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hcard : (((Finset.Icc (-R) R ×ˢ Finset.Icc (-R) R).card : ℕ) : ℝ)
      ≤ 9 * t ^ 2 * D ^ 2 := by
    have h1 : (((Finset.Icc (-R) R).card : ℕ) : ℝ) = 2 * (R : ℝ) + 1 := by
      have h2 : (((Finset.Icc (-R) R).card : ℕ) : ℤ) = 2 * R + 1 := by
        rw [Int.card_Icc]; omega
      exact_mod_cast h2
    have h3 : (R : ℝ) ≤ t * D := Int.floor_le _
    have h4 : (1 : ℝ) ≤ t * D := by
      calc (1 : ℝ) = 1 * 1 := (one_mul _).symm
        _ ≤ t * D := mul_le_mul ht hD1 zero_le_one ht0.le
    have h5 : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR0
    have h6 : 2 * (R : ℝ) + 1 ≤ 3 * (t * D) := by linarith
    rw [Finset.card_product, Nat.cast_mul, h1]
    calc (2 * (R : ℝ) + 1) * (2 * (R : ℝ) + 1) ≤ (3 * (t * D)) * (3 * (t * D)) :=
          mul_le_mul h6 h6 (by positivity) (by positivity)
      _ = 9 * t ^ 2 * D ^ 2 := by ring
  have hexp : Real.exp (-s)
      = Real.exp (-t) / (9 * C' * ((n : ℝ) + 1) * t ^ 2 * D ^ 2) := by
    have h1 : Real.exp s = Real.exp t * (9 * C' * ((n : ℝ) + 1) * t ^ 2 * D ^ 2) := by
      have h2 : s = t + Real.log (9 * C' * ((n : ℝ) + 1) * t ^ 2 * D ^ 2) := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, hs]
        push_cast
        ring
      rw [h2, Real.exp_add, Real.exp_log (by positivity)]
    rw [Real.exp_neg, Real.exp_neg, h1, mul_inv, div_eq_mul_inv]
  calc _ ≤ (9 * t ^ 2 * D ^ 2) * (C' * ((n : ℝ) + 1) * Real.exp (-s)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = Real.exp (-t) := by rw [hexp]; field_simp

end ArwHyper
