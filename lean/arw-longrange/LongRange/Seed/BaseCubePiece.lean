/-
Cubes of level `0` fail with probability smaller than every power of `ε`: the number of open sites
is binomial with a large mean, and two sites of the cube are joined by one of the first `T / 2`
coarse steps except with a probability that is exponentially small in `1 / ε`.

Text: line 169.
-/
import LongRange.Seed.BaseCubeTools
import LongRange.WalkMassPiece
import LongRange.WalkShells

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

open BaseCube

variable {d : ℕ}

theorem BaseCubePiece_holds : BaseCubePiece := by
  intro d hd k hk R
  obtain ⟨-, a₀, a₁, ha₀, ha, hmass⟩ := WalkMassPiece_holds d hd
  have ha₁ : 0 < a₁ := ha₀.trans_le ha
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set c : ℝ := ((2 * d : ℝ) ^ (d + 1))⁻¹ / 4 with hc
  have hc0 : 0 < c := by positivity
  set M : ℕ := (k + 3) * (2 * d) with hM
  -- the two error terms are small against every power
  have hlim : Tendsto (fun x : ℝ => x ^ R * Real.exp (-(1 / 8) * x)
      + 2 ^ (2 * d) * (x ^ (M + R) * Real.exp (-c * x))) atTop (𝓝 0) := by
    have h : ∀ (j : ℕ) (b : ℝ), 0 < b →
        Tendsto (fun x : ℝ => x ^ j * Real.exp (-b * x)) atTop (𝓝 0) := by
      intro j b hb
      simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero j b hb
    simpa using (h R (1 / 8) (by norm_num)).add ((h (M + R) c hc0).const_mul (2 ^ (2 * d)))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (hlim.eventually_le_const one_pos)
  set X : ℝ := max X₀ 2 with hX
  have hX2 : 2 ≤ X := le_max_right _ _
  refine ⟨min (1 / 4) (1 / (a₁ * X)), lt_min (by norm_num) (by positivity), fun α hα a haα => ?_⟩
  have hαq : α ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨hα.1, hα.2.trans (min_le_left _ _)⟩
  have hα1 : α ≤ 1 := by linarith [hαq.2]
  obtain ⟨hlow, hupp, hstep, hsum⟩ := hmass α hαq
  have h0 : ∀ y : Site d, 0 ≤ stepP α y := fun y => (hstep y).1
  set ε := eps d α with hε
  have hε0 : 0 < ε := (mul_pos ha₀ hα.1).trans_le hlow
  set x : ℝ := ε⁻¹ with hx
  have hxX : X ≤ x := by
    rw [hx, le_inv_comm₀ (by positivity) hε0]
    have := hα.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    rw [← one_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hx2 : 2 ≤ x := hX2.trans hxX
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hεx : ε = x⁻¹ := by rw [hx, inv_inv]
  set m : ℕ := cubeSide d k α with hm
  set T : ℕ := seedEmit d k α with hT
  have hmlow : x ^ (k + 3) ≤ (m : ℝ) := Nat.le_ceil _
  have hmupp : (m : ℝ) ≤ 2 * x ^ (k + 3) := by
    have h1 : (m : ℝ) < x ^ (k + 3) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ x ^ (k + 3) := one_le_pow₀ hx1
    linarith
  have hm1 : (1 : ℝ) ≤ m := (one_le_pow₀ hx1).trans hmlow
  have ha0 : 0 ≤ a := (pow_nonneg hε0.le _).trans haα.1
  have := Short.MarkLaws.coin_prob ha0 haα.2
  have := Short.StepLawFacts.prob α h0 hsum
  have := Short.MarkLaws.coin_prob (p := 1 / 2) (by norm_num) (by norm_num)
  have : IsProbabilityMeasure (coinsLaw d) := by
    unfold coinsLaw
    infer_instance
  set μ : Measure (Site d → Bool) := Measure.infinitePi fun _ : Site d => coin a with hμ
  set ν : Measure (Site d → ℕ → Site d) :=
    Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => stepLaw d α with hν
  set s : Finset (Site d) := cube 0 m with hs
  have hscard : (s.card : ℝ) = (m : ℝ) ^ d := by
    rw [hs, cube_card, Nat.cast_pow]
  set F : Set (Site d → Bool) :=
    {η | ∑ v ∈ s, (if η v then (1 : ℝ) else 0) ≤ a * s.card / 2} with hF
  set G : Site d × Site d → Set (Site d → ℕ → Site d) :=
    fun p => {t | ∀ j < T / 2, p.1 + t p.1 j ≠ p.2} with hG
  set P : Finset (Site d × Site d) := (s ×ˢ s).filter fun p => p.2 ≠ p.1 with hP
  -- a failing cube has few open sites or a pair without a step
  have hsub : {y : Coarse d × (ℕ → Site d → Bool) |
        cubeData m T (a * (m : ℝ) ^ d / 2) y.1 y.2 0 0 = none}
      ⊆ ((F ×ˢ Set.univ) ∪ ⋃ p ∈ P, Set.univ ×ˢ G p) ×ˢ Set.univ := by
    rintro ⟨ω, b⟩ hy
    refine ⟨?_, Set.mem_univ _⟩
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    obtain ⟨hF', hG'⟩ := hcon
    have hA : a * (m : ℝ) ^ d / 2 ≤ ((s.filter fun v => ω.1 v = true).card : ℝ) := by
      rw [Finset.natCast_card_filter, ← hscard]
      exact (le_of_not_ge fun h => hF' ⟨h, Set.mem_univ _⟩)
    have hpair : ∀ v ∈ s.filter (fun v => ω.1 v = true), ∀ w ∈ s.filter (fun v => ω.1 v = true),
        w ≠ v → ∃ j < T / 2, v + ω.2 v j = w := by
      intro v hv w hw hne
      by_contra h
      refine hG' (Set.mem_iUnion₂.2 ⟨(v, w), ?_, Set.mem_univ _, fun j hj e => h ⟨j, hj, e⟩⟩)
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨(Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hw).1⟩, hne⟩
    have hy' : cubeData m T (a * (m : ℝ) ^ d / 2) ω b 0 0 = none := hy
    simp only [cubeData] at hy'
    rw [ite_eq_left ⟨hA, hpair⟩] at hy'
    exact Option.some_ne_none _ hy'
  -- the pairs
  have hpairs : ∀ p ∈ P, ν.real (G p) ≤ Real.exp (-c * x) := by
    intro p hp
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.1 hp
    obtain ⟨hv, hw⟩ := Finset.mem_product.1 hmem
    refine (no_step h0 hsum p.1 p.2 (T / 2)).trans (Real.exp_le_exp.2 ?_)
    rw [neg_mul, neg_le_neg_iff]
    set z := p.2 - p.1 with hz
    have hz0 : z ≠ 0 := sub_ne_zero.2 hne
    have hcoord : ∀ i, ((z i : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by
      intro i
      have h1 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hv i)
      have h2 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hw i)
      simp only [Pi.zero_apply, zero_add] at h1 h2
      have h3 : |z i| ≤ (m : ℤ) := by
        rw [hz, Pi.sub_apply, abs_le]
        omega
      have h4 : |(z i : ℝ)| ≤ (m : ℝ) := by exact_mod_cast h3
      have := pow_le_pow_left₀ (abs_nonneg _) h4 2
      rwa [sq_abs] at this
    have hnorm : euclNorm z ≤ d * m := by
      unfold euclNorm
      rw [Real.sqrt_le_left (by positivity)]
      refine (Finset.sum_le_sum fun i _ => hcoord i).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hd1 two_ne_zero) (sq_nonneg _)
    have hn1 : 1 ≤ euclNorm z := WalkShells.one_le_euclNorm hz0
    have hdm : 1 ≤ (d : ℝ) * m := one_le_mul_of_one_le_of_one_le hd1 hm1
    have hp1 : ε * (((d : ℝ) * m) ^ (d + 1))⁻¹ ≤ stepP α z := by
      unfold stepP weight
      rw [ite_eq_right hz0, ← hε, Real.rpow_neg (by linarith)]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) ?_)
        hε0.le
      refine (Real.rpow_le_rpow (by linarith) hnorm (by have := hα.1; positivity)).trans ?_
      rw [← Real.rpow_natCast ((d : ℝ) * m) (d + 1)]
      refine Real.rpow_le_rpow_of_exponent_le hdm ?_
      push_cast
      linarith
    have hp2 : ((2 * d : ℝ) ^ (d + 1))⁻¹ * (x ^ (1 + (k + 3) * (d + 1)))⁻¹ ≤ stepP α z := by
      refine le_trans ?_ hp1
      have h1 : ((d : ℝ) * m) ^ (d + 1) ≤ (2 * d) ^ (d + 1) * x ^ ((k + 3) * (d + 1)) := by
        rw [pow_mul, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        calc (d : ℝ) * m ≤ d * (2 * x ^ (k + 3)) := mul_le_mul_of_nonneg_left hmupp hd0.le
          _ = 2 * d * x ^ (k + 3) := by ring
      rw [hεx, pow_add x 1, pow_one, mul_inv, mul_left_comm, ← mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1) (by positivity)
    set E : ℕ := seedB d k / 2 with hE
    have hEval : 1 + (k + 3) * (d + 1) + 1 ≤ E := by
      have h1 : E = 50 * (d + 1) * ((4 * k + 10) + k + 10) := by
        rw [hE]
        unfold seedB
        rw [show 100 * (d + 1) * ((4 * k + 10) + k + 10)
          = 2 * (50 * (d + 1) * ((4 * k + 10) + k + 10)) by ring,
          Nat.mul_div_cancel_left _ two_pos]
      have h2 : (k + 3) * (d + 1) + 2 ≤ 5 * (d + 1) * (k + 3) := by
        nlinarith [Nat.zero_le (k * d), hd]
      have h3 : 5 * (d + 1) * (k + 3) ≤ 50 * (d + 1) * ((4 * k + 10) + k + 10) := by
        refine Nat.mul_le_mul (by omega) (by omega)
      omega
    have hTlow : x ^ E ≤ (T : ℝ) := Nat.le_ceil _
    have hT2 : 2 ≤ T := by
      have h1 : (2 : ℝ) ≤ x ^ E := hx2.trans (le_self_pow₀ hx1 (by omega))
      exact_mod_cast h1.trans hTlow
    have hhalf : x ^ E / 4 ≤ ((T / 2 : ℕ) : ℝ) := by
      have h1 : T ≤ 4 * (T / 2) := by omega
      have h2 : (T : ℝ) ≤ 4 * ((T / 2 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    refine le_trans ?_ (mul_le_mul hp2 hhalf (by positivity) (h0 z))
    have h1 : x ^ (1 + (k + 3) * (d + 1)) * x ≤ x ^ E := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hx1 hEval
    have h2 : x ≤ (x ^ (1 + (k + 3) * (d + 1)))⁻¹ * x ^ E := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
      exact h1
    calc c * x ≤ c * ((x ^ (1 + (k + 3) * (d + 1)))⁻¹ * x ^ E) :=
          mul_le_mul_of_nonneg_left h2 hc0.le
      _ = _ := by
          rw [hc]
          ring
  -- the number of open sites
  have hFle : μ.real F ≤ Real.exp (-(1 / 8) * x) := by
    refine (few_open ha0 haα.2 s).trans (Real.exp_le_exp.2 ?_)
    have h1 : x ≤ a * (m : ℝ) ^ d := by
      have h2 : (x ^ (k + 1))⁻¹ ≤ a := by
        rw [← inv_pow, ← hεx]
        exact haα.1
      have h3 : x ^ (k + 3) ≤ (m : ℝ) ^ d :=
        hmlow.trans (le_self_pow₀ hm1 (by omega))
      refine le_trans ?_ (mul_le_mul h2 h3 (by positivity) ha0)
      rw [pow_add x k 3, pow_add x k 1, pow_one, mul_inv]
      have h4 : (x ^ k)⁻¹ * x⁻¹ * (x ^ k * x ^ 3) = x ^ 2 := by
        have : x ^ k ≠ 0 := (pow_pos hx0 k).ne'
        field_simp
      rw [h4]
      exact le_self_pow₀ hx1 two_ne_zero
    rw [hscard]
    linarith
  have hPcard : (P.card : ℝ) ≤ 2 ^ (2 * d) * x ^ M := by
    have h1 : (P.card : ℝ) ≤ ((m : ℝ) ^ d) ^ 2 := by
      have := Finset.card_filter_le (s ×ˢ s) fun p => p.2 ≠ p.1
      rw [Finset.card_product, ← sq] at this
      rw [← hscard]
      exact_mod_cast this
    refine h1.trans ?_
    rw [← pow_mul, mul_comm d 2, hM, pow_mul x, ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmupp _
  have hmain : failProb d k α a 0 ≤ μ.real F + ∑ p ∈ P, ν.real (G p) := by
    have hcl : coarseLaw d α a = μ.prod ν := rfl
    unfold failProb
    rw [← hm, ← hT, hcl]
    refine (measureReal_mono hsub).trans ?_
    rw [measureReal_prod_prod, probReal_univ, mul_one]
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [measureReal_prod_prod, probReal_univ, mul_one]
    · refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [measureReal_prod_prod, probReal_univ, one_mul]
  have hsumP : ∑ p ∈ P, ν.real (G p) ≤ 2 ^ (2 * d) * x ^ M * Real.exp (-c * x) := by
    refine (Finset.sum_le_card_nsmul _ _ _ hpairs).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hPcard (Real.exp_pos _).le
  have hfin := hX₀ x ((le_max_left _ _).trans hxX)
  rw [hεx, inv_pow, ← one_div, le_div_iff₀ (pow_pos hx0 R)]
  refine le_trans (mul_le_mul_of_nonneg_right (hmain.trans (add_le_add hFle hsumP))
    (pow_nonneg hx0.le R)) (le_trans (le_of_eq ?_) hfin)
  rw [pow_add x M R]
  ring

end StageB
end ArwLongrange
