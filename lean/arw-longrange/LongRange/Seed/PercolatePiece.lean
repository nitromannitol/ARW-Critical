/-
The coarse graph percolates: all nested cubes at the origin are successful, l.169-175.
-/
import LongRange.StageBSeed
import LongRange.StepLaw
import LongRange.MarkLaws
import LongRange.WalkMassPiece

open MeasureTheory ArwMonotonicity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

namespace Percolate

variable {d : ℕ}

/-- A successful cube at `0` holds the selected set of its first child. -/
lemma sel_mono (m T : ℕ) (A : ℝ) (ω : Coarse d) (b : ℕ → Site d → Bool) (n : ℕ)
    (S W S' W' : Finset (Site d)) (h : cubeData m T A ω b n 0 = some (S, W))
    (h' : cubeData m T A ω b (n + 1) 0 = some (S', W')) : S ⊆ S' := by
  classical
  rw [cubeData] at h'
  dsimp only at h'
  split_ifs at h' with hc
  all_goals simp only [Option.some.injEq, Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  have h0 : (0 : Site d) + ((8 ^ n * m : ℕ) : ℤ) •
      (fun i => (((0 : Fin d → Fin 8) i : ℕ) : ℤ)) = 0 := by
    funext i
    simp
  intro v hv
  refine Finset.mem_biUnion.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · rw [h0, h]
    rfl
  · rw [h0, h]
    exact hv

/-- If `0` is open and every nested cube at `0` is successful, `0` has an infinite cluster. -/
lemma reach (hd : 1 ≤ d) (hC : ConnectPiece) (m T : ℕ) (hm : 1 ≤ m) (A : ℝ) (hA : 0 < A)
    (ω : Coarse d) (b : ℕ → Site d → Bool) (h0 : ω.1 0 = true)
    (hs : ∀ n, cubeData m T A ω b n 0 ≠ none) : ω ∈ coarseReach T := by
  classical
  have hs' : ∀ n, ∃ p, cubeData m T A ω b n 0 = some p := fun n =>
    Option.ne_none_iff_exists'.1 (hs n)
  choose p hp using hs'
  have hbase : (0 : Site d) ∈ (p 0).1 := by
    have h := hp 0
    rw [cubeData] at h
    split_ifs at h with hc
    all_goals simp only [Option.some.injEq] at h
    rw [← h]
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_, h0⟩
    simp only [Pi.zero_apply, zero_add]
    exact ⟨le_refl _, by exact_mod_cast hm⟩
  have hmem : ∀ n, (0 : Site d) ∈ (p n).1 := by
    intro n
    induction n with
    | zero => exact hbase
    | succ n ih => exact sel_mono m T A ω b n _ _ _ _ (hp n) (hp (n + 1)) ih
  refine ⟨h0, fun hfin => ?_⟩
  have h7 : (7 : ℝ) ≤ (8 : ℝ) ^ d - 1 := by
    have : (8 : ℝ) ^ 1 ≤ 8 ^ d := pow_le_pow_right₀ (by norm_num) hd
    linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((hfin.toFinset.card : ℝ) / A)
    (by norm_num : (1 : ℝ) < 7)
  obtain ⟨_, _, _, hcard, _, hcon⟩ :=
    hC d hd m T A hA.le ω b n 0 (p n).1 (p n).2 (hp n)
  have hsub : (p n).1 ⊆ hfin.toFinset := fun v hv =>
    hfin.mem_toFinset.2 (hcon 0 (hmem n) v hv)
  have h1 : A * 7 ^ n ≤ (hfin.toFinset.card : ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h7 n) hA.le).trans
      (hcard.trans (by exact_mod_cast Finset.card_le_card hsub))
  rw [div_lt_iff₀ hA, mul_comm] at hn
  linarith

/-- The union bound over the levels. -/
lemma union_bound (hd : 1 ≤ d) (hC : ConnectPiece) (α a e : ℝ) (k : ℕ)
    [IsProbabilityMeasure (stepLaw d α)] (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (he : 0 ≤ e)
    (hm : 1 ≤ cubeSide d k α) (hapos : 0 < a)
    (hb : ∀ n, failProb d k α a n ≤ e * (1 / 2) ^ n) :
    a - 2 * e ≤ (coarseLaw d α a).real (coarseReach (seedEmit d k α)) := by
  have : IsProbabilityMeasure (coin a) := Short.MarkLaws.coin_prob ha0 ha1
  have : IsProbabilityMeasure (coin (1 / 2)) :=
    Short.MarkLaws.coin_prob (by norm_num) (by norm_num)
  have : IsProbabilityMeasure (coarseLaw d α a) := by
    unfold coarseLaw
    infer_instance
  have : IsProbabilityMeasure (coinsLaw d) := by
    unfold coinsLaw
    infer_instance
  set μ := (coarseLaw d α a).prod (coinsLaw d) with hμ
  set A := a * (cubeSide d k α : ℝ) ^ d / 2 with hAdef
  have hA : 0 < A := by
    have : (0 : ℝ) < cubeSide d k α := by exact_mod_cast hm
    positivity
  set F : ℕ → Set (Coarse d × (ℕ → Site d → Bool)) := fun n =>
    {x | cubeData (cubeSide d k α) (seedEmit d k α) A x.1 x.2 n 0 = none} with hF
  have hsub : {ω : Coarse d | ω.1 0 = true} ×ˢ (Set.univ : Set (ℕ → Site d → Bool)) ⊆
      coarseReach (seedEmit d k α) ×ˢ Set.univ ∪ ⋃ n, F n := by
    rintro x ⟨h0, -⟩
    by_cases h : ∃ n, x ∈ F n
    · exact Or.inr (Set.mem_iUnion.2 h)
    · exact Or.inl ⟨reach hd hC _ _ hm A hA x.1 x.2 h0 fun n hn => h ⟨n, hn⟩, Set.mem_univ _⟩
  have hU : μ.real (⋃ n, F n) ≤ 2 * e := by
    have hg : Summable fun n : ℕ => e * (1 / 2 : ℝ) ^ n := summable_geometric_two.mul_left e
    have h1 : μ (⋃ n, F n) ≤ ENNReal.ofReal (2 * e) := by
      refine (measure_iUnion_le F).trans ?_
      refine (ENNReal.tsum_le_tsum (g := fun n => ENNReal.ofReal (e * (1 / 2) ^ n))
        fun n => ?_).trans_eq ?_
      · rw [← ofReal_measureReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal (hb n)
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hg, tsum_mul_left,
          tsum_geometric_two, mul_comm]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  have hE : μ.real ({ω : Coarse d | ω.1 0 = true} ×ˢ Set.univ) = a := by
    have h1 : {ω : Coarse d | ω.1 0 = true} =
        ((fun f : Site d → Bool => f 0) ⁻¹' {true}) ×ˢ Set.univ := by
      ext ω
      simp
    rw [hμ, measureReal_prod_prod, probReal_univ, mul_one, h1, coarseLaw,
      measureReal_prod_prod, probReal_univ, mul_one,
      (measurePreserving_eval_infinitePi (fun _ : Site d => coin a) 0).measureReal_preimage
        (MeasurableSet.singleton _).nullMeasurableSet]
    simp [measureReal_def, coin, ha0]
  have h := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  rw [hE, hμ, measureReal_prod_prod, probReal_univ, mul_one, ← hμ] at h
  linarith

/-- The exponent of the second term of `CubeStep`. -/
lemma exponent (hd : 1 ≤ d) (k n M : ℕ) (α t m A : ℝ) (hα0 : 0 < α) (hα4 : α ≤ 1 / 4)
    (ht1 : 1 ≤ t) (hm1 : 1 ≤ m) (hAlow : t⁻¹ ^ (k + 1) * m ^ d / 2 ≤ A)
    (hM : t ^ (2 * k + 5) ≤ (M : ℝ)) :
    1 / (4 * 8 ^ (d + 1)) * t ^ 2 * (1 + n / 48) ≤ (M : ℝ) * t⁻¹ * A ^ 2 *
      ((((8 : ℝ) ^ d - 1) ^ 2) / 3) ^ n / ((8 : ℝ) ^ (n + 1) * m) ^ ((d : ℝ) + α) := by
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht1
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le one_pos hm1
  have hD8 : (8 : ℝ) ≤ 8 ^ d := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hd
  have hdα : (0 : ℝ) ≤ d + α := add_nonneg (Nat.cast_nonneg _) hα0.le
  have hsplit : ((8 : ℝ) ^ (n + 1) * m) ^ ((d : ℝ) + α) =
      ((8 : ℝ) ^ ((d : ℝ) + α)) ^ n * (8 : ℝ) ^ ((d : ℝ) + α) * m ^ ((d : ℝ) + α) := by
    rw [Real.mul_rpow (by positivity) hm0.le, ← Real.rpow_natCast (8 : ℝ) (n + 1),
      ← Real.rpow_mul (by norm_num), mul_comm ((n + 1 : ℕ) : ℝ), Real.rpow_mul (by norm_num),
      Real.rpow_natCast, pow_succ]
  have hPle : (8 : ℝ) ^ ((d : ℝ) + α) ≤ 8 ^ (d + 1) := by
    rw [← Real.rpow_natCast (8 : ℝ) (d + 1)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    linarith
  have hP2 : (8 : ℝ) ^ ((d : ℝ) + α) ≤ 2 * 8 ^ d := by
    have h14 : (8 : ℝ) ^ α ≤ 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hα4).trans ?_
      have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [← h16]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, mul_comm 2]
    exact mul_le_mul_of_nonneg_left h14 (by positivity)
  have hQle : m ^ ((d : ℝ) + α) ≤ m ^ (2 * d) := by
    rw [← Real.rpow_natCast m (2 * d)]
    refine Real.rpow_le_rpow_of_exponent_le hm1 ?_
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    push_cast
    linarith
  set P := (8 : ℝ) ^ ((d : ℝ) + α) with hP
  set Q := m ^ ((d : ℝ) + α) with hQ
  set D := (8 : ℝ) ^ d with hD
  have hP0 : 0 < P := by positivity
  have hQ0 : 0 < Q := by positivity
  have hρ : 1 + (n : ℝ) / 48 ≤ (((D - 1) ^ 2) / 3 / P) ^ n := by
    have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 48) n
    rw [mul_one_div] at h
    refine h.trans (pow_le_pow_left₀ (by norm_num) ?_ n)
    rw [le_div_iff₀ hP0]
    nlinarith
  have hA2 : t⁻¹ ^ (2 * k + 2) / 4 ≤ A ^ 2 / Q := by
    rw [le_div_iff₀ hQ0]
    refine le_trans (mul_le_mul_of_nonneg_left hQle (by positivity)) ?_
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hAlow 2)
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, show (k + 1) * 2 = 2 * k + 2 by ring,
      mul_comm d 2]
    ring
  have h0 : 1 / (4 * 8 ^ (d + 1)) * t ^ 2 ≤ (M : ℝ) * t⁻¹ * (A ^ 2 / Q) / P := by
    rw [le_div_iff₀ hP0]
    refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_right hM (inv_nonneg.2 htpos.le)) hA2
      (by positivity) (by positivity))
    have h1 : t ^ (2 * k + 5) * t⁻¹ * (t⁻¹ ^ (2 * k + 2) / 4) = t ^ 2 / 4 := by
      have h2 : t ^ (2 * k + 2) * t⁻¹ ^ (2 * k + 2) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ htpos.ne', one_pow]
      have h3 : t * t⁻¹ = 1 := mul_inv_cancel₀ htpos.ne'
      rw [show 2 * k + 5 = (2 * k + 2) + 1 + 2 by ring, pow_add, pow_add, pow_one]
      linear_combination (t ^ 2 / 4 * (t * t⁻¹)) * h2 + (t ^ 2 / 4) * h3
    rw [h1]
    refine le_trans (mul_le_mul_of_nonneg_left hPle (by positivity)) (le_of_eq ?_)
    field_simp
  refine le_trans (mul_le_mul h0 hρ (by positivity) (by positivity)) (le_of_eq ?_)
  rw [hsplit, div_pow (((D - 1) ^ 2) / 3)]
  field_simp

/-- An exponential with such an exponent is small, with a geometric factor. -/
lemma exp_small (k n : ℕ) (c C κ t e Z : ℝ) (hc : 0 < c) (hC : 0 < C) (hκ : 0 < κ)
    (ht1 : 1 ≤ t) (he : e * t ^ (k + 1) = 1) (he0 : 0 < e) (htβ : 48 / (c * κ) ≤ t)
    (htC : t ^ (k + 1) * Real.exp (-(c * κ) * t) ≤ 1 / (8 * C))
    (hZ : κ * t ^ 2 * (1 + n / 48) ≤ Z) :
    C * Real.exp (-(c * Z)) ≤ e / 8 * (1 / 2) ^ n := by
  set β := c * κ with hβ
  have hβ0 : 0 < β := mul_pos hc hκ
  have h1 : Real.exp (-(c * Z)) ≤
      Real.exp (-(β * t ^ 2)) * Real.exp (-(β * t ^ 2 / 48)) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hZ hc.le
    rw [hβ]
    linear_combination this
  have htt : t ≤ t ^ 2 := le_self_pow₀ ht1 two_ne_zero
  have h2 : Real.exp (-(β * t ^ 2 / 48)) ≤ 1 / 2 := by
    have h3 : 1 ≤ β * t ^ 2 / 48 := by
      rw [le_div_iff₀ (by norm_num), one_mul]
      rw [div_le_iff₀ hβ0, mul_comm] at htβ
      exact htβ.trans (mul_le_mul_of_nonneg_left htt hβ0.le)
    refine (Real.exp_le_exp.2 (neg_le_neg h3)).trans ?_
    exact le_of_lt (Real.exp_neg_one_lt_d9.trans (by norm_num))
  have h3 : C * Real.exp (-(β * t ^ 2)) ≤ e / 8 := by
    have h4 : Real.exp (-(β * t ^ 2)) ≤ Real.exp (-β * t) := by
      rw [Real.exp_le_exp, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left htt hβ0.le)
    have h6 := mul_le_mul_of_nonneg_left htC (mul_nonneg he0.le hC.le)
    have h7 : e * C * (t ^ (k + 1) * Real.exp (-β * t)) = C * Real.exp (-β * t) := by
      linear_combination (C * Real.exp (-β * t)) * he
    have h8 : e * C * (1 / (8 * C)) = e / 8 := by
      field_simp
    rw [h7, h8] at h6
    exact (mul_le_mul_of_nonneg_left h4 hC.le).trans h6
  calc C * Real.exp (-(c * Z))
      ≤ C * (Real.exp (-(β * t ^ 2)) * Real.exp (-(β * t ^ 2 / 48)) ^ n) :=
        mul_le_mul_of_nonneg_left h1 hC.le
    _ = C * Real.exp (-(β * t ^ 2)) * Real.exp (-(β * t ^ 2 / 48)) ^ n := by ring
    _ ≤ e / 8 * (1 / 2) ^ n :=
        mul_le_mul h3 (pow_le_pow_left₀ (Real.exp_pos _).le h2 n) (by positivity)
          (by positivity)

end Percolate

open Percolate in
/-- **The coarse graph percolates.** -/
theorem PercolatePiece_holds : PercolatePiece := by
  intro hC hB hS d hd k hk η hη
  obtain ⟨αb, hαb, hbase⟩ := hB d hd k hk (k + 1)
  obtain ⟨c, C, αs, hc, hC0, hαs, hstep⟩ := hS d hd k hk
  obtain ⟨c₀, C₀, hc₀, _, hW⟩ := (WalkMassPiece_holds d hd).2
  set D : ℝ := (8 : ℝ) ^ d with hD
  have hD8 : (8 : ℝ) ≤ D := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hd
  set κ : ℝ := 1 / (4 * 8 ^ (d + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  set β := c * κ with hβ
  have hβ0 : 0 < β := mul_pos hc hκ0
  have hI : ∀ᶠ α in 𝓝[>] (0 : ℝ), α ∈ Set.Ioc (0 : ℝ) (1 / 4) := Ioc_mem_nhdsGT (by norm_num)
  have heps : Tendsto (eps d) (𝓝[>] 0) (𝓝[>] 0) := by
    have h1 : ∀ C : ℝ, Tendsto (fun α : ℝ => C * α) (𝓝[>] 0) (𝓝 0) := fun C => by
      have hid : Tendsto (fun α : ℝ => α) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using hid.const_mul C
    refine tendsto_nhdsWithin_iff.2
      ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' (h1 c₀) (h1 C₀) ?_ ?_, ?_⟩
    · filter_upwards [hI] with α h using (hW α h).1
    · filter_upwards [hI] with α h using (hW α h).2.1
    · filter_upwards [hI] with α h using lt_of_lt_of_le (mul_pos hc₀ h.1) (hW α h).1
  have hinv : Tendsto (fun α => (eps d α)⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.comp heps
  -- the conditions on `t = 1 / ε`
  have ht : ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧ 2 / η ≤ t ∧ 2 * D ≤ t ∧ 48 / β ≤ t ∧
      t ^ (k + 1) * Real.exp (-β * t) ≤ 1 / (8 * C) := by
    have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k + 1 : ℕ) : ℝ) β hβ0
    simp only [Real.rpow_natCast] at hlim
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 / η),
      eventually_ge_atTop (2 * D), eventually_ge_atTop (48 / β),
      hlim.eventually_le_const (by positivity : (0 : ℝ) < 1 / (8 * C))] with t h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), α ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧ α ≤ αb ∧ α ≤ αs ∧
      1 ≤ (eps d α)⁻¹ ∧ 2 / η ≤ (eps d α)⁻¹ ∧ 2 * D ≤ (eps d α)⁻¹ ∧ 48 / β ≤ (eps d α)⁻¹ ∧
      (eps d α)⁻¹ ^ (k + 1) * Real.exp (-β * (eps d α)⁻¹) ≤ 1 / (8 * C) := by
    filter_upwards [hI, Ioc_mem_nhdsGT hαb, Ioc_mem_nhdsGT hαs, hinv.eventually ht] with α h1
      h2 h3 h4
    exact ⟨h1, h2.2, h3.2, h4⟩
  obtain ⟨α₀, hα₀, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  refine ⟨α₀, hα₀, fun α hα a ha => ?_⟩
  obtain ⟨hα4, hαb', hαs', ht1, htη, htD, htβ, htC⟩ := hsmall hα
  set t := (eps d α)⁻¹ with htdef
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht1
  have he : eps d α = t⁻¹ := by rw [htdef, inv_inv]
  have hepos : 0 < eps d α := he ▸ inv_pos.2 htpos
  have : IsProbabilityMeasure (stepLaw d α) :=
    Short.StepLawFacts.prob α (fun y => ((hW α hα4).2.2.1 y).1) (hW α hα4).2.2.2
  have ha0 : 0 < a := lt_of_lt_of_le (pow_pos hepos _) ha.1
  -- the side of the smallest cube
  set m := cubeSide d k α with hmdef
  have hmlow : t ^ (k + 3) ≤ (m : ℝ) := Nat.le_ceil _
  have hmup : (m : ℝ) ≤ 2 * t ^ (k + 3) := by
    have h1 : (1 : ℝ) ≤ t ^ (k + 3) := one_le_pow₀ ht1
    have h2 : (m : ℝ) < t ^ (k + 3) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hm1 : (1 : ℝ) ≤ m := (one_le_pow₀ ht1).trans hmlow
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le one_pos hm1
  set A := a * (m : ℝ) ^ d / 2 with hAdef
  have hA0 : 0 < A := by positivity
  have hAlow : (eps d α) ^ (k + 1) * (m : ℝ) ^ d / 2 ≤ A := by
    rw [hAdef]
    gcongr
    exact ha.1
  have ht2 : t ^ 2 / 2 ≤ A := by
    refine le_trans ?_ hAlow
    have h1 : t ^ (k + 3) ≤ (m : ℝ) ^ d := hmlow.trans (le_self_pow₀ hm1 (by omega))
    have h2 : (eps d α) ^ (k + 1) * t ^ (k + 3) = t ^ 2 := by
      rw [he, show k + 3 = (k + 1) + 2 by ring, pow_add t (k + 1) 2, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ htpos.ne', one_pow, one_mul]
    rw [← h2]
    gcongr
  have hκhalf : κ ≤ 1 / 2 := by
    rw [hκ]
    gcongr
    have : (1 : ℝ) ≤ 8 ^ (d + 1) := one_le_pow₀ (by norm_num)
    linarith
  -- the two exponents
  have hX : ∀ n : ℕ, κ * t ^ 2 * (1 + n / 48) ≤ A * ((D - 1) / 3) ^ n := by
    intro n
    have h1 : 1 + (n : ℝ) / 48 ≤ ((D - 1) / 3) ^ n := by
      have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 48) n
      rw [mul_one_div] at h
      exact h.trans (pow_le_pow_left₀ (by norm_num) (by linarith) n)
    refine mul_le_mul ?_ h1 (by positivity) hA0.le
    refine le_trans ?_ ht2
    refine le_trans (mul_le_mul_of_nonneg_right hκhalf (sq_nonneg t)) (le_of_eq (by ring))
  have hM : t ^ (2 * k + 5) ≤ (seedEmit d k α : ℝ) := by
    refine le_trans (pow_le_pow_right₀ ht1 ?_) (Nat.le_ceil _)
    rw [Nat.le_div_iff_mul_le two_pos]
    unfold seedB
    exact le_trans (by omega : (2 * k + 5) * 2 ≤ 100 * 1 * ((4 * k + 10) + k + 10))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  have hY : ∀ n : ℕ, κ * t ^ 2 * (1 + n / 48) ≤ (seedEmit d k α : ℝ) * eps d α * A ^ 2 *
      (((D - 1) ^ 2) / 3) ^ n / ((8 : ℝ) ^ (n + 1) * m) ^ ((d : ℝ) + α) := by
    intro n
    rw [he] at hAlow ⊢
    exact exponent hd k n _ α t m A hα4.1 hα4.2 ht1 hm1 hAlow hM
  -- every exponential term is small
  set e := eps d α ^ (k + 1) with hedef
  have he0 : 0 < e := pow_pos hepos _
  have het : e * t ^ (k + 1) = 1 := by
    rw [hedef, he, ← mul_pow, inv_mul_cancel₀ htpos.ne', one_pow]
  have hexp : ∀ (n : ℕ) (Z : ℝ), κ * t ^ 2 * (1 + n / 48) ≤ Z →
      C * Real.exp (-(c * Z)) ≤ e / 8 * (1 / 2) ^ n := fun n Z hZ =>
    exp_small k n c C κ t e Z hc hC0 hκ0 ht1 het he0 htβ htC hZ
  have hDe : D ^ 2 * e ≤ 1 / 4 := by
    have h1 : e ≤ t⁻¹ ^ 2 := by
      rw [hedef, he]
      exact pow_le_pow_of_le_one (inv_nonneg.2 htpos.le) (inv_le_one_of_one_le₀ ht1) (by omega)
    have h2 : D * t⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ htpos]
      linarith
    calc D ^ 2 * e ≤ D ^ 2 * t⁻¹ ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (D * t⁻¹) ^ 2 := by ring
      _ ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = 1 / 4 := by norm_num
  have hb : ∀ n, failProb d k α a n ≤ e * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simpa [hedef] using hbase α ⟨hα4.1, hαb'⟩ a ha
    | succ n ih =>
      refine (hstep α ⟨hα4.1, hαs'⟩ a ha n).trans ?_
      have hfp : 0 ≤ failProb d k α a n := measureReal_nonneg
      have hq : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      have hq1 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h1 : D ^ 2 * failProb d k α a n ^ 2 ≤ e / 4 * (1 / 2) ^ n := by
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hfp ih 2) (sq_nonneg _)).trans ?_
        have h2 : D ^ 2 * (e * (1 / 2) ^ n) ^ 2 =
            (D ^ 2 * e) * (e * (1 / 2) ^ n) * (1 / 2) ^ n := by ring
        rw [h2]
        refine (mul_le_mul (mul_le_mul_of_nonneg_right hDe (mul_nonneg he0.le hq)) hq1 hq
          (by positivity)).trans (le_of_eq (by ring))
      have h2 := hexp n _ (hX n)
      have h3 := hexp n _ (hY n)
      rw [show c * A * ((D - 1) / 3) ^ n = c * (A * ((D - 1) / 3) ^ n) by ring,
        show c * (seedEmit d k α : ℝ) * eps d α * A ^ 2 * ((D - 1) ^ 2 / 3) ^ n /
            ((8 : ℝ) ^ (n + 1) * m) ^ ((d : ℝ) + α) =
          c * ((seedEmit d k α : ℝ) * eps d α * A ^ 2 * ((D - 1) ^ 2 / 3) ^ n /
            ((8 : ℝ) ^ (n + 1) * m) ^ ((d : ℝ) + α)) by ring, pow_succ (1 / 2 : ℝ) n]
      linarith
  have hfin := union_bound hd hC α a e k ha0.le ha.2 he0.le (by exact_mod_cast hm1) ha0 hb
  refine le_trans ?_ hfin
  have h2e : 2 * eps d α ≤ η := by
    rw [he, ← div_eq_mul_inv, div_le_iff₀ htpos]
    rw [div_le_iff₀ hη, mul_comm] at htη
    exact htη
  have := mul_le_mul_of_nonneg_right h2e (pow_nonneg hepos.le k)
  rw [hedef, pow_succ']
  linarith

end StageB
end ArwLongrange
