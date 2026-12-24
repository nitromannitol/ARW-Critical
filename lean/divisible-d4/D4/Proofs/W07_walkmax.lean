-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
W07 (eq:curvecross and eq:walkmax, l.650-664): the walk meets few cubes, so summing
eq:cube (W06) over the cubes it meets and over `k ≤ ⌊n⌋` gives an exponential bound.
The number of cubes of side `ℓ` met in `ℓ²` steps has bounded mean by the maximal
displacement bound.  S08 gives `V(N) → ∞`.
-/
import D4.Pieces.Scales
import D4.Pieces.Walk
import Sandpile.External.MaxDisplacementProved
import LatticeProb.Prob.ErgodicTheorems.ZeroOne

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

private theorem W07_walkmax_stepProb : IsProbabilityMeasure (Sandpile.stepLaw 4) := by
  constructor
  simp only [Sandpile.stepLaw, LatticeProb.instructionLaw, Measure.smul_apply,
    Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_add, Pi.add_apply, measure_univ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  have h8 : (((4 : ℕ) : ℝ≥0∞) * (1 + 1)) = 2 * ((4 : ℕ) : ℝ≥0∞) := by
    norm_num
  rw [h8]
  exact ENNReal.inv_mul_cancel (by norm_num)
    (ENNReal.mul_ne_top (by norm_num) (by norm_num))

private theorem W07_walkmax_measurable (x : Z4) :
    Measurable (Sandpile.walkPath (d := 4) x) := by
  refine measurable_pi_iff.2 fun k => ?_
  unfold Sandpile.walkPath
  exact (Finset.measurable_sum _ fun j _ => measurable_pi_apply j).const_add x

private theorem W07_walkmax_summable (c : ℝ) (hc : 0 < c) :
    Summable fun z : ℕ => ((2 * (z : ℝ) + 3) ^ 4) * Real.exp (-c * (z : ℝ) ^ 2) := by
  have h := (summable_nat_add_iff 2).2 (Real.summable_pow_mul_exp_neg_nat_mul 4 hc)
  refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_)
    (h.mul_left (16 * Real.exp (c * 2)))
  have h1 : (2 * (z : ℝ) + 3) ^ 4 ≤ (2 * ((z : ℝ) + 2)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  have hz : (z : ℝ) ≤ (z : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero z
  have h2 : Real.exp (-c * (z : ℝ) ^ 2) ≤
      Real.exp (c * 2) * Real.exp (-c * ((z + 2 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hz hc.le]
  calc (2 * (z : ℝ) + 3) ^ 4 * Real.exp (-c * (z : ℝ) ^ 2)
      ≤ (2 * ((z : ℝ) + 2)) ^ 4 * (Real.exp (c * 2) * Real.exp (-c * ((z + 2 : ℕ) : ℝ))) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = 16 * Real.exp (c * 2) *
          (((z + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-c * ((z + 2 : ℕ) : ℝ))) := by
        push_cast; ring

/-- The index of the cube of side `ℓ` that holds `x`. -/
private def W07_walkmax_idx (ℓ : ℕ) (x : Z4) : Z4 := fun i => x i / (ℓ : ℤ)

private theorem W07_walkmax_idx_box (ℓ : ℕ) (hℓ : 0 < ℓ) (q x : Z4) (hx : x ∈ boxAt ℓ q) :
    W07_walkmax_idx ℓ x = q := by
  funext i
  have h0 : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  obtain ⟨h1, h2⟩ := hx i
  have ha : q i ≤ x i / (ℓ : ℤ) :=
    (Int.le_ediv_iff_mul_le h0).2 (by linarith [mul_comm (ℓ : ℤ) (q i)])
  have hb : x i / (ℓ : ℤ) < q i + 1 :=
    (Int.ediv_lt_iff_lt_mul h0).2 (by linarith [mul_comm (ℓ : ℤ) (q i)])
  exact le_antisymm (Int.lt_add_one_iff.1 hb) ha

private theorem W07_walkmax_coord (y : Z4) (i : Fin 4) :
    |((y i : ℤ) : ℝ)| ≤ Sandpile.External.latticeDist y 0 := by
  unfold Sandpile.External.latticeDist
  refine Real.abs_le_sqrt ?_
  have h := Finset.single_le_sum (f := fun j : Fin 4 => (((y j - (0 : Z4) j : ℤ)) : ℝ) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  simpa using h

/-- The bound for the number of cubes met, as a function of the increments. -/
private noncomputable def W07_walkmax_G (ℓ L : ℕ) (η : ℕ → Z4) : ℝ≥0∞ :=
  ∑' z : ℕ, ((2 * z + 3 : ℕ) : ℝ≥0∞) ^ 4 *
    {η : ℕ → Z4 | ∃ j ≤ L, (z : ℝ) * ℓ ≤
      Sandpile.External.latticeDist (Sandpile.walkPath 0 η j) 0}.indicator 1 η

private theorem W07_walkmax_set (L : ℕ) (r : ℝ) :
    MeasurableSet {X : ℕ → Z4 | ∃ j ≤ L, r ≤ Sandpile.External.latticeDist (X j) 0} := by
  have h : {X : ℕ → Z4 | ∃ j ≤ L, r ≤ Sandpile.External.latticeDist (X j) 0} =
      ⋃ j, ⋃ (_ : j ≤ L), (fun X : ℕ → Z4 => X j) ⁻¹'
        {y | r ≤ Sandpile.External.latticeDist y 0} := by
    ext X; simp
  rw [h]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    measurable_pi_apply j (Set.to_countable _).measurableSet

private theorem W07_walkmax_Gmeas (ℓ L : ℕ) : Measurable (W07_walkmax_G ℓ L) := by
  unfold W07_walkmax_G
  refine Measurable.tsum fun z => ?_
  exact ((measurable_one.indicator
    (W07_walkmax_measurable 0 (W07_walkmax_set L ((z : ℝ) * ℓ)))).const_mul _)

/-- The mean of the bound over the walk, for `ℓ²` steps. -/
private theorem W07_walkmax_mean : ∃ K : ℝ, 0 ≤ K ∧ ∀ ℓ : ℕ, 1 ≤ ℓ →
    ∫⁻ η, W07_walkmax_G ℓ (ℓ ^ 2) η ∂(Measure.infinitePi fun _ : ℕ => Sandpile.stepLaw 4) ≤
      ENNReal.ofReal K := by
  obtain ⟨C, c, hC, hc, hmax⟩ := Sandpile.External.maxDisplacement 4 (by norm_num)
  have := W07_walkmax_stepProb
  set f : ℕ → ℝ := fun z => max C 1 * (((2 * (z : ℝ) + 3) ^ 4) * Real.exp (-c * (z : ℝ) ^ 2))
    with hf
  have hfs : Summable f := (W07_walkmax_summable c hc).mul_left _
  have hf0 : ∀ z, 0 ≤ f z := fun z =>
    mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (by positivity)
  refine ⟨∑' z, f z, tsum_nonneg hf0, fun ℓ hℓ => ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg hf0 hfs]
  set ν := Measure.infinitePi fun _ : ℕ => Sandpile.stepLaw 4 with hν
  have hν1 : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hS : ∀ z : ℕ, MeasurableSet {η : ℕ → Z4 | ∃ j ≤ ℓ ^ 2, (z : ℝ) * ℓ ≤
      Sandpile.External.latticeDist (Sandpile.walkPath 0 η j) 0} := fun z =>
    W07_walkmax_measurable 0 (W07_walkmax_set (ℓ ^ 2) ((z : ℝ) * ℓ))
  unfold W07_walkmax_G
  rw [lintegral_tsum fun z => (measurable_one.indicator (hS z) |>.const_mul _).aemeasurable]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [lintegral_const_mul _ (measurable_one.indicator (hS z)), lintegral_indicator_one (hS z)]
  have hP : ν {η : ℕ → Z4 | ∃ j ≤ ℓ ^ 2, (z : ℝ) * ℓ ≤
      Sandpile.External.latticeDist (Sandpile.walkPath 0 η j) 0} ≤
      ENNReal.ofReal (max C 1 * Real.exp (-c * (z : ℝ) ^ 2)) := by
    rcases Nat.eq_zero_or_pos z with hz | hz
    · refine prob_le_one.trans ?_
      rw [hz]
      simp
    · have hmap : Sandpile.walkLaw 4 0 = ν.map (Sandpile.walkPath 0) := rfl
      have h := hmax (ℓ ^ 2) ((z : ℝ) * ℓ) (Nat.one_le_pow _ _ hℓ)
        (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hz.ne' (by omega))) 0
      rw [hmap, Measure.map_apply (W07_walkmax_measurable 0)
        (W07_walkmax_set (ℓ ^ 2) ((z : ℝ) * ℓ))] at h
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (show ℓ ≠ 0 by omega)
      have he : -c * ((z : ℝ) * ℓ) ^ 2 / ((ℓ ^ 2 : ℕ) : ℝ) = -c * (z : ℝ) ^ 2 := by
        push_cast
        field_simp
      rw [he]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  refine (mul_le_mul_right hP _).trans (le_of_eq ?_)
  have hn : ((2 * z + 3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * (z : ℝ) + 3) := by
    rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  rw [hn, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [hf]
  ring

/-- The cubes met in one block of `L + 1` times are at most `G` of the later increments. -/
private theorem W07_walkmax_block (ℓ L m : ℕ) (hℓ : 1 ≤ ℓ) (x0 : Z4) (ξ : ℕ → Z4) :
    ((((Finset.range (L + 1)).image fun j =>
        W07_walkmax_idx ℓ (Sandpile.walkPath x0 ξ (m + j))).card : ℕ) : ℝ≥0∞) ≤
      W07_walkmax_G ℓ L (fun k => ξ (m + k)) := by
  classical
  set η : ℕ → Z4 := fun k => ξ (m + k) with hη
  set Y : Z4 := Sandpile.walkPath x0 ξ m with hY
  have hsplit : ∀ j, Sandpile.walkPath x0 ξ (m + j) = Y + Sandpile.walkPath 0 η j := by
    intro j
    simp only [hY, hη, Sandpile.walkPath, zero_add]
    rw [Finset.sum_range_add, add_assoc]
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hex : ∃ z : ℕ, ∀ j ≤ L, Sandpile.External.latticeDist (Sandpile.walkPath 0 η j) 0 <
      ((z : ℝ) + 1) * ℓ := by
    set S := ∑ j ∈ Finset.range (L + 1),
      Sandpile.External.latticeDist (Sandpile.walkPath 0 η j) 0 with hS
    obtain ⟨z, hz⟩ := exists_nat_gt S
    refine ⟨z, fun j hj => ?_⟩
    have h1 : Sandpile.External.latticeDist (Sandpile.walkPath 0 η j) 0 ≤ S :=
      Finset.single_le_sum
        (f := fun j => Sandpile.External.latticeDist (Sandpile.walkPath 0 η j) 0)
        (fun i _ => Real.sqrt_nonneg _) (Finset.mem_range.2 (by omega))
    have h2 : (z : ℝ) + 1 ≤ ((z : ℝ) + 1) * ℓ := le_mul_of_one_le_right (by positivity) hℓR
    linarith
  set Z := Nat.find hex with hZ
  have hZspec := Nat.find_spec hex
  have hmem : ∃ j ≤ L, (Z : ℝ) * ℓ ≤
      Sandpile.External.latticeDist (Sandpile.walkPath 0 η j) 0 := by
    rcases Nat.eq_zero_or_pos Z with h0 | h0
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [h0]
      simp only [Nat.cast_zero, zero_mul]
      exact Real.sqrt_nonneg _
    · have h := Nat.find_min hex (show Z - 1 < Nat.find hex by omega)
      push Not at h
      obtain ⟨j, hj, hle⟩ := h
      refine ⟨j, hj, ?_⟩
      have hc : ((Z - 1 : ℕ) : ℝ) + 1 = (Z : ℝ) := by
        rw [Nat.cast_sub h0]; ring
      rwa [hc] at hle
  have hcard : (((Finset.range (L + 1)).image fun j =>
      W07_walkmax_idx ℓ (Sandpile.walkPath x0 ξ (m + j))).card) ≤ (2 * Z + 3) ^ 4 := by
    have hsub : ((Finset.range (L + 1)).image fun j =>
        W07_walkmax_idx ℓ (Sandpile.walkPath x0 ξ (m + j))) ⊆
        Fintype.piFinset fun i => Finset.Icc (Y i / (ℓ : ℤ) - (Z + 1)) (Y i / (ℓ : ℤ) + (Z + 1)) :=
            by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
      have hjL : j ≤ L := by
        have := Finset.mem_range.1 hj
        omega
      refine Fintype.mem_piFinset.2 fun i => ?_
      have h0 : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
      have hD : |((Sandpile.walkPath 0 η j i : ℤ) : ℝ)| < ((Z : ℝ) + 1) * ℓ :=
        (W07_walkmax_coord _ i).trans_lt (hZspec j hjL)
      have hD' : |Sandpile.walkPath 0 η j i| < ((Z : ℤ) + 1) * ℓ := by exact_mod_cast hD
      obtain ⟨hD1, hD2⟩ := abs_lt.1 hD'
      have hW : Sandpile.walkPath x0 ξ (m + j) i = Y i + Sandpile.walkPath 0 η j i := by
        rw [hsplit j]; rfl
      simp only [W07_walkmax_idx, hW, Finset.mem_Icc]
      constructor
      · have h := Int.ediv_le_ediv h0 (show Y i + (-((Z : ℤ) + 1)) * ℓ ≤
          Y i + Sandpile.walkPath 0 η j i by linarith)
        rw [Int.add_mul_ediv_right _ _ h0.ne'] at h
        linarith
      · have h := Int.ediv_le_ediv h0 (show Y i + Sandpile.walkPath 0 η j i ≤
          Y i + ((Z : ℤ) + 1) * ℓ by linarith)
        rw [Int.add_mul_ediv_right _ _ h0.ne'] at h
        linarith
    refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
    rw [Fintype.card_piFinset]
    have h1 : ∀ i : Fin 4, (Finset.Icc (Y i / (ℓ : ℤ) - (Z + 1)) (Y i / (ℓ : ℤ) + (Z + 1))).card =
        2 * Z + 3 := by
      intro i
      rw [Int.card_Icc]
      omega
    rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  refine (Nat.cast_le.2 hcard).trans ?_
  rw [Nat.cast_pow]
  unfold W07_walkmax_G
  refine le_trans ?_ (ENNReal.le_tsum Z)
  have hin : η ∈ {η : ℕ → Z4 | ∃ j ≤ L, (Z : ℝ) * ℓ ≤
      Sandpile.External.latticeDist (Sandpile.walkPath 0 η j) 0} := hmem
  rw [Set.indicator_of_mem hin, Pi.one_apply, mul_one]

/-- The mean number of cubes of side `ℓ` met up to time `M` (l.650-657). -/
private theorem W07_walkmax_cubes : ∃ K : ℝ, 0 ≤ K ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ M : ℕ, ∀ x0 : Z4,
    ∑' q : Z4, Sandpile.walkLaw 4 x0 {X | ∃ i ≤ M, W07_walkmax_idx ℓ (X i) = q} ≤
      ((M / ℓ ^ 2 + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal K := by
  classical
  obtain ⟨K, hK, hmean⟩ := W07_walkmax_mean
  refine ⟨K, hK, fun ℓ hℓ M x0 => ?_⟩
  have := W07_walkmax_stepProb
  set ν := Measure.infinitePi fun _ : ℕ => Sandpile.stepLaw 4 with hν
  set L := ℓ ^ 2 with hL
  set J := M / L + 1 with hJ
  have hL0 : 0 < L := pow_pos (by omega) 2
  have hA : ∀ q : Z4, MeasurableSet {X : ℕ → Z4 | ∃ i ≤ M, W07_walkmax_idx ℓ (X i) = q} := by
    intro q
    have h : {X : ℕ → Z4 | ∃ i ≤ M, W07_walkmax_idx ℓ (X i) = q} =
        ⋃ i, ⋃ (_ : i ≤ M), (fun X : ℕ → Z4 => X i) ⁻¹' {y | W07_walkmax_idx ℓ y = q} := by
      ext X; simp
    rw [h]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      measurable_pi_apply i (Set.to_countable _).measurableSet
  set E : Z4 → Set (ℕ → Z4) := fun q =>
    Sandpile.walkPath x0 ⁻¹' {X | ∃ i ≤ M, W07_walkmax_idx ℓ (X i) = q} with hE
  have hEm : ∀ q, MeasurableSet (E q) := fun q => W07_walkmax_measurable x0 (hA q)
  have hlaw : ∀ q, Sandpile.walkLaw 4 x0 {X | ∃ i ≤ M, W07_walkmax_idx ℓ (X i) = q} =
      ∫⁻ ξ, (E q).indicator 1 ξ ∂ν := by
    intro q
    have hmap : Sandpile.walkLaw 4 x0 = ν.map (Sandpile.walkPath x0) := rfl
    rw [lintegral_indicator_one (hEm q), hmap,
      Measure.map_apply (W07_walkmax_measurable x0) (hA q)]
  rw [tsum_congr hlaw, ← lintegral_tsum fun q => (measurable_one.indicator (hEm q)).aemeasurable]
  have hpt : ∀ ξ : ℕ → Z4, ∑' q : Z4, (E q).indicator 1 ξ ≤
      ∑ m ∈ Finset.range J, W07_walkmax_G ℓ L (fun k => ξ (m * L + k)) := by
    intro ξ
    set F : ℕ → Finset Z4 := fun m => (Finset.range (L + 1)).image fun j =>
      W07_walkmax_idx ℓ (Sandpile.walkPath x0 ξ (m * L + j)) with hF
    set S := (Finset.range J).biUnion F with hS
    have hzero : ∀ q ∉ S, (E q).indicator (1 : (ℕ → Z4) → ℝ≥0∞) ξ = 0 := by
      intro q hq
      refine Set.indicator_of_notMem (fun hmem => hq ?_) _
      obtain ⟨i, hiM, hi⟩ := hmem
      refine Finset.mem_biUnion.2 ⟨i / L, Finset.mem_range.2 ?_, Finset.mem_image.2
        ⟨i % L, Finset.mem_range.2 ?_, ?_⟩⟩
      · have := Nat.div_le_div_right (c := L) hiM
        omega
      · have := Nat.mod_lt i hL0
        omega
      · rw [Nat.div_add_mod' i L]
        exact hi
    rw [tsum_eq_sum hzero]
    calc ∑ q ∈ S, (E q).indicator (1 : (ℕ → Z4) → ℝ≥0∞) ξ
        ≤ ∑ q ∈ S, (1 : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun q _ => ?_
          exact Set.indicator_le_self (E q) (1 : (ℕ → Z4) → ℝ≥0∞) ξ
      _ = (S.card : ℝ≥0∞) := by simp
      _ ≤ ∑ m ∈ Finset.range J, ((F m).card : ℝ≥0∞) := by
          exact_mod_cast Finset.card_biUnion_le (s := Finset.range J) (t := F)
      _ ≤ _ := Finset.sum_le_sum fun m _ => W07_walkmax_block ℓ L (m * L) hℓ x0 ξ
  have hshift : ∀ m : ℕ, MeasurePreserving (fun ξ : ℕ → Z4 => fun k => ξ (m + k)) ν ν := fun m =>
    LatticeProb.measurePreserving_coordShift (fun _ : ℕ => Sandpile.stepLaw 4)
      (add_right_injective m) fun _ => rfl
  refine (lintegral_mono hpt).trans ?_
  have hmeas : ∀ m ∈ Finset.range J,
      Measurable fun ξ : ℕ → Z4 => W07_walkmax_G ℓ L (fun k => ξ (m * L + k)) := fun m _ =>
    (W07_walkmax_Gmeas ℓ L).comp (hshift (m * L)).measurable
  rw [lintegral_finsetSum _ hmeas]
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal K) fun m _ => ?_).trans ?_
  · rw [(hshift (m * L)).lintegral_comp (W07_walkmax_Gmeas ℓ L)]
    exact hmean ℓ hℓ
  · rw [Finset.card_range, nsmul_eq_mul]

/-- The bound for the summand in `k` (l.660-664). -/
private theorem W07_walkmax_term (n a r : ℝ) (k : ℕ) (hn : 1 ≤ n)
    (ha : a = 2 - 3 / 4 * Real.log n / n) (ha1 : 3 / 2 ≤ a) (hk : (k : ℝ) ≤ n)
    (hr0 : 0 ≤ r) (hr : r ≤ n - k) :
    Real.exp (2 * k) * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) *
        Real.exp (-a ^ 2 * k / 2 - a * (4 * Real.log (1 + min (k : ℝ) (n - k)))) ≤
      3 * (((1 + (k : ℝ)) ^ 2)⁻¹ + ((1 + r) ^ 2)⁻¹) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn0 : (0 : ℝ) < n := by linarith
  have hln : 0 ≤ Real.log n := Real.log_nonneg hn
  set μ := min (k : ℝ) (n - k) with hμ
  have hμ0 : 0 ≤ μ := le_min hk0 (by linarith)
  have hlμ : 0 ≤ Real.log (1 + μ) := Real.log_nonneg (by linarith)
  have hδ : 0 ≤ 3 / 4 * Real.log n / n := by positivity
  -- the exponent
  have hquad : 2 * (k : ℝ) - a ^ 2 * k / 2 ≤ 3 / 2 * ((k : ℝ) / n * Real.log n) := by
    have h1 : 2 * (k : ℝ) - a ^ 2 * k / 2 =
        2 * (3 / 4 * Real.log n / n) * k - (3 / 4 * Real.log n / n) ^ 2 * k / 2 := by
      rw [ha]; ring
    have h2 : 2 * (3 / 4 * Real.log n / n) * k = 3 / 2 * ((k : ℝ) / n * Real.log n) := by ring
    have h3 : 0 ≤ (3 / 4 * Real.log n / n) ^ 2 * k / 2 := by positivity
    linarith
  have h6 : 6 * Real.log (1 + μ) ≤ a * (4 * Real.log (1 + μ)) := by
    have := mul_le_mul_of_nonneg_right ha1 (show 0 ≤ 4 * Real.log (1 + μ) by linarith)
    linarith
  have hrpow : (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) = Real.exp (-(3 / 2) * Real.log (1 + k)) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    congr 1; ring
  rw [hrpow, ← Real.exp_add, ← Real.exp_add]
  have hexp : 2 * (k : ℝ) + -(3 / 2) * Real.log (1 + k) +
      (-a ^ 2 * k / 2 - a * (4 * Real.log (1 + μ))) ≤
      3 / 2 * ((k : ℝ) / n * Real.log n) - 3 / 2 * Real.log (1 + k) - 6 * Real.log (1 + μ) := by
    have h1 : -a ^ 2 * (k : ℝ) / 2 = -(a ^ 2 * k / 2) := by ring
    linarith
  refine (Real.exp_le_exp.2 hexp).trans ?_
  have hsq : ∀ x : ℝ, 0 ≤ x → Real.exp (-(2 * Real.log (1 + x))) = ((1 + x) ^ 2)⁻¹ := by
    intro x hx
    rw [Real.exp_neg, show 2 * Real.log (1 + x) = Real.log ((1 + x) ^ 2) by
      rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
  have hi1 : 0 ≤ ((1 + (k : ℝ)) ^ 2)⁻¹ := by positivity
  have hi2 : 0 ≤ ((1 + r) ^ 2)⁻¹ := by positivity
  rcases le_total (k : ℝ) (n - k) with h | h
  · have hμk : μ = k := min_eq_left h
    have hbern : (1 + n) ^ ((k : ℝ) / n) ≤ 1 + (k : ℝ) := by
      have h1 := rpow_one_add_le_one_add_mul_self (s := n) (p := (k : ℝ) / n) (by linarith)
        (by positivity) ((div_le_one hn0).2 hk)
      rwa [div_mul_cancel₀ _ hn0.ne'] at h1
    have hlog : (k : ℝ) / n * Real.log n ≤ Real.log (1 + k) := by
      have h1 := Real.log_le_log (by positivity) hbern
      rw [Real.log_rpow (by linarith)] at h1
      exact (mul_le_mul_of_nonneg_left (Real.log_le_log hn0 (by linarith)) (by positivity)).trans h1
    have hlk : 0 ≤ Real.log (1 + (k : ℝ)) := Real.log_nonneg (by linarith)
    have h1 : Real.exp (3 / 2 * ((k : ℝ) / n * Real.log n) - 3 / 2 * Real.log (1 + k)
        - 6 * Real.log (1 + μ)) ≤ ((1 + (k : ℝ)) ^ 2)⁻¹ := by
      rw [← hsq k hk0]
      refine Real.exp_le_exp.2 ?_
      rw [hμk]
      linarith
    linarith
  · have hμk : μ = n - k := min_eq_right h
    have hlog : (k : ℝ) / n * Real.log n ≤ Real.log n :=
      mul_le_of_le_one_left hln ((div_le_one hn0).2 hk)
    have h2k : Real.log n ≤ Real.log 2 + Real.log (1 + k) := by
      rw [← Real.log_mul two_ne_zero (by positivity)]
      exact Real.log_le_log hn0 (by linarith)
    have h23 : 3 / 2 * Real.log 2 ≤ Real.log 3 := by
      have h1 := Real.log_le_log (show (0 : ℝ) < 2 ^ 3 by norm_num)
        (show (2 : ℝ) ^ 3 ≤ 3 ^ 2 by norm_num)
      rw [Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      linarith
    have hlr : Real.log (1 + r) ≤ Real.log (1 + μ) :=
      Real.log_le_log (by linarith) (by linarith [hμk])
    have hlr0 : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
    have h1 : Real.exp (3 / 2 * ((k : ℝ) / n * Real.log n) - 3 / 2 * Real.log (1 + k)
        - 6 * Real.log (1 + μ)) ≤ 3 * ((1 + r) ^ 2)⁻¹ := by
      rw [← hsq r hr0]
      conv_rhs => rw [← Real.exp_log (show (0 : ℝ) < 3 by norm_num)]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith
    linarith

theorem W07_walkmax_holds (h06 : W06_cube) (h08 : S08_variance) : W07_walkmax := by
  intro χ hχ T hT
  obtain ⟨C6, p, h6⟩ := h06 χ hχ
  obtain ⟨K, hK, hcubes⟩ := W07_walkmax_cubes
  have htop : Tendsto (Vsc χ) atTop atTop := (h08 χ hχ).2.2.2.1
  set f : ℕ → ℝ := fun j => ((1 + (j : ℝ)) ^ 2)⁻¹ with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j => by positivity
  have hfs : Summable f := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
    refine h.congr fun j => ?_
    simp only [hf]
    push_cast
    ring
  set S := ∑' j, f j with hS
  have hS0 : 0 ≤ S := tsum_nonneg hf0
  set Cp : ℝ := (2 * ((p : ℝ) + 1)) ^ (p + 1) * Real.exp (1 / 2) with hCp
  have hCp0 : 0 ≤ Cp := by positivity
  set A : ℝ := (T + 1) * K * max C6 0 * Cp * (6 * S) with hA
  refine ⟨A, 1, one_pos, ?_⟩
  filter_upwards [h6, htop.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℝ)] with N hN hn1 hN0
  intro Ω _ P _ h Fl H x0 B hB n
  have hn : 1 ≤ n := hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set a := slope n with ha
  have haeq : a = 2 - 3 / 4 * Real.log n / n := by
    rw [ha, slope, mlat]
    field_simp
  have hlogn : Real.log n ≤ n / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 2 by linarith)
    rw [Real.log_div hn0.ne' two_ne_zero] at h1
    have h2 := Real.log_two_lt_d9
    linarith
  have ha1 : 3 / 2 ≤ a := by
    have h1 : 3 / 4 * Real.log n / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hn0]; linarith
    rw [haeq]; linarith
  set M := ⌊T * N ^ 2⌋₊ with hM
  set N0 := ⌊n⌋₊ with hN0'
  have hprob : IsProbabilityMeasure (Sandpile.walkLaw 4 x0) := by
    have := W07_walkmax_stepProb
    exact (Measure.isProbabilityMeasure_map_iff (W07_walkmax_measurable x0).aemeasurable).2
      inferInstance
  set F : ℕ → Z4 → Set Ω := fun k q => {ω | ∃ x ∈ boxAt (side N k) q,
    ∃ s ∈ Set.Icc (k : ℝ) (min ((k : ℝ) + 1) n), curve n B s < h s x ω - a * s ∧
      ∀ u ∈ Set.Ico (0 : ℝ) k, h u x ω - a * u ≤ curve n B u} with hF
  set W : ℕ → Z4 → Set (ℕ → Z4) := fun k q =>
    {X | ∃ i ≤ M, W07_walkmax_idx (side N k) (X i) = q} with hW
  -- the union bound over the first interval of crossing and the cube
  have hsub : {p : (ℕ → Z4) × Ω | ∃ i ≤ M, ∃ s ∈ Set.Icc 0 n,
      curve n B s < h s (p.1 i) p.2 - a * s} ⊆
      ⋃ k ∈ Finset.range (N0 + 1), ⋃ q : Z4, W k q ×ˢ F k q := by
    classical
    rintro ⟨X, ω⟩ ⟨i, hiM, s, hs, hcross⟩
    have hex : ∃ k : ℕ, ∃ t ∈ Set.Icc (k : ℝ) (min ((k : ℝ) + 1) n),
        curve n B t < h t (X i) ω - a * t :=
      ⟨⌊s⌋₊, s, ⟨Nat.floor_le hs.1, le_min (Nat.lt_floor_add_one s).le hs.2⟩, hcross⟩
    set k := Nat.find hex with hk
    have hks : k ≤ ⌊s⌋₊ := Nat.find_min' hex
      ⟨s, ⟨Nat.floor_le hs.1, le_min (Nat.lt_floor_add_one s).le hs.2⟩, hcross⟩
    have hkN : k ≤ N0 := hks.trans (Nat.floor_mono hs.2)
    set q := W07_walkmax_idx (side N k) (X i) with hq
    simp only [Set.mem_iUnion, Finset.mem_range]
    refine ⟨k, by omega, q, ⟨i, hiM, rfl⟩, X i, ?_, ?_⟩
    · have h0 : (0 : ℤ) < (side N k : ℤ) := by
        have : 0 < side N k := lt_of_lt_of_le one_pos (le_max_left _ _)
        exact_mod_cast this
      intro j
      simp only [hq, W07_walkmax_idx]
      have h1 := Int.mul_ediv_add_emod (X i j) (side N k)
      have h2 := Int.emod_nonneg (X i j) h0.ne'
      have h3 := Int.emod_lt_of_pos (X i j) h0
      constructor <;> linarith
    · obtain ⟨t, ht, hct⟩ := Nat.find_spec hex
      refine ⟨t, ht, hct, fun u hu => ?_⟩
      by_contra hcon
      push Not at hcon
      have huk : ⌊u⌋₊ < k := (Nat.floor_lt hu.1).2 hu.2
      have hun : u ≤ n := by
        have h1 : (k : ℝ) ≤ n := (Nat.le_floor_iff hn0.le).1 hkN
        linarith [hu.2]
      exact Nat.find_min hex huk
        ⟨u, ⟨Nat.floor_le hu.1, le_min (Nat.lt_floor_add_one u).le hun⟩, hcon⟩
  set D : ℝ := (T + 1) * K * max C6 0 * (1 + B) ^ p * Real.exp (-a * B) with hD
  have hD0 : 0 ≤ D := by
    have : 0 ≤ 1 + B := by linarith
    positivity
  have hterm : ∀ k ∈ Finset.range (N0 + 1),
      jointLaw x0 P (⋃ q : Z4, W k q ×ˢ F k q) ≤
        ENNReal.ofReal (D * (3 * (f k + f (N0 - k)))) := by
    intro k hk
    have hkN : k ≤ N0 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hkn : (k : ℝ) ≤ n := (Nat.le_floor_iff hn0.le).1 hkN
    set ℓ := side N k with hℓ
    have hℓ1 : 1 ≤ ℓ := le_max_left _ _
    set b : ℝ := max C6 0 * (1 + B) ^ p * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) *
      Real.exp (-a ^ 2 * k / 2 - a * curve n B k) with hb
    have hb0 : 0 ≤ b := by
      have : 0 ≤ 1 + B := by linarith
      positivity
    have hPF : ∀ q, P (F k q) ≤ ENNReal.ofReal b := by
      intro q
      refine (hN Ω P h Fl H B hB k hkn q).trans (ENNReal.ofReal_le_ofReal ?_)
      have : 0 ≤ 1 + B := by linarith
      simp only [hb, ha]
      gcongr
      exact le_max_left _ _
    have hsum : jointLaw x0 P (⋃ q : Z4, W k q ×ˢ F k q) ≤
        (∑' q : Z4, Sandpile.walkLaw 4 x0 (W k q)) * ENNReal.ofReal b := by
      rw [← ENNReal.tsum_mul_right]
      refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun q => ?_)
      rw [jointLaw, Measure.prod_prod]
      exact mul_le_mul_right (hPF q) _
    -- the number of blocks
    have hJ : (((M / ℓ ^ 2 + 1 : ℕ)) : ℝ) ≤ (T + 1) * Real.exp (2 * k) := by
      have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
      have hNℓ : N * Real.exp (-(k : ℝ)) ≤ ℓ :=
        (Nat.le_ceil _).trans (Nat.cast_le.2 (by rw [hℓ, side]; exact le_max_right _ _))
      have hNℓ' : N ≤ ℓ * Real.exp k := by
        have h1 := mul_le_mul_of_nonneg_right hNℓ (Real.exp_pos (k : ℝ)).le
        rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h1
      have hN2 : N ^ 2 ≤ (ℓ : ℝ) ^ 2 * Real.exp (2 * k) := by
        have h1 := pow_le_pow_left₀ hN0.le hNℓ' 2
        rwa [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat] at h1
      have h1 : (((M / ℓ ^ 2 : ℕ)) : ℝ) ≤ T * Real.exp (2 * k) := by
        refine Nat.cast_div_le.trans ?_
        rw [div_le_iff₀ (by push_cast; positivity)]
        have h2 : (M : ℝ) ≤ T * N ^ 2 := Nat.floor_le (by positivity)
        refine h2.trans ((mul_le_mul_of_nonneg_left hN2 hT.le).trans (le_of_eq ?_))
        push_cast; ring
      have h2 : (1 : ℝ) ≤ Real.exp (2 * k) := Real.one_le_exp (by positivity)
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have hW' : ∑' q : Z4, Sandpile.walkLaw 4 x0 (W k q) ≤
        ENNReal.ofReal ((T + 1) * Real.exp (2 * k) * K) := by
      refine (hcubes ℓ hℓ1 M x0).trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hJ hK)
    refine hsum.trans ((mul_le_mul_left hW' _).trans ?_)
    have hE0 : 0 ≤ (T + 1) * Real.exp (2 * k) * K := by
      have : 0 ≤ T + 1 := by linarith
      positivity
    rw [← ENNReal.ofReal_mul hE0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr : ((N0 - k : ℕ) : ℝ) ≤ n - k := by
      rw [Nat.cast_sub hkN]
      have : (N0 : ℝ) ≤ n := Nat.floor_le hn0.le
      linarith
    have ht := W07_walkmax_term n a ((N0 - k : ℕ) : ℝ) k hn haeq ha1 hkn (Nat.cast_nonneg _) hr
    have hsplit : Real.exp (-a ^ 2 * k / 2 - a * curve n B k) =
        Real.exp (-a * B) *
          Real.exp (-a ^ 2 * k / 2 - a * (4 * Real.log (1 + min (k : ℝ) (n - k)))) := by
      rw [← Real.exp_add]
      congr 1
      rw [curve]; ring
    have heq : (T + 1) * Real.exp (2 * k) * K * b = D * (Real.exp (2 * k) *
        (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) *
        Real.exp (-a ^ 2 * k / 2 - a * (4 * Real.log (1 + min (k : ℝ) (n - k))))) := by
      rw [hb, hD, hsplit]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left ht hD0
  have hmain : jointLaw x0 P {p | ∃ i ≤ M, ∃ s ∈ Set.Icc 0 n,
      curve n B s < h s (p.1 i) p.2 - a * s} ≤ ENNReal.ofReal (A * Real.exp (-1 * B)) := by
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum hterm).trans ?_))
    have hnn : ∀ k ∈ Finset.range (N0 + 1), 0 ≤ D * (3 * (f k + f (N0 - k))) := fun k _ =>
      mul_nonneg hD0 (mul_nonneg (by norm_num) (add_nonneg (hf0 _) (hf0 _)))
    rw [← ENNReal.ofReal_sum_of_nonneg hnn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfsum : ∑ k ∈ Finset.range (N0 + 1), f k ≤ S :=
      hfs.sum_le_tsum _ fun j _ => hf0 j
    have hrefl : ∑ k ∈ Finset.range (N0 + 1), f (N0 - k) =
        ∑ k ∈ Finset.range (N0 + 1), f k := by
      have h1 := Finset.sum_range_reflect f (N0 + 1)
      rwa [Finset.sum_congr rfl fun j (_ : j ∈ Finset.range (N0 + 1)) => by
        rw [show N0 + 1 - 1 - j = N0 - j by omega]] at h1
    have hsum : ∑ k ∈ Finset.range (N0 + 1), D * (3 * (f k + f (N0 - k))) ≤ D * (6 * S) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, hrefl]
      exact mul_le_mul_of_nonneg_left (by linarith) hD0
    have hpoly : (1 + B) ^ p * Real.exp (-a * B) ≤ Cp * Real.exp (-1 * B) := by
      have hB0 : (0 : ℝ) ≤ 1 + B := by linarith
      set q : ℝ := 2 * ((p : ℝ) + 1) with hq
      have hq0 : 0 < q := by positivity
      have h1 : 1 + B ≤ q * Real.exp ((1 + B) / q) := by
        have h2 := Real.add_one_le_exp ((1 + B) / q)
        have h3 := mul_le_mul_of_nonneg_left h2 hq0.le
        rw [mul_add, mul_div_cancel₀ _ hq0.ne'] at h3
        linarith
      have h4 : (1 + B) ^ p ≤ q ^ (p + 1) * Real.exp ((1 + B) / 2) := by
        refine (pow_le_pow_right₀ (by linarith) (Nat.le_succ p)).trans
          ((pow_le_pow_left₀ hB0 h1 (p + 1)).trans (le_of_eq ?_))
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        rw [hq]
        push_cast
        field_simp
      have h5 : Real.exp ((1 + B) / 2) * Real.exp (-a * B) ≤
          Real.exp (1 / 2) * Real.exp (-1 * B) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_right ha1 (show 0 ≤ B by linarith)
        linarith
      calc (1 + B) ^ p * Real.exp (-a * B)
          ≤ q ^ (p + 1) * Real.exp ((1 + B) / 2) * Real.exp (-a * B) :=
            mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
        _ = q ^ (p + 1) * (Real.exp ((1 + B) / 2) * Real.exp (-a * B)) := by ring
        _ ≤ q ^ (p + 1) * (Real.exp (1 / 2) * Real.exp (-1 * B)) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = Cp * Real.exp (-1 * B) := by rw [hCp]; ring
    refine hsum.trans ?_
    have hc0 : 0 ≤ (T + 1) * K * max C6 0 * (6 * S) := by
      have : 0 ≤ T + 1 := by linarith
      positivity
    calc D * (6 * S)
        = (T + 1) * K * max C6 0 * (6 * S) * ((1 + B) ^ p * Real.exp (-a * B)) := by
          rw [hD]; ring
      _ ≤ (T + 1) * K * max C6 0 * (6 * S) * (Cp * Real.exp (-1 * B)) :=
          mul_le_mul_of_nonneg_left hpoly hc0
      _ = A * Real.exp (-1 * B) := by rw [hA]; ring
  refine ⟨hmain, (measure_mono ?_).trans hmain⟩
  rintro ⟨X, ω⟩ ⟨i, hiM, hlt⟩
  refine ⟨i, hiM, n, ⟨hn0.le, le_rfl⟩, ?_⟩
  have h1 : curve n B n = B := by
    rw [curve, sub_self, min_eq_right hn0.le, add_zero, Real.log_one, mul_zero, add_zero]
  have h2 : a * n = mlat n := by
    rw [ha, slope, div_mul_cancel₀ _ hn0.ne']
  rw [h1, h2]
  exact hlt

end D4
