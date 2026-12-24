-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
P07 (eq:shortkernel and eq:boxkernel, l.473-491).  The sites are cut at a fixed
radius and at `ε N`.  Below the first the one-point bound is used, between them
eq:meso, and beyond `ε N` the Gaussian factor of the walk.
-/
import D4.Pieces.Scales
import Sandpile.External.HeatKernelBoundsProved

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type} [MeasurableSpace Ω]

private theorem P07_kernelSums_tail (H : ℕ) (hH : 1 ≤ H) (s : Finset ℕ) (hs : ∀ i ∈ s, H < i) :
    ∑ i ∈ s, ((i : ℝ) ^ 2)⁻¹ ≤ (H : ℝ)⁻¹ := by
  set K := max H (s.sup id) with hK
  have hsub : s ⊆ Finset.Ioc H K := by
    intro i hi
    exact Finset.mem_Ioc.2 ⟨hs i hi, le_trans (Finset.le_sup (f := id) hi) (le_max_right _ _)⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
    inv_nonneg.2 (sq_nonneg _)).trans ?_
  refine (sum_Ioc_inv_sq_le_sub (α := ℝ) (k := H) (n := K) (by omega) (le_max_left _ _)).trans ?_
  have : (0 : ℝ) ≤ (K : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  linarith

private theorem P07_kernelSums_all (s : Finset ℕ) (hs : ∀ i ∈ s, 1 ≤ i) :
    ∑ i ∈ s, ((i : ℝ) ^ 2)⁻¹ ≤ 2 := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => i = 1)]
  have h1 : ∑ i ∈ s.filter (fun i => i = 1), ((i : ℝ) ^ 2)⁻¹ ≤ 1 := by
    have hsub : s.filter (fun i => i = 1) ⊆ {1} := fun i hi =>
      Finset.mem_singleton.2 (Finset.mem_filter.1 hi).2
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
      inv_nonneg.2 (sq_nonneg _)).trans ?_
    simp
  have h2 := P07_kernelSums_tail 1 le_rfl (s.filter (fun i => ¬i = 1)) (fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    have := hs i h1
    omega)
  rw [Nat.cast_one, inv_one] at h2
  linarith

/-- The time sum of the Gaussian bound. -/
private theorem P07_kernelSums_time (a : ℝ) (ha : 0 < a) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ r : ℝ, 0 ≤ r → ∀ s : Finset ℕ, (∀ i ∈ s, 1 ≤ i) →
      ∑ i ∈ s, ((i : ℝ) ^ 2)⁻¹ * Real.exp (-a * r ^ 2 / i) ≤ K * ((1 + r) ^ 2)⁻¹ := by
  refine ⟨8 / a ^ 2 + 8, by positivity, fun r hr s hs => ?_⟩
  have hpos : 0 < (1 + r) ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  have ha2 : (0 : ℝ) ≤ 8 / a ^ 2 := by positivity
  rcases le_or_gt r 1 with h | h
  · have h1 : ∑ i ∈ s, ((i : ℝ) ^ 2)⁻¹ * Real.exp (-a * r ^ 2 / i) ≤ 2 := by
      refine (Finset.sum_le_sum fun i _ => mul_le_of_le_one_right
        (inv_nonneg.2 (sq_nonneg _)) (Real.exp_le_one_iff.2 ?_)).trans (P07_kernelSums_all s hs)
      refine div_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg _)
      have := mul_nonneg ha.le (sq_nonneg r)
      linarith
    have h2 : (1 + r) ^ 2 ≤ 4 := by nlinarith
    have h3 := mul_le_mul h1 h2 hpos.le zero_le_two
    linarith
  · have hr0 : 0 < r := by linarith
    have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ h.le
    set m := ⌊r ^ 2⌋₊ with hm
    have hm1 : 1 ≤ m := Nat.le_floor (by simpa using hr2)
    have hmr : (m : ℝ) ≤ r ^ 2 := Nat.floor_le (sq_nonneg r)
    have hsmall : ∑ i ∈ s.filter (fun i => i ≤ m),
        ((i : ℝ) ^ 2)⁻¹ * Real.exp (-a * r ^ 2 / i) ≤ 2 / (a ^ 2 * r ^ 2) := by
      have hterm : ∀ i ∈ s.filter (fun i => i ≤ m),
          ((i : ℝ) ^ 2)⁻¹ * Real.exp (-a * r ^ 2 / i) ≤ 2 / (a ^ 2 * r ^ 4) := by
        intro i hi
        have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hs i (Finset.mem_filter.1 hi).1
        have hi0 : (0 : ℝ) < i := by linarith
        set x := a * r ^ 2 / i with hx
        have hx0 : 0 < x := by positivity
        have h1 : x ^ 2 / 2 ≤ Real.exp x := by
          have := Real.quadratic_le_exp_of_nonneg hx0.le
          linarith
        have h2 : Real.exp (-a * r ^ 2 / i) ≤ 2 / x ^ 2 := by
          rw [show -a * r ^ 2 / (i : ℝ) = -x by rw [hx]; ring, Real.exp_neg]
          refine (inv_anti₀ (by positivity) h1).trans (le_of_eq ?_)
          rw [inv_div]
        refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (sq_nonneg _))).trans (le_of_eq ?_)
        rw [hx]
        field_simp
      refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
      rw [nsmul_eq_mul]
      have hcard : (((s.filter fun i => i ≤ m).card : ℕ) : ℝ) ≤ r ^ 2 := by
        have hsub : s.filter (fun i => i ≤ m) ⊆ Finset.Ioc 0 m := by
          intro i hi
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
          have := hs i h1
          exact Finset.mem_Ioc.2 ⟨by omega, h2⟩
        have h1 := Finset.card_le_card hsub
        rw [Nat.card_Ioc, Nat.sub_zero] at h1
        exact (Nat.cast_le.2 h1).trans hmr
      refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq ?_)
      field_simp
    have hbig : ∑ i ∈ s.filter (fun i => ¬i ≤ m),
        ((i : ℝ) ^ 2)⁻¹ * Real.exp (-a * r ^ 2 / i) ≤ 2 / r ^ 2 := by
      have h1 : ∑ i ∈ s.filter (fun i => ¬i ≤ m),
          ((i : ℝ) ^ 2)⁻¹ * Real.exp (-a * r ^ 2 / i) ≤ (m : ℝ)⁻¹ := by
        refine (Finset.sum_le_sum fun i _ => mul_le_of_le_one_right
          (inv_nonneg.2 (sq_nonneg _)) (Real.exp_le_one_iff.2 ?_)).trans
          (P07_kernelSums_tail m hm1 _ fun i hi => not_le.1 (Finset.mem_filter.1 hi).2)
        refine div_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg _)
        have := mul_nonneg ha.le (sq_nonneg r)
        linarith
      refine h1.trans ?_
      have h2 : r ^ 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have h4 : r ^ 2 / 2 ≤ (m : ℝ) := by linarith
      refine (inv_anti₀ (by positivity) h4).trans (le_of_eq ?_)
      rw [inv_div]
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => i ≤ m)]
    have h1 := add_le_add hsmall hbig
    have h2 : (1 + r) ^ 2 ≤ 4 * r ^ 2 := by nlinarith
    refine (mul_le_mul h1 h2 hpos.le (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring

private theorem P07_kernelSums_dist (y : Z4) :
    Sandpile.External.latticeDist (0 : Sandpile.Site 4) y ^ 2 = ‖toE y‖ ^ 2 := by
  rw [Sandpile.External.latticeDist,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [toE, Real.norm_eq_abs, sq_abs]

private theorem P07_kernelSums_box (ρ : ℝ) (hρ : 0 ≤ ρ) (u : Finset Z4)
    (hu : ∀ y ∈ u, ‖toE y‖ ≤ ρ) : ((u.card : ℕ) : ℝ) ≤ (2 * ρ + 1) ^ 4 := by
  set B : Finset Z4 := Fintype.piFinset fun _ => Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊ with hB
  have hsub : u ⊆ B := by
    intro y hy
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h0 : |((y i : ℤ) : ℝ)| ≤ ‖toE y‖ := by
      have h := PiLp.norm_apply_le (toE y) i
      simpa [toE, Real.norm_eq_abs] using h
    have h1 : (((y i).natAbs : ℕ) : ℝ) ≤ ρ := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact h0.trans (hu y hy)
    have h2 : (y i).natAbs ≤ ⌊ρ⌋₊ := Nat.le_floor h1
    omega
  have h : B.card = (2 * ⌊ρ⌋₊ + 1) ^ 4 := by
    rw [hB, Fintype.card_piFinset]
    have h1 : (Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊).card = 2 * ⌊ρ⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.prod_const, h1, Finset.card_univ, Fintype.card_fin]
  refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans ?_
  rw [h]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le hρ]) 4

theorem P07_kernelSums_holds (h04 : P04_onePoint) (h06 : P06_meso) : P07_kernelSums := by
  intro χ hχ b L hb hL
  obtain ⟨c4, C4', -, h4⟩ := h04 χ hχ b L hb hL
  obtain ⟨-, h62, h63⟩ := h06 χ hχ b L hb hL
  obtain ⟨⟨C0, c, hC0, hc, hk⟩, -, -⟩ := Sandpile.External.heatKernelBounds 4 (by norm_num)
  obtain ⟨K, hK0, hK⟩ := P07_kernelSums_time (c / 2) (by positivity)
  set C4 := max C4' 0 with hC4
  have hC40 : 0 ≤ C4 := le_max_right _ _
  -- the walk
  have hpk : ∀ (y : Z4) (i : ℕ), 1 ≤ i →
      pk i 0 y ≤ C0 * (((i : ℝ) ^ 2)⁻¹ * Real.exp (-c * ‖toE y‖ ^ 2 / i)) := by
    intro y i hi
    refine (hk i hi 0 y).trans (le_of_eq ?_)
    rw [P07_kernelSums_dist, show -((4 : ℕ) : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, mul_assoc]
  have hlate : ∀ (y : Z4) (H : ℕ), 1 ≤ H → ∀ s : Finset ℕ, (∀ i ∈ s, H < i) →
      ∑ i ∈ s, pk i 0 y ≤ C0 / H := by
    intro y H hH s hs
    have h1 : ∀ i ∈ s, pk i 0 y ≤ C0 * ((i : ℝ) ^ 2)⁻¹ := by
      intro i hi
      have hi1 : 1 ≤ i := by have := hs i hi; omega
      refine (hpk y i hi1).trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (inv_nonneg.2 (sq_nonneg _)) (Real.exp_le_one_iff.2 ?_)) hC0.le)
      refine div_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg _)
      have := mul_nonneg hc.le (sq_nonneg ‖toE y‖)
      linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (P07_kernelSums_tail H hH s hs) hC0.le
  have hwindow : ∀ (y : Z4) (M : ℝ), 0 < M → ∀ s : Finset ℕ, (∀ i ∈ s, 1 ≤ i) →
      (∀ i ∈ s, (i : ℝ) ≤ M) →
      ∑ i ∈ s, pk i 0 y ≤
        C0 * K * ((1 + ‖toE y‖) ^ 2)⁻¹ * Real.exp (-c * ‖toE y‖ ^ 2 / (2 * M)) := by
    intro y M hM s hs hsM
    set r := ‖toE y‖ with hr
    have h1 : ∀ i ∈ s, pk i 0 y ≤ C0 * Real.exp (-c * r ^ 2 / (2 * M)) *
        (((i : ℝ) ^ 2)⁻¹ * Real.exp (-(c / 2) * r ^ 2 / i)) := by
      intro i hi
      have hi0 : (0 : ℝ) < i := by exact_mod_cast hs i hi
      refine (hpk y i (hs i hi)).trans ?_
      have h2 : Real.exp (-c * r ^ 2 / i) ≤
          Real.exp (-c * r ^ 2 / (2 * M)) * Real.exp (-(c / 2) * r ^ 2 / i) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h3 : c * r ^ 2 / (2 * M) ≤ c * r ^ 2 / (2 * (i : ℝ)) :=
          div_le_div_of_nonneg_left (mul_nonneg hc.le (sq_nonneg _)) (by positivity)
            (by linarith [hsM i hi])
        have h4 : -c * r ^ 2 / (i : ℝ) =
            -(c * r ^ 2 / (2 * (i : ℝ))) + -(c / 2) * r ^ 2 / i := by
          field_simp
          ring
        have h5 : -c * r ^ 2 / (2 * M) = -(c * r ^ 2 / (2 * M)) := by ring
        rw [h4, h5]
        linarith
      rw [← hr]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2
        (inv_nonneg.2 (sq_nonneg _))) hC0.le).trans (le_of_eq (by ring))
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hK r (norm_nonneg _) s hs)
      (mul_nonneg hC0.le (Real.exp_pos _).le)).trans (le_of_eq (by ring))
  set D := C0 * K + 1 with hD
  have hD0 : 0 < D := by
    have := mul_nonneg hC0.le hK0
    linarith
  have hw0 : ∀ (N : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (h : ℝ → Z4 → Ω → ℝ) (y : Z4), 0 ≤ pairWeight χ N b L P h y := by
    intro N Ω _ P h y
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.2 (sq_nonneg _))) ENNReal.toReal_nonneg
  -- the one-point bound at the pair
  have hone : ∀ (N : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : ℝ → Z4 → Ω → ℝ) (y : Z4),
      N ^ 2 * (P {ω | Ev (Vsc χ N) b L h ω 0}).toReal ≤ C4 →
      N ^ 2 * (P {ω | Ev (Vsc χ N) b L h ω 0 ∧ Ev (Vsc χ N) b L h ω y}).toReal ≤ C4 := by
    intro N Ω _ P _ h y h0
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) h0
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => hω.1)
  -- eq:meso on finite sets
  have hmeso : ∀ (N : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (h : ℝ → Z4 → Ω → ℝ) (H1 ρ η0 : ℝ),
      ∑' y : Z4, {y : Z4 | H1 < ‖toE y‖ ∧ ‖toE y‖ ≤ ρ}.indicator
        (pairWeight χ N b L P h) y ≤ η0 →
      ∀ u : Finset Z4, (∀ y ∈ u, H1 < ‖toE y‖ ∧ ‖toE y‖ ≤ ρ) →
        ∑ y ∈ u, pairWeight χ N b L P h y ≤ η0 := by
    intro N Ω _ P h H1 ρ η0 hsum u hu
    set S : Set Z4 := {y : Z4 | H1 < ‖toE y‖ ∧ ‖toE y‖ ≤ ρ} with hS
    have hfin : (Function.support (S.indicator (pairWeight χ N b L P h))).Finite := by
      set B : Finset Z4 := Fintype.piFinset fun _ => Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊ with hB
      refine Set.Finite.subset B.finite_toSet fun y hy => ?_
      have hyS : y ∈ S := Set.mem_of_indicator_ne_zero hy
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
      have h0 : |((y i : ℤ) : ℝ)| ≤ ‖toE y‖ := by
        have h := PiLp.norm_apply_le (toE y) i
        simpa [toE, Real.norm_eq_abs] using h
      have h1 : (((y i).natAbs : ℕ) : ℝ) ≤ ρ := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact h0.trans hyS.2
      have h2 : (y i).natAbs ≤ ⌊ρ⌋₊ := Nat.le_floor h1
      omega
    have hsu : Summable (S.indicator (pairWeight χ N b L P h)) :=
      summable_of_hasFiniteSupport hfin
    have h1 : ∑ y ∈ u, pairWeight χ N b L P h y =
        ∑ y ∈ u, S.indicator (pairWeight χ N b L P h) y :=
      Finset.sum_congr rfl fun y hy => (Set.indicator_of_mem (show y ∈ S from hu y hy) _).symm
    rw [h1]
    exact (hsu.sum_le_tsum u fun y _ =>
      Set.indicator_nonneg (fun y _ => hw0 N Ω P h y) y).trans hsum
  refine ⟨?_, ?_⟩
  · intro η hη
    obtain ⟨C3, hC3⟩ := h63 1 (c / 4) one_pos (by positivity)
    obtain ⟨ε, hε, H1, h2⟩ := h62 (η / (3 * D)) (by positivity)
    set C3' := max C3 0 with hC3'
    have hC30 : 0 ≤ C3' := le_max_right _ _
    set δ := min 1 (η * (c * ε ^ 2) / (12 * D * (C3' + 1))) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (by positivity)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hsmall : D * Real.exp (-(c * ε ^ 2 / (4 * δ))) * C3' ≤ η / 3 := by
      set x := c * ε ^ 2 / (4 * δ) with hx
      have hx0 : 0 < x := by positivity
      have h1 : Real.exp (-x) ≤ x⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ hx0 (by linarith [Real.add_one_le_exp x])
      have h3 : x⁻¹ = 4 * δ / (c * ε ^ 2) := by rw [hx, inv_div]
      have h4 : δ ≤ η * (c * ε ^ 2) / (12 * D * (C3' + 1)) := min_le_right _ _
      have h5 : x⁻¹ ≤ η / (3 * D * (C3' + 1)) := by
        rw [h3, div_le_iff₀ (by positivity)]
        refine (mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 4)).trans (le_of_eq ?_)
        field_simp
        ring
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1.trans h5) hD0.le)
        hC30).trans ?_
      have h6 : D * (η / (3 * D * (C3' + 1))) * C3' = η / 3 * (C3' / (C3' + 1)) := by
        field_simp
      rw [h6]
      exact mul_le_of_le_one_right (by positivity)
        ((div_le_one (by positivity)).2 (by linarith))
    set H10 := max H1 0 with hH10
    set KA := (2 * H10 + 1) ^ 4 * (C4 * C0) with hKA
    have hH100 : 0 ≤ H10 := le_max_right _ _
    have hKA0 : 0 ≤ KA := mul_nonneg (by positivity) (mul_nonneg hC40 hC0.le)
    set H := ⌈3 * KA / η⌉₊ + 1 with hH
    have hH1 : 1 ≤ H := by omega
    have hHKA : KA / H ≤ η / 3 := by
      have h1 : 3 * KA / η ≤ (H : ℝ) := by
        refine (Nat.le_ceil _).trans (Nat.cast_le.2 ?_)
        omega
      rw [div_le_iff₀ (by exact_mod_cast hH1)]
      rw [div_le_iff₀ hη] at h1
      linarith
    refine ⟨δ, hδ0, H, ?_⟩
    filter_upwards [h2, hC3, h4, eventually_ge_atTop (1 : ℝ)] with N hN2 hN3 hN4 hN1
    intro Ω _ P _ h Fl hIn
    have hN0 : (0 : ℝ) < N := by linarith
    have hM : 0 < δ * N ^ 2 := by positivity
    rw [← tsum_mul_left]
    refine Real.tsum_le_of_sum_le (fun y => mul_nonneg (sq_nonneg _)
      (mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg fun i =>
        Set.indicator_nonneg (fun i _ => Sandpile.heatKernel_nonneg _ _ _) _))) fun u => ?_
    set q : Z4 → ℝ := fun y =>
      (P {ω | Ev (Vsc χ N) b L h ω 0 ∧ Ev (Vsc χ N) b L h ω y}).toReal with hq
    set T : Z4 → ℝ := fun y =>
      ∑' i : ℕ, {i : ℕ | H < i ∧ (i : ℝ) < δ * N ^ 2}.indicator (fun i => pk i 0 y) i with hT
    have hq0 : ∀ y, 0 ≤ q y := fun y => ENNReal.toReal_nonneg
    have hT0 : ∀ y, 0 ≤ T y := fun y => tsum_nonneg fun i =>
      Set.indicator_nonneg (fun i _ => Sandpile.heatKernel_nonneg _ _ _) _
    have hTlate : ∀ y, T y ≤ C0 / H := by
      intro y
      refine Real.tsum_le_of_sum_le (fun i =>
        Set.indicator_nonneg (fun i _ => Sandpile.heatKernel_nonneg _ _ _) _) fun s => ?_
      rw [Finset.sum_indicator_eq_sum_filter]
      exact hlate y H hH1 _ fun i hi => (Finset.mem_filter.1 hi).2.1
    have hTwin : ∀ y, T y ≤ C0 * K * ((1 + ‖toE y‖) ^ 2)⁻¹ *
        Real.exp (-c * ‖toE y‖ ^ 2 / (2 * (δ * N ^ 2))) := by
      intro y
      refine Real.tsum_le_of_sum_le (fun i =>
        Set.indicator_nonneg (fun i _ => Sandpile.heatKernel_nonneg _ _ _) _) fun s => ?_
      rw [Finset.sum_indicator_eq_sum_filter]
      refine hwindow y _ hM _ (fun i hi => ?_) fun i hi => (Finset.mem_filter.1 hi).2.2.le
      have := (Finset.mem_filter.1 hi).2.1
      omega
    have hfar : ∀ y, N ^ 2 * (q y * T y) ≤ D * (pairWeight χ N b L P h y *
        Real.exp (-c * ‖toE y‖ ^ 2 / (2 * (δ * N ^ 2)))) := by
      intro y
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hTwin y) (hq0 y))
        (sq_nonneg _)).trans ?_
      have h1 : N ^ 2 * (q y * (C0 * K * ((1 + ‖toE y‖) ^ 2)⁻¹ *
          Real.exp (-c * ‖toE y‖ ^ 2 / (2 * (δ * N ^ 2))))) =
          C0 * K * (pairWeight χ N b L P h y *
            Real.exp (-c * ‖toE y‖ ^ 2 / (2 * (δ * N ^ 2)))) := by
        rw [pairWeight, hq]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg (hw0 N Ω P h y) (Real.exp_pos _).le)
    show ∑ y ∈ u, N ^ 2 * (q y * T y) ≤ η
    rw [← Finset.sum_filter_add_sum_filter_not u (fun y => ‖toE y‖ ≤ H1),
      ← Finset.sum_filter_add_sum_filter_not (u.filter fun y => ¬‖toE y‖ ≤ H1)
        (fun y => ‖toE y‖ ≤ ε * N)]
    have hA : ∑ y ∈ u.filter (fun y => ‖toE y‖ ≤ H1), N ^ 2 * (q y * T y) ≤ η / 3 := by
      have hterm : ∀ y ∈ u.filter (fun y => ‖toE y‖ ≤ H1),
          N ^ 2 * (q y * T y) ≤ C4 * (C0 / H) := by
        intro y _
        have h1 := hone N Ω P h y ((hN4 Ω P h Fl hIn 0).2.1.trans (le_max_left _ _))
        rw [← mul_assoc]
        exact mul_le_mul h1 (hTlate y) (hT0 y) hC40
      refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
      rw [nsmul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_right (P07_kernelSums_box H10 hH100 _ fun y hy =>
        (Finset.mem_filter.1 hy).2.trans (le_max_left _ _))
        (mul_nonneg hC40 (div_nonneg hC0.le (Nat.cast_nonneg _)))) (le_trans (le_of_eq ?_) hHKA)
      rw [hKA]; ring
    have hB : ∑ y ∈ (u.filter fun y => ¬‖toE y‖ ≤ H1).filter (fun y => ‖toE y‖ ≤ ε * N),
        N ^ 2 * (q y * T y) ≤ η / 3 := by
      set v := (u.filter fun y => ¬‖toE y‖ ≤ H1).filter (fun y => ‖toE y‖ ≤ ε * N) with hv
      have h1 : ∑ y ∈ v, pairWeight χ N b L P h y ≤ η / (3 * D) := by
        refine hmeso N Ω P h H1 (ε * N) _ (hN2 Ω P h Fl hIn) v fun y hy => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
        exact ⟨not_le.1 (Finset.mem_filter.1 h1).2, h2⟩
      have h3 : ∀ y ∈ v, N ^ 2 * (q y * T y) ≤ D * pairWeight χ N b L P h y := by
        intro y _
        refine (hfar y).trans (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (hw0 N Ω P h y) (Real.exp_le_one_iff.2 ?_)) hD0.le)
        refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
        have := mul_nonneg hc.le (sq_nonneg ‖toE y‖)
        linarith
      refine (Finset.sum_le_sum h3).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left h1 hD0.le).trans (le_of_eq ?_)
      field_simp
    have hC : ∑ y ∈ (u.filter fun y => ¬‖toE y‖ ≤ H1).filter (fun y => ¬‖toE y‖ ≤ ε * N),
        N ^ 2 * (q y * T y) ≤ η / 3 := by
      set v := (u.filter fun y => ¬‖toE y‖ ≤ H1).filter (fun y => ¬‖toE y‖ ≤ ε * N) with hv
      obtain ⟨hsu, hts⟩ := hN3 Ω P h Fl hIn
      have h1 : ∑ y ∈ v, pairWeight χ N b L P h y *
          Real.exp (-(c / 4) * ‖toE y‖ ^ 2 / (1 * N ^ 2)) ≤ C3' :=
        (hsu.sum_le_tsum v fun y _ => mul_nonneg (hw0 N Ω P h y) (Real.exp_pos _).le).trans
          (hts.trans (le_max_left _ _))
      have h3 : ∀ y ∈ v, N ^ 2 * (q y * T y) ≤
          D * Real.exp (-(c * ε ^ 2 / (4 * δ))) *
            (pairWeight χ N b L P h y * Real.exp (-(c / 4) * ‖toE y‖ ^ 2 / (1 * N ^ 2))) := by
        intro y hy
        have hr : ε * N < ‖toE y‖ := not_le.1 (Finset.mem_filter.1 hy).2
        have h4 : Real.exp (-c * ‖toE y‖ ^ 2 / (2 * (δ * N ^ 2))) ≤
            Real.exp (-(c * ε ^ 2 / (4 * δ))) *
              Real.exp (-(c / 4) * ‖toE y‖ ^ 2 / (1 * N ^ 2)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          set r := ‖toE y‖ with hr'
          have h5 : c * ε ^ 2 / (4 * δ) ≤ c * r ^ 2 / (4 * (δ * N ^ 2)) := by
            have h6 : c * ε ^ 2 / (4 * δ) = c * (ε * N) ^ 2 / (4 * (δ * N ^ 2)) := by
              field_simp
            rw [h6]
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (mul_nonneg hε.le hN0.le) hr.le 2) hc.le) (by positivity)
          have h7 : c * r ^ 2 / (4 * N ^ 2) ≤ c * r ^ 2 / (4 * (δ * N ^ 2)) := by
            refine div_le_div_of_nonneg_left (mul_nonneg hc.le (sq_nonneg _)) (by positivity) ?_
            have := mul_le_of_le_one_left (sq_nonneg N) hδ1
            linarith
          have h8 : -c * r ^ 2 / (2 * (δ * N ^ 2)) =
              -(c * r ^ 2 / (4 * (δ * N ^ 2))) + -(c * r ^ 2 / (4 * (δ * N ^ 2))) := by
            field_simp
            ring
          have h9 : -(c / 4) * r ^ 2 / (1 * N ^ 2) = -(c * r ^ 2 / (4 * N ^ 2)) := by
            field_simp
          rw [h8, h9]
          linarith
        refine (hfar y).trans ?_
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (hw0 N Ω P h y))
          hD0.le).trans (le_of_eq (by ring))
      refine (Finset.sum_le_sum h3).trans ?_
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg hD0.le (Real.exp_pos _).le)).trans hsmall
    linarith
  · intro η hη
    obtain ⟨ε, hε, H1, h2⟩ := h62 (η / (3 * D)) (by positivity)
    set H10 := max H1 0 with hH10
    set KA := (2 * H10 + 1) ^ 4 * (C4 * C0) with hKA
    have hH100 : 0 ≤ H10 := le_max_right _ _
    have hKA0 : 0 ≤ KA := mul_nonneg (by positivity) (mul_nonneg hC40 hC0.le)
    set H := ⌈3 * KA / η⌉₊ + 1 with hH
    have hH1 : 1 ≤ H := by omega
    have hHKA : KA / H ≤ η / 3 := by
      have h1 : 3 * KA / η ≤ (H : ℝ) := by
        refine (Nat.le_ceil _).trans (Nat.cast_le.2 ?_)
        omega
      rw [div_le_iff₀ (by exact_mod_cast hH1)]
      rw [div_le_iff₀ hη] at h1
      linarith
    refine ⟨H, fun M => ?_⟩
    filter_upwards [h2, h4, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * M / ε)]
      with N hN2 hN4 hN1 hNM
    intro Ω _ P _ h Fl hIn
    have hN0 : (0 : ℝ) < N := by linarith
    have hMN : 2 * M ≤ ε * N := by
      rw [div_le_iff₀ hε] at hNM
      linarith
    set q : Z4 → ℝ := fun y =>
      (P {ω | Ev (Vsc χ N) b L h ω 0 ∧ Ev (Vsc χ N) b L h ω y}).toReal with hq
    set T : Z4 → ℝ := fun y =>
      ∑' i : ℕ, {i : ℕ | H < i}.indicator (fun i => pk i 0 y) i with hT
    have hq0 : ∀ y, 0 ≤ q y := fun y => ENNReal.toReal_nonneg
    have hT0 : ∀ y, 0 ≤ T y := fun y => tsum_nonneg fun i =>
      Set.indicator_nonneg (fun i _ => Sandpile.heatKernel_nonneg _ _ _) _
    show N ^ 2 * ∑' y : Z4, {y : Z4 | ‖toE y‖ ≤ 2 * M}.indicator (fun y => q y * T y) y ≤ η
    rw [← tsum_mul_left]
    refine Real.tsum_le_of_sum_le (fun y => mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun y _ => mul_nonneg (hq0 y) (hT0 y)) _)) fun u => ?_
    rw [← Finset.mul_sum, Finset.sum_indicator_eq_sum_filter, Finset.mul_sum]
    set w := u.filter (fun y => y ∈ {y : Z4 | ‖toE y‖ ≤ 2 * M}) with hw
    rw [← Finset.sum_filter_add_sum_filter_not w (fun y => ‖toE y‖ ≤ H1)]
    have hTlate : ∀ y, T y ≤ C0 / H := by
      intro y
      refine Real.tsum_le_of_sum_le (fun i =>
        Set.indicator_nonneg (fun i _ => Sandpile.heatKernel_nonneg _ _ _) _) fun s => ?_
      rw [Finset.sum_indicator_eq_sum_filter]
      exact hlate y H hH1 _ fun i hi => (Finset.mem_filter.1 hi).2
    have hTwin : ∀ y, T y ≤ C0 * K * ((1 + ‖toE y‖) ^ 2)⁻¹ := by
      intro y
      refine Real.tsum_le_of_sum_le (fun i =>
        Set.indicator_nonneg (fun i _ => Sandpile.heatKernel_nonneg _ _ _) _) fun s => ?_
      rw [Finset.sum_indicator_eq_sum_filter]
      set s' := s.filter (fun i => i ∈ {i : ℕ | H < i}) with hs'
      have hM' : (0 : ℝ) < (s'.sup id : ℕ) + 1 := by positivity
      refine (hwindow y _ hM' s' (fun i hi => ?_) fun i hi => ?_).trans
        (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hC0.le hK0)
          (inv_nonneg.2 (sq_nonneg _))) (Real.exp_le_one_iff.2 ?_))
      · have : H < i := (Finset.mem_filter.1 hi).2
        omega
      · have h1 : i ≤ s'.sup id := Finset.le_sup (f := id) hi
        have h2 : (i : ℝ) ≤ (s'.sup id : ℕ) := Nat.cast_le.2 h1
        linarith
      · refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
        have := mul_nonneg hc.le (sq_nonneg ‖toE y‖)
        linarith
    have hA : ∑ y ∈ w.filter (fun y => ‖toE y‖ ≤ H1), N ^ 2 * (q y * T y) ≤ η / 3 := by
      have hterm : ∀ y ∈ w.filter (fun y => ‖toE y‖ ≤ H1),
          N ^ 2 * (q y * T y) ≤ C4 * (C0 / H) := by
        intro y _
        have h1 := hone N Ω P h y ((hN4 Ω P h Fl hIn 0).2.1.trans (le_max_left _ _))
        rw [← mul_assoc]
        exact mul_le_mul h1 (hTlate y) (hT0 y) hC40
      refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
      rw [nsmul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_right (P07_kernelSums_box H10 hH100 _ fun y hy =>
        (Finset.mem_filter.1 hy).2.trans (le_max_left _ _))
        (mul_nonneg hC40 (div_nonneg hC0.le (Nat.cast_nonneg _)))) (le_trans (le_of_eq ?_) hHKA)
      rw [hKA]; ring
    have hB : ∑ y ∈ w.filter (fun y => ¬‖toE y‖ ≤ H1), N ^ 2 * (q y * T y) ≤ η / 3 := by
      set v := w.filter (fun y => ¬‖toE y‖ ≤ H1) with hv
      have h1 : ∑ y ∈ v, pairWeight χ N b L P h y ≤ η / (3 * D) := by
        refine hmeso N Ω P h H1 (ε * N) _ (hN2 Ω P h Fl hIn) v fun y hy => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
        exact ⟨not_le.1 h2, le_trans (show ‖toE y‖ ≤ 2 * M from (Finset.mem_filter.1 h1).2) hMN⟩
      have h3 : ∀ y ∈ v, N ^ 2 * (q y * T y) ≤ D * pairWeight χ N b L P h y := by
        intro y _
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hTwin y) (hq0 y))
          (sq_nonneg _)).trans ?_
        have h4 : N ^ 2 * (q y * (C0 * K * ((1 + ‖toE y‖) ^ 2)⁻¹)) =
            C0 * K * pairWeight χ N b L P h y := by
          rw [pairWeight, hq]; ring
        rw [h4]
        exact mul_le_mul_of_nonneg_right (by linarith) (hw0 N Ω P h y)
      refine (Finset.sum_le_sum h3).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left h1 hD0.le).trans (le_of_eq ?_)
      field_simp
    linarith

end D4
