/-
Condition (T5) fails with exponentially small probability. A small cube takes one of few inputs for
a given field; for each, `high` bounds the law of the final pattern by the terminal law of the walk
on the cube, which concentrates.
-/
import ArwPoint.T5Cover
import ArwPoint.T5Bounds
import ArwDensity.StackProb

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped ENNReal NNReal Topology

namespace ArwPoint

variable {d : ℕ}

/-- The bound of `high` for one cube and one field. -/
private lemma one_cube [NeZero d] {lam c c' C4 C5 ρ γ α κ R : ℝ} {s k n0 : ℕ}
    (hlam : 0 < lam)
    (hhigh : ∀ lam : ℝ, 0 < lam → ∀ m : ℕ, 1 ≤ m → ∀ (z : Site d) (h : Site d → ℕ),
      let Q := ArwDensity.shift d z (cube d m)
      ∀ (E : Set (Q → Bool)) (k : ℕ),
        C4 * ((m : ℝ) ^ 2 + Real.log (2 * m) * Q.card) ≤ k →
        instrMeasure d lam {ins | (∀ j : Q, (k : ℕ∞) ≤ (arwModel d lam).jumps Q h ins j) ∧
            (fun j : Q => (arwModel d lam).occ Q h ins j) ∈ E}
          ≤ 3 * (gridNet d Q).stat (iidBits fun _ => lam / (1 + lam)) E
            + ENNReal.ofReal (C5 * Q.card * Real.exp (-c * k / Real.log (2 * m))))
    (hn0 : ∀ n : ℕ, n0 ≤ n →
      (gridNet d (cube d n)).stat (iidBits fun _ => lam / (1 + lam))
          {η | γ < |(∑ x, bitReal (η x)) / (n : ℝ) ^ d - ρ|}
        ≤ ENNReal.ofReal (Real.exp (-c' * (n : ℝ) ^ d)))
    (hc' : 0 < c') (hα : 0 < α) (hR : 0 ≤ R) (hs1 : 1 ≤ s) (hsn : n0 ≤ s)
    (hsd : (s : ℝ) ^ d ≤ α * R) (hsd' : α * R ≤ 2 ^ d * (s : ℝ) ^ d)
    (hC4 : C4 * ((s : ℝ) ^ 2 + Real.log (2 * s) * (s : ℝ) ^ d) ≤ k)
    (hκ1 : κ ≤ c' * α / 2 ^ d) (htail : κ * R ≤ c * k / Real.log (2 * s))
    (z : Site d) (h : Site d → ℕ) :
    let Q := ArwDensity.shift d z (cube d s)
    instrMeasure d lam {ins | (∀ j : Q, (k : ℕ∞) ≤ (arwModel d lam).jumps Q h ins j) ∧
        (fun j : Q => (arwModel d lam).occ Q h ins j) ∈
          {η | γ < |(∑ x, bitReal (η x)) / Q.card - ρ|}}
      ≤ ENNReal.ofReal ((3 + |C5| * α * R) * Real.exp (-κ * R)) := by
  intro Q
  have h1 := hhigh lam hlam s hs1 z h {η | γ < |(∑ x, bitReal (η x)) / Q.card - ρ|} k
    (by rw [card_shift_cube, Nat.cast_pow]; exact hC4)
  have h2 := conc_shift (lam / (1 + lam)) ρ γ c' s z (hn0 s hsn)
  refine h1.trans ((add_le_add (mul_le_mul_right h2 3) le_rfl).trans ?_)
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    card_shift_cube, Nat.cast_pow]
  have h6 : C5 * (s : ℝ) ^ d * Real.exp (-c * k / Real.log (2 * s))
      ≤ |C5| * α * R * Real.exp (-κ * R) := by
    rw [mul_assoc |C5|]
    refine mul_le_mul (mul_le_mul (le_abs_self _) hsd (by positivity) (abs_nonneg _))
      (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    rw [neg_mul, neg_mul, neg_div]
    exact neg_le_neg htail
  refine le_trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal h6)) ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : Real.exp (-c' * (s : ℝ) ^ d) ≤ Real.exp (-κ * R) := by
    refine Real.exp_le_exp.2 ?_
    have h4 : κ * R ≤ c' * α / 2 ^ d * R := mul_le_mul_of_nonneg_right hκ1 hR
    have h5 : c' * α / 2 ^ d * R ≤ c' * (s : ℝ) ^ d := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hsd' hc'.le
      linarith
    linarith
  linarith

/-- A failure of (T5) is one of the events of the cubes with corners in the box and of their
inputs. -/
private lemma T5_subset [NeZero d] {lam M α ρ b γ : ℝ} {R N s k : ℕ}
    (hs : s = ⌊(α * R) ^ (d : ℝ)⁻¹⌋₊) (hs1 : 1 ≤ s) (hk : k = ⌈b * (R : ℝ) ^ 2⌉₊)
    (F : Site d → Finset (Site d → ℕ))
    (hw : ∀ z : Site d, ∀ (N : ℕ) (ν0 : Site d → ℕ) (ω : Site d → (arwModel d lam).α)
      (t : Tuple d), Stabilizes (arwModel d lam) N M R ν0 ω t →
      (∀ x ∈ ArwDensity.shift d z (cube d s), x ∈ nbox (0 : Site d) (N - 1)) →
      (ArwDensity.shift d z (cube d s) : Set (Site d)) ⊆ t.V →
      ∃ w ∈ F z, ∀ x ∈ ArwDensity.shift d z (cube d s),
        (t.u x : ℕ∞) = (arwModel d lam).jumps (ArwDensity.shift d z (cube d s))
            (fun y => ν0 y + w y) ω x ∧
        t.η x = (arwModel d lam).occ (ArwDensity.shift d z (cube d s))
            (fun y => ν0 y + w y) ω x) :
    {x : (Site d → ℕ) × (Site d → (arwModel d lam).α) | ∃ t : Tuple d,
        Stabilizes (arwModel d lam) N M R x.1 x.2 t ∧ ¬ T5 N R b γ α ρ t}
      ⊆ ⋃ z ∈ nbox (0 : Site d) N, ⋃ w ∈ F z,
        {x | (∀ j : ArwDensity.shift d z (cube d s), (k : ℕ∞) ≤
            (arwModel d lam).jumps (ArwDensity.shift d z (cube d s))
              (fun y => x.1 y + w y) x.2 j) ∧
          (fun j : ArwDensity.shift d z (cube d s) =>
            (arwModel d lam).occ (ArwDensity.shift d z (cube d s))
              (fun y => x.1 y + w y) x.2 j) ∈
          {η | γ < |(∑ x, bitReal (η x)) / (ArwDensity.shift d z (cube d s)).card - ρ|}} := by
  rintro x ⟨t, hst, hT⟩
  unfold T5 at hT
  rw [← hs] at hT
  obtain ⟨z', hT⟩ := not_forall.1 hT
  set z : Site d := fun i => (s : ℤ) * z' i with hz
  simp only [Classical.not_imp, not_le] at hT
  obtain ⟨hbox, hV, hu, hav⟩ := hT
  have hcorner : z ∈ ArwDensity.shift d z (cube d s) := by
    refine Finset.mem_map.2 ⟨0, Fintype.mem_piFinset.2 fun i => ?_, by simp⟩
    exact Finset.mem_Ico.2 ⟨le_rfl, by simp only [Pi.zero_apply]; omega⟩
  have hin : ∀ y ∈ ArwDensity.shift d z (cube d s), y ∈ nbox (0 : Site d) (N - 1) := by
    intro y hy
    refine Fintype.mem_piFinset.2 fun i => ?_
    have h1 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 ((hbox y hy).2 (i, true)) i)
    have h2 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 ((hbox y hy).2 (i, false)) i)
    simp [nbr] at h1 h2
    rw [Finset.mem_Icc]
    simp only [Pi.zero_apply, zero_sub, zero_add]
    omega
  obtain ⟨w, hwF, hw'⟩ := hw z N x.1 x.2 t hst hin hV
  refine Set.mem_iUnion₂.2 ⟨z, (hbox z hcorner).1, Set.mem_iUnion₂.2 ⟨w, hwF, ?_, ?_⟩⟩
  · intro j
    rw [← (hw' j j.2).1, hk]
    exact_mod_cast Nat.ceil_le.2 (hu j j.2)
  · have e : ∑ j : ArwDensity.shift d z (cube d s),
        bitReal ((arwModel d lam).occ (ArwDensity.shift d z (cube d s))
          (fun y => x.1 y + w y) x.2 j)
        = ∑ y ∈ ArwDensity.shift d z (cube d s), (if t.η y then (1 : ℝ) else 0) := by
      rw [← Finset.sum_coe_sort (ArwDensity.shift d z (cube d s))
        fun y => if t.η y then (1 : ℝ) else 0]
      exact Finset.sum_congr rfl fun j _ => by rw [← (hw' j j.2).2]; rfl
    simp only [Set.mem_ofPred_eq, e]
    exact hav

/-- The event of one cube and one input, under the Poisson field and the lists. -/
private lemma field_cube [NeZero d] {lam : ℝ} (p : ℝ≥0)
    [IsProbabilityMeasure (instrMeasure d lam)] (Q : Finset (Site d)) (w : Site d → ℕ) (k : ℕ)
    (S : Set (Q → Bool)) (β : ℝ≥0∞)
    (one : ∀ h : Site d → ℕ, instrMeasure d lam
      {ins | (∀ j : Q, (k : ℕ∞) ≤ (arwModel d lam).jumps Q h ins j) ∧
        (fun j : Q => (arwModel d lam).occ Q h ins j) ∈ S} ≤ β) :
    poissonInput (arwModel d lam) p
      {x | (∀ j : Q, (k : ℕ∞) ≤ (arwModel d lam).jumps Q (fun y => x.1 y + w y) x.2 j) ∧
        (fun j : Q => (arwModel d lam).occ Q (fun y => x.1 y + w y) x.2 j) ∈ S} ≤ β := by
  have : IsProbabilityMeasure (arwModel d lam).μ := ‹IsProbabilityMeasure (instrMeasure d lam)›
  refine prod_field_le _ _ Q (fun h => {ins |
    (∀ j : Q, (k : ℕ∞) ≤ (arwModel d lam).jumps Q (fun y => h y + w y) ins j) ∧
    (fun j : Q => (arwModel d lam).occ Q (fun y => h y + w y) ins j) ∈ S}) ?_ β
    (fun h => one _)
  intro h h' hh
  ext ins
  have e : ∀ j : Q,
      (arwModel d lam).jumps Q (fun y => h y + w y) ins j
        = (arwModel d lam).jumps Q (fun y => h' y + w y) ins j ∧
      (arwModel d lam).occ Q (fun y => h y + w y) ins j
        = (arwModel d lam).occ Q (fun y => h' y + w y) ins j := fun j =>
    jumps_occ_congr lam Q (fun x hx => by rw [hh x hx]) ins j.2
  simp only [Set.mem_ofPred_eq, fun j => (e j).1, fun j => (e j).2]

/-- **T5Prob.** -/
theorem T5Prob_holds : T5Prob := by
  intro high cover d _ hd lam hlam A M hA hM p ρ _ hconc b γ α hb hγ hα
  have hd0 : d ≠ 0 := NeZero.ne d
  have : IsProbabilityMeasure (instrMeasure d lam) := by
    have := isProbabilityMeasure_instrLaw d lam (Nat.one_le_iff_ne_zero.2 hd0) hlam
    unfold instrMeasure
    infer_instance
  have : IsProbabilityMeasure (arwModel d lam).μ := this
  have : IsProbabilityMeasure (poissonInput (arwModel d lam) p) := by
    unfold poissonInput
    infer_instance
  obtain ⟨c, hc, C4, C5, hhigh⟩ := high d (by omega)
  simp only [gBound_of_two_le hd] at hhigh
  obtain ⟨c', hc', n0, hn0⟩ := hconc γ hγ
  set κ : ℝ := min (c' * α / 2 ^ d) (c * b / (2 * √α)) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  refine expSmall_of_eventually _ (c := κ / 2) (by positivity) ?_
  set r : ℝ := (d : ℝ)⁻¹ with hr
  have hd1 : (0 : ℝ) < d := by positivity
  have hr0 : 0 < r := inv_pos.2 hd1
  set ε : ℝ := κ / 8 * α ^ r / (4 * d * α) with hε
  have hε0 : 0 < ε := by
    have := Real.rpow_pos_of_pos hα r
    positivity
  have large : ∀ a : ℝ, ∀ᶠ R : ℕ in atTop, a ≤ (R : ℝ) := fun a =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop a
  filter_upwards [large 1, large (((n0 : ℝ) + 1) ^ d / α),
    large ((|C4| * α * (1 + 2 * √α) / b) ^ 2),
    log_sq_le (2 * A + 3) 1 (κ / 8 / d) (by positivity) one_pos (by positivity),
    log_sq_le (α + 1) 1 (κ / 8 / (2 * d)) (by positivity) one_pos (by positivity),
    log_sq_le (2 * d * M + 3) r ε (by positivity) hr0 hε0,
    log_sq_le (3 + |C5| * α) 1 (κ / 8) (by positivity) one_pos (by positivity)]
    with R hR1 hRn hR4 hlN hls hlK hlC
  have hR0 : (0 : ℝ) < R := by linarith
  have hR1' : 1 ≤ R := by exact_mod_cast hR1
  have hR2 : (R : ℝ) ≤ (R : ℝ) ^ 2 := le_self_pow₀ hR1 two_ne_zero
  rw [Real.rpow_one] at hlN hls hlC
  -- the side of the small cubes
  set s : ℕ := ⌊(α * R) ^ r⌋₊ with hs
  have hsn : n0 + 1 ≤ s := by
    refine Nat.le_floor ?_
    have h : ((n0 : ℝ) + 1) ^ d ≤ α * R := by
      rw [div_le_iff₀ hα] at hRn
      linarith
    have hroot : ((α * R) ^ r) ^ d = α * R := Real.rpow_inv_natCast_pow (by positivity) hd0
    push_cast
    exact le_of_pow_le_pow_left₀ hd0 (Real.rpow_nonneg (by positivity) _) (h.trans_eq hroot.symm)
  have hs1 : 1 ≤ s := le_trans (Nat.le_add_left 1 n0) hsn
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  obtain ⟨hsd, hsd', hs2, hslt⟩ := side_bounds hd hα hR0.le hs1 hs
  set k : ℕ := ⌈b * (R : ℝ) ^ 2⌉₊ with hk
  obtain ⟨hC4, htail⟩ := jumps_bounds (d := d) hα hb hc hR1 hs1' hsd hs2 hR4
    (Nat.le_ceil (b * (R : ℝ) ^ 2))
  rw [← hk] at hC4 htail
  have htail' : κ * R ≤ c * k / Real.log (2 * s) :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hR0.le).trans htail
  set β : ℝ := (3 + |C5| * α * R) * Real.exp (-κ * R) with hβ
  set N : ℕ := ⌈A * R⌉₊ with hN
  choose F hF hw using fun z : Site d => cover d (by omega) lam M hlam hM R s hR1' hs1 z
  have hEv : ∀ (z : Site d) (w : Site d → ℕ), poissonInput (arwModel d lam) p
      {x | (∀ j : ArwDensity.shift d z (cube d s), (k : ℕ∞) ≤
          (arwModel d lam).jumps (ArwDensity.shift d z (cube d s))
            (fun y => x.1 y + w y) x.2 j) ∧
        (fun j : ArwDensity.shift d z (cube d s) =>
          (arwModel d lam).occ (ArwDensity.shift d z (cube d s))
            (fun y => x.1 y + w y) x.2 j) ∈
        {η | γ < |(∑ x, bitReal (η x)) / (ArwDensity.shift d z (cube d s)).card - ρ|}}
      ≤ ENNReal.ofReal β := fun z w =>
    field_cube p _ w k _ _ fun h => one_cube hlam (hhigh) hn0 hc' hα hR0.le hs1
      (by omega) hsd hsd' hC4 (min_le_left _ _) htail' z h
  -- the count
  set X : ℝ := Real.exp (κ / 8 * R) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hcard : ∀ z, ((F z).card : ℝ) ≤ X * X := fun z =>
    (Nat.cast_le.2 (hF z)).trans (count_inputs hd hα hR1 hκ0 hε hs1 hsd hslt
      (Nat.floor_le (by positivity)) hls hlK)
  have hcN : ((2 * N + 1 : ℕ) : ℝ) ^ d ≤ X := by
    refine pow_le_exp (y := (2 * A + 3) * (R : ℝ) ^ 2) (by positivity) ?_ ?_
    · have h1 : (N : ℝ) ≤ A * R + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h2 := mul_le_mul_of_nonneg_left hR2 (show 0 ≤ 2 * A + 3 by positivity)
      push_cast
      linarith
    · have := mul_le_mul_of_nonneg_left hlN hd1.le
      refine this.trans (le_of_eq ?_)
      field_simp
  have hcC : 3 + |C5| * α * R ≤ X := by
    have h1 : 3 + |C5| * α * R ≤ (3 + |C5| * α) * (R : ℝ) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hR2 (show 0 ≤ |C5| * α by positivity)
      have h3 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := one_le_pow₀ hR1
      linarith
    refine h1.trans ?_
    rw [← Real.exp_log (show 0 < (3 + |C5| * α) * (R : ℝ) ^ 2 by positivity)]
    exact Real.exp_le_exp.2 hlC
  have hbox : (nbox (0 : Site d) N).card = (2 * N + 1) ^ d := by
    have : ∀ i : Fin d, (Finset.Icc ((0 : Site d) i - N) ((0 : Site d) i + N)).card
        = 2 * N + 1 := fun i => by
      simp only [Pi.zero_apply, Int.card_Icc]
      omega
    rw [nbox, Fintype.card_piFinset, Finset.prod_congr rfl fun i _ => this i,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- the union over corners and inputs
  refine (measure_mono (T5_subset hs hs1 hk F hw)).trans
    ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun z _ => (measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun w _ => hEv z w).trans (show _ ≤ ENNReal.ofReal (X * X * β) by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hcard z) (by positivity))))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hbox, Nat.cast_pow]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : β ≤ X * Real.exp (-κ * R) :=
    mul_le_mul_of_nonneg_right hcC (Real.exp_pos _).le
  refine (mul_le_mul hcN (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
    hX0.le).trans (le_of_eq ?_)
  rw [hX, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end ArwPoint
