/-
The occupations of a box as step functions on `ℝ^d`, and the error of the Riemann sums against
a continuous test function.
-/
import ArwPoint.PiecesB

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

/-! ### Cells -/

/-- The cell of side `1 / R` at the site `y`. -/
def occCell (R : ℕ) (y : Site d) : Set (E d) := {x | ∀ i, ⌊(R : ℝ) * x i⌋ = y i}

lemma measurableSet_occCell (R : ℕ) (y : Site d) : MeasurableSet (occCell R y) := by
  have h : occCell R y = ⋂ i, (fun x : E d => ⌊(R : ℝ) * x i⌋) ⁻¹' {y i} := by
    ext x; simp [occCell]
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  have hm : Measurable fun x : E d => ⌊(R : ℝ) * x i⌋ := by fun_prop
  exact hm (measurableSet_singleton _)

lemma occCell_eq_preimage {R : ℕ} (hR : 0 < R) (y : Site d) :
    occCell R y = WithLp.ofLp ⁻¹' Set.univ.pi
      fun i => Set.Ico ((y i : ℝ) / R) (((y i : ℝ) + 1) / R) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  ext x
  simp only [occCell, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico]
  refine forall_congr' fun i => ?_
  rw [Int.floor_eq_iff, div_le_iff₀ hR', lt_div_iff₀ hR', mul_comm (x i)]

lemma volume_occCell {R : ℕ} (hR : 0 < R) (y : Site d) :
    volume (occCell R y) = ENNReal.ofReal (((R : ℝ) ^ d)⁻¹) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h := (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (s := Set.univ.pi fun i => Set.Ico ((y i : ℝ) / R) (((y i : ℝ) + 1) / R))
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet
  rw [occCell_eq_preimage hR, h, volume_pi_pi]
  have e : ∀ i : Fin d, volume (Set.Ico ((y i : ℝ) / R) (((y i : ℝ) + 1) / R))
      = ENNReal.ofReal (R : ℝ)⁻¹ := by
    intro i
    rw [Real.volume_Ico]
    congr 1
    field_simp
    ring
  simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (inv_nonneg.2 hR'.le), inv_pow]

lemma volume_real_occCell {R : ℕ} (hR : 0 < R) (y : Site d) :
    volume.real (occCell R y) = ((R : ℝ) ^ d)⁻¹ := by
  rw [measureReal_def, volume_occCell hR, ENNReal.toReal_ofReal]
  positivity

/-! ### Step functions -/

/-- The occupations `η` in the box of half side `n`, as a function on the space. -/
noncomputable def occStep (R n : ℕ) (η : Site d → Bool) (x : E d) : ℝ :=
  ∑ y ∈ nbox (0 : Site d) n, (occCell R y).indicator (fun _ => if η y then (1 : ℝ) else 0) x

lemma measurable_occStep (R n : ℕ) (η : Site d → Bool) : Measurable (occStep R n η) :=
  Finset.measurable_sum _ fun y _ => measurable_const.indicator (measurableSet_occCell R y)

lemma occStep_mem (R n : ℕ) (η : Site d → Bool) (x : E d) :
    occStep R n η x ∈ Set.Icc (0 : ℝ) 1 := by
  set z : Site d := fun i => ⌊(R : ℝ) * x i⌋ with hz
  have h : ∀ y ∈ nbox (0 : Site d) n, y ≠ z →
      (occCell R y).indicator (fun _ => if η y then (1 : ℝ) else 0) x = 0 := by
    intro y _ hy
    refine Set.indicator_of_notMem (fun hc => hy ?_) _
    funext i
    exact (hc i).symm
  unfold occStep
  by_cases hmem : z ∈ nbox (0 : Site d) n
  · rw [Finset.sum_eq_single_of_mem z hmem h]
    have hx : x ∈ occCell R z := fun i => rfl
    rw [Set.indicator_of_mem hx]
    split <;> simp
  · rw [Finset.sum_eq_zero fun y hy => h y hy (fun e => hmem (e ▸ hy))]
    simp

/-- A function which vanishes outside the box of half side `n`, integrated against the step
function. -/
lemma integral_occStep_mul (R n : ℕ) (η : Site d → Bool) (μ : Measure (E d))
    (g : E d → ℝ) (hg : Integrable g μ) :
    ∫ x, occStep R n η x * g x ∂μ
      = ∑ y ∈ nbox (0 : Site d) n, (if η y then (1 : ℝ) else 0) * ∫ x in occCell R y, g x ∂μ := by
  have e : ∀ x, occStep R n η x * g x
      = ∑ y ∈ nbox (0 : Site d) n, (if η y then (1 : ℝ) else 0) * (occCell R y).indicator g x := by
    intro x
    unfold occStep
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : x ∈ occCell R y <;> simp [hx]
  simp only [e]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun y _ => by
      rw [integral_const_mul, integral_indicator (measurableSet_occCell R y)]
  · exact fun y _ => (hg.indicator (measurableSet_occCell R y)).const_mul _

/-! ### The Riemann sum error -/

lemma card_nbox_zero (n : ℕ) : (nbox (0 : Site d) n).card = (2 * n + 1) ^ d := by
  have h : ∀ i : Fin d, (Finset.Icc ((0 : Site d) i - (n : ℤ)) ((0 : Site d) i + n)).card
      = 2 * n + 1 := by
    intro i
    rw [Int.card_Icc, Pi.zero_apply]
    omega
  simp only [nbox, Fintype.card_piFinset, h, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Points of one cell are close. -/
lemma dist_occCell {R : ℕ} (hR : 0 < R) (y : Site d) {x : E d} (hx : x ∈ occCell R y) :
    dist x (scaled R y) ≤ Real.sqrt d / R := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h : ∀ i, dist (x i) (scaled R y i) ≤ (R : ℝ)⁻¹ := by
    intro i
    have hi := Int.floor_eq_iff.1 (hx i)
    have e : x i - (y i : ℝ) / R = ((R : ℝ) * x i - y i) * (R : ℝ)⁻¹ := by field_simp
    show dist (x i) ((y i : ℝ) / R) ≤ (R : ℝ)⁻¹
    rw [Real.dist_eq, e, abs_mul, abs_of_nonneg (inv_nonneg.2 hR'.le)]
    refine mul_le_of_le_one_left (inv_nonneg.2 hR'.le) (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [hi.1, hi.2]
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ i, dist (x i) (scaled R y i) ^ 2 ≤ (d : ℝ) * ((R : ℝ)⁻¹) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (h i) 2).trans_eq ?_
    simp
  refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (inv_nonneg.2 hR'.le), div_eq_mul_inv]

/-- The Riemann sums and the integrals against the step functions have the same limit. -/
lemma tendsto_occStep_error (A : ℝ) (hA : 0 < A) (R : ℕ → ℕ) (hR : Tendsto R atTop atTop)
    (η : ℕ → Site d → Bool) (φ : E d → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun k => (∑ y ∈ nbox (0 : Site d) ⌈A * R k⌉₊,
          (if η k y then (1 : ℝ) else 0) * φ (scaled (R k) y)) / (R k : ℝ) ^ d
        - ∫ x, occStep (R k) ⌈A * R k⌉₊ (η k) x * φ x) atTop (𝓝 0) := by
  have hint : Integrable φ := hφ.integrable_of_hasCompactSupport hφc
  have huc : UniformContinuous φ := hφc.uniformContinuous_of_continuous hφ
  set B : ℝ := (2 * A + 3) ^ d with hB
  have hB0 : 0 < B := pow_pos (by linarith) _
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδφ⟩ := Metric.uniformContinuous_iff.1 huc (ε / (2 * B)) (by positivity)
  have h1 : ∀ᶠ k in atTop, 1 ≤ R k := hR.eventually_ge_atTop 1
  have h2 : ∀ᶠ k in atTop, Real.sqrt d / (R k : ℝ) < δ := by
    have : Tendsto (fun k => Real.sqrt d / (R k : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (Real.sqrt d)).comp hR
    exact this.eventually_lt_const hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨hk1, hk2⟩ := hN k hk
  have hRk : 0 < R k := hk1
  have hR' : (0 : ℝ) < R k := by exact_mod_cast hRk
  set n := ⌈A * R k⌉₊ with hn
  have hpow : (0 : ℝ) < (R k : ℝ) ^ d := pow_pos hR' d
  have hcell : ∀ y : Site d,
      |φ (scaled (R k) y) / (R k : ℝ) ^ d - ∫ x in occCell (R k) y, φ x|
        ≤ ε / (2 * B) * ((R k : ℝ) ^ d)⁻¹ := by
    intro y
    have hfin : volume (occCell (R k) y) < ⊤ := by
      rw [volume_occCell hRk]; exact ENNReal.ofReal_lt_top
    have hconst : ∫ _ in occCell (R k) y, φ (scaled (R k) y)
        = φ (scaled (R k) y) / (R k : ℝ) ^ d := by
      rw [setIntegral_const, volume_real_occCell hRk, smul_eq_mul, inv_mul_eq_div]
    have : IsFiniteMeasure (volume.restrict (occCell (R k) y)) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    rw [← hconst, ← integral_sub (integrable_const _) hint.restrict, ← Real.norm_eq_abs,
      ← volume_real_occCell hRk y]
    refine norm_setIntegral_le_of_norm_le_const hfin fun x hx => ?_
    have hd : dist (scaled (R k) y) x < δ := by
      rw [dist_comm]
      exact (dist_occCell hRk y hx).trans_lt hk2
    have := hδφ hd
    rw [Real.dist_eq] at this
    exact this.le
  have hcount : ((nbox (0 : Site d) n).card : ℝ) ≤ B * (R k : ℝ) ^ d := by
    rw [card_nbox_zero, hB, ← mul_pow]
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have hceil : (n : ℝ) < A * R k + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1R : (1 : ℝ) ≤ R k := by exact_mod_cast hk1
    nlinarith
  rw [Real.dist_eq, sub_zero, integral_occStep_mul (R k) n (η k) volume φ hint,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  have hterm : ∀ y ∈ nbox (0 : Site d) n,
      |(if η k y then (1 : ℝ) else 0) * φ (scaled (R k) y) / (R k : ℝ) ^ d
          - (if η k y then (1 : ℝ) else 0) * ∫ x in occCell (R k) y, φ x|
        ≤ ε / (2 * B) * ((R k : ℝ) ^ d)⁻¹ := by
    intro y _
    rw [mul_div_assoc, ← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hcell y)
    split <;> simp
  refine (Finset.sum_le_sum hterm).trans_lt ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcount (by positivity)).trans_lt ?_
  have e : B * (R k : ℝ) ^ d * (ε / (2 * B) * ((R k : ℝ) ^ d)⁻¹) = ε / 2 := by
    field_simp
  rw [e]
  linarith

end ArwPoint
