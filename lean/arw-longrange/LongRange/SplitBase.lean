/-
Facts for the splitting of the jump law: norms, the radii and the conditioned step laws, and the
sizes of the boxes.
-/
import LongRange.StepLaw

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short
namespace Split

variable {d : ℕ} {lam c₀ C₀ α : ℝ}

/-! ## Norms and measures -/

lemma euclNorm_eq (x : Site d) :
    euclNorm x = ‖(WithLp.toLp 2 (fun i => (x i : ℝ)) : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [euclNorm, sq_abs]

lemma coord (x : Site d) (i : Fin d) : |(x i : ℝ)| ≤ euclNorm x := by
  rw [euclNorm_eq, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le
    (WithLp.toLp 2 (fun i => (x i : ℝ)) : EuclideanSpace ℝ (Fin d)) i

lemma box_norm (x : Site d) (b : ℝ) (hb : 0 ≤ b) (h : ∀ i, |(x i : ℝ)| ≤ b) :
    euclNorm x ≤ Real.sqrt d * b := by
  have h1 : ∑ i, ((x i : ℝ)) ^ 2 ≤ (d : ℝ) * b ^ 2 := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => ((x i : ℝ)) ^ 2) (b ^ 2) fun i _ =>
      sq_le_sq' (abs_le.1 (h i)).1 (abs_le.1 (h i)).2
    simpa using this
  refine (Real.sqrt_le_sqrt h1).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hb]

lemma cond_real (μ : Measure (Site d)) (s t : Set (Site d)) :
    (cond μ s).real t = (μ.real s)⁻¹ * μ.real (s ∩ t) := by
  rw [measureReal_def, cond_apply .of_discrete, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rfl

lemma le_of_single (μ ν : Measure (Site d)) (h : ∀ y, μ {y} ≤ ν {y}) : μ ≤ ν := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [← Measure.tsum_indicator_apply_singleton μ s hs,
    ← Measure.tsum_indicator_apply_singleton ν s hs]
  exact ENNReal.tsum_le_tsum fun x => Set.indicator_le_indicator (h x)

/-! ## The step law -/

lemma eps_pos (hS : Setting d lam c₀ C₀ α) : 0 < eps d α := by
  obtain ⟨-, -, ⟨hc0, -, -, hW⟩, hSm⟩ := hS
  obtain ⟨-, -, hlo, -⟩ := hW α hSm.1
  exact lt_of_lt_of_le (mul_pos hc0 hSm.1.1) hlo

lemma step_prob (hS : Setting d lam c₀ C₀ α) : IsProbabilityMeasure (stepLaw d α) := by
  obtain ⟨-, -, ⟨-, -, -, hW⟩, hSm⟩ := hS
  obtain ⟨-, hhas, -, -, hP, -⟩ := hW α hSm.1
  exact StepLawFacts.prob α (fun y => (hP y).1) hhas

lemma step_le (hS : Setting d lam c₀ C₀ α) (y : Site d) :
    0 ≤ stepP α y ∧ stepP α y ≤ eps d α := by
  obtain ⟨-, -, ⟨-, -, -, hW⟩, hSm⟩ := hS
  obtain ⟨-, -, -, -, hP, -⟩ := hW α hSm.1
  exact hP y

lemma step_real (hS : Setting d lam c₀ C₀ α) (y : Site d) :
    (stepLaw d α).real {y} = stepP α y := by
  rw [measureReal_def, StepLawFacts.single, ENNReal.toReal_ofReal (step_le hS y).1]

/-! ## The radii and the conditioned laws -/

lemma rho_zero (d : ℕ) : rho d 0 = 0 := by simp [rho]

lemma one_le_rho (d m : ℕ) (hm : 1 ≤ m) : 1 ≤ rho d m := by
  rw [rho, ite_eq_right (by omega)]
  exact Real.one_le_rpow one_le_two (by positivity)

lemma rho_nonneg (d m : ℕ) : 0 ≤ rho d m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · rw [h, rho_zero]
  · exact zero_le_one.trans (one_le_rho d m h)

lemma tail_bounds (hS : Setting d lam c₀ C₀ α) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    c₀ * ρ ^ (-α) ≤ tailMass d α ρ ∧ tailMass d α ρ ≤ C₀ * ρ ^ (-α) := by
  obtain ⟨-, -, ⟨-, -, -, hW⟩, hSm⟩ := hS
  obtain ⟨-, -, -, -, -, htail⟩ := hW α hSm.1
  exact htail ρ hρ

lemma tail_pos (hS : Setting d lam c₀ C₀ α) (m : ℕ) : 0 < tailMass d α (rho d m) := by
  have := step_prob hS
  have hc0 : 0 < c₀ := hS.2.2.1.1
  have h1 : ∀ m, 1 ≤ m → 0 < tailMass d α (rho d m) := fun m hm =>
    lt_of_lt_of_le (mul_pos hc0 (Real.rpow_pos_of_pos (one_pos.trans_le (one_le_rho d m hm)) _))
      (tail_bounds hS _ (one_le_rho d m hm)).1
  rcases Nat.eq_zero_or_pos m with h | h
  · refine (h1 1 le_rfl).trans_le (measureReal_mono fun y hy => ?_)
    show rho d m < euclNorm y
    rw [h, rho_zero]
    exact lt_of_le_of_lt (rho_nonneg d 1) hy
  · exact h1 m h

lemma tail_le_one (hS : Setting d lam c₀ C₀ α) (ρ : ℝ) : tailMass d α ρ ≤ 1 := by
  have := step_prob hS
  exact measureReal_le_one

lemma tail_zero (hS : Setting d lam c₀ C₀ α) : tailMass d α (rho d 0) = 1 := by
  have := step_prob hS
  have h2 : {y : Site d | rho d 0 < euclNorm y}ᶜ ⊆ {0} := fun y hy => by
    have hy' : euclNorm y ≤ 0 := by
      have := not_lt.1 (show ¬ rho d 0 < euclNorm y from hy)
      rwa [rho_zero] at this
    funext i
    have := (coord y i).trans hy'
    exact_mod_cast abs_nonpos_iff.1 this
  have h3 : (stepLaw d α).real {0} = 0 := by
    rw [step_real hS]
    simp [stepP, weight]
  have h1 : (stepLaw d α).real {y : Site d | rho d 0 < euclNorm y}ᶜ = 0 :=
    le_antisymm (h3 ▸ measureReal_mono h2) measureReal_nonneg
  rw [measureReal_compl .of_discrete, probReal_univ, sub_eq_zero] at h1
  exact h1.symm

lemma d_prob (hS : Setting d lam c₀ C₀ α) (m : ℕ) :
    IsProbabilityMeasure (dLaw d (scaleOf d lam c₀ α) m) := by
  have := step_prob hS
  have : IsProbabilityMeasure (stepLaw d (scaleOf d lam c₀ α).α) :=
    ‹IsProbabilityMeasure (stepLaw d α)›
  refine cond_isProbabilityMeasure fun h => ?_
  have h0 := tail_pos hS m
  change stepLaw d α {y | rho d m < euclNorm y} = 0 at h
  simp only [tailMass, measureReal_def, h, ENNReal.toReal_zero, lt_self_iff_false] at h0

lemma d_real (hS : Setting d lam c₀ C₀ α) (m : ℕ) (y : Site d) (hy : rho d m < euclNorm y) :
    (dLaw d (scaleOf d lam c₀ α) m).real {y} = stepP α y / tailMass d α (rho d m) := by
  show (cond (stepLaw d α) {y | rho d m < euclNorm y}).real {y} = _
  rw [cond_real, Set.inter_eq_right.2 (Set.singleton_subset_iff.2
    (show y ∈ {y | rho d m < euclNorm y} from hy)), step_real hS, inv_mul_eq_div]
  rfl

lemma d_real0 (m : ℕ) (y : Site d) (hy : ¬ rho d m < euclNorm y) :
    (dLaw d (scaleOf d lam c₀ α) m).real {y} = 0 := by
  show (cond (stepLaw d α) {y | rho d m < euclNorm y}).real {y} = 0
  rw [cond_real, Set.inter_singleton_eq_empty.2
    (show y ∉ {y | rho d m < euclNorm y} from hy), measureReal_empty, mul_zero]

/-! ## The sizes -/

lemma K_facts (hS : Setting d lam c₀ C₀ α) :
    2 ≤ (scaleOf d lam c₀ α).K ∧
      etaOf lam c₀ / (2 * eps d α) ≤ ((scaleOf d lam c₀ α).K : ℝ) ∧
      ((scaleOf d lam c₀ α).K : ℝ) ≤ 1 / eps d α ∧ 0 < etaOf lam c₀ := by
  have hε0 := eps_pos hS
  obtain ⟨-, hlam, ⟨hc0, -, -, -⟩, hSm⟩ := hS
  obtain ⟨-, -, hKk, -⟩ := hSm
  set sc := scaleOf d lam c₀ α with hsc
  have hsK : sc.K = bigK d lam c₀ α := rfl
  set ε := eps d α with hε
  -- the constants
  have hu0 : 0 < uOf lam := by
    rw [uOf, sOf, sub_pos, div_lt_one (by linarith)]
    linarith
  have hu1 : uOf lam ≤ 1 := by
    rw [uOf, sOf]
    have : 0 ≤ lam / (1 + lam) := div_nonneg hlam.le (by linarith)
    linarith
  have hg0 : 0 < gOf lam := by
    rw [gOf]
    positivity
  have hg1 : gOf lam ≤ 1 / 2 := by
    rw [gOf]
    linarith
  set η := etaOf lam c₀ with hη
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (by positivity) one_pos)
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hηε : 2 ≤ η / ε := (le_max_left _ _).trans hKk
  have hK2 : 2 ≤ sc.K := by
    rw [hsK]
    exact Nat.le_floor (by exact_mod_cast hηε)
  have hKlo : η / (2 * ε) ≤ (sc.K : ℝ) := by
    have h1 : η / ε < (sc.K : ℝ) + 1 := by
      rw [hsK]
      exact Nat.lt_floor_add_one _
    have e : η / (2 * ε) = η / ε / 2 := by field_simp
    rw [e]
    linarith
  have hKhi : (sc.K : ℝ) ≤ 1 / ε := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hη1 hε0.le)
    rw [hsK]
    exact Nat.floor_le (div_nonneg hη0.le hε0.le)
  exact ⟨hK2, hKlo, hKhi, hη0⟩

lemma lamBox_facts (hS : Setting d lam c₀ C₀ α) :
    eps d α ^ (-(1 / (2 * α))) ≤ (lamBox d α : ℝ) ∧
      (lamBox d α : ℝ) ≤ 2 * eps d α ^ (-(1 / (2 * α))) ∧
      1 ≤ eps d α ^ (-(1 / (2 * α))) ∧ (1 : ℝ) ≤ lamBox d α ∧
      (lamBox d α : ℝ) ^ (-α) ≤ eps d α ^ (1 / 2 : ℝ) := by
  have hε0 := eps_pos hS
  have hα0 : 0 < α := hS.2.2.2.1.1
  have heps2 : eps d α ≤ 1 / 2 := hS.2.2.2.2.1
  set ε := eps d α with hε
  set lb : ℕ := lamBox d α with hlb
  have hx1 : 1 ≤ ε ^ (-(1 / (2 * α))) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 (heps2.trans (by norm_num))
      (neg_nonpos.2 (by positivity))
  have hlblo : ε ^ (-(1 / (2 * α))) ≤ (lb : ℝ) := Nat.le_ceil _
  have hlbhi : (lb : ℝ) ≤ 2 * ε ^ (-(1 / (2 * α))) := by
    have h := Nat.ceil_lt_add_one (zero_le_one.trans hx1)
    have e : (lb : ℝ) = (⌈ε ^ (-(1 / (2 * α)))⌉₊ : ℝ) := rfl
    rw [e]
    linarith
  have hlb1 : (1 : ℝ) ≤ lb := hx1.trans hlblo
  have hlbα : (lb : ℝ) ^ (-α) ≤ ε ^ (1 / 2 : ℝ) := by
    refine (Real.rpow_le_rpow_of_nonpos (one_pos.trans_le hx1) hlblo
      (neg_nonpos.2 hα0.le)).trans_eq ?_
    rw [← Real.rpow_mul hε0.le]
    congr 1
    field_simp
  exact ⟨hlblo, hlbhi, hx1, hlb1, hlbα⟩

lemma scale_facts (hS : Setting d lam c₀ C₀ α) (n : ℕ) :
    let sc := scaleOf d lam c₀ α
    100 * (kn sc n : ℝ) * max 1 (rho d (n - 1)) * lamBox d α ≤ (side d sc n : ℝ) ∧
      (side d sc n : ℝ) ≤ 102 * ((kn sc n : ℝ) * max 1 (rho d (n - 1)) * lamBox d α) ∧
      (200 : ℝ) ≤ side d sc n ∧ max 1 (rho d (n - 1)) * lamBox d α ≤ cut d sc n ∧
      cut d sc n ≤ (side d sc n : ℝ) / 100 ∧ 1 ≤ cut d sc n ∧ rho d (n - 1) ≤ cut d sc n ∧
      (2 : ℝ) ≤ kn sc n := by
  intro sc
  obtain ⟨-, -, -, hlb1, -⟩ := lamBox_facts hS
  have hK2 : 2 ≤ sc.K := (K_facts hS).1
  set lb : ℕ := lamBox d α with hlb
  set rs : ℝ := max 1 (rho d (n - 1)) with hrs
  have hrs1 : 1 ≤ rs := le_max_left _ _
  set Kn : ℝ := (kn sc n : ℝ) with hKn
  have hKnval : Kn = 2 ^ (n - 1) * (sc.K : ℝ) := by
    rw [hKn, kn]
    push_cast
    ring
  have h2n : (1 : ℝ) ≤ 2 ^ (n - 1) := one_le_pow₀ one_le_two
  have hKn2 : 2 ≤ Kn := by
    have : (2 : ℝ) ≤ sc.K := by exact_mod_cast hK2
    rw [hKnval]
    exact this.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h2n)
  have hX1 : 1 ≤ Kn * rs * lb := by
    have h1 : 1 ≤ Kn * rs := one_le_mul_of_one_le_of_one_le (one_le_two.trans hKn2) hrs1
    exact one_le_mul_of_one_le_of_one_le h1 hlb1
  set M : ℕ := side d sc n with hM
  have hMdef : M = 2 * (⌈100 * Kn * rs * (lb : ℝ)⌉₊ / 2) + 1 := rfl
  have hMlo : 100 * Kn * rs * lb ≤ (M : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    have : ⌈100 * Kn * rs * (lb : ℝ)⌉₊ ≤ M := by
      rw [hMdef]
      omega
    exact_mod_cast this
  have hMhi : (M : ℝ) ≤ 102 * (Kn * rs * lb) := by
    have h1 : M ≤ ⌈100 * Kn * rs * (lb : ℝ)⌉₊ + 1 := by
      rw [hMdef]
      omega
    have h2 : (M : ℝ) ≤ (⌈100 * Kn * rs * (lb : ℝ)⌉₊ : ℝ) + 1 := by exact_mod_cast h1
    have h3 := Nat.ceil_lt_add_one (show 0 ≤ 100 * Kn * rs * (lb : ℝ) by
      have : 0 ≤ Kn := by linarith
      have : 0 ≤ rs := by linarith
      positivity)
    have e : 100 * Kn * rs * (lb : ℝ) = 100 * (Kn * rs * lb) := by ring
    linarith
  have hM200 : (200 : ℝ) ≤ M := by
    refine le_trans ?_ hMlo
    have h1 : 2 ≤ Kn * rs := by
      have := mul_le_mul hKn2 hrs1 zero_le_one (by linarith)
      linarith
    have h2 := mul_le_mul h1 hlb1 zero_le_one (by linarith)
    have e : 100 * Kn * rs * (lb : ℝ) = 100 * (Kn * rs * lb) := by ring
    linarith
  have hM0 : (0 : ℝ) < M := by linarith
  set ct : ℝ := cut d sc n with hct
  have hctdef : ct = (M : ℝ) / (100 * Kn) := rfl
  have hctlo : rs * lb ≤ ct := by
    rw [hctdef, le_div_iff₀ (by linarith)]
    refine le_trans (le_of_eq ?_) hMlo
    ring
  have hcthi : ct ≤ (M : ℝ) / 100 := by
    rw [hctdef]
    exact div_le_div_of_nonneg_left hM0.le (by norm_num) (by linarith)
  have hct1 : 1 ≤ ct := (one_le_mul_of_one_le_of_one_le hrs1 hlb1).trans hctlo
  have hrhoct : rho d (n - 1) ≤ ct :=
    (le_max_right _ _).trans ((le_mul_of_one_le_right (zero_le_one.trans hrs1) hlb1).trans hctlo)
  exact ⟨hMlo, hMhi, hM200, hctlo, hcthi, hct1, hrhoct, hKn2⟩

end Split
end Short
end ArwLongrange
