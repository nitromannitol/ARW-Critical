import ArwDensity.Means
import ArwDensity.SquareEffect
/-
Counting particles: none is created, Poisson input gives at most the wired law, and if few
particles leave the boxes then the limit density is at least the Poisson mean.
-/

open Filter MeasureTheory ArwMonotonicity ProbabilityTheory
open scoped Topology NNReal

namespace ArwDensity

variable {d : ℕ} {lam : ℝ}

namespace Counting

private lemma occ_mono {V : Type} [Fintype V] : Monotone (fun y : V → Bool => (occ y : ℝ)) := by
  intro y y' h
  refine Nat.cast_le.mpr (Finset.card_le_card fun v hv => ?_)
  rw [Finset.mem_filter] at hv ⊢
  refine ⟨hv.1, le_antisymm (Bool.le_true _) ?_⟩
  exact hv.2 ▸ h v

private lemma meanCount_eq {V : Type} [Fintype V] [DecidableEq V] (p : (V → Bool) → ℝ) :
    meanCount p = ∑ y, (occ y : ℝ) * p y :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma occ_pattern_le_mass {V : Type} [Fintype V] [DecidableEq V] (ζ : Conf V) :
    occ (pattern ζ) ≤ mass ζ := by
  unfold occ mass
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun v _ => ?_
  unfold pattern
  cases h : ζ v <;> simp [count]

end Counting

lemma meanCount_law_le (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d)) (h : V → ℕ) :
    meanCount (law (grid d lam V) h) ≤ ∑ v, (h v : ℝ) := by
  have hN : Admissible (grid d lam V) := gridAdmissible d hd lam hlam V
  have e : meanCount (law (grid d lam V) h)
      = stab (grid d lam V) Finset.univ (fun ζ => (occ (pattern ζ) : ℝ)) (fun v => some (h v)) := by
    rw [stab_pattern hN (fun y => (occ y : ℝ)), Counting.meanCount_eq]
    rfl
  have hm : mass (fun v : V => some (h v)) = ∑ v, h v :=
    Finset.sum_congr rfl fun v _ => by simp [count]
  have hle := stab_mono_mass (U := Finset.univ) hN (m := mass (fun v : V => some (h v)))
    (f := fun ζ => (occ (pattern ζ) : ℝ))
    (g := fun _ => ((mass (fun v : V => some (h v)) : ℕ) : ℝ))
    (fun ζ hζ _ => Nat.cast_le.mpr ((Counting.occ_pattern_le_mass ζ).trans hζ)) le_rfl
  rw [stab_const hN, hm, Nat.cast_sum] at hle
  rw [e]
  exact hle

lemma meanCount_mu_le (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d)) (r : ℝ≥0) :
    meanCount (mu d lam V r) ≤ r * V.card := by
  have hN : Admissible (grid d lam V) := gridAdmissible d hd lam hlam V
  have := input_isProbability (V := V) r
  have hint : ∀ v : V, Integrable (fun ξ : V → ℕ => (ξ v : ℝ)) (input r) ∧
      ∫ ξ : V → ℕ, (ξ v : ℝ) ∂input r = r := by
    intro v
    have hmp : MeasurePreserving (Function.eval v) (input r : Measure (V → ℕ))
        (poissonMeasure r) :=
      measurePreserving_eval (fun _ : V => poissonMeasure r) v
    refine ⟨hmp.integrable_comp_of_integrable (integrable_cast_poisson r), ?_⟩
    have h := integral_map (μ := (input r : Measure (V → ℕ))) (φ := Function.eval v)
      (f := fun k : ℕ => (k : ℝ)) hmp.measurable.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable
    rw [hmp.map_eq, integral_cast_poisson] at h
    exact h.symm
  rw [Counting.meanCount_eq]
  unfold mu
  rw [sum_mul_muAdd hd hlam V r 0 (fun y => (occ y : ℝ))]
  have hbound : ∀ ξ : V → ℕ, stab (grid d lam V) Finset.univ
      (fun ζ => (occ (pattern ζ) : ℝ)) (fun v => some (ξ v + (0 : V → ℕ) v))
        ≤ ∑ v, (ξ v : ℝ) := by
    intro ξ
    rw [stab_pattern hN (fun y => (occ y : ℝ))]
    have h := meanCount_law_le hd hlam V ξ
    rw [Counting.meanCount_eq] at h
    simpa only [law, Pi.zero_apply, add_zero] using h
  have hb : Integrable (fun ξ : V → ℕ => stab (grid d lam V) Finset.univ
      (fun ζ => (occ (pattern ζ) : ℝ)) (fun v => some (ξ v + (0 : V → ℕ) v))) (input r) := by
    refine integrable_input r _ (∑ y : V → Bool, |(occ y : ℝ)|) fun ξ => ?_
    rw [stab_pattern hN (fun y => (occ y : ℝ))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    have h1 : |lawFrom (grid d lam V) (fun v : V => some (ξ v + (0 : V → ℕ) v)) y| ≤ 1 := by
      show |law (grid d lam V) (fun v : V => ξ v + 0) y| ≤ 1
      simpa using law_abs_le hd hlam V _ y
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  refine (integral_mono hb (integrable_finsetSum _ fun v _ => (hint v).1) hbound).trans ?_
  rw [integral_finsetSum _ (fun v _ => (hint v).1),
    Finset.sum_congr rfl (fun v _ => (hint v).2), Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul, mul_comm]

/-- Saturation: Poisson input gives at most the wired law. -/
lemma mu_le_wired (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d)) (r : ℝ≥0) :
    StochLE (mu d lam V r) (wired d lam V) := by
  intro f hf
  have hN : Admissible (grid d lam V) := gridAdmissible d hd lam hlam V
  have := input_isProbability (V := V) r
  have hpt : ∀ ξ : V → ℕ, ∑ y, f y * law (grid d lam V) ξ y
      ≤ ∑ y, f y * wired d lam V y := by
    intro ξ
    have h := inputMonotonicity V (grid d lam V) hN ξ (fun v => max (ξ v) 1)
      (fun v => le_max_left _ _) f hf
    have e : ∀ y, law (grid d lam V) (fun v => max (ξ v) 1) y = wired d lam V y := fun y =>
      lawFrom_allOccupied hN (fun v => by simp [actives]) y
    simpa only [e] using h
  unfold mu
  rw [sum_mul_muAdd hd hlam V r 0 f]
  have he : (fun ξ : V → ℕ => stab (grid d lam V) Finset.univ (fun ζ => f (pattern ζ))
      (fun v => some (ξ v + (0 : V → ℕ) v))) = fun ξ => ∑ y, f y * law (grid d lam V) ξ y := by
    funext ξ
    rw [stab_pattern hN f]
    simp only [law, Pi.zero_apply, add_zero]
  rw [he]
  have hi : Integrable (fun ξ : V → ℕ => ∑ y, f y * law (grid d lam V) ξ y) (input r) :=
    integrable_finsetSum _ fun y _ =>
      (integrable_input r (fun ξ => law (grid d lam V) ξ y) 1
        (fun ξ => law_abs_le hd hlam V ξ y)).const_mul (f y)
  refine (integral_mono hi (integrable_const (∑ y, f y * wired d lam V y)) hpt).trans ?_
  rw [integral_const, probReal_univ, one_smul]

lemma le_dens_of_loss (hd : 1 ≤ d) (hlam : 0 < lam) (r : ℝ≥0)
    (hloss : Tendsto (fun n => lossM d lam (box d n) r / ((box d n).card : ℝ)) atTop (𝓝 0))
    (μ : Measure (Site d → Bool)) (hμ : IsWiredLimit d lam μ) : (r : ℝ) ≤ dens d μ := by
  have hw := mean_box (wired d lam) (family_wired hd hlam) μ hμ hd
  have hpos : ∀ n, (0 : ℝ) < (box d n).card := fun n =>
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, (origin d n).2⟩)
  have hr : Tendsto (fun n => (r : ℝ) - lossM d lam (box d n) r / ((box d n).card : ℝ)) atTop
      (𝓝 (r : ℝ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hloss
  refine le_of_tendsto_of_tendsto' hr hw fun n => ?_
  have h1 : meanCount (mu d lam (box d n) r) ≤ meanCount (wired d lam (box d n)) := by
    rw [Counting.meanCount_eq, Counting.meanCount_eq]
    exact mu_le_wired hd hlam (box d n) r _ Counting.occ_mono
  have h2 : (r : ℝ) - lossM d lam (box d n) r / ((box d n).card : ℝ)
      = meanCount (mu d lam (box d n) r) / ((box d n).card : ℝ) := by
    have := (hpos n).ne'
    unfold lossM
    field_simp
    ring
  rw [h2]
  exact div_le_div_of_nonneg_right h1 (hpos n).le

end ArwDensity

#print axioms ArwDensity.meanCount_law_le
#print axioms ArwDensity.meanCount_mu_le
#print axioms ArwDensity.mu_le_wired
#print axioms ArwDensity.le_dens_of_loss
