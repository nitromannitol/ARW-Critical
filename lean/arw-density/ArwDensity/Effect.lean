import ArwDensity.Miss
/-
The harmonic defect of one particle: the effect of one more particle at `x` differs from the mean
of the effects at the neighbours of `x` by at most the probability that `x` receives no particle.

The extra particle is held back until an active particle stands at `x`; its delivery then forces
a jump.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

variable {d : ℕ} {lam : ℝ}

private lemma stab_unit {V : Type} [Fintype V] [DecidableEq V] {N : Data V} (hN : Admissible N)
    (W : Finset V) {f : Conf V → ℝ} (hf : ∀ ζ, 0 ≤ f ζ ∧ f ζ ≤ 1) (η : Conf V) :
    0 ≤ stab N W f η ∧ stab N W f η ≤ 1 := by
  refine ⟨stab_nonneg hN (fun ζ _ => (hf ζ).1) η, ?_⟩
  have h := stab_mono (W := W) hN (f := f) (g := fun _ => 1) (fun ζ _ => (hf ζ).2) η
  rwa [stab_const hN] at h

private lemma sendOut_unit {V : Type} [Fintype V] [DecidableEq V] {N : Data V}
    (hN : Admissible N) (i : V) {F : Conf V → ℝ} (hF : ∀ ζ, 0 ≤ F ζ ∧ F ζ ≤ 1) (η : Conf V) :
    0 ≤ sendOut N i F η ∧ sendOut N i F η ≤ 1 := by
  have h1 : 0 ≤ 1 - ∑ j, N.P i j := sub_nonneg.mpr (hN.row_le_one i)
  unfold sendOut
  constructor
  · exact add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hN.nonneg i j) (hF _).1)
      (mul_nonneg h1 (hF _).1)
  · have h2 : ∑ j, N.P i j * F (addParticle η j) ≤ ∑ j, N.P i j :=
      Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hN.nonneg i j) (hF _).2
    have h3 : (1 - ∑ j, N.P i j) * F η ≤ 1 - ∑ j, N.P i j := mul_le_of_le_one_right h1 (hF _).2
    linarith

/-- On any network the effect of one more particle at `x` is at most the probability that `x`
receives no particle. -/
lemma gain_abs_le {V : Type} [Fintype V] [DecidableEq V] (N : Data V) (hN : Admissible N)
    (x : V) (f : Conf V → ℝ) (hf : ∀ ζ, 0 ≤ f ζ ∧ f ζ ≤ 1) (η : Conf V) (hη : η x ≠ none) :
    |gain N Finset.univ x f η|
      ≤ stab N (Finset.univ.erase x) (fun ζ => if ζ x = some 0 then 1 else 0) η := by
  set W := Finset.univ.erase x with hW
  have hx : x ∉ W := Finset.notMem_erase x _
  set H := gain N Finset.univ x f with hH
  have hharm : HarmonicOn N W H := fun ζ i _ ha =>
    harmonic_gain hN x f ζ i (Finset.mem_univ i) ha
  have hstab : H = stab N W H := eq_stab_of_harmonic hN hharm fun _ _ => rfl
  have hbound : ∀ ζ, |H ζ| ≤ 1 := fun ζ => by
    have h1 := stab_unit hN Finset.univ hf (addParticle ζ x)
    have h2 := sendOut_unit hN x (stab_unit hN Finset.univ hf) ζ
    rw [hH]
    unfold gain
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hle : ∀ ζ, ζ x ≠ none → |H ζ| ≤ if ζ x = some 0 then (1 : ℝ) else 0 := by
    intro ζ hζ
    by_cases h0 : ζ x = some 0
    · rw [ite_eq_left h0]; exact hbound ζ
    · have ha : 0 < actives (ζ x) := by
        cases h : ζ x with
        | none => exact absurd h hζ
        | some n =>
          cases n with
          | zero => exact absurd h h0
          | succ n => simp [actives]
      have hz : H ζ = 0 := forcedJump V N hN Finset.univ x (Finset.mem_univ x) f ζ ha
      rw [ite_eq_right h0, hz, abs_zero]
  have hup := stab_mono_unslept (W := W) hN hx (f := H)
    (g := fun ζ => if ζ x = some 0 then 1 else 0)
    (fun ζ _ hζ => (le_abs_self _).trans (hle ζ hζ)) hη
  have hdown := stab_mono_unslept (W := W) hN hx (f := fun ζ => (-1) * H ζ)
    (g := fun ζ => if ζ x = some 0 then 1 else 0)
    (fun ζ _ hζ => by
      rw [neg_one_mul]
      exact (neg_le_abs _).trans (hle ζ hζ)) hη
  rw [stab_smul hN, neg_one_mul] at hdown
  rw [← hstab] at hup hdown
  exact abs_le'.mpr ⟨hup, hdown⟩

/-- The effects of one more particle are almost harmonic; the defect at `x` is at most the
probability that `x` receives no particle. -/
lemma effect_defect (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d)) (r : ℝ≥0) (a : V → ℕ)
    (f : (V → Bool) → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (x : V) :
    |effect d lam V r a f x - ∑ z, (grid d lam V).P x z * effect d lam V r a f z|
      ≤ missProb d lam V x r := by
  have hN : Admissible (grid d lam V) := gridAdmissible d hd lam hlam V
  set g : Conf V → ℝ := fun ζ => f (pattern ζ) with hg
  set F := stab (grid d lam V) Finset.univ g with hFdef
  set η : (V → ℕ) → Conf V := fun ξ v => some (ξ v + a v) with hη
  have hF : ∀ ζ, 0 ≤ F ζ ∧ F ζ ≤ 1 := stab_unit hN Finset.univ (fun ζ => hf _)
  have hFint : ∀ e : (V → ℕ) → Conf V, Integrable (fun ξ => F (e ξ)) (input r) := fun e =>
    integrable_input r _ 1 fun ξ => by
      rw [abs_of_nonneg (hF _).1]; exact (hF _).2
  have hdiff : ∀ z, Integrable (fun ξ => F (addParticle (η ξ) z) - F (η ξ)) (input r) :=
    fun z => (hFint _).sub (hFint _)
  have hstate : ∀ (ξ : V → ℕ) (z : V),
      (fun v => some (ξ v + (a + Pi.single z 1 : V → ℕ) v)) = addParticle (η ξ) z := by
    intro ξ z
    funext v
    unfold addParticle
    by_cases h : v = z
    · subst h
      simp [hη, arrive, add_assoc]
    · simp [hη, h]
  have heff : ∀ z, effect d lam V r a f z
      = ∫ ξ, (F (addParticle (η ξ) z) - F (η ξ)) ∂input r := by
    intro z
    unfold effect
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [sum_mul_muAdd hd hlam, sum_mul_muAdd hd hlam, integral_sub (hFint _) (hFint _)]
    simp only [hstate]
    rfl
  have hPint : ∀ z, Integrable (fun ξ => (grid d lam V).P x z *
      (F (addParticle (η ξ) z) - F (η ξ))) (input r) := fun z => (hdiff z).const_mul _
  have hmain : effect d lam V r a f x - ∑ z, (grid d lam V).P x z * effect d lam V r a f z
      = ∫ ξ, gain (grid d lam V) Finset.univ x g (η ξ) ∂input r := by
    simp only [heff, ← integral_const_mul]
    rw [← integral_finsetSum _ (fun z _ => hPint z),
      ← integral_sub (hdiff x) (integrable_finsetSum _ fun z _ => hPint z)]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [gain, sendOut, ← hFdef, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hle : ∀ ξ, ‖gain (grid d lam V) Finset.univ x g (η ξ)‖ ≤ missAt d lam V x ξ := by
    intro ξ
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (missAt_add_le hd hlam V x ξ a)
    exact gain_abs_le _ hN x g (fun ζ => hf _) (η ξ) (by simp [hη])
  have hmiss : Integrable (fun ξ => missAt d lam V x ξ) (input r) :=
    integrable_input r _ 1 fun ξ => by
      rw [abs_of_nonneg (missAt_mem hd hlam V x ξ).1]; exact (missAt_mem hd hlam V x ξ).2
  rw [hmain, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hmiss (ae_of_all _ hle)

end ArwDensity

#print axioms ArwDensity.gain_abs_le
#print axioms ArwDensity.effect_defect
