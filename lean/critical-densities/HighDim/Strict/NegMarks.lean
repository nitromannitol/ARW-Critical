/-
`eq:neg` for the walk (l.232-237 of driven.tex): the two letters of each site are read at the
indices `0` and `-1`, which are independent and uniform under `dirLaw`, and the edges which can be
marked are the nearest-neighbour edges of `V`.
-/
import HighDim.Strict.Pieces
import ArwStacks.S1c1

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks
open scoped ENNReal Classical


namespace ArwHighDim.Strict

namespace NegMarksProof

section
variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]

omit [Fintype V] [DecidableEq V] [Fintype L] [Nonempty L] [MeasurableSingletonClass L] in
lemma measurable_two : Measurable (two (V := V) (A := fun _ => L)) :=
  Measurable.of_eval fun i =>
    ((measurable_pi_apply (0 : ℤ)).comp (measurable_pi_apply i)).prodMk
      ((measurable_pi_apply (-1 : ℤ)).comp (measurable_pi_apply i))

omit [DecidableEq V] in
/-- Two letters at each site of independent uniform stacks are uniform. -/
lemma mass_two (f : V → L × L) :
    Measure.infinitePi (fun _ : V => Measure.infinitePi fun _ : ℤ =>
        (PMF.uniformOfFintype L).toMeasure) (two (A := fun _ => L) ⁻¹' {f})
      = (((Fintype.card L : ℝ≥0∞)⁻¹) ^ 2) ^ Fintype.card V := by
  have hset : two (A := fun _ : V => L) ⁻¹' {f}
      = Set.pi ↑(Finset.univ : Finset V) fun i => Set.pi ↑({0, -1} : Finset ℤ)
          fun k => {if k = 0 then (f i).1 else (f i).2} := by
    ext e
    simp [two, funext_iff, Prod.ext_iff]
  have hin : ∀ i, Measure.infinitePi (fun _ : ℤ => (PMF.uniformOfFintype L).toMeasure)
      (Set.pi ↑({0, -1} : Finset ℤ) fun k => {if k = 0 then (f i).1 else (f i).2})
        = ((Fintype.card L : ℝ≥0∞)⁻¹) ^ 2 := by
    intro i
    rw [Measure.infinitePi_pi _ fun k _ => measurableSet_singleton _,
      Finset.prod_congr rfl fun k _ =>
        PMF.toMeasure_apply_singleton (PMF.uniformOfFintype L) _ (measurableSet_singleton _)]
    simp [PMF.uniformOfFintype_apply]
  rw [hset, Measure.infinitePi_pi _ fun i _ =>
      MeasurableSet.pi (Finset.countable_toSet _) fun k _ => measurableSet_singleton _,
    Finset.prod_congr rfl fun i _ => hin i, Finset.prod_const, Finset.card_univ]

/-- The mean of a function of the two letters of all sites is its average. -/
lemma integral_two (g : (V → L × L) → ℝ) :
    ∫ e, g (two (A := fun _ => L) e) ∂Measure.infinitePi (fun _ : V =>
        Measure.infinitePi fun _ : ℤ => (PMF.uniformOfFintype L).toMeasure)
      = (∑ f, g f) / ((Fintype.card L : ℝ) ^ 2) ^ Fintype.card V := by
  set μ := Measure.infinitePi (fun _ : V =>
    Measure.infinitePi fun _ : ℤ => (PMF.uniformOfFintype L).toMeasure) with hμ
  rw [← integral_map measurable_two.aemeasurable
      (measurable_of_finite g).aestronglyMeasurable,
    integral_fintype Integrable.of_finite, Finset.sum_div]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Measure.real, Measure.map_apply measurable_two (measurableSet_singleton f), hμ, mass_two]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    inv_pow, div_eq_inv_mul]

/-- The bound of the finite sum at `κ = 1 - e^(-4)` is a bound of the mean of `e^(-4M)`. -/
lemma mean_le (head : V → L → Option V) (B : ℝ)
    (h : (∑ f : V → L × L, (1 - (1 - Real.exp (-4))) ^ marks (A := fun _ => L) head f)
        / ((Fintype.card L : ℝ) ^ 2) ^ Fintype.card V ≤ B) :
    ∫ e, Real.exp (-4 * marks (A := fun _ => L) head (two (A := fun _ => L) e))
        ∂Measure.infinitePi (fun _ : V =>
          Measure.infinitePi fun _ : ℤ => (PMF.uniformOfFintype L).toMeasure)
      ≤ B := by
  have hexp : ∀ m : ℕ, Real.exp (-4 * m) = Real.exp (-4) ^ m := fun m => by
    rw [mul_comm, Real.exp_nat_mul]
  simp only [sub_sub_cancel] at h
  simp only [hexp]
  rw [integral_two (V := V) (L := L) fun f => Real.exp (-4) ^ marks (A := fun _ => L) head f]
  exact h

end

section
variable (d : ℕ) [NeZero d] (V : Finset (Site d))

lemma head_eq (i : V) (a : Fin d × Bool) (j : V) :
    (gridNet d V).head i a = some j ↔ nbr (i : Site d) a = j.1 := by
  change (if h : nbr (i : Site d) a ∈ V then some (⟨_, h⟩ : V) else none) = some j ↔ _
  by_cases h : nbr (i : Site d) a ∈ V
  · rw [dite_eq_left h, Option.some_inj, Subtype.ext_iff]
  · rw [dite_eq_right h]
    exact iff_of_false (by simp) fun e => h (e ▸ j.2)

lemma head_inj (i : V) (a b : Fin d × Bool) (j : V) (ha : (gridNet d V).head i a = some j)
    (hb : (gridNet d V).head i b = some j) : a = b := by
  rw [head_eq] at ha hb
  exact Trap.nbr_inj _ (ha.trans hb.symm)

/-- The edges which can be marked by the walk are the nearest-neighbour edges. -/
lemma meet_eq : meetG (A := fun _ => Fin d × Bool) (gridNet d V).head = gridG d V := by
  have hrev : ∀ i j : V, (∃ a, nbr (i : Site d) a = j) → ∃ a, nbr (j : Site d) a = i := by
    rintro i j ⟨a, ha⟩
    exact ⟨Trap.rev a, by rw [← ha, Trap.nbr_rev]⟩
  ext i j
  change (i ≠ j ∧ (∃ a, (gridNet d V).head i a = some j)
      ∧ ∃ a, (gridNet d V).head j a = some i)
    ↔ (i ≠ j ∧ ((∃ a, nbr (i : Site d) a = j) ∨ ∃ a, nbr (j : Site d) a = i))
  simp only [head_eq]
  exact and_congr_right fun _ => ⟨fun h => Or.inl h.1,
    fun h => h.elim (fun h => ⟨h, hrev i j h⟩) fun h => ⟨hrev j i h, h⟩⟩

lemma card_meet : (meetG (A := fun _ => Fin d × Bool) (gridNet d V).head).edgeFinset.card
    = edges d V := by
  unfold edges
  exact congrArg Finset.card (SimpleGraph.edgeFinset_inj.2 (meet_eq d V))

omit [NeZero d] in
lemma fac_eq : 1 - (1 - Real.exp (-4)) * hit (Fintype.card (Fin d × Bool)) ^ 2 = fac d := by
  have hD : (Fintype.card (Fin d × Bool) : ℝ) = 2 * d := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring
  unfold fac
  rw [hD]

lemma dirLaw_eq : (gridNet d V).dirLaw = Measure.infinitePi (fun _ : V =>
    Measure.infinitePi fun _ : ℤ => (PMF.uniformOfFintype (Fin d × Bool)).toMeasure) := rfl

end

end NegMarksProof

open NegMarksProof in
theorem NegMarks_holds : NegMarks := by
  intro h1 h7 d _ V
  have : Nonempty (Fin d × Bool) := ⟨(⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, true)⟩
  have h := h7 h1 V (Fin d × Bool) (gridNet d V).head (head_inj d V) (1 - Real.exp (-4))
    (sub_nonneg.2 (Real.exp_le_one_iff.2 (by norm_num)))
    (sub_le_self _ (Real.exp_pos _).le)
  have h' := mean_le (V := V) (L := Fin d × Bool) (gridNet d V).head _ h
  rw [card_meet, fac_eq] at h'
  rw [dirLaw_eq]
  exact h'

end ArwHighDim.Strict
