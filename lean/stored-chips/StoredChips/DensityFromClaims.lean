import StoredChips.Claims

/-!
The density theorem from the statements of `Claims.lean`. The proof uses `P3a1`, `P5b`, `SP6`, `SC2`,
`SC3`, `SP7` and `SC4`; the other statements serve these.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity
open ArwStacks (relabel)
open StoredChips (Rule State Heights IsStationary)

namespace HeightStacks

section
variable {Ht : Type} [Alphabet Ht] [MeasurableSpace Ht] {V : Type} [Fintype V] [DecidableEq V] {A : V → Type}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

omit [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] in
lemma stat_le_one (net : Net V A) (ν : Measure (Bits Ht V)) (E : Set (V → Ht)) :
    net.stat ν E ≤ 1 := by
  have : IsZeroOrProbabilityMeasure (net.stat ν) := by
    unfold Net.stat Net.lawF
    infer_instance
  exact prob_le_one

end

variable {R : Rule} {d : ℕ} [NeZero d]

/-- The weights `statVec` give every event the probability of the terminal law. -/
lemma prob_statVec (V : Finset (Site d)) (E : Set (Heights R V)) :
    StoredChips.prob (statVec R V) E = ((gridNet d V).stat (nuK R V) E).toReal := by
  have h1 : ∀ E, (gridNet d V).stat (nuK R V) E ≠ ∞ := fun E =>
    ((stat_le_one _ _ E).trans_lt ENNReal.one_lt_top).ne
  rw [← Measure.tsum_indicator_apply_singleton _ E (Set.toFinite _).measurableSet, tsum_fintype,
    ENNReal.toReal_sum]
  · unfold StoredChips.prob
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ E
    · simp only [Set.indicator_of_mem hy, statVec]
    · simp only [Set.indicator_of_notMem hy, ENNReal.toReal_zero]
  · intro y _
    by_cases hy : y ∈ E
    · simp only [Set.indicator_of_mem hy]
      exact h1 _
    · simp only [Set.indicator_of_notMem hy]
      exact ENNReal.zero_ne_top

omit [NeZero d] in
/-- The cube with the corner `z` is a translate of the cube at the origin. -/
lemma cube_eq (z : Site d) (m : ℕ) : StoredChips.cube z m = ArwDensity.shift d z (cube d m) := by
  ext x
  unfold StoredChips.cube ArwDensity.shift ArwDensity.cube
  rw [Finset.mem_map_equiv]
  simp only [Fintype.mem_piFinset, Finset.mem_Ico]
  refine forall_congr' fun i => ?_
  have : (Equiv.addRight z).symm x i = x i - z i := by
    rw [Equiv.addRight_symm]
    simp [sub_eq_add_neg]
  rw [this]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

omit [NeZero d] in
lemma card_shift_cube (z : Site d) (m : ℕ) :
    ((ArwDensity.shift d z (cube d m)).card : ℝ) = (m : ℝ) ^ d := by
  have h : (ArwDensity.shift d z (cube d m)).card = (cube d m).card := Finset.card_map _
  rw [h]
  simp [cube, Fintype.card_piFinset]

/-- The average height on a translate of a cube, under the stationary law, is that on the cube. -/
lemma prob_average (h3a : P3a1) (h5 : P5b) (h6 : SP6) (h4 : SC4) (ρ δ : ℝ) (z : Site d) (m : ℕ)
    (V : Finset (Site d)) (hV : V = ArwDensity.shift d z (cube d m)) (hne : V.Nonempty)
    (p : Heights R V → ℝ) (hp : IsStationary p) :
    StoredChips.prob p {y | δ < |StoredChips.average y - ρ|}
      = ((gridNet d (cube d m)).stat (nuK R (cube d m))
          {η | δ < |(∑ x, bitReal (η x)) / (m : ℝ) ^ d - ρ|}).toReal := by
  subst hV
  rw [h6 R d _ hne p _ hp (h5 R d _ hne).2, prob_statVec]
  obtain ⟨e, -, he⟩ := ((h4 _).2 _ (h3a.1 R).2).2.2.2.2.2 d (cube d m) z
  have he' : (gridNet d (ArwDensity.shift d z (cube d m))).stat (nuK R _)
      = Measure.map (relabel e) ((gridNet d (cube d m)).stat (nuK R _)) := he
  rw [he', Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
  congr 2
  ext η
  have hsum : ∑ x, (((relabel e η x : Fin (R.B + 1)) : ℕ) : ℝ) = ∑ x, bitReal (η x) :=
    Equiv.sum_comp e.symm fun x => bitReal (η x)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, StoredChips.average, hsum, card_shift_cube]

/-- The density theorem from the claims. -/
theorem densityTheorem_of (h3a : P3a1) (h5 : P5b) (h6 : SP6) (h4 : SC4) (h2 : SC2)
    (h3 : SC3) (h7 : SP7) :
    StoredChips.DensityTheorem := by
  intro R d _
  refine ⟨fun V hV => ⟨statVec R V, (h5 R d V hV).2, fun p hp =>
    h6 R d V hV p _ hp (h5 R d V hV).2⟩, ?_⟩
  obtain ⟨ρ, hρ, r, hr, hyp⟩ := h2 _ _ (h3a.1 R).2 R.one_le d
  have hbox : BoxConcentration d (fun V => nuK R V) ρ := h3 _ _ (h3a.1 R).2 R.one_le d ρ hρ r hr hyp
  refine ⟨ρ, h7 R d ρ hbox, hρ.2, fun δ hδ => ?_⟩
  obtain ⟨c, hc, n0, hn⟩ := hbox δ hδ
  refine ⟨Real.exp (c * (n0 : ℝ) ^ d), c, Real.exp_pos _, hc, fun z m hm p hp => ?_⟩
  have hne : (StoredChips.cube z m).Nonempty := by
    refine ⟨z, ?_⟩
    simp only [StoredChips.cube, Fintype.mem_piFinset, Finset.mem_Ico]
    exact fun i => ⟨le_rfl, by linarith [(Nat.one_le_cast (α := ℤ)).2 hm]⟩
  rw [prob_average h3a h5 h6 h4 ρ δ z m _ (cube_eq z m) hne p hp]
  rcases le_or_gt n0 m with h | h
  · refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hn m h)).trans ?_
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (by positivity))
  · refine (ENNReal.toReal_mono ENNReal.one_ne_top (stat_le_one _ _ _)).trans ?_
    rw [ENNReal.toReal_one, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have : (m : ℝ) ^ d ≤ (n0 : ℝ) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 h.le) d
    nlinarith

end HeightStacks
