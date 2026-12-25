import StoredChipsThreshold.StageMeasurability

/-!
What the two stages have read. The set of the directions on which the second stage has
done at least `k / 16` visits at every site is described by the jumps of the two stages and the used
directions; and after it, the directions that are not used and the later heights are fresh.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule State Heights)

namespace HeightStacks.Threshold.LargeJumps

variable {d : ℕ} {R : Rule}

/-- An event of the directions alone has the same probability under both laws. -/
lemma stack_fst [NeZero d] (x0 : Site d → Fin (R.B + 1)) (X : Set (DirSt d)) :
    stackLaw R d x0 {ω | ω.1 ∈ X} = dirLaw d X := by
  have h : {ω : DirSt d × HtSt R d | ω.1 ∈ X} = X ×ˢ Set.univ := by
    ext ω
    simp
  rw [h, stackLaw, Measure.prod_prod, measure_univ, mul_one]

/-! ### The set of what was read -/

/-- What was read, the numbers `p.1` of the first stage, `p.2.1` of both and the used directions
`p.2.2`: the arrivals are `p.2.1 + B`, and the second stage has done at least `k / 16` visits. -/
def readSet (B : ℕ) (Q : Finset (Site d)) (h : Site d → ℕ) (k : ℝ) :
    Set ((Site d → ℕ) × (Site d → ℕ) × DirSt d) :=
  {p | ∀ x ∈ Q, p.2.1 x + B = h x + deliver Q p.2.2 p.2.1 x
    ∧ k / 16 ≤ ((p.2.1 x - p.1 x : ℕ) : ℝ)}

/-- The directions whose read part is in `readSet`. -/
def readEv [NeZero d] (B : ℕ) (Q : Finset (Site d)) (h : Site d → ℕ) (k : ℝ) : Set (DirSt d) :=
  {e | (firstJ B Q h e, bothJ B Q h e, usedDirs e (bothJ B Q h e)) ∈ readSet B Q h k}

lemma measurableSet_readSet (B : ℕ) (Q : Finset (Site d)) (h : Site d → ℕ) (k : ℝ) :
    MeasurableSet (readSet B Q h k) := by
  have hrw : readSet B Q h k = ⋂ x ∈ Q,
      ({p | p.2.1 x + B = h x + deliver Q p.2.2 p.2.1 x}
        ∩ {p | k / 16 ≤ ((p.2.1 x - p.1 x : ℕ) : ℝ)}) := by
    ext p
    simp only [readSet, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [hrw]
  refine MeasurableSet.biInter Q.countable_toSet fun x _ => MeasurableSet.inter ?_ ?_
  · have hJ : Measurable fun p : (Site d → ℕ) × (Site d → ℕ) × DirSt d => p.2.1 :=
      measurable_snd.fst
    exact measurableSet_eq_fun
      ((measurable_of_countable fun n : ℕ => n + B).comp ((measurable_pi_apply x).comp hJ))
      ((measurable_of_countable fun n : ℕ => h x + n).comp
        (measurable_deliver_rand (β := (Site d → ℕ) × (Site d → ℕ) × DirSt d)
          measurable_snd.snd hJ Q x))
  · refine measurableSet_le measurable_const ?_
    exact Measurable.comp (g := fun q : ℕ × ℕ => ((q.1 - q.2 : ℕ) : ℝ))
      (f := fun p : (Site d → ℕ) × (Site d → ℕ) × DirSt d => (p.2.1 x, p.1 x))
      (measurable_of_countable _)
      (((measurable_pi_apply x).comp measurable_snd.fst).prodMk
        ((measurable_pi_apply x).comp measurable_fst))

lemma measurableSet_readEv [NeZero d] (B : ℕ) (Q : Finset (Site d)) (h : Site d → ℕ) (k : ℝ) :
    MeasurableSet (readEv B Q h k) := by
  have hused : Measurable fun e : DirSt d => usedDirs e (bothJ B Q h e) := by
    refine Measurable.of_eval fun x => Measurable.of_eval fun j => ?_
    exact Measurable.ite (measurableSet_lt measurable_const
        ((measurable_pi_apply x).comp (measurable_bothJ B Q h)))
      ((measurable_pi_apply j).comp (measurable_pi_apply x)) measurable_const
  exact (measurable_firstJ B Q h).prodMk ((measurable_bothJ B Q h).prodMk hused)
    (measurableSet_readSet B Q h k)

lemma deliver_usedDirs [NeZero d] (V : Finset (Site d)) (e : DirSt d) (u : Site d → ℕ)
    (x : Site d) : deliver V (usedDirs e u) u x = deliver V e u x := by
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold sentTo
  refine congrArg Finset.card (Finset.filter_congr fun j hj => ?_)
  rw [usedDirs, ite_eq_left (Finset.mem_range.1 hj)]

/-- On the set, the arrivals are the jumps of both stages plus `B`, and there are many visits. -/
lemma of_mem_readEv [NeZero d] {B : ℕ} {Q : Finset (Site d)} {h : Site d → ℕ} {k : ℝ}
    {e : DirSt d} (he : e ∈ readEv B Q h k) {x : Site d} (hx : x ∈ Q) :
    bothA B Q h e x = firstJ B Q h e x + (secondVisits B Q h e x).toNat + B ∧
      k / 16 ≤ ((secondVisits B Q h e x).toNat : ℝ) := by
  obtain ⟨h1, h2⟩ := he x hx
  dsimp only at h1 h2
  rw [deliver_usedDirs] at h1
  refine ⟨?_, ?_⟩
  · rw [bothA, ite_eq_left hx, ← h1]
    rfl
  · have h3 : bothJ B Q h e x - firstJ B Q h e x = (secondVisits B Q h e x).toNat :=
      Nat.add_sub_cancel_left _ _
    rwa [h3] at h2

lemma mem_readEv [NeZero d] {B : ℕ} {Q : Finset (Site d)} {h : Site d → ℕ} {k : ℝ}
    {e : DirSt d} (h1 : ∀ x ∈ Q, bothJ B Q h e x + B = bothA B Q h e x)
    (h2 : ∀ x ∈ Q, k / 16 ≤ ((secondVisits B Q h e x).toNat : ℝ)) : e ∈ readEv B Q h k := by
  intro x hx
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [deliver_usedDirs, h1 x hx, bothA, ite_eq_left hx]
  · have h3 : bothJ B Q h e x - firstJ B Q h e x = (secondVisits B Q h e x).toNat :=
      Nat.add_sub_cancel_left _ _
    rw [h3]
    exact h2 x hx

/-! ### The run that goes on from there -/

/-- The directions that are not used and the heights after the arrivals of the two stages. -/
noncomputable def rest (Q : Finset (Site d)) (h : Site d → ℕ) (ω : DirSt d × HtSt R d) :
    DirSt d × HtSt R d :=
  (after ω.1 (bothJ R.B Q h ω.1), after ω.2 (bothA R.B Q h ω.1))

lemma measurable_rest (Q : Finset (Site d)) (h : Site d → ℕ) :
    Measurable (rest (R := R) Q h) :=
  (measurable_after_rand measurable_fst
      ((measurable_bothJ R.B Q h).comp measurable_fst)).prodMk
    (measurable_after_rand measurable_snd ((measurable_bothA R.B Q h).comp measurable_fst))

/-- The read set, and the heights `y` after the arrivals. -/
def readHt [NeZero d] (Q : Finset (Site d)) (h : Site d → ℕ) (k : ℝ) (y : Q → Fin (R.B + 1)) :
    Set (DirSt d × HtSt R d) :=
  {ω | ω.1 ∈ readEv R.B Q h k ∧ ∀ x ∈ Q, ω.2 x (bothA R.B Q h ω.1 x) = extend y 0 x}

/-- Given what was read, the run that goes on is a run from the heights `y`. -/
lemma rest_le (h7 : FreshAfterStages) [NeZero d] (Q : Finset (Site d)) (h : Site d → ℕ) (k : ℝ)
    (y : Q → Fin (R.B + 1)) (W : Set (DirSt d × HtSt R d)) :
    stackLaw R d (fun _ => 0) (readHt Q h k y ∩ rest Q h ⁻¹' W)
      ≤ stackLaw R d (fun _ => 0) (readHt Q h k y) * stackLaw R d (extend y 0) W := by
  set E := readHt (R := R) Q h k y with hE
  set P := stackLaw R d (fun _ => 0) with hP
  have : IsProbabilityMeasure P := by
    rw [hP, stackLaw]
    infer_instance
  have hfin : IsFiniteMeasure (P E • dirLaw d) := Measure.smul_finite _ (measure_ne_top _ _)
  set μ := Measure.map (rest Q h) (P.restrict E) with hμ
  have happ : ∀ X : Set (DirSt d × HtSt R d), MeasurableSet X → μ X = P (rest Q h ⁻¹' X ∩ E) := by
    intro X hX
    rw [hμ, Measure.map_apply (measurable_rest Q h) hX,
      Measure.restrict_apply (measurable_rest Q h hX)]
  have hx0 : (fun x => if x ∈ Q then extend y 0 x else 0) = extend y (0 : Fin (R.B + 1)) := by
    funext x
    unfold extend
    split_ifs <;> rfl
  have hprod : (P E • dirLaw d).prod (heightLaw R d (extend y 0)) = μ := by
    refine Measure.prod_eq fun D H hD hH => ?_
    rw [happ _ (hD.prod hH), Set.inter_comm, Measure.smul_apply, smul_eq_mul, mul_assoc]
    have h1 := h7 R d Q h (readSet R.B Q h k) (extend y 0) D H (measurableSet_readSet _ _ _ _)
      hD hH
    rw [hx0] at h1
    exact h1
  have hμW : ∀ X : Set (DirSt d × HtSt R d), μ X = P E * stackLaw R d (extend y 0) X := by
    intro X
    rw [← hprod, Measure.prod_smul_left, Measure.smul_apply, smul_eq_mul, stackLaw]
  set W' := toMeasurable (stackLaw R d (extend y 0)) W with hW'
  calc P (E ∩ rest Q h ⁻¹' W) ≤ P (rest Q h ⁻¹' W' ∩ E) := by
        rw [Set.inter_comm]
        exact measure_mono (Set.inter_subset_inter_left _
          (Set.preimage_mono (subset_toMeasurable _ _)))
    _ = μ W' := (happ _ (measurableSet_toMeasurable _ _)).symm
    _ = P E * stackLaw R d (extend y 0) W := by rw [hμW, hW', measure_toMeasurable]

end HeightStacks.Threshold.LargeJumps
