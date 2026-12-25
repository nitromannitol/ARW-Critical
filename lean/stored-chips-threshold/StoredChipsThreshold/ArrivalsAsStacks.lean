import StoredChipsThreshold.InputLaw
import StoredChipsThreshold.JumpCountFacts
import StoredChipsThreshold.PotentialFacts
import StoredChips.MarkovProperty

/-!
`ArrivalsAsStacks`. The statement of the threshold takes in arrivals one by one and
reads the heights from independent maps; the claims use jump counts, directions and heights. The
heights that independent maps give are the chain of the rule, and the two kinds of legal lists have
the same largest numbers of jumps.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule Stacks stacksLaw heightAfter sent Legal centred)

namespace HeightStacks.Threshold

variable {R : Rule} {d : ℕ}

/-! ### The law of the heights -/

/-- The heights at one site, read from the maps there. -/
private def run (m : ℕ → Fin (R.B + 1) → Fin (R.B + 1)) : ℕ → Fin (R.B + 1)
  | 0 => 0
  | a + 1 => m a (run m a)

private lemma run_eq (σ : Stacks R d) (x : Site d) : run (σ.1 x) = heightAfter σ x := by
  funext a
  induction a with
  | zero => rfl
  | succ a ih => exact congrArg (σ.1 x a) ih

private lemma measurable_run : Measurable (run (R := R)) := by
  refine measurable_pi_iff.2 fun a => ?_
  induction a with
  | zero => exact measurable_const
  | succ a ih =>
    exact (measurable_of_countable fun p : (Fin (R.B + 1) → Fin (R.B + 1)) × Fin (R.B + 1) =>
      p.1 p.2).comp ((measurable_pi_apply a).prodMk ih)

/-- The law of the maps at one site. -/
private noncomputable def mapLaw (R : Rule) : Measure (ℕ → Fin (R.B + 1) → Fin (R.B + 1)) :=
  Measure.infinitePi fun _ : ℕ => Measure.pi fun h : Fin (R.B + 1) => (R.K h).toMeasure

private instance : IsProbabilityMeasure (mapLaw R) := by
  unfold mapLaw
  infer_instance

/-- The cylinders of the heights are products over the numbers of the maps. -/
private lemma run_cylinder (n : ℕ) (v : ℕ → Fin (R.B + 1)) (h0 : v 0 = 0) :
    run (R := R) ⁻¹' initialCylinder n v
      = Set.pi (Finset.range n : Set ℕ) fun a => {g | g (v a) = v (a + 1)} := by
  ext m
  simp only [Set.mem_preimage, initialCylinder, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range,
    Set.mem_Iio]
  refine ⟨fun h a ha => ?_, fun h j hj => ?_⟩
  · rw [← h a ha.le, ← h (a + 1) ha]
    rfl
  · induction j with
    | zero => exact h0.symm
    | succ j ih =>
      rw [← h j hj, ← ih (Nat.le_of_succ_le hj)]
      rfl

private lemma map_run : (mapLaw R).map run = chainLaw R 0 := by
  have : IsProbabilityMeasure (chainLaw R 0) := by
    unfold chainLaw
    infer_instance
  have : IsProbabilityMeasure ((mapLaw R).map run) := inferInstance
  refine ext_of_initialCylinder (fun n v => ?_) (by rw [measure_univ, measure_univ])
  have hm : MeasurableSet (initialCylinder n v) := by
    simp only [initialCylinder, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurableSet_singleton (v j)).preimage (measurable_pi_apply j)
  rw [Measure.map_apply measurable_run hm, chainLaw_initialCylinder]
  by_cases h0 : v 0 = 0
  · rw [ite_eq_left h0, one_mul, run_cylinder n v h0]
    have hpi := Measure.infinitePi_pi (s := Finset.range n)
      (fun _ : ℕ => Measure.pi fun h : Fin (R.B + 1) => (R.K h).toMeasure)
      (t := fun a => {g | g (v a) = v (a + 1)}) fun a _ =>
        (measurableSet_singleton (v (a + 1))).preimage (measurable_pi_apply (v a))
    refine hpi.trans (Finset.prod_congr rfl fun a _ => ?_)
    have h1 := (measurePreserving_eval (fun h : Fin (R.B + 1) => (R.K h).toMeasure)
      (v a)).measure_preimage (measurableSet_singleton (v (a + 1))).nullMeasurableSet
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h1
    exact h1
  · rw [ite_eq_right h0, zero_mul]
    refine measure_mono_null (fun m hm => h0 ?_) measure_empty
    exact (hm 0 (Nat.zero_le n)).symm

private lemma measurePreserving_heights [NeZero d] :
    MeasurePreserving (fun σ : Stacks R d => (σ.2, heightAfter σ)) (stacksLaw R d)
      (stackLaw R d fun _ => 0) := by
  have h1 : MeasurePreserving (fun (m : Site d → ℕ → Fin (R.B + 1) → Fin (R.B + 1)) x => run (m x))
      (Measure.infinitePi fun _ => mapLaw R) (heightLaw R d fun _ => 0) := by
    refine ⟨Measurable.of_eval fun x => measurable_run.comp (measurable_pi_apply x), ?_⟩
    rw [Measure.infinitePi_map_pi _ fun _ => measurable_run]
    exact congrArg (fun ν => Measure.infinitePi fun _ : Site d => ν) map_run
  have hp : IsProbabilityMeasure (dirLaw d) := by
    unfold dirLaw
    infer_instance
  have hq : IsProbabilityMeasure (heightLaw R d fun _ => 0) := by
    rw [← h1.map_eq]
    infer_instance
  have h2 := ((MeasurePreserving.id (dirLaw d)).prod h1).comp
    (Measure.measurePreserving_swap (μ := Measure.infinitePi fun _ : Site d => mapLaw R)
      (ν := dirLaw d))
  have e : (fun σ : Stacks R d => (σ.2, heightAfter σ))
      = Prod.map id (fun (m : Site d → ℕ → Fin (R.B + 1) → Fin (R.B + 1)) x => run (m x))
        ∘ Prod.swap := funext fun σ => Prod.ext rfl (funext fun x => (run_eq σ x).symm)
  rw [e]
  exact h2

/-! ### The two kinds of legal lists -/

private lemma forall_take_concat {α : Type*} {P : List α → α → Prop} {l : List α} {a : α} :
    (∀ (k : ℕ) (hk : k < (l ++ [a]).length), P ((l ++ [a]).take k) (l ++ [a])[k])
      ↔ (∀ (k : ℕ) (hk : k < l.length), P (l.take k) l[k]) ∧ P l a := by
  refine ⟨fun h => ⟨fun k hk => ?_, ?_⟩, fun ⟨h1, h2⟩ k hk => ?_⟩
  · have := h k (by rw [List.length_append]; omega)
    rwa [List.take_append_of_le_length hk.le, List.getElem_append_left hk] at this
  · have := h l.length (by simp)
    simpa using this
  · rcases Nat.lt_or_ge k l.length with h | h
    · rw [List.take_append_of_le_length h.le, List.getElem_append_left h]
      exact h1 k h
    · obtain rfl : k = l.length := by
        rw [List.length_append, List.length_singleton] at hk
        omega
      simpa using h2

/-- If the heights start at `0` and rise by at most `1`, every arrival is sent or stored. -/
lemma needed_add {B : ℕ} {s : ℕ → Fin (B + 1)} (h0 : s 0 = 0)
    (h : ∀ n, (s (n + 1) : ℕ) ≤ (s n : ℕ) + 1) (n : ℕ) : needed s n + (s n : ℕ) = n := by
  induction n with
  | zero => simp [needed, h0]
  | succ n ih =>
    have h1 : needed s (n + 1) = needed s n + ((s n : ℕ) + 1 - (s (n + 1) : ℕ)) :=
      Finset.sum_range_succ _ _
    have := h n
    omega

section Lists

variable {V : Finset (Site d)} {t : Site d → ℕ} {σ : Stacks R d}

private lemma sent_eq (hσ : FromZero (heightAfter σ)) (x : Site d) (a : ℕ) :
    sent σ x a = needed (heightAfter σ x) a := by
  have := needed_add (hσ x).1 (hσ x).2 a
  unfold sent
  omega

private lemma arrived_eq (l : List (Site d)) (x : Site d) : StoredChips.arrived V t σ l x
    = t x + deliver V σ.2 (fun y => sent σ y (l.count y)) x := rfl

private lemma legal_concat {l : List (Site d)} {y : Site d} : Legal V t σ (l ++ [y])
    ↔ Legal V t σ l ∧ y ∈ V ∧ l.count y < StoredChips.arrived V t σ l y :=
  forall_take_concat (P := fun m x => x ∈ V ∧ m.count x < StoredChips.arrived V t σ m x)

private lemma legalList_concat {B : ℕ} {e : DirSt d} {b : Site d → ℕ → Fin (B + 1)}
    {l : List (Site d)} {y : Site d} : LegalList V t e b (l ++ [y])
    ↔ LegalList V t e b l ∧ y ∈ V
      ∧ l.count y < needed (b y) (t y + deliver V e (fun z => l.count z) y) :=
  forall_take_concat (P := fun m x => x ∈ V
    ∧ m.count x < needed (b x) (t x + deliver V e (fun z => m.count z) x))

private lemma sent_mono (hσ : FromZero (heightAfter σ)) (x : Site d) : Monotone (sent σ x) :=
  fun a a' h => by
    rw [sent_eq hσ, sent_eq hσ]
    exact needed_mono _ h

/-- What a legal list of arrivals sends is below every solution of the inequality for the jumps. -/
private lemma sent_le (hσ : FromZero (heightAfter σ)) {u : Site d → ℕ∞}
    (hu : required V t σ.2 (heightAfter σ) u ≤ u) (l : List (Site d)) (hl : Legal V t σ l) :
    ∀ x, (sent σ x (l.count x) : ℕ∞) ≤ u x := by
  induction l using List.reverseRecOn with
  | nil => simp [sent]
  | append_singleton l y ih =>
    obtain ⟨h1, hy, hc⟩ := legal_concat.1 hl
    intro x
    by_cases hx : x = y
    · subst hx
      have h2 : (l ++ [x]).count x = l.count x + 1 := by simp
      rw [h2, sent_eq hσ]
      refine le_trans ?_ (hu x)
      rw [required, ite_eq_left hy]
      refine le_trans (Nat.cast_le.2 (needed_mono _ hc)) (le_upto ?_)
      rw [arrived_eq, deliver]
      push_cast
      gcongr with z hz
      exact le_upto (ih h1 z)
    · have h2 : (l ++ [y]).count x = l.count x := by
        rw [List.count_append, List.count_eq_zero_of_not_mem (l := [y]) (by simpa using hx),
          add_zero]
      rw [h2]
      exact ih h1 x

/-- A site of `V` can take in all that has come to it. -/
private lemma legal_replicate (hσ : FromZero (heightAfter σ)) {m : List (Site d)}
    (hm : Legal V t σ m) {y : Site d} (hy : y ∈ V) (j : ℕ)
    (hj : j ≤ StoredChips.arrived V t σ m y - m.count y) :
    Legal V t σ (m ++ List.replicate j y) := by
  induction j with
  | zero => simpa using hm
  | succ j ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    refine legal_concat.2 ⟨ih (by omega), hy, ?_⟩
    rw [List.count_append, List.count_replicate_self]
    refine lt_of_lt_of_le (by omega : m.count y + j < StoredChips.arrived V t σ m y) ?_
    rw [arrived_eq, arrived_eq]
    refine Nat.add_le_add_left (Finset.sum_le_sum fun z _ => sentTo_mono _ _ _ ?_) _
    refine sent_mono hσ z ?_
    rw [List.count_append]
    exact Nat.le_add_right _ _

/-- For every legal list of jumps some legal list of arrivals sends at least as much. -/
private lemma exists_legal (hσ : FromZero (heightAfter σ)) (l : List (Site d))
    (hl : LegalList V t σ.2 (heightAfter σ) l) :
    ∃ m, Legal V t σ m ∧ ∀ x, l.count x ≤ sent σ x (m.count x) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨[], fun k hk => absurd hk (Nat.not_lt_zero k), fun x => by simp⟩
  | append_singleton l y ih =>
    obtain ⟨h1, hy, hc⟩ := legalList_concat.1 hl
    obtain ⟨m, hm, hle⟩ := ih h1
    set a := StoredChips.arrived V t σ m y with ha
    have hcount : ∀ z, m.count z ≤ (m ++ List.replicate (a - m.count y) y).count z := fun z => by
      rw [List.count_append]
      exact Nat.le_add_right _ _
    refine ⟨_, legal_replicate hσ hm hy (a - m.count y) le_rfl, fun x => ?_⟩
    by_cases hx : x = y
    · subst hx
      have h2 : (l ++ [x]).count x = l.count x + 1 := by simp
      have h3 : a ≤ (m ++ List.replicate (a - m.count x) x).count x := by
        rw [List.count_append, List.count_replicate_self]
        omega
      rw [h2, sent_eq hσ]
      refine hc.trans_le (needed_mono _ (le_trans ?_ h3))
      rw [ha, arrived_eq]
      exact Nat.add_le_add_left (Finset.sum_le_sum fun z _ => sentTo_mono _ _ _ (hle z)) _
    · rw [List.count_append, List.count_eq_zero_of_not_mem (l := [y]) (by simpa using hx), add_zero]
      exact (hle x).trans (sent_mono hσ x (hcount x))

end Lists

private lemma jumps_eq (h8 : LegalListSupremum) [NeZero d] {σ : Stacks R d}
    (hσ : FromZero (heightAfter σ))
    (V : Finset (Site d)) (t : Site d → ℕ) (x : Site d) :
    StoredChips.jumps V t σ x = jumps V t σ.2 (heightAfter σ) x := by
  refine le_antisymm (iSup₂_le fun l hl => sent_le hσ (required_jumps V t _ _).le l hl x) ?_
  rw [(h8 R d V t σ.2 (heightAfter σ)).1 x]
  refine iSup₂_le fun l hl => ?_
  obtain ⟨m, hm, hle⟩ := exists_legal hσ l hl
  exact le_iSup₂_of_le (f := fun (l : List (Site d)) (_ : Legal V t σ l) =>
    (sent σ x (l.count x) : ℕ∞)) m hm (Nat.cast_le.2 (hle x))

/-- Fixation is the same for the maps and for directions and heights, for independent numbers of
particles with any common law `ν`. -/
theorem fixates_iff_of_law (h8 : LegalListSupremum) (R : Rule) (d : ℕ) [NeZero d] (ν : Measure ℕ)
    [IsProbabilityMeasure ν] :
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : Site d => ν).prod (stacksLaw R d),
        ∃ M : ℕ, ∀ n : ℕ, StoredChips.jumps (centred 0 n) ω.1 ω.2 0 ≤ M) ↔
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : Site d => ν).prod (stackLaw R d fun _ => 0),
        ∃ M : ℕ, ∀ n : ℕ, jumps (centred 0 n) ω.1 ω.2.1 ω.2.2 0 ≤ M := by
  have hmp := measurePreserving_heights (R := R) (d := d)
  have h0 : ∀ᵐ ω ∂stackLaw R d fun _ => 0, FromZero ω.2 := LargeJumps.ae_fromZero
  have hq : IsProbabilityMeasure (stacksLaw R d) := by
    unfold stacksLaw
    infer_instance
  have hr : IsProbabilityMeasure (stackLaw R d fun _ => 0) := by
    rw [← hmp.map_eq]
    infer_instance
  have h1 := (MeasurePreserving.id (Measure.infinitePi fun _ : Site d => ν)).prod hmp
  have hS : MeasurableSet {ω : (Site d → ℕ) × DirSt d × HtSt R d |
      ∃ M : ℕ, ∀ n : ℕ, jumps (centred 0 n) ω.1 ω.2.1 ω.2.2 0 ≤ M} := by
    simp only [Set.ofPred_exists, Set.ofPred_forall]
    exact MeasurableSet.iUnion fun M => MeasurableSet.iInter fun n =>
      measurable_jumps (centred 0 n) 0 (MeasurableSet.of_discrete (s := Set.Iic (M : ℕ∞)))
  rw [← h1.map_eq, ae_map_iff h1.measurable.aemeasurable hS]
  refine Filter.eventually_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hmp.quasiMeasurePreserving.ae h0)]
    with ω hω
  exact exists_congr fun M => forall_congr' fun n => by
    rw [jumps_eq h8 hω]
    rfl

/-- `ArrivalsAsStacks`. Of the premises of the implication only `LegalListSupremum` is needed; the
measurability of the jump counts is part of `JumpCountFacts.lean`. -/
theorem arrivalsAsStacks_holds : LegalListSupremum → Iid.ArrivalsAsStacks := fun h8 R d _ =>
  ⟨measurePreserving_heights, LargeJumps.ae_fromZero, fun _ hσ V t x => jumps_eq h8 hσ V t x,
    fun ν _ => fixates_iff_of_law h8 R d ν⟩

end HeightStacks.Threshold
