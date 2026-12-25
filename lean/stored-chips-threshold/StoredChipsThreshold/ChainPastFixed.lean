import StoredChipsThreshold.ChainsCutInTime

/-!
One height chain with its whole past fixed. If an event is decided by the heights up to the time `n`
and gives the height `k` at the time `n`, then on this event the chain goes on afresh from `k`
(`chainLaw_past`); in particular the next height has the law `K(k, ·)` (`chainLaw_past_step`).
`chainLaw_cut` fixes the height at the time `n` only.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open StoredChips (Rule)

namespace HeightStacks.Threshold

/-- The event `G` is decided by the entries up to `n`. -/
def ReadsUpTo {β : Type*} (n : ℕ) (G : Set (ℕ → β)) : Prop :=
  ∀ s s' : ℕ → β, (∀ j ≤ n, s j = s' j) → s ∈ G → s' ∈ G

/-- The initial segment `v`, continued by the constant `k`. -/
private def pad {β : Type*} (n : ℕ) (k : β) (v : Fin (n + 1) → β) : ℕ → β :=
  fun j => if hj : j < n + 1 then v ⟨j, hj⟩ else k

private lemma pad_apply {β : Type*} {n : ℕ} (k : β) (v : Fin (n + 1) → β) (i : Fin (n + 1)) :
    pad n k v i = v i := dite_eq_left i.2

private lemma measurableSet_piece {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (n : ℕ) (w : ℕ → β) : MeasurableSet {s : ℕ → β | ∀ j ≤ n, s j = w j} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_at j (w j)

/-- Such an event is the disjoint union of finitely many initial segments. -/
private lemma eq_iUnion_piece {β : Type*} [Fintype β] {n : ℕ} (k : β) {G : Set (ℕ → β)}
    (hG : ReadsUpTo n G) :
    G = ⋃ v ∈ Finset.univ.filter (fun v : Fin (n + 1) → β => pad n k v ∈ G),
      {s | ∀ j ≤ n, s j = pad n k v j} := by
  ext s
  rw [Set.mem_iUnion₂]
  constructor
  · intro hs
    have h : ∀ j ≤ n, s j = pad n k (fun i => s i) j := fun j hj =>
      (pad_apply k (fun i : Fin (n + 1) => s i) ⟨j, Nat.lt_succ_of_le hj⟩).symm
    exact ⟨fun i => s i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hG s _ h hs⟩, h⟩
  · rintro ⟨v, hv, h⟩
    exact hG _ s (fun j hj => (h j hj).symm) (Finset.mem_filter.1 hv).2

theorem ReadsUpTo.measurableSet {β : Type*} [Fintype β] [Nonempty β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {n : ℕ} {G : Set (ℕ → β)} (hG : ReadsUpTo n G) :
    MeasurableSet G := by
  rw [eq_iUnion_piece (Classical.arbitrary β) hG]
  exact Finset.measurableSet_biUnion _ fun v _ => measurableSet_piece n _

/-- The Markov property with the whole past: on an event that is decided by the heights up to `n`
and has the height `k` there, the chain goes on afresh from `k`. -/
theorem chainLaw_past (R : Rule) (h k : Fin (R.B + 1)) (n : ℕ) {G : Set (ℕ → Fin (R.B + 1))}
    (hG : ReadsUpTo n G) (hk : ∀ s ∈ G, s n = k) {A : Set (ℕ → Fin (R.B + 1))}
    (hA : MeasurableSet A) :
    chainLaw R h {s | s ∈ G ∧ (fun j => s (n + j)) ∈ A} = chainLaw R h G * chainLaw R k A := by
  let F : Finset (Fin (n + 1) → Fin (R.B + 1)) := Finset.univ.filter fun v => pad n k v ∈ G
  let P : (Fin (n + 1) → Fin (R.B + 1)) → Set (ℕ → Fin (R.B + 1)) :=
    fun v => {s | ∀ j ≤ n, s j = pad n k v j}
  have hU : G = ⋃ v ∈ F, P v := eq_iUnion_piece k hG
  have hP : ∀ v, MeasurableSet (P v) := fun v => measurableSet_piece n _
  have hshift : Measurable fun (s : ℕ → Fin (R.B + 1)) (j : ℕ) => s (n + j) :=
    Measurable.of_eval fun j => measurable_pi_apply (n + j)
  have hA' : MeasurableSet {s : ℕ → Fin (R.B + 1) | (fun j => s (n + j)) ∈ A} := by
    have h1 := hshift hA
    exact h1
  have hdis : ∀ v v', v ≠ v' → Disjoint (P v) (P v') := fun v v' hv =>
    Set.disjoint_left.2 fun s hs hs' => hv (funext fun i => by
      have h1 := (hs i (Nat.le_of_lt_succ i.2)).symm.trans (hs' i (Nat.le_of_lt_succ i.2))
      rwa [pad_apply, pad_apply] at h1)
  have h1 : ∀ v ∈ F, chainLaw R h ({s | (fun j => s (n + j)) ∈ A} ∩ P v)
      = chainLaw R h (P v) * chainLaw R k A := fun v hv => by
    have h2 := DFunLike.congr_fun (chainMarkovProperty_holds R h n (pad n k v)) A
    rw [Measure.map_apply hshift hA, Measure.restrict_apply (hshift hA), Measure.smul_apply,
      smul_eq_mul, hk _ (Finset.mem_filter.1 hv).2] at h2
    exact h2
  have h3 : chainLaw R h G = ∑ v ∈ F, chainLaw R h (P v) := by
    conv_lhs => rw [hU]
    exact measure_biUnion_finset (fun v _ v' _ hv => hdis v v' hv) fun v _ => hP v
  have h4 : {s | s ∈ G ∧ (fun j => s (n + j)) ∈ A}
      = ⋃ v ∈ F, {s | (fun j => s (n + j)) ∈ A} ∩ P v := by
    ext s
    have h5 : s ∈ G ↔ ∃ v, ∃ _ : v ∈ F, s ∈ P v := by
      conv_lhs => rw [hU]
      exact Set.mem_iUnion₂
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨hs, hs'⟩
      obtain ⟨v, hv, hsv⟩ := h5.1 hs
      exact ⟨v, hv, hs', hsv⟩
    · rintro ⟨v, hv, hs', hsv⟩
      exact ⟨h5.2 ⟨v, hv, hsv⟩, hs'⟩
  rw [h4, measure_biUnion_finset
    (fun v _ v' _ hv => (hdis v v' hv).mono Set.inter_subset_right Set.inter_subset_right)
    fun v _ => hA'.inter (hP v), Finset.sum_congr rfl h1, h3, Finset.sum_mul]

/-- The next height after such an event has the law `K(k, ·)`. -/
theorem chainLaw_past_step (R : Rule) (h k j : Fin (R.B + 1)) (n : ℕ)
    {G : Set (ℕ → Fin (R.B + 1))} (hG : ReadsUpTo n G) (hk : ∀ s ∈ G, s n = k) :
    chainLaw R h {s | s ∈ G ∧ s (n + 1) = j} = chainLaw R h G * R.K k j := by
  have h1 := chainLaw_past R h k n hG hk (measurableSet_at 1 j)
  have h2 : kPow R 1 k = R.K k := by
    change (PMF.pure k).bind R.K = R.K k
    exact PMF.pure_bind _ _
  rw [chainLaw_eval, h2] at h1
  exact h1

end HeightStacks.Threshold
