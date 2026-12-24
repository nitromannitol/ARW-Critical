/-
The law of the coarse field (l.162-167). Third part: the state of the breadth first search is
measurable.
-/
import LongRange.Seed.BoxOrderSearch

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwLongrange.StageB.BoxOrder

open Short.BoxTools

variable {d : ℕ} {k : ℕ} {α c : ℝ}

/-- A function of a countably valued function with measurable fibres. -/
lemma fib_of_fib {Ω β γ : Type*} [MeasurableSpace Ω] [Countable β] {f : Ω → β} (hf : Fib f)
    (g : Ω → γ) (h : ∀ x y, f x = f y → g x = g y) : (Set.range g).Countable ∧ Fib g := by
  constructor
  · have hr : Set.range g ⊆ ⋃ b : β, g '' {x | f x = b} := by
      rintro _ ⟨x, rfl⟩
      exact Set.mem_iUnion.2 ⟨f x, x, rfl, rfl⟩
    refine (Set.countable_iUnion fun b => Set.Subsingleton.countable ?_).mono hr
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact h x y (hx.trans hy.symm)
  · intro t
    have : {x | g x = t} = ⋃ b ∈ {b | ∃ x, f x = b ∧ g x = t}, {x | f x = b} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · exact fun hx => ⟨f x, ⟨x, rfl, hx⟩, rfl⟩
      · rintro ⟨b, ⟨y, hy, ht⟩, hx⟩
        exact (h x y (hx.trans hy.symm)).trans ht
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun b _ => hf b

lemma fib_queueStep (s : BoxQueue d) :
    (Set.range fun ζ : Source d => queueStep d k α c ζ s).Countable ∧
      Fib fun ζ : Source d => queueStep d k α c ζ s := by
  obtain ⟨ent, q⟩ := s
  cases q with
  | nil => exact fib_of_fib (f := fun _ : Source d => ()) (Fib.const ()) _ fun _ _ _ => rfl
  | cons i q =>
    refine fib_of_fib (fib_boxTrial (k := k) (α := α) (c := c) i ((ent i).getD 0)) _ fun x y h => ?_
    exact queueStep_trial x y ent i q h

/-- The processed boxes and the queue after `n` steps. -/
noncomputable def state (d k : ℕ) (α c : ℝ) (n : ℕ) (ζ : Source d) : Finset (Site d) × BoxQueue d :=
  (popped d k α c ζ n, boxQueue d k α c ζ n)

lemma fib_state (n : ℕ) : (Set.range (state d k α c n)).Countable ∧ Fib (state d k α c n) := by
  induction n with
  | zero =>
    exact fib_of_fib (f := fun _ : Source d => ()) (Fib.const ()) _ fun _ _ _ => rfl
  | succ n ih =>
    obtain ⟨hr, hf⟩ := ih
    set next : Finset (Site d) × BoxQueue d → Source d → Finset (Site d) × BoxQueue d :=
      fun s ζ => (s.1 ∪ s.2.2.head?.toFinset, queueStep d k α c ζ s.2) with hnext
    have he : ∀ ζ, state d k α c (n + 1) ζ = next (state d k α c n ζ) ζ := fun ζ => by
      simp only [state, popped, hnext, BoxLegal.boxQueue_succ]
    have hn : ∀ s, (Set.range (next s)).Countable ∧ Fib (next s) := by
      intro s
      obtain ⟨h1, h2⟩ := fib_queueStep (k := k) (α := α) (c := c) s.2
      refine ⟨(h1.image fun t => (s.1 ∪ s.2.2.head?.toFinset, t)).mono ?_, fun t => ?_⟩
      · rintro _ ⟨ζ, rfl⟩
        exact ⟨_, ⟨ζ, rfl⟩, rfl⟩
      · have : {ζ | next s ζ = t} = {_ζ : Source d | s.1 ∪ s.2.2.head?.toFinset = t.1}
            ∩ {ζ | queueStep d k α c ζ s.2 = t.2} := Set.ext fun ζ => Prod.ext_iff
        rw [this]
        exact (MeasurableSet.const _).inter (h2 t.2)
    constructor
    · refine (hr.biUnion fun s _ => (hn s).1).mono ?_
      rintro _ ⟨ζ, rfl⟩
      exact Set.mem_biUnion (Set.mem_range_self ζ) ⟨ζ, (he ζ).symm⟩
    · intro t
      have : {ζ | state d k α c (n + 1) ζ = t}
          = ⋃ s ∈ Set.range (state d k α c n),
              {ζ | state d k α c n ζ = s} ∩ {ζ | next s ζ = t} := by
        ext ζ
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop, he]
        constructor
        · exact fun h => ⟨_, Set.mem_range_self ζ, rfl, h⟩
        · rintro ⟨s, -, rfl, h⟩
          exact h
      rw [this]
      exact MeasurableSet.biUnion hr fun s _ => (hf s).inter ((hn s).2 t)

/-- Every function of the state has measurable fibres. -/
lemma fib_of_state {γ : Type*} (n : ℕ) (g : Finset (Site d) × BoxQueue d → γ) :
    Fib fun ζ => g (state d k α c n ζ) := by
  intro t
  obtain ⟨hr, hf⟩ := fib_state (d := d) (k := k) (α := α) (c := c) n
  have : {ζ | g (state d k α c n ζ) = t}
      = ⋃ s ∈ Set.range (state d k α c n) ∩ {s | g s = t}, {ζ | state d k α c n ζ = s} := by
    ext ζ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    constructor
    · exact fun h => ⟨_, ⟨Set.mem_range_self ζ, h⟩, rfl⟩
    · rintro ⟨s, ⟨-, h⟩, rfl⟩
      exact h
  rw [this]
  exact MeasurableSet.biUnion (hr.mono Set.inter_subset_left) fun s _ => hf s

lemma meas_popped (j : Site d) (n : ℕ) : MeasurableSet {ζ : Source d | j ∈ popped d k α c ζ n} := by
  have h := fib_of_state (d := d) (k := k) (α := α) (c := c) n (fun s => decide (j ∈ s.1)) true
  have e : {ζ : Source d | j ∈ popped d k α c ζ n}
      = {ζ | decide (j ∈ (state d k α c n ζ).1) = true} :=
    Set.ext fun _ => decide_eq_true_iff.symm
  rw [e]
  exact h

lemma meas_entrance (j : Site d) : Measurable fun ζ : Source d => boxEntrance d k α c ζ j := by
  classical
  refine measurable_to_countable' fun v => ?_
  have h : ∀ n o, MeasurableSet {ζ : Source d | (boxQueue d k α c ζ n).1 j = o} :=
    fun n o => fib_of_state n (fun s => s.2.1 j) o
  have : (fun ζ : Source d => boxEntrance d k α c ζ j) ⁻¹' {v}
      = (⋃ n, {ζ | (boxQueue d k α c ζ n).1 j = some v})
        ∪ ({_ζ | v = 0} ∩ ⋂ n, {ζ | (boxQueue d k α c ζ n).1 j = none}) := by
    ext ζ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    by_cases hn : ∀ n, (boxQueue d k α c ζ n).1 j = none
    · have h0 : boxEntrance d k α c ζ j = 0 := by
        unfold boxEntrance
        exact dite_eq_right fun ⟨n, h⟩ => h (hn n)
      simp [h0, hn, eq_comm]
    · obtain ⟨n, h1⟩ := not_forall.1 hn
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 h1
      have h0 := BoxLegal.boxEntrance_eq d k α c ζ hu
      refine ⟨fun e => Or.inl ⟨n, by rw [hu, ← h0, e]⟩, ?_⟩
      rintro (⟨m, hm⟩ | ⟨-, hm⟩)
      · exact BoxLegal.boxEntrance_eq d k α c ζ hm
      · exact absurd (hm n) h1
  rw [this]
  exact (MeasurableSet.iUnion fun n => h n _).union
    ((MeasurableSet.const _).inter (MeasurableSet.iInter fun n => h n _))

end ArwLongrange.StageB.BoxOrder
