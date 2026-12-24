/-
`MeasurablePiece`: every function of the final state of the forest is measurable. The state takes
countably many values, each on a measurable set: this holds for every visit, hence for every step of
the process, for every number of steps and for the first number at which nothing is left to do.
-/
import LongRange.StageBProcess

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace Forest

open StageB

variable {Ω X Y : Type*} [MeasurableSpace Ω]

/-- A function with countably many values, each on a measurable set. -/
def CountValued (f : Ω → X) : Prop :=
  (Set.range f).Countable ∧ ∀ x, MeasurableSet (f ⁻¹' {x})

lemma CountValued.of_countable [Countable X] {f : Ω → X} (h : ∀ x, MeasurableSet (f ⁻¹' {x})) :
    CountValued f :=
  ⟨Set.to_countable _, h⟩

/-- A function which depends on `ω` only through a countably valued one is countably valued. -/
lemma CountValued.of_eq {f : Ω → X} (hf : CountValued f) {F : Ω → Y}
    (h : ∀ ω ω', f ω = f ω' → F ω = F ω') : CountValued F := by
  have := hf.1.to_subtype
  refine ⟨(Set.countable_range fun x : Set.range f => F x.2.choose).mono ?_, fun y => ?_⟩
  · rintro _ ⟨ω, rfl⟩
    exact ⟨⟨f ω, ω, rfl⟩, h _ _ (Exists.choose_spec (⟨ω, rfl⟩ : ∃ ω', f ω' = f ω))⟩
  · have e : F ⁻¹' {y} = ⋃ x ∈ f '' (F ⁻¹' {y}), f ⁻¹' {x} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
      exact ⟨fun hω => ⟨f ω, ⟨ω, hω, rfl⟩, rfl⟩,
        fun ⟨_, ⟨ω', hω', hx⟩, hω⟩ => (h ω ω' (hω.trans hx.symm)).trans hω'⟩
    rw [e]
    exact MeasurableSet.biUnion (hf.1.mono (Set.image_subset_range _ _)) fun x _ => hf.2 x

lemma CountValued.comp {f : Ω → X} (hf : CountValued f) (g : X → Y) :
    CountValued fun ω => g (f ω) :=
  hf.of_eq fun _ _ h => by rw [h]

lemma CountValued.const (x : X) : CountValued fun _ : Ω => x :=
  ⟨(Set.countable_singleton x).mono Set.range_const_subset, fun _ => MeasurableSet.const _⟩

lemma CountValued.bind {f : Ω → X} (hf : CountValued f) {g : X → Ω → Y}
    (hg : ∀ x, CountValued (g x)) : CountValued fun ω => g (f ω) ω := by
  refine ⟨(hf.1.biUnion fun x _ => (hg x).1).mono ?_, fun y => ?_⟩
  · rintro _ ⟨ω, rfl⟩
    exact Set.mem_biUnion (Set.mem_range_self ω) (Set.mem_range_self ω)
  · have e : (fun ω => g (f ω) ω) ⁻¹' {y} = ⋃ x ∈ Set.range f, f ⁻¹' {x} ∩ g x ⁻¹' {y} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
        exists_prop]
      exact ⟨fun h => ⟨f ω, Set.mem_range_self ω, rfl, h⟩, fun ⟨_, _, hx, h⟩ => hx ▸ h⟩
    rw [e]
    exact MeasurableSet.biUnion hf.1 fun x _ => (hf.2 x).inter ((hg x).2 y)

lemma CountValued.prod {f : Ω → X} {g : Ω → Y} (hf : CountValued f) (hg : CountValued g) :
    CountValued fun ω => (f ω, g ω) :=
  hf.bind (g := fun x ω => (x, g ω)) fun x => hg.comp (Prod.mk x)

lemma CountValued.measurableSet {f : Ω → X} (hf : CountValued f) (P : X → Prop) :
    MeasurableSet {ω | P (f ω)} := by
  have h := (hf.comp P).2 True
  simpa [Set.preimage] using h

open Classical in
/-- The first number with a property. -/
lemma CountValued.find {P : ℕ → Ω → Prop} (h : ∀ n, MeasurableSet {ω | P n ω}) :
    CountValued fun ω => if hp : ∃ n, P n ω then some (Nat.find hp) else none := by
  refine .of_countable fun v => ?_
  cases v with
  | none =>
    have e : (fun ω => if hp : ∃ n, P n ω then some (Nat.find hp) else none) ⁻¹' {none}
        = ⋂ n, {ω | P n ω}ᶜ := by
      ext ω; simp
    rw [e]
    exact MeasurableSet.iInter fun n => (h n).compl
  | some k =>
    have e : (fun ω => if hp : ∃ n, P n ω then some (Nat.find hp) else none) ⁻¹' {some k}
        = {ω | P k ω} ∩ ⋂ j, ⋂ (_ : j < k), {ω | P j ω}ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff, Set.mem_ofPred_eq]
      split_ifs with hp
      · rw [Option.some_inj, Nat.find_eq_iff]
      · exact ⟨fun h => by simp at h, fun h => (hp ⟨k, h.1⟩).elim⟩
    rw [e]
    exact (h k).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (h j).compl)

/-! ## The process -/

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {s : Ω → MStacks G}

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
lemma countValued_nextJump (hs : ∀ y i, CountValued fun ω => s ω y i) (y : G) (i : ℕ) :
    CountValued fun ω => nextJump (s ω) y i := by
  classical
  have h := CountValued.find (P := fun j ω => s ω y (i + j) ≠ none) fun j =>
    (hs y (i + j)).measurableSet (· ≠ none)
  have e : (fun ω => nextJump (s ω) y i) = fun ω =>
      (if hp : ∃ j, s ω y (i + j) ≠ none then some (Nat.find hp) else none).getD 0 := by
    funext ω
    unfold nextJump
    split_ifs <;> simp only [Option.getD_some, Option.getD_none]
  rw [e]
  convert h.comp fun o => o.getD 0

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
lemma countValued_visitAt (hs : ∀ y i, CountValued fun ω => s ω y i) (y : G) (i : ℕ) (a : Bool) :
    CountValued fun ω => visitAt (s ω) y i a := by
  cases a with
  | false =>
    refine (hs y i).of_eq fun ω ω' h => ?_
    change oneLeft (s ω) y i = oneLeft (s ω') y i
    simp only [oneLeft, h]
  | true =>
    have h := (countValued_nextJump hs y i).bind
      (g := fun k ω => (k, s ω y (i + k), s ω y (i + k + 1))) fun k =>
        (CountValued.const k).prod ((hs y (i + k)).prod (hs y (i + k + 1)))
    refine h.of_eq fun ω ω' h => ?_
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [h1] at h2 h3
    simp only [visitAt, oneLeft, ↓reduceIte, h1, h2, h3]

omit [AddCommGroup G] [Fintype G] in
lemma countValued_visitSite (hs : ∀ y i, CountValued fun ω => s ω y i) (σ : PState G) (y : G) :
    CountValued fun ω => visitSite (s ω) σ y :=
  (countValued_visitAt hs y (σ.log.count y) (σ.bit y)).of_eq fun _ _ h => by
    simp only [visitSite, h]

lemma countValued_treeStep (hs : ∀ y i, CountValued fun ω => s ω y i) (H : ℕ) (σ : PState G)
    (e : Epoch G) : CountValued fun ω => treeStep H (s ω) σ e := by
  by_cases h1 : numBound H (Fintype.card G) ≤ e.next
  · simp only [treeStep, ite_eq_left h1]
    exact .const _
  by_cases h2 : ¬ Present e.tree e.next
  · simp only [treeStep, ite_eq_right h1, ite_eq_left h2]
    exact .const _
  rcases hz : e.todo (e.next / 2) with _ | ⟨z, rest⟩
  · simp only [treeStep, ite_eq_right h1, ite_eq_right h2, hz]
    exact .const _
  exact (countValued_visitSite hs σ z).of_eq fun _ _ h => by
    simp only [treeStep, ite_eq_right h1, ite_eq_right h2, hz, h]

lemma countValued_step (hs : ∀ y i, CountValued fun ω => s ω y i) (H : ℕ) (σ : PState G) :
    CountValued fun ω => step H (s ω) σ := by
  rcases hc : σ.cur with _ | e
  swap
  · simp only [step, hc]
    exact countValued_treeStep hs H σ e
  rcases hq : σ.queue with _ | ⟨y, q⟩
  swap
  · simp only [step, hc, hq]
    exact (countValued_visitSite hs σ y).of_eq fun _ _ h => by simp only [queueStep, h]
  rcases hw : σ.waiting with _ | ⟨x, w⟩
  · simp only [step, hc, hq, hw]
    exact .const _
  by_cases hx : x ∈ σ.used
  · simp only [step, hc, hq, hw, ite_eq_left hx]
    exact .const _
  simp only [step, hc, hq, hw, ite_eq_right hx]
  exact (countValued_visitSite hs σ x).of_eq fun _ _ h => by simp only [rootStep, h]

/-- The state after `n` steps. -/
lemma countValued_iterate (hs : ∀ y i, CountValued fun ω => s ω y i) (H : ℕ) {σ₀ : Ω → PState G}
    (h0 : CountValued σ₀) (n : ℕ) : CountValued fun ω => (step H (s ω))^[n] (σ₀ ω) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.bind (g := fun σ ω => step H (s ω) σ) fun σ => countValued_step hs H σ

/-- The state at the end. -/
lemma countValued_final (hs : ∀ y i, CountValued fun ω => s ω y i) (H : ℕ) {a : Ω → G → Bool}
    (ha : CountValued a) (β : G → ℕ) : CountValued fun ω => final H (s ω) (a ω) β := by
  classical
  have h0 : CountValued fun ω => start (a ω) β := ha.comp fun a => start a β
  have hX := countValued_iterate hs H h0
  have hn := CountValued.find (P := fun n ω => Done ((step H (s ω))^[n] (start (a ω) β)))
    fun n => (hX n).measurableSet Done
  have e : (fun ω => final H (s ω) (a ω) β) = fun ω =>
      (if h : ∃ n, Done ((step H (s ω))^[n] (start (a ω) β)) then some (Nat.find h) else none).elim
        (start (a ω) β) fun n => (step H (s ω))^[n] (start (a ω) β) := by
    funext ω
    unfold final
    split_ifs <;> simp only [Option.elim_some, Option.elim_none]
  rw [e]
  refine hn.bind (g := fun o ω => o.elim (start (a ω) β) fun n => (step H (s ω))^[n]
    (start (a ω) β)) fun o => ?_
  cases o with
  | none => exact h0
  | some n => exact hX n

/-- The moves of the torus. -/
lemma countValued_torusMoves {d N : ℕ} [NeZero N] (y : Torus d N) (i : ℕ) :
    CountValued fun ω : TorusEnv d N => torusMoves ω y i := by
  have hins : ∀ (y : Torus d N) i, CountValued fun ω : TorusEnv d N => ω.2.1 y i := by
    intro y i
    have h : Measurable fun ω : TorusEnv d N => ω.2.1 y i :=
      (measurable_pi_apply i).comp ((measurable_pi_apply y).comp
        (measurable_fst.comp measurable_snd))
    exact .of_countable fun v => h (show MeasurableSet ({v} : Set (TorusInstr d N)) from trivial)
  have hmark : ∀ (y : Torus d N) i, CountValued fun ω : TorusEnv d N => ω.2.2 y i := by
    intro y i
    have h : Measurable fun ω : TorusEnv d N => ω.2.2 y i :=
      (measurable_pi_apply i).comp ((measurable_pi_apply y).comp
        (measurable_snd.comp measurable_snd))
    exact .of_countable fun v => h (MeasurableSet.singleton v)
  refine ((hins y i).prod (hmark y i)).of_eq fun ω ω' h => ?_
  simp only [Prod.mk.injEq] at h
  simp only [torusMoves, thin, ofSteps, h.1, h.2]

theorem MeasurablePiece_holds : MeasurablePiece := by
  intro d N _ lam α r p _ H _ β F
  have ha : CountValued fun ω : TorusEnv d N => ω.1 :=
    .of_countable fun v => measurable_fst (MeasurableSet.singleton v)
  have hc : CountValued fun ω : TorusEnv d N => proc H β ω := countValued_final countValued_torusMoves H ha β
  exact Measurable.aestronglyMeasurable fun t _ => hc.measurableSet fun σ => F σ ∈ t

end Forest
end ArwLongrange
