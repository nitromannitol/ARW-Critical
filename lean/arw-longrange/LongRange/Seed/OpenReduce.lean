/-
The local exploration with the long steps omitted and the trial of a box read the same reduced
marks: the two bits, and the step if it is short.

Text: line 165.
-/
import LongRange.Seed.OpenFlags

open MeasureTheory ArwMonotonicity ProbabilityTheory
open scoped ENNReal

namespace ArwLongrange.StageB.Open

variable {d : ℕ}

/-- The two bits, whether the step is kept, and the step if it is. -/
abbrev Red (d : ℕ) := Bool × Bool × (Bool × Site d)

open Classical in
noncomputable def redShort (K : Set (Site d)) (y : Site d) : Bool × Site d :=
  if y ∈ K then (true, y) else (false, 0)

def redKind (q : Fin 3 × Site d) : Bool × Site d :=
  if q.1 = 0 then (true, q.2) else (false, 0)

/-- One processed vertex, read from the reduced marks. -/
def redStep (ρ : List (Fin 2) → Red d) : Exploration d → Exploration d
  | (done, []) => (done, [])
  | (done, (w, x) :: rest) =>
    let old : Bool :=
      match done.find? (fun v : Visit d => decide (v.pos = x)) with
      | some v => v.bit
      | none => if w = [] then false else (ρ w).1
    let new : Bool := (ρ w).2.1
    let ch := (List.range (1 + old.toNat - new.toNat)).map fun i => w ++ [Fin.ofNat 2 i]
    (⟨w, x, new⟩ :: done,
      rest ++ (ch.filter fun a => (ρ a).2.2.1).map fun a => (a, x + (ρ a).2.2.2))

def redState (ρ : List (Fin 2) → Red d) (n : ℕ) : Exploration d :=
  (redStep ρ)^[n] ([], [([], 0)])

lemma redState_succ (ρ : List (Fin 2) → Red d) (n : ℕ) :
    redState ρ (n + 1) = redStep ρ (redState ρ n) :=
  Function.iterate_succ_apply' ..

/-- After `n` steps the pending addresses have length at most `n`. -/
lemma short_addr (ρ : List (Fin 2) → Red d) (n : ℕ) :
    ∀ q ∈ (redState ρ n).2, q.1.length ≤ n := by
  induction n with
  | zero => simp [redState]
  | succ n ih =>
    rw [redState_succ]
    revert ih
    generalize redState ρ n = s
    obtain ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩ := s
    · simp [redStep]
    intro ih q hq
    rcases List.mem_append.1 hq with h | h
    · exact (ih q (List.mem_cons_of_mem _ h)).trans (Nat.le_succ n)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter ha)
      have h1 : w.length ≤ n := ih (w, x) List.mem_cons_self
      simpa using h1

lemma redStep_congr (ρ ρ' : List (Fin 2) → Red d) (n : ℕ) (s : Exploration d)
    (hs : ∀ q ∈ s.2, q.1.length ≤ n) (h : ∀ a : List (Fin 2), a.length ≤ n + 1 → ρ a = ρ' a) :
    redStep ρ s = redStep ρ' s := by
  obtain ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩ := s
  · rfl
  have hw : w.length ≤ n := hs (w, x) List.mem_cons_self
  have e : ρ w = ρ' w := h w (by omega)
  have hch : ∀ m : ℕ, ∀ a ∈ (List.range m).map (fun i => w ++ [Fin.ofNat 2 i]), ρ a = ρ' a := by
    intro m a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact h _ (by simpa using hw)
  simp only [redStep, e]
  refine Prod.ext rfl (congrArg (rest ++ ·) ?_)
  rw [List.filter_congr fun a ha => by rw [hch _ a ha]]
  exact List.map_congr_left fun a ha => by rw [hch _ a (List.mem_of_mem_filter ha)]

lemma redState_congr (ρ ρ' : List (Fin 2) → Red d) (n : ℕ)
    (h : ∀ a : List (Fin 2), a.length ≤ n → ρ a = ρ' a) : redState ρ n = redState ρ' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [redState_succ, redState_succ, ← ih fun a ha => h a (ha.trans (Nat.le_succ n))]
    exact redStep_congr ρ ρ' n _ (short_addr ρ n) h

lemma measurableSet_processed (L : ℕ) :
    MeasurableSet {ρ : List (Fin 2) → Red d | L ≤ (redState ρ L).1.length} := by
  have h : Measurable fun ρ : List (Fin 2) → Red d => (redState ρ L).1.length :=
    measurable_of_coords (List.finite_length_le (Fin 2) L).toFinset _ fun ρ ρ' h => by
      rw [redState_congr ρ ρ' L fun a ha => h a ((Set.Finite.mem_toFinset _).2 ha)]
  exact h (MeasurableSet.of_discrete (s := Set.Ici L))

lemma box_eq (ω : List (Fin 2) → BoxMark d) (n : ℕ) :
    (state ω n).1 = redState (fun a => Prod.map id (Prod.map id redKind) (ω a)) n := by
  have h : Function.Semiconj (Prod.fst : Exploration d × ℕ → Exploration d) (boxStep ω)
      (redStep fun a => Prod.map id (Prod.map id redKind) (ω a)) := by
    rintro ⟨⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩, c⟩
    · rfl
    have hk : ∀ a, (redKind (ω a).2.2).1 = decide ((ω a).2.2.1 = 0) := fun a => by
      unfold redKind; split_ifs with h <;> simp [h]
    simp only [boxStep, redStep, Prod.map_fst, Prod.map_snd, id_eq, hk]
    refine Prod.ext rfl (congrArg (rest ++ ·) (List.map_congr_left fun a ha => ?_))
    have h0 : (ω a).2.2.1 = 0 := by simpa using (List.mem_filter.1 ha).2
    simp [redKind, h0]
  exact h.iterate_right n _

/-- With lookback `L`, through `L` steps the local exploration is the reduced one. -/
lemma tree_eq (K : Set (Site d)) (L : ℕ) (ω : List (Fin 2) → Mark d) (n : ℕ) (hn : n ≤ L) :
    after K L n (rootZero ω) = redState (fun a => Prod.map id (Prod.map id (redShort K)) (ω a)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih := ih (Nat.le_of_succ_le hn)
    unfold after at ih ⊢
    rw [Function.iterate_succ_apply', ih, redState_succ]
    have hs := short_addr (fun a => Prod.map id (Prod.map id (redShort K)) (ω a)) n
    revert hs
    generalize redState (fun a => Prod.map id (Prod.map id (redShort K)) (ω a)) n = s
    obtain ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩ := s
    · intro _; rfl
    intro hs
    have hw : w.length - L = 0 := by
      have : w.length ≤ n := hs (w, x) List.mem_cons_self
      omega
    have hnew : (rootZero ω w).2.1 = (ω w).2.1 := by
      by_cases h : w = []
      · subst h; simp [rootZero]
      · simp [rootZero, h]
    have hstep : ∀ a, (rootZero ω a).2.2 = (ω a).2.2 := fun a => by
      by_cases h : a = []
      · subst h; simp [rootZero]
      · simp [rootZero, h]
    have hold : (if w = [] then false else (ω w).1) = (rootZero ω w).1 := by
      by_cases h : w = []
      · subst h; simp [rootZero]
      · simp [rootZero, h]
    have hk : ∀ a, (redShort K (ω a).2.2).1 = @decide ((ω a).2.2 ∈ K) (Classical.propDecidable _) :=
      fun a => by unfold redShort; split_ifs with h <;> simp [h]
    simp only [exploreKeep, redStep, Prod.map_fst, Prod.map_snd, id_eq, hk, hold, hnew, hstep, hw,
      List.take_zero, List.nil_prefix, and_true, List.filter_map, Function.comp_def]
    refine Prod.ext rfl (congrArg (rest ++ ·) ?_)
    rw [List.map_map]
    refine (congrArg (List.map _) (List.filter_congr fun i _ =>
      decide_eq_decide.2 (by rw [hstep]))).trans (List.map_congr_left fun i hi => ?_)
    have h0 := (List.mem_filter.1 hi).2
    simp only [decide_eq_true_eq] at h0
    simp [redShort] at h0 ⊢
    simp [h0]

end ArwLongrange.StageB.Open
