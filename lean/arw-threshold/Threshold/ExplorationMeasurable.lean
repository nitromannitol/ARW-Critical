import Threshold.Exploration
import Threshold.Measure

/-
The exploration of the range is measurable in the instructions, and with this
`ExplorationPiece` (l. 211). The states, the sets of known sleepers and the sites found
take countably many values, so it is enough that each value is taken on a measurable set.
-/

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

namespace Explore

variable {d : ℕ}

lemma measurableSet_act (a : Site d → Bool) (T : List (Site d)) (y : Site d) (s : Set ℕ) :
    MeasurableSet {ξ : Site d → ℕ → Instr d | act (a, ξ) T y ∈ s} :=
  (measurable_prodMk_left (x := a)) (measurableSet_state_mem T y {o | actives o ∈ s})

lemma measurableSet_pick (a : Site d → Bool) (T : List (Site d)) (o : Option (Site d)) :
    MeasurableSet {ξ : Site d → ℕ → Instr d | pick (act (a, ξ) T) = o} := by
  cases o with
  | none =>
    have e : {ξ : Site d → ℕ → Instr d | pick (act (a, ξ) T) = none}
        = ⋂ y, {ξ | act (a, ξ) T y ∈ ({0} : Set ℕ)} := by
      ext ξ
      simp [pick_eq_none_iff]
    rw [e]
    exact MeasurableSet.iInter fun y => measurableSet_act a T y {0}
  | some x =>
    have e : {ξ : Site d → ℕ → Instr d | pick (act (a, ξ) T) = some x}
        = {ξ | act (a, ξ) T x ∈ {k : ℕ | 0 < k}}
          ∩ ⋂ y, {ξ | act (a, ξ) T y ∈ {k : ℕ | 0 < k} → code x ≤ code y} := by
      ext ξ
      simp [pick_eq_some_iff]
    rw [e]
    exact (measurableSet_act a T x _).inter (MeasurableSet.iInter fun y =>
      (measurableSet_act a T y _).imp (MeasurableSet.const _))

lemma measurableSet_step (a : Site d → Bool) (s s' : List (Site d) × List (Site d)) :
    MeasurableSet {ξ : Site d → ℕ → Instr d | step (a, ξ) s = s'} := by
  have e : {ξ : Site d → ℕ → Instr d | step (a, ξ) s = s'}
      = ⋃ o : Option (Site d), {ξ | pick (act (a, ξ) s.1) = o}
          ∩ {ξ | o.elim s (push (a, ξ) s) = s'} := by
    ext ξ
    simp [step]
  rw [e]
  refine MeasurableSet.iUnion fun o => (measurableSet_pick a s.1 o).inter ?_
  cases o with
  | none => exact MeasurableSet.const (s = s')
  | some x =>
    have hm : Measurable fun ξ : Site d → ℕ → Instr d => ξ x (s.1.count x) :=
      (measurable_pi_apply _).comp (measurable_pi_apply x)
    exact hm (show MeasurableSet {i : Instr d |
      (s.1 ++ [x], i.elim s.2 fun p => found s.2 (nbr x p)) = s'} from trivial)

lemma measurableSet_state_eq (a : Site d → Bool) (t : ℕ) (s : List (Site d) × List (Site d)) :
    MeasurableSet {ξ : Site d → ℕ → Instr d | state (a, ξ) t = s} := by
  induction t generalizing s with
  | zero => exact MeasurableSet.const (([], [0]) = s)
  | succ t ih =>
    have e : {ξ : Site d → ℕ → Instr d | state (a, ξ) (t + 1) = s}
        = ⋃ r, {ξ | state (a, ξ) t = r} ∩ {ξ | step (a, ξ) r = s} := by
      ext ξ
      simp [state]
    rw [e]
    exact MeasurableSet.iUnion fun r => (ih r).inter (measurableSet_step a r s)

lemma measurableSet_disc_some (a : Site d → Bool) (k : ℕ) (y : Site d) :
    MeasurableSet {ξ : Site d → ℕ → Instr d | disc (a, ξ) k = some y} := by
  have e : {ξ : Site d → ℕ → Instr d | disc (a, ξ) k = some y}
      = ⋃ (t : ℕ) (s : List (Site d) × List (Site d)),
          {ξ | state (a, ξ) t = s} ∩ {_ξ | s.2[k + 1]? = some y} := by
    ext ξ
    simp [disc_eq_some_iff]
  rw [e]
  exact MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun s =>
    (measurableSet_state_eq a t s).inter (MeasurableSet.const _)

lemma measurableSet_disc (a : Site d → Bool) (k : ℕ) (o : Option (Site d)) :
    MeasurableSet {ξ : Site d → ℕ → Instr d | disc (a, ξ) k = o} := by
  cases o with
  | some y => exact measurableSet_disc_some a k y
  | none =>
    have e : {ξ : Site d → ℕ → Instr d | disc (a, ξ) k = none}
        = (⋃ y, {ξ | disc (a, ξ) k = some y})ᶜ := by
      ext ξ
      simp [Option.eq_none_iff_forall_ne_some]
    rw [e]
    exact (MeasurableSet.iUnion fun y => measurableSet_disc_some a k y).compl

lemma measurableSet_tru (l : List Bool) (S : Finset (Site d)) :
    MeasurableSet {ξ : Site d → ℕ → Instr d | tru ξ l = S} := by
  induction l using List.reverseRecOn generalizing S with
  | nil => exact MeasurableSet.const (∅ = S)
  | append_singleton l b ih =>
    have e : {ξ : Site d → ℕ → Instr d | tru ξ (l ++ [b]) = S}
        = ⋃ (T : Finset (Site d)) (o : Option (Site d)),
            {ξ | tru ξ l = T} ∩ {ξ | disc (bits T, ξ) l.length = o}
              ∩ {_ξ | (if b then T ∪ o.toFinset else T) = S} := by
      ext ξ
      simp [tru_snoc, and_assoc]
    rw [e]
    exact MeasurableSet.iUnion fun T => MeasurableSet.iUnion fun o =>
      ((ih T).inter (measurableSet_disc _ _ o)).inter (MeasurableSet.const _)

lemma measurableSet_next (n : ℕ) (l : List Bool) (i : Site d) :
    MeasurableSet {ξ : Site d → ℕ → Instr d | next n ξ l = some i} := by
  by_cases h : l.length + 1 < n
  · have e : {ξ : Site d → ℕ → Instr d | next n ξ l = some i}
        = ⋃ T : Finset (Site d),
            {ξ | tru ξ l = T} ∩ {ξ | disc (bits T, ξ) l.length = some i} := by
      ext ξ
      simp [next, h]
    rw [e]
    exact MeasurableSet.iUnion fun T =>
      (measurableSet_tru l T).inter (measurableSet_disc_some _ _ i)
  · simp [next, h]

lemma measurable_next_isSome (n : ℕ) (l : List Bool) :
    Measurable fun ξ : Site d → ℕ → Instr d => (next n ξ l).isSome := by
  refine measurable_to_bool ?_
  have e : (fun ξ : Site d → ℕ → Instr d => (next n ξ l).isSome) ⁻¹' {true}
      = ⋃ i, {ξ | next n ξ l = some i} := by
    ext ξ
    simp [Option.isSome_iff_exists]
  rw [e]
  exact MeasurableSet.iUnion fun i => measurableSet_next n l i

lemma measurableSet_setA (n : ℕ) (l : List Bool) :
    MeasurableSet {ξ : Site d → ℕ → Instr d | (ξ, l) ∈ setA n} := by
  have e : {ξ : Site d → ℕ → Instr d | (ξ, l) ∈ setA n}
      = ⋃ (T : Finset (Site d)) (t : ℕ) (s : List (Site d) × List (Site d)),
          {ξ | tru ξ l = T} ∩ {ξ | state (bits T, ξ) t = s} ∩ {_ξ | n ≤ s.2.length} := by
    ext ξ
    simp [setA, and_assoc]
  rw [e]
  exact MeasurableSet.iUnion fun T => MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun s =>
    ((measurableSet_tru l T).inter (measurableSet_state_eq _ t s)).inter (MeasurableSet.const _)

end Explore

theorem ExplorationMeasurable_holds : ExplorationMeasurable := fun _ n _ _ =>
  ⟨Explore.measurable_next_isSome n, Explore.measurableSet_next n, Explore.measurableSet_setA n⟩

theorem ExplorationPiece_holds : ExplorationPiece :=
  ExplorationPiece_of ExplorationMeasurable_holds

end ArwThreshold
