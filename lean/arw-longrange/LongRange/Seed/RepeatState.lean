/-
The state of the exploration after `j` steps reads only the marks at the revealed addresses, and
a repeat inside the ancestor subtree is counted by the score of a state (line 159).
-/
import LongRange.Seed.RepeatCount
import LongRange.Seed.CoincidenceFresh

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace StageB
namespace Reps

open Coinc

variable {d : ℕ} (h H : ℕ)

lemma revealed_stop (ω : List (Fin 2) → Mark d) (done : List (Visit d)) :
    exploreKeep Set.univ H ω (done, []) = (done, []) := rfl

/-- Every revealed address after `j` steps has length at most `j`. -/
lemma length_le (ω : List (Fin 2) → Mark d) (j : ℕ) :
    ∀ v ∈ revealed (after Set.univ H j ω), v.1.length ≤ j := by
  induction j with
  | zero => simp [after, revealed]
  | succ j ih =>
    rw [after_succ]
    rcases e : after Set.univ H j ω with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
    · rw [e] at ih
      exact fun v hv => (ih v hv).trans j.le_succ
    rw [e] at ih
    intro v hv
    rw [revealed_step, List.mem_append] at hv
    rcases hv with hv | hv
    · exact (ih v hv).trans j.le_succ
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
      have := ih (w, x) (by simp [revealed])
      simpa using this

/-- The state after `j` steps reads only the marks at revealed addresses. -/
lemma congr (ω ω' : List (Fin 2) → Mark d) (j : ℕ)
    (hm : ∀ v ∈ revealed (after Set.univ H j ω), ω' v.1 = ω v.1) :
    after Set.univ H j ω' = after Set.univ H j ω := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [after_succ] at hm
    rw [after_succ, after_succ]
    rcases e : after Set.univ H j ω with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
    · rw [e, revealed_stop] at hm
      rw [ih (by rwa [e]), e, revealed_stop, revealed_stop]
    rw [e, revealed_step] at hm
    rw [ih (fun v hv => hm v (by rw [e] at hv; exact List.mem_append_left _ hv)), e]
    have hw : ω' w = ω w := hm (w, x) (List.mem_append_left _ (by simp [revealed]))
    have hc : cnt H done w x (ω' w) = cnt H done w x (ω w) := by rw [hw]
    have hk : kids ω' w x (cnt H done w x (ω w)) = kids ω w x (cnt H done w x (ω w)) := by
      refine List.map_congr_left fun i hi => ?_
      have := hm (w ++ [Fin.ofNat 2 i], x + (ω (w ++ [Fin.ofNat 2 i])).2.2)
        (List.mem_append_right _ (List.mem_map.2 ⟨i, hi, rfl⟩))
      simp only at this
      rw [this]
    rw [keep_eq, keep_eq, hc, hk, hw]

private instance : Countable (Visit d) :=
  Function.Injective.countable (f := fun v : Visit d => (v.addr, v.pos, v.bit)) fun a b h => by
    cases a; cases b; simp_all

/-- The number of repeats of a state. -/
noncomputable def score (s : Exploration d) : ℕ := bad h (revealed s).reverse

lemma bad_le_append (t l : List (Entry d)) : bad h l ≤ bad h (t ++ l) := by
  induction t with
  | nil => rfl
  | cons c t ih => exact ih.trans (Nat.le_add_right _ _)

/-- The function of the marks used below depends on the first `j` generations only. -/
lemma meas (j : ℕ) {β : Type*} [MeasurableSpace β] (f : Exploration d → β) :
    Measurable fun ω : List (Fin 2) → Mark d => f (after Set.univ H j (rootZero ω)) := by
  refine measurable_of_marks (words j) _ fun ω ω' hω => ?_
  have : after Set.univ H j (rootZero ω') = after Set.univ H j (rootZero ω) := by
    refine congr H _ _ j fun v hv => ?_
    have h1 := hω v.1 (mem_words.2 (length_le H _ j v hv))
    have h0 := hω [] (mem_words.2 (Nat.zero_le _))
    unfold rootZero
    rw [Function.update_apply, Function.update_apply, h0, h1]
  rw [this]

end Reps
end StageB
end ArwLongrange
