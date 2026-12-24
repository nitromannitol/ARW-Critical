/-
A large tree with few sites has many repeats inside the ancestor subtree (line 159), once no repeat
falls outside it.
-/
import LongRange.StageBSeedParts
import LongRange.Seed.RepeatState

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Reps

open Coinc

variable {d : ℕ}

/-- A lookback at least as large as the number of steps has no effect. -/
lemma lookback (ω : List (Fin 2) → Mark d) (H H' j : ℕ) (h1 : j ≤ H) (h2 : j ≤ H') :
    after Set.univ H j ω = after Set.univ H' j ω := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [after_succ, after_succ, ← ih (by omega) (by omega)]
    rcases e : after Set.univ H j ω with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
    · rfl
    have hw := length_le H ω j (w, x) (by rw [e]; simp [revealed])
    have hw' : w.length ≤ j := hw
    have hc : cnt H done w x (ω w) = cnt H' done w x (ω w) := by
      unfold cnt
      rw [Nat.sub_eq_zero_of_le (show w.length ≤ H by omega),
        Nat.sub_eq_zero_of_le (show w.length ≤ H' by omega)]
    rw [keep_eq, keep_eq, hc]

/-- An exploration which has died stays as it is. -/
lemma dead (ω : List (Fin 2) → Mark d) (H j j' : ℕ) (hj : j ≤ j')
    (h0 : (after Set.univ H j ω).2 = []) : after Set.univ H j' ω = after Set.univ H j ω := by
  induction hj with
  | refl => rfl
  | step _ ih =>
    rw [after_succ, ih]
    rcases e : after Set.univ H j ω with ⟨done, q⟩
    rw [e] at h0
    obtain rfl : q = [] := h0
    rfl

lemma done_length (ω : List (Fin 2) → Mark d) (H j : ℕ) (h0 : (after Set.univ H j ω).2 ≠ []) :
    (after Set.univ H j ω).1.length = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 : (after Set.univ H j ω).2 ≠ [] := fun c =>
      h0 (by rw [dead ω H j (j + 1) j.le_succ c]; exact c)
    have h2 := ih h1
    rw [after_succ]
    rcases e : after Set.univ H j ω with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
    · rw [e] at h1; exact absurd rfl h1
    rw [e] at h2
    rw [keep_eq]
    exact congrArg (· + 1) h2

lemma done_suffix (ω : List (Fin 2) → Mark d) (H j j' : ℕ) (hj : j ≤ j') :
    (after Set.univ H j ω).1 <:+ (after Set.univ H j' ω).1 := by
  induction hj with
  | refl => exact List.suffix_rfl
  | step _ ih =>
    refine ih.trans ?_
    rw [after_succ]
    rcases after Set.univ H _ ω with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
    · exact List.suffix_rfl
    · rw [keep_eq]
      exact List.suffix_cons _ _

/-- The number of vertices is that of the revealed list, and it grows. -/
lemma size_mono (ω : List (Fin 2) → Mark d) (H j j' : ℕ) (hj : j ≤ j') :
    sizeAfter Set.univ H j ω ≤ sizeAfter Set.univ H j' ω := by
  have e : ∀ i, sizeAfter Set.univ H i ω = (revealed (after Set.univ H i ω)).length := by
    intro i
    simp [sizeAfter, revealed]
  induction hj with
  | refl => rfl
  | step _ ih =>
    refine ih.trans ?_
    rw [e, e, after_succ]
    rcases after Set.univ H _ ω with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
    · exact le_rfl
    · rw [revealed_step, List.length_append]
      exact Nat.le_add_right _ _

/-- A tree with more than `N` vertices has a pending vertex after `N` steps. -/
lemma alive (ω : List (Fin 2) → Mark d) (L N : ℕ) (hNL : N ≤ L)
    (hm : ∃ m, N + 1 ≤ sizeAfter Set.univ m m ω) : (after Set.univ L N ω).2 ≠ [] := by
  intro h0
  obtain ⟨m, hm⟩ := hm
  have hsize : sizeAfter Set.univ L N ω ≤ N := by
    have hlen : ∀ j, (after Set.univ L j ω).1.length ≤ j := by
      intro j
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        rw [after_succ]
        rcases e : after Set.univ L j ω with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
        · rw [e] at ih; exact ih.trans j.le_succ
        rw [e] at ih
        rw [keep_eq]
        exact Nat.succ_le_succ ih
    rw [sizeAfter, h0]
    simpa using hlen N
  have : sizeAfter Set.univ m m ω ≤ sizeAfter Set.univ L N ω := by
    rcases le_total m N with h1 | h1
    · have e : after Set.univ m m ω = after Set.univ L m ω :=
        lookback ω m L m le_rfl (h1.trans hNL)
      rw [sizeAfter, e]
      exact size_mono ω L m N h1
    · have e : after Set.univ m N ω = after Set.univ L N ω := lookback ω m L N h1 hNL
      have e' : after Set.univ m m ω = after Set.univ L N ω := by
        rw [dead ω m N m h1 (by rw [e]; exact h0), e]
      rw [sizeAfter, e']
      exact le_rfl
  omega

/-- Each vertex has a new site or is a repeat inside the ancestor subtree. -/
lemma length_le_card_add_bad (h : ℕ) (l : List (Visit d))
    (hl : l.Pairwise fun w v => w.pos = v.pos → w.addr.take (w.addr.length - h) <+: v.addr) :
    l.length ≤ (l.map Visit.pos).toFinset.card + bad h (l.map entry) := by
  classical
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.pairwise_cons] at hl
    have h1 := ih hl.2
    simp only [List.map_cons, List.length_cons, List.toFinset_cons, bad]
    by_cases hc : c.pos ∈ (l.map Visit.pos).toFinset
    · have hr : Rep h (entry c) (l.map entry) := by
        obtain ⟨v, hv, e⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
        exact ⟨entry v, List.mem_map_of_mem hv, e, hl.1 v hv e.symm⟩
      rw [Finset.insert_eq_of_mem hc, ite_eq_left hr]
      omega
    · rw [Finset.card_insert_of_notMem hc]
      omega

/-- **Many vertices and few sites give many repeats.** -/
lemma many (ω : List (Fin 2) → Mark d) (h L N K : ℕ) (hNL : N ≤ L)
    (hm : ∃ m, N + 1 ≤ sizeAfter Set.univ m m ω)
    (hK : ¬ ∃ m, K ≤ sitesAfter Set.univ m m ω)
    (hno : NoOutsideRepeat Set.univ h L ω)
    (heq : after Set.univ h L ω = after Set.univ L L ω) :
    N + 1 - K ≤ score h (after Set.univ L N ω) := by
  classical
  set D := (after Set.univ L N ω).1 with hD
  have hlen : D.length = N := done_length ω L N (alive ω L N hNL hm)
  have hsites : (D.map Visit.pos).toFinset.card < K := by
    have h1 : sitesAfter Set.univ N N ω < K := not_le.1 fun c => hK ⟨N, c⟩
    rw [sitesAfter, lookback ω N L N le_rfl hNL] at h1
    refine lt_of_le_of_lt (Finset.card_le_card fun y hy => ?_) h1
    rw [List.mem_toFinset] at hy ⊢
    exact List.mem_append_left _ hy
  have hpair : D.Pairwise fun w v => w.pos = v.pos →
      w.addr.take (w.addr.length - h) <+: v.addr := by
    unfold NoOutsideRepeat at hno
    rw [heq] at hno
    exact hno.sublist (done_suffix ω L N L hNL).sublist
  have hbad : bad h (D.map entry) ≤ score h (after Set.univ L N ω) := by
    have e : (revealed (after Set.univ L N ω)).reverse
        = (after Set.univ L N ω).2.reverse ++ D.map entry := by
      rw [revealed, List.reverse_append, List.reverse_reverse]
    rw [score, e]
    exact bad_le_append h _ _
  have := length_le_card_add_bad h D hpair
  omega

end Reps
end StageB
end ArwLongrange
