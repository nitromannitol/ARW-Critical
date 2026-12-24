/-
**What one visit adds** (`VisitCountBound` of `StageBStrong`): its targets are the kept jumps of the
instructions which it reads, and there are at most two.
-/
import LongRange.StageBStrong

namespace ArwLongrange
namespace Forest

open ArwMonotonicity ArwDensity StageB

/-- The kept jumps among the first `n` instructions at `y`. -/
private def jumpsTo {V : Type} [Fintype V] [DecidableEq V] (s : MStacks V) (y : V) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun j => ∃ x, s y j = some (some x)).card

/-- The kept jumps of a list of topplings, counted over the instructions which it reads. -/
lemma keptOf_eq_sum {V : Type} [Fintype V] [DecidableEq V] (s : MStacks V) (l : List V) :
    keptOf s l
      = ∑ x : V, ((Finset.range (l.count x)).filter fun j => ∃ y, s x j = some (some y)).card := by
  have h1 : ∀ y : V,
      ∑ x : V, ((Finset.range (l.count y)).filter fun j => s y j = some (some x)).card
        = ((Finset.range (l.count y)).filter fun j => ∃ x, s y j = some (some x)).card := by
    intro y
    rw [← Finset.card_biUnion]
    · congr 1
      ext j
      simp [Finset.mem_biUnion]
    · intro a _ b _ hab
      refine Finset.disjoint_filter.2 fun j _ ha hb => hab ?_
      rw [ha] at hb
      simpa using hb
  unfold keptOf arrivals
  rw [Finset.sum_comm, ← Finset.sum_congr rfl fun y _ => h1 y]
  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
  rw [List.mem_toFinset] at hy
  simp [List.count_eq_zero_of_not_mem hy]

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

private lemma jumpsTo_succ (s : MStacks G) (y : G) (n : ℕ) (t : Option G) (h : s y n = some t) :
    jumpsTo s y (n + 1) = jumpsTo s y n + ([t].filterMap id).length := by
  unfold jumpsTo
  rw [Finset.range_add_one, Finset.filter_insert]
  cases t with
  | none =>
    rw [ite_eq_right (by simp [h])]
    rfl
  | some x =>
    rw [ite_eq_left (⟨x, h⟩ : ∃ z, s y n = some (some z)),
      Finset.card_insert_of_notMem (by simp)]
    rfl

private lemma jumpsTo_sleeps (s : MStacks G) (y : G) (i k : ℕ) (h : ∀ j < k, s y (i + j) = none) :
    jumpsTo s y (i + k) = jumpsTo s y i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih fun j hj => h j (by omega)]
    unfold jumpsTo
    rw [← add_assoc, Finset.range_add_one, Finset.filter_insert,
      ite_eq_right (by simp [h k (by omega)])]

private lemma oneLeft_count (s : MStacks G) (y : G) (i : ℕ) :
    jumpsTo s y (i + (oneLeft s y i).1)
        = jumpsTo s y i + ((oneLeft s y i).2.2.filterMap id).length ∧
      (oneLeft s y i).2.2.length ≤ 1 := by
  unfold oneLeft
  cases h : s y i with
  | none => exact ⟨jumpsTo_sleeps s y i 1 fun j hj => by simpa [Nat.lt_one_iff.1 hj], by simp⟩
  | some t => exact ⟨jumpsTo_succ s y i t h, by simp⟩

private lemma visitAt_count (s : MStacks G) (y : G) (i : ℕ) (a : Bool) :
    jumpsTo s y (i + (visitAt s y i a).1)
        = jumpsTo s y i + ((visitAt s y i a).2.2.filterMap id).length ∧
      (visitAt s y i a).2.2.length ≤ 2 := by
  unfold visitAt
  cases a with
  | false =>
    obtain ⟨h1, h2⟩ := oneLeft_count s y i
    exact ⟨h1, h2.trans (by omega)⟩
  | true =>
    simp only [ite_true]
    cases h : s y (i + nextJump s y i) with
    | none => exact ⟨rfl, by simp⟩
    | some t =>
      have hs : ∀ j < nextJump s y i, s y (i + j) = none := by
        classical
        intro j hj
        have hex : ∃ j, s y (i + j) ≠ none := ⟨nextJump s y i, by rw [h]; simp⟩
        unfold nextJump at hj
        rw [dite_eq_left hex] at hj
        exact not_not.1 (Nat.find_min hex hj)
      obtain ⟨h1, h2⟩ := oneLeft_count s y (i + nextJump s y i + 1)
      refine ⟨?_, by simpa using Nat.succ_le_succ h2⟩
      have e : i + (nextJump s y i + 1 + (oneLeft s y (i + nextJump s y i + 1)).1)
          = i + nextJump s y i + 1 + (oneLeft s y (i + nextJump s y i + 1)).1 := by omega
      simp only
      rw [e, h1, jumpsTo_succ s y _ t h, jumpsTo_sleeps s y i _ hs]
      cases t <;> simp [Nat.add_assoc, Nat.add_comm]
      all_goals omega

theorem VisitCountBound_holds : VisitCountBound := by
  intro G _ _ _ s σ y
  obtain ⟨h1, h2⟩ := visitAt_count s y (σ.log.count y) (σ.bit y)
  refine ⟨?_, (List.length_filterMap_le _ _).trans h2⟩
  set n := (visitAt s y (σ.log.count y) (σ.bit y)).1 with hn
  have hl : (visitSite s σ y).1.log = σ.log ++ List.replicate n y := rfl
  have ht : (visitSite s σ y).2.2
      = (visitAt s y (σ.log.count y) (σ.bit y)).2.2.filterMap id := rfl
  rw [hl, ht, keptOf_eq_sum, keptOf_eq_sum]
  have hc : ∀ x : G, jumpsTo s x ((σ.log ++ List.replicate n y).count x)
      = jumpsTo s x (σ.log.count x)
        + if x = y then ((visitAt s y (σ.log.count y) (σ.bit y)).2.2.filterMap id).length
          else 0 := by
    intro x
    rw [List.count_append, List.count_replicate]
    rcases eq_or_ne x y with h | h
    · subst h
      simp only [beq_self_eq_true, ite_true]
      exact h1
    · rw [ite_eq_right h, ite_eq_right (by simpa using Ne.symm h), Nat.add_zero, Nat.add_zero]
  change ∑ x, jumpsTo s x ((σ.log ++ List.replicate n y).count x)
    = ∑ x, jumpsTo s x (σ.log.count x) + _
  rw [Finset.sum_congr rfl fun x _ => hc x, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

end Forest
end ArwLongrange
