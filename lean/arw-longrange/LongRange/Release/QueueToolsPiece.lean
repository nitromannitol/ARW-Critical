/-
The tools for the release one delivery at a time: two marks give the binomial weight, the queue of
the occupied addresses loses its head and gains the kept children, its fuel is at most the number of
addresses left, and inclusion and exclusion gives the product of the flags.

Text: lines 183, 213 and 215.
-/
import LongRange.Release.TreeFubiniTools

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

theorem marksBinom_holds : MarksBinom := by
  intro p m hm f
  interval_cases m <;>
    simp [Finset.sum_range_succ, bw, keptCount, Nat.choose] <;> ring

/-- The addresses from `k + 1` on are those after `k` and the two children of `k`. -/
lemma range_children {k : ℕ} (hk : 1 ≤ k) :
    List.range' (k + 1) (k + 1) = List.range' (k + 1) (k - 1) ++ [2 * k, 2 * k + 1] := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [List.range'_concat, List.range'_concat, Nat.add_sub_cancel, List.append_assoc]
  simp only [List.singleton_append, one_mul]
  congr 2
  · omega
  · congr 1
    omega

lemma range_head {k : ℕ} (hk : 1 ≤ k) :
    List.range' k k = k :: List.range' (k + 1) (k - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [List.range'_succ, Nat.add_sub_cancel]

lemma lt_of_mem_after {k a : ℕ} (ha : a ∈ List.range' (k + 1) (k - 1)) : a < 2 * k := by
  rw [List.mem_range'_1] at ha
  omega

lemma log2_child {k a : ℕ} (hk : 1 ≤ k) (ha : a / 2 = k) : Nat.log2 a = Nat.log2 k + 1 := by
  rw [Nat.log2_def, ite_eq_left (by omega : 2 ≤ a), ha]

section Queue

variable {V : Type} [Fintype V] [DecidableEq V]

theorem queueHead_holds : QueueHead := by
  intro V _ _ k σ src hk h
  rw [queueOf, queueTail, range_head hk, List.filter_cons_of_pos (by simpa using h), List.map_cons]

theorem queueSkip_holds : QueueSkip := by
  intro V _ _ k σ src hk h hb
  have h0 : 2 * k ∉ σ.occ := fun hm => by have := hb _ hm; omega
  have h1 : 2 * k + 1 ∉ σ.occ := fun hm => by have := hb _ hm; omega
  rw [queueOf, queueOf, range_children hk, range_head hk,
    List.filter_cons_of_neg (by simpa using h), List.filter_append]
  simp [h0, h1]

theorem queueGrow_holds : QueueGrow := by
  intro V _ _ H k σ src y b z r₁ r₂ hk hb
  set σ' := trNext H y k b z r₁ r₂ σ with hσ'
  set m := trEmit H y b z σ with hm
  have h0 : 2 * k ∉ σ.occ := fun h => by have := hb _ h; omega
  have h1 : 2 * k + 1 ∉ σ.occ := fun h => by have := hb _ h; omega
  have hocc : ∀ a, a ∈ σ'.occ ↔
      a ∈ σ.occ ∨ (a = 2 * k ∧ 1 ≤ m ∧ r₁) ∨ (a = 2 * k + 1 ∧ 2 ≤ m ∧ r₂) := fun a => by
    have e : ∀ (q : Prop) [Decidable q] (c : ℕ),
        a ∈ (if q then ({c} : Finset ℕ) else ∅) ↔ a = c ∧ q := fun q _ c => by
      split_ifs with h <;> simp [h]
    simp only [hσ', hm, trNext, Finset.mem_union, e, or_assoc]
  have hold : ((List.range' (k + 1) (k - 1)).filter fun a => decide (a ∈ σ'.occ)).map
      (fun a => (setSrc src k y a, Nat.log2 a + 1)) = queueTail k σ src := by
    have e : ((List.range' (k + 1) (k - 1)).filter fun a => decide (a ∈ σ'.occ))
        = (List.range' (k + 1) (k - 1)).filter fun a => decide (a ∈ σ.occ) := by
      refine List.filter_congr fun a ha => ?_
      have := lt_of_mem_after ha
      have e1 : a ≠ 2 * k := by omega
      have e2 : a ≠ 2 * k + 1 := by omega
      simp [hocc, e1, e2]
    rw [e, queueTail]
    refine List.map_congr_left fun a ha => ?_
    have := lt_of_mem_after (List.mem_filter.1 ha).1
    rw [setSrc, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hnew : (([2 * k, 2 * k + 1].filter fun a => decide (a ∈ σ'.occ)).map
      fun a => (setSrc src k y a, Nat.log2 a + 1))
        = List.replicate (keptCount m r₁ r₂) (y, Nat.log2 k + 2) := by
    have s0 : setSrc src k y (2 * k) = y := by
      rw [setSrc, Function.update_of_ne (by omega), Function.update_self]
    have s1 : setSrc src k y (2 * k + 1) = y := by rw [setSrc, Function.update_self]
    have l0 : Nat.log2 (2 * k) = Nat.log2 k + 1 := log2_child hk (by omega)
    have l1 : Nat.log2 (2 * k + 1) = Nat.log2 k + 1 := log2_child hk (by omega)
    have m0 : 2 * k ∈ σ'.occ ↔ 1 ≤ m ∧ r₁ := by
      rw [hocc]
      simp [h0]
    have m1 : 2 * k + 1 ∈ σ'.occ ↔ 2 ≤ m ∧ r₂ := by
      rw [hocc]
      simp [h1]
    simp only [List.filter_cons, List.filter_nil, m0, m1, keptCount, decide_eq_true_eq]
    split_ifs <;> simp [s0, s1, l0, l1, List.replicate_succ]
  rw [queueOf, range_children hk, List.filter_append, List.map_append, hold, hnew]

end Queue

/-- The number of addresses in the subtree of `a`, truncated at depth `D`. -/
def subSize (D a : ℕ) : ℕ := 2 ^ (D + 1 - (Nat.log2 a + 1)) - 1

theorem frontierSum_holds : FrontierSum := by
  intro D k hk
  change k ≤ 2 ^ D → ((List.range' k k).map (subSize D)).sum = 2 ^ D - k
  induction k, hk using Nat.le_induction with
  | base => simp [subSize, Nat.log2_def]
  | succ k hk ih =>
    intro h
    have ih := ih (by omega)
    rw [range_head hk, List.map_cons, List.sum_cons] at ih
    rw [range_children hk, List.map_append, List.sum_append]
    have hD : Nat.log2 k < D := (Nat.log2_lt (by omega)).2 (by omega)
    obtain ⟨e, he⟩ : ∃ e, D = Nat.log2 k + 1 + e := ⟨D - Nat.log2 k - 1, by omega⟩
    have f0 : subSize D k = 2 ^ (e + 1) - 1 := by
      rw [subSize]
      congr 2
      omega
    have fc : ∀ a, a / 2 = k → subSize D a = 2 ^ e - 1 := fun a ha => by
      rw [subSize, log2_child hk ha]
      congr 2
      omega
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      fc (2 * k) (by omega), fc (2 * k + 1) (by omega)]
    rw [f0, pow_succ] at ih
    have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    omega

theorem queueFuel_holds : QueueFuel := by
  intro V _ _ D k σ src hk h
  rw [← frontierSum_holds D k hk h, StepOne.fuel, queueOf, List.map_map]
  exact (List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _

theorem signSum_holds : SignSum := by
  intro V _ _ F f
  have h : ∀ i, (if f i then (1 : ℝ) else 0) = 1 + -(if f i then (0 : ℝ) else 1) := fun i => by
    split_ifs <;> ring
  simp only [h, Finset.prod_one_add, Finset.prod_neg, exSign]

theorem QueueToolsPiece_holds : QueueToolsPiece :=
  ⟨drawLater_holds, marksBinom_holds, queueHead_holds, queueSkip_holds, queueGrow_holds,
    occNext_holds, frontierSum_holds, queueFuel_holds, signSum_holds⟩

end Release
end StageB
end ArwLongrange
