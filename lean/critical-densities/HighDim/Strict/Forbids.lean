/-
On the minimality event of the stochastic sandpile with alternating bits, a marked edge never has
two empty ends: if both ends ended empty, the particles of both could be taken back.
Lines of the text: l.225 of driven.tex.
-/
import HighDim.Strict.Pieces

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim.Strict

/-- Going back two places counts, with a minus sign, the letters at the indices `-1` and `0`. -/
private lemma count_neg_two {α : Type*} (s : ℤ → α) (S : Set α) :
    count s S (-2) = -((if s (-1) ∈ S then 1 else 0) + (if s 0 ∈ S then 1 else 0)) := by
  have h1 : Finset.Ioc (0 : ℤ) (-2) = ∅ := Finset.Ioc_eq_empty (by norm_num)
  have h2 : Finset.Ioc (-2 : ℤ) 0 = {-1, 0} := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [ArwStacks.count, h1, h2, Finset.sum_empty, Finset.sum_pair (by norm_num)]
  ring

/-- Going back `0` or `2` places counts no letter positively, and going back `2` places counts
every letter at `0` or `-1` that lies in `S`. -/
private lemma count_step {α : Type*} (s : ℤ → α) (S : Set α) (n : ℕ) (hn : n ≤ 1) :
    0 ≤ -count s S (-2 * n) ∧ (n = 1 → (s 0 ∈ S ∨ s (-1) ∈ S) → 1 ≤ -count s S (-2 * n)) := by
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · simp [ArwStacks.count]
  · simp only [Nat.cast_one, mul_one, count_neg_two, neg_neg]
    refine ⟨by split_ifs <;> omega, fun _ hs => ?_⟩
    rcases hs with hs | hs <;> split_ifs <;> omega

/-- With alternating bits, taking back one particle from a site that ended empty undoes two
jumps out of it. -/
private lemma jumps {V : Type} (h : V → Bool) (w : V → ℕ) (hw : ∀ m, w m ≤ 1)
    (hh : ∀ m, w m = 1 → h m = false) (m : V) :
    (dep (par h) (fun m => -(w m : ℤ)) - dep (par h) 0) m = -2 * (w m : ℤ) := by
  simp only [dep, bit, par, Pi.sub_apply, Pi.zero_apply]
  obtain hm | hm : w m = 0 ∨ w m = 1 := by have := hw m; omega
  · simp [hm]
  · norm_num [hm, hh m hm, odd_neg_one]

/-- **S2.** On the minimality event, one of the two ends of a marked edge ends occupied. -/
theorem Forbids_holds : Forbids := by
  intro V _ _ A net e h i j hadj hG
  by_contra hc
  simp only [not_or, Bool.not_eq_true] at hc
  obtain ⟨-, hij, hji⟩ := hadj
  let w : V → ℕ := fun m => if m = i ∨ m = j then 1 else 0
  have hw1 : ∀ m, w m ≤ 1 := fun m => by simp only [w]; split_ifs <;> omega
  have hwh : ∀ m, w m = 1 → h m = false := by
    intro m hm
    by_cases hm' : m = i ∨ m = j
    · rcases hm' with hm' | hm' <;> rw [hm']
      exacts [hc.1, hc.2]
    · have : w m = 0 := by simp [w, hm']
      omega
  have hw : w ≠ 0 := fun h0 => by simpa [w] using congrFun h0 i
  simp only [Net.Gev, Set.mem_ofPred_eq] at hG
  obtain ⟨k, hk⟩ := hG w hw
  simp only [Net.arr, jumps h w hw1 hwh] at hk
  rw [← Finset.sum_neg_distrib] at hk
  have hnn : ∀ m, 0 ≤ -count (e m) {a | net.head m a = some k} (-2 * (w m : ℤ)) :=
    fun m => (count_step _ _ _ (hw1 m)).1
  have key : (w k : ℤ) ≤ ∑ m, -count (e m) {a | net.head m a = some k} (-2 * (w m : ℤ)) := by
    by_cases hk' : k = i ∨ k = j
    · have hk1 : w k = 1 := by simp [w, hk']
      obtain ⟨m0, hm0, hpt⟩ : ∃ m0, w m0 = 1 ∧
          (net.head m0 (e m0 0) = some k ∨ net.head m0 (e m0 (-1)) = some k) := by
        rcases hk' with hk' | hk'
        · exact ⟨j, by simp [w], by rw [hk']; exact hji⟩
        · exact ⟨i, by simp [w], by rw [hk']; exact hij⟩
      rw [hk1, Nat.cast_one]
      exact ((count_step _ _ _ (hw1 m0)).2 hm0 hpt).trans
        (Finset.single_le_sum (f := fun m => -count (e m) {a | net.head m a = some k}
          (-2 * (w m : ℤ))) (fun m _ => hnn m) (Finset.mem_univ m0))
    · have hk0 : w k = 0 := by simp [w, hk']
      rw [hk0, Nat.cast_zero]
      exact Finset.sum_nonneg fun m _ => hnn m
  exact absurd hk (not_lt.2 key)

end ArwHighDim.Strict
