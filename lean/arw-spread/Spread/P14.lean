/-
A nearest-neighbour path which starts in the box of radius `a - 1` and ends outside the box of
radius `b - 1` contains a piece which starts in the box of radius `a`, stays in the box of radius
`b` and outside the box of radius `a - 1`, and moves by at least `b - a` in one coordinate.
-/
import Spread.Pieces
import ArwStacks.Green

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal Classical

namespace ArwSpread

/-- The maximum norm is at most `r` exactly when every coordinate is at most `r` in absolute
value. -/
private lemma supNorm_le_iff {d : ℕ} (x : Site d) (r : ℕ) :
    supNorm x ≤ r ↔ ∀ k, (x k).natAbs ≤ r := by
  simp [supNorm, Finset.sup_le_iff]

/-- The box of radius `n` is the set of sites of maximum norm at most `n`. -/
private lemma mem_box_iff {d : ℕ} (x : Site d) (n : ℕ) : x ∈ box d n ↔ supNorm x ≤ n := by
  rw [supNorm_le_iff]
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  exact forall_congr' fun k => by omega

/-- One step of a nearest-neighbour path raises the maximum norm by at most one. -/
private lemma supNorm_adj {d : ℕ} {x y : Site d} (h : Adj x y) : supNorm y ≤ supNorm x + 1 := by
  refine (supNorm_le_iff _ _).2 fun k => ?_
  have h1 : (x k - y k).natAbs ≤ 1 :=
    h ▸ Finset.single_le_sum (f := fun k => (x k - y k).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
  have h2 := (supNorm_le_iff x _).1 le_rfl k
  omega

/-- A path from the box of radius `a - 1` to the outside of the box of radius `b - 1` has a piece
which crosses from maximum norm at most `a` to maximum norm `b`: it runs from the step after the
last visit of the inner box, before the first exit of the outer box, up to that first exit. -/
theorem Segment_holds : Segment := by
  intro d Γ z w a b ha hab hc hz hw hz0 hw0
  rw [mem_box_iff] at hz0 hw0
  set g : ℕ → Site d := fun i => Γ.getD i 0 with hg
  have hget : ∀ i (hi : i < Γ.length), g i = Γ[i] := fun i hi => by simp [hg, hi]
  have hadj : ∀ i, i + 1 < Γ.length → Adj (g i) (g (i + 1)) := fun i hi => by
    rw [hget i (by omega), hget (i + 1) hi]
    exact List.isChain_iff_getElem.1 hc i hi
  -- The first index at which the path leaves the box of radius `b - 1`.
  have hex : ∃ j, j < Γ.length ∧ b ≤ supNorm (g j) := by
    obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem (List.mem_of_getLast? hw)
    exact ⟨j, hj, by rw [hget j hj, hjw]; omega⟩
  set j := Nat.find hex
  obtain ⟨hjlen, hjfar⟩ : j < Γ.length ∧ b ≤ supNorm (g j) := Nat.find_spec hex
  have hbefore : ∀ k < j, supNorm (g k) < b := fun k hk => by
    have := Nat.find_min hex hk
    have hklen : k < Γ.length := hk.trans hjlen
    omega
  have hg0 : supNorm (g 0) ≤ a - 1 := by
    have : g 0 = z := by
      simp [hg, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, hz]
    rwa [this]
  -- The last index before `j` at which the path is in the box of radius `a - 1`.
  set i := Nat.findGreatest (fun i => supNorm (g i) ≤ a - 1) j
  have hir : supNorm (g i) ≤ a - 1 :=
    Nat.findGreatest_spec (P := fun i => supNorm (g i) ≤ a - 1) (Nat.zero_le j) hg0
  have hij : i ≤ j := Nat.findGreatest_le j
  have hafter : ∀ k, i < k → k ≤ j → a - 1 < supNorm (g k) := fun k h1 h2 =>
    not_le.1 (Nat.findGreatest_is_greatest (P := fun i => supNorm (g i) ≤ a - 1) (n := j) h1 h2)
  have hilt : i < j := lt_of_le_of_ne hij fun h => by
    rw [h] at hir
    omega
  obtain ⟨m, hm⟩ : ∃ m, i + 1 + m = j := ⟨j - (i + 1), by omega⟩
  have hjb : supNorm (g j) ≤ b := by
    have h3 := hbefore (j - 1) (by omega)
    have h4 := supNorm_adj (hadj (j - 1) (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h4
    omega
  have hx0 : supNorm (g (i + 1)) ≤ a := by
    have h4 := supNorm_adj (hadj i (by omega))
    omega
  refine ⟨(List.range (m + 1)).map fun k => g (i + 1 + k), g (i + 1), g j, ?_, ?_, ?_, ?_,
    (mem_box_iff _ _).2 hx0, ?_⟩
  · refine List.isChain_iff_getElem.2 fun k hk => ?_
    simp only [List.length_map, List.length_range] at hk
    simp only [List.getElem_map, List.getElem_range]
    rw [show i + 1 + (k + 1) = i + 1 + k + 1 by omega]
    exact hadj (i + 1 + k) (by omega)
  · rw [List.range_succ_eq_map]
    simp
  · rw [List.range_succ, List.map_append]
    simp [hm]
  · intro y hy
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    rw [List.mem_range] at hk
    have hlen : i + 1 + k < Γ.length := by omega
    refine ⟨?_, (mem_box_iff _ _).2 ?_, fun h => ?_⟩
    · rw [hget _ hlen]
      exact List.getElem_mem _
    · rcases (show i + 1 + k < j ∨ i + 1 + k = j by omega) with h | h
      · exact (hbefore _ h).le
      · rw [h]
        exact hjb
    · have := hafter (i + 1 + k) (by omega) (by omega)
      rw [mem_box_iff] at h
      omega
  · -- A coordinate of the exit site has absolute value at least `b`.
    have hfar : ¬ supNorm (g j) ≤ b - 1 := by omega
    rw [supNorm_le_iff] at hfar
    push Not at hfar
    obtain ⟨k, hk⟩ := hfar
    have h2 := (supNorm_le_iff (g (i + 1)) _).1 le_rfl k
    refine ⟨k, ?_⟩
    rw [Int.abs_eq_natAbs]
    omega

end ArwSpread
