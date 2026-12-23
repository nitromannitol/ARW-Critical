/-
The time `τ_j`, defined over folded sites, is the first time at which some site of the whole inner boundary
has count at least `j`; at `k = 0` it is `toppleTime d j`.  A small case showing that the odometer comparison
after deleting a coordinate says nothing about heights.
-/
module

public import DimRed.Later.Statements
public import DimRed.Support.Fundamental
public import DimRed.Support.Symmetry
public import DimRed.Support.ToppleTime

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

theorem tau_eq_innerBoundary (d j k : ℕ) (hj : 1 ≤ j) :
    tau d j k = sInf ((fun n : ℕ => (n : ℕ∞)) ''
      {n : ℕ | 1 ≤ n ∧ ∃ x ∈ innerBoundary d (2 * j),
        (j : ℤ) ≤ odo d (2 * j) (chips d k) n x}) := by
  classical
  unfold tau
  congr 2
  ext n
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨a, ha, ⟨i, hi⟩, h⟩
    refine ⟨a, ?_, h⟩
    have hcube : a ∈ cube d (2 * j) := by
      rw [cube, Finset.mem_Icc]
      refine ⟨fun m => ?_, fun m => ?_⟩
      · have := ha m
        change loCoord (2 * j) ≤ a m
        rw [loCoord_two_mul]; omega
      · have := ha m
        change a m ≤ hiCoord (2 * j)
        rw [hiCoord_two_mul]; omega
    have hout : ¬ inCube d (2 * j) (a + unit i) := by
      intro hc
      have := hc i
      rw [hiCoord_two_mul, add_unit_self] at this
      omega
    simp only [innerBoundary, Finset.mem_filter]
    exact ⟨hcube, i, Or.inl hout⟩
  · rintro ⟨x, hx, h⟩
    have hcube := innerBoundary_mem_cube hx
    refine ⟨foldPoint d (2 * j) x, foldPoint_mem d j x hcube, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := innerBoundary_coord d j hx
      refine ⟨i, ?_⟩
      rw [foldPoint_apply, loCoord_two_mul, hiCoord_two_mul]
      split <;> omega
    · rw [foldPoint, odo_cubeSym d (2 * j) (chips d k) (fun _ _ _ => rfl)]
      exact h

theorem tau_zero_eq_toppleTime (d j : ℕ) (hj : 1 ≤ j) : tau d j 0 = toppleTime d j := by
  have h : chips d 0 = fun _ => 2 * (d : ℤ) := by
    funext x
    simp [chips]
  rw [tau_eq_innerBoundary d j 0 hj, h]
  rfl

/-- At side `4`, after three rounds, the height at `(2, 1)` is `1` and the height of the one-dimensional
sandpile at `2` is `0`. -/
theorem sandpUnif_side_four_guard : sandpUnif 2 4 3 ![2, 1] = 1 ∧ sandpUnif 1 4 3 ![2] = 0 := by
  decide +kernel

end DimRed.Later
