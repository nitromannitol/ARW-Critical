/-
Elementary facts about folded sites and the cube of side `2 j`, used for the
self-similarity of the counts.
-/
module

public import DimRed.Later.Pieces
public import DimRed.Support.Stabilize

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

variable {d : ℕ}

theorem sideHalf_two_mul (j : ℕ) : sideHalf (2 * j) = j := by
  unfold sideHalf; omega

theorem inCube_of_folded {N : ℕ} {x : Site d} (hx : Folded N x) : inCube d N x := by
  intro i
  have h := hx i
  have hlo : loCoord N ≤ 1 := by unfold loCoord; omega
  exact ⟨le_trans hlo h.1, h.2⟩

theorem inCube_of_box {j : ℕ} {a : Site d} (ha : ∀ i, 1 ≤ a i ∧ a i ≤ (j : ℤ)) :
    inCube d (2 * j) a :=
  inCube_of_folded (fun i => by rw [sideHalf_two_mul]; exact ha i)

/-- A site with a coordinate beyond the half side lies outside the cube. -/
theorem odo_eq_zero_of_lt (N : ℕ) (s₀ : Site d → ℤ) (t : ℕ) (x : Site d) (i : Fin d)
    (h : (sideHalf N : ℤ) < x i) : odo d N s₀ t x = 0 :=
  odo_eq_zero_outside d N s₀ t x (fun hc => by
    have := (hc i).2
    unfold hiCoord at this
    omega)

/-- On the cube of side `2 j` the inward neighbour across the centre carries the same count. -/
theorem odo_fold_even (hF : FoldNeighbor) (k j t : ℕ) (a : Site d) (i : Fin d) (h : a i = 1) :
    odo d (2 * j) (chips d k) t (a - unit i) = odo d (2 * j) (chips d k) t a := by
  have h' : odo d (2 * j) (chips d k) t (a - unit i)
      = odo d (2 * j) (chips d k) t (if Even (2 * j) then a else a + unit i) :=
    hF d (2 * j) (2 * (d : ℤ) + (k : ℤ)) t a i h
  rwa [ite_eq_left (even_two_mul j)] at h'

/-- A site which does not fire between two times has too few chips. -/
theorem sandp_lt_of_wait (N : ℕ) (s₀ : Site d → ℤ) (t : ℕ) (x : Site d) (hx : inCube d N x)
    (h : odo d N s₀ (t + 1) x = odo d N s₀ t x) : sandp d N s₀ t x < 2 * (d : ℤ) := by
  rw [odo_succ_eq d N s₀ t x hx] at h
  split_ifs at h with h2
  · omega
  · omega

theorem le_sandp_of_fire (N : ℕ) (s₀ : Site d → ℤ) (t : ℕ) (x : Site d) (hx : inCube d N x)
    (h : odo d N s₀ (t + 1) x = odo d N s₀ t x + 1) : 2 * (d : ℤ) ≤ sandp d N s₀ t x := by
  rw [odo_succ_eq d N s₀ t x hx] at h
  split_ifs at h with h2
  · exact h2
  · omega

end DimRed.Later
