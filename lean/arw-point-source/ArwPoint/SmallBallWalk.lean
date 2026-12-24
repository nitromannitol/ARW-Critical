/-
Walk counts on a cube about the origin: their concentration, their mean for particles which start
at the origin, and their domination at a site without jumps.
-/
import ArwPoint.PiecesB
import ArwPoint.FillAbelian
import ArwPoint.GlobalBound

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

/-- The cube about the origin is the centred box. -/
lemma nbox_zero_eq_box (L : ℕ) : nbox (0 : Site d) L = box d L := by
  ext x
  simp [nbox, box]

/-- The cube about the origin is a translate of the cube of side `2 L + 1`. -/
lemma nbox_zero_eq_shift_cube (L : ℕ) :
    nbox (0 : Site d) L = ArwDensity.shift d (fun _ => -(L : ℤ)) (cube d (2 * L + 1)) := by
  ext x
  simp only [nbox, ArwDensity.shift, Finset.mem_map_equiv, cube, Fintype.mem_piFinset,
    Finset.mem_Icc, Finset.mem_Ico]
  refine forall_congr' fun i => ?_
  simp
  omega

/-- The concentration of the number of visits, on a centred box. -/
lemma walk_dev_nbox [NeZero d] (hW : WalkConc) (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) (h : Site d → ℕ) (x : Site d) (hx : x ∈ nbox (0 : Site d) L)
      (t : ℝ), 0 < t →
      arrowMeasure d {a | ∀ k : ℕ, walkOdo d (nbox (0 : Site d) L) h a x = k →
          t ≤ |(k : ℝ) - meanVisits d (nbox (0 : Site d) L) h ⟨x, hx⟩|}
        ≤ ENNReal.ofReal (2 * Real.exp (-c * t ^ 2 /
          (Real.log (2 * ((2 * L + 1 : ℕ) : ℝ))
            * (meanVisits d (nbox (0 : Site d) L) h ⟨x, hx⟩ + t)))) := by
  obtain ⟨c, hc, H⟩ := hW d (by omega)
  simp only [gBound_of_two_le hd] at H
  refine ⟨c, hc, fun L => ?_⟩
  rw [nbox_zero_eq_shift_cube L]
  intro h x hx t ht
  exact H (2 * L + 1) (by omega) _ h ⟨x, hx⟩ t ht

/-- The mean number of visits of the walks started at the origin. -/
lemma meanVisits_single_source {V : Finset (Site d)} (h0 : (0 : Site d) ∈ V) (n : ℕ) {x : Site d}
    (hx : x ∈ V) : meanVisits d V (Pi.single 0 n) ⟨x, hx⟩ = (n : ℝ) * greenAt d V 0 x := by
  have hs : greenMat d V ⟨x, hx⟩ ⟨0, h0⟩ = greenMat d V ⟨0, h0⟩ ⟨x, hx⟩ :=
    congrFun (congrFun (greenMat_transpose V) ⟨0, h0⟩) ⟨x, hx⟩
  have hg : greenAt d V 0 x = greenMat d V ⟨0, h0⟩ ⟨x, hx⟩ := by
    rw [greenAt, dite_eq_left ⟨h0, hx⟩]
  rw [hg, ← hs]
  simp only [meanVisits, pot, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ⟨0, h0⟩]
  · simp [mul_comm]
  · intro i _ hi
    have : (i : Site d) ≠ 0 := fun h => hi (Subtype.ext h)
    simp [this]
  · simp

/-- At a site without jumps, the walks of all particles are dominated by the walks of one particle
per site in the instructions left after the filling. -/
lemma walk_le_of_no_jumps [NeZero d] (hFA : FillAbelian) (hWM : WalkMono) (lam : ℝ)
    (V : Finset (Site d)) (h : Site d → ℕ) (ins : Site d → ℕ → Instr d)
    (hfull : ∀ y, {j | ins y j ≠ none}.Infinite) (hfin : ∀ x, odoV d V (h, ins) x ≠ ⊤)
    {x : Site d} (hx : x ∈ V) (hj : (arwModel d lam).jumps V h ins x = 0) :
    walkOdo d V h ((arwModel d lam).arrow ins) x
      ≤ walkOdo d V (fun _ => 1) ((arwModel d lam).arrow
          (shiftIns d (fun y => (fillOdo d V (h, ins) y).toNat) ins)) x := by
  obtain ⟨-, hζ, -, hwalk, -⟩ := hFA d V h ins hfull hfin
  have hJ : jumpsOut d (h, ins) x (fillOdo d V (h, ins) x).toNat = 0 := by
    have h1 : jumpsOut d (h, ins) x (odoV d V (h, ins) x).toNat = 0 := by
      have h2 : (if odoV d V (h, ins) x = ⊤ then ⊤
          else (jumpsOut d (h, ins) x (odoV d V (h, ins) x).toNat : ℕ∞)) = 0 := hj
      rw [ite_eq_right (hfin x)] at h2
      exact_mod_cast h2
    have hle : (fillOdo d V (h, ins) x).toNat ≤ (odoV d V (h, ins) x).toNat :=
      ENat.toNat_le_toNat (fillOdo_le_odoV V (h, ins) x) (hfin x)
    refine Nat.le_zero.1 (h1 ▸ ?_)
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hle))
  have h3 := hwalk x hx
  change walkOdo d V h ((arwModel d lam).arrow ins) x
    = (jumpsOut d (h, ins) x (fillOdo d V (h, ins) x).toNat : ℕ∞) + _ at h3
  rw [h3, hJ, Nat.cast_zero, zero_add]
  refine hWM d V _ _ _ (fun y => ?_) x
  by_cases hy : y ∈ V
  · exact hζ y hy
  · simp [hy]

end ArwPoint
