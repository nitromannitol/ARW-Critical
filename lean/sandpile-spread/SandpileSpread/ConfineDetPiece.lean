/-
The deterministic half of confinement for the stochastic sandpile. If a particle which starts in
`B_R` leaves `B_{2R}`, then either the stabilization of `B_{3R}` makes at least `R0^2` jumps at
some site, or the woven instruction lists contain a long path of departures through an empty
region with small odometer.

The argument is adapted from `lean/arw-spread/Spread/P15.lean`, where the same inclusion of events
is proved for activated random walk.
-/
import SandpileSpread.Shared
import Spread.P3
import Spread.P12
import Spread.P13
import Spread.P14

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim SandpilePoint
open scoped NNReal ENNReal Classical

namespace SandpileSpread

/-- If the first alternative fails, the cut input together with the woven lists gives a long
path of departures through an empty region. -/
theorem ConfineDetPiece_holds : ConfineDetPiece := by
  intro weaveP arrive d _ θ _ R R0 hR hR0 ω hleave
  by_cases h1 : ∃ y ∈ box d (3 * R), ((R0 ^ 2 : ℕ) : ℕ∞) ≤ sOdoV d (box d (3 * R)) ω y
  · exact Or.inl h1
  right
  push Not at h1
  -- the sandpile odometer is the number of jumps of activated random walk on the woven lists
  have key : ∀ (Q : Finset (Site d)) (g : Site d → ℕ) (x : Site d),
      sOdoV d Q (g, ω.2) x = ArwSpread.jumpsV d Q (g, woven ω.2) x :=
    fun Q g x => (weaveP d 1 one_pos).2.2.1 Q g ω.2 x
  set ω' : Stacks d := ((sCut d R ω).1, woven ω.2) with hω'
  have hzero : ∀ y, y ∉ box d R → ω'.1 y = 0 := fun y hy => by simp [hω', sCut, hy]
  have hsmallJ : ∀ y ∈ box d (3 * R),
      ArwSpread.jumpsV d (box d (3 * R)) ω' y ≤ (⌊θ * ((R / 10 : ℕ) : ℝ) ^ 2⌋₊ : ℕ∞) := by
    intro y hy
    have hω1 : ArwSpread.jumpsV d (box d (3 * R)) ω' y
        ≤ ArwSpread.jumpsV d (box d (3 * R)) (ω.1, woven ω.2) y := by
      refine (ArwSpread.JumpsMono_holds d _ _ ω'.1 ω.1 (woven ω.2) subset_rfl
        (fun z _ => ?_) y).2
      show (if z ∈ box d R then ω.1 z else 0) ≤ ω.1 z
      split_ifs <;> simp
    have h1' : ArwSpread.jumpsV d (box d (3 * R)) (ω.1, woven ω.2) y < ((R0 ^ 2 : ℕ) : ℕ∞) := by
      rw [← key]
      exact h1 y hy
    refine hω1.trans (h1'.le.trans ?_)
    have h4 : R0 ^ 2 ≤ ⌊θ * ((R / 10 : ℕ) : ℝ) ^ 2⌋₊ := Nat.le_floor (by push_cast; exact hR0)
    exact_mod_cast h4
  -- a particle arrives outside `B_{2R}`
  have hω : ∃ x ∉ box d (2 * R), odometer d ω' x ≠ 0 := by
    obtain ⟨y, -, k, hk, hout⟩ := hleave
    exact ⟨_, hout, arrive d (sCut d R ω).1 ω.2 y k hk⟩
  -- an instruction is used in `B_{3R} \ B_{2R}`
  have hshell : ∃ x ∈ box d (3 * R), x ∉ box d (2 * R) ∧ odoV d (box d (3 * R)) ω' x ≠ 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨x, hx, hodo⟩ := hω
    exact hodo (ArwSpread.StableVolume_holds d ω' R (by omega) hzero hno x hx)
  obtain ⟨x, -, hx2, hodo⟩ := hshell
  have hxR : x ∉ box d R := fun h => hx2 (mem_box'.2 fun i => by
    have := mem_box'.1 h i; push_cast; omega)
  obtain ⟨Γ, z, w, hchain, hhead, hlast, hz, hadj, hjump⟩ :=
    ArwSpread.PathBack_holds d (box d (3 * R)) ω' x (hzero x hxR) hodo
  have hzR : z ∈ box d ((5 * R + 3) / 4 - 1) := by
    have hzR' : z ∈ box d R := by
      by_contra h; exact hz (hzero z h)
    refine mem_box'.2 fun i => ?_
    have := mem_box'.1 hzR' i
    omega
  have hwb : w ∉ box d (7 * R / 4 - 1) := by
    intro h
    refine hx2 (mem_box'.2 fun i => ?_)
    have := mem_box'.1 h i
    have := adj_coord hadj i
    push_cast
    omega
  obtain ⟨Δ, x0, xe, hΔ, hΔh, hΔl, hΔm, hx0, i, hfar⟩ :=
    ArwSpread.Segment_holds d Γ z w ((5 * R + 3) / 4) (7 * R / 4) (by omega) (by omega)
      hchain hhead hlast hzR hwb
  refine ⟨x0, hx0, ?_⟩
  have hnear : ∀ y ∈ nearPath (R / 10) Δ, y ∈ box d (3 * R) ∧ y ∉ box d R := by
    rintro y ⟨v, hv, hyv⟩
    obtain ⟨-, hvb, hva⟩ := hΔm v hv
    simp only [nbox, Fintype.mem_piFinset, Finset.mem_Icc] at hyv
    constructor
    · refine mem_box'.2 fun j => ?_
      have := mem_box'.1 hvb j
      have := hyv j
      push_cast
      omega
    · rw [mem_box'] at hva ⊢
      push Not at hva ⊢
      obtain ⟨j, hj⟩ := hva
      refine ⟨j, fun hj' => ?_⟩
      have := hyv j
      by_cases hneg : -(((5 * R + 3) / 4 - 1 : ℕ) : ℤ) ≤ v j
      · have := hj hneg; omega
      · omega
  have hodoIn : ∀ y, odoIn (wovenModel d) ↑(box d (3 * R)) ω'.1 (woven ω.2) y
      = ArwSpread.jumpsV d (box d (3 * R)) ω' y := by
    intro y
    refine le_antisymm (iSup₂_le fun Q hQ => ?_) ?_
    · exact (ArwSpread.JumpsMono_holds d Q _ ω'.1 ω'.1 ω'.2 (by exact_mod_cast hQ)
        (fun _ _ => le_rfl) y).2
    · exact le_iSup₂_of_le (box d (3 * R)) subset_rfl le_rfl
  refine ⟨↑(box d (3 * R)), ω'.1, Δ, xe, hΔ, hΔh, hΔl, ⟨i, hfar⟩, fun v hv => ?_,
    fun y hy => ?_, fun y hy => ?_⟩
  · rw [hodoIn]
    exact hjump v (hΔm v hv).1
  · exact ⟨(hnear y hy).1, hzero y (hnear y hy).2⟩
  · rw [hodoIn]
    exact hsmallJ y (hnear y hy).1

end SandpileSpread
