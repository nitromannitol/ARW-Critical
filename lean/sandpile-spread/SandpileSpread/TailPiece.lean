/-
Below the critical density, the number of jumps from the origin in the stochastic sandpile on the
whole lattice has a stretched exponential tail. This follows from the exponential tail in all
lattice cubes, since the centred boxes exhaust the lattice. The choice of constants follows
`lean/arw-spread/Spread/P10.lean`.
-/
import SandpileSpread.Pieces
import ArwPoint.GreenBox

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim SandpilePoint
open scoped NNReal ENNReal Classical

namespace SandpileSpread

/-- The centred box of radius `n` is a lattice cube of side `2n + 1`. -/
private lemma isCube_nbox (d n : ℕ) : IsCube (nbox (0 : Site d) n) :=
  ⟨fun _ => -(n : ℤ), 2 * n + 1, by omega, nbox_eq_shift n⟩

/-- The centred boxes grow with the radius. -/
private lemma nbox_mono {d : ℕ} : Monotone fun n : ℕ => nbox (0 : Site d) n := by
  intro a b hab y hy
  rw [mem_nbox_zero] at hy ⊢
  intro i
  obtain ⟨h1, h2⟩ := hy i
  have hab' : (a : ℤ) ≤ b := by exact_mod_cast hab
  constructor <;> omega

/-- If at least `k` jumps are made from the origin when the lattice is stabilized, then at least
`k` are made there already when some centred box is stabilized. -/
private lemma exists_nbox {d : ℕ} [NeZero d] (hF : SOdoFacts d) (ω : SStacks d) (k : ℕ)
    (hk : (k : ℕ∞) ≤ sOdometer d ω 0) : ∃ n, (k : ℕ∞) ≤ sOdoV d (nbox 0 n) ω 0 := by
  rw [hF.cubes] at hk
  rcases k with _ | m
  · exact ⟨0, by simp⟩
  · have hlt : (m : ℕ∞) < ⨆ n : ℕ, sOdoV d (nbox 0 n) ω 0 :=
      (ENat.add_one_le_iff (ENat.natCast_ne_top m)).1 (by exact_mod_cast hk)
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 hlt
    exact ⟨n, by exact_mod_cast (ENat.add_one_le_iff (ENat.natCast_ne_top m)).2 hn⟩

/-- The tail of the odometer at the origin on the lattice is bounded by any common bound of its
tails on the centred boxes. -/
private lemma measure_le_nbox {d : ℕ} [NeZero d] (hF : SOdoFacts d) (p : ℝ≥0) (k : ℕ)
    (B : ℝ≥0∞) (hB : ∀ n, sLaw d p {ω | (k : ℕ∞) ≤ sOdoV d (nbox 0 n) ω 0} ≤ B) :
    sLaw d p {ω | (k : ℕ∞) ≤ sOdometer d ω 0} ≤ B := by
  have hmono : Monotone fun n => {ω : SStacks d | (k : ℕ∞) ≤ sOdoV d (nbox 0 n) ω 0} :=
    fun a b hab ω hω => le_trans hω (hF.mono_set _ _ ω (nbox_mono hab) 0)
  have hsub : {ω | (k : ℕ∞) ≤ sOdometer d ω 0} ⊆
      ⋃ n, {ω : SStacks d | (k : ℕ∞) ≤ sOdoV d (nbox 0 n) ω 0} :=
    fun ω hk => Set.mem_iUnion.2 (exists_nbox hF ω k hk)
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion (μ := sLaw d p)]
  exact iSup_le hB

/-- Below `ρ_c`, the odometer of the sandpile at the origin of `ℤ^d` has a stretched exponential
tail, given the exponential tail at every site of every lattice cube. -/
theorem TailPiece_holds : TailPiece := by
  intro hO d _ hbox p hp
  obtain ⟨C, c, hc, hC⟩ := hbox p hp
  refine ⟨max C 0 * Real.exp c, c, hc, fun k hk => ?_⟩
  set R0 := Nat.sqrt k
  have hR1 : 1 ≤ R0 := Nat.sqrt_pos.2 hk
  have hRk : R0 ^ 2 ≤ k := Nat.sqrt_le' k
  have hstep : sLaw d p {ω | (k : ℕ∞) ≤ sOdometer d ω 0}
      ≤ ENNReal.ofReal (C * Real.exp (-c * R0)) := by
    refine measure_le_nbox (hO d) p k _ fun n => ?_
    refine le_trans (measure_mono fun ω (hω : (k : ℕ∞) ≤ _) => ?_)
      (hC _ (isCube_nbox d n) 0 R0 hR1)
    show ((R0 ^ 2 : ℕ) : ℕ∞) ≤ _
    exact le_trans (by exact_mod_cast hRk) hω
  refine hstep.trans (ENNReal.ofReal_le_ofReal ?_)
  have hs : Real.sqrt k < R0 + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hexp : Real.exp (-c * R0) ≤ Real.exp c * Real.exp (-c * Real.sqrt k) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [mul_lt_mul_of_pos_left hs hc])
  calc C * Real.exp (-c * R0) ≤ max C 0 * Real.exp (-c * R0) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * (Real.exp c * Real.exp (-c * Real.sqrt k)) :=
        mul_le_mul_of_nonneg_left hexp (le_max_right _ _)
    _ = max C 0 * Real.exp c * Real.exp (-c * Real.sqrt k) := by ring

end SandpileSpread
