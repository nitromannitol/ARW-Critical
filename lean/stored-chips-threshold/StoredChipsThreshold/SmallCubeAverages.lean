import StoredChipsThreshold.FrozenDirections
import StoredChipsThreshold.SmallCubeSide
import StoredChipsThreshold.TestBasics
import StoredChips.DensityFromClaims
import StoredChips.Statements
import StoredChips.TwoSidedChain
import StoredChips.MarkovProperty
import StoredChips.SourceShift
import StoredChips.FreshAfterStabilization
import StoredChips.StackReading
import StoredChips.TerminalLawStationary
import StoredChips.LeastSolutions
import StoredChips.ShiftsAndInverseEquation

/-!
`SmallCubeAverages`. In a small cube `Q` of a larger set `W` the stabilization is the one in `Q`
with one of few additional inputs, by `BoundaryInputCount`. For each of them the estimate (high) and
the concentration of the stationary law bound the probability that the mean height is far from `ρ`.
The union over the inputs and over the cubes in `W` is negligible.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule Heights IsStationary Concentration centred average)

namespace HeightStacks.Threshold

namespace SmallCubes

variable {d : ℕ}

/-- The terminal law of the first theorem is a stationary law of the driven chain. -/
lemma isStationary_statVec (R : Rule) [NeZero d] {V : Finset (Site d)} (hV : V.Nonempty) :
    IsStationary (statVec R V) :=
  (P5b_holds T4a_holds P4a_holds (P4b_holds P3a1_holds P3a2_holds T4a_holds P4a_holds)
    (P5a_holds T1b_holds P3a1_holds) P3a1_holds R d V hV).2

lemma prob_statVec_le {R : Rule} [NeZero d] {ρ δ C c : ℝ} {m : ℕ} (hm : 1 ≤ m) (z : Site d)
    (h : ∀ p : Heights R (StoredChips.cube z m) → ℝ, IsStationary p →
      StoredChips.prob p {y | δ < |average y - ρ|} ≤ C * Real.exp (-c * (m : ℝ) ^ d)) :
    StoredChips.prob (statVec R (shift d z (cube d m))) {y | δ < |average y - ρ|}
      ≤ C * Real.exp (-c * (m : ℝ) ^ d) := by
  rw [← cube_eq z m]
  refine h _ (isStationary_statVec R ⟨z, ?_⟩)
  exact Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ⟨le_rfl, by omega⟩

lemma corner_mem {m : ℕ} (hm : 1 ≤ m) (z : Site d) : z ∈ shift d z (cube d m) := by
  rw [← cube_eq z m]
  exact Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ⟨le_rfl, by omega⟩

lemma card_centred_le (x : Site d) (n : ℕ) : ((centred x n).card : ℝ) ≤ (2 * (n : ℝ)) ^ d := by
  have h : (centred x n).card ≤ (2 * n) ^ d := by
    unfold centred
    rw [Fintype.card_piFinset]
    refine (Finset.prod_le_pow_card _ _ (2 * n) fun i _ => ?_).trans_eq (by simp)
    rw [Int.card_Ioo]
    omega
  exact_mod_cast h

end SmallCubes

open SmallCubes

/-- `SmallCubeAverages`, from `LargeJumpCounts`, `BoundaryInputCount` and `JumpCountEquation`. -/
theorem smallCubeAverages_holds : LargeJumpCounts → BoundaryInputCount → JumpCountEquation →
    SmallCubeAverages := by
  intro h9 h11 h1 R d _ ρ hρ δ A N hδ
  obtain ⟨C₉, c₉, hC₉, hc₉, h9⟩ := h9 R d
  obtain ⟨Cρ, cρ, hCρ, hcρ, hconc⟩ := hρ δ hδ
  obtain ⟨C₁, hC₁, h11⟩ := h11 R d A
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (((side_condition d hC₉ hδ).and
    (side_decay d A N (K₁ := C₉ * Cρ) (K₂ := C₉) hδ hcρ hc₉ hC₁.le (by positivity) hC₉.le)).and
      (eventually_ge_atTop 2))
  refine ⟨|(1 : ℝ)| + (L₀ : ℝ) ^ N, fun L hL x W hW μ _ bd => ?_⟩
  have hst : IsProbabilityMeasure (stackLaw R d fun _ => 0) := by
    have h2 : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
    have h3 : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by
      unfold chainLaw; infer_instance
    have h4 : IsProbabilityMeasure (heightLaw R d fun _ => 0) := by
      unfold heightLaw; infer_instance
    unfold stackLaw
    infer_instance
  refine negligible_of_large hL L₀ fun hLL => ?_
  obtain ⟨⟨hcond, hdec⟩, hL2⟩ := hL₀ L hLL
  have hm : 1 ≤ side d L := (side_bounds (d := d) hL).1
  have h11L := h11 L hL2
  dsimp only at h11L
  choose T hTcard _ hT using h11L
  set m := side d L with hmdef
  -- the bound for one cube and one additional input
  set M : ℝ := C₉ * Cρ * Real.exp (-cρ * (m : ℝ) ^ d) +
    C₉ * (m : ℝ) ^ d * Real.exp (-(c₉ * (δ * (L : ℝ) ^ 2) / gBound d m)) with hM
  have hM0 : 0 ≤ M := by positivity
  set F : Site d → (Site d → ℕ) → Set ((Site d → ℕ) × DirSt d × HtSt R d) := fun z s =>
    {ω | (∀ y ∈ shift d z (cube d m), δ * (L : ℝ) ^ 2
        ≤ (madeJumps (shift d z (cube d m)) (testInput W ω.1 bd ω.2.1 + s) ω.2 y : ℝ)) ∧
      (fun i : shift d z (cube d m) =>
        terminal (shift d z (cube d m)) (testInput W ω.1 bd ω.2.1 + s) ω.2 i)
          ∈ {y : Heights R (shift d z (cube d m)) | δ < |average y - ρ|}} with hF
  have hone : ∀ z, shift d z (cube d m) ⊆ W → ∀ s,
      (μ.prod (stackLaw R d fun _ => 0)) (F z s) ≤ ENNReal.ofReal M := fun z hz s => by
    refine freeze_input μ bd hz s _ _ _ fun h =>
      (h9 m hm z h _ _ hcond).trans (ENNReal.ofReal_le_ofReal ?_)
    have := prob_statVec_le hm z (hconc z m hm)
    rw [hM, mul_assoc C₉ Cρ]
    gcongr
  -- the event is covered
  set Z := W.filter fun z => shift d z (cube d m) ⊆ W with hZ
  have hcover := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := stackLaw R d fun _ => 0) |>.ae
    (ae_jumps_ne_top h1 R W)
  refine le_trans (measure_mono_ae (t := ⋃ z ∈ Z, ⋃ s ∈ T z, F z s) ?_) ?_
  · filter_upwards [hcover] with ω hω hmem
    obtain ⟨z, hzW, hjump, hdel, hfar⟩ := hmem
    obtain ⟨s, hs, heq⟩ := hT z W (testInput W ω.1 bd ω.2.1) ω.2.1 ω.2.2 hzW (hω _) hdel
    refine Set.mem_biUnion (Finset.mem_filter.2 ⟨hzW (corner_mem hm z), hzW⟩)
      (Set.mem_biUnion hs ⟨fun y hy => ?_, ?_⟩)
    · have : madeJumps W (testInput W ω.1 bd ω.2.1) ω.2 y
          = madeJumps (shift d z (cube d m)) (testInput W ω.1 bd ω.2.1 + s) ω.2 y :=
        congrArg ENat.toNat (heq y hy).1
      rw [← this]
      exact hjump y hy
    · have : average (fun i : shift d z (cube d m) =>
          terminal (shift d z (cube d m)) (testInput W ω.1 bd ω.2.1 + s) ω.2 i)
          = (∑ y ∈ shift d z (cube d m),
              ((terminal W (testInput W ω.1 bd ω.2.1) ω.2 y : ℕ) : ℝ))
            / ((shift d z (cube d m)).card : ℝ) := by
        unfold StoredChips.average
        rw [← Finset.sum_coe_sort (shift d z (cube d m))]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by
          have h := (heq i i.2).2
          simp only [Prod.mk.eta] at h
          simp only [h]
      change δ < |StoredChips.average _ - ρ|
      rw [this]
      exact hfar
  -- the union over the cubes and the inputs
  have hZcard : (Z.card : ℝ) ≤ (2 * (A : ℝ) * (L : ℝ)) ^ d := by
    refine le_trans ?_ ((card_centred_le x (A * L)).trans_eq (by push_cast; ring))
    exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans hW)
  set P : ℝ := Real.exp (C₁ * (m : ℝ) ^ (d - 1) * Real.log L) with hP
  have hz1 : ∀ z ∈ Z, (μ.prod (stackLaw R d fun _ => 0)) (⋃ s ∈ T z, F z s)
      ≤ ENNReal.ofReal (P * M) := fun z hz => by
    refine (measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun s _ => hone z (Finset.mem_filter.1 hz).2 s).trans ?_)
    rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hTcard z) hM0)
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hz1).trans ?_)
  rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hdec)
  exact mul_le_mul_of_nonneg_right hZcard (by positivity)

end HeightStacks.Threshold
