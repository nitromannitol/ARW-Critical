/-
Elementary facts on the charges of a barrier (l.929-960) which several proofs use: measurability
and sign of the payoff, and the cube which contains a site.

"l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
-/
import D4.Pieces.Charge

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type} [MeasurableSpace Ω]

lemma mem_cubeOf {M : ℕ} (hM : 1 ≤ M) (x : Z4) : x ∈ cubeOf M x := by
  have hM0 : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_
  have h1 := Int.mul_ediv_add_emod (x i) (M : ℤ)
  have h2 := Int.emod_nonneg (x i) hM0.ne'
  have h3 := Int.emod_lt_of_pos (x i) hM0
  dsimp only
  constructor <;> omega

lemma measurableSet_below (n b : ℝ) (g : ℝ → Z4 → Ω → ℝ) (y : Z4)
    (hm : ∀ s, Measurable (g s y)) (hc : ∀ ω, Continuous fun s => g s y ω) :
    MeasurableSet {ω | Below n b g ω y} := by
  rcases lt_or_ge n 0 with hn | hn
  · have h0 : {ω | Below n b g ω y} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω s hs => ?_
      rw [Set.Icc_eq_empty (not_le.2 hn)] at hs
      exact absurd hs (Set.notMem_empty s)
    rw [h0]
    exact MeasurableSet.univ
  have : Nonempty (Set.Icc (0 : ℝ) n) := ⟨⟨0, le_rfl, hn⟩⟩
  set u := TopologicalSpace.denseSeq (Set.Icc (0 : ℝ) n) with hu
  have h1 : {ω | Below n b g ω y} =
      ⋂ k : ℕ, {ω | g (u k) y ω - slope n * (u k : ℝ) ≤ b} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h k => h (u k) (u k).2, fun h s hs => ?_⟩
    have hcl : IsClosed {t : Set.Icc (0 : ℝ) n | g t y ω - slope n * (t : ℝ) ≤ b} :=
      isClosed_le (((hc ω).comp continuous_subtype_val).sub
        (continuous_const.mul continuous_subtype_val)) continuous_const
    have h2 : Set.range u ⊆ {t | g t y ω - slope n * (t : ℝ) ≤ b} := by
      rintro _ ⟨k, rfl⟩
      exact h k
    have h3 := hcl.closure_subset_iff.2 h2
    rw [(TopologicalSpace.denseRange_denseSeq _).closure_range] at h3
    exact h3 (Set.mem_univ ⟨s, hs⟩)
  rw [h1]
  exact MeasurableSet.iInter fun k =>
    measurableSet_le ((hm _).sub measurable_const) measurable_const

lemma measurable_payoff {n b d : ℝ} (g : ℝ → Z4 → Ω → ℝ)
    (hm : ∀ s y, Measurable (g s y)) (hc : ∀ y ω, Continuous fun s => g s y ω) :
    Measurable fun ω => payoff n b d g ω := by
  refine Measurable.of_eval fun y => ?_
  unfold payoff
  exact Measurable.ite (measurableSet_below n b g y (hm · y) (hc y))
    ((((hm n y).sub measurable_const).add measurable_const).max measurable_const)
    measurable_const

omit [MeasurableSpace Ω] in
lemma payoff_nonneg (n b d : ℝ) (g : ℝ → Z4 → Ω → ℝ) (ω : Ω) (y : Z4) :
    0 ≤ payoff n b d g ω y := by
  unfold payoff
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

end D4
