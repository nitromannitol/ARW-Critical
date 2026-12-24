/-
Activated random walk in dimension one, the driven odometer: conservation of particles at each
site. At the end of the run no particle is active, so the particles at a site are its sleeper, and
the counting identity along the run is the balance equation.
-/
import ArwInterface.WalkDom
import ArwDensity.StackProb

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwInterface

namespace RunCount

/-- The first `m` signs at `j`: their number and their sum. -/
lemma rights_lefts {σ : ℕ → ℕ → ℤ} {j : ℕ} (hσ : ∀ k, σ j k = 1 ∨ σ j k = -1) (m : ℕ) :
    rights σ j m + lefts σ j m = m ∧
      ∑ k ∈ Finset.range m, σ j k = (rights σ j m : ℤ) - lefts σ j m := by
  induction m with
  | zero => simp [rights, lefts]
  | succ m ih =>
    rw [rights_succ, lefts_succ, Finset.sum_range_succ, ih.2]
    have h1 := ih.1
    rcases hσ m with h | h <;> simp [h] <;> omega

/-- Almost every sample has infinitely many jumps in each list. -/
lemma ae_infinite (inf : InfiniteJumps) {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ω ∂sampleLaw lam n, ∀ x : Site 1, {t | ω.2.2 x t ≠ none}.Infinite := by
  have := isProbabilityMeasure_instrLaw 1 lam le_rfl hlam
  have : IsProbabilityMeasure (insLaw lam) := by
    unfold insLaw
    infer_instance
  have : IsFiniteMeasure ((n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (dom n))) :=
    Measure.smul_finite _ (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (by omega)))
  have : IsFiniteMeasure (addLaw n) := by
    unfold addLaw
    infer_instance
  have h := (Measure.quasiMeasurePreserving_snd (μ := addLaw n) (ν := insLaw lam)).comp
    (Measure.quasiMeasurePreserving_snd (μ := firstLaw lam n)
      (ν := (addLaw n).prod (insLaw lam)))
  exact h.ae (inf lam hlam)

/-- The balance equation at a sample with infinitely many jumps in each list whose run ends. -/
lemma balance_of_done {n : ℕ} {ω : Sample n}
    (hinf : ∀ x : Site 1, {t | ω.2.2 x t ≠ none}.Infinite)
    (hdone : ∃ t, Done n (run n ω t)) {lam : ℝ} {i : ℕ} (hi : i ∈ Finset.Icc 1 n) :
    -(1 / 2 : ℝ) * ((modelU n (i + 1) ω : ℝ) + modelU n (i - 1) ω - 2 * modelU n i ω)
      = ((modelProcess lam).H (n := n) i ω : ℝ) + modelXi n i ω - modelEta n i ω
        + (1 / 2) * (((modelProcess lam).M (n := n) (i - 1) ω : ℝ)
          - (modelProcess lam).M (n := n) (i + 1) ω) := by
  classical
  set s := run n ω (Nat.find hdone) with hs
  have hfinal : final n ω = s := by
    unfold final
    rw [dite_eq_left hdone]
  have hd : Done n s := Nat.find_spec hdone
  have hg : Good n ω s := good_run n ω _
  set K := jumps ω.2.2 s.2.1 with hK
  have hU : ∀ j, modelU n j ω = K j := by
    intro j
    unfold modelU
    rw [hfinal, ← jumps_eq_jumpsOut]
  have hM : ∀ j, (modelProcess lam).M (n := n) j ω
      = (rights (sigOf ω.2.2) j (K j) : ℤ) - lefts (sigOf ω.2.2) j (K j) := by
    intro j
    rw [← (rights_lefts (sig_of_infinite hinf j) (K j)).2, ← hU j]
    rfl
  have hsum : ∀ j, rights (sigOf ω.2.2) j (K j) + lefts (sigOf ω.2.2) j (K j) = K j :=
    fun j => (rights_lefts (sig_of_infinite hinf j) (K j)).1
  have hH : (modelProcess lam).H (n := n) i ω
      = ((Finset.range s.2.2).filter fun r => modelX n r ω = i).card := by
    rw [hd.2]
    rfl
  have heta : parts (s.1 (pt i)) = modelEta n i ω := by
    have h0 := firstActive_none hd.1 hi
    have hmem : pt i ∈ dom n := pt_mem_dom.2 hi
    unfold modelEta
    rw [hfinal]
    cases h : s.1 (pt i) with
    | none => simp [hmem, parts]
    | some k =>
      rw [h] at h0
      have hk : k = 0 := by simpa [actives] using h0
      simp [parts, hk]
  have hbal := hg.balance i hi
  rw [heta, ← hK] at hbal
  unfold started inn at hbal
  rw [← hH] at hbal
  have h1 := hsum (i - 1)
  have h2 := hsum (i + 1)
  rw [hU, hU, hU, hM, hM]
  have e1 : (K (i - 1) : ℝ) = rights (sigOf ω.2.2) (i - 1) (K (i - 1))
      + lefts (sigOf ω.2.2) (i - 1) (K (i - 1)) := by exact_mod_cast h1.symm
  have e2 : (K (i + 1) : ℝ) = rights (sigOf ω.2.2) (i + 1) (K (i + 1))
      + lefts (sigOf ω.2.2) (i + 1) (K (i + 1)) := by exact_mod_cast h2.symm
  have e3 : (modelEta n i ω : ℝ) + K i = modelXi n i ω + (modelProcess lam).H (n := n) i ω
      + (rights (sigOf ω.2.2) (i - 1) (K (i - 1))
        + lefts (sigOf ω.2.2) (i + 1) (K (i + 1))) := by exact_mod_cast hbal
  push_cast
  linear_combination e3 - (1 / 2 : ℝ) * e1 - (1 / 2 : ℝ) * e2

end RunCount

open RunCount

/-- `eq:balance` for the model. The premise on the used signs is not needed. -/
theorem balance1_holds : Balance1Piece := by
  intro inf term _ lam hlam n
  show ∀ᵐ ω ∂sampleLaw lam n, ∀ i ∈ Finset.Icc 1 n, _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Filter.Eventually.of_forall fun ω i hi => by simp at hi
  filter_upwards [ae_infinite inf hlam hn, term lam hlam n] with ω h1 h2 i hi
  exact balance_of_done h1 h2 hi

end ArwInterface
