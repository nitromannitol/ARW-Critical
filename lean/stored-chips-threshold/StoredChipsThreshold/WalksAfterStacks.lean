import StoredChipsThreshold.RawEstimateWalks

/-!
The conditional step, for a deterministic input `t` and the law `stackLaw` from any initial heights:
after the stabilization of `t` the directions that are left are fresh, so a bound for a set of
directions that may depend on the terminal heights on `V`, and holds for each of their values, holds
after the stabilization. With it goes the exponent of the walk estimate for a tolerance of order
`L^2`. The comparison of the jumps of a rule with the visits of the walks is
`RawWalks.jumps_le_walk`, and the measurability of the visits is `Characters.measurable_walk`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred poissonInput)

namespace HeightStacks.Threshold

variable {d : ℕ}

/-- The event that the terminal heights on `V` are `κ` is measurable. -/
lemma measurableSet_terminal (h1 : JumpCountEquation) (R : Rule) [NeZero d] (V : Finset (Site d))
    (t : Site d → ℕ) (κ : V → Fin (R.B + 1)) :
    MeasurableSet {ω : DirSt d × HtSt R d | ∀ y : V, terminal V t ω y = κ y} := by
  have hj : ∀ x, Measurable fun ω : DirSt d × HtSt R d => jumps V t ω.1 ω.2 x :=
    ((h1 R d).2.2.2.1 V t (fun _ => 0)).1
  have hmj : Measurable fun ω : DirSt d × HtSt R d => madeJumps V t ω :=
    Measurable.of_eval fun x => (measurable_of_countable ENat.toNat).comp (hj x)
  have harr : ∀ x, Measurable fun ω : DirSt d × HtSt R d => arrived V t ω x := by
    intro x
    unfold arrived
    split_ifs
    · refine measurable_const.add (Finset.measurable_sum _ fun y _ => ?_)
      have hsum : ∀ n : ℕ, Measurable fun ω : DirSt d × HtSt R d => sentTo ω.1 y x n := fun n => by
        have : (fun ω : DirSt d × HtSt R d => sentTo ω.1 y x n)
            = fun ω => ∑ k ∈ Finset.range n, if nbr y (ω.1 y k) = x then 1 else 0 := by
          funext ω
          exact Finset.card_filter _ _
        rw [this]
        exact Finset.measurable_sum _ fun k _ =>
          (measurable_of_countable fun a : Fin d × Bool => if nbr y a = x then 1 else 0).comp
            ((measurable_pi_apply k).comp ((measurable_pi_apply y).comp measurable_fst))
      refine measurable_to_countable' fun a => ?_
      have hpre : (fun ω : DirSt d × HtSt R d => sentTo ω.1 y x (madeJumps V t ω y)) ⁻¹' {a}
          = ⋃ n : ℕ, (fun ω => madeJumps V t ω y) ⁻¹' {n} ∩
              (fun ω : DirSt d × HtSt R d => sentTo ω.1 y x n) ⁻¹' {a} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨n, hn, h⟩ => hn ▸ h⟩
      rw [hpre]
      exact MeasurableSet.iUnion fun n =>
        (((measurable_pi_apply y).comp hmj) (measurableSet_singleton n)).inter
          (hsum n (measurableSet_singleton a))
    · exact measurable_const
  have : {ω : DirSt d × HtSt R d | ∀ y : V, terminal V t ω y = κ y}
      = ⋂ y : V, ⋃ n : ℕ, (fun ω => arrived V t ω y) ⁻¹' {n} ∩
          (fun ω : DirSt d × HtSt R d => ω.2 y n) ⁻¹' {κ y} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff, terminal]
    exact forall_congr' fun y => ⟨fun h => ⟨_, rfl, h⟩, fun ⟨n, hn, h⟩ => hn ▸ h⟩
  rw [this]
  refine MeasurableSet.iInter fun y => MeasurableSet.iUnion fun n =>
    (harr y (measurableSet_singleton n)).inter ?_
  have hm : Measurable fun ω : DirSt d × HtSt R d => ω.2 y n :=
    (measurable_pi_apply n).comp ((measurable_pi_apply (y : Site d)).comp measurable_snd)
  exact hm (measurableSet_singleton (κ y))

/-- After the stabilization of a deterministic input the directions that are left are
fresh. The set `A κ` may depend on the terminal heights `κ` on `V`. -/
theorem stackLaw_after_le (h1 : JumpCountEquation) (hb : FreshAfterStabilization) (R : Rule)
    [NeZero d] (V : Finset (Site d))
    (t : Site d → ℕ) (x0 : Site d → Fin (R.B + 1))
    (A : (V → Fin (R.B + 1)) → Set (DirSt d)) (hA : ∀ κ, MeasurableSet (A κ)) (β : ℝ≥0∞)
    (hβ : ∀ κ, dirLaw d (A κ) ≤ β) :
    stackLaw R d x0 {ω | after ω.1 (madeJumps V t ω) ∈ A fun y => terminal V t ω y} ≤ β := by
  have hdir : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  have hch : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by
    unfold chainLaw; infer_instance
  have hht : ∀ x1 : Site d → Fin (R.B + 1), IsProbabilityMeasure (heightLaw R d x1) := fun x1 => by
    unfold heightLaw; infer_instance
  have hst : IsProbabilityMeasure (stackLaw R d x0) := by unfold stackLaw; infer_instance
  set S : (V → Fin (R.B + 1)) →
      Set ((Site d → ℕ) × (Site d → ℕ) × DirSt d × HtSt R d) := fun κ =>
    {r | ∀ y : V, r.2.2.2 y (r.2.1 y) = κ y} with hS
  have hSm : ∀ κ, MeasurableSet (S κ) := fun κ => by
    have : S κ = ⋂ y : V, ⋃ n : ℕ,
        {r : (Site d → ℕ) × (Site d → ℕ) × DirSt d × HtSt R d | r.2.1 y = n} ∩
          {r | r.2.2.2 y n = κ y} := by
      ext r
      simp only [hS, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
      exact forall_congr' fun y => ⟨fun h => ⟨_, rfl, h⟩, fun ⟨n, hn, h⟩ => hn ▸ h⟩
    rw [this]
    refine MeasurableSet.iInter fun y => MeasurableSet.iUnion fun n => MeasurableSet.inter ?_ ?_
    · have hm : Measurable fun r : (Site d → ℕ) × (Site d → ℕ) × DirSt d × HtSt R d =>
          r.2.1 y := (measurable_pi_apply (y : Site d)).comp (measurable_fst.comp measurable_snd)
      exact hm (measurableSet_singleton n)
    · have hm : Measurable fun r : (Site d → ℕ) × (Site d → ℕ) × DirSt d × HtSt R d =>
          r.2.2.2 y n := (measurable_pi_apply n).comp
        ((measurable_pi_apply (y : Site d)).comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      exact hm (measurableSet_singleton (κ y))
  have hF : ∀ κ, {ω : DirSt d × HtSt R d | readPart V t ω ∈ S κ}
      = {ω | ∀ y : V, terminal V t ω y = κ y} := fun κ => by
    ext ω
    simp only [hS, Set.mem_ofPred_eq, readPart, min_self, terminal]
  have hdisj : Pairwise (Function.onFun Disjoint
      fun κ : V → Fin (R.B + 1) => {ω : DirSt d × HtSt R d | ∀ y : V, terminal V t ω y = κ y}) :=
    fun κ κ' hne => Set.disjoint_left.2 fun ω hω hω' =>
      hne (funext fun y => (hω y).symm.trans (hω' y))
  have hcover : {ω : DirSt d × HtSt R d |
        after ω.1 (madeJumps V t ω) ∈ A fun y => terminal V t ω y}
      ⊆ ⋃ κ : V → Fin (R.B + 1), {ω | readPart V t ω ∈ S κ ∧
          after ω.1 (madeJumps V t ω) ∈ A κ ∧
          after ω.2 (arrived V t ω) ∈ (Set.univ : Set (HtSt R d))} := by
    intro ω hω
    refine Set.mem_iUnion.2 ⟨fun y => terminal V t ω y, ?_, hω, Set.mem_univ _⟩
    exact (Set.ext_iff.1 (hF _) ω).2 fun _ => rfl
  have hterm : ∀ κ, stackLaw R d x0 {ω | readPart V t ω ∈ S κ ∧
        after ω.1 (madeJumps V t ω) ∈ A κ ∧
        after ω.2 (arrived V t ω) ∈ (Set.univ : Set (HtSt R d))}
      ≤ β * stackLaw R d x0 {ω | ∀ y : V, terminal V t ω y = κ y} := by
    intro κ
    rw [hb R d V t x0 (S κ) (A κ) Set.univ (hSm κ) (hA κ) MeasurableSet.univ]
    simp only [measure_univ, mul_one]
    rw [setLIntegral_const, hF]
    exact mul_le_mul' (hβ κ) le_rfl
  refine le_trans (measure_mono hcover) (le_trans (measure_iUnion_le _) ?_)
  refine le_trans (ENNReal.tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_mul_left, ← measure_iUnion hdisj fun κ => measurableSet_terminal h1 R V t κ]
  exact le_trans (mul_le_mul' le_rfl prob_le_one) (mul_one _).le

/-- The exponent of the walk estimate is of order `L` when the tolerance is `δ L^2`, the mean at
most `K L^2` and the Green bound `g` at most `a L`. -/
lemma walk_exponent {c δ K a g w L : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (hK : 0 ≤ K) (ha : 0 < a)
    (hL : 0 < L) (hg : 0 < g) (hga : g ≤ a * L) (hw : 0 ≤ w) (hwK : w ≤ K * L ^ 2) :
    c * δ ^ 2 / (a * (K + δ)) * L ≤ c * (δ * L ^ 2) ^ 2 / (g * (w + δ * L ^ 2)) := by
  have hs : 0 < δ * L ^ 2 := by positivity
  have hden : 0 < g * (w + δ * L ^ 2) := mul_pos hg (by linarith)
  rw [le_div_iff₀ hden]
  have h₁ : g * (w + δ * L ^ 2) ≤ a * L * ((K + δ) * L ^ 2) :=
    mul_le_mul hga (by linarith) (by linarith) (by positivity)
  have h₂ : c * δ ^ 2 / (a * (K + δ)) * L * (a * L * ((K + δ) * L ^ 2))
      = c * (δ * L ^ 2) ^ 2 := by
    have : K + δ ≠ 0 := by positivity
    field_simp
  rw [← h₂]
  exact mul_le_mul_of_nonneg_left h₁ (by positivity)

end HeightStacks.Threshold
