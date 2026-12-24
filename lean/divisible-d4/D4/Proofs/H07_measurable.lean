-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/- H07: measurable dependence on the data (l.887-891). -/
import D4.Proofs.Shared.HeatLimit

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology

namespace D4

/-- A measurable family of measures, set to zero where a ball has infinite mass, is an s-finite
kernel. -/
private theorem H07_measurable_kernel {Ω : Type} [MeasurableSpace Ω] (μ : Ω → Measure E4)
    (hμ : Measurable μ) :
    ∃ κ : Kernel Ω E4, IsSFiniteKernel κ ∧
      ∀ ω, IsLocallyFiniteMeasure (μ ω) → κ ω = μ ω := by
  classical
  set A : ℕ → Set E4 := disjointed fun n : ℕ => Metric.closedBall (0 : E4) n with hA
  have hAm : ∀ n, MeasurableSet (A n) :=
    MeasurableSet.disjointed fun n => Metric.isClosed_closedBall.measurableSet
  set G : Set Ω := {ω | ∀ n : ℕ, μ ω (Metric.closedBall (0 : E4) n) < ∞} with hG
  have hGm : MeasurableSet G := by
    have : G = ⋂ n : ℕ, {ω | μ ω (Metric.closedBall (0 : E4) n) < ∞} := by
      ext ω; simp [hG]
    rw [this]
    exact MeasurableSet.iInter fun n => measurableSet_lt
      ((Measure.measurable_coe Metric.isClosed_closedBall.measurableSet).comp hμ)
      measurable_const
  set S : ℕ × ℕ → Set Ω := fun i =>
    G ∩ {ω | (i.2 : ℝ≥0∞) ≤ μ ω (A i.1) ∧ μ ω (A i.1) < (i.2 : ℝ≥0∞) + 1} with hS
  have hSm : ∀ i, MeasurableSet (S i) := by
    intro i
    have h := (Measure.measurable_coe (hAm i.1)).comp hμ
    exact hGm.inter ((measurableSet_le measurable_const h).inter
      (measurableSet_lt h measurable_const))
  let K : ℕ × ℕ → Kernel Ω E4 := fun i =>
    Kernel.piecewise (hSm i) (Kernel.restrict ⟨μ, hμ⟩ (hAm i.1)) 0
  have hK : ∀ i ω, K i ω = if ω ∈ S i then (μ ω).restrict (A i.1) else 0 := by
    intro i ω
    simp only [K, Kernel.piecewise_apply, Kernel.restrict_apply, zero_apply]
    rfl
  have hfin : ∀ i, IsFiniteKernel (K i) := by
    intro i
    refine ⟨⟨(i.2 : ℝ≥0∞) + 1, ENNReal.add_lt_top.2 ⟨ENNReal.natCast_lt_top _,
      ENNReal.one_lt_top⟩, fun ω => ?_⟩⟩
    rw [hK]
    split
    · rename_i h
      rw [Measure.restrict_apply_univ]
      exact h.2.2.le
    · simp
  refine ⟨Kernel.sum K, ?_, fun ω hω => ?_⟩
  · have := hfin
    exact Kernel.isSFiniteKernel_sum (hκs := fun i => inferInstance)
  have hωG : ω ∈ G := fun n => (isCompact_closedBall (0 : E4) n).measure_lt_top
  have hAfin : ∀ n, μ ω (A n) < ∞ := fun n =>
    (measure_mono (disjointed_subset _ n)).trans_lt (hωG n)
  have hm : ∀ n, ∃ m : ℕ, ∀ m' : ℕ, ω ∈ S (n, m') ↔ m' = m := by
    intro n
    obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, μ ω (A n) = a := ⟨_, (ENNReal.coe_toNNReal (hAfin n).ne).symm⟩
    refine ⟨⌊a⌋₊, fun m' => ?_⟩
    have e : ω ∈ S (n, m') ↔ (m' : ℝ≥0) ≤ a ∧ a < (m' : ℝ≥0) + 1 := by
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq, hωG, true_and, ha]
      norm_cast
    rw [e, eq_comm, Nat.floor_eq_iff (zero_le (a := a))]
  have hsum : ∀ n, Measure.sum (fun m => K (n, m) ω) = (μ ω).restrict (A n) := by
    intro n
    obtain ⟨m, hm⟩ := hm n
    ext s hs
    rw [Measure.sum_apply _ hs, tsum_eq_single m]
    · rw [hK, ite_eq_left ((hm m).2 rfl)]
    · intro m' hm'
      rw [hK, ite_eq_right (fun h => hm' ((hm m').1 h))]
      rfl
  have hcover : ⋃ n, A n = Set.univ := by
    rw [hA, iUnion_disjointed]
    exact Metric.iUnion_closedBall_nat 0
  rw [Kernel.sum_apply]
  ext s hs
  rw [Measure.sum_apply _ hs, ENNReal.tsum_prod']
  have e : ∀ n, ∑' m, K (n, m) ω s = (μ ω).restrict (A n) s := fun n => by
    rw [← hsum n, Measure.sum_apply _ hs]
  rw [tsum_congr e, ← Measure.sum_apply _ hs,
    ← Measure.restrict_iUnion (disjoint_disjointed _) hAm, hcover, Measure.restrict_univ]

theorem H07_measurable_holds (h1 : H01_finitePoints) (h2 : H04_unique) : H07_measurable := by
  intro Ω _ P _ μ g hμ hg hgood
  obtain ⟨κ, hκ, hκμ⟩ := H07_measurable_kernel μ hμ
  have := hκ
  set ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with hε
  have hε0 : ∀ j, 0 < ε j := fun j => by positivity
  choose u hum hu using fun j => heatLimit_cut κ g hg (ε j) (hε0 j)
  set V : Ω → ℝ → E4 → ℝ := fun ω t x => liminf (fun j => (u j ω t x).toReal) atTop with hV
  have hVm : Measurable fun q : Ω × ℝ × E4 => V q.1 q.2.1 q.2.2 :=
    Measurable.liminf fun j => (hum j).ennreal_toReal
  set v : Ω → ℝ → E4 → ℝ≥0∞ :=
    heatLimitStep κ g 0 (fun ω t x => ENNReal.ofReal (V ω t x)) with hv
  have hvm : Measurable fun q : Ω × ℝ × E4 => v q.1 q.2.1 q.2.2 :=
    heatLimit_measurable_step κ g hg 0 _ hVm.ennreal_ofReal
  refine ⟨v, hvm, ?_⟩
  filter_upwards [hgood] with ω hω
  obtain ⟨hgm, hgs⟩ := hω
  have hfin := (h1 (μ ω) hgm).2
  obtain ⟨C, k, hC⟩ := hgs.growth
  have hlim : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∃ φ : ℕ → ℕ, ∃ w, Solves (μ ω) (g ω) w ∧ ∀ t x, FinitePot (μ ω) x →
        w t x ≠ ∞ ∧ Tendsto (fun i => (u (ns (φ i)) ω t x).toReal) atTop (𝓝 (w t x).toReal) := by
    intro ns hns
    have huni : ∀ᵐ y ∂(μ ω), ∀ R : ℝ, TendstoUniformlyOn (fun _ : ℕ => fun a => g ω y a)
        (g ω y) atTop (Set.Icc 0 R) :=
      Eventually.of_forall fun y R s hs =>
        Eventually.of_forall fun _ a _ => refl_mem_uniformity hs
    have hε' : Tendsto (fun j => ε (ns j)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hns
    obtain ⟨φ, _, w, hw, h⟩ := heatLimit_limit (μ ω) hgm hfin (fun _ => g ω) (g ω)
      (fun _ => hgs) hgs C k (fun _ => hC) huni (fun j => ε (ns j)) (fun j => (hε0 _).le) hε'
      (fun j => u (ns j) ω)
      (fun j => (hum (ns j)).comp (measurable_const.prodMk measurable_id :
        Measurable fun a : ℝ × E4 => (ω, a)))
      (fun j t x => by
        rw [hu (ns j) ω t x, heatLimitStep, hκμ ω hgm.1])
    exact ⟨φ, w, hw, fun t x hx => ⟨(h t x hx).1, (h t x hx).2.2⟩⟩
  obtain ⟨_, w0, hw0, hfin0⟩ := hlim id tendsto_id
  have hVw : ∀ t x, FinitePot (μ ω) x → ENNReal.ofReal (V ω t x) = w0 t x := by
    intro t x hx
    have hfull : Tendsto (fun j => (u j ω t x).toReal) atTop (𝓝 (w0 t x).toReal) := by
      refine tendsto_of_subseq_tendsto fun ns hns => ?_
      obtain ⟨φ, w, hw, h⟩ := hlim ns hns
      have e : w = w0 := h2 (μ ω) hgm (g ω) hgs w w0 hw hw0
      exact ⟨φ, e ▸ (h t x hx).2⟩
    have e : V ω t x = (w0 t x).toReal := hfull.liminf_eq
    rw [e, ENNReal.ofReal_toReal (hfin0 t x hx).1]
  have hvw : v ω = w0 := by
    funext t x
    rw [hw0.2 t x, hv]
    simp only [heatLimitStep, sub_zero, hκμ ω hgm.1]
    refine lintegral_congr fun r => lintegral_congr_ae ?_
    filter_upwards [hfin] with y hy
    rw [hVw r y hy]
  rw [hvw]
  exact hw0

end D4
