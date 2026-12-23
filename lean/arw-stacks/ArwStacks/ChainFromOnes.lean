/-
From the stacks to the finite chain (l.353): the run on the letters and bits of positive index ends
in the terminal pattern and keeps the mean of the law of the finite chain.
-/
import ArwStacks.ChainMean
import ArwStacks.BitLawsStationary
import ArwStacks.SelectionProb
import ArwStacks.LeastExists
import ArwStacks.AllMeasurable

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity

namespace ArwStacks

open Chain

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

theorem ChainFromOnes_holds (net : Net V A) : ChainFromOnes net := by
  intro N hN hP x
  set s : V → ℝ := fun i => N.lam i / (1 + N.lam i) with hs
  have hstat : Stationary (iidBits s) := (BitLawsStationary_holds V).1 s
  have htr : net.Transient := by
    unfold Net.Transient
    rw [hP]
    exact hN.transient
  obtain ⟨hdet, hF, -⟩ := SelectionProb_holds (net := net) (ν := iidBits s) hstat htr
  have h0 : net.law (iidBits s) net.Fev ≠ 0 := by
    rw [hF]
    exact (ENNReal.ofReal_pos.2 hdet).ne'
  have : IsProbabilityMeasure (iidBits s) := hstat.prob
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (net.law (iidBits s)) := by unfold Net.law; infer_instance
  have : IsProbabilityMeasure (fwdLaw net s) := inferInstance
  let R : ℕ → Fwd A → Conf V := fun n ω => ((next net)^[n] (fun _ => some 1, ω)).1
  let E : (V → Bool) → Set (Fwd A) := fun c =>
    {ω | ∀ᶠ n in atTop, Stable (R n ω) ∧ pattern (R n ω) = c}
  have hm : ∀ c, MeasurableSet (E c) := fun c => by
    have h1 : ∀ n, MeasurableSet {ω | Stable (R n ω) ∧ pattern (R n ω) = c} := fun n => by
      have h2 := measurable_run net n (fun _ => some 1)
        (fun ζ => if Stable ζ ∧ pattern ζ = c then 1 else 0) (measurableSet_singleton 1)
      convert h2 using 1
      ext ω
      by_cases h : Stable (R n ω) ∧ pattern (R n ω) = c <;> simp_all [R]
    have e : E c = ⋃ m, ⋂ n, ⋂ (_ : m ≤ n), {ω | Stable (R n ω) ∧ pattern (R n ω) = c} := by
      ext ω
      simp [E, eventually_atTop]
    rw [e]
    exact .iUnion fun m => .iInter fun n => .iInter fun _ => h1 n
  have hQm : MeasurableSet (⋃ c, E c) := .iUnion hm
  have hae : ∀ᵐ ω ∂net.law (iidBits s), ω ∈ net.Fev →
      fwd ω ∈ ⋃ c, E c ∧ (net.eta ω 1 = x ↔ fwd ω ∈ E x) := by
    filter_upwards [LeastExists_holds (net := net) (ν := iidBits s) hstat htr] with ω hω hmem
    have h1 := run_fwd net ω hmem (hω 1).1
    refine ⟨Set.mem_iUnion.2 ⟨_, h1⟩, fun h => h1.mono fun n hn => ⟨hn.1, hn.2.trans h⟩,
      fun h => ?_⟩
    obtain ⟨n, hn1, hn2⟩ := (h1.and h).exists
    exact hn1.2.symm.trans hn2.2
  have hQ1 : fwdLaw net s (⋃ c, E c) = 1 := by
    have h1 := fwd_law net s _ hQm
    have h2 : net.law (iidBits s) (net.Fev ∩ fwd ⁻¹' ⋃ c, E c) = net.law (iidBits s) net.Fev := by
      refine measure_congr ?_
      filter_upwards [hae] with ω hω
      exact propext ⟨fun h => h.1, fun h => ⟨h, (hω h).1⟩⟩
    rw [h2] at h1
    exact (ENNReal.mul_eq_left h0 (measure_ne_top _ _)).1 h1.symm
  have hS : net.lawF (iidBits s) {ω | net.eta ω 1 = x} = fwdLaw net s (E x) := by
    have h2 : net.law (iidBits s) (net.Fev ∩ {ω | net.eta ω 1 = x})
        = net.law (iidBits s) (net.Fev ∩ fwd ⁻¹' E x) := by
      refine measure_congr ?_
      filter_upwards [hae] with ω hω
      exact propext (and_congr_right fun h => (hω h).2)
    unfold Net.lawF
    rw [cond_apply (AllMeasurable_holds net).1, h2, fwd_law net s _ (hm x), ← mul_assoc,
      ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]
  have hb : ∀ η, lawFrom N η x ≤ 1 := fun η => (sum_lawFrom hN η) ▸
    Finset.single_le_sum (fun y _ => lawFrom_nonneg hN η y) (Finset.mem_univ x)
  have hlim : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (lawFrom N (R n ω) x) ∂fwdLaw net s) atTop
      (𝓝 (∫⁻ ω, (E x).indicator 1 ω ∂fwdLaw net s)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun n => measurable_run net n _ fun ζ => ENNReal.ofReal (lawFrom N ζ x))
      (fun n => .of_forall fun ω => ENNReal.ofReal_le_one.2 (hb _)) (by simp) ?_
    filter_upwards [(mem_ae_iff_prob_eq_one hQm).2 hQ1] with ω hω
    obtain ⟨c, hc⟩ := Set.mem_iUnion.1 hω
    have hSc : ω ∈ E x ↔ c = x := ⟨fun h => by
      obtain ⟨n, h1, h2⟩ := (hc.and h).exists
      exact h1.2.symm.trans h2.2, fun h => h ▸ hc⟩
    refine tendsto_const_nhds.congr' (hc.mono fun n hn => ?_)
    dsimp only
    rw [lawFrom_eq_stab hN, stab_of_stable (fun i _ => hn.1 i)]
    simp only [Set.indicator_apply, hSc, hn.2, Pi.one_apply]
    split_ifs <;> simp
  have key := tendsto_nhds_unique hlim
    (tendsto_const_nhds (x := ENNReal.ofReal (lawFrom N (fun _ => some 1) x))
      |>.congr fun n => (mean_run net N hN hP x n _).symm)
  rw [lintegral_indicator_one (hm x)] at key
  rw [hS, key]
  rfl

end ArwStacks
