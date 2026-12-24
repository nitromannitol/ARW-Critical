/-
The mean number of jumps through one letter from a stationary start.

For an addition `t ≤ 0` the shift without a source turns it into the statement under the first
conditioned law. The mean is additive in the addition, which gives every `t`.
-/
import ArwStacks.RestPush
import ArwStacks.MeanJumps

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity

namespace ArwStacks

namespace Rest

universe u v

section Run

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

private lemma meas_outCount (net : Net V A) (t : V → ℤ) (i : V) (a : A i) :
    Measurable (net.U t) ∧ Measurable fun ω : Env A => (outCount ω (net.zL ω t) i a : ℝ) := by
  have hmeas : AllMeasurable net := AllMeasurable_holds net
  have hzL := hmeas.2.2.2.1 t
  have hdL : ∀ z : V → ℤ, Measurable fun ω : Env A => dL ω.2 z i := fun z =>
    (measurable_pi_apply i).comp (AllMeas.measurable_dL z)
  have hdir : ∀ (j : V) (k : ℤ), Measurable fun ω : Env A => ω.1 j k := fun j k =>
    (measurable_pi_apply k).comp ((measurable_pi_apply j).comp measurable_fst)
  have hc : ∀ n : ℤ, Measurable fun ω : Env A => count (ω.1 i) {a} n := by
    intro n
    have h : ∀ k : ℤ, MeasurableSet {ω : Env A | ω.1 i k ∈ ({a} : Set (A i))} := fun k =>
      hdir i k (measurableSet_singleton a)
    unfold count
    exact (Finset.measurable_sum _ fun k _ =>
      Measurable.ite (h k) measurable_const measurable_const).sub
      (Finset.measurable_sum _ fun k _ =>
        Measurable.ite (h k) measurable_const measurable_const)
  refine ⟨?_, ?_⟩
  · have hT : ∀ z : V → ℤ, Measurable fun ω : Env A => T ω z := by
      intro z
      refine Measurable.prodMk (Measurable.of_eval fun j => Measurable.of_eval fun k => ?_) ?_
      · have h1 : Measurable fun p : ℤ × Env A => p.2.1 j (p.1 + k) :=
          measurable_from_prod_countable_right fun n => hdir j (n + k)
        exact h1.comp (((measurable_pi_apply j).comp (AllMeas.measurable_dL z)).prodMk
          measurable_id)
      · exact Measurable.of_eval fun j => Measurable.of_eval fun k =>
          (measurable_pi_apply (z j + k)).comp ((measurable_pi_apply j).comp measurable_snd)
    have h1 : Measurable fun p : (V → ℤ) × Env A => T p.2 p.1 :=
      measurable_from_prod_countable_right hT
    exact h1.comp (hzL.prodMk measurable_id)
  · have h1 : Measurable fun p : ℤ × Env A => count (p.2.1 i) {a} p.1 :=
      measurable_from_prod_countable_right hc
    have h3 : ∀ z : V → ℤ, Measurable fun ω : Env A => outCount ω z i a := by
      intro z
      have h := h1.comp ((hdL z).prodMk measurable_id)
      exact h
    have h2 : Measurable fun p : (V → ℤ) × Env A => outCount p.2 p.1 i a :=
      measurable_from_prod_countable_right h3
    have h4 := h2.comp (hzL.prodMk measurable_id)
    have h5 := (measurable_of_countable (Int.cast : ℤ → ℝ)).comp h4
    exact h5

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
private lemma outCount_add (ω : Env A) (z z' : V → ℤ) (i : V) (a : A i) :
    outCount ω (z + z') i a = outCount ω z i a + outCount (T ω z) z' i a := by
  have h : dL ω.2 (z + z') i = dL ω.2 z i + dL (T ω z).2 z' i := by
    have hbit : ∀ y : V → ℤ, bit (T ω z).2 y = bit ω.2 (z + y) := fun y => rfl
    have hdep : ∀ y : V → ℤ, dep (T ω z).2 y = dep ω.2 (z + y) - z := by
      intro y
      unfold dep
      rw [hbit]
      abel
    unfold dL
    rw [hdep, hdep, add_zero]
    simp only [Pi.sub_apply]
    ring
  unfold outCount
  rw [h, CountCocycle_holds]
  rfl

private lemma base (hF : LetterF.{u, v}) (net : Net V A) (ν : Measure (Bits V))
    (hstat : Stationary ν) (htr : net.Transient) (hM : MeanJumpsStationary net ν)
    (t : V → ℤ) (ht : t ≤ 0) (i : V) (a : A i) :
    Integrable (fun ω => (outCount ω (net.zL ω t) i a : ℝ)) (net.lawG ν) ∧
      ∫ ω, (outCount ω (net.zL ω t) i a : ℝ) ∂net.lawG ν
        = (net.p i a).toReal * ∑ j, net.green j i * (t j : ℝ) := by
  obtain ⟨hPm, hmap⟩ := Push.map_Phi_zero net ν hstat htr
  have hfm := (meas_outCount net t i a).2
  have hae : (fun w => (outCount (net.Phi 0 w) (net.zL (net.Phi 0 w) t) i a : ℝ))
      =ᵐ[net.lawF ν] fun w => (count (w.1 i) {a} (net.ysol w t i) : ℝ)
        - (count (w.1 i) {a} (net.ysol w 0 i) : ℝ) := by
    filter_upwards [Push.ae_dL_zL net ν hstat htr t] with w h
    have h1 := CountCocycle_holds (w.1 i) {a} (net.ysol w 0 i)
      (net.ysol w t i - net.ysol w 0 i)
    rw [add_sub_cancel] at h1
    have h2 : outCount (net.Phi 0 w) (net.zL (net.Phi 0 w) t) i a
        = count (fun k => w.1 i (net.ysol w 0 i + k)) {a} (net.ysol w t i - net.ysol w 0 i) := by
      unfold outCount
      rw [h]
      rfl
    have h3 : outCount (net.Phi 0 w) (net.zL (net.Phi 0 w) t) i a
        = count (w.1 i) {a} (net.ysol w t i) - count (w.1 i) {a} (net.ysol w 0 i) := by omega
    exact_mod_cast h3
  obtain ⟨hct, hvt⟩ := hF V A net ν hstat htr t ht i a
  obtain ⟨hc0, hv0⟩ := hF V A net ν hstat htr 0 le_rfl i a
  have hyt := (MeanJumps_holds (net := net) (ν := ν) hstat htr t i).1
  have hy0 := (MeanJumps_holds (net := net) (ν := ν) hstat htr 0 i).1
  -- the mean of the jumps themselves
  have hgm : Measurable fun ω : Env A => (dL ω.2 (net.zL ω t) i : ℝ) := by
    have h1 : Measurable fun p : (V → ℤ) × Env A => dL p.2.2 p.1 i :=
      measurable_from_prod_countable_right fun z =>
        (measurable_pi_apply i).comp (AllMeas.measurable_dL z)
    exact (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      (h1.comp (((AllMeasurable_holds net).2.2.2.1 t).prodMk measurable_id))
  have hg : ∫ w, (net.ysol w t i : ℝ) ∂net.lawF ν - ∫ w, (net.ysol w 0 i : ℝ) ∂net.lawF ν
      = ∑ j, net.green j i * (t j : ℝ) := by
    rw [← (hM hstat htr t i).2, ← hmap, integral_map hPm.aemeasurable hgm.aestronglyMeasurable,
      ← integral_sub hyt hy0]
    refine integral_congr_ae ?_
    filter_upwards [Push.ae_dL_zL net ν hstat htr t] with w h
    rw [h]
    push_cast [Pi.sub_apply]
    rfl
  refine ⟨?_, ?_⟩
  · rw [← hmap]
    exact (integrable_map_measure hfm.aestronglyMeasurable hPm.aemeasurable).2
      ((hct.sub hc0).congr hae.symm)
  · rw [← hmap, integral_map hPm.aemeasurable hfm.aestronglyMeasurable, integral_congr_ae hae,
      integral_sub hct hc0, hvt, hv0, ← hg, mul_sub]

end Run

theorem PieceLetterG_holds : PieceLetterG.{u, v} := by
  intro hF hAll V _ _ A _ _ _ net ν hstat htr t i a
  obtain ⟨hPres, hCoc, hM⟩ := hAll V A net ν
  have hpres : ∀ s, Measure.map (net.U s) (net.lawG ν) = net.lawG ν := hPres hstat htr
  set F : (V → ℤ) → Env A → ℝ := fun s ω => (outCount ω (net.zL ω s) i a : ℝ) with hFdef
  have hFm : ∀ s, Measurable (F s) := fun s => (meas_outCount net s i a).2
  have hUm : ∀ s, Measurable (net.U s) := fun s => (meas_outCount net s i a).1
  set s1 : V → ℤ := fun j => min (t j) 0 with hs1
  set s2 : V → ℤ := fun j => min (-t j) 0 with hs2
  obtain ⟨h1i, h1v⟩ := base hF net ν hstat htr hM s1 (fun j => min_le_right _ _) i a
  obtain ⟨h2i, h2v⟩ := base hF net ν hstat htr hM s2 (fun j => min_le_right _ _) i a
  have hsum : s2 + t = s1 := by
    funext j
    simp only [hs1, hs2, Pi.add_apply]
    omega
  have hadd : (fun ω => F s1 ω - F s2 ω) =ᵐ[net.lawG ν] fun ω => F t (net.U s2 ω) := by
    filter_upwards [hCoc hstat htr] with ω h
    have hz := (h s2 t).2
    rw [hsum] at hz
    have h1 := outCount_add ω (net.zL ω s2) (net.zL (net.U s2 ω) t) i a
    rw [← hz] at h1
    have h2 : outCount ω (net.zL ω s1) i a - outCount ω (net.zL ω s2) i a
        = outCount (net.U s2 ω) (net.zL (net.U s2 ω) t) i a := by
      rw [h1]
      exact add_sub_cancel_left _ _
    simp only [hFdef]
    exact_mod_cast h2
  have hcomp : Integrable (fun ω => F t (net.U s2 ω)) (net.lawG ν) := (h1i.sub h2i).congr hadd
  have hmapint : Integrable (F t) (Measure.map (net.U s2) (net.lawG ν)) :=
    (integrable_map_measure (hFm t).aestronglyMeasurable (hUm s2).aemeasurable).2 hcomp
  have hval : ∫ ω, F t ω ∂net.lawG ν = ∫ ω, F s1 ω ∂net.lawG ν - ∫ ω, F s2 ω ∂net.lawG ν := by
    conv_lhs => rw [← hpres s2]
    rw [integral_map (hUm s2).aemeasurable (hFm t).aestronglyMeasurable,
      ← integral_congr_ae hadd]
    exact integral_sub h1i h2i
  rw [hpres s2] at hmapint
  refine ⟨hmapint, ?_⟩
  change ∫ ω, F t ω ∂net.lawG ν = _
  simp only [hFdef] at hval ⊢
  rw [hval, h1v, h2v, ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  have h : s1 j - s2 j = t j := by
    simp only [hs1, hs2]
    omega
  rw [← mul_sub, ← Int.cast_sub, h]

end Rest

end ArwStacks
