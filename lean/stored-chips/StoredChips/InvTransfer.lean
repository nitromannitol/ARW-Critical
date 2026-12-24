import StoredChips.Network
import ArwStacks.InvCut
import StoredChips.DeletionSteps
import StoredChips.InverseEquation
import StoredChips.ShiftBijection
import StoredChips.FreshDirections
import StoredChips.SelectionProb
import ArwStacks.CountCocycle
import StoredChips.ShiftsPreserve
import StoredChips.AllMeasurable

/-
Taken from `lean/arw-stacks/ArwStacks/InvTransfer.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
Transfer from the conditioned environment to the letters at the positive indices: after the shift by
the least solution the negative of the jumps solves the equation without bits, and the positive
letters are fresh.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

open ArwStacks

namespace HeightStacks

universe u v

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

namespace Inv

open ArwStacks.Inv

variable {W : Type u} [Fintype W] [DecidableEq W] {L : W → Type v}
  [∀ i, Fintype (L i)] [∀ i, MeasurableSpace (L i)] [∀ i, MeasurableSingletonClass (L i)]

omit [Fintype W] [DecidableEq W] [(i : W) → Fintype (L i)]
  [∀ (i : W), MeasurableSingletonClass (L i)] in
private lemma measurable_fut : Measurable (fut (L := L)) :=
  Measurable.of_eval fun i => Measurable.of_eval fun k =>
    (measurable_pi_apply (X := fun _ : ℤ => L i) ((k : ℤ) + 1)).comp
      (measurable_pi_apply (X := fun i => ℤ → L i) i)

omit [Fintype W] [DecidableEq W] [(i : W) → Fintype (L i)]
  [∀ (i : W), MeasurableSingletonClass (L i)] in
/-- The letters at the positive indices have the product law. -/
private lemma map_fut (net : Net W L) : Measure.map fut net.dirLaw = futLaw net := by
  have h1 : ∀ i, Measure.map (fun (d : ℤ → L i) (k : ℕ) => d (k + 1))
      (Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure)
      = Measure.infinitePi fun _ : ℕ => (net.p i).toMeasure := by
    intro i
    have h : iIndepFun (fun (n : ℤ) (d : ℤ → L i) => d n)
        (Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure) :=
      iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
    have h' := (h.precomp (g := fun k : ℕ => (k : ℤ) + 1)
      (fun a b hab => by simpa using hab)).map_fun_eq_infinitePi_map
      (fun _ => measurable_pi_apply _)
    refine h'.trans (congrArg _ (funext fun k => ?_))
    exact (measurePreserving_eval_infinitePi (fun _ : ℤ => (net.p i).toMeasure) _).map_eq
  have h2 := Measure.infinitePi_map_pi
    (μ := fun i => Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure)
    (f := fun i (d : ℤ → L i) (k : ℕ) => d (k + 1))
    (fun i => Measurable.of_eval fun _ => measurable_pi_apply _)
  unfold Net.dirLaw futLaw
  exact h2.trans (congrArg _ (funext h1))

end Inv

open ArwStacks.Inv HeightStacks.Inv in
theorem InvTransfer_holds : InvTransfer.{u, v} Ht := by
  intro W _ _ L _ _ _ net ν hstat htr t x q Λ Bad hBad w hsolve
  have := hstat.prob
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (net.law ν) := by unfold Net.law; infer_instance
  have hmeas : AllMeasurable Ht net := AllMeasurable_holds (Ht := Ht) net
  have hsp : ShiftsPreserve net ν := ShiftsPreserve_holds (net := net) (ν := ν)
  have hPhi : Measurable (net.Phi (Ht := Ht) t) :=
    (Bij.measure_inter_preimage_Phi (net := net) (ν := ν) CountCocycle_holds hsp hmeas hstat
      htr t).1
  have hmap : Measure.map (net.Phi (Ht := Ht) t) (net.lawF ν) = net.lawG ν :=
    ShiftBijection_holds (net := net) (ν := ν) CountCocycle_holds hsp hmeas hstat htr t
  set bit0 : Env Ht L → W → Ht := fun ω i => ω.2 i 0 with hbit0
  have hbm : Measurable bit0 := Measurable.of_eval fun i =>
    (measurable_pi_apply (0 : ℤ)).comp
      ((comap_measurable Seq.val).comp ((measurable_pi_apply i).comp measurable_snd))
  have hfm : Measurable fun ω : Env Ht L => fut ω.1 := measurable_fut.comp measurable_fst
  set E : Set (Env Ht L) := (fun ω => fut ω.1) ⁻¹' Bad ∩ bit0 ⁻¹' {x} with hE
  have hEm : MeasurableSet E := (hfm hBad).inter (hbm (measurableSet_singleton x))
  -- the terminal state is the bit at time zero of the shifted environment
  have heta : net.Phi (Ht := Ht) t ⁻¹' (bit0 ⁻¹' {x}) = {ω | net.eta ω t = x} := by
    ext ω
    have h : bit0 (net.Phi t ω) = net.eta ω t := by
      funext i
      change ω.2 i (net.zsol ω t i + 0) = ω.2 i (net.zsol ω t i)
      rw [add_zero]
    change bit0 (net.Phi t ω) = x ↔ net.eta ω t = x
    rw [h]
  -- off the bad set the bounds hold
  have hsub : ∀ᵐ ω ∂net.lawF ν, net.eta ω t = x →
      (¬ ∀ i, |(net.ysol ω t i : ℝ) + q i| ≤ Λ ∧
        ∀ a : L i, |(count (ω.1 i) {a} (net.ysol ω t i) : ℝ)
          - (net.p i a).toReal * (net.ysol ω t i : ℝ)| ≤ Λ) →
      net.Phi t ω ∈ E := by
    filter_upwards [InverseEquation_holds net ν hstat htr] with ω hinv hx hno
    have hb : bit0 (net.Phi t ω) = x := by
      have h : ω ∈ net.Phi (Ht := Ht) t ⁻¹' (bit0 ⁻¹' {x}) := heta ▸ hx
      exact h
    refine ⟨?_, hb⟩
    by_contra hgood
    obtain ⟨r, hr, hr1, hr2⟩ := hsolve (net.Phi t ω).1 hgood
    have hw : bit ω.2 (net.zsol ω t) - t = w := by
      funext i
      have h : ω.2 i (net.zsol ω t i) = x i := congrFun hx i
      simp only [bit, Pi.sub_apply, w, h]
    have hmin := hinv t
    rw [hw] at hmin
    have hyr : ∀ i, -(net.ysol ω t i) = (r i : ℤ) := fun i => congrFun (hmin.unique hr) i
    refine hno fun i => ⟨?_, fun a => ?_⟩
    · have h : (net.ysol ω t i : ℝ) = -(r i : ℝ) := by
        have h' : net.ysol ω t i = -(r i : ℤ) := by
          have := hyr i
          omega
        exact_mod_cast h'
      rw [h, neg_add_eq_sub, abs_sub_comm]
      exact hr1 i
    · have hy : net.ysol ω t i = -(r i : ℤ) := by
        have := hyr i
        omega
      have hc := CountCocycle_holds (ω.1 i) {a} (net.ysol ω t i) (r i)
      have hshift : (fun k => ω.1 i (net.ysol ω t i + k)) = (net.Phi t ω).1 i := rfl
      rw [hshift, hy, neg_add_cancel] at hc
      have h0 : count (ω.1 i) {a} 0 = 0 := by simp [count]
      rw [h0] at hc
      have hcount : count (ω.1 i) {a} (-(r i : ℤ))
          = -count ((net.Phi t ω).1 i) {a} (r i) := by omega
      rw [hy, hcount]
      push_cast
      rw [mul_neg, neg_sub_neg, abs_sub_comm]
      exact hr2 i a
  have hfresh := FreshDirections_holds (net := net) (ν := ν) SelectionProb_holds hmeas hstat htr
    (net.Gev (Ht := Ht)) (by simp)
  have hind : IndepFun (fun ω : Env Ht L => fut ω.1) bit0 (net.lawG ν) := by
    have hg : Measurable fun p : (∀ i, ℕ → L i) × Bits Ht W => fun i => p.2 i 0 :=
      Measurable.of_eval fun i =>
        (measurable_pi_apply (0 : ℤ)).comp
          ((comap_measurable Seq.val).comp ((measurable_pi_apply i).comp measurable_snd))
    exact hfresh.1.comp measurable_id hg
  have hlaw : Measure.map (fun ω : Env Ht L => fut ω.1) (net.lawG ν) = futLaw net := by
    have h : Measure.map (fun ω : Env Ht L => fut ω.1) (net.lawG ν)
        = Measure.map (fun ω : Env Ht L => fut ω.1) (net.law ν) := hfresh.2
    have hc : (fun ω : Env Ht L => fut ω.1) = fut ∘ Prod.fst := rfl
    rw [h, hc, ← Measure.map_map measurable_fut measurable_fst]
    unfold Net.law
    rw [Measure.map_fst_prod, measure_univ, one_smul, map_fut]
  calc net.lawF ν {ω | net.eta ω t = x ∧
        ¬ ∀ i, |(net.ysol ω t i : ℝ) + q i| ≤ Λ ∧
          ∀ a : L i, |(count (ω.1 i) {a} (net.ysol ω t i) : ℝ)
            - (net.p i a).toReal * (net.ysol ω t i : ℝ)| ≤ Λ}
      ≤ net.lawF ν (net.Phi (Ht := Ht) t ⁻¹' E) := by
        refine measure_mono_ae ?_
        filter_upwards [hsub] with ω h hω
        exact h hω.1 hω.2
    _ = net.lawG ν E := by rw [← hmap, Measure.map_apply hPhi hEm]
    _ = net.lawG ν ((fun ω => fut ω.1) ⁻¹' Bad) * net.lawG ν (bit0 ⁻¹' {x}) :=
        hind.measure_inter_preimage_eq_mul _ _ hBad (measurableSet_singleton x)
    _ = futLaw net Bad * net.lawF ν {ω | net.eta ω t = x} := by
        rw [← hlaw, Measure.map_apply hfm hBad, ← heta, ← hmap,
          Measure.map_apply hPhi (hbm (measurableSet_singleton x))]

end HeightStacks
