/-
The terminal law of the walk with independent bits is the wired law.
-/
import Thermodynamic.Root
import ArwStacks.AllMeasurable

open MeasureTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwThermodynamic

private lemma measurable_eta {d : ℕ} [NeZero d] (V : Finset (Site d)) (t : V → ℤ) :
    Measurable fun ω => (gridNet d V).eta ω t := by
  refine Measurable.of_eval fun i => ?_
  have hz : Measurable fun ω => (gridNet d V).zsol ω t i :=
    (measurable_pi_apply i).comp ((AllMeasurable_holds (net := gridNet d V)).2.2.1 t)
  have hb : Measurable fun ω : Env (fun _ : V => Fin d × Bool) => ω.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  have he : Measurable fun p : (ℤ → Bool) × ℤ => p.1 p.2 :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply k
  exact he.comp (hb.prodMk hz)

theorem StatWired_holds : StatWired := by
  intro d _ lam hlam V E
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have fam := family_wired (d := d) (lam := lam) hd hlam
  have one : ∀ x : V → Bool, (gridNet d V).lawF (iidBits fun _ => lam / (1 + lam))
      {ω | (gridNet d V).eta ω 1 = x} = ENNReal.ofReal (wired d lam V x) := fun x =>
    TerminalLawARW_holds (gridNet d V) (grid d lam V) (gridAdmissible d hd lam hlam V)
      (GridNetWalk_holds d V) 1 x
  have set : (fun ω => (gridNet d V).eta ω 1) ⁻¹' E
      = ⋃ x ∈ Finset.univ.filter (fun x => x ∈ E), {ω | (gridNet d V).eta ω 1 = x} := by
    ext ω
    simp
  have meas : ∀ x : V → Bool, MeasurableSet {ω | (gridNet d V).eta ω 1 = x} := fun x =>
    measurable_eta V 1 (measurableSet_singleton x)
  change Measure.map (fun ω => (gridNet d V).eta ω 1)
    ((gridNet d V).lawF (iidBits fun _ => lam / (1 + lam))) E = _
  rw [Measure.map_apply (measurable_eta V 1) (Set.toFinite E).measurableSet, set,
    measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_left.2 fun ω h h' =>
      hxy (h.symm.trans h')) fun x _ => meas x,
    ENNReal.ofReal_sum_of_nonneg fun x _ => fam.nonneg _ _]
  exact Finset.sum_congr rfl fun x _ => one x

end ArwThermodynamic
