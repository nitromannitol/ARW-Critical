/-
The terminal law of the walk with independent bits is the wired law, and hence the wired law obeys
the deletion bound.
-/
import Incompressibility.Pieces
import ArwStacks.AllMeasurable
import ArwDensity.FamilyWired

open MeasureTheory Filter Topology Matrix
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility

variable {d : ℕ}

private lemma measurable_eta [NeZero d] (V : Finset (Site d)) (t : V → ℤ) :
    Measurable fun ω => (gridNet d V).eta ω t := by
  refine Measurable.of_eval fun i => ?_
  have hz : Measurable fun ω => (gridNet d V).zsol ω t i :=
    (measurable_pi_apply i).comp ((AllMeasurable_holds (net := gridNet d V)).2.2.1 t)
  have hb : Measurable fun ω : Env (fun _ : V => Fin d × Bool) => ω.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  have he : Measurable fun p : (ℤ → Bool) × ℤ => p.1 p.2 :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply k
  exact he.comp (hb.prodMk hz)

private lemma stack_wired (walkP : GridNetWalk)
    (chain : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), TerminalLawARW (gridNet d V))
    [NeZero d] {lam : ℝ} (hlam : 0 < lam) (V : Finset (Site d)) (E : Set (V → Bool)) :
    Th.law d (some (lam / (1 + lam))) V E =
      ENNReal.ofReal (∑ x ∈ Finset.univ.filter (fun x => x ∈ E), wired d lam V x) := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have fam := family_wired (d := d) (lam := lam) hd hlam
  have one : ∀ x : V → Bool, (gridNet d V).lawF (iidBits fun _ => lam / (1 + lam))
      {ω | (gridNet d V).eta ω 1 = x} = ENNReal.ofReal (wired d lam V x) := fun x =>
    chain d V (grid d lam V) (gridAdmissible d hd lam hlam V) (walkP d V) 1 x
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

theorem WiredStack_holds : GridNetWalk →
    (∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), TerminalLawARW (gridNet d V)) →
    Th.Delete → WiredStack := by
  intro walkP chain del
  refine ⟨fun d _ lam hlam V E => stack_wired walkP chain hlam V E, ?_⟩
  intro d _ lam hlam U A h F
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have fam := family_wired (d := d) (lam := lam) hd hlam
  set r := (1 - walk d A).det / (1 - walk d U).det with hr
  have key : ∀ G : Set (A → Bool),
      ENNReal.ofReal (∑ x ∈ Finset.univ.filter (fun x => Th.res d h x ∈ G), wired d lam U x)
        ≤ ENNReal.ofReal r *
          ENNReal.ofReal (∑ y ∈ Finset.univ.filter (fun y => y ∈ G), wired d lam A y) := by
    intro G
    have := del d (some (lam / (1 + lam))) U A h G
    rw [stack_wired walkP chain hlam U, stack_wired walkP chain hlam A] at this
    exact this
  have hr1 : 1 ≤ r := by
    have := key Set.univ
    simpa [fam.sum_one] using this
  have h0 : 0 ≤ r := zero_le_one.trans hr1
  have := key F
  rwa [← ENNReal.ofReal_mul h0, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg h0 (Finset.sum_nonneg fun y _ => fam.nonneg _ _))] at this

end ArwIncompressibility
