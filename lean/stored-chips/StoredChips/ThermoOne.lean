import StoredChips.Network
import ArwStacks.ThermoOne
import StoredChips.ConcentrationSteps

/-
Taken from `lean/arw-stacks/ArwStacks/ThermoOne.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
Step 2 of `t:thermo` for one element `ξ` of the net (l.640-642), with `p:test`.

The collection of cubes must depend on `ξ` only.  It is chosen here as a disjoint family of cubes,
on each of which `ξ` is detected, with the largest number of members.
-/

open MeasureTheory Filter
open ArwMonotonicity ArwDensity
open scoped Matrix ENNReal Topology Classical

open ArwStacks

namespace HeightStacks

namespace Th

variable {Ht : Type} [Alphabet Ht] [MeasurableSpace Ht]

open ArwStacks.Th.OneAux in
/-- `OneConfig` from `Many`. -/
theorem OneConfig_of {β : Measure (Seq Ht)} (hB : 1 ≤ topHgt Ht) (hMany : Many Ht) :
    OneConfig β := by
  intro d _ hd C hC hTest ρ hρ δ c ε σ hδ hc hε hε1 hεc hCε hσ
  obtain ⟨δt, -, hδt, r0, hr0, H⟩ := hTest 1 le_rfl ε hε hε1
  refine ⟨δt, hδt, r0, fun r hr hDet p hp hfac ξ => ?_⟩
  have hr1 : 1 ≤ r := hr0.trans hr
  obtain ⟨EA, -, hbound, hone⟩ :=
    H r (bigSide d r) hr (hr1.trans (le_bigSide d hr1)) (Or.inr le_rfl) ξ
  set E : Set (cube d (bigSide d r) → Ht) :=
    {η | (∀ x, |pot d (cube d (bigSide d r)) (fun y => bitReal (η y) - bitReal (ξ y)) x|
      ≤ ε * (r : ℝ) ^ 2) ∧ δ < σ * dev d (cube d (bigSide d r)) ρ η} with hEdef
  rcases E.eq_empty_or_nonempty with hE | ⟨η0, hη0⟩
  · rw [hE, measure_empty]
    exact zero_le
  -- a family which depends on `ξ` only and has as many members as possible
  let good : Finset (Site d) → Prop := fun Z =>
    (∀ z ∈ Z, ArwDensity.shift d z (cube d r) ⊆ cube d (bigSide d r)) ∧
    (Z : Set (Site d)).PairwiseDisjoint (fun z => ArwDensity.shift d z (cube d r)) ∧
    ∀ z ∈ Z, ∀ h : ArwDensity.shift d z (cube d r) ⊆ cube d (bigSide d r),
      c / 2 ≤ dPos r (ArwDensity.shift d z (cube d r))
        (σ • fun x => bitReal (res d h ξ x) - ρ)
  obtain ⟨Z0, hsub, hdis, hcard, hgood⟩ :=
    hMany hB d hd ρ hρ δ c ε σ hδ hc hεc hσ r hr1 hDet η0 ξ hη0.1 hη0.2
  have h0 : (0 : Site d) ∈ cube d r := by
    simp only [cube, Fintype.mem_piFinset, Finset.mem_Ico, Pi.zero_apply]
    exact fun _ => ⟨le_rfl, by exact_mod_cast hr1⟩
  have hZ0 : Z0 ∈ (cube d (bigSide d r)).powerset.filter good := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun z hz => hsub z hz ?_, hsub, hdis, hgood⟩
    exact Finset.mem_map.2 ⟨0, h0, by simp⟩
  obtain ⟨Z, hZ, hmax⟩ := Finset.exists_max_image _ Finset.card ⟨Z0, hZ0⟩
  obtain ⟨-, hZsub, hZdis, hZgood⟩ := Finset.mem_filter.1 hZ
  have hE2 := hbound Z hZsub hZdis E (fun η hη _ _ x _ => hη.1 x)
    (Or.inr fun η hη => hη.1)
  have hfactor : ∀ z ∈ Z, (gridNet d (ArwDensity.shift d z (cube d r))).law
      (prodLaw β _) (EA z) ≤ p := by
    intro z hz
    have hzs := hZsub z hz
    have hdet := hZgood z hz hzs
    obtain ⟨hpos, hneg, -⟩ := hone z hzs
    refine le_trans ?_ (hfac z)
    have key : ∀ ζ : ArwDensity.shift d z (cube d r) → Ht,
        dPos r _ (σ • fun x => bitReal (ξ ⟨x.1, hzs x.2⟩) - bitReal (ζ x)) ≤ C * ε →
        c / 4 ≤ dAbs r _ (fun x => bitReal (ζ x) - ρ) := by
      intro ζ hζ
      have e : (fun x => bitReal (res d hzs ξ x) - ρ)
          = (fun x : ArwDensity.shift d z (cube d r) =>
              bitReal (ξ ⟨x.1, hzs x.2⟩) - bitReal (ζ x)) + fun x => bitReal (ζ x) - ρ := by
        funext x
        simp only [res, Pi.add_apply]
        ring
      rw [e] at hdet
      have h := hdet.trans (dPos_add_le hσ r _ _ _)
      linarith
    rcases hσ with h1 | h1
    · refine hpos.trans (add_le_add (measure_mono fun ζ hζ => key ζ ?_) le_rfl)
      rw [h1, one_smul]
      exact hζ
    · refine hneg.trans (add_le_add (measure_mono fun ζ hζ => key ζ ?_) le_rfl)
      rw [h1, dPos_neg]
      exact hζ
  have hn : ⌈δ / topHgt Ht / 2 * ((manyCount d r : ℕ) : ℝ)⌉₊ ≤ Z.card :=
    Nat.ceil_le.2 (hcard.trans (Nat.cast_le.2 (hmax Z0 hZ0)))
  refine hE2.trans (mul_le_mul_right ?_ 2)
  refine (Finset.prod_le_prod hfactor).trans ?_
  rw [Finset.prod_const]
  exact pow_le_pow_of_le_one zero_le hp hn

end Th

end HeightStacks
