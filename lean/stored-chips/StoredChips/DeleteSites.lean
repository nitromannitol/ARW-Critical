import StoredChips.Network
import StoredChips.ShiftBijection
import StoredChips.TerminalLawSourceFree
import StoredChips.SelectionProb
import ArwStacks.CountCocycle
import StoredChips.ShiftsPreserve
import StoredChips.AllMeasurable
import StoredChips.Heredity
import StoredChips.ProductRestriction
import StoredChips.RestrictStationary
import ArwStacks.RestrictTransient

/-
Taken from `lean/arw-stacks/ArwStacks/DeleteSites.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
Deleting sites: the terminal law on a set of sites is bounded by the ratio of the determinants times
the terminal law of the smaller network, since minimality passes to a subset of the sites.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

open ArwStacks

namespace HeightStacks

universe u v

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

omit [Fintype V] [DecidableEq V] [(i : V) → Fintype (A i)]
  [∀ (i : V), MeasurableSingletonClass (A i)] in
private lemma measurable_bit0 : Measurable fun (ω : Env Ht A) (i : V) => ω.2 i 0 :=
  Measurable.of_eval fun i =>
    (measurable_pi_apply (0 : ℤ)).comp
      ((comap_measurable Seq.val).comp ((measurable_pi_apply i).comp measurable_snd))

/-- The terminal law is the law of the bits at time zero on the event of minimality. -/
private lemma stat_eq_bits (net : Net V A) (ν : Measure (Bits Ht V)) (hstat : Stationary ν)
    (htr : net.Transient) :
    net.stat ν = Measure.map (fun (ω : Env Ht A) (i : V) => ω.2 i 0) (net.lawG ν) := by
  have hmeas : AllMeasurable Ht net := AllMeasurable_holds (Ht := Ht) net
  have hsp : ShiftsPreserve net ν := ShiftsPreserve_holds (net := net) (ν := ν)
  have hPhi : Measurable (net.Phi (Ht := Ht) 1) :=
    (Bij.measure_inter_preimage_Phi (net := net) (ν := ν) CountCocycle_holds hsp hmeas hstat
      htr 1).1
  have hmap : Measure.map (net.Phi (Ht := Ht) 1) (net.lawF ν) = net.lawG ν :=
    ShiftBijection_holds (net := net) (ν := ν) CountCocycle_holds hsp hmeas hstat htr 1
  rw [← hmap, Measure.map_map measurable_bit0 hPhi]
  unfold Net.stat
  congr 1
  funext ω i
  change ω.2 i (net.zsol ω 1 i) = ω.2 i (net.zsol ω 1 i + 0)
  rw [add_zero]

theorem DeleteSites_holds {net : Net V A} {ν : Measure (Bits Ht V)} : DeleteSites net ν := by
  intro hstat htr S E
  have hstatS : Stationary (restrictBits S ν) := RestrictStationary_holds ν hstat S
  have htrS : (net.restrict S).Transient := RestrictTransient_holds net htr S
  have hsel : SelectionProb net ν := SelectionProb_holds
  have hselS : SelectionProb (net.restrict S) (restrictBits S ν) := SelectionProb_holds
  obtain ⟨hdet, -, hG⟩ := hsel hstat htr
  obtain ⟨hdetS, -, hGS⟩ := hselS hstatS htrS
  set bitS : Env Ht (fun i : S => A i.1) → S → Ht := fun ω i => ω.2 i 0 with hbitS
  have hbm : Measurable bitS := measurable_bit0
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  have hGm : MeasurableSet (net.Gev (Ht := Ht)) := (AllMeasurable_holds (Ht := Ht) net).2.1
  have hGmS : MeasurableSet ((net.restrict S).Gev (Ht := Ht)) := (AllMeasurable_holds (Ht := Ht) (net.restrict S)).2.1
  have hRm : MeasurableSet {x : V → Ht | (fun i : S => x i.1) ∈ E} := MeasurableSet.of_discrete
  have hle : net.law ν ((net.Gev (Ht := Ht)) ∩ (fun (ω : Env Ht A) (i : V) => ω.2 i 0)
        ⁻¹' {x | (fun i : S => x i.1) ∈ E})
      ≤ (net.restrict S).law (restrictBits S ν) (((net.restrict S).Gev (Ht := Ht)) ∩ bitS ⁻¹' E) := by
    have hR := RestrictLaw_holds (Ht := Ht) (V := V) (A := A) net ν hstat S
    rw [← hR.measure_preimage (hGmS.inter (hbm hE)).nullMeasurableSet]
    refine measure_mono fun ω h => ?_
    exact ⟨Heredity_holds (net := net) S ω h.1, h.2⟩
  rw [stat_eq_bits net ν hstat htr, stat_eq_bits _ _ hstatS htrS,
    Measure.map_apply measurable_bit0 hRm, Measure.map_apply hbm hE]
  unfold Net.lawG
  rw [cond_apply hGm, cond_apply hGmS, hG, hGS]
  have hne : ENNReal.ofReal (1 - (net.restrict S).P).det ≠ 0 := (ENNReal.ofReal_pos.2 hdetS).ne'
  refine (mul_le_mul' le_rfl hle).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_div_of_pos hdet, ENNReal.div_eq_inv_mul, mul_assoc, ← mul_assoc
    (ENNReal.ofReal (1 - (net.restrict S).P).det),
    ENNReal.mul_inv_cancel hne ENNReal.ofReal_ne_top, one_mul]

end HeightStacks
