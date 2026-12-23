/-
Deleting sites: the terminal law on a set of sites is bounded by the ratio of the determinants times
the terminal law of the smaller network, since minimality passes to a subset of the sites.
-/
import ArwStacks.ShiftBijection
import ArwStacks.TerminalLawSourceFree
import ArwStacks.SelectionProb
import ArwStacks.CountCocycle
import ArwStacks.ShiftsPreserve
import ArwStacks.AllMeasurable
import ArwStacks.Heredity
import ArwStacks.RestrictLaw
import ArwStacks.RestrictStationary
import ArwStacks.RestrictTransient

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

omit [Fintype V] [DecidableEq V] [(i : V) → Fintype (A i)]
  [∀ (i : V), MeasurableSingletonClass (A i)] in
private lemma measurable_bit0 : Measurable fun (ω : Env A) (i : V) => ω.2 i 0 :=
  Measurable.of_eval fun i =>
    (measurable_pi_apply (0 : ℤ)).comp ((measurable_pi_apply i).comp measurable_snd)

/-- The terminal law is the law of the bits at time zero on the event of minimality. -/
private lemma stat_eq_bits (net : Net V A) (ν : Measure (Bits V)) (hstat : Stationary ν)
    (htr : net.Transient) :
    net.stat ν = Measure.map (fun (ω : Env A) (i : V) => ω.2 i 0) (net.lawG ν) := by
  have hmeas : AllMeasurable net := AllMeasurable_holds net
  have hsp : ShiftsPreserve net ν := ShiftsPreserve_holds (net := net) (ν := ν)
  have hPhi : Measurable (net.Phi 1) :=
    (Bij.measure_inter_preimage_Phi (net := net) (ν := ν) CountCocycle_holds hsp hmeas hstat
      htr 1).1
  have hmap : Measure.map (net.Phi 1) (net.lawF ν) = net.lawG ν :=
    ShiftBijection_holds (net := net) (ν := ν) CountCocycle_holds hsp hmeas hstat htr 1
  rw [← hmap, Measure.map_map measurable_bit0 hPhi]
  unfold Net.stat
  congr 1
  funext ω i
  change ω.2 i (net.zsol ω 1 i) = ω.2 i (net.zsol ω 1 i + 0)
  rw [add_zero]

theorem DeleteSites_holds {net : Net V A} {ν : Measure (Bits V)} : DeleteSites net ν := by
  intro hstat htr S E
  have hstatS : Stationary (restrictBits S ν) := RestrictStationary_holds ν hstat S
  have htrS : (net.restrict S).Transient := RestrictTransient_holds net htr S
  have hsel : SelectionProb net ν := SelectionProb_holds
  have hselS : SelectionProb (net.restrict S) (restrictBits S ν) := SelectionProb_holds
  obtain ⟨hdet, -, hG⟩ := hsel hstat htr
  obtain ⟨hdetS, -, hGS⟩ := hselS hstatS htrS
  set bitS : Env (fun i : S => A i.1) → S → Bool := fun ω i => ω.2 i 0 with hbitS
  have hbm : Measurable bitS := measurable_bit0
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  have hGm : MeasurableSet net.Gev := (AllMeasurable_holds net).2.1
  have hGmS : MeasurableSet (net.restrict S).Gev := (AllMeasurable_holds (net.restrict S)).2.1
  have hRm : MeasurableSet {x : V → Bool | (fun i : S => x i.1) ∈ E} := MeasurableSet.of_discrete
  have hle : net.law ν (net.Gev ∩ (fun (ω : Env A) (i : V) => ω.2 i 0)
        ⁻¹' {x | (fun i : S => x i.1) ∈ E})
      ≤ (net.restrict S).law (restrictBits S ν) ((net.restrict S).Gev ∩ bitS ⁻¹' E) := by
    have hR := RestrictLaw_holds (V := V) (A := A) net ν hstat S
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

end ArwStacks
