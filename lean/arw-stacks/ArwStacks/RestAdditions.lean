/-
Adding particles keeps the law conditioned on minimality. A shift by the least solution for `s`,
followed by the addition of `t`, is the shift by the least solution for `s + t`; so adding `t` to
the conditioned law is a shift of the law without cycles by the least solution for `t`.
-/
import ArwStacks.AllMeasurable
import ArwStacks.CountCocycle
import ArwStacks.ShiftsPreserve
import ArwStacks.LeastExists
import ArwStacks.LeastSolves
import ArwStacks.ShiftBijection

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

omit [Fintype V] [DecidableEq V] in
private lemma least_eq_of {S : Set (V → ℤ)} {x : V → ℤ} (h : IsLeast S x) : least S = x := by
  unfold least
  rw [dite_eq_left ⟨x, h⟩]
  exact (Exists.choose_spec (⟨x, h⟩ : ∃ z, IsLeast S z)).unique h

/-- The equation for `t` after the shift by the least solution for `s`. -/
private lemma le_H_shift (ω : Env A) (s t x z : V → ℤ)
    (hx : ∀ j, s j + net.arr ω.1 (dep ω.2 x) j = x j) :
    t ≤ net.H (shift (dep ω.2 x) x ω) z ↔ net.Super ω (s + t) (x + z) := by
  have hdL : dL (shift (dep ω.2 x) x ω).2 z = dep ω.2 (x + z) - dep ω.2 x := by
    funext i
    simp only [dL, dep, bit, shift, shiftBits, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, add_zero]
    ring
  have harr : ∀ j, net.arr ω.1 (dep ω.2 (x + z)) j
      = net.arr ω.1 (dep ω.2 x) j
        + net.arr (shift (dep ω.2 x) x ω).1 (dep ω.2 (x + z) - dep ω.2 x) j := by
    intro j
    have h := congrFun (Bij.arr_add net CountCocycle_holds ω.1 (dep ω.2 x)
      (dep ω.2 (x + z) - dep ω.2 x)) j
    rw [add_sub_cancel] at h
    exact h
  refine forall_congr' fun j => ?_
  simp only [Net.H, Pi.sub_apply, Pi.add_apply, hdL]
  have h1 := harr j
  have h2 := hx j
  omega

private lemma U_Phi (ω : Env A) (s t : V → ℤ)
    (hs : ∃ z, IsLeast {z | net.Super ω s z} z)
    (hst : ∃ z, IsLeast {z | net.Super ω (s + t) z} z) :
    net.U t (net.Phi s ω) = net.Phi (s + t) ω := by
  have hx := Bij.isLeast_zsol net hs
  have hy := Bij.isLeast_zsol net hst
  set x := net.zsol ω s with hxdef
  set y := net.zsol ω (s + t) with hydef
  have hsol := (LeastSolves_holds net ω s x).1 hx
  have hPhi : net.Phi s ω = shift (dep ω.2 x) x ω := rfl
  have hz : net.zL (net.Phi s ω) t = y - x := by
    refine least_eq_of ⟨?_, fun z hz => ?_⟩
    · rw [hPhi, Set.mem_ofPred_eq, le_H_shift net ω s t x _ hsol, add_sub_cancel]
      exact hy.1
    · rw [hPhi, Set.mem_ofPred_eq, le_H_shift net ω s t x _ hsol] at hz
      exact sub_le_iff_le_add'.2 (hy.2 hz)
  have hdL : dL (shift (dep ω.2 x) x ω).2 (y - x) = dep ω.2 y - dep ω.2 x := by
    funext i
    simp only [dL, dep, bit, shift, shiftBits, Pi.sub_apply, Pi.zero_apply, add_zero,
      add_sub_cancel]
    ring
  change shift (dL (net.Phi s ω).2 (net.zL (net.Phi s ω) t)) (net.zL (net.Phi s ω) t)
      (net.Phi s ω) = shift (dep ω.2 y) y ω
  rw [hz, hPhi, hdL, Bij.shift_shift, add_sub_cancel, add_sub_cancel]

private lemma measurable_U' {ν : Measure (Bits V)} (hν : Stationary ν) (t : V → ℤ) :
    Measurable (net.U t) := by
  have hshift : Measurable fun p : ((V → ℤ) × (V → ℤ)) × Env A => shift p.1.1 p.1.2 p.2 :=
    measurable_from_prod_countable_right fun p =>
      ((ShiftsPreserve_holds net ν hν).1 p.1 p.2).measurable
  have hdL : Measurable fun p : (V → ℤ) × Env A => dL p.2.2 p.1 :=
    measurable_from_prod_countable_right fun z => AllMeas.measurable_dL z
  have hz : Measurable fun ω => net.zL ω t := AllMeas.measurable_zL net t
  exact hshift.comp (((hdL.comp (hz.prodMk measurable_id)).prodMk hz).prodMk measurable_id)

theorem AdditionsPreserve_holds (net : Net V A) (ν : Measure (Bits V)) : AdditionsPreserve net ν := by
  intro hν htr t
  have hB : ShiftBijection net ν := ShiftBijection_holds CountCocycle_holds
    (ShiftsPreserve_holds net ν) (AllMeasurable_holds net)
  have hPhi : ∀ s, Measurable (net.Phi s) := fun s =>
    (Bij.measure_inter_preimage_Phi CountCocycle_holds (ShiftsPreserve_holds net ν)
      (AllMeasurable_holds net) hν htr s).1
  have hU := measurable_U' net hν t
  have h : net.U t ∘ net.Phi 0 =ᵐ[net.lawF ν] net.Phi t := by
    refine (cond_absolutelyContinuous (μ := net.law ν) (s := net.Fev)).ae_le ?_
    filter_upwards [LeastExists_holds net ν hν htr] with ω hω
    have h := U_Phi net ω 0 t (hω 0).1 (hω (0 + t)).1
    rwa [zero_add] at h
  rw [← hB hν htr 0, Measure.map_map hU (hPhi 0), Measure.map_congr h, hB hν htr t, hB hν htr 0]

end ArwStacks
