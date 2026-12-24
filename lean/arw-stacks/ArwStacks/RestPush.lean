/-
The shift by the solution without a source carries the first conditioned law to the second, and it
turns the jumps after an addition into a difference of two solutions.
-/
import ArwStacks.RestCut
import ArwStacks.ShiftBijection
import ArwStacks.ShiftsPreserve
import ArwStacks.CountCocycle
import ArwStacks.AllMeasurable
import ArwStacks.OrdinaryTranslate
import ArwStacks.LeastExists
import ArwStacks.LeastSolves

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity

namespace ArwStacks

namespace Push

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

lemma map_Phi_zero (net : Net V A) (ν : Measure (Bits V)) (hstat : Stationary ν)
    (htr : net.Transient) :
    Measurable (net.Phi 0) ∧ Measure.map (net.Phi 0) (net.lawF ν) = net.lawG ν := by
  have hmeas : AllMeasurable net := AllMeasurable_holds net
  exact ⟨(Bij.measure_inter_preimage_Phi (net := net) (ν := ν) CountCocycle_holds
    (ShiftsPreserve_holds (net := net) (ν := ν)) hmeas hstat htr 0).1,
    ShiftBijection_holds CountCocycle_holds (ShiftsPreserve_holds (net := net) (ν := ν)) hmeas
      hstat htr 0⟩

lemma ae_dL_zL (net : Net V A) (ν : Measure (Bits V)) (hstat : Stationary ν)
    (htr : net.Transient) (t : V → ℤ) :
    ∀ᵐ w ∂net.lawF ν, dL (net.Phi 0 w).2 (net.zL (net.Phi 0 w) t)
      = net.ysol w t - net.ysol w 0 := by
  refine cond_absolutelyContinuous.ae_le ?_
  filter_upwards [LeastExists_holds net ν hstat htr] with w h
  obtain ⟨zt, ht⟩ := (h t).1
  obtain ⟨z0, h0⟩ := (h 0).1
  have hsol : ∀ (s z : V → ℤ), IsLeast {z | net.Super w s z} z → net.zsol w s = z := by
    intro s z hz
    have hex : ∃ x, IsLeast {x | net.Super w s x} x := ⟨z, hz⟩
    unfold Net.zsol least
    rw [dite_eq_left hex]
    exact hex.choose_spec.unique hz
  have hz0 := hsol 0 z0 h0
  have hzt := hsol t zt ht
  have hy0 : net.ysol w 0 = dep w.2 z0 := by rw [Net.ysol, hz0]
  have harr : net.arr w.1 (dep w.2 z0) = z0 := by
    funext j
    have := (LeastSolves_holds net w 0 z0).1 h0 j
    simpa using this
  have hdL : ∀ z, dL (net.Phi 0 w).2 z = dep w.2 (z0 + z) - dep w.2 z0 := by
    intro z
    funext i
    simp only [Net.Phi, shift, shiftBits, dL, dep, bit, hz0, Pi.sub_apply, Pi.add_apply,
      Pi.zero_apply, add_zero]
    ring
  have hH : ∀ z, net.H (net.Phi 0 w) z = z0 + z - net.arr w.1 (dep w.2 (z0 + z)) := by
    intro z
    have hdir : (net.Phi 0 w).1 = fun i k => w.1 i (dep w.2 z0 i + k) := by
      rw [← hy0]
      rfl
    have h1 := Ord.arr_add net w.1 (dep w.2 z0) (dep w.2 (z0 + z) - dep w.2 z0)
    rw [add_sub_cancel, harr, ← hdir, ← hdL z] at h1
    unfold Net.H
    rw [h1]
    abel
  have hiff : ∀ z, t ≤ net.H (net.Phi 0 w) z ↔ net.Super w t (z0 + z) := by
    intro z
    rw [hH]
    refine forall_congr' fun j => ?_
    simp only [Pi.sub_apply]
    omega
  have hL : IsLeast {z | t ≤ net.H (net.Phi 0 w) z} (zt - z0) := by
    refine ⟨?_, fun z hz => ?_⟩
    · refine (hiff _).2 ?_
      rw [add_sub_cancel]
      exact ht.1
    · have h1 : zt ≤ z0 + z := ht.2 ((hiff z).1 hz)
      exact sub_le_iff_le_add'.2 h1
  have hzL : net.zL (net.Phi 0 w) t = zt - z0 := by
    have hex : ∃ x, IsLeast {z | t ≤ net.H (net.Phi 0 w) z} x := ⟨_, hL⟩
    unfold Net.zL least
    rw [dite_eq_left hex]
    exact hex.choose_spec.unique hL
  rw [hzL, hdL, add_sub_cancel, hy0, Net.ysol, hzt]

end Push

end ArwStacks
