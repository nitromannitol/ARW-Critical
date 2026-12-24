/-
`le:undo`, l.453-459: from a sleeper at `i`, the reverse step at `i` undoes the push.
-/
import Hyperuniformity.LabelledSteps
import ArwStacks.RestCocycle
import ArwStacks.RestZero
import ArwStacks.RestrictStationary
import ArwStacks.AllMeasurable
import ArwStacks.RestrictLaw
import ArwStacks.Heredity
import ArwStacks.BitLawsStationary
import ArwStacks.RestrictTransient

open MeasureTheory ProbabilityTheory

open ArwMonotonicity ArwStacks

namespace ArwLower

section Transfer

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

/-- What holds almost surely for the network restricted to `U` holds almost surely for the
restriction of the environment. -/
lemma ae_restrictEnv (net : Net V A) (ν : Measure (Bits V)) (hν : Stationary ν) (U : Finset V)
    {P : Env (fun i : U => A i.1) → Prop}
    (h : ∀ᵐ η ∂(net.restrict U).lawG (restrictBits U ν), P η) :
    ∀ᵐ ω ∂net.lawG ν, P (restrictEnv U ω) := by
  have hGm : MeasurableSet net.Gev := (AllMeasurable_holds net).2.1
  have hGmU : MeasurableSet (net.restrict U).Gev := (AllMeasurable_holds (net.restrict U)).2.1
  have := (RestrictStationary_holds ν hν U).prob
  have : IsFiniteMeasure ((net.restrict U).law (restrictBits U ν)) := by
    unfold Net.law Net.dirLaw
    infer_instance
  have h' : ∀ᵐ η ∂(net.restrict U).law (restrictBits U ν), η ∈ (net.restrict U).Gev → P η := by
    unfold Net.lawG ProbabilityTheory.cond at h
    rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)),
      ae_restrict_iff' hGmU] at h
    exact h
  have h2 : ∀ᵐ ω ∂net.law ν, restrictEnv U ω ∈ (net.restrict U).Gev → P (restrictEnv U ω) :=
    (RestrictLaw_holds (V := V) (A := A) net ν hν U).quasiMeasurePreserving.ae h'
  have h3 : ∀ᵐ ω ∂net.lawG ν, restrictEnv U ω ∈ (net.restrict U).Gev → P (restrictEnv U ω) :=
    cond_absolutelyContinuous.ae_le h2
  have h4 : ∀ᵐ ω ∂net.lawG ν, ω ∈ net.Gev := ae_cond_mem hGm
  filter_upwards [h3, h4] with ω h5 h6
  exact h5 (Heredity_holds (net := net) U ω h6)

end Transfer

namespace Sys

variable (S : Sys) (i : S.V) (ω : Env S.A)

lemma fz_self : S.fz i ω i = 0 := by
  simp [fz, Net.forward, Net.ext0]

lemma dL_fz_self : dL ω.2 (S.fz i ω) i = 0 := by
  simp [dL, dep, bit, S.fz_self]

lemma push_dirs (j : S.V) (k : ℤ) :
    (S.push i ω).1 j k
      = ω.1 j (dL ω.2 (S.fz i ω) j + ((Pi.single i 1 : S.V → ℤ) j + k)) := rfl

lemma push_bits (h : ω.2 i 0 = true) (j : S.V) (k : ℤ) :
    (S.push i ω).2 j k = if j = i ∧ k = 0 then false else ω.2 j (S.fz i ω j + k) := by
  by_cases hj : j = i
  · subst hj
    by_cases hk : k = 0
    · subst hk
      simp [push, flipBit, shift, T, shiftBits, S.fz_self, h]
    · simp [push, flipBit, shift, T, shiftBits, hk]
  · simp [push, flipBit, shift, T, shiftBits, hj]

lemma dL_push (h : ω.2 i 0 = true) :
    dL (S.push i ω).2 (-S.fz i ω) = -dL ω.2 (S.fz i ω) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [dL, dep, bit, S.fz_self]
  · simp only [dL, dep, bit, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, S.push_bits i ω h, hj,
      false_and, ite_eq_right, not_false_eq_true, add_neg_cancel, add_zero]
    ring

lemma restrictEnv_push (h : ω.2 i 0 = true) :
    restrictEnv (Finset.univ.erase i) (S.push i ω)
      = T (restrictEnv (Finset.univ.erase i) ω) (fun j => S.fz i ω j.1) := by
  refine Prod.ext (funext fun j => funext fun k => ?_) (funext fun j => funext fun k => ?_)
  · have hj : j.1 ≠ i := Finset.ne_of_mem_erase j.2
    show (S.push i ω).1 j.1 k = ω.1 j.1 (dL ω.2 (S.fz i ω) j.1 + k)
    rw [S.push_dirs, Pi.single_eq_of_ne hj, zero_add]
  · have hj : j.1 ≠ i := Finset.ne_of_mem_erase j.2
    show (S.push i ω).2 j.1 k = ω.2 j.1 (S.fz i ω j.1 + k)
    rw [S.push_bits i ω h, ite_eq_right fun c => hj c.1]

lemma push_dir_self : (S.push i ω).1 i 0 = ω.1 i 1 := by
  rw [S.push_dirs, S.dL_fz_self, Pi.single_eq_same]
  rfl

lemma ae_backward_push : ∀ᵐ ω ∂S.law, ω.2 i 0 = true →
    S.net.backward i (S.push i ω) = -S.fz i ω := by
  have hν : Stationary (iidBits S.s) := (BitLawsStationary_holds S.V).1 S.s
  have htr : (S.net.restrict (Finset.univ.erase i)).Transient :=
    RestrictTransient_holds S.net S.transient _
  have hco := ae_restrictEnv S.net _ hν (Finset.univ.erase i)
    (AdditionCocycle_holds (S.net.restrict (Finset.univ.erase i))
      (restrictBits (Finset.univ.erase i) (iidBits S.s))
      (RestrictStationary_holds _ hν _) htr)
  have hGm : MeasurableSet S.net.Gev := (AllMeasurable_holds S.net).2.1
  have hG : ∀ᵐ ω ∂S.law, ω ∈ S.net.Gev := ae_cond_mem hGm
  filter_upwards [show ∀ᵐ ω ∂S.law, _ from hco, hG] with ω hc hω h
  set ωU := restrictEnv (Finset.univ.erase i) ω with hωU
  set t := S.net.dest i (ω.1 i 1) with ht
  set y := (S.net.restrict (Finset.univ.erase i)).zL ωU t with hy
  have hz : (fun j : ↥(Finset.univ.erase i) => S.fz i ω j.1) = y := by
    funext j
    exact dite_eq_left j.2
  have h0 : (S.net.restrict (Finset.univ.erase i)).zL ωU 0 = 0 := by
    have hl := (ZeroAtZero_holds (S.net.restrict (Finset.univ.erase i)) ωU
      (Heredity_holds (net := S.net) _ ω hω))
    have he : ∃ z, IsLeast {z | 0 ≤ (S.net.restrict (Finset.univ.erase i)).H ωU z} z := ⟨0, hl⟩
    unfold Net.zL least
    rw [dite_eq_left he]
    exact he.choose_spec.unique hl
  have hback : (S.net.restrict (Finset.univ.erase i)).zL (T ωU y) (-t) = -y := by
    have h1 : (S.net.restrict (Finset.univ.erase i)).zL ωU (t + -t)
        = y + (S.net.restrict (Finset.univ.erase i)).zL (T ωU y) (-t) := (hc t (-t)).2
    rw [add_neg_cancel, h0] at h1
    exact eq_neg_of_add_eq_zero_right h1.symm
  unfold Net.backward
  rw [S.push_dir_self, S.restrictEnv_push i ω h, hz, ← ht, ← hωU, hback]
  funext k
  show Net.ext0 i (-y) k = -(Net.ext0 i y k)
  unfold Net.ext0
  split_ifs <;> simp

lemma act_push (h : ω.2 i 0 = true) (hb : S.net.backward i (S.push i ω) = -S.fz i ω) :
    S.net.act i (S.push i ω) = ω := by
  unfold Net.act
  rw [hb]
  refine Prod.ext (funext fun j => funext fun k => ?_) (funext fun j => funext fun k => ?_)
  · show (S.push i ω).1 j (dL (S.push i ω).2 (-S.fz i ω) j + (-(Pi.single i 1 : S.V → ℤ) j + k))
      = ω.1 j k
    rw [S.push_dirs, S.dL_push i ω h]
    simp only [Pi.neg_apply]
    ring_nf
  · by_cases hj : j = i
    · subst hj
      by_cases hk : k = 0
      · subst hk
        simp [flipBit, shift, T, shiftBits, S.fz_self, S.push_bits j ω h, h]
      · simp [flipBit, shift, T, shiftBits, S.fz_self, S.push_bits j ω h, hk]
    · simp [flipBit, shift, T, shiftBits, S.push_bits i ω h, hj]

lemma marked_push (h : ω.2 i 0 = true) (mark : ∀ k, Finset (S.A k)) :
    Net.marked mark (S.push i ω) (-S.fz i ω) = -Net.marked mark ω (S.fz i ω) := by
  unfold Net.marked
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold outCount
  rw [S.dL_push i ω h, Pi.neg_apply]
  by_cases hk : k = i
  · have h0 : dL ω.2 (S.fz i ω) k = 0 := by rw [hk, S.dL_fz_self]
    rw [h0]
    simp [ArwStacks.count]
  · have hs : (S.push i ω).1 k = fun m => ω.1 k (dL ω.2 (S.fz i ω) k + m) := by
      funext m
      rw [S.push_dirs, Pi.single_eq_of_ne hk, zero_add]
    have h0 : ∀ s : ℤ → S.A k, ArwStacks.count s {a} 0 = 0 := fun s => by
      simp [ArwStacks.count]
    have hc := CountCocycle_holds (ω.1 k) {a} (dL ω.2 (S.fz i ω) k) (-dL ω.2 (S.fz i ω) k)
    rw [add_neg_cancel, h0] at hc
    rw [hs]
    exact eq_neg_of_add_eq_zero_right hc.symm

end Sys

theorem pushInverse_holds : PushInverse := by
  intro S i
  filter_upwards [S.ae_backward_push i] with ω hω h
  have hb := hω h
  refine ⟨hb, S.act_push i ω h hb, S.marked_push i ω h, ?_, S.push_dir_self i ω⟩
  funext k
  show (S.push i ω).2 k 0 = Function.update (fun k => ω.2 k (S.fz i ω k)) i false k
  rw [S.push_bits i ω h, Function.update_apply]
  simp

theorem pieceU2_holds : PieceU2 := fun _ _ => pushInverse_holds

end ArwLower
