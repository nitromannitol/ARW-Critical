/-
The converse of l.457: if the image of the push passes `G_V`, so does the state which the reverse
step gives back. A reverse subsolution of that state and the forward counts add to a reverse
subsolution of the image.
-/
import Hyperuniformity.PushInverse
import ArwStacks.LeastMonotone
import ArwStacks.LeastSolves
import ArwStacks.LeastExists
import ArwStacks.ShiftAction
import ArwStacks.CountCocycle

open MeasureTheory ProbabilityTheory

open ArwMonotonicity ArwStacks

namespace ArwLower

namespace Sys

variable (S : Sys) (i : S.V)

private lemma head_restrict (U : Finset S.V) (k j : U) (a : S.A k.1) :
    (S.net.restrict U).head k a = some j ↔ S.net.head k.1 a = some j.1 := by
  change (S.net.head k.1 a).bind (fun l => if h : l ∈ U then some (⟨l, h⟩ : U) else none)
    = some j ↔ _
  constructor
  · intro e
    obtain ⟨l, hl, hlj⟩ := Option.bind_eq_some_iff.1 e
    by_cases hlU : l ∈ U
    · rw [dite_eq_left hlU, Option.some_inj] at hlj
      rw [hl, ← hlj]
    · rw [dite_eq_right hlU] at hlj
      exact absurd hlj (by simp)
  · intro e
    rw [e, Option.bind_some, dite_eq_left j.2]

/-- Arrivals in the restricted network, when nothing jumps from `i`. -/
lemma arr_restrict_of_zero (e : Dirs S.A) (y : S.V → ℤ) (hy : y i = 0)
    (j : ↥(Finset.univ.erase i)) :
    (S.net.restrict (Finset.univ.erase i)).arr (fun k => e k.1) (fun k => y k.1) j
      = S.net.arr e y j.1 := by
  unfold Net.arr
  rw [← Finset.sum_erase (Finset.univ : Finset S.V) (a := i)
    (f := fun k => ArwStacks.count (e k) {a | S.net.head k a = some j.1} (y k))
    (by simp [hy, ArwStacks.count]), ← Finset.sum_coe_sort (Finset.univ.erase i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : {a : S.A k.1 | (S.net.restrict (Finset.univ.erase i)).head k a = some j}
      = {a : S.A k.1 | S.net.head k.1 a = some j.1} := by
    ext a
    exact S.head_restrict _ k j a
  exact congrArg (fun s => ArwStacks.count (e k.1) s (y k.1)) hs

private lemma count_nonneg {α : Type*} (s : ℤ → α) (A : Set α) {l : ℤ} (hl : 0 ≤ l) :
    0 ≤ ArwStacks.count s A l := by
  unfold ArwStacks.count
  rw [Finset.Ioc_eq_empty (not_lt.2 hl), Finset.sum_empty, sub_zero]
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

private lemma count_one {α : Type*} (s : ℤ → α) (A : Set α) [Decidable (s 1 ∈ A)] :
    ArwStacks.count s A 1 = if s 1 ∈ A then 1 else 0 := by
  have h1 : Finset.Ioc (0 : ℤ) 1 = {1} := by decide
  unfold ArwStacks.count
  rw [h1, Finset.Ioc_eq_empty (by norm_num), Finset.sum_empty, sub_zero, Finset.sum_singleton]
  congr

private lemma dL_nonneg (b : Bits S.V) (z : S.V → ℤ) (hz : ∀ k, 0 ≤ z k) (k : S.V) :
    0 ≤ dL b z k := by
  have h := hz k
  by_cases h0 : z k = 0
  · simp [dL, dep, bit, h0]
  · simp only [dL, dep, bit, Pi.sub_apply, Pi.zero_apply]
    split_ifs <;> omega

variable (ω : Env S.A)

/-- The bits read by the image at `-w`, counted from the bits read by `ω`. -/
private lemma dL_push_sub (h : ω.2 i 0 = true) (hz : ∀ k, 0 ≤ S.fz i ω k) (w : S.V → ℕ)
    (hwi : w i ≠ 0) :
    dL (S.push i ω).2 (fun k => -((w k + (S.fz i ω k).toNat : ℕ) : ℤ))
      = dL ω.2 (fun k => -(w k : ℤ)) - dL ω.2 (S.fz i ω) - Pi.single i 1 := by
  funext k
  have hk0 : ((S.fz i ω k).toNat : ℤ) = S.fz i ω k := Int.toNat_of_nonneg (hz k)
  by_cases hk : k = i
  · subst hk
    have hw : -(w k : ℤ) ≠ 0 := by omega
    simp [dL, dep, bit, S.push_bits k ω h, S.fz_self, hw, h]
  · have h1 : S.fz i ω k + (-S.fz i ω k + -(w k : ℤ)) = -(w k : ℤ) := by ring
    simp only [dL, dep, bit, Pi.sub_apply, Pi.zero_apply, S.push_bits i ω h, hk, false_and,
      ite_eq_right, not_false_eq_true, Pi.single_eq_of_ne hk, sub_zero, Nat.cast_add, hk0,
      neg_add_rev, add_zero, h1]
    ring

/-- The arrivals of the image at `-w'`: those of `ω` at `-w`, less those of the forward run and
less the forced jump. -/
lemma arr_push (h : ω.2 i 0 = true) (n : S.V → ℤ) (j : S.V) :
    S.net.arr (S.push i ω).1 (n - dL ω.2 (S.fz i ω) - Pi.single i 1) j
      = S.net.arr ω.1 n j - S.net.arr ω.1 (dL ω.2 (S.fz i ω)) j
        - (if S.net.head i (ω.1 i 1) = some j then 1 else 0) := by
  classical
  set d := dL ω.2 (S.fz i ω) with hd
  have hdi : d i = 0 := S.dL_fz_self i ω
  have key : ∀ k, ArwStacks.count ((S.push i ω).1 k) {a | S.net.head k a = some j}
        ((n - d - Pi.single i 1 : S.V → ℤ) k)
      = ArwStacks.count (ω.1 k) {a | S.net.head k a = some j} (n k)
        - ArwStacks.count (ω.1 k) {a | S.net.head k a = some j} (d k)
        - (if k = i then (if S.net.head i (ω.1 i 1) = some j then 1 else 0) else 0) := by
    intro k
    set A : Set (S.A k) := {a | S.net.head k a = some j} with hA
    have hs : (S.push i ω).1 k
        = fun m => ω.1 k (d k + (Pi.single i 1 : S.V → ℤ) k + m) := by
      funext m
      rw [S.push_dirs, ← hd, add_assoc]
    have hc := CountCocycle_holds (ω.1 k) A (d k + (Pi.single i 1 : S.V → ℤ) k)
      ((n - d - Pi.single i 1 : S.V → ℤ) k)
    have he : d k + (Pi.single i 1 : S.V → ℤ) k + (n - d - Pi.single i 1 : S.V → ℤ) k = n k := by
      simp only [Pi.sub_apply]
      ring
    rw [he, ← hs] at hc
    have h1 : ArwStacks.count (ω.1 k) A (d k + (Pi.single i 1 : S.V → ℤ) k)
        = ArwStacks.count (ω.1 k) A (d k)
          + (if k = i then (if S.net.head i (ω.1 i 1) = some j then 1 else 0) else 0) := by
      by_cases hk : k = i
      · subst hk
        have h0 : ArwStacks.count (ω.1 k) A 0 = 0 := by simp [ArwStacks.count]
        rw [ite_eq_left rfl, hdi, Pi.single_eq_same, zero_add, h0, zero_add, count_one]
        rfl
      · rw [ite_eq_right hk, Pi.single_eq_of_ne hk, add_zero, add_zero]
    rw [h1] at hc
    omega
  unfold Net.arr
  rw [Finset.sum_congr rfl fun k _ => key k, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]

/-- If the restriction of `ω` passes `G_U`, the forward run is its least solution and the image
passes `G_V`, then `ω` passes `G_V`. -/
lemma selected_of_push (h : ω.2 i 0 = true)
    (hU : restrictEnv (Finset.univ.erase i) ω ∈ (S.net.restrict (Finset.univ.erase i)).Gev)
    (hz : ∀ k, 0 ≤ S.fz i ω k)
    (heq : ∀ j, j ≠ i → S.fz i ω j = S.net.arr ω.1 (dL ω.2 (S.fz i ω)) j
      + (if S.net.head i (ω.1 i 1) = some j then 1 else 0))
    (hsel : S.push i ω ∈ S.net.Gev) : ω ∈ S.net.Gev := by
  classical
  intro w hw
  by_contra hc
  push Not at hc
  have hc' : ∀ j, (w j : ℤ) ≤ -S.net.arr ω.1 (dL ω.2 fun k => -(w k : ℤ)) j := hc
  by_cases hwi : w i = 0
  · have hne : (fun k : ↥(Finset.univ.erase i) => w k.1) ≠ 0 := by
      refine fun h0 => hw (funext fun k => ?_)
      by_cases hk : k = i
      · rw [hk]
        exact hwi
      · exact congrFun h0 ⟨k, Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩⟩
    obtain ⟨j, hj⟩ := hU _ hne
    have h0 : dL ω.2 (fun k => -(w k : ℤ)) i = 0 := by simp [dL, dep, bit, hwi]
    have h1 := S.arr_restrict_of_zero i ω.1 (dL ω.2 fun k => -(w k : ℤ)) h0 j
    have h2 : (S.net.restrict (Finset.univ.erase i)).arr (restrictEnv (Finset.univ.erase i) ω).1
        (dL (restrictEnv (Finset.univ.erase i) ω).2 fun k => -(w k.1 : ℤ)) j
        = S.net.arr ω.1 (dL ω.2 fun k => -(w k : ℤ)) j.1 := h1
    change -(S.net.restrict (Finset.univ.erase i)).arr (restrictEnv (Finset.univ.erase i) ω).1
        (dL (restrictEnv (Finset.univ.erase i) ω).2 fun k => -(w k.1 : ℤ)) j < w j.1 at hj
    rw [h2] at hj
    exact absurd (hc' j.1) (not_le.2 hj)
  · have hne : (fun k => w k + (S.fz i ω k).toNat) ≠ 0 := by
      intro h0
      have h1 : w i + (S.fz i ω i).toNat = 0 := congrFun h0 i
      omega
    obtain ⟨j, hj⟩ := hsel _ hne
    change -S.net.arr (S.push i ω).1
      (dL (S.push i ω).2 fun k => -((w k + (S.fz i ω k).toNat : ℕ) : ℤ)) j
        < ((w j + (S.fz i ω j).toNat : ℕ) : ℤ) at hj
    rw [S.dL_push_sub i ω h hz w hwi, S.arr_push i ω h] at hj
    have h1 := hc' j
    have h2 : ((S.fz i ω j).toNat : ℤ) = S.fz i ω j := Int.toNat_of_nonneg (hz j)
    rw [Nat.cast_add, h2] at hj
    by_cases hji : j = i
    · have h3 : 0 ≤ S.net.arr ω.1 (dL ω.2 (S.fz i ω)) j :=
        Finset.sum_nonneg fun k _ => count_nonneg _ _ (S.dL_nonneg ω.2 _ hz k)
      have h4 : S.fz i ω j = 0 := by rw [hji, S.fz_self]
      have h5 : (0 : ℤ) ≤ if S.net.head i (ω.1 i 1) = some j then 1 else 0 := by
        split_ifs <;> norm_num
      omega
    · have h3 := heq j hji
      omega

variable {i ω}

private lemma restrictEnv_act (y : S.V → ℤ) (hy : S.net.backward i ω = y) :
    restrictEnv (Finset.univ.erase i) (S.net.act i ω)
      = T (restrictEnv (Finset.univ.erase i) ω) (fun j => y j.1) := by
  unfold Net.act
  rw [hy]
  refine Prod.ext (funext fun j => funext fun k => ?_) (funext fun j => funext fun k => ?_)
  · have hj : j.1 ≠ i := Finset.ne_of_mem_erase j.2
    show ω.1 j.1 (dL ω.2 y j.1 + (-(Pi.single i 1 : S.V → ℤ) j.1 + k))
      = ω.1 j.1 (dL ω.2 y j.1 + k)
    rw [Pi.single_eq_of_ne hj, neg_zero, zero_add]
  · have hj : j.1 ≠ i := Finset.ne_of_mem_erase j.2
    simp [flipBit, shift, T, shiftBits, restrictEnv, hj]

variable (i)

/-- Almost surely, the state which the reverse step gives back from an image of the push passes
`G_V`. -/
lemma ae_act_selected : ∀ᵐ ω ∂S.law, ω ∈ S.Pushed i → S.net.act i ω ∈ S.net.Gev := by
  have hν : Stationary (iidBits S.s) := (BitLawsStationary_holds S.V).1 S.s
  have htr : (S.net.restrict (Finset.univ.erase i)).Transient :=
    RestrictTransient_holds S.net S.transient _
  have hνU := RestrictStationary_holds _ hν (Finset.univ.erase i)
  have hco := ae_restrictEnv S.net _ hν (Finset.univ.erase i)
    (AdditionCocycle_holds (S.net.restrict (Finset.univ.erase i))
      (restrictBits (Finset.univ.erase i) (iidBits S.s)) hνU htr)
  have hex := ae_restrictEnv S.net _ hν (Finset.univ.erase i)
    (cond_absolutelyContinuous.ae_le
      (LeastExists_holds (S.net.restrict (Finset.univ.erase i))
        (restrictBits (Finset.univ.erase i) (iidBits S.s)) hνU htr) :
      ∀ᵐ η ∂(S.net.restrict (Finset.univ.erase i)).lawG
        (restrictBits (Finset.univ.erase i) (iidBits S.s)), _)
  have hGm : MeasurableSet S.net.Gev := (AllMeasurable_holds S.net).2.1
  have hG : ∀ᵐ ω ∂S.law, ω ∈ S.net.Gev := ae_cond_mem hGm
  filter_upwards [show ∀ᵐ ω ∂S.law, _ from hco, show ∀ᵐ ω ∂S.law, _ from hex, hG]
    with ω hc he hω hP
  obtain ⟨-, hnr, hpush⟩ := hP
  set U := Finset.univ.erase i with hUdef
  set ωU := restrictEnv U ω with hωU
  set t := S.net.dest i (ω.1 i 0) with ht
  set y := (S.net.restrict U).zL ωU (-t) with hy
  have hback : S.net.backward i ω = Net.ext0 i y := rfl
  set ω' := S.net.act i ω with hω'
  have h1 : ω'.2 i 0 = true := hnr.1
  have hres : restrictEnv U ω' = T ωU y := by
    rw [hω', S.restrictEnv_act _ hback]
    congr 1
    funext j
    exact dite_eq_left j.2
  have hsel' : T ωU y ∈ (S.net.restrict U).Gev := (hc (-t) t).1
  have hdir : ω'.1 i 1 = ω.1 i 0 := by
    have h := S.push_dir_self i ω'
    rw [hpush] at h
    exact h.symm
  have h0 : IsLeast {z | 0 ≤ (S.net.restrict U).H ωU z} 0 :=
    ZeroAtZero_holds (S.net.restrict U) ωU (Heredity_holds (net := S.net) _ ω hω)
  have hly : IsLeast {z | -t ≤ (S.net.restrict U).H ωU z} y := by
    obtain ⟨z, hz⟩ := (he (-t)).2.2
    have : y = z := by
      have hex' : ∃ z, IsLeast {z | -t ≤ (S.net.restrict U).H ωU z} z := ⟨z, hz⟩
      rw [hy]
      unfold Net.zL least
      rw [dite_eq_left hex']
      exact hex'.choose_spec.unique hz
    rw [this]
    exact hz
  have hy0 : y ≤ 0 := by
    refine (LeastMonotone_holds (S.net.restrict U) ωU (-t) 0 y 0 ?_).2.2 hly h0
    intro j
    simp only [Pi.neg_apply, Pi.zero_apply, ht, Net.dest]
    split_ifs <;> norm_num
  have hfz : S.fz i ω' = Net.ext0 i (-y) := by
    have h2 : (S.net.restrict U).zL (T ωU y) t = -y := by
      have h3 : (S.net.restrict U).zL ωU (-t + t)
          = y + (S.net.restrict U).zL (T ωU y) t := (hc (-t) t).2
      have h4 : (S.net.restrict U).zL ωU 0 = 0 := by
        have hex' : ∃ z, IsLeast {z | 0 ≤ (S.net.restrict U).H ωU z} z := ⟨0, h0⟩
        unfold Net.zL least
        rw [dite_eq_left hex']
        exact hex'.choose_spec.unique h0
      rw [neg_add_cancel, h4] at h3
      exact eq_neg_of_add_eq_zero_right h3.symm
    unfold fz Net.forward
    rw [hdir, ← ht, hres, h2]
  have hfzU : (fun j : U => S.fz i ω' j.1) = -y := by
    funext j
    rw [hfz]
    exact dite_eq_left j.2
  have hz : ∀ k, 0 ≤ S.fz i ω' k := by
    intro k
    rw [hfz]
    unfold Net.ext0
    split_ifs
    · exact neg_nonneg.2 (hy0 _)
    · exact le_rfl
  have hH : (S.net.restrict U).H (T ωU y) (-y) = t := by
    have h5 := (ShiftAction_holds (S.net.restrict U) CountCocycle_holds ωU y (-y)).2
    have h6 : (S.net.restrict U).H ωU y = -t :=
      (LeastSolves_holds (S.net.restrict U) ωU (-t) y).2.2 hly
    have h7 : (S.net.restrict U).H ωU 0 = 0 :=
      (LeastSolves_holds (S.net.restrict U) ωU 0 0).2.2 h0
    rw [h5, add_neg_cancel, h6, h7, zero_sub, neg_neg]
  have heq : ∀ j, j ≠ i → S.fz i ω' j = S.net.arr ω'.1 (dL ω'.2 (S.fz i ω')) j
      + (if S.net.head i (ω'.1 i 1) = some j then 1 else 0) := by
    intro j hj
    have hjU : j ∈ U := Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩
    have h8 := congrFun hH ⟨j, hjU⟩
    have h9 := S.arr_restrict_of_zero i ω'.1 (dL ω'.2 (S.fz i ω')) (S.dL_fz_self i ω') ⟨j, hjU⟩
    have h10 : (S.net.restrict U).arr (T ωU y).1 (dL (T ωU y).2 (-y)) ⟨j, hjU⟩
        = S.net.arr ω'.1 (dL ω'.2 (S.fz i ω')) j := by
      rw [← hres, ← hfzU]
      exact h9
    have h11 : (-y) ⟨j, hjU⟩ = S.fz i ω' j := (congrFun hfzU ⟨j, hjU⟩).symm
    have h12 : t ⟨j, hjU⟩ = if S.net.head i (ω'.1 i 1) = some j then 1 else 0 := by
      rw [hdir]
      rfl
    unfold Net.H at h8
    rw [Pi.sub_apply, h10, h11, h12] at h8
    omega
  refine S.selected_of_push i ω' h1 ?_ hz heq (by rw [hpush]; exact hω)
  rw [hres]
  exact hsel'

end Sys

end ArwLower
