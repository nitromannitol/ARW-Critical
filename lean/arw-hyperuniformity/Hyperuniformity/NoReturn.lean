/-
Lemma `le:undo`, the first step (l.455): from a site with the bit at zero false, the reverse
response on the other sites makes no jump into that site.
-/
import Hyperuniformity.LabelledSteps
import Hyperuniformity.PushSelected
import Hyperuniformity.RevPast
import ArwStacks.RestGreatest

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Classical

namespace ArwLower

namespace NoReturnAux

/-- A count over a range of indices `≤ 0` which meets the set is negative. -/
lemma count_neg {α : Type*} (s : ℤ → α) (B : Set α) {l n : ℤ} (hn : n ∈ Finset.Ioc l 0)
    (hs : s n ∈ B) : ArwStacks.count s B l ≤ -1 := by
  have h := Finset.mem_Ioc.1 hn
  unfold ArwStacks.count
  rw [Finset.Ioc_eq_empty (by omega : ¬ (0 : ℤ) < l), Finset.sum_empty, zero_sub,
    neg_le_neg_iff]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) hn)
  rw [ite_eq_left hs]

/-- Arrivals are the arrivals in the restricted network and the letters read at `i`. -/
lemma arr_split (S : Sys) (i : S.V) (e : Dirs S.A) (y : S.V → ℤ)
    (j : ↥(Finset.univ.erase i)) :
    S.net.arr e y j.1
      = (S.net.restrict (Finset.univ.erase i)).arr (fun k => e k.1) (fun k => y k.1) j
        + ArwStacks.count (e i) {a | S.net.head i a = some j.1} (y i) := by
  have h := S.arr_restrict_of_zero i e (Function.update y i 0) (Function.update_self ..) j
  have hy : (fun k : ↥(Finset.univ.erase i) => Function.update y i 0 k.1) = fun k => y k.1 :=
    funext fun k => Function.update_of_ne (Finset.ne_of_mem_erase k.2) _ _
  rw [hy] at h
  rw [h]
  unfold Net.arr
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add (f := fun k => ArwStacks.count (e k) {a | S.net.head k a = some j.1}
      (Function.update y i 0 k)) _ (Finset.mem_univ i), Function.update_self]
  have h0 : ArwStacks.count (e i) {a | S.net.head i a = some j.1} 0 = 0 := by
    simp [ArwStacks.count]
  rw [h0, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- The reverse response makes no jump into `i`, given its two properties on the other sites and
that `ω` passes `G_V`. -/
lemma no_jump (S : Sys) (i : S.V) (ω : Env S.A) (z : ↥(Finset.univ.erase i) → ℤ) (hz : z ≤ 0)
    (hsub : ∀ j : ↥(Finset.univ.erase i), -z j ≤ S.net.dest i (ω.1 i 0) j
      - (S.net.restrict (Finset.univ.erase i)).arr (fun k => ω.1 k.1)
          (fun k => dL ω.2 (Net.ext0 i z) k.1) j)
    (hG : ω ∈ S.net.Gev) (hbit : ω.2 i 0 = false) (k : S.V) (a : S.A k)
    (hhead : S.net.head k a = some i) : outCount ω (Net.ext0 i z) k a = 0 := by
  by_contra hne
  have hy : ∀ v, Net.ext0 i z v ≤ 0 := by
    intro v
    unfold Net.ext0
    split_ifs
    exacts [hz _, le_rfl]
  have hyi : Net.ext0 i z i = 0 := by simp [Net.ext0]
  have hki : k ≠ i := by
    intro h
    subst h
    have h0 : dL ω.2 (Net.ext0 k z) k = 0 := by simp [dL, dep, bit, hyi]
    exact hne (by simp [outCount, h0, ArwStacks.count])
  set w : S.V → ℕ := fun v => if v = i then 1 else (-Net.ext0 i z v).toNat with hw
  set ℓ : S.V → ℤ := dL ω.2 fun v => -(w v : ℤ) with hℓ
  have hw1 : ∀ v, v ≠ i → -(w v : ℤ) = Net.ext0 i z v := by
    intro v hv
    have := hy v
    simp only [hw, ite_eq_right hv]
    omega
  have hℓ1 : ∀ v, v ≠ i → ℓ v = dL ω.2 (Net.ext0 i z) v := by
    intro v hv
    simp only [hℓ, dL, dep, bit, Pi.sub_apply, hw1 v hv]
  have hℓi : ℓ i ≤ -1 := by
    have h1 : -(w i : ℤ) = -1 := by simp [hw]
    simp only [hℓ, dL, dep, bit, Pi.sub_apply, Pi.zero_apply, h1, hbit, Bool.false_eq_true,
      ite_false]
    split_ifs <;> omega
  have hℓ0 : ∀ v, ℓ v ≤ 0 := by
    intro v
    by_cases hv : v = i
    · rw [hv]
      omega
    · rw [hℓ1 v hv]
      exact dL_le_zero _ (hy v)
  have hterm : ∀ (v u : S.V),
      ArwStacks.count (ω.1 v) {a | S.net.head v a = some u} (ℓ v) ≤ 0 :=
    fun v u => count_le_zero _ _ (hℓ0 v)
  have hw0 : w ≠ 0 := by
    intro h
    have h1 := congrFun h i
    simp [hw] at h1
  obtain ⟨v, hv⟩ := hG w hw0
  change -S.net.arr ω.1 ℓ v < w v at hv
  refine absurd hv (not_lt.2 ?_)
  by_cases hvi : v = i
  · have hn : ∃ n ∈ Finset.Ioc (ℓ k) 0, ω.1 k n = a := by
      by_contra hc
      push Not at hc
      apply hne
      unfold outCount ArwStacks.count
      rw [← hℓ1 k hki, Finset.Ioc_eq_empty (not_lt.2 (hℓ0 k)), Finset.sum_empty, zero_sub,
        neg_eq_zero]
      exact Finset.sum_eq_zero fun n hn => ite_eq_right (hc n hn)
    obtain ⟨n, hn, hna⟩ := hn
    have h1 : ArwStacks.count (ω.1 k) {a | S.net.head k a = some i} (ℓ k) ≤ -1 :=
      count_neg _ _ hn (by rw [Set.mem_ofPred_eq, hna]; exact hhead)
    have h2 : S.net.arr ω.1 ℓ i ≤ -1 := by
      unfold Net.arr
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have h3 := Finset.sum_nonpos (s := Finset.univ.erase k) fun u _ => hterm u i
      omega
    have h4 : w i = 1 := by simp [hw]
    rw [hvi, h4]
    omega
  · set j : ↥(Finset.univ.erase i) := ⟨v, Finset.mem_erase.2 ⟨hvi, Finset.mem_univ _⟩⟩ with hj
    have h1 := hsub j
    have h2 : (fun u : ↥(Finset.univ.erase i) => dL ω.2 (Net.ext0 i z) u.1) = fun u => ℓ u.1 :=
      funext fun u => (hℓ1 u.1 (Finset.ne_of_mem_erase u.2)).symm
    have h3 : Net.ext0 i z v = z j := dite_eq_left j.2
    have h4 : ArwStacks.count (ω.1 i) {a | S.net.head i a = some v} (ℓ i)
        ≤ -S.net.dest i (ω.1 i 0) j := by
      unfold Net.dest
      split_ifs with h
      · exact count_neg _ _ (Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩) h
      · simpa using hterm i v
    have h5 := arr_split S i ω.1 ℓ j
    have h6 := hw1 v hvi
    rw [h2] at h1
    change S.net.arr ω.1 ℓ v = _ + ArwStacks.count (ω.1 i) {a | S.net.head i a = some v} (ℓ i)
      at h5
    omega

end NoReturnAux

theorem PieceU1_holds : PieceU1 := by
  intro _ _ S i
  have hν : Stationary (iidBits S.s) := (BitLawsStationary_holds S.V).1 S.s
  have htr : (S.net.restrict (Finset.univ.erase i)).Transient :=
    RestrictTransient_holds S.net S.transient _
  have hgb := ae_restrictEnv S.net _ hν (Finset.univ.erase i)
    (GreatestBackward_holds (S.net.restrict (Finset.univ.erase i))
      (restrictBits (Finset.univ.erase i) (iidBits S.s))
      (RestrictStationary_holds _ hν _) htr)
  have hGm : MeasurableSet S.net.Gev := (AllMeasurable_holds S.net).2.1
  have hG : ∀ᵐ ω ∂S.law, ω ∈ S.net.Gev := ae_cond_mem hGm
  filter_upwards [show ∀ᵐ ω ∂S.law, _ from hgb, hG] with ω hc hω hbit k a hhead
  have h := hc fun j => if S.net.head i (ω.1 i 0) = some j.1 then 1 else 0
  have e : (fun j : ↥(Finset.univ.erase i) =>
      -(((if S.net.head i (ω.1 i 0) = some j.1 then 1 else 0 : ℕ)) : ℤ))
        = -(S.net.dest i (ω.1 i 0)) := by
    funext j
    simp [Net.dest]
  simp only [e] at h
  obtain ⟨hz, hgr⟩ := h
  set z := (S.net.restrict (Finset.univ.erase i)).zL (restrictEnv (Finset.univ.erase i) ω)
    (-(S.net.dest i (ω.1 i 0))) with hzdef
  change outCount ω (Net.ext0 i z) k a = 0
  refine NoReturnAux.no_jump S i ω z hz (fun j => ?_) hω hbit k a hhead
  have h1 := hgr.1 j
  have h2 : (fun u => -(((-(z u)).toNat : ℕ) : ℤ)) = z := by
    funext u
    have : z u ≤ 0 := hz u
    omega
  have h3 : dL (restrictEnv (Finset.univ.erase i) ω).2 z
      = fun u => dL ω.2 (Net.ext0 i z) u.1 := by
    funext u
    have hu : Net.ext0 i z u.1 = z u := dite_eq_left u.2
    simp only [dL, dep, bit, Pi.sub_apply, Pi.zero_apply, restrictEnv, hu]
  rw [h2, h3] at h1
  have h4 : ((-(z j)).toNat : ℤ) = -z j := by
    have : z j ≤ 0 := hz j
    omega
  have h5 : (((if S.net.head i (ω.1 i 0) = some j.1 then 1 else 0 : ℕ)) : ℤ)
      = S.net.dest i (ω.1 i 0) j := by
    simp [Net.dest]
  rw [h4, h5] at h1
  exact h1

end ArwLower
