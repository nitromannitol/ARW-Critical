/-
`le:undo`, l.457: the image of the push passes `G_V`. A reverse subsolution of the image with no
input at the site lives off the site, where the addition action keeps `G_U`. One with input at the
site gives, with the least reverse response to the old list, a reverse subsolution of the old
state.
-/
import Hyperuniformity.PushSelected

open MeasureTheory ProbabilityTheory

open ArwMonotonicity ArwStacks

namespace ArwLower

namespace Sys

variable (S : Sys) (i : S.V)

/-- Almost surely the letter read by the push does not return to its own site. -/
private lemma ae_letter : ∀ᵐ ω ∂S.law, S.net.head i (ω.1 i 1) ≠ some i := by
  have h0 : (S.net.p i).toMeasure {a | S.net.head i a = some i} = 0 := by
    rw [PMF.toMeasure_apply_eq_zero_iff _ (Set.toFinite _).measurableSet, Set.disjoint_left]
    intro a ha hhead
    have hsum := S.zeroDiag i
    change (∑ b, if S.net.head i b = some i then (S.net.p i b).toReal else 0) = 0 at hsum
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by
      split_ifs <;> positivity).1 hsum a (Finset.mem_univ a)
    rw [ite_eq_left (show S.net.head i a = some i from hhead),
      ENNReal.toReal_eq_zero_iff] at h
    exact h.elim ha ((S.net.p i).apply_ne_top a)
  have hdir : ∀ᵐ e ∂S.net.dirLaw, S.net.head i (e i 1) ≠ some i := by
    have h1 := (measurePreserving_eval_infinitePi (fun _ : ℤ => (S.net.p i).toMeasure) 1).comp
      (measurePreserving_eval_infinitePi
        (fun k => Measure.infinitePi fun _ : ℤ => (S.net.p k).toMeasure) i)
    refine h1.quasiMeasurePreserving.ae (p := fun a => S.net.head i a ≠ some i) (ae_iff.2 ?_)
    simpa only [not_not] using h0
  have := ((BitLawsStationary_holds S.V).1 S.s).prob
  exact cond_absolutelyContinuous.ae_le
    ((Measure.quasiMeasurePreserving_fst (ν := iidBits S.s)).ae hdir)

/-- Arrivals off `i`: those from the other sites and those from `i`. -/
private lemma arr_split (e : Dirs S.A) (n : S.V → ℤ) (j : ↥(Finset.univ.erase i)) :
    S.net.arr e n j.1
      = (S.net.restrict (Finset.univ.erase i)).arr (fun k => e k.1) (fun k => n k.1) j
        + ArwStacks.count (e i) {a | S.net.head i a = some j.1} (n i) := by
  have h := S.arr_restrict_of_zero i e (Function.update n i 0) (by simp) j
  have hn : (fun k : ↥(Finset.univ.erase i) => Function.update n i 0 k.1) = fun k => n k.1 :=
    funext fun k => Function.update_of_ne (Finset.ne_of_mem_erase k.2) _ _
  rw [hn] at h
  rw [h]
  unfold Net.arr
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ
      (fun k => ArwStacks.count (e k) {a | S.net.head k a = some j.1} (Function.update n i 0 k))
      (Finset.mem_univ i), Function.update_self]
  have h0 : ArwStacks.count (e i) {a | S.net.head i a = some j.1} 0 = 0 := by
    simp [ArwStacks.count]
  rw [h0, add_zero]
  exact congrArg (· + _) (Finset.sum_congr rfl fun k hk => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])

/-- A count over a set of letters is zero if the count of each of its letters is. -/
private lemma count_eq_zero_of {α : Type*} (s : ℤ → α) (A : Set α) (l : ℤ)
    (h : ∀ a ∈ A, ArwStacks.count s {a} l = 0) : ArwStacks.count s A l = 0 := by
  classical
  have key : ∀ I : Finset ℤ, (∀ a ∈ A, (∑ m ∈ I, if s m ∈ ({a} : Set α) then (1 : ℤ) else 0) = 0)
      → (∑ m ∈ I, if s m ∈ A then (1 : ℤ) else 0) = 0 := by
    intro I hI
    refine Finset.sum_eq_zero fun m hm => ite_eq_right fun hA => ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by
      split_ifs <;> norm_num).1 (hI _ hA) m hm
    simp at h1
  unfold ArwStacks.count at h ⊢
  rcases le_total 0 l with hl | hl
  · rw [Finset.Ioc_eq_empty (not_lt.2 hl)] at h ⊢
    simp only [Finset.sum_empty, sub_zero] at h ⊢
    exact key _ h
  · rw [Finset.Ioc_eq_empty (not_lt.2 hl)] at h ⊢
    simp only [Finset.sum_empty, zero_sub, neg_eq_zero] at h ⊢
    exact key _ h

/-- The bits read by the image, for any position `y` which moves the site. -/
private lemma dL_push_at (ω : Env S.A) (h : ω.2 i 0 = true) (y : S.V → ℤ) (hy : y i ≠ 0) :
    dL (S.push i ω).2 (y - S.fz i ω) = dL ω.2 y - dL ω.2 (S.fz i ω) - Pi.single i 1 := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [dL, dep, bit, S.push_bits k ω h, S.fz_self, hy, h]
  · have h1 : S.fz i ω k + (y k - S.fz i ω k) = y k := by ring
    simp only [dL, dep, bit, Pi.sub_apply, Pi.zero_apply, S.push_bits i ω h, hk, false_and,
      ite_eq_right, not_false_eq_true, Pi.single_eq_of_ne hk, sub_zero, add_zero, h1]
    ring

end Sys

open Sys in
theorem pushSelected_holds : PushSelected := by
  intro S i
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
  filter_upwards [show ∀ᵐ ω ∂S.law, _ from hco, show ∀ᵐ ω ∂S.law, _ from hex, hG,
    S.ae_letter i] with ω hc he hω hlet hnr
  obtain ⟨h1, hret⟩ := hnr
  set U := Finset.univ.erase i with hUdef
  set ωU := restrictEnv U ω with hωU
  set t := S.net.dest i (ω.1 i 1) with ht
  set z := (S.net.restrict U).zL ωU t with hz
  have hfz : S.fz i ω = Net.ext0 i z := rfl
  set d := dL ω.2 (S.fz i ω) with hd
  have hdi : d i = 0 := S.dL_fz_self i ω
  have hfzU : (fun j : U => S.fz i ω j.1) = z := by
    funext j
    rw [hfz]
    exact dite_eq_left j.2
  have hres : restrictEnv U (S.push i ω) = T ωU z := by
    rw [S.restrictEnv_push i ω h1, hfzU]
  have hzl : IsLeast {x | t ≤ (S.net.restrict U).H ωU x} z := by
    obtain ⟨x, hx⟩ := (he t).2.2
    have hex' : ∃ x, IsLeast {x | t ≤ (S.net.restrict U).H ωU x} x := ⟨x, hx⟩
    rw [hz]
    unfold Net.zL least
    rw [dite_eq_left hex']
    exact hex'.choose_spec
  have hHz : (S.net.restrict U).H ωU z = t := (LeastSolves_holds (S.net.restrict U) ωU t z).2.2 hzl
  have hdarr : S.net.arr ω.1 d i = 0 :=
    Finset.sum_eq_zero fun k _ => count_eq_zero_of _ _ _ fun a ha => hret k a ha
  intro w hw
  by_contra hcon
  push Not at hcon
  have hw' : ∀ j, (w j : ℤ)
      ≤ -S.net.arr (S.push i ω).1 (dL (S.push i ω).2 fun k => -(w k : ℤ)) j := hcon
  by_cases hwi : w i = 0
  · have hne : (fun k : U => w k.1) ≠ 0 := by
      refine fun h0 => hw (funext fun k => ?_)
      by_cases hk : k = i
      · rw [hk]
        exact hwi
      · exact congrFun h0 ⟨k, Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩⟩
    have hUG : T ωU z ∈ (S.net.restrict U).Gev := (hc t 0).1
    rw [← hres] at hUG
    obtain ⟨j, hj⟩ := hUG _ hne
    have h0 : dL (S.push i ω).2 (fun k => -(w k : ℤ)) i = 0 := by simp [dL, dep, bit, hwi]
    have h2 := S.arr_restrict_of_zero i (S.push i ω).1
      (dL (S.push i ω).2 fun k => -(w k : ℤ)) h0 j
    change -(S.net.restrict U).arr (restrictEnv U (S.push i ω)).1
        (dL (restrictEnv U (S.push i ω)).2 fun k => -(w k.1 : ℤ)) j < w j.1 at hj
    exact absurd (hw' j.1) (not_le.2 (h2 ▸ hj))
  · set y : S.V → ℤ := S.fz i ω - fun k => (w k : ℤ) with hy
    have hyi : y i = -(w i : ℤ) := by simp [hy, S.fz_self]
    have hyi0 : y i ≠ 0 := by omega
    have hdL : dL (S.push i ω).2 (fun k => -(w k : ℤ)) = dL ω.2 y - d - Pi.single i 1 := by
      have h := S.dL_push_at i ω h1 y hyi0
      have h' : y - S.fz i ω = fun k => -(w k : ℤ) := by
        funext k
        simp [hy]
      rwa [h'] at h
    have harr : ∀ j, S.net.arr (S.push i ω).1 (dL (S.push i ω).2 fun k => -(w k : ℤ)) j
        = S.net.arr ω.1 (dL ω.2 y) j - S.net.arr ω.1 d j
          - (if S.net.head i (ω.1 i 1) = some j then 1 else 0) := fun j => by
      rw [hdL]
      exact S.arr_push i ω h1 _ j
    have hi : (w i : ℤ) ≤ -S.net.arr ω.1 (dL ω.2 y) i := by
      have h := hw' i
      rw [harr, hdarr, ite_eq_right hlet] at h
      omega
    set r : U → ℤ := fun j =>
      ArwStacks.count (ω.1 i) {a | S.net.head i a = some j.1} (dL ω.2 y i) with hr
    have hr0 : r ≤ 0 := by
      intro j
      have hle : dL ω.2 y i ≤ 0 := by
        simp only [dL, dep, bit, Pi.sub_apply, Pi.zero_apply, h1, ite_eq_left]
        split_ifs <;> omega
      refine (Least.count_mono _ _ hle).trans_eq ?_
      simp [ArwStacks.count]
    obtain ⟨m, hm⟩ := (he r).2.2
    have h0 : IsLeast {x | 0 ≤ (S.net.restrict U).H ωU x} 0 :=
      ZeroAtZero_holds (S.net.restrict U) ωU (Heredity_holds (net := S.net) _ ω hω)
    have hm0 : m ≤ 0 := (LeastMonotone_holds (S.net.restrict U) ωU r 0 m 0 hr0).2.2 hm h0
    have hmy : m ≤ fun j : U => y j.1 := by
      refine hm.2 fun j => ?_
      have hjz := congrFun hHz j
      have h0' : ArwStacks.count (ω.1 i) {a | S.net.head i a = some j.1} 0 = 0 := by
        simp [ArwStacks.count]
      have hsd : S.net.arr ω.1 d j.1 = (S.net.restrict U).arr ωU.1 (dL ωU.2 z) j := by
        have h := S.arr_split i ω.1 d j
        rw [hdi, h0', add_zero] at h
        rw [h, ← hfzU]
        rfl
      have hsy : S.net.arr ω.1 (dL ω.2 y) j.1
          = (S.net.restrict U).arr (fun k => ω.1 k.1) (fun k => dL ω.2 y k.1) j + r j :=
        S.arr_split i ω.1 (dL ω.2 y) j
      have htj : t j = if S.net.head i (ω.1 i 1) = some j.1 then 1 else 0 := rfl
      have h := hw' j.1
      rw [harr] at h
      have hyj : y j.1 = z j - (w j.1 : ℤ) := by
        rw [← hfzU]
        rfl
      change r j ≤ y j.1 - (S.net.restrict U).arr (fun k => ω.1 k.1) (fun k => dL ω.2 y k.1) j
      change z j - (S.net.restrict U).arr ωU.1 (dL ωU.2 z) j = t j at hjz
      omega
    set v : S.V → ℕ := fun k => if h : k ∈ U then (-(m ⟨k, h⟩)).toNat else w i with hv
    have hvi : v i = w i := dite_eq_right (by simp [hUdef])
    have hvU : ∀ j : U, -(v j.1 : ℤ) = m j := by
      intro j
      have h2 : v j.1 = (-(m j)).toNat := dite_eq_left j.2
      have h3 : m j ≤ 0 := hm0 j
      omega
    have hxi : -(v i : ℤ) = y i := by rw [hvi, hyi]
    obtain ⟨j, hj⟩ := hω v fun h => hwi (hvi ▸ congrFun h i)
    change -S.net.arr ω.1 (dL ω.2 fun k => -(v k : ℤ)) j < (v j : ℤ) at hj
    by_cases hji : j = i
    · have hxy : (fun k => -(v k : ℤ)) ≤ y := by
        intro k
        by_cases hk : k = i
        · rw [hk]
          exact hxi.le
        · have hkU : k ∈ U := Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩
          exact (hvU ⟨k, hkU⟩).le.trans (hmy ⟨k, hkU⟩)
      have hmono : dL ω.2 (fun k => -(v k : ℤ)) ≤ dL ω.2 y :=
        sub_le_sub_right (Compare.dep_mono _ hxy) _
      have h2 : S.net.arr ω.1 (dL ω.2 fun k => -(v k : ℤ)) i ≤ S.net.arr ω.1 (dL ω.2 y) i :=
        Least.arr_mono S.net ω.1 hmono i
      rw [hji] at hj
      omega
    · have hjU : j ∈ U := Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩
      have hs := S.arr_split i ω.1 (dL ω.2 fun k => -(v k : ℤ)) ⟨j, hjU⟩
      have hxr : dL ω.2 (fun k => -(v k : ℤ)) i = dL ω.2 y i := by
        simp only [dL, dep, bit, Pi.sub_apply, hxi]
      have hxm : (fun k : U => dL ω.2 (fun k => -(v k : ℤ)) k.1) = dL ωU.2 m := by
        have h2 : (fun k : U => -(v k.1 : ℤ)) = m := funext hvU
        rw [← h2]
        rfl
      rw [hxr, hxm] at hs
      have hsol := congrFun
        ((LeastSolves_holds (S.net.restrict U) ωU r m).2.2 hm) ⟨j, hjU⟩
      change m ⟨j, hjU⟩ - (S.net.restrict U).arr ωU.1 (dL ωU.2 m) ⟨j, hjU⟩ = r ⟨j, hjU⟩ at hsol
      have hrj : r ⟨j, hjU⟩
          = ArwStacks.count (ω.1 i) {a | S.net.head i a = some j} (dL ω.2 y i) := rfl
      have hvj := hvU ⟨j, hjU⟩
      change S.net.arr ω.1 (dL ω.2 fun k => -(v k : ℤ)) j
        = (S.net.restrict U).arr ωU.1 (dL ωU.2 m) ⟨j, hjU⟩
          + ArwStacks.count (ω.1 i) {a | S.net.head i a = some j} (dL ω.2 y i) at hs
      change -(v j : ℤ) = m ⟨j, hjU⟩ at hvj
      omega

theorem pieceU3_holds : PieceU3 := fun _ _ _ => pushSelected_holds

end ArwLower
