/-
The identities of the reverse procedure along a list (lower.tex, l.486-491): `r = a + ξ - η` and
`a = h +` deliveries, where `r` counts the directions read backwards and `a` the moves of the bit
origin.
-/
import Hyperuniformity.RevMass
import Hyperuniformity.PushSelected
import ArwStacks.LeastSolves

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower

/-! ### No letter leads back to its site -/

private lemma ae_no_loop (S : Sys) : ∀ᵐ ω ∂S.law, ∀ i k, S.net.head i (ω.1 i k) ≠ some i := by
  refine cond_absolutelyContinuous.ae_le ?_
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun k => ?_
  have hp : ∀ a, S.net.head i a = some i → S.net.p i a = 0 := by
    intro a ha
    have h0 : (∑ a, if S.net.head i a = some i then (S.net.p i a).toReal else 0) = 0 :=
      S.zeroDiag i
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by
      split_ifs <;> simp).1 h0 a (Finset.mem_univ _)
    rw [ite_eq_left ha, ENNReal.toReal_eq_zero_iff] at h1
    exact h1.resolve_right (PMF.apply_ne_top _ _)
  have h2 : (S.net.p i).toMeasure {a | S.net.head i a = some i} = 0 := by
    rw [PMF.toMeasure_apply_eq_zero_iff _ (Set.toFinite _).measurableSet, Set.disjoint_left]
    exact fun a ha hc => (PMF.mem_support_iff _ _).1 ha (hp a hc)
  have h3 : ∀ᵐ e ∂S.net.dirLaw, S.net.head i (e i k) ≠ some i := by
    have hq : Measure.QuasiMeasurePreserving (fun e : Dirs S.A => e i k) S.net.dirLaw
        (S.net.p i).toMeasure :=
      ((measurePreserving_eval_infinitePi (fun _ : ℤ => (S.net.p i).toMeasure) k).comp
        (measurePreserving_eval_infinitePi
          (fun j => Measure.infinitePi fun _ : ℤ => (S.net.p j).toMeasure) i)).quasiMeasurePreserving
    refine hq.ae (p := fun a => S.net.head i a ≠ some i) ?_
    rw [ae_iff]
    simpa using h2
  have : IsProbabilityMeasure (iidBits S.s) :=
    ((BitLawsStationary_holds S.V).1 S.s).prob
  exact (Measure.quasiMeasurePreserving_fst (μ := S.net.dirLaw) (ν := iidBits S.s)).ae
    (p := fun e => S.net.head i (e i k) ≠ some i) h3

/-! ### Signed counts -/

private lemma count_shift {α : Type} {s s' : ℤ → α} {R : ℤ} (hs : ∀ t, s' t = s (t - R))
    (B : Set α) (l : ℤ) :
    ArwStacks.count s B (-R + l) = ArwStacks.count s B (-R) + ArwStacks.count s' B l := by
  have e : (fun k => s (-R + k)) = s' := by
    funext k
    rw [hs, show -R + k = k - R by ring]
  rw [CountCocycle_holds s B (-R) l, e]

private lemma count_neg_one {α : Type*} (s : ℤ → α) (B : Set α) :
    ArwStacks.count s B (-1) = -(if s 0 ∈ B then 1 else 0) := by
  unfold ArwStacks.count
  rw [Finset.Ioc_eq_empty (by omega : ¬ (0 : ℤ) < -1),
    show Finset.Ioc (-1 : ℤ) 0 = {0} by decide]
  rw [Finset.sum_empty, zero_sub, Finset.sum_singleton]

private lemma count_eq_zero_of_singletons {α : Type*} (s : ℤ → α) (B : Set α) {l : ℤ} (hl : l ≤ 0)
    (h : ∀ a ∈ B, ArwStacks.count s {a} l = 0) : ArwStacks.count s B l = 0 := by
  have h0 : ∀ k ∈ Finset.Ioc l 0, s k ∉ B := by
    intro k hk hc
    have h1 := h _ hc
    unfold ArwStacks.count at h1
    rw [Finset.Ioc_eq_empty (by omega : ¬ (0 : ℤ) < l), Finset.sum_empty, zero_sub,
      neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by split_ifs <;> norm_num] at h1
    have h2 := h1 k hk
    simp at h2
  unfold ArwStacks.count
  rw [Finset.Ioc_eq_empty (by omega : ¬ (0 : ℤ) < l), Finset.sum_empty, zero_sub, neg_eq_zero]
  exact Finset.sum_eq_zero fun k hk => ite_eq_right (h0 k hk)

/-! ### The invariant of the reverse procedure -/

/-- The environment `ω'` is reached from `ω`: `R` directions have been read backwards, the bit
origin has moved by `B`, `c` marked exits are counted and the sites off `done` are untouched. -/
private structure Reached (S : Sys) (mark : ∀ i, Finset (S.A i)) (ω ω' : Env S.A) (c : ℤ)
    (done : List S.V) (R B : S.V → ℕ) : Prop where
  dirs : ∀ j t, ω'.1 j t = ω.1 j (t - R j)
  bits : ∀ j t, t < 0 → ω'.2 j t = ω.2 j (t - B j)
  zero : ∀ j, (R j : ℤ) + (if ω.2 j 0 then 1 else 0) = B j + (if ω'.2 j 0 then 1 else 0)
  arrv : ∀ j, (B j : ℤ) = -(S.net.arr ω.1 (fun k => -(R k : ℤ)) j)
  idle : ∀ j, j ∉ done → ω'.2 j 0 = ω.2 j (-(B j : ℤ))
  marks : c = S.revMarks mark ω R

private lemma reached_start (S : Sys) (mark : ∀ i, Finset (S.A i)) (ω : Env S.A) :
    Reached S mark ω ω 0 [] 0 0 where
  dirs j t := by simp
  bits j t _ := by simp
  zero j := by simp
  arrv j := by simp [Net.arr, ArwStacks.count]
  idle j _ := by simp
  marks := by simp [Sys.revMarks, ArwStacks.count]

private lemma reached_step (S : Sys) (mark : ∀ i, Finset (S.A i)) {ω ω' : Env S.A} {c : ℤ}
    {done : List S.V} {R B : S.V → ℕ} (hloop : ∀ i k, S.net.head i (ω.1 i k) ≠ some i)
    (hI : Reached S mark ω ω' c done R B) {i : S.V} (hg : GoodAt S i ω') (b : Bool) :
    ∃ R' B' : S.V → ℕ, Reached S mark ω (S.net.undo i (ω', b))
      (c + S.net.undoCount mark i (ω', b)) (i :: done) R' B' := by
  by_cases hact : ω'.2 i 0 = false ∧ b = false
  swap
  · have e1 : S.net.undo i (ω', b) = ω' := ite_eq_right hact
    have e2 : S.net.undoCount mark i (ω', b) = 0 := ite_eq_right hact
    refine ⟨R, B, ?_⟩
    rw [e1, e2, add_zero]
    exact { hI with idle := fun j hj => hI.idle j fun h => hj (List.mem_cons_of_mem _ h) }
  have e1 : S.net.undo i (ω', b) = S.net.act i ω' := ite_eq_left hact
  have e2 : S.net.undoCount mark i (ω', b)
      = (if ω'.1 i 0 ∈ mark i then 1 else 0)
        - Net.marked mark ω' (S.net.backward i ω') := ite_eq_left hact
  rw [e1, e2]
  set w := S.net.backward i ω' with hw
  set d := dL ω'.2 w with hd
  set e : S.V → ℤ := Pi.single i 1 with he
  have hw0 : w ≤ 0 := hg.backward_le
  have hwi : w i = 0 := backward_self i ω'
  have hdle : ∀ j, d j ≤ 0 := fun j => dL_le_zero _ (hw0 j)
  have hdi : d i = 0 := by simp [hd, dL, dep, bit, hwi]
  have hei : e i = 1 := by simp [he]
  have hej : ∀ j, j ≠ i → e j = 0 := fun j hj => by simp [he, hj]
  have he0 : ∀ j, 0 ≤ e j := by
    intro j
    by_cases hj : j = i
    · rw [hj, hei]
      norm_num
    · rw [hej j hj]
  set R' : S.V → ℕ := fun j => R j + (e j - d j).toNat with hR'
  set B' : S.V → ℕ := fun j => B j + (-(w j)).toNat with hB'
  have hR : ∀ j, (R' j : ℤ) = R j + (e j - d j) := by
    intro j
    have := hdle j
    have := he0 j
    simp only [hR']
    omega
  have hB : ∀ j, (B' j : ℤ) = B j - w j := by
    intro j
    have : w j ≤ 0 := hw0 j
    simp only [hB']
    omega
  have hbit : ∀ j t, (S.net.act i ω').2 j t
      = if j = i ∧ t = 0 then !(ω'.2 i (w i)) else ω'.2 j (w j + t) := fun j t => by
    rw [act_bits]
  have hzi : (S.net.act i ω').2 i 0 = true := by
    rw [hbit, ite_eq_left ⟨rfl, rfl⟩, hwi, hact.1]
    rfl
  have hzj : ∀ j, j ≠ i → (S.net.act i ω').2 j 0 = ω'.2 j (w j) := fun j hj => by
    rw [hbit, ite_eq_right fun h => hj h.1, add_zero]
  -- the counts of the letters which are read now
  have hcnt : ∀ k (T : Set (S.A k)), ArwStacks.count (ω.1 k) T (-(R' k : ℤ))
      = ArwStacks.count (ω.1 k) T (-(R k : ℤ)) + ArwStacks.count (ω'.1 k) T (d k - e k) := by
    intro k T
    rw [show -(R' k : ℤ) = -(R k : ℤ) + (d k - e k) by rw [hR]; ring]
    exact count_shift (hI.dirs k) T _
  have hself : ∀ T : Set (S.A i), ArwStacks.count (ω'.1 i) T (d i - e i)
      = -(if ω'.1 i 0 ∈ T then 1 else 0) := by
    intro T
    rw [hdi, hei]
    exact count_neg_one _ _
  have hother : ∀ k, k ≠ i → d k - e k = d k := fun k hk => by rw [hej k hk, sub_zero]
  have hsplit : ∀ k (T : Set (S.A k)), ArwStacks.count (ω'.1 k) T (d k - e k)
      = ArwStacks.count (ω'.1 k) T (d k) - (if k = i ∧ ω'.1 k 0 ∈ T then 1 else 0) := by
    intro k T
    by_cases hk : k = i
    · subst hk
      have h0 : ArwStacks.count (ω'.1 k) T (d k) = 0 := by
        rw [hdi]
        simp [ArwStacks.count]
      rw [hself, h0, zero_sub]
      simp only [true_and]
    · rw [hother k hk, ite_eq_right fun h => hk h.1, sub_zero]
  -- the arrivals of the letters which are read now
  have harr : ∀ j, S.net.arr ω'.1 (fun k => d k - e k) j = w j := by
    intro j
    have h1 : S.net.arr ω'.1 (fun k => d k - e k) j
        = S.net.arr ω'.1 d j - (if S.net.head i (ω'.1 i 0) = some j then 1 else 0) := by
      unfold Net.arr
      rw [Finset.sum_congr rfl fun k _ => hsplit k _, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · exact fun k _ hk => ite_eq_right fun h => hk h.1
      · exact fun h => absurd (Finset.mem_univ _) h
    by_cases hj : j = i
    · subst hj
      have hl : S.net.head j (ω'.1 j 0) ≠ some j := by
        rw [hI.dirs]
        exact hloop j _
      have h2 : S.net.arr ω'.1 d j = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        refine count_eq_zero_of_singletons _ _ (hdle k) fun a ha => ?_
        exact hg.2 hact.1 k a ha
      rw [h1, h2, ite_eq_right hl, hwi, sub_zero]
    · obtain ⟨⟨u, hu, -⟩, -⟩ := hg
      have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩
      have hwu : ∀ k : ↥(Finset.univ.erase i), w k.1 = u k := by
        intro k
        change Net.ext0 i ((S.net.restrict (Finset.univ.erase i)).zL (restrictEnv (Finset.univ.erase i) ω') _) k.1 = u k
        rw [zL_eq_of_isLeast hu]
        unfold Net.ext0
        rw [dite_eq_left k.2]
      have hH := (LeastSolves_holds (S.net.restrict (Finset.univ.erase i)) (restrictEnv (Finset.univ.erase i) ω')
        (-(S.net.dest i (ω'.1 i 0))) u).2.2 hu
      have h3 := congrFun hH ⟨j, hmem⟩
      have h4 : dL (restrictEnv (Finset.univ.erase i) ω').2 u = fun k => d k.1 := by
        funext k
        simp only [hd, dL, dep, bit, Pi.sub_apply, Pi.zero_apply, restrictEnv, hwu k]
      have h5 := S.arr_restrict_of_zero i ω'.1 d hdi ⟨j, hmem⟩
      have h6 : (S.net.restrict (Finset.univ.erase i)).arr (restrictEnv (Finset.univ.erase i) ω').1 (fun k => d k.1) ⟨j, hmem⟩
          = S.net.arr ω'.1 d j := h5
      simp only [Net.H, Pi.sub_apply, Pi.neg_apply, h4, h6] at h3
      have h7 : S.net.dest i (ω'.1 i 0) ⟨j, hmem⟩
          = if S.net.head i (ω'.1 i 0) = some j then 1 else 0 := rfl
      rw [h7, ← hwu ⟨j, hmem⟩] at h3
      change w j - S.net.arr ω'.1 d j = _ at h3
      rw [h1]
      omega
  refine ⟨R', B', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j t
    change ω'.1 j (dL ω'.2 (S.net.backward i ω') j + (-(Pi.single i 1 : S.V → ℤ) j + t)) = _
    rw [hI.dirs, ← hw, ← hd, ← he, hR]
    exact congrArg (ω.1 j) (by ring)
  · intro j t ht
    have : w j ≤ 0 := hw0 j
    rw [hbit, ite_eq_right fun h => by omega, hI.bits j _ (by omega), hB]
    exact congrArg (ω.2 j) (by ring)
  · intro j
    have h1 := hI.zero j
    have h2 : d j = w j - (if ω'.2 j (w j) then 1 else 0) + (if ω'.2 j 0 then 1 else 0) := by
      simp only [hd, dL, dep, bit, Pi.sub_apply, Pi.zero_apply]
      ring
    rw [hR, hB]
    by_cases hj : j = i
    · subst hj
      rw [hzi, hei, hdi]
      rw [hact.1] at h1
      simp only [hwi, Bool.false_eq_true, ite_false, ite_true] at h1 ⊢
      omega
    · rw [hzj j hj, hej j hj]
      omega
  · intro j
    have h1 : S.net.arr ω.1 (fun k => -(R' k : ℤ)) j
        = S.net.arr ω.1 (fun k => -(R k : ℤ)) j + S.net.arr ω'.1 (fun k => d k - e k) j := by
      unfold Net.arr
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => hcnt k _
    rw [h1, harr, hB, hI.arrv]
    ring
  · intro j hj
    have hji : j ≠ i := fun h => hj (h ▸ List.mem_cons_self)
    have hjd : j ∉ done := fun h => hj (List.mem_cons_of_mem _ h)
    have hwj : w j ≤ 0 := hw0 j
    rw [hzj j hji]
    rcases hwj.eq_or_lt with h | h
    · rw [h, hI.idle j hjd]
      exact congrArg (ω.2 j) (by rw [hB, h, sub_zero])
    · rw [hI.bits j _ h]
      exact congrArg (ω.2 j) (by rw [hB]; ring)
  · have h1 : S.revMarks mark ω R' = S.revMarks mark ω R
        - ∑ k, ∑ a ∈ mark k, ArwStacks.count (ω'.1 k) {a} (d k - e k) := by
      unfold Sys.revMarks
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hcnt]
      ring
    have h2 : ∑ k, ∑ a ∈ mark k, ArwStacks.count (ω'.1 k) {a} (d k - e k)
        = Net.marked mark ω' w - (if ω'.1 i 0 ∈ mark i then 1 else 0) := by
      unfold Net.marked outCount
      rw [← hd]
      simp only [hsplit, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp only [true_and, Set.mem_singleton_iff, Finset.sum_ite_eq]
      · exact fun k _ hk => Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hk h.1
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [h1, h2, hI.marks]
    ring

/-- The whole list. -/
private lemma reached_run (S : Sys) (mark : ∀ i, Finset (S.A i)) {ω : Env S.A}
    (hloop : ∀ i k, S.net.head i (ω.1 i k) ≠ some i) (h : S.V → ℕ) :
    ∀ (C : List S.V) (bs : List Bool) (ω' : Env S.A) (c : ℤ) (done : List S.V) (R B : S.V → ℕ),
      Reached S mark ω ω' c done R B → Good S h C ω' → bs.length = C.length →
      ∃ R' B' : S.V → ℕ, Reached S mark ω (S.revRun mark C bs ω').1
        (c + (S.revRun mark C bs ω').2) (C.reverse ++ done) R' B' := by
  intro C
  induction C with
  | nil =>
    intro bs ω' c done R B hI _ hl
    obtain rfl : bs = [] := List.length_eq_zero_iff.1 hl
    refine ⟨R, B, ?_⟩
    simpa [Sys.revRun] using hI
  | cons i C ih =>
    intro bs ω' c done R B hI hg hl
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      obtain ⟨R1, B1, h1⟩ := reached_step S mark hloop hI hg.1 b
      obtain ⟨R2, B2, h2⟩ := ih bs _ _ _ R1 B1 h1 (hg.2 b) (by simpa using hl)
      refine ⟨R2, B2, ?_⟩
      simp only [Sys.revRun]
      rw [List.reverse_cons, List.append_assoc, ← add_assoc]
      exact h2

/-- The identities of the reverse procedure (l.486-491). -/
theorem telescope_of (un : UndoAll) : Telescope := by
  intro S mark _ h γ
  filter_upwards [ae_good un (S := S) h γ.reverse, ae_no_loop S] with ω hω hloop
  intro c x y
  have hlen : (List.ofFn c).reverse.length = γ.reverse.length := by simp
  obtain ⟨R, B, hI⟩ := reached_run S mark hloop h γ.reverse (List.ofFn c).reverse ω 0 [] 0 0
    (reached_start S mark ω) hω hlen
  rw [zero_add, List.reverse_reverse, List.append_nil] at hI
  change Reached S mark ω x.1 x.2 γ R B at hI
  have hrun := Good.run mark (S := S) (h := h) [] γ.reverse (List.ofFn c).reverse ω
    (by rwa [List.append_nil]) hlen
  have hend : GoodEnd S h x.1 := hrun.1
  have hc0 : 0 ≤ x.2 := hrun.2
  have hex := hend.backExits_nonneg mark
  obtain ⟨y', hy', hy0⟩ := hend
  have hyy : y = y' := zL_eq_of_isLeast hy'
  rw [← hyy] at hy' hy0
  have hH := (LeastSolves_holds S.net x.1 (-(S.int h)) y).2.2 hy'
  set f := dL x.1.2 y with hf
  have hfle : ∀ j, f j ≤ 0 := fun j => dL_le_zero _ (hy0 j)
  set r : S.V → ℕ := fun j => R j + (-(f j)).toNat with hr
  set a : S.V → ℕ := fun j => B j + (-(y j)).toNat with ha
  have hrj : ∀ j, (r j : ℤ) = R j - f j := by
    intro j
    have := hfle j
    simp only [hr]
    omega
  have haj : ∀ j, (a j : ℤ) = B j - y j := by
    intro j
    have : y j ≤ 0 := hy0 j
    simp only [ha]
    omega
  have hcnt : ∀ k (T : Set (S.A k)), ArwStacks.count (ω.1 k) T (-(r k : ℤ))
      = ArwStacks.count (ω.1 k) T (-(R k : ℤ)) + ArwStacks.count (x.1.1 k) T (f k) := by
    intro k T
    rw [show -(r k : ℤ) = -(R k : ℤ) + f k by rw [hrj]; ring]
    exact count_shift (hI.dirs k) T _
  refine ⟨r, a, fun j => ?_, fun j => ?_, fun j hj => ?_, ?_⟩
  · have h1 : S.net.arr ω.1 (fun k => -(r k : ℤ)) j
        = S.net.arr ω.1 (fun k => -(R k : ℤ)) j + S.net.arr x.1.1 f j := by
      unfold Net.arr
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => hcnt k _
    have h2 := congrFun hH j
    simp only [Net.H, Pi.sub_apply, Pi.neg_apply, ← hf] at h2
    have h3 : S.int h j = (h j : ℤ) := rfl
    have h4 := hI.arrv j
    rw [haj, h1]
    omega
  · have h1 := hI.zero j
    have h2 : f j = y j - (if x.1.2 j (y j) then 1 else 0) + (if x.1.2 j 0 then 1 else 0) := by
      simp only [hf, dL, dep, bit, Pi.sub_apply, Pi.zero_apply]
      ring
    rw [hrj, haj]
    omega
  · have hyj : y j ≤ 0 := hy0 j
    rcases hyj.eq_or_lt with h0 | h0
    · rw [h0, hI.idle j hj]
      exact congrArg (ω.2 j) (by rw [haj, h0, sub_zero])
    · rw [hI.bits j _ h0]
      exact congrArg (ω.2 j) (by rw [haj]; ring)
  · have h1 : S.revMarks mark ω r = S.revMarks mark ω R + S.backExits mark h x.1 := by
      have e : S.backExits mark h x.1
          = -(∑ k, ∑ b ∈ mark k, ArwStacks.count (x.1.1 k) {b} (f k)) := rfl
      rw [e]
      unfold Sys.revMarks
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hcnt]
      ring
    have h2 : S.revTotal mark h γ c ω = (x.2 + S.backExits mark h x.1).toNat := rfl
    rw [h1, ← hI.marks, h2, Int.toNat_of_nonneg (add_nonneg hc0 hex)]

/-- P1: the mass formula and the identities along a list (l.480-505). -/
theorem pP1_holds : pP1 := fun _ rest _ un => ⟨revMass_of rest un, telescope_of un⟩

end ArwLower
