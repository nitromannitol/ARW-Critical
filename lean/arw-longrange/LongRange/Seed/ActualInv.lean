/-
A legal list of topplings follows the exploration: after each processed vertex the stacks stand
where the exploration says.
-/
import LongRange.Seed.ActualStep

set_option autoImplicit false

open ArwMonotonicity ArwDensity
open ArwLongrange.StageB.BoxLegal (departures_ofSteps)

namespace ArwLongrange.StageB.Actual

variable {d : ℕ}

/-- The exploration of the stacks `ins`: it reads the gap representation. -/
noncomputable def pstep (a : Site d → Bool) (ins : Site d → ℕ → Step d) : State d → State d :=
  vstep a (fun x => gapBit (ins x)) fun x j i => gapDir (ins x) (j + i)

structure Inv (a : Site d → Bool) (ins : Site d → ℕ → Step d) (S : State d)
    (l : List (Site d)) : Prop where
  leg : TLegal (fun _ => 1) (ofSteps ins) (seedInit a) l
  state : ∀ y, (mrun (ofSteps ins) (seedInit a) l).1 y
      = if wait S y = 0 then (if bit a S y then none else some 0)
        else some (wait S y + (bit a S y).toNat)
  dep : ∀ y, departures (ofSteps ins) y (l.count y) + (bit a S y).toNat = num a S y
  ptr : ∀ y, bit a S y = false →
      l.count y = gapStart (ins y) (departures (ofSteps ins) y (l.count y))
  arr : ∀ y, arrivals (ofSteps ins) l y + (if y = 0 then 1 else 0) = vis S y + wait S y
  jc : jumpCount ins l + 1 = size S
  root : Rooted S

lemma inv_start (a : Site d → Bool) (ins : Site d → ℕ → Step d) : Inv a ins start [] := by
  have hw : ∀ y : Site d, wait (start : State d) y = if y = 0 then 1 else 0 := fun y => by
    simp [wait, start, eq_comm]
  have hb : ∀ y : Site d, bit a (start : State d) y = bit0 a y := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Or.inl rfl⟩
  · intro k hk; simp at hk
  · intro y
    change seedInit a y = _
    rw [hw, hb]
    unfold seedInit bit0
    by_cases h : y = 0 <;> simp [h]
  · intro y; simp [departures, num, bit, found, start]
  · intro y _; simp [departures, gapStart]
  · intro y; rw [hw]; simp [arrivals, vis, start]
  · simp [jumpCount, size, start]

lemma head_old (a : Site d → Bool) (done : List (Visit d)) (w : List (Fin 2)) (x : Site d)
    (rest : List (List (Fin 2) × Site d)) (n : Site d → ℕ)
    (h : Rooted ((done, (w, x) :: rest), n)) :
    oldBit a ((done, (w, x) :: rest), n) w x = bit a ((done, (w, x) :: rest), n) x ∧
      idx a ((done, (w, x) :: rest), n) w x = num a ((done, (w, x) :: rest), n) x := by
  set S : State d := ((done, (w, x) :: rest), n) with hS
  have ho : oldBit a S w x = bit a S x := by
    unfold oldBit bit
    cases hf : found S x with
    | some v => rfl
    | none =>
      change (if w = [] then false else a x) = bit0 a x
      rcases h with h | ⟨⟨v, hv, hv0⟩, hq⟩
      · simp only [hS, Prod.mk.injEq, List.cons.injEq] at h
        obtain ⟨-, ⟨hw, hx⟩, -⟩ := h
        simp [bit0, hw, hx]
      · have hw : w ≠ [] := hq (w, x) List.mem_cons_self
        have hx : x ≠ 0 := by
          intro hx
          have := List.find?_eq_none.1 hf v hv
          simp [hv0, hx] at this
        simp [bit0, hw, hx]
  refine ⟨ho, ?_⟩
  unfold idx num
  rw [ho]
  unfold bit
  cases found S x <;> rfl

lemma inv_step (a : Site d → Bool) (ins : Site d → ℕ → Step d)
    (hf : ∀ x, {j | ins x j ≠ none}.Infinite) (S : State d) (l : List (Site d))
    (I : Inv a ins S l) : ∃ t, Inv a ins (pstep a ins S) (l ++ t) := by
  obtain ⟨⟨done, queue⟩, n⟩ := S
  rcases queue with - | ⟨⟨w, x⟩, rest⟩
  · exact ⟨[], by rw [List.append_nil]; exact I⟩
  set S : State d := ((done, (w, x) :: rest), n) with hS
  obtain ⟨ho, hk⟩ := head_old a done w x rest n I.root
  set β := bit a S x with hβ
  set k := num a S x with hkd
  set new := gapBit (ins x) k with hnw
  set D := departures (ofSteps ins) x (l.count x) with hD
  set c := 1 + β.toNat - new.toNat with hc
  have hkD : D + β.toNat = k := I.dep x
  have hq1 : ∀ y, wait S y = rest.countP (fun p => decide (p.2 = y)) + if y = x then 1 else 0 := by
    intro y
    simp [wait, hS, List.countP_cons, eq_comm]
  have hqx : 1 ≤ wait S x := by rw [hq1, ite_eq_left rfl]; omega
  have hst : (mrun (ofSteps ins) (seedInit a) l).1 x = some (wait S x + β.toNat) := by
    rw [I.state, ite_eq_right (by omega)]
  have hnew1 := Bool.toNat_le new
  obtain ⟨t, g, leg, hz, ghit, gc, gst, gx, gdep, gptr⟩ :=
    topple_vertex a ins hf l x (wait S x) D c β new hqx I.leg hst hD.symm (I.ptr x)
      (by rw [hkD]) (by omega)
  refine ⟨t, ?_⟩
  set K : List (List (Fin 2) × Site d) :=
    kids (fun x j i => gapDir (ins x) (j + i)) w x β new k with hK
  have hS' : pstep a ins S
      = ((⟨w, x, new⟩ :: done, rest ++ K), Function.update n x (k + 1)) := by
    rw [hS]
    simp only [pstep, vstep]
    rw [← hS, ho, hk]
  have hgK : ∀ y, g y = K.countP fun p => decide (p.2 = y) := by
    intro y
    rw [gc w y, hK, kids, ← hc]
    have : k - β.toNat = D := by omega
    rw [this]
  set S' := pstep a ins S with hS'd
  have hfound : ∀ y, found S' y = if y = x then some ⟨w, x, new⟩ else found S y := by
    intro y
    rw [hS', found, found, hS]
    change List.find? _ (⟨w, x, new⟩ :: done) = _
    by_cases h : y = x
    · simp [h]
    · simp [h, Ne.symm h]
  have hbit : ∀ y, bit a S' y = if y = x then new else bit a S y := by
    intro y
    unfold bit
    rw [hfound]
    split <;> rfl
  have hnum : ∀ y, num a S' y = if y = x then k + 1 else num a S y := by
    intro y
    unfold num
    rw [hfound, hS']
    by_cases h : y = x
    · simp [h]
    · simp [h, hS]
  have hwait : ∀ y, wait S' y + (if y = x then 1 else 0) = wait S y + g y := by
    intro y
    rw [hq1, hgK, hS']
    change (rest ++ K).countP _ + _ = _
    rw [List.countP_append]
    omega
  have hvis : ∀ y, vis S' y = vis S y + if y = x then 1 else 0 := by
    intro y
    rw [hS', vis, vis, hS]
    change (⟨w, x, new⟩ :: done : List (Visit d)).countP _ = _
    simp [List.countP_cons, eq_comm]
  have hcount : ∀ y, y ≠ x → (l ++ t).count y = l.count y := by
    intro y hy
    rw [List.count_append, List.count_eq_zero.2 fun h => hy (hz y h), Nat.add_zero]
  refine ⟨leg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    have hw := hwait y
    rw [hbit]
    by_cases h : y = x
    · subst h
      rw [ite_eq_left rfl] at hw ⊢
      rw [gx]
      have : wait S y - 1 + g y = wait S' y := by omega
      rw [this]
    · rw [ite_eq_right h, Nat.add_zero] at hw
      rw [ite_eq_right h, gst y h, I.state]
      cases hg : g y with
      | zero => rw [hg, Nat.add_zero] at hw; rw [hw]; rfl
      | succ m =>
        have iter : ∀ (o : Option ℕ) (m : ℕ),
            arrive^[m + 1] o = some (ArwMonotonicity.count o + (m + 1)) := by
          intro o m
          induction m with
          | zero => cases o <;> simp [arrive, ArwMonotonicity.count]
          | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl
        rw [iter, hw, hg, ite_eq_right (show wait S y + (m + 1) ≠ 0 by omega)]
        refine congrArg some ?_
        by_cases h0 : wait S y = 0
        · rw [ite_eq_left h0, h0]
          cases bit a S y <;> simp [ArwMonotonicity.count, Nat.add_comm]
        · rw [ite_eq_right h0]
          change wait S y + _ + (m + 1) = _
          omega
  · intro y
    rw [hbit, hnum]
    by_cases h : y = x
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, gdep]
      omega
    · rw [ite_eq_right h, ite_eq_right h, hcount y h]
      exact I.dep y
  · intro y hy
    rw [hbit] at hy
    by_cases h : y = x
    · subst h
      rw [ite_eq_left rfl] at hy
      rw [gdep]; exact gptr hy
    · rw [ite_eq_right h] at hy
      rw [hcount y h]; exact I.ptr y hy
  · intro y
    have harr : arrivals (ofSteps ins) (l ++ t) y = arrivals (ofSteps ins) l y + g y := by
      have ht : t = List.replicate t.length x := List.eq_replicate_iff.2 ⟨rfl, hz⟩
      rw [ghit, ← arrivals_replicate, ← ht]
    have := I.arr y
    have := hwait y
    rw [harr, hvis]
    omega
  · have hU : (l ++ t).toFinset ⊆ insert x l.toFinset := by
      intro z h
      rw [List.mem_toFinset, List.mem_append] at h
      rcases h with h | h
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 h)
      · rw [hz z h]; exact Finset.mem_insert_self _ _
    have hsum : jumpCount ins (l ++ t) = jumpCount ins l + c := by
      rw [jumpCount_eq_sum a ins _ _ hU,
        jumpCount_eq_sum a ins l _ (Finset.subset_insert x l.toFinset)]
      have : ∀ z ∈ insert x l.toFinset, departures (ofSteps ins) z ((l ++ t).count z)
          = departures (ofSteps ins) z (l.count z) + if z = x then c else 0 := by
        intro z _
        by_cases h : z = x
        · subst h
          rw [ite_eq_left rfl, gdep]
        · rw [ite_eq_right h, hcount z h, Nat.add_zero]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    have hKc : K.length = c := by simp [hK, kids, hc]
    have hsize : size S' = size S + c := by
      rw [hS', size, size, hS]
      change (done.length + 1) + (rest ++ K).length = done.length + (rest.length + 1) + c
      rw [List.length_append, hKc]
      omega
    have := I.jc
    rw [hsum, hsize]
    omega
  · rw [hS']
    refine Or.inr ⟨?_, fun p hp => ?_⟩
    · rcases I.root with h | ⟨⟨v, hv, hv0⟩, -⟩
      · change ((done, (w, x) :: rest) : Exploration d) = _ at h
        simp only [Prod.mk.injEq, List.cons.injEq] at h
        obtain ⟨-, ⟨-, hx⟩, -⟩ := h
        exact ⟨_, List.mem_cons_self, hx⟩
      · exact ⟨v, List.mem_cons_of_mem _ hv, hv0⟩
    · rcases List.mem_append.1 hp with hp | hp
      · rcases I.root with h | ⟨-, hq⟩
        · change ((done, (w, x) :: rest) : Exploration d) = _ at h
          simp only [Prod.mk.injEq, List.cons.injEq] at h
          rw [h.2.2] at hp
          simp at hp
        · exact hq p (List.mem_cons_of_mem _ hp)
      · simp only [hK, kids, List.mem_map] at hp
        obtain ⟨i, -, rfl⟩ := hp
        simp

end ArwLongrange.StageB.Actual
