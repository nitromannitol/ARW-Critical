/-
The number of runs of high faces on the left of the arc: a closed left run whose right runs are closed and
inside it gives a circulation with the sign of `A`.
-/
import FinalRotors.J2e
import FinalRotors.J2f

namespace FinalRotors.J2fRuns

open AlignedRotor AlignedRotor.Circuit FinalRotors.J2W FinalRotors.J2e

/-! ### Sorted lists and chains -/

lemma sorted_filter {α : Type*} (f : α → ℕ) (j : ℕ) :
    ∀ l : List α, (l.Pairwise fun u v => f u ≤ f v) →
      l.filter (fun u => decide (f u ≤ j)) = l.take (l.filter fun u => decide (f u ≤ j)).length := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    rw [List.pairwise_cons] at h
    by_cases c : f a ≤ j
    · rw [List.filter_cons_of_pos (by simpa using c), List.length_cons, List.take_succ_cons, ← ih h.2]
    · have e : (a :: l).filter (fun u => decide (f u ≤ j)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · simpa using c
        · have := h.1 u hu
          simp only [decide_eq_true_eq]; omega
      rw [e]; rfl

lemma sorted_lt {α : Type*} (f : α → ℕ) (j : ℕ) (l : List α) (h : l.Pairwise fun u v => f u ≤ f v)
    (m : ℕ) (hm : m < l.length) : m < (l.filter fun u => decide (f u ≤ j)).length ↔ f l[m] ≤ j := by
  have e := sorted_filter f j l h
  constructor
  · intro c
    have x : (l.filter fun u => decide (f u ≤ j))[m] = l[m] := by
      rw [List.getElem_of_eq e c, List.getElem_take]
    have := List.getElem_mem c
    rw [x] at this
    simpa using (List.mem_filter.1 this).2
  · intro c
    by_contra d
    have hsplit := List.take_append_drop (l.filter fun u => decide (f u ≤ j)).length l
    have mem : l[m] ∈ l.filter fun u => decide (f u ≤ j) :=
      List.mem_filter.2 ⟨List.getElem_mem hm, by simpa using c⟩
    set F := l.filter fun u => decide (f u ≤ j) with hF
    have dis : (l.drop F.length).filter (fun u => decide (f u ≤ j)) = [] := by
      have a : F = (l.take F.length).filter (fun u => decide (f u ≤ j))
          ++ (l.drop F.length).filter (fun u => decide (f u ≤ j)) := by
        rw [← List.filter_append, hsplit]
      have b : (l.take F.length).filter (fun u => decide (f u ≤ j)) = F := by
        rw [← e, hF, List.filter_filter]
        simp
      rw [b] at a
      exact List.self_eq_append_right.1 a
    have : l[m] ∈ l.drop F.length := by
      rw [List.mem_iff_getElem]
      refine ⟨m - F.length, by rw [List.length_drop]; omega, ?_⟩
      rw [List.getElem_drop]
      simp only [show F.length + (m - F.length) = m by omega]
    have := List.filter_eq_nil_iff.1 dis _ this
    exact this (by simpa using c)

lemma Alt_last {l : List (Bool × Bool)} {x y : Bool} (h : Alt x l y) :
    y = if h : l.length = 0 then x else (l[l.length - 1]'(by omega)).2 := by
  induction l generalizing x with
  | nil => exact h.symm
  | cons p l ih =>
    have := ih h.2.2
    cases l with
    | nil => simpa using this
    | cons p' l => simpa using this

/-! ### The expanded list on one side -/

/-- The number of switches at the sites up to `j`. -/
def cnt (X : DiskData) (H : Z2 → ℤ) (t : ℤ) (s : Bool) (j : ℕ) : ℕ :=
  ((switches X H t s).filter fun u => decide (u.1 ≤ j)).length

/-- The indicator after the first `N` switches. -/
def state (X : DiskData) (H : Z2 → ℤ) (t : ℤ) (s : Bool) (N : ℕ) : Bool :=
  if N = 0 then E X H t s 0 else aft X H t s (sw X H t s (N - 1))

variable {X : DiskData} {H : Z2 → ℤ} {t : ℤ} {s : Bool}

lemma cnt_le (j : ℕ) : cnt X H t s j ≤ (switches X H t s).length := List.length_filter_le _ _

lemma lt_cnt {j m : ℕ} (hm : m < (switches X H t s).length) :
    m < cnt X H t s j ↔ (sw X H t s m).1 ≤ j := by
  rw [sw_getElem hm]
  exact sorted_lt Prod.fst j _ (switches_sorted X H t s) m hm

lemma cnt_mono {i j : ℕ} (h : i ≤ j) : cnt X H t s i ≤ cnt X H t s j := by
  unfold cnt
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  refine List.countP_mono_left fun u _ c => ?_
  simp only [decide_eq_true_eq] at c ⊢
  omega

lemma prefix_alt (G : X.Good) {k : ℕ} (hk : k ≤ X.n - 1) :
    Alt (E X H t s 0) (((switches X H t s).filter fun u => decide (u.1 ≤ k)).map
      fun u => (bef X H t s u, aft X H t s u)) (E X H t s k) := by
  set f : ℕ → List (ℕ × Fin 4) := fun j => ((sectorDirs s (X.d (j - 1)) (X.d j)).filter fun k =>
    decide (t < H (Loop.face (X.c j) k)) != decide (t < H (Loop.face (X.c j) (k - 1)))).map fun k => (j, k)
    with hf
  have site : ∀ j, ∀ u ∈ f j, u.1 = j := by
    intro j u hu
    obtain ⟨_, _, e⟩ := List.mem_map.1 hu
    rw [← e]
  have pre : (switches X H t s).filter (fun u => decide (u.1 ≤ k)) = (List.range' 1 k).flatMap f := by
    have sp : List.range' 1 (X.n - 1) = List.range' 1 k ++ List.range' (1 + k) (X.n - 1 - k) := by
      rw [List.range'_append_1]; congr 1; omega
    show ((List.range' 1 (X.n - 1)).flatMap f).filter _ = _
    rw [sp, List.flatMap_append, List.filter_append]
    have a : ((List.range' 1 k).flatMap f).filter (fun u => decide (u.1 ≤ k)) = (List.range' 1 k).flatMap f := by
      rw [List.filter_eq_self]
      intro u hu
      obtain ⟨j, hj, hu⟩ := List.mem_flatMap.1 hu
      have := List.mem_range'_1.1 hj
      rw [decide_eq_true_eq, site j u hu]; omega
    have b : ((List.range' (1 + k) (X.n - 1 - k)).flatMap f).filter (fun u => decide (u.1 ≤ k)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro u hu
      obtain ⟨j, hj, hu⟩ := List.mem_flatMap.1 hu
      have := List.mem_range'_1.1 hj
      rw [decide_eq_true_eq, site j u hu]; omega
    rw [a, b, List.append_nil]
  have m : ∀ j, (f j).map (fun u => (bef X H t s u, aft X H t s u))
      = ((sectorDirs s (X.d (j - 1)) (X.d j)).map fun k => (bef X H t s (j, k), aft X H t s (j, k))).filter
          fun p => p.1 != p.2 := by
    intro j
    rw [hf]
    dsimp only
    rw [List.map_map, List.filter_map]
    refine congrArg _ (List.filter_congr fun k _ => ?_)
    cases s <;> simp [Function.comp, bef, aft, bne_comm]
  rw [pre, List.map_flatMap]
  simp only [m]
  clear pre
  induction k with
  | zero => exact rfl
  | succ k ih =>
    rw [List.range'_1_concat, List.flatMap_append, List.flatMap_singleton]
    refine (ih (by omega)).append ?_
    have h := sector_alt G H t s (j := 1 + k) (by omega) (by omega)
    rwa [show 1 + k - 1 = k by omega, show 1 + k = k + 1 by omega] at h ⊢

lemma E_state (G : X.Good) {j : ℕ} (hj : j < X.n) : E X H t s j = state X H t s (cnt X H t s j) := by
  have h := Alt_last (prefix_alt (H := H) (t := t) (s := s) G (k := j) (by omega))
  rw [h]
  unfold state
  simp only [List.length_map]
  by_cases c : cnt X H t s j = 0
  · rw [if_pos c, dif_pos (show (List.filter _ _).length = 0 from c)]
  · rw [if_neg c, dif_neg (show ¬ (List.filter _ _).length = 0 from c), List.getElem_map]
    have lt : cnt X H t s j - 1 < (switches X H t s).length := by
      have := cnt_le (X := X) (H := H) (t := t) (s := s) j
      omega
    have e := sorted_filter Prod.fst j _ (switches_sorted X H t s)
    rw [sw_getElem lt]
    refine congrArg (fun u => aft X H t s u) ?_
    rw [List.getElem_of_eq e, List.getElem_take]
    rfl

/-! ### Runs of high edges -/

/-- The edge `j` belongs to the run of high edges that starts at `a`. -/
def Mem (X : DiskData) (H : Z2 → ℤ) (t : ℤ) (s : Bool) (a j : ℕ) : Prop :=
  a ≤ j ∧ j < X.n ∧ ∀ i, a ≤ i → i ≤ j → E X H t s i = true

open Classical in
noncomputable def starts (X : DiskData) (H : Z2 → ℤ) (t : ℤ) (s : Bool) : Finset ℕ :=
  (Finset.range X.n).filter fun a => E X H t s a = true ∧ (a = 0 ∨ E X H t s (a - 1) = false)

lemma mem_starts {a : ℕ} : a ∈ starts X H t s ↔
    a < X.n ∧ E X H t s a = true ∧ (a = 0 ∨ E X H t s (a - 1) = false) := by
  classical
  unfold starts
  rw [Finset.mem_filter, Finset.mem_range]

lemma start_unique {a a' j : ℕ} (ha : a ∈ starts X H t s) (ha' : a' ∈ starts X H t s)
    (h : Mem X H t s a j) (h' : Mem X H t s a' j) : a = a' := by
  have key : ∀ a a' : ℕ, a' ∈ starts X H t s → Mem X H t s a j → Mem X H t s a' j → ¬ a < a' := by
    intro a a' ha' h h' lt
    have h1 := h'.1
    rcases (mem_starts.1 ha').2.2 with z | z
    · omega
    · have := h.2.2 (a' - 1) (by omega) (by omega)
      rw [z] at this
      exact Bool.false_ne_true this
  rcases lt_trichotomy a a' with c | c | c
  · exact absurd c (key a a' ha' h h')
  · exact c
  · exact absurd c (key a' a ha h' h)

lemma mem_self {a : ℕ} (ha : a ∈ starts X H t s) : Mem X H t s a a := by
  obtain ⟨h1, h2, -⟩ := mem_starts.1 ha
  refine ⟨le_rfl, h1, fun i i1 i2 => ?_⟩
  rw [show i = a by omega]; exact h2

/-- The interval `N` is closed: it starts and ends at switches that are joined. -/
def ClosedI {X : DiskData} {H : Z2 → ℤ} {t : ℤ} (P : Pairing X H t) (s : Bool) (N : ℕ) : Prop :=
  1 ≤ N ∧ P.mate s (N - 1) = some N

def ClosedRun {X : DiskData} {H : Z2 → ℤ} {t : ℤ} (P : Pairing X H t) (s : Bool) (a : ℕ) : Prop :=
  ∀ j, Mem X H t s a j → ClosedI P s (cnt X H t s j)

/-- A closed interval that contains a high edge starts with an increase. -/
lemma isUp_high {P : Pairing X H t} (G : X.Good) {j : ℕ} (hj : j < X.n) (hE : E X H t s j = true)
    (cl : ClosedI P s (cnt X H t s j)) : isUp X H t s (cnt X H t s j - 1) = true := by
  have r := P.range s _ _ cl.2
  have N1 := cl.1
  rw [E_state G hj] at hE
  unfold state at hE
  rw [if_neg (by omega)] at hE
  rw [isUp_eq_aft r.1]; exact hE

/-! ### Fields of steps -/

def stepF (x : Z2) (d : Fin 4) : Fin 2 → Z2 → ℤ := fun i y => if edgeOf x d = (y, i) then sg d else 0

def dv (F : Fin 2 → Z2 → ℤ) (v : Z2) : ℤ := ∑ k : Fin 4, flowZ F v k

lemma dv_add (F F' : Fin 2 → Z2 → ℤ) (v : Z2) : dv (F + F') v = dv F v + dv F' v := by
  unfold dv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [flowZ_eq, flowZ_eq, flowZ_eq, Pi.add_apply, Pi.add_apply, mul_add]

lemma dv_zero (v : Z2) : dv 0 v = 0 := by
  unfold dv
  exact Finset.sum_eq_zero fun k _ => by rw [flowZ_eq, Pi.zero_apply, Pi.zero_apply, mul_zero]

lemma dv_neg (F : Fin 2 → Z2 → ℤ) (v : Z2) : dv (-F) v = -dv F v := by
  have h := dv_add F (-F) v
  rw [add_neg_cancel, dv_zero] at h
  omega

lemma dv_sum {ι : Type*} (S : Finset ι) (F : ι → Fin 2 → Z2 → ℤ) (v : Z2) :
    dv (∑ q ∈ S, F q) v = ∑ q ∈ S, dv (F q) v := by
  classical
  induction S using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, dv_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dv_add, ih]

lemma dv_step (x : Z2) (d : Fin 4) (v : Z2) :
    dv (stepF x d) v = (if v = x then 1 else 0) - (if v = x + step d then 1 else 0) := by
  have term : ∀ k, flowZ (stepF x d) v k =
      (if k = d then (if v = x then 1 else 0) else 0) - (if k = d + 2 then (if v = x + step d then 1 else 0) else 0) := by
    intro k
    rw [flowZ_eq]
    have iff : edgeOf x d = edgeOf v k ↔ (v = x ∧ k = d) ∨ (v = x + step d ∧ k = d + 2) := by
      constructor
      · intro h
        rcases FinalRotors.edgeOf_eq h with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨a.symm, b.symm⟩
        · exact Or.inr ⟨a, b⟩
      · rintro (⟨a, b⟩ | ⟨a, b⟩)
        · rw [a, b]
        · rw [a, b, FinalRotors.edgeOf_rev]
    have ne : d + 2 ≠ d := (by decide : ∀ a : Fin 4, a + 2 ≠ a) d
    unfold stepF
    rw [show ((edgeOf v k).1, (edgeOf v k).2) = edgeOf v k from rfl]
    by_cases h : edgeOf x d = edgeOf v k
    · rw [if_pos h]
      rcases iff.1 h with ⟨a, b⟩ | ⟨a, b⟩
      · rw [b, sg_mul_self, if_pos rfl, if_pos a, if_neg (Ne.symm ne), sub_zero]
      · rw [b, sg_add_two, neg_mul, sg_mul_self, if_neg ne, if_pos rfl, if_pos a, zero_sub]
    · rw [if_neg h, mul_zero]
      have h1 : (if k = d then (if v = x then (1 : ℤ) else 0) else 0) = 0 := by
        split_ifs with c1 c2
        · exact absurd (iff.2 (Or.inl ⟨c2, c1⟩)) h
        all_goals rfl
      have h2 : (if k = d + 2 then (if v = x + step d then (1 : ℤ) else 0) else 0) = 0 := by
        split_ifs with c1 c2
        · exact absurd (iff.2 (Or.inr ⟨c2, c1⟩)) h
        all_goals rfl
      rw [h1, h2, sub_zero]
  unfold dv
  simp only [term, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

def pathF (γ : Walk) : Fin 2 → Z2 → ℤ := ∑ m ∈ Finset.range γ.len, stepF (γ.w m) (γ.e m)

def arcF (X : DiskData) (J : Finset ℕ) : Fin 2 → Z2 → ℤ := ∑ j ∈ J, stepF (X.c j) (X.d j)

lemma dv_path {a b : ℕ} {γ : Walk} (hc : IsChord X H t s a b γ) (v : Z2) :
    dv (pathF γ) v = (if v = γ.w 0 then 1 else 0) - (if v = γ.w γ.len then 1 else 0) := by
  unfold pathF
  rw [dv_sum]
  have : ∀ m ∈ Finset.range γ.len, dv (stepF (γ.w m) (γ.e m)) v
      = (if v = γ.w m then (1 : ℤ) else 0) - (if v = γ.w (m + 1) then 1 else 0) := by
    intro m hm
    rw [dv_step, ← (hc.step m (Finset.mem_range.1 hm)).1]
  rw [Finset.sum_congr rfl this]
  exact Finset.sum_range_sub' (fun m => if v = γ.w m then (1 : ℤ) else 0) γ.len

lemma dv_arc (G : X.Good) {u u' : ℕ} (h : u ≤ u') (h' : u' ≤ X.n) (v : Z2) :
    dv (arcF X (Finset.Ico u u')) v = (if v = X.c u then 1 else 0) - (if v = X.c u' then 1 else 0) := by
  unfold arcF
  rw [dv_sum]
  have : ∀ j ∈ Finset.Ico u u', dv (stepF (X.c j) (X.d j)) v
      = (if v = X.c j then (1 : ℤ) else 0) - (if v = X.c (j + 1) then 1 else 0) := by
    intro j hj
    have := Finset.mem_Ico.1 hj
    rw [dv_step, ← G.next j (by omega)]
  rw [Finset.sum_congr rfl this]
  have := Finset.sum_Ico_sub (fun j => -(if v = X.c j then (1 : ℤ) else 0)) h
  simp only [neg_sub_neg] at this
  exact this

lemma field_apply {ι : Type*} (S : Finset ι) (F : ι → Fin 2 → Z2 → ℤ) (i : Fin 2) (x : Z2) :
    (∑ q ∈ S, F q) i x = ∑ q ∈ S, F q i x := by
  rw [Finset.sum_apply, Finset.sum_apply]

/-! ### The circulation of a closed left run -/

lemma circulation (hin : disk_inside) (G : X.Good) (st : IsStreamZ X H) (P : Pairing X H t) {a : ℕ}
    (ha : a ∈ starts X H t true) (cl : ClosedRun P true a)
    (hR : ∀ b ∈ starts X H t false, (∃ j, Mem X H t true a j ∧ Mem X H t false b j) →
      ClosedRun P false b ∧ ∀ j, Mem X H t false b j → Mem X H t true a j) : False := by
  classical
  have hn := G.two
  set K := (Finset.range X.n).filter (fun j => Mem X H t true a j) with hK
  set KR := K.filter (fun j => E X H t false j = true) with hKR
  have memK : ∀ j, j ∈ K ↔ Mem X H t true a j := by
    intro j
    rw [hK, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩
  set IT := K.image (cnt X H t true) with hIT
  set IF := KR.image (cnt X H t false) with hIF
  -- an edge with the same number of switches as a high edge lies in the same run
  have spread : ∀ (s : Bool) (b j j' : ℕ), Mem X H t s b j → j' < X.n → cnt X H t s j' = cnt X H t s j →
      b ≤ j' → Mem X H t s b j' := by
    intro s b j j' h hj' e hb
    refine ⟨hb, hj', fun i i1 i2 => ?_⟩
    by_cases c : i ≤ j
    · exact h.2.2 i i1 c
    have ic : cnt X H t s i = cnt X H t s j := by
      refine le_antisymm (e ▸ cnt_mono i2) (cnt_mono (by omega))
    rw [E_state G (by omega), ic, ← E_state G h.2.1]
    exact h.2.2 j h.1 le_rfl
  -- left and right: every interval of the run is closed
  have clT : ∀ N ∈ IT, ClosedI P true N := by
    intro N hN
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hN
    exact cl j ((memK j).1 hj)
  have rightRun : ∀ j ∈ KR, ∃ b ∈ starts X H t false, Mem X H t false b j := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
    have jn := ((memK j).1 hj1).2.1
    have : ∀ j < X.n, E X H t false j = true → ∃ b ∈ starts X H t false, Mem X H t false b j := by
      intro j
      induction j with
      | zero =>
        intro h0 e
        have s0 : 0 ∈ starts X H t false := mem_starts.2 ⟨h0, e, Or.inl rfl⟩
        exact ⟨0, s0, mem_self s0⟩
      | succ k ih =>
        intro h0 e
        cases c : E X H t false k with
        | false =>
          have sk : k + 1 ∈ starts X H t false := mem_starts.2 ⟨h0, e, Or.inr (by simpa using c)⟩
          exact ⟨k + 1, sk, mem_self sk⟩
        | true =>
          obtain ⟨b, hb, hm⟩ := ih (by omega) c
          refine ⟨b, hb, Nat.le_succ_of_le hm.1, h0, fun i i1 i2 => ?_⟩
          rcases Nat.of_le_succ i2 with i3 | i3
          · exact hm.2.2 i i1 i3
          · rw [i3]; exact e
    exact this j jn hj2
  have clF : ∀ N ∈ IF, ClosedI P false N := by
    intro N hN
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hN
    obtain ⟨b, hb, hm⟩ := rightRun j hj
    have hj1 := (memK j).1 (Finset.mem_filter.1 hj).1
    exact (hR b hb ⟨j, hj1, hm⟩).1 j hm
  -- the chord of a closed interval and its block of edges
  have block : ∀ (s : Bool) (N : ℕ), ClosedI P s N →
      N < (switches X H t s).length ∧ (sw X H t s (N - 1)).1 ≤ (sw X H t s N).1 ∧
      (sw X H t s N).1 ≤ X.n ∧
      (Finset.range X.n).filter (fun j => cnt X H t s j = N)
        = Finset.Ico (sw X H t s (N - 1)).1 (sw X H t s N).1 := by
    intro s N h
    have r := P.range s _ _ h.2
    have mono := sw_mono (X := X) (H := H) (t := t) (s := s) (Nat.sub_le N 1) r.2
    have top : (sw X H t s N).1 ≤ X.n - 1 := (switches_mem r.2).2.1
    refine ⟨r.2, mono, by omega, ?_⟩
    ext j
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have a1 := lt_cnt (X := X) (H := H) (t := t) (s := s) (j := j) r.1
    have a2 := lt_cnt (X := X) (H := H) (t := t) (s := s) (j := j) r.2
    have N1 := h.1
    constructor
    · rintro ⟨-, e⟩
      rw [e] at a1 a2
      exact ⟨a1.1 (by omega), by
        by_contra c
        exact lt_irrefl N (a2.2 (by omega))⟩
    · rintro ⟨b1, b2⟩
      have c1 := a1.2 b1
      have c2 : ¬ N < cnt X H t s j := fun c => by have := a2.1 c; omega
      exact ⟨by omega, by omega⟩
  -- which end departs
  have depT : ∀ N ∈ IT, departs X H t true N = true ∧ P.mate true N = some (N - 1) := by
    intro N hN
    have h := clT N hN
    have m := P.symm true _ _ h.2
    have r := P.range true _ _ h.2
    refine ⟨?_, m⟩
    obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hN
    have mj := (memK j).1 hj
    have up := isUp_high G mj.2.1 (mj.2.2 j mj.1 le_rfl) (e ▸ h)
    rw [e] at up
    have o := P.opposite true _ _ h.2
    unfold isUp at up
    simp only [if_true] at up
    cases c1 : departs X H t true N <;> cases c2 : departs X H t true (N - 1) <;> simp_all
  have depF : ∀ N ∈ IF, departs X H t false (N - 1) = true := by
    intro N hN
    have h := clF N hN
    obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hN
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
    have up := isUp_high G ((memK j).1 hj1).2.1 hj2 (e ▸ h)
    rw [e] at up
    unfold isUp at up
    simpa using up
  set qT : ℕ → Bool × ℕ := fun N => (true, N) with hqT
  set qF : ℕ → Bool × ℕ := fun N => (false, N - 1) with hqF
  set S := IT.image qT ∪ IF.image qF with hS
  set path : Bool × ℕ → Walk := fun q => P.path q.1 q.2 with hpath
  have chord : ∀ q ∈ S, departs X H t q.1 q.2 = true ∧ (P.mate q.1 q.2).isSome ∧
      ∃ o, IsChord X H t q.1 q.2 o (path q) ∧ q.2 < (switches X H t q.1).length := by
    intro q hq
    rcases Finset.mem_union.1 hq with h | h
    · obtain ⟨N, hN, rfl⟩ := Finset.mem_image.1 h
      have d := depT N hN
      refine ⟨d.1, by rw [d.2]; rfl, N - 1, P.chord true _ _ d.2 d.1, (P.range true _ _ d.2).1⟩
    · obtain ⟨N, hN, rfl⟩ := Finset.mem_image.1 h
      have c := clF N hN
      have d := depF N hN
      refine ⟨d, ?_, N, P.chord false _ _ c.2 d, (P.range false _ _ c.2).1⟩
      show (P.mate false (N - 1)).isSome
      rw [c.2]; rfl
  set F := arcF X (K \ KR) + ∑ q ∈ S, pathF (path q) with hF
  -- the field is a sum of closed circuits
  have div : ∀ v, dv F v = 0 := by
    intro v
    have injT : Set.InjOn qT IT := fun x _ y _ e => (Prod.mk.inj e).2
    have injF : Set.InjOn qF IF := fun x hx y hy e => by
      have a := (clF x hx).1
      have b := (clF y hy).1
      have := (Prod.mk.inj e).2
      omega
    have disj : Disjoint (IT.image qT) (IF.image qF) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      obtain ⟨_, _, e1⟩ := Finset.mem_image.1 h1
      obtain ⟨_, _, e2⟩ := Finset.mem_image.1 h2
      rw [← e1] at e2
      exact Bool.false_ne_true (Prod.mk.inj e2).1
    have sumS : ∑ q ∈ S, pathF (path q) = ∑ N ∈ IT, pathF (path (qT N)) + ∑ N ∈ IF, pathF (path (qF N)) := by
      rw [hS, Finset.sum_union disj, Finset.sum_image injT, Finset.sum_image injF]
    have partT : arcF X K = ∑ N ∈ IT, arcF X ((Finset.range X.n).filter fun j => cnt X H t true j = N) := by
      have e : ∀ N ∈ IT, (Finset.range X.n).filter (fun j => cnt X H t true j = N)
          = K.filter (fun j => cnt X H t true j = N) := by
        intro N hN
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hN
        have mj := (memK j).1 hj
        ext i
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range, memK]
        refine ⟨fun h => ⟨spread true a j i mj h.1 h.2 ?_, h.2⟩, fun h => ⟨h.1.2.1, h.2⟩⟩
        by_contra c
        have ai : cnt X H t true i ≤ cnt X H t true (a - 1) := cnt_mono (by omega)
        have ja : cnt X H t true a ≤ cnt X H t true j := cnt_mono mj.1
        have le : cnt X H t true (a - 1) ≤ cnt X H t true a := cnt_mono (by omega)
        have e1 : cnt X H t true (a - 1) = cnt X H t true a := by omega
        rcases (mem_starts.1 ha).2.2 with z | z
        · omega
        · have an := (mem_starts.1 ha).1
          rw [E_state G (by omega), e1, ← E_state G an, (mem_starts.1 ha).2.1] at z
          exact Bool.false_ne_true z.symm
      unfold arcF
      rw [← Finset.sum_fiberwise_of_maps_to (g := cnt X H t true) (t := IT)
        (fun j hj => Finset.mem_image_of_mem _ hj)]
      exact Finset.sum_congr rfl fun N hN => by rw [e N hN]
    have partF : arcF X KR = ∑ N ∈ IF, arcF X ((Finset.range X.n).filter fun j => cnt X H t false j = N) := by
      have e : ∀ N ∈ IF, (Finset.range X.n).filter (fun j => cnt X H t false j = N)
          = KR.filter (fun j => cnt X H t false j = N) := by
        intro N hN
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hN
        obtain ⟨b, hb, mj⟩ := rightRun j hj
        have hj1 := (memK j).1 (Finset.mem_filter.1 hj).1
        have sub := (hR b hb ⟨j, hj1, mj⟩).2
        ext i
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
        refine ⟨fun h => ?_, fun h => ⟨((memK i).1 (Finset.mem_filter.1 h.1).1).2.1, h.2⟩⟩
        have bi : b ≤ i := by
          by_contra c
          have ai : cnt X H t false i ≤ cnt X H t false (b - 1) := cnt_mono (by omega)
          have jb : cnt X H t false b ≤ cnt X H t false j := cnt_mono mj.1
          have le : cnt X H t false (b - 1) ≤ cnt X H t false b := cnt_mono (by omega)
          have e1 : cnt X H t false (b - 1) = cnt X H t false b := by omega
          rcases (mem_starts.1 hb).2.2 with z | z
          · omega
          · have bn := (mem_starts.1 hb).1
            rw [E_state G (by omega), e1, ← E_state G bn, (mem_starts.1 hb).2.1] at z
            exact Bool.false_ne_true z.symm
        have mi := spread false b j i mj h.1 h.2 bi
        refine ⟨Finset.mem_filter.2 ⟨(memK i).2 (sub i mi), mi.2.2 i mi.1 le_rfl⟩, h.2⟩
      unfold arcF
      rw [← Finset.sum_fiberwise_of_maps_to (g := cnt X H t false) (t := IF)
        (fun j hj => Finset.mem_image_of_mem _ hj)]
      exact Finset.sum_congr rfl fun N hN => by rw [e N hN]
    have split : arcF X (K \ KR) = arcF X K - arcF X KR := by
      unfold arcF
      rw [eq_sub_iff_add_eq, Finset.sum_sdiff (Finset.filter_subset _ _)]
    have eF : F = ∑ N ∈ IT, (arcF X ((Finset.range X.n).filter fun j => cnt X H t true j = N)
          + pathF (path (qT N)))
        + ∑ N ∈ IF, (-arcF X ((Finset.range X.n).filter fun j => cnt X H t false j = N)
          + pathF (path (qF N))) := by
      rw [hF, split, sumS, partT, partF, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_neg_distrib]
      abel
    rw [eF, dv_add, dv_sum, dv_sum, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro N hN
      have c := clF N hN
      obtain ⟨-, mono, top, e⟩ := block false N c
      have hc := P.chord false _ _ c.2 (depF N hN)
      rw [dv_add, dv_neg, e, dv_arc G mono top, dv_path (hc : IsChord X H t false (N - 1) N (path (qF N))),
        show (path (qF N)).w 0 = X.c (sw X H t false (N - 1)).1 from hc.start.1,
        show (path (qF N)).w (path (qF N)).len = X.c (sw X H t false N).1 from hc.stop.1]
      ring
    · intro N hN
      have c := clT N hN
      obtain ⟨-, mono, top, e⟩ := block true N c
      have d := depT N hN
      have hc := P.chord true _ _ d.2 d.1
      rw [dv_add, e, dv_arc G mono top, dv_path (hc : IsChord X H t true N (N - 1) (path (qT N))),
        show (path (qT N)).w 0 = X.c (sw X H t true N).1 from hc.start.1,
        show (path (qT N)).w (path (qT N)).len = X.c (sw X H t true (N - 1)).1 from hc.stop.1]
      ring
  -- values of the field
  have facts : ∀ q ∈ S, ChordFacts X (path q) := by
    intro q hq
    obtain ⟨-, -, o, hc, lt⟩ := chord q hq
    exact chord_facts G hc lt
  have selq : ∀ q ∈ S, ∀ m < (path q).len, Sel H t ((path q).w m) ((path q).e m) := by
    intro q hq m hm
    obtain ⟨-, -, o, hc, -⟩ := chord q hq
    exact (hc.step m hm).2
  have inj_path : ∀ q ∈ S, ∀ q' ∈ S, ∀ m < (path q).len, ∀ m' < (path q').len,
      edgeOf ((path q).w m) ((path q).e m) = edgeOf ((path q').w m') ((path q').e m') → q = q' ∧ m = m' := by
    intro q hq q' hq' m hm m' hm' e
    have qq : q = q' := by
      by_contra ne
      obtain ⟨d1, i1, -⟩ := chord q hq
      obtain ⟨d2, i2, -⟩ := chord q' hq'
      have d := P.disjoint q.1 q'.1 q.2 q'.2 d1 d2 i1 i2 ne
      exact Finset.disjoint_left.1 d (Finset.mem_image.2 ⟨m, Finset.mem_range.2 hm, rfl⟩)
        (Finset.mem_image.2 ⟨m', Finset.mem_range.2 hm', e.symm⟩)
    subst qq
    refine ⟨rfl, ?_⟩
    obtain ⟨-, -, o, hc, -⟩ := chord q hq
    have w := (FinalRotors.Sel_edge_eq (selq q hq m hm) (selq q hq m' hm') e).1
    exact hc.simple (Set.mem_Iic.2 hm.le) (Set.mem_Iic.2 hm'.le) w
  have arcmem : ∀ j ∈ K \ KR, j < X.n := fun j hj => ((memK j).1 (Finset.mem_sdiff.1 hj).1).2.1
  have value : ∀ i x, F i x ≠ 0 →
      (∃ j ∈ K \ KR, edgeOf (X.c j) (X.d j) = (x, i) ∧ F i x = sg (X.d j)) ∨
      (∃ q ∈ S, ∃ m < (path q).len, edgeOf ((path q).w m) ((path q).e m) = (x, i) ∧
        F i x = sg ((path q).e m)) := by
    intro i x h
    have eF : F i x = (∑ j ∈ K \ KR, stepF (X.c j) (X.d j) i x)
        + ∑ q ∈ S, ∑ m ∈ Finset.range (path q).len, stepF ((path q).w m) ((path q).e m) i x := by
      rw [hF]
      unfold arcF pathF
      rw [Pi.add_apply, Pi.add_apply, field_apply, field_apply]
      simp only [field_apply]
    by_cases c : ∃ j ∈ K \ KR, edgeOf (X.c j) (X.d j) = (x, i)
    · obtain ⟨j, hj, e⟩ := c
      refine Or.inl ⟨j, hj, e, ?_⟩
      have a1 : ∑ j' ∈ K \ KR, stepF (X.c j') (X.d j') i x = sg (X.d j) := by
        rw [Finset.sum_eq_single j]
        · exact if_pos e
        · intro j' hj' ne
          refine if_neg fun e' => ne ?_
          exact arc_edge_inj G (arcmem j' hj') (arcmem j hj) (e'.trans e.symm)
        · exact fun h => absurd hj h
      have a2 : ∑ q ∈ S, ∑ m ∈ Finset.range (path q).len, stepF ((path q).w m) ((path q).e m) i x = 0 := by
        refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun m hm => if_neg fun e' => ?_
        exact (facts q hq).off m (Finset.mem_range.1 hm) j (arcmem j hj) (e.trans e'.symm)
      rw [eF, a1, a2, add_zero]
    · have a1 : ∑ j ∈ K \ KR, stepF (X.c j) (X.d j) i x = 0 :=
        Finset.sum_eq_zero fun j hj => if_neg fun e => c ⟨j, hj, e⟩
      rw [eF, a1, zero_add] at h ⊢
      obtain ⟨q, hq, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨m, hm, h''⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
      have e : edgeOf ((path q).w m) ((path q).e m) = (x, i) := by
        by_contra ne
        exact h'' (if_neg ne)
      rw [Finset.mem_range] at hm
      refine Or.inr ⟨q, hq, m, hm, e, ?_⟩
      rw [Finset.sum_eq_single q, Finset.sum_eq_single m]
      · exact if_pos e
      · intro m' hm' ne
        refine if_neg fun e' => ne ?_
        exact (inj_path q hq q hq m' (Finset.mem_range.1 hm') m hm (e'.trans e.symm)).2
      · exact fun h => absurd (Finset.mem_range.2 hm) h
      · intro q' hq' ne
        refine Finset.sum_eq_zero fun m' hm' => if_neg fun e' => ne ?_
        exact (inj_path q' hq' q hq m' (Finset.mem_range.1 hm') m hm (e'.trans e.symm)).1
      · exact fun h => absurd hq h
  have arc_box : ∀ j < X.n, X.meets (edgeOf (X.c j) (X.d j)) ∧ X.c j ∈ Set.Icc X.p X.q ∧
      X.c j + step (X.d j) ∈ Set.Icc X.p X.q := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with j0 | j0
    · have m : X.c (j + 1) ∈ X.inside := arc_inside G (by omega) (by omega)
      rw [G.next j hj] at m
      have b := ends_box hin G m (X.d j + 2)
      rw [FinalRotors.step_step_add_two] at b
      refine ⟨?_, b.2, b.1⟩
      rw [← FinalRotors.edgeOf_rev]
      exact FinalRotors.meets_of_inside X m _
    · have m := arc_inside G j0 hj
      exact ⟨FinalRotors.meets_of_inside X m _, ends_box hin G m _⟩
  have edge_ends : ∀ (y : Z2) (d : Fin 4) (i : Fin 2) (x : Z2), edgeOf y d = (x, i) →
      y ∈ Set.Icc X.p X.q → y + step d ∈ Set.Icc X.p X.q →
      x ∈ Set.Icc X.p X.q ∧ x + unitStep i ∈ Set.Icc X.p X.q := by
    intro y d i x e h1 h2
    have h := FinalRotors.edgeOf_ends y d
    rw [e] at h
    rcases h with ⟨u, v⟩ | ⟨u, v⟩
    · dsimp only at u v
      exact ⟨by rw [u]; exact h1, by rw [v]; exact h2⟩
    · dsimp only at u v
      exact ⟨by rw [u]; exact h2, by rw [v]; exact h1⟩
  have supp : ∀ i x, F i x ≠ 0 → x ∈ Set.Icc X.p X.q ∧ x + unitStep i ∈ Set.Icc X.p X.q := by
    intro i x h
    rcases value i x h with ⟨j, hj, e, -⟩ | ⟨q, hq, m, hm, e, -⟩
    · have b := arc_box j (arcmem j hj)
      exact edge_ends _ _ _ _ e b.2.1 b.2.2
    · have b := ends_box hin G ((facts q hq).inside m hm) ((path q).e m)
      exact edge_ends _ _ _ _ e b.1 b.2
  have nonzero : ∃ i x, F i x ≠ 0 := by
    have aK : a ∈ K := (memK a).2 (mem_self ha)
    have N : cnt X H t true a ∈ IT := Finset.mem_image_of_mem _ aK
    set q := qT (cnt X H t true a) with hq
    have qS : q ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ N)
    obtain ⟨-, -, o, hc, -⟩ := chord q qS
    have m0 := hc.pos
    set e := edgeOf ((path q).w 0) ((path q).e 0) with he
    refine ⟨e.2, e.1, fun h => ?_⟩
    have : F e.2 e.1 = sg ((path q).e 0) := by
      have eF : F e.2 e.1 = (∑ j ∈ K \ KR, stepF (X.c j) (X.d j) e.2 e.1)
          + ∑ q ∈ S, ∑ m ∈ Finset.range (path q).len, stepF ((path q).w m) ((path q).e m) e.2 e.1 := by
        rw [hF]
        unfold arcF pathF
        rw [Pi.add_apply, Pi.add_apply, field_apply, field_apply]
        simp only [field_apply]
      have a1 : ∑ j ∈ K \ KR, stepF (X.c j) (X.d j) e.2 e.1 = 0 :=
        Finset.sum_eq_zero fun j hj => if_neg fun e' =>
          (facts q qS).off 0 m0 j (arcmem j hj) e'
      rw [eF, a1, zero_add, Finset.sum_eq_single q, Finset.sum_eq_single 0]
      · exact if_pos rfl
      · intro m' hm' ne
        refine if_neg fun e' => ne ?_
        exact (inj_path q qS q qS m' (Finset.mem_range.1 hm') 0 m0 e').2
      · exact fun h => absurd (Finset.mem_range.2 m0) h
      · intro q' hq' ne
        refine Finset.sum_eq_zero fun m' hm' => if_neg fun e' => ne ?_
        exact (inj_path q' hq' q qS m' (Finset.mem_range.1 hm') 0 m0 e').1
      · exact fun h => absurd qS h
    rw [this] at h
    rcases sg_abs ((path q).e 0) with c | c <;> rw [c] at h <;> omega
  have sign : ∀ i x, F i x ≠ 0 → 0 < F i x * X.A i x := by
    intro i x h
    have key : ∀ (y : Z2) (d : Fin 4), edgeOf y d = (x, i) → F i x = sg d → 0 < flowZ X.A y d →
        0 < F i x * X.A i x := by
      intro y d e v p
      rw [flowZ_eq, e] at p
      rw [v]; exact p
    rcases value i x h with ⟨j, hj, e, v⟩ | ⟨q, hq, m, hm, e, v⟩
    · refine key _ _ e v ?_
      obtain ⟨hj1, hj2⟩ := Finset.mem_sdiff.1 hj
      have mj := (memK j).1 hj1
      have l := mj.2.2 j mj.1 le_rfl
      have r : ¬ E X H t false j = true := fun c => hj2 (Finset.mem_filter.2 ⟨hj1, c⟩)
      simp only [E, if_true, Bool.false_eq_true, if_false, decide_eq_true_eq] at l r
      rw [flow_stream st (arc_box j mj.2.1).1]
      omega
    · refine key _ _ e v ?_
      have sel := selq q hq m hm
      have h1 := sel.1
      have h2 := not_lt.1 sel.2
      rw [flow_stream st (FinalRotors.meets_of_inside X ((facts q hq).inside m hm) _)]
      omega
  exact G.noA (FinalRotors.positiveCirculation_holds X.p X.q F X.A supp div nonzero sign)

/-! ### The count -/

/-- Two high edges with the same number of switches before them belong to one run. -/
lemma same_run (G : X.Good) {a a' j j' : ℕ} (ha : a ∈ starts X H t s) (ha' : a' ∈ starts X H t s)
    (h : Mem X H t s a j) (h' : Mem X H t s a' j') (e : cnt X H t s j = cnt X H t s j') : a = a' := by
  have key : ∀ a a' j j', a ∈ starts X H t s → a' ∈ starts X H t s → Mem X H t s a j →
      Mem X H t s a' j' → cnt X H t s j = cnt X H t s j' → j ≤ j' → a = a' := by
    intro a a' j j' ha ha' h h' e le
    have m : Mem X H t s a j' := by
      refine ⟨h.1.trans le, h'.2.1, fun i i1 i2 => ?_⟩
      by_cases c : i ≤ j
      · exact h.2.2 i i1 c
      have jn := h'.2.1
      have ic : cnt X H t s i = cnt X H t s j :=
        le_antisymm (e ▸ cnt_mono i2) (cnt_mono (by omega))
      rw [E_state G (by omega), ic, ← E_state G h.2.1]
      exact h.2.2 j h.1 le_rfl
    exact start_unique ha ha' m h'
  rcases le_total j j' with le | le
  · exact key a a' j j' ha ha' h h' e le
  · exact (key a' a j' j ha' ha h' h e.symm le).symm

open Classical in
/-- The runs that are not closed are at most one more than the high intervals not joined end to end. -/
lemma not_closed_card (G : X.Good) (P : Pairing X H t) (s : Bool) :
    ((starts X H t s).filter fun a => ¬ ClosedRun P s a).card
      ≤ 1 + ((Finset.range (switches X H t s).length).filter fun a => isUp X H t s a = true ∧
          P.mate s a ≠ some (a + 1)).card := by
  set NC := (starts X H t s).filter fun a => ¬ ClosedRun P s a with hNC
  set Bad := (Finset.range (switches X H t s).length).filter fun a => isUp X H t s a = true ∧
      P.mate s a ≠ some (a + 1) with hB
  have wit : ∀ a ∈ NC, ∃ j, Mem X H t s a j ∧ ¬ ClosedI P s (cnt X H t s j) := by
    intro a ha
    have h := (Finset.mem_filter.1 ha).2
    unfold ClosedRun at h
    push Not at h
    exact h
  choose! w hw using wit
  set f : ℕ → ℕ := fun a => cnt X H t s (w a) with hf
  have zero : (NC.filter fun a => f a = 0).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
    exact same_run G (Finset.mem_filter.1 ha1).1 (Finset.mem_filter.1 hb1).1 (hw a ha1).1 (hw b hb1).1
      (ha2.trans hb2.symm)
  have pos : (NC.filter fun a => ¬ f a = 0).card ≤ Bad.card := by
    refine Finset.card_le_card_of_injOn (fun a => f a - 1) (fun a ha => ?_) (fun a ha b hb e => ?_)
    · obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
      have m := (hw a ha1).1
      have nc := (hw a ha1).2
      have N1 : 1 ≤ cnt X H t s (w a) := Nat.one_le_iff_ne_zero.2 ha2
      have le := cnt_le (X := X) (H := H) (t := t) (s := s) (w a)
      have lt : cnt X H t s (w a) - 1 < (switches X H t s).length := by omega
      have h := m.2.2 (w a) m.1 le_rfl
      rw [E_state G m.2.1] at h
      unfold state at h
      rw [if_neg (by omega)] at h
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 lt, ?_, fun c => nc ⟨N1, ?_⟩⟩
      · show isUp X H t s (cnt X H t s (w a) - 1) = true
        rw [isUp_eq_aft lt]; exact h
      · change P.mate s (cnt X H t s (w a) - 1) = some (cnt X H t s (w a) - 1 + 1) at c
        rwa [Nat.sub_add_cancel N1] at c
    · obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
      obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
      have e' : f a = f b := by
        have : f a - 1 = f b - 1 := e
        omega
      exact same_run G (Finset.mem_filter.1 ha1).1 (Finset.mem_filter.1 hb1).1 (hw a ha1).1
        (hw b hb1).1 e'
  have := Finset.card_filter_add_card_filter_not (s := NC) (fun a => f a = 0)
  omega

end FinalRotors.J2fRuns

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit FinalRotors.J2W FinalRotors.J2e FinalRotors.J2fRuns

theorem leftRuns_of (hin : disk_inside) (hu : unjoined) : leftRuns := by
  intro X G H st t P
  obtain ⟨P⟩ := P
  classical
  have U := hu X G H st t P
  set SL := starts X H t true with hSL
  set SR := starts X H t false with hSR
  have goal : (Finset.range X.n).filter (fun j => highL X H t j ∧ (j = 0 ∨ ¬ highL X H t (j - 1))) = SL := by
    ext j
    rw [Finset.mem_filter, Finset.mem_range, hSL, mem_starts]
    unfold highL E
    simp only [if_true, decide_eq_true_eq, decide_eq_false_iff_not]
  have target : SL.card ≤ 4 + bt X H t + 2 * gt X H t + 2 * mt X H t := by
    set NL := SL.filter fun a => ¬ ClosedRun P true a with hNL
    set NR := SR.filter fun b => ¬ ClosedRun P false b with hNR
    set CL := SL.filter fun a => ClosedRun P true a with hCL
    have splitL : CL.card + NL.card = SL.card :=
      Finset.card_filter_add_card_filter_not _
    have bL := not_closed_card G P true
    have bR := not_closed_card G P false
    set M := (Finset.range X.n).filter fun j => E X H t true j = false ∧ E X H t false j = true with hM
    have Mmt : M.card = mt X H t := by
      unfold mt
      refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
      unfold E
      simp only [if_true, Bool.false_eq_true, if_false, decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
    -- a closed left run meets a right run that is not closed inside it, or has a marked edge beside it
    set I := CL.filter fun a => ∃ b ∈ NR, ∀ j, Mem X H t false b j → Mem X H t true a j with hI
    have cI : I.card ≤ NR.card := by
      have wit : ∀ a ∈ I, ∃ b ∈ NR, ∀ j, Mem X H t false b j → Mem X H t true a j :=
        fun a ha => (Finset.mem_filter.1 ha).2
      choose! f hf using wit
      refine Finset.card_le_card_of_injOn f (fun a ha => (hf a ha).1) (fun a ha a' ha' e => ?_)
      have h1 := hf a (Finset.mem_coe.1 ha)
      have h2 := hf a' (Finset.mem_coe.1 ha')
      have m := mem_self (Finset.mem_filter.1 h1.1).1
      have m1 := h1.2 _ m
      have m2 := h2.2 (f a) (by rw [← e]; exact m)
      exact start_unique (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1).1
        (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 ha')).1).1 m1 m2
    have beside : ∀ a ∈ CL, a ∉ I → ∃ j ∈ M, j + 1 = a ∨
        (a < j ∧ Mem X H t true a (j - 1)) := by
      intro a ha nI
      obtain ⟨aS, cl⟩ := Finset.mem_filter.1 ha
      have an := (mem_starts.1 aS).1
      have ex : ∃ b ∈ SR, (∃ j, Mem X H t true a j ∧ Mem X H t false b j) ∧
          ∃ j, Mem X H t false b j ∧ ¬ Mem X H t true a j := by
        by_contra h
        refine circulation hin G st P aS cl (fun b hb ov => ?_)
        have sub : ∀ j, Mem X H t false b j → Mem X H t true a j := by
          intro j mj
          by_contra c
          exact h ⟨b, hb, ov, j, mj, c⟩
        refine ⟨?_, sub⟩
        by_contra c
        exact nI (Finset.mem_filter.2 ⟨ha, b, Finset.mem_filter.2 ⟨hb, c⟩, sub⟩)
      obtain ⟨b, -, ⟨i, ia, ib⟩, k, kb, ka⟩ := ex
      by_cases below : k < a
      · have a0 : a ≠ 0 := by omega
        have low : E X H t true (a - 1) = false := (mem_starts.1 aS).2.2.resolve_left a0
        have high : E X H t false (a - 1) = true := by
          have := ia.1
          exact ib.2.2 (a - 1) (le_trans kb.1 (by omega)) (by omega)
        exact ⟨a - 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), low, high⟩, Or.inl (by omega)⟩
      · have ak : a ≤ k := by omega
        have ex : ∃ j, a < j ∧ j ≤ k ∧ E X H t true j = false := by
          by_contra h
          refine ka ⟨ak, kb.2.1, fun m m1 m2 => ?_⟩
          rcases eq_or_lt_of_le m1 with c | c
          · rw [← c]; exact (mem_starts.1 aS).2.1
          · by_contra d
            exact h ⟨m, c, m2, by simpa using d⟩
        set j := Nat.find ex with hj
        obtain ⟨j1, j2, j3⟩ := Nat.find_spec ex
        have prev : Mem X H t true a (j - 1) := by
          have kn := kb.2.1
          refine ⟨by omega, by omega, fun m m1 m2 => ?_⟩
          rcases eq_or_lt_of_le m1 with c | c
          · rw [← c]; exact (mem_starts.1 aS).2.1
          · by_contra d
            have := Nat.find_min ex (show m < j by omega)
            exact this ⟨c, by omega, by simpa using d⟩
        have high : E X H t false j = true := by
          by_cases c : j ≤ i
          · exfalso
            have := ia.2.2 j j1.le c
            rw [j3] at this
            exact Bool.false_ne_true this
          exact kb.2.2 j (le_trans ib.1 (by omega)) j2
        have kn := kb.2.1
        exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), j3, high⟩, Or.inr ⟨j1, prev⟩⟩
    have cO : (CL \ I).card ≤ 2 * M.card := by
      set A := (CL \ I).filter fun a => ∃ j ∈ M, j + 1 = a with hA
      set B := (CL \ I).filter fun a => ∃ j ∈ M, a < j ∧ Mem X H t true a (j - 1) with hB
      have cov : CL \ I ⊆ A ∪ B := by
        intro a ha
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
        obtain ⟨j, hj, c | c⟩ := beside a h1 h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha, j, hj, c⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha, j, hj, c⟩)
      have cA : A.card ≤ M.card := by
        have : A ⊆ M.image (· + 1) := by
          intro a ha
          obtain ⟨j, hj, c⟩ := (Finset.mem_filter.1 ha).2
          exact Finset.mem_image.2 ⟨j, hj, c⟩
        exact (Finset.card_le_card this).trans Finset.card_image_le
      have cB : B.card ≤ M.card := by
        have wit : ∀ a ∈ B, ∃ j ∈ M, a < j ∧ Mem X H t true a (j - 1) :=
          fun a ha => (Finset.mem_filter.1 ha).2
        choose! f hf using wit
        refine Finset.card_le_card_of_injOn f (fun a ha => (hf a ha).1) (fun a ha a' ha' e => ?_)
        have h1 := (hf a (Finset.mem_coe.1 ha)).2.2
        have h2 := (hf a' (Finset.mem_coe.1 ha')).2.2
        rw [← e] at h2
        have s1 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1).1).1
        have s2 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 (Finset.mem_coe.1 ha')).1).1).1
        exact start_unique s1 s2 h1 h2
      have := (Finset.card_le_card cov).trans (Finset.card_union_le A B)
      omega
    have sp := Finset.card_sdiff_add_card_eq_card (show I ⊆ CL from Finset.filter_subset _ _)
    change NL.card ≤ _ at bL
    change NR.card ≤ _ at bR
    omega
  rw [← goal] at target
  convert target

end FinalRotors

#print axioms FinalRotors.leftRuns_of
