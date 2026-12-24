/-
The artificial procedure of lines 1886-1890 of `paired.tex`: the deterministic facts.

A walker is moved by the lists until it reaches one step to the right of its start, or `a - 1`.
The invariant `Inv` records that no site holds fewer artificial particles than the walkers that
stand on it or wait there, and, for each site `v` up to the start of the current walker, that the
motion left of `v` so far consists of complete walks from `v - 1`, followed by an unfinished one
if the walker is left of `v`.
-/
import PairedD1.Avalanche.Statements

open ArwPaired ArwPaired.Av

namespace ArwPaired.ArtStepProof

/-- The departures at the sites left of `v`. -/
def cut (v : ℤ) (d : ℤ → ℕ) : ℤ → ℕ := fun y => if y < v then d y else 0

lemma cut_update_lt {v p : ℤ} {d : ℤ → ℕ} (h : p < v) :
    cut v (Function.update d p (d p + 1)) = Function.update (cut v d) p (d p + 1) := by
  funext y
  by_cases hy : y = p
  · subst hy
    simp [cut, h]
  · simp [cut, Function.update_of_ne hy]

lemma cut_update_ge {v p : ℤ} {d : ℤ → ℕ} {k : ℕ} (h : v ≤ p) :
    cut v (Function.update d p k) = cut v d := by
  funext y
  unfold cut
  split_ifs with hy
  · rw [Function.update_of_ne (by omega)]
  · rfl

lemma rights_bump (l : Lists) (d : ℤ → ℕ) (p y : ℤ) :
    rights l (Function.update d p (d p + 1)) y
      = rights l d y + if y = p ∧ l p (d p) = true then 1 else 0 := by
  unfold rights
  by_cases h : y = p
  · subst h
    rw [Function.update_self, Finset.range_add_one, Finset.filter_insert]
    by_cases hb : l y (d y) = true
    · rw [ite_eq_left hb, Finset.card_insert_of_notMem (by simp), ite_eq_left ⟨rfl, hb⟩]
    · rw [ite_eq_right hb, ite_eq_right (fun h => hb h.2), add_zero]
  · rw [Function.update_of_ne h, ite_eq_right (fun h' => h h'.1), add_zero]

lemma lefts_bump (l : Lists) (d : ℤ → ℕ) (p y : ℤ) :
    lefts l (Function.update d p (d p + 1)) y
      = lefts l d y + if y = p ∧ l p (d p) = false then 1 else 0 := by
  unfold lefts
  by_cases h : y = p
  · subst h
    rw [Function.update_self, Finset.range_add_one, Finset.filter_insert]
    by_cases hb : l y (d y) = false
    · rw [ite_eq_left hb, Finset.card_insert_of_notMem (by simp), ite_eq_left ⟨rfl, hb⟩]
    · rw [ite_eq_right hb, ite_eq_right (fun h => hb h.2), add_zero]
  · rw [Function.update_of_ne h, ite_eq_right (fun h' => h h'.1), add_zero]

lemma lefts_mono (l : Lists) {d u : ℤ → ℕ} (h : d ≤ u) (y : ℤ) : lefts l d y ≤ lefts l u y :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (h y)))

lemma walks_snoc (lo : ℤ) (l : Lists) (w : ℤ × ℤ) (ws : List (ℤ × ℤ)) (c : ℤ → ℕ) :
    walks lo l (ws ++ [w]) c =
      ((walks lo l ws c).1 ++ [((walk lo w.2 l (w.1, (walks lo l ws c).2)).1,
          fun y => (walk lo w.2 l (w.1, (walks lo l ws c).2)).2 y - (walks lo l ws c).2 y)],
        (walk lo w.2 l (w.1, (walks lo l ws c).2)).2) := by
  induction ws generalizing c with
  | nil => simp [walks]
  | cons b ws ih => simp [walks, ih]

lemma walk_eq {lo hi : ℤ} {l : Lists} {s : ℤ × (ℤ → ℕ)} {j : ℕ}
    (hin : ∀ i < j, lo < ((jump lo hi l)^[i] s).1 ∧ ((jump lo hi l)^[i] s).1 < hi)
    (hout : ¬ (lo < ((jump lo hi l)^[j] s).1 ∧ ((jump lo hi l)^[j] s).1 < hi)) :
    walk lo hi l s = (jump lo hi l)^[j] s := by
  have hj : j ∈ outTimes lo hi l s := hout
  have e : sInf (outTimes lo hi l s) = j :=
    le_antisymm (Nat.sInf_le hj)
      (le_csInf ⟨j, hj⟩ fun i hi' => not_lt.1 fun h => hi' (hin i h))
  unfold walk
  rw [e]

/-- `t` walks from `v - 1` all reach `v`, and use the directions `c`. -/
def Done (a v : ℤ) (l : Lists) (t : ℕ) (c : ℤ → ℕ) : Prop :=
  (walks (a - 1) l (List.replicate t (v - 1, v)) fun _ => 0).2 = c ∧
    ∀ e ∈ (walks (a - 1) l (List.replicate t (v - 1, v)) fun _ => 0).1, e.1 = v

lemma done_zero (a v : ℤ) (l : Lists) : Done a v l 0 (fun _ => 0) := by
  simp [Done, walks]

lemma done_succ {a v : ℤ} {l : Lists} {t : ℕ} {c c' : ℤ → ℕ} (h : Done a v l t c)
    (hw : walk (a - 1) v l (v - 1, c) = (v, c')) : Done a v l (t + 1) c' := by
  unfold Done at *
  rw [List.replicate_succ', walks_snoc]
  simp only [h.1, hw]
  refine ⟨trivial, fun e he => ?_⟩
  rcases List.mem_append.1 he with he | he
  · exact h.2 e he
  · rw [List.mem_singleton.1 he]

/-- The motion left of `v`, for a walker at `p` after the departures `d`. -/
def Run (a v : ℤ) (l : Lists) (p : ℤ) (d : ℤ → ℕ) : Prop :=
  ∃ (t : ℕ) (c : ℤ → ℕ), Done a v l t c ∧ rights l d (v - 1) = t ∧
    lefts l d v = t + (if p < v then 1 else 0) ∧
    ((v ≤ p ∧ c = cut v d) ∨
      (p < v ∧ ∃ j, (jump (a - 1) v l)^[j] (v - 1, c) = (p, cut v d) ∧
        ∀ i < j, a - 1 < ((jump (a - 1) v l)^[i] (v - 1, c)).1 ∧
          ((jump (a - 1) v l)^[i] (v - 1, c)).1 < v))

lemma run_move {a v p : ℤ} {l : Lists} {d : ℤ → ℕ} (_hv : a ≤ v) (hp : a ≤ p)
    (h : Run a v l p d) :
    Run a v l (p + cond (l p (d p)) 1 (-1)) (Function.update d p (d p + 1)) := by
  obtain ⟨t, c, hD, hr, hl, h⟩ := h
  have er := rights_bump l d p (v - 1)
  have el := lefts_bump l d p v
  rcases h with ⟨hvp, hc⟩ | ⟨hpv, j, hj, hin⟩
  · rw [ite_eq_right (not_lt.2 hvp), add_zero] at hl
    have hr' : rights l (Function.update d p (d p + 1)) (v - 1) = t := by
      rw [er, ite_eq_right (fun h => by omega), add_zero, hr]
    have hc' : c = cut v (Function.update d p (d p + 1)) := by
      rw [cut_update_ge hvp]
      exact hc
    by_cases hpv : p = v
    · cases hb : l p (d p)
      · have e1 : p + cond false 1 (-1) = v - 1 := by
          simp only [Bool.cond_false]
          omega
        rw [e1]
        refine ⟨t, c, hD, hr', ?_, Or.inr ⟨by omega, 0, ?_, by simp⟩⟩
        · rw [el, ite_eq_left ⟨hpv.symm, hb⟩, hl, ite_eq_left (by omega)]
        · rw [← hc']
          rfl
      · have e1 : p + cond true 1 (-1) = v + 1 := by
          simp only [Bool.cond_true]
          omega
        rw [e1]
        refine ⟨t, c, hD, hr', ?_, Or.inl ⟨by omega, hc'⟩⟩
        rw [el, ite_eq_right (by simp [hb]), add_zero, hl, ite_eq_right (by omega), add_zero]
    · have h1 : v ≤ p + cond (l p (d p)) 1 (-1) := by
        cases l p (d p) <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
      refine ⟨t, c, hD, hr', ?_, Or.inl ⟨h1, hc'⟩⟩
      rw [el, ite_eq_right (fun h => hpv h.1.symm), add_zero, hl, ite_eq_right (not_lt.2 h1), add_zero]
  · rw [ite_eq_left hpv] at hl
    have hstep : (jump (a - 1) v l)^[j + 1] (v - 1, c)
        = (p + cond (l p (d p)) 1 (-1), cut v (Function.update d p (d p + 1))) := by
      have ec : cut v d p = d p := ite_eq_left hpv
      rw [Function.iterate_succ_apply', hj, cut_update_lt hpv]
      unfold jump
      rw [ite_eq_left (show a - 1 < p ∧ p < v from ⟨by omega, hpv⟩)]
      simp only [ec]
    have hin' : ∀ i < j + 1, a - 1 < ((jump (a - 1) v l)^[i] (v - 1, c)).1 ∧
        ((jump (a - 1) v l)^[i] (v - 1, c)).1 < v := by
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hin i hi
      · rw [hj]
        exact ⟨show a - 1 < p by omega, hpv⟩
    by_cases hpv' : p + cond (l p (d p)) 1 (-1) < v
    · have hne : ¬ (v - 1 = p ∧ l p (d p) = true) := by
        rintro ⟨h1, h2⟩
        rw [h2, Bool.cond_true] at hpv'
        omega
      refine ⟨t, c, hD, by rw [er, ite_eq_right hne, add_zero, hr], ?_,
        Or.inr ⟨hpv', j + 1, hstep, hin'⟩⟩
      rw [el, ite_eq_right (fun h => by omega), add_zero, hl, ite_eq_left hpv']
    · have hb : l p (d p) = true := by
        cases hb : l p (d p)
        · rw [hb, Bool.cond_false] at hpv'
          omega
        · rfl
      have hp1 : p = v - 1 := by
        rw [hb, Bool.cond_true] at hpv'
        omega
      have e1 : p + cond (l p (d p)) 1 (-1) = v := by
        rw [hb, Bool.cond_true]
        omega
      rw [e1] at hstep ⊢
      have hw : walk (a - 1) v l (v - 1, c) = (v, cut v (Function.update d p (d p + 1))) := by
        rw [walk_eq hin' (by rw [hstep]; exact fun h => lt_irrefl v h.2), hstep]
      refine ⟨t + 1, _, done_succ hD hw, ?_, ?_, Or.inl ⟨le_rfl, rfl⟩⟩
      · rw [er, ite_eq_left ⟨hp1.symm, hb⟩, hr]
      · rw [el, ite_eq_right (fun h => by omega), add_zero, hl, ite_eq_right (lt_irrefl v), add_zero]

/-- The invariant of the artificial procedure. -/
def Inv (n : ℕ) (a : ℤ) (η : Fin n → Bool) (l : Lists) (s : List ℤ × ℤ × (ℤ → ℕ)) : Prop :=
  (∀ y, y < a ∨ (n : ℤ) < y → s.2.2 y = 0) ∧ ∀ x rest, s.1 = x :: rest →
    (∀ z ∈ x :: rest, a ≤ z ∧ z ≤ n) ∧ (x :: rest).Pairwise (· > ·) ∧
    a - 1 ≤ s.2.1 ∧ s.2.1 ≤ x + 1 ∧
    (∀ y, a ≤ y → (if y = s.2.1 then 1 else 0) + (if y ∈ rest then 1 else 0) + (s.2.2 y : ℤ)
        ≤ occ η y + rights l s.2.2 (y - 1) + lefts l s.2.2 (y + 1)) ∧
    ∀ v, a ≤ v → v ≤ x → Run a v l s.2.1 s.2.2

lemma inv_step {n : ℕ} {a : ℤ} {η : Fin n → Bool} {l : Lists} {s : List ℤ × ℤ × (ℤ → ℕ)}
    (h : Inv n a η l s) : Inv n a η l (artStep a l s) := by
  obtain ⟨L, p, d⟩ := s
  obtain ⟨h0, h⟩ := h
  cases L with
  | nil => exact ⟨h0, h⟩
  | cons x rest =>
    obtain ⟨hz, hpw, hlo, hhi, hbal, hrun⟩ := h x rest rfl
    dsimp only at h0 hlo hhi hbal hrun
    simp only [artStep]
    split_ifs with h1 h2
    · refine ⟨fun y hy => ?_, fun x' rest' e => ?_⟩
      · dsimp only
        have := (hz x (by simp)).2
        rw [Function.update_of_ne (by omega)]
        exact h0 y hy
      · obtain ⟨rfl, rfl⟩ := List.cons.inj e
        dsimp only
        refine ⟨hz, hpw, ?_, ?_, fun y hy => ?_, fun v hv hvx => run_move hv h1.1 (hrun v hv hvx)⟩
        · cases l p (d p) <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
        · cases l p (d p) <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
        · have hb := hbal y hy
          have ed : Function.update d p (d p + 1) y = d y + if y = p then 1 else 0 := by
            by_cases e : y = p
            · subst e
              simp
            · rw [Function.update_of_ne e, ite_eq_right e, add_zero]
          rw [ed, rights_bump, lefts_bump]
          have i1 : (y - 1 = p) ↔ (y = p + 1) := by omega
          have i2 : (y + 1 = p) ↔ (y = p + -1) := by omega
          cases l p (d p)
          · simp only [Bool.cond_false, Bool.false_eq_true, and_false, ite_false, and_true, add_zero, i2,
              Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
            split_ifs at hb ⊢ <;> omega
          · simp only [Bool.cond_true, Bool.true_eq_false, and_false, ite_false, and_true, add_zero, i1,
              Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
            split_ifs at hb ⊢ <;> omega
    · refine ⟨h0, fun y0 rest' e => ?_⟩
      dsimp only at e ⊢
      subst e
      simp only [List.head?_cons, Option.getD_some]
      have hpw' := List.pairwise_cons.1 hpw
      have hy0x : y0 < x := hpw'.1 y0 (by simp)
      have hy0 := (hz y0 (by simp)).1
      refine ⟨fun z hz' => hz z (List.mem_cons_of_mem _ hz'), hpw'.2, by omega, by omega,
        fun y hy => ?_, fun v hv hvy => ?_⟩
      · have hb := hbal y hy
        have hnm : y0 ∉ rest' := fun h => lt_irrefl y0 ((List.pairwise_cons.1 hpw'.2).1 y0 h)
        show (if y = y0 then (1 : ℤ) else 0) + (if y ∈ rest' then 1 else 0) + (d y : ℤ)
          ≤ occ η y + rights l d (y - 1) + lefts l d (y + 1)
        by_cases e : y = y0
        · subst e
          rw [ite_eq_right (show ¬ y = p by omega), ite_eq_left (show y ∈ y :: rest' by simp)] at hb
          rw [ite_eq_left rfl, ite_eq_right hnm]
          omega
        · rw [ite_eq_right e]
          by_cases hm : y ∈ rest'
          · rw [ite_eq_left hm]
            rw [ite_eq_left (List.mem_cons_of_mem _ hm)] at hb
            split_ifs at hb <;> omega
          · rw [ite_eq_right hm]
            split_ifs at hb <;> omega
      · obtain ⟨t, c, hD, hr, hl, h⟩ := hrun v hv (by omega)
        have hvp : ¬ p < v := by omega
        rcases h with ⟨_, hc⟩ | ⟨h, _⟩
        · refine ⟨t, c, hD, hr, ?_, Or.inl ⟨hvy, hc⟩⟩
          rw [hl, ite_eq_right hvp, ite_eq_right (not_lt.2 hvy)]
        · exact absurd h hvp
    · exact ⟨h0, h⟩

lemma occ_nonneg {n : ℕ} (η : Fin n → Bool) (y : ℤ) : 0 ≤ occ η y := by
  unfold occ
  split_ifs with h
  · cases η ⟨(y - 1).toNat, by omega⟩ <;> simp
  · exact le_rfl

lemma inv_init {n : ℕ} {a : ℤ} {η : Fin n → Bool} {l : Lists} {starts : List ℤ}
    (hz : ∀ z ∈ starts, a ≤ z ∧ z ≤ n ∧ occ η z = 1) (hpw : starts.Pairwise (· > ·)) :
    Inv n a η l (starts, starts.head?.getD 0, fun _ => 0) := by
  refine ⟨fun _ _ => rfl, fun x rest e => ?_⟩
  dsimp only at e ⊢
  subst e
  simp only [List.head?_cons, Option.getD_some]
  have hx := hz x (by simp)
  refine ⟨fun z h => ⟨(hz z h).1, (hz z h).2.1⟩, hpw, by omega, by omega, fun y _ => ?_,
    fun v _ hvx => ⟨0, fun _ => 0, done_zero a v l, by simp [rights],
      by simp [lefts, not_lt.2 hvx], Or.inl ⟨hvx, by funext; simp [cut]⟩⟩⟩
  have hnm : x ∉ rest := fun h => lt_irrefl x ((List.pairwise_cons.1 hpw).1 x h)
  have h0 := occ_nonneg η y
  have key : (if y = x then (1 : ℤ) else 0) + (if y ∈ rest then 1 else 0) ≤ occ η y := by
    by_cases e : y = x
    · subst e
      rw [ite_eq_left rfl, ite_eq_right hnm, hx.2.2, add_zero]
    · rw [ite_eq_right e, zero_add]
      split_ifs with hm
      · rw [(hz y (List.mem_cons_of_mem _ hm)).2.2]
      · exact h0
  have hr0 : rights l (fun _ => 0) (y - 1) = 0 := by simp [rights]
  have hl0 : lefts l (fun _ => 0) (y + 1) = 0 := by simp [lefts]
  show (if y = x then (1 : ℤ) else 0) + (if y ∈ rest then 1 else 0) + ((0 : ℕ) : ℤ)
    ≤ occ η y + rights l (fun _ => 0) (y - 1) + lefts l (fun _ => 0) (y + 1)
  rw [hr0, hl0]
  push_cast
  simp only [add_zero]
  convert key using 4

lemma middle_mem {n m : ℕ} {a x : ℤ} {η : Fin n → Bool} (_ha : 2 ≤ a) (h : x ∈ middle m a η) :
    a ≤ x ∧ x ≤ n ∧ occ η x = 1 := by
  unfold middle at h
  rw [List.mem_reverse, Finset.mem_sort, Finset.mem_filter, Finset.mem_Icc] at h
  have hx : 1 ≤ x ∧ x ≤ (n : ℤ) := by
    by_contra hc
    have e : occ η x = 0 := dite_eq_right hc
    omega
  exact ⟨h.1.1, hx.2, h.2.2.2⟩

lemma middle_pairwise {n m : ℕ} (a : ℤ) (η : Fin n → Bool) : (middle m a η).Pairwise (· > ·) := by
  unfold middle
  rw [List.pairwise_reverse]
  exact (List.Pairwise.and (Finset.pairwise_sort _ _) (Finset.sort_nodup _ _)).imp
    fun h => lt_of_le_of_ne h.1 h.2

/-- If every walker reaches one step to the right of its start, the procedure makes all the walks
and stops. -/
lemma all_walks (a : ℤ) (l : Lists) (ws : List ℤ) (c : ℤ → ℕ) (p0 : ℤ)
    (h : (walks (a - 1) l (ws.map fun x => (x, x + 1)) c).1.map Prod.fst
      = (ws.map fun x => (x, x + 1)).map Prod.snd) :
    ∃ (K : ℕ) (q : ℤ), (artStep a l)^[K] (ws, ws.head?.getD p0, c)
      = ([], q, (walks (a - 1) l (ws.map fun x => (x, x + 1)) c).2) := by
  induction ws generalizing c p0 with
  | nil => exact ⟨0, p0, rfl⟩
  | cons x rest ih =>
    simp only [List.map_cons, walks, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨e, he⟩ : ∃ e, e = walk (a - 1) (x + 1) l (x, c) := ⟨_, rfl⟩
    rw [← he] at h1 h2
    have hne : (outTimes (a - 1) (x + 1) l (x, c)).Nonempty := by
      by_contra hc
      rw [Set.not_nonempty_iff_eq_empty] at hc
      have e0 : e = (x, c) := by
        rw [he]
        unfold walk
        rw [hc, Nat.sInf_empty]
        rfl
      rw [e0] at h1
      dsimp only at h1
      omega
    obtain ⟨j, hj⟩ : ∃ j, j = sInf (outTimes (a - 1) (x + 1) l (x, c)) := ⟨_, rfl⟩
    have hsim : ∀ i ≤ j, (artStep a l)^[i] (x :: rest, x, c)
        = (x :: rest, ((jump (a - 1) (x + 1) l)^[i] (x, c)).1,
            ((jump (a - 1) (x + 1) l)^[i] (x, c)).2) := by
      intro i
      induction i with
      | zero => exact fun _ => rfl
      | succ i ih' =>
        intro hi
        have hin : a - 1 < ((jump (a - 1) (x + 1) l)^[i] (x, c)).1 ∧
            ((jump (a - 1) (x + 1) l)^[i] (x, c)).1 < x + 1 :=
          not_not.1 (Nat.notMem_of_lt_sInf
            (show i < sInf (outTimes (a - 1) (x + 1) l (x, c)) by omega))
        rw [Function.iterate_succ_apply', ih' (by omega), Function.iterate_succ_apply']
        generalize (jump (a - 1) (x + 1) l)^[i] (x, c) = s at hin ⊢
        have hs : a ≤ s.1 ∧ s.1 ≤ x := by omega
        simp only [artStep, ite_eq_left hs]
        unfold jump
        rw [ite_eq_left hin]
    have hej : e = (jump (a - 1) (x + 1) l)^[j] (x, c) := by
      rw [he, hj]
      rfl
    have hpop : (artStep a l)^[j + 1] (x :: rest, x, c) = (rest, rest.head?.getD (x + 1), e.2) := by
      rw [Function.iterate_succ_apply', hsim j le_rfl, ← hej]
      have hs : ¬ (a ≤ e.1 ∧ e.1 ≤ x) := by omega
      simp only [artStep, ite_eq_right hs, ite_eq_left h1]
    obtain ⟨K, q, hK⟩ := ih e.2 (x + 1) h2
    refine ⟨K + (j + 1), q, ?_⟩
    simp only [List.head?_cons, Option.getD_some]
    rw [Function.iterate_add_apply, hpop, hK, he]
    rfl

end ArwPaired.ArtStepProof

namespace ArwPaired

open ArtStepProof

theorem ArtificialStep_holds : ArtificialStep := by
  intro n m a η l ha _
  have inv : ∀ k, Inv n a η l (art a l (middle m a η) k) := by
    intro k
    unfold art
    induction k with
    | zero => exact inv_init (fun z h => middle_mem ha h) (middle_pairwise a η)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact inv_step ih
  refine ⟨?_, ?_⟩
  · intro k x rest s hs hv hvx
    have inv' : Inv n a η l s := inv k
    obtain ⟨h0, h⟩ := inv'
    obtain ⟨hz, _, _, _, hbal, hrun⟩ := h x rest hs
    refine ⟨fun u hu hdu hr => ?_, ?_⟩
    · have hb := hbal s.2.1 hv
      rw [ite_eq_left rfl] at hb
      have hxn := (hz x (by simp)).2
      have hf := hu s.2.1 (by omega) (by omega)
      unfold final inflow at hf
      rw [ite_eq_right (show s.2.1 ≠ 1 by omega),
        ite_eq_left (show 1 ≤ s.2.1 - 1 ∧ s.2.1 - 1 ≤ (n : ℤ) by omega)] at hf
      have hl : lefts l s.2.2 (s.2.1 + 1)
          ≤ if 1 ≤ s.2.1 + 1 ∧ s.2.1 + 1 ≤ (n : ℤ) then lefts l u (s.2.1 + 1) else 0 := by
        split_ifs with h
        · exact lefts_mono l hdu _
        · have e : s.2.2 (s.2.1 + 1) = 0 := h0 _ (Or.inr (by omega))
          simp [lefts, e]
      generalize (if 1 ≤ s.2.1 + 1 ∧ s.2.1 + 1 ≤ (n : ℤ) then lefts l u (s.2.1 + 1) else 0) = L
        at hf hl
      push_cast at hf
      change s.2.2 s.2.1 + 1 ≤ u s.2.1
      split_ifs at hb <;> omega
    · intro t r
      obtain ⟨t', c, hD, hr, hl, h⟩ := hrun s.2.1 hv hvx
      rw [ite_eq_right (lt_irrefl _), add_zero] at hl
      rcases h with ⟨_, hc⟩ | ⟨h, _⟩
      · subst hr
        have hr2 : r.2 = cut s.2.1 s.2.2 := hD.1.trans hc
        refine ⟨hD.2, fun y hy => ?_, fun y hy => ?_, hl.ge⟩
        · rw [hr2]
          exact ite_eq_left hy
        · rw [hr2]
          exact ite_eq_right (not_lt.2 hy)
      · exact absurd h (lt_irrefl _)
  · intro ws h
    obtain ⟨K, q, hK⟩ := all_walks a l (middle m a η) (fun _ => 0) 0 h
    refine ⟨K, fun k hk => ?_⟩
    have e : art a l (middle m a η) k = ([], q, (walks (a - 1) l ws fun _ => 0).2) := by
      unfold art
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [add_comm, Function.iterate_add_apply, hK]
      exact Function.iterate_fixed (by simp [artStep]) j
    rw [e]
    exact ⟨rfl, rfl⟩

end ArwPaired
