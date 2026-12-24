/-
Exponential tail of the walk from one particle on a finite graph (o.488).

A retained jump adds at most one active particle, another jump removes one. So before the next
jump the number of jumps made is at most one more than twice the number of retained ones. The
retention bits are read along the run which topples a chosen unstable site, at distinct places,
so they are independent.
-/
import HighDimSeeded.Lower.Cuts.Limit
import HighDimSeeded.Proofs.AdaptiveRead
import HighDimSeeded.Lower.Proofs.Shared.WalkHeld
import ArwDensity.StackProb

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {V : Type} [DecidableEq V] [Fintype V] {d : ℕ}

/-! ### The run which topples a chosen unstable site -/

/-- State, instruction counts and number of jumps. -/
private abbrev GS (V : Type) := (V → Option ℕ) × (V → ℕ) × ℕ

open scoped Classical in
private noncomputable def pick (η : V → Option ℕ) : Option V :=
  if h : ∃ y, 0 < actives (η y) then some h.choose else none

omit [DecidableEq V] in
private lemma pick_pos {η : V → Option ℕ} {y : V} (h : pick η = some y) : 0 < actives (η y) := by
  classical
  unfold pick at h
  split at h
  · rename_i he
    cases h
    exact he.choose_spec
  · simp at h

omit [DecidableEq V] in
private lemma pick_none {η : V → Option ℕ} (h : pick η = none) (y : V) : actives (η y) = 0 := by
  classical
  unfold pick at h
  split at h
  · simp at h
  · rename_i he
    exact Nat.eq_zero_of_not_pos fun hy => he ⟨y, hy⟩

/-- One step; a jump uses the retention bit `β s y`. -/
private noncomputable def gstep (nxt : V → Fin d × Bool → V) (ins : V → ℕ → Instr d)
    (β : GS V → V → Bool) (s : GS V) : GS V :=
  match pick s.1 with
  | none => s
  | some y => (useK nxt y (ins y (s.2.1 y)) (β s y) s.1, Function.update s.2.1 y (s.2.1 y + 1),
      s.2.2 + if ins y (s.2.1 y) = none then 0 else 1)

/-- The number of jumps among the used instructions. -/
private def nj (ins : V → ℕ → Instr d) (c : V → ℕ) : ℕ :=
  ∑ x, ((Finset.range (c x)).filter fun j => ins x j ≠ none).card

/-- The number of `true` among the first `j` bits. -/
private def cnt (v : ℕ → Bool) (j : ℕ) : ℕ := ((Finset.range j).filter fun i => v i = true).card

private lemma cnt_succ (v : ℕ → Bool) (j : ℕ) :
    cnt v (j + 1) = cnt v j + if v j = true then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

private lemma cnt_mono (v : ℕ → Bool) {i j : ℕ} (h : i ≤ j) : cnt v i ≤ cnt v j :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private lemma nj_update (ins : V → ℕ → Instr d) (c : V → ℕ) (y : V) :
    nj ins (Function.update c y (c y + 1)) = nj ins c + if ins y (c y) = none then 0 else 1 := by
  unfold nj
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
    ← Finset.add_sum_erase (s := Finset.univ)
      (fun x => ((Finset.range (c x)).filter fun j => ins x j ≠ none).card) (Finset.mem_univ y),
    Function.update_self]
  have h1 : ∑ x ∈ Finset.univ.erase y,
        ((Finset.range (Function.update c y (c y + 1) x)).filter fun j => ins x j ≠ none).card
      = ∑ x ∈ Finset.univ.erase y, ((Finset.range (c x)).filter fun j => ins x j ≠ none).card :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  have h2 : ((Finset.range (c y + 1)).filter fun j => ins y j ≠ none).card
      = ((Finset.range (c y)).filter fun j => ins y j ≠ none).card
        + if ins y (c y) = none then 0 else 1 := by
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : ins y (c y) = none
    · rw [ite_eq_right (by simpa using h), ite_eq_left h, add_zero]
    · rw [ite_eq_left h, ite_eq_right h, Finset.card_insert_of_notMem (by simp)]
  omega

private lemma sum_upd (η : V → Option ℕ) (y : V) (o : Option ℕ) :
    (∑ z, actives (Function.update η y o z)) + actives (η y) = (∑ z, actives (η z)) + actives o :=
        by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
    ← Finset.add_sum_erase (s := Finset.univ) (fun z => actives (η z)) (Finset.mem_univ y),
    Function.update_self]
  have : ∑ z ∈ Finset.univ.erase y, actives (Function.update η y o z)
      = ∑ z ∈ Finset.univ.erase y, actives (η z) :=
    Finset.sum_congr rfl fun z hz => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]
  omega

private lemma act_sleep (o : Option ℕ) : actives (sleepTry o) ≤ actives o := by
  rcases o with _ | (_ | _ | k) <;> simp [sleepTry, actives]

private lemma act_arrive (o : Option ℕ) : actives (arrive o) ≤ actives o + 2 := by
  rcases o with _ | k <;> simp [arrive, actives]

/-- One toppling of a site with an active particle: the number of active particles, and where
new active sites can appear. -/
private lemma use_bound (nxt : V → Fin d × Bool → V) (y : V) (ins : Instr d) (b : Bool)
    (η : V → Option ℕ) (hy : 0 < actives (η y)) :
    ((∑ z, actives (useK nxt y ins b η z)) + (if ins = none then 0 else 1)
        ≤ (∑ z, actives (η z)) + 2 * (if ins ≠ none ∧ b = true then 1 else 0)) ∧
    ∀ z, 0 < actives (useK nxt y ins b η z) →
      0 < actives (η z) ∨ ∃ e, ins = some e ∧ b = true ∧ z = nxt y e := by
  rcases ins with _ | e
  · have h1 := sum_upd η y (sleepTry (η y))
    have h2 := act_sleep (η y)
    refine ⟨?_, fun z hz => Or.inl ?_⟩
    · simp only [useK, ite_true, ne_eq, not_true_eq_false, false_and, ite_false]
      omega
    · simp only [useK] at hz
      by_cases h : z = y
      · exact h ▸ hy
      · rwa [Function.update_of_ne h] at hz
  · set η' := Function.update η y (some (actives (η y) - 1)) with hη'
    have h1 : (∑ z, actives (η' z)) + 1 = ∑ z, actives (η z) := by
      have h := sum_upd η y (some (actives (η y) - 1))
      have : actives (some (actives (η y) - 1)) = actives (η y) - 1 := rfl
      rw [this] at h
      rw [hη']
      omega
    have h3 : ∀ z, 0 < actives (η' z) → 0 < actives (η z) := by
      intro z hz
      by_cases h : z = y
      · exact h ▸ hy
      · rwa [hη', Function.update_of_ne h] at hz
    cases b
    · have hu : useK nxt y (some e) false η = η' := by simp [useK, hη']
      rw [hu]
      refine ⟨?_, fun z hz => Or.inl (h3 z hz)⟩
      simp only [reduceCtorEq, ite_false, ne_eq, not_false_eq_true, Bool.false_eq_true, and_false]
      omega
    · have hu : useK nxt y (some e) true η
          = Function.update η' (nxt y e) (arrive (η' (nxt y e))) := by simp [useK, hη']
      rw [hu]
      have h4 := sum_upd η' (nxt y e) (arrive (η' (nxt y e)))
      have h5 := act_arrive (η' (nxt y e))
      refine ⟨?_, fun z hz => ?_⟩
      · simp only [reduceCtorEq, ite_false, ne_eq, not_false_eq_true, and_self, ite_true]
        omega
      · by_cases h : z = nxt y e
        · exact Or.inr ⟨e, rfl, rfl, h⟩
        · rw [Function.update_of_ne h] at hz
          exact Or.inl (h3 z hz)

/-! ### The run driven by the bits `v` -/

variable (nxt : V → Fin d × Bool → V) (ins : V → ℕ → Instr d)

/-- The state after `t` steps when the `j`-th jump uses the bit `v j`. -/
private noncomputable def vrun (s₀ : GS V) (v : ℕ → Bool) (t : ℕ) : GS V :=
  (gstep nxt ins fun s _ => v s.2.2)^[t] s₀

/-- Active particles and jumps are bounded by the retained jumps, and so are the sites which
have been active. -/
private lemma vrun_inv (s₀ : GS V) (v : ℕ → Bool) (x : V) (h0 : s₀.2.2 = 0)
    (hs : (∑ z, actives (s₀.1 z)) ≤ 2) (hx : ∀ z, 0 < actives (s₀.1 z) → z = x) (t : ℕ) :
    (∑ z, actives ((vrun nxt ins s₀ v t).1 z)) + (vrun nxt ins s₀ v t).2.2
        ≤ 2 + 2 * cnt v (vrun nxt ins s₀ v t).2.2 ∧
    ∃ S : Finset V, S.card ≤ 1 + cnt v (vrun nxt ins s₀ v t).2.2 ∧
      ∀ t' ≤ t, ∀ z, 0 < actives ((vrun nxt ins s₀ v t').1 z) → z ∈ S := by
  induction t with
  | zero =>
    have e0 : vrun nxt ins s₀ v 0 = s₀ := rfl
    refine ⟨by rw [e0, h0]; omega, {x}, by simp, fun t' ht' z hz => ?_⟩
    obtain rfl : t' = 0 := by omega
    exact Finset.mem_singleton.2 (hx z hz)
  | succ t ih =>
    obtain ⟨h1, S, hS, hmem⟩ := ih
    have hstep : vrun nxt ins s₀ v (t + 1)
        = gstep nxt ins (fun s _ => v s.2.2) (vrun nxt ins s₀ v t) :=
      Function.iterate_succ_apply' ..
    set s := vrun nxt ins s₀ v t with hsdef
    have key : (∑ z, actives ((vrun nxt ins s₀ v (t + 1)).1 z)) + (vrun nxt ins s₀ v (t + 1)).2.2
          ≤ 2 + 2 * cnt v (vrun nxt ins s₀ v (t + 1)).2.2 ∧
        ∃ S' : Finset V, S'.card ≤ 1 + cnt v (vrun nxt ins s₀ v (t + 1)).2.2 ∧ S ⊆ S' ∧
          ∀ z, 0 < actives ((vrun nxt ins s₀ v (t + 1)).1 z) → z ∈ S' := by
      rw [hstep]
      rcases hp : pick s.1 with _ | y
      · have : gstep nxt ins (fun s _ => v s.2.2) s = s := by simp only [gstep, hp]
        rw [this]
        exact ⟨h1, S, hS, subset_rfl, fun z hz => hmem t le_rfl z hz⟩
      · have hy := pick_pos hp
        have hn : gstep nxt ins (fun s _ => v s.2.2) s
            = (useK nxt y (ins y (s.2.1 y)) (v s.2.2) s.1,
              Function.update s.2.1 y (s.2.1 y + 1),
              s.2.2 + if ins y (s.2.1 y) = none then 0 else 1) := by simp only [gstep, hp]
        rw [hn]
        obtain ⟨hb, hnew⟩ := use_bound nxt y (ins y (s.2.1 y)) (v s.2.2) s.1 hy
        rcases hi : ins y (s.2.1 y) with _ | e
        · rw [hi] at hb hnew
          simp only [ite_true, add_zero]
          simp only [ite_true, ne_eq, not_true_eq_false, false_and, ite_false, mul_zero, add_zero]
            at hb
          refine ⟨by omega, S, hS, subset_rfl, fun z hz => ?_⟩
          rcases hnew z hz with h | ⟨e, he, -⟩
          · exact hmem t le_rfl z h
          · simp at he
        · rw [hi] at hb hnew
          simp only [reduceCtorEq, ite_false]
          simp only [reduceCtorEq, ite_false, ne_eq, not_false_eq_true, true_and] at hb
          rw [cnt_succ]
          refine ⟨by omega, ?_⟩
          by_cases hv : v s.2.2 = true
          · refine ⟨insert (nxt y e) S, ?_, Finset.subset_insert _ _, fun z hz => ?_⟩
            · have := Finset.card_insert_le (nxt y e) S
              rw [ite_eq_left hv]
              omega
            · rcases hnew z hz with h | ⟨e', he, -, hz'⟩
              · exact Finset.mem_insert_of_mem (hmem t le_rfl z h)
              · cases he
                rw [hz']
                exact Finset.mem_insert_self _ _
          · refine ⟨S, by rw [ite_eq_right hv]; omega, subset_rfl, fun z hz => ?_⟩
            rcases hnew z hz with h | ⟨e', -, hb', -⟩
            · exact hmem t le_rfl z h
            · exact absurd hb' hv
    obtain ⟨k1, S', k2, k3, k4⟩ := key
    refine ⟨k1, S', k2, fun t' ht' z hz => ?_⟩
    rcases Nat.lt_or_ge t' (t + 1) with h | h
    · exact k3 (hmem t' (by omega) z hz)
    · obtain rfl : t' = t + 1 := by omega
      exact k4 z hz

/-! ### The bits of the retention family are read at distinct places -/

/-- Step `t` of the run is the jump number `n`. -/
private def JumpAt (s₀ : GS V) (v : ℕ → Bool) (n t : ℕ) (q : V × ℕ) : Prop :=
  (vrun nxt ins s₀ v t).2.2 = n ∧ pick (vrun nxt ins s₀ v t).1 = some q.1 ∧
    q.2 = (vrun nxt ins s₀ v t).2.1 q.1 ∧ ins q.1 q.2 ≠ none

private lemma vrun_mono (s₀ : GS V) (v : ℕ → Bool) (x : V) {t t' : ℕ} (h : t ≤ t') :
    (vrun nxt ins s₀ v t).2.2 ≤ (vrun nxt ins s₀ v t').2.2 ∧
      (vrun nxt ins s₀ v t).2.1 x ≤ (vrun nxt ins s₀ v t').2.1 x := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | step _ ih =>
    rename_i m _
    have hs : vrun nxt ins s₀ v (m + 1)
        = gstep nxt ins (fun s _ => v s.2.2) (vrun nxt ins s₀ v m) :=
      Function.iterate_succ_apply' ..
    refine ⟨ih.1.trans ?_, ih.2.trans ?_⟩ <;> rw [Nat.succ_eq_add_one, hs] <;> unfold gstep <;>
      split
    · exact le_rfl
    · exact Nat.le_add_right _ _
    · exact le_rfl
    · rename_i y _
      dsimp only
      rw [Function.update_apply]
      split_ifs with h
      · subst h
        exact Nat.le_succ _
      · exact le_rfl

/-- The run up to jump number `n` uses only the bits before `n`. -/
private lemma vrun_congr (s₀ : GS V) (v w : ℕ → Bool) (x : V) (n : ℕ) (h : ∀ i < n, v i = w i)
    (t : ℕ) (ht : (vrun nxt ins s₀ v t).2.2 ≤ n) : vrun nxt ins s₀ w t = vrun nxt ins s₀ v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hle := (vrun_mono nxt ins s₀ v x (Nat.le_succ t)).1
    have e := ih (hle.trans ht)
    have hv : vrun nxt ins s₀ v (t + 1)
        = gstep nxt ins (fun s _ => v s.2.2) (vrun nxt ins s₀ v t) :=
      Function.iterate_succ_apply' ..
    have hw : vrun nxt ins s₀ w (t + 1)
        = gstep nxt ins (fun s _ => w s.2.2) (vrun nxt ins s₀ w t) :=
      Function.iterate_succ_apply' ..
    rw [hv] at ht ⊢
    rw [hw, e]
    revert ht
    unfold gstep
    rcases hp : pick (vrun nxt ins s₀ v t).1 with _ | y
    · simp
    · dsimp only
      intro ht
      rcases hi : ins y ((vrun nxt ins s₀ v t).2.1 y) with _ | a
      · simp [useK]
      · rw [hi] at ht
        simp only [reduceCtorEq, ite_false] at ht
        rw [h _ (by omega)]

open scoped Classical in
private noncomputable def loc (s₀ : GS V) (v : ℕ → Bool) (n : ℕ) : Option (V × ℕ) :=
  if h : ∃ q : V × ℕ, ∃ t, JumpAt nxt ins s₀ v n t q then some h.choose else none

private lemma jumpAt_next (s₀ : GS V) (v : ℕ → Bool) {n t : ℕ} {q : V × ℕ}
    (h : JumpAt nxt ins s₀ v n t q) :
    (vrun nxt ins s₀ v (t + 1)).2.2 = n + 1 ∧ (vrun nxt ins s₀ v (t + 1)).2.1 q.1 = q.2 + 1 := by
  have hv : vrun nxt ins s₀ v (t + 1)
      = gstep nxt ins (fun s _ => v s.2.2) (vrun nxt ins s₀ v t) :=
    Function.iterate_succ_apply' ..
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [h3] at h4
  rw [hv]
  unfold gstep
  rw [h2]
  dsimp only
  rw [ite_eq_right h4, Function.update_self, h1, h3]
  exact ⟨rfl, rfl⟩

private lemma jumpAt_unique (s₀ : GS V) (v : ℕ → Bool) (x : V) {n t t' : ℕ} {q q' : V × ℕ}
    (h : JumpAt nxt ins s₀ v n t q) (h' : JumpAt nxt ins s₀ v n t' q') : q = q' := by
  have key : ∀ {a b : ℕ} {r r' : V × ℕ}, JumpAt nxt ins s₀ v n a r →
      JumpAt nxt ins s₀ v n b r' → a < b → False := by
    intro a b r r' ha hb hab
    have h1 := (vrun_mono nxt ins s₀ v x (Nat.succ_le_of_lt hab)).1
    rw [Nat.succ_eq_add_one, (jumpAt_next nxt ins s₀ v ha).1, hb.1] at h1
    omega
  rcases lt_trichotomy t t' with hlt | rfl | hlt
  · exact (key h h' hlt).elim
  · have h1 : q.1 = q'.1 := Option.some.inj (h.2.1.symm.trans h'.2.1)
    exact Prod.ext h1 (by rw [h.2.2.1, h'.2.2.1, h1])
  · exact (key h' h hlt).elim

private lemma loc_eq (s₀ : GS V) (v : ℕ → Bool) (x : V) {n t : ℕ} {q : V × ℕ}
    (h : JumpAt nxt ins s₀ v n t q) : loc nxt ins s₀ v n = some q := by
  unfold loc
  have he : ∃ q : V × ℕ, ∃ t, JumpAt nxt ins s₀ v n t q := ⟨q, t, h⟩
  rw [dite_eq_left he]
  obtain ⟨t', ht'⟩ := he.choose_spec
  rw [jumpAt_unique nxt ins s₀ v x ht' h]

/-- Two different jumps read different places. -/
private lemma loc_ne (s₀ : GS V) (v : ℕ → Bool) (x : V) {m n : ℕ} {q : V × ℕ} (hmn : m < n)
    (hm : loc nxt ins s₀ v m = some q) : loc nxt ins s₀ v n ≠ some q := by
  classical
  intro hn
  have get : ∀ k, loc nxt ins s₀ v k = some q → ∃ t, JumpAt nxt ins s₀ v k t q := by
    intro k hk
    unfold loc at hk
    split at hk
    · rename_i he
      rw [← Option.some.inj hk]
      exact he.choose_spec
    · simp at hk
  obtain ⟨a, ha⟩ := get m hm
  obtain ⟨b, hb⟩ := get n hn
  have hab : a < b := by
    by_contra hc
    have := (vrun_mono nxt ins s₀ v x (not_lt.1 hc)).1
    rw [ha.1, hb.1] at this
    omega
  have h1 := (vrun_mono nxt ins s₀ v q.1 (Nat.succ_le_of_lt hab)).2
  rw [Nat.succ_eq_add_one, (jumpAt_next nxt ins s₀ v ha).2, ← hb.2.2.1] at h1
  omega

private def ext {n : ℕ} (w : Fin n → Bool) : ℕ → Bool :=
  fun i => if h : i < n then w ⟨i, h⟩ else false

/-- A bound on the second coordinate of the first `N` places. -/
private noncomputable def cap (s₀ : GS V) (N : ℕ) : ℕ :=
  (Finset.range N).sup fun n =>
    Finset.univ.sup fun w : Fin n → Bool => (loc nxt ins s₀ (ext w) n).elim 0 fun q => q.2 + 1

/-- The place where jump number `n` reads its bit; beyond `N` a place which no jump uses. -/
private noncomputable def place (s₀ : GS V) (x : V) (N n : ℕ) (w : Fin n → Bool) : V × ℕ :=
  if n < N then (loc nxt ins s₀ (ext w) n).getD (x, cap nxt ins s₀ N + n)
  else (x, cap nxt ins s₀ N + n)

private lemma loc_ext (s₀ : GS V) (v : ℕ → Bool) (x : V) (n : ℕ) :
    loc nxt ins s₀ (ext fun i : Fin n => v i.val) n = loc nxt ins s₀ v n := by
  have hb : ∀ i < n, v i = ext (fun i : Fin n => v i.val) i := fun i hi => by simp [ext, hi]
  have hJ : ∀ (v w : ℕ → Bool), (∀ i < n, v i = w i) → ∀ t q,
      JumpAt nxt ins s₀ v n t q → JumpAt nxt ins s₀ w n t q := by
    intro v w h t q hq
    unfold JumpAt
    rw [vrun_congr nxt ins s₀ v w x n h t hq.1.le]
    exact hq
  unfold loc
  have : (fun q : V × ℕ => ∃ t, JumpAt nxt ins s₀ (ext fun i : Fin n => v i.val) n t q)
      = fun q => ∃ t, JumpAt nxt ins s₀ v n t q := by
    funext q
    exact propext ⟨fun ⟨t, h⟩ => ⟨t, hJ _ _ (fun i hi => (hb i hi).symm) t q h⟩,
      fun ⟨t, h⟩ => ⟨t, hJ _ _ hb t q h⟩⟩
  have key : ∀ (P Q : V × ℕ → Prop) {_ : Decidable (∃ q, P q)} {_ : Decidable (∃ q, Q q)}, P = Q →
      (if h : ∃ q, P q then some h.choose else none)
        = (if h : ∃ q, Q q then some h.choose else none) := by
    intro P Q _ _ h
    subst h
    congr
  exact key _ _ this

private lemma place_injective (s₀ : GS V) (x : V) (N : ℕ) (v : ℕ → Bool) :
    Function.Injective fun n => place nxt ins s₀ x N n fun i => v i.val := by
  have hcap : ∀ n < N, ∀ q, loc nxt ins s₀ v n = some q → q.2 < cap nxt ins s₀ N := by
    intro n hn q hq
    rw [← loc_ext nxt ins s₀ v x] at hq
    refine Nat.lt_of_succ_le (le_trans ?_ (Finset.le_sup (Finset.mem_range.2 hn)))
    refine le_trans ?_ (Finset.le_sup (Finset.mem_univ fun i : Fin n => v i.val))
    rw [hq]
    exact le_rfl
  have form : ∀ n, (∃ q, n < N ∧ loc nxt ins s₀ v n = some q ∧
        place nxt ins s₀ x N n (fun i => v i.val) = q) ∨
      place nxt ins s₀ x N n (fun i => v i.val) = (x, cap nxt ins s₀ N + n) := by
    intro n
    unfold place
    split_ifs with h
    · rw [loc_ext nxt ins s₀ v x]
      rcases hq : loc nxt ins s₀ v n with _ | q
      · exact Or.inr rfl
      · exact Or.inl ⟨q, h, rfl, rfl⟩
    · exact Or.inr rfl
  intro m n hmn
  change place nxt ins s₀ x N m _ = place nxt ins s₀ x N n _ at hmn
  rcases form m with ⟨q, hm, hq, e⟩ | e <;> rcases form n with ⟨q', hn, hq', e'⟩ | e' <;>
    rw [e, e'] at hmn
  · subst hmn
    rcases lt_trichotomy m n with h | h | h
    · exact absurd hq' (loc_ne nxt ins s₀ v x h hq)
    · exact h
    · exact absurd hq (loc_ne nxt ins s₀ v x h hq')
  · have := hcap m hm q hq
    have h2 : q.2 = cap nxt ins s₀ N + n := by rw [hmn]
    omega
  · have := hcap n hn q' hq'
    have h2 : q'.2 = cap nxt ins s₀ N + m := by rw [← hmn]
    omega
  · have := (Prod.ext_iff.1 hmn).2
    dsimp only at this
    omega

/-! ### The run which reads its bits from the retention family -/

/-- The state after `t` steps when each jump uses the retention bit of its own instruction. -/
private noncomputable def krun (keep : V → ℕ → Bool) (s₀ : GS V) (t : ℕ) : GS V :=
  (gstep nxt ins fun s y => keep y (s.2.1 y))^[t] s₀

/-- If too few of the first `N` bits read are `true`, the run makes at most `N` jumps and is the
run driven by those bits. -/
private lemma krun_eq (keep : V → ℕ → Bool) (s₀ : GS V) (x : V) (h0 : s₀.2.2 = 0)
    (hs : (∑ z, actives (s₀.1 z)) ≤ 2) (hx : ∀ z, 0 < actives (s₀.1 z) → z = x) (N : ℕ)
    (v : ℕ → Bool)
    (hv : v = adaptRead (place nxt ins s₀ x N) fun q : V × ℕ => keep q.1 q.2)
    (hN : 1 + 2 * cnt v N < N) (t : ℕ) :
    krun nxt ins keep s₀ t = vrun nxt ins s₀ v t ∧ (vrun nxt ins s₀ v t).2.2 ≤ N := by
  induction t with
  | zero => exact ⟨rfl, by simp [vrun, h0]⟩
  | succ t ih =>
    obtain ⟨e, hle⟩ := ih
    have hk : krun nxt ins keep s₀ (t + 1)
        = gstep nxt ins (fun s y => keep y (s.2.1 y)) (krun nxt ins keep s₀ t) :=
      Function.iterate_succ_apply' ..
    have hvs : vrun nxt ins s₀ v (t + 1)
        = gstep nxt ins (fun s _ => v s.2.2) (vrun nxt ins s₀ v t) :=
      Function.iterate_succ_apply' ..
    rw [hk, hvs, e]
    have inv := (vrun_inv nxt ins s₀ v x h0 hs hx t).1
    set s := vrun nxt ins s₀ v t with hsdef
    unfold gstep
    rcases hp : pick s.1 with _ | y
    · exact ⟨rfl, hle⟩
    dsimp only
    rcases hi : ins y (s.2.1 y) with _ | a
    · exact ⟨by simp [useK], by simpa using hle⟩
    have hy := pick_pos hp
    have hpos : 0 < ∑ z, actives (s.1 z) :=
      Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y, Finset.mem_univ y, hy⟩
    have hlt : s.2.2 < N := by
      rcases hle.lt_or_eq with h | h
      · exact h
      · rw [h] at inv
        omega
    have hj : JumpAt nxt ins s₀ v s.2.2 t (y, s.2.1 y) :=
      ⟨rfl, hp, rfl, by rw [hi]; exact Option.some_ne_none a⟩
    have hbit : v s.2.2 = keep y (s.2.1 y) := by
      have h1 : v s.2.2 = keep (place nxt ins s₀ x N s.2.2 fun i => v i.val).1
          (place nxt ins s₀ x N s.2.2 fun i => v i.val).2 := by
        conv_lhs => rw [hv, adaptRead]
        rw [← hv]
      rw [h1, place, ite_eq_left hlt, loc_ext nxt ins s₀ v x, loc_eq nxt ins s₀ v x hj]
      rfl
    refine ⟨by rw [hbit], ?_⟩
    simp only [reduceCtorEq, ite_false]
    omega

/-! ### The greedy list and the walk -/

private noncomputable def s0 (x : V) (a : V → Bool) : GS V :=
  (initK (Finsupp.single x 1) a, fun _ => 0, 0)

private lemma s0_ok (x : V) (a : V → Bool) : (∑ z, actives ((s0 x a).1 z)) ≤ 2 ∧
    ∀ z, 0 < actives ((s0 x a).1 z) → z = x := by
  have hz : ∀ z, z ≠ x → actives ((s0 x a).1 z) = 0 := by
    intro z hz
    simp only [s0, initK, Finsupp.single_apply, ite_eq_right (Ne.symm hz), Function.iterate_zero,
        id_eq]
    split_ifs <;> rfl
  refine ⟨?_, fun z h => ?_⟩
  · rw [Finset.sum_eq_single x (fun z _ h => hz z h) (by simp)]
    simp only [s0, initK, Finsupp.single_eq_same, Function.iterate_one]
    split_ifs <;> simp [arrive, actives]
  · by_contra hne
    rw [hz z hne] at h
    omega

variable (κ : KEnvV V d) (x : V)

private noncomputable def gl : ℕ → List V
  | 0 => []
  | t + 1 => gl t ++
      (pick (krun nxt κ.1.2 κ.2 (s0 x κ.1.1) t).1).toList

omit [Fintype V] in
private lemma legal_snoc (α : V →₀ ℕ) (l : List V) (y : V) (hl : LegalK nxt α κ l)
    (hy : 0 < actives ((runListK nxt α κ l).1 y)) : LegalK nxt α κ (l ++ [y]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  rcases (Nat.lt_succ_iff.1 hk).lt_or_eq with h | h
  · rw [List.take_append_of_le_length h.le, List.getElem_append_left h]
    exact hl k h
  · subst h
    simpa using hy

/-- The greedy list is legal and runs like the greedy run. -/
private lemma gl_spec (t : ℕ) :
    LegalK nxt (Finsupp.single x 1) κ (gl nxt κ x t) ∧
    runListK nxt (Finsupp.single x 1) κ (gl nxt κ x t)
      = ((krun nxt κ.1.2 κ.2 (s0 x κ.1.1) t).1, (krun nxt κ.1.2 κ.2 (s0 x κ.1.1) t).2.1) ∧
    (krun nxt κ.1.2 κ.2 (s0 x κ.1.1) t).2.2
      = nj κ.1.2 (krun nxt κ.1.2 κ.2 (s0 x κ.1.1) t).2.1 ∧
    ∀ y, (gl nxt κ x t).count y = (krun nxt κ.1.2 κ.2 (s0 x κ.1.1) t).2.1 y := by
  induction t with
  | zero =>
    refine ⟨fun k hk => absurd hk (by simp [gl]), rfl, ?_, fun y => by simp [gl, krun, s0]⟩
    simp [krun, s0, nj]
  | succ t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hk : krun nxt κ.1.2 κ.2 (s0 x κ.1.1) (t + 1)
        = gstep nxt κ.1.2 (fun s y => κ.2 y (s.2.1 y)) (krun nxt κ.1.2 κ.2 (s0 x κ.1.1) t) :=
      Function.iterate_succ_apply' ..
    set s := krun nxt κ.1.2 κ.2 (s0 x κ.1.1) t with hs
    rcases hp : pick s.1 with _ | y
    · have e1 : gl nxt κ x (t + 1) = gl nxt κ x t := by simp [gl, ← hs, hp]
      have e2 : gstep nxt κ.1.2 (fun s y => κ.2 y (s.2.1 y)) s = s := by simp only [gstep, hp]
      rw [e1, hk, e2]
      exact ⟨h1, h2, h3, h4⟩
    · have e1 : gl nxt κ x (t + 1) = gl nxt κ x t ++ [y] := by simp [gl, ← hs, hp]
      have e2 : gstep nxt κ.1.2 (fun s y => κ.2 y (s.2.1 y)) s
          = (useK nxt y (κ.1.2 y (s.2.1 y)) (κ.2 y (s.2.1 y)) s.1,
            Function.update s.2.1 y (s.2.1 y + 1),
            s.2.2 + if κ.1.2 y (s.2.1 y) = none then 0 else 1) := by simp only [gstep, hp]
      rw [e1, hk, e2]
      refine ⟨legal_snoc nxt κ _ _ _ h1 (by rw [h2]; exact pick_pos hp), ?_, ?_, fun z => ?_⟩
      · have : runListK nxt (Finsupp.single x 1) κ (gl nxt κ x t ++ [y])
            = toppleK nxt κ (runListK nxt (Finsupp.single x 1) κ (gl nxt κ x t)) y := by
          simp [runListK, List.foldl_append]
        rw [this, h2]
        rfl
      · dsimp only
        rw [nj_update, h3]
      · dsimp only
        rw [List.count_append, h4, List.count_singleton, Function.update_apply]
        by_cases h : z = y
        · subst h
          simp
        · simp [h, Ne.symm h]

private lemma gl_take (T k : ℕ) (hk : k ≤ (gl nxt κ x T).length) :
    ∃ t ≤ T, (gl nxt κ x T).take k = gl nxt κ x t := by
  induction T with
  | zero => exact ⟨0, le_rfl, by simp [gl]⟩
  | succ T ih =>
    by_cases h : k ≤ (gl nxt κ x T).length
    · obtain ⟨t, ht, e⟩ := ih h
      exact ⟨t, ht.trans (Nat.le_succ T), by rw [gl, List.take_append_of_le_length h, e]⟩
    · refine ⟨T + 1, le_rfl, List.take_of_length_le ?_⟩
      have : (gl nxt κ x (T + 1)).length ≤ (gl nxt κ x T).length + 1 := by
        rw [gl, List.length_append]
        rcases pick (krun nxt κ.1.2 κ.2 (s0 x κ.1.1) T).1 with _ | y <;> simp
      omega

private lemma jumpCount_univ (l : List V) : jumpCountK κ l = nj κ.1.2 fun y => l.count y := by
  unfold jumpCountK nj
  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
  rw [List.count_eq_zero_of_not_mem (by simpa using hy)]
  simp

/-- If a stabilizing list exists, the greedy list is one for some length. -/
private lemma gl_stops (least : LeastWStmt)
    (hst : ∃ l, LegalW nxt Set.univ ∅ (Finsupp.single x 1) κ l ∧
      StableW nxt Set.univ ∅ (Finsupp.single x 1) κ l) :
    ∃ T, LegalW nxt Set.univ ∅ (Finsupp.single x 1) κ (gl nxt κ x T) ∧
      StableW nxt Set.univ ∅ (Finsupp.single x 1) κ (gl nxt κ x T) := by
  obtain ⟨l, hl, hs⟩ := hst
  have dom := (least V d nxt Set.univ ∅ _ κ l hl hs).1
  have legalW : ∀ l', LegalK nxt (Finsupp.single x 1) κ l' →
      LegalW nxt Set.univ ∅ (Finsupp.single x 1) κ l' := fun l' h k hk =>
    ⟨Set.mem_univ _, by simpa [keepsW] using h k hk⟩
  have grow : ∀ t, pick (krun nxt κ.1.2 κ.2 (s0 x κ.1.1) t).1 = none ∨
      t + 1 ≤ (gl nxt κ x (t + 1)).length := by
    intro t
    induction t with
    | zero =>
      rcases hp : pick (krun nxt κ.1.2 κ.2 (s0 x κ.1.1) 0).1 with _ | y
      · exact Or.inl rfl
      · exact Or.inr (by simp [gl, hp])
    | succ t ih =>
      rcases hp : pick (krun nxt κ.1.2 κ.2 (s0 x κ.1.1) (t + 1)).1 with _ | y
      · exact Or.inl rfl
      refine Or.inr ?_
      rcases ih with h | h
      · have : krun nxt κ.1.2 κ.2 (s0 x κ.1.1) (t + 1) = krun nxt κ.1.2 κ.2 (s0 x κ.1.1) t := by
          refine (Function.iterate_succ_apply' ..).trans ?_
          change gstep nxt κ.1.2 _ (krun nxt κ.1.2 κ.2 (s0 x κ.1.1) t) = _
          simp only [gstep, h]
        rw [this, h] at hp
        simp at hp
      · rw [gl, List.length_append, hp]
        simpa using h
  have len : ∀ t, (gl nxt κ x t).length ≤ l.length := fun t =>
    (List.subperm_ext_iff.2 fun y _ =>
      dom _ (legalW _ (gl_spec nxt κ x t).1) y).length_le
  refine ⟨l.length, legalW _ (gl_spec nxt κ x _).1, fun y _ => ?_⟩
  rcases grow l.length with h | h
  · rw [(gl_spec nxt κ x _).2.1]
    simp [pick_none h y, keepsW]
  · have := len (l.length + 1)
    omega

/-- The deterministic half: if too few of the first `N` bits are `true`, the walk makes at most
`N` jumps and visits at most one more site than there are `true` bits. -/
private lemma walk_bound (least : LeastWStmt)
    (hst : ∃ l, LegalW nxt Set.univ ∅ (Finsupp.single x 1) κ l ∧
      StableW nxt Set.univ ∅ (Finsupp.single x 1) κ l) (N : ℕ) (v : ℕ → Bool)
    (hv : v = adaptRead (place nxt κ.1.2 (s0 x κ.1.1) x N) fun q : V × ℕ => κ.2 q.1 q.2)
    (hN : 1 + 2 * cnt v N < N) :
    JK nxt (Finsupp.single x 1) κ ≤ (N : ℕ∞) ∧
      RK nxt (Finsupp.single x 1) κ ≤ ((1 + cnt v N : ℕ) : ℕ∞) := by
  obtain ⟨T, hl, hs⟩ := gl_stops nxt κ x least hst
  obtain ⟨dom, -, vis⟩ := least V d nxt Set.univ ∅ _ κ _ hl hs
  have h0 : (s0 x κ.1.1).2.2 = 0 := rfl
  have ok := s0_ok x κ.1.1
  have eq := fun t => krun_eq nxt κ.1.2 κ.2 (s0 x κ.1.1) x h0 ok.1 ok.2 N v hv hN t
  have legalW : ∀ l', LegalK nxt (Finsupp.single x 1) κ l' →
      LegalW nxt Set.univ ∅ (Finsupp.single x 1) κ l' := fun l' h k hk =>
    ⟨Set.mem_univ _, by simpa [keepsW] using h k hk⟩
  constructor
  · refine iSup₂_le fun l' hl' => Nat.cast_le.2 ?_
    have h1 : jumpCountK κ l' ≤ jumpCountK κ (gl nxt κ x T) := by
      rw [jumpCount_univ, jumpCount_univ]
      exact Finset.sum_le_sum fun y _ => Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.range_mono (dom l' (legalW l' hl') y)))
    have h2 : jumpCountK κ (gl nxt κ x T) = (krun nxt κ.1.2 κ.2 (s0 x κ.1.1) T).2.2 := by
      rw [jumpCount_univ, (gl_spec nxt κ x T).2.2.1]
      exact congrArg _ (funext fun y => (gl_spec nxt κ x T).2.2.2 y)
    rw [h2, (eq T).1] at h1
    exact h1.trans (eq T).2
  · obtain ⟨-, S, hS, hmem⟩ := vrun_inv nxt κ.1.2 (s0 x κ.1.1) v x h0 ok.1 ok.2 T
    have sub : VisitedK nxt (Finsupp.single x 1) κ ⊆ (S : Set V) := by
      rintro y ⟨l', hl', hy⟩
      have hW : y ∈ VisitedW nxt Set.univ ∅ (Finsupp.single x 1) κ :=
        ⟨Set.mem_univ _, l', legalW l' hl', hy⟩
      obtain ⟨-, k, hk, hpos⟩ := (vis y).1 hW
      obtain ⟨t, ht, e⟩ := gl_take nxt κ x T k hk
      rw [e, (gl_spec nxt κ x t).2.1, (eq t).1] at hpos
      exact hmem t ht y hpos
    refine (Set.encard_le_encard sub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.2 (hS.trans (Nat.add_le_add_left (cnt_mono v (eq T).2) 1))

/-! ### Measurability and the probability -/

/-- At least `k` of the first `N` independent bits are `true`. -/
private lemma bits_le (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (N k : ℕ) :
    Measure.infinitePi (fun _ : ℕ => coin01 p) {v | k ≤ cnt v N}
      ≤ ENNReal.ofReal (2 ^ N * p ^ k) := by
  have h1 : coin01 p {true} = ENNReal.ofReal p := by
    unfold coin01 coin
    rw [min_eq_left hp.2, max_eq_right hp.1]
    simp
  have sub : {v : ℕ → Bool | k ≤ cnt v N}
      ⊆ ⋃ S ∈ (Finset.range N).powersetCard k, Set.pi (S : Set ℕ) fun _ => {true} := by
    intro v hv
    obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq (show k ≤ cnt v N from hv)
    refine Set.mem_iUnion₂.2 ⟨S, Finset.mem_powersetCard.2
      ⟨hS.trans (Finset.filter_subset _ _), hc⟩, fun i hi => ?_⟩
    exact (Finset.mem_filter.1 (hS hi)).2
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have each : ∀ S ∈ (Finset.range N).powersetCard k,
      Measure.infinitePi (fun _ : ℕ => coin01 p) (Set.pi (S : Set ℕ) fun _ => {true})
        = ENNReal.ofReal (p ^ k) := by
    intro S hS
    rw [Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton true,
      Finset.prod_const, (Finset.mem_powersetCard.1 hS).2, h1, ENNReal.ofReal_pow hp.1]
  rw [Finset.sum_congr rfl each, Finset.sum_const, Finset.card_powersetCard, Finset.card_range,
    nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num
  exact_mod_cast Nat.choose_le_two_pow N k

private lemma arith (p : ℝ) (hp : p ∈ Set.Ico (0 : ℝ) (1 / 8)) (m : ℕ) :
    (2 : ℝ) ^ m * p ^ (m / 2) ≤ 3 * (3 / 4) ^ m ∧ (2 : ℝ) ^ (2 * m) * p ^ m ≤ 3 * (3 / 4) ^ m := by
  have h8 : p ≤ 1 / 8 := hp.2.le
  have half : ∀ i : ℕ, (4 : ℝ) ^ i * p ^ i ≤ (1 / 2) ^ i := fun i => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) hp.1) (by linarith) i
  constructor
  · obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [Nat.mul_div_cancel_left i two_pos, pow_mul, pow_mul]
      norm_num only
      refine (half i).trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (1 : ℝ) / 2 ≤ 9 / 16)
        i).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
    · rw [show (2 * i + 1) / 2 = i by omega, pow_succ, pow_succ, pow_mul, pow_mul]
      norm_num only
      have h := (half i).trans (pow_le_pow_left₀ (by norm_num)
        (by norm_num : (1 : ℝ) / 2 ≤ 9 / 16) i)
      have h0 : (0 : ℝ) ≤ (9 / 16) ^ i := by positivity
      nlinarith
  · rw [pow_mul]
    norm_num only
    refine (half m).trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (1 : ℝ) / 2 ≤ 3 / 4)
      m).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))

theorem TorusTailStmt_holds : TorusTailStmt := by
  intro least exists_ V _ _ d nxt lam r p hd hlam hr hp x m
  have hp1 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (coin r) := by
    have hc : coin r = coin01 r := by
      unfold coin01
      rw [min_eq_left hr.2, max_eq_right hr.1]
    rw [hc]
    infer_instance
  set α : V →₀ ℕ := Finsupp.single x 1 with hα
  have stab := exists_ V d nxt lam r p hd hlam hr ⟨hp.1, by linarith [hp.2]⟩ Set.univ ∅ α
  have eq := WalkHeld.lt_JK_ae_eq (lam := lam) (r := r) (p := p) nxt α hd hlam hr
    ⟨hp.1, by linarith [hp.2]⟩ m
  unfold lawKV at stab eq ⊢
  set μz := (Measure.infinitePi fun _ : V => coin r).prod
    (Measure.infinitePi fun _ : V => Measure.infinitePi fun _ : ℕ => instrLaw d lam) with hμz
  set μk := Measure.infinitePi fun _ : V => Measure.infinitePi fun _ : ℕ => coin01 p with hμk
  have hcur : μk = (Measure.infinitePi fun _ : V × ℕ => coin01 p).map
      (MeasurableEquiv.curry V ℕ Bool) := (Measure.infinitePi_map_curry fun _ _ => coin01 p).symm
  have bound : ∀ (A : Set (KEnvV V d)), MeasurableSet A → ∀ N k : ℕ,
      (∀ κ, (∃ l, LegalW nxt Set.univ ∅ α κ l ∧ StableW nxt Set.univ ∅ α κ l) → κ ∈ A →
        k ≤ cnt (adaptRead (place nxt κ.1.2 (s0 x κ.1.1) x N)
          fun q : V × ℕ => κ.2 q.1 q.2) N) →
      (μz.prod μk) A ≤ ENNReal.ofReal (2 ^ N * p ^ k) := by
    intro A hA N k h
    rw [Measure.prod_apply hA]
    have key : ∀ᵐ z ∂μz, μk (Prod.mk z ⁻¹' A) ≤ ENNReal.ofReal (2 ^ N * p ^ k) := by
      filter_upwards [Measure.ae_ae_of_ae_prod stab] with z hz
      set f := place nxt z.2 (s0 x z.1) x N with hf
      have h1 : μk (Prod.mk z ⁻¹' A)
          ≤ μk {keep | k ≤ cnt (adaptRead f fun q : V × ℕ => keep q.1 q.2) N} :=
        measure_mono_ae (hz.mono fun keep hk hmem => h (z, keep) hk hmem)
      refine h1.trans ?_
      rw [hcur, MeasurableEquiv.map_apply]
      have e : (MeasurableEquiv.curry V ℕ Bool) ⁻¹'
            {keep | k ≤ cnt (adaptRead f fun q : V × ℕ => keep q.1 q.2) N}
          = adaptRead f ⁻¹' {v | k ≤ cnt v N} := rfl
      rw [e]
      refine (Measure.le_map_apply (measurable_adaptRead_fin f).aemeasurable _).trans ?_
      rw [AdaptiveReadStmt_holds (V × ℕ) Bool (coin01 p) f
        (place_injective nxt z.2 (s0 x z.1) x N)]
      exact bits_le p hp1 N k
    refine (lintegral_mono_ae key).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  constructor
  · refine (bound _ (WalkHeld.measurable_RK nxt α
      (MeasurableSet.of_discrete (s := {k : ℕ∞ | (m : ℕ∞) < k}))) (2 * m) m fun κ hst hA =>
          ?_).trans
      (ENNReal.ofReal_le_ofReal (arith p hp m).2)
    by_contra hc
    have hc' : (m : ℕ∞) < RK nxt α κ := hA
    have h := (walk_bound nxt κ x least hst (2 * m) _ rfl (by omega)).2
    exact absurd (hc'.trans_le h) (by rw [Nat.cast_lt]; omega)
  · rw [measure_congr eq]
    refine (bound _ (measurableSet_lt measurable_const
        (WalkHeld.measurable_jumpsW_holdK nxt α Set.univ ∅)) m (m / 2)
      fun κ hst hA => ?_).trans (ENNReal.ofReal_le_ofReal (arith p hp m).1)
    have hc' : (m : ℕ∞) < JK nxt α κ := by
      obtain ⟨l, hl, hs⟩ := hst
      rw [← ENat.toENNReal_lt, WalkHeld.jk_eq_jumps nxt α κ l hl hs]
      exact hA
    by_contra hc
    have h := (walk_bound nxt κ x least hst m _ rfl (by omega)).1
    exact absurd (hc'.trans_le h) (lt_irrefl _)

end ArwHighDim.Seeded.Lower.LowerCut
