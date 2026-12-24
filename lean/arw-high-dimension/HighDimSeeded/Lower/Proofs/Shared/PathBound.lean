/-
The paths below a vertex of the driven exploration are fresh walks: two of them end at sites whose
difference lies in `U` with at most the probability `hT U` of a walk, given that the vertex is
recorded. The transfer of bounds from the driven exploration to the exploration on the torus.
-/
import HighDimSeeded.Lower.Proofs.Shared.FreshTree
import HighDimSeeded.Lower.Proofs.Shared.TorusWalk

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-! ## What the records remember of the queue -/

/-- Children come after their parents. -/
def Closed (l : List (Rec d n)) : Prop :=
  ∀ c ∈ l, ∀ b j, c.2.1.2 = b ++ [j] → ∃ q ∈ l, q.2.1 = (c.2.1.1, b)

/-- The site of a pending delivery and of a record is the target of the parent's jump, and the
slots are `0` or `1`. -/
structure Linked (P : Exp d n × List (Rec d n)) : Prop where
  queue : P.1.forest = true → ∀ y t b j, (y, (t, b ++ [j])) ∈ P.1.queue →
    ∃ c ∈ P.2, c.2.1 = (t, b) ∧ (targets c.1 c.2.2)[j]? = some y
  recs : ∀ c ∈ P.2, ∀ b j, c.2.1.2 = b ++ [j] →
    ∃ q ∈ P.2, q.2.1 = (c.2.1.1, b) ∧ (targets q.1 q.2.2)[j]? = some c.1
  slotQ : ∀ q ∈ P.1.queue, ∀ i ∈ q.2.2, i < 2
  slotR : ∀ c ∈ P.2, ∀ i ∈ c.2.1.2, i < 2

lemma targets_length_le (g : ℕ → Drw d) (E : Exp d n) (y z : Torus d n) :
    (targets z (dout g E y)).length ≤ 2 := by
  unfold targets dout
  simp only [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

lemma linked_dstep (g : ℕ → Drw d) (H : ℕ) (P : Exp d n × List (Rec d n)) (h : Linked P) :
    Linked (dstep g H P) := by
  classical
  rcases hq : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
  · simp only [dstep, hq]
    split_ifs with hf hb
    · refine ⟨fun hc => by simp at hc, h.recs, fun q hmem i hi => ?_, h.slotR⟩
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hmem
      simp at hi
    · exact h
    · refine ⟨fun _ y t b j hmem => ?_, h.recs, fun q hmem i hi => ?_, h.slotR⟩
      · obtain ⟨k, hk, e⟩ := List.mem_mapIdx.1 hmem
        simp at e
      · obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 hmem
        simp at hi
  have hhead : (y, w) ∈ P.1.queue := by rw [hq]; exact List.mem_cons_self
  have hrest : ∀ q ∈ rest, q ∈ P.1.queue := fun q hm => by
    rw [hq]; exact List.mem_cons_of_mem _ hm
  by_cases hf : P.1.forest = true
  swap
  · simp only [dstep, hq, ite_eq_right hf]
    refine ⟨fun hc => absurd hc hf, h.recs, fun q hm i hi => ?_, h.slotR⟩
    rcases List.mem_append.1 hm with hm | hm
    · exact h.slotQ q (hrest q hm) i hi
    · obtain ⟨z, _, rfl⟩ := List.mem_map.1 hm
      exact h.slotQ _ hhead i hi
  by_cases ha : P.1.accepts H y w
  swap
  · simp only [dstep, hq, ite_eq_left hf, ite_eq_right ha]
    exact ⟨fun _ z t b j hm => h.queue hf z t b j (hrest _ hm), h.recs,
      fun q hm => h.slotQ q (hrest q hm), h.slotR⟩
  · simp only [dstep, hq, ite_eq_left hf, ite_eq_left ha]
    set o := dout g P.1 y with ho
    have hold : ∀ (b : List ℕ) (t j : ℕ) (z : Torus d n),
        (∃ c ∈ P.2, c.2.1 = (t, b) ∧ (targets c.1 c.2.2)[j]? = some z) →
          ∃ c ∈ P.2 ++ [(y, w, o)], c.2.1 = (t, b) ∧ (targets c.1 c.2.2)[j]? = some z :=
      fun b t j z ⟨c, hc, h'⟩ => ⟨c, List.mem_append_left _ hc, h'⟩
    have hkid : ∀ q ∈ (targets y o).mapIdx (fun i z => (z, (w.1, w.2 ++ [i]))),
        ∃ i, (targets y o)[i]? = some q.1 ∧ q.2 = (w.1, w.2 ++ [i]) ∧ i < 2 := by
      intro q hm
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hm
      exact ⟨i, List.getElem?_eq_getElem hi, rfl,
        lt_of_lt_of_le hi (targets_length_le _ _ _ _)⟩
    refine ⟨fun _ z t b j hmem => ?_, fun c hc b j e => ?_, fun q hmem i hi => ?_,
      fun c hc i hi => ?_⟩
    · rcases List.mem_append.1 hmem with hm | hm
      · exact hold _ _ _ _ (h.queue hf z t b j (hrest _ hm))
      · obtain ⟨i, h1, h2, _⟩ := hkid _ hm
        obtain ⟨rfl, h3⟩ := Prod.mk.inj h2
        obtain ⟨rfl, h4⟩ := List.append_inj' h3 rfl
        obtain rfl := (List.cons.inj h4).1
        exact ⟨(y, w, o), List.mem_append_right _ List.mem_cons_self, rfl, h1⟩
    · rcases List.mem_append.1 hc with hc | hc
      · exact hold _ _ _ _ (h.recs c hc b j e)
      · obtain rfl := List.mem_singleton.1 hc
        have e' : (y, (w.1, b ++ [j])) ∈ P.1.queue := by
          have : w = (w.1, b ++ [j]) := Prod.ext rfl e
          rwa [← this]
        exact hold _ _ _ _ (h.queue hf y w.1 b j e')
    · rcases List.mem_append.1 hmem with hm | hm
      · exact h.slotQ _ (hrest _ hm) i hi
      · obtain ⟨k, _, h2, hk⟩ := hkid _ hm
        rw [h2] at hi
        rcases List.mem_append.1 hi with hi | hi
        · exact h.slotQ _ hhead i hi
        · obtain rfl := List.mem_singleton.1 hi
          exact hk
    · rcases List.mem_append.1 hc with hc | hc
      · exact h.slotR c hc i hi
      · obtain rfl := List.mem_singleton.1 hc
        exact h.slotQ _ hhead i hi

lemma linked_stateN (α : Torus d n →₀ ℕ) (H N : ℕ) (g : ℕ → Drw d) : Linked (stateN α H N g) := by
  induction N with
  | zero =>
    exact ⟨fun _ y t b j h => by simp [stateN, dstart, Exp.start] at h,
      fun c h => by simp [stateN, dstart] at h,
      fun q h => by simp [stateN, dstart, Exp.start] at h,
      fun c h => by simp [stateN, dstart] at h⟩
  | succ N ih =>
    rw [stateN_succ]
    exact linked_dstep _ _ _ ih

lemma closed_of_record (hR : RecordStmt) (α : Torus d n →₀ ℕ) (H : ℕ) (hH : 1 ≤ H)
    (g : ℕ → Drw d) (N : ℕ) :
    Closed (stateN α H N g).2 ∧ ((stateN α H N g).2.map fun q => q.2.1).Nodup ∧
      (stateN α H N g).1.acc = (stateN α H N g).2.map fun q => (q.1, q.2.1) := by
  obtain ⟨h1, _, h3, h4, _⟩ := hR d n α H hH g N
  refine ⟨fun c hc b j e => ?_, h3, h1⟩
  obtain ⟨q, hq, h⟩ := h4 c hc (by rw [e]; simp)
  simp only [isChild, decide_eq_true_eq] at h
  refine ⟨q, hq, Prod.ext h.1.symm ?_⟩
  change q.2.1.2 = b
  rw [← h.2.2, e, List.dropLast_concat]

/-! ## The revealed part of a path -/

/-- The record of the vertex `v`. -/
def rec? (l : List (Rec d n)) (v : Vtx) : Option (Rec d n) := l.find? fun c => decide (c.2.1 = v)

/-- How many steps of the path with the slots `w` below the vertex `(t, a)` at `y` the records
reveal, and the site reached. -/
def reveal (l : List (Rec d n)) (t : ℕ) : List ℕ → List ℕ → Torus d n → ℕ × Torus d n
  | _, [], y => (0, y)
  | a, i :: w, y =>
    ((rec? l (t, a)).bind fun c => (targets c.1 c.2.2)[i]?).elim (0, y)
      fun z => ((reveal l t (a ++ [i]) w z).1 + 1, (reveal l t (a ++ [i]) w z).2)

/-- One more step, if the slot is given and its jump exists. -/
def adv (T : List (Torus d n)) (i : Option ℕ) (R : ℕ × Torus d n) : ℕ × Torus d n :=
  (i.bind fun i => T[i]?).elim R fun z => (R.1 + 1, z)

lemma rec?_some {l : List (Rec d n)} {v : Vtx} {c : Rec d n} (h : rec? l v = some c) :
    c ∈ l ∧ c.2.1 = v :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

lemma rec?_none {l : List (Rec d n)} {v : Vtx} : rec? l v = none ↔ ∀ c ∈ l, c.2.1 ≠ v := by
  simp [rec?]

lemma rec?_of_mem {l : List (Rec d n)} (hn : (l.map fun q => q.2.1).Nodup) {c : Rec d n}
    (hc : c ∈ l) : rec? l c.2.1 = some c := by
  cases h : rec? l c.2.1 with
  | none => exact absurd rfl (rec?_none.1 h c hc)
  | some c' =>
    obtain ⟨h1, h2⟩ := rec?_some h
    rw [List.inj_on_of_nodup_map hn h1 hc h2]

lemma rec?_snoc (l : List (Rec d n)) (x : Rec d n) (v : Vtx) :
    rec? (l ++ [x]) v = (rec? l v).or (if x.2.1 = v then some x else none) := by
  simp [rec?, List.find?_append, List.find?_singleton]

/-- Nothing is recorded below a vertex which is not recorded. -/
lemma not_below {l : List (Rec d n)} (hl : Closed l) {t : ℕ} {a : List ℕ}
    (h : ∀ c ∈ l, c.2.1 ≠ (t, a)) (s : List ℕ) : ∀ c ∈ l, c.2.1 ≠ (t, a ++ s) := by
  induction s using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton s j ih =>
    intro c hc e
    obtain ⟨q, hq, hq'⟩ := hl c hc (a ++ s) j (by rw [e, List.append_assoc])
    exact ih q hq (by rw [hq', e])

lemma reveal_le (l : List (Rec d n)) (t : ℕ) (w : List ℕ) :
    ∀ a y, (reveal l t a w y).1 ≤ w.length := by
  induction w with
  | nil => simp [reveal]
  | cons i w ih =>
    intro a y
    rw [reveal]
    cases h : (rec? l (t, a)).bind fun c => (targets c.1 c.2.2)[i]? with
    | none => simp
    | some z =>
      simpa using ih (a ++ [i]) z

lemma reveal_zero (l : List (Rec d n)) (t : ℕ) (w a : List ℕ) (y : Torus d n)
    (h : (reveal l t a w y).1 = 0) : (reveal l t a w y).2 = y := by
  cases w with
  | nil => rfl
  | cons i w =>
    rw [reveal] at h ⊢
    cases h' : (rec? l (t, a)).bind fun c => (targets c.1 c.2.2)[i]? with
    | none => rfl
    | some z => simp [h'] at h

/-- The last revealed site is the target of a jump of a recorded vertex. -/
lemma reveal_site (l : List (Rec d n)) (t : ℕ) (w : List ℕ) :
    ∀ a y k, (reveal l t a w y).1 = k + 1 → ∃ c i, rec? l (t, a ++ w.take k) = some c ∧
      w[k]? = some i ∧ (targets c.1 c.2.2)[i]? = some (reveal l t a w y).2 := by
  induction w with
  | nil => simp [reveal]
  | cons i w ih =>
    intro a y k hk
    rw [reveal] at hk ⊢
    cases h : (rec? l (t, a)).bind fun c => (targets c.1 c.2.2)[i]? with
    | none => simp [h] at hk
    | some z =>
      rw [h] at hk
      simp only [Option.elim_some] at hk ⊢
      obtain ⟨c, hc, hz⟩ := Option.bind_eq_some_iff.1 h
      cases k with
      | zero =>
        refine ⟨c, i, by simpa using hc, rfl, ?_⟩
        rw [reveal_zero _ _ _ _ _ (by omega)]
        exact hz
      | succ k =>
        obtain ⟨c', i', h1, h2, h3⟩ := ih (a ++ [i]) z k (by omega)
        refine ⟨c', i', ?_, by simpa using h2, h3⟩
        simpa using h1

/-- A new record reveals at most one step of a path: the one after the vertex it records. -/
lemma reveal_snoc {l : List (Rec d n)} (hl : Closed l) (x : Rec d n) (hx : ∀ c ∈ l, c.2.1 ≠ x.2.1)
    (t : ℕ) (w : List ℕ) : ∀ a y, reveal (l ++ [x]) t a w y =
      if x.2.1 = (t, a ++ w.take (reveal l t a w y).1) then
        adv (targets x.1 x.2.2) w[(reveal l t a w y).1]? (reveal l t a w y)
      else reveal l t a w y := by
  induction w with
  | nil => intro a y; simp [reveal, adv]
  | cons i w ih =>
    intro a y
    conv_lhs => rw [reveal]
    rw [rec?_snoc]
    cases hc : rec? l (t, a) with
    | none =>
      have hR : reveal l t a (i :: w) y = (0, y) := by rw [reveal, hc]; rfl
      rw [hR]
      simp only [List.take_zero, List.append_nil, Option.none_or]
      split_ifs with h
      · have hn : rec? (l ++ [x]) (t, a ++ [i]) = none := by
          rw [rec?_snoc, rec?_none.2 (not_below hl (rec?_none.1 hc) [i]), Option.none_or,
            ite_eq_right]
          rw [h]
          simp
        have h0 : ∀ z, reveal (l ++ [x]) t (a ++ [i]) w z = (0, z) := by
          intro z
          cases w with
          | nil => rfl
          | cons j w => rw [reveal, hn]; rfl
        simp only [adv, List.getElem?_cons_zero, Option.bind_some, h0]
      · rfl
    | some c =>
      have hcx : x.2.1 ≠ (t, a) := fun e =>
        hx c (rec?_some hc).1 ((rec?_some hc).2.trans e.symm)
      simp only [Option.some_or, Option.bind_some]
      cases hz : (targets c.1 c.2.2)[i]? with
      | none =>
        have hR : reveal l t a (i :: w) y = (0, y) := by rw [reveal, hc, Option.bind_some, hz]; rfl
        rw [hR]
        simp [hcx]
      | some z =>
        have hR : reveal l t a (i :: w) y
            = ((reveal l t (a ++ [i]) w z).1 + 1, (reveal l t (a ++ [i]) w z).2) := by
          rw [reveal, hc, Option.bind_some, hz]; rfl
        rw [hR]
        simp only [Option.elim_some, List.take_succ_cons, List.getElem?_cons_succ]
        rw [ih (a ++ [i]) z, List.append_assoc, List.singleton_append]
        generalize reveal l t (a ++ [i]) w z = R
        obtain ⟨k, u⟩ := R
        by_cases h : x.2.1 = (t, a ++ i :: List.take k w)
        · unfold adv
          cases hb : (w[k]?).bind fun i => (targets x.1 x.2.2)[i]? <;> simp [h]
        · simp [h]

/-- A recorded path is revealed to its end. -/
lemma reveal_full {P : Exp d n × List (Rec d n)} (hL : Linked P) (hC : Closed P.2)
    (hn : (P.2.map fun q => q.2.1).Nodup) (t : ℕ) (w : List ℕ) : ∀ a c₀ c₁, c₀ ∈ P.2 →
      c₀.2.1 = (t, a) → c₁ ∈ P.2 → c₁.2.1 = (t, a ++ w) →
      reveal P.2 t a w c₀.1 = (w.length, c₁.1) := by
  induction w with
  | nil =>
    intro a c₀ c₁ h0 e0 h1 e1
    rw [List.append_nil] at e1
    rw [List.inj_on_of_nodup_map hn h0 h1 (e0.trans e1.symm)]
    rfl
  | cons i w ih =>
    intro a c₀ c₁ h0 e0 h1 e1
    have : ∃ c ∈ P.2, c.2.1 = (t, a ++ [i]) := by
      by_contra h
      push Not at h
      exact not_below hC h w c₁ h1 (by rw [e1, List.append_assoc, List.singleton_append])
    obtain ⟨c, hc, e⟩ := this
    obtain ⟨q, hq, eq, hz⟩ := hL.recs c hc a i (by rw [e])
    obtain rfl : q = c₀ := List.inj_on_of_nodup_map hn hq h0 (by
      rw [eq, e0, e])
    have h := ih (a ++ [i]) c c₁ hc e h1 (by rw [e1, List.append_assoc, List.singleton_append])
    have hq' : rec? P.2 (t, a) = some q := e0 ▸ rec?_of_mem hn h0
    rw [reveal, hq', Option.bind_some, hz, Option.elim_some, h, List.length_cons]

/-! ## Averaging over the directions -/

private lemma sum_hT (hd : 0 < d) (U : Finset (Torus d n)) (k : ℕ) (z : Torus d n) :
    ∑ e : Fin d × Bool, hT U k (z + tvec e) = 2 * d * hT U (k + 1) z := by
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [hT]
  field_simp

private lemma sum_hT' (hd : 0 < d) (U : Finset (Torus d n)) (k : ℕ) (z : Torus d n) :
    ∑ e : Fin d × Bool, hT U k (z - tvec e) = 2 * d * hT U (k + 1) z := by
  rw [hT_neg, sum_hT hd]

/-- The mean of the walk over the two directions, after the steps `A` and `B`. -/
private lemma avg_two (hd : 0 < d) (U : Finset (Torus d n)) (M : ℕ) (z : Torus d n)
    (A B : Option (Fin 2)) (h : A.elim 0 (fun _ => 1) + B.elim 0 (fun _ => 1) ≤ M)
    (hne : ∀ a ∈ A, ∀ b ∈ B, a ≠ b) :
    ∑ e : Fin 2 → Fin d × Bool,
        hT U (M - (A.elim 0 (fun _ => 1) + B.elim 0 (fun _ => 1)))
          (z + B.elim 0 (fun s => tvec (e s)) - A.elim 0 (fun s => tvec (e s)))
      = (2 * d) ^ 2 * hT U M z := by
  rw [← (finTwoArrowEquiv _).symm.sum_comp, Fintype.sum_prod_type]
  have hcard : (Finset.univ : Finset (Fin d × Bool)).card = 2 * d := by
    simp [mul_comm]
  have hconst : ∀ x : ℝ, ∑ _e : Fin d × Bool, x = 2 * d * x := fun x => by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    ring
  rcases A with _ | a <;> rcases B with _ | b
  · simp only [Option.elim_none, add_zero, Nat.sub_zero, sub_zero, hconst]
    ring
  · simp only [Option.elim_none, Option.elim_some, zero_add, sub_zero] at h ⊢
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    fin_cases b <;>
      simp only [Nat.add_sub_cancel, finTwoArrowEquiv_symm_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hconst,
        ← Finset.mul_sum, sum_hT hd] <;> ring
  · simp only [Option.elim_none, Option.elim_some, add_zero] at h ⊢
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    fin_cases a <;>
      simp only [Nat.add_sub_cancel, finTwoArrowEquiv_symm_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hconst,
        ← Finset.mul_sum, sum_hT' hd] <;> ring
  · have hab : a ≠ b := hne a rfl b rfl
    simp only [Option.elim_some] at h ⊢
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 2 := ⟨M - 2, by omega⟩
    have hk : k + 2 - (1 + 1) = k := by omega
    have key : ∑ e₀ : Fin d × Bool, ∑ e₁ : Fin d × Bool, hT U k (z + tvec e₁ - tvec e₀)
        = (2 * d) ^ 2 * hT U (k + 2) z := by
      simp only [add_sub_right_comm z, sum_hT hd, ← Finset.mul_sum, sum_hT' hd]
      ring
    fin_cases a <;> fin_cases b <;> simp at hab <;>
      simp only [hk, finTwoArrowEquiv_symm_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · exact key
    · rw [Finset.sum_comm]
      exact key

/-- A bound for the mean over one draw, from the mean over the directions. -/
lemma lintegral_drwOne_le {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (f : Drw d → ℝ≥0∞) (B : ℝ≥0∞)
    (h : ∀ (b b' : Bool) (ρ : Fin 2 → Bool),
      ∑ e : Fin 2 → Fin d × Bool, f (b, b', fun s => (e s, ρ s)) ≤ ((2 * d : ℕ) : ℝ≥0∞) ^ 2 * B) :
    ∫⁻ D, f D ∂drwOne d lam r p ≤ B := by
  set c : ℝ≥0∞ := ((2 * d : ℕ) : ℝ≥0∞)⁻¹ with hc
  set U : Measure (Fin d × Bool) := c • ∑ e : Fin d × Bool, Measure.dirac e with hU
  have hUp : IsProbabilityMeasure U := ArwHighDim.Seeded.PointBound.unif_prob hd
  have hcoin : ∀ q : ℝ, q ∈ Set.Icc (0 : ℝ) 1 → IsProbabilityMeasure (coin q) := by
    intro q hq
    have : coin01 q = coin q := by rw [coin01, min_eq_left hq.2, max_eq_right hq.1]
    rw [← this]
    infer_instance
  have h1 := hcoin r hr
  have h2 := hcoin (sOf lam) ⟨div_nonneg hlam.le (by linarith),
    (div_le_one (by linarith)).2 (by linarith)⟩
  have hint : ∀ F : Fin d × Bool → ℝ≥0∞, ∫⁻ e, F e ∂U = c * ∑ e, F e := by
    intro F
    rw [hU, lintegral_smul_measure, lintegral_finsetSum_measure]
    simp only [lintegral_dirac, smul_eq_mul]
  have hJ : ∀ b b' : Bool, ∫⁻ J, f (b, b', J)
      ∂(Measure.pi fun _ : Fin 2 => U.prod (coin01 p)) ≤ B := by
    intro b b'
    set κ := U.prod (coin01 p) with hκ
    have e1 : ∫⁻ J, f (b, b', J) ∂(Measure.pi fun _ : Fin 2 => κ)
        = ∫⁻ x, f (b, b', ![x.1, x.2]) ∂κ.prod κ := by
      rw [← (measurePreserving_finTwoArrow κ).lintegral_comp .of_discrete]
      refine lintegral_congr fun J => ?_
      congr 3
      funext i
      fin_cases i <;> rfl
    rw [e1, lintegral_prod _ Measurable.of_discrete.aemeasurable, hκ,
      lintegral_prod_symm _ Measurable.of_discrete.aemeasurable]
    simp only [lintegral_prod_symm _ (Measurable.of_discrete.aemeasurable), hint]
    refine (lintegral_mono fun ρ₀ => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one]
      : ∫⁻ _ : Bool, B ∂coin01 p = B)
    have e2 : ∀ e₀ : Fin d × Bool,
        ∫⁻ ρ₁, c * ∑ e₁, f (b, b', ![(e₀, ρ₀), (e₁, ρ₁)]) ∂coin01 p
          = ∫⁻ ρ₁, c * ∑ e₁, f (b, b', ![(e₀, ρ₀), (e₁, ρ₁)]) ∂coin01 p := fun _ => rfl
    rw [Finset.mul_sum, ← Finset.sum_congr rfl fun e₀ _ => lintegral_const_mul c
      (Measurable.of_discrete : Measurable fun ρ₁ => c * ∑ e₁, f (b, b', ![(e₀, ρ₀), (e₁, ρ₁)])),
      ← lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
    refine (lintegral_mono fun ρ₁ => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one]
      : ∫⁻ _ : Bool, B ∂coin01 p = B)
    have h3 := h b b' ![ρ₀, ρ₁]
    rw [← (finTwoArrowEquiv _).symm.sum_comp, Fintype.sum_prod_type] at h3
    have e3 : ∀ e₀ e₁ : Fin d × Bool,
        (fun s : Fin 2 => ((finTwoArrowEquiv _).symm (e₀, e₁) s, ![ρ₀, ρ₁] s))
          = ![(e₀, ρ₀), (e₁, ρ₁)] := by
      intro e₀ e₁
      funext s
      fin_cases s <;> rfl
    simp only [e3] at h3
    simp only [← Finset.mul_sum]
    have hc1 : c * ((2 * d : ℕ) : ℝ≥0∞) = 1 :=
      ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : 2 * d ≠ 0))
        (ENNReal.natCast_ne_top _)
    calc c * (c * ∑ e₀, ∑ e₁, f (b, b', ![(e₀, ρ₀), (e₁, ρ₁)]))
        ≤ c * (c * (((2 * d : ℕ) : ℝ≥0∞) ^ 2 * B)) := by gcongr
      _ = (c * ((2 * d : ℕ) : ℝ≥0∞)) * (c * ((2 * d : ℕ) : ℝ≥0∞)) * B := by ring
      _ = B := by rw [hc1, one_mul, one_mul]
  unfold drwOne
  rw [← hc, ← hU, lintegral_prod _ Measurable.of_discrete.aemeasurable]
  refine (lintegral_mono fun b => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one]
    : ∫⁻ _ : Bool, B ∂coin r = B)
  rw [lintegral_prod _ Measurable.of_discrete.aemeasurable]
  refine (lintegral_mono fun b' => hJ b b').trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

/-! ## The bound -/

/-- What the walk still expects, given the records. -/
private noncomputable def VT (U : Finset (Torus d n)) (t : ℕ) (a w₁ w₂ : List ℕ)
    (l : List (Rec d n)) : ℝ≥0∞ :=
  (rec? l (t, a)).elim 0 fun c => ENNReal.ofReal
    (hT U (w₁.length + w₂.length - ((reveal l t a w₁ c.1).1 + (reveal l t a w₂ c.1).1))
      ((reveal l t a w₂ c.1).2 - (reveal l t a w₁ c.1).2))

/-- The two slots lists leave their common start at once. -/
def Fork (w₁ w₂ : List ℕ) : Prop := ∀ i₁ ∈ w₁.head?, ∀ i₂ ∈ w₂.head?, i₁ ≠ i₂

/-- The average over the draw of one new record. -/
private lemma step_new {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (U : Finset (Torus d n)) (t : ℕ) (a w₁ w₂ : List ℕ) (hw : Fork w₁ w₂)
    (P : Exp d n × List (Rec d n)) (hC : Closed P.2) (y : Torus d n) (w : Vtx)
    (hnew : ∀ c ∈ P.2, c.2.1 ≠ w) (y₀ : Torus d n) (R₁ R₂ : ℕ × Torus d n)
    (hR₁ : R₁ = reveal P.2 t a w₁ y₀) (hR₂ : R₂ = reveal P.2 t a w₂ y₀)
    (hsite : ∀ s R, R = reveal P.2 t a s y₀ → w = (t, a ++ s.take R.1) → y = R.2) :
    ∫⁻ D, ENNReal.ofReal (hT U (w₁.length + w₂.length
        - ((reveal (P.2 ++ [(y, w, dout (fun _ => D) P.1 y)]) t a w₁ y₀).1
          + (reveal (P.2 ++ [(y, w, dout (fun _ => D) P.1 y)]) t a w₂ y₀).1))
        ((reveal (P.2 ++ [(y, w, dout (fun _ => D) P.1 y)]) t a w₂ y₀).2
          - (reveal (P.2 ++ [(y, w, dout (fun _ => D) P.1 y)]) t a w₁ y₀).2))
      ∂drwOne d lam r p
      ≤ ENNReal.ofReal (hT U (w₁.length + w₂.length - (R₁.1 + R₂.1)) (R₂.2 - R₁.2)) := by
  classical
  refine lintegral_drwOne_le hd hlam hr _ _ fun b b' ρ => ?_
  set old : Bool := if P.1.used y then decide (P.1.conf y = none) else b with hold
  set slots : List (Fin 2) :=
    ((List.finRange 2).take (1 + old.toNat - b'.toNat)).filter ρ with hslots
  have hT' : ∀ e : Fin 2 → Fin d × Bool,
      targets y (dout (fun _ => (b, b', fun s => (e s, ρ s))) P.1 y)
        = slots.map fun s => tstep y (e s) := by
    intro e
    change (((((List.finRange 2).take (1 + old.toNat - b'.toNat)).map
      fun s => (e s, ρ s)).filter fun j => j.2).map fun j => tstep y j.1) = _
    rw [List.filter_map, List.map_map]
    rfl
  -- the slot through which each path is revealed one step further
  let idx : List ℕ → ℕ × Torus d n → Option ℕ := fun s R =>
    if w = (t, a ++ s.take R.1) then s[R.1]? else none
  set A := (idx w₁ R₁).bind fun i => slots[i]? with hA
  set B := (idx w₂ R₂).bind fun i => slots[i]? with hB
  have hstep : ∀ (e : Fin 2 → Fin d × Bool) (s : List ℕ) (R : ℕ × Torus d n),
      R = reveal P.2 t a s y₀ →
      (reveal (P.2 ++ [(y, w, dout (fun _ => (b, b', fun s => (e s, ρ s))) P.1 y)]) t a s y₀).1
          = R.1 + ((idx s R).bind fun i => slots[i]?).elim 0 (fun _ => 1) ∧
      (reveal (P.2 ++ [(y, w, dout (fun _ => (b, b', fun s => (e s, ρ s))) P.1 y)]) t a s y₀).2
          = R.2 + ((idx s R).bind fun i => slots[i]?).elim 0 (fun k => tvec (e k)) := by
    intro e s R hR
    rw [reveal_snoc hC _ hnew, ← hR]
    change (if w = (t, a ++ s.take R.1) then
          adv (targets y (dout (fun _ => (b, b', fun s => (e s, ρ s))) P.1 y)) s[R.1]? R
        else R).1 = _ ∧
      (if w = (t, a ++ s.take R.1) then
          adv (targets y (dout (fun _ => (b, b', fun s => (e s, ρ s))) P.1 y)) s[R.1]? R
        else R).2 = _
    by_cases hh : w = (t, a ++ s.take R.1)
    · have hy := hsite s R hR hh
      simp only [idx, ite_eq_left hh, adv, hT', List.getElem?_map]
      cases hi : s[R.1]? with
      | none => simp
      | some i =>
        cases hs : slots[i]? with
        | none => simp [hs]
        | some k => simp [hs, ← hy, tstep_eq_add]
    · simp only [idx, ite_eq_right hh, Option.bind_none, Option.elim_none, add_zero, and_self]
  have hlt : ∀ (s : List ℕ) (R : ℕ × Torus d n), R = reveal P.2 t a s y₀ →
      R.1 + ((idx s R).bind fun i => slots[i]?).elim 0 (fun _ => 1) ≤ s.length := by
    intro s R hR
    have hle : R.1 ≤ s.length := hR ▸ reveal_le _ _ _ _ _
    cases h : (idx s R).bind fun i => slots[i]? with
    | none => simpa using hle
    | some k =>
      obtain ⟨i, hi, _⟩ := Option.bind_eq_some_iff.1 h
      simp only [idx] at hi
      split_ifs at hi
      obtain ⟨hi', _⟩ := List.getElem?_eq_some_iff.1 hi
      simp only [Option.elim_some]
      omega
  have h1 := hlt w₁ R₁ hR₁
  have h2 := hlt w₂ R₂ hR₂
  rw [← hA] at h1
  rw [← hB] at h2
  have hne : ∀ x ∈ A, ∀ z ∈ B, x ≠ z := by
    intro x hx z hz hxz
    subst hxz
    obtain ⟨i₁, hi₁, hs₁⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨i₂, hi₂, hs₂⟩ := Option.bind_eq_some_iff.1 hz
    simp only [idx] at hi₁ hi₂
    split_ifs at hi₁ with e₁
    split_ifs at hi₂ with e₂
    have hii : i₁ = i₂ := by
      have hnd : slots.Nodup := (List.Nodup.sublist (List.take_sublist _ _)
        (List.nodup_finRange 2)).filter _
      obtain ⟨l₁, g₁⟩ := List.getElem?_eq_some_iff.1 hs₁
      obtain ⟨l₂, g₂⟩ := List.getElem?_eq_some_iff.1 hs₂
      exact (hnd.getElem_inj_iff).1 (g₁.trans g₂.symm)
    have htake : w₁.take R₁.1 = w₂.take R₂.1 :=
      List.append_cancel_left (Prod.mk.inj (e₁.symm.trans e₂)).2
    have l₁ : R₁.1 < w₁.length := (List.getElem?_eq_some_iff.1 hi₁).1
    have l₂ : R₂.1 < w₂.length := (List.getElem?_eq_some_iff.1 hi₂).1
    have hR : R₁.1 = R₂.1 := by
      have := congrArg List.length htake
      simp only [List.length_take] at this
      omega
    rcases Nat.eq_zero_or_pos R₁.1 with h0 | h0
    · rw [h0] at hi₁
      rw [← hR, h0] at hi₂
      rw [← List.head?_eq_getElem?] at hi₁ hi₂
      exact hw i₁ hi₁ i₂ hi₂ hii
    · have := congrArg List.head? htake
      rw [List.head?_take, List.head?_take, ite_eq_right (by omega), ite_eq_right (by omega)]
        at this
      cases w₁ with
      | nil => simp at l₁
      | cons x₁ w₁ =>
        cases w₂ with
        | nil => simp at l₂
        | cons x₂ w₂ => exact hw x₁ rfl x₂ rfl (by simpa using this)
  set M := w₁.length + w₂.length - (R₁.1 + R₂.1) with hM
  have hsum : ∀ e : Fin 2 → Fin d × Bool,
      ENNReal.ofReal (hT U (w₁.length + w₂.length
        - ((reveal (P.2 ++ [(y, w, dout (fun _ => (b, b', fun s => (e s, ρ s))) P.1 y)])
              t a w₁ y₀).1
          + (reveal (P.2 ++ [(y, w, dout (fun _ => (b, b', fun s => (e s, ρ s))) P.1 y)])
              t a w₂ y₀).1))
        ((reveal (P.2 ++ [(y, w, dout (fun _ => (b, b', fun s => (e s, ρ s))) P.1 y)])
              t a w₂ y₀).2
          - (reveal (P.2 ++ [(y, w, dout (fun _ => (b, b', fun s => (e s, ρ s))) P.1 y)])
              t a w₁ y₀).2))
      = ENNReal.ofReal (hT U (M - (A.elim 0 (fun _ => 1) + B.elim 0 (fun _ => 1)))
          (R₂.2 - R₁.2 + B.elim 0 (fun s => tvec (e s)) - A.elim 0 (fun s => tvec (e s)))) := by
    intro e
    obtain ⟨a1, a2⟩ := hstep e w₁ R₁ hR₁
    obtain ⟨b1, b2⟩ := hstep e w₂ R₂ hR₂
    rw [a1, a2, b1, b2, ← hA, ← hB]
    congr 2
    · omega
    · abel
  rw [Finset.sum_congr rfl fun e _ => hsum e,
    ← ENNReal.ofReal_sum_of_nonneg fun e _ => hT_nonneg _ _ _,
    avg_two hd U M _ A B (by omega) hne, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity)]
  norm_num [ENNReal.ofReal_mul]

/-- The path bound, for two paths which the records below a vertex reveal completely. -/
theorem path_bound_reveal (hRec : RecordStmt) {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (α : Torus d n →₀ ℕ) (H : ℕ) (hH : 1 ≤ H)
    (U : Finset (Torus d n)) (t : ℕ) (a w₁ w₂ : List ℕ) (hw : Fork w₁ w₂) (N : ℕ) :
    drwLaw d lam r p {g | ∃ c₀ ∈ (stateN α H N g).2, c₀.2.1 = (t, a)
        ∧ (reveal (stateN α H N g).2 t a w₁ c₀.1).1 = w₁.length
        ∧ (reveal (stateN α H N g).2 t a w₂ c₀.1).1 = w₂.length
        ∧ (reveal (stateN α H N g).2 t a w₂ c₀.1).2
            - (reveal (stateN α H N g).2 t a w₁ c₀.1).2 ∈ U}
      ≤ ENNReal.ofReal (hT U (w₁.length + w₂.length) 0)
        * drwLaw d lam r p {g | ∃ c ∈ (stateN α H N g).2, c.2.1 = (t, a)} := by
  classical
  have hν := isProb_drwOne p hd hlam hr
  have hμ : IsProbabilityMeasure (drwLaw d lam r p) := by
    rw [drwLaw_eq]
    infer_instance
  set μ := drwLaw d lam r p with hμdef
  set h₀ := ENNReal.ofReal (hT U (w₁.length + w₂.length) 0) with hh₀
  set Rc : Exp d n × List (Rec d n) → ℝ≥0∞ :=
    fun P => if ∃ c ∈ P.2, c.2.1 = (t, a) then h₀ else 0 with hRc
  set E : ℕ → (ℕ → Drw d) → ℝ≥0∞ := fun N g => VT U t a w₁ w₂ (stateN α H N g).2 with hE
  set I : ℕ → (ℕ → Drw d) → ℝ≥0∞ := fun N g => Rc (stateN α H N g) with hI
  have hEm N : Measurable (E N) :=
    measurable_stateN α H N fun P => VT U t a w₁ w₂ P.2
  have hIm N : Measurable (I N) := measurable_stateN α H N Rc
  -- the step, for one state
  have key : ∀ N g, ∫⁻ D, VT U t a w₁ w₂ (dstep (fun _ => D) H (stateN α H N g)).2
        ∂drwOne d lam r p + I N g
      ≤ E N g + ∫⁻ D, Rc (dstep (fun _ => D) H (stateN α H N g)) ∂drwOne d lam r p := by
    intro N g
    set P := stateN α H N g with hP
    have hC := (closed_of_record hRec α H hH g N).1
    have hL := linked_stateN α H N g
    rw [← hP] at hC
    by_cases hsame : ∀ D, (dstep (fun _ => D) H P).2 = P.2
    · have e1 : ∀ D, VT U t a w₁ w₂ (dstep (fun _ => D) H P).2 = E N g := fun D => by
        rw [hsame]
      have e2 : ∀ D, Rc (dstep (fun _ => D) H P) = I N g := fun D => by
        simp only [hRc, hI, hsame, ← hP]
      simp only [e1, e2, lintegral_const, measure_univ, mul_one, le_refl]
    obtain ⟨y, w, rest, hq, hf, ha⟩ : ∃ y w rest, P.1.queue = (y, w) :: rest ∧
        P.1.forest = true ∧ P.1.accepts H y w := by
      by_contra hcon
      refine hsame fun D => ?_
      rcases hq : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
      · simp only [dstep, hq]
        split_ifs <;> rfl
      · by_cases hf : P.1.forest = true
        · by_cases ha : P.1.accepts H y w
          · exact absurd ⟨y, w, rest, hq, hf, ha⟩ hcon
          · simp only [dstep, hq, ite_eq_left hf, ite_eq_right ha]
        · simp only [dstep, hq, ite_eq_right hf]
    have hP' : ∀ D, (dstep (fun _ => D) H P).2 = P.2 ++ [(y, w, dout (fun _ => D) P.1 y)] := by
      intro D
      simp only [dstep, hq, ite_eq_left hf, ite_eq_left ha]
    have hnew : ∀ c ∈ P.2, c.2.1 ≠ w := by
      set g' := Function.update g (usedN P) (g 0) with hg'
      have hgP : stateN α H N g' = P :=
        dstep_adapted α H N g g' (fun i hi => Function.update_of_ne hi.ne _ _) N le_rfl
      have := (closed_of_record hRec α H hH g' (N + 1)).2.1
      rw [stateN_succ, hgP, dstep_congr (fun _ => g 0) g' H P (by simp [hg']), hP'] at this
      rw [List.map_append, List.nodup_append] at this
      intro c hc e
      exact this.2.2 c.2.1 (List.mem_map_of_mem hc) w (by simp) e
    have hsite : ∀ (y₀ : Torus d n), (w = (t, a) → y = y₀) → ∀ s R,
        R = reveal P.2 t a s y₀ → w = (t, a ++ s.take R.1) → y = R.2 := by
      intro y₀ h0 s R hR e
      cases hk : R.1 with
      | zero =>
        rw [hk, List.take_zero, List.append_nil] at e
        rw [h0 e, hR, reveal_zero _ _ _ _ _ (hR ▸ hk)]
      | succ k =>
        obtain ⟨c, i, h1, h2, h3⟩ := reveal_site P.2 t s a y₀ k (hR ▸ hk)
        have htake : s.take R.1 = s.take k ++ [i] := by
          rw [hk, List.take_add_one, h2]
          rfl
        have hmem : (y, (w.1, (a ++ s.take k) ++ [i])) ∈ P.1.queue := by
          have : w = (w.1, (a ++ s.take k) ++ [i]) := by
            refine Prod.ext rfl ?_
            rw [e, htake, List.append_assoc]
          rw [hq, ← this]
          exact List.mem_cons_self
        obtain ⟨c', hc', ec', hz⟩ := hL.queue hf y w.1 _ i hmem
        have hw1 : w.1 = t := by rw [e]
        have : c' = c := by
          obtain ⟨hc, ec⟩ := rec?_some h1
          exact List.inj_on_of_nodup_map (closed_of_record hRec α H hH g N).2.1 hc' hc
            (by rw [ec', ec, hw1])
        rw [this] at hz
        rw [hR]
        exact Option.some.inj (hz.symm.trans h3)
    cases hu : rec? P.2 (t, a) with
    | some c₀ =>
      have hrec : ∃ c ∈ P.2, c.2.1 = (t, a) := ⟨c₀, rec?_some hu⟩
      have e2 : ∀ D, Rc (dstep (fun _ => D) H P) = h₀ := fun D => by
        simp only [hRc, hP']
        exact ite_eq_left (by
          obtain ⟨c, hc, e⟩ := hrec
          exact ⟨c, List.mem_append_left _ hc, e⟩)
      have eI : I N g = h₀ := by
        simp only [hI, hRc, ← hP]
        exact ite_eq_left hrec
      have hu' : ∀ D, rec? (dstep (fun _ => D) H P).2 (t, a) = some c₀ := fun D => by
        rw [hP', rec?_snoc, hu, Option.some_or]
      have eE : E N g = ENNReal.ofReal (hT U (w₁.length + w₂.length
          - ((reveal P.2 t a w₁ c₀.1).1 + (reveal P.2 t a w₂ c₀.1).1))
          ((reveal P.2 t a w₂ c₀.1).2 - (reveal P.2 t a w₁ c₀.1).2)) := by
        simp only [hE, VT, ← hP, hu, Option.elim_some]
      have e1 : ∀ D, VT U t a w₁ w₂ (dstep (fun _ => D) H P).2 = ENNReal.ofReal
          (hT U (w₁.length + w₂.length
            - ((reveal (P.2 ++ [(y, w, dout (fun _ => D) P.1 y)]) t a w₁ c₀.1).1
              + (reveal (P.2 ++ [(y, w, dout (fun _ => D) P.1 y)]) t a w₂ c₀.1).1))
            ((reveal (P.2 ++ [(y, w, dout (fun _ => D) P.1 y)]) t a w₂ c₀.1).2
              - (reveal (P.2 ++ [(y, w, dout (fun _ => D) P.1 y)]) t a w₁ c₀.1).2)) := fun D => by
        unfold VT
        rw [hu', Option.elim_some, hP']
      simp only [e1, e2, lintegral_const, measure_univ, mul_one, eI, eE]
      refine add_le_add ?_ le_rfl
      refine step_new hd hlam hr U t a w₁ w₂ hw P hC y w hnew c₀.1 _ _ rfl rfl
        (hsite c₀.1 fun e => ?_)
      exact absurd ((rec?_some hu).2.trans e.symm) (hnew c₀ (rec?_some hu).1)
    | none =>
      have hno := rec?_none.1 hu
      have eE : E N g = 0 := by simp only [hE, VT, ← hP, hu, Option.elim_none]
      have eI : I N g = 0 := by
        simp only [hI, hRc, ← hP]
        exact ite_eq_right fun ⟨c, hc, e⟩ => hno c hc e
      rw [eE, eI, add_zero, zero_add]
      by_cases hwa : w = (t, a)
      · have hu' : ∀ D, rec? (dstep (fun _ => D) H P).2 (t, a)
            = some (y, w, dout (fun _ => D) P.1 y) := fun D => by
          rw [hP', rec?_snoc, hu, Option.none_or, ite_eq_left hwa]
        have e2 : ∀ D, Rc (dstep (fun _ => D) H P) = h₀ := fun D => by
          simp only [hRc]
          exact ite_eq_left ⟨_, rec?_some (hu' D)⟩
        simp only [e2, lintegral_const, measure_univ, mul_one]
        have h0 : ∀ s, reveal P.2 t a s y = (0, y) := fun s => by
          cases s with
          | nil => rfl
          | cons i s => rw [reveal, hu]; rfl
        have e1 : ∀ D, VT U t a w₁ w₂ (dstep (fun _ => D) H P).2 = ENNReal.ofReal
            (hT U (w₁.length + w₂.length
              - ((reveal (P.2 ++ [(y, w, dout (fun _ => D) P.1 y)]) t a w₁ y).1
                + (reveal (P.2 ++ [(y, w, dout (fun _ => D) P.1 y)]) t a w₂ y).1))
              ((reveal (P.2 ++ [(y, w, dout (fun _ => D) P.1 y)]) t a w₂ y).2
                - (reveal (P.2 ++ [(y, w, dout (fun _ => D) P.1 y)]) t a w₁ y).2)) := fun D => by
          unfold VT
          rw [hu', Option.elim_some, hP']
        simp only [e1]
        refine (step_new hd hlam hr U t a w₁ w₂ hw P hC y w hnew y (0, y) (0, y)
          (h0 w₁).symm (h0 w₂).symm (hsite y fun _ => rfl)).trans_eq ?_
        rw [hh₀]
        simp
      · have hu' : ∀ D, rec? (dstep (fun _ => D) H P).2 (t, a) = none := fun D => by
          rw [hP', rec?_snoc, hu, Option.none_or, ite_eq_right hwa]
        have e1 : ∀ D, VT U t a w₁ w₂ (dstep (fun _ => D) H P).2 = 0 := fun D => by
          unfold VT
          rw [hu', Option.elim_none]
        simp only [e1, lintegral_zero, zero_le]
  have hEI : ∀ N, ∫⁻ g, E N g ∂μ ≤ ∫⁻ g, I N g ∂μ := by
    intro N
    induction N with
    | zero =>
      have : ∀ g, E 0 g = 0 := fun g => rfl
      simp only [this, lintegral_zero, zero_le]
    | succ N ih =>
      have eE : ∫⁻ g, E (N + 1) g ∂μ = ∫⁻ g, ∫⁻ D,
          VT U t a w₁ w₂ (dstep (fun _ => D) H (stateN α H N g)).2 ∂drwOne d lam r p ∂μ :=
        lintegral_dstep lam r p hd hlam hr α H N fun P => VT U t a w₁ w₂ P.2
      have eI : ∫⁻ g, I (N + 1) g ∂μ = ∫⁻ g, ∫⁻ D,
          Rc (dstep (fun _ => D) H (stateN α H N g)) ∂drwOne d lam r p ∂μ :=
        lintegral_dstep lam r p hd hlam hr α H N Rc
      have hfin : ∫⁻ g, I N g ∂μ ≠ ∞ := by
        refine ne_top_of_le_ne_top (b := h₀) ENNReal.ofReal_ne_top ?_
        refine (lintegral_mono (g := fun _ => h₀) fun g => ?_).trans_eq (by simp)
        simp only [hI, hRc]
        split_ifs <;> simp
      have h := lintegral_mono (μ := μ) (key N)
      rw [lintegral_add_right _ (hIm N), lintegral_add_left (hEm N), ← eE, ← eI] at h
      refine (ENNReal.add_le_add_iff_right hfin).1 (h.trans ?_)
      rw [add_comm (∫⁻ g, I (N + 1) g ∂μ)]
      exact add_le_add ih le_rfl
  have hI' : ∫⁻ g, I N g ∂μ = h₀ * μ {g | ∃ c ∈ (stateN α H N g).2, c.2.1 = (t, a)} := by
    have hm : MeasurableSet {g : ℕ → Drw d | ∃ c ∈ (stateN α H N g).2, c.2.1 = (t, a)} :=
      measurableSet_setOfPred.2 (measurable_stateN α H N fun P => ∃ c ∈ P.2, c.2.1 = (t, a))
    rw [← lintegral_indicator_const hm]
    refine lintegral_congr fun g => ?_
    simp only [hI, hRc, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [← hI']
  refine le_trans ?_ (hEI N)
  have hm : MeasurableSet {g : ℕ → Drw d | ∃ c₀ ∈ (stateN α H N g).2, c₀.2.1 = (t, a)
      ∧ (reveal (stateN α H N g).2 t a w₁ c₀.1).1 = w₁.length
      ∧ (reveal (stateN α H N g).2 t a w₂ c₀.1).1 = w₂.length
      ∧ (reveal (stateN α H N g).2 t a w₂ c₀.1).2
          - (reveal (stateN α H N g).2 t a w₁ c₀.1).2 ∈ U} :=
    measurableSet_setOfPred.2 (measurable_stateN α H N fun P => ∃ c₀ ∈ P.2, c₀.2.1 = (t, a)
      ∧ (reveal P.2 t a w₁ c₀.1).1 = w₁.length ∧ (reveal P.2 t a w₂ c₀.1).1 = w₂.length
      ∧ (reveal P.2 t a w₂ c₀.1).2 - (reveal P.2 t a w₁ c₀.1).2 ∈ U)
  rw [← lintegral_indicator_one hm]
  refine lintegral_mono fun g => Set.indicator_le (fun g hg => ?_) g
  obtain ⟨c₀, hc₀, e0, e1, e2, hU⟩ := hg
  obtain ⟨_, hn, _⟩ := closed_of_record hRec α H hH g N
  have hu : rec? (stateN α H N g).2 (t, a) = some c₀ := e0 ▸ rec?_of_mem hn hc₀
  simp only [hE, VT, hu, Option.elim_some, Pi.one_apply]
  rw [e1, e2]
  simp only [Nat.sub_self, hT, ite_eq_left hU, ENNReal.ofReal_one, le_refl]

/-- Two paths below a vertex end at sites whose difference lies in `U` with at most the probability
of the walk, given that the vertex is recorded. -/
theorem path_bound (hRec : RecordStmt) {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (α : Torus d n →₀ ℕ) (H : ℕ) (hH : 1 ≤ H)
    (U : Finset (Torus d n)) (t : ℕ) (a w₁ w₂ : List ℕ) (hw : Fork w₁ w₂) (N : ℕ) :
    drwLaw d lam r p {g | ∃ c₁ ∈ (stateN α H N g).2, ∃ c₂ ∈ (stateN α H N g).2,
        c₁.2.1 = (t, a ++ w₁) ∧ c₂.2.1 = (t, a ++ w₂) ∧ c₂.1 - c₁.1 ∈ U}
      ≤ ENNReal.ofReal (hT U (w₁.length + w₂.length) 0)
        * drwLaw d lam r p {g | ∃ c ∈ (stateN α H N g).2, c.2.1 = (t, a)}  := by
  refine le_trans (measure_mono fun g hg => ?_)
    (path_bound_reveal hRec hd hlam hr α H hH U t a w₁ w₂ hw N)
  obtain ⟨c₁, h1, c₂, h2, e1, e2, hU⟩ := hg
  obtain ⟨hC, hn, _⟩ := closed_of_record hRec α H hH g N
  have hL := linked_stateN α H N g
  obtain ⟨c₀, hc₀, e0⟩ : ∃ c ∈ (stateN α H N g).2, c.2.1 = (t, a) := by
    by_contra h
    push Not at h
    exact not_below hC h w₁ c₁ h1 e1
  have r1 := reveal_full hL hC hn t w₁ a c₀ c₁ hc₀ e0 h1 e1
  have r2 := reveal_full hL hC hn t w₂ a c₀ c₂ hc₀ e0 h2 e2
  refine ⟨c₀, hc₀, e0, ?_, ?_, ?_⟩
  · rw [r1]
  · rw [r2]
  · rw [r1, r2]
    exact hU

/-! ## The transfer to the exploration on the torus -/

lemma dstep_done (g : ℕ → Drw d) (H : ℕ) (P : Exp d n × List (Rec d n)) (h : P.1.done) :
    dstep g H P = P := by
  obtain ⟨h1, h2, h3⟩ := h
  simp [dstep, h1, h2, h3]

lemma acc_prefix_dstep (g : ℕ → Drw d) (H : ℕ) (P : Exp d n × List (Rec d n)) :
    P.1.acc <+: (dstep g H P).1.acc := by
  rcases hq : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
  · simp only [dstep, hq]
    split_ifs <;> exact List.prefix_rfl
  · by_cases hf : P.1.forest = true
    · by_cases ha : P.1.accepts H y w
      · simp only [dstep, hq, ite_eq_left hf, ite_eq_left ha]
        exact List.prefix_append _ _
      · simp only [dstep, hq, ite_eq_left hf, ite_eq_right ha]
        exact List.prefix_rfl
    · simp only [dstep, hq, ite_eq_right hf]
      exact List.prefix_rfl

/-- The accepted vertices on the torus: measurability and law. -/
lemma explo_acc_law (hE : ExploStmt) (hL : LazyStmt) (hR : RecordStmt) {lam r p : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (α : Torus d n →₀ ℕ) (H : ℕ) (hH : 1 ≤ H) :
    (∀ (γ : Type) [MeasurableSpace γ] (F : List (Torus d n × Vtx) → γ),
      AEMeasurable (fun κ => F (explo α H κ).acc) (lawT d n lam r p)) ∧
    (∀ F : List (Torus d n × Vtx) → ℝ≥0∞, ∫⁻ κ, F (explo α H κ).acc ∂lawT d n lam r p
      = ∫⁻ g, F (drun α H g).1.acc ∂drwLaw d lam r p) ∧
    ∀ᵐ g ∂drwLaw d lam r p, ∀ᶠ N in Filter.atTop, stateN α H N g = drun α H g := by
  classical
  obtain ⟨obs, hfib, hfin, hae⟩ := hL hE H d n lam r p hd hlam hr hp α
  set μ := lawT d n lam r p with hμ
  set ν := drwLaw d lam r p with hν
  let _ : MeasurableSpace (List (Rec d n) × ℕ) := ⊤
  have mX : Measurable obs := measurable_to_countable' fun c => (hfib c).1
  have mY : Measurable (obsD α H) := measurable_to_countable' fun c => (hfib c).2.1
  have hmap : μ.map obs = ν.map (obsD α H) := by
    refine Measure.ext_of_singleton fun c => ?_
    rw [Measure.map_apply mX (measurableSet_singleton c),
      Measure.map_apply mY (measurableSet_singleton c)]
    exact (hfib c).2.2
  have hrun : ∀ g : ℕ → Drw d, ∃ k, drun α H g = stateN α H k g := by
    intro g
    unfold drun
    split
    · exact ⟨_, rfl⟩
    · exact ⟨0, rfl⟩
  have hacc : ∀ g : ℕ → Drw d,
      (drun α H g).1.acc = (obsD α H g).1.map fun q => (q.1, q.2.1) := by
    intro g
    obtain ⟨k, hk⟩ := hrun g
    change _ = (drun α H g).2.map fun q => (q.1, q.2.1)
    rw [hk]
    exact (hR d n α H hH g k).1
  refine ⟨fun γ _ F => ?_, fun F => ?_, ?_⟩
  · have hm : Measurable fun c : List (Rec d n) × ℕ => F (c.1.map fun q => (q.1, q.2.1)) :=
      fun _ _ => MeasurableSet.of_discrete
    refine (hm.comp mX).aemeasurable.congr (hae.mono fun κ hκ => ?_)
    simp only [Function.comp_apply, hκ.1]
  · set G : List (Rec d n) × ℕ → ℝ≥0∞ := fun c => F (c.1.map fun q => (q.1, q.2.1)) with hG
    have hGm : Measurable G := Measurable.of_discrete
    have h1 : ∫⁻ κ, F (explo α H κ).acc ∂μ = ∫⁻ κ, G (obs κ) ∂μ := by
      refine lintegral_congr_ae (hae.mono fun κ hκ => ?_)
      simp only [hG, hκ.1]
    rw [h1, ← lintegral_map hGm mX, hmap, lintegral_map hGm mY]
    exact lintegral_congr fun g => by rw [hacc]
  · refine hfin.mono fun g hg => ?_
    have e : drun α H g = stateN α H (Nat.find hg) g := dite_eq_left hg
    refine Filter.eventually_atTop.2 ⟨Nat.find hg, fun N hN => ?_⟩
    induction N, hN using Nat.le_induction with
    | base => exact e.symm
    | succ N _ ih => rw [stateN_succ, ih, dstep_done g H _ (e ▸ Nat.find_spec hg)]

/-- After `N` moves there are at most as many accepted vertices as at the end. -/
lemma drive_len_le (hE : ExploStmt) (hL : LazyStmt) (hR : RecordStmt) {lam r p : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (α : Torus d n →₀ ℕ) (H : ℕ) (hH : 1 ≤ H) (N : ℕ) :
    ∫⁻ g, ((stateN α H N g).1.acc.length : ℝ≥0∞) ∂drwLaw d lam r p
      ≤ ∫⁻ κ, ((explo α H κ).acc.length : ℝ≥0∞) ∂lawT d n lam r p := by
  obtain ⟨_, hint, hstab⟩ := explo_acc_law hE hL hR hd hlam hr hp α H hH
  rw [hint fun l => (l.length : ℝ≥0∞)]
  refine lintegral_mono_ae (hstab.mono fun g hg => ?_)
  obtain ⟨M, hM, hMN⟩ := (hg.and (Filter.eventually_ge_atTop N)).exists
  have hmono : ∀ K, N ≤ K → (stateN α H N g).1.acc <+: (stateN α H K g).1.acc := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ K _ ih =>
      rw [stateN_succ]
      exact ih.trans (acc_prefix_dstep _ _ _)
  exact_mod_cast (hM ▸ hmono M hMN).length_le

/-- A bound for a function of the accepted vertices, uniform in the number of moves of the driven
exploration, holds for the finished exploration on the torus. -/
theorem explo_le_of_drive (hE : ExploStmt) (hL : LazyStmt) (hR : RecordStmt) {lam r p : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (α : Torus d n →₀ ℕ) (H : ℕ) (hH : 1 ≤ H) (F : List (Torus d n × Vtx) → ℝ≥0∞) (B : ℝ≥0∞)
    (h : ∀ N, ∫⁻ g, F (stateN α H N g).1.acc ∂drwLaw d lam r p ≤ B) :
    ∫⁻ κ, F (explo α H κ).acc ∂lawT d n lam r p ≤ B := by
  obtain ⟨_, hint, hstab⟩ := explo_acc_law hE hL hR hd hlam hr hp α H hH
  have hlim : ∀ᵐ g ∂drwLaw d lam r p, F (drun α H g).1.acc
      = Filter.liminf (fun N => F (stateN α H N g).1.acc) Filter.atTop := by
    refine hstab.mono fun g hg => ?_
    have he : (fun N => F (stateN α H N g).1.acc)
        =ᶠ[Filter.atTop] fun _ => F (drun α H g).1.acc :=
      hg.mono fun N hN => by
        change F (stateN α H N g).1.acc = _
        rw [hN]
    rw [Filter.liminf_congr he, Filter.liminf_const]
  rw [hint, lintegral_congr_ae hlim]
  refine (lintegral_liminf_le fun N => measurable_stateN α H N fun P => F P.1.acc).trans ?_
  exact Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall h)

end ArwHighDim.Seeded.Lower.LowerCut
