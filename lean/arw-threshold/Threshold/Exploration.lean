/-
The exploration of the range up to `n` sites as a sequence of questions about the initial bits:
everything in `ExplorationPiece` but the three measurability clauses (l. 211).
-/
import Threshold.ExplorationRun

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

namespace Explore

variable {d : ℕ}

/-! ## The sites in the order of their discovery -/

/-- The `k`-th site found after the origin, counting from `0`. -/
noncomputable def disc (ω : Env d) (k : ℕ) : Option (Site d) :=
  open Classical in
  if h : ∃ t, k + 1 < (state ω t).2.length then (state ω (Nat.find h)).2[k + 1]? else none

lemma disc_eq (ω : Env d) (k t : ℕ) (h : k + 1 < (state ω t).2.length) :
    disc ω k = (state ω t).2[k + 1]? := by
  classical
  have h' : ∃ t, k + 1 < (state ω t).2.length := ⟨t, h⟩
  rw [disc, dite_eq_left h']
  exact (state_get_mono ω (Nat.find_min' h' h) (Nat.find_spec h')).symm

lemma disc_eq_none_iff (ω : Env d) (k : ℕ) :
    disc ω k = none ↔ ∀ t, (state ω t).2.length ≤ k + 1 := by
  constructor
  · intro h t
    by_contra ht
    rw [disc_eq ω k t (not_le.1 ht), List.getElem?_eq_none_iff] at h
    exact ht h
  · intro h
    rw [disc, dite_eq_right]
    exact fun ⟨t, ht⟩ => absurd (h t) (not_le.2 ht)

lemma disc_eq_some_iff (ω : Env d) (k : ℕ) (y : Site d) :
    disc ω k = some y ↔ ∃ t, (state ω t).2[k + 1]? = some y := by
  constructor
  · intro h
    have h' : ¬ ∀ t, (state ω t).2.length ≤ k + 1 := fun c => by
      rw [(disc_eq_none_iff ω k).2 c] at h
      exact Option.some_ne_none y h.symm
    obtain ⟨t, ht⟩ := not_forall.1 h'
    exact ⟨t, (disc_eq ω k t (not_le.1 ht)).symm.trans h⟩
  · rintro ⟨t, ht⟩
    rw [disc_eq ω k t (List.getElem?_eq_some_iff.1 ht).1, ht]

lemma disc_inj (ω : Env d) {i j : ℕ} {y : Site d} (hi : disc ω i = some y)
    (hj : disc ω j = some y) : i = j := by
  obtain ⟨s, hs⟩ := (disc_eq_some_iff _ _ _).1 hi
  obtain ⟨t, ht⟩ := (disc_eq_some_iff _ _ _).1 hj
  have hs' := (state_get_mono ω (le_max_left s t) (List.getElem?_eq_some_iff.1 hs).1).trans hs
  have ht' := (state_get_mono ω (le_max_right s t) (List.getElem?_eq_some_iff.1 ht).1).trans ht
  have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 hs').1
    (inv_state ω (max s t)).nodup).1 (hs'.trans ht'.symm)
  omega

/-- The states depend only on the bits of the sites found before. -/
lemma state_congr (a a' : Site d → Bool) (ξ : Site d → ℕ → Instr d) (t : ℕ)
    (h : ∀ s < t, ∀ x ∈ (state (a, ξ) s).2, x = 0 ∨ a x = a' x) :
    state (a', ξ) t = state (a, ξ) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e := ih fun s hs => h s (by omega)
    have hact : act (a', ξ) (state (a, ξ) t).1 = act (a, ξ) (state (a, ξ) t).1 := by
      funext x
      by_cases hx : x ∈ (state (a, ξ) t).2
      · unfold act
        rw [conf_congr a a' ξ x (h t (by omega) x hx)]
      · have h1 : act (a, ξ) (state (a, ξ) t).1 x = 0 :=
          Nat.eq_zero_of_not_pos fun hp => hx ((inv_state _ t).active hp)
        have h2 : act (a', ξ) (state (a, ξ) t).1 x = 0 := by
          refine Nat.eq_zero_of_not_pos fun hp => hx ?_
          have := (inv_state (a', ξ) t).active (x := x)
          rw [e] at this
          exact this hp
        rw [h1, h2]
    change step (a', ξ) (state (a', ξ) t) = step (a, ξ) (state (a, ξ) t)
    rw [e]
    unfold step
    rw [hact]
    rfl

lemma disc_congr (a a' : Site d → Bool) (ξ : Site d → ℕ → Instr d) (k : ℕ)
    (h : ∀ i < k, ∀ y, disc (a, ξ) i = some y → a y = a' y) (j : ℕ) (hj : j ≤ k) :
    disc (a', ξ) j = disc (a, ξ) j := by
  have key : ∀ t, (∀ s < t, (state (a, ξ) s).2.length ≤ k + 1) →
      state (a', ξ) t = state (a, ξ) t := by
    intro t ht
    refine state_congr a a' ξ t fun s hs x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    cases i with
    | zero =>
      left
      have := (inv_state (a, ξ) s).head
      rw [List.getElem?_eq_getElem hi] at this
      exact Option.some.inj this
    | succ i =>
      right
      have := ht s hs
      exact h i (by omega) _ ((disc_eq _ _ _ hi).trans (List.getElem?_eq_getElem hi))
  by_cases hex : ∃ t, j + 1 < (state (a, ξ) t).2.length
  · classical
    have hmin : ∀ s < Nat.find hex, (state (a, ξ) s).2.length ≤ k + 1 := fun s hs => by
      have := Nat.find_min hex hs
      omega
    have e := key _ hmin
    rw [disc_eq _ j (Nat.find hex) (Nat.find_spec hex),
      disc_eq _ j (Nat.find hex) (e ▸ Nat.find_spec hex), e]
  · have hle : ∀ t, (state (a, ξ) t).2.length ≤ j + 1 := fun t =>
      not_lt.1 fun c => hex ⟨t, c⟩
    have e : ∀ t, state (a', ξ) t = state (a, ξ) t := fun t =>
      key t fun s _ => (hle s).trans (by omega)
    rw [(disc_eq_none_iff _ _).2 hle, (disc_eq_none_iff _ _).2 fun t => by rw [e t]; exact hle t]

/-! ## The questions -/

/-- The bits which are `true` on `S` and `false` elsewhere. -/
def bits (S : Finset (Site d)) : Site d → Bool := fun x => decide (x ∈ S)

/-- Read one answer: the set of the sites known to hold a sleeper, and the number of answers. -/
noncomputable def tstep (ξ : Site d → ℕ → Instr d) (c : Finset (Site d) × ℕ) (b : Bool) :
    Finset (Site d) × ℕ :=
  (if b then c.1 ∪ (disc (bits c.1, ξ) c.2).toFinset else c.1, c.2 + 1)

/-- The sites known to hold a sleeper after the answers `l`. -/
noncomputable def tru (ξ : Site d → ℕ → Instr d) (l : List Bool) : Finset (Site d) :=
  (l.foldl (tstep ξ) (∅, 0)).1

/-- The next site whose bit is asked, after the answers `l`. -/
noncomputable def next (n : ℕ) (ξ : Site d → ℕ → Instr d) (l : List Bool) : Option (Site d) :=
  if l.length + 1 < n then disc (bits (tru ξ l), ξ) l.length else none

/-- At least `n` sites are found when the bits outside the known sleepers are `false`. -/
def setA (n : ℕ) : Set ((Site d → ℕ → Instr d) × List Bool) :=
  {z | ∃ t, n ≤ (state (bits (tru z.1 z.2), z.1) t).2.length}

lemma fold_count (ξ : Site d → ℕ → Instr d) (l : List Bool) :
    (l.foldl (tstep ξ) (∅, 0)).2 = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih => simp [List.foldl_append, tstep, ih]

lemma tru_snoc (ξ : Site d → ℕ → Instr d) (l : List Bool) (b : Bool) :
    tru ξ (l ++ [b]) =
      if b then tru ξ l ∪ (disc (bits (tru ξ l), ξ) l.length).toFinset else tru ξ l := by
  simp only [tru, List.foldl_append, List.foldl_cons, List.foldl_nil, tstep, fold_count]

/-- A further answer does not move the sites found up to then. -/
lemma disc_snoc (ξ : Site d → ℕ → Instr d) (l : List Bool) (b : Bool) (j : ℕ)
    (hj : j ≤ l.length) :
    disc (bits (tru ξ (l ++ [b])), ξ) j = disc (bits (tru ξ l), ξ) j := by
  refine disc_congr _ _ ξ l.length (fun i hi y hy => ?_) j hj
  unfold bits
  rw [tru_snoc]
  split_ifs
  · rw [decide_eq_decide, Finset.mem_union, Option.mem_toFinset]
    refine ⟨Or.inl, fun h => h.resolve_right fun h' => ?_⟩
    have := disc_inj _ hy h'
    omega
  · rfl

lemma disc_take (ξ : Site d → ℕ → Instr d) (l : List Bool) (j m : ℕ) (hjm : j ≤ m)
    (hm : m ≤ l.length) :
    disc (bits (tru ξ l), ξ) j = disc (bits (tru ξ (l.take m)), ξ) j := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l b ih =>
    rw [List.length_append, List.length_singleton] at hm
    rcases Nat.of_le_succ hm with h | h
    · rw [disc_snoc ξ l b j (hjm.trans h), List.take_append_of_le_length h, ih h]
    · rw [List.take_of_length_le (by simp [h])]

lemma mem_tru (ξ : Site d → ℕ → Instr d) (l : List Bool) (x : Site d) (hx : x ∈ tru ξ l) :
    ∃ i < l.length, disc (bits (tru ξ l), ξ) i = some x := by
  induction l using List.reverseRecOn with
  | nil => simp [tru] at hx
  | append_singleton l b ih =>
    have old : x ∈ tru ξ l →
        ∃ i < (l ++ [b]).length, disc (bits (tru ξ (l ++ [b])), ξ) i = some x := by
      intro h
      obtain ⟨i, hi, e⟩ := ih h
      exact ⟨i, by simp; omega, (disc_snoc ξ l b i hi.le).trans e⟩
    rw [tru_snoc] at hx
    split_ifs at hx
    · rcases Finset.mem_union.1 hx with h | h
      · exact old h
      · exact ⟨l.length, by simp,
          (disc_snoc ξ l b _ le_rfl).trans (Option.mem_toFinset.1 h)⟩
    · exact old hx

private lemma answers_stuck {ι : Type} (nx : List Bool → Option ι) (a : ι → Bool) (m : ℕ)
    (h : (answers nx a m).length < m) : nx (answers nx a m) = none := by
  induction m with
  | zero => simp at h
  | succ m ih =>
    cases e : nx (answers nx a m) with
    | none =>
      have : answers nx a (m + 1) = answers nx a m := by simp [answers, e]
      rw [this, e]
    | some i =>
      have : answers nx a (m + 1) = answers nx a m ++ [a i] := by simp [answers, e]
      rw [this, List.length_append, List.length_singleton] at h
      rw [ih (by omega)] at e
      exact (Option.some_ne_none i e.symm).elim

/-- With the answers taken from `a`, the known bits are those of `a` at the sites asked. -/
lemma answers_spec (n : ℕ) (a : Site d → Bool) (ξ : Site d → ℕ → Instr d) (m : ℕ) :
    (answers (next n ξ) a m).length ≤ n - 1 ∧
      ∀ i < (answers (next n ξ) a m).length,
        ∃ y, disc (a, ξ) i = some y ∧ (y ∈ tru ξ (answers (next n ξ) a m) ↔ a y = true) := by
  induction m with
  | zero => simp [answers]
  | succ m ih =>
    cases e : next n ξ (answers (next n ξ) a m) with
    | none =>
      have : answers (next n ξ) a (m + 1) = answers (next n ξ) a m := by simp [answers, e]
      rw [this]
      exact ih
    | some y =>
      have hs : answers (next n ξ) a (m + 1) = answers (next n ξ) a m ++ [a y] := by
        simp [answers, e]
      rw [hs]
      generalize answers (next n ξ) a m = l at ih e
      unfold next at e
      split_ifs at e with hn
      have hb : ∀ j ≤ l.length, disc (bits (tru ξ l), ξ) j = disc (a, ξ) j := by
        intro j hj
        refine disc_congr a _ ξ l.length (fun i hi z hz => ?_) j hj
        obtain ⟨w, hw, hiff⟩ := ih.2 i hi
        obtain rfl : w = z := Option.some.inj (hw.symm.trans hz)
        rw [Bool.eq_iff_iff]
        simp [bits, hiff]
      have hy : disc (a, ξ) l.length = some y := (hb _ le_rfl).symm.trans e
      have hnew : y ∉ tru ξ l := by
        intro h
        obtain ⟨i, hi, h'⟩ := mem_tru ξ l y h
        have := disc_inj _ ((hb i hi.le).symm.trans h') hy
        omega
      refine ⟨by simp; omega, fun i hi => ?_⟩
      rw [List.length_append, List.length_singleton] at hi
      rw [tru_snoc, e]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · obtain ⟨w, hw, hiff⟩ := ih.2 i h
        have hwy : w ≠ y := fun c => by
          have := disc_inj _ hw (c ▸ hy)
          omega
        refine ⟨w, hw, ?_⟩
        split_ifs <;> simp [hwy, hiff]
      · refine ⟨y, h ▸ hy, ?_⟩
        split_ifs with hay <;> simp [hay, hnew]

/-! ## The clauses -/

lemma length_le_R (ω : Env d) (t : ℕ) : ((state ω t).2.length : ℕ∞) ≤ R ω := by
  classical
  rw [← List.toFinset_card_of_nodup (inv_state ω t).nodup, ← Set.encard_coe_eq_coe_finsetCard]
  exact Set.encard_le_encard fun y hy => (inv_state ω t).vis y (by simpa using hy)

/-- A range of `n` sites or more is found by the exploration. -/
lemma exists_state_of_le_R (hLA : LeastActionPiece) (hBS : BoxStablePiece) (hd : 1 ≤ d)
    (ω : Env d) (hG : Good ω) (n : ℕ) (hR : (n : ℕ∞) ≤ R ω) :
    ∃ t, n ≤ (state ω t).2.length := by
  classical
  by_contra hcon
  have hlt : ∀ t, (state ω t).2.length < n := fun t => not_le.1 fun c => hcon ⟨t, c⟩
  by_cases hstop : ∃ t, pick (act ω (state ω t).1) = none
  · obtain ⟨t, ht⟩ := hstop
    rw [pick_eq_none_iff] at ht
    have hsub : Visited ω ⊆ ↑(state ω t).2.toFinset := by
      rintro x ⟨l, hl, hx⟩
      have hle := (hLA d (fun _ => 1) ω (fun _ => le_rfl) l (state ω t).1
        (fun k hk => Nat.one_le_cast.2 (hl k hk))
        (fun k hk => Nat.one_le_cast.2 ((inv_state ω t).legal k hk))
        (fun y => by
          change ((act ω (state ω t).1 y : ℕ) : ℕ∞) < 1
          rw [ht y]
          exact zero_lt_one)).1
      rw [Finset.mem_coe, List.mem_toFinset]
      rcases arrival ω x l hx with rfl | ⟨y, j, p, hj, hp, e⟩
      · exact List.mem_of_getElem? (inv_state ω t).head
      · exact e ▸ (inv_state ω t).jumps y j p (hj.trans_le (hle y)) hp
    have h1 : R ω ≤ ((state ω t).2.length : ℕ∞) := by
      refine (Set.encard_le_encard hsub).trans ?_
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast List.toFinset_card_le _
    exact absurd (hR.trans h1) (not_le.2 (by exact_mod_cast hlt t))
  · have hlen : ∀ t, (state ω t).1.length = t := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        change (step ω (state ω t)).1.length = t + 1
        unfold step
        cases h : pick (act ω (state ω t).1) with
        | none => exact absurd ⟨t, h⟩ hstop
        | some x => simp [push, ih]
    have hbdd : BddAbove (Set.range fun t => (state ω t).2.length) :=
      ⟨n, by rintro _ ⟨t, rfl⟩; exact (hlt t).le⟩
    obtain ⟨t0, ht0⟩ := Nat.sSup_mem (Set.range_nonempty _) hbdd
    have hsub : ∀ t, ∀ x ∈ (state ω t).2, x ∈ (state ω t0).2 := by
      intro t x hx
      rcases le_total t t0 with h | h
      · exact (state_prefix ω h).subset hx
      · have h1 : (state ω t).2.length ≤ (state ω t0).2.length :=
          (le_csSup hbdd ⟨t, rfl⟩).trans_eq ht0.symm
        rw [(state_prefix ω h).eq_of_length_le h1]
        exact hx
    obtain ⟨m, hm, hms⟩ := hBS d hd (state ω t0).2.toFinset ∅ ω hG
    have hleg : LegalFor (thr (state ω t0).2.toFinset ∅) ω (state ω (m.length + 1)).1 := by
      intro k hk
      have hmem := hsub (m.length + 1) _
        ((inv_state ω (m.length + 1)).sub _ (List.getElem_mem hk))
      rw [thr, ite_eq_left (List.mem_toFinset.2 hmem), ite_eq_right (Finset.notMem_empty _)]
      exact Nat.one_le_cast.2 ((inv_state ω (m.length + 1)).legal k hk)
    have h1 : ∀ x : Site d, 1 ≤ thr (state ω t0).2.toFinset ∅ x := by
      intro x
      unfold thr
      split_ifs
      · exact one_le_two
      · exact le_rfl
      · exact le_top
    have hle := (hLA d _ ω h1 _ m hleg hm hms).1
    have := (List.subperm_iff_count.2 fun x => hle x).length_le
    rw [hlen] at this
    omega

end Explore

open Explore

/-- The three measurability clauses of `ExplorationPiece`, for the exploration defined here. -/
def ExplorationMeasurable : Prop :=
  ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n →
    (∀ l, Measurable fun ξ : Site d → ℕ → Instr d => (next n ξ l).isSome) ∧
    (∀ (l : List Bool) (i : Site d),
      MeasurableSet {ξ : Site d → ℕ → Instr d | next n ξ l = some i}) ∧
    (∀ l : List Bool, MeasurableSet {ξ : Site d → ℕ → Instr d | (ξ, l) ∈ setA n})

/-- `ExplorationPiece`, given the measurability of the exploration. -/
theorem ExplorationPiece_of (hm : ExplorationMeasurable) : ExplorationPiece := by
  intro hLA hBS d n hd hn
  refine ⟨next n, setA n, (hm d n hd hn).1, (hm d n hd hn).2.1, (hm d n hd hn).2.2,
    ?_, ?_, ?_⟩
  · intro ξ l h
    unfold next at h
    split_ifs at h with h'
    · omega
    · simp at h
  · intro ξ l j k hjk hk h
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
    have hkl : (l.take k).length = k := List.length_take_of_le hk
    have hjl : (l.take j).length = j := List.length_take_of_le (hjk.le.trans hk)
    have hkn : k + 1 < n := by
      unfold next at hy
      split_ifs at hy with h'
      rwa [hkl] at h'
    rw [hy]
    intro hj
    unfold next at hj hy
    rw [hjl, ite_eq_left (by omega)] at hj
    rw [hkl, ite_eq_left hkn] at hy
    have e := disc_take ξ (l.take k) j j le_rfl (by omega)
    rw [List.take_take, min_eq_left hjk.le] at e
    have := disc_inj _ (e.trans hj) hy
    omega
  · rintro ⟨a, ξ⟩ hG
    change ((n : ℕ∞) ≤ R (a, ξ) ↔ (ξ, answers (next n ξ) a n) ∈ setA n) ∧
      ((answers (next n ξ) a n).length : ℕ∞) + 1 ≤ min (R (a, ξ)) n
    have hsp := answers_spec n a ξ n
    have hst := answers_stuck (next n ξ) a n
    generalize answers (next n ξ) a n = l at hsp hst
    have hstop : next n ξ l = none := hst (by omega)
    have hb : ∀ j ≤ l.length, disc (bits (tru ξ l), ξ) j = disc (a, ξ) j := by
      intro j hj
      refine disc_congr a _ ξ l.length (fun i hi z hz => ?_) j hj
      obtain ⟨w, hw, hiff⟩ := hsp.2 i hi
      obtain rfl : w = z := Option.some.inj (hw.symm.trans hz)
      rw [Bool.eq_iff_iff]
      simp [bits, hiff]
    have hfound : ∃ t, l.length + 1 ≤ (state (a, ξ) t).2.length := by
      cases hl : l.length with
      | zero => exact ⟨0, by simp [state]⟩
      | succ i =>
        obtain ⟨y, hy, -⟩ := hsp.2 i (by omega)
        obtain ⟨t, ht⟩ := (disc_eq_some_iff _ _ _).1 hy
        exact ⟨t, (List.getElem?_eq_some_iff.1 ht).1⟩
    have hiff : (∃ t, n ≤ (state (a, ξ) t).2.length) ↔
        ∃ t, n ≤ (state (bits (tru ξ l), ξ) t).2.length := by
      by_cases hfull : l.length + 1 < n
      · have hnone : disc (a, ξ) l.length = none := by
          rw [← hb _ le_rfl]
          unfold next at hstop
          rwa [ite_eq_left hfull] at hstop
        have hnone' := (hb _ le_rfl).trans hnone
        rw [disc_eq_none_iff] at hnone hnone'
        constructor
        · rintro ⟨t, ht⟩
          have := hnone t
          omega
        · rintro ⟨t, ht⟩
          have := hnone' t
          omega
      · have hln : l.length + 1 = n := by omega
        have h1 : ∃ t, n ≤ (state (a, ξ) t).2.length := hln ▸ hfound
        refine ⟨fun _ => ?_, fun _ => h1⟩
        cases hl : l.length with
        | zero => exact ⟨0, by simp [state]; omega⟩
        | succ i =>
          obtain ⟨y, hy, -⟩ := hsp.2 i (by omega)
          rw [← hb i (by omega)] at hy
          obtain ⟨t, ht⟩ := (disc_eq_some_iff _ _ _).1 hy
          have := (List.getElem?_eq_some_iff.1 ht).1
          exact ⟨t, by omega⟩
    refine ⟨?_, le_min ?_ ?_⟩
    · change (n : ℕ∞) ≤ R (a, ξ) ↔ ∃ t, n ≤ (state (bits (tru ξ l), ξ) t).2.length
      rw [← hiff]
      exact ⟨exists_state_of_le_R hLA hBS hd (a, ξ) hG n,
        fun ⟨t, ht⟩ => le_trans (by exact_mod_cast ht) (length_le_R (a, ξ) t)⟩
    · obtain ⟨t, ht⟩ := hfound
      exact le_trans (by exact_mod_cast ht) (length_le_R (a, ξ) t)
    · exact_mod_cast (show l.length + 1 ≤ n by omega)

end ArwThreshold
