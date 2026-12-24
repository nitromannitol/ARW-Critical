import HighDimSeeded.Cuts.ThreeProb
import HighDimSeeded.Proofs.Shared.SquaresRun
import HighDimSeeded.Proofs.Shared.RetPath4

/-!
The upper bound for the returns through a square (`d4:lem:expansion`, l.253-266).

A return through the three sites of a square which is not a return through two of them either is
one of the two four-step paths around the square, or uses five retained jumps inside the square.
-/

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace SquareUpperProof

open RetReduce SquaresRun

variable {d : ℕ}

/-! ## Instructions used by a list of topplings -/

/-- The pairs (site, instruction number) used by `q` which satisfy `P`. -/
def tset (P : Site d → ℕ → Prop) [∀ x n, Decidable (P x n)] (q : List (Site d)) :
    Finset (Site d × ℕ) :=
  (q.toFinset ×ˢ Finset.range q.length).filter fun m => m.2 < q.count m.1 ∧ P m.1 m.2

lemma mem_tset (P : Site d → ℕ → Prop) [∀ x n, Decidable (P x n)] (q : List (Site d))
    (m : Site d × ℕ) : m ∈ tset P q ↔ m.2 < q.count m.1 ∧ P m.1 m.2 := by
  unfold tset
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  rw [Finset.mem_product, List.mem_toFinset, Finset.mem_range]
  exact ⟨List.count_pos_iff.1 (by omega), lt_of_lt_of_le h.1 List.count_le_length⟩

lemma lt_count_snoc (q : List (Site d)) (x w : Site d) (n : ℕ) :
    n < (q ++ [x]).count w ↔ n < q.count w ∨ (w = x ∧ n = q.count x) := by
  by_cases h : w = x
  · subst h
    rw [List.count_append, List.count_singleton_self]
    simp only [true_and]
    omega
  · rw [List.count_append, List.count_singleton, ite_eq_right (by simpa using Ne.symm h)]
    simp [h]

lemma card_tset_snoc (P : Site d → ℕ → Prop) [∀ x n, Decidable (P x n)] (q : List (Site d))
    (x : Site d) :
    (tset P (q ++ [x])).card = (tset P q).card + if P x (q.count x) then 1 else 0 := by
  have h : tset P (q ++ [x])
      = if P x (q.count x) then insert (x, q.count x) (tset P q) else tset P q := by
    ext ⟨w, n⟩
    split_ifs with hP
    · rw [Finset.mem_insert, mem_tset, mem_tset, lt_count_snoc, Prod.mk.injEq]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact Or.inr ⟨h, h'⟩
        · exact Or.inl h
      · rintro (⟨hw, hn⟩ | ⟨h, h'⟩)
        · refine ⟨Or.inr ⟨hw, hn⟩, ?_⟩
          rw [hw, hn]
          exact hP
        · exact ⟨Or.inl h, h'⟩
    · rw [mem_tset, mem_tset, lt_count_snoc]
      constructor
      · rintro ⟨h | ⟨hw, hn⟩, h'⟩
        · exact ⟨h, h'⟩
        · rw [hw, hn] at h'
          exact absurd h' hP
      · rintro ⟨h, h'⟩
        exact ⟨Or.inl h, h'⟩
  rw [h]
  split_ifs
  · rw [Finset.card_insert_of_notMem]
    rw [mem_tset]
    exact fun h => lt_irrefl _ h.1
  · rfl

/-! ## Runs -/

instance (ξ : RunStacks d) (w y : Site d) (n : ℕ) : Decidable (Hits ξ w y n) := by
  unfold Hits
  infer_instance

/-- The state of one site after one toppling. -/
lemma useK_apply (x : Site d) (ins : Instr d) (keep : Bool) (η : Site d → Option ℕ)
    (z : Site d) :
    useK nbr x ins keep η z
      = if z = x then (if ins = none then sleepTry (η x) else some (actives (η x) - 1))
        else if (∃ e, ins = some e ∧ keep = true ∧ nbr x e = z) then arrive (η z) else η z := by
  cases ins with
  | none =>
    simp only [useK, Function.update_apply]
    split_ifs with h h'
    · rfl
    · obtain ⟨e, he, _⟩ := h'
      cases he
    · rfl
  | some e =>
    have hne : x ≠ nbr x e := (nbr_ne x e).symm
    have h1 : (∃ e', (some e : Instr d) = some e' ∧ keep = true ∧ nbr x e' = z)
        ↔ (keep = true ∧ nbr x e = z) := by
      constructor
      · rintro ⟨e', he, h⟩
        cases he
        exact h
      · exact fun h => ⟨e, rfl, h⟩
    rw [ite_eq_right (show (some e : Instr d) ≠ none by simp)]
    simp only [useK, h1]
    cases keep with
    | false => simp [Function.update_apply]
    | true =>
      simp only [ite_true, true_and, Function.update_apply]
      by_cases hz : z = x
      · subst hz
        rw [ite_eq_right hne, ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right hz]
        by_cases hzn : z = nbr x e
        · subst hzn
          simp [hne.symm]
        · rw [ite_eq_right hzn, ite_eq_right hz, ite_eq_right (Ne.symm hzn)]

lemma run_apply (η : Site d → Option ℕ) (ξ : RunStacks d) (q : List (Site d)) (x z : Site d) :
    (runFrom η ξ (q ++ [x])).1 z
      = useK nbr x (ξ.1 x (q.count x)) (ξ.2 x (q.count x)) (runFrom η ξ q).1 z := by
  rw [runFrom_snoc, runFrom_count]

lemma legal_prefix (η : Site d → Option ℕ) (ξ : RunStacks d) (q r : List (Site d))
    (h : LegalFrom η ξ (q ++ r)) : LegalFrom η ξ q := by
  intro k hk
  have := h k (by rw [List.length_append]; omega)
  rwa [List.take_append_of_le_length hk.le, List.getElem_append_left hk] at this

/-- Jumps used, plus particles, plus the sleeper, is constant up to the arrivals. -/
lemma conservation (η : Site d → Option ℕ) (ξ : RunStacks d) (z : Site d) (q : List (Site d))
    (hq : LegalFrom η ξ q) :
    Nat.count (fun i => ξ.1 z i ≠ none) (q.count z) + actives ((runFrom η ξ q).1 z)
        + (if (runFrom η ξ q).1 z = none then 1 else 0)
      = (tset (Hits ξ z) q).card + actives (η z) + (if η z = none then 1 else 0) := by
  induction q using List.reverseRecOn with
  | nil =>
    have h0 : tset (Hits ξ z) ([] : List (Site d)) = ∅ := rfl
    have h1 : (runFrom η ξ []).1 = η := rfl
    rw [h0, h1, List.count_nil, Nat.count_zero, Finset.card_empty]
  | append_singleton q x ih =>
    obtain ⟨hq', hx⟩ := (legalFrom_snoc η ξ q x).1 hq
    have ih := ih hq'
    rw [card_tset_snoc, run_apply, useK_apply]
    by_cases hz : z = x
    · subst hz
      have hh : ¬Hits ξ z z (q.count z) := by
        rintro ⟨e, _, _, he⟩
        exact nbr_ne z e he
      rw [ite_eq_right hh, Nat.add_zero, ite_eq_left rfl, List.count_append,
        List.count_singleton_self, Nat.count_succ]
      cases hs : (runFrom η ξ q).1 z with
      | none =>
        rw [hs] at hx
        simp [actives] at hx
      | some k =>
        rw [hs] at ih hx
        have hk : 0 < k := by simpa [actives] using hx
        by_cases hI : ξ.1 z (q.count z) = none
        · rw [ite_eq_left hI, ite_eq_right (not_not.2 hI), Nat.add_zero]
          match k, hk with
          | 1, _ => simpa [sleepTry, actives] using ih
          | k + 2, _ => simpa [sleepTry, actives] using ih
        · rw [ite_eq_right hI, ite_eq_left hI]
          simp only [actives, Option.getD_some, reduceCtorEq, ite_false, Nat.add_zero] at ih ⊢
          omega
    · have hc : (q ++ [x]).count z = q.count z := by
        rw [List.count_append, List.count_singleton, ite_eq_right (by simpa using Ne.symm hz),
          Nat.add_zero]
      rw [ite_eq_right hz, hc]
      have hiff : (∃ e, ξ.1 x (q.count x) = some e ∧ ξ.2 x (q.count x) = true ∧ nbr x e = z)
          ↔ Hits ξ z x (q.count x) := Iff.rfl
      by_cases hh : Hits ξ z x (q.count x)
      · rw [ite_eq_left (hiff.2 hh), ite_eq_left hh]
        cases hs : (runFrom η ξ q).1 z with
        | none =>
          rw [hs] at ih
          simp only [actives, Option.getD_none, ite_true, arrive, Option.getD_some,
            reduceCtorEq, ite_false] at ih ⊢
          omega
        | some k =>
          rw [hs] at ih
          simp only [actives, Option.getD_some, arrive, reduceCtorEq, ite_false] at ih ⊢
          omega
      · rw [ite_eq_right (mt hiff.1 hh), ite_eq_right hh, Nat.add_zero]
        exact ih

/-- A site which holds no active particle and receives none is not toppled and does not change. -/
lemma untouched (η : Site d → Option ℕ) (ξ : RunStacks d) (z : Site d) (hz : actives (η z) = 0)
    (q : List (Site d)) (hq : LegalFrom η ξ q)
    (h : ∀ w n, n < q.count w → ¬Hits ξ z w n) :
    q.count z = 0 ∧ (runFrom η ξ q).1 z = η z := by
  have h1 : OneArrival ξ z q := fun y n y' n' hn _ hh _ => absurd hh (h y n hn)
  rcases state_of_one η ξ z hz q hq h1 with ⟨_, hc, hs⟩ | ⟨⟨y, n, hn, hh⟩, _⟩
  · exact ⟨hc, hs⟩
  · exact absurd hh (h y n hn)

/-- A toppled site which held no active particle has received one. -/
lemma exists_hit (η : Site d → Option ℕ) (ξ : RunStacks d) (z : Site d) (hz : actives (η z) = 0)
    (q : List (Site d)) (hq : LegalFrom η ξ (q ++ [z])) :
    ∃ w n, n < q.count w ∧ Hits ξ z w n := by
  obtain ⟨hq', hx⟩ := (legalFrom_snoc η ξ q z).1 hq
  by_contra h
  rw [(untouched η ξ z hz q hq' fun w n hn hh => h ⟨w, n, hn, hh⟩).2] at hx
  omega

lemma exists_prefix (l : List (Site d)) (x : Site d) (n : ℕ) (h : n < l.count x) :
    ∃ q, q ++ [x] <+: l ∧ q.count x = n := by
  induction l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l y ih =>
    rcases (lt_count_snoc l y x n).1 h with h | ⟨rfl, rfl⟩
    · obtain ⟨q, hq, hn⟩ := ih h
      exact ⟨q, hq.trans (List.prefix_append _ _), hn⟩
    · exact ⟨l, List.prefix_rfl, rfl⟩

/-- Topplings of sites outside `T` which send nothing into `T` can be left out. -/
lemma run_filter (η : Site d → Option ℕ) (ξ : RunStacks d) (T : Site d → Prop) [DecidablePred T]
    (q : List (Site d)) (hq : LegalFrom η ξ q)
    (h : ∀ w n, ¬T w → n < q.count w → ∀ z, T z → ¬Hits ξ z w n) :
    LegalFrom η ξ (q.filter (fun x => decide (T x))) ∧ ∀ z, T z →
      (runFrom η ξ (q.filter (fun x => decide (T x)))).1 z = (runFrom η ξ q).1 z ∧
      (q.filter (fun x => decide (T x))).count z = q.count z := by
  induction q using List.reverseRecOn with
  | nil => exact ⟨fun k hk => absurd hk (by simp), fun z _ => ⟨rfl, rfl⟩⟩
  | append_singleton q x ih =>
    obtain ⟨hq', hx⟩ := (legalFrom_snoc η ξ q x).1 hq
    obtain ⟨h1, h2⟩ := ih hq' fun w n hw hn => h w n hw ((lt_count_snoc q x w n).2 (Or.inl hn))
    by_cases hT : T x
    · have hf : (q ++ [x]).filter (fun x => decide (T x))
          = q.filter (fun x => decide (T x)) ++ [x] := by
        simp [List.filter_append, hT]
      rw [hf]
      refine ⟨(legalFrom_snoc η ξ _ x).2 ⟨h1, by rw [(h2 x hT).1]; exact hx⟩, fun z hz => ?_⟩
      constructor
      · rw [run_apply, run_apply, (h2 x hT).2, useK_apply, useK_apply, (h2 x hT).1, (h2 z hz).1]
      · rw [List.count_append, List.count_append, (h2 z hz).2]
    · have hf : (q ++ [x]).filter (fun x => decide (T x)) = q.filter (fun x => decide (T x)) := by
        simp [List.filter_append, hT]
      rw [hf]
      refine ⟨h1, fun z hz => ?_⟩
      have hzx : z ≠ x := fun e => hT (e ▸ hz)
      constructor
      · have hh : ¬Hits ξ z x (q.count x) :=
          h x (q.count x) hT ((lt_count_snoc q x x _).2 (Or.inr ⟨rfl, rfl⟩)) z hz
        rw [run_apply, useK_apply, ite_eq_right hzx, ite_eq_right (show ¬∃ e,
          ξ.1 x (q.count x) = some e ∧ ξ.2 x (q.count x) = true ∧ nbr x e = z from hh)]
        exact (h2 z hz).1
      · rw [(h2 z hz).2, List.count_append, List.count_singleton,
          ite_eq_right (by simpa using Ne.symm hzx), Nat.add_zero]

/-! ## The events -/

/-- The four-step path `v, v+e, v+e+f, v+f, v`. -/
def SqEv (B : Site d → Bool) (v : Site d) (e f : Fin d × Bool) (ξ : RunStacks d) : Prop :=
  RetPath4.Sends false e (ξ.1 v) (ξ.2 v) ∧
    RetPath4.Sends (B (nbr v e)) f (ξ.1 (nbr v e)) (ξ.2 (nbr v e)) ∧
    RetPath4.Sends (B (nbr (nbr v e) f)) (Sq_back e) (ξ.1 (nbr (nbr v e) f)) (ξ.2 (nbr (nbr v e) f)) ∧
    RetPath4.Sends (B (nbr v f)) (Sq_back f) (ξ.1 (nbr v f)) (ξ.2 (nbr v f))

/-! ## The square -/

lemma sum_nbr (x : Site d) (g : Fin d × Bool) :
    ∑ i, nbr x g i = (∑ i, x i) + (if g.2 then 1 else -1) := by
  have h : ∀ i, nbr x g i = x i + if i = g.1 then (if g.2 then 1 else -1) else 0 := by
    intro i
    unfold nbr
    rw [Function.update_apply]
    split_ifs <;> simp_all
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Sites whose coordinate sums have the same parity are not neighbours. -/
lemma nbr_ne_of_parity {x z : Site d} (h : (∑ i, x i) % 2 = (∑ i, z i) % 2) (g : Fin d × Bool) :
    nbr x g ≠ z := by
  intro e
  have := sum_nbr x g
  rw [e] at this
  split_ifs at this <;> omega

/-- The case in which the released particle jumps to `v+e`, with at most four retained jumps
inside the square. -/
lemma square_path (η : Site d → Option ℕ) (ξ : RunStacks d) (v : Site d) (e f : Fin d × Bool)
    (hfe : f.1 ≠ e.1) (hη : HeldState v η) (Z : Finset (Site d))
    (hZ : ∀ x, x ∈ Z ↔ x = v ∨ x = nbr v e ∨ x = nbr (nbr v e) f ∨ x = nbr v f)
    (l : List (Site d))
    (hl : ∀ x ∈ l, x = nbr v e ∨ x = nbr (nbr v e) f ∨ x = nbr v f)
    (hleg : LegalFrom η ξ (v :: l)) (hend : 0 < actives ((runFrom η ξ (v :: l)).1 v))
    [∀ x n, Decidable (∃ w ∈ Z, Hits ξ w x n)]
    (hfour : (tset (fun x n => ∃ w ∈ Z, Hits ξ w x n) (v :: l)).card ≤ 4)
    (h1 : ¬RetFrom η ξ v {nbr v e, nbr (nbr v e) f})
    (hv : Hits ξ (nbr v e) v 0) :
    SqEv (fun x => decide (η x = none)) v e f ξ := by
  classical
  set a := nbr v e with ha
  set y := nbr a f with hy
  set k := nbr v f with hk
  have hyk : y = nbr k e := by rw [hy, ha, hk]; exact RetPath4.nbr_comm v e f
  have hav : a ≠ v := nbr_ne v e
  have hkv : k ≠ v := nbr_ne v f
  have hya : y ≠ a := nbr_ne a f
  have hyk' : y ≠ k := by rw [hyk]; exact nbr_ne k e
  have hak : a ≠ k := fun h => hfe (congrArg Prod.fst (Sq_nbr_inj h)).symm
  have hyv : y ≠ v := by
    rw [hy, ha, Ne, Sq_nbr_back]
    exact fun h => hfe (by rw [h]; rfl)
  -- non-adjacency
  have hpa : (∑ i, a i) % 2 = (∑ i, k i) % 2 := by
    rw [ha, hk, sum_nbr, sum_nbr]
    split_ifs <;> omega
  have hpv : (∑ i, v i) % 2 = (∑ i, y i) % 2 := by
    rw [hy, ha, sum_nbr, sum_nbr]
    split_ifs <;> omega
  have hZa : a ∈ Z := (hZ a).2 (by tauto)
  have hZy : y ∈ Z := (hZ y).2 (by tauto)
  have hZk : k ∈ Z := (hZ k).2 (by tauto)
  have hZv : v ∈ Z := (hZ v).2 (by tauto)
  have h0 : ∀ x, x ≠ v → actives (η x) = 0 := hη.2
  have hmem : ∀ x ∈ v :: l, x = v ∨ x = a ∨ x = y ∨ x = k := by
    intro x hx
    rcases List.mem_cons.1 hx with h | h
    · exact Or.inl h
    · exact Or.inr (hl x h)
  have hsite : ∀ (q : List (Site d)), q <+: v :: l → ∀ w n, n < q.count w →
      w = v ∨ w = a ∨ w = y ∨ w = k := fun q hq w n hn =>
    hmem w (hq.subset (List.count_pos_iff.1 (by omega)))
  have hcv : (v :: l).count v = 1 := by
    have : v ∉ l := fun h => by
      rcases hl v h with h | h | h
      exacts [hav h.symm, hyv h.symm, hkv h.symm]
    rw [List.count_cons_self, List.count_eq_zero.2 this]
  -- a jump into `v`
  have hinto_v : ∃ x n, n < (v :: l).count x ∧ Hits ξ v x n := by
    have hc := conservation η ξ v (v :: l) hleg
    rw [hcv] at hc
    have hs : (runFrom η ξ (v :: l)).1 v ≠ none := fun h => by
      rw [h] at hend
      simp [actives] at hend
    rw [ite_eq_right hs, hη.1] at hc
    simp only [actives, Option.getD_some, reduceCtorEq, ite_false, Nat.add_zero] at hc hend
    obtain ⟨g, hg, _⟩ := hv
    have h1c : Nat.count (fun i => ξ.1 v i ≠ none) 1 = 1 := by
      rw [Nat.count_succ, Nat.count_zero, ite_eq_left (by rw [hg]; simp)]
    rw [h1c] at hc
    have : 0 < (tset (Hits ξ v) (v :: l)).card := by omega
    obtain ⟨⟨x, n⟩, hm⟩ := Finset.card_pos.1 this
    rw [mem_tset] at hm
    exact ⟨x, n, hm.1, hm.2⟩
  obtain ⟨xv, nv, hnv, hhv⟩ := hinto_v
  have hxv : xv = a ∨ xv = k := by
    obtain ⟨g, _, _, hg⟩ := hhv
    rcases hsite _ List.prefix_rfl xv nv hnv with h | h | h | h
    · exact absurd (h ▸ hg) (nbr_ne v g)
    · exact Or.inl h
    · exact absurd (h ▸ hg) (nbr_ne_of_parity hpv.symm g)
    · exact Or.inr h
  -- `k` is toppled
  have hkl : k ∈ l := by
    by_contra hkl
    refine h1 ⟨l, fun x hx => ?_, hleg, hend⟩
    rcases hl x hx with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (h ▸ hx) hkl
  obtain ⟨q0, r0, hl0, hkq0⟩ := List.eq_append_cons_of_mem hkl
  have hpre0 : (v :: q0) ++ [k] <+: v :: l := ⟨r0, by rw [hl0]; simp⟩
  have hleg0 : LegalFrom η ξ ((v :: q0) ++ [k]) := by
    obtain ⟨r, hr⟩ := hpre0
    exact legal_prefix η ξ _ r (hr ▸ hleg)
  have hinto_k : ∃ n, n < (v :: q0).count y ∧ Hits ξ k y n := by
    obtain ⟨x, n, hn, hh⟩ := exists_hit η ξ k (h0 k hkv) _ hleg0
    have hh' := hh
    obtain ⟨g, hg1, _, hg⟩ := hh'
    rcases hsite _ ((List.prefix_append _ _).trans hpre0) x n hn with h | h | h | h
    · have hc1 : (v :: q0).count v = 1 := by
        have : v ∉ q0 := fun h => by
          rcases hl v (by rw [hl0]; exact List.mem_append_left _ h) with h | h | h
          exacts [hav h.symm, hyv h.symm, hkv h.symm]
        rw [List.count_cons_self, List.count_eq_zero.2 this]
      rw [h] at hn hg hg1
      have hn0 : n = 0 := by omega
      rw [hn0] at hg1
      obtain ⟨g', hg', _, hg''⟩ := hv
      rw [hg'] at hg1
      cases hg1
      exact absurd (hg''.symm.trans hg) hak
    · exact absurd (h ▸ hg) (nbr_ne_of_parity hpa g)
    · exact ⟨n, h ▸ hn, h ▸ hh⟩
    · exact absurd (h ▸ hg) (nbr_ne k g)
  obtain ⟨ny, hny, hhk⟩ := hinto_k
  have hyq0 : y ∈ q0 := by
    have : y ∈ v :: q0 := List.count_pos_iff.1 (by omega)
    rcases List.mem_cons.1 this with h | h
    exacts [absurd h hyv, h]
  obtain ⟨q1, r1, hq1, hyq1⟩ := List.eq_append_cons_of_mem hyq0
  have hpre1 : (v :: q1) ++ [y] <+: v :: l := ⟨r1 ++ k :: r0, by rw [hl0, hq1]; simp⟩
  have hleg1 : LegalFrom η ξ ((v :: q1) ++ [y]) := by
    obtain ⟨r, hr⟩ := hpre1
    exact legal_prefix η ξ _ r (hr ▸ hleg)
  have hinto_y : ∃ n, n < (v :: q1).count a ∧ Hits ξ y a n := by
    obtain ⟨x, n, hn, hh⟩ := exists_hit η ξ y (h0 y hyv) _ hleg1
    have hh' := hh
    obtain ⟨g, _, _, hg⟩ := hh'
    rcases hsite _ ((List.prefix_append _ _).trans hpre1) x n hn with h | h | h | h
    · exact absurd (h ▸ hg) (nbr_ne_of_parity hpv g)
    · exact ⟨n, h ▸ hn, h ▸ hh⟩
    · exact absurd (h ▸ hg) (nbr_ne y g)
    · have : k ∈ v :: q1 := List.count_pos_iff.1 (by rw [← h]; omega)
      rcases List.mem_cons.1 this with h' | h'
      · exact absurd h' hkv
      · exact absurd (by rw [hq1]; exact List.mem_append_left _ h') hkq0
  obtain ⟨na, hna, hhy⟩ := hinto_y
  have hna' : na < (v :: l).count a :=
    lt_of_lt_of_le hna ((List.prefix_append _ _).trans hpre1 |>.sublist.count_le a)
  have hny' : ny < (v :: l).count y :=
    lt_of_lt_of_le hny ((List.prefix_append _ _).trans hpre0 |>.sublist.count_le y)
  have hv0 : 0 < (v :: l).count v := by omega
  -- the four jumps are all the jumps inside the square
  set I := tset (fun x n => ∃ w ∈ Z, Hits ξ w x n) (v :: l) with hI
  set F : Finset (Site d × ℕ) := {(v, 0), (a, na), (y, ny), (xv, nv)} with hF
  have hFI : F ⊆ I := by
    intro m hm
    simp only [hF, Finset.mem_insert, Finset.mem_singleton] at hm
    rw [hI, mem_tset]
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨hv0, a, hZa, hv⟩
    · exact ⟨hna', y, hZy, hhy⟩
    · exact ⟨hny', k, hZk, hhk⟩
    · exact ⟨hnv, v, hZv, hhv⟩
  have htar : ∀ (z z' x : Site d) (n : ℕ), Hits ξ z x n → Hits ξ z' x n → z = z' := by
    rintro z z' x n ⟨g, hg, _, h⟩ ⟨g', hg', _, h'⟩
    rw [hg] at hg'
    cases hg'
    exact h.symm.trans h'
  have hne : ∀ (p p' : Site d × ℕ) (z z' : Site d), Hits ξ z p.1 p.2 → Hits ξ z' p'.1 p'.2 →
      z ≠ z' → p ≠ p' := fun p p' z z' h h' hzz e => hzz (htar z z' p.1 p.2 h (e ▸ h'))
  have h12 : ((v, 0) : Site d × ℕ) ≠ (a, na) := hne (v, 0) (a, na) a y hv hhy hya.symm
  have h13 : ((v, 0) : Site d × ℕ) ≠ (y, ny) := hne (v, 0) (y, ny) a k hv hhk hak
  have h14 : ((v, 0) : Site d × ℕ) ≠ (xv, nv) := hne (v, 0) (xv, nv) a v hv hhv hav
  have h23 : ((a, na) : Site d × ℕ) ≠ (y, ny) := hne (a, na) (y, ny) y k hhy hhk hyk'
  have h24 : ((a, na) : Site d × ℕ) ≠ (xv, nv) := hne (a, na) (xv, nv) y v hhy hhv hyv
  have h34 : ((y, ny) : Site d × ℕ) ≠ (xv, nv) := hne (y, ny) (xv, nv) k v hhk hhv hkv
  have hFc : F.card = 4 := by
    rw [hF, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa only [Finset.mem_singleton] using h34
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h23, h24⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h12, h13, h14⟩
  have hIF : I = F := (Finset.eq_of_subset_of_card_le hFI (by omega)).symm
  have hcases : ∀ x n, n < (v :: l).count x → ∀ z ∈ Z, Hits ξ z x n →
      (x, n) = (v, 0) ∧ z = a ∨ (x, n) = (a, na) ∧ z = y ∨ (x, n) = (y, ny) ∧ z = k ∨
        (x, n) = (xv, nv) ∧ z = v := by
    intro x n hn z hz hh
    have : (x, n) ∈ F := by
      rw [← hIF, hI, mem_tset]
      exact ⟨hn, z, hz, hh⟩
    simp only [hF, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h | h
    all_goals
      have h' := h
      rw [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
    · exact Or.inl ⟨rfl, htar _ _ _ _ hh hv⟩
    · exact Or.inr (Or.inl ⟨rfl, htar _ _ _ _ hh hhy⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, htar _ _ _ _ hh hhk⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, htar _ _ _ _ hh hhv⟩))
  have hone : ∀ z, z = a ∨ z = y ∨ z = k → OneArrival ξ z (v :: l) := by
    intro z hz x n x' n' hn hn' hh hh'
    have hzZ : z ∈ Z := by rcases hz with h | h | h <;> rw [h] <;> assumption
    have hzv : z ≠ v := by rcases hz with h | h | h <;> rw [h] <;> assumption
    have key : ∀ x n x' n', n < (v :: l).count x → n' < (v :: l).count x' → Hits ξ z x n →
        Hits ξ z x' n' → (x, n) = (x', n') := by
      intro x n x' n' hn hn' hh hh'
      rcases hcases x n hn z hzZ hh with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨_, q⟩ <;>
        rcases hcases x' n' hn' z hzZ hh' with ⟨p', q'⟩ | ⟨p', q'⟩ | ⟨p', q'⟩ | ⟨_, q'⟩
      all_goals first
        | exact p.trans p'.symm
        | exact absurd q hzv
        | exact absurd q' hzv
        | exact absurd (q.symm.trans q') hya.symm
        | exact absurd (q.symm.trans q') hya
        | exact absurd (q.symm.trans q') hak
        | exact absurd (q.symm.trans q') hak.symm
        | exact absurd (q.symm.trans q') hyk'
        | exact absurd (q.symm.trans q') hyk'.symm
    have := key x n x' n' hn hn' hh hh'
    rwa [Prod.mk.injEq] at this
  -- the last jump comes from `k`
  have hxvk : xv = k := by
    rcases hxv with h | h
    swap
    · exact h
    exfalso
    have hT := run_filter η ξ (fun x => x = v ∨ x = a ∨ x = y) (v :: l) hleg
      fun w n hw hn z hz hh => by
        have hwk : w = k := by
          rcases hsite _ List.prefix_rfl w n hn with h' | h' | h' | h'
          exacts [absurd (Or.inl h') hw, absurd (Or.inr (Or.inl h')) hw,
            absurd (Or.inr (Or.inr h')) hw, h']
        have hzZ : z ∈ Z := by rcases hz with h' | h' | h' <;> rw [h'] <;> assumption
        rcases hcases w n hn z hzZ hh with ⟨p, _⟩ | ⟨p, _⟩ | ⟨p, _⟩ | ⟨p, _⟩ <;>
          rw [Prod.mk.injEq] at p
        · exact hkv (hwk.symm.trans p.1)
        · exact hak (p.1.symm.trans hwk)
        · exact hyk' (p.1.symm.trans hwk)
        · exact hak (h.symm.trans (p.1.symm.trans hwk))
    obtain ⟨hfl, hfs⟩ := hT
    have hf : (v :: l).filter (fun x => decide (x = v ∨ x = a ∨ x = y))
        = v :: l.filter (fun x => decide (x = v ∨ x = a ∨ x = y)) := by
      rw [List.filter_cons_of_pos (by simp)]
    rw [hf] at hfl hfs
    refine h1 ⟨l.filter (fun x => decide (x = v ∨ x = a ∨ x = y)), fun x hx => ?_, hfl, ?_⟩
    · rw [List.mem_filter, decide_eq_true_eq] at hx
      rcases hx.2 with h' | h' | h'
      · rcases hl x hx.1 with h'' | h'' | h''
        exacts [Or.inl h'', Or.inr h'', absurd (h''.symm.trans h') hkv]
      · exact Or.inl h'
      · exact Or.inr h'
    · rw [(hfs v (Or.inl rfl)).1]
      exact hend
  -- read the four jumps
  have hsend : ∀ (w z x0 : Site d) (n : ℕ) (g : Fin d × Bool), w = a ∨ w = y ∨ w = k →
      n < (v :: l).count w → Hits ξ z w n → nbr w g = z →
      RetPath4.Sends (decide (η w = none)) g (ξ.1 w) (ξ.2 w) := by
    intro w z x0 n g hw hn hh hg
    obtain ⟨g', hI', hc, hg'⟩ := hh
    have : g' = g := Sq_nbr_inj (hg'.trans hg.symm)
    subst this
    obtain ⟨q, hq, hqc⟩ := exists_prefix (v :: l) w n hn
    have hlq : LegalFrom η ξ (q ++ [w]) := by
      obtain ⟨r, hr⟩ := hq
      exact legal_prefix η ξ _ r (hr ▸ hleg)
    have hwv : w ≠ v := by rcases hw with h | h | h <;> rw [h] <;> assumption
    have h1q : OneArrival ξ w q := by
      intro x m x' m' hm hm'
      have hle : ∀ t, q.count t ≤ (v :: l).count t := fun t =>
        ((List.prefix_append _ _).trans hq).sublist.count_le t
      exact hone w hw x m x' m' (lt_of_lt_of_le hm (hle x)) (lt_of_lt_of_le hm' (hle x'))
    exact sends_of_jump η ξ q w hlq (h0 w hwv) h1q g' (hqc ▸ hI') (hqc ▸ hc)
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨g, hg, hc, hga⟩ := hv
    have : g = e := Sq_nbr_inj hga
    subst this
    have h00 : jumpAt (ξ.1 v) 0 = 0 := by
      have := Nat.nth_count (p := fun i => ξ.1 v i ≠ none) (n := 0) (by rw [hg]; simp)
      rwa [Nat.count_zero] at this
    refine Or.inl ⟨Or.inr ?_, ?_, ?_⟩
    · unfold gapBit
      rw [h00]
      simp
    · unfold jumpDir
      rw [h00, hg]
    · rw [h00, hc]
  · exact hsend a y v na f (Or.inl rfl) hna' hhy rfl
  · refine hsend y k v ny (Sq_back e) (Or.inr (Or.inl rfl)) hny' hhk ?_
    rw [hyk]
    exact (Sq_nbr_back k e _).2 rfl
  · refine hsend k v v nv (Sq_back f) (Or.inr (Or.inr rfl)) (hxvk ▸ hnv) (hxvk ▸ hhv) ?_
    exact (Sq_nbr_back v f _).2 rfl

/-- **The dichotomy**: a return through the square which is not a return through two of its sites
is one of the two paths around the square, or has five retained jumps inside it. -/
theorem square_cases (η : Site d → Option ℕ) (ξ : RunStacks d) (v : Site d) (e f : Fin d × Bool)
    (hfe : f.1 ≠ e.1) (hη : HeldState v η)
    (hret : RetFrom η ξ v {nbr v e, nbr (nbr v e) f, nbr v f})
    (h1 : ¬RetFrom η ξ v {nbr v e, nbr (nbr v e) f})
    (h2 : ¬RetFrom η ξ v {nbr v f, nbr (nbr v e) f}) :
    SqEv (fun x => decide (η x = none)) v e f ξ ∨ SqEv (fun x => decide (η x = none)) v f e ξ ∨
      Long ξ {v, nbr v e, nbr (nbr v e) f, nbr v f} := by
  classical
  set Z : Finset (Site d) := {v, nbr v e, nbr (nbr v e) f, nbr v f} with hZdef
  have hZ : ∀ x, x ∈ Z ↔ x = v ∨ x = nbr v e ∨ x = nbr (nbr v e) f ∨ x = nbr v f := by
    intro x
    simp [hZdef]
  obtain ⟨l, hl, hleg, hend⟩ := (retFrom_iff η ξ v _).1 hret
  have hl' : ∀ x ∈ l, x = nbr v e ∨ x = nbr (nbr v e) f ∨ x = nbr v f := fun x hx => by
    simpa using hl x hx
  set P : Site d → ℕ → Prop := fun x n => ∃ w ∈ Z, Hits ξ w x n with hP
  by_cases hfive : 5 ≤ (tset P (v :: l)).card
  · refine Or.inr (Or.inr ?_)
    have hfirst : ∀ q : List (Site d), 5 ≤ (tset P q).card →
        ∃ q', q' <+: q ∧ (tset P q').card = 5 := by
      intro q
      induction q using List.reverseRecOn with
      | nil => exact fun h => absurd h (by simp [tset])
      | append_singleton q x ih =>
        intro h
        by_cases h5 : 5 ≤ (tset P q).card
        · obtain ⟨q', hq', hc⟩ := ih h5
          exact ⟨q', hq'.trans (List.prefix_append _ _), hc⟩
        · refine ⟨_, List.prefix_rfl, ?_⟩
          rw [card_tset_snoc] at h ⊢
          split_ifs at h ⊢ <;> omega
    obtain ⟨q, hq, hc5⟩ := hfirst _ hfive
    have hlq : LegalFrom η ξ q := by
      obtain ⟨r, hr⟩ := hq
      exact legal_prefix η ξ _ r (hr ▸ hleg)
    have hqZ : ∀ x n, n < q.count x → x ∈ Z := by
      intro x n hn
      have : x ∈ v :: l := hq.subset (List.count_pos_iff.1 (by omega))
      rcases List.mem_cons.1 this with h | h
      · exact (hZ x).2 (Or.inl h)
      · exact (hZ x).2 (Or.inr (hl' x h))
    set J : Site d → ℕ → ℕ := fun x n => Nat.count (fun i => ξ.1 x i ≠ none) n with hJ
    have hjump : ∀ m ∈ tset P q, ξ.1 m.1 m.2 ≠ none := by
      rintro m hm
      obtain ⟨_, w, _, g, hg, _⟩ := (mem_tset P q m).1 hm
      rw [hg]
      simp
    have hnth : ∀ m ∈ tset P q, jumpAt (ξ.1 m.1) (J m.1 m.2) = m.2 := fun m hm =>
      Nat.nth_count (p := fun i => ξ.1 m.1 i ≠ none) (hjump m hm)
    have hinj : Set.InjOn (fun m : Site d × ℕ => (m.1, J m.1 m.2)) (tset P q) := by
      intro m hm m' hm' h
      rw [Prod.mk.injEq] at h
      obtain ⟨h1', h2'⟩ := h
      have a1 := hnth m hm
      have a2 := hnth m' hm'
      rw [h2', h1'] at a1
      exact Prod.ext h1' (a1.symm.trans a2)
    refine ⟨(tset P q).image (fun m => (m.1, J m.1 m.2)), ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨⟨x, n⟩, hm, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨hn, _⟩ := (mem_tset P q _).1 hm
      have hx := hqZ x n hn
      rw [Finset.mem_product, Finset.mem_range]
      refine ⟨hx, ?_⟩
      have hlt : J x n < J x (q.count x) := Nat.count_strict_mono (hjump _ hm) hn
      have hle : J x (q.count x) ≤ 6 := by
        by_cases hxv : x = v
        · have h1c : q.count v ≤ 1 := by
            have : v ∉ l := fun h => by
              rcases hl' v h with h | h | h
              · exact nbr_ne v e h.symm
              · exact (Sq_nbr_back v e f).not.2 (fun h => hfe (by rw [h]; rfl)) h.symm
              · exact nbr_ne v f h.symm
            refine le_trans (hq.sublist.count_le v) ?_
            rw [List.count_cons_self, List.count_eq_zero.2 this]
          subst hxv
          exact le_trans (Nat.count_le (p := fun i => ξ.1 x i ≠ none)) (le_trans h1c (by omega))
        · have hc := conservation η ξ x q hlq
          have harr : (tset (Hits ξ x) q).card ≤ 5 := by
            rw [← hc5]
            refine Finset.card_le_card fun m hm => ?_
            obtain ⟨hm1, hm2⟩ := (mem_tset _ q m).1 hm
            exact (mem_tset P q m).2 ⟨hm1, x, hx, hm2⟩
          rw [hη.2 x hxv] at hc
          have : (if η x = none then 1 else 0) ≤ 1 := by split_ifs <;> omega
          change J x (q.count x) + _ + _ = _ at hc
          omega
      exact lt_of_lt_of_le hlt hle
    · rw [Finset.card_image_of_injOn hinj, hc5]
    · intro s hs
      obtain ⟨⟨x, n⟩, hm, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨_, w, hw, g, hg, hc, hgw⟩ := (mem_tset P q _).1 hm
      have hn := hnth _ hm
      refine ⟨g, ?_, hgw ▸ hw, ?_⟩
      · change jumpDir (ξ.1 x) (J x n) = _
        unfold jumpDir
        rw [hn, hg]
      · change ξ.2 x (jumpAt (ξ.1 x) (J x n)) = true
        rw [hn, hc]
  · have hfour : (tset P (v :: l)).card ≤ 4 := by omega
    have hav : nbr v e ≠ v := nbr_ne v e
    have hkv : nbr v f ≠ v := nbr_ne v f
    have hyv : nbr (nbr v e) f ≠ v :=
      (Sq_nbr_back v e f).not.2 (fun h => hfe (by rw [h]; rfl))
    -- the released particle jumps to a neighbour in the square
    have hstart : Hits ξ (nbr v e) v 0 ∨ Hits ξ (nbr v f) v 0 := by
      by_contra hcon
      obtain ⟨hna, hnk⟩ := not_or.1 hcon
      have hleg1 : LegalFrom η ξ [v] := legal_prefix η ξ [v] l hleg
      have hc1 : ∀ z, z ≠ v → (∀ n, n < ([v] : List (Site d)).count v → ¬Hits ξ z v n) →
          ∀ w n, n < ([v] : List (Site d)).count w → ¬Hits ξ z w n := by
        intro z _ h w n hn
        have : w = v := by
          have := List.count_pos_iff.1 (show 0 < ([v] : List (Site d)).count w by omega)
          simpa using this
        subst this
        exact h n hn
      have hlnil : l = [] := by
        cases hl0 : l with
        | nil => rfl
        | cons x r =>
          exfalso
          have hx := hl' x (by rw [hl0]; exact List.mem_cons_self)
          have hxv : x ≠ v := by
            rcases hx with h | h | h <;> rw [h] <;> assumption
          have hleg2 : LegalFrom η ξ ([v] ++ [x]) :=
            legal_prefix η ξ _ r (by rw [hl0] at hleg; simpa using hleg)
          obtain ⟨w, n, hn, hh⟩ := exists_hit η ξ x (hη.2 x hxv) [v] hleg2
          refine hc1 x hxv (fun m hm => ?_) w n hn hh
          have hm0 : m = 0 := by simpa using hm
          subst hm0
          intro h'
          have h := h'
          obtain ⟨g, _, _, hg⟩ := h
          rcases hx with hx | hx | hx
          · exact hna (hx ▸ h')
          · exact hyv ((Sq_nbr_back v e f).2 (by
              have := nbr_ne_of_parity (d := d) (x := v) (z := nbr (nbr v e) f) (by
                rw [sum_nbr, sum_nbr]
                split_ifs <;> omega) g
              exact absurd (hg.trans hx) this))
          · exact hnk (hx ▸ h')
      rw [hlnil] at hend
      have : (runFrom η ξ [v]).1 v = useK nbr v (ξ.1 v 0) (ξ.2 v 0) η v := rfl
      rw [this, useK_apply, ite_eq_left rfl, hη.1] at hend
      split_ifs at hend <;> simp [sleepTry, actives] at hend
    rcases hstart with h | h
    · exact Or.inl (square_path η ξ v e f hfe hη Z hZ l hl' hleg hend hfour h1 h)
    · have hcomm : nbr (nbr v f) e = nbr (nbr v e) f := (RetPath4.nbr_comm v e f).symm
      refine Or.inr (Or.inl (square_path η ξ v f e hfe.symm hη Z (fun x => ?_) l
        (fun x hx => ?_) hleg hend hfour (by rwa [hcomm]) h))
      · rw [hcomm, hZ]
        tauto
      · rw [hcomm]
        have := hl' x hx
        tauto

/-! ## The sum over the sites -/

private lemma retained_of_alive (ω : Marks d) :
    ∀ k, Alive false ⊤ ω k → Retained ω k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro h m hm
    by_cases hk : k = 0
    · subst hk
      exact absurd (Function.iterate_fixed (show parent 0 = 0 by unfold parent; rfl) m) hm
    · unfold Alive at h
      rw [data] at h
      simp only [hk, dite_false, Bool.and_eq_true] at h
      cases m with
      | zero => exact h.1.2
      | succ m =>
        rw [Function.iterate_succ_apply] at hm ⊢
        exact ih (parent k) (by unfold parent; omega) h.1.1 m hm

/-- `T` is bounded. -/
lemma Tm_bound (subcrit : SubcritStmt) (lam : ℝ) (hlam : 0 < lam) (p : ℝ) (hp0 : 0 < p)
    (hp8 : p < 1 / 8) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (r : ℝ), 0 < d → r ∈ Set.Icc (0 : ℝ) 1 → Tm d lam r p ≤ C := by
  classical
  obtain ⟨C, hC⟩ := subcrit lam hlam p hp0 hp8 1
  refine ⟨max C 0, le_max_right _ _, fun d r hd hr => ?_⟩
  have h := (hC d r ⊤ hd hr).2
  simp only [pow_one] at h
  have h' : newMean d lam ⊤ r p ≤ ENNReal.ofReal C := by
    refine le_trans (lintegral_mono fun ω => ?_) h
    unfold newCount
    refine ENNReal.tsum_le_tsum fun k => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (retained_of_alive ω k h1.1) h2
    · exact zero_le
    · exact le_rfl
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h'
  rwa [ENNReal.toReal_ofReal'] at this

/-- The released list stabilizes with `v` held. -/
lemma holdK_eq (least : LeastWStmt) {κ : KEnv d} (hκ : WalkBounded κ) (v : Site d) :
    (holdK nbr Set.univ {v} (δ₀ d) κ).1 = relSt κ (relList v κ 0) := by
  have hst := stable_relList hκ v 0
  have h : LegalW nbr Set.univ {v} (δ₀ d) κ (relList v κ 0) := by
    change LegalW nbr Set.univ {v} (δ₀ d) κ (relExt {v} κ [])
    unfold relExt
    split_ifs with h
    · rw [List.nil_append]
      intro k hk
      exact ⟨Set.mem_univ _, by simpa using h.choose_spec.1 k hk⟩
    · exact fun k hk => absurd hk (by simp)
  have := (least (Site d) d nbr Set.univ {v} (δ₀ d) κ (relList v κ 0) h fun x _ => hst x).2.1
  rw [this]
  rfl

/-- The upper bound for the weight of one path gives the bound for the squares. -/
theorem of_weight
    (weight : ∀ (d : ℕ) (lam p : ℝ), 0 < d → 0 < lam → p ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (B : Site d → Bool) (v : Site d) (e f : Fin d × Bool), f.1 ≠ e.1 →
        (stackLaw d lam p).real {ξ | SqEv B v e f ξ}
          ≤ uOf lam * (p * tauOf d) ^ 4 *
            ((uOf lam + ((B (nbr v e)).toNat : ℝ)) *
              (uOf lam + ((B (nbr (nbr v e) f)).toNat : ℝ)) *
              (uOf lam + ((B (nbr v f)).toNat : ℝ)))) :
    SquareUpperStmt := by
  classical
  intro conserv subcrit _ fin least meas fresh _ lam hlam p hp0 hp8
  obtain ⟨C₀, ρ₀, d₀, hρ₀, h₀⟩ := conserv lam hlam p hp0 hp8
  obtain ⟨CT, hCT0, hCT⟩ := Tm_bound subcrit lam hlam p hp0 hp8
  obtain ⟨_, hfin⟩ := fin lam hlam p hp0 hp8 1
  have hs : sOf lam = lam / (1 + lam) := rfl
  have hs0 : 0 < sOf lam := by rw [hs]; positivity
  have hs1 : sOf lam < 1 := by rw [hs, div_lt_one (by positivity)]; linarith
  have hu0 : 0 ≤ uOf lam := by unfold uOf; linarith
  have hu1 : uOf lam ≤ 1 := by unfold uOf; linarith
  refine ⟨1329 * CT, min ρ₀ (min (sOf lam) (1 - sOf lam)), max d₀ 1,
    lt_min hρ₀ (lt_min hs0 (by linarith)), fun d hd r hr => ?_⟩
  have hdd : d₀ ≤ d := le_trans (le_max_left _ _) hd
  have hd1 : 0 < d := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hd)
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := abs_le.1 (hr.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := abs_le.1 (hr.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  have hb : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ := (hfin d r hd1 hr01).1
  obtain ⟨_, _⟩ : IsProbabilityMeasure (lawK d lam r p)
      ∧ IsProbabilityMeasure (stackLaw d lam p) := by
    have := isProbabilityMeasure_instrLaw d lam hd1 hlam
    have hc : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → coin x = coin01 x := fun x hx => by
      unfold coin01
      rw [min_eq_left hx.2, max_eq_right hx.1]
    have : IsProbabilityMeasure (coin r) := by
      rw [hc r hr01]
      constructor
      rw [← hc r hr01]
      unfold coin
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
      simp only [measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add hr01.1 (by linarith [hr01.2]), add_sub_cancel, ENNReal.ofReal_one]
    have : IsProbabilityMeasure (coin01 p) := by
      rw [← hc p hp]
      constructor
      unfold coin
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
      simp only [measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add hp.1 (by linarith [hp.2]), add_sub_cancel, ENNReal.ofReal_one]
    unfold lawK lawKV stackLaw
    exact ⟨inferInstance, inferInstance⟩
  obtain ⟨hsum, hTm, _⟩ := h₀ d hdd r (hr.trans (min_le_left _ _))
  have hτ0 := (Sq_tau_pos d hd1).le
  have hτ1 : tauOf d ≤ 1 / 2 := Sq_tau_le d hd1
  have hτD : (2 * (d : ℝ)) * tauOf d = 1 := by
    unfold tauOf
    have : (0 : ℝ) < d := by exact_mod_cast hd1
    field_simp
  -- the measurable version of the state reached
  set H : Site d → KEnv d → (Site d → Option ℕ) := fun v κ =>
    (holdK nbr Set.univ {v} (δ₀ d) κ).1 with hH
  have hHm : ∀ v x, letI : MeasurableSpace (Option ℕ) := ⊤
      Measurable fun κ => H v κ x := by
    intro v x
    let _ : MeasurableSpace (Option ℕ) := ⊤
    refine measurable_to_countable' fun o => ?_
    exact ((meas (Site d) d nbr Set.univ {v} (δ₀ d)).2 x).2.1 o
  have hHeq : ∀ v, ∀ᵐ κ ∂lawK d lam r p, H v κ = relSt κ (relList v κ 0) := fun v =>
    hb.mono fun κ hκ => holdK_eq least hκ v
  have hHeld : ∀ v, ∀ᵐ κ ∂lawK d lam r p, (Held v 0 κ ↔ 0 < actives (H v κ v)) := fun v =>
    (hHeq v).mono fun κ h => by
      rw [h]
      rfl
  have hsq_nonneg : ∀ (v : Site d) (κ : KEnv d), 0 ≤ squareSum lam p v κ := by
    intro v κ
    unfold squareSum
    refine Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun f _ => ?_
    split_ifs
    · exact le_rfl
    · positivity
  have hsq_le : ∀ (v : Site d) (κ : KEnv d), squareSum lam p v κ ≤ 1 := by
    intro v κ
    have hterm : ∀ b1 b2 b3 : Bool, uOf lam * (p * tauOf d) ^ 4 *
        ((uOf lam + (b1.toNat : ℝ)) * (uOf lam + (b2.toNat : ℝ)) * (uOf lam + (b3.toNat : ℝ)))
          ≤ tauOf d ^ 2 * tauOf d ^ 2 := by
      intro b1 b2 b3
      have hb : ∀ b : Bool, uOf lam + (b.toNat : ℝ) ≤ 2 := fun b => by
        cases b <;> simp <;> linarith
      have hb0 : ∀ b : Bool, 0 ≤ uOf lam + (b.toNat : ℝ) := fun b => by positivity
      have h3 : (uOf lam + (b1.toNat : ℝ)) * (uOf lam + (b2.toNat : ℝ))
          * (uOf lam + (b3.toNat : ℝ)) ≤ 2 * 2 * 2 :=
        mul_le_mul (mul_le_mul (hb b1) (hb b2) (hb0 b2) (by norm_num)) (hb b3) (hb0 b3)
          (by norm_num)
      have hp4 : p ^ 4 ≤ (1 / 8 : ℝ) ^ 4 := pow_le_pow_left₀ hp0.le hp8.le 4
      have h5 : uOf lam * p ^ 4 ≤ 1 * (1 / 8) ^ 4 :=
        mul_le_mul hu1 hp4 (by positivity) zero_le_one
      have h6 : uOf lam * p ^ 4 * ((uOf lam + (b1.toNat : ℝ)) * (uOf lam + (b2.toNat : ℝ))
          * (uOf lam + (b3.toNat : ℝ))) ≤ 1 * (1 / 8) ^ 4 * (2 * 2 * 2) :=
        mul_le_mul h5 h3 (mul_nonneg (mul_nonneg (hb0 b1) (hb0 b2)) (hb0 b3)) (by norm_num)
      have h7 := mul_le_mul_of_nonneg_right (h6.trans (show
        (1 : ℝ) * (1 / 8) ^ 4 * (2 * 2 * 2) ≤ 1 by norm_num))
        (show 0 ≤ tauOf d ^ 4 by positivity)
      calc _ = uOf lam * p ^ 4 * ((uOf lam + (b1.toNat : ℝ)) * (uOf lam + (b2.toNat : ℝ))
            * (uOf lam + (b3.toNat : ℝ))) * tauOf d ^ 4 := by ring
        _ ≤ 1 * tauOf d ^ 4 := h7
        _ = _ := by ring
    unfold squareSum
    refine le_trans (Finset.sum_le_sum (g := fun _ => ∑ _f : Fin d × Bool,
      tauOf d ^ 2 * tauOf d ^ 2) fun e _ => Finset.sum_le_sum fun f _ => ?_) ?_
    · split_ifs
      · positivity
      · exact hterm _ _ _
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul]
      push_cast
      have h2 : (d : ℝ) * 2 * ((d : ℝ) * 2 * (tauOf d ^ 2 * tauOf d ^ 2))
          = ((2 * (d : ℝ)) * tauOf d) ^ 2 * tauOf d ^ 2 := by ring
      rw [h2, hτD, one_pow, one_mul]
      exact pow_le_one₀ hτ0 (by linarith)
  -- the bound for one site
  set c : ℝ := 1329 * tauOf d ^ 3 with hc
  set g : Site d → KEnv d → ℝ := fun v κ => if Held v 0 κ then squareSum lam p v κ else 0 with hg
  have hgint : ∀ v, Integrable (g v) (lawK d lam r p) := by
    intro v
    set G : KEnv d → ℝ := fun κ => if 0 < actives (H v κ v) then
      (∑ e : Fin d × Bool, ∑ f : Fin d × Bool, if f.1 = e.1 then 0 else
        uOf lam * (p * tauOf d) ^ 4 *
          ((uOf lam + ((occW (H v κ) (nbr v e)).toNat : ℝ)) *
            (uOf lam + ((occW (H v κ) (nbr (nbr v e) f)).toNat : ℝ)) *
            (uOf lam + ((occW (H v κ) (nbr v f)).toNat : ℝ)))) else 0 with hG
    have hGm : Measurable G := by
      let _ : MeasurableSpace (Option ℕ) := ⊤
      have hocc : ∀ x, Measurable fun κ => ((occW (H v κ) x).toNat : ℝ) := fun x =>
        (measurable_from_top (f := fun o : Option ℕ => ((decide (o ≠ some 0)).toNat : ℝ))).comp
          (hHm v x)
      refine Measurable.ite (hHm v v (MeasurableSpace.measurableSet_top
        (s := {o : Option ℕ | 0 < actives o}))) ?_ measurable_const
      refine Finset.measurable_sum _ fun e _ => Finset.measurable_sum _ fun f _ => ?_
      split_ifs
      · exact measurable_const
      · exact measurable_const.mul (((measurable_const.add (hocc _)).mul
          (measurable_const.add (hocc _))).mul (measurable_const.add (hocc _)))
    have hGg : G =ᵐ[lawK d lam r p] g v := (hHeld v).mono fun κ h => by
      simp only [hG, hg, h]
      rfl
    refine Integrable.of_bound (hGm.aestronglyMeasurable.congr hGg) 1 (ae_of_all _ fun κ => ?_)
    simp only [hg]
    split_ifs
    · rw [Real.norm_of_nonneg (hsq_nonneg v κ)]
      exact hsq_le v κ
    · simp
  have hHnull : ∀ v, NullMeasurableSet {κ | Held v 0 κ} (lawK d lam r p) := by
    intro v
    let _ : MeasurableSpace (Option ℕ) := ⊤
    have hm : MeasurableSet {κ | 0 < actives (H v κ v)} :=
      hHm v v (MeasurableSpace.measurableSet_top (s := {o : Option ℕ | 0 < actives o}))
    refine hm.nullMeasurableSet.congr ?_
    exact (hHeld v).mono fun κ h => propext h.symm
  have hone : ∀ v, (lawK d lam r p).real {κ | NewSquareRet v κ}
      ≤ (∫ κ, g v κ ∂lawK d lam r p) + c * pRel d lam r p v 0 := by
    intro v
    let _ : MeasurableSpace (Option ℕ) := ⊤
    set E : Set ((Site d → Option ℕ) × RunStacks d) :=
      {z | HeldState v z.1} ∩
        ((⋃ (e : Fin d × Bool) (f : Fin d × Bool) (_ : f.1 ≠ e.1),
            {z | RetFrom z.1 z.2 v {nbr v e, nbr (nbr v e) f, nbr v f}})
          ∩ (⋃ (e : Fin d × Bool) (f : Fin d × Bool) (_ : nbr (nbr v e) f ≠ v),
            {z | RetFrom z.1 z.2 v {nbr v e, nbr (nbr v e) f}})ᶜ) with hE
    have hEm : MeasurableSet E := by
      refine (measurable_fst (measurableSet_heldState v)).inter (MeasurableSet.inter ?_
        (MeasurableSet.compl ?_))
      all_goals
        exact MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun f =>
          MeasurableSet.iUnion fun _ => measurableSet_retFrom v _
    have hsub : ∀ᵐ κ ∂lawK d lam r p, κ ∈ {κ | NewSquareRet v κ} →
        κ ∈ {κ | (relSt κ (relList v κ 0), kShift κ (relCount v κ 0)) ∈ E} := by
      refine hb.mono fun κ hκ h => ?_
      obtain ⟨hh, hsq, _, hsame⟩ := h
      refine ⟨(held_iff_heldState hκ v 0).1 hh, ?_, ?_⟩
      · obtain ⟨e, f, hfe, hr⟩ := hsq
        simp only [Set.mem_iUnion]
        exact ⟨e, f, hfe, (retAt_iff hκ v 0 _).1 hr⟩
      · intro h
        simp only [Set.mem_iUnion] at h
        obtain ⟨e, f, hne, hr⟩ := h
        exact hsame ⟨hh, e, f, hne, (retAt_iff hκ v 0 _).2 hr⟩
    have h1 : (lawK d lam r p).real {κ | NewSquareRet v κ}
        ≤ (lawK d lam r p).real
          {κ | (relSt κ (relList v κ 0), kShift κ (relCount v κ 0)) ∈ E} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    rw [real_past_fresh fresh hd1 hlam hr01 hp hb v 0 E hEm] at h1
    refine le_trans h1 ?_
    have hInd : Integrable (fun κ => {κ | Held v 0 κ}.indicator (fun _ => c) κ)
        (lawK d lam r p) := (integrable_const c).indicator₀ (hHnull v)
    have hI : ∫ κ, {κ | Held v 0 κ}.indicator (fun _ => c) κ ∂lawK d lam r p
        = c * pRel d lam r p v 0 := by
      rw [integral_indicator₀ (hHnull v), setIntegral_const, smul_eq_mul, mul_comm]
      rfl
    rw [← hI, ← integral_add (hgint v) hInd]
    refine integral_mono_of_nonneg (ae_of_all _ fun κ => measureReal_nonneg)
      ((hgint v).add hInd) ((hHeq v).and hb |>.mono fun κ h => ?_)
    obtain ⟨hstate, hκ⟩ := h
    set η := relSt κ (relList v κ 0) with hη
    by_cases hheld : Held v 0 κ
    swap
    · have : {ξ | (η, ξ) ∈ E} = ∅ := Set.eq_empty_of_forall_notMem fun ξ h =>
        hheld ((held_iff_heldState hκ v 0).2 h.1)
      change (stackLaw d lam p).real {ξ | (η, ξ) ∈ E} ≤ _
      rw [this, measureReal_empty]
      simp only [hg, ite_eq_right hheld]
      rw [Set.indicator_of_notMem (show κ ∉ {κ | Held v 0 κ} from hheld), add_zero]
    have hηs : HeldState v η := (held_iff_heldState hκ v 0).1 hheld
    change (stackLaw d lam p).real {ξ | (η, ξ) ∈ E} ≤ _
    simp only [hg, ite_eq_left hheld]
    rw [Set.indicator_of_mem (show κ ∈ {κ | Held v 0 κ} from hheld)]
    set B : Site d → Bool := fun x => decide (η x = none) with hB
    set F : (Fin d × Bool) → (Fin d × Bool) → Set (RunStacks d) := fun e f =>
      if f.1 = e.1 then ∅ else {ξ | SqEv B v e f ξ} with hF
    set L : (Fin d × Bool) → (Fin d × Bool) → Set (RunStacks d) := fun e f =>
      {ξ | Long ξ {v, nbr v e, nbr (nbr v e) f, nbr v f}} with hL
    have hsubE : {ξ | (η, ξ) ∈ E} ⊆ ⋃ e, ⋃ f, (F e f ∪ L e f) := by
      rintro ξ ⟨_, hA, hNot⟩
      simp only [Set.mem_iUnion] at hA ⊢
      obtain ⟨e, f, hfe, hr⟩ := hA
      have hno : ∀ e f : Fin d × Bool, nbr (nbr v e) f ≠ v →
          ¬RetFrom η ξ v {nbr v e, nbr (nbr v e) f} := fun e f hne h =>
        hNot (by
          simp only [Set.mem_iUnion]
          exact ⟨e, f, hne, h⟩)
      have hyv : nbr (nbr v e) f ≠ v :=
        (Sq_nbr_back v e f).not.2 (fun h => hfe (by rw [h]; rfl))
      have h2 : ¬RetFrom η ξ v {nbr v f, nbr (nbr v e) f} := by
        have hcomm := RetPath4.nbr_comm v e f
        rw [hcomm]
        exact hno f e (hcomm ▸ hyv)
      rcases square_cases η ξ v e f hfe hηs hr (hno e f hyv) h2 with h | h | h
      · refine ⟨e, f, Or.inl ?_⟩
        simp only [hF, ite_eq_right hfe]
        exact h
      · refine ⟨f, e, Or.inl ?_⟩
        simp only [hF, ite_eq_right hfe.symm]
        exact h
      · exact ⟨e, f, Or.inr h⟩
    have hW : ∀ e f, (stackLaw d lam p).real (F e f)
        ≤ (if f.1 = e.1 then 0 else uOf lam * (p * tauOf d) ^ 4 *
          ((uOf lam + ((occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v e)).toNat : ℝ)) *
            (uOf lam + ((occW (holdK nbr Set.univ {v} (δ₀ d) κ).1
              (nbr (nbr v e) f)).toNat : ℝ)) *
            (uOf lam + ((occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v f)).toNat : ℝ)))) := by
      intro e f
      simp only [hF]
      split_ifs with hfe
      · rw [measureReal_empty]
      have hocc : ∀ x, x ≠ v → (occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 x) = B x := by
        intro x hx
        have h0 := hηs.2 x hx
        have : (holdK nbr Set.univ {v} (δ₀ d) κ).1 = η := hstate
        unfold occW
        rw [this, hB]
        refine decide_eq_decide.2 ⟨fun h => ?_, fun h => by rw [h]; simp⟩
        cases hx' : η x with
        | none => rfl
        | some k =>
          rw [hx'] at h h0
          simp only [actives, Option.getD_some] at h0
          exact absurd (congrArg some h0) h
      have hyv : nbr (nbr v e) f ≠ v :=
        (Sq_nbr_back v e f).not.2 (fun h => hfe (by rw [h]; rfl))
      rw [hocc _ (nbr_ne v e), hocc _ hyv, hocc _ (nbr_ne v f)]
      exact weight d lam p hd1 hlam hp B v e f hfe
    have hLb : ∀ e f, (stackLaw d lam p).real (L e f) ≤ 1329 * tauOf d ^ 5 := fun e f =>
      long_prob hd1 hlam hp0 hp8 _ Finset.card_le_four
    have hmain : (stackLaw d lam p).real {ξ | (η, ξ) ∈ E}
        ≤ ∑ e, ∑ f, ((stackLaw d lam p).real (F e f) + (stackLaw d lam p).real (L e f)) := by
      refine le_trans (measureReal_mono hsubE) (le_trans (measureReal_iUnion_fintype_le _) ?_)
      refine Finset.sum_le_sum fun e _ => le_trans (measureReal_iUnion_fintype_le _) ?_
      exact Finset.sum_le_sum fun f _ => measureReal_union_le _ _
    refine le_trans hmain ?_
    simp only [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · unfold squareSum
      exact Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => hW e f
    · refine le_trans (Finset.sum_le_sum (g := fun _ => ∑ _f : Fin d × Bool,
        1329 * tauOf d ^ 5) fun e _ => Finset.sum_le_sum fun f _ => hLb e f) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul]
      push_cast
      have h2 : (d : ℝ) * 2 * ((d : ℝ) * 2 * (1329 * tauOf d ^ 5))
          = ((2 * (d : ℝ)) * tauOf d) ^ 2 * (1329 * tauOf d ^ 3) := by ring
      rw [h2, hτD, one_pow, one_mul]
  -- the sum
  have hsumN : Summable fun v : Site d => (lawK d lam r p).real {κ | NewSquareRet v κ} :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
      (fun v => measureReal_mono (fun κ h => h.1)) hsum
  have hsumg : Summable fun v : Site d => ∫ κ, g v κ ∂lawK d lam r p := by
    refine Summable.of_nonneg_of_le (fun v => integral_nonneg fun κ => ?_) (fun v => ?_) hsum
    · simp only [hg, Pi.zero_apply]
      split_ifs
      exacts [hsq_nonneg v κ, le_rfl]
    · have h1 : ∫ κ, {κ | Held v 0 κ}.indicator (fun _ => (1 : ℝ)) κ ∂lawK d lam r p
          = pRel d lam r p v 0 := by
        rw [integral_indicator₀ (hHnull v), setIntegral_const, smul_eq_mul, mul_one]
        rfl
      refine le_trans (integral_mono (hgint v) ((integrable_const (1 : ℝ)).indicator₀ (hHnull v))
        fun κ => ?_) h1.le
      simp only [hg]
      split_ifs with h
      · rw [Set.indicator_of_mem (show κ ∈ {κ | Held v 0 κ} from h)]
        exact hsq_le v κ
      · rw [Set.indicator_of_notMem (show κ ∉ {κ | Held v 0 κ} from h)]
  have hsumc : Summable fun v : Site d => c * pRel d lam r p v 0 := hsum.mul_left c
  have hfinal := hsumN.tsum_le_tsum hone (hsumg.add hsumc)
  rw [hsumg.tsum_add hsumc, tsum_mul_left, ← hTm] at hfinal
  refine le_trans hfinal (add_le_add le_rfl ?_)
  have h1 : c * Tm d lam r p ≤ c * CT :=
    mul_le_mul_of_nonneg_left (hCT d r hd1 hr01) (by positivity)
  refine le_trans h1 (le_of_eq ?_)
  rw [hc]
  ring

end SquareUpperProof

/-- **The upper bound for the returns through a square.** -/
theorem SquareUpperStmt_holds : SquareUpperStmt := by
  refine SquareUpperProof.of_weight fun d lam p hd hlam hp B v e f hfe => ?_
  have hok : RetPath4.Ok (true, e, f) := by simpa [RetPath4.Ok] using hfe
  have hset : {ξ | SquareUpperProof.SqEv B v e f ξ} = RetPath4.along B v (true, e, f) := by
    ext ξ
    rw [RetPath4.mem_along_square hok rfl]
    rfl
  rw [hset]
  refine (RetPath4.along_weight (lam := lam) (p := p) (B := B) (v := v) (π := (true, e, f))
    (hd := hd) (hlam := hlam) (hp := hp) (h := hok)).2.trans_eq ?_
  simp [RetPath4.weight]

end ArwHighDim.Seeded
