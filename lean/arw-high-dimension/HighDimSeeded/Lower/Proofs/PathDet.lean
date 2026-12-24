/-
A bit at `w` which matters at `v` needs a path of proposals from `v` to `w` and other proposal
edges leading back to `v`.

The two releases are run side by side. A site or a delivery at which they differ is reached from
`w` by tree edges whose parents have strictly increasing lengths, none shorter than a path from
`v` to `w`. The path goes through the first child of the root, and a single edge starts at `w`.
-/
import HighDimSeeded.Lower.Proofs.Shared.PropSite

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower.LowerCut

namespace PathDet

variable {d n : ℕ}

/-- `y` is reached from `w` by edges with parents of lengths below `k`, after a path to `w`. -/
private def Chain (t : List (Fin 2) → TreeDatum d) (v w : Torus d n) (b k : ℕ)
    (y : Torus d n) : Prop :=
  ∃ x : List (Fin 2), x.head? = some 0 ∧ x.length ≤ b ∧ propSite t v x = w ∧
    ∃ es : List (List (Fin 2) × Fin 2),
      es.Pairwise (fun e f => e.1.length < f.1.length) ∧
      (∀ e ∈ es, x.length ≤ e.1.length ∧ e.1.length < k) ∧
      (∀ e, es = [e] → e.1.head? = some 0 ∧ propSite t v e.1 = w) ∧
      es.foldl (fun y e => tstep y ((t e.1).2 e.2).1) w = y

variable {t : List (Fin 2) → TreeDatum d} {v w : Torus d n} {b k : ℕ}

private lemma Chain.mono {y : Torus d n} (h : Chain t v w b k y) : Chain t v w b (k + 1) y := by
  obtain ⟨x, h0, hx, hp, es, hs, hl, h1, hf⟩ := h
  exact ⟨x, h0, hx, hp, es, hs, fun e he => ⟨(hl e he).1, by have := (hl e he).2; omega⟩, h1, hf⟩

/-- One more edge, from a delivery at a site which is `w` or has a chain. -/
private lemma Chain.extend {u : List (Fin 2)} {y : Torus d n}
    (h : y = w ∨ Chain t v w b u.length y) (hu : propSite t v u = y) (hb : u.length ≤ b)
    (h0 : u.head? = some 0) (i : Fin 2) : Chain t v w b (u.length + 1) (tstep y ((t u).2 i).1) := by
  have first : y = w → Chain t v w b (u.length + 1) (tstep y ((t u).2 i).1) := by
    intro hy
    refine ⟨u, h0, hb, hu.trans hy, [(u, i)], List.pairwise_singleton _ _, ?_, ?_, by simp [hy]⟩
    · intro e he
      rw [List.mem_singleton] at he
      subst he
      exact ⟨le_rfl, Nat.lt_succ_self _⟩
    · rintro e he
      obtain rfl := (List.cons.inj he).1
      exact ⟨h0, hu.trans hy⟩
  rcases h with hy | ⟨x, hx0, hx, hp, es, hs, hl, -, hf⟩
  · exact first hy
  rcases es.eq_nil_or_concat with rfl | ⟨es', e', he'⟩
  · exact first (by simpa using hf.symm)
  have hxu : x.length < u.length := by
    have := hl e' (by simp [he'])
    omega
  refine ⟨x, hx0, hx, hp, es ++ [(u, i)], ?_, ?_, fun e he => ?_, by simp [hf]⟩
  · rw [List.pairwise_append]
    refine ⟨hs, List.pairwise_singleton _ _, fun e he f hf' => ?_⟩
    rw [List.mem_singleton] at hf'
    subst hf'
    exact (hl e he).2
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact ⟨(hl e he).1, by have := (hl e he).2; omega⟩
    · rw [List.mem_singleton] at he
      subst he
      exact ⟨hxu.le, Nat.lt_succ_self _⟩
  · have := congrArg List.length he
    simp [he'] at this

/-- A delivery of the two runs: site, address, and whether it happens in each run. -/
private abbrev Item (d n : ℕ) := (Torus d n × List (Fin 2)) × Bool × Bool

private def GoodItem (t : List (Fin 2) → TreeDatum d) (v w : Torus d n) (b k : ℕ)
    (c : Item d n) : Prop :=
  c.1.2.length = k ∧ propSite t v c.1.2 = c.1.1 ∧
    (c.2.1 = true ∨ c.2.2 = true → k ≠ 0 → c.1.2.head? = some 0) ∧
    (c.2.1 ≠ c.2.2 → Chain t v w b k c.1.1)

private def runA (W : List (Item d n)) := (W.filter fun c => c.2.1).map Prod.fst

private def runB (W : List (Item d n)) := (W.filter fun c => c.2.2).map Prod.fst

/-- The two children of a delivery which emits `mA` jumps in one run and `mB` in the other. -/
private def kids (t : List (Fin 2) → TreeDatum d) (c : Item d n) (mA mB : ℕ) :
    List (Item d n) :=
  (List.finRange 2).map fun i =>
    ((tstep c.1.1 ((t c.1.2).2 i).1, c.1.2 ++ [i]),
      c.2.1 && (decide (i.val < mA) && ((t c.1.2).2 i).2),
      c.2.2 && (decide (i.val < mB) && ((t c.1.2).2 i).2))

private lemma run_kids (c : Item d n) (mA mB : ℕ) :
    runA (kids t c mA mB) = (if c.2.1 then treeKids c.1.1 c.1.2 (t c.1.2) mA else []) ∧
    runB (kids t c mA mB) = (if c.2.2 then treeKids c.1.1 c.1.2 (t c.1.2) mB else []) := by
  unfold runA runB kids treeKids
  rw [List.filter_map, List.filter_map, List.map_map, List.map_map]
  constructor
  · cases c.2.1 <;> simp [Function.comp_def]
  · cases c.2.2 <;> simp [Function.comp_def]

private lemma good_kids {c : Item d n} (hc : GoodItem t v w b k c) (hb : k ≤ b) (mA mB : ℕ)
    (h0 : k = 0 → mA ≤ 1 ∧ mA = mB ∧ c.2.1 = c.2.2)
    (hm : c.2.1 = true → c.2.2 = true → mA ≠ mB → c.1.1 = w ∨ Chain t v w b k c.1.1) :
    ∀ c' ∈ kids t c mA mB, GoodItem t v w b (k + 1) c' := by
  obtain ⟨hl, hp, hh, hd⟩ := hc
  intro c' hc'
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc'
  refine ⟨by simp [hl], by rw [propSite_snoc, hp], fun hflag _ => ?_, fun hne => ?_⟩
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · have hi : i.val < 1 := by
        obtain ⟨h1, h2, -⟩ := h0 hk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hflag
        rcases hflag with h | h <;> omega
      have : i = 0 := by omega
      have hu : c.1.2 = [] := List.eq_nil_of_length_eq_zero (hl.trans hk)
      simp [this, hu]
    · have hf : c.2.1 = true ∨ c.2.2 = true := by
        simp only [Bool.and_eq_true] at hflag
        exact hflag.imp And.left And.left
      have := hh hf (by omega)
      rw [List.head?_append, this]
      rfl
  have h : c.1.1 = w ∨ Chain t v w b k c.1.1 := by
    by_cases hf : c.2.1 = c.2.2
    · have h1 : c.2.1 = true := by
        cases h : c.2.1
        · simp [← hf, h] at hne
        · rfl
      refine hm h1 (hf ▸ h1) fun he => hne ?_
      simp [he, hf]
    · exact Or.inr (hd hf)
  have hk : k ≠ 0 := fun hk => by
    obtain ⟨-, h1, h2⟩ := h0 hk
    exact hne (by simp [h1, h2])
  have hhead : c.1.2.head? = some 0 := by
    refine hh ?_ hk
    simp only [ne_eq] at hne
    cases h1 : c.2.1
    · cases h2 : c.2.2
      · simp [h1, h2] at hne
      · exact Or.inr rfl
    · exact Or.inl rfl
  subst hl
  exact Chain.extend h hp hb hhead i

/-- The states differ only where a chain leads, and the pending lists only in such deliveries. -/
private lemma fold (hb : k ≤ b) (hk0 : k ≠ 0) (U : List (Item d n))
    (hU : ∀ c ∈ U, GoodItem t v w b k c)
    (SA SB : Conf (Torus d n)) (hS : ∀ y, SA y ≠ SB y → y = w ∨ Chain t v w b k y)
    (W : List (Item d n)) (hW : ∀ c ∈ W, GoodItem t v w b (k + 1) c) :
    ∃ W' : List (Item d n), (∀ c ∈ W', GoodItem t v w b (k + 1) c) ∧
      ((runA U).foldl (treeDeliver t) (SA, runA W)).2 = runA W' ∧
      ((runB U).foldl (treeDeliver t) (SB, runB W)).2 = runB W' ∧
      ∀ y, ((runA U).foldl (treeDeliver t) (SA, runA W)).1 y
          ≠ ((runB U).foldl (treeDeliver t) (SB, runB W)).1 y → y = w ∨ Chain t v w b k y := by
  induction U generalizing SA SB W with
  | nil => exact ⟨W, hW, rfl, rfl, hS⟩
  | cons c U ih =>
    have hc := hU c List.mem_cons_self
    set z : Option ℕ := if (t c.1.2).1 then none else some 0 with hz
    set mA : ℕ := 1 + (if SA c.1.1 = none then 1 else 0) - (if (t c.1.2).1 then 1 else 0)
      with hmA
    set mB : ℕ := 1 + (if SB c.1.1 = none then 1 else 0) - (if (t c.1.2).1 then 1 else 0)
      with hmB
    set SA' := if c.2.1 then Function.update SA c.1.1 z else SA with hSA
    set SB' := if c.2.2 then Function.update SB c.1.1 z else SB with hSB
    have hA : (runA (c :: U)).foldl (treeDeliver t) (SA, runA W)
        = (runA U).foldl (treeDeliver t) (SA', runA (W ++ kids t c mA mB)) := by
      have happ : runA (W ++ kids t c mA mB) = runA W ++ runA (kids t c mA mB) := by
        simp [runA]
      rw [happ, (run_kids c mA mB).1, hSA]
      cases h : c.2.1
      · simp [runA, h]
      · have : runA (c :: U) = c.1 :: runA U := by simp [runA, h]
        rw [this]
        rfl
    have hB : (runB (c :: U)).foldl (treeDeliver t) (SB, runB W)
        = (runB U).foldl (treeDeliver t) (SB', runB (W ++ kids t c mA mB)) := by
      have happ : runB (W ++ kids t c mA mB) = runB W ++ runB (kids t c mA mB) := by
        simp [runB]
      rw [happ, (run_kids c mA mB).2, hSB]
      cases h : c.2.2
      · simp [runB, h]
      · have : runB (c :: U) = c.1 :: runB U := by simp [runB, h]
        rw [this]
        rfl
    rw [hA, hB]
    refine ih (fun c' h => hU c' (List.mem_cons_of_mem _ h)) SA' SB' ?_ _ ?_
    · intro y hy
      by_cases hyc : y = c.1.1
      · by_cases hf : c.2.1 = c.2.2
        · cases h : c.2.1
          · rw [h] at hf
            simp only [hSA, hSB, h, ← hf, Bool.false_eq_true, ite_false] at hy
            exact hS y hy
          · rw [h] at hf
            simp [hSA, hSB, h, ← hf, hyc] at hy
        · exact hyc ▸ Or.inr (hc.2.2.2 hf)
      · have e1 : SA' y = SA y := by
          rw [hSA]
          split_ifs <;> simp [Function.update_of_ne hyc]
        have e2 : SB' y = SB y := by
          rw [hSB]
          split_ifs <;> simp [Function.update_of_ne hyc]
        rw [e1, e2] at hy
        exact hS y hy
    · intro c' hc'
      rcases List.mem_append.1 hc' with h | h
      · exact hW c' h
      refine good_kids hc hb mA mB (fun h => (hk0 h).elim)
        (fun _ _ hne => hS _ fun he => hne ?_) c' h
      rw [hmA, hmB, he]

private lemma levels (a : Torus d n → Bool) : ∀ k, k ≤ b →
    ∃ W : List (Item d n), (∀ c ∈ W, GoodItem t v w b (k + 1) c) ∧
      (treeLevels t (hitState {v} a) v k).2 = runA W ∧
      (treeLevels t (hitState {v} (Function.update a w (!a w))) v k).2 = runB W ∧
      ∀ y, (treeLevels t (hitState {v} a) v k).1 y
          ≠ (treeLevels t (hitState {v} (Function.update a w (!a w))) v k).1 y →
        y = w ∨ Chain t v w b k y := by
  intro k
  induction k with
  | zero =>
    intro _
    set m : ℕ := if (t []).1 then 0 else 1
    set c : Item d n := ((v, []), true, true)
    have hc : GoodItem t v w b 0 c := ⟨rfl, rfl, fun _ h => (h rfl).elim, fun h => (h rfl).elim⟩
    have hm : m ≤ 1 := by
      unfold m
      split <;> omega
    refine ⟨kids t c m m, good_kids hc (Nat.zero_le _) m m (fun _ => ⟨hm, rfl, rfl⟩)
      (fun _ _ h => (h rfl).elim),
      ?_, ?_, fun y hy => Or.inl ?_⟩
    · rw [(run_kids c m m).1]; rfl
    · rw [(run_kids c m m).2]; rfl
    by_contra hyw
    apply hy
    simp only [treeLevels, Function.update_apply, hitState]
    split_ifs <;> simp_all
  | succ k ih =>
    intro hk
    obtain ⟨U, hU, hA, hB, hS⟩ := ih (by omega)
    obtain ⟨W, hW, h1, h2, h3⟩ := fold hk (Nat.succ_ne_zero k) U hU
      (treeLevels t (hitState {v} a) v k).1
      (treeLevels t (hitState {v} (Function.update a w (!a w))) v k).1
      (fun y hy => (hS y hy).imp_right Chain.mono) [] (by simp)
    refine ⟨W, hW, ?_, ?_, ?_⟩
    · simp only [treeLevels, hA]; exact h1
    · simp only [treeLevels, hB]; exact h2
    · simp only [treeLevels, hA, hB]; exact h3

end PathDet

/-- `PathDetStmt`, with the path through the first child of the root, and with the edge at `w`
when there is only one edge. -/
theorem PathDet.matters {d n : ℕ} (t : List (Fin 2) → TreeDatum d) (v w : Torus d n)
    (a : Torus d n → Bool) (b : ℕ) (hwv : w ≠ v) (h : Matters t v w a b) :
    ∃ x : List (Fin 2), x.head? = some 0 ∧ x.length ≤ b ∧ propSite t v x = w ∧
      ∃ es : List (List (Fin 2) × Fin 2), es.Nodup ∧
        (∀ e ∈ es, e.1.length < b ∧ ¬(e.1 ++ [e.2]) <+: x) ∧
        es.foldl (fun y e => tstep y ((t e.1).2 e.2).1) w = v ∧
        (∀ e, es = [e] → e.1.head? = some 0 ∧ propSite t v e.1 = w) := by
  obtain ⟨-, -, -, -, hS⟩ := PathDet.levels (t := t) (v := v) (w := w) (b := b) a b le_rfl
  rcases hS v h with hv | ⟨x, h0, hx, hp, es, hs, hl, h1, hf⟩
  · exact (hwv hv.symm).elim
  refine ⟨x, h0, hx, hp, es, ?_, fun e he => ⟨(hl e he).2, fun hpre => ?_⟩, hf, h1⟩
  · exact hs.imp fun h heq => by subst heq; exact lt_irrefl _ h
  · have h1 := hpre.length_le
    have h2 := (hl e he).1
    simp at h1
    omega

theorem PathDetStmt_holds : PathDetStmt := by
  intro d n t v w a b hwv h
  obtain ⟨x, -, hx, hp, es, hn, ho, hf, -⟩ := PathDet.matters t v w a b hwv h
  exact ⟨x, hx, hp, es, hn, ho, hf⟩

end ArwHighDim.Seeded.Lower.LowerCut
