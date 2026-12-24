/-
The three stages of l.212: fill with `h₁`, route `h₂` as walks, stabilize one particle per site
with the parities of the jumps made. On the woven lists the filling and the walks together are one legal
list which uses only sites holding at least two particles, so that no sleep instruction has an
effect; the abelian property (`odoV_restart`) adds the third stage.
-/
import HighDim.Ident.WeavePiece
import ArwPoint.FillAbelian
import ArwPoint.JumpsLeWalk

open ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Classical

namespace ArwHighDim

variable {d : ℕ}

/-! ### One use of an instruction -/

/-- One particle moves from `z` in the direction `p`. -/
private def mv (z : Site d) (p : Fin d × Bool) (s : Site d → ℕ) : Site d → ℕ :=
  Function.update (Function.update s z (s z - 1)) (nbr z p)
    (Function.update s z (s z - 1) (nbr z p) + 1)

private lemma mv_add (z : Site d) (p : Fin d × Bool) (s k : Site d → ℕ) (hz : 0 < s z)
    (x : Site d) : mv z p (fun y => s y + k y) x = mv z p s x + k x := by
  unfold mv
  by_cases h1 : x = nbr z p
  · subst h1
    by_cases h2 : nbr z p = z
    · simp only [h2, Function.update_self]
      omega
    · simp only [Function.update_self, Function.update_of_ne h2]
      omega
  · by_cases h2 : x = z
    · subst h2
      simp only [Function.update_of_ne h1, Function.update_self]
      omega
    · simp only [Function.update_of_ne h1, Function.update_of_ne h2]

private lemma run_jump {ω : Stacks d} {l : List (Site d)} {s : Site d → ℕ} {z : Site d}
    {p : Fin d × Bool} (hs : (runList d ω l).1 = fun x => some (s x))
    (hp : ω.2 z (l.count z) = some p) :
    (runList d ω (l ++ [z])).1 = fun x => some (mv z p s x) := by
  rw [runList_snoc]
  unfold toppleAt
  rw [runList_snd, hp, hs]
  funext x
  unfold useInstr mv
  by_cases h1 : x = nbr z p
  · subst h1
    by_cases h2 : nbr z p = z
    · simp [h2, arrive, actives]
    · simp [Function.update_of_ne h2, arrive]
  · by_cases h2 : x = z
    · subst h2
      simp [Function.update_of_ne h1, actives]
    · simp [Function.update_of_ne h1, Function.update_of_ne h2]

private lemma run_sleep {ω : Stacks d} {l : List (Site d)} {s : Site d → ℕ} {z : Site d}
    (hs : (runList d ω l).1 = fun x => some (s x))
    (hp : ω.2 z (l.count z) = none) (h2 : 2 ≤ s z) :
    (runList d ω (l ++ [z])).1 = fun x => some (s x) := by
  rw [runList_snoc]
  unfold toppleAt
  rw [runList_snd, hp, hs]
  change Function.update (fun x => some (s x)) z (sleepTry (some (s z))) = _
  have e : sleepTry (some (s z)) = some (s z) := by
    obtain ⟨n, hn⟩ : ∃ n, s z = n + 2 := ⟨s z - 2, by omega⟩
    rw [hn]
    rfl
  rw [e]
  exact Function.update_eq_self z (fun x => some (s x))

/-! ### Lists without sleep instructions -/

/-- The lists of directions read as instructions. -/
private def walks (a : Site d → ℕ → Fin d × Bool) : Site d → ℕ → Instr d :=
  fun y k => some (a y k)

/-- A legal list stays legal with more particles, which stay where they are. -/
private lemma more {V : Finset (Site d)} {g k : Site d → ℕ} {a : Site d → ℕ → Fin d × Bool}
    {l : List (Site d)} (hl : Legal d V (g, walks a) l) :
    ∃ s : Site d → ℕ, (runList d (g, walks a) l).1 = (fun x => some (s x)) ∧
      (runList d (fun y => g y + k y, walks a) l).1 = (fun x => some (s x + k x)) ∧
      Legal d V (fun y => g y + k y, walks a) l := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨g, rfl, rfl, legal_nil _ _⟩
  | append_singleton l z ih =>
    rw [legal_snoc] at hl
    obtain ⟨hl, hz, ha⟩ := hl
    obtain ⟨s, e1, e2, e3⟩ := ih hl
    have hpos : 0 < s z := by
      rw [e1] at ha
      exact ha
    refine ⟨mv z (a z (l.count z)) s, run_jump e1 rfl, ?_, ?_⟩
    · rw [run_jump (p := a z (l.count z)) e2 rfl]
      funext x
      rw [mv_add z _ s k hpos x]
    · rw [legal_snoc]
      refine ⟨e3, hz, ?_⟩
      rw [e2]
      exact Nat.add_pos_left hpos _

private lemma fill_more {V : Finset (Site d)} {g k : Site d → ℕ} {a : Site d → ℕ → Fin d × Bool}
    {l : List (Site d)} (hl : FillLegal d V (g, walks a) l) :
    FillLegal d V (fun y => g y + k y, walks a) l := by
  induction l using List.reverseRecOn with
  | nil => exact fillLegal_nil _ _
  | append_singleton l z ih =>
    rw [fillLegal_snoc] at hl ⊢
    obtain ⟨hl, hz, ha⟩ := hl
    obtain ⟨s, e1, e2, -⟩ := more (k := k) hl.legal
    refine ⟨ih hl, hz, ?_⟩
    rw [e2]
    rw [e1] at ha
    exact le_trans ha (Nat.le_add_right _ _)

/-- After a list which leaves one particle at every site of `V`, a walk list of further particles
uses only sites with at least two. -/
private lemma then_walk {V : Finset (Site d)} {h g S : Site d → ℕ}
    {a a' : Site d → ℕ → Fin d × Bool} {l₁ l : List (Site d)}
    (h1 : FillLegal d V (h, walks a) l₁) (e1 : (runList d (h, walks a) l₁).1 = fun x => some (S x))
    (hS : ∀ x ∈ V, S x = g x + 1) (ha' : ∀ y k, a' y k = a y (l₁.count y + k))
    (hl : Legal d V (g, walks a') l) :
    ∃ t T : Site d → ℕ, (runList d (g, walks a') l).1 = (fun x => some (t x)) ∧
      (runList d (h, walks a) (l₁ ++ l)).1 = (fun x => some (T x)) ∧
      (∀ x ∈ V, T x = t x + 1) ∧ FillLegal d V (h, walks a) (l₁ ++ l) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨g, S, rfl, by rwa [List.append_nil], hS, by rwa [List.append_nil]⟩
  | append_singleton l z ih =>
    rw [legal_snoc] at hl
    obtain ⟨hl, hz, ha⟩ := hl
    obtain ⟨t, T, et, eT, hT, hfill⟩ := ih hl
    have hpos : 0 < t z := by
      rw [et] at ha
      exact ha
    have hp : walks a z ((l₁ ++ l).count z) = some (a' z (l.count z)) := by
      rw [ha', List.count_append]
      rfl
    refine ⟨mv z (a' z (l.count z)) t, mv z (a' z (l.count z)) T, run_jump et rfl, ?_,
      fun x hx => ?_, ?_⟩
    · rw [← List.append_assoc]
      exact run_jump eT hp
    · have hTz := hT z hz
      have hTx := hT x hx
      unfold mv
      by_cases c1 : x = nbr z (a' z (l.count z))
      · subst c1
        by_cases c2 : nbr z (a' z (l.count z)) = z
        · simp only [c2, Function.update_self]
          omega
        · simp only [Function.update_self, Function.update_of_ne c2]
          omega
      · by_cases c2 : x = z
        · subst c2
          simp only [Function.update_of_ne c1, Function.update_self]
          omega
        · simp only [Function.update_of_ne c1, Function.update_of_ne c2]
          exact hTx
    · rw [← List.append_assoc, fillLegal_snoc]
      refine ⟨hfill, hz, ?_⟩
      rw [eT]
      change 2 ≤ T z
      rw [hT z hz]
      omega

/-! ### The woven lists -/

/-- The number of instructions of an unshifted woven list used up to its `k`-th jump. -/
private def used (k : ℕ) : ℕ := k + (k + 1) / 2

private lemma count_thirds (j : ℕ) : Nat.count (fun i => i % 3 ≠ 0) (3 * j) = 2 * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 3 * (j + 1) = 3 * j + 1 + 1 + 1 by ring, Nat.count_succ, Nat.count_succ,
      Nat.count_succ, ih]
    have h0 : (3 * j) % 3 = 0 := by omega
    have h1 : (3 * j + 1) % 3 = 1 := by omega
    have h2 : (3 * j + 1 + 1) % 3 = 2 := by omega
    rw [ite_eq_right (not_not.2 h0), ite_eq_left (by omega), ite_eq_left (by omega)]
    omega

private lemma count_used (m : ℕ) : Nat.count (fun i => i % 3 ≠ 0) (used m) = m := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, m = 2 * j ∨ m = 2 * j + 1 := ⟨m / 2, by omega⟩
  · rw [show used (2 * j) = 3 * j by unfold used; omega, count_thirds]
  · rw [show used (2 * j + 1) = 3 * j + 1 + 1 by unfold used; omega, Nat.count_succ,
      Nat.count_succ, count_thirds]
    have h0 : (3 * j) % 3 = 0 := by omega
    have h1 : (3 * j + 1) % 3 = 1 := by omega
    rw [ite_eq_right (not_not.2 h0), ite_eq_left (by omega)]

/-- What is left of a woven list after `m` jumps is the woven list of the parity of `m`. -/
private lemma weave_shift (A : ℕ → Fin d × Bool) (m i : ℕ) :
    weaveSite false A (used m + i)
      = weaveSite (decide (m % 2 = 1)) (fun k => A (m + k)) i := by
  have key : ∀ k, ((used m + k + 0) % 3 = 0)
      ↔ ((k + if decide (m % 2 = 1) then 2 else 0) % 3 = 0) := by
    intro k
    unfold used
    by_cases h : m % 2 = 1
    · simp only [h, decide_true, ite_true]
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      omega
  have hc : ((Finset.range (used m + i)).filter fun j => (j + 0) % 3 ≠ 0).card
      = m + ((Finset.range i).filter fun j =>
          (j + if decide (m % 2 = 1) then 2 else 0) % 3 ≠ 0).card := by
    rw [← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range, Nat.count_add]
    congr 1
    · exact count_used m
    · simp only [Nat.count_eq_card_filter_range]
      exact congrArg Finset.card (Finset.filter_congr fun k _ => not_congr (key k))
  unfold weaveSite
  simp only [Bool.false_eq_true, ite_false]
  by_cases h : (i + if decide (m % 2 = 1) then 2 else 0) % 3 = 0
  · rw [ite_eq_left ((key i).2 h), ite_eq_left h]
  · rw [ite_eq_right (mt (key i).1 h), ite_eq_right h, hc]

private lemma weave_sleep (A : ℕ → Fin d × Bool) (k : ℕ) (hk : k % 2 = 0) :
    weaveSite false A (used k) = none := by
  have := weave_shift A k 0
  rw [add_zero] at this
  rw [this, show decide (k % 2 = 1) = false by simp [hk]]
  rfl

private lemma weave_even (A : ℕ → Fin d × Bool) (k : ℕ) (hk : k % 2 = 0) :
    weaveSite false A (used k + 1) = some (A k) := by
  rw [weave_shift, show decide (k % 2 = 1) = false by simp [hk]]
  rfl

private lemma weave_odd (A : ℕ → Fin d × Bool) (k : ℕ) (hk : k % 2 = 1) :
    weaveSite false A (used k) = some (A k) := by
  have := weave_shift A k 0
  rw [add_zero] at this
  rw [this, show decide (k % 2 = 1) = true by simp [hk]]
  rfl

/-- A list which uses only sites with at least two particles is played on the woven lists, with
the sleep instructions which it meets. -/
private lemma lift {V : Finset (Site d)} {h : Site d → ℕ} {a : Site d → ℕ → Fin d × Bool}
    {L : List (Site d)} (hL : FillLegal d V (h, walks a) L) :
    ∃ (L' : List (Site d)) (S : Site d → ℕ),
      (runList d (h, walks a) L).1 = (fun x => some (S x)) ∧
      (runList d (h, weave (fun _ => false) a) L').1 = (fun x => some (S x)) ∧
      Legal d V (h, weave (fun _ => false) a) L' ∧ ∀ y, L'.count y = used (L.count y) := by
  induction L using List.reverseRecOn with
  | nil => exact ⟨[], h, rfl, rfl, legal_nil _ _, fun y => by simp [used]⟩
  | append_singleton L z ih =>
    rw [fillLegal_snoc] at hL
    obtain ⟨hL, hz, ha⟩ := hL
    obtain ⟨L', S, e1, e2, e3, hc⟩ := ih hL
    have h2 : 2 ≤ S z := by
      rw [e1] at ha
      exact ha
    have hA : (runList d (h, walks a) (L ++ [z])).1
        = fun x => some (mv z (a z (L.count z)) S x) := run_jump e1 rfl
    have hcount : ∀ y, (L ++ [z]).count y = L.count y + if y = z then 1 else 0 := by
      intro y
      rw [List.count_append, List.count_singleton]
      by_cases hy : y = z
      · subst hy
        simp
      · simp [hy, Ne.symm hy]
    have hact : 0 < actives (some (S z)) := lt_of_lt_of_le Nat.two_pos h2
    rcases Nat.mod_two_eq_zero_or_one (L.count z) with hk | hk
    · have hs : weave (fun _ => false) a z (L'.count z) = none := by
        rw [hc z]
        exact weave_sleep (a z) _ hk
      have f2 := run_sleep (ω := (h, weave (fun _ => false) a)) e2 hs h2
      have hj : weave (fun _ => false) a z ((L' ++ [z]).count z)
          = some (a z (L.count z)) := by
        rw [List.count_append, List.count_singleton_self, hc z]
        exact weave_even (a z) _ hk
      refine ⟨L' ++ [z] ++ [z], _, hA, run_jump f2 hj, ?_, fun y => ?_⟩
      · rw [legal_snoc, legal_snoc]
        refine ⟨⟨e3, hz, ?_⟩, hz, ?_⟩
        · rw [e2]
          exact hact
        · rw [f2]
          exact hact
      · rw [hcount y, List.count_append, List.count_append, List.count_singleton, hc y]
        by_cases hy : y = z
        · subst hy
          simp only [BEq.rfl, ite_true, used]
          omega
        · simp [hy, Ne.symm hy]
    · have hj : weave (fun _ => false) a z (L'.count z) = some (a z (L.count z)) := by
        rw [hc z]
        exact weave_odd (a z) _ hk
      refine ⟨L' ++ [z], _, hA, run_jump e2 hj, ?_, fun y => ?_⟩
      · rw [legal_snoc]
        refine ⟨e3, hz, ?_⟩
        rw [e2]
        exact hact
      · rw [hcount y, List.count_append, List.count_singleton, hc y]
        by_cases hy : y = z
        · subst hy
          simp only [BEq.rfl, ite_true, used]
          omega
        · simp [hy, Ne.symm hy]

/-! ### The three stages -/

private lemma threeStage_of (hW : WeavePiece) : ThreeStage := by
  intro d _ V h1 h2 a u1 ζ a1 u2 a2 π hfin hfin2 hζ x hx
  set h : Site d → ℕ := fun y => h1 y + h2 y with hh
  -- the filling
  have le_h : ∀ l, Legal d V (h, walks a) l → ∀ y, (l.count y : ℕ∞) ≤ walkOdo d V h a y :=
    fun l hl y => le_iSup₂ (f := fun (l : List (Site d)) (_ : Legal d V (h, walks a) l) =>
      (l.count y : ℕ∞)) l hl
  have hfill : ∀ y, fillOdo d V (h1, walks a) y ≠ ⊤ := fun y =>
    ne_top_of_le_ne_top (hfin y) (iSup₂_le fun l (hl : FillLegal d V (h1, walks a) l) =>
      le_h l (fill_more (k := h2) hl).legal y)
  obtain ⟨l1, hl1, hmax⟩ := fill_max V (h1, walks a) hfill
  have hu1 : ∀ y, u1 y = l1.count y := fun y => by
    change (fillOdo d V (h1, walks a) y).toNat = _
    rw [hmax y, ENat.toNat_natCast]
  obtain ⟨s, e1, e2, -⟩ := more (k := h2) hl1.legal
  have hs : ∀ y ∈ V, s y = 1 := by
    intro y hy
    have h0 := fill_state hl1 y
    rw [e1] at h0
    have hz : ζ y = partCount d (h1, walks a) (fun z => l1.count z) y := by
      change partCount d (h1, walks a) u1 y = _
      rw [funext hu1]
    rw [Option.some_inj.1 h0, ← hz]
    exact hζ y hy
  have hfl : FillLegal d V (h, walks a) l1 := fill_more (k := h2) hl1
  have hS : ∀ y ∈ V, s y + h2 y = h2 y + 1 := fun y hy => by
    rw [hs y hy]
    omega
  have ha1 : ∀ y k, a1 y k = a y (l1.count y + k) := fun y k => by
    change a y (u1 y + k) = _
    rw [hu1]
  have both : ∀ l, Legal d V (h2, walks a1) l → _ := fun l hl =>
    then_walk (g := h2) hfl e2 hS ha1 hl
  -- the walks
  have bound : ∀ l, Legal d V (h2, walks a1) l →
      l.length ≤ ∑ y ∈ V, (walkOdo d V h a y).toNat := by
    intro l hl
    obtain ⟨t, T, -, -, -, hf⟩ := both l hl
    have hlen : ∑ y ∈ V, l.count y = l.length := by
      have e : ∑ y ∈ l.toFinset, l.count y = l.length := List.sum_toFinset_count_eq_length l
      rw [← e]
      refine (Finset.sum_subset (fun y hy => ?_) fun y _ hy => ?_).symm
      · exact legal_mem hl y (List.mem_toFinset.1 hy)
      · exact List.count_eq_zero.2 fun c => hy (List.mem_toFinset.2 c)
    rw [← hlen]
    refine Finset.sum_le_sum fun y _ => ?_
    have := ENat.toNat_le_toNat (le_h _ hf.legal y) (hfin y)
    rw [ENat.toNat_natCast, List.count_append] at this
    omega
  obtain ⟨l2, hl2, hlong⟩ : ∃ l2, Legal d V (h2, walks a1) l2 ∧
      ∀ l, Legal d V (h2, walks a1) l → l.length ≤ l2.length := by
    set N := ∑ y ∈ V, (walkOdo d V h a y).toNat with hN
    let P : ℕ → Prop := fun n => ∃ l, Legal d V (h2, walks a1) l ∧ l.length = n
    have h0 : P 0 := ⟨[], legal_nil _ _, rfl⟩
    obtain ⟨l2, hl2, hlen⟩ : P (Nat.findGreatest P N) :=
      Nat.findGreatest_spec (Nat.zero_le N) h0
    refine ⟨l2, hl2, fun l hl => ?_⟩
    rw [hlen]
    exact Nat.le_findGreatest (bound l hl) ⟨l, hl, rfl⟩
  obtain ⟨t, T, et, eT, hT, hf⟩ := both l2 hl2
  have ht : ∀ y ∈ V, t y = 0 := by
    intro y hy
    by_contra c
    have hl : Legal d V (h2, walks a1) (l2 ++ [y]) := by
      rw [legal_snoc]
      refine ⟨hl2, hy, ?_⟩
      rw [et]
      exact Nat.pos_of_ne_zero c
    have := hlong _ hl
    rw [List.length_append, List.length_singleton] at this
    omega
  have hu2 : ∀ y, u2 y = l2.count y := by
    intro y
    have r := odoV_restart V (h2, walks a1) l2 t hl2 (fun z _ => by rw [et]) y
    have z0 : odoV d V (t, fun z k => walks a1 z (l2.count z + k)) y = 0 := by
      refine le_antisymm (iSup₂_le fun l hl => ?_) zero_le
      cases l with
      | nil => simp
      | cons b l =>
        have c := hl 0 (by simp)
        simp only [List.getElem_cons_zero, List.take_zero] at c
        have c2 : 0 < t b := c.2
        rw [ht b c.1] at c2
        exact absurd c2 (lt_irrefl 0)
    rw [z0, zero_add] at r
    change (odoV d V (h2, walks a1) y).toNat = _
    rw [r, ENat.toNat_natCast]
  -- the woven lists
  obtain ⟨L', S, eS, eW, hL', hc⟩ := lift hf
  have hS1 : ∀ y ∈ V, S y = 1 := by
    intro y hy
    rw [eT] at eS
    rw [← Option.some_inj.1 (congrFun eS y), hT y hy, ht y hy]
  have hm : ∀ y, (l1 ++ l2).count y = u1 y + u2 y := fun y => by
    rw [List.count_append, hu1, hu2]
  set W : Site d → ℕ → Instr d := weave (fun _ => false) a with hWdef
  set W' : Site d → ℕ → Instr d := weave π a2 with hW'def
  have hshift : (fun y k => W y (L'.count y + k)) = W' := by
    funext y i
    have e : (fun k => a y ((u1 y + u2 y) + k)) = a2 y := by
      funext k
      change _ = a y (u1 y + (u2 y + k))
      rw [add_assoc]
    change weaveSite false (a y) (L'.count y + i) = weaveSite (π y) (a2 y) i
    rw [hc y, hm y, weave_shift, e]
  have restart : ∀ y, odoV d V (h, W) y
      = odoV d V (fun _ => 1, W') y + (L'.count y : ℕ∞) := by
    intro y
    have r := odoV_restart V (h, W) L' (fun _ => 1) hL'
      (fun z hz => by rw [eW]; exact congrArg some (hS1 z hz)) y
    rw [r]
    change odoV d V (fun _ => 1, fun y k => W y (L'.count y + k)) y + _ = _
    rw [hshift]
  have harrow : (arwModel d 1).arrow W' = a2 := by
    funext y k
    exact (hW d 1 one_pos).2.1 π a2 y k
  have hinf : ∀ y ∈ V, {j | W' y j ≠ none}.Infinite := by
    intro y _
    refine Set.infinite_of_forall_exists_gt fun n => ?_
    refine ⟨3 * n + (if π y then 3 else 1), ?_, by split_ifs <;> omega⟩
    change weaveSite (π y) (a2 y) _ ≠ none
    unfold weaveSite
    rw [ite_eq_right]
    · exact Option.some_ne_none _
    · split_ifs <;> omega
  have fin' : ∀ y, odoV d V (fun _ => 1, W') y ≠ ⊤ := by
    intro y c
    have le := JumpsLeWalk_holds d 1 V (fun _ => 1) W' hinf y
    rw [harrow] at le
    have e : (arwModel d 1).jumps V (fun _ => 1) W' y = ⊤ := ite_eq_left c
    rw [e] at le
    exact hfin2 y (top_le_iff.1 le)
  have toNat : ∀ y, (odoV d V (h, W) y).toNat
      = L'.count y + (odoV d V (fun _ => 1, W') y).toNat := by
    intro y
    rw [restart y, ENat.toNat_add (fin' y) (ENat.natCast_ne_top _), ENat.toNat_natCast, add_comm]
  have hjo : ∀ y v, jumpsOut d (h, W) y (L'.count y + v)
      = jumpsOut d (h, W) y (L'.count y) + jumpsOut d (fun _ => 1, W') y v := by
    intro y v
    unfold jumpsOut
    simp only [← Nat.count_eq_card_filter_range, Nat.count_add]
    rw [← hshift]
  have hjm : ∀ y, jumpsOut d (h, W) y (L'.count y) = u1 y + u2 y := by
    intro y
    unfold jumpsOut
    rw [← Nat.count_eq_card_filter_range, hc y, ← hm y]
    refine Eq.trans ?_ (count_used ((l1 ++ l2).count y))
    simp only [Nat.count_eq_card_filter_range]
    refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
    change weaveSite false (a y) j ≠ none ↔ j % 3 ≠ 0
    unfold weaveSite
    simp
  have jumpsW : ∀ y, (arwModel d 1).jumps V h W y
      = ((u1 y + u2 y : ℕ) : ℕ∞) + (arwModel d 1).jumps V (fun _ => 1) W' y := by
    intro y
    have top : odoV d V (h, W) y ≠ ⊤ := by
      rw [restart y]
      exact WithTop.add_ne_top.2 ⟨fin' y, ENat.natCast_ne_top _⟩
    change (if odoV d V (h, W) y = ⊤ then ⊤
        else (jumpsOut d (h, W) y (odoV d V (h, W) y).toNat : ℕ∞))
      = ((u1 y + u2 y : ℕ) : ℕ∞) + (if odoV d V (fun _ => 1, W') y = ⊤ then ⊤
        else (jumpsOut d (fun _ => 1, W') y (odoV d V (fun _ => 1, W') y).toNat : ℕ∞))
    rw [ite_eq_right top, ite_eq_right (fin' y), toNat y, hjo, hjm, Nat.cast_add]
  have occW : (arwModel d 1).occ V h W x = (arwModel d 1).occ V (fun _ => 1) W' x := by
    change finalOcc d V (h, W) x = finalOcc d V (fun _ => 1, W') x
    have hjt : ∀ y v, jumpsTo d (h, W) y x (L'.count y + v)
        = jumpsTo d (h, W) y x (L'.count y) + jumpsTo d (fun _ => 1, W') y x v := by
      intro y v
      unfold jumpsTo
      simp only [← Nat.count_eq_card_filter_range, Nat.count_add]
      rw [← hshift]
    have bal := count_add_jumpsOut V (h, W) L' hL' x
    have one : count ((runList d (h, W) L').1 x) = 1 := by
      rw [eW]
      exact hS1 x hx
    rw [one] at bal
    have e : partCount d (h, W) (fun y => (odoV d V (h, W) y).toNat) x
        = partCount d (fun _ => 1, W') (fun y => (odoV d V (fun _ => 1, W') y).toNat) x := by
      unfold partCount
      simp only [toNat, hjt, hjo, Finset.sum_add_distrib]
      change 1 + jumpsOut d (h, W) x (L'.count x)
        = h x + ∑ y ∈ Finset.univ.image (nbr x), jumpsTo d (h, W) y x (L'.count y) at bal
      omega
    unfold finalOcc
    rw [e]
  have P := hW d 1 one_pos
  have ssm : ∀ y, (ssmModel d).jumps V h a y = (arwModel d 1).jumps V h W y :=
    fun y => P.2.2.1 V h a y
  have ssmfin : ∀ y ∈ V, (ssmModel d).jumps V h a y ≠ ⊤ := by
    intro y _
    have top : (arwModel d 1).jumps V (fun _ => 1) W' y ≠ ⊤ := by
      change (if odoV d V (fun _ => 1, W') y = ⊤ then ⊤
        else (jumpsOut d (fun _ => 1, W') y (odoV d V (fun _ => 1, W') y).toNat : ℕ∞)) ≠ ⊤
      rw [ite_eq_right (fin' y)]
      exact ENat.natCast_ne_top _
    rw [ssm y, jumpsW y]
    exact WithTop.add_ne_top.2 ⟨ENat.natCast_ne_top _, top⟩
  exact ⟨(ssm x).trans (jumpsW x), (P.2.2.2 V h a ssmfin x).trans occW⟩

theorem ThreeStagePiece_holds : ThreeStagePiece := fun _ => threeStage_of WeavePiece_holds

end ArwHighDim
