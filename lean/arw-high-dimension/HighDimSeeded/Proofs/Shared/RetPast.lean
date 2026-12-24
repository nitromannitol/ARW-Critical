import HighDimSeeded.Proofs.Shared.RetReduce
import HighDimSeeded.Proofs.Shared.HeldRet

/-!
The past after `j` releases at `v`, for the statements on later returns (`d4:lem:expansion`, l.266).

* `held_iff_past`: that `v` is held after `j` releases is read off the past.
* `twoRet_iff_past`: for `j ≥ 1`, so is that the first release came back by a two-step path: such
  a return only reads instructions which the first release has used.
* `measure_past_stacks`: the unused stacks factorize from any event of the past, and
  `measure_twoRet_stacks` is the case of a two-step first return.
* `real_past_held_fresh_le`: a bound on the stacks alone, uniform over the states with `v` held,
  holds on any event of the past on which `v` is held.
* `real_held_notTwo_fresh_le`: the case where the first return was not a two-step one.
-/

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace RetPast

variable {d : ℕ}

/-- What is known after some releases: the state and the counts, the sleepers, and the
instructions and bits used so far. -/
abbrev Past (d : ℕ) := ((Site d → Option ℕ) × (Site d → ℕ)) × (Site d → Bool) ×
  (Site d → ℕ → Option (Instr d × Bool))

/-- The pasts in which `v` is held. -/
def heldPast (v : Site d) : Set (Past d) := {P | 0 < actives (P.1.1 v)}

/-- That `v` is held after `j` releases is read off the past. -/
theorem held_iff_past (v : Site d) (κ : KEnv d) (j : ℕ) :
    Held v j κ ↔ kPast v κ j ∈ heldPast v :=
  Iff.rfl

/-! ## The walk depends on what it reads -/

/-- The environment rebuilt from a past: beyond the used instructions there are sleep attempts. -/
def envOf (P : Past d) : KEnv d :=
  ((P.2.1, fun x i => (P.2.2 x i).elim none Prod.fst),
    fun x i => (P.2.2 x i).elim false Prod.snd)

private lemma run_snoc (κ : KEnv d) (l : List (Site d)) (y : Site d) :
    runListK nbr (δ₀ d) κ (l ++ [y]) = toppleK nbr κ (runListK nbr (δ₀ d) κ l) y := by
  simp only [runListK, List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma run_snd (κ : KEnv d) (l : List (Site d)) (x : Site d) :
    (runListK nbr (δ₀ d) κ l).2 x = l.count x := by
  induction l using List.reverseRecOn generalizing x with
  | nil => rfl
  | append_singleton l y ih =>
    rw [run_snoc]
    simp only [toppleK, Function.update_apply, List.count_append, List.count_singleton, ih]
    by_cases h : x = y
    · subst h
      simp
    · simp [h, Ne.symm h]

private lemma run_after {κ : KEnv d} {q q' : List (Site d)}
    (h : runListK nbr (δ₀ d) κ q = runListK nbr (δ₀ d) κ q') (p : List (Site d)) :
    runListK nbr (δ₀ d) κ (q ++ p) = runListK nbr (δ₀ d) κ (q' ++ p) := by
  simp only [runListK, List.foldl_append] at h ⊢
  rw [h]

/-- On a list which stays below the counts of the past, the rebuilt environment is as good as the
original one. -/
private lemma run_envOf {κ : KEnv d} {v : Site d} {j : ℕ} (q : List (Site d))
    (hq : ∀ x, q.count x ≤ relCount v κ j x) :
    runListK nbr (δ₀ d) (envOf (kPast v κ j)) q = runListK nbr (δ₀ d) κ q := by
  induction q using List.reverseRecOn with
  | nil => rfl
  | append_singleton l y ih =>
    have hl : ∀ x, l.count x ≤ relCount v κ j x := fun x =>
      le_trans (by simp [List.count_append]) (hq x)
    have hy : l.count y < relCount v κ j y := by
      have := hq y
      simp [List.count_append] at this
      omega
    have h1 : (envOf (kPast v κ j)).1.2 y (l.count y) = κ.1.2 y (l.count y) := by
      simp [envOf, kPast, kUsed, hy]
    have h2 : (envOf (kPast v κ j)).2 y (l.count y) = κ.2 y (l.count y) := by
      simp [envOf, kPast, kUsed, hy]
    rw [run_snoc, run_snoc, ih hl]
    simp only [toppleK, run_snd, h1, h2]

/-! ## The first release -/

private lemma prefix_relExt (H : Set (Site d)) (κ : KEnv d) (q : List (Site d)) :
    q <+: relExt H κ q := by
  unfold relExt
  split_ifs
  exacts [List.prefix_append _ _, List.prefix_rfl]

private lemma prefix_relList_succ (v : Site d) (κ : KEnv d) (j : ℕ) :
    relList v κ j <+: relList v κ (j + 1) := by
  have e : relList v κ (j + 1)
      = if 0 < actives ((runListK nbr (δ₀ d) κ (relList v κ j)).1 v) then
          relExt {v} κ (relList v κ j ++ [v]) else relList v κ j := rfl
  rw [e]
  split_ifs
  · exact (List.prefix_append _ _).trans (prefix_relExt _ _ _)
  · exact List.prefix_rfl

private lemma prefix_relList_one (v : Site d) (κ : KEnv d) {j : ℕ} (hj : 1 ≤ j) :
    relList v κ 1 <+: relList v κ j := by
  induction hj with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (prefix_relList_succ v κ _)

/-- If there is a weak stabilization then the chosen list is one. -/
private lemma zero_chain {v : Site d} {κ : KEnv d} {q : List (Site d)} (h : RelChain v κ 0 q) :
    RelChain v κ 0 (relList v κ 0) := by
  have hex : ∃ l : List (Site d), (∀ (k : ℕ) (hk : k < l.length),
        keepsW {v} l[k] < actives ((runListK nbr (δ₀ d) κ ([] ++ l.take k)).1 l[k])) ∧
      ∀ x, actives ((runListK nbr (δ₀ d) κ ([] ++ l)).1 x) ≤ keepsW {v} x :=
    ⟨q, fun k hk => by simpa using (h.1 k hk).2, fun x => by simpa using h.2 x (Set.mem_univ x)⟩
  have e : relList v κ 0 = [] ++ hex.choose := by
    show relExt {v} κ [] = _
    unfold relExt
    exact dite_eq_left hex
  rw [e, List.nil_append]
  exact ⟨fun k hk => ⟨Set.mem_univ _, by simpa using hex.choose_spec.1 k hk⟩,
    fun x _ => by simpa using hex.choose_spec.2 x⟩

/-- All weak stabilizations end in the same state with the same counts. -/
private lemma run_zero {κ : KEnv d} (hκ : WalkBounded κ) {v : Site d} {q : List (Site d)}
    (hq : RelChain v κ 0 q) :
    runListK nbr (δ₀ d) κ (relList v κ 0) = runListK nbr (δ₀ d) κ q := by
  have h := (ReleaseDetStmt_holds LeastWStmt_holds d κ hκ v).2.1 0 _ _ (zero_chain hq) hq
  refine Prod.ext h.2 (funext fun x => ?_)
  rw [run_snd, run_snd, h.1 x]

/-- The chosen list after one release which came back. -/
private lemma one_spec {κ : KEnv d} (hκ : WalkBounded κ) {v : Site d} (h1 : Held v 1 κ) :
    ∃ h : List (Site d), relList v κ 1 = relList v κ 0 ++ [v] ++ h ∧
      (∀ (k : ℕ) (hk : k < h.length), keepsW {v} h[k]
        < actives ((runListK nbr (δ₀ d) κ (relList v κ 0 ++ [v] ++ h.take k)).1 h[k])) ∧
      ∀ x, actives ((runListK nbr (δ₀ d) κ (relList v κ 0 ++ [v] ++ h)).1 x) ≤ keepsW {v} x := by
  obtain ⟨q1, hc, -⟩ := ((ReleaseDetStmt_holds LeastWStmt_holds d κ hκ v).1 1).1 h1
  obtain ⟨q0, l, h0, hh, rfl, hs, hst⟩ := hc
  have hrun := run_zero hκ h0
  have hh0 : 0 < actives ((runListK nbr (δ₀ d) κ (relList v κ 0)).1 v) := by
    rw [hrun]
    exact hh
  have hex : ∃ h : List (Site d), (∀ (k : ℕ) (hk : k < h.length), keepsW {v} h[k]
        < actives ((runListK nbr (δ₀ d) κ (relList v κ 0 ++ [v] ++ h.take k)).1 h[k])) ∧
      ∀ x, actives ((runListK nbr (δ₀ d) κ (relList v κ 0 ++ [v] ++ h)).1 x)
        ≤ keepsW {v} x := by
    refine ⟨l, fun k hk => ?_, fun x => ?_⟩
    · rw [List.append_assoc, run_after hrun]
      exact hs k hk
    · rw [List.append_assoc, run_after hrun]
      exact hst x (Set.mem_univ x)
  have e : relList v κ 1 = relList v κ 0 ++ [v] ++ hex.choose := by
    have e1 : relList v κ 1 = relExt {v} κ (relList v κ 0 ++ [v]) := ite_eq_left hh0
    rw [e1]
    unfold relExt
    exact dite_eq_left hex
  exact ⟨hex.choose, e, hex.choose_spec.1, hex.choose_spec.2⟩

/-- Least action from the state after `q`: topplings away from the held site are dominated by the
stabilizing ones. -/
private lemma count_le_stab (κ : KEnv d) (v : Site d) (q h l : List (Site d))
    (S : Finset (Site d)) (hS : ∀ x ∉ S, actives ((runListK nbr (δ₀ d) κ q).1 x) = 0)
    (hv : v ∉ l)
    (hh : ∀ (k : ℕ) (hk : k < h.length),
      keepsW {v} h[k] < actives ((runListK nbr (δ₀ d) κ (q ++ h.take k)).1 h[k]))
    (hst : ∀ x, actives ((runListK nbr (δ₀ d) κ (q ++ h)).1 x) ≤ keepsW {v} x)
    (hl : ∀ (k : ℕ) (hk : k < l.length),
      0 < actives ((runListK nbr (δ₀ d) κ (q ++ l.take k)).1 l[k])) :
    ∀ x, l.count x ≤ h.count x := by
  -- the state after `q` as the start of a walk with the unused stacks
  obtain ⟨s, hs⟩ : ∃ s, s = runListK nbr (δ₀ d) κ q := ⟨_, rfl⟩
  let α : Site d →₀ ℕ := Finsupp.onFinset S (fun x => actives (s.1 x)) fun x hx => by
    by_contra h
    exact hx (hs ▸ hS x h)
  let κ' : KEnv d := ((fun x => decide (s.1 x = none), (kShift κ s.2).1), (kShift κ s.2).2)
  have hinit : initK α κ'.1.1 = s.1 := by
    funext x
    show arrive^[actives (s.1 x)] (if decide (s.1 x = none) then none else some 0) = s.1 x
    have harr : ∀ m : ℕ, arrive^[m] (some 0) = some m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih]
        rfl
    cases s.1 x with
    | none => simp [actives]
    | some m => simpa [actives] using harr m
  have hrun : ∀ p, (runListK nbr α κ' p).1 = (runListK nbr (δ₀ d) κ (q ++ p)).1 := by
    intro p
    rw [(RetReduce.run_append κ q p).1]
    unfold relSt
    rw [← hs]
    unfold runListK runFrom
    rw [hinit]
    rfl
  have hW : LegalW nbr Set.univ {v} α κ' h := fun k hk =>
    ⟨Set.mem_univ _, by rw [hrun]; exact hh k hk⟩
  have hSt : StableW nbr Set.univ {v} α κ' h := fun x _ => by
    rw [hrun]
    exact hst x
  have hlW : LegalW nbr Set.univ {v} α κ' l := fun k hk => by
    have : l[k] ≠ v := fun e => hv (e ▸ List.getElem_mem hk)
    refine ⟨Set.mem_univ _, ?_⟩
    rw [hrun]
    simpa [keepsW, this] using hl k hk
  exact (LeastWStmt_holds (Site d) d nbr Set.univ {v} α κ' h hW hSt).1 l hlW

/-- A test on a past: `q` is a weak stabilization after which `v` is held, `l` brings a particle
back to `v` through its neighbour in direction `e`, and both only read what the past contains. -/
private def TwoWit (v : Site d) (P : Past d) (e : Fin d × Bool) (q l : List (Site d)) : Prop :=
  (∀ x, (q ++ v :: l).count x ≤ P.1.2 x) ∧ RelChain v (envOf P) 0 q ∧
    0 < actives ((runListK nbr (δ₀ d) (envOf P) q).1 v) ∧ (∀ x ∈ l, x = nbr v e) ∧
    LegalK nbr (δ₀ d) (envOf P) (q ++ v :: l) ∧
    0 < actives ((runListK nbr (δ₀ d) (envOf P) (q ++ v :: l)).1 v)

/-- The pasts which show a two-step return of the first release. -/
def twoPast (v : Site d) : Set (Past d) := {P | ∃ e q l, TwoWit v P e q l}

private lemma wit_of_ret {κ : KEnv d} (hκ : WalkBounded κ) {v : Site d} {j : ℕ} (hj : 1 ≤ j)
    (h0 : Held v 0 κ) (e : Fin d × Bool) (hr : RetAt v 0 {nbr v e} κ) :
    kPast v κ j ∈ twoPast v := by
  have h1 : Held v 1 κ := HeldRet.held_next LeastWStmt_holds hκ h0 hr
  obtain ⟨h, e1, hh, hst⟩ := one_spec hκ h1
  obtain ⟨l, hlS, hleg, hact⟩ := hr
  have hvl : v ∉ l := fun hm => HeldRet.nbr_ne_self v e (hlS v hm).symm
  obtain ⟨q, hq, -⟩ := ((ReleaseDetStmt_holds LeastWStmt_holds d κ hκ v).1 0).1 h0
  have hc0 := zero_chain hq
  -- the return does not topple a site more often than the stabilization after the release
  have hcnt : ∀ x, l.count x ≤ h.count x := by
    refine count_le_stab κ v (relList v κ 0 ++ [v]) h l (insert v (Finset.univ.image (nbr v)))
      (fun x hx => ?_) hvl hh hst fun k hk => ?_
    · rw [Finset.mem_insert, not_or] at hx
      have hxn : ∀ f, nbr v f ≠ x := fun f hf =>
        hx.2 (Finset.mem_image.2 ⟨f, Finset.mem_univ _, hf⟩)
      have hx0 : (runListK nbr (δ₀ d) κ (relList v κ 0 ++ [v])).1 x
          = (runListK nbr (δ₀ d) κ (relList v κ 0)).1 x := by
        rw [run_snoc]
        simp only [toppleK, useK]
        cases κ.1.2 v ((runListK nbr (δ₀ d) κ (relList v κ 0)).2 v) with
        | none => exact Function.update_of_ne hx.1 _ _
        | some f =>
          cases κ.2 v ((runListK nbr (δ₀ d) κ (relList v κ 0)).2 v) <;>
            simp [Function.update_of_ne hx.1, Function.update_of_ne (Ne.symm (hxn f))]
      rw [hx0]
      have := hc0.2 x (Set.mem_univ x)
      simpa [keepsW, hx.1] using this
    · have := ((RetReduce.legalK_append_iff κ (relList v κ 0 ++ [v]) l).1
        (by simpa using hleg)).2 k hk
      rw [(RetReduce.run_append κ _ _).1]
      exact this
  have hle : ∀ x, (relList v κ 0 ++ v :: l).count x ≤ relCount v κ j x := by
    intro x
    have h2 : (relList v κ 0 ++ v :: l).count x ≤ (relList v κ 1).count x := by
      rw [e1]
      have := hcnt x
      simp only [List.count_append, List.count_cons, List.count_nil]
      omega
    refine h2.trans (((prefix_relList_one v κ hj).sublist.count_le x).trans (le_of_eq ?_))
    exact (run_snd κ _ x).symm
  have hpre : ∀ p, p <+: relList v κ 0 ++ v :: l →
      runListK nbr (δ₀ d) (envOf (kPast v κ j)) p = runListK nbr (δ₀ d) κ p := fun p hp =>
    run_envOf p fun x => (hp.sublist.count_le x).trans (hle x)
  have hq0 : relList v κ 0 <+: relList v κ 0 ++ v :: l := List.prefix_append _ _
  refine ⟨e, relList v κ 0, l, hle, ⟨fun k hk => ⟨Set.mem_univ _, ?_⟩, fun x hx => ?_⟩, ?_,
    hlS, fun k hk => ?_, ?_⟩
  · rw [hpre _ ((List.take_prefix _ _).trans hq0)]
    exact (hc0.1 k hk).2
  · rw [hpre _ hq0]
    exact hc0.2 x hx
  · rw [hpre _ hq0]
    exact h0
  · rw [hpre _ (List.take_prefix _ _)]
    exact hleg k hk
  · rw [hpre _ List.prefix_rfl]
    exact hact

private lemma ret_of_wit {κ : KEnv d} (hκ : WalkBounded κ) {v : Site d} {j : ℕ}
    {e : Fin d × Bool} {q l : List (Site d)} (hw : TwoWit v (kPast v κ j) e q l) :
    TwoRet v 0 κ := by
  obtain ⟨hle, hc, hh, hlS, hleg, hact⟩ := hw
  have hpre : ∀ p, p <+: q ++ v :: l →
      runListK nbr (δ₀ d) (envOf (kPast v κ j)) p = runListK nbr (δ₀ d) κ p := fun p hp =>
    run_envOf p fun x => (hp.sublist.count_le x).trans (hle x)
  have hq : q <+: q ++ v :: l := List.prefix_append _ _
  have hck : RelChain v κ 0 q := by
    refine ⟨fun k hk => ⟨Set.mem_univ _, ?_⟩, fun x hx => ?_⟩
    · rw [← hpre _ ((List.take_prefix _ _).trans hq)]
      exact (hc.1 k hk).2
    · rw [← hpre _ hq]
      exact hc.2 x hx
  have hrun := run_zero hκ hck
  have hheld : Held v 0 κ := by
    unfold Held
    rw [hrun, ← hpre _ hq]
    exact hh
  refine ⟨hheld, e, l, hlS, ?_, ?_⟩
  · have hlegκ : LegalK nbr (δ₀ d) κ (q ++ v :: l) := fun k hk => by
      rw [← hpre _ (List.take_prefix _ _)]
      exact hleg k hk
    refine (RetReduce.legalK_append_iff κ _ _).2 ⟨RetReduce.legalK_relList hκ v 0, ?_⟩
    have := ((RetReduce.legalK_append_iff κ q _).1 hlegκ).2
    unfold relSt at this ⊢
    rw [hrun]
    exact this
  · rw [run_after hrun, ← hpre _ List.prefix_rfl]
    exact hact

/-- After at least one release, that the first return was a two-step one is read off the past. -/
theorem twoRet_iff_past {κ : KEnv d} (hκ : WalkBounded κ) (v : Site d) {j : ℕ} (hj : 1 ≤ j) :
    TwoRet v 0 κ ↔ kPast v κ j ∈ twoPast v :=
  ⟨fun ⟨h0, e, hr⟩ => wit_of_ret hκ hj h0 e hr, fun ⟨_, _, _, hw⟩ => ret_of_wit hκ hw⟩

/-! ## Measurability -/

local instance optNat : MeasurableSpace (Option ℕ) := ⊤

local instance optIns (d : ℕ) : MeasurableSpace (Option (Instr d × Bool)) := ⊤

local instance insSingleton (d : ℕ) : MeasurableSingletonClass (Instr d) := ⟨fun _ => trivial⟩

private lemma meas_update {η : KEnv d → Site d → Option ℕ} (h : ∀ x, Measurable fun κ => η κ x)
    (w : Site d) {g : KEnv d → Option ℕ} (hg : Measurable g) (x : Site d) :
    Measurable fun κ => Function.update (η κ) w (g κ) x := by
  by_cases hx : x = w
  · subst hx
    simpa only [Function.update_self] using hg
  · simpa only [Function.update_of_ne hx] using h x

private lemma meas_useK {η : KEnv d → Site d → Option ℕ} (h : ∀ x, Measurable fun κ => η κ x)
    (y : Site d) (ins : Instr d) (keep : Bool) (x : Site d) :
    Measurable fun κ => useK nbr y ins keep (η κ) x := by
  rcases ins with _ | e
  · exact meas_update h y ((measurable_from_top (f := sleepTry)).comp (h y)) x
  · have h1 := meas_update h y (g := fun κ => some (actives (η κ y) - 1))
      ((measurable_from_top (f := fun o => some (actives o - 1))).comp (h y))
    cases keep
    · exact h1 x
    · exact meas_update h1 (nbr y e) ((measurable_from_top (f := arrive)).comp (h1 _)) x

private lemma meas_run (l : List (Site d)) :
    ∀ x, Measurable fun κ : KEnv d => (runListK nbr (δ₀ d) κ l).1 x := by
  induction l using List.reverseRecOn with
  | nil =>
    intro x
    have h : Measurable fun κ : KEnv d => κ.1.1 x :=
      (measurable_pi_apply x).comp (measurable_fst.comp measurable_fst)
    exact (measurable_of_countable
      fun b : Bool => arrive^[δ₀ d x] (if b then none else some 0)).comp h
  | append_singleton l y ih =>
    intro x
    have hstep : ∀ a : Instr d × Bool, Measurable fun κ : KEnv d =>
        useK nbr y a.1 a.2 (runListK nbr (δ₀ d) κ l).1 x :=
      fun a => meas_useK ih y a.1 a.2 x
    have hg : Measurable fun κ : KEnv d => (κ.1.2 y (l.count y), κ.2 y (l.count y)) :=
      ((measurable_pi_apply _).comp ((measurable_pi_apply y).comp
          (measurable_snd.comp measurable_fst))).prodMk
        ((measurable_pi_apply _).comp ((measurable_pi_apply y).comp measurable_snd))
    have huc : Measurable fun z : KEnv d × (Instr d × Bool) =>
        useK nbr y z.2.1 z.2.2 (runListK nbr (δ₀ d) z.1 l).1 x :=
      measurable_from_prod_countable_left hstep
    have e : (fun κ : KEnv d => (runListK nbr (δ₀ d) κ (l ++ [y])).1 x)
        = fun κ => useK nbr y (κ.1.2 y (l.count y)) (κ.2 y (l.count y))
            (runListK nbr (δ₀ d) κ l).1 x := by
      funext κ
      rw [run_snoc]
      simp only [toppleK, run_snd]
    rw [e]
    exact huc.comp (measurable_id.prodMk hg)

private lemma meas_envOf : Measurable (envOf : Past d → KEnv d) := by
  have h : ∀ x i, Measurable fun P : Past d => P.2.2 x i := fun x i =>
    (measurable_pi_apply i).comp ((measurable_pi_apply x).comp
      (measurable_snd.comp measurable_snd))
  refine (Measurable.prodMk (measurable_fst.comp measurable_snd) ?_).prodMk ?_
  · exact Measurable.of_eval fun x => Measurable.of_eval fun i =>
      (measurable_from_top (f := fun o : Option (Instr d × Bool) => o.elim none Prod.fst)).comp
        (h x i)
  · exact Measurable.of_eval fun x => Measurable.of_eval fun i =>
      (measurable_from_top (f := fun o : Option (Instr d × Bool) => o.elim false Prod.snd)).comp
        (h x i)

private lemma meas_lt (n : ℕ) (l : List (Site d)) (z : Site d) :
    Measurable fun P : Past d => n < actives ((runListK nbr (δ₀ d) (envOf P) l).1 z) :=
  (measurable_from_top (f := fun o => n < actives o)).comp ((meas_run l z).comp meas_envOf)

private lemma meas_le (n : ℕ) (l : List (Site d)) (z : Site d) :
    Measurable fun P : Past d => actives ((runListK nbr (δ₀ d) (envOf P) l).1 z) ≤ n :=
  (measurable_from_top (f := fun o => actives o ≤ n)).comp ((meas_run l z).comp meas_envOf)

private lemma meas_wit (v : Site d) (e : Fin d × Bool) (q l : List (Site d)) :
    Measurable fun P : Past d => TwoWit v P e q l := by
  have hc : Measurable fun P : Past d => ∀ x, (q ++ v :: l).count x ≤ P.1.2 x :=
    Measurable.forall fun x =>
      (measurable_of_countable fun n : ℕ => (q ++ v :: l).count x ≤ n).comp
        ((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst))
  have h0 : Measurable fun P : Past d => RelChain v (envOf P) 0 q :=
    (Measurable.forall fun _ => Measurable.forall fun _ =>
        measurable_const.and (meas_lt _ _ _)).and
      (Measurable.forall fun _ => Measurable.forall fun _ => meas_le _ _ _)
  exact hc.and (h0.and ((meas_lt 0 q v).and (measurable_const.and
    ((Measurable.forall fun _ => Measurable.forall fun _ => meas_lt _ _ _).and
      (meas_lt 0 _ v)))))

theorem measurableSet_twoPast (v : Site d) :
    letI : MeasurableSpace (Option ℕ) := ⊤
    letI : MeasurableSpace (Option (Instr d × Bool)) := ⊤
    MeasurableSet (twoPast v) :=
  measurableSet_setOfPred.2 (Measurable.exists fun e => Measurable.exists fun q =>
    Measurable.exists fun l => meas_wit v e q l)

theorem measurableSet_heldPast (v : Site d) :
    letI : MeasurableSpace (Option ℕ) := ⊤
    letI : MeasurableSpace (Option (Instr d × Bool)) := ⊤
    MeasurableSet (heldPast v) := by
  have h : Measurable fun P : Past d => P.1.1 v :=
    (measurable_pi_apply v).comp (measurable_fst.comp measurable_fst)
  exact h (MeasurableSpace.measurableSet_top (s := {o : Option ℕ | 0 < actives o}))

/-! ## The past and the unused stacks -/

/-- On an event of the past, the unused stacks are integrated first, with the law of new
stacks. -/
theorem measure_past_stacks (F : FreshGoal) {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d) (j : ℕ) (G : Set (Past d))
    (hG : letI : MeasurableSpace (Option ℕ) := ⊤
      letI : MeasurableSpace (Option (Instr d × Bool)) := ⊤
      MeasurableSet G)
    (E : Set ((Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool))))
    (hE : letI : MeasurableSpace (Option ℕ) := ⊤
      MeasurableSet E) :
    (lawK d lam r p)
        {κ | kPast v κ j ∈ G ∧ (relSt κ (relList v κ j), kShift κ (relCount v κ j)) ∈ E}
      = ∫⁻ κ in {κ | kPast v κ j ∈ G},
          (stackLaw d lam p) {ξ | (relSt κ (relList v κ j), ξ) ∈ E} ∂lawK d lam r p := by
  have : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (stackLaw d lam p) := by
    unfold stackLaw
    infer_instance
  obtain ⟨hm, hmap⟩ := F d lam r p hd hlam hr hp hfin v j
  have hg : Measurable fun a : Past d × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) =>
      (a.1.1.1, a.2) :=
    (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
  have hs : MeasurableSet {a : Past d × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) |
      a.1 ∈ G ∧ (a.1.1.1, a.2) ∈ E} := (measurable_fst hG).inter (hg hE)
  have hmk : AEMeasurable (fun κ => kPast v κ j) (lawK d lam r p) :=
    measurable_fst.comp_aemeasurable hm
  have hGm : NullMeasurableSet {κ | kPast v κ j ∈ G} (lawK d lam r p) := hmk.nullMeasurable hG
  refine (Measure.map_apply_of_aemeasurable hm hs).symm.trans ?_
  rw [hmap, Measure.prod_apply hs,
    lintegral_map' (measurable_measure_prodMk_left hs).aemeasurable hmk,
    ← lintegral_indicator₀ hGm]
  refine lintegral_congr fun κ => ?_
  by_cases h : kPast v κ j ∈ G
  · rw [Set.indicator_of_mem (show κ ∈ {κ | kPast v κ j ∈ G} from h)]
    exact congrArg _ (Set.ext fun ξ => ⟨fun hx => hx.2, fun hx => ⟨h, hx⟩⟩)
  · rw [Set.indicator_of_notMem (show κ ∉ {κ | kPast v κ j ∈ G} from h)]
    exact measure_mono_null (t := ∅) (fun ξ hx => h hx.1) measure_empty

/-- `measure_past_stacks` on the event that the first return was a two-step one. -/
theorem measure_twoRet_stacks (F : FreshGoal) {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d) {j : ℕ} (hj : 1 ≤ j)
    (E : Set ((Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool))))
    (hE : letI : MeasurableSpace (Option ℕ) := ⊤
      MeasurableSet E) :
    (lawK d lam r p)
        {κ | TwoRet v 0 κ ∧ (relSt κ (relList v κ j), kShift κ (relCount v κ j)) ∈ E}
      = ∫⁻ κ in {κ | TwoRet v 0 κ},
          (stackLaw d lam p) {ξ | (relSt κ (relList v κ j), ξ) ∈ E} ∂lawK d lam r p := by
  have e0 : {κ : KEnv d | TwoRet v 0 κ} =ᵐ[lawK d lam r p] {κ | kPast v κ j ∈ twoPast v} :=
    Filter.eventuallyEqSet_iff.2 (hfin.mono fun κ hκ => twoRet_iff_past hκ v hj)
  have e1 : {κ : KEnv d |
        TwoRet v 0 κ ∧ (relSt κ (relList v κ j), kShift κ (relCount v κ j)) ∈ E}
      =ᵐ[lawK d lam r p] {κ | kPast v κ j ∈ twoPast v ∧
        (relSt κ (relList v κ j), kShift κ (relCount v κ j)) ∈ E} :=
    Filter.eventuallyEqSet_iff.2
      (hfin.mono fun κ hκ => and_congr_left' (twoRet_iff_past hκ v hj))
  rw [measure_congr e1, Measure.restrict_congr_set e0]
  exact measure_past_stacks F hd hlam hr hp hfin v j _ (measurableSet_twoPast v) E hE

/-- A bound on the stacks alone, uniform over the states with `v` held, holds on any event of the
past together with `v` being held. -/
theorem real_past_held_fresh_le (F : FreshGoal) {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d) (j : ℕ) (G : Set (Past d))
    (hG : letI : MeasurableSpace (Option ℕ) := ⊤
      letI : MeasurableSpace (Option (Instr d × Bool)) := ⊤
      MeasurableSet G)
    (E : Set ((Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool))))
    (hE : letI : MeasurableSpace (Option ℕ) := ⊤
      MeasurableSet E) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ η, HeldState v η → (stackLaw d lam p).real {ξ | (η, ξ) ∈ E} ≤ c) :
    (lawK d lam r p).real {κ | (Held v j κ ∧ kPast v κ j ∈ G) ∧
        (relSt κ (relList v κ j), kShift κ (relCount v κ j)) ∈ E}
      ≤ c * (lawK d lam r p).real {κ | Held v j κ ∧ kPast v κ j ∈ G} := by
  have : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (stackLaw d lam p) := by
    unfold stackLaw
    infer_instance
  have : IsProbabilityMeasure (coin r) := by
    have h : coin01 r = coin r := by
      unfold coin01
      rw [min_eq_left hr.2, max_eq_right hr.1]
    rw [← h]
    infer_instance
  have : IsProbabilityMeasure (lawK d lam r p) := by
    unfold lawK lawKV
    infer_instance
  have hG' := (measurableSet_heldPast v).inter hG
  have hAm : NullMeasurableSet {κ | kPast v κ j ∈ heldPast v ∩ G} (lawK d lam r p) :=
    (measurable_fst.comp_aemeasurable
      (F d lam r p hd hlam hr hp hfin v j).1).nullMeasurable hG'
  have key : (lawK d lam r p) {κ | kPast v κ j ∈ heldPast v ∩ G ∧
        (relSt κ (relList v κ j), kShift κ (relCount v κ j)) ∈ E}
      ≤ ENNReal.ofReal c * (lawK d lam r p) {κ | kPast v κ j ∈ heldPast v ∩ G} := by
    rw [measure_past_stacks F hd hlam hr hp hfin v j _ hG' E hE, ← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae hfin, ae_restrict_mem₀ hAm] with κ hκ hA
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).2
      (h _ ((RetReduce.held_iff_heldState hκ v j).1 hA.1))
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) key
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at this
  exact this

/-- A later release, on the event that the first return was not a two-step one. -/
theorem real_held_notTwo_fresh_le (F : FreshGoal) {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d) {j : ℕ} (hj : 1 ≤ j)
    (E : Set ((Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool))))
    (hE : letI : MeasurableSpace (Option ℕ) := ⊤
      MeasurableSet E) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ η, HeldState v η → (stackLaw d lam p).real {ξ | (η, ξ) ∈ E} ≤ c) :
    (lawK d lam r p).real {κ | (Held v j κ ∧ ¬TwoRet v 0 κ) ∧
        (relSt κ (relList v κ j), kShift κ (relCount v κ j)) ∈ E}
      ≤ c * (lawK d lam r p).real {κ | Held v j κ ∧ ¬TwoRet v 0 κ} := by
  have e0 : {κ : KEnv d | Held v j κ ∧ ¬TwoRet v 0 κ}
      =ᵐ[lawK d lam r p] {κ | Held v j κ ∧ kPast v κ j ∈ (twoPast v)ᶜ} :=
    Filter.eventuallyEqSet_iff.2
      (hfin.mono fun κ hκ => and_congr_right' (not_congr (twoRet_iff_past hκ v hj)))
  have e1 : {κ : KEnv d | (Held v j κ ∧ ¬TwoRet v 0 κ) ∧
        (relSt κ (relList v κ j), kShift κ (relCount v κ j)) ∈ E}
      =ᵐ[lawK d lam r p] {κ | (Held v j κ ∧ kPast v κ j ∈ (twoPast v)ᶜ) ∧
        (relSt κ (relList v κ j), kShift κ (relCount v κ j)) ∈ E} :=
    Filter.eventuallyEqSet_iff.2 (hfin.mono fun κ hκ =>
      and_congr_left' (and_congr_right' (not_congr (twoRet_iff_past hκ v hj))))
  rw [measureReal_congr e0, measureReal_congr e1]
  exact real_past_held_fresh_le F hd hlam hr hp hfin v j _ (measurableSet_twoPast v).compl E hE
    c hc h

end RetPast

end ArwHighDim.Seeded
