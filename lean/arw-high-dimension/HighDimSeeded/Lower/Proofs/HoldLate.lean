/-
After a late delivery the site ends occupied with probability at least `s` (o.297-298). Stop the
release at the first depth `≥ b₀` which has a delivery at `j`, stabilize with `j` held, and read
the next instruction at `j`, which is unread: if it is a sleep, `j` ends asleep and nothing else
is unstable.
-/
import HighDimSeeded.Lower.Proofs.Shared.HoldLocal
import HighDimSeeded.Lower.Proofs.Shared.LevelList
import HighDimSeeded.Lower.Proofs.Shared.ReleaseFib
import HighDimSeeded.Lower.Proofs.FixedFresh
import HighDimSeeded.Lower.Proofs.RunLocal
import HighDimSeeded.Lower.Proofs.HeldState
import HighDimSeeded.Proofs.MeasW
import HighDimSeeded.Proofs.Unvisited

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

open LowerCut ArwHighDim.Seeded.Unvisited

variable {d n : ℕ}

/-- The pending particles added to the state. -/
private def HoldLate_add (η : Conf (Torus d n)) (L : List (Torus d n)) : Conf (Torus d n) :=
  L.foldl (fun η y => Function.update η y (arrive (η y))) η

/-- The active particles of a state, as a new initial condition. -/
private noncomputable def HoldLate_part (R : Conf (Torus d n)) : Torus d n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x => actives (R x)

/-- The sleepers of `R` with the instructions and coins beyond the counts `c`. -/
private def HoldLate_env (κ : KEnvV (Torus d n) d) (c : Torus d n → ℕ) (R : Conf (Torus d n)) :
    KEnvV (Torus d n) d :=
  ((fun x => decide (R x = none), (shiftK κ c).1), (shiftK κ c).2)

private lemma HoldLate_pos (L : List (Torus d n)) (η : Conf (Torus d n)) (j : Torus d n)
    (h : 0 < actives (η j) ∨ j ∈ L) : 0 < actives (HoldLate_add η L j) := by
  induction L generalizing η with
  | nil => exact h.resolve_right (by simp)
  | cons y L ih =>
    refine ih (Function.update η y (arrive (η y))) ?_
    by_cases hy : j = y
    · left
      subst hy
      rw [Function.update_self]
      cases η j <;> simp [arrive, actives]
    · rcases h with h | h
      · left
        rwa [Function.update_of_ne hy]
      · right
        simpa [hy] using h

private lemma HoldLate_init (κ : KEnvV (Torus d n) d) (c : Torus d n → ℕ)
    (R : Conf (Torus d n)) :
    runListK tstep (HoldLate_part R) (HoldLate_env κ c R) [] = (R, fun _ => 0) := by
  refine Prod.ext (funext fun x => ?_) rfl
  have key : ∀ k : ℕ, arrive^[k] (some 0) = some k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl
  change arrive^[actives (R x)] (if decide (R x = none) = true then none else some 0) = R x
  cases h : R x with
  | none => simp [actives]
  | some k => simp [actives, key]

/-- Topplings after a list are topplings on the stacks beyond its counts. -/
private lemma HoldLate_shift {α : Torus d n →₀ ℕ} {κ : KEnvV (Torus d n) d}
    {l1 : List (Torus d n)} {R : Conf (Torus d n)} {c : Torus d n → ℕ}
    (h : runListK tstep α κ l1 = (R, c)) (l : List (Torus d n)) :
    runListK tstep α κ (l1 ++ l)
      = ((runListK tstep (HoldLate_part R) (HoldLate_env κ c R) l).1,
          c + (runListK tstep (HoldLate_part R) (HoldLate_env κ c R) l).2) := by
  induction l using List.reverseRecOn with
  | nil =>
    rw [List.append_nil, h, HoldLate_init]
    exact Prod.ext rfl (funext fun x => (add_zero (c x)).symm)
  | append_singleton l y ih =>
    rw [← List.append_assoc, runListK_snoc, runListK_snoc, ih]
    refine Prod.ext rfl (funext fun x => ?_)
    simp only [toppleK, Pi.add_apply, Function.update_apply]
    split_ifs with hx
    · subst hx
      omega
    · rfl

private lemma HoldLate_append {α : Torus d n →₀ ℕ} {κ : KEnvV (Torus d n) d}
    {l1 : List (Torus d n)} {R : Conf (Torus d n)} {c : Torus d n → ℕ} {H : Set (Torus d n)}
    (h : runListK tstep α κ l1 = (R, c)) (h1 : LegalW tstep Set.univ ∅ α κ l1)
    (l : List (Torus d n))
    (h2 : LegalW tstep Set.univ H (HoldLate_part R) (HoldLate_env κ c R) l) :
    LegalW tstep Set.univ ∅ α κ (l1 ++ l) := by
  induction l using List.reverseRecOn with
  | nil => simpa using h1
  | append_singleton l y ih =>
    obtain ⟨hl, -, hy⟩ := legalW_snoc.1 h2
    rw [← List.append_assoc]
    refine legalW_snoc.2 ⟨ih hl, Set.mem_univ _, ?_⟩
    rw [HoldLate_shift h l]
    exact lt_of_le_of_lt (by simp [keepsW]) hy

/-- Legal lists being bounded, the held stabilization from `R` ends. -/
private lemma HoldLate_stop {α : Torus d n →₀ ℕ} {κ : KEnvV (Torus d n) d}
    {l1 : List (Torus d n)} {R : Conf (Torus d n)} {c : Torus d n → ℕ} (H : Set (Torus d n))
    (h : runListK tstep α κ l1 = (R, c)) (h1 : LegalW tstep Set.univ ∅ α κ l1) (N : ℕ)
    (hN : ∀ l, LegalW tstep Set.univ ∅ α κ l → l.length ≤ N) :
    ∃ l, LegalW tstep Set.univ H (HoldLate_part R) (HoldLate_env κ c R) l ∧
      StableW tstep Set.univ H (HoldLate_part R) (HoldLate_env κ c R) l := by
  classical
  set P : ℕ → Prop := fun k => ∃ l : List (Torus d n), l.length = k ∧
    LegalW tstep Set.univ H (HoldLate_part R) (HoldLate_env κ c R) l with hP
  have h0 : P 0 := ⟨[], rfl, fun k hk => by simp at hk⟩
  obtain ⟨l, hlen, hl⟩ : P (Nat.findGreatest P N) := Nat.findGreatest_spec (Nat.zero_le N) h0
  refine ⟨l, hl, fun x _ => ?_⟩
  by_contra hx
  have hl' : LegalW tstep Set.univ H (HoldLate_part R) (HoldLate_env κ c R) (l ++ [x]) :=
    legalW_snoc.2 ⟨hl, Set.mem_univ _, not_le.1 hx⟩
  have hb := hN _ (HoldLate_append h h1 _ hl')
  rw [List.length_append] at hb
  refine Nat.findGreatest_is_greatest (P := P) (n := N) (k := (l ++ [x]).length) ?_ ?_
    ⟨_, rfl, hl'⟩
  · simp [hlen]
  · omega

/-- A sleep at `j` after the held stabilization leaves `j` asleep at the end. -/
private lemma HoldLate_sleep {α : Torus d n →₀ ℕ} {κ : KEnvV (Torus d n) d}
    {l1 l2 : List (Torus d n)} {R : Conf (Torus d n)} {c : Torus d n → ℕ} {j : Torus d n}
    (h : runListK tstep α κ l1 = (R, c)) (h1 : LegalW tstep Set.univ ∅ α κ l1)
    (hj : 0 < actives (R j))
    (h2 : LegalW tstep Set.univ {j} (HoldLate_part R) (HoldLate_env κ c R) l2)
    (hs : StableW tstep Set.univ {j} (HoldLate_part R) (HoldLate_env κ c R) l2)
    (hz : κ.1.2 j (c j + (runListK tstep (HoldLate_part R) (HoldLate_env κ c R) l2).2 j) = none) :
    κ ∈ occT α ∅ j := by
  set t := runListK tstep (HoldLate_part R) (HoldLate_env κ c R) l2 with ht
  have e : runListK tstep α κ (l1 ++ l2) = (t.1, c + t.2) := HoldLate_shift h l2
  have hj1 : actives (t.1 j) = 1 := by
    have up : actives (t.1 j) ≤ 1 := by simpa [keepsW] using hs j (Set.mem_univ j)
    have low : 0 < actives (t.1 j) :=
      held_keeps tstep Set.univ {j} (HoldLate_part R) (HoldLate_env κ c R) l2 h2 j rfl 0
        (Nat.zero_le _) (by rwa [List.take_zero, HoldLate_init])
    omega
  have hl : LegalW tstep Set.univ ∅ α κ (l1 ++ l2 ++ [j]) :=
    legalW_snoc.2 ⟨HoldLate_append h h1 _ h2, Set.mem_univ _, by rw [e]; simp [keepsW, hj1]⟩
  have hfin : (runListK tstep α κ (l1 ++ l2 ++ [j])).1 = Function.update t.1 j none := by
    have hsl : sleepTry (t.1 j) = none := by
      match hv : t.1 j, hj1 with
      | some 1, _ => rfl
    rw [runListK_snoc, e]
    simp only [toppleK, useK, Pi.add_apply, hz, hsl]
  have hst : StableW tstep Set.univ ∅ α κ (l1 ++ l2 ++ [j]) := by
    intro x _
    rw [hfin, Function.update_apply]
    split_ifs with hx
    · simp [actives]
    · have := hs x (Set.mem_univ x)
      simpa [keepsW, hx] using this
  have hH : holdT α ∅ κ = runListK tstep α κ (l1 ++ l2 ++ [j]) := by
    unfold holdT
    rw [Finset.coe_empty]
    exact (LeastWStmt_holds (Torus d n) d tstep Set.univ ∅ α κ _ hl hst).2.1
  change occW (holdT α ∅ κ).1 j = true
  rw [hH, hfin]
  simp [occW]

/-- The event of the first late delivery with the counts `m` after the held stabilization. -/
private def HoldLate_body (α : Torus d n →₀ ℕ) (b₀ : ℕ) (j : Torus d n) (m : Torus d n → ℕ)
    (κ : KEnvV (Torus d n) d) : Prop :=
  (∃ l, LegalW tstep Set.univ ↑({j} : Finset (Torus d n)) α κ l ∧
      StableW tstep Set.univ ↑({j} : Finset (Torus d n)) α κ l) ∧
    κ ∈ visT α {j} j ∧
    ∃ K, (b₀ ≤ K ∧ j ∈ (relT α ∅ j κ K).2 ∧ ∀ k < K, b₀ ≤ k → j ∉ (relT α ∅ j κ k).2) ∧
      let v := relT α ∅ j κ K
      let R := HoldLate_add v.1.1 v.2
      (∃ l, LegalW tstep Set.univ ↑({j} : Finset (Torus d n)) (HoldLate_part R)
            (HoldLate_env κ v.1.2 R) l ∧
          StableW tstep Set.univ ↑({j} : Finset (Torus d n)) (HoldLate_part R)
            (HoldLate_env κ v.1.2 R) l) ∧
        ∀ x, v.1.2 x + (holdT (HoldLate_part R) {j} (HoldLate_env κ v.1.2 R)).2 x = m x

private lemma HoldLate_insT (α : Torus d n →₀ ℕ) (j : Torus d n) (κ : KEnvV (Torus d n) d)
    (k : ℕ) : relT α ∅ j κ k = levelW tstep κ ∅ j (holdT α {j} κ) k := by
  unfold relT
  rw [Finset.coe_empty, insert_empty_eq]

/-- The event reads only the instructions and coins below `m`. -/
private lemma HoldLate_transfer {α : Torus d n →₀ ℕ} {b₀ : ℕ} {j : Torus d n}
    {m : Torus d n → ℕ} {κ κ' : KEnvV (Torus d n) d} (h : HoldLate_body α b₀ j m κ)
    (hj : ManyJumps (insOf κ)) (h1 : κ'.1.1 = κ.1.1)
    (h2 : AgreeBelow m (insOf κ) (insOf κ')) : HoldLate_body α b₀ j m κ' := by
  obtain ⟨h0, hv, K, ⟨hK1, hK2, hK3⟩, h3, h4⟩ := h
  have hc : (relT α ∅ j κ K).1.2 ≤ m := fun x => (Nat.le_add_right _ _).trans_eq (h4 x)
  have hs : (holdT α {j} κ).2 ≤ (relT α ∅ j κ K).1.2 := by
    rw [HoldLate_insT]
    exact le_levelW_counts tstep κ ∅ j _ K
  have hh := holdT_below α {j} h0 h1
    (fun x k hk => h2 x k (lt_of_lt_of_le hk ((hs.trans hc) x)))
  have hrel : ∀ k ≤ K, relT α ∅ j κ' k = relT α ∅ j κ k := by
    intro k hk
    rw [HoldLate_insT, HoldLate_insT, hh.2.1]
    refine levelW_below tstep h2 hj ∅ j _ k (le_trans ?_ hc)
    rw [HoldLate_insT]
    exact levelW_counts_mono tstep κ ∅ j _ hk
  refine ⟨hh.1, (hh.2.2 j).2 hv, K, ⟨hK1, by rwa [hrel K le_rfl], fun k hk hb => ?_⟩, ?_⟩
  · rw [hrel k hk.le]
    exact hK3 k hk hb
  rw [hrel K le_rfl]
  set v := relT α ∅ j κ K
  set R := HoldLate_add v.1.1 v.2
  have h := holdT_below (HoldLate_part R) {j} (κ := HoldLate_env κ v.1.2 R)
    (κ' := HoldLate_env κ' v.1.2 R) h3 rfl
    (fun x k hk => h2 x (v.1.2 x + k) (by
      have := h4 x
      omega))
  exact ⟨h.1, fun x => by rw [h.2.1]; exact h4 x⟩

/-- `κ` below `m`, jumps beyond. -/
private def HoldLate_cut (e : Fin d × Bool) (m : Torus d n → ℕ) (κ : KEnvV (Torus d n) d) :
    KEnvV (Torus d n) d :=
  ((κ.1.1, fun x k => if k < m x then κ.1.2 x k else some e),
    fun x k => if k < m x then κ.2 x k else false)

private lemma HoldLate_cut_meas (e : Fin d × Bool) (m : Torus d n → ℕ) :
    Measurable (HoldLate_cut e m) := by
  refine Measurable.prodMk (Measurable.prodMk (measurable_fst.comp measurable_fst) ?_) ?_
  · refine Measurable.of_eval fun x => Measurable.of_eval fun k => ?_
    by_cases h : k < m x
    · simp only [h, ite_true]
      exact (measurable_pi_apply _).comp
        ((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst))
    · simp only [h, ite_false]
      exact measurable_const
  · refine Measurable.of_eval fun x => Measurable.of_eval fun k => ?_
    by_cases h : k < m x
    · simp only [h, ite_true]
      exact (measurable_pi_apply _).comp ((measurable_pi_apply x).comp measurable_snd)
    · simp only [h, ite_false]
      exact measurable_const

private lemma HoldLate_env_meas (c : Torus d n → ℕ) (R : Conf (Torus d n)) :
    Measurable fun κ : KEnvV (Torus d n) d => HoldLate_env κ c R := by
  refine Measurable.prodMk (Measurable.prodMk measurable_const ?_) ?_
  · refine Measurable.of_eval fun x => Measurable.of_eval fun k => ?_
    change Measurable fun κ : KEnvV (Torus d n) d => κ.1.2 x (c x + k)
    exact (measurable_pi_apply (c x + k)).comp
      ((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst))
  · refine Measurable.of_eval fun x => Measurable.of_eval fun k => ?_
    change Measurable fun κ : KEnvV (Torus d n) d => κ.2 x (c x + k)
    exact (measurable_pi_apply (c x + k)).comp ((measurable_pi_apply x).comp measurable_snd)

private lemma HoldLate_meas (meas : MeasStmt) (α : Torus d n →₀ ℕ) (b₀ : ℕ) (j : Torus d n)
    (m : Torus d n → ℕ) : MeasurableSet {κ : KEnvV (Torus d n) d | HoldLate_body α b₀ j m κ} := by
  set S : Finset (Torus d n) := {j} with hS
  have fib : ∀ (s : Conf (Torus d n) × (Torus d n → ℕ)) (k : ℕ)
      (T : Set ((Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n))),
      MeasurableSet {κ : KEnvV (Torus d n) d | levelW tstep κ ∅ j s k ∈ T} := by
    intro s k T
    have e : {κ : KEnvV (Torus d n) d | levelW tstep κ ∅ j s k ∈ T}
        = ⋃ w ∈ T, {κ | levelW tstep κ ∅ j s k = w} := by
      ext κ
      simp
    rw [e]
    exact .biUnion T.to_countable fun w _ => measurableSet_levelW tstep ∅ j s k w
  set Q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n) →
      Set (KEnvV (Torus d n) d) := fun v =>
    let R := HoldLate_add v.1.1 v.2
    (fun κ => HoldLate_env κ v.1.2 R) ⁻¹'
        {κ | (∃ l, LegalW tstep Set.univ ↑S (HoldLate_part R) κ l ∧
          StableW tstep Set.univ ↑S (HoldLate_part R) κ l) ∧
            ∀ x, (holdT (HoldLate_part R) S κ).2 x = m x - v.1.2 x} ∩
      {_κ | ∀ x, v.1.2 x ≤ m x} with hQ
  have hQm : ∀ v, MeasurableSet (Q v) := by
    intro v
    refine MeasurableSet.inter (HoldLate_env_meas _ _ ?_) (MeasurableSet.const _)
    have hW := MeasWStmt_holds (Torus d n) d tstep Set.univ ↑S
      (HoldLate_part (HoldLate_add v.1.1 v.2))
    refine hW.1.inter ?_
    have e : {κ : KEnvV (Torus d n) d |
          ∀ x, (holdT (HoldLate_part (HoldLate_add v.1.1 v.2)) S κ).2 x = m x - v.1.2 x}
        = ⋂ x, {κ | (holdT (HoldLate_part (HoldLate_add v.1.1 v.2)) S κ).2 x = m x - v.1.2 x} := by
      ext κ
      simp
    change MeasurableSet {κ : KEnvV (Torus d n) d |
      ∀ x, (holdT (HoldLate_part (HoldLate_add v.1.1 v.2)) S κ).2 x = m x - v.1.2 x}
    rw [e]
    exact .iInter fun x => (hW.2 x).2.2 _
  have e : {κ : KEnvV (Torus d n) d | HoldLate_body α b₀ j m κ}
      = {κ | ∃ l, LegalW tstep Set.univ ↑S α κ l ∧ StableW tstep Set.univ ↑S α κ l} ∩
        visT α S j ∩ ⋃ K, ⋃ s, ⋃ v, {κ | holdT α S κ = s} ∩ {κ | levelW tstep κ ∅ j s K = v} ∩
          ({_κ | b₀ ≤ K ∧ j ∈ v.2} ∩
            ⋂ k, ⋂ (_ : k < K), ⋂ (_ : b₀ ≤ k), {κ | levelW tstep κ ∅ j s k ∈ {w | j ∉ w.2}}) ∩
          Q v := by
    ext κ
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨h0, hv, K, ⟨hK1, hK2, hK3⟩, h3, h4⟩
      refine ⟨⟨h0, hv⟩, K, holdT α S κ, relT α ∅ j κ K, ⟨⟨rfl, ?_⟩, ⟨hK1, hK2⟩, ?_⟩, ?_, ?_⟩
      · exact (HoldLate_insT α j κ K).symm
      · intro k hk hb
        have := hK3 k hk hb
        rwa [HoldLate_insT] at this
      · exact ⟨h3, fun x => Nat.eq_sub_of_add_eq ((Nat.add_comm _ _).trans (h4 x))⟩
      · exact fun x => (Nat.le_add_right _ _).trans_eq (h4 x)
    · rintro ⟨⟨h0, hv⟩, K, s, v, ⟨⟨hs, hvv⟩, ⟨hK1, hK2⟩, hK3⟩, ⟨h3, h4⟩, h5⟩
      have hr : relT α ∅ j κ K = v := by
        rw [HoldLate_insT, show holdT α {j} κ = s from hs]
        exact hvv
      refine ⟨h0, hv, K, ⟨hK1, by rwa [hr], fun k hk hb => ?_⟩, ?_⟩
      · rw [HoldLate_insT, show holdT α {j} κ = s from hs]
        exact hK3 k hk hb
      rw [hr]
      exact ⟨h3, fun x =>
        (congrArg (v.1.2 x + ·) (h4 x)).trans (Nat.add_sub_cancel' (h5 x))⟩
  rw [e]
  refine ((MeasWStmt_holds (Torus d n) d tstep Set.univ ↑S α).1.inter
    (meas d n α 0 S j j).1).inter ?_
  refine .iUnion fun K => .iUnion fun s => .iUnion fun v => ?_
  refine (((meas d n α 0 S j j).2.2.2.2.2 s.1 s.2).inter
    (measurableSet_levelW tstep ∅ j s K v)).inter ((MeasurableSet.const _).inter ?_)
    |>.inter (hQm v)
  exact .iInter fun k => .iInter fun _ => .iInter fun _ => fib s k _

theorem HoldLateStmt_of (least : LeastStmt) (meas : MeasStmt) :
    HoldLateStmt := by
  intro d n lam r p hd hlam hr hp α b₀ j
  have run : ∀ (κ : KEnvV (Torus d n) d) (l0 : List (Torus d n)),
      LegalW tstep Set.univ ∅ α κ l0 → ∀ k,
        let q := levelW tstep κ ∅ j (runListK tstep α κ l0) k
        ∃ l, LegalW tstep Set.univ ∅ α κ l ∧
          runListK tstep α κ l = (HoldLate_add q.1.1 q.2, q.1.2) := fun κ l0 hl k => by
    obtain ⟨l', h⟩ := levelW_legal tstep ∅ κ α j l0 hl k
    exact ⟨l0 ++ l', h⟩
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (coin r) := by
    have e : coin r = coin01 r := by
      unfold coin01
      rw [min_eq_left hr.2, max_eq_right hr.1]
    rw [e]
    infer_instance
  have : IsProbabilityMeasure (lawT d n lam r p) := by
    unfold lawT lawKV
    infer_instance
  set μ := lawT d n lam r p with hμ
  set e0 : Fin d × Bool := (⟨0, hd⟩, true) with he0
  set A : (Torus d n → ℕ) → Set (KEnvV (Torus d n) d) :=
    fun m => HoldLate_cut e0 m ⁻¹' {κ | HoldLate_body α b₀ j m κ} with hA
  set T : (Torus d n → ℕ) → Set (KEnvV (Torus d n) d) := fun m => {κ | κ.1.2 j (m j) = none}
    with hT
  have hcj : ∀ (m : Torus d n → ℕ) (κ : KEnvV (Torus d n) d),
      ManyJumps (insOf (HoldLate_cut e0 m κ)) := fun m κ x N =>
    ⟨max N (m x), le_max_left _ _, by
      simp [insOf, HoldLate_cut, Nat.not_lt.2 (le_max_right N (m x))]⟩
  -- the event may be read on `κ` itself
  have hback : ∀ m, ∀ κ ∈ A m, HoldLate_body α b₀ j m κ := fun m κ h =>
    HoldLate_transfer h (hcj m κ) rfl fun x k hk => by simp [insOf, HoldLate_cut, hk]
  have hAm : ∀ m, MeasurableSet (A m) := fun m =>
    HoldLate_cut_meas e0 m (HoldLate_meas meas α b₀ j m)
  have hsing : MeasurableSet ({none} : Set (Instr d)) := trivial
  have hmis : Measurable fun κ : KEnvV (Torus d n) d => κ.1.2 := measurable_snd.comp measurable_fst
  have hTm : ∀ m, MeasurableSet (T m) := fun m =>
    ((measurable_pi_apply (m j)).comp ((measurable_pi_apply j).comp hmis)) hsing
  have hdis : Pairwise (Function.onFun Disjoint A) := by
    intro m m' hne
    refine Set.disjoint_left.2 fun κ h h' => hne (funext fun x => ?_)
    obtain ⟨-, -, K, ⟨hK1, hK2, hK3⟩, -, h4⟩ := hback m κ h
    obtain ⟨-, -, K', ⟨hK1', hK2', hK3'⟩, -, h4'⟩ := hback m' κ h'
    obtain rfl : K = K' := by
      rcases lt_trichotomy K K' with hlt | heq | hlt
      · exact absurd hK2 (hK3' K hlt hK1)
      · exact heq
      · exact absurd hK2' (hK3 K' hlt hK1')
    exact (h4 x).symm.trans (h4' x)
  have hcov : lateEv α b₀ ∅ j j ≤ᵐ[μ] ⋃ m, A m := by
    filter_upwards [(RunLocalStmt_holds d n).1 lam r p hd hlam hr hp,
      least d n lam r p hd hlam hr hp α {j}, least d n lam r p hd hlam hr hp α ∅]
      with κ hj h0 hF hlate
    obtain ⟨l0, hl0, hs0, he, -⟩ := h0
    obtain ⟨L, -, -, -, hdom, -⟩ := hF
    have hv : κ ∈ visT α {j} j := by
      have := hlate.1
      rwa [insert_empty_eq] at this
    have hex : ∃ K, b₀ ≤ K ∧ j ∈ (relT α ∅ j κ K).2 := hlate.2
    classical
    set K := Nat.find hex with hK
    have hK1 := Nat.find_spec hex
    have hl0' : LegalW tstep Set.univ ∅ α κ l0 := fun k hk =>
      ⟨Set.mem_univ _, lt_of_le_of_lt (by simp [keepsW]) (hl0 k hk).2⟩
    have hbound : ∀ l, LegalW tstep Set.univ ∅ α κ l → l.length ≤ L.length := by
      intro l hl
      rw [Finset.coe_empty] at hdom
      exact (List.subperm_ext_iff.2 fun x _ => hdom l hl x).length_le
    obtain ⟨l1, hl1, hr1⟩ := run κ l0 hl0' K
    rw [← he, ← HoldLate_insT] at hr1
    set v := relT α ∅ j κ K with hvdef
    set R := HoldLate_add v.1.1 v.2 with hR
    have hr1' : runListK tstep α κ l1 = (R, v.1.2) := hr1
    obtain ⟨l2, hl2, hs2⟩ := HoldLate_stop ↑({j} : Finset (Torus d n)) hr1' hl1 _ hbound
    refine Set.mem_iUnion.2 ⟨fun x => v.1.2 x
      + (holdT (HoldLate_part R) {j} (HoldLate_env κ v.1.2 R)).2 x, ?_⟩
    refine HoldLate_transfer ⟨⟨l0, hl0, hs0⟩, hv, K, ⟨hK1.1, hK1.2, fun k hk hb h => ?_⟩,
      ⟨l2, hl2, hs2⟩, fun x => rfl⟩ hj rfl fun x k hk => by simp [insOf, HoldLate_cut, hk]
    exact Nat.find_min hex hk ⟨hb, h⟩
  have hgood : ∀ m, A m ∩ T m ⊆ lateEv α b₀ ∅ j j ∩ occT α ∅ j := by
    rintro m κ ⟨h, hz⟩
    obtain ⟨⟨l0, hl0, hs0⟩, hv, K, ⟨hK1, hK2, -⟩, ⟨l2, hl2, hs2⟩, h4⟩ := hback m κ h
    refine ⟨⟨by rwa [insert_empty_eq], K, hK1, hK2⟩, ?_⟩
    have he : holdT α {j} κ = runListK tstep α κ l0 :=
      (LeastWStmt_holds (Torus d n) d tstep Set.univ _ α κ l0 hl0 hs0).2.1
    have hl0' : LegalW tstep Set.univ ∅ α κ l0 := fun k hk =>
      ⟨Set.mem_univ _, lt_of_le_of_lt (by simp [keepsW]) (hl0 k hk).2⟩
    obtain ⟨l1, hl1, hr1⟩ := run κ l0 hl0' K
    rw [← he, ← HoldLate_insT] at hr1
    set v := relT α ∅ j κ K with hvdef
    set R := HoldLate_add v.1.1 v.2 with hR
    have hr1' : runListK tstep α κ l1 = (R, v.1.2) := hr1
    have h2 : holdT (HoldLate_part R) {j} (HoldLate_env κ v.1.2 R)
        = runListK tstep (HoldLate_part R) (HoldLate_env κ v.1.2 R) l2 :=
      (LeastWStmt_holds (Torus d n) d tstep Set.univ _ _ _ l2 hl2 hs2).2.1
    rw [Finset.coe_singleton] at hl2 hs2
    refine HoldLate_sleep hr1' hl1 (HoldLate_pos _ _ _ (Or.inr hK2)) hl2 hs2 ?_
    rw [← h2, h4 j]
    exact hz
  have hsleep : μ {κ | κ.1.2 j 0 = none} = ENNReal.ofReal (sOf lam) := by
    have e : {κ : KEnvV (Torus d n) d | κ.1.2 j 0 = none}
        = (Set.univ ×ˢ (Function.eval j ⁻¹' (Function.eval 0 ⁻¹' {none}))) ×ˢ Set.univ := by
      ext κ
      simp
    have h1 : MeasurableSet (Function.eval 0 ⁻¹' ({none} : Set (Instr d))) :=
      (measurable_pi_apply 0 : Measurable fun f : ℕ → Instr d => f 0) hsing
    rw [e, hμ]
    unfold lawT lawKV
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one,
      (measurePreserving_eval_infinitePi (fun _ : Torus d n =>
        Measure.infinitePi fun _ : ℕ => instrLaw d lam) j).measure_preimage h1.nullMeasurableSet,
      (measurePreserving_eval_infinitePi (fun _ : ℕ => instrLaw d lam) 0).measure_preimage
        hsing.nullMeasurableSet]
    unfold instrLaw sOf
    simp [Measure.dirac_apply' _ hsing]
  have hfresh : ∀ m, μ (A m ∩ T m) = μ (A m) * ENNReal.ofReal (sOf lam) := by
    intro m
    set g : Ins d n → ℝ≥0∞ := {i | i.1 j 0 = none}.indicator 1 with hg
    have hgs : MeasurableSet {i : Ins d n | i.1 j 0 = none} :=
      ((measurable_pi_apply 0 : Measurable fun f : ℕ → Instr d => f 0).comp
        ((measurable_pi_apply j).comp measurable_fst)) hsing
    have hgm : Measurable g := measurable_one.indicator hgs
    have hdep : ∀ κ κ' : KEnvV (Torus d n) d, κ'.1.1 = κ.1.1 → AgreeBelow m (insOf κ) (insOf κ') →
        κ ∈ A m → κ' ∈ A m := by
      intro κ κ' h1 h2 h
      have e : HoldLate_cut e0 m κ' = HoldLate_cut e0 m κ := by
        refine Prod.ext (Prod.ext h1 (funext fun x => funext fun k => ?_))
          (funext fun x => funext fun k => ?_)
        all_goals
          simp only [HoldLate_cut]
          split_ifs with hk
          · first
              | exact (h2 x k hk).1
              | exact (h2 x k hk).2
          · rfl
      change HoldLate_body α b₀ j m (HoldLate_cut e0 m κ')
      rw [e]
      exact h
    have h := FixedFreshStmt_holds d n lam r p hd hlam hr hp m (A m) (hAm m) hdep g hgm
    have e1 : (fun κ : KEnvV (Torus d n) d => g (shiftK κ m)) = (T m).indicator 1 := by
      funext κ
      simp [hg, hT, shiftK, Set.indicator]
    have e2 : (fun κ : KEnvV (Torus d n) d => g (insOf κ))
        = {κ : KEnvV (Torus d n) d | κ.1.2 j 0 = none}.indicator 1 := by
      funext κ
      simp [hg, insOf, Set.indicator]
    have h0 : MeasurableSet {κ : KEnvV (Torus d n) d | κ.1.2 j 0 = none} :=
      ((measurable_pi_apply 0).comp ((measurable_pi_apply j).comp hmis)) hsing
    rw [← hμ, e1, e2, lintegral_indicator_one (hTm m), lintegral_indicator_one h0, hsleep,
      Measure.restrict_apply (hTm m), Set.inter_comm] at h
    exact h
  have key : ENNReal.ofReal (sOf lam) * μ (lateEv α b₀ ∅ j j)
      ≤ μ (lateEv α b₀ ∅ j j ∩ occT α ∅ j) := by
    calc ENNReal.ofReal (sOf lam) * μ (lateEv α b₀ ∅ j j)
        ≤ ENNReal.ofReal (sOf lam) * ∑' m, μ (A m) :=
          mul_le_mul_right ((measure_mono_ae hcov).trans (measure_iUnion_le _)) _
      _ = ∑' m, μ (A m ∩ T m) := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun m => by rw [hfresh, mul_comm]
      _ = μ (⋃ m, A m ∩ T m) :=
          (measure_iUnion (fun m m' h => (hdis h).mono Set.inter_subset_left Set.inter_subset_left)
            fun m => (hAm m).inter (hTm m)).symm
      _ ≤ μ (lateEv α b₀ ∅ j j ∩ occT α ∅ j) := measure_mono (Set.iUnion_subset hgood)
  have hs0 : 0 ≤ sOf lam := by
    unfold sOf
    positivity
  have h := ENNReal.toReal_mono (measure_ne_top _ _) key
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs0] at h
  exact h

end ArwHighDim.Seeded.Lower
