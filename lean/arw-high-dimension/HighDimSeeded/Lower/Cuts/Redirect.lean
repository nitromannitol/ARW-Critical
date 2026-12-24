/-
Cut of the row `RedirectPiece` (`rel:eq:redirect`, o.294-299) into a restart statement and the
statements which give it.

  `RestartStmt`      the restart: after the `b₀` levels of the release the unused stacks are fresh;
                     `restart_of_cut` gives it from the next three
  `RunMeasStmt`      the fibres of the release, of the continuation and of the tree release are
                     measurable
  `RunLocalStmt`     a.s. every stack has infinitely many jumps; then the release reads only the
                     instructions below its own counts
  `FixedFreshStmt`   what depends only on the sleepers and the instructions below fixed counts is
                     independent of the instructions above them

`restart_of_cut` proves `RestartStmt` from the last three, and `redirectPiece_of_cut` proves
`RedirectPiece` from `RunMeasStmt` and `RestartStmt`. `AbelStmt`, a premise of the row, is not used.

`RunMeasStmt`, `RunLocalStmt` and `FixedFreshStmt` are proved in `Proofs/RunMeas.lean`,
`Proofs/RunLocal.lean` and `Proofs/FixedFresh.lean`.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Pieces2
import ArwDensity.StackProb

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

/-! ## Objects -/

section
variable {d n : ℕ}

/-- An environment with the given instructions and coins. The release does not read sleepers. -/
def envOf (i : Ins d n) : KEnvV (Torus d n) d := ((fun _ => false, i.1), i.2)

/-- The instructions and coins of an environment. -/
def insOf (κ : KEnvV (Torus d n) d) : Ins d n := (κ.1.2, κ.2)

/-- Every stack has jump instructions arbitrarily far. -/
def ManyJumps (i : Ins d n) : Prop := ∀ x N, ∃ k, N ≤ k ∧ i.1 x k ≠ none

/-- The same instructions and coins below the counts `m`. -/
def AgreeBelow (m : Torus d n → ℕ) (i i' : Ins d n) : Prop :=
  ∀ x k, k < m x → i'.1 x k = i.1 x k ∧ i'.2 x k = i.2 x k

/-- The release of `j` from the bits `st`, on unused instructions, through the depth `b`. -/
noncomputable def runI (i : Ins d n) (j : Torus d n) (st : Conf (Torus d n)) (b : ℕ) :
    (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n) :=
  levelW tstep (envOf i) ∅ j (st, fun _ => 0) b

end

/-! ## Statements -/

/-- The strong Markov property of the stacks at the depth `b` of the release: the state and the
pending deliveries after it, and the unused instructions, are independent. -/
def RestartStmt : Prop :=
  ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (j : Torus d n) (st : Conf (Torus d n)) (b : ℕ)
      (f : Conf (Torus d n) → List (Torus d n) → Ins d n → ℝ≥0∞), (∀ c l, Measurable (f c l)) →
      ∫⁻ κ, f (levelW tstep κ ∅ j (st, fun _ => 0) b).1.1
          (levelW tstep κ ∅ j (st, fun _ => 0) b).2
          (shiftK κ (levelW tstep κ ∅ j (st, fun _ => 0) b).1.2) ∂lawT d n lam r p
        = ∫⁻ κ, ∫⁻ κ', f (levelW tstep κ ∅ j (st, fun _ => 0) b).1.1
            (levelW tstep κ ∅ j (st, fun _ => 0) b).2 (insOf κ') ∂lawT d n lam r p
          ∂lawT d n lam r p

/-- The release, the continuation and the tree release take each of their values on a measurable
set. -/
def RunMeasStmt : Prop :=
  ∀ (d n : ℕ) (j : Torus d n) (st : Conf (Torus d n)),
    (∀ b q, MeasurableSet {i : Ins d n | runI i j st b = q}) ∧
    (∀ (pend : List (Torus d n)) k q,
      MeasurableSet {i : Ins d n | contW (envOf i) st pend k = q}) ∧
    ∀ k q, MeasurableSet {t : List (Fin 2) → TreeDatum d | treeLevels t st j k = q}

/-- A.s. every stack has infinitely many jumps, and then the release depends only on the
instructions and coins below the counts which it reaches. -/
def RunLocalStmt : Prop :=
  ∀ (d n : ℕ),
    (∀ lam r p : ℝ, 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
      ∀ᵐ κ ∂lawT d n lam r p, ManyJumps (insOf κ)) ∧
    ∀ (i i' : Ins d n) (j : Torus d n) (st : Conf (Torus d n)) (b : ℕ), ManyJumps i →
      AgreeBelow (runI i j st b).1.2 i i' → runI i' j st b = runI i j st b

/-- Independence below and above fixed counts. The sleepers belong to the lower part. -/
def FixedFreshStmt : Prop :=
  ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (m : Torus d n → ℕ) (A : Set (KEnvV (Torus d n) d)), MeasurableSet A →
      (∀ κ κ' : KEnvV (Torus d n) d, κ'.1.1 = κ.1.1 → AgreeBelow m (insOf κ) (insOf κ') →
        κ ∈ A → κ' ∈ A) →
      ∀ g : Ins d n → ℝ≥0∞, Measurable g →
        ∫⁻ κ in A, g (shiftK κ m) ∂lawT d n lam r p
          = lawT d n lam r p A * ∫⁻ κ, g (insOf κ) ∂lawT d n lam r p

/-! ## Deterministic facts used by the assembly -/

section Det

variable {d n : ℕ}

/-- `κ'` carries the instructions and coins of `κ` above the counts `m`. -/
private def Shf (κ κ' : KEnvV (Torus d n) d) (m : Torus d n → ℕ) : Prop :=
  (∀ x k, κ'.1.2 x k = κ.1.2 x (m x + k)) ∧ ∀ x k, κ'.2 x k = κ.2 x (m x + k)

private def lift (m : Torus d n → ℕ) (q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n)) :
    (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n) :=
  ((q.1.1, m + q.1.2), q.2)

private lemma shf_envOf (κ : KEnvV (Torus d n) d) (m : Torus d n → ℕ) :
    Shf κ (envOf (shiftK κ m)) m :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

private lemma lift_zero (q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n)) :
    lift 0 q = q := by
  unfold lift
  rw [zero_add]

private lemma emit_lift {κ κ' : KEnvV (Torus d n) d} {m : Torus d n → ℕ} (h : Shf κ κ' m)
    (y : Torus d n) : Function.Semiconj (lift m) (emitW tstep κ' y) (emitW tstep κ y) := by
  rintro ⟨⟨c, k⟩, l⟩
  have hu : Function.update (m + k) y ((m + k) y + 1) = m + Function.update k y (k y + 1) := by
    funext x
    by_cases hx : x = y
    · subst hx
      simp [Nat.add_assoc]
    · simp [Function.update_of_ne hx]
  unfold emitW lift
  dsimp only
  rw [hu, Pi.add_apply, h.1 y (k y), h.2 y (k y)]
  cases κ.1.2 y (m y + k y) <;> rfl

private lemma local_lift {κ κ' : KEnvV (Torus d n) d} {m : Torus d n → ℕ} (h : Shf κ κ' m)
    (y : Torus d n) (c : Conf (Torus d n)) (k : Torus d n → ℕ) :
    localW tstep κ ∅ y (c, m + k) = lift m (localW tstep κ' ∅ y (c, k)) := by
  classical
  have it : ∀ t, (emitW tstep κ y)^[t] ((c, m + k), [])
      = lift m ((emitW tstep κ' y)^[t] ((c, k), [])) :=
    fun t => (((emit_lift h y).iterate_right t) ((c, k), [])).symm
  have hiff : ∀ t,
      (actives (((emitW tstep κ y)^[t] ((c, m + k), [])).1.1 y) ≤ keepsW ∅ y) ↔
      (actives (((emitW tstep κ' y)^[t] ((c, k), [])).1.1 y) ≤ keepsW ∅ y) := by
    intro t
    rw [it t]
    exact Iff.rfl
  unfold localW
  by_cases hx : ∃ t, actives (((emitW tstep κ' y)^[t] ((c, k), [])).1.1 y) ≤ keepsW ∅ y
  · have hx' : ∃ t, actives (((emitW tstep κ y)^[t] ((c, m + k), [])).1.1 y) ≤ keepsW ∅ y :=
      (exists_congr hiff).2 hx
    rw [dite_eq_left hx, dite_eq_left hx', it]
    congr 2
    exact Nat.find_congr' (hiff _)
  · have hx' : ¬∃ t, actives (((emitW tstep κ y)^[t] ((c, m + k), [])).1.1 y) ≤ keepsW ∅ y :=
      fun h' => hx ((exists_congr hiff).1 h')
    rw [dite_eq_right hx, dite_eq_right hx']
    rfl

private lemma deliver_lift {κ κ' : KEnvV (Torus d n) d} {m : Torus d n → ℕ} (h : Shf κ κ' m)
    (q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n)) (y : Torus d n) :
    deliverW tstep κ ∅ (lift m q) y = lift m (deliverW tstep κ' ∅ q y) := by
  unfold deliverW
  dsimp only [lift]
  rw [local_lift h]
  rfl

private lemma fold_lift {κ κ' : KEnvV (Torus d n) d} {m : Torus d n → ℕ} (h : Shf κ κ' m)
    (l : List (Torus d n)) (q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n)) :
    l.foldl (deliverW tstep κ ∅) (lift m q) = lift m (l.foldl (deliverW tstep κ' ∅) q) := by
  induction l generalizing q with
  | nil => rfl
  | cons y l ih =>
    simp only [List.foldl_cons]
    rw [deliver_lift h, ih]

private lemma level_lift {κ κ' : KEnvV (Torus d n) d} {m : Torus d n → ℕ} (h : Shf κ κ' m)
    (j : Torus d n) (c : Conf (Torus d n)) (b : ℕ) :
    levelW tstep κ ∅ j (c, m) b = lift m (levelW tstep κ' ∅ j (c, fun _ => 0) b) := by
  induction b with
  | zero =>
    have := local_lift h j c (fun _ => 0)
    rwa [show m + (fun _ => 0) = m from add_zero m] at this
  | succ b ih =>
    simp only [levelW, ih]
    exact fold_lift h _ ((levelW tstep κ' ∅ j (c, fun _ => 0) b).1, [])

/-- After the depth `b` the release is the continuation on the unused instructions. -/
private lemma level_cont (κ : KEnvV (Torus d n) d) (j : Torus d n) (c : Conf (Torus d n))
    (b i : ℕ) :
    let q := levelW tstep κ ∅ j (c, fun _ => 0) b
    levelW tstep κ ∅ j (c, fun _ => 0) (b + i)
      = lift q.1.2 (contW (envOf (shiftK κ q.1.2)) q.1.1 q.2 i) := by
  intro q
  induction i with
  | zero =>
    change q = ((q.1.1, q.1.2 + fun _ => 0), q.2)
    rw [show q.1.2 + (fun _ => 0) = q.1.2 from add_zero _]
  | succ i ih =>
    rw [← add_assoc]
    simp only [levelW, contW]
    rw [ih]
    exact fold_lift (shf_envOf κ q.1.2) _
      ((contW (envOf (shiftK κ q.1.2)) q.1.1 q.2 i).1, [])

private lemma shf_insOf (κ : KEnvV (Torus d n) d) : Shf κ (envOf (insOf κ)) 0 :=
  ⟨fun x k => by simp [envOf, insOf], fun x k => by simp [envOf, insOf]⟩

private lemma run_ins (κ : KEnvV (Torus d n) d) (j : Torus d n) (st : Conf (Torus d n)) (b : ℕ) :
    runI (insOf κ) j st b = levelW tstep κ ∅ j (st, fun _ => 0) b := by
  have h := level_lift (shf_insOf κ) j st b
  rw [lift_zero] at h
  exact h.symm

private lemma cont_ins (κ : KEnvV (Torus d n) d) (st : Conf (Torus d n))
    (pend : List (Torus d n)) (k : ℕ) : contW (envOf (insOf κ)) st pend k = contW κ st pend k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [contW]
    rw [ih]
    have h := fold_lift (shf_insOf κ) (contW κ st pend k).2 ((contW κ st pend k).1, [])
    rw [lift_zero, lift_zero] at h
    exact h.symm

/-! ### The held state -/

private lemma actives_arrive_pos (o : Option ℕ) : 0 < actives (arrive o) := by
  cases o <;> simp [arrive, actives]

/-- A held particle stays: a legal toppling leaves an active particle at `j`. -/
private lemma held_step (κ : KEnvV (Torus d n) d) (j a : Torus d n)
    (s : (Torus d n → Option ℕ) × (Torus d n → ℕ))
    (ha : keepsW ({j} : Set (Torus d n)) a < actives (s.1 a)) (hj : 0 < actives (s.1 j)) :
    0 < actives ((toppleK tstep κ s a).1 j) := by
  unfold toppleK useK
  dsimp only
  cases hI : κ.1.2 a (s.2 a) with
  | none =>
    dsimp only
    by_cases h : j = a
    · subst h
      rw [Function.update_self]
      have h2 : 1 < actives (s.1 j) := by simpa [keepsW] using ha
      revert h2
      rcases s.1 j with _ | (_ | _ | k) <;> simp [actives, sleepTry]
    · rwa [Function.update_of_ne h]
  | some e =>
    dsimp only
    have h1 : 0 < actives (Function.update s.1 a (some (actives (s.1 a) - 1)) j) := by
      by_cases h : j = a
      · subst h
        rw [Function.update_self]
        have h2 : 1 < actives (s.1 j) := by simpa [keepsW] using ha
        change 0 < actives (s.1 j) - 1
        omega
      · rwa [Function.update_of_ne h]
    split
    · by_cases h : j = tstep a e
      · subst h
        rw [Function.update_self]
        exact actives_arrive_pos _
      · rwa [Function.update_of_ne h]
    · exact h1

/-- The bits before a release: the particle held at `j`, every other site empty or asleep. -/
private def Held (c : Conf (Torus d n)) (j : Torus d n) : Prop :=
  c j = some 1 ∧ ∀ x, x ≠ j → c x = some 0 ∨ c x = none

private lemma held_of_list (α : Torus d n →₀ ℕ) (κ : KEnvV (Torus d n) d) (j : Torus d n)
    (l : List (Torus d n)) (hl : LegalW tstep Set.univ {j} α κ l)
    (hs : StableW tstep Set.univ {j} α κ l)
    (hv : ∃ k ≤ l.length, 0 < actives ((runListK tstep α κ (l.take k)).1 j)) :
    Held (runListK tstep α κ l).1 j := by
  obtain ⟨k, hk, hpos⟩ := hv
  have hstay : ∀ m, k ≤ m → m ≤ l.length →
      0 < actives ((runListK tstep α κ (l.take m)).1 j) := by
    intro m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact fun _ => hpos
    | succ m _ ih =>
      intro hm
      have hm' : m < l.length := hm
      have hrun : runListK tstep α κ (l.take (m + 1))
          = toppleK tstep κ (runListK tstep α κ (l.take m)) l[m] := by
        rw [List.take_succ_eq_append_getElem hm']
        unfold runListK
        rw [List.foldl_append]
        rfl
      rw [hrun]
      exact held_step κ j _ _ (hl m hm').2 (ih hm'.le)
  have hend := hstay l.length hk le_rfl
  rw [List.take_length] at hend
  refine ⟨?_, fun x hx => ?_⟩
  · have h1 : actives ((runListK tstep α κ l).1 j) ≤ 1 := by
      simpa [keepsW] using hs j trivial
    revert hend h1
    rcases (runListK tstep α κ l).1 j with _ | (_ | _ | k) <;> simp [actives]
  · have h0 : actives ((runListK tstep α κ l).1 x) = 0 := by
      have := hs x trivial
      simpa [keepsW, hx] using this
    revert h0
    rcases (runListK tstep α κ l).1 x with _ | (_ | k) <;> simp [actives]

/-! ### The bits of the tree release -/

private def Bits (c : Conf (Torus d n)) : Prop := ∀ x, c x = some 0 ∨ c x = none

private lemma bits_fold (t : List (Fin 2) → TreeDatum d) (l : List (Torus d n × List (Fin 2)))
    (q : Conf (Torus d n) × List (Torus d n × List (Fin 2))) (h : Bits q.1) :
    Bits (l.foldl (treeDeliver t) q).1 := by
  induction l generalizing q with
  | nil => exact h
  | cons v l ih =>
    refine ih _ fun x => ?_
    change Function.update q.1 v.1 (if (t v.2).1 then none else some 0) x = some 0 ∨
      Function.update q.1 v.1 (if (t v.2).1 then none else some 0) x = none
    by_cases hx : x = v.1
    · subst hx
      rw [Function.update_self]
      split <;> simp
    · rw [Function.update_of_ne hx]
      exact h x

private lemma bits_tree (t : List (Fin 2) → TreeDatum d) (c : Conf (Torus d n)) (j : Torus d n)
    (hc : Held c j) (k : ℕ) : Bits (treeLevels t c j k).1 := by
  cases k with
  | zero =>
    intro x
    change Function.update c j (if (t []).1 then none else some 0) x = some 0 ∨
      Function.update c j (if (t []).1 then none else some 0) x = none
    by_cases hx : x = j
    · subst hx
      rw [Function.update_self]
      split <;> simp
    · rw [Function.update_of_ne hx]
      exact hc.2 x hx
  | succ k =>
    have ih : Bits (treeLevels t c j k).1 := by
      induction k with
      | zero =>
        intro x
        change Function.update c j (if (t []).1 then none else some 0) x = some 0 ∨
          Function.update c j (if (t []).1 then none else some 0) x = none
        by_cases hx : x = j
        · subst hx
          rw [Function.update_self]
          split <;> simp
        · rw [Function.update_of_ne hx]
          exact hc.2 x hx
      | succ k ih => exact bits_fold t _ _ ih
    exact bits_fold t _ _ ih

end Det

/-! ## Probability laws -/

private lemma prob_coin {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (coin x) := by
  have : coin x = coin01 x := by
    unfold coin01
    rw [min_eq_left hx.2, max_eq_right hx.1]
  rw [this]
  infer_instance

private lemma prob_lawT {d n : ℕ} {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (lawT d n lam r p) := by
  have := prob_coin hr
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  unfold lawT lawKV
  infer_instance

private lemma prob_treeLaw {d : ℕ} {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    IsProbabilityMeasure (treeLaw d lam p) := by
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
    unfold sOf
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith
  have := prob_coin hs
  have : IsProbabilityMeasure
      (((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e) := by
    constructor
    simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, measure_univ,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, mul_one, smul_eq_mul]
    rw [mul_comm d 2]
    refine ENNReal.inv_mul_cancel ?_ (ENNReal.natCast_ne_top _)
    exact_mod_cast (by omega : 2 * d ≠ 0)
  unfold treeLaw
  infer_instance

/-! ## Measurability of the shifts -/

private lemma measurable_insOf {d n : ℕ} :
    Measurable (insOf : KEnvV (Torus d n) d → Ins d n) :=
  (measurable_snd.comp measurable_fst).prodMk measurable_snd

private lemma measurable_shiftI {d n : ℕ} (m : Torus d n → ℕ) :
    Measurable fun i : Ins d n => shiftK (envOf i) m := by
  refine Measurable.prodMk ?_ ?_
  · refine Measurable.of_eval fun x => Measurable.of_eval fun k => ?_
    exact (measurable_pi_apply (m x + k)).comp ((measurable_pi_apply x).comp measurable_fst)
  · refine Measurable.of_eval fun x => Measurable.of_eval fun k => ?_
    exact (measurable_pi_apply (m x + k)).comp ((measurable_pi_apply x).comp measurable_snd)

private lemma measurable_shiftK {d n : ℕ} (m : Torus d n → ℕ) :
    Measurable fun κ : KEnvV (Torus d n) d => shiftK κ m :=
  (measurable_shiftI m).comp measurable_insOf

/-! ## The restart -/

/-- The instructions below `m`, and jumps with kept coins above. -/
def cutI {d n : ℕ} (e : Fin d × Bool) (m : Torus d n → ℕ) (i : Ins d n) : Ins d n :=
  (fun x k => if k < m x then i.1 x k else some e, fun x k => if k < m x then i.2 x k else true)

lemma measurable_cutI {d n : ℕ} (e : Fin d × Bool) (m : Torus d n → ℕ) :
    Measurable (cutI e m : Ins d n → Ins d n) := by
  refine Measurable.prodMk ?_ ?_
  · refine Measurable.of_eval fun x => Measurable.of_eval fun k => ?_
    by_cases h : k < m x
    · simp only [h, ite_true]
      exact (measurable_pi_apply k).comp ((measurable_pi_apply x).comp measurable_fst)
    · simp only [h, ite_false]
      exact measurable_const
  · refine Measurable.of_eval fun x => Measurable.of_eval fun k => ?_
    by_cases h : k < m x
    · simp only [h, ite_true]
      exact (measurable_pi_apply k).comp ((measurable_pi_apply x).comp measurable_snd)
    · simp only [h, ite_false]
      exact measurable_const

theorem restart_of_cut (run : RunMeasStmt) (loc : RunLocalStmt) (fix : FixedFreshStmt) :
    RestartStmt := by
  intro d n lam r p hd hlam hr hp j st b f hf
  set μ := lawT d n lam r p with hμ
  set Q : KEnvV (Torus d n) d → (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n) :=
    fun κ => levelW tstep κ ∅ j (st, fun _ => 0) b with hQ
  change ∫⁻ κ, f (Q κ).1.1 (Q κ).2 (shiftK κ (Q κ).1.2) ∂μ
    = ∫⁻ κ, ∫⁻ κ', f (Q κ).1.1 (Q κ).2 (insOf κ') ∂μ ∂μ
  set A : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n) → Set (KEnvV (Torus d n) d) :=
    fun q => {κ | Q κ = q} with hA
  have hAm : ∀ q, MeasurableSet (A q) := by
    intro q
    have : A q = insOf ⁻¹' {i : Ins d n | runI i j st b = q} := by
      ext κ
      simp only [hA, hQ, Set.mem_ofPred_eq, Set.mem_preimage, run_ins]
    rw [this]
    exact measurable_insOf ((run d n j st).1 b q)
  have split : ∀ F : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n) →
      KEnvV (Torus d n) d → ℝ≥0∞, (∀ q, Measurable (F q)) →
      ∫⁻ κ, F (Q κ) κ ∂μ = ∑' q, ∫⁻ κ in A q, F q κ ∂μ := by
    intro F hF
    have h1 : ∀ κ, F (Q κ) κ = ∑' q, (A q).indicator (F q) κ := by
      intro κ
      rw [tsum_eq_single (Q κ)]
      · exact (Set.indicator_of_mem (show κ ∈ A (Q κ) from rfl) _).symm
      · intro q hq
        exact Set.indicator_of_notMem (show κ ∉ A q from fun h => hq h.symm) (F q)
    rw [lintegral_congr h1, lintegral_tsum fun q => ((hF q).indicator (hAm q)).aemeasurable]
    exact tsum_congr fun q => lintegral_indicator (hAm q) _
  have hL := split (fun q κ => f q.1.1 q.2 (shiftK κ q.1.2))
    fun q => (hf _ _).comp (measurable_shiftK _)
  have hR := split (fun q _ => ∫⁻ κ', f q.1.1 q.2 (insOf κ') ∂μ) fun _ => measurable_const
  rw [hL, hR]
  refine tsum_congr fun q => ?_
  rw [setLIntegral_const, mul_comm]
  have e : Fin d × Bool := (⟨0, hd⟩, true)
  set D : Set (KEnvV (Torus d n) d) :=
    {κ | runI (cutI e q.1.2 (insOf κ)) j st b = q} with hD
  have hDm : MeasurableSet D :=
    (measurable_cutI e q.1.2).comp measurable_insOf ((run d n j st).1 b q)
  have hgood := (loc d n).1 lam r p hd hlam hr hp
  have hAD : A q =ᵐ[μ] D := by
    refine Filter.eventuallyEqSet_iff.2 (hgood.mono fun κ hκ => ?_)
    have hcut : ManyJumps (cutI e q.1.2 (insOf κ)) := by
      intro x N
      refine ⟨max N (q.1.2 x), le_max_left _ _, ?_⟩
      simp [cutI]
    change Q κ = q ↔ runI (cutI e q.1.2 (insOf κ)) j st b = q
    have hQκ : Q κ = runI (insOf κ) j st b := (run_ins κ j st b).symm
    constructor
    · intro h
      have h' : runI (insOf κ) j st b = q := hQκ ▸ h
      rw [← h']
      refine (loc d n).2 _ _ j st b hκ fun x k hk => ?_
      rw [h'] at hk ⊢
      simp [cutI, hk]
    · intro h
      rw [hQκ, ← h]
      refine (loc d n).2 _ _ j st b hcut fun x k hk => ?_
      rw [h] at hk
      simp [cutI, hk]
  rw [setLIntegral_congr hAD, measure_congr hAD]
  refine fix d n lam r p hd hlam hr hp q.1.2 D hDm ?_ _ (hf _ _)
  intro κ κ' _ hag h
  have : cutI e q.1.2 (insOf κ') = cutI e q.1.2 (insOf κ) := by
    refine Prod.ext (funext fun x => funext fun k => ?_) (funext fun x => funext fun k => ?_)
    · by_cases hk : k < q.1.2 x
      · simp only [cutI, hk, ite_true]
        exact (hag x k hk).1
      · simp only [cutI, hk, ite_false]
    · by_cases hk : k < q.1.2 x
      · simp only [cutI, hk, ite_true]
        exact (hag x k hk).2
      · simp only [cutI, hk, ite_false]
  change runI (cutI e q.1.2 (insOf κ')) j st b = q
  rw [this]
  exact h

/-! ## The redirect -/

/-- The unused instructions on which `j` receives a delivery after the pending list `l`. -/
private def lateI {d n : ℕ} (j : Torus d n) (c : Conf (Torus d n)) (l : List (Torus d n)) :
    Set (Ins d n) :=
  {i | ∃ k, j ∈ (contW (envOf i) c l k).2}

/-- The unused instructions on which the bit at `j` is in `X` at the depth `b` and `j` receives a
later delivery. -/
private def aftI {d n : ℕ} (j : Torus d n) (c : Conf (Torus d n)) (b : ℕ) (X : Set (Option ℕ)) :
    Set (Ins d n) :=
  {i | (runI i j c b).1.1 j ∈ X ∧
    shiftK (envOf i) (runI i j c b).1.2 ∈ lateI j (runI i j c b).1.1 (runI i j c b).2}

private lemma measurable_lateI (run : RunMeasStmt) {d n : ℕ} (j : Torus d n)
    (c : Conf (Torus d n)) (l : List (Torus d n)) : MeasurableSet (lateI j c l) := by
  have : lateI j c l = ⋃ k, ⋃ q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n),
      ⋃ _ : j ∈ q.2, {i : Ins d n | contW (envOf i) c l k = q} := by
    ext i
    simp only [lateI, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, _, hk, rfl⟩
    · rintro ⟨k, q, hq, rfl⟩
      exact ⟨k, hq⟩
  rw [this]
  exact .iUnion fun k => .iUnion fun q => .iUnion fun _ => (run d n j c).2.1 l k q

private lemma measurable_aftI (run : RunMeasStmt) {d n : ℕ} (j : Torus d n)
    (c : Conf (Torus d n)) (b : ℕ) (X : Set (Option ℕ)) : MeasurableSet (aftI j c b X) := by
  have : aftI j c b X = ⋃ q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n),
      ⋃ _ : q.1.1 j ∈ X, {i : Ins d n | runI i j c b = q} ∩
        (fun i : Ins d n => shiftK (envOf i) q.1.2) ⁻¹' lateI j q.1.1 q.2 := by
    ext i
    simp only [aftI, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨_, h1, rfl, h2⟩
    · rintro ⟨q, h1, rfl, h2⟩
      exact ⟨h1, h2⟩
  rw [this]
  exact .iUnion fun q => .iUnion fun _ => ((run d n j c).1 b q).inter
    (measurable_shiftI _ (measurable_lateI run j _ _))

theorem redirectPiece_of_cut (run : RunMeasStmt) (restart : RestartStmt) : RedirectPiece := by
  classical
  intro tree read least _abel fresh meas lam hlam b₀ hb p₀ hp₀
  obtain ⟨C, d₀, hT⟩ := tree lam hlam b₀ hb p₀ hp₀
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by positivity)]
    linarith
  set δ := min (sOf lam) (1 - sOf lam) with hδ
  have hδ0 : 0 < δ := lt_min hs0 (by linarith)
  refine ⟨max C 0, max (max d₀ 1) ⌈1 / δ⌉₊, fun d hd => ?_⟩
  have hd1 : 0 < d := lt_of_lt_of_le one_pos
    ((le_max_right d₀ 1).trans ((le_max_left _ _).trans hd))
  obtain ⟨n₀, hn₀⟩ := hT d ((le_max_left d₀ 1).trans ((le_max_left _ _).trans hd))
  refine ⟨n₀, fun n hn z p hz hp α j => ?_⟩
  intro r
  have hτ : 0 ≤ tauOf d := by
    unfold tauOf
    positivity
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
    have hdδ : 1 / δ ≤ (d : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hd)
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd1
    have h1 : 1 / (d : ℝ) ≤ δ := by
      rw [div_le_iff₀ hd']
      rw [div_le_iff₀ hδ0] at hdδ
      linarith [mul_comm δ (d : ℝ)]
    have h2 : |z * tauOf d| ≤ δ := by
      rw [abs_mul, abs_of_nonneg hτ]
      refine (mul_le_mul_of_nonneg_right hz hτ).trans (le_trans (le_of_eq ?_) h1)
      unfold tauOf
      field_simp
    have h3 := abs_le.1 h2
    have h4 : δ ≤ sOf lam := min_le_left _ _
    have h5 : δ ≤ 1 - sOf lam := min_le_right _ _
    change sOf lam + z * tauOf d ∈ Set.Icc (0 : ℝ) 1
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hp' : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.le.trans hp.1, hp.2⟩
  have := prob_lawT (n := n) (p := p) hd1 hlam hr
  have := prob_treeLaw (p := p) hd1 hlam
  set μ := lawT d n lam r p with hμ
  set K : ℝ := max C 0 * tauOf d with hK
  have hK0 : 0 ≤ K := mul_nonneg (le_max_right _ _) hτ
  set L := lateEv α b₀ ∅ j j with hL
  set O := occHat α b₀ ∅ j j with hO
  have hLm : MeasurableSet L := (meas d n α b₀ ∅ j j).2.2.2.2.1
  have hOm : MeasurableSet O := (meas d n α b₀ ∅ j j).2.2.1
  -- the integral over the tree
  set Φ : Set (Option ℕ) → Conf (Torus d n) → ℝ≥0∞ := fun X c =>
    ∫⁻ t, (if (treeLevels t c j b₀).1 j ∈ X then
        ENNReal.ofReal (hitProb lam r p j (treeLevels t c j b₀).1
          ((treeLevels t c j b₀).2.map Prod.fst)) else 0) ∂treeLaw d lam p with hΦ
  have hsurg : ∀ c : Conf (Torus d n), Held c j →
      Φ {some 0}ᶜ c ≤ ENNReal.ofReal K * Φ {some 0} c := by
    intro c hc
    set h : (List (Fin 2) → TreeDatum d) → ℝ := fun t =>
      hitProb lam r p j (treeLevels t c j b₀).1 ((treeLevels t c j b₀).2.map Prod.fst) with hh
    have h01 : ∀ t, 0 ≤ h t ∧ h t ≤ 1 := fun t => ⟨measureReal_nonneg, measureReal_le_one⟩
    have hmeas : ∀ Y : Set (Conf (Torus d n) × List (Torus d n × List (Fin 2))),
        MeasurableSet {t : List (Fin 2) → TreeDatum d | treeLevels t c j b₀ ∈ Y} := by
      intro Y
      have : {t : List (Fin 2) → TreeDatum d | treeLevels t c j b₀ ∈ Y}
          = ⋃ q ∈ Y, {t | treeLevels t c j b₀ = q} := by
        ext t
        simp
      rw [this]
      exact .biUnion (Set.to_countable _) fun q _ => (run d n j c).2.2 b₀ q
    have hhm : Measurable h := fun s _ => hmeas {q | hitProb lam r p j q.1 (q.2.map Prod.fst) ∈ s}
    have hint : Integrable h (treeLaw d lam p) :=
      Integrable.of_bound hhm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (h01 t).1]
        exact (h01 t).2)
    have hΦset : ∀ (X : Set (Option ℕ)) (y : Option ℕ),
        (∀ t, (treeLevels t c j b₀).1 j ∈ X ↔ (treeLevels t c j b₀).1 j = y) →
        Φ X c = ENNReal.ofReal
          (∫ t in {t | (treeLevels t c j b₀).1 j = y}, h t ∂treeLaw d lam p) := by
      intro X y hXy
      have hSm : MeasurableSet {t : List (Fin 2) → TreeDatum d | (treeLevels t c j b₀).1 j = y} :=
        hmeas {q | q.1 j = y}
      rw [ofReal_integral_eq_lintegral_ofReal hint.restrict
        (Filter.Eventually.of_forall fun t => (h01 t).1), ← lintegral_indicator hSm]
      refine lintegral_congr fun t => ?_
      by_cases ht : (treeLevels t c j b₀).1 j = y
      · rw [ite_eq_left ((hXy t).2 ht),
          Set.indicator_of_mem (show t ∈ {t | (treeLevels t c j b₀).1 j = y} from ht)]
      · rw [ite_eq_right (mt (hXy t).1 ht),
          Set.indicator_of_notMem (show t ∉ {t | (treeLevels t c j b₀).1 j = y} from ht)]
    have h1 := hΦset {some 0}ᶜ none fun t => by
      rcases bits_tree t c j hc b₀ j with h | h <;> simp [h]
    have h2 := hΦset {some 0} (some 0) fun t => Set.mem_singleton_iff
    have h3 := hn₀ n hn z p hz hp c j hc.1 hc.2
    have h4 : ∫ t in {t | (treeLevels t c j b₀).1 j = none}, h t ∂treeLaw d lam p
        ≤ C * tauOf d *
          ∫ t in {t | (treeLevels t c j b₀).1 j = some 0}, h t ∂treeLaw d lam p := h3
    rw [h1, h2, ← ENNReal.ofReal_mul hK0]
    refine ENNReal.ofReal_le_ofReal (h4.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ)
      (integral_nonneg fun t => (h01 t).1)
  -- the law of what follows the release from the held state `c`
  have hafter : ∀ (X : Set (Option ℕ)) (c : Conf (Torus d n)), Held c j →
      ∫⁻ κ, (aftI j c b₀ X).indicator 1 (insOf κ) ∂μ = Φ X c := by
    intro X c hc
    set g : Conf (Torus d n) → List (Torus d n) → Ins d n → ℝ≥0∞ := fun c' l i =>
      if c' j ∈ X then (lateI j c' l).indicator 1 i else 0 with hg
    have hgm : ∀ c' l, Measurable (g c' l) := by
      intro c' l
      by_cases h : c' j ∈ X
      · simp only [hg, h, ite_true]
        exact measurable_one.indicator (measurable_lateI run j c' l)
      · simp only [hg, h, ite_false]
        exact measurable_const
    have h1 : ∀ κ : KEnvV (Torus d n) d, (aftI j c b₀ X).indicator 1 (insOf κ)
        = g (levelW tstep κ ∅ j (c, fun _ => 0) b₀).1.1
            (levelW tstep κ ∅ j (c, fun _ => 0) b₀).2
            (shiftK κ (levelW tstep κ ∅ j (c, fun _ => 0) b₀).1.2) := by
      intro κ
      have hs : ∀ m, shiftK (envOf (insOf κ)) m = shiftK κ m := fun _ => rfl
      simp only [hg, Set.indicator_apply, aftI, Set.mem_ofPred_eq, run_ins, hs, Pi.one_apply,
        ite_and]
    rw [lintegral_congr h1, hμ, restart d n lam r p hd1 hlam hr hp' j c b₀ g hgm]
    have h2 : ∀ (c' : Conf (Torus d n)) (l : List (Torus d n)),
        ∫⁻ κ', g c' l (insOf κ') ∂μ
          = if c' j ∈ X then ENNReal.ofReal (hitProb lam r p j c' l) else 0 := by
      intro c' l
      by_cases h : c' j ∈ X
      · simp only [hg, h, ite_true]
        have h3 : ∀ κ' : KEnvV (Torus d n) d,
            (lateI j c' l).indicator (1 : Ins d n → ℝ≥0∞) (insOf κ')
              = {κ : KEnvV (Torus d n) d | ∃ k, j ∈ (contW κ c' l k).2}.indicator 1 κ' := by
          intro κ'
          simp only [Set.indicator_apply, lateI, Set.mem_ofPred_eq, cont_ins, Pi.one_apply]
        have hSm : MeasurableSet
            {κ : KEnvV (Torus d n) d | ∃ k, j ∈ (contW κ c' l k).2} := by
          have : {κ : KEnvV (Torus d n) d | ∃ k, j ∈ (contW κ c' l k).2}
              = insOf ⁻¹' lateI j c' l := by
            ext κ
            simp only [lateI, Set.mem_ofPred_eq, Set.mem_preimage, cont_ins]
          rw [this]
          exact measurable_insOf (measurable_lateI run j c' l)
        rw [lintegral_congr h3, lintegral_indicator_one hSm]
        unfold hitProb
        rw [ofReal_measureReal]
      · simp only [hg, h, ite_false, lintegral_zero]
    simp only [← hμ, h2]
    exact read d n lam r p hd1 hlam hr hp' c j hc.1 hc.2 b₀
      (fun st pend => if st j ∈ X then ENNReal.ofReal (hitProb lam r p j st pend) else 0)
  -- the weak stabilization
  set vis : KEnvV (Torus d n) d → Torus d n → Bool := fun κ x => decide (κ ∈ visT α {j} x)
    with hvis
  set F : Set (Option ℕ) → Conf (Torus d n) → (Torus d n → Bool) → Ins d n → ℝ≥0∞ :=
    fun X c v i => if v j then (aftI j c b₀ X).indicator 1 i else 0 with hF
  have hFm : ∀ X c v, Measurable fun i => F X c v i := by
    intro X c v
    cases h : v j
    · simp only [hF, h, Bool.false_eq_true, ite_false]
      exact measurable_const
    · simp only [hF, h, ite_true]
      exact measurable_one.indicator (measurable_aftI run j c b₀ X)
  set G : Set (Option ℕ) → KEnvV (Torus d n) d → ℝ≥0∞ := fun X κ =>
    F X (holdT α {j} κ).1 (vis κ) (shiftK κ (holdT α {j} κ).2) with hG
  set H : Set (Option ℕ) → KEnvV (Torus d n) d → ℝ≥0∞ := fun X κ =>
    if vis κ j then Φ X (holdT α {j} κ).1 else 0 with hH
  have hheld : ∀ᵐ κ ∂μ, vis κ j = true → Held (holdT α {j} κ).1 j := by
    refine (least d n lam r p hd1 hlam hr hp' α {j}).mono fun κ hκ hv => ?_
    obtain ⟨l, hl, hs, heq, _, _, hmem⟩ := hκ
    rw [Finset.coe_singleton] at hl hs
    have hv' : κ ∈ visT α {j} j := of_decide_eq_true hv
    rw [heq]
    exact held_of_list α κ j l hl hs ((hmem j).1 hv')
  have hGH : ∀ X, ∫⁻ κ, G X κ ∂μ = ∫⁻ κ, H X κ ∂μ := by
    intro X
    have h1 := fresh d n lam r p hd1 hlam hr hp' α {j} (F X) (hFm X) vis
      (fun κ x => decide_eq_true_iff)
    refine h1.trans (lintegral_congr_ae (hheld.mono fun κ hκ => ?_))
    change ∫⁻ κ', F X (holdT α {j} κ).1 (vis κ) (insOf κ') ∂μ = H X κ
    cases hv : vis κ j
    · simp only [hF, hH, hv, Bool.false_eq_true, ite_false, lintegral_zero]
    · simp only [hF, hH, hv, ite_true]
      exact hafter X _ (hκ hv)
  -- the two events
  have hev : ∀ κ : KEnvV (Torus d n) d,
      L.indicator 1 κ * O.indicator 1 κ = G {some 0}ᶜ κ ∧
      L.indicator 1 κ * Oᶜ.indicator 1 κ = G {some 0} κ := by
    intro κ
    set m := (holdT α {j} κ).2 with hm
    set c := (holdT α {j} κ).1 with hc
    set κ₁ := envOf (shiftK κ m) with hκ₁
    set q := levelW tstep κ₁ ∅ j (c, fun _ => 0) b₀ with hq
    have hrun : runI (shiftK κ m) j c b₀ = q := rfl
    have hrel : ∀ k, relT α ∅ j κ k
        = lift m (levelW tstep κ₁ ∅ j (c, fun _ => 0) k) := by
      intro k
      unfold relT
      rw [Finset.coe_empty, show insert j (∅ : Finset (Torus d n)) = {j} from rfl]
      exact level_lift (shf_envOf κ m) j c k
    have hocc : κ ∈ O ↔ q.1.1 j ≠ some 0 := by
      change occW (relT α ∅ j κ b₀).1.1 j = true ↔ _
      rw [hrel]
      exact decide_eq_true_iff
    have hlate : κ ∈ L ↔ vis κ j = true ∧
        shiftK (envOf (shiftK κ m)) q.1.2 ∈ lateI j q.1.1 q.2 := by
      have h1 : (∃ k, b₀ ≤ k ∧ j ∈ (relT α ∅ j κ k).2) ↔
          shiftK κ₁ q.1.2 ∈ lateI j q.1.1 q.2 := by
        have h2 : ∀ i, (relT α ∅ j κ (b₀ + i)).2
            = (contW (envOf (shiftK κ₁ q.1.2)) q.1.1 q.2 i).2 := by
          intro i
          rw [hrel, level_cont κ₁ j c b₀ i]
          rfl
        constructor
        · rintro ⟨k, hk, h⟩
          obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
          exact ⟨i, h2 i ▸ h⟩
        · rintro ⟨i, hi⟩
          exact ⟨b₀ + i, Nat.le_add_right _ _, (h2 i).symm ▸ hi⟩
      change κ ∈ visT α (insert j ∅) j ∧ (∃ k, b₀ ≤ k ∧ j ∈ (relT α ∅ j κ k).2) ↔ _
      rw [h1, show insert j (∅ : Finset (Torus d n)) = {j} from rfl]
      exact and_congr_left' decide_eq_true_iff.symm
    have hGv : ∀ X, G X κ = if vis κ j = true ∧ q.1.1 j ∈ X ∧
        shiftK (envOf (shiftK κ m)) q.1.2 ∈ lateI j q.1.1 q.2 then 1 else 0 := by
      intro X
      simp only [hG, hF, ← hm, ← hc, Set.indicator_apply, aftI, Set.mem_ofPred_eq, hrun,
        Pi.one_apply, ite_and]
    constructor
    · rw [hGv]
      simp only [Set.indicator_apply, Pi.one_apply, hlate, hocc, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      by_cases h1 : vis κ j = true <;> by_cases h2 : q.1.1 j = some 0 <;>
        by_cases h3 : shiftK (envOf (shiftK κ m)) q.1.2 ∈ lateI j q.1.1 q.2 <;>
        simp [h1, h2, h3]
    · rw [hGv]
      simp only [Set.indicator_apply, Pi.one_apply, hlate, hocc, Set.mem_compl_iff, not_not,
        Set.mem_singleton_iff]
      by_cases h1 : vis κ j = true <;> by_cases h2 : q.1.1 j = some 0 <;>
        by_cases h3 : shiftK (envOf (shiftK κ m)) q.1.2 ∈ lateI j q.1.1 q.2 <;>
        simp [h1, h2, h3]
  have hprod : ∀ (S T : Set (KEnvV (Torus d n) d)), MeasurableSet S → MeasurableSet T →
      μ (S ∩ T) = ∫⁻ κ, S.indicator 1 κ * T.indicator 1 κ ∂μ := by
    intro S T hS hT'
    rw [← lintegral_indicator_one (hS.inter hT')]
    exact lintegral_congr fun κ => congrFun (Set.inter_indicator_one (M₀ := ℝ≥0∞)) κ
  have hocc : μ (L ∩ O) = ∫⁻ κ, H {some 0}ᶜ κ ∂μ := by
    rw [hprod L O hLm hOm, ← hGH]
    exact lintegral_congr fun κ => (hev κ).1
  have hun : μ (L \ O) = ∫⁻ κ, H {some 0} κ ∂μ := by
    rw [Set.sdiff_eq, hprod L Oᶜ hLm hOm.compl, ← hGH]
    exact lintegral_congr fun κ => (hev κ).2
  have hmain : μ (L ∩ O) ≤ ENNReal.ofReal K * μ (L \ O) := by
    rw [hocc, hun, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hheld.mono fun κ hκ => ?_)
    cases hv : vis κ j
    · simp only [hH, hv, Bool.false_eq_true, ite_false]
      exact zero_le
    · simp only [hH, hv, ite_true]
      exact hsurg _ (hκ hv)
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hmain
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0] at this

/-- The row, from the three smaller statements. -/
theorem redirectPiece_of_three (run : RunMeasStmt) (loc : RunLocalStmt) (fix : FixedFreshStmt) :
    RedirectPiece :=
  redirectPiece_of_cut run (restart_of_cut run loc fix)

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.restart_of_cut
#print axioms ArwHighDim.Seeded.Lower.LowerCut.redirectPiece_of_cut
#print axioms ArwHighDim.Seeded.Lower.LowerCut.redirectPiece_of_three
