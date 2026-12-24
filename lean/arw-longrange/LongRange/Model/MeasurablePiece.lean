/-
`MeasurablePiece` (line 93 of the text): the odometer, the visited sites and their number are
measurable functions of the stacks and the configuration, and so are the number of jumps and the
range of an environment. The method is that of `odoMeas_holds` (the library on the density
conjecture): the state after a given list of topplings has measurable fibres, and everything else is
a countable supremum or union over lists.
-/
import LongRange.StageBModelPieces
import LongRange.RunTools

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwLongrange

namespace Meas

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A state which after one more toppling of `i` is a function of the instruction read and of the
old states at `i` and at `y` has measurable fibres. -/
private lemma fibres {V M : Type*} [DecidableEq V] [Countable M]
    (C : List V → Ω → V → Option ℕ) (I : Ω → V → ℕ → M)
    (F : V → V → M → Option ℕ → Option ℕ → Option ℕ)
    (h0 : ∀ y v, MeasurableSet {ω | C [] ω y = v})
    (hI : ∀ i n m, MeasurableSet {ω | I ω i n = m})
    (hs : ∀ l i ω y, C (l ++ [i]) ω y = F i y (I ω i (l.count i)) (C l ω i) (C l ω y))
    (l : List V) : ∀ y v, MeasurableSet {ω | C l ω y = v} := by
  induction l using List.reverseRecOn with
  | nil => exact h0
  | append_singleton l i ih =>
    intro y v
    have e : {ω | C (l ++ [i]) ω y = v}
        = ⋃ (m : M) (a : Option ℕ) (b : Option ℕ) (_ : F i y m a b = v),
            {ω | I ω i (l.count i) = m} ∩ {ω | C l ω i = a} ∩ {ω | C l ω y = b} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, hs]
      constructor
      · intro h
        exact ⟨_, _, _, h, ⟨rfl, rfl⟩, rfl⟩
      · rintro ⟨m, a, b, h, ⟨h1, h2⟩, h3⟩
        rw [h1, h2, h3]; exact h
    rw [e]
    exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun a =>
      MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ =>
        ((hI _ _ _).inter (ih _ _)).inter (ih _ _)

private lemma of_fibres {f : Ω → Option ℕ} (h : ∀ v, MeasurableSet {ω | f ω = v})
    (P : Option ℕ → Prop) : MeasurableSet {ω | P (f ω)} := by
  have e : {ω | P (f ω)} = ⋃ (v : Option ℕ) (_ : P v), {ω | f ω = v} := by
    ext ω; simp
  rw [e]
  exact MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun _ => h v

/-- A condition on the state at every toppled site, at the time it is toppled. -/
private lemma measurableSet_prefixes {V : Type*} (C : List V → Ω → V → Option ℕ)
    (hC : ∀ l y v, MeasurableSet {ω | C l ω y = v}) (Q : V → Option ℕ → Prop) (l : List V) :
    MeasurableSet {ω | ∀ (k : ℕ) (h : k < l.length), Q l[k] (C (l.take k) ω l[k])} := by
  have e : {ω | ∀ (k : ℕ) (h : k < l.length), Q l[k] (C (l.take k) ω l[k])}
      = ⋂ (k : ℕ) (h : k < l.length), {ω | Q l[k] (C (l.take k) ω l[k])} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => of_fibres (hC _ _) _

private lemma measurableSet_active {V : Type*} [Countable V] (C : List V → Ω → V → Option ℕ)
    (hC : ∀ l y v, MeasurableSet {ω | C l ω y = v}) (L : Ω → List V → Prop)
    (hL : ∀ l, MeasurableSet {ω | L ω l}) (x : V) :
    MeasurableSet {ω | ∃ l, L ω l ∧ 0 < actives (C l ω x)} := by
  have e : {ω | ∃ l, L ω l ∧ 0 < actives (C l ω x)}
      = ⋃ l, {ω | L ω l} ∩ {ω | 0 < actives (C l ω x)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
  rw [e]
  exact MeasurableSet.iUnion fun l => (hL l).inter (of_fibres (hC l x) fun o => 0 < actives o)

private lemma measurable_sup {ι : Type*} [Countable ι] (p : ι → Ω → Prop)
    (hp : ∀ i, MeasurableSet {ω | p i ω}) (c : ι → Ω → ℕ∞) (hc : ∀ i, Measurable (c i)) :
    Measurable fun ω => ⨆ (i : ι) (_ : p i ω), c i ω := by
  have hle : ∀ a : ℕ∞, MeasurableSet {ω | (⨆ (i : ι) (_ : p i ω), c i ω) ≤ a} := by
    intro a
    have e : {ω | (⨆ (i : ι) (_ : p i ω), c i ω) ≤ a}
        = ⋂ i, ({ω | p i ω}ᶜ ∪ c i ⁻¹' Set.Iic a) := by
      ext ω
      simp only [Set.mem_ofPred_eq, iSup_le_iff, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
        Set.mem_preimage, Set.mem_Iic, imp_iff_not_or]
    rw [e]
    exact MeasurableSet.iInter fun i => (hp i).compl.union (hc i MeasurableSet.of_discrete)
  refine measurable_to_countable' fun b => ?_
  have e : (fun ω => ⨆ (i : ι) (_ : p i ω), c i ω) ⁻¹' {b}
      = {ω | (⨆ (i : ι) (_ : p i ω), c i ω) ≤ b}
        \ ⋃ (a : ℕ∞) (_ : a < b), {ω | (⨆ (i : ι) (_ : p i ω), c i ω) ≤ a} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_iUnion, not_exists, not_le]
    exact ⟨fun h => ⟨h.le, fun a ha => h ▸ ha⟩,
      fun h => le_antisymm h.1 (not_lt.1 fun hc => lt_irrefl _ (h.2 _ hc))⟩
  rw [e]
  exact (hle b).diff (MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => hle a)

/-! ### Stacks of moves -/

private lemma mrun_count {V : Type} [DecidableEq V] (s : MStacks V) (η : Conf V) (l : List V)
    (z : V) : (mrun s η l).2 z = l.count z := by
  induction l using List.reverseRecOn with
  | nil => simp [mrun]
  | append_singleton l a ih =>
    have h : (mrun s η (l ++ [a])).2
        = Function.update (mrun s η l).2 a ((mrun s η l).2 a + 1) := by
      simp [mrun, List.foldl_append]
    rw [h, Function.update_apply, List.count_append]
    split_ifs with hz
    · subst hz; simp [ih]
    · simp [ih, Ne.symm hz]

/-- The new state at `y` depends only on the old states at `i` and at `y`. -/
private lemma move_local {V : Type} [DecidableEq V] (i y : V) (m : Move V) (C : Conf V) :
    move i m C y = move i m (Function.update (fun _ => C i) y (C y)) y := by
  have hx : Function.update (fun _ : V => C i) y (C y) i = C i := by
    rcases eq_or_ne i y with h | h
    · subst h; simp
    · simp [h]
  have hy : Function.update (fun _ : V => C i) y (C y) y = C y := by simp
  generalize Function.update (fun _ : V => C i) y (C y) = ζ at hx hy
  rcases m with _ | _ | j
  · simp only [move, attempt, Function.update_apply]
    split_ifs <;> subst_vars <;> simp [*]
  · simp only [move, leave, Function.update_apply]
    split_ifs <;> subst_vars <;> simp [*]
  · simp only [move, jump, leave, Function.update_apply]
    split_ifs <;> subst_vars <;> simp [*]

/-! ### Environments -/

/-- The new state at `y` depends only on the old states at `x` and at `y`. -/
private lemma useStep_local {d : ℕ} (x y : Site d) (m : Step d) (η : Site d → Option ℕ) :
    useStep x m η y = useStep x m (Function.update (fun _ => η x) y (η y)) y := by
  have hx : Function.update (fun _ : Site d => η x) y (η y) x = η x := by
    rcases eq_or_ne x y with h | h
    · subst h; simp
    · simp [h]
  have hy : Function.update (fun _ : Site d => η x) y (η y) y = η y := by simp
  generalize Function.update (fun _ : Site d => η x) y (η y) = ζ at hx hy
  cases m with
  | none =>
    simp only [useStep, Function.update_apply]
    split_ifs <;> subst_vars <;> simp [*]
  | some z =>
    simp only [useStep, Function.update_apply]
    split_ifs <;> subst_vars <;> simp [*]

private lemma env {d : ℕ} (η : Env d → Site d → Option ℕ)
    (hη : ∀ y v, MeasurableSet {ω | η ω y = v}) :
    Measurable (fun ω : Env d => jumps (η ω) ω.2) ∧
      Measurable (fun ω : Env d => range (η ω) ω.2) := by
  have hI : ∀ (x : Site d) (n : ℕ) (m : Step d), MeasurableSet {ω : Env d | ω.2 x n = m} := by
    intro x n m
    have h : Measurable fun ω : Env d => ω.2 x n :=
      (measurable_pi_apply n).comp ((measurable_pi_apply x).comp measurable_snd)
    exact h (show MeasurableSet ({m} : Set (Step d)) from trivial)
  have hC := fibres (fun l (ω : Env d) => (run (η ω) ω.2 l).1) (fun ω => ω.2)
    (fun x y m a b => useStep x m (Function.update (fun _ => a) y b) y)
    (fun y v => by simpa [run] using hη y v) hI (fun l x ω y => by
      rw [Short.RunTools.run_snoc_fst]
      exact useStep_local _ _ _ _)
  have hL : ∀ l, MeasurableSet {ω : Env d | Legal (η ω) ω.2 l} := fun l =>
    measurableSet_prefixes (fun l (ω : Env d) => (run (η ω) ω.2 l).1) hC
      (fun _ o => 0 < actives o) l
  constructor
  · refine measurable_sup (fun l (ω : Env d) => Legal (η ω) ω.2 l) hL
      (fun l ω => (jumpCount ω.2 l : ℕ∞)) fun l => ?_
    refine (measurable_of_countable (Nat.cast : ℕ → ℕ∞)).comp ?_
    refine Finset.measurable_sum _ fun x _ => ?_
    simp only [Finset.card_filter]
    exact Finset.measurable_sum _ fun j _ =>
      Measurable.ite (hI x j none).compl measurable_const measurable_const
  · refine measurable_encard.comp (measurable_set_iff.2 fun x => ?_)
    exact measurableSet_setOfPred.1 (measurableSet_active _ hC _ hL x)

private lemma env_seed (d : ℕ) (y : Site d) (v : Option ℕ) :
    MeasurableSet {ω : Env d | seedInit ω.1 y = v} := by
  have h : Measurable fun ω : Env d => ω.1 y := (measurable_pi_apply y).comp measurable_fst
  exact h (MeasurableSet.of_discrete
    (s := {b : Bool | (if y = 0 then some 1 else if b then none else some 0) = v}))

private lemma env_add (d : ℕ) (β : Site d →₀ ℕ) (y : Site d) (v : Option ℕ) :
    MeasurableSet {ω : Env d | addInit β ω.1 y = v} := by
  have h : Measurable fun ω : Env d => ω.1 y := (measurable_pi_apply y).comp measurable_fst
  exact h (MeasurableSet.of_discrete
    (s := {b : Bool | (if β y = 0 then (if b then none else some 0)
      else some (β y + if b then 1 else 0)) = v}))

end Meas

open Meas in
theorem MeasurablePiece_holds : MeasurablePiece := by
  refine ⟨?_, fun d β => env (fun ω => addInit β ω.1) (env_add d β),
    fun d => env (fun ω => seedInit ω.1) (env_seed d)⟩
  intro V _ _ Ω _ s η hs hη θ
  have hC := fibres (fun l (ω : Ω) => (mrun (s ω) (η ω) l).1) s
    (fun i y m a b => move i m (Function.update (fun _ => a) y b) y)
    (fun y v => by simpa [mrun] using hη y v) hs (fun l i ω y => by
      have h : (mrun (s ω) (η ω) (l ++ [i])).1
          = move i (s ω i ((mrun (s ω) (η ω) l).2 i)) (mrun (s ω) (η ω) l).1 := by
        simp [mrun, List.foldl_append]
      rw [h, mrun_count]
      exact move_local _ _ _ _)
  have hL : ∀ l, MeasurableSet {ω | TLegal θ (s ω) (η ω) l} := fun l =>
    measurableSet_prefixes (fun l (ω : Ω) => (mrun (s ω) (η ω) l).1) hC
      (fun y o => θ y ≤ (actives o : ℕ∞)) l
  have hvis : ∀ x, MeasurableSet {ω | x ∈ visitedSites θ (s ω) (η ω)} := fun x =>
    measurableSet_active _ hC _ hL x
  refine ⟨fun x => ⟨?_, hvis x⟩, fun A => ?_⟩
  · exact measurable_sup (fun l ω => TLegal θ (s ω) (η ω) l) hL (fun l _ => (l.count x : ℕ∞))
      fun _ => measurable_const
  · refine measurable_encard.comp (measurable_set_iff.2 fun x => ?_)
    exact measurableSet_setOfPred.1 ((hvis x).inter (MeasurableSet.const (x ∈ A)))

end ArwLongrange
