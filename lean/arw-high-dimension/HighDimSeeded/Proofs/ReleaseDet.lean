/-
The releases in one environment whose walk is bounded (o.253-266).  A stabilizing extension
exists because legal lists have bounded length.  Two chains of releases of one length end in the
same state by least action, applied after each release to the shifted stacks and the current
configuration.  After a release which is a sleep no site is above its allowance, and a release
which is not a sleep and after which `v` is never reached again leaves `v` empty.
-/
import HighDimSeeded.UpperPieces
import HighDimSeeded.Proofs.Shared.RunK

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded

namespace ReleaseDet

variable {V : Type} [DecidableEq V] {d : ℕ} {nxt : V → Fin d × Bool → V} {α : V →₀ ℕ}
  {κ : KEnvV V d}

/-! ### Restarting the walk from a later state -/

/-- The environment after `n x` instructions at `x` have been used, with new sleepers `a`. -/
private def shiftEnv (κ : KEnvV V d) (a : V → Bool) (n : V → ℕ) : KEnvV V d :=
  ((a, fun x i => κ.1.2 x (n x + i)), fun x i => κ.2 x (n x + i))

private lemma iterate_arrive (k : ℕ) : arrive^[k] (some 0) = some k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

private lemma finite_actives (l : List V) :
    {x | actives ((runListK nxt α κ l).1 x) ≠ 0}.Finite := by
  induction l using List.reverseRecOn with
  | nil =>
    refine α.support.finite_toSet.subset fun x hx => ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0
    apply hx
    show actives (initK α κ.1.1 x) = 0
    unfold initK
    rw [h0]
    cases κ.1.1 x <;> rfl
  | append_singleton l y ih =>
    rw [RunK.run_snoc]
    generalize hs : runListK nxt α κ l = s at ih ⊢
    have hsub : ∀ e : Fin d × Bool, ((ih.toFinset ∪ {y, nxt y e} : Finset V) : Set V).Finite :=
      fun e => Finset.finite_toSet _
    rcases hins : κ.1.2 y (s.2 y) with _ | e
    · refine (ih.union (Set.finite_singleton y)).subset fun x hx => ?_
      by_cases hxy : x = y
      · exact Or.inr hxy
      · refine Or.inl ?_
        simpa [toppleK, useK, hins, Function.update_of_ne hxy] using hx
    · refine (hsub e).subset fun x hx => ?_
      rw [Finset.coe_union, Set.mem_union]
      by_cases hxy : x = y
      · exact Or.inr (by simp [hxy])
      by_cases hxn : x = nxt y e
      · exact Or.inr (by simp [hxn])
      refine Or.inl ?_
      rw [Set.Finite.coe_toFinset]
      have : (toppleK nxt κ s y).1 x = s.1 x := by
        simp only [toppleK, useK, hins]
        split_ifs
        · rw [Function.update_of_ne hxn, Function.update_of_ne hxy]
        · rw [Function.update_of_ne hxy]
      show actives (s.1 x) ≠ 0
      rwa [Set.mem_ofPred_eq, this] at hx

/-- The state after `p` is the initial state of the shifted environment. -/
private lemma restart (p : List V) : ∃ (α' : V →₀ ℕ) (κ' : KEnvV V d), ∀ l : List V,
    (runListK nxt α κ (p ++ l)).1 = (runListK nxt α' κ' l).1 := by
  have hfin := finite_actives (nxt := nxt) (α := α) (κ := κ) p
  generalize hs : runListK nxt α κ p = s at hfin
  let α' : V →₀ ℕ := Finsupp.onFinset hfin.toFinset (fun x => actives (s.1 x))
    (fun x hx => hfin.mem_toFinset.2 hx)
  let a : V → Bool := fun x => decide (s.1 x = none)
  have hinit : initK α' (shiftEnv κ a s.2).1.1 = s.1 := by
    funext x
    show arrive^[actives (s.1 x)] (if decide (s.1 x = none) then none else some 0) = s.1 x
    rcases h : s.1 x with _ | k
    · rfl
    · exact iterate_arrive k
  refine ⟨α', shiftEnv κ a s.2, fun l => ?_⟩
  have e1 : runListK nxt α κ (p ++ l) = l.foldl (toppleK nxt κ) s := by
    rw [← hs]
    simp only [runListK, List.foldl_append]
  have e2 := RunK.foldl_shift (nxt := nxt) (κ := κ) a s.2 l s.1 (fun _ => 0)
  simp only [add_zero, Prod.mk.eta] at e2
  rw [e1, e2]
  unfold runListK
  rw [hinit]
  rfl

/-! ### What one toppling does to the held site -/

private lemma actives_arrive_pos (o : Option ℕ) : 0 < actives (arrive o) := by
  cases o <;> simp [arrive, actives]

private lemma pos_useK {x v : V} {ins : Instr d} {keep : Bool} {η : V → Option ℕ}
    (hleg : keepsW {v} x < actives (η x)) (h : 0 < actives (η v)) :
    0 < actives (useK nxt x ins keep η v) := by
  have htwo : v = x → 2 ≤ actives (η x) := by
    intro hv
    have : keepsW ({v} : Set V) x = 1 := by simp [keepsW, hv]
    omega
  rcases ins with _ | e
  · simp only [useK]
    by_cases hv : v = x
    · have h2 := htwo hv
      rw [hv, Function.update_self]
      rcases hx : η x with _ | _ | _ | k
      all_goals rw [hx] at h2
      all_goals simp [actives, sleepTry] at h2 ⊢
    · rwa [Function.update_of_ne hv]
  · have h1 : 0 < actives (Function.update η x (some (actives (η x) - 1)) v) := by
      by_cases hv : v = x
      · have h2 := htwo hv
        rw [hv, Function.update_self]
        show 0 < actives (η x) - 1
        omega
      · rwa [Function.update_of_ne hv]
    simp only [useK]
    split_ifs
    · by_cases hn : v = nxt x e
      · rw [hn, Function.update_self]
        exact actives_arrive_pos _
      · rwa [Function.update_of_ne hn]
    · exact h1

private lemma zero_useK {x v : V} {ins : Instr d} {keep : Bool} {η : V → Option ℕ}
    (hleg : keepsW {v} x < actives (η x)) (h : η v = some 0) :
    useK nxt x ins keep η v = some 0 ∨ 0 < actives (useK nxt x ins keep η v) := by
  have hv : v ≠ x := by
    intro hv
    rw [← hv, h] at hleg
    exact Nat.not_lt_zero _ hleg
  rcases ins with _ | e
  · left
    simp only [useK]
    rwa [Function.update_of_ne hv]
  · simp only [useK]
    split_ifs
    · by_cases hn : v = nxt x e
      · right
        rw [hn, Function.update_self]
        exact actives_arrive_pos _
      · left
        rwa [Function.update_of_ne hn, Function.update_of_ne hv]
    · left
      rwa [Function.update_of_ne hv]

/-- Along a weakly legal extension with `v` held, a property kept by every such toppling stays. -/
private lemma along {v : V} {p l : List V} (P : (V → Option ℕ) → Prop)
    (hstep : ∀ (x : V) (ins : Instr d) (keep : Bool) (η : V → Option ℕ),
      keepsW {v} x < actives (η x) → P η → P (useK nxt x ins keep η))
    (hleg : ∀ (k : ℕ) (hk : k < l.length),
      keepsW {v} l[k] < actives ((runListK nxt α κ (p ++ l.take k)).1 l[k]))
    (h0 : P (runListK nxt α κ p).1) : P (runListK nxt α κ (p ++ l)).1 := by
  have key : ∀ k, k ≤ l.length → P (runListK nxt α κ (p ++ l.take k)).1 := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      have hk' : k < l.length := hk
      rw [List.take_succ_eq_append_getElem hk', ← List.append_assoc, RunK.run_snoc]
      exact hstep _ _ _ _ (hleg k hk') (ih hk'.le)
  simpa using key l.length le_rfl

end ReleaseDet

open ReleaseDet

private lemma nbr_ne_self {d : ℕ} (x : Site d) (e : Fin d × Bool) : nbr x e ≠ x := by
  intro h
  have := congrFun h e.1
  simp only [nbr, Function.update_self] at this
  split_ifs at this <;> omega

/-- The lists of a chain of releases are legal. -/
lemma relChain_legal {d : ℕ} {κ : KEnv d} (v : Site d) :
    ∀ j q, RelChain v κ j q → LegalK nbr (δ₀ d) κ q := by
  intro j
  induction j with
  | zero =>
    intro q hq k hk
    exact lt_of_le_of_lt (Nat.zero_le _) (hq.1 k hk).2
  | succ j ih =>
    rintro q ⟨q₀, l, h0, hh, rfl, hs, _⟩
    have hcons : ∀ l : List (Site d), q₀ ++ v :: l = q₀ ++ [v] ++ l := fun l => by simp
    rw [hcons]
    refine RunK.legalK_append (RunK.legalK_snoc (ih q₀ h0) hh) fun k hk => ?_
    rw [← hcons]
    exact lt_of_le_of_lt (Nat.zero_le _) (hs k hk)

theorem ReleaseDetStmt_holds : ReleaseDetStmt := by
  intro hL d κ hB v
  obtain ⟨N, hN⟩ := hB
  have hk1 : keepsW ({v} : Set (Site d)) v = 1 := by simp [keepsW]
  have hk0 : ∀ x : Site d, x ≠ v → keepsW ({v} : Set (Site d)) x = 0 := fun x hx => by
    simp [keepsW, hx]
  have hke : ∀ x : Site d, keepsW (∅ : Set (Site d)) x = 0 := fun x => by simp [keepsW]
  have hsnoc : ∀ (q : List (Site d)) (y : Site d),
      runListK nbr (δ₀ d) κ (q ++ [y]) = toppleK nbr κ (runListK nbr (δ₀ d) κ q) y :=
    fun q y => RunK.run_snoc q y
  have hcons : ∀ (q l : List (Site d)), q ++ v :: l = q ++ [v] ++ l := fun q l => by simp
  have hnil : LegalK nbr (δ₀ d) κ [] := fun k hk => absurd hk (by simp)
  -- chains are legal, stable, and long
  have hlegal : ∀ j q, RelChain v κ j q → LegalK nbr (δ₀ d) κ q := relChain_legal v
  have hstable : ∀ j q, RelChain v κ j q →
      ∀ x, actives (relSt κ q x) ≤ keepsW ({v} : Set (Site d)) x := by
    intro j q hq x
    cases j with
    | zero => exact hq.2 x (Set.mem_univ x)
    | succ j =>
      obtain ⟨_, _, _, _, _, _, hs⟩ := hq
      exact hs x (Set.mem_univ x)
  have hlen : ∀ j q, RelChain v κ j q → j ≤ q.length := by
    intro j
    induction j with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ j ih =>
      rintro q ⟨q₀, l, h0, _, rfl, _, _⟩
      have := ih q₀ h0
      simp only [List.length_append, List.length_cons]
      omega
  -- chains of one length agree
  have huniq : ∀ j q q', RelChain v κ j q → RelChain v κ j q' →
      (∀ x, q.count x = q'.count x) ∧ relSt κ q = relSt κ q' := by
    intro j
    induction j with
    | zero =>
      intro q q' hq hq'
      have h := hL (Site d) d nbr Set.univ {v} (δ₀ d) κ q hq.1 hq.2
      have h' := hL (Site d) d nbr Set.univ {v} (δ₀ d) κ q' hq'.1 hq'.2
      exact ⟨fun x => le_antisymm (h'.1 q hq.1 x) (h.1 q' hq'.1 x),
        congrArg Prod.fst (h.2.1.symm.trans h'.2.1)⟩
    | succ j ih =>
      rintro q q' ⟨q₀, l, h0, _, rfl, hs, hst⟩ ⟨q₀', l', h0', _, rfl, hs', hst'⟩
      obtain ⟨hc, hst0⟩ := ih q₀ q₀' h0 h0'
      have hfull : runListK nbr (δ₀ d) κ q₀ = runListK nbr (δ₀ d) κ q₀' := by
        refine Prod.ext hst0 (funext fun x => ?_)
        rw [RunK.run_count, RunK.run_count, hc]
      have hfullv : runListK nbr (δ₀ d) κ (q₀ ++ [v])
          = runListK nbr (δ₀ d) κ (q₀' ++ [v]) := by rw [hsnoc, hsnoc, hfull]
      obtain ⟨α', κ', hr⟩ := restart (nxt := nbr) (α := δ₀ d) (κ := κ) (q₀ ++ [v])
      have hr' : ∀ m : List (Site d), (runListK nbr (δ₀ d) κ (q₀' ++ [v] ++ m)).1
          = (runListK nbr α' κ' m).1 := by
        intro m
        rw [← hr m]
        have : runListK nbr (δ₀ d) κ (q₀' ++ [v] ++ m)
            = runListK nbr (δ₀ d) κ (q₀ ++ [v] ++ m) := by
          unfold runListK at hfullv ⊢
          rw [List.foldl_append (l := q₀' ++ [v]), List.foldl_append (l := q₀ ++ [v]), hfullv]
        rw [this]
      have hW : LegalW nbr Set.univ {v} α' κ' l := fun k hk => by
        refine ⟨Set.mem_univ _, ?_⟩
        rw [← hr, ← hcons]
        exact hs k hk
      have hS : StableW nbr Set.univ {v} α' κ' l := fun x _ => by
        rw [← hr, ← hcons]
        exact hst x (Set.mem_univ x)
      have hW' : LegalW nbr Set.univ {v} α' κ' l' := fun k hk => by
        refine ⟨Set.mem_univ _, ?_⟩
        rw [← hr', ← hcons]
        exact hs' k hk
      have hS' : StableW nbr Set.univ {v} α' κ' l' := fun x _ => by
        rw [← hr', ← hcons]
        exact hst' x (Set.mem_univ x)
      have h := hL (Site d) d nbr Set.univ {v} α' κ' l hW hS
      have h' := hL (Site d) d nbr Set.univ {v} α' κ' l' hW' hS'
      refine ⟨fun x => ?_, ?_⟩
      · have := le_antisymm (h'.1 l hW x) (h.1 l' hW' x)
        simp only [List.count_append, List.count_cons, hc x, this]
      · show (runListK nbr (δ₀ d) κ _).1 = (runListK nbr (δ₀ d) κ _).1
        rw [hcons q₀ l, hcons q₀' l', hr, hr']
        exact congrArg Prod.fst (h.2.1.symm.trans h'.2.1)
  -- a held chain can be released
  have hrel : ∀ j q, RelChain v κ j q → 0 < actives (relSt κ q v) →
      ∀ l : List (Site d), (∀ (k : ℕ) (hk : k < l.length),
          keepsW {v} l[k] < actives ((runListK nbr (δ₀ d) κ (q ++ [v] ++ l.take k)).1 l[k])) →
        (∀ x, actives ((runListK nbr (δ₀ d) κ (q ++ [v] ++ l)).1 x) ≤ keepsW {v} x) →
        RelChain v κ (j + 1) (q ++ [v] ++ l) := by
    intro j q hq hh l h1 h2
    refine ⟨q, l, hq, hh, (hcons q l).symm, fun k hk => ?_, fun x _ => h2 x⟩
    rw [hcons]
    exact h1 k hk
  have hnext : ∀ j q, RelChain v κ j q → 0 < actives (relSt κ q v) →
      ∃ l : List (Site d), (∀ (k : ℕ) (hk : k < l.length),
          keepsW {v} l[k] < actives ((runListK nbr (δ₀ d) κ (q ++ [v] ++ l.take k)).1 l[k])) ∧
        ∀ x, actives ((runListK nbr (δ₀ d) κ (q ++ [v] ++ l)).1 x) ≤ keepsW {v} x :=
    fun j q hq hh =>
      RunK.exists_ext (keepsW {v}) N hN (q ++ [v]) (RunK.legalK_snoc (hlegal j q hq) hh)
  have hzero : ∃ q, RelChain v κ 0 q ∧ relList v κ 0 = q := by
    have hex := RunK.exists_ext (keepsW {v}) N hN [] hnil
    have e : relList v κ 0 = [] ++ hex.choose := by
      show relExt {v} κ [] = _
      unfold relExt
      rw [dite_eq_left hex]
    obtain ⟨h1, h2⟩ := hex.choose_spec
    refine ⟨hex.choose, ⟨fun k hk => ⟨Set.mem_univ _, ?_⟩, fun x _ => ?_⟩, by simpa using e⟩
    · simpa using h1 k hk
    · simpa using h2 x
  -- the list of releases is a chain as long as `v` is held
  have hP : ∀ j, RelChain v κ j (relList v κ j) ∨
      (¬Held v j κ ∧ ∀ q, ¬RelChain v κ j q) := by
    intro j
    induction j with
    | zero =>
      obtain ⟨q, hq, e⟩ := hzero
      exact Or.inl (e ▸ hq)
    | succ j ih =>
      have hdef : relList v κ (j + 1)
          = if 0 < actives ((runListK nbr (δ₀ d) κ (relList v κ j)).1 v) then
              relExt {v} κ (relList v κ j ++ [v]) else relList v κ j := rfl
      by_cases hh : 0 < actives ((runListK nbr (δ₀ d) κ (relList v κ j)).1 v)
      · rcases ih with hc | ⟨hnh, _⟩
        swap
        · exact absurd hh hnh
        have hex := RunK.exists_ext (keepsW {v}) N hN (relList v κ j ++ [v])
          (RunK.legalK_snoc (hlegal j _ hc) hh)
        have e : relList v κ (j + 1) = relList v κ j ++ [v] ++ hex.choose := by
          rw [hdef, ite_eq_left hh]
          unfold relExt
          rw [dite_eq_left hex]
        left
        rw [e]
        exact hrel j _ hc hh _ hex.choose_spec.1 hex.choose_spec.2
      · have e : relList v κ (j + 1) = relList v κ j := by rw [hdef, ite_eq_right hh]
        right
        refine ⟨by unfold Held; rw [e]; exact hh, ?_⟩
        rintro q ⟨q₀, l, h0, hh0, _⟩
        rcases ih with hc | ⟨_, hno⟩
        · apply hh
          show 0 < actives (relSt κ (relList v κ j) v)
          rw [(huniq j _ _ hc h0).2]
          exact hh0
        · exact hno q₀ h0
  have h1 : ∀ j, Held v j κ ↔ RelHeld v j κ := by
    intro j
    rcases hP j with hc | ⟨hnh, hno⟩
    · refine ⟨fun h => ⟨_, hc, h⟩, fun ⟨q, hq, hh⟩ => ?_⟩
      show 0 < actives (relSt κ (relList v κ j) v)
      rw [(huniq j _ _ hc hq).2]
      exact hh
    · exact ⟨fun h => absurd h hnh, fun ⟨q, hq, _⟩ => absurd hq (hno q)⟩
  -- the release which is a sleep
  have hsleep : ∀ j q, RelChain v κ j q → 0 < actives (relSt κ q v) →
      κ.1.2 v (q.count v) = none → ∀ q', RelChain v κ j q' →
        (runListK nbr (δ₀ d) κ (q' ++ [v])).1 v = none ∧
          ∀ x, actives ((runListK nbr (δ₀ d) κ (q' ++ [v])).1 x) = 0 := by
    intro j q hq hh hins q' hq'
    obtain ⟨hc, hst⟩ := huniq j q q' hq hq'
    have hone : relSt κ q' v = some 1 := by
      have h2 := hstable j q' hq' v
      rw [hk1] at h2
      rw [← hst] at h2 ⊢
      rcases hx : relSt κ q v with _ | k
      · rw [hx] at hh
        exact absurd hh (by simp [actives])
      · rw [hx] at hh h2
        simp only [actives, Option.getD_some] at hh h2
        congr 1
        omega
    have hstate : (runListK nbr (δ₀ d) κ (q' ++ [v])).1
        = Function.update (relSt κ q') v none := by
      rw [hsnoc]
      simp only [toppleK, RunK.run_count, ← hc v, hins, useK]
      show Function.update (relSt κ q') v (sleepTry (relSt κ q' v)) = _
      rw [hone]
      rfl
    refine ⟨by rw [hstate, Function.update_self], fun x => ?_⟩
    rw [hstate]
    by_cases hx : x = v
    · rw [hx, Function.update_self]
      rfl
    · rw [Function.update_of_ne hx]
      have := hstable j q' hq' x
      rw [hk0 x hx] at this
      omega
  have h3 : ∀ j i, j < i → RelSleep v j κ → ¬RelHeld v i κ := by
    rintro j i hji ⟨q, hq, hh, hins⟩
    have key : ∀ i, j + 1 ≤ i → ∀ q', RelChain v κ i q' → actives (relSt κ q' v) = 0 := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base =>
        rintro q' ⟨q₀, l, h0, _, rfl, hs, _⟩
        have hz := (hsleep j q hq hh hins q₀ h0).2
        have hl : l = [] := by
          rcases l with _ | ⟨y, l⟩
          · rfl
          · have h2 := hs 0 (by simp)
            simp only [List.take_zero, List.getElem_cons_zero] at h2
            unfold relSt at h2
            rw [hz y] at h2
            exact absurd h2 (Nat.not_lt_zero _)
        rw [hl]
        exact hz v
      | succ i _ ih =>
        rintro q' ⟨q₀, l, h0, hh0, _⟩
        exact absurd (ih q₀ h0) (by omega)
    rintro ⟨q', hq', hh'⟩
    exact absurd (key i hji q' hq') (by omega)
  have h4 : v ∈ VisitedK nbr (δ₀ d) κ ↔ RelHeld v 0 κ := by
    refine ⟨fun ⟨l, hl, hpos⟩ => ?_, fun ⟨q, hq, hh⟩ => ⟨q, hlegal 0 q hq, hh⟩⟩
    obtain ⟨q, hq, _⟩ := hzero
    have hex : ∃ k, 0 < actives ((runListK nbr (δ₀ d) κ (l.take k)).1 v) :=
      ⟨l.length, by rwa [List.take_length]⟩
    classical
    have hmin := fun i (hi : i < Nat.find hex) => Nat.find_min hex hi
    have hW : LegalW nbr Set.univ {v} (δ₀ d) κ (l.take (Nat.find hex)) := by
      intro i hi
      have hi' : i < Nat.find hex ∧ i < l.length := by
        rw [List.length_take] at hi
        omega
      rw [List.take_take, min_eq_left hi'.1.le, List.getElem_take]
      have hp := hl i hi'.2
      have hne : l[i]'hi'.2 ≠ v := by
        intro he
        rw [he] at hp
        exact hmin i hi'.1 hp
      exact ⟨Set.mem_univ _, by rw [hk0 _ hne]; exact hp⟩
    have hvis : v ∈ VisitedW nbr Set.univ {v} (δ₀ d) κ :=
      ⟨Set.mem_univ _, _, hW, Nat.find_spec hex⟩
    obtain ⟨_, m, hm, hmpos⟩ :=
      ((hL (Site d) d nbr Set.univ {v} (δ₀ d) κ q hq.1 hq.2).2.2 v).1 hvis
    have key : ∀ k, m ≤ k → k ≤ q.length →
        0 < actives ((runListK nbr (δ₀ d) κ (q.take k)).1 v) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact fun _ => hmpos
      | succ k _ ih =>
        intro hk
        have hk' : k < q.length := hk
        rw [List.take_succ_eq_append_getElem hk', hsnoc]
        exact pos_useK (hq.1 k hk').2 (ih hk'.le)
    refine ⟨q, hq, ?_⟩
    have := key q.length hm le_rfl
    rwa [List.take_length] at this
  have hfull : ∀ q : List (Site d), LegalK nbr (δ₀ d) κ q →
      (∀ x, actives (relSt κ q x) = 0) →
        (holdK nbr Set.univ ∅ (δ₀ d) κ).1 = relSt κ q := by
    intro q hq hz
    have hW : LegalW nbr Set.univ ∅ (δ₀ d) κ q := fun k hk =>
      ⟨Set.mem_univ _, by rw [hke]; exact hq k hk⟩
    have hS : StableW nbr Set.univ ∅ (δ₀ d) κ q := fun x _ => by
      rw [hke]
      exact (hz x).le
    exact congrArg Prod.fst (hL (Site d) d nbr Set.univ ∅ (δ₀ d) κ q hW hS).2.1
  refine ⟨h1, huniq, h3, h4, ⟨fun ⟨hv, hocc⟩ => ?_, fun ⟨j, q, hq, hh, hins⟩ => ?_⟩⟩
  · by_contra hcon
    have key : ∀ j, RelHeld v j κ := by
      intro j
      induction j with
      | zero => exact h4.1 hv
      | succ j ih =>
        obtain ⟨q, hq, hh⟩ := ih
        rcases hins : κ.1.2 v (q.count v) with _ | e
        · exact absurd ⟨j, q, hq, hh, hins⟩ hcon
        obtain ⟨l, hlegs, hstab⟩ := hnext j q hq hh
        have hc := hrel j q hq hh l hlegs hstab
        refine ⟨_, hc, Nat.pos_of_ne_zero fun h0 => ?_⟩
        have hone : actives (relSt κ q v) = 1 := by
          have := hstable j q hq v
          rw [hk1] at this
          omega
        have hafter : (runListK nbr (δ₀ d) κ (q ++ [v])).1 v = some 0 := by
          rw [hsnoc]
          simp only [toppleK, RunK.run_count, hins, useK]
          have hu : Function.update (runListK nbr (δ₀ d) κ q).1 v
              (some (actives ((runListK nbr (δ₀ d) κ q).1 v) - 1)) v = some 0 := by
            rw [Function.update_self]
            show some (actives (relSt κ q v) - 1) = some 0
            rw [hone]
          split_ifs
          · rw [Function.update_of_ne (nbr_ne_self v e).symm]
            exact hu
          · exact hu
        have hend : (runListK nbr (δ₀ d) κ (q ++ [v] ++ l)).1 v = some 0 := by
          have := along (nxt := nbr) (α := δ₀ d) (κ := κ) (v := v) (p := q ++ [v]) (l := l)
            (fun η => η v = some 0 ∨ 0 < actives (η v))
            (fun x ins keep η hx h => h.elim (fun h => zero_useK hx h)
              fun h => Or.inr (pos_useK hx h)) hlegs (Or.inl hafter)
          rcases this with h | h
          · exact h
          · exact absurd h (not_lt.2 h0.le)
        have hz : ∀ x, actives (relSt κ (q ++ [v] ++ l) x) = 0 := by
          intro x
          by_cases hx : x = v
          · rw [hx]
            exact h0
          · have := hstable (j + 1) _ hc x
            rw [hk0 x hx] at this
            omega
        have := hfull _ (hlegal (j + 1) _ hc) hz
        rw [this] at hocc
        unfold occW relSt at hocc
        rw [hend] at hocc
        simp at hocc
    obtain ⟨q, hq, _⟩ := key (N + 1)
    have h5 := hlen _ q hq
    have h6 := hN q (hlegal _ q hq)
    omega
  · have hz := hsleep j q hq hh hins q hq
    have hleg := RunK.legalK_snoc (hlegal j q hq) hh
    refine ⟨⟨q, hlegal j q hq, hh⟩, ?_⟩
    rw [hfull _ hleg hz.2]
    unfold occW relSt
    rw [hz.1]
    rfl

end ArwHighDim.Seeded
