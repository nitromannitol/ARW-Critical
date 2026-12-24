import HighDimSeeded.Lower.Defs2
import HighDimSeeded.Lower.Proofs.Shared.ReleaseFib

/-!
# The release by generations as one list of topplings

`levelW` and `contW` topple on a state from which the pending particles are left out. With those
particles added back the state is the one reached by an ordinary list of topplings, and every
toppling of that list is legal.
-/

namespace ArwHighDim.Seeded.Lower

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

variable {V : Type} [DecidableEq V] {d : ℕ} (nxt : V → Fin d × Bool → V) (H : Set V)
  (κ : KEnvV V d)

/-- Every site of `l` has more active particles than it may keep, starting from the state `s0`. -/
def LegalFrom (s0 : Conf V × (V → ℕ)) (l : List V) : Prop :=
  ∀ (k : ℕ) (h : k < l.length),
    keepsW H l[k] < actives (((l.take k).foldl (toppleK nxt κ) s0).1 l[k])

/-- `l` is legal from `s0` and leads to the state `s` with the particles of `pend` added. -/
def LevelRep (s0 s : Conf V × (V → ℕ)) (pend l : List V) : Prop :=
  LegalFrom nxt H κ s0 l ∧
    l.foldl (toppleK nxt κ) s0 = (fun x => arrive^[pend.count x] (s.1 x), s.2)

lemma legalW_iff_legalFrom (α : V →₀ ℕ) (l : List V) :
    LegalW nxt Set.univ H α κ l ↔ LegalFrom nxt H κ (initK α κ.1.1, fun _ => 0) l := by
  simp [LegalW, LegalFrom, runListK]

lemma legalFrom_snoc (s0 : Conf V × (V → ℕ)) (l : List V) (y : V) :
    LegalFrom nxt H κ s0 (l ++ [y]) ↔
      LegalFrom nxt H κ s0 l ∧ keepsW H y < actives ((l.foldl (toppleK nxt κ) s0).1 y) := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h k (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
    · have := h l.length (by simp)
      simpa using this
  · rintro ⟨h1, h2⟩ k hk
    rw [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · rw [List.getElem_append_left hk', List.take_append_of_le_length hk'.le]
      exact h1 k hk'
    · simpa using h2

/-- The empty list: the start of the continuation. -/
lemma levelRep_nil (s : Conf V × (V → ℕ)) (pend : List V) :
    LevelRep nxt H κ (fun x => arrive^[pend.count x] (s.1 x), s.2) s pend [] :=
  ⟨fun _ h => absurd h (by simp), rfl⟩

/-! ## Arrivals -/

lemma arrive_iterate_some (m k : ℕ) : arrive^[m] (some k) = some (k + m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

lemma actives_le_arrive (o : Option ℕ) : actives o ≤ actives (arrive o) := by
  cases o <;> simp [arrive, actives]

lemma actives_le_arrive_iterate (m : ℕ) (o : Option ℕ) : actives o ≤ actives (arrive^[m] o) := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (actives_le_arrive _)

private lemma sleepTry_arrive_iterate (m : ℕ) {o : Option ℕ} (ho : 0 < actives o) :
    sleepTry (arrive^[m] o) = arrive^[m] (sleepTry o) := by
  rcases m with _ | m
  · rfl
  obtain ⟨n, rfl⟩ : ∃ n, o = some (n + 1) := by
    cases o with
    | none => simp [actives] at ho
    | some k => exact ⟨k - 1, by simp [actives] at ho; congr 1; omega⟩
  rw [arrive_iterate_some]
  rcases n with _ | n
  · have h1 : sleepTry (some (0 + 1)) = none := rfl
    have h2 : sleepTry (some (0 + 1 + (m + 1))) = some (m + 2) := by
      rw [show 0 + 1 + (m + 1) = m + 2 by omega]; rfl
    have h3 : arrive (none : Option ℕ) = some 2 := rfl
    rw [h1, h2, Function.iterate_succ_apply, h3, arrive_iterate_some]
    congr 1; omega
  · have h1 : sleepTry (some (n + 1 + 1)) = some (n + 1 + 1) := rfl
    have h2 : sleepTry (some (n + 1 + 1 + (m + 1))) = some (n + 1 + 1 + (m + 1)) := by
      rw [show n + 1 + 1 + (m + 1) = (n + m + 1) + 2 by omega]; rfl
    rw [h1, h2, arrive_iterate_some]

/-! ## One instruction -/

/-- One legal instruction of the release is one legal toppling of the list. -/
lemma emitW_rep {s0 : Conf V × (V → ℕ)} {pend l : List V} (y : V)
    (q : (Conf V × (V → ℕ)) × List V) (h : LevelRep nxt H κ s0 q.1 (pend ++ q.2) l)
    (ha : keepsW H y < actives (q.1.1 y)) :
    LevelRep nxt H κ s0 (emitW nxt κ y q).1 (pend ++ (emitW nxt κ y q).2) (l ++ [y]) ∧
      (emitW nxt κ y q).2.length ≤ q.2.length + 1 := by
  obtain ⟨hl, hs⟩ := h
  have hpos : 0 < actives (q.1.1 y) := lt_of_le_of_lt (Nat.zero_le _) ha
  have hlegal : LegalFrom nxt H κ s0 (l ++ [y]) := by
    rw [legalFrom_snoc]
    refine ⟨hl, ha.trans_le ?_⟩
    rw [hs]
    exact actives_le_arrive_iterate _ _
  have hstep : (l ++ [y]).foldl (toppleK nxt κ) s0 =
      toppleK nxt κ (fun x => arrive^[(pend ++ q.2).count x] (q.1.1 x), q.1.2) y := by
    rw [List.foldl_append, hs]
    rfl
  set m : V → ℕ := fun x => (pend ++ q.2).count x with hm
  cases hi : κ.1.2 y (q.1.2 y) with
  | none =>
    have he : emitW nxt κ y q =
        ((attempt q.1.1 y, Function.update q.1.2 y (q.1.2 y + 1)), q.2) := by
      simp only [emitW, hi]
    rw [he]
    refine ⟨⟨hlegal, ?_⟩, Nat.le_succ _⟩
    rw [hstep]
    simp only [toppleK, useK, hi]
    refine Prod.ext (funext fun x => ?_) rfl
    rcases eq_or_ne x y with rfl | hx
    · simp only [attempt, Function.update_self]
      exact sleepTry_arrive_iterate _ hpos
    · simp only [attempt, Function.update_of_ne hx]
  | some e =>
    obtain ⟨n, hn⟩ : ∃ n, q.1.1 y = some (n + 1) := by
      revert hpos
      cases q.1.1 y with
      | none => simp [actives]
      | some k => exact fun hk => ⟨k - 1, by simp [actives] at hk; congr 1; omega⟩
    have he : emitW nxt κ y q = ((leave q.1.1 y, Function.update q.1.2 y (q.1.2 y + 1)),
        if κ.2 y (q.1.2 y) then q.2 ++ [nxt y e] else q.2) := by
      simp only [emitW, hi]
    have hmid : Function.update (fun x => arrive^[m x] (q.1.1 x)) y
          (some (actives (arrive^[m y] (q.1.1 y)) - 1)) =
        fun x => arrive^[m x] (leave q.1.1 y x) := by
      funext x
      rcases eq_or_ne x y with rfl | hx
      · simp only [leave, Function.update_self, hn, arrive_iterate_some, actives, Option.getD_some]
        congr 1; omega
      · simp only [leave, Function.update_of_ne hx]
    rw [he]
    refine ⟨⟨hlegal, ?_⟩, ?_⟩
    · rw [hstep]
      simp only [toppleK, useK, hi]
      refine Prod.ext ?_ rfl
      simp only [hm] at hmid ⊢
      rw [hmid]
      cases hk : κ.2 y (q.1.2 y) with
      | false => simp
      | true =>
        simp only [ite_true]
        funext x
        rcases eq_or_ne x (nxt y e) with rfl | hx
        · rw [Function.update_self, ← Function.iterate_succ_apply' arrive]
          congr 2
          simp [← List.append_assoc]
        · have hc : (pend ++ (q.2 ++ [nxt y e])).count x = (pend ++ q.2).count x := by
            simp [List.count_append, List.count_cons_of_ne (Ne.symm hx)]
          rw [Function.update_of_ne hx, hc]
    · dsimp only
      split
      · simp
      · exact Nat.le_succ _

/-! ## One site, one generation, all generations -/

/-- `localW` changes the state at `y` only. -/
lemma localW_apply_of_ne (y : V) (s : Conf V × (V → ℕ)) {x : V} (hx : x ≠ y) :
    (localW nxt κ H y s).1.1 x = s.1 x := by
  have key : ∀ m, ((emitW nxt κ y)^[m] (s, [])).1.1 x = s.1 x := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← ih]
      generalize (emitW nxt κ y)^[m] (s, []) = q
      cases hi : κ.1.2 y (q.1.2 y) with
      | none => simp only [emitW, hi, attempt, Function.update_of_ne hx]
      | some e => simp only [emitW, hi, leave, Function.update_of_ne hx]
  unfold localW
  split
  · exact key _
  · rfl

/-- The topplings of one site. Nothing is assumed about their coming to an end. -/
lemma localW_rep {s0 s : Conf V × (V → ℕ)} {pend l : List V} (y : V)
    (h : LevelRep nxt H κ s0 s pend l) :
    ∃ l', LevelRep nxt H κ s0 (localW nxt κ H y s).1 (pend ++ (localW nxt κ H y s).2)
        (l ++ l') ∧
      (∀ z ∈ l', z = y) ∧ (localW nxt κ H y s).2.length ≤ l'.length := by
  by_cases hstop : ∃ m, actives (((emitW nxt κ y)^[m] (s, [])).1.1 y) ≤ keepsW H y
  swap
  · have : localW nxt κ H y s = (s, []) := by unfold localW; rw [dite_eq_right hstop]
    exact ⟨[], by simpa [this] using h, by simp, by simp [this]⟩
  obtain ⟨K, -, hmin, heq⟩ := localW_spec nxt κ H y s hstop
  have key : ∀ m ≤ K, LevelRep nxt H κ s0 ((emitW nxt κ y)^[m] (s, [])).1
        (pend ++ ((emitW nxt κ y)^[m] (s, [])).2) (l ++ List.replicate m y) ∧
      ((emitW nxt κ y)^[m] (s, [])).2.length ≤ m := by
    intro m
    induction m with
    | zero => intro _; exact ⟨by simpa using h, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := emitW_rep nxt H κ y _ h1 (not_le.1 (hmin m (by omega)))
      rw [Function.iterate_succ_apply', List.replicate_succ', ← List.append_assoc]
      exact ⟨h3.1, h3.2.trans (by omega)⟩
  refine ⟨List.replicate K y, ?_, fun z hz => List.eq_of_mem_replicate hz, ?_⟩
  · rw [heq]; exact (key K le_rfl).1
  · rw [heq, List.length_replicate]; exact (key K le_rfl).2

/-- A delivery changes the state at its site only. -/
lemma foldW_apply_of_notMem (todo : List V) (q : (Conf V × (V → ℕ)) × List V) {x : V}
    (hx : x ∉ todo) : (todo.foldl (deliverW nxt κ H) q).1.1 x = q.1.1 x := by
  induction todo generalizing q with
  | nil => rfl
  | cons y todo ih =>
    rw [List.mem_cons, not_or] at hx
    rw [List.foldl_cons, ih _ hx.2]
    simp only [deliverW]
    rw [localW_apply_of_ne nxt H κ y _ hx.1]
    exact Function.update_of_ne hx.1 _ _

/-- The deliveries of one generation. -/
lemma foldW_rep {s0 : Conf V × (V → ℕ)} (todo : List V) (s : Conf V × (V → ℕ))
    (out l : List V) (h : LevelRep nxt H κ s0 s (todo ++ out) l) :
    ∃ l', LevelRep nxt H κ s0 (todo.foldl (deliverW nxt κ H) (s, out)).1
        (todo.foldl (deliverW nxt κ H) (s, out)).2 (l ++ l') ∧
      (∀ z ∈ l', z ∈ todo) ∧
      (todo.foldl (deliverW nxt κ H) (s, out)).2.length ≤ out.length + l'.length := by
  induction todo generalizing s out l with
  | nil => exact ⟨[], by simpa using h, by simp, by simp⟩
  | cons y todo ih =>
    set s' : Conf V × (V → ℕ) := (Function.update s.1 y (arrive (s.1 y)), s.2) with hs'
    have h' : LevelRep nxt H κ s0 s' (todo ++ out) l := by
      refine ⟨h.1, h.2.trans (Prod.ext (funext fun x => ?_) rfl)⟩
      rcases eq_or_ne x y with rfl | hx
      · simp only [hs', Function.update_self, List.cons_append, List.count_cons_self]
        rw [Function.iterate_succ_apply]
      · simp only [hs', Function.update_of_ne hx, List.cons_append,
          List.count_cons_of_ne (Ne.symm hx)]
    obtain ⟨l1, h1, h1y, h1len⟩ := localW_rep nxt H κ y h'
    have h1' : LevelRep nxt H κ s0 (localW nxt κ H y s').1
        (todo ++ (out ++ (localW nxt κ H y s').2)) (l ++ l1) := by
      rw [← List.append_assoc]; exact h1
    obtain ⟨l2, h2, h2m, h2len⟩ := ih _ _ _ h1'
    have hfold : (y :: todo).foldl (deliverW nxt κ H) (s, out) =
        todo.foldl (deliverW nxt κ H)
          ((localW nxt κ H y s').1, out ++ (localW nxt κ H y s').2) := rfl
    refine ⟨l1 ++ l2, ?_, ?_, ?_⟩
    · rw [hfold, ← List.append_assoc]; exact h2
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · rw [h1y z hz]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h2m z hz)
    · rw [hfold, List.length_append]
      rw [List.length_append] at h2len
      omega

/-- The release of `j`: each generation `k` is represented by a list, and each list extends the
one before. -/
lemma levelW_rep {s0 s : Conf V × (V → ℕ)} {l : List V} (j : V)
    (h : LevelRep nxt H κ s0 s [] l) :
    ∀ k, ∃ l', LevelRep nxt H κ s0 (levelW nxt κ H j s k).1 (levelW nxt κ H j s k).2 (l ++ l')
  | 0 => by
    obtain ⟨l', h1, -, -⟩ := localW_rep nxt H κ j h
    exact ⟨l', by simpa [levelW] using h1⟩
  | k + 1 => by
    obtain ⟨l', h1⟩ := levelW_rep j h k
    obtain ⟨l'', h2, -, -⟩ := foldW_rep nxt H κ (levelW nxt κ H j s k).2
      (levelW nxt κ H j s k).1 [] (l ++ l') (by simpa using h1)
    refine ⟨l' ++ l'', ?_⟩
    rw [← List.append_assoc]
    exact h2

/-- The continuation from the state `st` with the particles `pend` pending: nothing is held. -/
lemma contW_rep {d n : ℕ} (κ : KEnvV (Torus d n) d) (st : Conf (Torus d n))
    (pend : List (Torus d n)) :
    ∀ k, ∃ l, LevelRep tstep ∅ κ (fun x => arrive^[pend.count x] (st x), fun _ => 0)
      (contW κ st pend k).1 (contW κ st pend k).2 l
  | 0 => ⟨[], levelRep_nil tstep ∅ κ (st, fun _ => 0) pend⟩
  | k + 1 => by
    obtain ⟨l, h1⟩ := contW_rep κ st pend k
    obtain ⟨l', h2, -, -⟩ := foldW_rep tstep ∅ κ (contW κ st pend k).2
      (contW κ st pend k).1 [] l (by simpa using h1)
    exact ⟨l ++ l', h2⟩

/-! ## What is needed to end the release -/

/-- A site which is not toppled keeps at least its active particles. -/
lemma actives_le_foldl_of_notMem (l : List V) (s : Conf V × (V → ℕ)) {x : V} (hx : x ∉ l) :
    actives (s.1 x) ≤ actives ((l.foldl (toppleK nxt κ) s).1 x) := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons y l ih =>
    rw [List.mem_cons, not_or] at hx
    refine le_trans ?_ (ih (toppleK nxt κ s y) hx.2)
    cases hi : κ.1.2 y (s.2 y) with
    | none => simp only [toppleK, useK, hi, Function.update_of_ne hx.1, le_refl]
    | some e =>
      simp only [toppleK, useK, hi]
      split
      · rcases eq_or_ne x (nxt y e) with h | h
        · subst h
          rw [Function.update_self, Function.update_of_ne hx.1]
          exact actives_le_arrive _
        · rw [Function.update_of_ne h, Function.update_of_ne hx.1]
      · rw [Function.update_of_ne hx.1]

/-- If the topplings of `y` stop, `y` is left with no more than it may keep. -/
lemma localW_stable (y : V) (s : Conf V × (V → ℕ))
    (hstop : ∃ m, actives (((emitW nxt κ y)^[m] (s, [])).1.1 y) ≤ keepsW H y)
    (h : ∀ x ≠ y, actives (s.1 x) ≤ keepsW H x) (x : V) :
    actives ((localW nxt κ H y s).1.1 x) ≤ keepsW H x := by
  rcases eq_or_ne x y with rfl | hx
  · obtain ⟨K, hK, -, heq⟩ := localW_spec nxt κ H x s hstop
    rw [heq]; exact hK
  · rw [localW_apply_of_ne nxt H κ y s hx]; exact h x hx

lemma foldW_stable
    (hstop : ∀ (y : V) (s : Conf V × (V → ℕ)),
      ∃ m, actives (((emitW nxt κ y)^[m] (s, [])).1.1 y) ≤ keepsW H y)
    (todo : List V) (q : (Conf V × (V → ℕ)) × List V)
    (h : ∀ x, actives (q.1.1 x) ≤ keepsW H x) (x : V) :
    actives ((todo.foldl (deliverW nxt κ H) q).1.1 x) ≤ keepsW H x := by
  induction todo generalizing q with
  | nil => exact h x
  | cons y todo ih =>
    rw [List.foldl_cons]
    refine ih _ fun z => ?_
    exact localW_stable nxt H κ y _ (hstop _ _)
      (fun w hw => by dsimp only; rw [Function.update_of_ne hw]; exact h w) z

/-! ## In the terms of `LegalW` and `runListK` -/

/-- Adding the pending particles one after the other. -/
lemma foldl_arrive (pend : List V) (η : Conf V) :
    pend.foldl (fun η y => Function.update η y (arrive (η y))) η =
      fun x => arrive^[pend.count x] (η x) := by
  induction pend generalizing η with
  | nil => rfl
  | cons y pend ih =>
    rw [List.foldl_cons, ih]
    funext x
    rcases eq_or_ne x y with rfl | hx
    · rw [Function.update_self, List.count_cons_self, Function.iterate_succ_apply]
    · rw [Function.update_of_ne hx, List.count_cons_of_ne (Ne.symm hx)]

/-- The release of `j` up to the depth `k`, from the state reached by a legal list `l0`, with the
pending particles added back, is the state reached by a legal list which extends `l0`. -/
theorem levelW_legal (α : V →₀ ℕ) (j : V) (l0 : List V)
    (hl : LegalW nxt Set.univ H α κ l0) (k : ℕ) :
    ∃ l', LegalW nxt Set.univ H α κ (l0 ++ l') ∧
      runListK nxt α κ (l0 ++ l') =
        ((levelW nxt κ H j (runListK nxt α κ l0) k).2.foldl
            (fun η y => Function.update η y (arrive (η y)))
            (levelW nxt κ H j (runListK nxt α κ l0) k).1.1,
          (levelW nxt κ H j (runListK nxt α κ l0) k).1.2) := by
  have h0 : LevelRep nxt H κ (initK α κ.1.1, fun _ => 0) (runListK nxt α κ l0) [] l0 :=
    ⟨(legalW_iff_legalFrom nxt H κ α l0).1 hl, rfl⟩
  obtain ⟨l', h1, h2⟩ := levelW_rep nxt H κ j h0 k
  refine ⟨l', (legalW_iff_legalFrom nxt H κ α _).2 h1, ?_⟩
  rw [foldl_arrive]
  exact h2

end ArwHighDim.Seeded.Lower
