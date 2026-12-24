import HighDimSeeded.Proofs.SquareUpper

/-!
The returns through the squares have at least the weights `squareSum`, up to `tau^3`.  For each
square the event `along` on the unused stacks gives a return through its three other sites.
Removing the event `bad` leaves no return through fewer sites, and the events of two squares
overlap rarely.
-/

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace SquareLower

open RetPath4
open RetReduce (LegalFrom retAt_iff held_iff_heldState held_zero_iff_visited real_past_fresh)
open SquaresRun (Hits OneArrival state_of_one sends_of_jump legalFrom_snoc runFrom_snoc Phase)
open SquareUpperProof (legal_prefix exists_hit)

variable {d : ℕ}

/-! ### The other ways back -/

/-- The ways in which the stacks of a square allow a return through fewer sites: the first site
sends back; it sends to a neighbour `y'` which sends back to it; or it sends two particles to the
second site of the square. -/
def bad (B : Site d → Bool) (v : Site d) (π : Path d) : Set (Sq_Xi d) :=
  {ξ | Sends (B (ptA v π)) (Sq_back π.2.1) (ξ.1 (ptA v π)) (ξ.2 (ptA v π))} ∪
    (⋃ g ∈ (Finset.univ.erase (Sq_back π.2.1) : Finset (Fin d × Bool)),
      {ξ | Sends (B (ptA v π)) g (ξ.1 (ptA v π)) (ξ.2 (ptA v π))} ∩
        {ξ | Sends (B (nbr (ptA v π) g)) (Sq_back g) (ξ.1 (nbr (ptA v π) g))
          (ξ.2 (nbr (ptA v π) g))}) ∪
    {ξ | B (ptA v π) = true ∧ Hit (ξ.1 (ptA v π)) (ξ.2 (ptA v π)) 0 π.2.2 ∧
      gapBit (ξ.1 (ptA v π)) 1 = false ∧ Hit (ξ.1 (ptA v π)) (ξ.2 (ptA v π)) 1 π.2.2}

/-! ### Lists of topplings -/

/-- Cut a list before the toppling number `n` of the site `x`. -/
private lemma split_at (x : Site d) (q : List (Site d)) (n : ℕ) (h : n < q.count x) :
    ∃ p r : List (Site d), q = p ++ x :: r ∧ p.count x = n := by
  obtain ⟨p, ⟨r, e⟩, hp⟩ := SquareUpperProof.exists_prefix q x n h
  exact ⟨p, r, by rw [← e, List.append_assoc]; rfl, hp⟩

/-- A site which is sent no particle keeps its state. -/
private lemma state_keep (η : Site d → Option ℕ) (ξ : Sq_Xi d) (v : Site d) (p r : List (Site d))
    (hr : v ∉ r) (h : ∀ y n, p.count y ≤ n → n < (p ++ r).count y → ¬Hits ξ v y n) :
    (runFrom η ξ (p ++ r)).1 v = (runFrom η ξ p).1 v := by
  induction r using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton r x ih =>
    have hxv : v ≠ x := fun e => hr (by rw [e]; exact List.mem_append_right _ (by simp))
    have hr' : v ∉ r := fun hm => hr (List.mem_append_left _ hm)
    have ih := ih hr' fun y n h1 h2 => h y n h1 (by
      rw [← List.append_assoc, List.count_append]; omega)
    have hno : ¬Hits ξ v x ((p ++ r).count x) := by
      refine h x _ (by rw [List.count_append]; omega) ?_
      rw [← List.append_assoc, List.count_append (l₁ := p ++ r), List.count_singleton_self]
      omega
    rw [← ih, ← List.append_assoc, runFrom_snoc, SquaresRun.runFrom_count]
    cases hI : ξ.1 x ((p ++ r).count x) with
    | none =>
      simp only [useK]
      rw [Function.update_of_ne hxv]
    | some e =>
      simp only [useK]
      split_ifs with hk
      · have he : v ≠ nbr x e := fun h => hno ⟨e, hI, hk, h.symm⟩
        rw [Function.update_of_ne he, Function.update_of_ne hxv]
      · rw [Function.update_of_ne hxv]

/-- Two jumps into one site from a neighbour, before anything else has reached the neighbour, are
its two jumps and no sleep instruction separates them. -/
private lemma two_jumps (η : Site d → Option ℕ) (ξ : Sq_Xi d) (w : Site d)
    (hw : actives (η w) = 0) (p : List (Site d)) (n1 n2 : ℕ) (h12 : n1 < n2)
    (hl : LegalFrom η ξ (p ++ [w])) (hp : p.count w = n2) (h1 : OneArrival ξ w p)
    (hn1 : ξ.1 w n1 ≠ none) (hn2 : ξ.1 w n2 ≠ none) :
    η w = none ∧ jumpAt (ξ.1 w) 0 = n1 ∧ jumpAt (ξ.1 w) 1 = n2 ∧ gapBit (ξ.1 w) 1 = false := by
  classical
  obtain ⟨hp', hx⟩ := (legalFrom_snoc η ξ p w).1 hl
  have hpos : 0 < Nat.count (fun i => ξ.1 w i ≠ none) n2 := by
    have h3 := Nat.count_strict_mono (p := fun i => ξ.1 w i ≠ none) hn1 h12
    omega
  rcases state_of_one η ξ w hw p hp' h1 with ⟨_, h0, _⟩ | ⟨_, hph⟩
  · omega
  rw [hp] at hph
  rcases hph with h | ⟨_, _, hn⟩ | ⟨_, _, hc⟩ | ⟨hη, _, hc, m, hm, hIm⟩
  · omega
  · omega
  · omega
  have hcm : Nat.count (fun i => ξ.1 w i ≠ none) m = 0 := by
    rw [hm, Nat.count_succ, ite_eq_left hIm] at hc
    omega
  have hn1m : n1 = m := by
    rcases Nat.lt_or_ge n1 m with h | h
    · have := Nat.count_strict_mono (p := fun i => ξ.1 w i ≠ none) hn1 h
      omega
    · omega
  have j0 : jumpAt (ξ.1 w) 0 = n1 := by
    have := Nat.nth_count (p := fun i => ξ.1 w i ≠ none) hIm
    rw [hcm] at this
    rw [hn1m]
    exact this
  have j1 : jumpAt (ξ.1 w) 1 = n2 := by
    have := Nat.nth_count (p := fun i => ξ.1 w i ≠ none) hn2
    rwa [hc] at this
  refine ⟨hη, j0, j1, ?_⟩
  unfold gapBit
  rw [ite_eq_right one_ne_zero, show (1 : ℕ) - 1 = 0 from rfl, j0, j1, hn1m, hm]
  simp

/-! ### A square without the other ways back gives no shorter return -/

private lemma not_adj (v : Site d) (a b c : Fin d × Bool) : nbr (nbr (nbr v a) b) c ≠ v :=
  fun h => two_ne_one v a b (Sq_back c) (by
    have := congrArg (fun x => nbr x (Sq_back c)) h
    simpa only [(Sq_nbr_back _ c (Sq_back c)).2 rfl] using this)

private lemma dir_of_hit {I : ℕ → Instr d} {c : ℕ → Bool} {n : ℕ} {g g' : Fin d × Bool}
    (h : Hit I c n g) (h' : Hit I c n g') : g = g' :=
  Sq_nbr_inj (h.1.symm.trans h'.1)

/-- No return through the first site and one more site. -/
lemma not_ret {η : Site d → Option ℕ} {v : Site d} (hη : HeldState v η) {ξ : Sq_Xi d} {π : Path d}
    (hπ : Ok π) (hs : π.1 = true) (h : ξ ∈ along (sleepers η) v π)
    (hb : ξ ∉ bad (sleepers η) v π) (e' f' : Fin d × Bool) (hf' : nbr (nbr v e') f' ≠ v) :
    ¬RetFrom η ξ v {nbr v e', nbr (nbr v e') f'} := by
  rintro ⟨l, hS, hl, hpos⟩
  replace hl : LegalFrom η ξ (v :: l) := hl
  rw [mem_along_square hπ hs] at h
  obtain ⟨hv, ha, _, _⟩ := h
  -- the first toppling of `v`
  obtain ⟨g0, h0⟩ : gapBit (ξ.1 v) 0 = false ∧ Hit (ξ.1 v) (ξ.2 v) 0 π.2.1 := by
    rcases hv with ⟨hb', h0⟩ | ⟨c, _⟩
    · exact ⟨hb'.resolve_left (by simp), h0⟩
    · exact absurd c (by simp)
  obtain ⟨hiv, hcv⟩ := hit_instr h0
  have hj0 : jumpAt (ξ.1 v) 0 = 0 := by simpa [gapBit] using g0
  rw [hj0] at hiv hcv
  set a := ptA v π with haA
  have hav : a ≠ v := Sq_nbr_ne _ _
  have s1 : (runFrom η ξ [v]).1 = useK nbr v (some π.2.1) true η := by
    have e : ([v] : List (Site d)) = [] ++ [v] := rfl
    rw [e, runFrom_snoc]
    change useK nbr v (ξ.1 v 0) (ξ.2 v 0) η = _
    rw [hiv, hcv]
  have s1v : (runFrom η ξ [v]).1 v = some 0 := by
    have hva : v ≠ nbr v π.2.1 := (SquaresRun.nbr_ne _ _).symm
    rw [s1]
    simp only [useK, ite_true]
    rw [Function.update_of_ne hva, Function.update_self, hη.1]
    rfl
  have s1o : ∀ x, x ≠ v → x ≠ a → (runFrom η ξ [v]).1 x = η x := by
    intro x h1 h2
    have h2' : x ≠ nbr v π.2.1 := h2
    rw [s1]
    simp only [useK, ite_true]
    rw [Function.update_of_ne h2', Function.update_of_ne h1]
  have hvl : v ∉ l := by
    intro hm
    rcases hS v hm with e | e
    · exact (SquaresRun.nbr_ne _ _).symm e
    · exact hf' (Set.mem_singleton_iff.1 e).symm
  have hcv1 : (v :: l).count v = 1 := by
    rw [List.count_cons_self, List.count_eq_zero.2 hvl]
  -- the first toppling after `v` is at `a`
  obtain ⟨x, l1, hl1⟩ : ∃ x l1, l = x :: l1 := by
    cases l with
    | nil =>
      rw [s1v] at hpos
      simp [actives] at hpos
    | cons x l1 => exact ⟨x, l1, rfl⟩
  have hxa : x = a := by
    by_contra hxa
    have hxv : x ≠ v := fun e => hvl (by rw [hl1, e]; exact List.mem_cons_self ..)
    have h2 := ((legalFrom_snoc η ξ [v] x).1 (legal_prefix η ξ [v, x] l1 (by
      rw [hl1] at hl; exact hl))).2
    rw [s1o x hxv hxa, hη.2 x hxv] at h2
    omega
  have haS : a ∈ ({nbr v e', nbr (nbr v e') f'} : Set (Site d)) :=
    hS a (by rw [hl1, ← hxa]; exact List.mem_cons_self ..)
  have he : a = nbr v e' := by
    rcases haS with e | e
    · exact e
    · exact absurd (Set.mem_singleton_iff.1 e).symm (two_ne_one v e' f' π.2.1)
  have he' : π.2.1 = e' := Sq_nbr_inj he
  subst he'
  have hf : f' ≠ Sq_back π.2.1 := fun e => hf' (by rw [e]; exact nbr_nbr_back v π.2.1)
  set y' := nbr a f' with hy'
  have hy'v : y' ≠ v := hf'
  have hy'a : y' ≠ a := Sq_nbr_ne _ _
  have hS' : ∀ z ∈ v :: l, z = v ∨ z = a ∨ z = y' := by
    intro z hz
    rcases List.mem_cons.1 hz with hz | hz
    · exact Or.inl hz
    rcases hS z hz with e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Set.mem_singleton_iff.1 e))
  have hin : ∀ (q : List (Site d)), (∀ z ∈ q, z ∈ v :: l) → ∀ (w z : Site d) (n : ℕ),
      n < q.count z → Hits ξ w z n → z = v ∨ z = a ∨ z = y' := by
    intro q hq w z n hn _
    exact hS' z (hq z (List.count_pos_iff.1 (by omega)))
  -- neither `v` nor a site sends to itself or across two steps
  have hself : ∀ w n, ¬Hits ξ w w n := by
    rintro w n ⟨g, _, _, e⟩
    exact Sq_nbr_ne w g e
  have hvy' : ∀ n, ¬Hits ξ y' v n := by
    rintro n ⟨g, _, _, e⟩
    exact two_ne_one v π.2.1 f' g e.symm
  have hy'v' : ∀ n, ¬Hits ξ v y' n := by
    rintro n ⟨g, _, _, e⟩
    exact not_adj v π.2.1 f' g e
  -- some toppling sends a particle back to `v`, and it is at `a`
  obtain ⟨z, n, hn1, hn2, hh⟩ : ∃ z n, [v].count z ≤ n ∧ n < (v :: l).count z ∧ Hits ξ v z n := by
    by_contra hcon
    have := state_keep η ξ v [v] l hvl fun z n h1 h2 hh => hcon ⟨z, n, h1, h2, hh⟩
    rw [List.singleton_append] at this
    rw [this, s1v] at hpos
    simp [actives] at hpos
  have hza : z = a := by
    rcases hin _ (fun _ h => h) v z n hn2 hh with e | e | e
    · subst e
      exact absurd hh (hself _ _)
    · exact e
    · subst e
      exact absurd hh (hy'v' _)
  subst hza
  obtain ⟨g1, hg1, hg1c, hg1v⟩ := hh
  have hg1b : g1 = Sq_back π.2.1 := (Sq_nbr_back v π.2.1 g1).1 hg1v
  have haη : actives (η a) = 0 := hη.2 a hav
  have hy'η : actives (η y') = 0 := hη.2 y' hy'v
  by_cases hback : ∃ m, m < (v :: l).count y' ∧ Hits ξ a y' m
  swap
  · -- nothing comes to `a` from `y'`: the jump back to `v` is one of the two allowed
    obtain ⟨p, r, e, hp⟩ := split_at a (v :: l) n hn2
    have hleg : LegalFrom η ξ (p ++ [a]) := by
      refine legal_prefix η ξ (p ++ [a]) r ?_
      rw [List.append_assoc, List.singleton_append, ← e]; exact hl
    have hsub : ∀ z ∈ p, z ∈ v :: l := fun z hz => by rw [e]; exact List.mem_append_left _ hz
    have hle : ∀ z, p.count z ≤ (v :: l).count z := fun z => by
      rw [e, List.count_append]; omega
    have h1 : OneArrival ξ a p := by
      have key : ∀ z m, m < p.count z → Hits ξ a z m → z = v ∧ m = 0 := by
        intro z m hm hh
        rcases hin p hsub a z m hm hh with e1 | e1 | e1
        · subst e1
          have := hle z
          rw [hcv1] at this
          exact ⟨rfl, by omega⟩
        · subst e1
          exact absurd hh (hself _ _)
        · subst e1
          exact absurd ⟨m, hm.trans_le (hle _), hh⟩ hback
      intro z m z' m' hm hm' hh hh'
      obtain ⟨e1, e2⟩ := key z m hm hh
      obtain ⟨e3, e4⟩ := key z' m' hm' hh'
      exact ⟨e1.trans e3.symm, e2.trans e4.symm⟩
    have := sends_of_jump η ξ p a hleg haη h1 g1 (by rw [hp]; exact hg1) (by rw [hp]; exact hg1c)
    rw [hg1b] at this
    exact hb (Or.inl (Or.inl this))
  -- the first toppling of `y'` which sends to `a`
  classical
  have hmin := Nat.find_spec hback
  set m := Nat.find hback with hm
  obtain ⟨p, r, e, hp⟩ := split_at y' (v :: l) m hmin.1
  have hleg : LegalFrom η ξ (p ++ [y']) := by
    refine legal_prefix η ξ (p ++ [y']) r ?_
    rw [List.append_assoc, List.singleton_append, ← e]; exact hl
  have hpl : LegalFrom η ξ p := legal_prefix η ξ p _ hleg
  have hsub : ∀ z ∈ p, z ∈ v :: l := fun z hz => by rw [e]; exact List.mem_append_left _ hz
  have hle : ∀ z, p.count z ≤ (v :: l).count z := fun z => by rw [e, List.count_append]; omega
  have hearly : ∀ k, k < p.count y' → ¬Hits ξ a y' k := fun k hk hh =>
    Nat.find_min hback (show k < m by omega) ⟨hk.trans_le (hle _), hh⟩
  -- before it only `v` has sent to `a`
  have h1a : ∀ p' : List (Site d), (∀ z, p'.count z ≤ p.count z) → OneArrival ξ a p' := by
    intro p' hp'
    have key : ∀ z k, k < p'.count z → Hits ξ a z k → z = v ∧ k = 0 := by
      intro z k hk hh
      have hk' := hk.trans_le (hp' z)
      rcases hin p hsub a z k hk' hh with e1 | e1 | e1
      · subst e1
        have := hle z
        rw [hcv1] at this
        exact ⟨rfl, by omega⟩
      · subst e1
        exact absurd hh (hself _ _)
      · subst e1
        exact absurd hh (hearly k hk')
    intro z k z' k' hk hk' hh hh'
    obtain ⟨e1, e2⟩ := key z k hk hh
    obtain ⟨e3, e4⟩ := key z' k' hk' hh'
    exact ⟨e1.trans e3.symm, e2.trans e4.symm⟩
  -- only `a` sends to `y'`
  have hfrom : ∀ z k, k < p.count z → Hits ξ y' z k → z = a := by
    intro z k hk hh
    rcases hin p hsub y' z k hk hh with e1 | e1 | e1
    · subst e1
      exact absurd hh (hvy' _)
    · exact e1
    · subst e1
      exact absurd hh (hself _ _)
  obtain ⟨g2, hg2, hg2c, hg2a⟩ := hmin.2
  have hg2b : g2 = Sq_back f' := (Sq_nbr_back a f' g2).1 hg2a
  by_cases h1y : OneArrival ξ y' p
  · -- `y'` has one particle when it sends back
    have hy' := sends_of_jump η ξ p y' hleg hy'η h1y g2 (by rw [hp]; exact hg2)
      (by rw [hp]; exact hg2c)
    obtain ⟨z, k, hk, hh⟩ := exists_hit η ξ y' hy'η p hleg
    have := hfrom z k hk hh
    subst this
    obtain ⟨g3, hg3, hg3c, hg3y⟩ := hh
    have hg3b : g3 = f' := Sq_nbr_inj hg3y
    obtain ⟨p1, r1, e1, hp1⟩ := split_at a p k hk
    have hleg1 : LegalFrom η ξ (p1 ++ [a]) := by
      refine legal_prefix η ξ (p1 ++ [a]) r1 ?_
      rw [List.append_assoc, List.singleton_append, ← e1]; exact hpl
    have h11 : OneArrival ξ a p1 := h1a p1 fun z => by rw [e1, List.count_append]; omega
    have ha' := sends_of_jump η ξ p1 a hleg1 haη h11 g3 (by rw [hp1]; exact hg3)
      (by rw [hp1]; exact hg3c)
    rw [hg3b] at ha'
    rw [hg2b] at hy'
    refine hb (Or.inl (Or.inr ?_))
    exact Set.mem_biUnion (x := f') (Finset.mem_erase.2 ⟨hf, Finset.mem_univ _⟩) ⟨ha', hy'⟩
  · -- `a` has sent twice to `y'`
    have htwo : ∃ n1 n2, n1 < n2 ∧ n2 < p.count a ∧ Hits ξ y' a n1 ∧ Hits ξ y' a n2 := by
      by_contra hcon
      refine h1y fun z k z' k' hk hk' hh hh' => ?_
      have e1 := hfrom z k hk hh
      have e2 := hfrom z' k' hk' hh'
      rw [e1] at hk hh
      rw [e2] at hk' hh'
      refine ⟨e1.trans e2.symm, ?_⟩
      rcases lt_trichotomy k k' with h | h | h
      · exact absurd ⟨k, k', h, hk', hh, hh'⟩ hcon
      · exact h
      · exact absurd ⟨k', k, h, hk, hh', hh⟩ hcon
    obtain ⟨n1, n2, h12, hn2p, ⟨g3, hg3, hg3c, hg3y⟩, ⟨g4, hg4, hg4c, hg4y⟩⟩ := htwo
    have hg3b : g3 = f' := Sq_nbr_inj hg3y
    have hg4b : g4 = f' := Sq_nbr_inj hg4y
    obtain ⟨p2, r2, e2, hp2⟩ := split_at a p n2 hn2p
    have hleg2 : LegalFrom η ξ (p2 ++ [a]) := by
      refine legal_prefix η ξ (p2 ++ [a]) r2 ?_
      rw [List.append_assoc, List.singleton_append, ← e2]; exact hpl
    have h12' : OneArrival ξ a p2 := h1a p2 fun z => by rw [e2, List.count_append]; omega
    obtain ⟨hηa, j0, j1, hgap⟩ := two_jumps η ξ a haη p2 n1 n2 h12 hleg2 hp2 h12'
      (by rw [hg3]; simp) (by rw [hg4]; simp)
    have d0 : Hit (ξ.1 a) (ξ.2 a) 0 f' := by
      unfold Hit
      rw [j0]
      refine ⟨?_, hg3c⟩
      rw [Gap.jumpDir_eq, j0, hg3, hg3b]
      rfl
    have d1 : Hit (ξ.1 a) (ξ.2 a) 1 f' := by
      unfold Hit
      rw [j1]
      refine ⟨?_, hg4c⟩
      rw [Gap.jumpDir_eq, j1, hg4, hg4b]
      rfl
    have hff : f' = π.2.2 := by
      rcases ha with ⟨_, h⟩ | ⟨_, _, h⟩
      · exact dir_of_hit d0 h
      · exact dir_of_hit d1 h
    rw [hff] at d0 d1
    exact hb (Or.inr ⟨decide_eq_true hηa, d0, hgap, d1⟩)

/-! ### Probabilities -/

/-- Different sites are independent: a bound from one condition at each of them. -/
private lemma le_sites {n : ℕ} {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : Fin n → Site d) (hs : (List.ofFn s).Nodup)
    (S : Fin n → Set (Jumps d)) (hS : ∀ i, MeasurableSet (S i)) (b : Fin n → ℝ)
    (hb : ∀ i, (siteLaw d lam p).real (S i) ≤ b i) (E : Set (Sq_Xi d))
    (hE : ∀ ξ ∈ E, ∀ i, read (ξ.1 (s i)) (ξ.2 (s i)) ∈ S i) :
    (stackLaw d lam p).real E ≤ ∏ i, b i := by
  classical
  have := prob_stack (d := d) hd hlam p
  have hi : Function.Injective s := List.nodup_ofFn.1 hs
  set A : Site d → Set (Jumps d) := fun x => ⋂ (i) (_ : s i = x), S i with hA
  have hAs : ∀ i, A (s i) = S i := fun i => by
    ext t
    simp only [hA, Set.mem_iInter]
    exact ⟨fun h => h i rfl, fun h j hj => by rw [hi hj]; exact h⟩
  have hAm : ∀ x, MeasurableSet (A x) := fun x =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hS i
  have hsub : E ⊆ {ξ | ∀ x ∈ Finset.univ.image s, read (ξ.1 x) (ξ.2 x) ∈ A x} := by
    intro ξ h x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    rw [hAs]
    exact hE ξ h i
  refine (measureReal_mono hsub).trans ?_
  rw [prod_sites hd hlam hp _ A hAm, Finset.prod_image hi.injOn]
  refine Finset.prod_le_prod₀ (fun i _ => measureReal_nonneg) fun i _ => ?_
  rw [hAs]
  exact hb i

/-- A lower bound for a union from the sets and their intersections two by two. -/
private lemma sum_sub_le {α ι : Type*} [MeasurableSpace α] [DecidableEq ι] (μ : Measure α)
    [IsFiniteMeasure μ] (A : ι → Set α) (hA : ∀ i, MeasurableSet (A i)) (s : Finset ι) :
    ∑ i ∈ s, μ.real (A i) - ∑ i ∈ s, ∑ j ∈ s.erase i, μ.real (A i ∩ A j)
      ≤ μ.real (⋃ i ∈ s, A i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hU := measureReal_union_add_inter (μ := μ) (s := A a) (t := ⋃ i ∈ s, A i)
      (s.measurableSet_biUnion fun i _ => hA i)
      (measure_ne_top _ _) (measure_ne_top _ _)
    have hI : μ.real (A a ∩ ⋃ i ∈ s, A i) ≤ ∑ j ∈ s, μ.real (A a ∩ A j) := by
      rw [Set.inter_iUnion₂]
      exact measureReal_biUnion_finset_le _ _
    have h2 : ∑ i ∈ s, ∑ j ∈ s.erase i, μ.real (A i ∩ A j)
        ≤ ∑ i ∈ s, ∑ j ∈ (insert a s).erase i, μ.real (A i ∩ A j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset_erase i (Finset.subset_insert a s))
        fun _ _ _ => measureReal_nonneg
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.set_biUnion_insert,
      Finset.erase_insert ha]
    linarith

section Square

variable {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1)
  (B : Site d → Bool) (v : Site d)
include hd hlam hp

private lemma empty_le (g : Fin d × Bool) :
    (siteLaw d lam p).real (sendsSet false g) ≤ p * tauOf d := by
  have hq : 0 ≤ p * tauOf d := mul_nonneg hp.1 (Sq_tau_pos d hd).le
  rw [sends_real hd hlam hp]
  simpa using mul_le_of_le_one_right hq (uOf_le_one hlam)

/-- A square together with the other ways back costs a fifth power. -/
private lemma bad_le {π : Path d} (h : Ok π) (hs : π.1 = true) :
    (stackLaw d lam p).real (along B v π ∩ bad B v π) ≤ 36 * (p * tauOf d) ^ 5 := by
  classical
  have := prob_stack (d := d) hd hlam p
  set q := p * tauOf d with hq
  have hq0 : 0 ≤ q := mul_nonneg hp.1 (Sq_tau_pos d hd).le
  have hfe : π.2.2.1 ≠ π.2.1.1 := by simpa [Ok, hs] using h
  have hfb : π.2.2 ≠ Sq_back π.2.1 := fun e => hfe (by rw [e]; rfl)
  have hav : ptA v π ≠ v := Sq_nbr_ne _ _
  have hyv : ptY v π ≠ v := h.y_ne_v v
  have hkv : ptK v π ≠ v := Sq_nbr_ne _ _
  have hya : ptY v π ≠ ptA v π := Sq_nbr_ne _ _
  have hka : ptK v π ≠ ptA v π := k_ne_a h hs v
  have hyk : ptY v π ≠ ptK v π := y_ne_k v π
  have h4 : (List.ofFn ![v, ptA v π, ptY v π, ptK v π]).Nodup := by
    simp [List.ofFn_succ, hav.symm, hyv.symm, hkv.symm, hya.symm, hka.symm, hyk]
  have h1q : ∀ b g, (siteLaw d lam p).real (sendsSet b g) ≤ 2 * q := fun b g =>
    sends_le hd hlam hp b g
  have hmem : ∀ ξ ∈ along B v π,
      Sends false π.2.1 (ξ.1 v) (ξ.2 v) ∧
      Sends (B (ptA v π)) π.2.2 (ξ.1 (ptA v π)) (ξ.2 (ptA v π)) ∧
      Sends (B (ptY v π)) (Sq_back π.2.1) (ξ.1 (ptY v π)) (ξ.2 (ptY v π)) ∧
      Sends (B (ptK v π)) (Sq_back π.2.2) (ξ.1 (ptK v π)) (ξ.2 (ptK v π)) :=
    fun ξ hξ => (mem_along_square h hs ξ).1 hξ
  set X1 : Set (Sq_Xi d) := along B v π ∩
    {ξ | Sends (B (ptA v π)) (Sq_back π.2.1) (ξ.1 (ptA v π)) (ξ.2 (ptA v π))} with hX1
  set X2 : Fin d × Bool → Set (Sq_Xi d) := fun g => along B v π ∩
    ({ξ | Sends (B (ptA v π)) g (ξ.1 (ptA v π)) (ξ.2 (ptA v π))} ∩
      {ξ | Sends (B (nbr (ptA v π) g)) (Sq_back g) (ξ.1 (nbr (ptA v π) g))
        (ξ.2 (nbr (ptA v π) g))}) with hX2
  set X3 : Set (Sq_Xi d) := along B v π ∩
    {ξ | B (ptA v π) = true ∧ Hit (ξ.1 (ptA v π)) (ξ.2 (ptA v π)) 0 π.2.2 ∧
      gapBit (ξ.1 (ptA v π)) 1 = false ∧ Hit (ξ.1 (ptA v π)) (ξ.2 (ptA v π)) 1 π.2.2} with hX3
  have hsub : along B v π ∩ bad B v π
      ⊆ X1 ∪ (⋃ g ∈ (Finset.univ.erase (Sq_back π.2.1) : Finset (Fin d × Bool)), X2 g) ∪ X3 := by
    rintro ξ ⟨ha, (h1 | h2) | h3⟩
    · exact Or.inl (Or.inl ⟨ha, h1⟩)
    · obtain ⟨g, hg, h2⟩ := Set.mem_iUnion₂.1 h2
      exact Or.inl (Or.inr (Set.mem_biUnion hg ⟨ha, h2⟩))
    · exact Or.inr ⟨ha, h3⟩
  have b1 : (stackLaw d lam p).real X1 ≤ 8 * q ^ 5 := by
    refine (le_sites hd hlam hp _ h4
      ![sendsSet false π.2.1,
        sendsSet (B (ptA v π)) π.2.2 ∩ sendsSet (B (ptA v π)) (Sq_back π.2.1),
        sendsSet (B (ptY v π)) (Sq_back π.2.1), sendsSet (B (ptK v π)) (Sq_back π.2.2)]
      ?_ ![q, 2 * q ^ 2, 2 * q, 2 * q] ?_ X1 ?_).trans (le_of_eq ?_)
    · simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        IsEmpty.forall_iff, and_true]
      exact ⟨meas_sends _ _, (meas_sends _ _).inter (meas_sends _ _), meas_sends _ _,
        meas_sends _ _⟩
    · simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        IsEmpty.forall_iff, and_true]
      exact ⟨empty_le hd hlam hp _, sends_two hd hlam hp _ hfb, h1q _ _, h1q _ _⟩
    · rintro ξ ⟨ha, h1⟩
      obtain ⟨m0, m1, m2, m3⟩ := hmem ξ ha
      simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        IsEmpty.forall_iff, and_true]
      exact ⟨(read_mem_sends _ _ _ _).2 m0,
        ⟨(read_mem_sends _ _ _ _).2 m1, (read_mem_sends _ _ _ _).2 h1⟩,
        (read_mem_sends _ _ _ _).2 m2, (read_mem_sends _ _ _ _).2 m3⟩
    · simp only [Fin.prod_univ_four, Matrix.cons_val]
      ring
  have b2 : ∀ g ∈ (Finset.univ.erase (Sq_back π.2.1) : Finset (Fin d × Bool)),
      (stackLaw d lam p).real (X2 g)
        ≤ (if g = π.2.2 then 8 * q ^ 5 else 0) + 16 * q ^ 6 := by
    intro g hg
    have hgb : g ≠ Sq_back π.2.1 := (Finset.mem_erase.1 hg).1
    by_cases hgf : g = π.2.2
    · rw [ite_eq_left hgf]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      have hne : Sq_back π.2.1 ≠ Sq_back π.2.2 := fun e =>
        hfe (congrArg Prod.fst e).symm
      refine (le_sites hd hlam hp _ h4
        ![sendsSet false π.2.1, sendsSet (B (ptA v π)) π.2.2,
          sendsSet (B (ptY v π)) (Sq_back π.2.1) ∩ sendsSet (B (ptY v π)) (Sq_back π.2.2),
          sendsSet (B (ptK v π)) (Sq_back π.2.2)]
        ?_ ![q, 2 * q, 2 * q ^ 2, 2 * q] ?_ (X2 g) ?_).trans (le_of_eq ?_)
      · simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
          IsEmpty.forall_iff, and_true]
        exact ⟨meas_sends _ _, meas_sends _ _, (meas_sends _ _).inter (meas_sends _ _),
          meas_sends _ _⟩
      · simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
          IsEmpty.forall_iff, and_true]
        exact ⟨empty_le hd hlam hp _, h1q _ _, sends_two hd hlam hp _ hne, h1q _ _⟩
      · rintro ξ ⟨ha, _, h2⟩
        obtain ⟨m0, m1, m2, m3⟩ := hmem ξ ha
        rw [Set.mem_ofPred_eq, hgf] at h2
        simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
          IsEmpty.forall_iff, and_true]
        exact ⟨(read_mem_sends _ _ _ _).2 m0, (read_mem_sends _ _ _ _).2 m1,
          ⟨(read_mem_sends _ _ _ _).2 m2, (read_mem_sends _ _ _ _).2 h2⟩,
          (read_mem_sends _ _ _ _).2 m3⟩
      · simp only [Fin.prod_univ_four, Matrix.cons_val]
        ring
    · rw [ite_eq_right hgf, zero_add]
      set z := nbr (ptA v π) g with hz
      have hzv : z ≠ v := fun e => hgb ((Sq_nbr_back v π.2.1 g).1 e)
      have hza : z ≠ ptA v π := Sq_nbr_ne _ _
      have hzy : z ≠ ptY v π := fun e => hgf (Sq_nbr_inj e)
      have hzk : z ≠ ptK v π := two_ne_one v π.2.1 g π.2.2
      have h5 : (List.ofFn ![v, ptA v π, ptY v π, ptK v π, z]).Nodup := by
        simp [List.ofFn_succ, hav.symm, hyv.symm, hkv.symm, hya.symm, hka.symm, hyk, hzv.symm,
          hza.symm, hzy.symm, hzk.symm]
      refine (le_sites hd hlam hp _ h5
        ![sendsSet false π.2.1,
          sendsSet (B (ptA v π)) π.2.2 ∩ sendsSet (B (ptA v π)) g,
          sendsSet (B (ptY v π)) (Sq_back π.2.1), sendsSet (B (ptK v π)) (Sq_back π.2.2),
          sendsSet (B z) (Sq_back g)]
        ?_ ![q, 2 * q ^ 2, 2 * q, 2 * q, 2 * q] ?_ (X2 g) ?_).trans (le_of_eq ?_)
      · simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
          IsEmpty.forall_iff, and_true]
        exact ⟨meas_sends _ _, (meas_sends _ _).inter (meas_sends _ _), meas_sends _ _,
          meas_sends _ _, meas_sends _ _⟩
      · simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
          IsEmpty.forall_iff, and_true]
        exact ⟨empty_le hd hlam hp _, sends_two hd hlam hp _ (Ne.symm hgf), h1q _ _, h1q _ _,
          h1q _ _⟩
      · rintro ξ ⟨ha, h1, h2⟩
        obtain ⟨m0, m1, m2, m3⟩ := hmem ξ ha
        simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
          IsEmpty.forall_iff, and_true]
        exact ⟨(read_mem_sends _ _ _ _).2 m0,
          ⟨(read_mem_sends _ _ _ _).2 m1, (read_mem_sends _ _ _ _).2 h1⟩,
          (read_mem_sends _ _ _ _).2 m2, (read_mem_sends _ _ _ _).2 m3,
          (read_mem_sends _ _ _ _).2 h2⟩
      · simp only [Fin.prod_univ_five, Matrix.cons_val]
        ring
  have b3 : (stackLaw d lam p).real X3 ≤ 4 * q ^ 5 := by
    refine (le_sites hd hlam hp _ h4
      ![sendsSet false π.2.1, cyl (hit π.2.2) (noGap ∩ hit π.2.2) Set.univ,
        sendsSet (B (ptY v π)) (Sq_back π.2.1), sendsSet (B (ptK v π)) (Sq_back π.2.2)]
      ?_ ![q, q ^ 2, 2 * q, 2 * q] ?_ X3 ?_).trans (le_of_eq ?_)
    · simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        IsEmpty.forall_iff, and_true]
      exact ⟨meas_sends _ _, meas_cyl _ _ _, meas_sends _ _, meas_sends _ _⟩
    · simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        IsEmpty.forall_iff, and_true]
      exact ⟨empty_le hd hlam hp _, by
        rw [cyl_real, probReal_univ, mul_one, cell_hit hd hp, cell_noGap_hit hd hlam hp, sq]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hq0 (uOf_le_one hlam)) hq0,
        h1q _ _, h1q _ _⟩
    · rintro ξ ⟨ha, _, e0, e1, e2⟩
      obtain ⟨m0, m1, m2, m3⟩ := hmem ξ ha
      simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        IsEmpty.forall_iff, and_true]
      exact ⟨(read_mem_sends _ _ _ _).2 m0,
        ⟨(read_mem_hit _ _ _ _).2 e0,
          ⟨(read_mem_noGap _ _ _).2 e1, (read_mem_hit _ _ _ _).2 e2⟩, Set.mem_univ _⟩,
        (read_mem_sends _ _ _ _).2 m2, (read_mem_sends _ _ _ _).2 m3⟩
    · simp only [Fin.prod_univ_four, Matrix.cons_val]
      ring
  have hcard : ((Finset.univ.erase (Sq_back π.2.1) : Finset (Fin d × Bool)).card : ℝ) * q
      ≤ 1 := by
    have h1 : (Finset.univ.erase (Sq_back π.2.1) : Finset (Fin d × Bool)).card ≤ 2 * d := by
      refine (Finset.card_le_univ _).trans (le_of_eq ?_)
      simp [mul_comm]
    have h2 : (2 * (d : ℝ)) * tauOf d = 1 := by
      unfold tauOf
      have : (0 : ℝ) < d := by exact_mod_cast hd
      field_simp
    have h3 : ((Finset.univ.erase (Sq_back π.2.1) : Finset (Fin d × Bool)).card : ℝ)
        ≤ 2 * (d : ℝ) := by exact_mod_cast h1
    refine (mul_le_mul_of_nonneg_right h3 hq0).trans ?_
    rw [hq, mul_left_comm, h2, mul_one]
    exact hp.2
  have b2' : (stackLaw d lam p).real
      (⋃ g ∈ (Finset.univ.erase (Sq_back π.2.1) : Finset (Fin d × Bool)), X2 g)
        ≤ 24 * q ^ 5 := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum b2).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_erase.2 ⟨hfb, Finset.mem_univ _⟩)]
    have := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 16 * q ^ 5 by positivity)
    nlinarith [this]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  refine (add_le_add ((measureReal_union_le _ _).trans (add_le_add b1 b2')) b3).trans
    (le_of_eq ?_)
  ring

/-- Two squares overlap rarely: not at all if the first steps differ. -/
private lemma pair_le {π π' : Path d} (h : Ok π) (h' : Ok π') (hs : π.1 = true)
    (hs' : π'.1 = true) (hne : π ≠ π') :
    (stackLaw d lam p).real (along B v π ∩ along B v π')
      ≤ if π.2.1 = π'.2.1 then 32 * (p * tauOf d) ^ 7 else 0 := by
  have := prob_stack (d := d) hd hlam p
  set q := p * tauOf d with hq
  have hq0 : 0 ≤ q := mul_nonneg hp.1 (Sq_tau_pos d hd).le
  by_cases he : π.2.1 = π'.2.1
  swap
  · rw [ite_eq_right he]
    have e : along B v π ∩ along B v π' = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ξ ⟨h1, h2⟩ => he ?_
      rcases ((mem_along_square h hs ξ).1 h1).1 with ⟨_, a⟩ | ⟨c, _⟩
      swap
      · exact absurd c (by simp)
      rcases ((mem_along_square h' hs' ξ).1 h2).1 with ⟨_, b⟩ | ⟨c, _⟩
      swap
      · exact absurd c (by simp)
      exact dir_of_hit a b
    rw [e, measureReal_empty]
  rw [ite_eq_left he]
  have hff : π.2.2 ≠ π'.2.2 := fun e =>
    hne (Prod.ext (hs.trans hs'.symm) (Prod.ext he e))
  have hA : ptA v π' = ptA v π := by simp only [ptA, he]
  have hav : ptA v π ≠ v := Sq_nbr_ne _ _
  have hyv : ptY v π ≠ v := h.y_ne_v v
  have hkv : ptK v π ≠ v := Sq_nbr_ne _ _
  have hya : ptY v π ≠ ptA v π := Sq_nbr_ne _ _
  have hka : ptK v π ≠ ptA v π := k_ne_a h hs v
  have hyk : ptY v π ≠ ptK v π := y_ne_k v π
  have hyv' : ptY v π' ≠ v := h'.y_ne_v v
  have hkv' : ptK v π' ≠ v := Sq_nbr_ne _ _
  have hya' : ptY v π' ≠ ptA v π := hA ▸ Sq_nbr_ne _ _
  have hka' : ptK v π' ≠ ptA v π := hA ▸ k_ne_a h' hs' v
  have hyk' : ptY v π' ≠ ptK v π' := y_ne_k v π'
  have hyy : ptY v π ≠ ptY v π' := fun e => hff (Sq_nbr_inj (v := ptA v π) (by
    simpa only [ptY, ptA, he] using e))
  have hkk : ptK v π ≠ ptK v π' := fun e => hff (Sq_nbr_inj e)
  have hyk1 : ptY v π ≠ ptK v π' := two_ne_one v π.2.1 π.2.2 π'.2.2
  have hyk2 : ptY v π' ≠ ptK v π := two_ne_one v π'.2.1 π'.2.2 π.2.2
  have h6 : (List.ofFn ![v, ptA v π, ptY v π, ptK v π, ptY v π', ptK v π']).Nodup := by
    simp [List.ofFn_succ, hav.symm, hyv.symm, hkv.symm, hya.symm, hka.symm, hyk, hyv'.symm,
      hkv'.symm, hya'.symm, hka'.symm, hyk', hyy, hkk, hyk1, hyk2.symm]
  have h1q : ∀ b g, (siteLaw d lam p).real (sendsSet b g) ≤ 2 * q := fun b g =>
    sends_le hd hlam hp b g
  refine (le_sites hd hlam hp _ h6
    ![sendsSet false π.2.1,
      sendsSet (B (ptA v π)) π.2.2 ∩ sendsSet (B (ptA v π)) π'.2.2,
      sendsSet (B (ptY v π)) (Sq_back π.2.1), sendsSet (B (ptK v π)) (Sq_back π.2.2),
      sendsSet (B (ptY v π')) (Sq_back π'.2.1), sendsSet (B (ptK v π')) (Sq_back π'.2.2)]
    ?_ ![q, 2 * q ^ 2, 2 * q, 2 * q, 2 * q, 2 * q] ?_ (along B v π ∩ along B v π') ?_).trans
    (le_of_eq ?_)
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.forall_iff, and_true]
    exact ⟨meas_sends _ _, (meas_sends _ _).inter (meas_sends _ _), meas_sends _ _,
      meas_sends _ _, meas_sends _ _, meas_sends _ _⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.forall_iff, and_true]
    exact ⟨empty_le hd hlam hp _, sends_two hd hlam hp _ hff, h1q _ _, h1q _ _, h1q _ _,
      h1q _ _⟩
  · rintro ξ ⟨h1, h2⟩
    obtain ⟨m0, m1, m2, m3⟩ := (mem_along_square h hs ξ).1 h1
    obtain ⟨_, n1, n2, n3⟩ := (mem_along_square h' hs' ξ).1 h2
    rw [hA] at n1
    simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.forall_iff, and_true]
    exact ⟨(read_mem_sends _ _ _ _).2 m0,
      ⟨(read_mem_sends _ _ _ _).2 m1, (read_mem_sends _ _ _ _).2 n1⟩,
      (read_mem_sends _ _ _ _).2 m2, (read_mem_sends _ _ _ _).2 m3,
      (read_mem_sends _ _ _ _).2 n2, (read_mem_sends _ _ _ _).2 n3⟩
  · simp only [Fin.prod_univ_six, Matrix.cons_val]
    ring

/-- Without the other ways back the squares still have their weights, up to `tau^3`. -/
private lemma stack_bound :
    (∑ e : Fin d × Bool, ∑ f : Fin d × Bool,
        if f.1 = e.1 then 0 else weight lam p B v (true, e, f)) - 80 * tauOf d ^ 3
      ≤ (stackLaw d lam p).real
        (⋃ c ∈ (Finset.univ.filter fun c : (Fin d × Bool) × (Fin d × Bool) => c.2.1 ≠ c.1.1),
          (along B v (true, c.1, c.2) \ bad B v (true, c.1, c.2))) := by
  classical
  have := prob_stack (d := d) hd hlam p
  set q := p * tauOf d with hq
  set τ := tauOf d with hτ
  have hτ0 : 0 ≤ τ := (Sq_tau_pos d hd).le
  have hτ2 : τ ≤ 1 / 2 := Sq_tau_le d hd
  have hq0 : 0 ≤ q := mul_nonneg hp.1 hτ0
  have hqτ : q ≤ τ := mul_le_of_le_one_left hτ0 hp.2
  have hτD : (2 * (d : ℝ)) * τ = 1 := by
    rw [hτ]
    unfold tauOf
    have : (0 : ℝ) < d := by exact_mod_cast hd
    field_simp
  set P := Finset.univ.filter fun c : (Fin d × Bool) × (Fin d × Bool) => c.2.1 ≠ c.1.1 with hP
  set A : (Fin d × Bool) × (Fin d × Bool) → Set (Sq_Xi d) := fun c =>
    along B v (true, c.1, c.2) with hA
  have hok : ∀ c ∈ P, Ok ((true, c.1, c.2) : Path d) := fun c hc => by
    simpa [Ok, hP] using hc
  have hsum : (∑ e : Fin d × Bool, ∑ f : Fin d × Bool,
      if f.1 = e.1 then 0 else weight lam p B v (true, e, f))
        = ∑ c ∈ P, weight lam p B v (true, c.1, c.2) := by
    rw [hP, Finset.sum_filter]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    rw [ite_not]
  have hPc : (P.card : ℝ) ≤ (2 * (d : ℝ)) ^ 2 := by
    have : P.card ≤ (2 * d) ^ 2 := by
      refine (Finset.card_le_univ _).trans (le_of_eq ?_)
      simp [sq, mul_comm]
    exact_mod_cast this
  have hscale : ∀ x : ℝ, 0 ≤ x → (P.card : ℝ) * (τ ^ 2 * x) ≤ x := by
    intro x hx
    refine (mul_le_mul_of_nonneg_right hPc (by positivity)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← mul_pow, hτD, one_pow, one_mul]
  -- the weights
  have hu0 := uOf_nonneg hlam
  have hu1 := uOf_le_one hlam
  have hw0 : ∀ c : (Fin d × Bool) × (Fin d × Bool), 0 ≤ weight lam p B v (true, c.1, c.2) := by
    intro c
    unfold weight
    rw [ite_eq_left rfl]
    positivity
  have hw : ∀ c : (Fin d × Bool) × (Fin d × Bool),
      weight lam p B v (true, c.1, c.2) ≤ τ ^ 2 * (8 * τ ^ 2) := by
    intro c
    unfold weight
    rw [ite_eq_left rfl]
    have hb : ∀ b : Bool, uOf lam + (b.toNat : ℝ) ≤ 2 := fun b => by
      cases b <;> simp <;> linarith
    have hb0 : ∀ b : Bool, 0 ≤ uOf lam + (b.toNat : ℝ) := fun b => by positivity
    have h3 : ∀ b1 b2 b3 : Bool, (uOf lam + (b1.toNat : ℝ)) * (uOf lam + (b2.toNat : ℝ))
        * (uOf lam + (b3.toNat : ℝ)) ≤ 2 * 2 * 2 := fun b1 b2 b3 =>
      mul_le_mul (mul_le_mul (hb b1) (hb b2) (hb0 b2) (by norm_num)) (hb b3) (hb0 b3)
        (by norm_num)
    have h4 : uOf lam * q ^ 4 ≤ 1 * τ ^ 4 :=
      mul_le_mul hu1 (pow_le_pow_left₀ hq0 hqτ 4) (by positivity) zero_le_one
    refine (mul_le_mul h4 (h3 _ _ _) (mul_nonneg (mul_nonneg (hb0 _) (hb0 _)) (hb0 _))
      (by positivity)).trans (le_of_eq ?_)
    ring
  have hW : ∑ c ∈ P, weight lam p B v (true, c.1, c.2) ≤ 8 * τ ^ 2 := by
    refine (Finset.sum_le_sum fun c _ => hw c).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact hscale _ (by positivity)
  -- the events along the squares
  have hlow : (1 - 3 * τ) * ∑ c ∈ P, weight lam p B v (true, c.1, c.2)
      ≤ ∑ c ∈ P, (stackLaw d lam p).real (A c) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c hc => (along_weight (B := B) (v := v) (hd := hd) (hlam := hlam)
      (hp := hp) (h := hok c hc)).1
  have hbad : ∑ c ∈ P, (stackLaw d lam p).real (A c ∩ bad B v (true, c.1, c.2))
      ≤ 36 * τ ^ 3 := by
    refine (Finset.sum_le_sum (g := fun _ => τ ^ 2 * (36 * τ ^ 3)) fun c hc => ?_).trans ?_
    · refine (bad_le hd hlam hp B v (hok c hc) rfl).trans ?_
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hqτ 5) (by norm_num)).trans
        (le_of_eq ?_)
      ring
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact hscale _ (by positivity)
  have hpair : ∑ c ∈ P, ∑ c' ∈ P.erase c, (stackLaw d lam p).real (A c ∩ A c')
      ≤ 16 * τ ^ 3 := by
    have h1 : ∀ c ∈ P, ∑ c' ∈ P.erase c, (stackLaw d lam p).real (A c ∩ A c')
        ≤ τ ^ 2 * (16 * τ ^ 3) := by
      intro c hc
      have h2 : ∀ c' ∈ P.erase c, (stackLaw d lam p).real (A c ∩ A c')
          ≤ if c.1 = c'.1 then 32 * q ^ 7 else 0 := by
        intro c' hc'
        obtain ⟨hne, hc'⟩ := Finset.mem_erase.1 hc'
        refine pair_le hd hlam hp B v (hok c hc) (hok c' hc') rfl rfl fun e => hne ?_
        exact (Prod.ext_iff.1 e).2.symm
      refine (Finset.sum_le_sum h2).trans ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun c' _ _ => ?_).trans ?_)
      · split_ifs
        · positivity
        · exact le_rfl
      have h3 : ∑ c' : (Fin d × Bool) × (Fin d × Bool), (if c.1 = c'.1 then 32 * q ^ 7 else 0)
          = (2 * (d : ℝ)) * (32 * q ^ 7) := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
        push_cast
        ring
      rw [h3]
      have h4 : q ^ 7 ≤ τ ^ 7 := pow_le_pow_left₀ hq0 hqτ 7
      have h5 : (2 * (d : ℝ)) * (32 * τ ^ 7) = τ ^ 2 * (32 * τ ^ 4) := by
        calc (2 * (d : ℝ)) * (32 * τ ^ 7) = ((2 * (d : ℝ)) * τ) * (32 * τ ^ 6) := by ring
          _ = τ ^ 2 * (32 * τ ^ 4) := by rw [hτD]; ring
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by norm_num))
        (by positivity)).trans (h5.le.trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := mul_le_mul_of_nonneg_left hτ2 (show 0 ≤ 32 * τ ^ 3 by positivity)
      nlinarith [this]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact hscale _ (by positivity)
  have hbon := sum_sub_le (stackLaw d lam p) A
    (fun c => measurableSet_along B v (true, c.1, c.2)) P
  have hsplit : (stackLaw d lam p).real (⋃ c ∈ P, A c)
      ≤ (stackLaw d lam p).real (⋃ c ∈ P, (A c \ bad B v (true, c.1, c.2)))
        + ∑ c ∈ P, (stackLaw d lam p).real (A c ∩ bad B v (true, c.1, c.2)) := by
    have hsub : (⋃ c ∈ P, A c) ⊆ (⋃ c ∈ P, (A c \ bad B v (true, c.1, c.2)))
        ∪ ⋃ c ∈ P, (A c ∩ bad B v (true, c.1, c.2)) := by
      intro ξ h
      obtain ⟨c, hc, h⟩ := Set.mem_iUnion₂.1 h
      by_cases hb : ξ ∈ bad B v (true, c.1, c.2)
      · exact Or.inr (Set.mem_biUnion hc ⟨h, hb⟩)
      · exact Or.inl (Set.mem_biUnion hc ⟨h, hb⟩)
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    exact add_le_add le_rfl (measureReal_biUnion_finset_le _ _)
  have h24 : 3 * τ * ∑ c ∈ P, weight lam p B v (true, c.1, c.2) ≤ 24 * τ ^ 3 := by
    refine (mul_le_mul_of_nonneg_left hW (by positivity)).trans (le_of_eq ?_)
    ring
  have h80 : 0 ≤ τ ^ 3 := by positivity
  rw [hsum]
  change _ ≤ (stackLaw d lam p).real (⋃ c ∈ P, (A c \ bad B v (true, c.1, c.2)))
  linarith

end Square

/-! ### The sum over the sites -/

theorem lower : SquareLowerStmt := by
  classical
  intro conserv subcrit _ fin least meas fresh _ lam hlam p hp0 hp8
  obtain ⟨C₀, ρ₀, d₀, hρ₀, h₀⟩ := conserv lam hlam p hp0 hp8
  obtain ⟨CT, hCT0, hCT⟩ := SquareUpperProof.Tm_bound subcrit lam hlam p hp0 hp8
  obtain ⟨_, hfin⟩ := fin lam hlam p hp0 hp8 1
  have hs : sOf lam = lam / (1 + lam) := rfl
  have hs0 : 0 < sOf lam := by rw [hs]; positivity
  have hs1 : sOf lam < 1 := by rw [hs, div_lt_one (by positivity)]; linarith
  refine ⟨80 * CT, min ρ₀ (min (sOf lam) (1 - sOf lam)), max d₀ 1,
    lt_min hρ₀ (lt_min hs0 (by linarith)), fun d hd r hr => ?_⟩
  have hdd : d₀ ≤ d := le_trans (le_max_left _ _) hd
  have hd1 : 0 < d := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hd)
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := abs_le.1 (hr.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := abs_le.1 (hr.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  have hb : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ := (hfin d r hd1 hr01).1
  have : IsProbabilityMeasure (lawK d lam r p) := by
    have := isProbabilityMeasure_instrLaw d lam hd1 hlam
    have hc : coin r = coin01 r := by
      unfold coin01
      rw [min_eq_left hr01.2, max_eq_right hr01.1]
    have : IsProbabilityMeasure (coin r) := by rw [hc]; infer_instance
    unfold lawK lawKV
    infer_instance
  have := prob_stack (d := d) hd1 hlam p
  obtain ⟨hsum, hTm, _⟩ := h₀ d hdd r (hr.trans (min_le_left _ _))
  have hτ0 := (Sq_tau_pos d hd1).le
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
    hb.mono fun κ hκ => SquareUpperProof.holdK_eq least hκ v
  have hHeld : ∀ v, ∀ᵐ κ ∂lawK d lam r p, (Held v 0 κ ↔ 0 < actives (H v κ v)) := fun v =>
    (hHeq v).mono fun κ h => by
      rw [h]
      rfl
  have hHnull : ∀ v, NullMeasurableSet {κ | Held v 0 κ} (lawK d lam r p) := by
    intro v
    let _ : MeasurableSpace (Option ℕ) := ⊤
    have hm : MeasurableSet {κ | 0 < actives (H v κ v)} :=
      hHm v v (MeasurableSpace.measurableSet_top (s := {o : Option ℕ | 0 < actives o}))
    refine hm.nullMeasurableSet.congr ?_
    exact (hHeld v).mono fun κ h => propext h.symm
  set c : ℝ := 80 * tauOf d ^ 3 with hc
  set g : Site d → KEnv d → ℝ := fun v κ => if Held v 0 κ then squareSum lam p v κ else 0 with hg
  have hg0 : ∀ (v : Site d) (κ : KEnv d), 0 ≤ g v κ := by
    intro v κ
    have hu0 : 0 ≤ uOf lam := uOf_nonneg hlam
    simp only [hg]
    split_ifs
    swap
    · exact le_rfl
    unfold squareSum
    refine Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun f _ => ?_
    split_ifs
    · exact le_rfl
    · positivity
  have hone : ∀ v, ∫ κ, g v κ ∂lawK d lam r p
      ≤ (lawK d lam r p).real {κ | NewSquareRet v κ} + c * pRel d lam r p v 0 := by
    intro v
    let _ : MeasurableSpace (Option ℕ) := ⊤
    set E : Set ((Site d → Option ℕ) × Sq_Xi d) :=
      {z | HeldState v z.1} ∩
        ((⋃ (e : Fin d × Bool) (f : Fin d × Bool) (_ : f.1 ≠ e.1),
            {z | RetFrom z.1 z.2 v {nbr v e, nbr (nbr v e) f, nbr v f}})
          ∩ (⋃ (e : Fin d × Bool) (f : Fin d × Bool) (_ : nbr (nbr v e) f ≠ v),
            {z | RetFrom z.1 z.2 v {nbr v e, nbr (nbr v e) f}})ᶜ) with hE
    have hEm : MeasurableSet E := by
      refine (measurable_fst (RetReduce.measurableSet_heldState v)).inter (MeasurableSet.inter ?_
        (MeasurableSet.compl ?_))
      all_goals
        exact MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun f =>
          MeasurableSet.iUnion fun _ => RetReduce.measurableSet_retFrom v _
    have hsub : ∀ᵐ κ ∂lawK d lam r p,
        κ ∈ {κ | (relSt κ (relList v κ 0), kShift κ (relCount v κ 0)) ∈ E} →
          κ ∈ {κ | NewSquareRet v κ} := by
      refine hb.mono fun κ hκ h => ?_
      obtain ⟨hη, hsq, hno⟩ := h
      have hh : Held v 0 κ := (held_iff_heldState hκ v 0).2 hη
      have hno' : ∀ e f : Fin d × Bool, nbr (nbr v e) f ≠ v →
          ¬RetAt v 0 {nbr v e, nbr (nbr v e) f} κ := fun e f hne hr => hno (by
        simp only [Set.mem_iUnion]
        exact ⟨e, f, hne, (retAt_iff hκ v 0 _).1 hr⟩)
      simp only [Set.mem_iUnion] at hsq
      obtain ⟨e, f, hfe, hr⟩ := hsq
      refine ⟨hh, ⟨e, f, hfe, (retAt_iff hκ v 0 _).2 hr⟩, ?_, ?_⟩
      · rintro ⟨_, e', l, hl, hleg, hpos⟩
        have hee : nbr (nbr v e') e' ≠ v := fun h =>
          Bool.not_ne_self e'.2 (congrArg Prod.snd ((Sq_nbr_back v e' e').1 h)).symm
        exact hno' e' e' hee ⟨l, fun x hx => Or.inl (hl x hx), hleg, hpos⟩
      · rintro ⟨_, e', f', hne, hr'⟩
        exact hno' e' f' hne hr'
    have hle : (lawK d lam r p).real
          {κ | (relSt κ (relList v κ 0), kShift κ (relCount v κ 0)) ∈ E}
        ≤ (lawK d lam r p).real {κ | NewSquareRet v κ} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    rw [real_past_fresh fresh hd1 hlam hr01 hp hb v 0 E hEm] at hle
    set F : KEnv d → ℝ := fun κ =>
      (stackLaw d lam p).real {ξ | (relSt κ (relList v κ 0), ξ) ∈ E} with hF
    have hFint : Integrable F (lawK d lam r p) := by
      have hm : Measurable fun κ => (stackLaw d lam p).real (Prod.mk (H v κ) ⁻¹' E) :=
        ((measurable_measure_prodMk_left (ν := stackLaw d lam p) hEm).comp
          (measurable_pi_iff.2 fun x => hHm v x)).ennreal_toReal
      have heq : (fun κ => (stackLaw d lam p).real (Prod.mk (H v κ) ⁻¹' E))
          =ᵐ[lawK d lam r p] F := (hHeq v).mono fun κ h => by
        simp only [hF, h]
        rfl
      refine Integrable.of_bound (hm.aestronglyMeasurable.congr heq) 1 (ae_of_all _ fun κ => ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have hInd : Integrable (fun κ => {κ | Held v 0 κ}.indicator (fun _ => c) κ)
        (lawK d lam r p) := (integrable_const c).indicator₀ (hHnull v)
    have hI : ∫ κ, {κ | Held v 0 κ}.indicator (fun _ => c) κ ∂lawK d lam r p
        = c * pRel d lam r p v 0 := by
      rw [integral_indicator₀ (hHnull v), setIntegral_const, smul_eq_mul, mul_comm]
      rfl
    have hmain : ∫ κ, g v κ ∂lawK d lam r p
        ≤ ∫ κ, F κ ∂lawK d lam r p + c * pRel d lam r p v 0 := by
      rw [← hI, ← integral_add hFint hInd]
      refine integral_mono_of_nonneg (ae_of_all _ (hg0 v)) (hFint.add hInd)
        ((hHeq v).and hb |>.mono fun κ h => ?_)
      obtain ⟨hstate, hκ⟩ := h
      set η := relSt κ (relList v κ 0) with hη
      by_cases hheld : Held v 0 κ
      swap
      · simp only [hg, ite_eq_right hheld]
        rw [Set.indicator_of_notMem (show κ ∉ {κ | Held v 0 κ} from hheld), add_zero]
        exact measureReal_nonneg
      have hηs : HeldState v η := (held_iff_heldState hκ v 0).1 hheld
      simp only [hg, ite_eq_left hheld]
      rw [Set.indicator_of_mem (show κ ∈ {κ | Held v 0 κ} from hheld)]
      have hocc : ∀ x, x ≠ v →
          (occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 x) = sleepers η x := by
        intro x hx
        have h0 := hηs.2 x hx
        have : (holdK nbr Set.univ {v} (δ₀ d) κ).1 = η := hstate
        unfold occW sleepers
        rw [this]
        refine decide_eq_decide.2 ⟨fun h => ?_, fun h => by rw [h]; simp⟩
        cases hx' : η x with
        | none => rfl
        | some k =>
          rw [hx'] at h h0
          simp only [actives, Option.getD_some] at h0
          exact absurd (congrArg some h0) h
      have hsq : squareSum lam p v κ = ∑ e : Fin d × Bool, ∑ f : Fin d × Bool,
          if f.1 = e.1 then 0 else weight lam p (sleepers η) v (true, e, f) := by
        unfold squareSum
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
        split_ifs with hfe
        · rfl
        have hyv : nbr (nbr v e) f ≠ v :=
          (Sq_nbr_back v e f).not.2 (fun h => hfe (by rw [h]; rfl))
        dsimp only
        rw [hocc _ (Sq_nbr_ne v e), hocc _ hyv, hocc _ (Sq_nbr_ne v f)]
        simp [weight]
      have hst := stack_bound hd1 hlam hp (sleepers η) v
      rw [← hsq] at hst
      have hFE : (stackLaw d lam p).real
          (⋃ c ∈ (Finset.univ.filter fun c : (Fin d × Bool) × (Fin d × Bool) => c.2.1 ≠ c.1.1),
            (along (sleepers η) v (true, c.1, c.2) \ bad (sleepers η) v (true, c.1, c.2)))
          ≤ F κ := by
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        refine (ae_jumps (p := p) hd1 hlam).mono fun ξ hinf h => ?_
        obtain ⟨c', hc', hal, hnb⟩ := Set.mem_iUnion₂.1 h
        obtain ⟨e, f⟩ := c'
        have hfe : f.1 ≠ e.1 := (Finset.mem_filter.1 hc').2
        have hok : Ok ((true, e, f) : Path d) := by simpa [Ok] using hfe
        have hret := retFrom_along hηs hinf hok hal
        have hv : (↑(verts v ((true, e, f) : Path d)) : Set (Site d))
            = {nbr v e, nbr (nbr v e) f, nbr v f} := by
          simp [verts]
        rw [hv] at hret
        refine ⟨hηs, ?_, ?_⟩
        · simp only [Set.mem_iUnion]
          exact ⟨e, f, hfe, hret⟩
        · simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
          intro e' f' hne
          exact not_ret hηs hok rfl hal hnb e' f' hne
      change squareSum lam p v κ ≤ F κ + c
      linarith
    exact hmain.trans (add_le_add hle le_rfl)
  -- the sum
  have hsumN : Summable fun v : Site d => (lawK d lam r p).real {κ | NewSquareRet v κ} :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
      (fun v => measureReal_mono (fun κ h => h.1)) hsum
  have hsumc : Summable fun v : Site d => c * pRel d lam r p v 0 := hsum.mul_left c
  have hsumg : Summable fun v : Site d => ∫ κ, g v κ ∂lawK d lam r p :=
    Summable.of_nonneg_of_le (fun v => integral_nonneg (hg0 v)) hone (hsumN.add hsumc)
  have hfinal := hsumg.tsum_le_tsum hone (hsumN.add hsumc)
  rw [hsumN.tsum_add hsumc, tsum_mul_left, ← hTm] at hfinal
  refine le_trans hfinal (add_le_add le_rfl ?_)
  have h1 : c * Tm d lam r p ≤ c * CT :=
    mul_le_mul_of_nonneg_left (hCT d r hd1 hr01) (by positivity)
  refine le_trans h1 (le_of_eq ?_)
  rw [hc]
  ring

end SquareLower

/-- **The lower bound for the returns through a square.** -/
theorem SquareLowerStmt_holds : SquareLowerStmt :=
  SquareLower.lower

end ArwHighDim.Seeded
