/-
The stochastic sandpile is activated random walk on woven instruction lists. A sandpile toppling
is the three uses sleep, jump, jump of one site. Conversely a legal list of activated random walk
gives a legal list of topplings with `(n + 1) / 3` topplings at a site with `n` uses.
-/
import HighDim.Ident.Pieces
import ArwPoint.Toppling

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Classical

namespace ArwHighDim

variable {d : ℕ}

/-! ### The woven lists -/

/-- The indices at which the list of a site of parity `b` holds a jump. -/
private def busy (b : Bool) (j : ℕ) : Prop := (j + if b then 2 else 0) % 3 ≠ 0

private instance (b : Bool) : DecidablePred (busy b) := fun j => by
  unfold busy; infer_instance

private lemma busy_infinite (b : Bool) : {n | busy b n}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 3 * n + 2)
    (fun m n h => by simp only at h; omega) (fun n => ?_)
  show busy b (3 * n + 2)
  unfold busy
  cases b <;> simp
  all_goals omega

private lemma weaveSite_eq (b : Bool) (a : ℕ → Fin d × Bool) (i : ℕ) :
    weaveSite b a i = if busy b i then some (a (Nat.count (busy b) i)) else none := by
  by_cases h : (i + if b then 2 else 0) % 3 = 0
  · have h' : ¬ busy b i := fun h' => h' h
    rw [weaveSite, ite_eq_left h, ite_eq_right h']
  · have h' : busy b i := h
    rw [weaveSite, ite_eq_right h, ite_eq_left h', Nat.count_eq_card_filter_range]
    simp only [busy]

private lemma weave_measurable (π : Site d → Bool) : Measurable (weave π) := by
  refine measurable_pi_iff.2 fun y => measurable_pi_iff.2 fun i => ?_
  simp only [weave, weaveSite_eq]
  by_cases h : busy (π y) i
  · simp only [h, ite_true]
    exact (measurable_of_countable fun q : Fin d × Bool => (some q : Instr d)).comp
      ((measurable_pi_apply _).comp (measurable_pi_apply y))
  · simp only [h, ite_false]
    exact measurable_const

private lemma weave_arrow [NeZero d] (lam : ℝ) (π : Site d → Bool)
    (a : Site d → ℕ → Fin d × Bool) (y : Site d) (k : ℕ) :
    (arwModel d lam).arrow (weave π a) y k = a y k := by
  have hq : (fun j => weave π a y j ≠ none) = busy (π y) := by
    funext j
    simp only [weave, weaveSite_eq]
    by_cases h : busy (π y) j <;> simp [h]
  show (weave π a y (Nat.nth (fun j => weave π a y j ≠ none) k)).getD (0, true) = a y k
  rw [hq]
  simp only [weave, weaveSite_eq]
  rw [ite_eq_left (Nat.nth_mem_of_infinite (busy_infinite _) k),
    Nat.count_nth_of_infinite (busy_infinite _)]
  rfl

/-! ### Counting along a woven list of parity `0` -/

private lemma count_busy (n : ℕ) : Nat.count (busy false) n = n - (n + 2) / 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, ih]
    by_cases h : busy false n
    · rw [ite_eq_left h]
      simp only [busy, Bool.false_eq_true, ite_false, add_zero] at h
      omega
    · rw [ite_eq_right h]
      simp only [busy, Bool.false_eq_true, ite_false, add_zero, not_not] at h
      omega

private lemma busy_false (n : ℕ) : busy false n ↔ n % 3 ≠ 0 := by
  simp [busy]

/-- The number of jumps from `y` to `x` among the directions of `y` of index below `n`. -/
private def into (a : Site d → ℕ → Fin d × Bool) (x y : Site d) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun k => nbr y (a y k) = x).card

private lemma arrivals_eq (a : Site d → ℕ → Fin d × Bool) (u : Site d → ℕ) (F : Finset (Site d))
    (x : Site d) : arrivals a u F x = ∑ y ∈ F, into a x y (u y) := rfl

private lemma into_succ (a : Site d → ℕ → Fin d × Bool) (x y : Site d) (n : ℕ) :
    into a x y (n + 1) = into a x y n + if nbr y (a y n) = x then 1 else 0 := by
  unfold into
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]

private lemma into_mono (a : Site d → ℕ → Fin d × Bool) (x y : Site d) :
    Monotone (into a x y) :=
  fun _ _ h => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private lemma jumpsOut_weave (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool) (y : Site d)
    (n : ℕ) :
    jumpsOut d (h, weave (fun _ => false) a) y n = Nat.count (busy false) n := by
  induction n with
  | zero => simp [jumpsOut]
  | succ n ih =>
    rw [jumpsOut_succ, ih, Nat.count_succ]
    congr 1
    show (if weaveSite false (a y) n ≠ none then 1 else 0) = _
    rw [weaveSite_eq]
    by_cases hb : busy false n <;> simp [hb]

private lemma jumpsTo_weave (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool) (y x : Site d)
    (n : ℕ) :
    jumpsTo d (h, weave (fun _ => false) a) y x n = into a x y (Nat.count (busy false) n) := by
  induction n with
  | zero => simp [jumpsTo, into]
  | succ n ih =>
    have e : (h, weave (fun _ => false) a).2 y n = weaveSite false (a y) n := rfl
    rw [jumpsTo_succ, ih, Nat.count_succ, e, weaveSite_eq]
    by_cases hb : busy false n
    · simp [hb, into_succ]
    · simp [hb]

/-! ### Lists of topplings -/

private lemma sRun_snoc (ω : SStacks d) (l : List (Site d)) (z : Site d) :
    sRun d ω (l ++ [z]) = sTopple d ω.2 (sRun d ω l) z := by
  simp [sRun, List.foldl_append]

private lemma sRun_snd (ω : SStacks d) (l : List (Site d)) (y : Site d) :
    (sRun d ω l).2 y = 2 * l.count y := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l z ih =>
    rw [sRun_snoc, List.count_append, List.count_singleton]
    show Function.update (sRun d ω l).2 z ((sRun d ω l).2 z + 2) y = _
    by_cases h : y = z
    · subst h
      rw [Function.update_self, ih]
      simp
      omega
    · rw [Function.update_of_ne h, ih]
      simp [Ne.symm h]

private lemma slegal_nil (V : Finset (Site d)) (ω : SStacks d) : SLegal d V ω [] :=
  fun k h => by simp at h

private lemma slegal_snoc (V : Finset (Site d)) (ω : SStacks d) (l : List (Site d)) (z : Site d) :
    SLegal d V ω (l ++ [z]) ↔ SLegal d V ω l ∧ z ∈ V ∧ 2 ≤ (sRun d ω l).1 z := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h k (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
    · have := h l.length (by simp)
      simpa using this
  · rintro ⟨h, hz⟩ k hk
    rw [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · rw [List.getElem_append_left hk', List.take_append_of_le_length hk'.le]
      exact h k hk'
    · simpa using hz

private lemma sTopple_apply (ins : Site d → ℕ → Fin d × Bool) (s : (Site d → ℕ) × (Site d → ℕ))
    (z w : Site d) (hz : 2 ≤ s.1 z) :
    (sTopple d ins s z).1 w + (if w = z then 2 else 0)
      = s.1 w + (if w = nbr z (ins z (s.2 z)) then 1 else 0)
        + (if w = nbr z (ins z (s.2 z + 1)) then 1 else 0) := by
  have hA : nbr z (ins z (s.2 z)) ≠ z := nbr_ne _ _
  have hB : nbr z (ins z (s.2 z + 1)) ≠ z := nbr_ne _ _
  simp only [sTopple]
  generalize nbr z (ins z (s.2 z)) = A at hA ⊢
  generalize nbr z (ins z (s.2 z + 1)) = B at hB ⊢
  simp only [Function.update_apply]
  split_ifs <;> subst_vars <;> first | omega | exact absurd rfl ‹_›

private lemma mem_nbrs {x z : Site d} {q : Fin d × Bool} (h : nbr z q = x) :
    z ∈ Finset.univ.image (nbr x) :=
  Finset.mem_image.2 ⟨(q.1, !q.2), Finset.mem_univ _, by rw [← h, nbr_back]⟩

private lemma sand_count (V : Finset (Site d)) (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool)
    (l : List (Site d)) (hl : SLegal d V (h, a) l) (x : Site d) :
    (sRun d (h, a) l).1 x + 2 * l.count x
      = h x + ∑ y ∈ Finset.univ.image (nbr x), into a x y (2 * l.count y) := by
  induction l using List.reverseRecOn with
  | nil => simp [sRun, into]
  | append_singleton l z ih =>
    rw [slegal_snoc] at hl
    obtain ⟨hl, -, hz⟩ := hl
    have ih := ih hl
    have t := sTopple_apply a (sRun d (h, a) l) z x hz
    rw [sRun_snd] at t
    have hs : sRun d (h, a) (l ++ [z]) = sTopple d a (sRun d (h, a) l) z := sRun_snoc _ _ _
    have e : ∀ y, into a x y (2 * (l ++ [z]).count y) = into a x y (2 * l.count y)
        + if y = z then (if nbr z (a z (2 * l.count z)) = x then 1 else 0)
            + (if nbr z (a z (2 * l.count z + 1)) = x then 1 else 0) else 0 := by
      intro y
      rw [List.count_append, List.count_singleton]
      by_cases hy : y = z
      · subst hy
        simp only [beq_self_eq_true, ite_true]
        rw [Nat.mul_add, Nat.mul_one, into_succ, into_succ, add_assoc]
      · simp [hy, Ne.symm hy]
    have hc : (l ++ [z]).count x = l.count x + if x = z then 1 else 0 := by
      rw [List.count_append, List.count_singleton]
      congr 1
      rcases eq_or_ne x z with e | e
      · subst e; simp
      · simp [e, e.symm]
    rw [hs, hc, Finset.sum_congr rfl fun y _ => e y, Finset.sum_add_distrib,
      Finset.sum_ite_eq']
    have i1 : (if x = nbr z (a z (2 * l.count z)) then 1 else 0)
        = if nbr z (a z (2 * l.count z)) = x then 1 else 0 := ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
    have i2 : (if x = nbr z (a z (2 * l.count z + 1)) then 1 else 0)
        = if nbr z (a z (2 * l.count z + 1)) = x then 1 else 0 := ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
    rw [i1, i2] at t
    by_cases hmem : z ∈ Finset.univ.image (nbr x)
    · rw [ite_eq_left hmem]
      split_ifs at t ⊢ <;> omega
    · have n1 : nbr z (a z (2 * l.count z)) ≠ x := fun c => hmem (mem_nbrs c)
      have n2 : nbr z (a z (2 * l.count z + 1)) ≠ x := fun c => hmem (mem_nbrs c)
      rw [ite_eq_right hmem]
      rw [ite_eq_right n1, ite_eq_right n2] at t
      split_ifs at t ⊢ <;> omega

/-! ### From topplings to uses -/

/-- One particle jumps from `z` in the direction `q`. -/
private def jmp (f : Site d → ℕ) (z : Site d) (q : Fin d × Bool) : Site d → ℕ :=
  Function.update (Function.update f z (f z - 1)) (nbr z q)
    (Function.update f z (f z - 1) (nbr z q) + 1)

private lemma jmp_apply (f : Site d → ℕ) (z w : Site d) (q : Fin d × Bool) (hz : 1 ≤ f z) :
    jmp f z q w + (if w = z then 1 else 0) = f w + (if w = nbr z q then 1 else 0) := by
  have hA : nbr z q ≠ z := nbr_ne _ _
  unfold jmp
  generalize nbr z q = A at hA ⊢
  simp only [Function.update_apply]
  split_ifs <;> subst_vars <;> first | omega | exact absurd rfl ‹_›

private lemma useInstr_some (f : Site d → ℕ) (z : Site d) (q : Fin d × Bool) :
    useInstr d z (some q) (fun w => some (f w)) = fun w => some (jmp f z q w) := by
  have hA : nbr z q ≠ z := nbr_ne _ _
  funext w
  simp only [useInstr, actives, Option.getD_some, jmp]
  generalize nbr z q = A at hA ⊢
  simp only [Function.update_apply, ite_eq_right hA]
  split_ifs <;> simp [arrive]

private lemma useInstr_none (f : Site d → ℕ) (z : Site d) (hz : 2 ≤ f z) :
    useInstr d z none (fun w => some (f w)) = fun w => some (f w) := by
  have : sleepTry (some (f z)) = some (f z) := by
    obtain ⟨k, hk⟩ : ∃ k, f z = k + 2 := ⟨f z - 2, by omega⟩
    rw [hk]
    rfl
  simp only [useInstr, this]
  exact Function.update_eq_self z _

private lemma runList_fst_snoc (ω : Stacks d) (l : List (Site d)) (z : Site d) :
    (runList d ω (l ++ [z])).1 = useInstr d z (ω.2 z (l.count z)) (runList d ω l).1 := by
  rw [runList_snoc, toppleAt, runList_snd]

private lemma count_triple (l : List (Site d)) (x : Site d) :
    (l.flatMap fun z => [z, z, z]).count x = 3 * l.count x := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [List.flatMap_cons, List.count_append, ih]
    by_cases h : z = x
    · simp [h]; omega
    · simp [h]

private lemma triple_legal (V : Finset (Site d)) (h : Site d → ℕ)
    (a : Site d → ℕ → Fin d × Bool) (l : List (Site d)) (hl : SLegal d V (h, a) l) :
    Legal d V (h, weave (fun _ => false) a) (l.flatMap fun z => [z, z, z]) ∧
      (runList d (h, weave (fun _ => false) a) (l.flatMap fun z => [z, z, z])).1
        = fun w => some ((sRun d (h, a) l).1 w) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨legal_nil _ _, rfl⟩
  | append_singleton l z ih =>
    rw [slegal_snoc] at hl
    obtain ⟨hl, hzV, hz⟩ := hl
    obtain ⟨ih1, ih2⟩ := ih hl
    set ω : Stacks d := (h, weave (fun _ => false) a) with hω
    set L := l.flatMap fun z => [z, z, z] with hL
    set f := (sRun d (h, a) l).1 with hf
    set c := l.count z with hc
    have e : (l ++ [z]).flatMap (fun z => [z, z, z]) = ((L ++ [z]) ++ [z]) ++ [z] := by
      simp [hL, List.flatMap_append]
    have c0 : L.count z = 3 * c := count_triple l z
    have c1 : (L ++ [z]).count z = 3 * c + 1 := by
      rw [List.count_append, c0]; simp
    have c2 : ((L ++ [z]) ++ [z]).count z = 3 * c + 2 := by
      rw [List.count_append, c1]; simp
    have w0 : ω.2 z (3 * c) = none := by
      show weaveSite false (a z) (3 * c) = none
      rw [weaveSite_eq, ite_eq_right (by rw [busy_false]; omega)]
    have w1 : ω.2 z (3 * c + 1) = some (a z (2 * c)) := by
      show weaveSite false (a z) (3 * c + 1) = _
      have : Nat.count (busy false) (3 * c + 1) = 2 * c := by rw [count_busy]; omega
      rw [weaveSite_eq, ite_eq_left (by rw [busy_false]; omega), this]
    have w2 : ω.2 z (3 * c + 2) = some (a z (2 * c + 1)) := by
      show weaveSite false (a z) (3 * c + 2) = _
      have : Nat.count (busy false) (3 * c + 2) = 2 * c + 1 := by rw [count_busy]; omega
      rw [weaveSite_eq, ite_eq_left (by rw [busy_false]; omega), this]
    have s1 : (runList d ω (L ++ [z])).1 = fun w => some (f w) := by
      rw [runList_fst_snoc, c0, w0, ih2, useInstr_none f z hz]
    have s2 : (runList d ω ((L ++ [z]) ++ [z])).1
        = fun w => some (jmp f z (a z (2 * c)) w) := by
      rw [runList_fst_snoc, c1, w1, s1, useInstr_some]
    have s3 : (runList d ω (((L ++ [z]) ++ [z]) ++ [z])).1
        = fun w => some (jmp (jmp f z (a z (2 * c))) z (a z (2 * c + 1)) w) := by
      rw [runList_fst_snoc, c2, w2, s2, useInstr_some]
    have j1 : ∀ w, jmp f z (a z (2 * c)) w + (if w = z then 1 else 0)
        = f w + (if w = nbr z (a z (2 * c)) then 1 else 0) :=
      fun w => jmp_apply f z w _ (by omega)
    have j1z : 1 ≤ jmp f z (a z (2 * c)) z := by
      have := j1 z
      rw [ite_eq_left rfl, ite_eq_right (nbr_ne _ _).symm] at this
      omega
    rw [e]
    constructor
    · rw [legal_snoc, legal_snoc, legal_snoc]
      refine ⟨⟨⟨ih1, hzV, ?_⟩, hzV, ?_⟩, hzV, ?_⟩
      · rw [ih2]; show 0 < f z; omega
      · rw [s1]; show 0 < f z; omega
      · rw [s2]; exact j1z
    · rw [s3, sRun_snoc]
      funext w
      have t := sTopple_apply a (sRun d (h, a) l) z w hz
      rw [sRun_snd, ← hc, ← hf] at t
      have j2 := jmp_apply (jmp f z (a z (2 * c))) z w (a z (2 * c + 1)) j1z
      have j1w := j1 w
      congr 1
      show _ = (sTopple d a (sRun d (h, a) l) z).1 w
      split_ifs at t j1w j2 <;> omega

/-! ### From uses to topplings -/

private lemma shrink (V : Finset (Site d)) (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool)
    (l : List (Site d)) (hl : Legal d V (h, weave (fun _ => false) a) l) :
    ∃ l', SLegal d V (h, a) l' ∧ (∀ y, l'.count y = (l.count y + 1) / 3) ∧
      ∀ y, l.count y % 3 = 1 →
        (runList d (h, weave (fun _ => false) a) l).1 y = none ∨
          2 ≤ actives ((runList d (h, weave (fun _ => false) a) l).1 y) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨[], slegal_nil _ _, fun y => by simp, fun y hy => by simp at hy⟩
  | append_singleton l z ih =>
    rw [legal_snoc] at hl
    obtain ⟨hl, hzV, hact⟩ := hl
    obtain ⟨l', h1, h2, h3⟩ := ih hl
    set ω : Stacks d := (h, weave (fun _ => false) a) with hω
    set n := l.count z with hn
    set η := (runList d ω l).1 with hη
    have hstep : (runList d ω (l ++ [z])).1 = useInstr d z (weaveSite false (a z) n) η :=
      runList_fst_snoc ω l z
    have hcount : ∀ y, (l ++ [z]).count y = l.count y + if y = z then 1 else 0 := by
      intro y
      rw [List.count_append, List.count_singleton]
      congr 1
      rcases eq_or_ne y z with e | e
      · subst e; simp
      · simp [e, e.symm]
    rw [hstep]
    by_cases hb : busy false n
    · have hb' : n % 3 ≠ 0 := (busy_false n).1 hb
      rw [weaveSite_eq, ite_eq_left hb]
      set q := a z (Nat.count (busy false) n)
      have inv : ∀ y, (l ++ [z]).count y % 3 = 1 →
          useInstr d z (some q) η y = none ∨ 2 ≤ actives (useInstr d z (some q) η y) := by
        intro y hy
        rw [hcount] at hy
        have hyz : y ≠ z := by
          rintro rfl
          rw [ite_eq_left rfl, ← hn] at hy
          omega
        rw [ite_eq_right hyz, add_zero] at hy
        have old := h3 y hy
        have hA : nbr z q ≠ z := nbr_ne _ _
        by_cases hq : y = nbr z q
        · have : useInstr d z (some q) η y = arrive (η y) := by
            simp only [useInstr]
            rw [← hq, Function.update_self, Function.update_of_ne hyz]
          rw [this]
          right
          rcases hηy : η y with _ | k
          · simp [arrive, actives]
          · rw [hηy] at old
            simp only [reduceCtorEq, false_or, actives, Option.getD_some] at old
            simp only [arrive, actives, Option.getD_some]
            omega
        · have : useInstr d z (some q) η y = η y := by
            simp only [useInstr]
            rw [Function.update_of_ne hq, Function.update_of_ne hyz]
          rw [this]
          exact old
      by_cases hn1 : n % 3 = 1
      · have two : 2 ≤ actives (η z) := by
          rcases h3 z hn1 with c | c
          · rw [c] at hact
            simp [actives] at hact
          · exact c
        have sand : 2 ≤ (sRun d (h, a) l').1 z := by
          obtain ⟨k, hk⟩ : ∃ k, η z = some k := by
            rcases hηz : η z with _ | k
            · rw [hηz] at two
              simp [actives] at two
            · exact ⟨k, rfl⟩
          have k2 : 2 ≤ k := by simpa [hk, actives] using two
          have A := count_add_jumpsOut V ω l hl z
          rw [← hη, ← hn, hk] at A
          simp only [ArwMonotonicity.count] at A
          rw [jumpsOut_weave, count_busy] at A
          have S := sand_count V h a l' h1 z
          have zc : l'.count z = (n + 1) / 3 := by rw [h2, ← hn]
          have le : ∑ y ∈ Finset.univ.image (nbr z), jumpsTo d ω y z (l.count y)
              ≤ ∑ y ∈ Finset.univ.image (nbr z), into a z y (2 * l'.count y) := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [jumpsTo_weave]
            refine into_mono a z y ?_
            rw [count_busy, h2]
            omega
          have hω1 : ω.1 z = h z := rfl
          rw [hω1] at A
          omega
        refine ⟨l' ++ [z], (slegal_snoc _ _ _ _).2 ⟨h1, hzV, sand⟩, fun y => ?_, inv⟩
        rw [List.count_append, List.count_singleton, h2, hcount]
        by_cases hy : y = z
        · subst hy
          simp only [beq_self_eq_true, ite_true]
          rw [← hn]
          omega
        · simp [hy, Ne.symm hy]
      · refine ⟨l', h1, fun y => ?_, inv⟩
        rw [h2, hcount]
        by_cases hy : y = z
        · subst hy
          rw [ite_eq_left rfl, ← hn]
          omega
        · rw [ite_eq_right hy, add_zero]
    · have hb' : n % 3 = 0 := by
        rw [busy_false] at hb
        exact not_not.1 hb
      rw [weaveSite_eq, ite_eq_right hb]
      refine ⟨l', h1, fun y => ?_, fun y hy => ?_⟩
      · rw [h2, hcount]
        by_cases hy : y = z
        · subst hy
          rw [ite_eq_left rfl, ← hn]
          omega
        · rw [ite_eq_right hy, add_zero]
      · show Function.update η z (sleepTry (η z)) y = none ∨
          2 ≤ actives (Function.update η z (sleepTry (η z)) y)
        by_cases hyz : y = z
        · subst hyz
          rw [Function.update_self]
          rcases hηy : η y with _ | k
          · rw [hηy] at hact
            simp [actives] at hact
          · rw [hηy] at hact
            simp only [actives, Option.getD_some] at hact
            match k, hact with
            | 1, _ => exact Or.inl rfl
            | k + 2, _ =>
              right
              show 2 ≤ k + 2
              omega
        · rw [Function.update_of_ne hyz]
          rw [hcount, ite_eq_right hyz, add_zero] at hy
          exact h3 y hy

/-! ### The piece -/

private lemma jumps_eq [NeZero d] (lam : ℝ) (Q : Finset (Site d)) (h : Site d → ℕ)
    (a : Site d → ℕ → Fin d × Bool) (x : Site d) :
    (ssmModel d).jumps Q h a x = (arwModel d lam).jumps Q h (weave (fun _ => false) a) x := by
  set ω : Stacks d := (h, weave (fun _ => false) a) with hω
  change sOdoV d Q (h, a) x
    = if odoV d Q ω x = ⊤ then ⊤ else (jumpsOut d ω x (odoV d Q ω x).toNat : ℕ∞)
  have large : ∀ k : ℕ, (k : ℕ∞) < odoV d Q ω x → ∃ l, Legal d Q ω l ∧ k < l.count x := by
    intro k hk
    obtain ⟨l, hl⟩ := lt_iSup_iff.1 hk
    obtain ⟨hleg, hc⟩ := lt_iSup_iff.1 hl
    exact ⟨l, hleg, by exact_mod_cast hc⟩
  have low : ∀ l, Legal d Q ω l → ∀ m : ℕ, m ≤ 2 * ((l.count x + 1) / 3) →
      (m : ℕ∞) ≤ sOdoV d Q (h, a) x := by
    intro l hl m hm
    obtain ⟨l', h1, h2, -⟩ := shrink Q h a l hl
    refine le_iSup₂_of_le l' h1 ?_
    rw [← h2 x] at hm
    exact_mod_cast hm
  refine le_antisymm (iSup₂_le fun l hl => ?_) ?_
  · obtain ⟨t1, -⟩ := triple_legal Q h a l hl
    have hle : ((l.flatMap fun z => [z, z, z]).count x : ℕ∞) ≤ odoV d Q ω x :=
      le_iSup₂_of_le _ t1 le_rfl
    rw [count_triple] at hle
    split_ifs with htop
    · exact le_top
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
      rw [← hn] at hle ⊢
      rw [ENat.toNat_natCast]
      have h3 : 3 * l.count x ≤ n := by exact_mod_cast hle
      have : 2 * l.count x ≤ jumpsOut d ω x n := by
        rw [hω, jumpsOut_weave]
        refine le_trans ?_ (Nat.count_monotone _ h3)
        rw [count_busy]
        omega
      exact_mod_cast this
  · split_ifs with htop
    · refine (ENat.eq_top_iff_forall_ge.2 fun N => ?_).ge
      obtain ⟨l, hl, hc⟩ := large (3 * N) (by rw [htop]; exact ENat.natCast_lt_top _)
      exact low l hl N (by omega)
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
      rw [← hn, ENat.toNat_natCast]
      cases n with
      | zero => simp [jumpsOut]
      | succ n =>
        obtain ⟨l, hl, hc⟩ := large n (by rw [← hn]; exact_mod_cast n.lt_succ_self)
        have hle : (l.count x : ℕ∞) ≤ odoV d Q ω x := le_iSup₂_of_le l hl le_rfl
        rw [← hn] at hle
        have : l.count x = n + 1 := le_antisymm (by exact_mod_cast hle) hc
        refine low l hl _ ?_
        rw [this, hω, jumpsOut_weave, count_busy]
        omega

private lemma occ_eq [NeZero d] (lam : ℝ) (Q : Finset (Site d)) (h : Site d → ℕ)
    (a : Site d → ℕ → Fin d × Bool) (hfin : ∀ y ∈ Q, (ssmModel d).jumps Q h a y ≠ ⊤)
    (x : Site d) :
    (ssmModel d).occ Q h a x = (arwModel d lam).occ Q h (weave (fun _ => false) a) x := by
  set ω : Stacks d := (h, weave (fun _ => false) a) with hω
  have fin : ∀ y, sOdoV d Q (h, a) y ≠ ⊤ := by
    intro y
    by_cases hy : y ∈ Q
    · exact hfin y hy
    · have : sOdoV d Q (h, a) y = 0 := by
        refine le_antisymm (iSup₂_le fun l hl => ?_) zero_le
        have : y ∉ l := fun hm => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
          exact hy (hl k hk).1
        rw [List.count_eq_zero.2 this]
        simp
      rw [this]
      exact ENat.zero_ne_top
  have jo : ∀ y, jumpsOut d ω y (odoV d Q ω y).toNat = (sOdoV d Q (h, a) y).toNat := by
    intro y
    have e : sOdoV d Q (h, a) y
        = if odoV d Q ω y = ⊤ then ⊤ else (jumpsOut d ω y (odoV d Q ω y).toNat : ℕ∞) :=
      jumps_eq lam Q h a y
    split_ifs at e with htop
    · exact absurd e (fin y)
    · rw [e, ENat.toNat_natCast]
  change decide (x ∈ Q ∧
      h x + arrivals a (fun y => (sOdoV d Q (h, a) y).toNat) (Finset.univ.image (nbr x)) x
        - (sOdoV d Q (h, a) x).toNat = 1) = finalOcc d Q ω x
  have e1 : ∑ y ∈ Finset.univ.image (nbr x), jumpsTo d ω y x (odoV d Q ω y).toNat
      = arrivals a (fun y => (sOdoV d Q (h, a) y).toNat) (Finset.univ.image (nbr x)) x := by
    rw [arrivals_eq]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← jo y, hω, jumpsTo_weave, jumpsOut_weave]
  have e2 : partCount d ω (fun y => (odoV d Q ω y).toNat) x
      = h x + arrivals a (fun y => (sOdoV d Q (h, a) y).toNat) (Finset.univ.image (nbr x)) x
        - (sOdoV d Q (h, a) x).toNat := by
    unfold partCount
    rw [e1, jo x]
  unfold finalOcc
  rw [e2]

theorem WeavePiece_holds : WeavePiece := by
  intro d _ lam _
  exact ⟨weave_measurable, weave_arrow lam, jumps_eq lam, occ_eq lam⟩

end ArwHighDim
