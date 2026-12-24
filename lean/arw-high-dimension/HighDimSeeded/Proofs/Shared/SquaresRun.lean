import HighDimSeeded.TailPieces
import HighDimSeeded.Proofs.Shared.RetReduce
import HighDimSeeded.Proofs.GapLaw
import HighDimSeeded.Proofs.Shared.RetPath

/-!
The events read off a run (`d4:lem:expansion`, l.253-266): at a site which holds no active particle
at the start and has received at most one particle, a retained jump is one of the two jumps which
the instructions at the site allow (one if the site was empty, two if it held a sleeper).
Main statements: `sends_of_jump`; `good_prob` (given jumps are retained and stay in a given set)
and `long_prob` (five such jumps in a set of four sites have probability at most `1329 τ⁵`).
-/

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace SquaresRun

open RetReduce

variable {d : ℕ}

/-- The instructions and retention bits of the sites. -/
abbrev RunStacks (d : ℕ) := (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)

/-- The instruction number `n` of `y` is a retained jump into `w`. -/
def Hits (ξ : RunStacks d) (w y : Site d) (n : ℕ) : Prop :=
  ∃ e, ξ.1 y n = some e ∧ ξ.2 y n = true ∧ nbr y e = w

/-- At most one of the topplings of `q` sends a particle to `w`. -/
def OneArrival (ξ : RunStacks d) (w : Site d) (q : List (Site d)) : Prop :=
  ∀ y n y' n', n < q.count y → n' < q.count y' → Hits ξ w y n → Hits ξ w y' n' →
    y = y' ∧ n = n'

lemma nbr_ne (x : Site d) (e : Fin d × Bool) : nbr x e ≠ x := by
  intro h
  have h1 := congrFun h e.1
  unfold nbr at h1
  rw [Function.update_self] at h1
  split_ifs at h1 <;> omega

lemma OneArrival.mono {ξ : RunStacks d} {w x : Site d} {q : List (Site d)}
    (h : OneArrival ξ w (q ++ [x])) : OneArrival ξ w q := by
  intro y n y' n' hn hn'
  have hle : ∀ z, q.count z ≤ (q ++ [x]).count z := fun z => by
    rw [List.count_append]
    omega
  exact h y n y' n' (hn.trans_le (hle y)) (hn'.trans_le (hle y'))

lemma legalFrom_snoc (η : Site d → Option ℕ) (ξ : RunStacks d) (q : List (Site d)) (x : Site d) :
    LegalFrom η ξ (q ++ [x]) ↔ LegalFrom η ξ q ∧ 0 < actives ((runFrom η ξ q).1 x) := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h k (by rw [List.length_append]; omega)
      rwa [List.take_append_of_le_length hk.le, List.getElem_append_left hk] at this
    · have h' := h q.length (by simp)
      rw [List.take_left] at h'
      simpa using h'
  · rintro ⟨h1, h2⟩ k hk
    rcases Nat.lt_or_ge k q.length with hk' | hk'
    · rw [List.take_append_of_le_length hk'.le, List.getElem_append_left hk']
      exact h1 k hk'
    · have : k = q.length := by
        rw [List.length_append, List.length_singleton] at hk
        omega
      subst this
      simpa using h2

lemma runFrom_snoc (η : Site d → Option ℕ) (ξ : RunStacks d) (q : List (Site d)) (x : Site d) :
    runFrom η ξ (q ++ [x])
      = (useK nbr x (ξ.1 x ((runFrom η ξ q).2 x)) (ξ.2 x ((runFrom η ξ q).2 x)) (runFrom η ξ q).1,
        Function.update (runFrom η ξ q).2 x ((runFrom η ξ q).2 x + 1)) := by
  unfold runFrom
  rw [List.foldl_append]
  rfl

lemma runFrom_count (η : Site d → Option ℕ) (ξ : RunStacks d) (q : List (Site d)) (x : Site d) :
    (runFrom η ξ q).2 x = q.count x := by
  induction q using List.reverseRecOn with
  | nil => rfl
  | append_singleton q y ih =>
    rw [runFrom_snoc, List.count_append]
    by_cases h : x = y
    · subst h
      simp [ih]
    · simp [Function.update_of_ne h, ih, Ne.symm h]

/-- The states of a site which held no active particle and has received one, after `n` topplings
of it. -/
def Phase (η : Option ℕ) (I : ℕ → Instr d) (n : ℕ) (s : Option ℕ) : Prop :=
  actives s = 0 ∨
    (η = some 0 ∧ s = some 1 ∧ n = 0) ∨
    (η = none ∧ s = some 2 ∧ Nat.count (fun i => I i ≠ none) n = 0) ∨
    (η = none ∧ s = some 1 ∧ Nat.count (fun i => I i ≠ none) n = 1 ∧
      ∃ m, n = m + 1 ∧ I m ≠ none)

/-- One toppling of the site itself. -/
lemma phase_succ {η : Option ℕ} {I : ℕ → Instr d} {n : ℕ} {s : Option ℕ} (h : Phase η I n s)
    (hs : 0 < actives s) :
    (I n = none → Phase η I (n + 1) (sleepTry s)) ∧
      (I n ≠ none → Phase η I (n + 1) (some (actives s - 1))) := by
  rcases h with h | ⟨hη, rfl, rfl⟩ | ⟨hη, rfl, hc⟩ | ⟨hη, rfl, hc, m, hm, hI⟩
  · omega
  · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
  · refine ⟨fun hI => Or.inr (Or.inr (Or.inl ⟨hη, rfl, ?_⟩)),
      fun hI => Or.inr (Or.inr (Or.inr ⟨hη, rfl, ?_, n, rfl, hI⟩))⟩
    · rw [Nat.count_succ, ite_eq_right (not_not.2 hI), hc]
    · rw [Nat.count_succ, ite_eq_left hI, hc]
  · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩

/-- The state of a site which held no active particle, as long as it receives at most one. -/
lemma state_of_one (η : Site d → Option ℕ) (ξ : RunStacks d) (w : Site d)
    (hw : actives (η w) = 0) (q : List (Site d)) (hq : LegalFrom η ξ q) (h1 : OneArrival ξ w q) :
    ((∀ y n, n < q.count y → ¬Hits ξ w y n) ∧ q.count w = 0 ∧ (runFrom η ξ q).1 w = η w) ∨
      ((∃ y n, n < q.count y ∧ Hits ξ w y n) ∧
        Phase (η w) (ξ.1 w) (q.count w) ((runFrom η ξ q).1 w)) := by
  induction q using List.reverseRecOn with
  | nil => exact Or.inl ⟨fun y n h => absurd h (by simp), rfl, rfl⟩
  | append_singleton q x ih =>
    obtain ⟨hq', hx⟩ := (legalFrom_snoc η ξ q x).1 hq
    have ih := ih hq' h1.mono
    have hmono : ∀ y n, n < q.count y → n < (q ++ [x]).count y := fun y n h => by
      rw [List.count_append]
      omega
    have hnew : q.count x < (q ++ [x]).count x := by
      rw [List.count_append, List.count_singleton_self]
      omega
    have hsplit : ∀ y n, n < (q ++ [x]).count y → n < q.count y ∨ (y = x ∧ n = q.count x) := by
      intro y n h
      by_cases hy : y = x
      · subst hy
        rw [List.count_append, List.count_singleton_self] at h
        rcases Nat.lt_or_ge n (q.count y) with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨rfl, by omega⟩
      · rw [List.count_append, List.count_singleton, ite_eq_right (by simpa using Ne.symm hy)] at h
        exact Or.inl h
    have hrun : (runFrom η ξ (q ++ [x])).1
        = useK nbr x (ξ.1 x (q.count x)) (ξ.2 x (q.count x)) (runFrom η ξ q).1 := by
      rw [runFrom_snoc, runFrom_count]
    by_cases hxw : x = w
    · subst hxw
      rcases ih with ⟨_, _, hs⟩ | ⟨⟨y, n, hn, hh⟩, hp⟩
      · rw [hs] at hx
        omega
      refine Or.inr ⟨⟨y, n, hmono y n hn, hh⟩, ?_⟩
      have hstep := phase_succ hp hx
      rw [hrun, List.count_append, List.count_singleton_self]
      cases hI : ξ.1 x (q.count x) with
      | none =>
        simp only [useK, Function.update_self]
        exact hstep.1 hI
      | some e =>
        have hne : x ≠ nbr x e := (nbr_ne x e).symm
        have : (useK nbr x (some e) (ξ.2 x (q.count x)) (runFrom η ξ q).1) x
            = some (actives ((runFrom η ξ q).1 x) - 1) := by
          simp only [useK]
          split_ifs
          · rw [Function.update_of_ne hne, Function.update_self]
          · rw [Function.update_self]
        rw [this]
        exact hstep.2 (by rw [hI]; simp)
    · have hwx : w ≠ x := Ne.symm hxw
      have hcw : (q ++ [x]).count w = q.count w := by
        rw [List.count_append, List.count_singleton, ite_eq_right (by simpa using hxw), Nat.add_zero]
      by_cases hh : Hits ξ w x (q.count x)
      · have hold : ∀ y n, n < q.count y → ¬Hits ξ w y n := by
          intro y n hn h
          obtain ⟨rfl, rfl⟩ := h1 y n x (q.count x) (hmono y n hn) hnew h hh
          exact lt_irrefl _ hn
        rcases ih with ⟨_, hc, hs⟩ | ⟨⟨y, n, hn, h⟩, _⟩
        swap
        · exact absurd h (hold y n hn)
        refine Or.inr ⟨⟨x, q.count x, hnew, hh⟩, ?_⟩
        obtain ⟨e, hI, hk, he⟩ := hh
        have : (runFrom η ξ (q ++ [x])).1 w = arrive (η w) := by
          rw [hrun, hI, hk]
          simp only [useK, ite_true, he]
          rw [Function.update_self, Function.update_of_ne hwx, hs]
        rw [this, hcw, hc]
        have h0 : η w = none ∨ η w = some 0 := by
          cases h : η w with
          | none => exact Or.inl rfl
          | some k =>
            rw [h] at hw
            exact Or.inr (congrArg some hw)
        rcases h0 with h0 | h0 <;> rw [h0]
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Nat.count_zero _⟩))
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · have hsame : (runFrom η ξ (q ++ [x])).1 w = (runFrom η ξ q).1 w := by
          rw [hrun]
          cases hI : ξ.1 x (q.count x) with
          | none =>
            simp only [useK]
            rw [Function.update_of_ne hwx]
          | some e =>
            simp only [useK]
            split_ifs with hk
            · have he : w ≠ nbr x e := fun h => hh ⟨e, hI, hk, h.symm⟩
              rw [Function.update_of_ne he, Function.update_of_ne hwx]
            · rw [Function.update_of_ne hwx]
        rcases ih with ⟨h0, hc, hs⟩ | ⟨⟨y, n, hn, h⟩, hp⟩
        · refine Or.inl ⟨fun y n hn h => ?_, hcw.trans hc, hsame.trans hs⟩
          rcases hsplit y n hn with hn | ⟨rfl, rfl⟩
          · exact h0 y n hn h
          · exact hh h
        · refine Or.inr ⟨⟨y, n, hmono y n hn, h⟩, ?_⟩
          rw [hcw, hsame]
          exact hp

/-- **A retained jump from a site which held no active particle and has received at most one** is
jump 0 of the site with no sleep instruction before it (the sleep instructions do not matter if
the site held a sleeper), or, if it held a sleeper, jump 1 directly after jump 0. -/
theorem sends_of_jump (η : Site d → Option ℕ) (ξ : RunStacks d) (q : List (Site d)) (w : Site d)
    (hq : LegalFrom η ξ (q ++ [w])) (hw : actives (η w) = 0) (h1 : OneArrival ξ w q)
    (g : Fin d × Bool) (hI : ξ.1 w (q.count w) = some g) (hc : ξ.2 w (q.count w) = true) :
    ((decide (η w = none) = true ∨ gapBit (ξ.1 w) 0 = false) ∧
        jumpDir (ξ.1 w) 0 = nbr 0 g ∧ ξ.2 w (jumpAt (ξ.1 w) 0) = true) ∨
      (decide (η w = none) = true ∧ gapBit (ξ.1 w) 1 = false ∧
        jumpDir (ξ.1 w) 1 = nbr 0 g ∧ ξ.2 w (jumpAt (ξ.1 w) 1) = true) := by
  classical
  obtain ⟨hq', hx⟩ := (legalFrom_snoc η ξ q w).1 hq
  have hnI : ξ.1 w (q.count w) ≠ none := by rw [hI]; simp
  have hdir : ∀ k, jumpAt (ξ.1 w) k = q.count w → jumpDir (ξ.1 w) k = nbr 0 g := by
    intro k hk
    unfold jumpDir
    rw [hk, hI]
  have hnth : ∀ k, Nat.count (fun i => ξ.1 w i ≠ none) (q.count w) = k →
      jumpAt (ξ.1 w) k = q.count w := by
    intro k hk
    subst hk
    exact Nat.nth_count (p := fun i => ξ.1 w i ≠ none) hnI
  rcases state_of_one η ξ w hw q hq' h1 with ⟨_, _, hs⟩ | ⟨_, hp⟩
  · rw [hs] at hx
    omega
  rcases hp with h | ⟨hη, _, hn⟩ | ⟨hη, _, hcnt⟩ | ⟨hη, _, hcnt, m, hm, hIm⟩
  · omega
  · have h0 : jumpAt (ξ.1 w) 0 = q.count w := hnth 0 (by rw [hn, Nat.count_zero])
    refine Or.inl ⟨Or.inr ?_, hdir 0 h0, by rw [h0, hc]⟩
    unfold gapBit
    rw [h0, hn]
    simp
  · have h0 : jumpAt (ξ.1 w) 0 = q.count w := hnth 0 hcnt
    exact Or.inl ⟨Or.inl (decide_eq_true hη), hdir 0 h0, by rw [h0, hc]⟩
  · have h1' : jumpAt (ξ.1 w) 1 = q.count w := hnth 1 hcnt
    have h0 : jumpAt (ξ.1 w) 0 = m := by
      have hcm : Nat.count (fun i => ξ.1 w i ≠ none) m = 0 := by
        rw [hm, Nat.count_succ, ite_eq_left hIm] at hcnt
        omega
      have := Nat.nth_count (p := fun i => ξ.1 w i ≠ none) hIm
      rwa [hcm] at this
    refine Or.inr ⟨decide_eq_true hη, ?_, hdir 1 h1', by rw [h1', hc]⟩
    unfold gapBit
    rw [ite_eq_right one_ne_zero, show (1 : ℕ) - 1 = 0 from rfl, h0, h1', hm]
    simp

/-- The jump number `j` of `x` is retained and goes to a site of `Z`. -/
def Good (ξ : RunStacks d) (Z : Finset (Site d)) (x : Site d) (j : ℕ) : Prop :=
  ∃ g, jumpDir (ξ.1 x) j = nbr 0 g ∧ nbr x g ∈ Z ∧ ξ.2 x (jumpAt (ξ.1 x) j) = true

/-- Five of the first six jumps of the sites of `Z` are retained and stay in `Z`. -/
def Long (ξ : RunStacks d) (Z : Finset (Site d)) : Prop :=
  ∃ S ⊆ Z ×ˢ Finset.range 6, S.card = 5 ∧ ∀ m ∈ S, Good ξ Z m.1 m.2

/-! ## Five retained jumps inside a set of four sites are rare -/

lemma stepLaw_finset (hd : 0 < d) (A : Finset (Site d)) :
    stepLaw d (A : Set (Site d)) ≤ ENNReal.ofReal (A.card * tauOf d) := by
  have h1 : ∀ z : Site d, stepLaw d {z} ≤ ENNReal.ofReal (tauOf d) := by
    intro z
    classical
    have hτ : ENNReal.ofReal (tauOf d) = ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
      unfold tauOf
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_natCast]
      push_cast
      rfl
    rw [hτ, stepLaw, ite_eq_left hd, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
    refine le_trans (mul_le_mul_right ?_ _) (mul_one _).le
    have h : ∀ e : Fin d × Bool, Measure.dirac (nbr (0 : Site d) e) {z}
        = if nbr (0 : Site d) e = z then 1 else 0 := by
      intro e
      rw [Measure.dirac_apply' _ (measurableSet_singleton z), Set.indicator_apply]
      simp
    simp only [h]
    rw [Finset.sum_boole]
    have : (Finset.univ.filter fun e : Fin d × Bool => nbr (0 : Site d) e = z).card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      rw [Finset.mem_filter] at ha hb
      exact Sq_nbr_inj (ha.2.trans hb.2.symm)
    exact_mod_cast this
  have h2 : (A : Set (Site d)) = ⋃ z ∈ A, {z} := by
    ext z
    simp
  rw [h2]
  refine le_trans (measure_biUnion_finset_le _ _) (le_trans (Finset.sum_le_sum fun z _ => h1 z) ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast]

/-- The probability that five given jumps are retained and stay in `Z`. -/
lemma good_prob {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (Z : Finset (Site d)) (hZ : Z.card ≤ 4) (S : Finset (Site d × ℕ)) :
    stackLaw d lam p {ξ | ∀ m ∈ S, Good ξ Z m.1 m.2}
      ≤ ENNReal.ofReal (4 * tauOf d * p) ^ S.card := by
  classical
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have hstep : IsProbabilityMeasure (stepLaw d) := by
    constructor
    rw [stepLaw, ite_eq_left hd, Measure.smul_apply, Measure.finsetSum_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_one, smul_eq_mul]
    rw [mul_comm d 2]
    exact ENNReal.inv_mul_cancel (by simp; omega) (ENNReal.natCast_ne_top _)
  have hcoin : ∀ x : ℝ, IsProbabilityMeasure (coin01 x) := by
    intro x
    have h : max 0 (min x 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    constructor
    unfold coin01 coin
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    simp only [measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h.1 (by linarith [h.2]), add_sub_cancel, ENNReal.ofReal_one]
  set ν : Measure (Bool × Site d × Bool) := (coin01 (sOf lam)).prod ((stepLaw d).prod (coin01 p))
    with hν
  set Φ := fun z : RunStacks d => fun (x : Site d) (n : ℕ) =>
    (gapBit (z.1 x) n, jumpDir (z.1 x) n, z.2 x (jumpAt (z.1 x) n)) with hΦ
  have hmap : (stackLaw d lam p).map Φ
      = Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => ν :=
    GapLawStmt_holds d lam p hd hlam hp
  have hΦm : Measurable Φ := by
    refine measurable_pi_iff.2 fun x => ?_
    have h : Measurable fun z : RunStacks d => fun i : ℕ => (z.1 x i, z.2 x i) :=
      measurable_pi_iff.2 fun i =>
        ((measurable_pi_apply i).comp ((measurable_pi_apply x).comp measurable_fst)).prodMk
          ((measurable_pi_apply i).comp ((measurable_pi_apply x).comp measurable_snd))
    change Measurable fun z : RunStacks d => fun n => Gap.out (fun i => (z.1 x i, z.2 x i)) n
    exact Gap.measurable_out.comp h
  set N : Site d → Finset (Site d) := fun x => Z.image (fun z => z - x) with hN
  set W : Site d → Set (Bool × Site d × Bool) :=
    fun x => Set.univ ×ˢ ((N x : Set (Site d)) ×ˢ {true}) with hW
  have hsub : {ξ : RunStacks d | ∀ m ∈ S, Good ξ Z m.1 m.2}
      ⊆ Φ ⁻¹' {M | ∀ x ∈ S.image Prod.fst,
          ∀ j ∈ (S.filter fun m => m.1 = x).image Prod.snd, M x j ∈ W x} := by
    intro ξ h x _ j hj
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨hmS, hmx⟩ := Finset.mem_filter.1 hm
    subst hmx
    obtain ⟨g, hg, hZg, hc⟩ := h m hmS
    refine ⟨Set.mem_univ _, ?_, hc⟩
    change jumpDir (ξ.1 m.1) m.2 ∈ (N m.1 : Set (Site d))
    rw [hg, Finset.mem_coe, hN]
    refine Finset.mem_image.2 ⟨nbr m.1 g, hZg, ?_⟩
    funext i
    simp only [Pi.sub_apply, nbr, Function.update_apply, Pi.zero_apply]
    split_ifs with h h' <;> subst_vars <;> omega
  refine le_trans (measure_mono hsub) (le_trans (Measure.le_map_apply hΦm.aemeasurable _) ?_)
  rw [hmap, Sq_cyl ν (S.image Prod.fst) (fun x => (S.filter fun m => m.1 = x).image Prod.snd)
    (fun x _ => W x) (fun x _ => MeasurableSet.univ.prod
      ((N x).measurableSet.prod (measurableSet_singleton true)))]
  have hb : ∀ x, ν (W x) ≤ ENNReal.ofReal (4 * tauOf d * p) := by
    intro x
    rw [hν, hW]
    simp only [Measure.prod_prod, measure_univ, one_mul]
    rw [Sq_coin_true p hp]
    have hNc : ((N x).card : ℝ) ≤ 4 := by
      exact_mod_cast le_trans Finset.card_image_le hZ
    have hτ := (Sq_tau_pos d hd).le
    rw [ENNReal.ofReal_mul (p := 4 * tauOf d) (by positivity)]
    exact mul_le_mul_left (le_trans (stepLaw_finset hd _) (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hNc hτ))) _
  refine le_trans (Finset.prod_le_prod fun x _ => Finset.prod_le_prod fun j _ => hb x) ?_
  simp only [Finset.prod_const]
  rw [Finset.prod_pow_eq_pow_sum]
  refine le_of_eq (congrArg _ ?_)
  rw [Finset.card_eq_sum_card_image Prod.fst S]
  refine Finset.sum_congr rfl fun x _ => Finset.card_image_of_injOn ?_
  intro m hm m' hm' h
  rw [Finset.coe_filter] at hm hm'
  exact Prod.ext (hm.2.trans hm'.2.symm) h

lemma long_prob {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hp0 : 0 < p) (hp8 : p < 1 / 8)
    (Z : Finset (Site d)) (hZ : Z.card ≤ 4) :
    (stackLaw d lam p).real {ξ | Long ξ Z} ≤ 1329 * tauOf d ^ 5 := by
  classical
  have hτ := (Sq_tau_pos d hd).le
  have h4 : (0 : ℝ) ≤ 4 * tauOf d * p := mul_nonneg (mul_nonneg (by norm_num) hτ) hp0.le
  have hsub : {ξ : RunStacks d | Long ξ Z}
      ⊆ ⋃ S ∈ (Z ×ˢ Finset.range 6).powersetCard 5, {ξ | ∀ m ∈ S, Good ξ Z m.1 m.2} := by
    rintro ξ ⟨S, hS, hc, hg⟩
    exact Set.mem_biUnion (Finset.mem_powersetCard.2 ⟨hS, hc⟩) hg
  have hmain : stackLaw d lam p {ξ | Long ξ Z}
      ≤ ENNReal.ofReal (42504 * (4 * tauOf d * p) ^ 5) := by
    refine le_trans (measure_mono hsub) (le_trans (measure_biUnion_finset_le _ _) ?_)
    have hcard : ((Z ×ˢ Finset.range 6).powersetCard 5).card ≤ 42504 := by
      rw [Finset.card_powersetCard, Finset.card_product, Finset.card_range]
      refine le_trans (Nat.choose_le_choose 5 (show Z.card * 6 ≤ 24 by omega)) ?_
      decide
    refine le_trans (Finset.sum_le_sum (g := fun _ => ENNReal.ofReal (4 * tauOf d * p) ^ 5)
      fun S hS => ?_) ?_
    · have := good_prob (lam := lam) hd hlam ⟨hp0.le, by linarith⟩ Z hZ S
      rwa [(Finset.mem_powersetCard.1 hS).2] at this
    · rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (p := 42504) (by norm_num),
        ENNReal.ofReal_pow h4, show ENNReal.ofReal 42504 = ((42504 : ℕ) : ℝ≥0∞) by
          rw [← ENNReal.ofReal_natCast]; norm_num]
      exact mul_le_mul_left (by exact_mod_cast hcard) _
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmain
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  refine le_trans h ?_
  have h5 : (4 * p) ^ 5 ≤ (1 / 2 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
  have h6 : (4 * tauOf d * p) ^ 5 = (4 * p) ^ 5 * tauOf d ^ 5 := by ring
  rw [h6, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  nlinarith [h5]

end SquaresRun

end ArwHighDim.Seeded
