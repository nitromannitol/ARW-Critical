/-
When every visit draws its cell afresh, the pending visits of a state start independent trees:
`M ^ h f (t) = W(t) ν f` for the operator and the root law without lookback. The subtree of vertex
`v` of the heap is the image of the heap under `i ↦ i + (v - 1) 2 ^ depth(i)`.
-/
import LongRange.Tree.Fresh

namespace ArwLongrange
namespace StageB
namespace RankExact

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {𝕜 : Type} [RCLike 𝕜]
  {P : G → ℝ} {δ s : ℝ} {r p : 𝕜}

/-! ## The shift of the heap -/

/-- The vertex of the subtree of `v` which corresponds to `i`. -/
def sh (v i : ℕ) : ℕ := i + (v - 1) * 2 ^ Nat.log2 i

lemma sh_one (v : ℕ) (hv : 1 ≤ v) : sh v 1 = v := by
  have : Nat.log2 1 = 0 := by decide
  rw [sh, this]
  omega

private lemma pow_le (i : ℕ) (hi : 1 ≤ i) : 2 ^ Nat.log2 i ≤ i ∧ i < 2 ^ (Nat.log2 i + 1) :=
  (Nat.log2_eq_iff (by omega)).1 rfl

lemma le_sh (v i : ℕ) : i ≤ sh v i := Nat.le_add_right _ _

lemma log_sh (v i : ℕ) (hv : 1 ≤ v) (hi : 1 ≤ i) :
    Nat.log2 (sh v i) = Nat.log2 v + Nat.log2 i := by
  have h1 := pow_le v hv
  have h2 := pow_le i hi
  have hs : sh v i + 2 ^ Nat.log2 i = v * 2 ^ Nat.log2 i + i := by
    obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
    rw [sh, Nat.add_sub_cancel]
    ring
  refine (Nat.log2_eq_iff (by have := le_sh v i; omega)).2 ⟨?_, ?_⟩
  · have h3 := Nat.mul_le_mul_right (2 ^ Nat.log2 i) h1.1
    rw [pow_add]
    omega
  · have h3 := Nat.mul_le_mul_right (2 ^ Nat.log2 i) (Nat.succ_le_of_lt h1.2)
    have h4 : 2 ^ (Nat.log2 v + Nat.log2 i + 1) = 2 ^ (Nat.log2 v + 1) * 2 ^ Nat.log2 i := by
      rw [← pow_add]
      congr 1
      omega
    have h5 : 2 ^ (Nat.log2 i + 1) = 2 * 2 ^ Nat.log2 i := by rw [pow_succ']
    rw [Nat.succ_mul] at h3
    omega

private lemma log_div (i k : ℕ) : Nat.log2 (i / 2 ^ k) = Nat.log2 i - k := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log_div_base_pow]

lemma sh_div (v i k : ℕ) (hk : k ≤ Nat.log2 i) : sh v i / 2 ^ k = sh v (i / 2 ^ k) := by
  have e : 2 ^ Nat.log2 i = 2 ^ (Nat.log2 i - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [sh, sh, log_div, e, ← mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]

lemma sh_mod (v i : ℕ) (hi : 1 ≤ Nat.log2 i) : sh v i % 2 = i % 2 := by
  obtain ⟨n, hn⟩ : ∃ n, Nat.log2 i = n + 1 := ⟨Nat.log2 i - 1, by omega⟩
  rw [sh, hn, pow_succ, ← mul_assoc, Nat.add_mul_mod_self_right]

lemma sh_sh (v u i : ℕ) (_hv : 1 ≤ v) (hu : 1 ≤ u) (hi : 1 ≤ i) :
    sh v (sh u i) = sh (sh v u) i := by
  have e : sh v u - 1 = (u - 1) + (v - 1) * 2 ^ Nat.log2 u := by
    have := Nat.one_le_iff_ne_zero.1 hu
    rw [sh]
    omega
  rw [show sh v (sh u i) = sh u i + (v - 1) * 2 ^ Nat.log2 (sh u i) from rfl, log_sh u i hu hi,
    show sh (sh v u) i = i + (sh v u - 1) * 2 ^ Nat.log2 i from rfl, e, sh, pow_add]
  ring

lemma sh_inj (v i j : ℕ) (hv : 1 ≤ v) (hi : 1 ≤ i) (hj : 1 ≤ j) (e : sh v i = sh v j) :
    i = j := by
  have h1 := congrArg Nat.log2 e
  rw [log_sh v i hv hi, log_sh v j hv hj] at h1
  have h2 : Nat.log2 i = Nat.log2 j := by omega
  rw [sh, sh, h2] at e
  omega

/-! ## Presence and subtrees -/

omit [AddCommGroup G] [DecidableEq G] in
lemma present_child (T : ℕ → TCell G) (i j : ℕ) (hi : 1 ≤ i) (hj : j < 2) :
    Present T (2 * i + j) ↔ Present T i ∧ j < ((T i).kids : ℕ) := by
  have hl : Nat.log2 (2 * i + j) = Nat.log2 i + 1 := by
    have h1 := pow_le i hi
    refine (Nat.log2_eq_iff (by omega)).2 ?_
    rw [pow_succ 2 (Nat.log2 i + 1), pow_succ 2 (Nat.log2 i)]
    rw [pow_succ 2 (Nat.log2 i)] at h1
    omega
  have h0 : (2 * i + j) / 2 = i := by omega
  have hm : (2 * i + j) % 2 = j := by omega
  have hd : ∀ k, (2 * i + j) / 2 ^ (k + 1) = i / 2 ^ k := fun k => by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, h0]
  unfold Present
  rw [hl, Nat.forall_lt_succ_left]
  simp only [pow_zero, Nat.div_one, zero_add, pow_one, hm, h0, hd]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨⟨hi, h2⟩, h1⟩
  · rintro ⟨⟨-, h2⟩, h1⟩
    exact ⟨by omega, h1, h2⟩

omit [AddCommGroup G] [DecidableEq G] in
lemma present_one (T : ℕ → TCell G) : Present T 1 := by
  refine ⟨le_rfl, fun k hk => ?_⟩
  rw [show Nat.log2 1 = 0 by decide] at hk
  omega

omit [AddCommGroup G] [DecidableEq G] in
lemma present_child_one (T : ℕ → TCell G) (j : ℕ) (hj : j < 2) :
    Present T (2 + j) ↔ j < ((T 1).kids : ℕ) := by
  have := present_child T 1 j le_rfl hj
  rw [mul_one] at this
  exact this.trans (and_iff_right (present_one T))

/-- The subtree of `v`, with the step to `v` erased. -/
def sub (v : ℕ) (T : ℕ → TCell G) : ℕ → TCell G := fun i =>
  if i = 0 then blank else if i = 1 then { T v with step := 0 } else T (sh v i)

omit [DecidableEq G] in
lemma sub_zero (v : ℕ) (T : ℕ → TCell G) : sub v T 0 = blank := rfl

omit [DecidableEq G] in
lemma sub_one (v : ℕ) (T : ℕ → TCell G) : sub v T 1 = { T v with step := 0 } := rfl

omit [DecidableEq G] in
lemma sub_two (v i : ℕ) (hi : 2 ≤ i) (T : ℕ → TCell G) : sub v T i = T (sh v i) := by
  rw [sub, ite_eq_right (by omega : i ≠ 0), ite_eq_right (by omega : i ≠ 1)]

omit [DecidableEq G] in
lemma sub_kids (v i : ℕ) (hv : 1 ≤ v) (hi : 1 ≤ i) (T : ℕ → TCell G) :
    (sub v T i).kids = (T (sh v i)).kids := by
  unfold sub
  rw [ite_eq_right (by omega : i ≠ 0)]
  split_ifs with h1
  · subst h1
    rw [sh_one v hv]
  · rfl

omit [DecidableEq G] in
lemma present_sub (T : ℕ → TCell G) (v i : ℕ) (hv : Present T v) (hi : 1 ≤ i) :
    Present (sub v T) i ↔ Present T (sh v i) := by
  have hv1 : 1 ≤ v := hv.1
  have key : ∀ k < Nat.log2 i,
      (sh v i / 2 ^ k % 2 < ((T (sh v i / 2 ^ (k + 1))).kids : ℕ) ↔
        i / 2 ^ k % 2 < ((sub v T (i / 2 ^ (k + 1))).kids : ℕ)) := fun k hk => by
    have h1 : 1 ≤ i / 2 ^ (k + 1) := (Nat.one_le_div_iff (Nat.two_pow_pos _)).2
      ((Nat.pow_le_pow_right two_pos hk).trans (pow_le i hi).1)
    rw [sh_div v i k hk.le, sh_div v i (k + 1) hk, sh_mod v _ (by rw [log_div]; omega),
      sub_kids v _ hv1 h1]
  have hq : sh v i / 2 ^ Nat.log2 i = v := by
    have h1 : i / 2 ^ Nat.log2 i = 1 := by
      have := pow_le i hi
      rw [pow_succ] at this
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [sh_div v i _ le_rfl, h1, sh_one v hv1]
  have hup : ∀ k, sh v i / 2 ^ (Nat.log2 i + k) = v / 2 ^ k := fun k => by
    rw [pow_add, ← Nat.div_div_eq_div_mul, hq]
  unfold Present
  rw [log_sh v i hv1 hi]
  constructor
  · rintro ⟨-, h1⟩
    refine ⟨hi.trans (le_sh v i), fun k hk => ?_⟩
    rcases lt_or_ge k (Nat.log2 i) with h2 | h2
    · exact (key k h2).2 (h1 k h2)
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h2
      rw [hup, add_assoc, hup]
      exact hv.2 n (by omega)
  · rintro ⟨-, h1⟩
    exact ⟨hi, fun k hk => (key k hk).1 (h1 k (by omega))⟩

omit [DecidableEq G] in
lemma sub_update (T : ℕ → TCell G) (v m : ℕ) (hv : 1 ≤ v) (hm : 2 ≤ m) (c : TCell G) :
    sub v (Function.update T (sh v m) c) = Function.update (sub v T) m c := by
  have h1 : v ≠ sh v m := fun e => by
    have h2 := sh_inj v 1 m hv le_rfl (by omega) (by rwa [sh_one v hv])
    omega
  funext i
  by_cases hi : i = m
  · subst hi
    rw [Function.update_self, sub, ite_eq_right (by omega : i ≠ 0), ite_eq_right (by omega : i ≠ 1),
      Function.update_self]
  rw [Function.update_of_ne hi]
  unfold sub
  split_ifs with h0 h2
  · rfl
  · rw [Function.update_of_ne h1]
  · rw [Function.update_of_ne]
    exact fun e => hi (sh_inj v i m hv (by omega) (by omega) e)

omit [DecidableEq G] in
lemma sub_sub (T : ℕ → TCell G) (w u : ℕ) (hw : 1 ≤ w) (hu : 2 ≤ u) :
    sub u (sub w T) = sub (sh w u) T := by
  have h1 : 2 ≤ sh w u := hu.trans (le_sh w u)
  funext i
  by_cases i0 : i = 0
  · rw [i0, sub_zero, sub_zero]
  by_cases i1 : i = 1
  · rw [i1, sub_one, sub_one, sub_two w u hu]
  have h2 : 2 ≤ i := by omega
  rw [sub_two u i h2, sub_two w _ (h2.trans (le_sh u i)), sub_two _ i h2,
    sh_sh w u i hw (by omega) (by omega)]

/-! ## Visits without lookback -/

omit [AddCommGroup G] [DecidableEq G] in
lemma freshVisits_zero (l : List ℕ) :
    freshVisits P s r p l (fun _ => (0 : 𝕜)) = fun _ : ℕ → TCell G => 0 := by
  simpa using freshVisits_mul (P := P) (s := s) (r := r) (p := p) l
    (a := fun _ : ℕ → TCell G => (0 : 𝕜)) (g := fun _ => 0) (fun _ _ _ _ => rfl)

omit [DecidableEq G] in
/-- Visits in a subtree are visits of the subtree. -/
lemma freshVisits_shift (v : ℕ) (l : List ℕ) (hl : ∀ m ∈ l, 2 ≤ m) (g : (ℕ → TCell G) → 𝕜)
    (T : ℕ → TCell G) (hv : Present T v) :
    freshVisits P s r p (l.map (sh v)) (fun T => g (sub v T)) T
      = freshVisits P s r p l g (sub v T) := by
  induction l generalizing T with
  | nil => rfl
  | cons m l ih =>
    have hm := hl m List.mem_cons_self
    have ih' := ih fun m hm => hl m (List.mem_cons_of_mem _ hm)
    have hp := present_sub T v m hv (by omega)
    have hv1 : 1 ≤ v := hv.1
    have hlt : v < sh v m := by
      have h1 : 1 ≤ Nat.log2 m := (Nat.le_log2 (by omega)).2 (by simpa using hm)
      have h2 : (v - 1) * 2 ≤ (v - 1) * 2 ^ Nat.log2 m :=
        Nat.mul_le_mul_left _ (le_self_pow₀ one_le_two (by omega))
      unfold sh
      omega
    have hv' : ∀ c, Present (Function.update T (sh v m) c) v := fun c =>
      (present_update c fun _ => ((Nat.div_le_self _ _).trans_lt hlt).ne).2 hv
    simp only [List.map_cons, freshVisits, freshVisit, ← hp]
    split_ifs
    · refine congrArg (freshMean P s r p) (funext fun c => ?_)
      rw [ih' _ (hv' c), sub_update T v m hv1 hm]
    · exact ih' T hv

/-! ## The levels of the heap -/

/-- The vertices of depth `a, …, a + n - 1`. -/
def lv (a n : ℕ) : List ℕ := List.range' (2 ^ a) (2 ^ (a + n) - 2 ^ a)

lemma mem_lv (a n m : ℕ) : m ∈ lv a n ↔ 2 ^ a ≤ m ∧ m < 2 ^ (a + n) := by
  have := Nat.pow_le_pow_right (two_pos) (Nat.le_add_right a n)
  rw [lv, List.mem_range'_1]
  omega

lemma lv_one (a : ℕ) : lv a 1 = List.range' (2 ^ a) (2 ^ a) := by
  rw [lv, pow_succ]
  congr 1
  omega

lemma lv_add (a n k : ℕ) : lv a (n + k) = lv a n ++ lv (a + n) k := by
  have h1 := Nat.pow_le_pow_right (two_pos) (Nat.le_add_right a n)
  have h2 := Nat.pow_le_pow_right (two_pos) (Nat.le_add_right (a + n) k)
  have e : 2 ^ (a + n) = 2 ^ a + 1 * (2 ^ (a + n) - 2 ^ a) := by omega
  unfold lv
  rw [← add_assoc a n k]
  conv_rhs => arg 2; arg 1; rw [e]
  rw [List.range'_append]
  congr 1
  omega

private lemma filter_level (v n : ℕ) (hv : 1 ≤ v) :
    (lv (Nat.log2 v + n) 1).filter (fun m => decide (m / 2 ^ n = v)) = (lv n 1).map (sh v) := by
  have h1 := pow_le v hv
  set Q : ℕ := 2 ^ n with hQ
  have hQ0 : 0 < Q := Nat.two_pow_pos n
  have hlow : 2 ^ (Nat.log2 v + n) ≤ v * Q := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ h1.1
  have hhigh : (v + 1) * Q ≤ 2 ^ (Nat.log2 v + n) + 2 ^ (Nat.log2 v + n) := by
    have := Nat.mul_le_mul_right Q (Nat.succ_le_of_lt h1.2)
    rw [pow_succ] at this
    rw [pow_add, ← hQ]
    linarith
  have hr : (lv n 1).map (sh v) = List.range' (v * Q) Q := by
    have e : (lv n 1).map (sh v) = (List.range' Q Q).map ((v - 1) * Q + ·) := by
      rw [lv_one]
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range'_1] at hi
      have : Nat.log2 i = n := (Nat.log2_eq_iff (by omega)).2 ⟨hi.1, by rw [pow_succ]; omega⟩
      rw [sh, this, add_comm]
    rw [e, List.map_add_range']
    congr 1
    obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.succ_mul]
  have hmem : ∀ m, m / Q = v ↔ v * Q ≤ m ∧ m < (v + 1) * Q := fun m => by
    constructor
    · rintro rfl
      exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hQ0).1 (Nat.lt_succ_self _)⟩
    · rintro ⟨h1, h2⟩
      exact Nat.div_eq_of_lt_le h1 h2
  rw [hr, lv_one]
  set R := 2 ^ (Nat.log2 v + n) with hR
  rw [Nat.succ_mul] at hhigh
  have e : List.range' R R = List.range' R (v * Q - R) ++ List.range' (v * Q) Q ++
      List.range' (v * Q + Q) (R + R - (v * Q + Q)) := by
    have e1 : v * Q = R + 1 * (v * Q - R) := by omega
    have e2 : v * Q + Q = R + 1 * (v * Q - R + Q) := by omega
    conv_rhs => arg 1; arg 2; arg 1; rw [e1]
    rw [List.range'_append]
    conv_rhs => arg 2; arg 1; rw [e2]
    rw [List.range'_append]
    congr 1
    omega
  rw [e, List.filter_append, List.filter_append, List.filter_eq_nil_iff.2, List.filter_eq_self.2,
    List.filter_eq_nil_iff.2, List.nil_append, List.append_nil]
  · intro m hm
    rw [List.mem_range'_1] at hm
    rw [decide_eq_true_eq, hmem, Nat.succ_mul]
    omega
  · intro m hm
    rw [List.mem_range'_1] at hm
    rw [decide_eq_true_eq, hmem, Nat.succ_mul]
    omega
  · intro m hm
    rw [List.mem_range'_1] at hm
    rw [decide_eq_true_eq, hmem]
    omega

/-- The vertices of the levels below `v` are the shifted levels. -/
lemma filter_lv (v a n : ℕ) (hv : 1 ≤ v) :
    (lv (Nat.log2 v + a) n).filter (fun m => decide (m / 2 ^ (Nat.log2 m - Nat.log2 v) = v))
      = (lv a n).map (sh v) := by
  induction n with
  | zero => simp [lv]
  | succ n ih =>
    rw [lv_add, lv_add a, List.filter_append, List.map_append, ih, add_assoc,
      ← filter_level v (a + n) hv]
    refine congrArg _ (List.filter_congr fun m hm => ?_)
    rw [lv_one, List.mem_range'_1] at hm
    have : Nat.log2 m = Nat.log2 v + (a + n) :=
      (Nat.log2_eq_iff (by have := Nat.two_pow_pos (Nat.log2 v + (a + n)); omega)).2
        ⟨hm.1, by rw [pow_succ]; omega⟩
    rw [this, Nat.add_sub_cancel_left]

omit [DecidableEq G] in
/-- Visits of the levels `log v + a, …` seen by a function of the subtree of `v` are visits of the
levels below `v`. -/
lemma freshVisits_below (hP : IsStepLaw P δ) (v a n : ℕ) (hv : 1 ≤ v)
    (g : (ℕ → TCell G) → 𝕜) :
    freshVisits P s r p (lv (Nat.log2 v + a) n) (fun T => g (sub v T))
      = freshVisits P s r p ((lv a n).map (sh v)) (fun T => g (sub v T)) := by
  have hpos : ∀ m ∈ lv (Nat.log2 v + a) n, 1 ≤ m := fun m hm =>
    Nat.one_le_two_pow.trans ((mem_lv _ _ _).1 hm).1
  have hlog : ∀ m ∈ lv (Nat.log2 v + a) n, Nat.log2 v ≤ Nat.log2 m := fun m hm => by
    have h2 := (Nat.le_log2 (Nat.one_le_iff_ne_zero.1 (hpos m hm))).2 ((mem_lv _ _ _).1 hm).1
    omega
  rw [← filter_lv v a n hv]
  refine freshVisits_filter hP (fun m => m / 2 ^ (Nat.log2 m - Nat.log2 v) = v) _
    (fun b hb hq T c => ?_) fun m hm hpm k hk => ?_
  · have hbl := hlog b hb
    have hbv : v ≠ b := fun e => hq (by rw [← e, Nat.sub_self, pow_zero, Nat.div_one])
    refine congrArg g (funext fun i => ?_)
    by_cases i0 : i = 0
    · rw [i0, sub_zero, sub_zero]
    by_cases i1 : i = 1
    · rw [i1, sub_one, sub_one, Function.update_of_ne hbv]
    have h2 : 2 ≤ i := by omega
    rw [sub_two v i h2, sub_two v i h2, Function.update_of_ne]
    intro e
    apply hq
    have h3 : Nat.log2 (sh v i) - Nat.log2 v = Nat.log2 i := by
      rw [log_sh v i hv (by omega)]
      omega
    have h4 : i / 2 ^ Nat.log2 i = 1 := by
      have := pow_le i (by omega)
      rw [pow_succ] at this
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [← e, h3, sh_div v i _ le_rfl, h4, sh_one v hv]
  · -- a vertex which lies above a vertex below `v`, and not above `v`, is below `v`
    have hbl := hlog _ hk
    have hk' : k + 1 ≤ Nat.log2 m := by
      have h1 := (Nat.one_le_div_iff (Nat.two_pow_pos _)).1 (hpos _ hk)
      exact (Nat.le_log2 (Nat.one_le_iff_ne_zero.1 (hpos m hm))).2 h1
    rw [log_div] at hbl ⊢
    rw [Nat.div_div_eq_div_mul, ← pow_add,
      show k + 1 + (Nat.log2 m - (k + 1) - Nat.log2 v) = Nat.log2 m - Nat.log2 v by omega]
    exact hpm

/-! ## The operators, and the identity -/

/-- The state of the subtree of `v`. -/
def st (h v : ℕ) (T : ℕ → TCell G) : TState G h := fun i => sub v T i

/-- The mean operator without lookback. -/
noncomputable def freshOp (P : G → ℝ) (s : ℝ) (r p : 𝕜) (f : TState G h → 𝕜) (t : TState G h) :
    𝕜 :=
  freshVisits P s r p (List.range' (2 ^ h) (2 ^ h))
    (fun T => ∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then f (childState h T j) else 0) t.tree

/-- The root law without lookback. -/
noncomputable def freshNu (P : G → ℝ) (s : ℝ) (r p : 𝕜) (f : TState G h → 𝕜) : 𝕜 :=
  rootAvg s r p fun b k => freshVisits P s r p (List.range' 2 (2 ^ h - 2))
    (fun T => f fun i => T i) (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩)

omit [DecidableEq G] in
private lemma childState_eq (T : ℕ → TCell G) (j : Fin 2) :
    childState h T j = st h (2 + j) T := by
  funext i
  have e : sh (2 + j) i = i + (1 + (j : ℕ)) * 2 ^ Nat.log2 i := by
    rw [sh, show 2 + (j : ℕ) - 1 = 1 + j by omega]
  unfold childState st sub
  split_ifs with h0 h1
  · rfl
  · have : (i : ℕ) + (1 + (j : ℕ)) * 2 ^ Nat.log2 i = 2 + j := by
      rw [← e, h1, sh_one _ (by omega)]
    simp only [this]
  · simp only [e]

private lemma sum_two_mul (g : ℕ → 𝕜) (a b : ℕ) (hab : a ≤ b) :
    ∑ u ∈ Finset.Ico (2 * a) (2 * b), g u = ∑ i ∈ Finset.Ico a b, (g (2 * i) + g (2 * i + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ← ih, show 2 * (b + 1) = 2 * b + 1 + 1 by ring,
      Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), add_assoc]

omit [DecidableEq G] in
/-- The number of present vertices of depth `h` is `W`. -/
private lemma count (hh : 1 ≤ h) (t : TState G h) :
    ∑ u ∈ Finset.Ico (2 ^ h) (2 ^ (h + 1)), (if Present t.tree u then (1 : 𝕜) else 0)
      = (frontier t : 𝕜) := by
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  rw [show Finset.Ico (2 ^ (n + 1)) (2 ^ (n + 1 + 1))
    = Finset.Ico (2 * 2 ^ n) (2 * 2 ^ (n + 1)) by rw [← pow_succ', ← pow_succ']]
  rw [sum_two_mul _ _ _ (by rw [pow_succ]; omega), frontier, Nat.cast_sum]
  refine Finset.sum_congr (by rw [Nat.add_sub_cancel]) fun i hi => ?_
  rw [Finset.mem_Ico] at hi
  have hi1 : 1 ≤ i := le_trans Nat.one_le_two_pow hi.1
  have e0 : Present t.tree (2 * i) ↔ Present t.tree i ∧ 0 < ((t.tree i).kids : ℕ) := by
    simpa using present_child t.tree i 0 hi1 two_pos
  have e1 := present_child t.tree i 1 hi1 one_lt_two
  simp only [e0, e1]
  by_cases hp : Present t.tree i
  · simp only [hp, true_and, ite_true]
    have := (t.tree i).kids.isLt
    obtain h0 | h0 | h0 : ((t.tree i).kids : ℕ) = 0 ∨ ((t.tree i).kids : ℕ) = 1 ∨
        ((t.tree i).kids : ℕ) = 2 := by omega
    all_goals rw [h0]; norm_num
  · simp [hp]

omit [DecidableEq G] in
/-- **Without lookback, `M ^ h = W ν`.** -/
theorem freshOp_pow (hP : IsStepLaw P δ) (H : Small s r p) (hh : 1 ≤ h)
    (f : TState G h → 𝕜) (B : ℝ) (hf : ∀ t, ‖f t‖ ≤ B) (t : TState G h) :
    (freshOp P s r p)^[h] f t = Wfun t * freshNu P s r p f := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf fun _ => blank)
  -- the state at a vertex, counted if the vertex is there
  set X : ℕ → (ℕ → TCell G) → 𝕜 := fun u T => if Present T u then f (st h u T) else 0 with hX
  have bX : ∀ u T, ‖X u T‖ ≤ B := fun u T => by
    simp only [hX]
    split_ifs
    · exact hf _
    · simpa using hB
  set F : ℕ → (ℕ → TCell G) → 𝕜 :=
    fun k T => ∑ u ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), X u T with hF
  have bF : ∀ k T, ‖F k T‖ ≤ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card * B := fun k T => by
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun u _ => bX u T
  have hdeep : ∀ n m : ℕ, m ∈ lv h n → 2 ≤ m := fun n m hm => by
    rw [mem_lv] at hm
    exact le_trans (le_self_pow₀ one_le_two (by omega)) hm.1
  have pow : ∀ k, 1 ≤ k → ∀ t : TState G h,
      (freshOp P s r p)^[k] f t = freshVisits P s r p (lv h k) (F k) t.tree := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro t
      rw [Function.iterate_one, freshOp, lv_one]
      refine congrFun (congrArg _ (funext fun T => ?_)) _
      have hIco : Finset.Ico (2 ^ 1) (2 ^ (1 + 1)) = ({2, 3} : Finset ℕ) := by decide
      have p2 : Present T 2 ↔ 0 < ((T 1).kids : ℕ) := present_child_one T 0 two_pos
      have p3 : Present T 3 ↔ 1 < ((T 1).kids : ℕ) := present_child_one T 1 one_lt_two
      simp only [hF, hIco]
      rw [Finset.sum_pair (by decide), Fin.sum_univ_two]
      simp only [hX, p2, p3, childState_eq, Fin.val_zero, Fin.val_one, add_zero]
    | succ k hk ih =>
      intro t
      have step : ∀ (j : Fin 2) (T : ℕ → TCell G), (∀ i ∉ List.range' (2 ^ h) (2 ^ h),
          T i = t.tree i) → (j : ℕ) < ((T 1).kids : ℕ) →
          (freshOp P s r p)^[k] f (childState h T j)
            = freshVisits P s r p (lv (h + 1) k) (fun T => F k (sub (2 + j) T)) T := by
        intro j T hT hj
        have hw2 : Present T (2 + j) := (present_child_one T j j.isLt).2 hj
        have hlog : Nat.log2 (2 + (j : ℕ)) = 1 := by
          refine (Nat.log2_eq_iff (by omega)).2 ?_
          have := j.isLt
          omega
        have hblank : ∀ i, 2 ^ (h + 1) ≤ i → T i = blank := fun i hi => by
          rw [pow_succ] at hi
          rw [hT i (by rw [List.mem_range'_1]; omega), TState.tree, dite_eq_right]
          have := Nat.two_pow_pos h
          omega
        have htree : (childState h T j).tree = sub (2 + j) T := by
          funext i
          by_cases hi : i < 2 ^ h
          · rw [TState.tree, dite_eq_left hi, childState_eq]
            rfl
          · have h2 := Nat.two_pow_pos h
            have h3 : h ≤ Nat.log2 i := (Nat.le_log2 (by omega)).2 (by omega)
            have h5 : 2 ^ (h + 1) ≤ sh (2 + j) i := by
              refine (Nat.le_log2 (by have := le_sh (2 + j) i; omega)).1 ?_
              rw [log_sh _ i (by omega) (by omega), hlog]
              omega
            have h6 : 2 ≤ i := le_trans (le_self_pow₀ one_le_two (by omega)) (not_lt.1 hi)
            rw [TState.tree, dite_eq_right hi, sub_two _ i h6, hblank _ h5]
        have hbelow := freshVisits_below (s := s) (r := r) (p := p) hP (2 + j) h k (by omega) (F k)
        rw [hlog, add_comm 1 h] at hbelow
        rw [ih, htree, hbelow,
          freshVisits_shift (2 + j) (lv h k) (fun m hm => hdeep k m hm) (F k) T hw2]
      rw [Function.iterate_succ_apply', freshOp]
      set K : (ℕ → TCell G) → 𝕜 := fun T => ∑ j : Fin 2,
        if (j : ℕ) < ((T 1).kids : ℕ) then F k (sub (2 + j) T) else 0 with hK
      have e1 : freshVisits P s r p (List.range' (2 ^ h) (2 ^ h))
            (fun T => ∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ)
              then (freshOp P s r p)^[k] f (childState h T j) else 0) t.tree
          = freshVisits P s r p (List.range' (2 ^ h) (2 ^ h))
              (freshVisits P s r p (lv (h + 1) k) K) t.tree := by
        refine freshVisits_congr _ _ fun T hT => ?_
        have h1out : 1 ∉ lv (h + 1) k := fun hm => by
          rw [mem_lv] at hm
          have := Nat.one_lt_two_pow (Nat.succ_ne_zero h)
          omega
        have e2 : freshVisits P s r p (lv (h + 1) k) K T = freshVisits P s r p (lv (h + 1) k)
            (fun T' => ∑ j : Fin 2,
              if (j : ℕ) < ((T 1).kids : ℕ) then F k (sub (2 + j) T') else 0) T :=
          freshVisits_congr _ _ fun T' hT' => by simp only [hK, hT' 1 h1out]
        have bj : ∀ (j : Fin 2) (T' : ℕ → TCell G),
            ‖if (j : ℕ) < ((T 1).kids : ℕ) then F k (sub (2 + j) T') else 0‖
              ≤ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card * B := fun j T' => by
          split_ifs
          · exact bF _ _
          · rw [norm_zero]
            positivity
        rw [e2, freshVisits_sum hP H _ _ bj]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : (j : ℕ) < ((T 1).kids : ℕ)
        · simp only [ite_eq_left hj]
          exact step j T hT hj
        · simp only [ite_eq_right hj, freshVisits_zero]
      rw [e1, ← freshVisits_append, ← lv_one, ← lv_add, add_comm 1 k]
      refine congrFun (congrArg _ (funext fun T => ?_)) _
      -- the two children split the next level
      have hk2 : 2 ≤ 2 ^ k := le_self_pow₀ one_le_two (by omega)
      have hshift : ∀ (j : Fin 2), (if (j : ℕ) < ((T 1).kids : ℕ) then F k (sub (2 + j) T) else 0)
          = ∑ u ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), X (u + (1 + j) * 2 ^ k) T := fun j => by
        have hsh : ∀ u ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
            u + (1 + (j : ℕ)) * 2 ^ k = sh (2 + j) u := fun u hu => by
          rw [Finset.mem_Ico] at hu
          have : Nat.log2 u = k := (Nat.log2_eq_iff (by omega)).2 hu
          rw [sh, this, show 2 + (j : ℕ) - 1 = 1 + j by omega]
        have hlog : Nat.log2 (2 + (j : ℕ)) = 1 := by
          refine (Nat.log2_eq_iff (by omega)).2 ?_
          have := j.isLt
          omega
        have hpc : Present T (2 + j) ↔ (j : ℕ) < ((T 1).kids : ℕ) := present_child_one T j j.isLt
        split_ifs with hj
        · refine Finset.sum_congr rfl fun u hu => ?_
          have hu2 : 2 ≤ u := hk2.trans (Finset.mem_Ico.1 hu).1
          have hst : st h u (sub (2 + j) T) = st h (sh (2 + j) u) T := by
            unfold st
            rw [sub_sub T _ u (by omega) hu2]
          rw [hsh u hu]
          simp only [hX, present_sub T (2 + j) u (hpc.2 hj) (by omega), hst]
        · refine (Finset.sum_eq_zero fun u hu => ?_).symm
          have hu2 : 2 ≤ u := hk2.trans (Finset.mem_Ico.1 hu).1
          have hul : Nat.log2 u = k := by
            rw [Finset.mem_Ico] at hu
            exact (Nat.log2_eq_iff (by omega)).2 hu
          rw [hsh u hu]
          simp only [hX]
          rw [ite_eq_right]
          intro hp
          apply hj
          refine hpc.1 ⟨by omega, fun i hi => ?_⟩
          rw [hlog] at hi
          obtain rfl : i = 0 := by omega
          have hd : ∀ n, sh (2 + j) u / 2 ^ (k + n) = (2 + j) / 2 ^ n := fun n => by
            have h4 : u / 2 ^ k = 1 := by
              have := Finset.mem_Ico.1 hu
              rw [pow_succ] at this
              exact Nat.div_eq_of_lt_le (by omega) (by omega)
            rw [pow_add, ← Nat.div_div_eq_div_mul, sh_div _ u k hul.ge, h4, sh_one _ (by omega)]
          have h5 := hp.2 k (by rw [log_sh _ u (by omega) (by omega), hlog, hul]; omega)
          have hd0 : sh (2 + j) u / 2 ^ k = 2 + j := by simpa using hd 0
          rw [hd 1, hd0] at h5
          simpa using h5
      have e3 : 2 ^ k + 1 * 2 ^ k = 2 ^ (k + 1) ∧ 2 ^ k + 2 * 2 ^ k = 2 ^ (k + 1) + 2 ^ k ∧
          2 ^ (k + 1) + 2 * 2 ^ k = 2 ^ (k + 1 + 1) ∧ 2 ^ (k + 1) + 1 * 2 ^ k
          = 2 ^ (k + 1) + 2 ^ k := by
        simp only [pow_succ]
        omega
      simp only [hK]
      rw [Finset.sum_congr rfl fun j _ => hshift j, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, add_zero, show (1 + 1) = 2 from rfl]
      rw [Finset.sum_Ico_add' (fun v => X v T), Finset.sum_Ico_add' (fun v => X v T), e3.1,
        e3.2.1, e3.2.2.1, e3.2.2.2]
      simp only [hF]
      exact Finset.sum_Ico_consecutive _ (Nat.le_add_right _ _)
        (by rw [pow_succ _ (k + 1), pow_succ _ k]; omega)
  rw [pow h hh t]
  have e3 : freshVisits P s r p (lv h h) (F h) t.tree
      = ∑ u ∈ Finset.Ico (2 ^ h) (2 ^ (h + 1)), freshVisits P s r p (lv h h) (X u) t.tree :=
    congrFun (freshVisits_sum hP H _ (lv h h) bX) t.tree
  rw [e3, show (Wfun t : 𝕜) = (frontier t : 𝕜) from rfl, ← count hh t, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_Ico] at hu
  have hu1 : 1 ≤ u := le_trans Nat.one_le_two_pow hu.1
  have hul : Nat.log2 u = h := (Nat.log2_eq_iff (by omega)).2 hu
  have h1out : ∀ i < 2 ^ h, i ∉ lv h h := fun i hi hm => by
    rw [mem_lv] at hm
    omega
  have hpres : ∀ T', (∀ i ∉ lv h h, T' i = t.tree i) → (Present T' u ↔ Present t.tree u) := by
    intro T' hT'
    unfold Present
    refine and_congr_right fun _ => forall₂_congr fun k hk => ?_
    rw [hT' _ (h1out _ ?_)]
    refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (lt_of_lt_of_le hu.2 ?_)
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have e4 : freshVisits P s r p (lv h h) (X u) t.tree = freshVisits P s r p (lv h h)
      (fun T => if Present t.tree u then f (st h u T) else 0) t.tree :=
    freshVisits_congr _ _ fun T' hT' => by simp only [hX, hpres T' hT']
  rw [e4]
  by_cases hp : Present t.tree u
  swap
  · simp only [ite_eq_right hp, freshVisits_zero, zero_mul]
  simp only [ite_eq_left hp, one_mul]
  have e5 := freshVisits_below (s := s) (r := r) (p := p) hP u 0 h hu1
    (fun T => f fun i : Fin (2 ^ h) => T i)
  rw [hul, add_zero] at e5
  refine (congrFun e5 t.tree).trans ?_
  have e6 : lv 0 h = 1 :: lv 1 (h - 1) := by
    conv_lhs => rw [show h = 1 + (h - 1) by omega]
    rw [lv_add, lv_one]
    rfl
  have e7 : lv 1 (h - 1) = List.range' 2 (2 ^ h - 2) := by
    rw [lv, show 1 + (h - 1) = h by omega, pow_one]
  rw [e6, List.map_cons, sh_one u hu1, freshVisits, freshVisit, ite_eq_left hp, freshNu]
  refine freshMean_of_new hP fun x b k => ?_
  have hp' : Present (Function.update t.tree u ⟨x, b, true, k⟩) u :=
    (present_update _ fun n => (Nat.div_lt_self hp.1
      (Nat.one_lt_two_pow n.succ_ne_zero)).ne).2 hp
  refine (freshVisits_shift u (lv 1 (h - 1)) (fun m hm => ((mem_lv _ _ _).1 hm).1)
    (fun T => f fun i : Fin (2 ^ h) => T i) _ hp').trans ?_
  rw [e7]
  refine congrArg _ (funext fun i => ?_)
  by_cases i0 : i = 0
  · rw [i0, sub_zero, Function.update_of_ne zero_ne_one]
  by_cases i1 : i = 1
  · rw [i1, sub_one, Function.update_self, Function.update_self]
  have h2 : 2 ^ (h + 1) ≤ sh u i := by
    refine (Nat.le_log2 (by have := le_sh u i; omega)).1 ?_
    have h3 : 1 ≤ Nat.log2 i := (Nat.le_log2 i0).2 (by omega)
    rw [log_sh u i hu1 (by omega), hul]
    omega
  rw [pow_succ] at h2
  have h4 := Nat.two_pow_pos h
  rw [sub_two u i (by omega), Function.update_of_ne i1,
    Function.update_of_ne (by omega : sh u i ≠ u), TState.tree, dite_eq_right (by omega)]

end RankExact
end StageB
end ArwLongrange
