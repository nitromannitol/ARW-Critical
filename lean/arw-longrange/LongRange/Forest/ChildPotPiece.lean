/-
The mean operator and the pair potential.  The potentials of the two child states add up to the
potential of the pairs below one child of the root, and every visit of the new generation adds at
most `2 ^ (H + 1)` partners, each with a small mean.
-/
import LongRange.Forest.VisitPotPiece

namespace ArwLongrange
namespace Forest

open TreeVisits VisitPot

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

namespace ChildPot

omit [Fintype G] in
lemma pot_congr (κ : G → ℝ) (R : ℕ → ℕ → Prop) [DecidableRel R] {n : ℕ} {T T' : ℕ → TCell G}
    (e : ∀ i < n, T i = T' i) : pot κ R n T = pot κ R n T' := by
  have _ := ‹DecidableEq G›
  have hn : ∀ k ≤ n, newV k T = newV k T' := by
    intro k hk
    refine Finset.filter_congr fun i hi => ?_
    have hi' : i < n := (Finset.mem_range.1 hi).trans_le hk
    rw [present_congr fun u hu => e u (by omega), e i hi']
  have hpos : ∀ i < n, posOf T i = posOf T' i := by
    intro i hi
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [e _ ((Nat.div_le_self _ _).trans_lt hi)]
  have hlt : ∀ k, ∀ i ∈ newV k T', i < k := fun k i hi =>
    Finset.mem_range.1 (Finset.mem_filter.1 hi).1
  unfold pot
  rw [hn n le_rfl]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := hlt n i hi
  rw [hn i hi'.le]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hpos i hi', hpos j ((hlt i j hj).trans hi')]

omit [DecidableEq G] [Fintype G] in
/-- Cells which are blank are not counted. -/
lemma newV_of_blank {m n : ℕ} {T : ℕ → TCell G} (hT : ∀ i, m ≤ i → T i = blank) (h : m ≤ n) :
    newV n T = newV m T := by
  ext i
  simp only [newV, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun hi => ⟨lt_of_not_ge fun hmi => ?_, hi.2⟩, fun hi => ⟨hi.1.trans_le h, hi.2⟩⟩
  rw [hT i hmi] at hi
  exact Bool.false_ne_true hi.2.2

/-! ## The subtree of a child of the root -/

lemma log2_sub {v a : ℕ} (hv : v = 2 ∨ v = 3) (ha : 1 ≤ a) :
    Nat.log2 (sub v a) = Nat.log2 a + 1 := by
  have h1 := mul_le_sub (v := v) (by omega) ha
  have h2 := sub_lt_mul (v := v) (i := a) (by omega)
  have h3 : 2 * 2 ^ Nat.log2 a ≤ v * 2 ^ Nat.log2 a := Nat.mul_le_mul_right _ (by omega)
  have h4 : (v + 1) * 2 ^ Nat.log2 a ≤ 4 * 2 ^ Nat.log2 a := Nat.mul_le_mul_right _ (by omega)
  refine log2_of_mem ?_ ?_
  · rw [pow_succ]
    omega
  · rw [pow_succ, pow_succ]
    omega

/-- The ancestor of `sub v a` at depth `k + 1` is the image of that of `a` at depth `k`. -/
lemma anc_sub {v a k : ℕ} (hv : v = 2 ∨ v = 3) (ha : 1 ≤ a) :
    1 ≤ a / 2 ^ (Nat.log2 a - k) ∧
      sub v a / 2 ^ (Nat.log2 (sub v a) - (k + 1)) = sub v (a / 2 ^ (Nat.log2 a - k)) := by
  set t := Nat.log2 a - k with ht
  have htl : t ≤ Nat.log2 a := Nat.sub_le _ _
  have h1 : 2 ^ t ≤ a :=
    (Nat.pow_le_pow_right two_pos htl).trans (Nat.log2_self_le (by omega))
  have hpos : 1 ≤ a / 2 ^ t := (Nat.one_le_div_iff (by positivity)).2 h1
  refine ⟨hpos, ?_⟩
  have hl : Nat.log2 (a / 2 ^ t) = Nat.log2 a - t := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log_div_base_pow]
  rw [log2_sub hv ha, Nat.add_sub_add_right, ← ht, sub, sub, hl]
  have e : (v - 1) * 2 ^ Nat.log2 a = (v - 1) * 2 ^ (Nat.log2 a - t) * 2 ^ t := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel htl]
  rw [e, Nat.add_mul_div_right _ _ (by positivity)]

lemma vdist_sub {v a b : ℕ} (hv : v = 2 ∨ v = 3) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    vdist (sub v a) (sub v b) = vdist a b := by
  set Q : ℕ → Prop := fun k => a / 2 ^ (Nat.log2 a - k) = b / 2 ^ (Nat.log2 b - k) with hQ
  set Q' : ℕ → Prop := fun k => sub v a / 2 ^ (Nat.log2 (sub v a) - k)
    = sub v b / 2 ^ (Nat.log2 (sub v b) - k) with hQ'
  have step : ∀ k ≤ min (Nat.log2 a) (Nat.log2 b), Q' (k + 1) ↔ Q k := by
    intro k hk
    obtain ⟨pa, ea⟩ := anc_sub (k := k) hv ha
    obtain ⟨pb, eb⟩ := anc_sub (k := k) hv hb
    simp only [hQ, hQ', ea, eb]
    exact ⟨fun h => sub_inj v pa pb h, fun h => by rw [h]⟩
  have root : ∀ x, 1 ≤ x → x / 2 ^ (Nat.log2 x - 0) = 1 := fun x hx => by
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [one_mul, Nat.sub_zero]
      exact Nat.log2_self_le (by omega)
    · rw [Nat.sub_zero, show (1 + 1) * 2 ^ Nat.log2 x = 2 ^ (Nat.log2 x + 1) by ring]
      exact Nat.lt_log2_self
  have Q0 : Q 0 := by
    simp only [hQ]
    rw [root a ha, root b hb]
  have hm : min (Nat.log2 (sub v a)) (Nat.log2 (sub v b))
      = min (Nat.log2 a) (Nat.log2 b) + 1 := by
    rw [log2_sub hv ha, log2_sub hv hb]
    omega
  have key : meet (sub v a) (sub v b) = meet a b + 1 := by
    change Nat.findGreatest Q' (min (Nat.log2 (sub v a)) (Nat.log2 (sub v b)))
      = Nat.findGreatest Q (min (Nat.log2 a) (Nat.log2 b)) + 1
    rw [hm]
    set n := min (Nat.log2 a) (Nat.log2 b) with hn
    have hle := Nat.findGreatest_le (P := Q) n
    have hsp : Q (Nat.findGreatest Q n) := Nat.findGreatest_spec (Nat.zero_le n) Q0
    refine le_antisymm ?_ (Nat.le_findGreatest (Nat.succ_le_succ hle) ((step _ hle).2 hsp))
    rcases Nat.eq_zero_or_pos (Nat.findGreatest Q' (n + 1)) with h0 | h0
    · omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have hkn : k ≤ n := by
      have := Nat.findGreatest_le (P := Q') (n + 1)
      omega
    have hQk : Q' (k + 1) := (Nat.findGreatest_eq_iff.1 hk).2.1 (Nat.succ_ne_zero k)
    rw [hk]
    exact Nat.succ_le_succ (Nat.le_findGreatest hkn ((step k hkn).1 hQk))
  unfold vdist
  rw [key, log2_sub hv ha, log2_sub hv hb]
  omega

omit [Fintype G] in
lemma new_sub (T : ℕ → TCell G) {v a : ℕ} (hv : 1 ≤ v) (ha : 1 ≤ a) :
    (subtree v T a).new = (T (sub v a)).new := by
  rcases ha.eq_or_lt with rfl | h
  · rw [subtree_root, sub_one hv]
  · rw [subtree_two v T h]

omit [Fintype G] in
/-- The new vertices below `v` are the images of those of the subtree. -/
lemma filter_under (T : ℕ → TCell G) {v M N : ℕ} (hv : 1 ≤ v) (hp : Present T v)
    (h : ∀ b, 1 ≤ b → (sub v b < N ↔ b < M)) :
    (newV N T).filter (Under v) = (newV M (subtree v T)).image (sub v) := by
  ext x
  simp only [newV, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hxN, hx, hnew⟩, hu⟩
    obtain ⟨b, hb, rfl⟩ := (under_iff hv).1 hu
    exact ⟨b, ⟨(h b hb).1 hxN, ((present_sub T hv b hb).1 hx).2, (new_sub T hv hb).trans hnew⟩,
      rfl⟩
  · rintro ⟨b, ⟨hbM, hb, hnew⟩, rfl⟩
    have hb1 : 1 ≤ b := hb.1
    exact ⟨⟨(h b hb1).2 hbM, (present_sub T hv b hb1).2 ⟨hp, hb⟩,
      (new_sub T hv hb1).symm.trans hnew⟩, (under_iff hv).2 ⟨b, hb1, rfl⟩⟩

omit [Fintype G] in
/-- The pairs below the child `v` of the root. -/
lemma pot_under (κ : G → ℝ) (T : ℕ → TCell G) {v H L : ℕ} (hv : v = 2 ∨ v = 3)
    (hp : Present T v) :
    ∑ i ∈ (newV (2 ^ (H + 1)) T).filter (Under v), ∑ k ∈ (newV i T).filter (Under v),
        (if vdist i k ≤ L then κ (posOf T i - posOf T k) else 0)
      = pot κ (fun i j => vdist i j ≤ L) (2 ^ H) (subtree v T) := by
  have hv1 : 1 ≤ v := by omega
  have top : ∀ b, 1 ≤ b → (sub v b < 2 ^ (H + 1) ↔ b < 2 ^ H) := by
    intro b hb
    have hs : sub v b ≠ 0 := by
      have := le_sub v b
      omega
    rw [← Nat.log2_lt hs, ← Nat.log2_lt (by omega : b ≠ 0), log2_sub hv hb]
    omega
  have pos : ∀ k, ∀ a ∈ newV k (subtree v T), 1 ≤ a := fun k a ha =>
    (Finset.mem_filter.1 ha).2.1.1
  have inj : ∀ k, Set.InjOn (sub v) (newV k (subtree v T)) := fun k a ha b hb e =>
    sub_inj v (pos k a ha) (pos k b hb) e
  rw [filter_under T hv1 hp top, Finset.sum_image (inj _)]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1 := pos _ a ha
  rw [filter_under T hv1 hp fun b hb => sub_lt_sub_iff v hb ha1, Finset.sum_image (inj _)]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb1 := pos _ b hb
  rw [vdist_sub hv ha1 hb1, posOf_sub T hv1 a ha1, posOf_sub T hv1 b hb1,
    add_sub_add_left_eq_sub]

omit [Fintype G] in
/-- The potentials of the two child states are the potential of the pairs below one child. -/
lemma pot_children (κ : G → ℝ) (T : ℕ → TCell G) (H L : ℕ) :
    (∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then
        pot κ (fun i j => vdist i j ≤ L) (2 ^ H) (TState.tree (childState H T j)) else 0)
      = pot κ (fun i j => vdist i j ≤ L ∧ SameChild 1 i j) (2 ^ (H + 1)) T := by
  have hsplit : ∀ i k : ℕ, ∀ x : ℝ, (if vdist i k ≤ L ∧ SameChild 1 i k then x else 0)
      = ∑ j : Fin 2, if Under (2 + (j : ℕ)) i then
          (if Under (2 + (j : ℕ)) k then (if vdist i k ≤ L then x else 0) else 0) else 0 := by
    intro i k x
    have excl : ∀ m, Under 2 m → ¬ Under 3 m := by
      intro m h2 h3
      unfold Under at h2 h3
      rw [show Nat.log2 3 = Nat.log2 2 by decide] at h3
      omega
    have hS : SameChild 1 i k ↔ (Under 2 i ∧ Under 2 k) ∨ (Under 3 i ∧ Under 3 k) := by
      constructor
      · rintro ⟨c, hc, h⟩
        interval_cases c
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact ⟨0, two_pos, h⟩
        · exact ⟨1, one_lt_two, h⟩
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, add_zero, show (2 : ℕ) + 1 = 3 from rfl, ite_and, hS]
    by_cases hd : vdist i k ≤ L
    · by_cases h2 : Under 2 i
      · have h3 := excl i h2
        by_cases hk : Under 2 k <;> simp [hd, h2, h3, hk]
      · by_cases h3 : Under 3 i <;> by_cases hk : Under 3 k <;> simp [hd, h2, h3, hk]
    · simp [hd]
  conv_rhs => unfold pot
  simp only [hsplit]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hv : 2 + (j : ℕ) = 2 ∨ 2 + (j : ℕ) = 3 := by omega
  have hpres : Present T (2 + (j : ℕ)) ↔ (j : ℕ) < ((T 1).kids : ℕ) := by
    have := present_child T (v := 1) (c := j) le_rfl j.isLt
    simpa [present_one] using this
  have hR : ∑ i ∈ newV (2 ^ (H + 1)) T, ∑ k ∈ newV i T,
        (if Under (2 + (j : ℕ)) i then (if Under (2 + (j : ℕ)) k then
          (if vdist i k ≤ L then κ (posOf T i - posOf T k) else 0) else 0) else 0)
      = ∑ i ∈ (newV (2 ^ (H + 1)) T).filter (Under (2 + (j : ℕ))),
          ∑ k ∈ (newV i T).filter (Under (2 + (j : ℕ))),
            (if vdist i k ≤ L then κ (posOf T i - posOf T k) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [Finset.sum_filter]
    · exact Finset.sum_const_zero
  rw [hR]
  split_ifs with h
  · rw [pot_under κ T hv (hpres.2 h)]
    refine pot_congr _ _ fun i hi => ?_
    have e : i + (1 + (j : ℕ)) * 2 ^ Nat.log2 i = sub (2 + (j : ℕ)) i := by
      rw [sub, show 2 + (j : ℕ) - 1 = 1 + j by omega]
    rw [TState.tree, dite_eq_left hi]
    unfold childState subtree
    dsimp only
    rw [e]
    split_ifs with h0 h1
    · rfl
    · rw [h1, sub_one (by omega)]
    · rfl
  · rw [Finset.filter_eq_empty_iff.2, Finset.sum_empty]
    intro x hx hu
    obtain ⟨b, hb, rfl⟩ := (under_iff (by omega)).1 hu
    exact h (hpres.1 ((present_sub T (by omega) b hb).1 (Finset.mem_filter.1 hx).2.1).1)

/-! ## The visits -/

lemma visit_add {P : G → ℝ} {s r p : ℝ} (m : ℕ) (g₁ g₂ : (ℕ → TCell G) → ℝ) (T : ℕ → TCell G) :
    visit P s r p m (fun t => g₁ t + g₂ t) T = visit P s r p m g₁ T + visit P s r p m g₂ T := by
  have he : ∀ (a : Bool) (f g : Bool → Fin 3 → ℝ), emitSum s p a (fun b k => f b k + g b k)
      = emitSum s p a f + emitSum s p a g := fun a f g => by
    simp only [emitSum, mul_add, Finset.sum_add_distrib]
  have ho : ∀ (o : Option Bool) (f g : Bool → Bool → ℝ), oldSum r o (fun a n => f a n + g a n)
      = oldSum r o f + oldSum r o g := fun o f g => by
    cases o with
    | none => simp only [oldSum]; ring
    | some a => rfl
  unfold visit
  split_ifs
  · simp only [tsum_fintype, he, ho, ← Finset.sum_add_distrib, ← mul_add]
  · rfl

lemma visit_bounds {P : G → ℝ} {s r p : ℝ} (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (hpr : Probs s r p) (m : ℕ) {g : (ℕ → TCell G) → ℝ} (T : ℕ → TCell G) {lo hi : ℝ}
    (h : ∀ c, lo ≤ g (Function.update T m c) ∧ g (Function.update T m c) ≤ hi)
    (hT : lo ≤ g T ∧ g T ≤ hi) :
    lo ≤ visit P s r p m g T ∧ visit P s r p m g T ≤ hi := by
  obtain ⟨hs, hr, hp⟩ := hpr
  unfold visit
  split_ifs
  swap
  · exact hT
  rw [tsum_fintype]
  have hsum : ∀ c : ℝ, ∑ x, P x * c = c := fun c => by rw [← Finset.sum_mul, hP1, one_mul]
  constructor
  · refine (hsum lo).symm.le.trans (Finset.sum_le_sum fun x _ => ?_)
    exact mul_le_mul_of_nonneg_left
      (oldSum_bounds hr _ fun a n => emitSum_bounds hs hp a fun b k => h _).1 (hP0 x)
  · refine (Finset.sum_le_sum fun x _ => ?_).trans (hsum hi).le
    exact mul_le_mul_of_nonneg_left
      (oldSum_bounds hr _ fun a n => emitSum_bounds hs hp a fun b k => h _).2 (hP0 x)

omit [Fintype G] in
/-- Before depth `h` the lookback `h` reads everything. -/
lemma visit_eq_visitBack {P : G → ℝ} {s r p : ℝ} {h m : ℕ} (hm : m < 2 ^ h)
    (g : (ℕ → TCell G) → ℝ) (T : ℕ → TCell G) :
    visit P s r p m g T = visitBack P s r p h m g T := by
  have e : ∀ x, lastBit T m x = lastBitBack h T m x := by
    intro x
    unfold lastBit lastBitBack
    have key : (fun j => decide (Present T j ∧ posOf T j = x))
        = fun j => decide (Present T j ∧ posOf T j = x ∧ Under (max 1 (m / 2 ^ h)) j) := by
      funext j
      refine decide_eq_decide.2 (and_congr_right fun hj => (and_iff_left ?_).symm)
      rw [Nat.div_eq_of_lt hm, max_eq_left zero_le_one]
      have h1 : Nat.log2 1 = 0 := by decide
      unfold Under
      rw [h1, Nat.sub_zero]
      have hj1 : 1 ≤ j := hj.1
      refine Nat.div_eq_of_lt_le ?_ ?_
      · rw [one_mul]
        exact Nat.log2_self_le (by omega)
      · rw [show (1 + 1) * 2 ^ Nat.log2 j = 2 ^ (Nat.log2 j + 1) by ring]
        exact Nat.lt_log2_self
    rw [key]
  unfold visit visitBack
  simp only [e]

/-- Each visit of a vertex below `n` adds at most `n * B` in mean, and nothing is lost. -/
lemma visits_pot (vp : VisitPotPiece) {P : G → ℝ} {ε Cw s r p B : ℝ} (hstep : StepOK P ε Cw 0)
    (hpr : Probs s r p) (κ : G → ℝ) (R : ℕ → ℕ → Prop) [DecidableRel R] (hκ : ∀ x, 0 ≤ κ x)
    (hB : ∀ z, ∑ y, P y * κ (z + y) ≤ B) (hB0 : 0 ≤ B) {h n : ℕ} (hn : n ≤ 2 ^ h) :
    ∀ (k m : ℕ) (T : ℕ → TCell G), 2 ≤ m → m + k = n → (∀ i, m ≤ i → T i = blank) →
      pot κ R n T ≤ visits P s r p (List.range' m k) (pot κ R n) T ∧
        visits P s r p (List.range' m k) (pot κ R n) T ≤ pot κ R n T + k * (n * B) := by
  have hP0 : ∀ x, 0 ≤ P x := hstep.1
  have hP1 : ∑ x, P x = 1 := hstep.2.2.2.1
  intro k
  induction k with
  | zero =>
    intro m T _ _ _
    simp [visits]
  | succ k ih =>
    intro m T hm hmk hT
    set g := pot κ R n with hg
    set F := visits P s r p (List.range' (m + 1) k) g with hF
    have hmn : m < n := by omega
    have eF : F = fun t => g t + (F t - g t) := by
      funext t
      ring
    have e : visits P s r p (List.range' m (k + 1)) g T = visit P s r p m F T := by
      rw [List.range'_succ]
      rfl
    have diff : ∀ T' : ℕ → TCell G, (∀ i, m + 1 ≤ i → T' i = blank) →
        0 ≤ F T' - g T' ∧ F T' - g T' ≤ k * (n * B) := by
      intro T' hT'
      have := ih (m + 1) T' (by omega) (by omega) hT'
      rw [← hF] at this
      exact ⟨sub_nonneg.2 this.1, sub_le_iff_le_add'.2 this.2⟩
    have d := visit_bounds hP0 hP1 hpr m (g := fun t => F t - g t) T (lo := 0)
      (hi := k * (n * B)) (fun c => diff _ fun i hi => by
        rw [Function.update_of_ne (by omega), hT i (by omega)])
      (diff T fun i hi => hT i (by omega))
    have v := vp G P ε Cw s r p hstep hpr h m n κ R B T hκ hB hT hm hmn
    rw [← visit_eq_visitBack (lt_of_lt_of_le hmn hn), ← hg] at v
    have hcard : (((newV m T).filter (R m)).card : ℝ) * B ≤ n * B := by
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) hB0
      refine (Finset.card_filter_le _ _).trans ((Finset.card_filter_le _ _).trans ?_)
      rw [Finset.card_range]
      omega
    rw [e]
    conv => enter [1, 2]; rw [eF]
    conv => enter [2, 1]; rw [eF]
    rw [visit_add]
    push_cast
    constructor
    · linarith [v.1, d.1]
    · linarith [v.2, d.2]

end ChildPot

open ChildPot in
theorem ChildPotPiece_holds : ChildPotPiece := by
  intro last vp G _ _ _ P ε Cw s r p b hstep hpr hb H L hH _
  have hstep0 : StepOK P ε Cw 0 := by
    obtain ⟨h0, h00, hsy, h1, hle, hε1, -⟩ := hstep
    exact ⟨h0, h00, hsy, h1, hle, hε1, fun l hl hl0 => by omega⟩
  have hP0 : ∀ x, 0 ≤ P x := hstep.1
  set κ : G → ℝ := fun x => 2 * b * P x ^ 3 with hκdef
  have hκ : ∀ x, 0 ≤ κ x := fun x =>
    mul_nonneg (mul_nonneg zero_le_two hb.1) (pow_nonneg (hP0 x) 3)
  have hsum0 : ∀ z : G, 0 ≤ ∑ y, P y * P (z + y) ^ 3 := fun z =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hP0 _) (pow_nonneg (hP0 _) 3)
  have hsum := last G P ε Cw hstep
  have hC : 0 ≤ Cw * ε ^ 4 := by linarith [(hsum0 0).trans (hsum 0)]
  set B : ℝ := 8 * (Cw * ε ^ 4) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hB : ∀ z, ∑ y, P y * κ (z + y) ≤ B := by
    intro z
    have e : ∑ y, P y * κ (z + y) = 2 * b * ∑ y, P y * P (z + y) ^ 3 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by simp only [hκdef]; ring
    rw [e, hBdef]
    nlinarith [mul_le_mul_of_nonneg_right hb.2 (hsum0 z), hsum z]
  have hpow : (2 : ℝ) ^ (2 * H + 4) * Cw * ε ^ 4 = 2 ^ H * (2 ^ (H + 1) * B) := by
    rw [hBdef, pow_add, pow_succ, two_mul, pow_add]
    ring
  have h2H : 2 ≤ 2 ^ H := Nat.le_self_pow (by omega) 2
  constructor
  · intro t childSum
    have htree : ∀ i, 2 ^ H ≤ i → t.tree i = blank := fun i hi => by
      rw [TState.tree, dite_eq_right (not_lt_of_ge hi)]
    have hfun : (fun T : ℕ → TCell G => ∑ j : Fin 2,
          if (j : ℕ) < ((T 1).kids : ℕ) then statePot b P L (childState H T j) else 0)
        = pot κ (fun i j => vdist i j ≤ L ∧ SameChild 1 i j) (2 ^ (H + 1)) := by
      funext T
      exact pot_children κ T H L
    have hchild : pot κ (fun i j => vdist i j ≤ L ∧ SameChild 1 i j) (2 ^ (H + 1)) t.tree
        = childSum := by
      change _ = pot κ (fun i j => vdist i j ≤ L ∧ SameChild 1 i j) (2 ^ H) t.tree
      unfold pot
      rw [newV_of_blank htree (Nat.pow_le_pow_right two_pos (Nat.le_succ H))]
    have key := visits_pot vp hstep0 hpr κ (fun i j => vdist i j ≤ L ∧ SameChild 1 i j) hκ hB hB0
      (le_refl (2 ^ (H + 1))) (2 ^ H) (2 ^ H) t.tree h2H (by rw [pow_succ]; omega) htree
    rw [hchild] at key
    unfold meanOp
    rw [hfun, hpow]
    exact_mod_cast key
  · set g : (ℕ → TCell G) → ℝ := fun T => statePot b P L (fun i : Fin (2 ^ H) => T i) with hg
    have hgp : g = pot κ (fun i j => vdist i j ≤ L) (2 ^ H) := by
      funext T
      refine pot_congr _ _ fun i hi => ?_
      rw [TState.tree, dite_eq_left hi]
    have start : ∀ (c : Bool) (k : Fin 3),
        0 ≤ visits P s r p (List.range' 2 (2 ^ H - 2)) g
            (Function.update (fun _ => blank) 1 ⟨0, c, true, k⟩) ∧
          visits P s r p (List.range' 2 (2 ^ H - 2)) g
            (Function.update (fun _ => blank) 1 ⟨0, c, true, k⟩)
              ≤ 2 ^ (2 * H + 4) * Cw * ε ^ 4 := by
      intro c k
      set T : ℕ → TCell G := Function.update (fun _ => blank) 1 ⟨0, c, true, k⟩ with hTdef
      have hT : ∀ i, 2 ≤ i → T i = blank := fun i hi => by
        rw [hTdef, Function.update_of_ne (by omega)]
      have h0 : pot κ (fun i j => vdist i j ≤ L) (2 ^ H) T = 0 := by
        refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
        have hi' := (Finset.mem_filter.1 hi).2
        have hj' := Finset.mem_filter.1 hj
        have hi2 : i < 2 := lt_of_not_ge fun h => by
          rw [hT i h] at hi'
          exact Bool.false_ne_true hi'.2
        have hj1 : 1 ≤ j := hj'.2.1.1
        have := Finset.mem_range.1 hj'.1
        omega
      have key := visits_pot vp hstep0 hpr κ (fun i j => vdist i j ≤ L) hκ hB hB0
        (le_refl (2 ^ H)) (2 ^ H - 2) 2 T le_rfl (by omega) hT
      rw [← hgp] at key
      have h0' : g T = 0 := by rw [hgp]; exact h0
      rw [h0', zero_add] at key
      refine ⟨key.1, key.2.trans ?_⟩
      rw [hpow]
      refine mul_le_mul (by exact_mod_cast Nat.sub_le (2 ^ H) 2) ?_
        (mul_nonneg (Nat.cast_nonneg _) hB0) (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ hB0
      exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.le_succ H)
    obtain ⟨hs, hr, hp⟩ := hpr
    exact oldSum_bounds hr none fun a _ => emitSum_bounds hs hp a fun c k => start c k

end Forest
end ArwLongrange
