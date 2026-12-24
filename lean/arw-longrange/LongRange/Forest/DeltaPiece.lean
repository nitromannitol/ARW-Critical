/-
The change of the value at a deferred jump.  Up to `O(ε ^ 4)` the value of a group is the pair
potential of the pairs below one child of the group vertex; the visits which remain in the group
change its mean by `O(ε ^ 4)`; so only the pairs of the new vertex with the earlier sites are left.
-/
import LongRange.Forest.ChildPotPiece
import LongRange.Forest.ForestBasicPiece
import LongRange.Forest.SumRewardPiece
import LongRange.Forest.StarPiece
import LongRange.Forest.VDist

set_option autoImplicit false

namespace ArwLongrange.Forest

open ArwLongrange TreeVisits

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {P : G → ℝ} {s r p : ℝ}
  {H L m q N : ℕ} {T : ℕ → TCell G}

/-! ## The means over one vertex -/

private lemma emitSum_le (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (a : Bool)
    {f g : Bool → Fin 3 → ℝ} (h : ∀ b k, f b k ≤ g b k) :
    emitSum s p a f ≤ emitSum s p a g := by
  unfold emitSum
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (h b k) (mul_nonneg ?_ ?_)
  · simp only [bern, RCLike.ofReal_real_eq_id, id_eq]
    split_ifs <;> linarith [hs.1, hs.2]
  · unfold binw
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _))
      (pow_nonneg (sub_nonneg.2 hp.2) _)

private lemma emitSum_close (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (a : Bool)
    {f : Bool → Fin 3 → ℝ} {c δ : ℝ} (h : ∀ b k, |f b k - c| ≤ δ) :
    |emitSum s p a f - c| ≤ δ := by
  have h1 := emitSum_le hs hp a (f := fun _ _ => c - δ) (g := f) fun b k => by
    linarith [(abs_le.1 (h b k)).1]
  have h2 := emitSum_le hs hp a (f := f) (g := fun _ _ => c + δ) fun b k => by
    linarith [(abs_le.1 (h b k)).2]
  rw [emitSum_const] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- An accepted vertex: if `g` is close to `A`, plus `S` when the visit is new, then so is its
mean. -/
private lemma acc_close (hpr : Probs s r p) (x : G) {g : (ℕ → TCell G) → ℝ} {A S δ : ℝ}
    (h : ∀ b new k, |g (Function.update T m ⟨x, b, new, k⟩)
      - (A + if new = true then S else 0)| ≤ δ) :
    |acc s r p H g T m x
      - (A + if lastBitBack H T m (posOf T (m / 2) + x) = none then S else 0)| ≤ δ := by
  obtain ⟨hs, hr, hp⟩ := hpr
  unfold acc
  generalize lastBitBack H T m (posOf T (m / 2) + x) = o
  cases o with
  | some a =>
    simp only [oldSum, reduceCtorEq, ite_false, add_zero]
    exact emitSum_close hs hp a fun b k => by simpa using h b false k
  | none =>
    simp only [oldSum, ite_true]
    have h1 := abs_le.1 (emitSum_close hs hp true (c := A + S) (δ := δ) fun b k => by
      simpa using h b true k)
    have h2 := abs_le.1 (emitSum_close hs hp false (c := A + S) (δ := δ) fun b k => by
      simpa using h b true k)
    have h3 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
    rw [abs_le]
    constructor
    · linarith [mul_le_mul_of_nonneg_left h1.1 hr.1, mul_le_mul_of_nonneg_left h2.1 h3]
    · linarith [mul_le_mul_of_nonneg_left h1.2 hr.1, mul_le_mul_of_nonneg_left h2.2 h3]

private lemma acc_diff (g f : (ℕ → TCell G) → ℝ) (x : G) :
    acc s r p H (fun t => g t - f t) T m x = acc s r p H g T m x - acc s r p H f T m x := by
  unfold acc
  generalize lastBitBack H T m (posOf T (m / 2) + x) = o
  cases o with
  | some a => simp only [oldSum, emitSum, mul_sub, Finset.sum_sub_distrib]
  | none =>
    simp only [oldSum, emitSum, mul_sub, Finset.sum_sub_distrib]
    ring

/-- A visit does not increase the distance of two functions. -/
private lemma visitBack_close (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) (hpr : Probs s r p)
    {g f : (ℕ → TCell G) → ℝ} {δ : ℝ}
    (h : ∀ c, |g (Function.update T m c) - f (Function.update T m c)| ≤ δ)
    (hT : |g T - f T| ≤ δ) :
    |visitBack P s r p H m g T - visitBack P s r p H m f T| ≤ δ := by
  by_cases hp : Present T m
  swap
  · simpa only [visitBack, ite_eq_right hp] using hT
  have e : ∀ k : (ℕ → TCell G) → ℝ,
      visitBack P s r p H m k T = ∑ x, P x * acc s r p H k T m x := by
    intro k
    rw [visitBack, ite_eq_left hp, tsum_fintype]
    rfl
  rw [e, e, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum : ∑ x, P x * δ = δ := by rw [← Finset.sum_mul, hP1, one_mul]
  refine (Finset.sum_le_sum fun x _ => ?_).trans hsum.le
  rw [← mul_sub, abs_mul, abs_of_nonneg (hP0 x), ← acc_diff]
  refine mul_le_mul_of_nonneg_left ?_ (hP0 x)
  have := acc_close (H := H) (T := T) (m := m) hpr x (g := fun t => g t - f t) (A := 0) (S := 0)
    (δ := δ) fun b new k => by simpa using h _
  simpa using this

/-! ## The visits which remain in the group -/

/-- The visits from `n` to `N` change the mean of a function close to the potential by at most `D`
for each of them. -/
private lemma visits_close (vp : VisitPotPiece) {ε Cw B D δ : ℝ} (hstep : StepOK P ε Cw 0)
    (hpr : Probs s r p) (κ : G → ℝ) (R : ℕ → ℕ → Prop) [DecidableRel R] (hκ : ∀ x, 0 ≤ κ x)
    (hB : ∀ z, ∑ y, P y * κ (z + y) ≤ B)
    (hD : ∀ (n : ℕ) (T : ℕ → TCell G), 1 ≤ n → (((newV n T).filter (R n)).card : ℝ) * B ≤ D)
    (F : (ℕ → TCell G) → ℝ) (hm : 2 ≤ m) (hq : q < m)
    (hF : ∀ T : ℕ → TCell G, (∀ i, N ≤ i → T i = blank) → (q = 0 ∨ Present T q) →
      |F T - pot κ R N T| ≤ δ) :
    ∀ (k n : ℕ) (T : ℕ → TCell G), m ≤ n → n + k = N → (∀ i, n ≤ i → T i = blank) →
      (q = 0 ∨ Present T q) →
        |visitsBack P s r p H (List.range' n k) F T - pot κ R N T| ≤ δ + k * D := by
  have hP0 : ∀ x, 0 ≤ P x := hstep.1
  have hP1 : ∑ x, P x = 1 := hstep.2.2.2.1
  intro k
  induction k with
  | zero =>
    intro n T _ hn hT hQ
    simpa [visitsBack] using hF T (fun i hi => hT i (by omega)) hQ
  | succ k ih =>
    intro n T hmn hn hT hQ
    have hQ' : ∀ c, q = 0 ∨ Present (Function.update T n c) q := fun c =>
      hQ.imp_right fun h => (present_update T c (by omega)).2 h
    have h1 := visitBack_close (H := H) (m := n) (T := T) hP0 hP1 hpr
      (g := visitsBack P s r p H (List.range' (n + 1) k) F) (f := pot κ R N) (δ := δ + k * D)
      (fun c => ih (n + 1) _ (by omega) (by omega)
        (fun i hi => by rw [Function.update_of_ne (by omega), hT i (by omega)]) (hQ' c))
      (ih (n + 1) T (by omega) (by omega) (fun i hi => hT i (by omega)) hQ)
    have h2 := vp G P ε Cw s r p hstep hpr H n N κ R B T hκ hB hT (by omega) (by omega)
    have h3 := hD n T (by omega)
    have h4 : |visitBack P s r p H n (pot κ R N) T - pot κ R N T| ≤ D :=
      abs_le.2 ⟨by linarith [h2.1, h2.2], by linarith [h2.2]⟩
    rw [List.range'_succ, visitsBack]
    refine (abs_sub_le _ (visitBack P s r p H n (pot κ R N) T) _).trans ?_
    push_cast
    linarith

/-! ## The value of a group as a pair potential -/

/-- The potential of the state at `v` counts the pairs below `v`. -/
private lemma pot_below (κ : G → ℝ) {v : ℕ} (hv : 1 ≤ v) (hp : Present T v)
    (hN : ∀ c, 1 ≤ c → (sub v c < N ↔ c < 2 ^ H)) :
    pot κ (fun i j => vdist i j ≤ L) (2 ^ H) (stateAt H T v).tree
      = ∑ i ∈ (newV N T).filter (Under v), ∑ k ∈ (newV i T).filter (Under v),
          (if vdist i k ≤ L then κ (posOf T i - posOf T k) else 0) := by
  have e : pot κ (fun i j => vdist i j ≤ L) (2 ^ H) (stateAt H T v).tree
      = pot κ (fun i j => vdist i j ≤ L) (2 ^ H) (subtree v T) := by
    refine ChildPot.pot_congr _ _ fun i hi => ?_
    rw [TState.tree, dite_eq_left hi]
    rfl
  have pos : ∀ k, ∀ a ∈ newV k (subtree v T), 1 ≤ a := fun k a ha =>
    (Finset.mem_filter.1 ha).2.1.1
  have inj : ∀ k, Set.InjOn (sub v) (newV k (subtree v T)) := fun k a ha c hc h =>
    sub_inj v (pos k a ha) (pos k c hc) h
  rw [e, ChildPot.filter_under T hv hp hN, Finset.sum_image (inj _)]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1 := pos _ a ha
  rw [ChildPot.filter_under T hv hp fun c hc => sub_lt_sub_iff v hc ha1, Finset.sum_image (inj _)]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc1 := pos _ c hc
  rw [vdist_sub hv ha1 hc1, posOf_sub T hv a ha1, posOf_sub T hv c hc1, add_sub_add_left_eq_sub]

private lemma group_top (hH : 1 ≤ H) (hq : 1 ≤ q) {c : ℕ} (hc : c < 2) {a : ℕ} (ha : 1 ≤ a) :
    sub (2 * q + c) a < (q + 1) * 2 ^ H ↔ a < 2 ^ H := by
  have hv : 1 ≤ 2 * q + c := by omega
  obtain ⟨K, rfl⟩ : ∃ K, H = K + 1 := ⟨H - 1, by omega⟩
  constructor
  · intro h
    by_contra hge
    have h1 : K + 1 ≤ Nat.log2 a := (Nat.le_log2 (by omega)).2 (by omega)
    have h2 := (Nat.mul_le_mul (show q + 1 ≤ 2 * q + c by omega)
      (Nat.pow_le_pow_right two_pos h1)).trans (mul_le_sub hv ha)
    omega
  · intro h
    have h1 : Nat.log2 a < K + 1 := (Nat.log2_lt (by omega)).2 h
    have h2 := (sub_lt_mul (i := a) hv).trans_le (Nat.mul_le_mul
      (show 2 * q + c + 1 ≤ 2 * (q + 1) by omega)
      (Nat.pow_le_pow_right two_pos (Nat.le_of_lt_succ h1)))
    rwa [pow_succ, show (q + 1) * (2 ^ K * 2) = 2 * (q + 1) * 2 ^ K by ring]

/-- The potentials of the states of the group add up to the potential of the pairs below one child
of the group vertex; for `q = 0` it is the potential of all pairs. -/
private lemma group_pot (κ : G → ℝ) (hH : 1 ≤ H) (hq : q = 0 ∨ Present T q) :
    (if q = 0 then pot κ (fun i j => vdist i j ≤ L) (2 ^ H) (stateAt H T 1).tree
      else ∑ j : Fin 2, if (j : ℕ) < ((T q).kids : ℕ) then
        pot κ (fun i j => vdist i j ≤ L) (2 ^ H) (stateAt H T (2 * q + j)).tree else 0)
      = pot κ (fun i j => vdist i j ≤ L ∧ (q = 0 ∨ SameChild q i j)) ((q + 1) * 2 ^ H) T := by
  split_ifs with h0
  · subst h0
    have hu : ∀ n, (newV n T).filter (Under 1) = newV n T := fun n => by
      refine Finset.filter_true_of_mem fun i hi => (under_iff le_rfl).2 ⟨i, ?_, by simp [sub]⟩
      exact (Finset.mem_filter.1 hi).2.1.1
    rw [zero_add, one_mul, pot_below (N := 2 ^ H) κ le_rfl (present_one T) (by simp [sub]), hu]
    unfold pot
    simp only [hu, true_or, and_true]
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 h0
  have hpq : Present T q := hq.resolve_left h0
  have hsplit : ∀ i k : ℕ, ∀ x : ℝ, (if vdist i k ≤ L ∧ (q = 0 ∨ SameChild q i k) then x else 0)
      = ∑ j : Fin 2, if Under (2 * q + (j : ℕ)) i then
          (if Under (2 * q + (j : ℕ)) k then (if vdist i k ≤ L then x else 0) else 0) else 0 := by
    intro i k x
    have excl : ∀ n, Under (2 * q) n → ¬ Under (2 * q + 1) n := by
      intro n h2 h3
      have e := log2_child hq1 two_pos
      rw [add_zero] at e
      unfold Under at h2 h3
      rw [e] at h2
      rw [log2_child hq1 one_lt_two] at h3
      omega
    have hS : SameChild q i k ↔ (Under (2 * q) i ∧ Under (2 * q) k)
        ∨ (Under (2 * q + 1) i ∧ Under (2 * q + 1) k) := by
      constructor
      · rintro ⟨c, hc, h⟩
        interval_cases c
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact ⟨0, two_pos, h⟩
        · exact ⟨1, one_lt_two, h⟩
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, add_zero, h0, false_or, ite_and, hS]
    by_cases hd : vdist i k ≤ L
    · by_cases h2 : Under (2 * q) i
      · have h3 := excl i h2
        by_cases hk : Under (2 * q) k <;> simp [hd, h2, h3, hk]
      · by_cases h3 : Under (2 * q + 1) i <;> by_cases hk : Under (2 * q + 1) k <;>
          simp [hd, h2, h3, hk]
    · simp only [hd, ite_false, ite_self, add_zero]
  conv_rhs => unfold pot
  simp only [hsplit]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hv : 1 ≤ 2 * q + (j : ℕ) := by omega
  have hpres : Present T (2 * q + (j : ℕ)) ↔ (j : ℕ) < ((T q).kids : ℕ) := by
    rw [present_child T hq1 j.isLt]
    exact and_iff_right hpq
  have hR : ∑ i ∈ newV ((q + 1) * 2 ^ H) T, ∑ k ∈ newV i T,
        (if Under (2 * q + (j : ℕ)) i then (if Under (2 * q + (j : ℕ)) k then
          (if vdist i k ≤ L then κ (posOf T i - posOf T k) else 0) else 0) else 0)
      = ∑ i ∈ (newV ((q + 1) * 2 ^ H) T).filter (Under (2 * q + (j : ℕ))),
          ∑ k ∈ (newV i T).filter (Under (2 * q + (j : ℕ))),
            (if vdist i k ≤ L then κ (posOf T i - posOf T k) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [Finset.sum_filter]
    · exact Finset.sum_const_zero
  rw [hR]
  split_ifs with h
  · exact pot_below κ hv (hpres.2 h) fun a ha => group_top hH hq1 j.isLt ha
  · rw [Finset.filter_eq_empty_iff.2, Finset.sum_empty]
    intro x hx hu
    obtain ⟨c, hc, rfl⟩ := (under_iff hv).1 hu
    exact h (hpres.1 ((present_sub T hv c hc).1 (Finset.mem_filter.1 hx).2.1).1)

/-- A partner of `m` within distance `L < H` is below the same child of the group vertex. -/
private lemma same_of_near {z : ℕ} (hm : 1 ≤ m) (hz : 1 ≤ z) (hq : 1 ≤ m / 2 ^ H)
    (hd : vdist m z ≤ L) (hL : L < H) : SameChild (m / 2 ^ H) m z := by
  have hHm : H ≤ Nat.log2 m :=
    (Nat.le_log2 (by omega)).2 (by
      by_contra h
      rw [Nat.div_eq_of_lt (by omega)] at hq
      omega)
  have e : anc m (Nat.log2 m - H) = m / 2 ^ H := by
    rw [anc, Nat.sub_sub_self hHm]
  have := log2_le_meet_add_vdist m z
  rw [← e]
  exact sameChild_anc hm hz (by omega)

/-! ## The new vertex -/

/-- Writing the record of `m` adds the pairs of `m` with the earlier new vertices. -/
private lemma pot_update (κ : G → ℝ) (R : ℕ → ℕ → Prop) [DecidableRel R] (hm : 2 ≤ m)
    (hp : Present T m) (hT : ∀ i, m ≤ i → T i = blank) (hN : m < N) (c : TCell G) :
    pot κ R N (Function.update T m c) = pot κ R N T +
      if c.new = true then
        ∑ z ∈ (newV m T).filter (R m), κ (posOf T (m / 2) + c.step - posOf T z) else 0 := by
  set T' := Function.update T m c with hT'
  have hlow : ∀ n ≤ m, newV n T' = newV n T := by
    intro n hn
    refine Finset.filter_congr fun i hi => ?_
    have hi' : i < m := (Finset.mem_range.1 hi).trans_le hn
    rw [hT', present_update T c (by omega), Function.update_of_ne hi'.ne]
  have hbl : ∀ i, m + 1 ≤ i → T' i = blank := fun i hi => by
    rw [hT', Function.update_of_ne (by omega), hT i (by omega)]
  have hpos : ∀ i < m, posOf T' i = posOf T i := fun i hi => posOf_update T c hi
  have hposm : posOf T' m = posOf T (m / 2) + c.step := by
    have h := posOf_child T' (v := m / 2) (c := m % 2) (by omega) (Nat.mod_lt _ two_pos)
    rw [Nat.div_add_mod] at h
    rw [h, hpos _ (by omega), hT', Function.update_self]
  have hmm : Present T' m ↔ Present T m := by rw [hT', present_update T c (by omega)]
  have hnew : newV (m + 1) T' = if c.new = true then insert m (newV m T) else newV m T := by
    have h : newV (m + 1) T'
        = if Present T' m ∧ (T' m).new = true then insert m (newV m T') else newV m T' := by
      unfold newV
      rw [Finset.range_add_one, Finset.filter_insert]
    have e : (T' m).new = c.new := by rw [hT', Function.update_self]
    rw [h, hlow m le_rfl]
    simp only [hmm, hp, true_and, e]
  have hin : ∀ i ∈ newV m T, (∑ j ∈ newV i T', if R i j then κ (posOf T' i - posOf T' j) else 0)
      = ∑ j ∈ newV i T, if R i j then κ (posOf T i - posOf T j) else 0 := by
    intro i hi
    have hi' : i < m := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    rw [hlow i hi'.le]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < i := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    rw [hpos i hi', hpos j (hj'.trans hi')]
  unfold pot
  rw [ChildPot.newV_of_blank hbl (show m + 1 ≤ N from hN), ChildPot.newV_of_blank hT hN.le, hnew]
  split_ifs
  swap
  · rw [add_zero]
    exact Finset.sum_congr rfl hin
  have hnot : m ∉ newV m T := fun h => (Finset.mem_range.1 (Finset.mem_filter.1 h).1).false
  rw [Finset.sum_insert hnot, add_comm]
  congr 1
  · exact Finset.sum_congr rfl hin
  rw [hlow m le_rfl, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hposm, hpos j (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)]

/-- Deferring the jump to `m` does not change the potential. -/
private lemma pot_drop (κ : G → ℝ) (R : ℕ → ℕ → Prop) [DecidableRel R] (hm : 2 ≤ m)
    (hp : Present T m) (hT : ∀ i, m ≤ i → T i = blank) (hN : m < N) :
    pot κ R N (dropKid T m) = pot κ R N T := by
  have hlow : ∀ n ≤ m, newV n (dropKid T m) = newV n T := by
    intro n hn
    refine Finset.filter_congr fun i hi => ?_
    have hi' : i < m := (Finset.mem_range.1 hi).trans_le hn
    rw [present_dropKid hm hp hi', (dropKid_same T m i).2.2]
  have hbl : ∀ i, m ≤ i → dropKid T m i = blank := fun i hi => by
    rw [dropKid_blank hm hi, hT i hi]
  unfold pot
  rw [ChildPot.newV_of_blank hbl hN.le, ChildPot.newV_of_blank hT hN.le, hlow m le_rfl]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hlow i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1).le]
  simp only [posOf_dropKid]

/-! ## The change of the value -/

theorem DeltaPiece_holds : DeltaPiece := by
  intro last vp H L K Cw hH hL hK
  refine ⟨4 * K + (2 * 2 ^ H + 1) * (3 * 2 ^ L) * (8 * |Cw|), by positivity, ?_⟩
  intro G _ _ _ P ε s r p b V m T x hstep hpr hb hV hm hT hpm
  have hstep0 : StepOK P ε Cw 0 := by
    obtain ⟨h0, h00, hsy, h1, hle, hε1, -⟩ := hstep
    exact ⟨h0, h00, hsy, h1, hle, hε1, fun l hl hl0 => by omega⟩
  have hP0 : ∀ y, 0 ≤ P y := hstep.1
  have hP1 : ∑ y, P y = 1 := hstep.2.2.2.1
  set κ : G → ℝ := fun y => 2 * b * P y ^ 3 with hκdef
  have hκ : ∀ y, 0 ≤ κ y := fun y =>
    mul_nonneg (mul_nonneg zero_le_two hb.1) (pow_nonneg (hP0 y) 3)
  have hε : 0 ≤ ε ^ 4 := by positivity
  set B : ℝ := 8 * |Cw| * ε ^ 4 with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hB : ∀ z, ∑ y, P y * κ (z + y) ≤ B := by
    intro z
    have e : ∑ y, P y * κ (z + y) = 2 * b * ∑ y, P y * P (z + y) ^ 3 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by simp only [hκdef]; ring
    have h0 : 0 ≤ ∑ y, P y * P (z + y) ^ 3 :=
      Finset.sum_nonneg fun y _ => mul_nonneg (hP0 _) (pow_nonneg (hP0 _) 3)
    have h1 := (last G P ε Cw hstep z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self Cw) zero_le_four) hε)
    have h2 := mul_le_mul_of_nonneg_right hb.2 h0
    rw [e, hBdef]
    linarith
  set q := m / 2 ^ H with hqdef
  set N := (q + 1) * 2 ^ H with hNdef
  set R : ℕ → ℕ → Prop := fun i j => vdist i j ≤ L ∧ (q = 0 ∨ SameChild q i j) with hRdef
  set D : ℝ := (3 * 2 ^ L : ℕ) * B with hDdef
  have hqm : q < m := Nat.div_lt_self (by omega) (Nat.one_lt_two_pow (by omega))
  have hmN : m < N := by
    have h := Nat.lt_mul_div_succ m (b := 2 ^ H) (by positivity)
    rwa [mul_comm] at h
  have hNm : N - (m + 1) ≤ 2 ^ H := by
    have h : q * 2 ^ H ≤ m := Nat.div_mul_le_self m (2 ^ H)
    have e : N = q * 2 ^ H + 2 ^ H := Nat.succ_mul q (2 ^ H)
    omega
  have hcard : ∀ (n : ℕ) (T : ℕ → TCell G), 1 ≤ n →
      (((newV n T).filter (R n)).card : ℝ) * B ≤ D := by
    intro n T hn
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) hB0
    have h1 : (newV n T).filter (R n) ⊆ (newV n T).filter fun j => 1 ≤ j ∧ vdist j n ≤ L := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
      refine Finset.mem_filter.2 ⟨hj1, (Finset.mem_filter.1 hj1).2.1.1, ?_⟩
      rw [vdist_comm]
      exact hj2.1
    have h2 := card_ball_le (newV n T) hn L
    exact (Finset.card_le_card h1).trans (by omega)
  have hQ : q = 0 ∨ Present T q :=
    (Nat.eq_zero_or_pos q).imp_right (present_div hpm H)
  -- the value of the group is the potential, up to the error of `V`
  have hF : ∀ T' : ℕ → TCell G, (∀ i, N ≤ i → T' i = blank) → (q = 0 ∨ Present T' q) →
      |groupVal V q T' - pot κ R N T'| ≤ 2 * (K * ε ^ 4) := by
    intro T' _ hQ'
    have e : pot κ R N T' = groupVal (statePot b P L) q T' :=
      (group_pot (L := L) κ hH hQ').symm
    have hKε : 0 ≤ K * ε ^ 4 := mul_nonneg hK hε
    rw [e]
    unfold groupVal
    split_ifs
    · linarith [hV (stateAt H T' 1)]
    rw [← Finset.sum_sub_distrib, two_mul (K * ε ^ 4)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_two]
    refine add_le_add ?_ ?_ <;>
    · split_ifs
      · exact hV _
      · simpa using hKε
  -- the continuation is the potential, up to the visits which remain
  set δ : ℝ := 2 * (K * ε ^ 4) + 2 ^ H * D with hδ
  have hD0 : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) hB0
  have hcont : ∀ T' : ℕ → TCell G, (∀ i, m + 1 ≤ i → T' i = blank) → (q = 0 ∨ Present T' q) →
      |contin P s r p V m T' - pot κ R N T'| ≤ δ := by
    intro T' hT' hQ'
    have h := visits_close (H := H) (m := m) (q := q) (N := N) vp hstep0 hpr κ R hκ hB hcard
      (groupVal V q) hm hqm hF (N - (m + 1)) (m + 1) T' (Nat.le_succ m) (by omega) hT' hQ'
    refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hD0))
    exact_mod_cast hNm
  -- the deferred jump
  have hbl : ∀ i, m ≤ i → dropKid T m i = blank := fun i hi => by
    rw [dropKid_blank hm hi, hT i hi]
  have hQd : q = 0 ∨ Present (dropKid T m) q := hQ.imp_right (present_dropKid hm hpm hqm).2
  have h1 : |visitBack P s r p H m (contin P s r p V m) (dropKid T m) - pot κ R N T|
      ≤ δ + D := by
    have h2 := visitBack_close (H := H) (m := m) (T := dropKid T m) hP0 hP1 hpr
      (g := contin P s r p V m) (f := pot κ R N) (δ := δ)
      (fun c => hcont _ (fun i hi => by
          rw [Function.update_of_ne (by omega), hbl i (by omega)])
        (hQd.imp_right fun h => (present_update _ c (by omega)).2 h))
      (hcont _ (fun i hi => hbl i (by omega)) hQd)
    have h3 := vp G P ε Cw s r p hstep0 hpr H m N κ R B (dropKid T m) hκ hB hbl hm hmN
    have h4 := hcard m (dropKid T m) (by omega)
    rw [pot_drop κ R hm hpm hT hmN] at h3
    have h5 : |visitBack P s r p H m (pot κ R N) (dropKid T m) - pot κ R N T| ≤ D :=
      abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
    exact (abs_sub_le _ (visitBack P s r p H m (pot κ R N) (dropKid T m)) _).trans
      (add_le_add h2 h5)
  -- the accepted jump
  set S : ℝ := ∑ z ∈ (newV m T).filter (R m), κ (posOf T (m / 2) + x - posOf T z) with hS
  have h6 := acc_close (H := H) (T := T) (m := m) hpr x (g := contin P s r p V m)
    (A := pot κ R N T) (S := S) (δ := δ) fun a new k => by
      have e := pot_update κ R hm hpm hT hmN (⟨x, a, new, k⟩ : TCell G)
      dsimp only at e
      rw [← hS] at e
      rw [← e]
      exact hcont _ (fun i hi => by rw [Function.update_of_ne (by omega), hT i (by omega)])
        (hQ.imp_right fun h => (present_update _ _ (by omega)).2 h)
  have hlost : lostPairs b P H L m T x
      = if lastBitBack H T m (posOf T (m / 2) + x) = none then S else 0 := by
    have e : (newV m T).filter (fun z => vdist m z ≤ L) = (newV m T).filter (R m) := by
      refine Finset.filter_congr fun z hz => ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
      refine (Nat.eq_zero_or_pos q).imp_right fun hq1 => ?_
      exact same_of_near (by omega) (Finset.mem_filter.1 hz).2.1.1 hq1 h hL
    rw [lostPairs, e]
  have hfin : |delta P s r p V m T x + lostPairs b P H L m T x| ≤ (δ + D) + δ := by
    rw [hlost, delta]
    have a1 := abs_le.1 h1
    have a6 := abs_le.1 h6
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a6.1, a6.2]
  refine hfin.trans (le_of_eq ?_)
  rw [hδ, hDdef, hBdef]
  push_cast
  ring

end ArwLongrange.Forest
