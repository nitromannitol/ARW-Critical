/-
The identity for one tree among obstacles: the mean of the rewards minus `a` times the number of
sites is the mean of the sum of the changes `delta` over the deferred jumps.

Before number `m` the value of the tree is split into the rewards minus `a` times the flag of the
states which are already known, the values of the states whose group is not yet delivered, and the
continuation of the group of `m`. One number of the forest keeps the mean of this value, up to the
payments `delta`.
-/
import LongRange.StageBForest
import LongRange.Tree.Visits

set_option autoImplicit false

namespace ArwLongrange.Forest

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {P : G → ℝ} {s r p a : ℝ}
  {H L m : ℕ} {E : Finset G} {c : Finset G → ℝ} {V : TState G H → ℝ} {T T' : ℕ → TCell G}

/-! ## Trees which differ at one number of the forest -/

/-- The trees differ at most in the record of `m` and in the number of children of its parent. -/
private def Agree (m : ℕ) (T T' : ℕ → TCell G) : Prop :=
  ∀ j, j ≠ m → (T' j).step = (T j).step ∧ (T' j).bit = (T j).bit ∧ (T' j).new = (T j).new ∧
    (j ≠ m / 2 → (T' j).kids = (T j).kids)

private lemma Agree.refl (m : ℕ) (T : ℕ → TCell G) : Agree m T T :=
  fun _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩

private lemma Agree.drop (h : Agree m T T') : Agree m T (dropKid T' m) := fun j hj => by
  have h1 := h j hj
  unfold dropKid
  rcases eq_or_ne j (m / 2) with rfl | h2
  · rw [Function.update_self]
    exact ⟨h1.1, h1.2.1, h1.2.2.1, fun h3 => absurd rfl h3⟩
  · rw [Function.update_of_ne h2]
    exact h1

private lemma Agree.write (h : Agree m T T') (d : TCell G) :
    Agree m T (Function.update T' m d) := fun j hj => by
  rw [Function.update_of_ne hj]
  exact h j hj

private lemma Agree.present (h : Agree m T T') {i : ℕ} (hi : i < 2 * (m / 2)) :
    Present T' i ↔ Present T i := by
  unfold Present
  refine and_congr_right fun _ => forall₂_congr fun k _ => ?_
  have : i / 2 ^ (k + 1) ≤ i / 2 :=
    Nat.div_le_div_left (Nat.le_self_pow (Nat.succ_ne_zero k) 2) two_pos
  rw [(h (i / 2 ^ (k + 1)) (by omega)).2.2.2 (by omega)]

/-! ## The states which do not see the number `m` -/

private lemma two_mul_div_le {n : ℕ} (hn : n < H) : 2 * (m / 2 ^ H) ≤ m / 2 ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, H = n + 1 + k := ⟨H - n - 1, by omega⟩
  have h1 : m / 2 ^ (n + 1 + k) ≤ m / 2 ^ (n + 1) :=
    Nat.div_le_div_left (Nat.pow_le_pow_right two_pos (by omega)) (by positivity)
  rw [pow_succ 2 n, ← Nat.div_div_eq_div_mul m] at h1
  omega

/-- Where the number `m` and its parent lie in the states. -/
private lemma sub_cases {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hj' : j < 2 ^ H) :
    (TreeVisits.sub i j = m → 2 * (m / 2 ^ H) ≤ i) ∧
    (TreeVisits.sub i j = m / 2 →
      2 * (m / 2 ^ H) ≤ i ∨ i = m / 2 ^ H ∧ Nat.log2 j = H - 1) := by
  have hk : Nat.log2 j < H := (Nat.log2_lt (by omega)).2 hj'
  have hd : TreeVisits.sub i j / 2 ^ Nat.log2 j = i :=
    TreeVisits.sub_block_div hi (Nat.log2_self_le (by omega)) Nat.lt_log2_self
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← hd, h]
    exact two_mul_div_le hk
  · rw [h, Nat.div_div_eq_div_mul, ← pow_succ'] at hd
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with h1 | h1
    · have h2 : Nat.log2 j + 1 = H := h1
      rw [h2] at hd
      exact Or.inr ⟨hd.symm, by omega⟩
    · exact Or.inl (hd ▸ two_mul_div_le h1)

private lemma cell_eq (x y : TCell G) (h1 : x.step = y.step) (h2 : x.bit = y.bit)
    (h3 : x.new = y.new) (h4 : x.kids = y.kids) : x = y := by
  cases x; cases y; simp_all

private lemma stateAt_agree (h : Agree m T T') (hH : 1 ≤ H) (hm : 2 ≤ m) {i : ℕ} (hi : 1 ≤ i)
    (hi2 : i < 2 * (m / 2 ^ H)) (hne : i ≠ m / 2 ^ H) : stateAt H T' i = stateAt H T i := by
  have key : ∀ j, 1 ≤ j → j < 2 ^ H → T' (TreeVisits.sub i j) = T (TreeVisits.sub i j) := by
    intro j hj hj'
    obtain ⟨c1, c2⟩ := sub_cases (m := m) hi hj hj'
    have h1 : TreeVisits.sub i j ≠ m := fun e => by have := c1 e; omega
    have h2 : TreeVisits.sub i j ≠ m / 2 := fun e => by rcases c2 e with h | ⟨h, -⟩ <;> omega
    obtain ⟨e1, e2, e3, e4⟩ := h _ h1
    exact cell_eq _ _ e1 e2 e3 (e4 h2)
  funext j
  unfold stateAt
  split_ifs with h0 h1
  · rfl
  · have := key 1 le_rfl (h1 ▸ j.isLt)
    rw [TreeVisits.sub_one hi] at this
    rw [this]
  · exact key j (by omega) j.isLt

/-- A number of children in the last generation of a state is seen neither by the reward nor by the
flag. -/
private lemma reward_congr (hH : 1 ≤ H) (t t' : TState G H)
    (h : ∀ j : Fin (2 ^ H), (t' j).step = (t j).step ∧ (t' j).bit = (t j).bit ∧
      (t' j).new = (t j).new ∧ ((j : ℕ) < 2 ^ (H - 1) → (t' j).kids = (t j).kids)) :
    reward c L t' = reward c L t ∧ (Ffun t' : ℝ) = Ffun t := by
  have hr : ∀ i, (t'.tree i).step = (t.tree i).step ∧ (t'.tree i).new = (t.tree i).new ∧
      (i < 2 ^ (H - 1) → (t'.tree i).kids = (t.tree i).kids) := by
    intro i
    unfold TState.tree
    split_ifs with hi
    · exact ⟨(h _).1, (h _).2.2.1, (h ⟨i, hi⟩).2.2.2⟩
    · exact ⟨rfl, rfl, fun _ => rfl⟩
  have hpos : posOf t'.tree = posOf t.tree :=
    funext fun i => Finset.sum_congr rfl fun k _ => (hr _).1
  have hnew : newV (2 ^ H) t'.tree = newV (2 ^ H) t.tree := by
    refine Finset.filter_congr fun i hi => and_congr ?_ (by rw [(hr i).2.1])
    have h2 : 2 ^ H = 2 ^ (H - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hH]
    rw [Finset.mem_range, h2] at hi
    unfold Present
    refine and_congr_right fun _ => forall₂_congr fun k _ => ?_
    have : i / 2 ^ (k + 1) ≤ i / 2 :=
      Nat.div_le_div_left (Nat.le_self_pow (Nat.succ_ne_zero k) 2) two_pos
    rw [(hr (i / 2 ^ (k + 1))).2.2 (by omega)]
  constructor
  · unfold reward
    rw [hnew, hpos]
  · unfold Ffun
    rw [(hr 1).2.1]

private lemma reward_agree (h : Agree m T T') (hH : 1 ≤ H)
    (hq : 1 ≤ m / 2 ^ H) :
    reward c L (stateAt H T' (m / 2 ^ H)) = reward c L (stateAt H T (m / 2 ^ H)) ∧
      (Ffun (stateAt H T' (m / 2 ^ H)) : ℝ) = Ffun (stateAt H T (m / 2 ^ H)) := by
  have hqm : m / 2 ^ H ≤ m / 2 := by
    simpa using Nat.div_le_div_left (a := m) (Nat.pow_le_pow_right two_pos hH) two_pos
  have key : ∀ j, 1 ≤ j → j < 2 ^ H →
      let x := TreeVisits.sub (m / 2 ^ H) j
      (T' x).step = (T x).step ∧ (T' x).bit = (T x).bit ∧ (T' x).new = (T x).new ∧
        (j < 2 ^ (H - 1) → (T' x).kids = (T x).kids) := by
    intro j hj hj' x
    obtain ⟨c1, c2⟩ := sub_cases (m := m) hq hj hj'
    have h1 : x ≠ m := fun e => by have := c1 e; omega
    obtain ⟨e1, e2, e3, e4⟩ := h _ h1
    refine ⟨e1, e2, e3, fun hlt => e4 fun e => ?_⟩
    rcases c2 e with h2 | ⟨-, h2⟩
    · omega
    · have := (Nat.log2_lt (n := j) (k := H - 1) (by omega)).2 hlt
      omega
  refine reward_congr hH _ _ fun j => ?_
  unfold stateAt
  split_ifs with h0 h1
  · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  · have := key 1 le_rfl (h1 ▸ j.isLt)
    rw [TreeVisits.sub_one hq] at this
    exact ⟨rfl, this.2.1, this.2.2.1, fun hj => this.2.2.2 (h1 ▸ hj)⟩
  · exact key j (by omega) j.isLt

/-! ## The value before number `m` -/

/-- What is known of the value when the groups of the vertices up to `q` have their states. -/
private noncomputable def past (c : Finset G → ℝ) (L : ℕ) (a : ℝ) (V : TState G H → ℝ) (q : ℕ)
    (T : ℕ → TCell G) : ℝ :=
  (∑ i ∈ Finset.range (q + 1),
      if Present T i then reward c L (stateAt H T i) - a * Ffun (stateAt H T i) else 0) +
    ∑ i ∈ Finset.range (2 * q), if q < i ∧ Present T i then V (stateAt H T i) else 0

private lemma past_agree (h : Agree m T T') (hH : 1 ≤ H) (hm : 2 ≤ m) :
    past c L a V (m / 2 ^ H) T' = past c L a V (m / 2 ^ H) T := by
  have hqm : m / 2 ^ H ≤ m / 2 := by
    simpa using Nat.div_le_div_left (a := m) (Nat.pow_le_pow_right two_pos hH) two_pos
  unfold past
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp only [h.present (i := i) (by omega)]
    split_ifs with hp
    swap
    · rfl
    have hi1 := hp.1
    rcases eq_or_ne i (m / 2 ^ H) with rfl | hne
    · rw [(reward_agree h hH hi1).1, (reward_agree (c := c) (L := L) h hH hi1).2]
    · rw [stateAt_agree h hH hm hi1 (by omega) hne]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp only [h.present (i := i) (by omega)]
    split_ifs with hp
    swap
    · rfl
    rw [stateAt_agree h hH hm hp.2.1 hi (by omega)]

/-- The value before number `m`: what is known, and the continuation of the group of `m`. -/
private noncomputable def zval (P : G → ℝ) (s r p : ℝ) (c : Finset G → ℝ) (L : ℕ) (a : ℝ)
    (V : TState G H → ℝ) (m : ℕ) (T : ℕ → TCell G) : ℝ :=
  past c L a V (m / 2 ^ H) T +
    if m / 2 ^ H = 0 ∨ Present T (m / 2 ^ H) then
      visitsBack P s r p H (List.range' m ((m / 2 ^ H + 1) * 2 ^ H - m))
        (groupVal V (m / 2 ^ H)) T
    else 0

private lemma lt_block (m H : ℕ) : m < (m / 2 ^ H + 1) * 2 ^ H := by
  have h1 := Nat.lt_mul_div_succ m (b := 2 ^ H) (by positivity)
  rwa [mul_comm] at h1

private lemma zval_now : zval P s r p c L a V m T = past c L a V (m / 2 ^ H) T +
    if m / 2 ^ H = 0 ∨ Present T (m / 2 ^ H) then
      visitBack P s r p H m (contin P s r p V m) T else 0 := by
  have h1 := lt_block m H
  have h2 : (m / 2 ^ H + 1) * 2 ^ H - m = (m / 2 ^ H + 1) * 2 ^ H - (m + 1) + 1 := by omega
  rw [zval, h2, List.range'_succ]
  rfl

/-- The states of the two children of `q` enter what is known. -/
private lemma children (q : ℕ) (T : ℕ → TCell G) :
    (if q < 2 * q ∧ Present T (2 * q) then V (stateAt H T (2 * q)) else 0) +
      (if q < 2 * q + 1 ∧ Present T (2 * q + 1) then V (stateAt H T (2 * q + 1)) else 0)
    = if q = 0 ∨ Present T q then groupVal V q T else 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [groupVal, TreeVisits.present_one]
  have h0 : Present T (2 * q) ↔ Present T q ∧ 0 < ((T q).kids : ℕ) := by
    simpa using TreeVisits.present_child T (c := 0) hq two_pos
  have h1 := TreeVisits.present_child T (c := 1) hq one_lt_two
  have e0 : q < 2 * q := by omega
  have e1 : q < 2 * q + 1 := by omega
  have hq0 : q ≠ 0 := by omega
  simp only [e0, e1, true_and, h0, h1, hq0, false_or, groupVal, ite_false, Fin.sum_univ_two,
    Fin.val_zero, Fin.val_one, add_zero]
  by_cases hp : Present T q <;> simp [hp]

/-- After number `m` the value is what was known before, and the continuation. -/
private lemma zval_next (hgm : GroupMeanPiece) (hS : Solves P s r p H c L V a) (hH : 1 ≤ H)
    (hm : 2 ≤ m) (hA : Agree m T T') (hb : ∀ j, m + 1 ≤ j → T' j = blank) :
    zval P s r p c L a V (m + 1) T' = past c L a V (m / 2 ^ H) T +
      if m / 2 ^ H = 0 ∨ Present T (m / 2 ^ H) then contin P s r p V m T' else 0 := by
  have hqm : m / 2 ^ H ≤ m / 2 := by
    simpa using Nat.div_le_div_left (a := m) (Nat.pow_le_pow_right two_pos hH) two_pos
  have hpq : Present T' (m / 2 ^ H) ↔ Present T (m / 2 ^ H) := hA.present (by omega)
  have hpast : past c L a V (m / 2 ^ H) T' = past c L a V (m / 2 ^ H) T := past_agree hA hH hm
  have hsd : (m + 1) / 2 ^ H = m / 2 ^ H + if 2 ^ H ∣ m + 1 then 1 else 0 := Nat.succ_div
  by_cases hd : 2 ^ H ∣ m + 1
  swap
  · rw [ite_eq_right hd, add_zero] at hsd
    unfold zval contin
    rw [hsd, hpast]
    simp only [hpq]
  rw [ite_eq_left hd] at hsd
  have he : (m / 2 ^ H + 1) * 2 ^ H = m + 1 := by rw [← hsd, Nat.div_mul_cancel hd]
  have hc : contin P s r p V m T' = groupVal V (m / 2 ^ H) T' := by
    rw [contin, he, Nat.sub_self]
    rfl
  rw [hc]
  unfold zval
  rw [hsd, ← hpast]
  simp only [← hpq]
  set q := m / 2 ^ H with hq
  have hr : (q + 1 + 1) * 2 ^ H - (m + 1) = 2 ^ H := by
    rw [add_mul (q + 1), one_mul, he]
    omega
  rw [hr, ← he]
  -- the group of `q + 1` has the mean of the model
  have hmean : (if q + 1 = 0 ∨ Present T' (q + 1) then
        visitsBack P s r p H (List.range' ((q + 1) * 2 ^ H) (2 ^ H)) (groupVal V (q + 1)) T'
      else 0)
      = if Present T' (q + 1) then V (stateAt H T' (q + 1))
          - (reward c L (stateAt H T' (q + 1)) - a * Ffun (stateAt H T' (q + 1))) else 0 := by
    simp only [Nat.succ_ne_zero, false_or]
    split_ifs with hp
    swap
    · rfl
    have hg : groupVal V (q + 1) = fun T : ℕ → TCell G => ∑ j : Fin 2,
        if (j : ℕ) < ((T (q + 1)).kids : ℕ) then V (stateAt H T (2 * (q + 1) + j)) else 0 := by
      funext T
      rw [groupVal, ite_eq_right (Nat.succ_ne_zero q)]
    rw [hg, hgm G P s r p H (q + 1) T' V hH hp fun j hj => hb j (he ▸ hj)]
    have := hS.1 (stateAt H T' (q + 1))
    linarith
  rw [hmean]
  unfold past
  rw [Finset.sum_range_succ _ (q + 1)]
  have hsplit : ∀ i, (if q < i ∧ Present T' i then V (stateAt H T' i) else 0)
      = (if q + 1 < i ∧ Present T' i then V (stateAt H T' i) else 0)
        + if i = q + 1 then (if Present T' (q + 1) then V (stateAt H T' (q + 1)) else 0)
          else 0 := by
    intro i
    rcases eq_or_ne i (q + 1) with rfl | h
    · simp
    have : q < i ↔ q + 1 < i := by omega
    simp [this, h]
  have h2 : (∑ i ∈ Finset.range (2 * (q + 1)),
        if q < i ∧ Present T' i then V (stateAt H T' i) else 0)
      = (∑ i ∈ Finset.range (2 * q), if q < i ∧ Present T' i then V (stateAt H T' i) else 0)
        + if q = 0 ∨ Present T' q then groupVal V q T' else 0 := by
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ← children, add_assoc]
  have hlt : q + 1 < 2 * (q + 1) := (two_mul (q + 1)).symm ▸ Nat.lt_add_of_pos_left (Nat.succ_pos q)
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.2 hlt)] at h2
  split_ifs at h2 ⊢ <;> linarith

/-! ## One number of the forest -/

lemma present_div {x : ℕ} (hx : Present T x) :
    ∀ n, 1 ≤ x / 2 ^ n → Present T (x / 2 ^ n) := by
  intro n
  induction n with
  | zero => simpa using fun _ => hx
  | succ n ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    intro h
    have hy := ih (by omega)
    have h2 := TreeVisits.present_child T (v := x / 2 ^ n / 2) (c := x / 2 ^ n % 2) h (by omega)
    rw [Nat.div_add_mod] at h2
    exact (h2.1 hy).1

private lemma emitSum_sub (hs : ℝ) (q : ℝ) (b : Bool) (d : ℝ) (g : Bool → Fin 3 → ℝ) :
    emitSum hs q b (fun b k => d - g b k) = d - emitSum hs q b g := by
  conv_rhs => rw [← TreeVisits.emitSum_const hs q b d]
  simp only [emitSum, mul_sub, Finset.sum_sub_distrib]

private lemma oldSum_sub (q : ℝ) (o : Option Bool) (d : ℝ) (g : Bool → Bool → ℝ) :
    oldSum q o (fun x y => d - g x y) = d - oldSum q o g := by
  cases o with
  | none => simp only [oldSum]; ring
  | some x => rfl

private lemma acc_sub (g : (ℕ → TCell G) → ℝ) (d : ℝ) (x : G) :
    acc s r p H (fun T => d - g T) T m x = d - acc s r p H g T m x := by
  simp only [acc, emitSum_sub, oldSum_sub]

private lemma deliver_neg (hP : ∑ x, P x = 1) (pay : (ℕ → TCell G) → G → ℝ)
    (g : (ℕ → TCell G) → ℝ) (d : ℝ) (k : ℕ) (T : ℕ → TCell G) :
    deliver P s r p H E (fun T x => -pay T x) m (fun T => d - g T) k T
      = d - deliver P s r p H E pay m g k T := by
  induction k generalizing T with
  | zero => rfl
  | succ k ih =>
    simp only [deliver]
    split_ifs
    swap
    · rfl
    have hd : ∑ x : G, P x * d = d := by rw [← Finset.sum_mul, hP, one_mul]
    conv_rhs => rw [← hd, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_sub]
    congr 1
    split_ifs
    · rw [ih]
      ring
    · rw [acc_sub]

/-- The continuation matters only on the trees which can come out. -/
private lemma deliver_congr (hm : 2 ≤ m) (pay : (ℕ → TCell G) → G → ℝ)
    (g g' : (ℕ → TCell G) → ℝ) {T0 : ℕ → TCell G}
    (hg : ∀ T, Agree m T0 T → (∀ j, m + 1 ≤ j → T j = blank) → g T = g' T) (k : ℕ)
    (T : ℕ → TCell G) (hA : Agree m T0 T) (hb : ∀ j, m ≤ j → T j = blank) :
    deliver P s r p H E pay m g k T = deliver P s r p H E pay m g' k T := by
  have hb1 : ∀ j, m + 1 ≤ j → T j = blank := fun j hj => hb j (by omega)
  induction k generalizing T with
  | zero => exact hg T hA hb1
  | succ k ih =>
    simp only [deliver]
    split_ifs
    swap
    · exact hg T hA hb1
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    split_ifs
    · have h2 : ∀ j, m ≤ j → dropKid T m j = blank := fun j hj => by
        rw [dropKid, Function.update_of_ne (by omega), hb j hj]
      rw [ih _ hA.drop h2 fun j hj => h2 j (by omega)]
    · unfold acc
      refine congrArg _ (funext fun b => funext fun n => congrArg _ (funext fun c' =>
        funext fun k' => hg _ (hA.write _) fun j hj => ?_))
      rw [Function.update_of_ne (by omega), hb1 j hj]

/-- One number of the forest keeps the value, up to the payments `delta`. -/
private lemma zval_step (hgm : GroupMeanPiece) (hdm : DeliverModelPiece)
    (hS : Solves P s r p H c L V a) (hP : ∑ x, P x = 1) (hH : 1 ≤ H) (hm : 2 ≤ m)
    (hb : ∀ j, m ≤ j → T j = blank) :
    deliver P s r p H E (delta P s r p V m) m (fun T => -zval P s r p c L a V (m + 1) T) 2 T
      = -zval P s r p c L a V m T := by
  have hb1 : ∀ j, m + 1 ≤ j → T j = blank := fun j hj => hb j (by omega)
  rw [zval_now]
  by_cases hp : Present T m
  swap
  · rw [deliver, ite_eq_right hp, zval_next hgm hS hH hm (Agree.refl m T) hb1, visitBack,
      ite_eq_right hp]
  have he : m / 2 ^ H = 0 ∨ Present T (m / 2 ^ H) :=
    (Nat.eq_zero_or_pos _).imp_right (present_div hp H)
  rw [ite_eq_left he]
  have hg : ∀ T', Agree m T T' → (∀ j, m + 1 ≤ j → T' j = blank) →
      -zval P s r p c L a V (m + 1) T'
        = -past c L a V (m / 2 ^ H) T - contin P s r p V m T' := by
    intro T' hA hb'
    rw [zval_next hgm hS hH hm hA hb', ite_eq_left he]
    ring
  rw [deliver_congr hm _ _ _ hg 2 T (Agree.refl m T) hb]
  have hdel : delta P s r p V m = fun T x => -(acc s r p H (contin P s r p V m) T m x
      - visitBack P s r p H m (contin P s r p V m) (dropKid T m)) := by
    funext T x
    rw [delta, neg_sub]
  rw [hdel, deliver_neg hP, hdm G P s r p H E m 2 _ T hm]
  · ring
  · have := (T (m / 2)).kids.isLt
    omega

private lemma zval_forest (hgm : GroupMeanPiece) (hdm : DeliverModelPiece)
    (hS : Solves P s r p H c L V a) (hP : ∑ x, P x = 1) (hH : 1 ≤ H) (k : ℕ) (hm : 2 ≤ m)
    (T : ℕ → TCell G) (hb : ∀ j, m ≤ j → T j = blank) :
    forest P s r p H E (delta P s r p V) (List.range' m k)
        (fun T => -zval P s r p c L a V (m + k) T) T
      = -zval P s r p c L a V m T := by
  induction k generalizing m T with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_succ, forest, ← zval_step (E := E) hgm hdm hS hP hH hm hb]
    refine deliver_congr hm _ _ _ (T0 := T) (fun T' _ hb' => ?_) 2 T (Agree.refl m T) hb
    rw [show m + (k + 1) = m + 1 + k by omega]
    exact ih (by omega) T' hb'

/-! ## The two ends -/

/-- At the end of the tree the value is the sum of the rewards minus `a` times the flags. -/
private lemma zval_end (hgm : GroupMeanPiece) (hS : Solves P s r p H c L V a) (hH : 1 ≤ H)
    {N : ℕ} (hN : 2 ≤ N) (hb : ∀ j, N ≤ j → T j = blank) (hp : ∀ i, Present T i → i < N) :
    zval P s r p c L a V N T = ∑ i ∈ Finset.range N,
      if Present T i then reward c L (stateAt H T i) - a * Ffun (stateAt H T i) else 0 := by
  have hstep : ∀ k, zval P s r p c L a V (N + k) T = zval P s r p c L a V N T := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hnp : ¬ Present T (N + k) := fun h => by have := hp _ h; omega
      rw [← ih, ← add_assoc, zval_next hgm hS hH (by omega) (Agree.refl _ T)
        (fun j hj => hb j (by omega)), zval_now, visitBack, ite_eq_right hnp]
  have h1 : N ≤ N * 2 ^ H := Nat.le_mul_of_pos_right N (by positivity)
  have hq : N * 2 ^ H / 2 ^ H = N := Nat.mul_div_cancel _ (by positivity)
  have hnp : ¬ (N = 0 ∨ Present T N) := by
    rintro (h | h)
    · omega
    · exact lt_irrefl _ (hp _ h)
  rw [← hstep (N * 2 ^ H - N), Nat.add_sub_cancel' h1, zval, hq, ite_eq_right hnp, add_zero, past]
  have h2 : (∑ i ∈ Finset.range (2 * N),
      if N < i ∧ Present T i then V (stateAt H T i) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right fun h => by have := hp _ h.2; omega
  rw [h2, add_zero, Finset.sum_range_succ, ite_eq_right fun h => lt_irrefl _ (hp _ h), add_zero]

private lemma visitsBack_low (l : List ℕ) (hl : ∀ m ∈ l, m < 2 ^ H)
    (g : (ℕ → TCell G) → ℝ) : visitsBack P s r p H l g = visits P s r p l g := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    rw [visitsBack, visits, ih fun n hn => hl n (List.mem_cons_of_mem _ hn)]
    funext T
    have h1 : ∀ x, lastBitBack H T m x = lastBit T m x := by
      intro x
      unfold lastBitBack lastBit
      rw [Nat.div_eq_of_lt (hl m List.mem_cons_self)]
      congr 2
      funext j
      refine decide_eq_decide.2 ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
      exact (TreeVisits.under_iff le_rfl).2 ⟨j, h.1.1, by simp [TreeVisits.sub]⟩
    simp only [visitBack, visit, h1]

/-- At the start the value is that of the state of the root. -/
private lemma zval_two (hgm : GroupMeanPiece) (hS : Solves P s r p H c L V a) (hH : 1 ≤ H)
    (hb : ∀ j, 2 ≤ j → T j = blank) :
    zval P s r p c L a V 2 T = visitsBack P s r p H (List.range' 2 (2 ^ H - 2))
      (fun T => V (stateAt H T 1)) T := by
  have h0 : ¬ Present T 0 := fun h => by have := h.1; omega
  have hg : (groupVal V 0 : (ℕ → TCell G) → ℝ) = fun T => V (stateAt H T 1) := by
    funext T
    rw [groupVal, ite_eq_left rfl]
  rcases eq_or_lt_of_le hH with rfl | hH2
  swap
  · have h4 : 2 < 2 ^ H := by
      simpa using Nat.pow_lt_pow_right (a := 2) one_lt_two hH2
    rw [zval, Nat.div_eq_of_lt h4, ite_eq_left (Or.inl rfl), hg, zero_add, one_mul, past]
    simp [h0]
  have h1 : Present T 1 := TreeVisits.present_one T
  have hm := hgm G P s r p 1 1 T V le_rfl h1 fun j hj => hb j (by simpa using hj)
  have hg1 : (groupVal V 1 : (ℕ → TCell G) → ℝ) = fun T => ∑ j : Fin 2,
      if (j : ℕ) < ((T 1).kids : ℕ) then V (stateAt 1 T (2 * 1 + j)) else 0 := by
    funext T
    rw [groupVal, ite_eq_right one_ne_zero]
  have hw := hS.1 (stateAt 1 T 1)
  have e1 : (2 : ℕ) / 2 ^ 1 = 1 := by norm_num
  have e2 : (1 + 1) * 2 ^ 1 - 2 = (2 : ℕ) := by norm_num
  have e3 : (1 : ℕ) * 2 ^ 1 = 2 := by norm_num
  have e4 : (2 : ℕ) ^ 1 = 2 := by norm_num
  rw [e3, e4, ← hg1] at hm
  rw [zval, e1, e2, ite_eq_left (Or.inr h1), hm]
  simp only [past, mul_one, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, ite_true,
    ite_false, zero_add, lt_self_iff_false, false_and, add_zero, Nat.not_lt_zero, Nat.sub_self,
    pow_one, List.range'_zero, visitsBack]
  linarith

/-! ## The identity -/

theorem StarPiece_holds : StarPiece := by
  intro _ hsr hgm hdm hfb hgf G _ _ _ P ε Cw s r p H L E c V a hStep hpr hH hL hE hc hS
  have hP : ∑ x, P x = 1 := hStep.2.2.2.1
  obtain ⟨hlin, hmono⟩ := hfb G P ε Cw s r p hStep hpr H E hH hE
  set N := numBound H (Fintype.card G) with hNdef
  have hN : 2 ≤ N := Nat.le_self_pow (by omega) 2
  set h : (ℕ → TCell G) → ℝ := fun T =>
    (∑ B ∈ (newV N T).powerset,
        if 2 ≤ B.card ∧ ∀ i ∈ B, ∀ j ∈ B, vdist i j ≤ L then c (B.image (posOf T)) else 0)
      + -a * ((newV N T).card : ℝ) with hh
  -- the left side is the mean of `h`
  have h1 : pairSum P s r p H E c L - a * sizeT P s r p H E
      = treeMean P s r p H E (fun _ _ _ => 0) h := by
    have := hlin (fun _ _ _ => 0) (fun _ _ _ => 0)
      (fun T => ∑ B ∈ (newV N T).powerset,
        if 2 ≤ B.card ∧ ∀ i ∈ B, ∀ j ∈ B, vdist i j ≤ L then c (B.image (posOf T)) else 0)
      (fun T => ((newV N T).card : ℝ)) (-a)
    simp only [mul_zero, add_zero] at this
    rw [pairSum, sizeT, ← hNdef, hh, this]
    ring
  have h2 : treeMean P s r p H E (delta P s r p V) (fun T => -h T)
      = treeMean P s r p H E (delta P s r p V) (fun _ => 0)
        - treeMean P s r p H E (fun _ _ _ => 0) h := by
    have := hlin (delta P s r p V) (fun _ _ _ => 0) (fun _ => 0) h (-1)
    simp only [mul_zero, add_zero, zero_add, neg_one_mul] at this
    rw [this, sub_eq_add_neg]
  -- on the trees of the forest `h` is the value at the end
  have hend : ∀ T, Good H E N T → -h T = -zval P s r p c L a V N T := by
    intro T hT
    have hpres := (hgf G H E N T hH hE hT).2.2.2 hNdef
    have hinj : Set.InjOn (posOf T) (newV N T) := by
      intro i hi j hj e
      rw [Finset.mem_coe, newV, Finset.mem_filter, Finset.mem_range] at hi hj
      rcases lt_trichotomy i j with hlt | rfl | hlt
      · exact absurd e ((hT.2.2.1 j hj.1 hj.2.1).1 hj.2.2 i hlt hi.2.1)
      · rfl
      · exact absurd e.symm ((hT.2.2.1 i hi.1 hi.2.1).1 hi.2.2 j hlt hj.2.1)
    have hF : ∀ i, (Ffun (stateAt H T i) : ℝ) = if (T i).new then 1 else 0 := by
      intro i
      have h3 : 1 < 2 ^ H := Nat.one_lt_two_pow (by omega)
      have h4 : (stateAt H T i).tree 1 = { T i with step := 0 } := by
        rw [TState.tree, dite_eq_left h3]
        rfl
      rw [Ffun, h4]
    have hcard : (∑ i ∈ Finset.range N,
        if Present T i then (Ffun (stateAt H T i) : ℝ) else 0) = ((newV N T).card : ℝ) := by
      rw [newV, ← Finset.sum_boole]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hF i, ← ite_and]
    have hrew := hsr G H L N T c hc hL hpres hinj
    rw [Finset.sum_filter] at hrew
    rw [zval_end hgm hS hH hN hT.1 hpres, hh]
    simp only [← hrew, ← hcard, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have h3 : treeMean P s r p H E (delta P s r p V) (fun T => -h T)
      = treeMean P s r p H E (delta P s r p V) (fun T => -zval P s r p c L a V N T) :=
    le_antisymm (hmono _ _ _ _ (fun _ _ _ _ _ _ _ => le_rfl) fun T hT => (hend T hT).le)
      (hmono _ _ _ _ (fun _ _ _ _ _ _ _ => le_rfl) fun T hT => (hend T hT).ge)
  -- the value at the start has mean `ν V = 0`
  have h4 : treeMean P s r p H E (delta P s r p V) (fun T => -zval P s r p c L a V N T) = 0 := by
    have hrun : ∀ b k, forest P s r p H E (delta P s r p V) (List.range' 2 (N - 2))
          (fun T => -zval P s r p c L a V N T) (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩)
        = 0 - visits P s r p (List.range' 2 (2 ^ H - 2)) (fun T => V fun i => T i)
            (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩) := by
      intro b k
      set T0 : ℕ → TCell G := Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩ with hT0
      have hb : ∀ j, 2 ≤ j → T0 j = blank := fun j hj => by
        rw [hT0, Function.update_of_ne (by omega)]
      have h5 := zval_forest (E := E) (m := 2) hgm hdm hS hP hH (N - 2) le_rfl T0 hb
      rw [Nat.add_sub_cancel' hN] at h5
      have h6 : ∀ n ∈ List.range' 2 (2 ^ H - 2), 2 ≤ n ∧ n < 2 ^ H := fun n hn => by
        rw [List.mem_range'_1] at hn
        omega
      rw [h5, zval_two hgm hS hH hb, zero_sub, visitsBack_low _ fun n hn => (h6 n hn).2,
        TreeVisits.visits_eq, TreeVisits.visits_eq]
      refine congrArg _ (TreeVisits.visitsW_congr _ _ fun t ht => ?_)
      have e0 : t 0 = blank := by
        rw [ht 0 fun h => by have := (h6 0 h).1; omega, hT0, Function.update_of_ne zero_ne_one]
      have e1 : t 1 = ⟨0, b, true, k⟩ := by
        rw [ht 1 fun h => by have := (h6 1 h).1; omega, hT0, Function.update_self]
      congr 1
      funext i
      unfold stateAt
      split_ifs with i0 i1
      · rw [i0, e0]
      · rw [i1, e1]
      · simp
    have hnu := hS.2
    unfold nu rootMean at hnu
    unfold treeMean
    rw [← hNdef]
    simp only [hrun, emitSum_sub, oldSum_sub, hnu, sub_zero]
  rw [h1]
  linarith

end ArwLongrange.Forest
