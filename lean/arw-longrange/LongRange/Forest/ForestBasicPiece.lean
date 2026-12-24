/-
The forest with payments is linear in the payments and the final value, and monotone for payments
and values compared on the states which it reaches. `good_skip`, `good_drop`, `good_accept` say that
`Good` is kept along the forest, and `forest_mono` compares two forests on the `Good` trees.
-/
import LongRange.StageBForest
import LongRange.Tree.Heap
import LongRange.Tree.OrderPiece

namespace ArwLongrange.Forest

open ArwLongrange.TreeVisits ArwLongrange.StageB.OrderAux

variable {G : Type} [AddCommGroup G] [DecidableEq G] {H m : ℕ} {E : Finset G}
  {T : ℕ → TCell G}

/-! ## `Good` is kept -/

/-- A number which is there has a parent which is there and has enough children. -/
lemma parent_of_present (hm : 2 ≤ m) (hp : Present T m) :
    Present T (m / 2) ∧ m % 2 < ((T (m / 2)).kids : ℕ) := by
  have _ := ‹AddCommGroup G›
  have _ := ‹DecidableEq G›
  have e : 2 * (m / 2) + m % 2 = m := by omega
  rw [← e] at hp
  have := (present_child T (v := m / 2) (c := m % 2) (by omega) (by omega)).1 hp
  exact this

omit [DecidableEq G] in
lemma posOf_dropKid (T : ℕ → TCell G) (m j : ℕ) : posOf (dropKid T m) j = posOf T j := by
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold dropKid
  rw [Function.update_apply]
  split_ifs with h
  · rw [h]
  · rfl

omit [DecidableEq G] [AddCommGroup G] in
lemma dropKid_same (T : ℕ → TCell G) (m j : ℕ) :
    (dropKid T m j).step = (T j).step ∧ (dropKid T m j).bit = (T j).bit ∧
      (dropKid T m j).new = (T j).new := by
  unfold dropKid
  rw [Function.update_apply]
  split_ifs with h
  · subst h
    exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- The parent of a number which is there loses exactly one child. -/
lemma kids_dropKid (hm : 2 ≤ m) (hp : Present T m) :
    ((dropKid T m (m / 2)).kids : ℕ) = ((T (m / 2)).kids : ℕ) - 1 := by
  have key : ∀ c : Fin 3, 0 < (c : ℕ) → ((c - 1 : Fin 3) : ℕ) = (c : ℕ) - 1 := by decide
  unfold dropKid
  rw [Function.update_self]
  exact key _ (lt_of_le_of_lt (Nat.zero_le _) (parent_of_present hm hp).2)

lemma present_dropKid (hm : 2 ≤ m) (hp : Present T m) {j : ℕ} (hj : j < m) :
    Present (dropKid T m) j ↔ Present T j := by
  have hk := kids_dropKid hm hp
  have hk2 := (parent_of_present hm hp).2
  unfold Present
  refine and_congr_right fun _ => forall₂_congr fun k _ => ?_
  by_cases h : j / 2 ^ (k + 1) = m / 2
  swap
  · rw [show dropKid T m (j / 2 ^ (k + 1)) = T (j / 2 ^ (k + 1)) from
      Function.update_of_ne h _ _]
  have h2 : j / 2 ^ k / 2 = m / 2 := by rwa [pow_succ, ← Nat.div_div_eq_div_mul] at h
  have h3 := Nat.div_le_self j (2 ^ k)
  rw [h, hk]
  omega

omit [AddCommGroup G] [DecidableEq G] in
lemma dropKid_blank (hm : 2 ≤ m) {i : ℕ} (hi : m ≤ i) : dropKid T m i = T i :=
  Function.update_of_ne (by omega) _ _

/-- The root alone. -/
lemma good_root (h0 : (0 : G) ∉ E) (b : Bool) (k : Fin 3) :
    Good H E 2 (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩) := by
  have _ := ‹DecidableEq G›
  set T : ℕ → TCell G := Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩ with hT
  have one : ∀ i < 2, Present T i → i = 1 := fun i hi hp => by
    have := hp.1
    omega
  refine ⟨fun i hi => ?_, fun i hi hp => ?_, fun i hi hp => ?_, fun i hi hp j hj hpj _ => ?_⟩
  · exact Function.update_of_ne (by omega) _ _
  · rw [one i hi hp, posOf_one]
    exact h0
  · obtain rfl := one i hi hp
    refine iff_of_true (by rw [hT, Function.update_self]) fun j hj hpj => ?_
    have := hpj.1
    omega
  · have := one i hi hp
    have := hpj.1
    omega

omit [DecidableEq G] in
/-- A number which is not there is passed. -/
lemma good_skip (hG : Good H E m T) (hp : ¬ Present T m) : Good H E (m + 1) T := by
  obtain ⟨g1, g2, g3, g4⟩ := hG
  have old : ∀ i < m + 1, Present T i → i < m := fun i hi hpi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact h
    · exact absurd hpi hp
  exact ⟨fun i hi => g1 i (by omega), fun i hi hpi => g2 i (old i hi hpi) hpi,
    fun i hi hpi => g3 i (old i hi hpi) hpi, fun i hi hpi => g4 i (old i hi hpi) hpi⟩

/-- A deferred jump. -/
lemma good_drop (hG : Good H E m T) (hm : 2 ≤ m) (hp : Present T m) :
    Good H E m (dropKid T m) := by
  obtain ⟨g1, g2, g3, g4⟩ := hG
  have pr : ∀ i < m, (Present (dropKid T m) i ↔ Present T i) := fun i hi =>
    present_dropKid hm hp hi
  refine ⟨fun i hi => ?_, fun i hi hpi => ?_, fun i hi hpi => ?_,
    fun i hi hpi j hj hpj he => ?_⟩
  · rw [dropKid_blank hm hi]
    exact g1 i hi
  · rw [posOf_dropKid]
    exact g2 i hi ((pr i hi).1 hpi)
  · rw [(dropKid_same T m i).2.2, g3 i hi ((pr i hi).1 hpi)]
    refine forall₂_congr fun j hj => ?_
    rw [pr j (hj.trans hi), posOf_dropKid, posOf_dropKid]
  · rw [posOf_dropKid, posOf_dropKid] at he
    exact g4 i hi ((pr i hi).1 hpi) j hj ((pr j (hj.trans hi)).1 hpj) he

/-- For a jump which is not deferred the lookback sees every earlier vertex at the site. -/
lemma lastBitBack_eq_none_iff {z : G} (hb : ¬ Blocked H E T m z) :
    lastBitBack H T m z = none ↔ ∀ j < m, Present T j → posOf T j ≠ z := by
  unfold lastBitBack
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  constructor
  · intro h j hj hpj he
    refine h j (by simpa using hj) (decide_eq_true ⟨hpj, he, ?_⟩)
    by_contra hu
    exact hb (Or.inr ⟨j, hj, hpj, he, hu⟩)
  · intro h j hj hd
    obtain ⟨hpj, he, -⟩ := of_decide_eq_true hd
    exact h j (by simpa using hj) hpj he

/-- An accepted jump. -/
lemma good_accept (hG : Good H E m T) (hm : 2 ≤ m) (hp : Present T m) {x : G}
    (hb : ¬ Blocked H E T m (posOf T (m / 2) + x)) {b new : Bool} {k : Fin 3}
    (hnew : new = true ↔ ∀ j < m, Present T j → posOf T j ≠ posOf T (m / 2) + x) :
    Good H E (m + 1) (Function.update T m ⟨x, b, new, k⟩) := by
  have _ := ‹DecidableEq G›
  set T' := Function.update T m ⟨x, b, new, k⟩ with hT'
  obtain ⟨g1, g2, g3, g4⟩ := hG
  have pr : ∀ i ≤ m, (Present T' i ↔ Present T i) := fun i hi =>
    present_update T _ (by omega)
  have po : ∀ i < m, posOf T' i = posOf T i := fun i hi => posOf_update T _ hi
  have ce : ∀ i < m, T' i = T i := fun i hi => Function.update_of_ne hi.ne _ _
  have pm : posOf T' m = posOf T (m / 2) + x := by
    have e : 2 * (m / 2) + m % 2 = m := by omega
    have := posOf_child T' (v := m / 2) (c := m % 2) (by omega) (by omega)
    rw [e, po (m / 2) (by omega)] at this
    rw [this, hT', Function.update_self]
  rw [Blocked, not_or] at hb
  obtain ⟨hE, hb⟩ := hb
  have hu : ∀ j < m, Present T j → posOf T j = posOf T (m / 2) + x →
      Under (max 1 (m / 2 ^ H)) j := fun j hj hpj he => by
    by_contra h
    exact hb ⟨j, hj, hpj, he, h⟩
  have cases : ∀ i < m + 1, i < m ∨ i = m := fun i hi => Nat.lt_succ_iff_lt_or_eq.1 hi
  refine ⟨fun i hi => ?_, fun i hi hpi => ?_, fun i hi hpi => ?_,
    fun i hi hpi j hj hpj he => ?_⟩
  · rw [hT', Function.update_of_ne (by omega)]
    exact g1 i (by omega)
  · rcases cases i hi with h | rfl
    · rw [po i h]
      exact g2 i h ((pr i h.le).1 hpi)
    · rw [pm]
      exact hE
  · rcases cases i hi with h | rfl
    · rw [ce i h, g3 i h ((pr i h.le).1 hpi)]
      refine forall₂_congr fun j hj => ?_
      rw [pr j (by omega), po j (by omega), po i h]
    · have : (T' i).new = new := by rw [hT', Function.update_self]
      rw [this, hnew, pm]
      refine forall₂_congr fun j hj => ?_
      rw [pr j hj.le, po j hj]
  · rcases cases i hi with h | rfl
    · have hj' : j < m := hj.trans h
      rw [po i h, po j hj'] at he
      exact g4 i h ((pr i h.le).1 hpi) j hj ((pr j hj'.le).1 hpj) he
    · rw [pm, po j hj] at he
      exact hu j hj ((pr j hj.le).1 hpj) he

/-! ## One number of the forest -/

variable [Fintype G] {P : G → ℝ} {s r p : ℝ}

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
private lemma emitSum_add (s p u : ℝ) (a : Bool) (g g' : Bool → Fin 3 → ℝ) :
    (emitSum s p a fun b k => g b k + u * g' b k) = emitSum s p a g + u * emitSum s p a g' := by
  simp only [emitSum, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm u]

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
private lemma oldSum_add (r u : ℝ) (o : Option Bool) (g g' : Bool → Bool → ℝ) :
    (oldSum r o fun a n => g a n + u * g' a n) = oldSum r o g + u * oldSum r o g' := by
  cases o with
  | some a => rfl
  | none =>
    simp only [oldSum]
    ring

omit [Fintype G] in
lemma acc_add (s r p u : ℝ) (H : ℕ) (g g' : (ℕ → TCell G) → ℝ) (T : ℕ → TCell G) (m : ℕ) (x : G) :
    acc s r p H (fun t => g t + u * g' t) T m x
      = acc s r p H g T m x + u * acc s r p H g' T m x := by
  unfold acc
  simp only [emitSum_add, oldSum_add]

lemma deliver_add (u : ℝ) (pay pay' : (ℕ → TCell G) → G → ℝ) (g g' : (ℕ → TCell G) → ℝ) (m k : ℕ)
    (T : ℕ → TCell G) :
    deliver P s r p H E (fun T x => pay T x + u * pay' T x) m (fun t => g t + u * g' t) k T
      = deliver P s r p H E pay m g k T + u * deliver P s r p H E pay' m g' k T := by
  induction k generalizing T with
  | zero => rfl
  | succ k ih =>
    simp only [deliver]
    split_ifs with hp
    swap
    · rfl
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · rw [ih]
      ring
    · rw [acc_add]
      ring

lemma forest_add (u : ℝ) (pay pay' : ℕ → (ℕ → TCell G) → G → ℝ) (l : List ℕ)
    (g g' : (ℕ → TCell G) → ℝ) (T : ℕ → TCell G) :
    forest P s r p H E (fun m T x => pay m T x + u * pay' m T x) l (fun t => g t + u * g' t) T
      = forest P s r p H E pay l g T + u * forest P s r p H E pay' l g' T := by
  induction l generalizing T with
  | nil => rfl
  | cons m l ih =>
    simp only [forest]
    rw [funext ih]
    exact deliver_add u _ _ _ _ _ _ _

lemma treeMean_add (u : ℝ) (pay pay' : ℕ → (ℕ → TCell G) → G → ℝ) (g g' : (ℕ → TCell G) → ℝ) :
    treeMean P s r p H E (fun m T x => pay m T x + u * pay' m T x) (fun T => g T + u * g' T)
      = treeMean P s r p H E pay g + u * treeMean P s r p H E pay' g' := by
  unfold treeMean
  simp only [forest_add, emitSum_add, oldSum_add]

/-! ## Comparison -/

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
private lemma emitSum_mono (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (a : Bool)
    {g g' : Bool → Fin 3 → ℝ} (h : ∀ b k, g b k ≤ g' b k) :
    emitSum s p a g ≤ emitSum s p a g' := by
  have := emitSum_nonneg hs hp a (g := fun b k => g' b k - g b k) fun b k => sub_nonneg.2 (h b k)
  rw [emitSum_sub] at this
  exact sub_nonneg.1 this

lemma deliver_mono (hP : ∀ x, 0 ≤ P x) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : 2 ≤ m)
    {pay pay' : (ℕ → TCell G) → G → ℝ} {g g' : (ℕ → TCell G) → ℝ}
    (hpay : ∀ (T : ℕ → TCell G) (x : G), Good H E m T → Present T m →
      Blocked H E T m (posOf T (m / 2) + x) → pay T x ≤ pay' T x)
    (hg : ∀ T, Good H E (m + 1) T → g T ≤ g' T) (k : ℕ) (T : ℕ → TCell G)
    (hG : Good H E m T) (hk : ((T (m / 2)).kids : ℕ) ≤ k + m % 2) :
    deliver P s r p H E pay m g k T ≤ deliver P s r p H E pay' m g' k T := by
  induction k generalizing T with
  | zero =>
    refine hg T (good_skip hG fun h => ?_)
    have := (parent_of_present hm h).2
    omega
  | succ k ih =>
    simp only [deliver]
    split_ifs with hpr
    swap
    · exact hg T (good_skip hG hpr)
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hP x)
    split_ifs with hb
    · refine add_le_add (hpay T x hG hpr hb) (ih _ (good_drop hG hm hpr) ?_)
      rw [kids_dropKid hm hpr]
      omega
    have key := lastBitBack_eq_none_iff hb
    unfold acc
    generalize lastBitBack H T m (posOf T (m / 2) + x) = o at key ⊢
    have step : ∀ (a new : Bool), (new = true ↔ o = none) →
        (emitSum s p a fun b k => g (Function.update T m ⟨x, b, new, k⟩))
          ≤ emitSum s p a fun b k => g' (Function.update T m ⟨x, b, new, k⟩) := fun a new h =>
      emitSum_mono hs hp a fun b k => hg _ (good_accept hG hm hpr hb (h.trans key))
    cases o with
    | some a => exact step a false (by simp)
    | none =>
      exact add_le_add (mul_le_mul_of_nonneg_left (step true true (by simp)) hr.1)
        (mul_le_mul_of_nonneg_left (step false true (by simp)) (sub_nonneg.2 hr.2))

lemma forest_mono (hP : ∀ x, 0 ≤ P x) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {pay pay' : ℕ → (ℕ → TCell G) → G → ℝ}
    {g g' : (ℕ → TCell G) → ℝ}
    (hpay : ∀ (m : ℕ) (T : ℕ → TCell G) (x : G), 2 ≤ m → Good H E m T → Present T m →
      Blocked H E T m (posOf T (m / 2) + x) → pay m T x ≤ pay' m T x)
    (n m : ℕ) (hm : 2 ≤ m) (hg : ∀ T, Good H E (m + n) T → g T ≤ g' T) (T : ℕ → TCell G)
    (hG : Good H E m T) :
    forest P s r p H E pay (List.range' m n) g T
      ≤ forest P s r p H E pay' (List.range' m n) g' T := by
  induction n generalizing m T with
  | zero => exact hg T hG
  | succ n ih =>
    simp only [List.range'_succ, forest]
    refine deliver_mono hP hs hr hp hm (fun T x => hpay m T x hm)
      (fun T hT => ih (m + 1) (by omega) (fun T h => hg T ?_) T hT) 2 T hG ?_
    · rwa [show m + (n + 1) = m + 1 + n by omega]
    · have := (T (m / 2)).kids.isLt
      omega

private lemma two_le_numBound (H card : ℕ) : 2 ≤ numBound H card :=
  le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (Nat.le_add_left 2 _))

lemma treeMean_mono (h0 : (0 : G) ∉ E) (hP : ∀ x, 0 ≤ P x) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {pay pay' : ℕ → (ℕ → TCell G) → G → ℝ} {g g' : (ℕ → TCell G) → ℝ}
    (hpay : ∀ (m : ℕ) (T : ℕ → TCell G) (x : G), 2 ≤ m → Good H E m T → Present T m →
      Blocked H E T m (posOf T (m / 2) + x) → pay m T x ≤ pay' m T x)
    (hg : ∀ T, Good H E (numBound H (Fintype.card G)) T → g T ≤ g' T) :
    treeMean P s r p H E pay g ≤ treeMean P s r p H E pay' g' := by
  have hN := two_le_numBound H (Fintype.card G)
  have step : ∀ a : Bool,
      (emitSum s p a fun b k => forest P s r p H E pay
          (List.range' 2 (numBound H (Fintype.card G) - 2)) g
          (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩))
        ≤ emitSum s p a fun b k => forest P s r p H E pay'
          (List.range' 2 (numBound H (Fintype.card G) - 2)) g'
          (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩) := fun a =>
    emitSum_mono hs hp a fun b k => forest_mono hP hs hr hp hpay _ 2 le_rfl
      (fun T h => hg T (by rwa [Nat.add_sub_cancel' hN] at h)) _ (good_root h0 b k)
  exact add_le_add (mul_le_mul_of_nonneg_left (step true) hr.1)
    (mul_le_mul_of_nonneg_left (step false) (sub_nonneg.2 hr.2))

theorem ForestBasicPiece_holds : ForestBasicPiece := by
  intro G _ _ _ P ε Cw s r p hP hq H E _ h0
  exact ⟨fun pay pay' g g' u => treeMean_add u pay pay' g g',
    fun _ _ _ _ hpay hg => treeMean_mono h0 hP.1 hq.1 hq.2.1 hq.2.2 hpay hg⟩

end ArwLongrange.Forest
