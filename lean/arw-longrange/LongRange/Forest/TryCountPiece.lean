/-
A parent has at most two tries for its two numbers together: a blocked jump takes a child from it
and an accepted jump uses one. `tries m T i` counts the tries of `i` before number `m`; it goes up by
one at every try, blocked or not, so each try is paid by `h` of its parent.
-/
import LongRange.Forest.ForestBasicPiece
import LongRange.Tree.Visits

namespace ArwLongrange.Forest

open ArwLongrange.TreeVisits ArwLongrange.StageB.OrderAux

variable {G : Type} [AddCommGroup G] [DecidableEq G] {H m : ℕ} {E : Finset G}
  {T : ℕ → TCell G}

/-- The tries of the parent `i` before number `m`: the children which it has lost, and the numbers
of its children before `m` which are there. -/
private def tries (m : ℕ) (T : ℕ → TCell G) (i : ℕ) : ℕ :=
  2 - ((T i).kids : ℕ) + (if 2 * i < m ∧ Present T (2 * i) then 1 else 0)
    + (if 2 * i + 1 < m ∧ Present T (2 * i + 1) then 1 else 0)

/-- What the parents have paid for before number `m`. -/
private noncomputable def paid (h : ℕ → (ℕ → TCell G) → ℝ) (m : ℕ) (T : ℕ → TCell G) : ℝ :=
  ∑ i ∈ (Finset.range m).filter (Present T), h i T * tries m T i

private lemma tries_le {i : ℕ} (hi : Present T i) : tries m T i ≤ 2 := by
  have _ := ‹AddCommGroup G›
  have _ := ‹DecidableEq G›
  have h1 : 1 ≤ i := hi.1
  have c0 := present_child T (v := i) (c := 0) h1 (by omega)
  have c1 := present_child T (v := i) (c := 1) h1 (by omega)
  rw [Nat.add_zero] at c0
  have := (T i).kids.isLt
  have a0 : Present T (2 * i) → 0 < ((T i).kids : ℕ) := fun h => (c0.1 h).2
  have a1 : Present T (2 * i + 1) → 1 < ((T i).kids : ℕ) := fun h => (c1.1 h).2
  unfold tries
  split_ifs with u v v
  · have := a1 v.2
    omega
  · have := a0 u.2
    omega
  · have := a1 v.2
    omega
  · omega

omit [AddCommGroup G] [DecidableEq G] in
/-- What is paid grows along the forest, by `h` of the parent of `m` for a try at `m`. -/
private lemma paid_le {h : ℕ → (ℕ → TCell G) → ℝ} (h0 : ∀ i T, 0 ≤ h i T) {m m' : ℕ}
    {T T' : ℕ → TCell G} (hm : m ≤ m') (e : ℕ → ℕ)
    (key : ∀ i < m, Present T i → Present T' i ∧ h i T ≤ h i T' ∧
      tries m T i + e i ≤ tries m' T' i) :
    paid h m T + ∑ i ∈ (Finset.range m).filter (Present T), h i T * e i ≤ paid h m' T' := by
  unfold paid
  rw [← Finset.sum_add_distrib]
  have sub : (Finset.range m).filter (Present T) ⊆ (Finset.range m').filter (Present T') := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨hi.1.trans_le hm, (key i hi.1 hi.2).1⟩
  refine le_trans (Finset.sum_le_sum fun i hi => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ => mul_nonneg (h0 _ _) (Nat.cast_nonneg _))
  rw [Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨-, k2, k3⟩ := key i hi.1 hi.2
  rw [← mul_add, ← Nat.cast_add]
  exact mul_le_mul k2 (Nat.cast_le.2 k3) (Nat.cast_nonneg _) (h0 _ _)

/-- A try at `m` is paid once: `h` of the parent is added. -/
private lemma paid_try {h : ℕ → (ℕ → TCell G) → ℝ} (h0 : ∀ i T, 0 ≤ h i T) {m m' : ℕ}
    {T T' : ℕ → TCell G} (h2 : 2 ≤ m) (hp : Present T m) (hm : m ≤ m')
    (key : ∀ i < m, Present T i → Present T' i ∧ h i T ≤ h i T' ∧
      tries m T i + (if i = m / 2 then 1 else 0) ≤ tries m' T' i) :
    paid h m T + h (m / 2) T ≤ paid h m' T' := by
  have := paid_le h0 hm (fun i => if i = m / 2 then 1 else 0) key
  have mem : m / 2 ∈ (Finset.range m).filter (Present T) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, (parent_of_present h2 hp).1⟩
  simpa [mem] using this

private lemma ite_and_le {a b c d : Prop} [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (h : a → b → c ∧ d) : (if a ∧ b then 1 else 0 : ℕ) ≤ if c ∧ d then 1 else 0 := by
  split_ifs with u v
  · rfl
  · exact absurd (h u.1 u.2) v
  · exact Nat.zero_le _
  · rfl

omit [DecidableEq G] in
/-- A number which is passed. -/
private lemma paid_skip {h : ℕ → (ℕ → TCell G) → ℝ} (h0 : ∀ i T, 0 ≤ h i T)
    (mono : ∀ i m (T T' : ℕ → TCell G), i < m → Good H E m T → SameBelow m T T' → h i T ≤ h i T')
    (hG : Good H E m T) : paid h m T ≤ paid h (m + 1) T := by
  have := paid_le h0 (m := m) (m' := m + 1) (T := T) (T' := T) (by omega) (fun _ => 0)
    fun i hi hpi => ⟨hpi, mono i m T T hi hG fun _ _ => ⟨Iff.rfl, rfl, rfl, rfl⟩, by
      unfold tries
      rw [add_zero]
      exact add_le_add (add_le_add le_rfl (ite_and_le fun a b => ⟨by omega, b⟩))
        (ite_and_le fun a b => ⟨by omega, b⟩)⟩
  simpa using this

/-- A deferred jump. -/
private lemma paid_drop {h : ℕ → (ℕ → TCell G) → ℝ} (h0 : ∀ i T, 0 ≤ h i T)
    (mono : ∀ i m (T T' : ℕ → TCell G), i < m → Good H E m T → SameBelow m T T' → h i T ≤ h i T')
    (hG : Good H E m T) (h2 : 2 ≤ m) (hp : Present T m) :
    paid h m T + h (m / 2) T ≤ paid h m (dropKid T m) := by
  refine paid_try h0 h2 hp le_rfl fun i hi hpi => ?_
  have pr : ∀ j < m, (Present (dropKid T m) j ↔ Present T j) := fun j hj =>
    present_dropKid h2 hp hj
  refine ⟨(pr i hi).2 hpi, mono i m T _ hi hG fun j hj =>
    ⟨(pr j hj).symm, (dropKid_same T m j).1.symm, (dropKid_same T m j).2.1.symm,
      (dropKid_same T m j).2.2.symm⟩, ?_⟩
  have c : ∀ j, (if j < m ∧ Present T j then 1 else 0 : ℕ)
      ≤ if j < m ∧ Present (dropKid T m) j then 1 else 0 := fun j =>
    ite_and_le fun a b => ⟨a, (pr j a).2 b⟩
  have c0 := c (2 * i)
  have c1 := c (2 * i + 1)
  unfold tries
  rcases eq_or_ne i (m / 2) with e | e
  · rw [ite_eq_left e]
    subst e
    rw [kids_dropKid h2 hp]
    have := (parent_of_present h2 hp).2
    have := (T (m / 2)).kids.isLt
    omega
  · rw [ite_eq_right e, show dropKid T m i = T i from Function.update_of_ne e _ _]
    omega

/-- An accepted jump. -/
private lemma paid_acc {h : ℕ → (ℕ → TCell G) → ℝ} (h0 : ∀ i T, 0 ≤ h i T)
    (mono : ∀ i m (T T' : ℕ → TCell G), i < m → Good H E m T → SameBelow m T T' → h i T ≤ h i T')
    (hG : Good H E m T) (h2 : 2 ≤ m) (hp : Present T m) (c : TCell G) :
    paid h m T + h (m / 2) T ≤ paid h (m + 1) (Function.update T m c) := by
  refine paid_try h0 h2 hp (by omega) fun i hi hpi => ?_
  set T' := Function.update T m c with hT'
  have pr : ∀ j ≤ m, (Present T' j ↔ Present T j) := fun j hj => present_update T _ (by omega)
  have ce : ∀ j < m, T' j = T j := fun j hj => Function.update_of_ne hj.ne _ _
  refine ⟨(pr i hi.le).2 hpi, mono i m T _ hi hG fun j hj =>
    ⟨(pr j hj.le).symm, by rw [ce j hj], by rw [ce j hj], by rw [ce j hj]⟩, ?_⟩
  have mono' : ∀ j, (if j < m ∧ Present T j then 1 else 0 : ℕ)
      ≤ if j < m + 1 ∧ Present T' j then 1 else 0 := fun j =>
    ite_and_le fun a b => ⟨by omega, (pr j a.le).2 b⟩
  have new : ∀ j, j = m → (if j < m ∧ Present T j then 1 else 0 : ℕ) + 1
      ≤ if j < m + 1 ∧ Present T' j then 1 else 0 := by
    rintro j rfl
    rw [ite_eq_right (fun u => lt_irrefl j u.1), ite_eq_left ⟨Nat.lt_succ_self j, (pr j le_rfl).2 hp⟩]
  unfold tries
  rw [ce i hi]
  rcases eq_or_ne i (m / 2) with e | e
  · rw [ite_eq_left e]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · have c0 := new (2 * i) (by omega)
      have c1 := mono' (2 * i + 1)
      omega
    · have c0 := mono' (2 * i)
      have c1 := new (2 * i + 1) (by omega)
      omega
  · rw [ite_eq_right e]
    have c0 := mono' (2 * i)
    have c1 := mono' (2 * i + 1)
    omega

/-! ## Averages with a constant in hand -/

private lemma emit_shift_le {s p c : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (a : Bool) {g g' : Bool → Fin 3 → ℝ} (h : ∀ b k, c + g b k ≤ g' b k) :
    c + emitSum s p a g ≤ emitSum s p a g' := by
  have := emitSum_nonneg hs hp a (g := fun b k => g' b k - g b k - c) fun b k => by
    linarith [h b k]
  rw [emitSum_sub s p a (fun b k => g' b k - g b k) fun _ _ => c, emitSum_sub,
    emitSum_const] at this
  linarith

private lemma acc_shift_le {s r p c : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {g g' : (ℕ → TCell G) → ℝ} {x : G}
    (h : ∀ (b new : Bool) (k : Fin 3),
      (new = true ↔ lastBitBack H T m (posOf T (m / 2) + x) = none) →
        c + g (Function.update T m ⟨x, b, new, k⟩) ≤ g' (Function.update T m ⟨x, b, new, k⟩)) :
    c + acc s r p H g T m x ≤ acc s r p H g' T m x := by
  unfold acc
  generalize lastBitBack H T m (posOf T (m / 2) + x) = o at h ⊢
  cases o with
  | some a => exact emit_shift_le hs hp a fun b k => h b false k (by simp)
  | none =>
    have h1 := mul_le_mul_of_nonneg_left
      (emit_shift_le (c := c) hs hp true fun b k => h b true k (by simp)) hr.1
    have h2 := mul_le_mul_of_nonneg_left
      (emit_shift_le (c := c) hs hp false fun b k => h b true k (by simp)) (sub_nonneg.2 hr.2)
    simp only [oldSum]
    linarith

/-! ## The count along the forest -/

open scoped Classical
variable [Fintype G] {P : G → ℝ} {s r p : ℝ} {pay : ℕ → (ℕ → TCell G) → G → ℝ}
  {h : ℕ → (ℕ → TCell G) → ℝ}

private lemma deliver_count (hP : ∀ x, 0 ≤ P x) (hsum : ∑ x, P x = 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (h0 : ∀ i T, 0 ≤ h i T)
    (mono : ∀ i m (T T' : ℕ → TCell G), i < m → Good H E m T → SameBelow m T T' → h i T ≤ h i T')
    (bound : ∀ m (T : ℕ → TCell G), 2 ≤ m → Good H E m T → Present T m →
      ∑ x : G, P x * (if Blocked H E T m (posOf T (m / 2) + x) then pay m T x else 0)
        ≤ h (m / 2) T)
    (h2 : 2 ≤ m) {f f' : (ℕ → TCell G) → ℝ}
    (hf : ∀ T, Good H E (m + 1) T → paid h (m + 1) T + f T ≤ f' T) (k : ℕ) (T : ℕ → TCell G)
    (hG : Good H E m T) (hk : ((T (m / 2)).kids : ℕ) ≤ k + m % 2) :
    paid h m T + deliver P s r p H E (pay m) m f k T
      ≤ deliver P s r p H E (fun _ _ => 0) m f' k T := by
  have skip : ∀ T : ℕ → TCell G, Good H E m T → ¬ Present T m → paid h m T + f T ≤ f' T :=
    fun T hG hpr => le_trans (add_le_add (paid_skip h0 mono hG) le_rfl) (hf T (good_skip hG hpr))
  induction k generalizing T with
  | zero =>
    refine skip T hG fun hpr => ?_
    have := (parent_of_present h2 hpr).2
    omega
  | succ k ih =>
    simp only [deliver]
    split_ifs with hpr
    swap
    · exact skip T hG hpr
    set c := paid h m T + h (m / 2) T with hc
    have each : ∀ x, P x * c + P x * (if Blocked H E T m (posOf T (m / 2) + x)
          then pay m T x + deliver P s r p H E (pay m) m f k (dropKid T m)
          else acc s r p H f T m x)
        ≤ P x * (if Blocked H E T m (posOf T (m / 2) + x)
          then 0 + deliver P s r p H E (fun _ _ => 0) m f' k (dropKid T m)
          else acc s r p H f' T m x)
          + P x * (if Blocked H E T m (posOf T (m / 2) + x) then pay m T x else 0) := by
      intro x
      rw [← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hP x)
      split_ifs with hb
      · have hk' : ((dropKid T m (m / 2)).kids : ℕ) ≤ k + m % 2 := by
          rw [kids_dropKid h2 hpr]
          omega
        have h1 := ih (dropKid T m) (good_drop hG h2 hpr) hk'
        have h3 := paid_drop h0 mono hG h2 hpr
        linarith
      · rw [add_zero]
        refine acc_shift_le hs hr hp fun b new k' hn => ?_
        have h1 := hf _ (good_accept hG h2 hpr hb (b := b) (k := k')
          (hn.trans (lastBitBack_eq_none_iff hb)))
        have h3 := paid_acc h0 mono hG h2 hpr ⟨x, b, new, k'⟩
        linarith
    have total := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => each x
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul] at total
    have := bound m T h2 hG hpr
    linarith

private lemma forest_count (hP : ∀ x, 0 ≤ P x) (hsum : ∑ x, P x = 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (h0 : ∀ i T, 0 ≤ h i T)
    (mono : ∀ i m (T T' : ℕ → TCell G), i < m → Good H E m T → SameBelow m T T' → h i T ≤ h i T')
    (bound : ∀ m (T : ℕ → TCell G), 2 ≤ m → Good H E m T → Present T m →
      ∑ x : G, P x * (if Blocked H E T m (posOf T (m / 2) + x) then pay m T x else 0)
        ≤ h (m / 2) T)
    (n m : ℕ) (h2 : 2 ≤ m) (T : ℕ → TCell G) (hG : Good H E m T) :
    paid h m T + forest P s r p H E pay (List.range' m n) (fun _ => 0) T
      ≤ forest P s r p H E (fun _ _ _ => 0) (List.range' m n) (paid h (m + n)) T := by
  induction n generalizing m T with
  | zero => exact (add_zero _).le
  | succ n ih =>
    simp only [List.range'_succ, forest]
    refine deliver_count hP hsum hs hr hp h0 mono bound h2
      (fun T hT => ?_) 2 T hG ?_
    · have := ih (m + 1) (by omega) T hT
      rwa [show m + 1 + n = m + (n + 1) by omega] at this
    · have := (T (m / 2)).kids.isLt
      omega

theorem TryCountPiece_holds : TryCountPiece := by
  intro G _ _ _ P ε Cw s r p H E hP hq _ h0E pay h _ h0 mono bound
  have hN : 2 ≤ numBound H (Fintype.card G) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (Nat.le_add_left 2 _))
  refine le_trans (b := treeMean P s r p H E (fun _ _ _ => 0)
    (paid h (numBound H (Fintype.card G)))) ?_
    (treeMean_mono h0E hP.1 hq.1 hq.2.1 hq.2.2 (fun _ _ _ _ _ _ _ => le_rfl) fun T _ => ?_)
  · have root : ∀ (b : Bool) (k : Fin 3),
        forest P s r p H E pay (List.range' 2 (numBound H (Fintype.card G) - 2))
            (fun _ => 0) (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩)
          ≤ forest P s r p H E (fun _ _ _ => 0)
            (List.range' 2 (numBound H (Fintype.card G) - 2))
            (paid h (numBound H (Fintype.card G)))
            (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩) := by
      intro b k
      have := forest_count hP.1 hP.2.2.2.1 hq.1 hq.2.1 hq.2.2 h0 mono bound
        (numBound H (Fintype.card G) - 2) 2 le_rfl _ (good_root (H := H) h0E b k)
      rw [Nat.add_sub_cancel' hN] at this
      refine le_trans (le_add_of_nonneg_left ?_) this
      exact Finset.sum_nonneg fun i _ => mul_nonneg (h0 _ _) (Nat.cast_nonneg _)
    have both : ∀ a : Bool, _ := fun a => emit_shift_le (c := 0) hq.1 hq.2.2 a fun b k =>
      (zero_add _).trans_le (root b k)
    simp only [zero_add] at both
    exact add_le_add (mul_le_mul_of_nonneg_left (both true) hq.2.1.1)
      (mul_le_mul_of_nonneg_left (both false) (sub_nonneg.2 hq.2.1.2))
  · unfold paid
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_filter] at hi
    rw [mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast tries_le hi.2) (h0 _ _)

end ArwLongrange.Forest
