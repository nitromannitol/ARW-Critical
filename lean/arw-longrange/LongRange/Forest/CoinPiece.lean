/-
Coincidences at tree distance in `(H, D]` are rare. A potential follows each pair of paths below a
common ancestor `w`: the steps which are already read are fixed, the others are fresh, so their
signed sum vanishes with a probability given by a convolution power. One number of the forest does
not raise the potential in the mean, and pays the coincidence out of it.
-/
import LongRange.Forest.CoinTools
import LongRange.Forest.VDist

namespace ArwLongrange.Forest

namespace Coin

open ArwLongrange

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {P : G → ℝ}

/-! ## Pairs of paths below a common ancestor -/

/-- The vertices on the way from `i` up to, not including, `w`. -/
def way (w i : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log2 i - Nat.log2 w)).image fun a => i / 2 ^ a

/-- `w` is on the way from the root to `i`. -/
def Below (w i : ℕ) : Prop := Nat.log2 w ≤ Nat.log2 i ∧ i / 2 ^ (Nat.log2 i - Nat.log2 w) = w

instance (w i : ℕ) : Decidable (Below w i) := by
  unfold Below
  infer_instance

lemma way_inj (w i : ℕ) :
    Set.InjOn (fun a => i / 2 ^ a) (Finset.range (Nat.log2 i - Nat.log2 w) : Set ℕ) := by
  intro a ha b hb h
  have h1 := congrArg Nat.log2 h
  simp only [log2_div_pow] at h1
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  omega

lemma card_way (w i : ℕ) : (way w i).card = Nat.log2 i - Nat.log2 w := by
  rw [way, Finset.card_image_of_injOn (way_inj w i), Finset.card_range]

lemma mem_way_bounds {w i j : ℕ} (h : j ∈ way w i) : w < j ∧ j ≤ i := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
  refine ⟨?_, Nat.div_le_self _ _⟩
  by_contra hc
  have h1 : Nat.log2 (i / 2 ^ a) ≤ Nat.log2 w := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two (n := w)]
    exact Nat.log_mono_right (not_lt.1 hc)
  rw [log2_div_pow] at h1
  have := Finset.mem_range.1 ha
  omega

lemma present_div {T : ℕ → TCell G} {i a : ℕ} (h : Present T i) (ha : a ≤ Nat.log2 i) :
    Present T (i / 2 ^ a) := by
  have _ := ‹AddCommGroup G›
  have _ := ‹DecidableEq G›
  have _ := ‹Fintype G›
  have h1 := h.1
  refine ⟨(Nat.one_le_div_iff (Nat.two_pow_pos a)).2 ?_, fun k hk => ?_⟩
  · exact (Nat.pow_le_pow_right two_pos ha).trans (Nat.log2_self_le (by omega))
  · rw [log2_div_pow] at hk
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.div_div_eq_div_mul, ← pow_add, ← add_assoc]
    exact h.2 (a + k) (by omega)

lemma present_way {T : ℕ → TCell G} {w i j : ℕ} (h : Present T i) (hj : j ∈ way w i) :
    Present T j := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
  exact present_div h (by have := Finset.mem_range.1 ha; omega)

lemma posOf_way {w i : ℕ} (T : ℕ → TCell G) (h : Below w i) :
    posOf T i = posOf T w + ∑ j ∈ way w i, (T j).step := by
  have _ := ‹DecidableEq G›
  have _ := ‹Fintype G›
  obtain ⟨hl, hw⟩ := h
  rw [way, Finset.sum_image (way_inj w i), add_comm]
  unfold posOf
  conv_lhs => rw [show Nat.log2 i = (Nat.log2 i - Nat.log2 w) + Nat.log2 w by omega,
    Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_add, ← Nat.div_div_eq_div_mul, hw]

/-- Two earlier and later vertices below `w`, whose ways from `w` are disjoint and have a total
length in `(H, D]`. -/
def Pair (H D w : ℕ) (q : ℕ × ℕ) : Prop :=
  1 ≤ q.1 ∧ q.1 < q.2 ∧ Below w q.1 ∧ Below w q.2 ∧ Disjoint (way w q.1) (way w q.2) ∧
    H < (way w q.1).card + (way w q.2).card ∧ (way w q.1).card + (way w q.2).card ≤ D

instance (H D w : ℕ) : DecidablePred (Pair H D w) := fun q => by
  unfold Pair
  infer_instance

def pairs (H D N w : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N ×ˢ Finset.range N).filter (Pair H D w)

def path (w : ℕ) (q : ℕ × ℕ) : Finset ℕ := way w q.1 ∪ way w q.2

/-- The step of `j` with the sign which it has in the difference of the two sites. -/
def sg (w : ℕ) (q : ℕ × ℕ) (j : ℕ) (y : G) : G := if j ∈ way w q.1 then y else -y

def known (t : ℕ) (T : ℕ → TCell G) (w : ℕ) (q : ℕ × ℕ) : G :=
  ∑ j ∈ (path w q).filter (· < t), sg w q j (T j).step

/-- The number of steps of the pair which are not read before number `t`. -/
def fresh (t w : ℕ) (q : ℕ × ℕ) : ℕ := ((path w q).filter (t ≤ ·)).card

noncomputable def weight (P : G → ℝ) (t : ℕ) (T : ℕ → TCell G) (w : ℕ) (q : ℕ × ℕ) : ℝ :=
  if ∀ j ∈ (path w q).filter (· < t), Present T j
    then 2 ^ fresh t w q * convPow P (fresh t w q) (known t T w q) else 0

/-- The potential before number `t`. -/
noncomputable def potl (P : G → ℝ) (H D N : ℕ) (c : ℝ) (t : ℕ) (T : ℕ → TCell G) : ℝ :=
  ∑ w ∈ (Finset.range t).filter (Present T),
    ((∑ q ∈ (pairs H D N w).filter (fun q => t ≤ q.2), weight P t T w q) - c)

/-! ## Convolution powers on a finite group -/

lemma conv_succ (n : ℕ) (x : G) : convPow P (n + 1) x = ∑ y, P y * convPow P n (x - y) := by
  show ∑' y : G, P y * convPow P n (x - y) = _
  rw [tsum_fintype]

lemma conv_nonneg (hP : ∀ x, 0 ≤ P x) : ∀ (n : ℕ) (x : G), 0 ≤ convPow P n x := by
  intro n
  induction n with
  | zero =>
    intro x
    change (0 : ℝ) ≤ if x = 0 then 1 else 0
    split_ifs <;> norm_num
  | succ n ih =>
    intro x
    rw [conv_succ]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hP y) (ih _)

lemma conv_one (x : G) : convPow P 1 x = P x := by
  have h0 : ∀ y : G, convPow P 0 (x - y) = if x = y then 1 else 0 := fun y => by
    change (if x - y = 0 then (1 : ℝ) else 0) = _
    simp only [sub_eq_zero]
  rw [conv_succ]
  simp only [h0, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma sum_conv_sg (hsym : ∀ x, P (-x) = P x) (n w j : ℕ) (q : ℕ × ℕ) (z : G) :
    ∑ x, P x * convPow P n (z + sg w q j x) = convPow P (n + 1) z := by
  rw [conv_succ]
  unfold sg
  split_ifs
  · refine Fintype.sum_equiv (Equiv.neg G) _ _ fun x => ?_
    rw [Equiv.neg_apply, hsym, sub_neg_eq_add]
  · exact Finset.sum_congr rfl fun x _ => by rw [← sub_eq_add_neg]

lemma weight_nonneg (hP : ∀ x, 0 ≤ P x) (t : ℕ) (T : ℕ → TCell G) (w : ℕ) (q : ℕ × ℕ) :
    0 ≤ weight P t T w q := by
  unfold weight
  split_ifs
  · exact mul_nonneg (pow_nonneg zero_le_two _) (conv_nonneg hP _ _)
  · exact le_rfl

/-! ## Nothing of the pair is read yet -/

lemma card_pairs (H D N w : ℕ) : (pairs H D N w).card ≤ (2 ^ (D + 1)) ^ 2 := by
  have hsub : pairs H D N w ⊆ desc w D ×ˢ desc w D := by
    intro q hq
    obtain ⟨-, h1, h2, h3, h4, -, -, h7⟩ := Finset.mem_filter.1 hq
    rw [card_way, card_way] at h7
    exact Finset.mem_product.2 ⟨mem_desc h3.2 (by omega), mem_desc h4.2 (by omega)⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_product] at h
  have := card_desc w D
  rw [sq]
  exact h.trans (Nat.mul_le_mul (by omega) (by omega))

lemma start_le {ε Cw : ℝ} {D : ℕ} (hOK : StepOK P ε Cw D) {H N t w : ℕ} (htw : t ≤ w + 1)
    (T : ℕ → TCell G) (S : Finset (ℕ × ℕ)) (hS : S ⊆ pairs H D N w) :
    ∑ q ∈ S, weight P t T w q ≤ (2 ^ (D + 1)) ^ 2 * (2 ^ D * |Cw|) * ε ^ (H + 1) := by
  obtain ⟨hP, hP0, -, -, h2ε, hε1, hconv⟩ := hOK
  have hε : 0 ≤ ε := by
    have := h2ε 0
    rw [hP0] at this
    linarith
  have hB : 0 ≤ 2 ^ D * |Cw| * ε ^ (H + 1) := by positivity
  have hone : ∀ q ∈ S, weight P t T w q ≤ 2 ^ D * |Cw| * ε ^ (H + 1) := by
    intro q hq
    obtain ⟨-, -, -, -, -, hdis, hH, hD⟩ := Finset.mem_filter.1 (hS hq)
    have hgt : ∀ j ∈ path w q, t ≤ j := by
      intro j hj
      rcases Finset.mem_union.1 hj with h | h <;> have := (mem_way_bounds h).1 <;> omega
    have e1 : (path w q).filter (· < t) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun j hj => not_lt.2 (hgt j hj)
    have e2 : fresh t w q = (way w q.1).card + (way w q.2).card := by
      rw [fresh, Finset.filter_true_of_mem hgt, path, Finset.card_union_of_disjoint hdis]
    have e3 : known t T w q = 0 := by rw [known, e1, Finset.sum_empty]
    unfold weight
    rw [e1, e3, ite_eq_left (by simp), e2]
    set l := (way w q.1).card + (way w q.2).card with hl
    have h1 := hconv l (by omega) hD 0
    have h2 : ε ^ l ≤ ε ^ (H + 1) := pow_le_pow_of_le_one hε hε1 (by omega)
    have h3 : convPow P l 0 ≤ |Cw| * ε ^ (H + 1) :=
      h1.trans (mul_le_mul (le_abs_self _) h2 (pow_nonneg hε _) (abs_nonneg _))
    have h4 : (2 : ℝ) ^ l ≤ 2 ^ D := pow_le_pow_right₀ one_le_two hD
    rw [mul_assoc]
    exact mul_le_mul h4 h3 (conv_nonneg hP _ _) (by positivity)
  refine (Finset.sum_le_card_nsmul S _ _ hone).trans ?_
  rw [nsmul_eq_mul]
  have hc : (S.card : ℝ) ≤ (2 ^ (D + 1)) ^ 2 := by
    exact_mod_cast (Finset.card_le_card hS).trans (card_pairs H D N w)
  refine (mul_le_mul_of_nonneg_right hc hB).trans (le_of_eq ?_)
  ring

/-! ## One step of the potential -/

lemma weight_old {t w : ℕ} {q : ℕ × ℕ} {T₀ T : ℕ → TCell G} (h : Agree t T₀ T)
    (ht : t ∉ path w q) : weight P (t + 1) T w q = weight P t T₀ w q := by
  have _ := ‹Fintype G›
  have e1 : (path w q).filter (· < t + 1) = (path w q).filter (· < t) := by
    refine Finset.filter_congr fun j hj => ?_
    have : j ≠ t := fun e => ht (e ▸ hj)
    omega
  have e2 : fresh (t + 1) w q = fresh t w q := by
    refine congrArg Finset.card (Finset.filter_congr fun j hj => ?_)
    have : j ≠ t := fun e => ht (e ▸ hj)
    omega
  have e3 : known (t + 1) T w q = known t T₀ w q := by
    rw [known, known, e1]
    exact Finset.sum_congr rfl fun j hj => by rw [(h j (Finset.mem_filter.1 hj).2).1]
  have e4 : (∀ j ∈ (path w q).filter (· < t), Present T j)
      ↔ ∀ j ∈ (path w q).filter (· < t), Present T₀ j :=
    forall₂_congr fun j hj => (h j (Finset.mem_filter.1 hj).2).2
  unfold weight
  rw [e1, e2, e3]
  simp only [e4]

lemma fresh_new {t w : ℕ} {q : ℕ × ℕ} (ht : t ∈ path w q) :
    fresh t w q = fresh (t + 1) w q + 1 := by
  have e : (path w q).filter (t ≤ ·) = insert t ((path w q).filter (t + 1 ≤ ·)) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨hj, h⟩
      by_cases e : j = t
      · exact Or.inl e
      · exact Or.inr ⟨hj, by omega⟩
    · rintro (rfl | ⟨hj, h⟩)
      · exact ⟨ht, le_rfl⟩
      · exact ⟨hj, by omega⟩
  rw [fresh, fresh, e, Finset.card_insert_of_notMem (by simp)]

lemma weight_new {t w : ℕ} {q : ℕ × ℕ} {T₀ T : ℕ → TCell G} (h : Agree t T₀ T)
    (ht : t ∈ path w q) :
    weight P (t + 1) T w q = if Present T t then
      (if ∀ j ∈ (path w q).filter (· < t), Present T₀ j then
        2 ^ fresh (t + 1) w q
          * convPow P (fresh (t + 1) w q) (known t T₀ w q + sg w q t (T t).step) else 0)
      else 0 := by
  have _ := ‹Fintype G›
  have e1 : (path w q).filter (· < t + 1) = insert t ((path w q).filter (· < t)) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨hj, hlt⟩
      by_cases e : j = t
      · exact Or.inl e
      · exact Or.inr ⟨hj, by omega⟩
    · rintro (rfl | ⟨hj, hlt⟩)
      · exact ⟨ht, by omega⟩
      · exact ⟨hj, by omega⟩
  have hnm : t ∉ (path w q).filter (· < t) := by simp
  have e3 : known (t + 1) T w q = known t T₀ w q + sg w q t (T t).step := by
    rw [known, known, e1, Finset.sum_insert hnm, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [(h j (Finset.mem_filter.1 hj).2).1]
  have e4 : (∀ j ∈ (path w q).filter (· < t), Present T j)
      ↔ ∀ j ∈ (path w q).filter (· < t), Present T₀ j :=
    forall₂_congr fun j hj => (h j (Finset.mem_filter.1 hj).2).2
  unfold weight
  rw [e1, e3]
  simp only [Finset.forall_mem_insert, e4, ite_and]

/-- The pairs whose later vertex is the current one: the step which is about to be read must be the
difference of the two sites. -/
lemma pay_pair (hP : ∀ x, 0 ≤ P x) {t w u : ℕ} (ht : 2 ≤ t) (hu : u < t) (hb : Below w u)
    (hbt : Below w t) (hdis : Disjoint (way w u) (way w t)) (T : ℕ → TCell G) :
    2 * ∑ x, P x * (if Present T u ∧ Present T (t / 2) ∧ posOf T u = posOf T (t / 2) + x
        then 1 else 0) ≤ weight P t T w (u, t) := by
  by_cases hpr : Present T u ∧ Present T (t / 2)
  swap
  · have h0 : ∀ x : G, P x * (if Present T u ∧ Present T (t / 2)
        ∧ posOf T u = posOf T (t / 2) + x then (1 : ℝ) else 0) = 0 := fun x => by
      rw [ite_eq_right (fun h => hpr ⟨h.1, h.2.1⟩), mul_zero]
    rw [Finset.sum_congr rfl fun x _ => h0 x, Finset.sum_const_zero, mul_zero]
    exact weight_nonneg hP _ _ _ _
  set z := posOf T u - posOf T (t / 2) with hz
  have hsum : ∑ x, P x * (if Present T u ∧ Present T (t / 2) ∧ posOf T u = posOf T (t / 2) + x
      then (1 : ℝ) else 0) = P z := by
    have e : ∀ x : G, (Present T u ∧ Present T (t / 2) ∧ posOf T u = posOf T (t / 2) + x)
        ↔ z = x := fun x => by
      rw [hz, sub_eq_iff_eq_add']
      exact ⟨fun h => h.2.2, fun h => ⟨hpr.1, hpr.2, h⟩⟩
    simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hwu : w ≤ u := by
    rw [← hb.2]
    exact Nat.div_le_self _ _
  have hlog : Nat.log2 w < Nat.log2 t := by
    refine lt_of_le_of_ne hbt.1 fun e => ?_
    have h := hbt.2
    rw [e, Nat.sub_self, pow_zero, Nat.div_one] at h
    omega
  have htm : t ∈ way w t :=
    Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩
  have htu : t ∉ way w u := fun h => by
    have := (mem_way_bounds h).2
    omega
  have eJ : (path w (u, t)).filter (· < t) = way w u ∪ (way w t).erase t := by
    ext j
    simp only [path, Finset.mem_filter, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨h | h, hlt⟩
      · exact Or.inl h
      · exact Or.inr ⟨hlt.ne, h⟩
    · rintro (h | ⟨hne, h⟩)
      · exact ⟨Or.inl h, lt_of_le_of_lt (mem_way_bounds h).2 hu⟩
      · exact ⟨Or.inr h, lt_of_le_of_ne (mem_way_bounds h).2 hne⟩
  have eK : (path w (u, t)).filter (t ≤ ·) = {t} := by
    ext j
    simp only [path, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, hle⟩
      · have := (mem_way_bounds h).2
        omega
      · have := (mem_way_bounds h).2
        omega
    · rintro rfl
      exact ⟨Or.inr htm, le_rfl⟩
  have hJ : ∀ j ∈ (path w (u, t)).filter (· < t), Present T j := by
    intro j hj
    rw [eJ, Finset.mem_union, Finset.mem_erase] at hj
    rcases hj with h | ⟨hne, h⟩
    · exact present_way hpr.1 h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun e => hne ?_
      rw [e, pow_zero, Nat.div_one]
    have := Finset.mem_range.1 ha
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    refine present_div hpr.2 ?_
    have e := log2_div_pow t 1
    rw [pow_one] at e
    omega
  have hknown : known t T w (u, t) = z := by
    have hd2 : Disjoint (way w u) ((way w t).erase t) :=
      hdis.mono_right (Finset.erase_subset _ _)
    have h1 : ∑ j ∈ way w u, sg w (u, t) j (T j).step = ∑ j ∈ way w u, (T j).step :=
      Finset.sum_congr rfl fun j hj => ite_eq_left hj
    have h2 : ∑ j ∈ (way w t).erase t, sg w (u, t) j (T j).step
        = -∑ j ∈ (way w t).erase t, (T j).step := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj =>
        ite_eq_right (Finset.disjoint_right.1 hd2 hj)
    have h3 : posOf T t = posOf T (t / 2) + (T t).step := by
      have h := TreeVisits.posOf_child T (v := t / 2) (c := t % 2) (by omega)
        (Nat.mod_lt _ two_pos)
      rwa [Nat.div_add_mod] at h
    have h4 := posOf_way T hbt
    rw [← Finset.add_sum_erase _ _ htm, h3] at h4
    have h5 := posOf_way T hb
    have h6 : ∑ j ∈ (way w t).erase t, (T j).step = posOf T (t / 2) - posOf T w := by
      rw [eq_sub_iff_add_eq]
      refine add_right_cancel (b := (T t).step) ?_
      rw [h4]
      abel
    rw [known, eJ, Finset.sum_union hd2, h1, h2, h6, hz, h5]
    abel
  have hf : fresh t w (u, t) = 1 := by rw [fresh, eK, Finset.card_singleton]
  unfold weight
  rw [ite_eq_left hJ, hf, hknown, conv_one, pow_one, hsum]

/-- A pair which goes through the current number keeps its weight in the mean. -/
lemma new_pair (hsym : ∀ x, P (-x) = P x) {t w : ℕ} {q : ℕ × ℕ} (ht : t ∈ path w q)
    (T : ℕ → TCell G) :
    2 * ∑ x, P x * (if ∀ j ∈ (path w q).filter (· < t), Present T j then
        2 ^ fresh (t + 1) w q
          * convPow P (fresh (t + 1) w q) (known t T w q + sg w q t x) else 0)
      = weight P t T w q := by
  unfold weight
  rw [fresh_new ht]
  split_ifs
  · rw [Finset.sum_congr rfl fun x _ => mul_left_comm (P x) _ _, ← Finset.mul_sum,
      sum_conv_sg hsym, pow_succ']
    ring
  · simp

lemma step_le {ε Cw s r p : ℝ} {H D N : ℕ} {E : Finset G} (hOK : StepOK P ε Cw D)
    (hpr : Probs s r p) {t : ℕ} (ht : 2 ≤ t) (htN : t < N) (T₀ : ℕ → TCell G) :
    deliver P s r p H E (coinPay H D t) t
        (potl P H D N ((2 ^ (D + 1)) ^ 2 * (2 ^ D * |Cw|) * ε ^ (H + 1)) (t + 1)) 2 T₀
      ≤ potl P H D N ((2 ^ (D + 1)) ^ 2 * (2 ^ D * |Cw|) * ε ^ (H + 1)) t T₀ := by
  set c := (2 ^ (D + 1)) ^ 2 * (2 ^ D * |Cw|) * ε ^ (H + 1) with hc
  have hOK' := hOK
  obtain ⟨hP, -, hsym, hP1, -, -, -⟩ := hOK'
  set W := (Finset.range t).filter (Present T₀) with hW
  set π : G → ℝ := fun x => ∑ w ∈ W, ∑ q ∈ (pairs H D N w).filter (fun q => q.2 = t),
    if Present T₀ q.1 ∧ Present T₀ (t / 2) ∧ posOf T₀ q.1 = posOf T₀ (t / 2) + x
      then 1 else 0 with hπdef
  set term : ℕ → ℕ × ℕ → G → ℝ := fun w q x =>
    if ∀ j ∈ (path w q).filter (· < t), Present T₀ j then
      2 ^ fresh (t + 1) w q
        * convPow P (fresh (t + 1) w q) (known t T₀ w q + sg w q t x) else 0 with hterm
  set S1 : ℕ → Finset (ℕ × ℕ) := fun w =>
    ((pairs H D N w).filter (fun q => t < q.2)).filter (fun q => t ∈ path w q) with hS1
  set S0 : ℕ → Finset (ℕ × ℕ) := fun w =>
    ((pairs H D N w).filter (fun q => t < q.2)).filter (fun q => t ∉ path w q) with hS0
  set f : G → ℝ := fun x => ∑ w ∈ W, ∑ q ∈ S1 w, term w q x with hfdef
  set C₀ := ∑ w ∈ W, ((∑ q ∈ S0 w, weight P t T₀ w q) - c) with hC0
  have hπ0 : ∀ x, 0 ≤ π x := fun x =>
    Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun q _ => by split_ifs <;> norm_num
  have hf0 : ∀ x, 0 ≤ f x := fun x =>
    Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun q _ => by
      simp only [hterm]
      split_ifs
      · exact mul_nonneg (pow_nonneg zero_le_two _) (conv_nonneg hP _ _)
      · exact le_rfl
  have hpay : ∀ T x, Agree t T₀ T → Present T t → coinPay H D t T x ≤ π x := by
    intro T x hT htp
    unfold coinPay
    split_ifs with h
    swap
    · exact hπ0 x
    obtain ⟨u, hu, hpu, hpos, hHv, hvD⟩ := h
    have hu1 : 1 ≤ u := hpu.1
    have ht1 : 1 ≤ t := by omega
    have hhalf : t / 2 < t := by omega
    have hpu0 : Present T₀ u := (hT u hu).2.1 hpu
    have hph : Present T₀ (t / 2) := (hT _ hhalf).2.1 (present_half ht htp).1
    have hpos0 : posOf T₀ u = posOf T₀ (t / 2) + x := by
      rw [← posOf_agree hT hu, ← posOf_agree hT hhalf]
      exact hpos
    obtain ⟨k1, k2, k3⟩ := (le_meet_iff (k := meet t u) ht1 hu1).1 le_rfl
    set k := meet t u with hk
    set w := anc u k with hw
    have hlw : Nat.log2 w = k := log2_anc k2
    have hbu : Below w u := ⟨by omega, by rw [hlw, hw]; rfl⟩
    have hbt : Below w t := ⟨by omega, by rw [hlw, ← k3]; rfl⟩
    have hdis : Disjoint (way w u) (way w t) := by
      refine Finset.disjoint_left.2 fun j hj hj' => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 hj'
      have ha' := Finset.mem_range.1 ha
      have hb' := Finset.mem_range.1 hb
      have hl := congrArg Nat.log2 hab
      rw [log2_div_pow, log2_div_pow] at hl
      have : Nat.log2 u - a ≤ meet t u := by
        refine (le_meet_iff ht1 hu1).2 ⟨by omega, by omega, ?_⟩
        unfold anc
        rw [show Nat.log2 t - (Nat.log2 u - a) = b by omega,
          show Nat.log2 u - (Nat.log2 u - a) = a by omega, hab]
      omega
    have hwu : w ≤ u := Nat.div_le_self _ _
    have hwW : w ∈ W := by
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
      exact present_div hpu0 (by omega)
    have hcard : (way w u).card + (way w t).card = vdist t u := by
      rw [card_way, card_way, hlw, vdist, ← hk]
      omega
    have hq : (u, t) ∈ (pairs H D N w).filter (fun q => q.2 = t) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 htN⟩, hu1, hu, hbu, hbt, hdis,
        ?_, ?_⟩, rfl⟩
      · dsimp only
        omega
      · dsimp only
        omega
    refine le_trans ?_ (Finset.single_le_sum (fun w _ => Finset.sum_nonneg fun q _ => by
      split_ifs <;> norm_num) hwW)
    refine le_trans ?_ (Finset.single_le_sum (fun q _ => by split_ifs <;> norm_num) hq)
    rw [ite_eq_left ⟨hpu0, hph, hpos0⟩]
  have hg : ∀ T, Agree t T₀ T → potl P H D N c (t + 1) T
      ≤ C₀ + if Present T t then f (T t).step else 0 := by
    intro T hT
    have eW : (Finset.range t).filter (Present T) = W :=
      Finset.filter_congr fun j hj => (hT j (Finset.mem_range.1 hj)).2
    have hle : potl P H D N c (t + 1) T ≤ ∑ w ∈ W,
        ((∑ q ∈ (pairs H D N w).filter (fun q => t + 1 ≤ q.2), weight P (t + 1) T w q) - c) := by
      unfold potl
      rw [Finset.range_add_one, Finset.filter_insert, eW]
      split_ifs
      swap
      · exact le_rfl
      rw [Finset.sum_insert (by simp [hW])]
      have := start_le hOK (N := N) (H := H) (w := t) (le_refl (t + 1)) T
        ((pairs H D N t).filter (fun q => t + 1 ≤ q.2)) (Finset.filter_subset _ _)
      linarith
    refine hle.trans (le_of_eq ?_)
    have hw : ∀ w ∈ W,
        (∑ q ∈ (pairs H D N w).filter (fun q => t + 1 ≤ q.2), weight P (t + 1) T w q) - c
          = ((∑ q ∈ S0 w, weight P t T₀ w q) - c)
            + (if Present T t then ∑ q ∈ S1 w, term w q (T t).step else 0) := by
      intro w _
      have e : (pairs H D N w).filter (fun q => t + 1 ≤ q.2)
          = (pairs H D N w).filter (fun q => t < q.2) :=
        Finset.filter_congr fun q _ => Nat.add_one_le_iff
      have h1 : ∑ q ∈ S1 w, weight P (t + 1) T w q
          = if Present T t then ∑ q ∈ S1 w, term w q (T t).step else 0 := by
        rw [Finset.sum_congr rfl fun q hq => weight_new hT (Finset.mem_filter.1 hq).2]
        split_ifs
        · rfl
        · exact Finset.sum_const_zero
      have h0 : ∑ q ∈ S0 w, weight P (t + 1) T w q = ∑ q ∈ S0 w, weight P t T₀ w q :=
        Finset.sum_congr rfl fun q hq => weight_old hT (Finset.mem_filter.1 hq).2
      rw [e, ← Finset.sum_filter_add_sum_filter_not _ (fun q => t ∈ path w q), ← h1, ← h0]
      simp only [hS0, hS1]
      ring
    rw [Finset.sum_congr rfl hw, Finset.sum_add_distrib]
    congr 1
    split_ifs
    · rfl
    · exact Finset.sum_const_zero
  have hkids : ((T₀ (t / 2)).kids : ℕ) ≤ 2 + t % 2 := by
    have := (T₀ (t / 2)).kids.isLt
    omega
  refine (deliver_le hP hP1 hpr.1 hpr.2.1 hpr.2.2 _ ht _ T₀ C₀ π f hπ0 hf0 hpay hg 2 T₀
    (agree_refl _ _) hkids).trans ?_
  have hA : 2 * ∑ x, P x * π x
      ≤ ∑ w ∈ W, ∑ q ∈ (pairs H D N w).filter (fun q => q.2 = t), weight P t T₀ w q := by
    have e : 2 * ∑ x, P x * π x = ∑ w ∈ W, ∑ q ∈ (pairs H D N w).filter (fun q => q.2 = t),
        2 * ∑ x, P x * (if Present T₀ q.1 ∧ Present T₀ (t / 2)
          ∧ posOf T₀ q.1 = posOf T₀ (t / 2) + x then 1 else 0) := by
      simp only [hπdef, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_comm
    rw [e]
    refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun q hq => ?_
    obtain ⟨hq, h2⟩ := Finset.mem_filter.1 hq
    obtain ⟨-, -, h3, h4, h5, h6, -, -⟩ := Finset.mem_filter.1 hq
    obtain ⟨u, v⟩ := q
    dsimp only at h2 h3 h4 h5 h6 ⊢
    subst v
    exact pay_pair hP ht h3 h4 h5 h6 T₀
  have hB : 2 * ∑ x, P x * f x = ∑ w ∈ W, ∑ q ∈ S1 w, weight P t T₀ w q := by
    have e : 2 * ∑ x, P x * f x = ∑ w ∈ W, ∑ q ∈ S1 w, 2 * ∑ x, P x * term w q x := by
      simp only [hfdef, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_comm
    rw [e]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun q hq =>
      new_pair hsym (Finset.mem_filter.1 hq).2 T₀
  have hV : potl P H D N c t T₀ = C₀
      + (∑ w ∈ W, ∑ q ∈ (pairs H D N w).filter (fun q => q.2 = t), weight P t T₀ w q)
      + ∑ w ∈ W, ∑ q ∈ S1 w, weight P t T₀ w q := by
    rw [hC0, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    unfold potl
    rw [← hW]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e1 : ((pairs H D N w).filter (fun q => t ≤ q.2)).filter (fun q => q.2 = t)
        = (pairs H D N w).filter (fun q => q.2 = t) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun q _ => by omega
    have e2 : ((pairs H D N w).filter (fun q => t ≤ q.2)).filter (fun q => ¬ q.2 = t)
        = (pairs H D N w).filter (fun q => t < q.2) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun q _ => by omega
    rw [← Finset.sum_filter_add_sum_filter_not ((pairs H D N w).filter (fun q => t ≤ q.2))
        (fun q => q.2 = t), e1, e2,
      ← Finset.sum_filter_add_sum_filter_not ((pairs H D N w).filter (fun q => t < q.2))
        (fun q => t ∈ path w q)]
    simp only [hS0, hS1]
    ring
  have hsplit : ∑ x, P x * (π x + f x) = ∑ x, P x * π x + ∑ x, P x * f x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => mul_add _ _ _
  rw [hV, hsplit, Nat.cast_two]
  linarith

end Coin

/-! ## The piece -/

open Coin in
theorem CoinPiece_holds : CoinPiece := by
  intro facts basic H D Cw hH
  refine ⟨(2 ^ (D + 1)) ^ 2 * (2 ^ D * |Cw|) * 2 ^ (2 * H + 1), by positivity, ?_⟩
  intro G _ _ _ P ε s r p E hOK hpr hE
  have hOK' := hOK
  obtain ⟨hP, hP0, hsym, hP1, h2ε, hε1, -⟩ := hOK'
  set N := numBound H (Fintype.card G) with hN
  have hN2 : 2 ≤ N := by
    rw [hN, numBound]
    exact Nat.le_self_pow (by omega) 2
  set c := (2 ^ (D + 1)) ^ 2 * (2 ^ D * |Cw|) * ε ^ (H + 1) with hc
  have hε : 0 ≤ ε := by
    have := h2ε 0
    rw [hP0] at this
    linarith
  have hc0 : 0 ≤ c := by positivity
  set count : (ℕ → TCell G) → ℝ := fun T => (((Finset.range N).filter (Present T)).card : ℝ)
    with hcount
  have hfor : ∀ T₀ : ℕ → TCell G,
      forest P s r p H E (coinPay H D) (List.range' 2 (N - 2)) (fun T => -c * count T) T₀
        ≤ 0 := by
    intro T₀
    have h1 : ∀ T, -c * count T ≤ potl P H D N c (2 + (N - 2)) T := by
      intro T
      rw [show 2 + (N - 2) = N by omega]
      have e : -c * count T = ∑ w ∈ (Finset.range N).filter (Present T), -c := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [e]
      refine Finset.sum_le_sum fun w _ => ?_
      have := Finset.sum_nonneg (s := (pairs H D N w).filter (fun q => N ≤ q.2))
        fun q _ => weight_nonneg hP N T w q
      linarith
    have h2 := forest_le (H := H) (E := E) hP hpr.1 hpr.2.1 hpr.2.2 (coinPay H D)
      (potl P H D N c) (N - 2) 2 (fun t ht htN T => step_le hOK hpr ht (by omega) T) T₀
    have h3 : potl P H D N c 2 T₀ ≤ 0 := by
      refine Finset.sum_nonpos fun w hw => ?_
      have hw1 : 1 ≤ w := (Finset.mem_filter.1 hw).2.1
      have := start_le hOK (N := N) (H := H) (t := 2) (w := w) (by omega) T₀
        ((pairs H D N w).filter (fun q => 2 ≤ q.2)) (Finset.filter_subset _ _)
      linarith
    exact ((forest_mono hP hpr.1 hpr.2.1 hpr.2.2 _ _ h1 T₀).trans h2).trans h3
  have hroot : treeMean P s r p H E (coinPay H D) (fun T => -c * count T) ≤ 0 := by
    unfold treeMean
    exact oldSum_le hpr.2.1 _ fun a n => emitSum_le hpr.1 hpr.2.2 a fun b k => hfor _
  have hOK0 : StepOK P ε Cw 0 :=
    ⟨hP, hP0, hsym, hP1, h2ε, hε1, fun l h1 h0 => absurd h0 (by omega)⟩
  obtain ⟨hlin, hmono⟩ := basic G P ε Cw s r p hOK0 hpr H E hH hE
  set zero : ℕ → (ℕ → TCell G) → G → ℝ := fun _ _ _ => 0 with hzero
  have hpay : treeMean P s r p H E (coinPay H D) (fun _ => 0)
      ≤ c * treeMean P s r p H E zero count := by
    have h := hlin (coinPay H D) zero (fun _ => 0) count (-c)
    simp only [hzero, mul_zero, add_zero, zero_add] at h
    rw [h] at hroot
    simp only [hzero]
    linarith
  have hZ : treeMean P s r p H E zero (fun _ => 0) = 0 := by
    have h := hlin zero zero (fun _ => 0) (fun _ => 0) 1
    simp only [hzero, mul_zero, add_zero] at h
    simp only [hzero]
    linarith
  set sites : (ℕ → TCell G) → ℝ := fun T => ((newV N T).card : ℝ) with hsites
  have hsize : treeMean P s r p H E zero count
      ≤ 2 ^ (2 * H + 1) * treeMean P s r p H E zero sites := by
    have h1 := hmono zero zero count (fun T => 0 + 2 ^ (2 * H + 1) * sites T)
      (fun _ _ _ _ _ _ _ => le_rfl) (fun T hT => ?_)
    · have h2 := hlin zero zero (fun _ => 0) sites (2 ^ (2 * H + 1))
      simp only [hzero, mul_zero, add_zero] at h2 h1 hZ ⊢
      rw [h2, hZ, zero_add] at h1
      exact h1
    have hfib := (facts G H E N T hH hE hT).2.1
    set F := (Finset.range N).filter (Present T) with hF
    have h2 : F.card ≤ 2 ^ (2 * H + 1) * (F.image (posOf T)).card := by
      refine Finset.card_le_mul_card_image F _ fun x _ => ?_
      rw [hF, Finset.filter_filter]
      exact hfib x
    have h3 : F.image (posOf T) ⊆ (newV N T).image (posOf T) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hiN, hip⟩ := Finset.mem_filter.1 hi
      have hex : ∃ j, Present T j ∧ posOf T j = posOf T i := ⟨i, hip, rfl⟩
      obtain ⟨hjp, hjx⟩ := Nat.find_spec hex
      have hjN : Nat.find hex < N :=
        lt_of_le_of_lt (Nat.find_min' hex ⟨hip, rfl⟩) (Finset.mem_range.1 hiN)
      refine Finset.mem_image.2 ⟨Nat.find hex, Finset.mem_filter.2
        ⟨Finset.mem_range.2 hjN, hjp, ?_⟩, hjx⟩
      refine (hT.2.2.1 _ hjN hjp).2 fun j hj hpj e => ?_
      exact Nat.find_min hex hj ⟨hpj, e.trans hjx⟩
    have h4 : F.card ≤ 2 ^ (2 * H + 1) * (newV N T).card :=
      h2.trans (Nat.mul_le_mul_left _ ((Finset.card_le_card h3).trans Finset.card_image_le))
    rw [zero_add]
    simp only [hcount, hsites, ← hF]
    exact_mod_cast h4
  have hs : sizeT P s r p H E = treeMean P s r p H E zero sites := rfl
  refine hpay.trans ((mul_le_mul_of_nonneg_left hsize hc0).trans (le_of_eq ?_))
  rw [hs, hc]
  ring

end ArwLongrange.Forest
