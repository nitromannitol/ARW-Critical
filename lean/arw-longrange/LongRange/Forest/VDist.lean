/-
The distance on the heap numbers of the binary tree: the ancestors, the last common ancestor
`meet`, the distance `vdist`, the triangle inequality, the number of vertices in a ball and the
number of parents whose child lies in a ball.
-/
import LongRange.StageBForest

namespace ArwLongrange.Forest

open ArwLongrange

/-- The ancestor of `i` at depth `k`; it is `i` itself for `k ≥ log2 i`. -/
def anc (i k : ℕ) : ℕ := i / 2 ^ (Nat.log2 i - k)

lemma log2_div_pow (i t : ℕ) : Nat.log2 (i / 2 ^ t) = Nat.log2 i - t := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log_div_base_pow]

lemma log2_anc {i k : ℕ} (hk : k ≤ Nat.log2 i) : Nat.log2 (anc i k) = k := by
  rw [anc, log2_div_pow]
  omega

lemma anc_zero {i : ℕ} (hi : 1 ≤ i) : anc i 0 = 1 := by
  have h1 := Nat.log2_self_le (n := i) (by omega)
  have h2 := Nat.lt_log2_self (n := i)
  rw [pow_succ] at h2
  unfold anc
  rw [Nat.sub_zero]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

lemma anc_of_le {i k : ℕ} (hk : Nat.log2 i ≤ k) : anc i k = i := by
  rw [anc, Nat.sub_eq_zero_of_le hk, pow_zero, Nat.div_one]

lemma anc_anc {i k k' : ℕ} (h : k' ≤ k) (hk : k ≤ Nat.log2 i) :
    anc i k' = anc i k / 2 ^ (k - k') := by
  unfold anc
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  congr 2
  omega

lemma meet_le_left (i j : ℕ) : meet i j ≤ Nat.log2 i :=
  (Nat.findGreatest_le _).trans (min_le_left _ _)

lemma meet_le_right (i j : ℕ) : meet i j ≤ Nat.log2 j :=
  (Nat.findGreatest_le _).trans (min_le_right _ _)

lemma le_meet_iff {i j k : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    k ≤ meet i j ↔ k ≤ Nat.log2 i ∧ k ≤ Nat.log2 j ∧ anc i k = anc j k := by
  constructor
  · intro hk
    have hs : anc i (meet i j) = anc j (meet i j) :=
      Nat.findGreatest_spec (P := fun k => anc i k = anc j k) (m := 0)
        (n := min (Nat.log2 i) (Nat.log2 j)) (Nat.zero_le _) (by rw [anc_zero hi, anc_zero hj])
    have hl := meet_le_left i j
    have hr := meet_le_right i j
    refine ⟨hk.trans hl, hk.trans hr, ?_⟩
    rw [anc_anc hk hl, anc_anc hk hr, hs]
  · rintro ⟨h1, h2, h⟩
    exact Nat.le_findGreatest (le_min h1 h2) h

/-- **The meet inequality**, for all numbers. -/
lemma min_meet_le (i j k : ℕ) : min (meet i j) (meet j k) ≤ meet i k := by
  have h0 : Nat.log2 0 = 0 := by decide
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have := meet_le_left 0 j; omega
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have := meet_le_right i 0; omega
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have := meet_le_right j 0; omega
  obtain ⟨a1, -, a3⟩ := (le_meet_iff hi hj).1 (min_le_left (meet i j) (meet j k))
  obtain ⟨-, b2, b3⟩ := (le_meet_iff hj hk).1 (min_le_right (meet i j) (meet j k))
  exact (le_meet_iff hi hk).2 ⟨a1, b2, a3.trans b3⟩

lemma meet_comm (i j : ℕ) : meet i j = meet j i := by
  have key : ∀ i j, meet i j ≤ meet j i := by
    intro i j
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have h0 : Nat.log2 0 = 0 := by decide
      have := meet_le_left 0 j; omega
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have h0 : Nat.log2 0 = 0 := by decide
      have := meet_le_right i 0; omega
    obtain ⟨a1, a2, a3⟩ := (le_meet_iff hi hj).1 le_rfl
    exact (le_meet_iff hj hi).2 ⟨a2, a1, a3.symm⟩
  exact le_antisymm (key i j) (key j i)

lemma meet_self (i : ℕ) : meet i i = Nat.log2 i :=
  le_antisymm (meet_le_left i i) (Nat.le_findGreatest (le_min le_rfl le_rfl) rfl)

lemma vdist_self (i : ℕ) : vdist i i = 0 := by
  unfold vdist
  rw [meet_self]
  omega

lemma vdist_comm (i j : ℕ) : vdist i j = vdist j i := by
  unfold vdist
  rw [meet_comm, Nat.add_comm (Nat.log2 i)]

/-- **The triangle inequality**, for all numbers. -/
lemma vdist_triangle (i j k : ℕ) : vdist i k ≤ vdist i j + vdist j k := by
  have h := min_meet_le i j k
  have h1 := meet_le_left i j
  have h2 := meet_le_right i j
  have h3 := meet_le_left j k
  have h4 := meet_le_right j k
  have h5 := meet_le_left i k
  have h6 := meet_le_right i k
  unfold vdist
  omega

lemma log2_le_meet_add_vdist (i j : ℕ) : Nat.log2 i ≤ meet i j + vdist i j := by
  have h1 := meet_le_left i j
  have h2 := meet_le_right i j
  unfold vdist
  omega

lemma under_iff_le_meet {a j : ℕ} (ha : 1 ≤ a) (hj : 1 ≤ j) :
    Under a j ↔ Nat.log2 a ≤ meet a j := by
  have haa : anc a (Nat.log2 a) = a := anc_of_le le_rfl
  have hU : Under a j ↔ anc j (Nat.log2 a) = a := Iff.rfl
  rw [hU, le_meet_iff ha hj, haa]
  constructor
  · intro h
    have hl := congrArg Nat.log2 h
    rw [anc, log2_div_pow] at hl
    exact ⟨le_rfl, by omega, h.symm⟩
  · rintro ⟨-, -, h⟩
    exact h.symm

lemma vdist_of_under {a j : ℕ} (ha : 1 ≤ a) (hj : 1 ≤ j) (h : Under a j) :
    vdist a j + Nat.log2 a = Nat.log2 j := by
  have h1 := (under_iff_le_meet ha hj).1 h
  have h2 := meet_le_left a j
  have h3 := meet_le_right a j
  unfold vdist
  omega

lemma under_anc {i k : ℕ} (hk : k ≤ Nat.log2 i) : Under (anc i k) i := by
  show anc i (Nat.log2 (anc i k)) = anc i k
  rw [log2_anc hk]

/-- A vertex which is not below the ancestor of `m` `H` generations up is more than `H` from `m`. -/
lemma lt_vdist_of_not_under {H m u : ℕ} (hm : 1 ≤ m) (hu : 1 ≤ u)
    (h : ¬ Under (max 1 (m / 2 ^ H)) u) : H < vdist m u := by
  by_contra hc
  apply h
  have h10 : Nat.log2 1 = 0 := by decide
  rcases Nat.eq_zero_or_pos (m / 2 ^ H) with h0 | h0
  · rw [h0, show max 1 0 = 1 from rfl, under_iff_le_meet le_rfl hu, h10]
    exact Nat.zero_le _
  have hH : H ≤ Nat.log2 m :=
    (Nat.le_log2 (by omega)).2 (by
      by_contra hlt
      rw [Nat.div_eq_of_lt (by omega)] at h0
      omega)
  have e : m / 2 ^ H = anc m (Nat.log2 m - H) := by
    unfold anc
    rw [show Nat.log2 m - (Nat.log2 m - H) = H by omega]
  rw [max_eq_right h0, e]
  have hd := log2_le_meet_add_vdist m u
  obtain ⟨-, b2, b3⟩ := (le_meet_iff (k := Nat.log2 m - H) hm hu).1 (by omega)
  show anc u (Nat.log2 (anc m (Nat.log2 m - H))) = anc m (Nat.log2 m - H)
  rw [log2_anc (by omega)]
  exact b3.symm

/-- A vertex below that ancestor which is not deeper than `i` is within `2 H` of `i`. -/
lemma vdist_le_of_under {H i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h : Under (max 1 (i / 2 ^ H)) j) (hd : Nat.log2 j ≤ Nat.log2 i) : vdist i j ≤ 2 * H := by
  have h10 : Nat.log2 1 = 0 := by decide
  have ha : 1 ≤ max 1 (i / 2 ^ H) := le_max_left _ _
  have key : Nat.log2 i - H ≤ Nat.log2 (max 1 (i / 2 ^ H)) ∧ Under (max 1 (i / 2 ^ H)) i := by
    rcases Nat.eq_zero_or_pos (i / 2 ^ H) with h0 | h0
    · have hlt : i < 2 ^ H := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos H)).1 h0
      have := (Nat.log2_lt (by omega)).2 hlt
      rw [h0, show max 1 0 = 1 from rfl, under_iff_le_meet le_rfl hi, h10]
      exact ⟨by omega, Nat.zero_le _⟩
    · rw [max_eq_right h0, log2_div_pow]
      refine ⟨le_rfl, ?_⟩
      have hH : H ≤ Nat.log2 i :=
        (Nat.le_log2 (by omega)).2 (by
          by_contra hlt
          rw [Nat.div_eq_of_lt (by omega)] at h0
          omega)
      show i / 2 ^ (Nat.log2 i - Nat.log2 (i / 2 ^ H)) = i / 2 ^ H
      rw [log2_div_pow, show Nat.log2 i - (Nat.log2 i - H) = H by omega]
  have m1 := (under_iff_le_meet ha hi).1 key.2
  have m2 := (under_iff_le_meet ha hj).1 h
  have m3 := min_meet_le i (max 1 (i / 2 ^ H)) j
  rw [meet_comm i (max 1 (i / 2 ^ H))] at m3
  have h1 := meet_le_right i j
  have := key.1
  unfold vdist
  omega

lemma vdist_child {i c : ℕ} (hi : 1 ≤ i) (hc : c < 2) : vdist i (2 * i + c) = 1 := by
  have hl : Nat.log2 (2 * i + c) = Nat.log2 i + 1 := by
    rw [Nat.log2_def, ite_eq_left (by omega), show (2 * i + c) / 2 = i by omega]
  have hu : Under i (2 * i + c) := by
    show (2 * i + c) / 2 ^ (Nat.log2 (2 * i + c) - Nat.log2 i) = i
    rw [hl, Nat.add_sub_cancel_left, pow_one]
    omega
  have := vdist_of_under hi (by omega) hu
  omega

/-- Two vertices which share more than `k` generations lie below the same child of the ancestor at
depth `k`. -/
lemma sameChild_anc {i j k : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : k < meet i j) :
    SameChild (anc i k) i j := by
  obtain ⟨a1, a2, a3⟩ := (le_meet_iff (k := k + 1) hi hj).1 hk
  have e : anc i k = anc i (k + 1) / 2 := by
    rw [anc_anc (Nat.le_succ k) a1, Nat.succ_eq_add_one, Nat.add_sub_cancel_left, pow_one]
  have e2 : 2 * anc i k + anc i (k + 1) % 2 = anc i (k + 1) := by omega
  refine ⟨anc i (k + 1) % 2, Nat.mod_lt _ two_pos, ?_⟩
  rw [e2]
  refine ⟨under_anc a1, ?_⟩
  rw [a3]
  exact under_anc a2

/-! ## Counting -/

/-- The numbers below `v` at most `r` generations down. -/
def desc (v r : ℕ) : Finset ℕ :=
  (Finset.range (r + 1)).biUnion fun t => Finset.Ico (v * 2 ^ t) (v * 2 ^ t + 2 ^ t)

lemma sum_two_pow (n : ℕ) : (∑ t ∈ Finset.range n, 2 ^ t) + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma card_desc (v r : ℕ) : (desc v r).card + 1 ≤ 2 ^ (r + 1) := by
  have h : (desc v r).card ≤ ∑ t ∈ Finset.range (r + 1), 2 ^ t :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => by simp)
  have := sum_two_pow (r + 1)
  omega

lemma mem_desc {v j r : ℕ} (h : Under v j) (hd : Nat.log2 j ≤ Nat.log2 v + r) : j ∈ desc v r := by
  have h' : j / 2 ^ (Nat.log2 j - Nat.log2 v) = v := h
  refine Finset.mem_biUnion.2 ⟨Nat.log2 j - Nat.log2 v, Finset.mem_range.2 (by omega), ?_⟩
  have hp := Nat.two_pow_pos (Nat.log2 j - Nat.log2 v)
  have h1 := Nat.div_add_mod j (2 ^ (Nat.log2 j - Nat.log2 v))
  have h2 := Nat.mod_lt j hp
  rw [h', Nat.mul_comm] at h1
  rw [Finset.mem_Ico]
  omega

/-- **The ball count**: at most `3 · 2 ^ L - 2` vertices are within distance `L` of `z`. -/
lemma card_ball_le (S : Finset ℕ) {z : ℕ} (hz : 1 ≤ z) (L : ℕ) :
    (S.filter fun j => 1 ≤ j ∧ vdist j z ≤ L).card + 2 ≤ 3 * 2 ^ L := by
  set side : ℕ → Finset ℕ := fun a => insert (z / 2 ^ (a + 1))
    (if a + 2 ≤ L then desc (2 * (z / 2 ^ (a + 1)) + (1 - z / 2 ^ a % 2)) (L - (a + 2)) else ∅)
    with hside
  have hsub : (S.filter fun j => 1 ≤ j ∧ vdist j z ≤ L)
      ⊆ desc z L ∪ (Finset.range L).biUnion side := by
    intro j hj
    obtain ⟨-, hj1, hv⟩ := Finset.mem_filter.1 hj
    have hmz := meet_le_right j z
    have hmj := meet_le_left j z
    unfold vdist at hv
    rw [Finset.mem_union]
    by_cases h0 : Nat.log2 z ≤ meet j z
    · left
      rw [meet_comm] at h0
      have hu := (under_iff_le_meet hz hj1).2 h0
      rw [meet_comm] at h0
      exact mem_desc hu (by omega)
    right
    obtain ⟨-, -, he⟩ := (le_meet_iff (k := meet j z) hj1 hz).1 le_rfl
    set k := meet j z with hk
    set a := Nat.log2 z - k - 1 with ha
    have hva : z / 2 ^ (a + 1) = anc z k := by
      unfold anc
      rw [show a + 1 = Nat.log2 z - k by omega]
    have hwa : z / 2 ^ a = anc z (k + 1) := by
      unfold anc
      rw [show Nat.log2 z - (k + 1) = a by omega]
    refine Finset.mem_biUnion.2 ⟨a, Finset.mem_range.2 (by omega), ?_⟩
    simp only [hside, Finset.mem_insert]
    rcases Nat.lt_or_ge k (Nat.log2 j) with hkj | hkj
    swap
    · left
      rw [hva, ← he, anc_of_le hkj]
    right
    have hL : a + 2 ≤ L := by omega
    rw [ite_eq_left hL]
    have hne : anc j (k + 1) ≠ anc z (k + 1) := by
      intro e
      have : k + 1 ≤ meet j z := (le_meet_iff hj1 hz).2 ⟨by omega, by omega, e⟩
      omega
    have hhalf : ∀ i, k + 1 ≤ Nat.log2 i → anc i (k + 1) / 2 = anc i k := by
      intro i hi
      rw [anc_anc (Nat.le_succ k) hi, Nat.succ_eq_add_one, Nat.add_sub_cancel_left, pow_one]
    have h1 := hhalf j (by omega)
    have h2 := hhalf z (by omega)
    have hw : 2 * (z / 2 ^ (a + 1)) + (1 - z / 2 ^ a % 2) = anc j (k + 1) := by
      rw [hva, hwa, ← he]
      rw [← he] at h2
      omega
    rw [hw]
    refine mem_desc (under_anc (by omega)) ?_
    rw [log2_anc (by omega)]
    omega
  have hcard : ∀ a ∈ Finset.range L, (side a).card ≤ 2 ^ (L - 1 - a) := by
    intro a ha
    have haL := Finset.mem_range.1 ha
    refine (Finset.card_insert_le _ _).trans ?_
    split_ifs with h
    · have := card_desc (2 * (z / 2 ^ (a + 1)) + (1 - z / 2 ^ a % 2)) (L - (a + 2))
      rwa [show L - (a + 2) + 1 = L - 1 - a by omega] at this
    · rw [show L - 1 - a = 0 by omega]
      simp
  have hsum : ((Finset.range L).biUnion side).card + 1 ≤ 2 ^ L := by
    have h := Finset.card_biUnion_le.trans (Finset.sum_le_sum hcard)
    rw [Finset.sum_range_reflect (fun t => 2 ^ t) L] at h
    have := sum_two_pow L
    omega
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := card_desc z L
  rw [pow_succ] at h2
  omega

/-- **The count of parents**: at most `3 · 2 ^ (L - 1)` vertices have a child within distance `L`
of `z`. -/
lemma card_parents_le (S : Finset ℕ) {z : ℕ} (hz : 1 ≤ z) (L : ℕ) :
    2 * (S.filter fun i => 1 ≤ i ∧ (vdist (2 * i) z ≤ L ∨ vdist (2 * i + 1) z ≤ L)).card
      ≤ 3 * 2 ^ L := by
  have two : ∀ i, vdist (2 * i) z ≤ L ∨ vdist (2 * i + 1) z ≤ L →
      ∃ c < 2, vdist (2 * i + c) z ≤ L := fun i h =>
    h.elim (fun h => ⟨0, two_pos, h⟩) fun h => ⟨1, one_lt_two, h⟩
  have key : ∀ i, 1 ≤ i → (∃ c < 2, vdist (2 * i + c) z ≤ L) →
      vdist i z + 1 ≤ L ∨ (i = z / 2 ^ L ∧ 1 ≤ L) ∨ i = z / 2 ^ (L + 1) := by
    rintro i hi ⟨c, hc, hv⟩
    set m := 2 * i + c with hm
    have hm1 : 1 ≤ m := by omega
    have hl : Nat.log2 m = Nat.log2 i + 1 := by
      rw [hm, Nat.log2_def, ite_eq_left (by omega), show (2 * i + c) / 2 = i by omega]
    have hum : Under i m := by
      show m / 2 ^ (Nat.log2 m - Nat.log2 i) = i
      rw [hl, Nat.add_sub_cancel_left, pow_one]
      omega
    have him := (under_iff_le_meet hi hm1).1 hum
    have h1 := meet_le_right m z
    have h2 := meet_le_right i z
    have h3 := meet_le_left i z
    by_cases h : Nat.log2 m ≤ meet m z
    · have huz := (under_iff_le_meet hm1 hz).2 h
      have e : i = z / 2 ^ (Nat.log2 z - Nat.log2 i) := by
        have hz' : z / 2 ^ (Nat.log2 z - Nat.log2 m) = m := huz
        rw [show Nat.log2 z - Nat.log2 i = (Nat.log2 z - Nat.log2 m) + 1 by omega, pow_succ,
          ← Nat.div_div_eq_div_mul, hz']
        omega
      have hiz : Under i z := by
        show z / 2 ^ (Nat.log2 z - Nat.log2 i) = i
        exact e.symm
      have d1 := vdist_of_under hi hz hiz
      have d2 := vdist_of_under hm1 hz huz
      rcases Nat.lt_or_ge (vdist i z) L with hlt | hge
      · exact Or.inl hlt
      right
      rcases Nat.lt_or_ge L (vdist i z) with hgt | hle
      · exact Or.inr (by rwa [show Nat.log2 z - Nat.log2 i = L + 1 by omega] at e)
      · exact Or.inl ⟨by rwa [show Nat.log2 z - Nat.log2 i = L by omega] at e, by omega⟩
    · left
      have m3 := min_meet_le i m z
      unfold vdist at hv ⊢
      omega
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hsub : (S.filter fun i => 1 ≤ i ∧ (vdist (2 * i) z ≤ 0 ∨ vdist (2 * i + 1) z ≤ 0))
        ⊆ {z / 2 ^ (0 + 1)} := by
      intro i hi
      obtain ⟨-, hi1, hc⟩ := Finset.mem_filter.1 hi
      rcases key i hi1 (two i hc) with h | ⟨-, h⟩ | h
      · omega
      · omega
      · exact Finset.mem_singleton.2 h
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  · have hsub : (S.filter fun i => 1 ≤ i ∧ (vdist (2 * i) z ≤ L ∨ vdist (2 * i + 1) z ≤ L))
        ⊆ (S.filter fun j => 1 ≤ j ∧ vdist j z ≤ L - 1) ∪ {z / 2 ^ L, z / 2 ^ (L + 1)} := by
      intro i hi
      obtain ⟨hiS, hi1, hc⟩ := Finset.mem_filter.1 hi
      rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      rcases key i hi1 (two i hc) with h | ⟨h, -⟩ | h
      · exact Or.inl (Finset.mem_filter.2 ⟨hiS, hi1, by omega⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := card_ball_le S hz (L - 1)
    have h3 := Finset.card_le_two (a := z / 2 ^ L) (b := z / 2 ^ (L + 1))
    have h4 : 2 ^ L = 2 * 2 ^ (L - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega

end ArwLongrange.Forest
