/-
The far lost pairs: the step of a try hits a given far site with probability at most `2 ε`, and the
tries are counted by the parents.
-/
import LongRange.Forest.VDist

namespace ArwLongrange.Forest

open ArwLongrange

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- The sites far from the new vertex `z`. -/
def farSites (E : Finset G) (L N : ℕ) (T : ℕ → TCell G) (z : ℕ) : Finset G :=
  E ∪ ((newV N T).filter fun u => L < vdist u z).image (posOf T)

/-- The weight of the far partners of `z`. -/
noncomputable def farWeight (b : ℝ) (P : G → ℝ) (E : Finset G) (L N : ℕ) (T : ℕ → TCell G)
    (z : ℕ) : ℝ :=
  ∑ y ∈ farSites E L N T z, 2 * b * P (y - posOf T z) ^ 3

/-- The bound for the mean payment of one try of the parent `i`. -/
noncomputable def parentPay (b ε : ℝ) (P : G → ℝ) (E : Finset G) (L N i : ℕ)
    (T : ℕ → TCell G) : ℝ :=
  2 * ε * ∑ z ∈ (newV N T).filter (fun z => (vdist (2 * i) z ≤ L ∨ vdist (2 * i + 1) z ≤ L)),
    farWeight b P E L N T z

omit [DecidableEq G] [Fintype G] in
lemma lt_of_mem_newV {m N j : ℕ} {T : ℕ → TCell G} (h : ∀ i, m ≤ i → T i = blank)
    (hj : j ∈ newV N T) : j < m := by
  by_contra hc
  have := (Finset.mem_filter.1 hj).2.2
  rw [h j (by omega)] at this
  simp [blank] at this

omit [DecidableEq G] [Fintype G] in
lemma posOf_sameBelow {m j : ℕ} {T T' : ℕ → TCell G} (h : SameBelow m T T') (hj : j < m) :
    posOf T' j = posOf T j := by
  unfold posOf
  exact Finset.sum_congr rfl fun k _ =>
    ((h _ (lt_of_le_of_lt (Nat.div_le_self _ _) hj)).2.1).symm

lemma newV_subset_sameBelow {m N : ℕ} {T T' : ℕ → TCell G} (hb : ∀ i, m ≤ i → T i = blank)
    (h : SameBelow m T T') : newV N T ⊆ newV N T' := by
  have _ := ‹DecidableEq G›
  have _ := ‹Fintype G›
  intro j hj
  have hjm := lt_of_mem_newV hb hj
  obtain ⟨hN, hp, hn⟩ := Finset.mem_filter.1 hj
  obtain ⟨e1, -, -, e4⟩ := h j hjm
  exact Finset.mem_filter.2 ⟨hN, e1.1 hp, e4 ▸ hn⟩

omit [Fintype G] in
lemma farWeight_nonneg {b : ℝ} {P : G → ℝ} (hb : 0 ≤ b) (hP : ∀ x, 0 ≤ P x) (E : Finset G)
    (L N : ℕ) (T : ℕ → TCell G) (z : ℕ) : 0 ≤ farWeight b P E L N T z :=
  Finset.sum_nonneg fun y _ => by have := hP (y - posOf T z); positivity

lemma parentPay_mono {b ε : ℝ} {P : G → ℝ} (hb : 0 ≤ b) (hε : 0 ≤ ε) (hP : ∀ x, 0 ≤ P x)
    {E : Finset G} {L N i m : ℕ} {T T' : ℕ → TCell G} (hbl : ∀ i, m ≤ i → T i = blank)
    (h : SameBelow m T T') : parentPay b ε P E L N i T ≤ parentPay b ε P E L N i T' := by
  have hsub : newV N T ⊆ newV N T' := newV_subset_sameBelow hbl h
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.sum_le_sum fun z hz => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
      fun z _ _ => farWeight_nonneg hb hP _ _ _ _ _)
  have ez := posOf_sameBelow h (lt_of_mem_newV hbl (Finset.mem_filter.1 hz).1)
  unfold farWeight
  rw [ez]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    fun y _ _ => by have := hP (y - posOf T z); positivity
  refine Finset.union_subset_union_right fun y hy => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
  exact Finset.mem_image.2
    ⟨u, Finset.mem_filter.2 ⟨hsub hu1, hu2⟩, posOf_sameBelow h (lt_of_mem_newV hbl hu1)⟩

/-- The mean payment of one try, when the new vertices below `m` are below `N`. -/
lemma try_le {b ε : ℝ} {P : G → ℝ} (hb : 0 ≤ b) (hε : 0 ≤ ε) (hP : ∀ x, 0 ≤ P x)
    (hPε : ∀ x, P x ≤ 2 * ε) {E : Finset G} {L N m : ℕ} {T : ℕ → TCell G}
    (hN : newV m T ⊆ newV N T) :
    ∑ x : G, P x * farPay b P E L m T x ≤ parentPay b ε P E L N (m / 2) T := by
  have hone : ∀ z, ∑ x : G, P x * (if Far E L m T (posOf T (m / 2) + x) z
        then 2 * b * P (posOf T (m / 2) + x - posOf T z) ^ 3 else 0)
      ≤ 2 * ε * farWeight b P E L N T z := by
    intro z
    refine (Fintype.sum_equiv (Equiv.addLeft (posOf T (m / 2))) _
      (fun y => P (y - posOf T (m / 2)) * (if Far E L m T y z
        then 2 * b * P (y - posOf T z) ^ 3 else 0))
      (fun x => by simp only [Equiv.coe_addLeft, add_sub_cancel_left]; congr)).trans_le ?_
    rw [farWeight, Finset.mul_sum, ← Finset.univ_inter (farSites E L N T z),
      ← Finset.sum_ite_mem]
    refine Finset.sum_le_sum fun y _ => ?_
    have h3 : 0 ≤ 2 * b * P (y - posOf T z) ^ 3 := by
      have := hP (y - posOf T z); positivity
    by_cases hf : Far E L m T y z
    · have hmem : y ∈ farSites E L N T z := by
        rcases hf with hE | ⟨u, hu, hy, hd⟩
        · exact Finset.mem_union_left _ hE
        · exact Finset.mem_union_right _
            (Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨hN hu, hd⟩, hy⟩)
      rw [ite_eq_left hf, ite_eq_left hmem]
      exact mul_le_mul_of_nonneg_right (hPε _) h3
    · rw [ite_eq_right hf, mul_zero]
      split_ifs
      · exact mul_nonneg (by positivity) h3
      · exact le_rfl
  unfold farPay parentPay
  simp only [Finset.mul_sum (s := (newV m T).filter _)]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun z _ => hone z).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
    fun z _ _ => mul_nonneg (by positivity) (farWeight_nonneg hb hP _ _ _ _ _)
  obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
  refine Finset.mem_filter.2 ⟨hN hz1, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · left
    rwa [show 2 * (m / 2) = m by omega]
  · right
    rwa [show 2 * (m / 2) + 1 = m by omega]

omit [Fintype G] in
/-- The sum over the parents of the final tree. -/
lemma sum_parentPay_le {b ε : ℝ} {P : G → ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ ε)
    (hP : ∀ x, 0 ≤ P x) (E : Finset G) (L N : ℕ) (T : ℕ → TCell G) :
    2 * ∑ i ∈ (Finset.range N).filter (Present T), parentPay b ε P E L N i T
      ≤ 12 * 2 ^ L * ε * ∑ z ∈ newV N T, (2 * ∑ x ∈ E, P (x - posOf T z) ^ 3
        + ∑ x ∈ (newV N T).filter (fun x => L < vdist x z), P (posOf T x - posOf T z) ^ 3) := by
  set I := (Finset.range N).filter (Present T) with hI
  have hswap : ∑ i ∈ I, parentPay b ε P E L N i T
      = 2 * ε * ∑ z ∈ newV N T, ((I.filter fun i => (vdist (2 * i) z ≤ L ∨ vdist (2 * i + 1) z ≤ L)).card : ℝ)
          * farWeight b P E L N T z := by
    unfold parentPay
    rw [← Finset.mul_sum]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hz : ∀ z ∈ newV N T,
      ((I.filter fun i => (vdist (2 * i) z ≤ L ∨ vdist (2 * i + 1) z ≤ L)).card : ℝ) * farWeight b P E L N T z
        ≤ 3 * 2 ^ L * (2 * ∑ x ∈ E, P (x - posOf T z) ^ 3
          + ∑ x ∈ (newV N T).filter (fun x => L < vdist x z), P (posOf T x - posOf T z) ^ 3) := by
    intro z hz
    have hz1 : 1 ≤ z := (Finset.mem_filter.1 hz).2.1.1
    have hcard : 2 * (I.filter fun i => (vdist (2 * i) z ≤ L ∨ vdist (2 * i + 1) z ≤ L)).card ≤ 3 * 2 ^ L := by
      refine le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun i hi => ?_))
        (card_parents_le I hz1 L)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
      exact Finset.mem_filter.2 ⟨h1, (Finset.mem_filter.1 h1).2.1, h2⟩
    have hc : 2 * ((I.filter fun i => (vdist (2 * i) z ≤ L ∨ vdist (2 * i + 1) z ≤ L)).card : ℝ) ≤ 3 * 2 ^ L := by
      exact_mod_cast hcard
    have hK : ∀ y, 0 ≤ P y ^ 3 := fun y => pow_nonneg (hP y) 3
    set A := ∑ x ∈ E, P (x - posOf T z) ^ 3 with hA
    set B := ∑ x ∈ (newV N T).filter (fun x => L < vdist x z), P (posOf T x - posOf T z) ^ 3 with hB
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => hK _
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => hK _
    have hW : farWeight b P E L N T z ≤ 2 * (A + B) := by
      have h1 : farWeight b P E L N T z
          ≤ 2 * ∑ y ∈ farSites E L N T z, P (y - posOf T z) ^ 3 := by
        rw [farWeight, Finset.mul_sum]
        exact Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (by linarith [hb.2]) (hK _)
      have h2 := Finset.sum_union_inter (s₁ := E)
        (s₂ := ((newV N T).filter fun u => L < vdist u z).image (posOf T))
        (f := fun y => P (y - posOf T z) ^ 3)
      have h3 := Finset.sum_image_le_of_nonneg
        (s := (newV N T).filter fun u => L < vdist u z) (g := posOf T)
        (f := fun y => P (y - posOf T z) ^ 3) (fun _ _ => hK _)
      have h4 : 0 ≤ ∑ y ∈ E ∩ ((newV N T).filter fun u => L < vdist u z).image (posOf T),
          P (y - posOf T z) ^ 3 := Finset.sum_nonneg fun _ _ => hK _
      unfold farSites at h1
      linarith
    have hW0 := farWeight_nonneg hb.1 hP E L N T z
    have h2L : (0 : ℝ) ≤ 2 ^ L := by positivity
    nlinarith [mul_le_mul hc hW hW0 (by positivity), mul_nonneg h2L hA0, mul_nonneg h2L hB0]
  rw [hswap]
  have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hz) (show 0 ≤ 4 * ε by positivity)
  rw [← Finset.mul_sum (newV N T) _ (3 * 2 ^ L)] at h
  linarith

theorem ChargePiece_holds : ChargePiece := by
  intro hGF hFB hTC G _ _ _ P ε Cw s r p b H L E hS hPr hb hH h0
  have hP : ∀ x, 0 ≤ P x := hS.1
  have hPε : ∀ x, P x ≤ 2 * ε := hS.2.2.2.2.1
  have hε : 0 ≤ ε := by
    have h1 := hPε 0
    rw [hS.2.1] at h1
    linarith
  set N := numBound H (Fintype.card G) with hNdef
  have hbelow : ∀ m (T : ℕ → TCell G), Good H E m T → newV m T ⊆ newV N T := by
    intro m T hG j hj
    obtain ⟨hjm, hp, hn⟩ := Finset.mem_filter.1 hj
    have hd := (hGF G H E m T hH h0 hG).2.2.1 j (Finset.mem_range.1 hjm) hp
    have hjN : j < N := by
      refine lt_of_lt_of_le (Nat.lt_log2_self (n := j)) ?_
      exact Nat.pow_le_pow_right two_pos (by omega)
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hjN, hp, hn⟩
  have hpay : ∀ m (T : ℕ → TCell G) x, 0 ≤ farPay b P E L m T x := by
    intro m T x
    refine Finset.sum_nonneg fun z _ => ?_
    split_ifs
    · have := hP (posOf T (m / 2) + x - posOf T z)
      have := hb.1
      positivity
    · exact le_rfl
  have hcount := hTC G P ε Cw s r p H E hS hPr hH h0 (fun m T x => farPay b P E L m T x)
    (fun i T => parentPay b ε P E L N i T) hpay
    (fun i T => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun z _ => farWeight_nonneg hb.1 hP _ _ _ _ _))
    (fun i m T T' _ hG h => parentPay_mono hb.1 hε hP hG.1 h)
    (fun m T _ hG _ => by
      refine le_trans (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hP x))
        (try_le hb.1 hε hP hPε (hbelow m T hG))
      split_ifs
      · exact le_rfl
      · exact hpay _ _ _)
  obtain ⟨hlin, hmono⟩ := hFB G P ε Cw s r p hS hPr H E hH h0
  refine hcount.trans ?_
  refine le_trans (hmono (fun _ _ _ => 0) (fun _ _ _ => 0) _
    (fun T => 12 * 2 ^ L * ε * ∑ z ∈ newV N T, (2 * ∑ x ∈ E, P (x - posOf T z) ^ 3
        + ∑ x ∈ (newV N T).filter (fun x => L < vdist x z), P (posOf T x - posOf T z) ^ 3))
    (fun _ _ _ _ _ _ _ => le_rfl) (fun T _ => sum_parentPay_le hb hε hP E L N T)) ?_
  have key : ∀ (g : (ℕ → TCell G) → ℝ) (u : ℝ),
      treeMean P s r p H E (fun _ _ _ => 0) (fun T => u * g T)
        = u * treeMean P s r p H E (fun _ _ _ => 0) g := by
    intro g u
    have h := hlin (fun _ _ _ => 0) (fun _ _ _ => 0) g g (u - 1)
    have e : (fun T => g T + (u - 1) * g T) = fun T => u * g T := by
      funext T; ring
    simp only [mul_zero, add_zero] at h
    rw [e] at h
    rw [h]; ring
  rw [key]
  exact le_of_eq rfl

end ArwLongrange.Forest
