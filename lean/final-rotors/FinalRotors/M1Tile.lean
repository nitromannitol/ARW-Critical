import FinalRotors.M1
import FinalRotors.G1a0

/-!
# Tiling a square by period squares

A periodic cost against a weight that moves little over a period may be replaced by its mean
(`tileAverage`).
-/

namespace FinalRotors

open AlignedRotor Complex

namespace M1Tile

/-! ### Sites of a square -/

/-- The integers `n` with `a ≤ n < a + L`. -/
noncomputable def ints (a L : ℝ) : Finset ℤ := Finset.Ico ⌈a⌉ ⌈a + L⌉

lemma mem_ints {a L : ℝ} {n : ℤ} : n ∈ ints a L ↔ a ≤ (n : ℝ) ∧ (n : ℝ) < a + L := by
  rw [ints, Finset.mem_Ico, Int.ceil_le, Int.lt_ceil]

lemma card_ints {a L : ℝ} (hL : 0 ≤ L) : L - 1 ≤ ((ints a L).card : ℝ) ∧ ((ints a L).card : ℝ) ≤ L + 1 := by
  have h : ⌈a⌉ ≤ ⌈a + L⌉ := Int.ceil_mono (by linarith)
  have e : (((ints a L).card : ℕ) : ℝ) = (⌈a + L⌉ : ℝ) - ⌈a⌉ := by
    have := Int.card_Ico_of_le _ _ h
    rw [ints]
    exact_mod_cast this
  have h1 := Int.le_ceil a
  have h2 := Int.ceil_lt_add_one a
  have h3 := Int.le_ceil (a + L)
  have h4 := Int.ceil_lt_add_one (a + L)
  rw [e]
  constructor <;> linarith

/-- The sites of `boxAt c L`. -/
noncomputable def boxF (c : ℂ) (L : ℝ) : Finset Z2 :=
  ((ints (c.re - L / 2) L) ×ˢ (ints (c.im - L / 2) L)).image fun p => ![p.1, p.2]

lemma mem_boxF {c : ℂ} {L : ℝ} {x : Z2} : x ∈ boxF c L ↔ x ∈ boxAt c L := by
  have e1 : c.re - L / 2 + L = c.re + L / 2 := by ring
  have e2 : c.im - L / 2 + L = c.im + L / 2 := by ring
  unfold boxF boxAt
  rw [Finset.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [Finset.mem_product, mem_ints, mem_ints, e1, e2] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(x 0, x 1), ?_, ?_⟩
    · rw [Finset.mem_product, mem_ints, mem_ints, e1, e2]
      exact ⟨⟨h1, h2⟩, h3, h4⟩
    · funext i
      fin_cases i <;> rfl

lemma coe_boxF (c : ℂ) (L : ℝ) : (boxF c L : Set Z2) = boxAt c L :=
  Set.ext fun _ => mem_boxF

lemma card_boxF (c : ℂ) (L : ℝ) :
    (boxF c L).card = (ints (c.re - L / 2) L).card * (ints (c.im - L / 2) L).card := by
  unfold boxF
  rw [Finset.card_image_of_injective, Finset.card_product]
  intro p p' h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  exact Prod.ext h0 h1

lemma card_boxF_le (c : ℂ) {L : ℝ} (hL : 0 ≤ L) : ((boxF c L).card : ℝ) ≤ (L + 1) ^ 2 := by
  rw [card_boxF, Nat.cast_mul, sq]
  exact mul_le_mul (card_ints hL).2 (card_ints hL).2 (Nat.cast_nonneg _) (by linarith)

lemma le_card_boxF (c : ℂ) {L : ℝ} (hL : 1 ≤ L) : (L - 1) ^ 2 ≤ ((boxF c L).card : ℝ) := by
  rw [card_boxF, Nat.cast_mul, sq]
  exact mul_le_mul (card_ints (by linarith)).1 (card_ints (by linarith)).1 (by linarith) (Nat.cast_nonneg _)

lemma quarter_le_card_boxF (c : ℂ) {L : ℝ} (hL : 1 ≤ L) : L ^ 2 / 4 ≤ ((boxF c L).card : ℝ) := by
  have h : ∀ a : ℝ, L / 2 ≤ ((ints a L).card : ℝ) := by
    intro a
    have h := (card_ints (a := a) (by linarith : 0 ≤ L)).1
    rcases le_or_gt L 2 with h2 | h2
    · have hpos : 0 < (ints a L).card := by
        refine Finset.card_pos.2 ⟨⌈a⌉, ?_⟩
        rw [mem_ints]
        exact ⟨Int.le_ceil a, (Int.ceil_lt_add_one a).trans_le (by linarith)⟩
      have : (1 : ℝ) ≤ ((ints a L).card : ℝ) := by exact_mod_cast hpos
      linarith
    · linarith
  rw [card_boxF, Nat.cast_mul]
  have := mul_le_mul (h (c.re - L / 2)) (h (c.im - L / 2)) (by linarith) (Nat.cast_nonneg _)
  nlinarith

/-! ### The period squares -/

/-- The index of the period square of a site. -/
def idx (q x : Z2) : Z2 := ![G1a0.ra q x / G1a0.nq q, G1a0.rb q x / G1a0.nq q]

/-- The period square of index `z`. -/
noncomputable def tile {q : Z2} (hq : q ≠ 0) (z : Z2) : Finset Z2 :=
  (G1a0.fund_finite hq).toFinset.image fun r => r + mulG q z

lemma mulG_inj {q : Z2} (hq : q ≠ 0) {z w : Z2} (h : mulG q z = mulG q w) : z = w := by
  have hn := (G1a0.nq_pos hq).ne'
  have h0 := G1a0.ra_add q 0 z
  have h1 := G1a0.rb_add q 0 z
  rw [h, G1a0.ra_add] at h0
  rw [h, G1a0.rb_add] at h1
  funext i
  fin_cases i
  · exact (mul_left_cancel₀ hn (add_left_cancel h0)).symm
  · exact (mul_left_cancel₀ hn (add_left_cancel h1)).symm

lemma mem_tile {q : Z2} (hq : q ≠ 0) {z x : Z2} : x ∈ tile hq z ↔ idx q x = z := by
  unfold tile
  rw [Finset.mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [Set.Finite.mem_toFinset] at hr
    set y := r + mulG q z with hy
    have e : y = G1a0.red q y + mulG q (idx q y) := G1a0.eq_red_add q y
    have hr' : r = G1a0.red q y := by
      refine G1a0.fund_unique hq (z := idx q y - z) hr (G1a0.red_mem hq y) ?_
      rw [sub_eq_add_neg, G1a0.mulG_add, G1a0.mulG_neg, ← add_assoc, ← e, hy]
      abel
    refine mulG_inj hq (add_left_cancel (a := r) ?_)
    rw [← hy]
    conv_rhs => rw [e, ← hr']
  · rintro rfl
    exact ⟨G1a0.red q x, (Set.Finite.mem_toFinset _).2 (G1a0.red_mem hq x), (G1a0.eq_red_add q x).symm⟩

lemma card_tile {q : Z2} (hq : q ≠ 0) (z : Z2) : ((tile hq z).card : ℝ) = NN q := by
  unfold tile
  rw [Finset.card_image_of_injective _ (add_left_injective _), ← Set.ncard_eq_toFinset_card _ (G1a0.fund_finite hq),
    G1a0.fund_ncard hq]

lemma sum_tile {q : Z2} (hq : q ≠ 0) (z : Z2) (P : Z2 → ℝ) (hP : ∀ x z, P (x + mulG q z) = P x) :
    ∑ x ∈ tile hq z, P x = ∑ᶠ x ∈ fund q, P x := by
  unfold tile
  rw [Finset.sum_image fun a _ b _ h => add_left_injective _ h,
    finsum_mem_eq_finite_toFinset_sum _ (G1a0.fund_finite hq)]
  exact Finset.sum_congr rfl fun x _ => hP x z

private lemma norm_le_of_mem {q x : Z2} (hq : q ≠ 0) (hx : x ∈ fund q) : ‖toC x‖ ≤ 2 * ‖toC q‖ := by
  have hq' : toC q ≠ 0 := by
    intro h0
    apply hq
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp [toC] at h1 h2
    funext j
    fin_cases j
    · exact h1
    · exact h2
  obtain ⟨a, b, c, d⟩ := hx
  have h1 := Complex.norm_le_abs_re_add_abs_im (toC x * (starRingEnd ℂ) (toC q))
  rw [abs_of_nonneg a, abs_of_nonneg c, norm_mul, Complex.norm_conj] at h1
  have h2 : NN q = ‖toC q‖ * ‖toC q‖ := by rw [NN, Complex.normSq_eq_norm_sq, sq]
  have h3 : ‖toC x‖ * ‖toC q‖ ≤ (2 * ‖toC q‖) * ‖toC q‖ := by nlinarith [b, d]
  exact le_of_mul_le_mul_right h3 (norm_pos_iff.2 hq')

/-- A site is within `2 |q|` of the corner of its period square. -/
lemma tile_near {q : Z2} (hq : q ≠ 0) {z x : Z2} (hx : x ∈ tile hq z) :
    ‖toC x - toC (mulG q z)‖ ≤ 2 * ‖toC q‖ := by
  unfold tile at hx
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
  rw [Set.Finite.mem_toFinset] at hr
  have e : toC (r + mulG q z) - toC (mulG q z) = toC r := by
    apply Complex.ext <;> simp [toC]
  rw [e]
  exact norm_le_of_mem hq hr

lemma one_le_norm {q : Z2} (hq : q ≠ 0) : 1 ≤ ‖toC q‖ := by
  have h1 : (1 : ℝ) ≤ NN q := by
    rw [G1a0.NN_eq]
    exact_mod_cast G1a0.nq_pos hq
  rw [NN, Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (toC q)]

lemma coord_near {x y : Z2} {r : ℝ} (h : ‖toC x - toC y‖ ≤ r) :
    |(x 0 : ℝ) - y 0| ≤ r ∧ |(x 1 : ℝ) - y 1| ≤ r := by
  have e0 : (toC x - toC y).re = (x 0 : ℝ) - y 0 := by simp [toC]
  have e1 : (toC x - toC y).im = (x 1 : ℝ) - y 1 := by simp [toC]
  exact ⟨e0 ▸ (Complex.abs_re_le_norm _).trans h, e1 ▸ (Complex.abs_im_le_norm _).trans h⟩

/-! ### Counting period squares -/

/-- The number of sites in period squares that lie in the square is at most the number of its sites. -/
lemma card_full {q : Z2} (hq : q ≠ 0) (Z : Finset Z2) (B : Finset Z2) (h : ∀ z ∈ Z, tile hq z ⊆ B) :
    (Z.card : ℝ) * NN q ≤ (B.card : ℝ) := by
  have disj : (Z : Set Z2).PairwiseDisjoint (tile hq) := by
    intro a _ b _ hab
    refine Finset.disjoint_left.2 fun x ha hb => hab ?_
    rw [mem_tile] at ha hb
    exact ha.symm.trans hb
  have e : ((Z.biUnion (tile hq)).card : ℝ) = Z.card * NN q := by
    rw [Finset.card_biUnion disj, Nat.cast_sum, Finset.sum_congr rfl fun z _ => card_tile hq z,
      Finset.sum_const, nsmul_eq_mul]
  rw [← e]
  exact_mod_cast Finset.card_le_card (Finset.biUnion_subset.2 h)

/-- The period squares that cross the boundary of the square are few. -/
lemma card_part {q : Z2} (hq : q ≠ 0) (c : ℂ) {L : ℝ} (hL : ‖toC q‖ ≤ L) (Z : Finset Z2)
    (hin : ∀ z ∈ Z, ∃ x ∈ tile hq z, x ∈ boxF c L) (hout : ∀ z ∈ Z, ∃ y ∈ tile hq z, y ∉ boxF c L) :
    (Z.card : ℝ) * NN q ≤ 2500 * (‖toC q‖ / L) * (boxF c L).card := by
  set n := ‖toC q‖ with hn
  have hn1 : 1 ≤ n := one_le_norm hq
  have hL1 : 1 ≤ L := hn1.trans hL
  have hL0 : 0 < L := by linarith
  have near : ∀ z, ∀ a ∈ tile hq z, ∀ b ∈ tile hq z,
      |(a 0 : ℝ) - b 0| ≤ 4 * n ∧ |(a 1 : ℝ) - b 1| ≤ 4 * n := by
    intro z a ha b hb
    refine coord_near ?_
    have h1 := tile_near hq ha
    have h2 := tile_near hq hb
    have h3 := norm_sub_le_norm_sub_add_norm_sub (toC a) (toC (mulG q z)) (toC b)
    rw [norm_sub_rev (toC (mulG q z))] at h3
    linarith
  have sub : Z.biUnion (tile hq) ⊆ boxF c (L + 8 * n) \ boxF c (L - 8 * n) := by
    refine Finset.biUnion_subset.2 fun z hz w hw => Finset.mem_sdiff.2 ⟨?_, fun hi => ?_⟩
    · obtain ⟨x, hx, hxB⟩ := hin z hz
      have h := near z w hw x hx
      rw [abs_le, abs_le] at h
      rw [mem_boxF] at hxB ⊢
      obtain ⟨a1, a2, a3, a4⟩ := hxB
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
    · obtain ⟨y, hy, hyB⟩ := hout z hz
      have h := near z y hy w hw
      rw [abs_le, abs_le] at h
      apply hyB
      rw [mem_boxF] at hi ⊢
      obtain ⟨a1, a2, a3, a4⟩ := hi
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
  have disj : (Z : Set Z2).PairwiseDisjoint (tile hq) := by
    intro a _ b _ hab
    refine Finset.disjoint_left.2 fun x ha hb => hab ?_
    rw [mem_tile] at ha hb
    exact ha.symm.trans hb
  have e : ((Z.biUnion (tile hq)).card : ℝ) = Z.card * NN q := by
    rw [Finset.card_biUnion disj, Nat.cast_sum, Finset.sum_congr rfl fun z _ => card_tile hq z,
      Finset.sum_const, nsmul_eq_mul]
  have le : (Z.card : ℝ) * NN q ≤ ((boxF c (L + 8 * n) \ boxF c (L - 8 * n)).card : ℝ) := by
    rw [← e]
    exact_mod_cast Finset.card_le_card sub
  have hB := quarter_le_card_boxF c hL1
  have hfac : 2500 * (n / L) * (L ^ 2 / 4) = 625 * n * L := by
    field_simp
    ring
  have low : 625 * n * L ≤ 2500 * (n / L) * (boxF c L).card := by
    rw [← hfac]
    exact mul_le_mul_of_nonneg_left hB (by positivity)
  have hout' := card_boxF_le c (L := L + 8 * n) (by positivity)
  have hsq : (L + 8 * n + 1) ^ 2 ≤ (L + 9 * n) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine le.trans (le_trans ?_ low)
  rcases le_or_gt L (16 * n) with h16 | h16
  · have h1 : ((boxF c (L + 8 * n) \ boxF c (L - 8 * n)).card : ℝ) ≤ (boxF c (L + 8 * n)).card := by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    have h2 : (L + 9 * n) ^ 2 ≤ (25 * n) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h3 : n * n ≤ n * L := mul_le_mul_of_nonneg_left hL (by positivity)
    nlinarith
  · have hsub : boxF c (L - 8 * n) ⊆ boxF c (L + 8 * n) := by
      intro x hx
      rw [mem_boxF] at hx ⊢
      obtain ⟨a1, a2, a3, a4⟩ := hx
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    have h1 : ((boxF c (L + 8 * n) \ boxF c (L - 8 * n)).card : ℝ)
        = (boxF c (L + 8 * n)).card - (boxF c (L - 8 * n)).card := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    have h2 := le_card_boxF c (L := L - 8 * n) (by linarith)
    have h3 : (L - 9 * n) ^ 2 ≤ (L - 8 * n - 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 : 0 ≤ n * L := by positivity
    nlinarith

end M1Tile

open M1Tile in
theorem tileAverage_holds : tileAverage := by
  refine ⟨5000, ?_⟩
  intro ι _ q hq c g G M A δ S hc hper hM hg hA hδ hmove hS x0 L hL
  have hN : 0 < NN q := by
    rw [G1a0.NN_eq]
    exact_mod_cast G1a0.nq_pos hq
  have hN1 : 1 ≤ NN q := by
    rw [G1a0.NN_eq]
    exact_mod_cast G1a0.nq_pos hq
  have hG : ∀ a x, 0 ≤ G a x := fun a x => (abs_nonneg _).trans (hg a x)
  have hcM : ∀ a x, c a x ≤ M a := by
    intro a x
    have hx : x ∈ tile hq (idx q x) := (mem_tile hq).2 rfl
    rw [← hM a, ← sum_tile hq (idx q x) (c a) (hper a)]
    exact Finset.single_le_sum (fun y _ => hc a y) hx
  have hM0 : ∀ a, 0 ≤ M a := fun a => (hc a 0).trans (hcM a 0)
  have hS0 : 0 ≤ S := (tsum_nonneg fun a => mul_nonneg (hG a 0) (hM0 a)).trans (hS 0).2
  -- the two series converge
  have hs1 : ∀ x, Summable (fun a => c a x * g a x) := by
    intro x
    refine Summable.of_norm_bounded (hS x).1 fun a => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc a x), mul_comm (G a x)]
    exact mul_le_mul (hcM a x) (hg a x) (abs_nonneg _) (hM0 a)
  have hs2 : ∀ x, Summable (fun a => M a * g a x) := by
    intro x
    refine Summable.of_norm_bounded (hS x).1 fun a => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hM0 a), mul_comm (G a x)]
    exact mul_le_mul_of_nonneg_left (hg a x) (hM0 a)
  refine ⟨fun x => ⟨hs1 x, hs2 x⟩, ?_⟩
  set f : ι → Z2 → ℝ := fun a x => (c a x - M a / NN q) * g a x with hf
  have hs : ∀ x, Summable (fun a => f a x) := by
    intro x
    refine ((hs1 x).sub ((hs2 x).div_const (NN q))).congr fun a => ?_
    simp only [hf]
    ring
  set F : Z2 → ℝ := fun x => ∑' a, f a x with hF
  set B := boxF x0 L with hB
  have eF : ∀ x, F x = (∑' a, c a x * g a x) - (∑' a, M a * g a x) / NN q := by
    intro x
    rw [← tsum_div_const, ← (hs1 x).tsum_sub ((hs2 x).div_const _)]
    exact tsum_congr fun a => by simp only [hf]; ring
  have eL : (∑ᶠ x ∈ boxAt x0 L, ∑' a, c a x * g a x)
      - (∑ᶠ x ∈ boxAt x0 L, ∑' a, M a * g a x) / NN q = ∑ x ∈ B, F x := by
    rw [← coe_boxF, finsum_mem_coe_finset, finsum_mem_coe_finset, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => (eF x).symm
  have eB : (boxAt x0 L).ncard = B.card := by rw [← coe_boxF, Set.ncard_coe_finset]
  rw [eL, eB]
  -- the sum over a part of one period square
  have key : ∀ (T : Finset Z2) (z : Z2) (K : ℝ), 0 ≤ K →
      (∀ a, |∑ x ∈ T, f a x| ≤ K * (G a (mulG q z) * M a)) → |∑ x ∈ T, F x| ≤ K * S := by
    intro T z K hK h
    have e : ∑ x ∈ T, F x = ∑' a, ∑ x ∈ T, f a x := (Summable.tsum_finsetSum fun x _ => hs x).symm
    rw [e, ← Real.norm_eq_abs]
    refine (tsum_of_norm_bounded ((hS (mulG q z)).1.hasSum.mul_left K) fun a => h a).trans ?_
    exact mul_le_mul_of_nonneg_left (hS (mulG q z)).2 hK
  have habs : ∀ a x, |c a x - M a / NN q| ≤ c a x + M a / NN q := by
    intro a x
    have h1 := hc a x
    have h2 := div_nonneg (hM0 a) hN.le
    rw [abs_le]
    constructor <;> linarith
  have hmass : ∀ a z, ∑ x ∈ tile hq z, c a x = M a := fun a z => by
    rw [sum_tile hq z (c a) (hper a), hM]
  have htot : ∀ a z, ∑ x ∈ tile hq z, (c a x + M a / NN q) = 2 * M a := by
    intro a z
    rw [Finset.sum_add_distrib, hmass, Finset.sum_const, nsmul_eq_mul, card_tile,
      mul_div_cancel₀ _ hN.ne']
    ring
  have hzero : ∀ a z, ∑ x ∈ tile hq z, (c a x - M a / NN q) = 0 := by
    intro a z
    rw [Finset.sum_sub_distrib, hmass, Finset.sum_const, nsmul_eq_mul, card_tile,
      mul_div_cancel₀ _ hN.ne', sub_self]
  -- a period square inside the square
  have full : ∀ z, |∑ x ∈ tile hq z, F x| ≤ 2 * δ * S := by
    intro z
    refine key _ z _ (by positivity) fun a => ?_
    have e : ∑ x ∈ tile hq z, f a x
        = ∑ x ∈ tile hq z, (c a x - M a / NN q) * (g a x - g a (mulG q z)) := by
      simp only [hf, mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hzero, zero_mul, sub_zero]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h : ∀ x ∈ tile hq z, |(c a x - M a / NN q) * (g a x - g a (mulG q z))|
        ≤ (c a x + M a / NN q) * (δ * G a (mulG q z)) := by
      intro x hx
      have hm := (hmove a (mulG q z) x (tile_near hq hx)).2
      rw [abs_mul]
      exact mul_le_mul (habs a x) hm (abs_nonneg _)
        (add_nonneg (hc a x) (div_nonneg (hM0 a) hN.le))
    refine (Finset.sum_le_sum h).trans_eq ?_
    rw [← Finset.sum_mul, htot]
    ring
  -- a part of a period square
  have part : ∀ z (T : Finset Z2), T ⊆ tile hq z → |∑ x ∈ T, F x| ≤ 2 * A * S := by
    intro z T hT
    refine key _ z _ (by positivity) fun a => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h : ∀ x ∈ tile hq z, |f a x| ≤ (c a x + M a / NN q) * (A * G a (mulG q z)) := by
      intro x hx
      have hm := (hmove a (mulG q z) x (tile_near hq hx)).1
      simp only [hf]
      rw [abs_mul]
      exact mul_le_mul (habs a x) ((hg a x).trans hm) (abs_nonneg _)
        (add_nonneg (hc a x) (div_nonneg (hM0 a) hN.le))
    refine (Finset.sum_le_sum_of_subset_of_nonneg hT fun _ _ _ => abs_nonneg _).trans ?_
    refine (Finset.sum_le_sum h).trans_eq ?_
    rw [← Finset.sum_mul, htot]
    ring
  -- the decomposition into period squares
  set Z := B.image (idx q) with hZ
  have dec : ∑ x ∈ B, F x = ∑ z ∈ Z, ∑ x ∈ B.filter (fun x => idx q x = z), F x :=
    (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem _ hx) F).symm
  set Zf := Z.filter (fun z => tile hq z ⊆ B) with hZf
  set Zp := Z.filter (fun z => ¬ tile hq z ⊆ B) with hZp
  have sf : |∑ z ∈ Zf, ∑ x ∈ B.filter (fun x => idx q x = z), F x| ≤ Zf.card * (2 * δ * S) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun z hz => ?_
    have h : B.filter (fun x => idx q x = z) = tile hq z := by
      ext x
      rw [Finset.mem_filter, mem_tile]
      exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.1 hz).2 ((mem_tile hq).2 h), h⟩⟩
    rw [h]
    exact full z
  have sp : |∑ z ∈ Zp, ∑ x ∈ B.filter (fun x => idx q x = z), F x| ≤ Zp.card * (2 * A * S) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun z _ => part z _ fun x hx => ?_
    exact (mem_tile hq).2 (Finset.mem_filter.1 hx).2
  have nf : (Zf.card : ℝ) ≤ B.card / NN q := by
    rw [le_div_iff₀ hN]
    exact card_full hq Zf B fun z hz => (Finset.mem_filter.1 hz).2
  have np : (Zp.card : ℝ) ≤ 2500 * (‖toC q‖ / L) * B.card / NN q := by
    rw [le_div_iff₀ hN]
    refine card_part hq x0 hL Zp (fun z hz => ?_) (fun z hz => ?_)
    · obtain ⟨x, hx, e⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hz).1
      exact ⟨x, (mem_tile hq).2 e, hx⟩
    · exact Finset.not_subset.1 (Finset.mem_filter.1 hz).2
  have hL0 : 0 < L := lt_of_lt_of_le (zero_lt_one.trans_le (one_le_norm hq)) hL
  have hr : 0 ≤ ‖toC q‖ / L := div_nonneg (norm_nonneg _) hL0.le
  have hA0 : 0 ≤ A := by linarith
  rw [dec, ← Finset.sum_filter_add_sum_filter_not Z (fun z => tile hq z ⊆ B)]
  refine (abs_add_le _ _).trans ?_
  have t1 : (Zf.card : ℝ) * (2 * δ * S) ≤ B.card / NN q * (2 * δ * S) :=
    mul_le_mul_of_nonneg_right nf (by positivity)
  have t2 : (Zp.card : ℝ) * (2 * A * S) ≤ 2500 * (‖toC q‖ / L) * B.card / NN q * (2 * A * S) :=
    mul_le_mul_of_nonneg_right np (by positivity)
  refine (add_le_add (sf.trans t1) (sp.trans t2)).trans ?_
  have hBN : 0 ≤ (B.card : ℝ) / NN q := div_nonneg (Nat.cast_nonneg _) hN.le
  have e1 : (B.card : ℝ) / NN q * (2 * δ * S)
      + 2500 * (‖toC q‖ / L) * B.card / NN q * (2 * A * S)
      = (2 * δ + 5000 * A * (‖toC q‖ / L)) * S * (B.card / NN q) := by ring
  have e2 : 5000 * A * S * (δ + ‖toC q‖ / L) * B.card / NN q
      = (5000 * A * δ + 5000 * A * (‖toC q‖ / L)) * S * (B.card / NN q) := by ring
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hS0) hBN
  have : 2 * δ ≤ 5000 * A * δ := mul_le_mul_of_nonneg_right (by linarith) hδ
  linarith

end FinalRotors

#print axioms FinalRotors.tileAverage_holds
