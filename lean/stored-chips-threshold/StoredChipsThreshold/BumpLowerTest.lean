import StoredChipsThreshold.TestBasics
import StoredChipsThreshold.InputLaw
import ArwDensity.GreenBox
import ArwStacks.NetExt

/-!
The lower tests with the exterior counts `⌈w_r⌉`, `w_r(y) = a (r^2 - |y|^2)_+`: what
the two steps of the expansion, at the inner and at the outer sites, have in common.
-/

open MeasureTheory
open scoped NNReal ENNReal
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred)

namespace HeightStacks.Threshold

variable {d : ℕ}

lemma self_mem_centred (x : Site d) {L : ℕ} (hL : 1 ≤ L) : x ∈ centred x L :=
  Fintype.mem_piFinset.2 fun i => Finset.mem_Ioo.2 ⟨by omega, by omega⟩

lemma nbr_mem_or (Q : Finset (Site d)) {x : Site d} (hx : x ∈ Q) (p : Fin d × Bool) :
    nbr x p ∈ Q ∪ outerBd Q := by
  by_cases h : nbr x p ∈ Q
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.2
      ⟨Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩, h⟩)

lemma normSq_nonneg (x : Site d) : 0 ≤ normSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The sites of `Q_L(x)` and of its exterior boundary are within `√d L` of `x`. -/
lemma normSq_sub_le {x y : Site d} {L : ℕ} (hy : y ∈ centred x L ∪ outerBd (centred x L)) :
    normSq (y - x) ≤ d * (L : ℝ) ^ 2 := by
  have hin : ∀ w ∈ centred x L, ∀ i, x i - L < w i ∧ w i < x i + L := fun w hw i =>
    Finset.mem_Ioo.1 (Fintype.mem_piFinset.1 hw i)
  have h : ∀ i, -(L : ℤ) ≤ (y - x) i ∧ (y - x) i ≤ L := fun i => by
    rw [Pi.sub_apply]
    rcases Finset.mem_union.1 hy with hy | hy
    · have := hin y hy i
      omega
    · obtain ⟨w, hw, hy⟩ := Finset.mem_biUnion.1 (Finset.mem_sdiff.1 hy).1
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hy
      have := hin w hw i
      by_cases hi : i = p.1
      · subst hi
        simp only [nbr, Function.update_self]
        split_ifs <;> omega
      · simp only [nbr, Function.update_of_ne hi]
        omega
  unfold normSq
  refine (Finset.sum_le_card_nsmul _ _ ((L : ℝ) ^ 2) fun i _ => ?_).trans (by simp)
  exact sq_le_sq' (by exact_mod_cast (h i).1) (by exact_mod_cast (h i).2)

/-! ### The function `w_r` -/

lemma bump_nonneg (a : ℝ) (r : ℕ) (y : Site d) : 0 ≤ bump a r y := le_max_right _ _

lemma bump_eq {a : ℝ} (ha : 0 ≤ a) {r : ℕ} {y : Site d} (hy : normSq y ≤ (r : ℝ) ^ 2) :
    bump a r y = a * ((r : ℝ) ^ 2 - normSq y) :=
  max_eq_left (mul_nonneg ha (sub_nonneg.2 hy))

/-- The exterior counts are at most a multiple of `L^2` if `L` is at least `ν r / 2`. -/
lemma ceil_bump_le {a ν : ℝ} (ha : 0 ≤ a) (hν : 0 < ν) {r L : ℕ} (hr : 1 ≤ r)
    (hL : ν * r ≤ 2 * L) (y : Site d) :
    ((⌈bump a r y⌉₊ : ℕ) : ℝ) ≤ 4 * (a + 1) / ν ^ 2 * (L : ℝ) ^ 2 := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : bump a r y ≤ a * (r : ℝ) ^ 2 :=
    max_le (mul_le_mul_of_nonneg_left (by linarith [normSq_nonneg y]) ha) (by positivity)
  have h2 : (ν * r) ^ 2 ≤ (2 * L) ^ 2 := by gcongr
  have h3 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hr1
  calc ((⌈bump a r y⌉₊ : ℕ) : ℝ) ≤ a * (r : ℝ) ^ 2 + 1 := by
        linarith [Nat.ceil_lt_add_one (bump_nonneg a r y)]
    _ ≤ (a + 1) * (r : ℝ) ^ 2 := by linarith
    _ = (a + 1) / ν ^ 2 * (ν * r) ^ 2 := by field_simp
    _ ≤ (a + 1) / ν ^ 2 * (2 * L) ^ 2 := by gcongr
    _ = 4 * (a + 1) / ν ^ 2 * (L : ℝ) ^ 2 := by ring

lemma harm_mono {Q : Finset (Site d)} (hG : ∀ y z, 0 ≤ greenAt d Q y z) {f g : Site d → ℝ}
    (h : ∀ y, f y ≤ g y) {x : Site d} (hx : x ∈ Q) : harm Q f x ≤ harm Q g x := by
  rw [harm, harm, ite_eq_left hx, ite_eq_left hx]
  exact gpot_mono hG (fun y _ => Finset.sum_le_sum fun w _ => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h w) (Nat.cast_nonneg _)) (by positivity)) hx

/-- Where `w_r` is not truncated, its harmonic extension from the boundary is `w_r - a τ_Q`. -/
lemma harm_bump (h3a : HarmonicExtension) [NeZero d] {a : ℝ} (ha : 0 ≤ a) {r : ℕ}
    {Q : Finset (Site d)}
    (hQ : ∀ y ∈ Q ∪ outerBd Q, normSq y ≤ (r : ℝ) ^ 2) {x : Site d} (hx : x ∈ Q) :
    harm Q (bump a r) x = a * ((r : ℝ) ^ 2 - normSq x) - a * gpot Q 1 x := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hext : IsHarmExt Q (bump a r) fun y => bump a r y - a * gpot Q 1 y := by
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · have h0 : gpot Q 1 y = 0 := dite_eq_right hy
      simp only [h0, mul_zero, sub_zero]
    · have h1 : gpot Q 1 y - nbrAvg (gpot Q 1) y = 1 :=
        NetExt.ext0_lap Q (fun i => (1 : Site d → ℝ) i) y hy
      have h2 : nbrAvg (fun w => a * ((r : ℝ) ^ 2 - normSq w)) y
          = a * ((r : ℝ) ^ 2 - normSq y) - a := by
        unfold nbrAvg normSq
        rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun k _ => show _
          = 2 * (a * ((r : ℝ) ^ 2 - ∑ i, (y i : ℝ) ^ 2) - a) by
            simp only [Fintype.sum_bool, GreenBoxAux.sum_sq_nbr, ite_true, Bool.false_eq_true,
              ite_false]
            ring,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      have h3 : nbrAvg (fun w => bump a r w - a * gpot Q 1 w) y
          = nbrAvg (fun w => a * ((r : ℝ) ^ 2 - normSq w)) y - a * nbrAvg (gpot Q 1) y := by
        unfold nbrAvg
        rw [← mul_div_assoc, ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact congrArg (· / _) (Finset.sum_congr rfl fun e _ => by
          simp only [bump_eq ha (hQ _ (nbr_mem_or Q hy e))])
      rw [h3, h2]
      simp only [bump_eq ha (hQ y (Finset.mem_union_left _ hy))]
      linear_combination (-a) * h1
  have h := congrFun ((h3a d Q).2.1 _ _ hext) x
  rw [← h, bump_eq ha (hQ x (Finset.mem_union_left _ hx))]

/-! ### The test -/

/-- If the expansion fails at `x`, the test on `Q_L(x)` with the exterior counts `⌈w_r⌉` stays below
`w_(r+1)(x)`. -/
lemma test_lt_of_expandFail (h6b1 : Iid.LimitsUnderFixation) [NeZero d] {R : Rule} {a : ℝ} {r : ℕ}
    {x : Site d}
    {ω : (Site d → ℕ) × DirSt d × HtSt R d} (hω : ω ∈ expandFail a r x) {L : ℕ} (hL : 1 ≤ L)
    {n : ℕ} (hn : testJumps (centred x L) ω.1 (fun y => ⌈bump a r y⌉₊) ω.2.1 ω.2.2 x = n) :
    (n : ℝ) < bump a (r + 1) x := by
  obtain ⟨t', ht, hw, hlt⟩ := hω
  have h1 := (h6b1 R d).2 x L ω.1 t' (fun y => ⌈bump a r y⌉₊) ω.2 (fun y _ => ht y)
    (fun y _ => hw y) x (self_mem_centred x hL)
  rw [hn] at h1
  exact Nat.lt_ceil.1 (Nat.cast_lt.1 (h1.trans_lt hlt))

lemma floor_bounds {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ ⌊t⌋₊ ∧ ((⌊t⌋₊ : ℕ) : ℝ) ≤ t ∧ t ≤ 2 * ((⌊t⌋₊ : ℕ) : ℝ) := by
  have h1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by rwa [Nat.cast_one])
  have h2 : (1 : ℝ) ≤ ((⌊t⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
  exact ⟨h1, Nat.floor_le (by linarith), by linarith [Nat.lt_floor_add_one t]⟩

/-- A probability that is negligible in `L` is negligible in `r` if `L` is at least `ν r / 2`. -/
lemma negligible_scale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Set Ω} {c ν : ℝ}
    {L r N : ℕ} (hν : 0 < ν) (hr : 1 ≤ r) (hL : ν * r ≤ 2 * L)
    (h : μ S ≤ ENNReal.ofReal (c / (L : ℝ) ^ N)) :
    μ S ≤ ENNReal.ofReal (|c| * (2 / ν) ^ N / (r : ℝ) ^ N) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  calc c / (L : ℝ) ^ N ≤ |c| / (L : ℝ) ^ N :=
        div_le_div_of_nonneg_right (le_abs_self c) (by positivity)
    _ ≤ |c| / (ν * r / 2) ^ N := by
        gcongr
        linarith
    _ = |c| * (2 / ν) ^ N / (r : ℝ) ^ N := by
        rw [div_pow, div_pow, mul_pow]
        field_simp

end HeightStacks.Threshold
