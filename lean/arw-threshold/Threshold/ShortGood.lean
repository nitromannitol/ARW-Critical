/-
Most walks of length of order `b` are good (l. 157). A union bound over the pairs of times: at gap
one nothing happens; at gap two the walk returns with probability `1 / (2 b)`; at gaps three to
nine two letters must share an axis; at gaps from ten on the heat bound applies to each site of the
ball of radius two.
-/
import Threshold.ShortWord

open ArwMonotonicity ArwDensity
open scoped Nat

namespace ArwThreshold

namespace ShortGood

variable {b n g : ℕ}

/-! ## The union bound -/

lemma card_window (i : ℕ) (h : i + g ≤ n) (Q : (Fin g → Fin b × Bool) → Prop) :
    open Classical in
    (Finset.univ.filter fun w : Fin n → Fin b × Bool => Q (win h w)).card
      ≤ (Finset.univ.filter Q).card * (2 * b) ^ (n - g) := by
  classical
  let r : (Fin n → Fin b × Bool) → Fin (n - g) → Fin b × Bool := fun w t =>
    w ⟨if (t : ℕ) < i then t else t + g, by split <;> omega⟩
  refine (Finset.card_le_card_of_injOn
    (t := (Finset.univ.filter Q) ×ˢ (Finset.univ : Finset (Fin (n - g) → Fin b × Bool)))
    (fun w => (win h w, r w)) ?_ ?_).trans (le_of_eq ?_)
  · intro w hw
    rw [Finset.coe_filter] at hw
    simpa using hw.2
  · intro w _ w' _ e
    obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ e
    funext x
    have hx := x.2
    by_cases h1 : (x : ℕ) < i
    · have := congrFun e2 ⟨x, by omega⟩
      simpa [r, h1] using this
    by_cases h2 : (x : ℕ) < i + g
    · have := congrFun e1 ⟨x - i, by omega⟩
      have ex : (⟨i + (x - i : ℕ), by omega⟩ : Fin n) = x := Fin.ext (by simp; omega)
      simpa only [win, ex] using this
    · have := congrFun e2 ⟨x - g, by omega⟩
      have h3 : ¬(x : ℕ) - g < i := by omega
      have ex : (⟨(x - g : ℕ) + g, by omega⟩ : Fin n) = x := Fin.ext (by simp; omega)
      simpa only [r, h3, ite_false, ex] using this
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, mul_comm b 2]

/-- A walk which is not good has a bad pair of times. -/
lemma not_good {w : Fin n → Fin b × Bool} (hw : ¬GoodSeg w) :
    ∃ i < n, ∃ g ∈ Finset.Icc 1 (n - i), ∃ h : i + g ≤ n, BadWord (win h w) := by
  have key : ∀ i j : ℕ, i < j → j ≤ n → (∀ h : i + (j - i) ≤ n, BadWord (win h w)) →
      ∃ i < n, ∃ g ∈ Finset.Icc 1 (n - i), ∃ h : i + g ≤ n, BadWord (win h w) := by
    intro i j hij hjn h
    exact ⟨i, by omega, j - i, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega, h (by omega)⟩
  have shift : ∀ i j : ℕ, i < j → ∀ h : i + (j - i) ≤ n,
      pos w j = pos w i + Heat.ep (win h w) := fun i j hij h => by
    rw [← pos_add w i (j - i) h, Nat.add_sub_cancel' hij.le]
  unfold GoodSeg at hw
  rw [not_and_or] at hw
  rcases hw with hw | hw <;> simp only [not_forall] at hw
  · obtain ⟨i, j, hij, hjn, e⟩ := hw
    rw [not_not] at e
    refine key i j hij hjn fun h => Or.inl ?_
    rw [shift i j hij h] at e
    exact left_eq_add.1 e
  · obtain ⟨i, j, hij, hjn, e⟩ := hw
    refine key i j (by omega) hjn fun h => Or.inr ⟨by omega, ?_⟩
    refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_) (not_lt.1 e)
    rw [shift i j (by omega) h, Pi.add_apply, sub_add_cancel_left, Int.natAbs_neg]

lemma card_not_good (hH : HeatPiece) (hb : 1 ≤ b) :
    open Classical in
    ((Finset.univ.filter fun w : Fin n → Fin b × Bool => ¬GoodSeg w).card : ℝ)
      ≤ (n * ∑ g ∈ Finset.Icc 1 n, c b g) * (2 * b) ^ n := by
  classical
  have hc : ∀ g, 0 ≤ c b g := fun g => by
    unfold c
    split_ifs <;> positivity
  set F : ℕ → ℕ → Finset (Fin n → Fin b × Bool) := fun i g =>
    Finset.univ.filter fun w => ∃ h : i + g ≤ n, BadWord (win h w) with hF
  have hsub : (Finset.univ.filter fun w : Fin n → Fin b × Bool => ¬GoodSeg w)
      ⊆ (Finset.range n).biUnion fun i => (Finset.Icc 1 (n - i)).biUnion (F i) := by
    intro w hw
    obtain ⟨i, hi, g, hg, h⟩ := not_good (Finset.mem_filter.1 hw).2
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi,
      Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩⟩
  have hF1 : ∀ i < n, ∀ g ∈ Finset.Icc 1 (n - i), ((F i g).card : ℝ) ≤ c b g * (2 * b) ^ n := by
    intro i hi g hg
    rw [Finset.mem_Icc] at hg
    have h : i + g ≤ n := by omega
    have e : F i g = Finset.univ.filter fun w => BadWord (win h w) :=
      Finset.filter_congr fun w _ => ⟨fun ⟨_, hw⟩ => hw, fun hw => ⟨h, hw⟩⟩
    have h1 := card_window (b := b) i h BadWord
    rw [← e] at h1
    have h2 : ((F i g).card : ℝ) ≤ ((Finset.univ.filter fun v : Fin g → Fin b × Bool =>
        BadWord v).card : ℝ) * (2 * b) ^ (n - g) := by exact_mod_cast h1
    refine h2.trans ((mul_le_mul_of_nonneg_right (card_bad hH hb hg.1)
      (by positivity)).trans (le_of_eq ?_))
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega : g ≤ n)]
  have hN := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun i _ => Finset.card_biUnion_le))
  have hR : ((Finset.univ.filter fun w : Fin n → Fin b × Bool => ¬GoodSeg w).card : ℝ)
      ≤ ∑ i ∈ Finset.range n, ∑ g ∈ Finset.Icc 1 (n - i), ((F i g).card : ℝ) := by
    exact_mod_cast hN
  refine hR.trans ?_
  have : ∀ i ∈ Finset.range n, ∑ g ∈ Finset.Icc 1 (n - i), ((F i g).card : ℝ)
      ≤ (∑ g ∈ Finset.Icc 1 n, c b g) * (2 * b) ^ n := by
    intro i hi
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum (hF1 i (Finset.mem_range.1 hi))).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc le_rfl (Nat.sub_le _ _))
      fun g _ _ => mul_nonneg (hc g) (by positivity)
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

lemma sum_c (b n : ℕ) :
    ∑ g ∈ Finset.Icc 1 n, c b g ≤ 1 / (2 * b) + 7 * (81 / b) + n * (266 / b ^ 3) := by
  have h : ∀ g ∈ Finset.Icc 1 n, c b g ≤ ((if g = 2 then 1 / (2 * (b : ℝ)) else 0)
      + if g ∈ Finset.Icc 3 9 then 81 / (b : ℝ) else 0) + 266 / b ^ 3 := by
    intro g hg
    rw [Finset.mem_Icc] at hg
    have h0 : (0 : ℝ) ≤ 266 / b ^ 3 := by positivity
    have h1 : (0 : ℝ) ≤ 81 / b := by positivity
    have h2 : (0 : ℝ) ≤ 1 / (2 * b) := by positivity
    simp only [c, Finset.mem_Icc]
    split_ifs <;> first | omega | linarith
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_mem, Finset.sum_const, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    nsmul_eq_mul, Nat.add_sub_cancel]
  refine add_le_add (add_le_add ?_ ?_) le_rfl
  · split_ifs
    · exact le_rfl
    · positivity
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans
      (by simp : (Finset.Icc 3 9).card ≤ 7)

end ShortGood

open ShortGood in
theorem ShortGoodPiece_holds : ShortGoodPiece := by
  classical
  intro hH
  refine ⟨1 / 4000, by norm_num, by norm_num, 1000, fun b hb ℓ hℓ _ h2 => ?_⟩
  have hb1 : 1 ≤ b := by omega
  have hbR : (1000 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hterm : ∀ n ∈ Finset.Ico ℓ (2 * ℓ), (1 / 2 : ℝ)
      ≤ (∑ w : Fin n → Fin b × Bool, if GoodSeg w then (1 : ℝ) else 0) / (2 * b) ^ n := by
    intro n hn
    have hpow : (0 : ℝ) < (2 * b) ^ n := by positivity
    have hnb : (n : ℝ) ≤ b / 2000 := by
      have h3 : n ≤ 2 * ℓ := (Finset.mem_Ico.1 hn).2.le
      have h4 : (n : ℝ) ≤ 2 * ℓ := by exact_mod_cast h3
      linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsmall : (n : ℝ) * ∑ g ∈ Finset.Icc 1 n, c b g ≤ 1 / 2 := by
      refine (mul_le_mul_of_nonneg_left (sum_c b n) hn0).trans ?_
      have h5 : (n : ℝ) / b ≤ 1 / 2000 := by
        rw [div_le_iff₀ hb0]
        linarith
      have h6 : (0 : ℝ) ≤ n / b := by positivity
      have h7 : (1 : ℝ) / b ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) hbR
      have e : (n : ℝ) * (1 / (2 * b) + 7 * (81 / b) + n * (266 / b ^ 3))
          = (1135 / 2) * (n / b) + 266 * (n / b) ^ 2 * (1 / b) := by
        field_simp
        ring
      rw [e]
      have h8 : (n / b : ℝ) ^ 2 ≤ (1 / 2000) ^ 2 := pow_le_pow_left₀ h6 h5 2
      have h9 : (n / b : ℝ) ^ 2 * (1 / b) ≤ (1 / 2000) ^ 2 * (1 / 1000) :=
        mul_le_mul h8 h7 (by positivity) (by positivity)
      linarith
    have hbad := (card_not_good (n := n) hH hb1).trans
      (mul_le_mul_of_nonneg_right hsmall hpow.le)
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → Fin b × Bool))) GoodSeg
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_bool, mul_comm b 2] at htot
    have htotR : ((Finset.univ.filter fun w : Fin n → Fin b × Bool => GoodSeg w).card : ℝ)
        + ((Finset.univ.filter fun w : Fin n → Fin b × Bool => ¬GoodSeg w).card : ℝ)
        = (2 * b) ^ n := by exact_mod_cast htot
    rw [Finset.sum_boole, le_div_iff₀ hpow]
    linarith
  unfold meanSeg
  rw [le_div_iff₀ hℓ0]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, two_mul, Nat.add_sub_cancel, mul_comm]

end ArwThreshold
