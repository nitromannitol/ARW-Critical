/-
`TiltDomPiece` (l.1850-1854 of the source): given `X_j = x` and the extinction time, the states
next to `X_j` dominate the law `p(x, ·)` tilted by a geometric factor.

A path is split at its first step; this gives the mass of the paths with `X_j = x`, weighted by a
function of a neighbouring state, as the tilted law weighted by a nondecreasing density. The
correlation inequality for two nondecreasing functions then gives the domination.
-/
import PairedD1.Parity.LogCostCut

open scoped ENNReal NNReal

namespace ArwPaired.Parity

namespace TiltDomProof

/-- Two nondecreasing functions are positively correlated. -/
lemma correlation (t h g : ℕ → ℝ≥0∞) (hh : Monotone h) (hg : Monotone g) :
    (∑' y, t y * h y) * (∑' y, t y * g y) ≤ (∑' y, t y * h y * g y) * ∑' y, t y := by
  have two : ∀ a b c d : ℝ≥0∞, a ≤ b → c ≤ d → a * d + b * c ≤ a * c + b * d := by
    intro a b c d hab hcd
    obtain ⟨e, rfl⟩ := le_iff_exists_add.1 hab
    obtain ⟨f, rfl⟩ := le_iff_exists_add.1 hcd
    calc a * (c + f) + (a + e) * c ≤ a * (c + f) + (a + e) * c + e * f := le_self_add
      _ = a * c + (a + e) * (c + f) := by ring
  set F : ℕ → ℕ → ℝ≥0∞ := fun y z => t y * t z * (h y * g z) with hF
  set G : ℕ → ℕ → ℝ≥0∞ := fun y z => t y * t z * (h y * g y) with hG
  have hL : (∑' y, t y * h y) * (∑' y, t y * g y) = ∑' y, ∑' z, F y z := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun y => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    simp only [hF]; ring
  have hR : (∑' y, t y * h y * g y) * (∑' y, t y) = ∑' y, ∑' z, G y z := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun y => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    simp only [hG]; ring
  have key : (∑' y, ∑' z, F y z) + (∑' y, ∑' z, F z y) ≤
      (∑' y, ∑' z, G y z) + (∑' y, ∑' z, G z y) := by
    rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun y => ?_
    rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun z => ?_
    have e1 : F y z + F z y = t y * t z * (h y * g z + h z * g y) := by simp only [hF]; ring
    have e2 : G y z + G z y = t y * t z * (h y * g y + h z * g z) := by simp only [hG]; ring
    rw [e1, e2]
    refine mul_le_mul_right ?_ _
    rcases le_total y z with hyz | hzy
    · exact two _ _ _ _ (hh hyz) (hg hyz)
    · calc h y * g z + h z * g y = h z * g y + h y * g z := add_comm _ _
        _ ≤ h z * g z + h y * g y := two _ _ _ _ (hh hzy) (hg hzy)
        _ = h y * g y + h z * g z := add_comm _ _
  rw [ENNReal.tsum_comm (f := fun y z => F z y), ENNReal.tsum_comm (f := fun y z => G z y),
    ← two_mul, ← two_mul] at key
  rw [hL, hR]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 key

/-! ### Transition numbers -/

lemma hasSum_gen (y : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    HasSum (fun z => (offspring y z : ℝ) * a ^ z) ((1 / (2 - a)) ^ y) := by
  rcases y with _ | m
  · rw [pow_zero]
    have : (fun z => (offspring 0 z : ℝ) * a ^ z) = fun z => if z = 0 then (1 : ℝ) else 0 := by
      funext z
      rw [offspring_zero]
      split_ifs with h <;> simp [h]
    rw [this]
    exact hasSum_ite_eq 0 1
  · have hr : ‖a / 2‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      linarith
    have h0 := (hasSum_choose_mul_geometric_of_norm_lt_one m hr).mul_left ((1 / 2 : ℝ) ^ (m + 1))
    have e1 : (1 / 2 : ℝ) ^ (m + 1) * (1 / (1 - a / 2) ^ (m + 1)) = (1 / (2 - a)) ^ (m + 1) := by
      rw [show (1 : ℝ) - a / 2 = (2 - a) / 2 by ring]
      have h2 : (2 - a) ≠ 0 := by linarith
      simp only [div_pow, one_pow]
      field_simp
    rw [e1] at h0
    have e2 : (fun z => (offspring (m + 1) z : ℝ) * a ^ z) =
        fun z => (1 / 2 : ℝ) ^ (m + 1) * (((z + m).choose m : ℝ) * (a / 2) ^ z) := by
      funext z
      have hc : (m + 1 + z - 1).choose z = (z + m).choose m := by
        rw [show m + 1 + z - 1 = z + m by omega, Nat.choose_symm_add]
      rw [offspring, ite_eq_right (Nat.succ_ne_zero m), hc]
      push_cast
      rw [div_pow a, div_pow (1 : ℝ), one_pow, pow_add]
      ring
    rw [e2]
    exact h0

/-- One step satisfies detailed balance with weights `1/x` on positive states. -/
lemma offspring_rev {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (offspring x y : ℝ≥0∞) * y = offspring y x * x := by
  have h : offspring x y * (y : ℝ≥0) = offspring y x * (x : ℝ≥0) := by
    obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
    have hn : (a + 1 + (b + 1) - 1).choose (b + 1) * (b + 1) =
        (b + 1 + (a + 1) - 1).choose (a + 1) * (a + 1) := by
      rw [show a + 1 + (b + 1) - 1 = a + b + 1 by omega,
        show b + 1 + (a + 1) - 1 = a + b + 1 by omega,
        ← Nat.add_one_mul_choose_eq, ← Nat.add_one_mul_choose_eq, Nat.choose_symm_add]
    have hn' := congrArg (Nat.cast (R := ℝ≥0)) hn
    rw [Nat.cast_mul, Nat.cast_mul] at hn'
    rw [offspring, offspring, ite_eq_right (Nat.succ_ne_zero a), ite_eq_right (Nat.succ_ne_zero b),
      div_mul_eq_mul_div, div_mul_eq_mul_div, hn', add_comm (a + 1) (b + 1)]
  have := congrArg (ENNReal.ofNNReal) h
  simpa using this

lemma iter_zero_left (l y : ℕ) : offspringIter l 0 y = if y = 0 then 1 else 0 := by
  induction l generalizing y with
  | zero => simp [offspringIter, eq_comm]
  | succ l ih =>
    rw [offspringIter, tsum_eq_single 0 (fun z hz => by simp [ih, hz])]
    rw [ih, ite_eq_left rfl, one_mul, offspring_zero]
    split_ifs <;> simp

/-- The first step of `l + 1` steps. -/
lemma iter_first (l x y : ℕ) :
    offspringIter (l + 1) x y = ∑' z, (offspring x z : ℝ≥0∞) * offspringIter l z y := by
  induction l generalizing y with
  | zero =>
    have h1 : offspringIter 1 x y = offspring x y := by
      rw [offspringIter, tsum_eq_single x (fun z hz => by simp [offspringIter, Ne.symm hz])]
      simp [offspringIter]
    rw [h1, tsum_eq_single y (fun z hz => by simp [offspringIter, hz])]
    simp [offspringIter]
  | succ l ih =>
    rw [offspringIter]
    have e1 : ∀ w, offspringIter (l + 1) x w * offspring w y =
        ∑' z, (offspring x z : ℝ≥0∞) * (offspringIter l z w * offspring w y) := by
      intro w
      rw [ih w, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun z => mul_assoc _ _ _
    rw [tsum_congr e1, ENNReal.tsum_comm]
    refine tsum_congr fun z => ?_
    rw [ENNReal.tsum_mul_left]
    rfl

lemma iter_rev (l : ℕ) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    offspringIter l x y * y = offspringIter l y x * x := by
  induction l generalizing x y with
  | zero =>
    by_cases h : x = y
    · subst h; rfl
    · simp [offspringIter, h, Ne.symm h]
  | succ l ih =>
    rw [iter_first l y x, ← ENNReal.tsum_mul_right]
    rw [show offspringIter (l + 1) x y = ∑' z, offspringIter l x z * offspring z y from rfl,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun z => ?_
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · rw [offspring_zero, ite_eq_right (by omega), iter_zero_left l x, ite_eq_right (by omega)]
      simp
    · calc offspringIter l x z * (offspring z y : ℝ≥0∞) * y
          = offspringIter l x z * ((offspring z y : ℝ≥0∞) * y) := mul_assoc _ _ _
        _ = offspringIter l x z * ((offspring y z : ℝ≥0∞) * z) := by rw [offspring_rev hz hy]
        _ = (offspring y z : ℝ≥0∞) * (offspringIter l x z * z) := by ring
        _ = (offspring y z : ℝ≥0∞) * (offspringIter l z x * x) := by rw [ih hx hz]
        _ = (offspring y z : ℝ≥0∞) * offspringIter l z x * x := by ring

/-! ### Paths split at the first step -/

lemma pathWeight_cons (s a : ℕ) (Y : Fin (s + 1) → ℕ) :
    pathWeight (s + 1) (Fin.cons (α := fun _ => ℕ) a Y) = offspring a (Y 0) * pathWeight s Y := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  congr 1

lemma extinct_cons (k s a : ℕ) (Y : Fin (s + 1) → ℕ) :
    ExtinctAt k (s + 1) (Fin.cons (α := fun _ => ℕ) a Y) ↔
      a = k ∧ k ≠ 0 ∧ ExtinctAt (Y 0) s Y := by
  constructor
  · rintro ⟨h0, h⟩
    rw [Fin.cons_zero] at h0
    subst h0
    refine ⟨rfl, ?_, rfl, fun j => ?_⟩
    · intro ha
      have := (h 0).1 (by rw [Fin.cons_zero]; exact ha)
      exact absurd (congrArg Fin.val this) (by simp)
    · have := h j.succ
      rw [Fin.cons_succ, ← Fin.succ_last, Fin.succ_inj] at this
      exact this
  · rintro ⟨rfl, ha, -, h⟩
    refine ⟨Fin.cons_zero _ _, fun j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Fin.cons_zero]
      constructor
      · intro h'; exact absurd h' ha
      · intro h'; exact absurd (congrArg Fin.val h') (by simp)
    · rw [Fin.cons_succ, ← Fin.succ_last, Fin.succ_inj]
      exact h i

open Classical in
lemma first_step (k s : ℕ) (F : (Fin (s + 2) → ℕ) → ℝ≥0∞) :
    ∑' X : Fin (s + 2) → ℕ,
        (if ExtinctAt k (s + 1) X then (pathWeight (s + 1) X : ℝ≥0∞) * F X else 0) =
      if k = 0 then 0 else
        ∑' z, (offspring k z : ℝ≥0∞) *
          ∑' Y : Fin (s + 1) → ℕ,
            if ExtinctAt z s Y then
              (pathWeight s Y : ℝ≥0∞) * F (Fin.cons (α := fun _ => ℕ) k Y) else 0 := by
  rw [← (Fin.consEquiv (fun _ : Fin (s + 2) => ℕ)).tsum_eq, ENNReal.tsum_prod']
  have e : ∀ (a : ℕ) (Y : Fin (s + 1) → ℕ),
      Fin.consEquiv (fun _ : Fin (s + 2) => ℕ) (a, Y) = Fin.cons (α := fun _ => ℕ) a Y :=
    fun _ _ => rfl
  rw [tsum_eq_single k (fun a ha => by
    refine ENNReal.tsum_eq_zero.2 fun Y => ?_
    rw [e, ite_eq_right]
    rw [extinct_cons]
    exact fun h => ha h.1)]
  by_cases hk : k = 0
  · rw [ite_eq_left hk]
    refine ENNReal.tsum_eq_zero.2 fun Y => ?_
    rw [e, ite_eq_right]
    rw [extinct_cons]
    exact fun h => h.2.1 hk
  rw [ite_eq_right hk]
  have hR : ∀ z : ℕ, (offspring k z : ℝ≥0∞) *
        (∑' Y : Fin (s + 1) → ℕ, if ExtinctAt z s Y then
          (pathWeight s Y : ℝ≥0∞) * F (Fin.cons (α := fun _ => ℕ) k Y) else 0) =
      ∑' Y : Fin (s + 1) → ℕ, if ExtinctAt z s Y then
        (offspring k z : ℝ≥0∞) *
          ((pathWeight s Y : ℝ≥0∞) * F (Fin.cons (α := fun _ => ℕ) k Y)) else 0 := by
    intro z
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun Y => by rw [mul_ite, mul_zero]
  rw [tsum_congr hR, ENNReal.tsum_comm]
  refine tsum_congr fun Y => ?_
  rw [tsum_eq_single (Y 0) (fun z hz => by
    rw [ite_eq_right]
    exact fun h => hz h.1.symm), e]
  by_cases h : ExtinctAt (Y 0) s Y
  · rw [ite_eq_left h, ite_eq_left ((extinct_cons _ _ _ _).2 ⟨rfl, hk, h⟩), pathWeight_cons,
      ENNReal.coe_mul, mul_assoc]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((extinct_cons _ _ _ _).1 h').2.2)]

/-! ### The extinction time -/

open Classical in
lemma ext_eq (k s : ℕ) : extinctionProb k s =
    ∑' X : Fin (s + 1) → ℕ, if ExtinctAt k s X then (pathWeight s X : ℝ≥0∞) else 0 := by
  unfold extinctionProb
  exact tsum_congr fun X => by congr

lemma ext_zero (k : ℕ) : extinctionProb k 0 = if k = 0 then 1 else 0 := by
  classical
  have e1 : ∀ i j : Fin (0 + 1), i = j := fun i j => Fin.ext (by omega)
  have h : ∀ X : Fin 1 → ℕ, ExtinctAt k 0 X ↔ k = 0 ∧ X 0 = 0 := by
    intro X
    constructor
    · rintro ⟨h0, h⟩
      have : X 0 = 0 := (h 0).2 (e1 _ _)
      exact ⟨h0 ▸ this, this⟩
    · rintro ⟨hk, h0⟩
      refine ⟨h0.trans hk.symm, fun j => ?_⟩
      rw [e1 j 0, h0]
      exact iff_of_true rfl (e1 _ _)
  rw [ext_eq, ← (Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq,
    tsum_eq_single 0 (fun n hn => by
      rw [ite_eq_right]
      rw [h]
      exact fun h' => hn (by simpa using h'.2))]
  simp [h, pathWeight]

lemma ext_succ (k s : ℕ) : extinctionProb k (s + 1) =
    if k = 0 then 0 else ∑' z, (offspring k z : ℝ≥0∞) * extinctionProb z s := by
  classical
  have h := first_step k s (fun _ => 1)
  simp only [mul_one] at h
  rw [ext_eq, h]
  simp only [← ext_eq]

lemma aSeq_nonneg (l : ℕ) : 0 ≤ aSeq l := by unfold aSeq; positivity

lemma aSeq_le_one (l : ℕ) : aSeq l ≤ 1 := by
  unfold aSeq
  rw [div_le_one (by positivity)]
  linarith

lemma aSeq_mono (l : ℕ) : aSeq l ≤ aSeq (l + 1) := by
  unfold aSeq
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

lemma aSeq_step (l : ℕ) : 1 / (2 - aSeq l) = aSeq (l + 1) := by
  unfold aSeq
  have h1 : (l : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (l : ℝ) + 1 + 1 ≠ 0 := by positivity
  have h3 : (2 : ℝ) - l / (l + 1) = (l + 1 + 1) / (l + 1) := by field_simp; ring
  rw [h3, one_div_div]
  push_cast
  ring

lemma ext_closed (m y : ℕ) :
    extinctionProb y (m + 1) = ENNReal.ofReal (aSeq (m + 1) ^ y - aSeq m ^ y) := by
  induction m generalizing y with
  | zero =>
    rw [ext_succ]
    have h1 : aSeq (0 + 1) = 1 / 2 := by norm_num [aSeq]
    have h0 : aSeq 0 = 0 := by simp [aSeq]
    rw [h1, h0]
    split_ifs with hy
    · simp [hy]
    rw [tsum_eq_single 0 (fun z hz => by rw [ext_zero, ite_eq_right hz, mul_zero])]
    rw [ext_zero, ite_eq_left rfl, mul_one, zero_pow hy, sub_zero, ← ENNReal.ofReal_coe_nnreal]
    congr 1
    rw [offspring, ite_eq_right hy]
    simp
  | succ m ih =>
    rw [ext_succ]
    split_ifs with hy
    · simp [hy]
    have hA := hasSum_gen y (aSeq_nonneg (m + 1)) (aSeq_le_one (m + 1))
    have hB := hasSum_gen y (aSeq_nonneg m) (aSeq_le_one m)
    rw [aSeq_step] at hA hB
    have hD := hA.sub hB
    have hnn : ∀ z, 0 ≤ (offspring y z : ℝ) * aSeq (m + 1) ^ z - (offspring y z : ℝ) * aSeq m ^ z :=
      fun z => sub_nonneg.2 (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (aSeq_nonneg m) (aSeq_mono m) z) (NNReal.coe_nonneg _))
    rw [← hD.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hD.summable]
    refine tsum_congr fun z => ?_
    rw [ih z, ← mul_sub, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

/-! ### The mass of the paths with `X_j = x` -/

lemma pathVal_cons_succ (s a n : ℕ) (Y : Fin (s + 1) → ℕ) :
    pathVal (Fin.cons (α := fun _ => ℕ) a Y) (n + 1) = pathVal Y n := by
  unfold pathVal
  by_cases h : n < s + 1
  · rw [dite_eq_left (Nat.succ_lt_succ h), dite_eq_left h]
    exact Fin.cons_succ (α := fun _ => ℕ) a Y ⟨n, h⟩
  · rw [dite_eq_right (by omega), dite_eq_right h]

lemma pathVal_cons_zero (s a : ℕ) (Y : Fin (s + 1) → ℕ) :
    pathVal (Fin.cons (α := fun _ => ℕ) a Y) 0 = a := by
  unfold pathVal
  rw [dite_eq_left (Nat.succ_pos _)]
  exact Fin.cons_zero (α := fun _ => ℕ) a Y

lemma pathVal_zero {s : ℕ} (Y : Fin (s + 1) → ℕ) : pathVal Y 0 = Y 0 := by
  unfold pathVal
  rw [dite_eq_left (Nat.succ_pos _)]
  rfl

open Classical in
lemma nbr_eq (k s j x n : ℕ) (g : ℕ → ℝ≥0∞) : nbrMass k s j x n g =
    ∑' X : Fin (s + 1) → ℕ, if ExtinctAt k s X then
      (pathWeight s X : ℝ≥0∞) * (if pathVal X j = x then g (pathVal X n) else 0) else 0 := by
  unfold nbrMass
  refine tsum_congr fun X => ?_
  by_cases h1 : ExtinctAt k s X <;> by_cases h2 : pathVal X j = x <;> simp [h1, h2]

/-- A state `x ≥ 1` is not met by a path from `0`. -/
lemma nbr_from_zero (s j x n : ℕ) (hx : 1 ≤ x) (g : ℕ → ℝ≥0∞) : nbrMass 0 s j x n g = 0 := by
  classical
  rw [nbr_eq]
  refine ENNReal.tsum_eq_zero.2 fun X => ?_
  by_cases h : ExtinctAt 0 s X
  swap
  · rw [ite_eq_right h]
  have hs : s = 0 := by
    have := (h.2 0).1 h.1
    have := congrArg Fin.val this
    simpa using this.symm
  have hz : pathVal X j = 0 := by
    unfold pathVal
    split_ifs with hj
    · have hj0 : (⟨j, hj⟩ : Fin (s + 1)) = 0 := Fin.ext (show j = 0 by omega)
      rw [hj0]
      exact h.1
    · rfl
  rw [ite_eq_left h, ite_eq_right (by omega), mul_zero]

lemma nbr_step (k s j x n : ℕ) (hx : 1 ≤ x) (g : ℕ → ℝ≥0∞) :
    nbrMass k (s + 1) (j + 1) x (n + 1) g = ∑' z, (offspring k z : ℝ≥0∞) * nbrMass z s j x n g := by
  classical
  rw [nbr_eq, first_step]
  simp only [pathVal_cons_succ]
  simp only [← nbr_eq]
  split_ifs with hk
  · subst hk
    symm
    refine ENNReal.tsum_eq_zero.2 fun z => ?_
    rw [offspring_zero]
    split_ifs with hz
    · rw [hz, nbr_from_zero _ _ _ _ hx, mul_zero]
    · simp
  · rfl

lemma nbr_step_zero (k s j x : ℕ) (hx : 1 ≤ x) (g : ℕ → ℝ≥0∞) :
    nbrMass k (s + 1) (j + 1) x 0 g =
      g k * ∑' z, (offspring k z : ℝ≥0∞) * nbrMass z s j x 0 (fun _ => 1) := by
  classical
  rw [nbr_eq, first_step]
  simp only [pathVal_cons_succ, pathVal_cons_zero]
  split_ifs with hk
  · subst hk
    symm
    rw [mul_eq_zero]
    refine Or.inr (ENNReal.tsum_eq_zero.2 fun z => ?_)
    rw [offspring_zero]
    split_ifs with hz
    · rw [hz, nbr_from_zero _ _ _ _ hx, mul_zero]
    · simp
  · rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [nbr_eq]
    conv_rhs => rw [mul_left_comm]
    congr 1
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun Y => ?_
    split_ifs <;> simp [mul_comm]

lemma nbr_start (k s x : ℕ) (hx : 1 ≤ x) :
    nbrMass k s 0 x 0 (fun _ => 1) = if k = x then extinctionProb x s else 0 := by
  classical
  rw [nbr_eq]
  split_ifs with hk
  · subst hk
    rw [ext_eq]
    refine tsum_congr fun X => ?_
    split_ifs with h h'
    · rw [mul_one]
    · exact absurd ((pathVal_zero X).trans h.1) h'
    · rfl
  · refine ENNReal.tsum_eq_zero.2 fun X => ?_
    split_ifs with h h'
    · exact absurd ((pathVal_zero X).symm.trans h') (fun e => hk (h.1.symm.trans e))
    · rw [mul_zero]
    · rfl

lemma nbr_start_next (k s x : ℕ) (hx : 1 ≤ x) (g : ℕ → ℝ≥0∞) :
    nbrMass k (s + 1) 0 x 1 g =
      if k = x then ∑' y, (offspring x y : ℝ≥0∞) * extinctionProb y s * g y else 0 := by
  classical
  rw [nbr_eq, first_step]
  simp only [pathVal_cons_succ, pathVal_cons_zero]
  simp only [pathVal_zero]
  by_cases hk : k = x
  swap
  · rw [ite_eq_right hk]
    split_ifs
    · rfl
    refine ENNReal.tsum_eq_zero.2 fun z => ?_
    rw [mul_eq_zero]
    refine Or.inr (ENNReal.tsum_eq_zero.2 fun Y => ?_)
    simp
  subst hk
  rw [ite_eq_right (by omega), ite_eq_left rfl]
  refine tsum_congr fun z => ?_
  rw [mul_assoc, ext_eq, ← ENNReal.tsum_mul_right]
  congr 1
  refine tsum_congr fun Y => ?_
  by_cases h : ExtinctAt z s Y
  · simp [h, h.1]
  · simp [h]

/-- The state after `X_j`. -/
lemma nbr_next (x : ℕ) (hx : 1 ≤ x) (g : ℕ → ℝ≥0∞) (j k s : ℕ) (h : j < s) :
    nbrMass k s j x (j + 1) g = offspringIter j k x *
      ∑' y, (offspring x y : ℝ≥0∞) * extinctionProb y (s - j - 1) * g y := by
  induction j generalizing k s with
  | zero =>
    obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [nbr_start_next k s x hx, offspringIter]
    split_ifs <;> simp
  | succ j ih =>
    obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [nbr_step k s j x (j + 1) hx, iter_first, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun z => ?_
    rw [ih z s (by omega), mul_assoc, show s + 1 - (j + 1) - 1 = s - j - 1 by omega]

/-- The state before `X_{i+1}`. -/
lemma nbr_prev (x : ℕ) (hx : 1 ≤ x) (g : ℕ → ℝ≥0∞) (i k s : ℕ) (h : i + 1 < s) :
    nbrMass k s (i + 1) x i g =
      (∑' y, offspringIter i k y * (offspring y x : ℝ≥0∞) * g y) *
        extinctionProb x (s - i - 1) := by
  induction i generalizing k s with
  | zero =>
    obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [nbr_step_zero k s 0 x hx]
    have h1 : ∑' y, offspringIter 0 k y * (offspring y x : ℝ≥0∞) * g y = offspring k x * g k := by
      rw [tsum_eq_single k (fun y hy => by simp [offspringIter, Ne.symm hy])]
      simp [offspringIter]
    have h2 : ∑' z, (offspring k z : ℝ≥0∞) * nbrMass z s 0 x 0 (fun _ => 1) =
        offspring k x * extinctionProb x s := by
      rw [tsum_eq_single x (fun z hz => by rw [nbr_start z s x hx, ite_eq_right hz, mul_zero])]
      rw [nbr_start x s x hx, ite_eq_left rfl]
    rw [h1, h2, show s + 1 - 0 - 1 = s by omega]
    ring
  | succ i ih =>
    obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [nbr_step k s (i + 1) x i hx]
    have e : ∀ z, (offspring k z : ℝ≥0∞) * nbrMass z s (i + 1) x i g =
        (∑' y, (offspring k z : ℝ≥0∞) * offspringIter i z y * ((offspring y x : ℝ≥0∞) * g y)) *
          extinctionProb x (s - i - 1) := by
      intro z
      rw [ih z s (by omega), ← mul_assoc, ← ENNReal.tsum_mul_left]
      congr 1
      exact tsum_congr fun y => by ring
    rw [tsum_congr e, ENNReal.tsum_mul_right, ENNReal.tsum_comm,
      show s + 1 - (i + 1) - 1 = s - i - 1 by omega]
    congr 1
    refine tsum_congr fun y => ?_
    rw [ENNReal.tsum_mul_right, ← iter_first, mul_assoc]

/-! ### The domination -/

lemma dom_of_form {k s j x n h : ℕ} (K : ℝ≥0∞) (d : ℕ → ℝ≥0∞) (hd : Monotone d)
    (form : ∀ g : ℕ → ℝ≥0∞, nbrMass k s j x n g =
      K * ∑' y, ENNReal.ofReal (tiltWeight x h y) * d y * g y) :
    Dominates k s j x n h := by
  intro g hg
  rw [form, form]
  simp only [mul_one]
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_right (correlation _ d g hd hg) K

lemma tilt_ofReal (x h y : ℕ) (hh : 1 ≤ h) :
    ENNReal.ofReal (tiltWeight x h y) = offspring x y * ENNReal.ofReal (aSeq (h - 1) ^ y) := by
  have e : ((h : ℝ) - 1) / h = aSeq (h - 1) := by
    unfold aSeq
    rw [Nat.cast_sub hh]
    push_cast
    rw [sub_add_cancel]
  unfold tiltWeight
  rw [e, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

lemma dom_next {k s j x : ℕ} (hjs : j < s) (hx : 1 ≤ x) :
    Dominates k s j x (j + 1) (s - j) := by
  obtain ⟨q, hq⟩ : ∃ q, s - j = q + 1 := ⟨s - j - 1, by omega⟩
  have hq' : s - j - 1 = q := by omega
  -- the density of the next state with respect to the tilted law
  have dens : ∃ d : ℕ → ℝ≥0∞, Monotone d ∧ ∀ y,
      extinctionProb y q = ENNReal.ofReal (aSeq q ^ y) * d y := by
    rcases q with _ | m
    · refine ⟨fun _ => 1, monotone_const, fun y => ?_⟩
      have h0 : aSeq 0 = 0 := by simp [aSeq]
      rw [ext_zero, h0, mul_one]
      split_ifs with hy
      · simp [hy]
      · simp [zero_pow hy]
    · set r : ℝ := aSeq m / aSeq (m + 1) with hr
      have hpos : 0 < aSeq (m + 1) := by unfold aSeq; positivity
      have hr0 : 0 ≤ r := div_nonneg (aSeq_nonneg m) hpos.le
      have hr1 : r ≤ 1 := (div_le_one hpos).2 (aSeq_mono m)
      refine ⟨fun y => ENNReal.ofReal (1 - r ^ y), fun a b hab => ?_, fun y => ?_⟩
      · exact ENNReal.ofReal_le_ofReal (by
          have := pow_le_pow_of_le_one hr0 hr1 hab
          linarith)
      · rw [ext_closed, ← ENNReal.ofReal_mul (pow_nonneg hpos.le y), mul_sub, mul_one, ← mul_pow,
          hr, mul_div_cancel₀ _ hpos.ne']
  obtain ⟨d, hd, he⟩ := dens
  refine dom_of_form (offspringIter j k x) d hd fun g => ?_
  rw [nbr_next x hx g j k s hjs, hq']
  congr 1
  refine tsum_congr fun y => ?_
  rw [tilt_ofReal x (s - j) y (by omega), show s - j - 1 = q from hq', he y]
  simp only [mul_assoc]

lemma dom_prev (hit : IterateOne) {k s j x : ℕ} (hk : k = 1 ∨ k = 2) (hj : 1 ≤ j) (hjs : j < s)
    (hx : 1 ≤ x) : Dominates k s j x (j - 1) j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · intro g hg
    have ht : ∀ f : ℕ → ℝ≥0∞, ∑' y, ENNReal.ofReal (tiltWeight x (0 + 1) y) * f y =
        offspring x 0 * f 0 := by
      intro f
      rw [tsum_eq_single 0 (fun y hy => by simp [tiltWeight, zero_pow hy])]
      simp [tiltWeight]
    have ht1 : ∑' y, ENNReal.ofReal (tiltWeight x (0 + 1) y) = offspring x 0 := by
      simpa using ht (fun _ => 1)
    have hf : ∀ f : ℕ → ℝ≥0∞, nbrMass k s (0 + 1) x 0 f =
        offspring k x * f k * extinctionProb x (s - 0 - 1) := by
      intro f
      rw [nbr_prev x hx f 0 k s hjs]
      congr 1
      rw [tsum_eq_single k (fun y hy => by simp [offspringIter, Ne.symm hy])]
      simp [offspringIter]
    rw [ht g, ht1, hf, hf, mul_one]
    calc (offspring k x : ℝ≥0∞) * extinctionProb x (s - 0 - 1) * (offspring x 0 * g 0)
        ≤ offspring k x * extinctionProb x (s - 0 - 1) * (offspring x 0 * g k) :=
          mul_le_mul_right (mul_le_mul_right (hg (Nat.zero_le k)) _) _
      _ = offspring k x * g k * extinctionProb x (s - 0 - 1) * offspring x 0 := by ring
  have hk1 : 1 ≤ k := by omega
  have hapos : 0 < aSeq i := by
    unfold aSeq
    have : (0 : ℝ) < i := by exact_mod_cast hi
    positivity
  have dens : ∃ d : ℕ → ℝ≥0∞, Monotone d ∧ ∀ y,
      offspringIter i y k = ENNReal.ofReal (aSeq i ^ y) * d y := by
    obtain ⟨-, -, -, h1, h2⟩ := hit i hi
    rcases hk with rfl | rfl
    · refine ⟨fun y => ENNReal.ofReal ((y : ℝ) / (aSeq i * ((i : ℝ) + 1) ^ 2)),
        fun a b hab => ?_, fun y => ?_⟩
      · refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by exact_mod_cast hab) ?_)
        positivity
      · rw [h1 y, ENNReal.ofReal_mul (pow_nonneg hapos.le y)]
    · refine ⟨fun y => ENNReal.ofReal ((y : ℝ) / ((i : ℝ) + 1) ^ 2 +
          ((Nat.choose y 2 : ℕ) : ℝ) / (aSeq i ^ 2 * ((i : ℝ) + 1) ^ 4)),
        fun a b hab => ?_, fun y => ?_⟩
      · refine ENNReal.ofReal_le_ofReal (add_le_add
          (div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity))
          (div_le_div_of_nonneg_right
            (by exact_mod_cast Nat.choose_le_choose 2 hab) (by positivity)))
      · rw [h2 y, ENNReal.ofReal_mul (pow_nonneg hapos.le y)]
  obtain ⟨d, hd, he⟩ := dens
  have hx0 : (x : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show x ≠ 0 by omega)
  have hxt : (x : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top x
  have swap : ∀ y, offspringIter i k y * (offspring y x : ℝ≥0∞) =
      (k : ℝ≥0∞) * (x : ℝ≥0∞)⁻¹ * (offspring x y * offspringIter i y k) := by
    intro y
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · rw [offspring_zero, ite_eq_right (by omega), iter_zero_left i k, ite_eq_right (by omega)]
      simp
    have hy0 : (y : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (show y ≠ 0 by omega)
    have hyt : (y : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top y
    have key : offspringIter i k y * (offspring y x : ℝ≥0∞) * x =
        k * (offspring x y * offspringIter i y k) := by
      refine (ENNReal.mul_left_inj hy0 hyt).1 ?_
      calc offspringIter i k y * (offspring y x : ℝ≥0∞) * x * y
          = (offspringIter i k y * y) * ((offspring y x : ℝ≥0∞) * x) := by ring
        _ = (offspringIter i y k * k) * ((offspring x y : ℝ≥0∞) * y) := by
            rw [iter_rev i hk1 hy, offspring_rev hy hx]
        _ = k * (offspring x y * offspringIter i y k) * y := by ring
    calc offspringIter i k y * (offspring y x : ℝ≥0∞)
        = offspringIter i k y * (offspring y x : ℝ≥0∞) * x * (x : ℝ≥0∞)⁻¹ := by
          rw [mul_assoc _ (x : ℝ≥0∞), ENNReal.mul_inv_cancel hx0 hxt, mul_one]
      _ = (k : ℝ≥0∞) * (x : ℝ≥0∞)⁻¹ * (offspring x y * offspringIter i y k) := by
          rw [key]; ring
  refine dom_of_form ((k : ℝ≥0∞) * (x : ℝ≥0∞)⁻¹ * extinctionProb x (s - i - 1)) d hd fun g => ?_
  have e : ∀ y, offspringIter i k y * (offspring y x : ℝ≥0∞) * g y =
      (k : ℝ≥0∞) * (x : ℝ≥0∞)⁻¹ *
        (ENNReal.ofReal (tiltWeight x (i + 1) y) * d y * g y) := by
    intro y
    rw [swap y, he y, tilt_ofReal x (i + 1) y (by omega), Nat.add_sub_cancel]
    ring
  rw [nbr_prev x hx g i k s hjs, tsum_congr e, ENNReal.tsum_mul_left]
  ring

end TiltDomProof

open TiltDomProof in
theorem TiltDomPiece_holds : TiltDomPiece := fun hit _k hk _s _j _x hj hjs hx =>
  ⟨dom_next hjs hx, dom_prev hit hk hj hjs hx⟩

end ArwPaired.Parity
