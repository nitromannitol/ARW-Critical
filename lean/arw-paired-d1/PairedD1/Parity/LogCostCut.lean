/-
`LogCostPiece` (l.1831-1865 of the source) cut into three statements, with the proof that they are
enough.

* `RatLower` (l.1832-1833): on a path that dies out, `log W` is at least the sum over the rounded
  indices of the two logarithms;
* `TiltDomPiece` (l.1850-1854): given `X_j = x` and the extinction time, the neighbouring states
  dominate the tilted law;
* `RatMeanPiece` (l.1855-1865): with the tilt and the mean of `1/X_j`, the term of one index has
  mean at least `-C (1/j + 1/(s-j))`.

The sum over `j`, the summability of `log W` and the finite number of preimages are proved here.
-/
import PairedD1.Parity.Statements
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Harmonic.Bounds

open scoped ENNReal NNReal

namespace ArwPaired.Parity

/-! ### The three statements -/

/-- The state of a path at time `n`, and `0` after its end. -/
def pathVal {s : ℕ} (X : Fin (s + 1) → ℕ) (n : ℕ) : ℕ := if h : n < s + 1 then X ⟨n, h⟩ else 0

/-- The two logarithms of the index `j` (l.1833), and `0` if the state at `j` is not rounded. -/
noncomputable def ratTerm {s : ℕ} (f : ℕ → ZMod 2) (j : ℕ) (X : Fin (s + 1) → ℕ) : ℝ :=
  if (pathVal X j : ZMod 2) ≠ f j then
    Real.log (((pathVal X j : ℝ) + pathVal X (j - 1)) / (2 * ((pathVal X j : ℝ) + 1))) +
      Real.log (((pathVal X j : ℝ) + pathVal X (j + 1)) / (2 * pathVal X j))
  else 0

/-- The unnormalized integrand of the mean of `ratTerm` on the extinction time `s`. -/
noncomputable def ratWeight (k s : ℕ) (f : ℕ → ZMod 2) (j : ℕ) (X : Fin (s + 1) → ℕ) : ℝ := by
  classical
  exact if ExtinctAt k s X then (pathWeight s X : ℝ) * ratTerm f j X else 0

/-- l.1832-1833. -/
def RatLower : Prop :=
  ∀ k s : ℕ, 1 ≤ k → ∀ (f : ℕ → ZMod 2) (X : Fin (s + 1) → ℕ), ExtinctAt k s X →
    ∑ j ∈ Finset.Ico 1 s, ratTerm f j X ≤
      Real.log ((pathWeight s (roundUp s f X) : ℝ) / pathWeight s X)

/-- The mass of the paths from `k` that die out at time `s` and have `X_j = x`, weighted by a
function of the state at time `n`. -/
noncomputable def nbrMass (k s j x n : ℕ) (g : ℕ → ℝ≥0∞) : ℝ≥0∞ := by
  classical
  exact ∑' X : Fin (s + 1) → ℕ,
    if ExtinctAt k s X ∧ pathVal X j = x then (pathWeight s X : ℝ≥0∞) * g (pathVal X n) else 0

/-- Given `X_j = x` and `τ = s`, the state at time `n` dominates the law `p(x, ·)` tilted by
`a_{h-1}^y`; both sides are written without normalization. -/
def Dominates (k s j x n h : ℕ) : Prop :=
  ∀ g : ℕ → ℝ≥0∞, Monotone g →
    nbrMass k s j x n (fun _ => 1) * (∑' y, ENNReal.ofReal (tiltWeight x h y) * g y) ≤
      nbrMass k s j x n g * ∑' y, ENNReal.ofReal (tiltWeight x h y)

/-- l.1850-1854: the next state dominates the tilt with `h = s - j`, the previous one the tilt
with `h = j`. -/
def TiltDom : Prop :=
  ∀ k : ℕ, (k = 1 ∨ k = 2) → ∀ s j x : ℕ, 1 ≤ j → j < s → 1 ≤ x →
    Dominates k s j x (j + 1) (s - j) ∧ Dominates k s j x (j - 1) j

def TiltDomPiece : Prop := IterateOne → TiltDom

/-- l.1855-1865: the mean of the term of one index. -/
def RatMean : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, (k = 1 ∨ k = 2) → ∀ s j : ℕ, 1 ≤ j → j < s → ∀ f : ℕ → ZMod 2,
    Summable (ratWeight k s f j) →
      -C * (1 / (j : ℝ) + 1 / ((s : ℝ) - j)) * (extinctionProb k s).toReal ≤
        ∑' X, ratWeight k s f j X

def RatMeanPiece : Prop := TiltDom → TiltMean → InverseMean → RatMean

/-! ### The paths -/

namespace LogCostCut

lemma offspring_tsum (x : ℕ) : ∑' y, (offspring x y : ℝ≥0∞) = 1 := by
  rcases x with _ | m
  · simp only [offspring_zero]
    rw [tsum_eq_single 0 (fun y hy => by simp [hy])]
    simp
  · have h : HasSum (fun y => offspring (m + 1) y) (1 : ℝ≥0) := by
      rw [← NNReal.hasSum_coe]
      have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
      have h0 := (hasSum_choose_mul_geometric_of_norm_lt_one m hr).mul_left ((1 / 2 : ℝ) ^ (m + 1))
      have e1 : (1 / 2 : ℝ) ^ (m + 1) * (1 / (1 - 1 / 2) ^ (m + 1)) = 1 := by
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        rw [mul_one_div, div_self (by positivity)]
      rw [e1] at h0
      have e2 : (fun y => ((offspring (m + 1) y : ℝ≥0) : ℝ)) =
          fun y => (1 / 2 : ℝ) ^ (m + 1) * (((y + m).choose m : ℝ) * (1 / 2) ^ y) := by
        funext y
        have hc : (m + 1 + y - 1).choose y = (y + m).choose m := by
          rw [show m + 1 + y - 1 = y + m by omega, Nat.choose_symm_add]
        rw [offspring, ite_eq_right (Nat.succ_ne_zero m), hc]
        push_cast
        rw [div_pow, div_pow, one_pow, one_pow, pow_add]
        ring
      rw [e2]
      simpa using h0
    rw [← ENNReal.coe_tsum h.summable, h.tsum_eq, ENNReal.coe_one]

lemma pathWeight_snoc (s : ℕ) (X : Fin (s + 1) → ℕ) (y : ℕ) :
    pathWeight (s + 1) (Fin.snoc (α := fun _ => ℕ) X y) =
      pathWeight s X * offspring (X (Fin.last s)) y := by
  unfold pathWeight
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]

lemma paths_total (k s : ℕ) :
    ∑' X : Fin (s + 1) → ℕ, (if X 0 = k then (pathWeight s X : ℝ≥0∞) else 0) = 1 := by
  induction s with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq]
    rw [tsum_eq_single k (fun n hn => by simp [hn])]
    simp [pathWeight]
  | succ s ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (s + 2) => ℕ)).tsum_eq, ENNReal.tsum_prod',
      ENNReal.tsum_comm]
    conv_rhs => rw [← ih]
    refine tsum_congr fun X => ?_
    have h0 : ∀ y : ℕ, (Fin.snoc (α := fun _ => ℕ) X y : Fin (s + 2) → ℕ) 0 = X 0 := by
      intro y
      rw [show (0 : Fin (s + 2)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
    have hterm : ∀ y : ℕ,
        (if (Fin.snocEquiv (fun _ : Fin (s + 2) => ℕ) (y, X)) 0 = k then
          (pathWeight (s + 1) (Fin.snocEquiv (fun _ : Fin (s + 2) => ℕ) (y, X)) : ℝ≥0∞) else 0) =
        (if X 0 = k then (pathWeight s X : ℝ≥0∞) else 0) * (offspring (X (Fin.last s)) y) := by
      intro y
      have e : Fin.snocEquiv (fun _ : Fin (s + 2) => ℕ) (y, X) =
          Fin.snoc (α := fun _ => ℕ) X y := rfl
      rw [e, h0, pathWeight_snoc]
      split_ifs
      · rw [ENNReal.coe_mul]
      · rw [zero_mul]
    rw [tsum_congr hterm, ENNReal.tsum_mul_left, offspring_tsum, mul_one]

lemma extinct_le (k s : ℕ) : extinctionProb k s ≤ 1 := by
  classical
  rw [extinctionProb, ← paths_total k s]
  refine ENNReal.tsum_le_tsum fun X => ?_
  split_ifs with h h'
  · exact le_rfl
  · exact absurd h.1 h'
  · exact zero_le
  · exact le_rfl

lemma extinct_round {k s : ℕ} {f : ℕ → ZMod 2} {X : Fin (s + 1) → ℕ} (h : ExtinctAt k s X) :
    ExtinctAt k s (roundUp s f X) := by
  classical
  refine ⟨?_, fun j => ?_⟩
  · unfold roundUp
    rw [ite_eq_right (by simp), h.1]
  · unfold roundUp
    split_ifs with hc
    · constructor
      · intro h0
        exact h0.elim
      · intro hj
        have := hc.2.1
        rw [hj, Fin.val_last] at this
        omega
    · exact h.2 j

lemma rounded_total (k s : ℕ) (f : ℕ → ZMod 2)
    [DecidablePred fun X : Fin (s + 1) → ℕ => ExtinctAt k s X] :
    ∑' X : Fin (s + 1) → ℕ,
      (if ExtinctAt k s X then (pathWeight s (roundUp s f X) : ℝ≥0∞) else 0) ≠ ⊤ := by
  classical
  let Φ : (Fin (s + 1) → ℕ) → (Fin (s + 1) → ℕ) × (Fin (s + 1) → Bool) :=
    fun X => (roundUp s f X, fun j => decide (roundUp s f X j ≠ X j))
  have hΦ : Function.Injective Φ := by
    intro X Y h
    funext j
    have h1 : roundUp s f X j = roundUp s f Y j := congrFun (congrArg Prod.fst h) j
    have h2 : decide (roundUp s f X j ≠ X j) = decide (roundUp s f Y j ≠ Y j) :=
      congrFun (congrArg Prod.snd h) j
    rw [decide_eq_decide] at h2
    have hX : roundUp s f X j = X j ∨ roundUp s f X j = X j + 1 := by
      unfold roundUp; split_ifs <;> simp
    have hY : roundUp s f Y j = Y j ∨ roundUp s f Y j = Y j + 1 := by
      unfold roundUp; split_ifs <;> simp
    omega
  let G : (Fin (s + 1) → ℕ) × (Fin (s + 1) → Bool) → ℝ≥0∞ :=
    fun p => if p.1 0 = k then (pathWeight s p.1 : ℝ≥0∞) else 0
  have h1 : ∑' X : Fin (s + 1) → ℕ,
      (if ExtinctAt k s X then (pathWeight s (roundUp s f X) : ℝ≥0∞) else 0) ≤
      ∑' X, G (Φ X) := by
    refine ENNReal.tsum_le_tsum fun X => ?_
    split_ifs with h
    · have := (extinct_round (f := f) h).1
      simp only [G, Φ, this, ite_true, le_refl]
    · exact zero_le
  have h2 := h1.trans (ENNReal.tsum_comp_le_tsum_of_injective hΦ G)
  have h3 : ∑' p, G p = (Fintype.card (Fin (s + 1) → Bool) : ℝ≥0∞) := by
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    have : ∀ b : Fin (s + 1) → Bool, ∑' a, G (a, b) = 1 := fun _ => paths_total k s
    rw [tsum_congr this, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [h3] at h2
  exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) h2

lemma pathVal_pos {k s : ℕ} {X : Fin (s + 1) → ℕ} (h : ExtinctAt k s X) {n : ℕ} (hn : n < s) :
    1 ≤ pathVal X n := by
  have hn' : n < s + 1 := by omega
  rw [pathVal, dite_eq_left hn', Nat.one_le_iff_ne_zero]
  intro h0
  have := congrArg Fin.val ((h.2 _).1 h0)
  simp only [Fin.val_last] at this
  omega

lemma ratTerm_ge {k s : ℕ} {X : Fin (s + 1) → ℕ} (h : ExtinctAt k s X) (f : ℕ → ZMod 2) {j : ℕ}
    (hj : 1 ≤ j) (hjs : j < s) : -(2 * Real.log 2) ≤ ratTerm f j X := by
  have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold ratTerm
  split_ifs
  swap
  · linarith
  have hx : (1 : ℝ) ≤ pathVal X j := by exact_mod_cast pathVal_pos h hjs
  have hy : (1 : ℝ) ≤ pathVal X (j - 1) := by
    exact_mod_cast pathVal_pos h (show j - 1 < s by omega)
  have hz : (0 : ℝ) ≤ pathVal X (j + 1) := Nat.cast_nonneg _
  have hlog : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have a : Real.log (1 / 2) ≤
      Real.log (((pathVal X j : ℝ) + pathVal X (j - 1)) / (2 * ((pathVal X j : ℝ) + 1))) := by
    refine Real.log_le_log (by norm_num) ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have b : Real.log (1 / 2) ≤
      Real.log (((pathVal X j : ℝ) + pathVal X (j + 1)) / (2 * pathVal X j)) := by
    refine Real.log_le_log (by norm_num) ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  rw [hlog] at a b
  linarith

/-- The harmonic sums of the two ends. -/
lemma sum_inv_le (s : ℕ) (hs : 2 ≤ s) :
    ∑ j ∈ Finset.Ico 1 s, (1 / (j : ℝ) + 1 / ((s : ℝ) - j)) ≤ 4 * Real.log (2 * s) := by
  have hrefl : ∑ j ∈ Finset.Ico 1 s, 1 / ((s : ℝ) - j) = ∑ j ∈ Finset.Ico 1 s, 1 / (j : ℝ) := by
    refine Finset.sum_nbij' (fun j => s - j) (fun j => s - j) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_Ico] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      rw [Nat.cast_sub (by omega)]
  have hharm : ∑ j ∈ Finset.Ico 1 s, 1 / (j : ℝ) = (harmonic (s - 1) : ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range, harmonic]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_div, add_comm]
  rw [Finset.sum_add_distrib, hrefl, hharm]
  have h1 := harmonic_le_one_add_log (s - 1)
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have h2 : Real.log ((s - 1 : ℕ) : ℝ) ≤ Real.log (2 * s) := by
    have hpos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < s - 1 by omega)
    refine Real.log_le_log hpos ?_
    have : ((s - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 1
    linarith
  have h3 : (1 : ℝ) ≤ Real.log (2 * s) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  linarith

end LogCostCut

end ArwPaired.Parity

namespace ArwPaired

open Parity Parity.LogCostCut

/-- `LogCostPiece` from the three statements. -/
theorem LogCostPiece_of_cuts (hlow : RatLower) (hdom : TiltDomPiece) (hmean : RatMeanPiece) :
    LogCostPiece := by
  classical
  intro hit htilt hinv
  obtain ⟨C, hC, hm⟩ := hmean (hdom hit) htilt hinv
  refine ⟨4 * C, by positivity, fun k hk s hs f => ?_⟩
  have hk1 : 1 ≤ k := by omega
  set P := (extinctionProb k s).toReal with hP
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  set w : (Fin (s + 1) → ℕ) → ℝ := fun X => (pathWeight s X : ℝ) with hw
  set v : (Fin (s + 1) → ℕ) → ℝ := fun X => if ExtinctAt k s X then w X else 0 with hv
  set u : (Fin (s + 1) → ℕ) → ℝ :=
    fun X => if ExtinctAt k s X then w (roundUp s f X) else 0 with hu
  have hv0 : ∀ X, 0 ≤ v X := fun X => by
    simp only [hv]; split_ifs <;> simp [hw]
  have hu0 : ∀ X, 0 ≤ u X := fun X => by
    simp only [hu]; split_ifs <;> simp [hw]
  have hPt : extinctionProb k s ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (extinct_le k s)
  have hvE : ∀ X, v X =
      (if ExtinctAt k s X then (pathWeight s X : ℝ≥0∞) else 0).toReal := by
    intro X
    simp only [hv, hw]
    split_ifs <;> simp
  have huE : ∀ X, u X =
      (if ExtinctAt k s X then (pathWeight s (roundUp s f X) : ℝ≥0∞) else 0).toReal := by
    intro X
    simp only [hu, hw]
    split_ifs <;> simp
  have hvsum : Summable v := by
    rw [funext hvE]
    refine ENNReal.summable_toReal ?_
    rw [extinctionProb] at hPt
    exact hPt
  have husum : Summable u := by
    rw [funext huE]
    exact ENNReal.summable_toReal (rounded_total k s f)
  have hvP : ∑' X, v X = P := by
    rw [tsum_congr hvE, ← ENNReal.tsum_toReal_eq (fun X => by split_ifs <;> simp), hP,
      extinctionProb]
  set B : ℝ := 2 * Real.log 2 * s with hB
  have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hB0 : 0 ≤ B := by positivity
  -- the sum of the terms is below `log W`
  have hrat : ∀ X, ∑ j ∈ Finset.Ico 1 s, ratWeight k s f j X =
      v X * ∑ j ∈ Finset.Ico 1 s, ratTerm f j X := by
    intro X
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ratWeight, hv, hw]
    split_ifs <;> simp
  have hbelow : ∀ X, ∑ j ∈ Finset.Ico 1 s, ratWeight k s f j X ≤ logTerm k s f X := by
    intro X
    rw [hrat]
    simp only [logTerm, hv, hw]
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (hlow k s hk1 f X h) (NNReal.coe_nonneg _)
    · simp
  have hterm : ∀ X, ∀ j ∈ Finset.Ico 1 s, -(2 * Real.log 2) * v X ≤ ratWeight k s f j X := by
    intro X j hj
    rw [Finset.mem_Ico] at hj
    simp only [ratWeight, hv, hw]
    split_ifs with h
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (ratTerm_ge h f hj.1 hj.2) (NNReal.coe_nonneg _)
    · simp
  have hcard : ((Finset.Ico 1 s).card : ℝ) ≤ s := by
    rw [Nat.card_Ico]
    exact_mod_cast Nat.sub_le s 1
  have hsum_ge : ∀ (X) (t : Finset ℕ), t ⊆ Finset.Ico 1 s →
      -B * v X ≤ ∑ j ∈ t, ratWeight k s f j X := by
    intro X t ht
    have h1 := Finset.card_nsmul_le_sum t (fun j => ratWeight k s f j X)
      (-(2 * Real.log 2) * v X) (fun j hj => hterm X j (ht hj))
    rw [nsmul_eq_mul] at h1
    refine le_trans ?_ h1
    have htc : (t.card : ℝ) ≤ s := le_trans (by exact_mod_cast Finset.card_le_card ht) hcard
    have := mul_le_mul_of_nonneg_right htc (mul_nonneg (mul_nonneg zero_le_two h2) (hv0 X))
    rw [hB]
    nlinarith
  have hlogsum : Summable (logTerm k s f) := by
    refine Summable.of_norm_bounded (husum.add (hvsum.mul_left B)) fun X => ?_
    have hlo : -(B * v X) ≤ logTerm k s f X := by
      have := (hsum_ge X _ subset_rfl).trans (hbelow X)
      linarith
    have hhi : logTerm k s f X ≤ u X := by
      simp only [logTerm, hu, hw]
      split_ifs with h
      · set a : ℝ := (pathWeight s X : ℝ) with ha
        set b : ℝ := (pathWeight s (roundUp s f X) : ℝ) with hb
        have ha0 : 0 ≤ a := NNReal.coe_nonneg _
        have hb0 : 0 ≤ b := NNReal.coe_nonneg _
        refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_self (div_nonneg hb0 ha0)) ha0) ?_
        by_cases h0 : a = 0
        · rw [h0, zero_mul]; exact hb0
        · rw [mul_div_cancel₀ b h0]
      · exact le_rfl
    rw [Real.norm_eq_abs, abs_le]
    have := hu0 X
    have := mul_nonneg hB0 (hv0 X)
    exact ⟨by linarith, by linarith⟩
  have hjsum : ∀ j ∈ Finset.Ico 1 s, Summable (ratWeight k s f j) := by
    intro j hj
    refine Summable.of_norm_bounded (hlogsum.norm.add (hvsum.mul_left B)) fun X => ?_
    have hsplit := Finset.sum_erase_add (Finset.Ico 1 s) (fun i => ratWeight k s f i X) hj
    have hrest := hsum_ge X _ (Finset.erase_subset j (Finset.Ico 1 s))
    have hone := hsum_ge X {j} (by simpa using hj)
    rw [Finset.sum_singleton] at hone
    have hb := hbelow X
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    have := le_abs_self (logTerm k s f X)
    have := abs_nonneg (logTerm k s f X)
    have := mul_nonneg hB0 (hv0 X)
    exact ⟨by linarith, by linarith⟩
  refine ⟨hlogsum, ?_⟩
  have hmain : ∑ j ∈ Finset.Ico 1 s, ∑' X, ratWeight k s f j X ≤ ∑' X, logTerm k s f X := by
    rw [← Summable.tsum_finsetSum hjsum]
    exact Summable.tsum_le_tsum hbelow (summable_sum hjsum) hlogsum
  have heach : ∀ j ∈ Finset.Ico 1 s,
      -(C * P) * (1 / (j : ℝ) + 1 / ((s : ℝ) - j)) ≤ ∑' X, ratWeight k s f j X := by
    intro j hj
    have hj' := Finset.mem_Ico.1 hj
    have := hm k hk s j hj'.1 hj'.2 f (hjsum j hj)
    rw [← hP] at this
    linarith [this]
  have h4 := Finset.sum_le_sum heach
  rw [← Finset.mul_sum] at h4
  have h5 := mul_le_mul_of_nonneg_left (sum_inv_le s hs) (mul_nonneg hC.le hP0)
  linarith

end ArwPaired
