/-
The charge problem on a finite set: the Green matrix is at least half the
identity, and the complementarity problem has exactly one solution.  The lower
bound is proved with the partial sums of the Green series and the fact that one
step of the walk does not increase the `ℓ²` norm.
-/
import D4.Pieces.Heat
import D4.Proofs.Shared.Green4
import Sandpile.Support.Iterate

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The transition probabilities in dimension four. -/
local notation "p" => Sandpile.heatKernel 4

/-- One step of the walk applied to a finitely supported function `u` gives
`‖u - Pu‖² ≤ 2 ⟨u, u - Pu⟩`, on any finite set of sites. -/
private lemma C01_charge_step (u : Z4 → ℝ) (s : Finset Z4) (hu : ∀ z ∉ s, u z = 0)
    (F : Finset Z4) :
    ∑ z ∈ F, (u z - ∑' y, p 1 z y * u y) ^ 2 ≤
      2 * ∑ z ∈ s, u z * (u z - ∑' y, p 1 z y * u y) := by
  have p0 : ∀ z y, 0 ≤ p 1 z y := fun z y => Sandpile.heatKernel_nonneg _ _ _
  set T : Z4 → ℝ := fun z => ∑' y, p 1 z y * u y with hT
  change ∑ z ∈ F, (u z - T z) ^ 2 ≤ 2 * ∑ z ∈ s, u z * (u z - T z)
  have Ts : ∀ z, T z = ∑ y ∈ s, p 1 z y * u y := fun z =>
    tsum_eq_sum fun y hy => by rw [hu y hy, mul_zero]
  have mass : ∀ z, ∑' y, p 1 z y = 1 := fun z => Sandpile.tsum_heatKernel (by norm_num) 1 z
  have sum1 : ∀ z, Summable fun y => p 1 z y := fun z => by
    simpa using Sandpile.summable_heatKernel_mul 1 z (fun _ => (1 : ℝ))
  have sum2 : ∀ y, Summable fun z => p 1 z y := fun y =>
    (sum1 y).congr fun z => Sandpile.heatKernel_symm _ _ _
  have mass2 : ∀ y, ∑' z, p 1 z y = 1 := fun y => by
    rw [← mass y]
    exact tsum_congr fun z => Sandpile.heatKernel_symm _ _ _
  have jensen : ∀ z, T z ^ 2 ≤ ∑ y ∈ s, p 1 z y * u y ^ 2 := by
    intro z
    have h1 : ∑ y ∈ s, p 1 z y ≤ 1 :=
      ((sum1 z).sum_le_tsum s fun y _ => p0 z y).trans_eq (mass z)
    have h2 : 0 ≤ ∑ y ∈ s, p 1 z y * u y ^ 2 :=
      Finset.sum_nonneg fun y _ => mul_nonneg (p0 z y) (sq_nonneg _)
    have h3 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := fun y => p 1 z y * u y)
      (f := fun y => p 1 z y) (g := fun y => p 1 z y * u y ^ 2) (fun y _ => p0 z y)
      (fun y _ => mul_nonneg (p0 z y) (sq_nonneg _)) (fun y _ => le_of_eq (by ring))
    rw [Ts z]
    exact h3.trans (mul_le_of_le_one_left h2 h1)
  have sumR : Summable fun z => ∑ y ∈ s, p 1 z y * u y ^ 2 :=
    summable_sum fun y _ => (sum2 y).mul_right _
  have sumT2 : Summable fun z => T z ^ 2 :=
    Summable.of_nonneg_of_le (fun z => sq_nonneg _) jensen sumR
  have contraction : ∑' z, T z ^ 2 ≤ ∑ y ∈ s, u y ^ 2 := by
    refine (sumT2.tsum_le_tsum jensen sumR).trans_eq ?_
    rw [Summable.tsum_finsetSum fun y _ => (sum2 y).mul_right _]
    exact Finset.sum_congr rfl fun y _ => by rw [tsum_mul_right, mass2, one_mul]
  have sumu : Summable fun z => u z ^ 2 :=
    summable_of_ne_finset_zero (s := s) fun z hz => by rw [hu z hz]; ring
  have sumuT : Summable fun z => u z * T z :=
    summable_of_ne_finset_zero (s := s) fun z hz => by rw [hu z hz, zero_mul]
  have eu : ∑' z, u z ^ 2 = ∑ z ∈ s, u z ^ 2 :=
    tsum_eq_sum fun z hz => by rw [hu z hz]; ring
  have euT : ∑' z, u z * T z = ∑ z ∈ s, u z * T z :=
    tsum_eq_sum fun z hz => by rw [hu z hz, zero_mul]
  have e : (fun z => (u z - T z) ^ 2) = fun z => u z ^ 2 - 2 * (u z * T z) + T z ^ 2 := by
    funext z
    ring
  have sumw : Summable fun z => (u z - T z) ^ 2 := by
    rw [e]
    exact (sumu.sub (sumuT.mul_left 2)).add sumT2
  have total : ∑' z, (u z - T z) ^ 2 =
      ∑ z ∈ s, u z ^ 2 - 2 * ∑ z ∈ s, u z * T z + ∑' z, T z ^ 2 := by
    rw [e, (sumu.sub (sumuT.mul_left 2)).tsum_add sumT2, sumu.tsum_sub (sumuT.mul_left 2),
      tsum_mul_left, eu, euT]
  have rhs : ∑ z ∈ s, u z * (u z - T z) = ∑ z ∈ s, u z ^ 2 - ∑ z ∈ s, u z * T z := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  have := sumw.sum_le_tsum F fun z _ => sq_nonneg _
  rw [total] at this
  rw [rhs]
  linarith

/-- `G_Q ≥ I / 2` as a quadratic form. -/
private lemma C01_charge_coercive (Q : Finset Z4) (q : Z4 → ℝ) :
    (∑ x ∈ Q, q x ^ 2) / 2 ≤ ∑ x ∈ Q, q x * greenOn Q q x := by
  set P : ℕ → Z4 → ℝ := fun k z => ∑ y ∈ Q, p k z y * q y with hP
  set S : ℕ → Z4 → ℝ := fun n z => ∑ k ∈ Finset.range n, P k z with hS
  have P0 : ∀ z, P 0 z = if z ∈ Q then q z else 0 := by
    intro z
    have : ∀ y, p 0 z y = if z = y then (1 : ℝ) else 0 := fun y => rfl
    simp only [P, this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
  have key : ∀ n, ∑ x ∈ Q, (q x - P n x) ^ 2 ≤
      2 * ∑ x ∈ Q, q x * (2 * S n x - S (n + n) x) := by
    intro n
    set B : Finset Z4 := Q.biUnion fun y =>
      (Finset.range (n + 1)).biUnion fun k => Sandpile.boxFinset y k with hB
    have supp : ∀ k ≤ n, ∀ z ∉ B, P k z = 0 := by
      intro k hk z hz
      refine Finset.sum_eq_zero fun y hy => ?_
      have : p k z y = 0 := by
        by_contra h
        have h' : Sandpile.heatKernel 4 k y z ≠ 0 := by
          rwa [Sandpile.heatKernel_symm]
        refine hz (Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_biUnion.2
          ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), ?_⟩⟩)
        exact Sandpile.mem_boxFinset (Sandpile.heatKernel_support k y h')
      rw [this, zero_mul]
    have QB : Q ⊆ B := by
      intro x hx
      refine Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_biUnion.2
        ⟨0, Finset.mem_range.2 (Nat.succ_pos n), ?_⟩⟩
      have h' : Sandpile.heatKernel 4 0 x x ≠ 0 := by
        change (if x = x then (1 : ℝ) else 0) ≠ 0
        simp
      exact Sandpile.mem_boxFinset (Sandpile.heatKernel_support 0 x h')
    have Ssupp : ∀ z ∉ B, S n z = 0 := fun z hz =>
      Finset.sum_eq_zero fun k hk => supp k (Finset.mem_range.1 hk).le z hz
    -- moving the walk onto `P k`
    have move : ∀ a k z, ∑' w, p a z w * P k w = P (a + k) z := by
      intro a k z
      have hs : ∀ y ∈ Q, Summable fun w => p a z w * (p k w y * q y) := fun y _ =>
        Sandpile.summable_heatKernel_mul a z _
      simp only [P, Finset.mul_sum]
      rw [Summable.tsum_finsetSum hs]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp_rw [← mul_assoc]
      rw [tsum_mul_right, shared_heat4_add]
    have one : ∀ z, ∑' y, p 1 z y * S n y = ∑ k ∈ Finset.range n, P (k + 1) z := by
      intro z
      simp only [S, Finset.mul_sum]
      rw [Summable.tsum_finsetSum fun k _ => Sandpile.summable_heatKernel_mul 1 z _]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [move, add_comm]
    have w : ∀ z, S n z - ∑' y, p 1 z y * S n y = P 0 z - P n z := by
      intro z
      rw [one]
      simp only [S]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_range_sub' (fun k => P k z) n
    have h := C01_charge_step (S n) B Ssupp Q
    change ∑ z ∈ Q, (S n z - ∑' y, p 1 z y * S n y) ^ 2 ≤
      2 * ∑ z ∈ B, S n z * (S n z - ∑' y, p 1 z y * S n y) at h
    simp_rw [w] at h
    have lhs : ∑ z ∈ Q, (P 0 z - P n z) ^ 2 = ∑ x ∈ Q, (q x - P n x) ^ 2 :=
      Finset.sum_congr rfl fun x hx => by rw [P0, ite_eq_left hx]
    have first : ∑ z ∈ B, S n z * P 0 z = ∑ x ∈ Q, q x * S n x := by
      simp_rw [P0, mul_ite, mul_zero]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 QB]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    have shift : ∀ x, ∑ z ∈ B, p n x z * S n z = ∑ k ∈ Finset.range n, P (n + k) x := by
      intro x
      have fin : ∑' z, p n x z * S n z = ∑ z ∈ B, p n x z * S n z :=
        tsum_eq_sum fun z hz => by rw [Ssupp z hz, mul_zero]
      rw [← fin]
      simp only [S, Finset.mul_sum]
      rw [Summable.tsum_finsetSum fun k _ => Sandpile.summable_heatKernel_mul n x _]
      exact Finset.sum_congr rfl fun k _ => move n k x
    have second : ∑ z ∈ B, S n z * P n z =
        ∑ x ∈ Q, q x * ∑ k ∈ Finset.range n, P (n + k) x := by
      have e : ∀ z, S n z * P n z = ∑ x ∈ Q, q x * (p n x z * S n z) := by
        intro z
        simp only [P, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have : p n z x = p n x z := Sandpile.heatKernel_symm _ _ _
        rw [this]
        ring
      simp_rw [e]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum, shift]
    have rhs : ∑ z ∈ B, S n z * (P 0 z - P n z) =
        ∑ x ∈ Q, q x * (2 * S n x - S (n + n) x) := by
      simp_rw [mul_sub (S n _)]
      rw [Finset.sum_sub_distrib, first, second, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have : S (n + n) x = S n x + ∑ k ∈ Finset.range n, P (n + k) x :=
        Finset.sum_range_add (fun k => P k x) n n
      rw [this]
      ring
    rw [lhs, rhs] at h
    exact h
  -- the limit
  have limP : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 0) := by
    intro x
    have h : Tendsto (fun n => ∑ y ∈ Q, p n x y * q y) atTop (𝓝 (∑ y ∈ Q, 0 * q y)) :=
      tendsto_finsetSum _ fun y _ =>
        (shared_heat4_summable x y).tendsto_atTop_zero.mul_const _
    simpa using h
  have limS : ∀ x, Tendsto (fun n => S n x) atTop (𝓝 (greenOn Q q x)) := by
    intro x
    have h : Tendsto (fun n => ∑ y ∈ Q, (∑ k ∈ Finset.range n, p k x y) * q y) atTop
        (𝓝 (∑ y ∈ Q, greenM x y * q y)) :=
      tendsto_finsetSum _ fun y _ =>
        (shared_heat4_summable x y).hasSum.tendsto_sum_nat.mul_const _
    refine h.congr fun n => ?_
    simp only [S, P]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_mul _ _ _
  have limS2 : ∀ x, Tendsto (fun n => S (n + n) x) atTop (𝓝 (greenOn Q q x)) := fun x =>
    (limS x).comp (tendsto_atTop_mono (fun n => Nat.le_add_left n n) tendsto_id)
  have limL : Tendsto (fun n => ∑ x ∈ Q, (q x - P n x) ^ 2) atTop (𝓝 (∑ x ∈ Q, q x ^ 2)) := by
    refine tendsto_finsetSum _ fun x _ => ?_
    have := ((tendsto_const_nhds (x := q x)).sub (limP x)).pow 2
    rwa [sub_zero] at this
  have limR : Tendsto (fun n => 2 * ∑ x ∈ Q, q x * (2 * S n x - S (n + n) x)) atTop
      (𝓝 (2 * ∑ x ∈ Q, q x * greenOn Q q x)) := by
    refine (tendsto_finsetSum _ fun x _ => ?_).const_mul 2
    have := (((limS x).const_mul 2).sub (limS2 x)).const_mul (q x)
    rwa [show 2 * greenOn Q q x - greenOn Q q x = greenOn Q q x by ring] at this
  have := le_of_tendsto_of_tendsto' limL limR key
  linarith

/-- A function which is nonnegative to first order to the right of zero has a
nonnegative linear coefficient. -/
private lemma C01_charge_small (a b ε : ℝ) (hb : 0 ≤ b) (hε : 0 < ε)
    (h : ∀ t, 0 < t → t ≤ ε → 0 ≤ t * a + t ^ 2 * b) : 0 ≤ a := by
  by_contra ha
  have ha' : 0 < -a := by linarith [not_le.1 ha]
  have hb1 : 0 < b + 1 := by linarith
  set t := min ε (-a / (b + 1)) with ht
  have ht0 : 0 < t := lt_min hε (div_pos ha' hb1)
  have h1 : t * (b + 1) ≤ -a := (le_div_iff₀ hb1).1 (min_le_right _ _)
  have h2 := h t ht0 (min_le_left _ _)
  have h3 : a + t * b < 0 := by linarith
  have h4 := mul_neg_of_pos_of_neg ht0 h3
  nlinarith

theorem C01_charge_holds : C01_charge := by
  intro Q H
  have coer := C01_charge_coercive Q
  -- the solutions are unique
  have uniq : ∀ q q', IsCharge Q H q → IsCharge Q H q' → q = q' := by
    intro q q' h h'
    have hd : (∑ x ∈ Q, (q x - q' x) ^ 2) / 2 ≤
        ∑ x ∈ Q, (q x - q' x) * greenOn Q (fun x => q x - q' x) x := coer _
    have hg : ∀ x, greenOn Q (fun x => q x - q' x) x = greenOn Q q x - greenOn Q q' x := by
      intro x
      simp only [greenOn, mul_sub, Finset.sum_sub_distrib]
    have hle : ∑ x ∈ Q, (q x - q' x) * greenOn Q (fun x => q x - q' x) x ≤ 0 := by
      refine Finset.sum_nonpos fun x hx => ?_
      obtain ⟨h0, hH, hc⟩ := h.2 x hx
      obtain ⟨h0', hH', hc'⟩ := h'.2 x hx
      rw [hg]
      nlinarith [mul_nonneg h0 (sub_nonneg.2 hH'), mul_nonneg h0' (sub_nonneg.2 hH)]
    have hsq : ∑ x ∈ Q, (q x - q' x) ^ 2 ≤ 0 := by linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (q x - q' x)).1
      (le_antisymm hsq (Finset.sum_nonneg fun x _ => sq_nonneg _))
    funext x
    by_cases hx : x ∈ Q
    · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (hzero x hx))
    · rw [h.1 x hx, h'.1 x hx]
  -- a solution exists: the minimiser of the quadratic functional
  have ex : ∃ q, IsCharge Q H q := by
    set A : ℝ := ∑ x ∈ Q, |H x| with hA
    have A0 : 0 ≤ A := Finset.sum_nonneg fun x _ => abs_nonneg _
    set R : ℝ := 4 * A + 1 with hR
    set F : (Z4 → ℝ) → ℝ := fun q =>
      (∑ x ∈ Q, q x * greenOn Q q x) / 2 - ∑ x ∈ Q, H x * q x with hF
    set K : Set (Z4 → ℝ) :=
      Set.univ.pi fun x => Set.Icc 0 (if x ∈ Q then R else 0) with hK
    have Kc : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    have K0 : (0 : Z4 → ℝ) ∈ K := by
      intro x _
      refine ⟨le_rfl, ?_⟩
      change (0 : ℝ) ≤ if x ∈ Q then R else 0
      split <;> linarith
    have Fc : Continuous F := by
      refine ((continuous_finsetSum _ fun x _ => (continuous_apply x).mul
        (continuous_finsetSum _ fun y _ =>
          continuous_const.mul (continuous_apply y))).div_const 2).sub
        (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_apply x))
    obtain ⟨q, hqK, hmin⟩ := Kc.exists_isMinOn ⟨0, K0⟩ Fc.continuousOn
    have q0 : ∀ x, 0 ≤ q x := fun x => (hqK x (Set.mem_univ x)).1
    have qout : ∀ x ∉ Q, q x = 0 := by
      intro x hx
      have h := (hqK x (Set.mem_univ x)).2
      rw [ite_eq_right hx] at h
      exact le_antisymm h (q0 x)
    have Fq : F q ≤ 0 := by
      have h := isMinOn_iff.1 hmin 0 K0
      have F0 : F 0 = 0 := by simp [F]
      rwa [F0] at h
    have qR : ∀ x ∈ Q, q x < R := by
      intro x hx
      obtain ⟨m, hm, hmax⟩ := Q.exists_max_image q ⟨x, hx⟩
      have h1 : ∑ y ∈ Q, H y * q y ≤ A * q m := by
        rw [hA, Finset.sum_mul]
        exact Finset.sum_le_sum fun y hy =>
          mul_le_mul (le_abs_self _) (hmax y hy) (q0 y) (abs_nonneg _)
      have h2 : q m ^ 2 ≤ ∑ y ∈ Q, q y ^ 2 :=
        Finset.single_le_sum (f := fun y => q y ^ 2) (fun y _ => sq_nonneg _) hm
      have h3 := coer q
      have h4 : (∑ y ∈ Q, q y * greenOn Q q y) / 2 - ∑ y ∈ Q, H y * q y ≤ 0 := Fq
      have h5 : q m * q m ≤ 4 * A * q m := by nlinarith
      have h6 : q m ≤ 4 * A := by
        rcases (q0 m).eq_or_lt with h | h
        · rw [← h]
          linarith
        · exact le_of_mul_le_mul_right h5 h
      linarith [hmax x hx]
    refine ⟨q, qout, fun x hx => ?_⟩
    set g : ℝ := greenOn Q q x with hg
    set Gxx : ℝ := greenM x x with hGxx
    have Gxx0 : 0 ≤ Gxx := shared_green4_nonneg x x
    have vary : ∀ t, -q x ≤ t → q x + t ≤ R → 0 ≤ t * (g - H x) + t ^ 2 * (Gxx / 2) := by
      intro t ht1 ht2
      set r : Z4 → ℝ := fun y => q y + if y = x then t else 0 with hr
      have rK : r ∈ K := by
        intro y _
        by_cases hy : y = x
        · rw [hy]
          change q x + (if x = x then t else 0) ∈ Set.Icc 0 (if x ∈ Q then R else 0)
          rw [ite_eq_left rfl, ite_eq_left hx]
          exact ⟨by linarith, ht2⟩
        · change q y + (if y = x then t else 0) ∈ Set.Icc 0 (if y ∈ Q then R else 0)
          rw [ite_eq_right hy, add_zero]
          exact hqK y (Set.mem_univ y)
      have gr : ∀ z, greenOn Q r z = greenOn Q q z + greenM z x * t := by
        intro z
        simp only [greenOn, r, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', ite_eq_left hx]
      have e1 : ∑ z ∈ Q, r z * greenOn Q r z =
          (∑ z ∈ Q, q z * greenOn Q q z) + 2 * t * g + t ^ 2 * Gxx := by
        have sym : ∑ z ∈ Q, q z * (greenM z x * t) = t * g := by
          rw [hg, greenOn, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by
            rw [shared_green4_symm z x]; ring
        have pt : ∑ z ∈ Q, (if z = x then t else 0) * (greenOn Q q z + greenM z x * t) =
            t * (g + Gxx * t) := by
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq', ite_eq_left hx, ← hg, ← hGxx]
        calc ∑ z ∈ Q, r z * greenOn Q r z
            = ∑ z ∈ Q, (q z * greenOn Q q z + q z * (greenM z x * t) +
                (if z = x then t else 0) * (greenOn Q q z + greenM z x * t)) :=
              Finset.sum_congr rfl fun z _ => by rw [gr]; simp only [r]; ring
          _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sym, pt]
              ring
      have e2 : ∑ z ∈ Q, H z * r z = (∑ z ∈ Q, H z * q z) + H x * t := by
        simp only [r, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', ite_eq_left hx]
      have h := isMinOn_iff.1 hmin r rK
      simp only [F] at h
      rw [e1, e2] at h
      nlinarith
    have hR0 : 0 < R - q x := by linarith [qR x hx]
    have up : 0 ≤ g - H x := by
      refine C01_charge_small _ (Gxx / 2) (R - q x) (by linarith) hR0 fun t ht0 ht => ?_
      exact vary t (by linarith [q0 x]) (by linarith)
    refine ⟨q0 x, by linarith, ?_⟩
    rcases (q0 x).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · have down : 0 ≤ -(g - H x) := by
        refine C01_charge_small _ (Gxx / 2) (q x) (by linarith) h fun t ht0 ht => ?_
        have := vary (-t) (by linarith) (by linarith [qR x hx])
        rw [neg_mul, neg_sq] at this
        rwa [mul_neg]
      have : g - H x = 0 := by linarith
      rw [this, mul_zero]
  have spec : IsCharge Q H (charge Q H) := by
    unfold charge
    rw [dite_eq_left ex]
    exact ex.choose_spec
  exact ⟨coer, spec, fun q hq => uniq q _ hq spec⟩

end D4
