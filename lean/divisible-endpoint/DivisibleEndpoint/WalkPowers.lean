/-
The walk average of the bound for the sixth moment. The local times up to time `n` sum to `n`,
so every product of their power sums in the bound is at most `n` or `n ^ 2` times one power sum,
and the walk average of one power sum is bounded in the library.
-/
import DivisibleEndpoint.Statements
import RWRS.Support.LocalTimeSum
import RWRS.Support.LocalTimeClock
import RWRS.Support.BallWalk
import RWRS.External.HeatKernelBoundedDegree

namespace DivisibleEndpoint

universe u

/-- A sum inequality of Chebyshev type: for nonnegative weights which are also the values. -/
private theorem cheb {ι : Type*} (s : Finset ι) (L : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ L i) (a b : ℕ) :
    (∑ i ∈ s, L i ^ (a + 1)) * (∑ i ∈ s, L i ^ (b + 1)) ≤
      (∑ i ∈ s, L i) * (∑ i ∈ s, L i ^ (a + b + 1)) := by
  have key : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, L i * L j * ((L i ^ a - L j ^ a) * (L i ^ b - L j ^ b)) := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    refine mul_nonneg (mul_nonneg (h i hi) (h j hj)) ?_
    rcases le_total (L i) (L j) with hij | hij
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ (h i hi) hij _))
        (sub_nonpos.2 (pow_le_pow_left₀ (h i hi) hij _))
    · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (h j hj) hij _))
        (sub_nonneg.2 (pow_le_pow_left₀ (h j hj) hij _))
  have expand : ∑ i ∈ s, ∑ j ∈ s, L i * L j * ((L i ^ a - L j ^ a) * (L i ^ b - L j ^ b)) =
      2 * ((∑ i ∈ s, L i) * (∑ i ∈ s, L i ^ (a + b + 1))
        - (∑ i ∈ s, L i ^ (a + 1)) * (∑ i ∈ s, L i ^ (b + 1))) := by
    have e : ∀ i j, L i * L j * ((L i ^ a - L j ^ a) * (L i ^ b - L j ^ b)) =
        L i ^ (a + b + 1) * L j + L i * L j ^ (a + b + 1)
          - L i ^ (a + 1) * L j ^ (b + 1) - L i ^ (b + 1) * L j ^ (a + 1) := by
      intro i j; ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

variable {V : Type u} {G : SimpleGraph V} [G.LocallyFinite]

/-- The power sum of the local times over a fixed finite set of vertices. -/
private noncomputable def tsum' (B : Finset V) (n k : ℕ) (X : ℕ → V) : ℝ :=
  ∑ v ∈ B, (RWRS.localTime n v X : ℝ) ^ k

private theorem tsum'_nonneg (B : Finset V) (n k : ℕ) (X : ℕ → V) : 0 ≤ tsum' B n k X :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- The local times over a set holding all positions before time `n` sum to `n`. -/
private theorem sum_localTime (B : Finset V) (n : ℕ) (X : ℕ → V) (h : ∀ k < n, X k ∈ B) :
    ∑ v ∈ B, (RWRS.localTime n v X : ℝ) = n := by
  classical
  have h1 := Finset.card_eq_sum_card_fiberwise (f := X) (s := Finset.range n) (t := B)
    (fun k hk => h k (Finset.mem_range.1 hk))
  rw [Finset.card_range] at h1
  have h2 : ∑ v ∈ B, RWRS.localTime n v X = n := by
    conv_rhs => rw [h1]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold RWRS.localTime
    congr
  exact_mod_cast h2

private theorem powSum_nonneg (n k : ℕ) (X : ℕ → V) : 0 ≤ powSum G n X k :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (by unfold coef; positivity) _

private theorem powSum_le (hdeg : ∀ v, 1 ≤ G.degree v) (B : Finset V) (n k : ℕ) (X : ℕ → V)
    (h : ∀ j < n, X j ∈ B) : powSum G n X k ≤ tsum' B n k X := by
  classical
  unfold powSum tsum'
  refine le_trans (Finset.sum_le_sum fun v _ => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun _ _ _ => by positivity)
  · refine pow_le_pow_left₀ (by unfold coef; positivity) ?_ _
    exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hdeg v)
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
    exact h j (Finset.mem_range.1 hj)

/-- The bound `phi` on a path that stays in `B`, by single power sums. -/
private theorem phi_le (hdeg : ∀ v, 1 ≤ G.degree v) (B : Finset V) (n : ℕ) (X : ℕ → V)
    (h : ∀ j < n, X j ∈ B) (a2 a3 a4 a6 : ℝ) (h2 : 0 ≤ a2) (h4 : 0 ≤ a4) (h6 : 0 ≤ a6) :
    phi G n X a2 a3 a4 a6 ≤
      a6 * tsum' B n 6 X + (15 * (a4 * a2) + 10 * a3 ^ 2) * n * tsum' B n 5 X
        + 15 * a2 ^ 3 * (n : ℝ) ^ 2 * tsum' B n 4 X := by
  have hL : ∀ v ∈ B, (0 : ℝ) ≤ RWRS.localTime n v X := fun _ _ => Nat.cast_nonneg _
  have h1 : ∑ v ∈ B, (RWRS.localTime n v X : ℝ) = n := sum_localTime B n X h
  have c31 : tsum' B n 4 X * tsum' B n 2 X ≤ n * tsum' B n 5 X := by
    have := cheb B _ hL 3 1
    rwa [h1] at this
  have c22 : tsum' B n 3 X * tsum' B n 3 X ≤ n * tsum' B n 5 X := by
    have := cheb B _ hL 2 2
    rwa [h1] at this
  have c11 : tsum' B n 2 X * tsum' B n 2 X ≤ n * tsum' B n 3 X := by
    have := cheb B _ hL 1 1
    rwa [h1] at this
  have c21 : tsum' B n 3 X * tsum' B n 2 X ≤ n * tsum' B n 4 X := by
    have := cheb B _ hL 2 1
    rwa [h1] at this
  have cube : tsum' B n 2 X ^ 3 ≤ (n : ℝ) ^ 2 * tsum' B n 4 X :=
    calc tsum' B n 2 X ^ 3 = tsum' B n 2 X * (tsum' B n 2 X * tsum' B n 2 X) := by ring
      _ ≤ tsum' B n 2 X * (n * tsum' B n 3 X) :=
          mul_le_mul_of_nonneg_left c11 (tsum'_nonneg _ _ _ _)
      _ = n * (tsum' B n 3 X * tsum' B n 2 X) := by ring
      _ ≤ n * (n * tsum' B n 4 X) := mul_le_mul_of_nonneg_left c21 (Nat.cast_nonneg _)
      _ = (n : ℝ) ^ 2 * tsum' B n 4 X := by ring
  have le := fun k => powSum_le hdeg B n k X h
  have nn := fun k => powSum_nonneg (G := G) n k X
  have t1 : a6 * powSum G n X 6 ≤ a6 * tsum' B n 6 X := mul_le_mul_of_nonneg_left (le 6) h6
  have t2 : 15 * (a4 * powSum G n X 4) * (a2 * powSum G n X 2)
      ≤ 15 * (a4 * a2) * (n * tsum' B n 5 X) := by
    have : powSum G n X 4 * powSum G n X 2 ≤ n * tsum' B n 5 X :=
      (mul_le_mul (le 4) (le 2) (nn 2) (tsum'_nonneg _ _ _ _)).trans c31
    calc _ = 15 * (a4 * a2) * (powSum G n X 4 * powSum G n X 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have t3 : 10 * (a3 * powSum G n X 3) ^ 2 ≤ 10 * a3 ^ 2 * (n * tsum' B n 5 X) := by
    have : powSum G n X 3 * powSum G n X 3 ≤ n * tsum' B n 5 X :=
      (mul_le_mul (le 3) (le 3) (nn 3) (tsum'_nonneg _ _ _ _)).trans c22
    calc _ = 10 * a3 ^ 2 * (powSum G n X 3 * powSum G n X 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have t4 : 15 * (a2 * powSum G n X 2) ^ 3 ≤ 15 * a2 ^ 3 * ((n : ℝ) ^ 2 * tsum' B n 4 X) := by
    have : powSum G n X 2 ^ 3 ≤ (n : ℝ) ^ 2 * tsum' B n 4 X :=
      (pow_le_pow_left₀ (nn 2) (le 2) 3).trans cube
    calc _ = 15 * a2 ^ 3 * (powSum G n X 2 ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  unfold phi
  linarith

/-- The walk average of one power sum, at spectral dimension one. -/
private theorem walkExp_tsum'_le [Infinite V] (hG : G.Connected) {A : ℝ}
    (hsp : RWRS.SpectralDimensionBound G 1 A) (q : ℕ) (x : V) {n : ℕ} (hn : 1 ≤ n)
    (B : Finset V) :
    RWRS.walkExp G n x (fun X => tsum' B n (q + 1) X) ≤
      ((q + 1 : ℕ) * RWRS.Support.momConst (q + 1) * (3 * max A 1) ^ q) *
        ((n : ℝ) * Real.sqrt n ^ q) := by
  have h := RWRS.Support.sum_walkExp_localTime_rpow_le hG (d_s := 1) (A := A)
    (p := ((q + 1 : ℕ) : ℝ)) one_pos hsp (by exact_mod_cast Nat.succ_pos q) x hn B
  simp only [Real.rpow_natCast, Nat.ceil_natCast] at h
  have hq : ((q + 1 : ℕ) : ℝ) - 1 = (q : ℝ) := by push_cast; ring
  rw [hq, Real.rpow_natCast] at h
  have hc : RWRS.Support.clockH A 1 n ≤ 3 * max A 1 * Real.sqrt n := by
    have h1 := RWRS.Support.clockSum_le_of_lt_one (β := 1 / 2) (by norm_num) (by norm_num) hn
    have h2 : (n : ℝ) ^ (1 - (1 : ℝ) / 2) = Real.sqrt n := by
      rw [Real.sqrt_eq_rpow]; norm_num
    rw [h2] at h1
    have h3 : (1 + 1 / (1 - (1 : ℝ) / 2)) = 3 := by norm_num
    rw [h3] at h1
    unfold RWRS.Support.clockH
    calc max A 1 * RWRS.Support.clockSum (1 / 2) n ≤ max A 1 * (3 * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left h1 (le_trans zero_le_one (le_max_right _ _))
      _ = 3 * max A 1 * Real.sqrt n := by ring
  have hc0 : 0 ≤ RWRS.Support.clockH A 1 n :=
    zero_le_one.trans (RWRS.Support.one_le_clockH A 1 hn)
  have hm := (RWRS.Support.momConst_pos (q + 1)).le
  unfold tsum'
  rw [RWRS.Support.walkExp_finsetSum]
  refine h.trans ?_
  calc ((q + 1 : ℕ) : ℝ) * RWRS.Support.momConst (q + 1) * RWRS.Support.clockH A 1 n ^ q * n
      ≤ ((q + 1 : ℕ) : ℝ) * RWRS.Support.momConst (q + 1) *
          (3 * max A 1 * Real.sqrt n) ^ q * n := by gcongr
    _ = _ := by rw [mul_pow (3 * max A 1)]; ring

/-- **P2.** -/
theorem walkPowers_holds : WalkPowers.{u} := by
  intro V G _ _ hG d hd
  classical
  obtain ⟨A, -, hsp⟩ := RWRS.External.heatKernelBoundedDegree_of_connected hG (max d 1)
    (le_max_right _ _) (fun v => (hd v).trans (le_max_left _ _))
  have hdeg : ∀ v : V, 1 ≤ G.degree v := fun v => RWRS.Support.degree_pos hG v
  set c : ℕ → ℝ := fun q =>
    (q + 1 : ℕ) * RWRS.Support.momConst (q + 1) * (3 * max A 1) ^ q with hcdef
  have hc : ∀ q, 0 ≤ c q := fun q => by
    have := (RWRS.Support.momConst_pos (q + 1)).le
    have : (0 : ℝ) ≤ max A 1 := le_trans zero_le_one (le_max_right _ _)
    positivity
  refine ⟨c 5 + 25 * c 4 + 15 * c 3, by have := hc 3; have := hc 4; have := hc 5; positivity, ?_⟩
  intro x n hn a2 a3 a4 a6 h2 h3 h4 h6
  set B : Finset V := (RWRS.Support.finite_closedBall (G := G) x n).toFinset with hB
  let H : (ℕ → V) → ℝ := fun X =>
    a6 * tsum' B n 6 X + (15 * (a4 * a2) + 10 * a3 ^ 2) * n * tsum' B n 5 X
      + 15 * a2 ^ 3 * (n : ℝ) ^ 2 * tsum' B n 4 X
  let P : (ℕ → V) → Prop := fun X => ∀ k ≤ n, G.edist x (X k) ≤ (k : ℕ∞)
  have hcongr : RWRS.walkExp G n x (fun X => phi G n X a2 a3 a4 a6) =
      RWRS.walkExp G n x (fun X => if P X then phi G n X a2 a3 a4 a6 else 0) :=
    RWRS.Support.walkExp_congr_ball n x _ _ fun X hX => by rw [ite_eq_left (show P X from hX)]
  have hle : ∀ X : ℕ → V, (if P X then phi G n X a2 a3 a4 a6 else 0) ≤ H X := by
    intro X
    split_ifs with hX
    · refine phi_le hdeg B n X (fun j hj => ?_) a2 a3 a4 a6 h2 h4 h6
      rw [hB, Set.Finite.mem_toFinset]
      show G.edist (X j) x ≤ (n : ℕ∞)
      rw [SimpleGraph.edist_comm]
      exact (hX j hj.le).trans (by exact_mod_cast hj.le)
    · have := tsum'_nonneg B n 6 X
      have := tsum'_nonneg B n 5 X
      have := tsum'_nonneg B n 4 X
      positivity
  rw [hcongr]
  refine (RWRS.Support.walkExp_mono hle).trans ?_
  have hlin : RWRS.walkExp G n x H =
      a6 * RWRS.walkExp G n x (fun X => tsum' B n 6 X)
        + (15 * (a4 * a2) + 10 * a3 ^ 2) * n * RWRS.walkExp G n x (fun X => tsum' B n 5 X)
        + 15 * a2 ^ 3 * (n : ℝ) ^ 2 * RWRS.walkExp G n x (fun X => tsum' B n 4 X) := by
    simp only [H, RWRS.Support.walkExp_add, RWRS.Support.walkExp_const_mul]
  rw [hlin]
  set r := Real.sqrt n with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : (n : ℝ) = r ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
  have hpow : ∀ k : ℕ, (n : ℝ) ^ ((k : ℝ) / 2) = r ^ k := fun k => by
    rw [hr, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1; ring
  have h7 : (n : ℝ) ^ ((7 : ℝ) / 2) = r ^ 7 := by exact_mod_cast hpow 7
  have h9 : (n : ℝ) ^ ((9 : ℝ) / 2) = r ^ 9 := by exact_mod_cast hpow 9
  have e6 := walkExp_tsum'_le hG hsp 5 x hn B
  have e5 := walkExp_tsum'_le hG hsp 4 x hn B
  have e4 := walkExp_tsum'_le hG hsp 3 x hn B
  change _ ≤ c 5 * ((n : ℝ) * r ^ 5) at e6
  change _ ≤ c 4 * ((n : ℝ) * r ^ 4) at e5
  change _ ≤ c 3 * ((n : ℝ) * r ^ 3) at e4
  rw [h7, h9]
  have m6 := mul_le_mul_of_nonneg_left e6 h6
  have m5 := mul_le_mul_of_nonneg_left e5
    (show 0 ≤ (15 * (a4 * a2) + 10 * a3 ^ 2) * (n : ℝ) by positivity)
  have m4 := mul_le_mul_of_nonneg_left e4 (show 0 ≤ 15 * a2 ^ 3 * (n : ℝ) ^ 2 by positivity)
  refine (add_le_add (add_le_add m6 m5) m4).trans ?_
  rw [hr2]
  have hc3 := hc 3
  have hc4 := hc 4
  have hc5 := hc 5
  have s6 : 0 ≤ a6 * r ^ 7 := by positivity
  have s5 : 0 ≤ (a4 * a2 + a3 ^ 2) * r ^ 8 := by positivity
  have s4 : 0 ≤ a2 ^ 3 * r ^ 9 := by positivity
  have s3 : 0 ≤ a3 ^ 2 * r ^ 8 := by positivity
  nlinarith [mul_nonneg hc4 s6, mul_nonneg hc3 s6, mul_nonneg hc5 s5, mul_nonneg hc3 s5,
    mul_nonneg hc5 s4, mul_nonneg hc4 s4, mul_nonneg hc4 s3]

end DivisibleEndpoint
