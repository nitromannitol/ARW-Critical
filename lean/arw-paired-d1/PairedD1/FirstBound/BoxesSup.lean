/-
The suprema on the enlarged boxes have exponential tails (lines 564-572).

The enlarged box about the pair of an interval is covered by boxes of the radius of the units of
the interval. Their number is polynomial in `K` and in `t`, so the uniform estimate on each of
them, after the sites are moved to the origin, costs only logarithms.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.BoxesLocated

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The intervals of a cut into `K` parts have length at least `N / (2K)`. -/
private lemma P1_BoxesSup_cut {N K i : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N) (hi : i < K) :
    1 ≤ cutAt N K (i + 1) - cutAt N K i ∧ cutAt N K (i + 1) - cutAt N K i ≤ N ∧
      N ≤ 2 * K * (cutAt N K (i + 1) - cutAt N K i) ∧ cutAt N K (i + 1) ≤ N := by
  have hq : 2 ≤ N / K := (Nat.le_div_iff_mul_le hK).2 hN
  have hNq : N < K * (N / K + 1) := Nat.lt_mul_div_succ N hK
  have hNq' : N ≤ 2 * K * (N / K) := by
    have h1 : K * (N / K + 1) ≤ K * (2 * (N / K)) := Nat.mul_le_mul_left _ (by omega)
    have h2 : K * (2 * (N / K)) = 2 * K * (N / K) := by ring
    omega
  have h4 : cutAt N K (i + 1) ≤ N := by
    refine (Nat.div_le_div_right (Nat.mul_le_mul_right N (show i + 1 ≤ K by omega))).trans_eq ?_
    exact Nat.mul_div_cancel_left N hK
  have h5 : cutAt N K i + N / K ≤ cutAt N K (i + 1) := by
    refine (Nat.le_div_iff_mul_le hK).2 ?_
    have h6 : cutAt N K i * K ≤ i * N := Nat.div_mul_le_self _ _
    have h7 : N / K * K ≤ N := Nat.div_mul_le_self _ _
    rw [add_mul, add_mul, one_mul]
    omega
  exact ⟨by omega, by omega, hNq'.trans (Nat.mul_le_mul_left _ (by omega)), h4⟩

/-- A point of a box of radius `J d` lies within `d` of a point of the grid of mesh `d`. -/
private lemma P1_BoxesSup_grid {x p d : ℝ} {J : ℕ} (hd : 0 < d) (h : |x - p| ≤ J * d) :
    ∃ j ∈ Finset.Icc (-(J : ℤ)) J, |x - (p + j * d)| ≤ d := by
  set y : ℝ := (x - p) / d with hy
  have hyd : y * d = x - p := div_mul_cancel₀ _ hd.ne'
  have hyJ : |y| ≤ J := by
    rw [hy, abs_div, abs_of_pos hd, div_le_iff₀ hd]; exact h
  obtain ⟨h1, h2⟩ := abs_le.1 hyJ
  refine ⟨⌊y⌋, Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
  · exact Int.le_floor.2 (by push_cast; exact h1)
  · have h3 : (⌊y⌋ : ℝ) ≤ J := (Int.floor_le _).trans h2
    exact_mod_cast h3
  · have h3 : x - (p + ⌊y⌋ * d) = (y - ⌊y⌋) * d := by rw [sub_mul, hyd]; ring
    have h4 : 0 ≤ y - ⌊y⌋ := sub_nonneg.2 (Int.floor_le _)
    have h5 : y - ⌊y⌋ ≤ 1 := by
      have := Int.lt_floor_add_one y
      linarith
    rw [h3, abs_of_nonneg (mul_nonneg h4 hd.le)]
    exact mul_le_of_le_one_left hd.le h5

theorem P1_BoxesSup_holds (𝓜 : Set Model) : P1_BoxesSup 𝓜 := by
  intro hSol _ hZero hTr hUni lam hl β hβ hβ1 C hC H hH
  obtain ⟨C1, hC1, hU⟩ := hUni lam hl β hβ hβ1
  set M0 : ℝ := 16 * (C + 1) + 1 with hM0def
  set B0 : ℝ := 8 + 3208 * (C + 1) * H with hB0def
  have hM01 : 1 ≤ M0 := by linarith
  have hB01 : 8 ≤ B0 := by
    have : 0 ≤ 3208 * (C + 1) * H := by positivity
    linarith
  set c0 : ℝ := Real.log (9 * M0 ^ 2) + Real.log (3 * B0) + 16 with hc0def
  have hc01 : 0 ≤ Real.log (9 * M0 ^ 2) :=
    Real.log_nonneg (by have := one_le_pow₀ (n := 2) hM01; linarith)
  have hc02 : 0 ≤ Real.log (3 * B0) := Real.log_nonneg (by linarith)
  have hc0 : 0 < c0 := by linarith
  refine ⟨C1 * c0, mul_pos hC1 hc0, fun K hK => ?_⟩
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by linarith
  set B : ℝ := B0 * (K : ℝ) ^ 6 with hBdef
  have hK6 : (1 : ℝ) ≤ (K : ℝ) ^ 6 := one_le_pow₀ hK1
  have hBB0 : B0 ≤ B := le_mul_of_one_le_right (by linarith) hK6
  have hB1 : 1 ≤ B := by linarith
  obtain ⟨A1, -, hUA⟩ := hU B hB1
  refine ⟨max A1 1, 2 * K, fun A hA N hN hrec i hi t v ht htN hv => ?_⟩
  have hA1 : 1 ≤ A := (le_max_right _ _).trans hA
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  obtain ⟨hIH, hQN⟩ := hrec
  have hβ0 : 0 ≤ β := by linarith
  have hK0 : 0 < K := by omega
  have hN1 : 1 ≤ N := by omega
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  obtain ⟨hm1, hmN, hNm, hlN⟩ := P1_BoxesSup_cut hK0 hN hi
  set s : ℕ := cutAt N K i with hsdef
  set m : ℕ := cutAt N K (i + 1) - s with hmdef
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hNm' : (N : ℝ) ≤ 2 * K * m := by exact_mod_cast hNm
  have hQm : 1 ≤ Qs β A m :=
    one_le_mul_of_one_le_of_one_le hA1 (Real.one_le_rpow hm1' hβ0)
  have hQN1 : 1 ≤ Qs β A N :=
    one_le_mul_of_one_le_of_one_le hA1 (Real.one_le_rpow hN1' hβ0)
  set d : ℝ := bigD (Qs β A) m with hd
  set D : ℝ := bigD (Qs β A) N with hD
  have hd0 : 0 < d := mul_pos (by positivity) (zero_lt_one.trans_le hQm)
  have hDN : D = ((N : ℝ) + 1) * Qs β A N := rfl
  have hD0 : 0 ≤ D := mul_nonneg (by positivity) (zero_le_one.trans hQN1)
  have hDd : D ≤ 16 * (K : ℝ) ^ 2 * d := by
    have h := (P1_BoxesLocated_units (β := β) (A := A) hβ0 hβ1.le hA0 (K := 2 * K) (by omega)
      hmN hNm).2
    refine h.trans_eq ?_
    rw [← hd]; push_cast; ring
  set R : ℝ := C * (K : ℝ) ^ 3 * t * D + D with hR
  have hK3 : (1 : ℝ) ≤ (K : ℝ) ^ 3 := one_le_pow₀ hK1
  have hK3t : (1 : ℝ) ≤ (K : ℝ) ^ 3 * t := one_le_mul_of_one_le_of_one_le hK3 ht
  have hRD : R ≤ (C + 1) * (K : ℝ) ^ 3 * (t * D) := by
    have h1 : D ≤ (K : ℝ) ^ 3 * t * D := le_mul_of_one_le_left hD0 hK3t
    have h2 : (C + 1) * (K : ℝ) ^ 3 * (t * D)
        = C * (K : ℝ) ^ 3 * t * D + (K : ℝ) ^ 3 * t * D := by ring
    linarith
  -- the number of boxes
  set J : ℕ := ⌈R / d⌉₊ with hJ
  have hR0 : 0 ≤ R := by
    have : 0 ≤ C * (K : ℝ) ^ 3 * t * D :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) hD0
    linarith
  have hJd : R ≤ J * d := (div_le_iff₀ hd0).1 (Nat.le_ceil _)
  have hJd' : (J : ℝ) * d ≤ R + d := by
    have h := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (div_nonneg hR0 hd0.le)).le hd0.le
    rwa [add_mul, one_mul, div_mul_cancel₀ _ hd0.ne', ← hJ] at h
  have hK5t : (1 : ℝ) ≤ (K : ℝ) ^ 5 * t :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) ht
  have hJM : (J : ℝ) ≤ M0 * (K : ℝ) ^ 5 * t := by
    have h1 : R / d ≤ 16 * (C + 1) * ((K : ℝ) ^ 5 * t) := by
      rw [div_le_iff₀ hd0]
      refine hRD.trans ?_
      have h2 := mul_le_mul_of_nonneg_left hDd
        (show 0 ≤ (C + 1) * (K : ℝ) ^ 3 * t from mul_nonneg (by positivity) (by linarith))
      refine le_of_eq_of_le (by ring) (h2.trans_eq (by ring))
    have h3 := (Nat.ceil_lt_add_one (div_nonneg hR0 hd0.le)).le
    rw [← hJ] at h3
    have h4 : M0 * (K : ℝ) ^ 5 * t = 16 * (C + 1) * ((K : ℝ) ^ 5 * t) + (K : ℝ) ^ 5 * t := by
      rw [hM0def]; ring
    linarith
  set G : Finset (ℤ × ℤ) := Finset.Icc (-(J : ℤ)) J ×ˢ Finset.Icc (-(J : ℤ)) J with hG
  set Nb : ℝ := 9 * M0 ^ 2 * (K : ℝ) ^ 10 * t ^ 2 with hNb
  have ht0 : 0 < t := by linarith
  have hNb0 : 0 < Nb := by
    have h1 : 0 < M0 := by linarith
    have h2 : (0 : ℝ) < K := by linarith
    positivity
  have hcard : (G.card : ℝ) ≤ Nb := by
    have h1 : G.card = (2 * J + 1) * (2 * J + 1) := by
      rw [hG, Finset.card_product, Int.card_Icc]
      have : ((J : ℤ) + 1 - -(J : ℤ)).toNat = 2 * J + 1 := by omega
      rw [this]
    have h2 : 2 * (J : ℝ) + 1 ≤ 3 * (M0 * (K : ℝ) ^ 5 * t) := by
      have h3 : 1 ≤ M0 * (K : ℝ) ^ 5 * t := by
        rw [mul_assoc]; exact one_le_mul_of_one_le_of_one_le hM01 hK5t
      linarith
    rw [h1]
    push_cast
    refine (mul_le_mul h2 h2 (by positivity) (by positivity)).trans_eq ?_
    rw [hNb]; ring
  set t'' : ℝ := v + Real.log Nb with ht''
  have hNb1 : 1 ≤ Nb := by
    have h1 : (1 : ℝ) ≤ M0 ^ 2 := one_le_pow₀ hM01
    have h2 : (1 : ℝ) ≤ (K : ℝ) ^ 10 := one_le_pow₀ hK1
    have h3 : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ ht
    have h4 : (1 : ℝ) ≤ 9 * M0 ^ 2 := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 h2) h3
  have ht''1 : 1 ≤ t'' := by
    have := Real.log_nonneg hNb1
    linarith
  -- the centres are small
  have htD : t * D ≤ 3208 * H * (K : ℝ) ^ 3 * (m : ℝ) ^ 2 := by
    have hN2 : (N : ℝ) ^ 2 ≤ 4 * (K : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg N) hNm' 2
      linarith
    have h1 : t * D ≤ (2 * H + 800 * K) * (N : ℝ) ^ 2 := by
      have hNN : (N : ℝ) + 1 ≤ 2 * N := by linarith
      rcases htN with h | h
      · have h2 : t * Qs β A N ≤ H * N := (le_div_iff₀ (zero_lt_one.trans_le hQN1)).1 h
        have h3 : t * D ≤ (H * N) * (2 * N) := by
          have h4 : t * D = (t * Qs β A N) * ((N : ℝ) + 1) := by rw [hDN]; ring
          rw [h4]
          exact mul_le_mul h2 hNN (by positivity) (by positivity)
        have h5 : 0 ≤ 800 * (K : ℝ) * (N : ℝ) ^ 2 := by positivity
        linarith
      · have h2 : Real.log (2 + K) ≤ 2 * K := by
          have := Real.log_le_sub_one_of_pos (x := 2 + (K : ℝ)) (by positivity)
          linarith
        have h3 : D ≤ (2 * N) * (2 * N) := by
          rw [hDN]
          exact mul_le_mul hNN hQN (zero_le_one.trans hQN1) (by positivity)
        have h4 : t * D ≤ (200 * K) * ((2 * N) * (2 * N)) :=
          mul_le_mul (by linarith) h3 hD0 (by positivity)
        have h5 : 0 ≤ 2 * H * (N : ℝ) ^ 2 := by positivity
        linarith
    have h6 : 2 * H + 800 * (K : ℝ) ≤ 802 * H * K := by
      have h7 : H * 1 ≤ H * K := mul_le_mul_of_nonneg_left hK1 (by linarith)
      have h8 : 1 * (K : ℝ) ≤ H * K := mul_le_mul_of_nonneg_right hH (by linarith)
      linarith
    refine h1.trans ?_
    refine (mul_le_mul h6 hN2 (by positivity) (by positivity)).trans_eq ?_
    ring
  have hp : |(centre lam N K i).1| ≤ 8 * (K : ℝ) ^ 2 * (m : ℝ) ^ 2 ∧
      |(centre lam N K i).2| ≤ 8 * (K : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
    have hmean := P1_BoxesLocated_mean 𝓜 hSol hZero hl
    have key : ∀ (n : ℕ) (x y : ℝ), n ≤ N → 0 ≤ x → x ≤ N → 0 ≤ y → y ≤ N →
        |((n : ℝ) + 1) * (x - y)| ≤ 8 * (K : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
      intro n x y hn h1 h2 h3 h4
      have hn' : (n : ℝ) ≤ N := by exact_mod_cast hn
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      have h5 : ((n : ℝ) + 1) * |x - y| ≤ (2 * N) * N :=
        mul_le_mul (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
          (by positivity)
      have h6 := pow_le_pow_left₀ (Nat.cast_nonneg N) hNm' 2
      linarith
    have hs : N - s ≤ N := Nat.sub_le _ _
    have hs' : cutAt N K (i + 1) ≤ N := hlN
    constructor
    · exact key (N - s) _ _ hs (hmean _).2.2.1 ((hmean _).2.2.2.trans (by exact_mod_cast hs))
        (hmean N).2.2.1 (hmean N).2.2.2
    · exact key _ _ _ hs' (hmean _).1 ((hmean _).2.1.trans (by exact_mod_cast hs'))
        (hmean N).1 (hmean N).2.1
  have hRm : R ≤ 3208 * (C + 1) * H * (K : ℝ) ^ 6 * (m : ℝ) ^ 2 := by
    refine hRD.trans ?_
    refine (mul_le_mul_of_nonneg_left htD (by positivity)).trans_eq ?_
    ring
  set q : ℤ × ℤ → ℝ × ℝ := fun j =>
    ((centre lam N K i).1 + j.1 * d, (centre lam N K i).2 + j.2 * d) with hq
  have hsize : ∀ (x : ℝ) (j : ℤ), |x| ≤ 8 * (K : ℝ) ^ 2 * (m : ℝ) ^ 2 →
      j ∈ Finset.Icc (-(J : ℤ)) J → |x + j * d| ≤ B * ((m : ℝ) ^ 2 + t'' * d) := by
    intro x j hx hj
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    have h3 : |(j : ℝ)| ≤ J := abs_le.2 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have h4 : |x + j * d| ≤ |x| + J * d := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_pos hd0]
      exact mul_le_mul_of_nonneg_right h3 hd0.le
    have h5 : 8 * (K : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤ 8 * (K : ℝ) ^ 6 * (m : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hK1 (by norm_num)) (by norm_num)) (sq_nonneg _)
    have h6 : B * (m : ℝ) ^ 2 = 8 * (K : ℝ) ^ 6 * (m : ℝ) ^ 2
        + 3208 * (C + 1) * H * (K : ℝ) ^ 6 * (m : ℝ) ^ 2 := by rw [hBdef, hB0def]; ring
    have h7 : d ≤ B * (t'' * d) :=
      (le_mul_of_one_le_left hd0.le ht''1).trans
        (le_mul_of_one_le_left (mul_nonneg (by linarith) hd0.le) hB1)
    rw [mul_add]
    linarith
  -- the threshold
  have hthr : C1 * (t'' + Real.log (2 + B))
      ≤ C1 * c0 * (v + Real.log (2 + K) + Real.log (2 + t)) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC1.le
    have hK0' : (0 : ℝ) < K := by linarith
    have h1 : Real.log Nb = Real.log (9 * M0 ^ 2) + 10 * Real.log K + 2 * Real.log t := by
      have h2 : 0 < M0 := by linarith
      rw [hNb, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    have h3 : Real.log (2 + B) ≤ Real.log (3 * B0) + 6 * Real.log K := by
      have h4 : 2 + B ≤ 3 * B0 * (K : ℝ) ^ 6 := by
        have : 3 * B0 * (K : ℝ) ^ 6 = 3 * B := by rw [hBdef]; ring
        linarith
      refine (Real.log_le_log (by linarith) h4).trans_eq ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    have h5 : Real.log K ≤ Real.log (2 + K) := Real.log_le_log hK0' (by linarith)
    have h6 : Real.log t ≤ Real.log (2 + t) := Real.log_le_log ht0 (by linarith)
    have h7 : 0 ≤ Real.log (2 + K) := Real.log_nonneg (by linarith)
    have h8 : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
    set S : ℝ := v + Real.log (2 + K) + Real.log (2 + t) with hS
    have hS1 : 1 ≤ S := by linarith
    have h9 := le_mul_of_one_le_right (add_nonneg hc01 hc02) hS1
    have h10 : c0 * S = (Real.log (9 * M0 ^ 2) + Real.log (3 * B0)) * S + 16 * S := by
      rw [hc0def]; ring
    linarith
  set thr : ℝ := C1 * c0 * Qs β A m * (v + Real.log (2 + K) + Real.log (2 + t)) with hthrdef
  set box : ℤ × ℤ → Set LineEnv := fun j =>
    boxBad lam 0 m (q j) (B * t'' * d) (C1 * (t'' + Real.log (2 + B)) * Qs β A m) with hbox
  have hsub : boxBad lam (s : ℤ) m (centre lam N K i) R thr
      ⊆ moveSites (s : ℤ) ⁻¹' ⋃ j ∈ G, box j := by
    rintro ω ⟨a, c, ha, hc, herr⟩
    obtain ⟨j1, hj1, h1⟩ := P1_BoxesSup_grid hd0 (ha.trans hJd)
    obtain ⟨j2, hj2, h2⟩ := P1_BoxesSup_grid hd0 (hc.trans hJd)
    rw [Set.mem_preimage, Set.mem_iUnion₂]
    have hrad : d ≤ B * t'' * d :=
      le_mul_of_one_le_left hd0.le (one_le_mul_of_one_le_of_one_le hB1 ht''1)
    refine ⟨(j1, j2), Finset.mem_product.2 ⟨hj1, hj2⟩, a, c, h1.trans hrad, h2.trans hrad, ?_⟩
    have htr : errS lam ω (s : ℤ) m a c = errS lam (moveSites (s : ℤ) ω) 0 m a c := by
      have h := hTr.2 0 ω (s : ℤ) m a c
      unfold errS residS respS
      rw [h]
      rfl
    rw [← htr]
    refine lt_of_le_of_lt ?_ herr
    refine (mul_le_mul_of_nonneg_right hthr (zero_le_one.trans hQm)).trans_eq ?_
    rw [hthrdef]; ring
  have hone : ∀ j ∈ G, lawLeft lam (box j) ≤ ENNReal.ofReal (Real.exp (-t'')) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_product.1 hj
    exact hUA A ((le_max_left _ _).trans hA) N hIH m hm1 hmN t'' (q j) ht''1
      (hsize _ _ hp.1 hj1) (hsize _ _ hp.2 hj2)
  have hmp := hTr.1 lam hl (s : ℤ)
  change lawLeft lam (boxBad lam (s : ℤ) m (centre lam N K i) R thr) ≤ _
  refine (measure_mono hsub).trans ?_
  refine (Measure.le_map_apply hmp.measurable.aemeasurable _).trans ?_
  rw [hmp.map_eq]
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hone).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp (-t'') = Real.exp (-v) / Nb := by
    rw [ht'', neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hNb0, div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans_eq ?_
  rw [h1, mul_div_cancel₀ _ hNb0.ne']

end ArwHyper
