import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps

/-!
The average of the responses over the inputs of `[0, W] ^ 2` lies between the responses at two
anchors, off a small probability (l.610-622).
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- An average over a square grid lies between two bounds of its entries. -/
theorem P1_AvgSandwich_avg_between (x : ℕ → ℕ → ℝ) (W : ℕ) (L U : ℝ)
    (h : ∀ a ∈ Finset.range (W + 1), ∀ c ∈ Finset.range (W + 1), L ≤ x a c ∧ x a c ≤ U) :
    L ≤ (∑ a ∈ Finset.range (W + 1), ∑ c ∈ Finset.range (W + 1), x a c) / ((W : ℝ) + 1) ^ 2 ∧
      (∑ a ∈ Finset.range (W + 1), ∑ c ∈ Finset.range (W + 1), x a c) / ((W : ℝ) + 1) ^ 2 ≤ U := by
  have hpos : (0 : ℝ) < ((W : ℝ) + 1) ^ 2 := by positivity
  have hconst : ∀ K : ℝ, ∑ _a ∈ Finset.range (W + 1), ∑ _c ∈ Finset.range (W + 1), K
      = K * ((W : ℝ) + 1) ^ 2 := by
    intro K
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hpos, ← hconst]
    exact Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun c hc => (h a ha c hc).1
  · rw [div_le_iff₀ hpos, ← hconst]
    exact Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun c hc => (h a ha c hc).2

/-- The first response through the error. -/
theorem P1_AvgSandwich_fst (lam : Model) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    |(respS 0 ω u m a c).1 - ((a : ℝ) - c) / (m + 1) - fmean lam m| ≤ errS lam ω u m a c :=
  le_max_left _ _

/-- The second response through the error. -/
theorem P1_AvgSandwich_snd (lam : Model) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    |(respS 0 ω u m a c).2 - ((c : ℝ) - a) / (m + 1) - gmean lam m| ≤ errS lam ω u m a c :=
  le_max_right _ _

/-- Increase of the first response in its own input, with both errors below `E`. -/
theorem P1_AvgSandwich_incF (lam : Model) (ω : LineEnv) (u : ℤ) (m : ℕ) (a a' v : ℤ) (E Δ : ℝ)
    (h1 : errS lam ω u m a v ≤ E) (h2 : errS lam ω u m a' v ≤ E)
    (hd : ((a' : ℝ) - a) / (m + 1) ≤ Δ) :
    (respS 0 ω u m a' v).1 - (respS 0 ω u m a v).1 ≤ Δ + 2 * E := by
  have e1 := abs_le.1 ((P1_AvgSandwich_fst lam ω u m a v).trans h1)
  have e2 := abs_le.1 ((P1_AvgSandwich_fst lam ω u m a' v).trans h2)
  have hsplit : ((a' : ℝ) - v) / (m + 1) - ((a : ℝ) - v) / (m + 1)
      = ((a' : ℝ) - a) / (m + 1) := by ring
  linarith [e1.1, e2.2]

/-- Increase of the second response in its own input, with both errors below `E`. -/
theorem P1_AvgSandwich_incG (lam : Model) (ω : LineEnv) (u : ℤ) (m : ℕ) (v c c' : ℤ) (E Δ : ℝ)
    (h1 : errS lam ω u m v c ≤ E) (h2 : errS lam ω u m v c' ≤ E)
    (hd : ((c' : ℝ) - c) / (m + 1) ≤ Δ) :
    (respS 0 ω u m v c').2 - (respS 0 ω u m v c).2 ≤ Δ + 2 * E := by
  have e1 := abs_le.1 ((P1_AvgSandwich_snd lam ω u m v c).trans h1)
  have e2 := abs_le.1 ((P1_AvgSandwich_snd lam ω u m v c').trans h2)
  have hsplit : ((c' : ℝ) - v) / (m + 1) - ((c : ℝ) - v) / (m + 1)
      = ((c' : ℝ) - c) / (m + 1) := by ring
  linarith [e1.1, e2.2]

/-- The shift of the second anchor when the source does not change. -/
theorem P1_AvgSandwich_traj (u d : ℤ) (i : ℕ) : traj 0 0 u d 0 i = d := by
  have h0 : ∀ k : ℕ, fluxAt (0 : ℤ → ℤ) 0 u 0 k = 0 := fun k => by simp [fluxAt]
  simp [traj, h0]

set_option maxHeartbeats 1000000 in
theorem P1_AvgSandwich_holds (𝓜 : Set Model) : P1_AvgSandwich 𝓜 := by
  intro hSol hPin _hZero hOne hShiftId hShiftTail _hUnif hLoc hSup
    lam hlam β hβ hβ1
  obtain ⟨CT, hCT0, hTail⟩ := hShiftTail
  obtain ⟨CL, hCL0, hLocK⟩ := hLoc lam hlam β hβ hβ1
  obtain ⟨C2, hC20, hSupK⟩ := hSup lam hlam β hβ hβ1 CL hCL0 1 le_rfl
  refine ⟨6 + 88 * C2 + 5, by positivity, ?_⟩
  intro δ hδ hδ4
  -- the number of blocks
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈δ ^ (-(1 / 2 : ℝ))⌉₊ := ⟨_, rfl⟩
  have hroot : (1 : ℝ) < δ ^ (-(1 / 2 : ℝ)) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hδ (by linarith) (by norm_num)
  have hk2 : 2 ≤ k := by
    have : 1 < k := by
      rw [hk]
      exact Nat.lt_ceil.2 (by exact_mod_cast hroot)
    omega
  have hkR : ((⌈δ ^ (-(1 / 2 : ℝ))⌉ : ℤ) : ℝ) = (k : ℝ) := by
    rw [hk, natCast_ceil_eq_intCast_ceil (by positivity)]
  obtain ⟨A1L, N0L, hL⟩ := hLocK k hk2
  obtain ⟨A1S, N0S, hS⟩ := hSupK k hk2
  -- the constants of the logarithm
  obtain ⟨Lg, hLg⟩ : ∃ Lg : ℝ, Lg = Real.log (2 + k) := ⟨_, rfl⟩
  have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hLg1 : 1 ≤ Lg := by
    rw [hLg, Real.le_log_iff_exp_le (by positivity)]
    exact Real.exp_one_lt_three.le.trans (by linarith)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 10 * Lg := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by rw [ht]; linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (96 * CT ^ 2 * t + 4 * CT * t + 8) / δ := ⟨_, rfl⟩
  have hMδ : M * δ = 96 * CT ^ 2 * t + 4 * CT * t + 8 := by
    rw [hM, div_mul_cancel₀ _ hδ.ne']
  have hM1 : 1 ≤ M := by
    rw [hM, le_div_iff₀ hδ]
    have : 0 ≤ 96 * CT ^ 2 * t + 4 * CT * t := by positivity
    linarith
  refine ⟨max 1 (max A1L A1S), max (max N0L N0S) (max k ⌈M ^ 2⌉₊), ?_⟩
  intro A hA N hN hRec
  have hA1 : 1 ≤ A := (le_max_left _ _).trans hA
  have hAL : A1L ≤ A := ((le_max_left _ _).trans (le_max_right _ _)).trans hA
  have hAS : A1S ≤ A := ((le_max_right _ _).trans (le_max_right _ _)).trans hA
  have hNL : N0L ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNS : N0S ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNk : k ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNM : ⌈M ^ 2⌉₊ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN1 : 1 ≤ N := by omega
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hkpos : (0 : ℝ) < k := by linarith
  have hNkR : (k : ℝ) ≤ N := by exact_mod_cast hNk
  -- the size of `Q`
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = Qs β A N := ⟨_, rfl⟩
  have hQA : Q = A * (N : ℝ) ^ β := by rw [hQ]; rfl
  have hMQ : M ≤ Q := by
    have h1 : M ^ 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNM)
    have h2 : M ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by linarith) (by positivity)).2 h1
    have h3 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ β :=
      Real.rpow_le_rpow_of_exponent_le hN1R hβ.le
    have h4 : (N : ℝ) ^ β ≤ A * (N : ℝ) ^ β :=
      le_mul_of_one_le_left (by positivity) hA1
    rw [hQA]
    exact (h2.trans h3).trans h4
  have hQ0 : 0 < Q := lt_of_lt_of_le (by linarith) hMQ
  have hQδ : 96 * CT ^ 2 * t + 4 * CT * t + 8 ≤ δ * Q := by
    rw [← hMδ, mul_comm δ]
    exact mul_le_mul_of_nonneg_right hMQ hδ.le
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = bigD (Qs β A) N := ⟨_, rfl⟩
  have hDQ : D = ((N : ℝ) + 1) * Q := by rw [hD, hQ]; rfl
  have hD0 : 0 < D := by rw [hDQ]; positivity
  have hNQD : (N : ℝ) * Q ≤ D := by rw [hDQ]; linarith only [hQ0, show ((N : ℝ) + 1) * Q = N * Q + Q by ring]
  have hD2 : D ≤ 2 * N * Q := by
    have := mul_le_mul_of_nonneg_right hN1R hQ0.le
    rw [hDQ]
    linarith only [this, show ((N : ℝ) + 1) * Q = N * Q + Q by ring,
      show 2 * (N : ℝ) * Q = N * Q + N * Q by ring]
  have hQD : Q ≤ D := by
    have h1 : 0 ≤ (N : ℝ) * Q := mul_nonneg (Nat.cast_nonneg _) hQ0.le
    linarith only [h1, hNQD, hDQ, show ((N : ℝ) + 1) * Q = N * Q + Q by ring]
  have hδQD : δ * Q ≤ δ * D := mul_le_mul_of_nonneg_left hQD hδ.le
  have hCTt : 0 ≤ CT * t := by positivity
  have hCT2t : 0 ≤ CT ^ 2 * t := by positivity
  have hδD8 : 8 ≤ δ * D := by linarith
  have hδD4 : δ * D ≤ D / 4 := by
    have := mul_le_mul_of_nonneg_right hδ4.le hD0.le
    linarith
  -- the second anchor
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = ⌈2 * δ * D⌉ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = ⌊δ * D⌋₊ := ⟨_, rfl⟩
  have hdlo : 2 * δ * D ≤ (d : ℝ) := by rw [hd]; exact Int.le_ceil _
  have hdhi : (d : ℝ) ≤ 2 * δ * D + 1 := by rw [hd]; exact (Int.ceil_lt_add_one _).le
  have hd0 : (0 : ℝ) ≤ d := le_trans (by nlinarith) hdlo
  have hWle : (W : ℝ) ≤ δ * D := by rw [hW]; exact Nat.floor_le (by positivity)
  -- the tail of the shift
  have htail : CT * (Real.sqrt (N * t * d) + N * t) ≤ δ * D / 2 := by
    have hNQ : (N : ℝ) * (δ * Q) ≤ δ * D := by
      have := mul_le_mul_of_nonneg_left hNQD hδ.le
      linarith [show δ * ((N : ℝ) * Q) = N * (δ * Q) by ring]
    have h1 : CT * (N * t) ≤ δ * D / 4 := by
      have h11 : 4 * CT * t ≤ δ * Q := by linarith
      have := mul_le_mul_of_nonneg_left h11 (Nat.cast_nonneg (α := ℝ) N)
      linarith [show (N : ℝ) * (4 * CT * t) = 4 * (CT * (N * t)) by ring]
    have h2 : CT * Real.sqrt (N * t * d) ≤ δ * D / 4 := by
      have hdD : (d : ℝ) ≤ 6 * δ * N * Q := by
        have : (d : ℝ) ≤ 3 * δ * D := by linarith
        have h3 := mul_le_mul_of_nonneg_left hD2 (show (0:ℝ) ≤ 3 * δ by positivity)
        linarith [show 3 * δ * (2 * (N:ℝ) * Q) = 6 * δ * N * Q by ring]
      have hsq : CT ^ 2 * (N * t * d) ≤ (N * (δ * Q) / 4) ^ 2 := by
        have h4 : CT ^ 2 * (N * t * d) ≤ CT ^ 2 * (N * t * (6 * δ * N * Q)) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left hdD (by positivity)
        have h5 : 96 * CT ^ 2 * t ≤ δ * Q := by linarith
        have h6 := mul_le_mul_of_nonneg_left h5 (show (0:ℝ) ≤ (N : ℝ) ^ 2 * (δ * Q) / 16 by
          positivity)
        have e1 : CT ^ 2 * (N * t * (6 * δ * N * Q))
            = (N : ℝ) ^ 2 * (δ * Q) / 16 * (96 * CT ^ 2 * t) := by ring
        have e2 : (N : ℝ) ^ 2 * (δ * Q) / 16 * (δ * Q) = (N * (δ * Q) / 4) ^ 2 := by ring
        linarith
      have h7 : CT * Real.sqrt (N * t * d) = Real.sqrt (CT ^ 2 * (N * t * d)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCT0.le]
      have h8 : Real.sqrt (CT ^ 2 * (N * t * d)) ≤ N * (δ * Q) / 4 := by
        rw [Real.sqrt_le_left (by positivity)]
        exact hsq
      rw [h7]
      linarith
    rw [mul_add]
    linarith
  -- the events
  have hlogt : Real.log (2 + t) ≤ 11 * Lg := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 + t by linarith)
    rw [ht] at this ⊢
    linarith
  have hexp : Real.exp (-t) = (2 + (k : ℝ)) ^ (-10 : ℝ) := by
    rw [Real.rpow_def_of_pos (by positivity), ht, hLg]
    congr 1
    ring
  have htv : t ≤ 100 * Real.log (2 + k) := by rw [← hLg, ht]; linarith
  have hlast : k - 1 < k := by omega
  have hfirst : 0 < k := by omega
  have hsub : k - 1 + 1 = k := by omega
  have hBT := hTail lam hlam 0 0 0 N d 0 d (fun i _ => by
    rw [P1_AvgSandwich_traj, abs_of_nonneg hd0]) t ht1
  have hBL := hL A hAL N hNL hRec t ht1
  have hBF := hS A hAS N hNS hRec 0 hfirst t t ht1 (Or.inr htv) ht1
  have hBG := hS A hAS N hNS hRec (k - 1) hlast t t ht1 (Or.inr htv) ht1
  have hgood : ∀ᵐ ω ∂lawLeft lam, SolEnv ω ∧ GoodEnv ω := by
    filter_upwards [(hSol lam hlam).1, hPin lam hlam] with ω h1 h2
    exact ⟨h1, h2.1, h2.2, fun h u m a c => h1 u m (srcAt h u m a c)⟩
  have hB0 := ae_iff.1 hgood
  simp only [hkR, ← hD, ← hQ, ← hd, ← hW, ← hLg]
  refine le_trans (measure_mono (t := {ω | ¬ (SolEnv ω ∧ GoodEnv ω)} ∪
      {ω | ∃ i ≤ N, CT * (Real.sqrt (N * t * d) + N * t)
          < |(dlt 0 0 0 d 0 ω i : ℝ) - traj 0 0 0 d 0 i|} ∪
      {ω | ∃ a c : ℤ, |(a : ℝ)| ≤ bigD (Qs β A) N ∧ |(c : ℝ)| ≤ bigD (Qs β A) N ∧ ∃ i < k,
          CL * (k : ℝ) ^ 3 * t * bigD (Qs β A) N
            < bigger (((cutR 0 ω 0 N a c (cutAt N k i) : ℝ),
                (cutL 0 ω 0 N a c (cutAt N k (i + 1)) : ℝ)) - centre lam N k i)} ∪
      boxBad lam (cutAt N k 0) (cutAt N k (0 + 1) - cutAt N k 0) (centre lam N k 0)
        (CL * (k : ℝ) ^ 3 * t * bigD (Qs β A) N + bigD (Qs β A) N)
        (C2 * Qs β A (cutAt N k (0 + 1) - cutAt N k 0)
          * (t + Real.log (2 + k) + Real.log (2 + t))) ∪
      boxBad lam (cutAt N k (k - 1)) (cutAt N k (k - 1 + 1) - cutAt N k (k - 1))
        (centre lam N k (k - 1))
        (CL * (k : ℝ) ^ 3 * t * bigD (Qs β A) N + bigD (Qs β A) N)
        (C2 * Qs β A (cutAt N k (k - 1 + 1) - cutAt N k (k - 1))
          * (t + Real.log (2 + k) + Real.log (2 + t)))) ?_) ?_
  · intro ω hω
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨⟨⟨⟨h0, hT⟩, hLocω⟩, hF⟩, hG⟩ := hcon
    apply hω
    have h0' : SolEnv ω ∧ GoodEnv ω := not_not.1 h0
    obtain ⟨hsol, hgd⟩ := h0'
    -- the two anchors
    obtain ⟨Dl, hDl⟩ : ∃ Dl : ℤ, Dl = dlt 0 0 0 d 0 ω N := ⟨_, rfl⟩
    have hDlclose : |(Dl : ℝ) - d| ≤ δ * D / 2 := by
      have h1 : ¬ CT * (Real.sqrt (N * t * d) + N * t)
          < |(dlt 0 0 0 d 0 ω N : ℝ) - traj 0 0 0 d 0 N| := fun h => hT ⟨N, le_rfl, h⟩
      rw [P1_AvgSandwich_traj, ← hDl] at h1
      exact (not_lt.1 h1).trans htail
    obtain ⟨hDl1, hDl2⟩ := abs_le.1 hDlclose
    have hDllo : δ * D ≤ (Dl : ℝ) := by linarith
    have hDlhi : (Dl : ℝ) ≤ 3 * δ * D := by linarith
    have hdhi3 : (d : ℝ) ≤ 3 * δ * D := by linarith
    have hdlo1 : δ * D ≤ (d : ℝ) := by linarith
    have hDl0 : (0 : ℝ) ≤ Dl := le_trans (by positivity) hDllo
    have h3D : 3 * δ * D ≤ D := by linarith
    have hshift : respS 0 (shiftEnv 0 0 0 N d 0 ω) 0 N 0 0 = respS 0 ω 0 N d Dl := by
      have h1 := (hShiftId ω hgd 0 0 0 N d 0).2 0 0
      have h2 : fluxAt (0 : ℤ → ℤ) 0 0 0 N = 0 := by simp [fluxAt]
      simp only [zero_add, sub_zero, h2, Int.cast_zero, neg_zero] at h1
      rw [hDl, h1]
      exact (add_zero _).symm
    -- the located inputs at both anchors
    have hloc : ∀ a c : ℤ, |(a : ℝ)| ≤ D → |(c : ℝ)| ≤ D → ∀ i < k,
        bigger (((cutR 0 ω 0 N a c (cutAt N k i) : ℝ),
            (cutL 0 ω 0 N a c (cutAt N k (i + 1)) : ℝ)) - centre lam N k i)
          ≤ CL * (k : ℝ) ^ 3 * t * D := by
      intro a c ha hc i hi
      rw [hD] at ha hc ⊢
      exact not_lt.1 fun h => hLocω ⟨a, c, ha, hc, i, hi, h⟩
    have h00 : |((0 : ℤ) : ℝ)| ≤ D := by simpa using hD0.le
    have hdD : |(d : ℝ)| ≤ D := by rw [abs_of_nonneg hd0]; exact hdhi3.trans h3D
    have hDD : |(Dl : ℝ)| ≤ D := by rw [abs_of_nonneg hDl0]; exact hDlhi.trans h3D
    -- the first block
    obtain ⟨r, hr⟩ : ∃ r : ℕ, r = N / k := ⟨_, rfl⟩
    have hrN : r ≤ N := by rw [hr]; exact Nat.div_le_self _ _
    have hcut0 : cutAt N k 0 = 0 := by simp [cutAt]
    have hcut1 : cutAt N k (0 + 1) = r := by simp [cutAt, hr]
    have hcutk : cutAt N k (k - 1 + 1) = N := by
      rw [hsub, cutAt, Nat.mul_div_cancel_left _ hfirst]
    obtain ⟨s, hs⟩ : ∃ s : ℕ, s = cutAt N k (k - 1) := ⟨_, rfl⟩
    have hsN : s ≤ N := by
      rw [hs, cutAt]
      exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = N - s := ⟨_, rfl⟩
    have hmN : m ≤ N := by omega
    have hms : N - m = s := by omega
    -- the two lengths
    have hr1 : (N : ℝ) < ((r : ℝ) + 1) * k := by
      have h1 := Nat.lt_div_mul_add (a := N) hfirst
      rw [← hr] at h1
      have h2 : (N : ℝ) < (r : ℝ) * k + k := by exact_mod_cast h1
      linarith
    have hrk : (r : ℝ) ≤ N / k := by
      rw [hr]; exact Nat.cast_div_le
    have hsR : (s : ℝ) ≤ ((k : ℝ) - 1) * N / k := by
      have h1 : (s : ℝ) ≤ (((k - 1) * N : ℕ) : ℝ) / k := by
        rw [hs, cutAt]; exact Nat.cast_div_le
      rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h1
    have hsR' : ((k : ℝ) - 1) * N < ((s : ℝ) + 1) * k := by
      have h1 := Nat.lt_div_mul_add (a := (k - 1) * N) hfirst
      rw [← cutAt, ← hs] at h1
      have h2 : (((k - 1) * N : ℕ) : ℝ) < (s : ℝ) * k + k := by exact_mod_cast h1
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h2
      linarith
    have hmR : (m : ℝ) = N - s := by rw [hm, Nat.cast_sub hsN]
    have hmlo : (N : ℝ) / k ≤ m := by
      have h1 : ((k : ℝ) - 1) * N / k = N - N / k := by field_simp
      linarith
    have hmhi : (m : ℝ) ≤ 2 * (N / k) := by
      have h1 : ((k : ℝ) - 1) * N / k = N - N / k := by field_simp
      have h2 : N - (N : ℝ) / k < (s : ℝ) + 1 := by
        rw [← h1, div_lt_iff₀ hkpos]; exact hsR'
      have h3 : (1 : ℝ) ≤ N / k := by rw [le_div_iff₀ hkpos]; linarith
      linarith
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (k : ℝ) ^ (-β) := ⟨_, rfl⟩
    have hP0 : 0 ≤ P := by rw [hP]; positivity
    have hQdiv : A * ((N : ℝ) / k) ^ β = Q * P := by
      rw [hQA, hP, Real.div_rpow (by positivity) hkpos.le, Real.rpow_neg hkpos.le]
      ring
    have hQr : Qs β A r ≤ Q * P := by
      rw [← hQdiv]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hrk (by linarith))
        (by linarith)
    have hQm : Qs β A m ≤ 2 * (Q * P) := by
      have h1 : (m : ℝ) ^ β ≤ (2 * ((N : ℝ) / k)) ^ β :=
        Real.rpow_le_rpow (by positivity) hmhi (by linarith)
      rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
      have h2 : (2 : ℝ) ^ β ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hβ1.le
        rwa [Real.rpow_one] at this
      have h3 : (m : ℝ) ^ β ≤ 2 * ((N : ℝ) / k) ^ β :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ A by linarith)
      rw [← hQdiv]
      unfold Qs
      linarith [show A * (2 * ((N:ℝ) / k) ^ β) = 2 * (A * ((N:ℝ) / k) ^ β) by ring]
    -- the errors on the two boxes
    have hlogsum : t + Real.log (2 + k) + Real.log (2 + t) ≤ 22 * Lg := by
      rw [← hLg]; linarith
    have hlogsum0 : 0 ≤ t + Real.log (2 + k) + Real.log (2 + t) := by
      have : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
      rw [← hLg]; linarith
    have hQ0' : ∀ n : ℕ, 0 ≤ Qs β A n := fun n =>
      mul_nonneg (by linarith) (by positivity)
    have hR3 : 3 * δ * D ≤ CL * (k : ℝ) ^ 3 * t * D + D := by
      have : 0 ≤ CL * (k : ℝ) ^ 3 * t * D := by positivity
      linarith
    have hEr : ∀ a v : ℤ, |(a : ℝ)| ≤ 3 * δ * D →
        |(v : ℝ) - (centre lam N k 0).2| ≤ CL * (k : ℝ) ^ 3 * t * D →
        errS lam ω 0 r a v ≤ 22 * C2 * Lg * (Q * P) := by
      intro a v ha hv
      have h1 : ¬ C2 * Qs β A r * (t + Real.log (2 + k) + Real.log (2 + t))
          < errS lam ω 0 r a v := by
        intro h
        apply hF
        rw [hcut0, hcut1, Nat.sub_zero, ← hD]
        refine ⟨a, v, ?_, ?_, h⟩
        · have hc1 : (centre lam N k 0).1 = 0 := by simp [centre, hcut0]
          rw [hc1, sub_zero]
          exact ha.trans hR3
        · exact hv.trans (le_add_of_nonneg_right hD0.le)
      refine (not_lt.1 h1).trans ?_
      have h2 : C2 * Qs β A r ≤ C2 * (Q * P) := mul_le_mul_of_nonneg_left hQr hC20.le
      have h3 := mul_le_mul h2 hlogsum hlogsum0 (by positivity)
      linarith [show C2 * (Q * P) * (22 * Lg) = 22 * C2 * Lg * (Q * P) by ring]
    have hEm : ∀ v c : ℤ, |(c : ℝ)| ≤ 3 * δ * D →
        |(v : ℝ) - (centre lam N k (k - 1)).1| ≤ CL * (k : ℝ) ^ 3 * t * D →
        errS lam ω s m v c ≤ 44 * C2 * Lg * (Q * P) := by
      intro v c hc hv
      have h1 : ¬ C2 * Qs β A m * (t + Real.log (2 + k) + Real.log (2 + t))
          < errS lam ω s m v c := by
        intro h
        apply hG
        rw [hcutk, ← hs, ← hm, ← hD]
        refine ⟨v, c, ?_, ?_, h⟩
        · exact hv.trans (le_add_of_nonneg_right hD0.le)
        · have hc2 : (centre lam N k (k - 1)).2 = 0 := by simp [centre, hcutk]
          rw [hc2, sub_zero]
          exact hc.trans hR3
      refine (not_lt.1 h1).trans ?_
      have h2 : C2 * Qs β A m ≤ C2 * (2 * (Q * P)) := mul_le_mul_of_nonneg_left hQm hC20.le
      have h3 := mul_le_mul h2 hlogsum hlogsum0 (by positivity)
      linarith [show C2 * (2 * (Q * P)) * (22 * Lg) = 44 * C2 * Lg * (Q * P) by ring]
    -- the increase of the affine part
    have hslope : ∀ (x : ℝ) (n : ℕ), x ≤ 3 * δ * D → (N : ℝ) ≤ ((n : ℝ) + 1) * k →
        x / (n + 1) ≤ 6 * (δ * k) * Q := by
      intro x n hx hn
      rw [div_le_iff₀ (by positivity)]
      have h1 : 3 * δ * D ≤ 3 * δ * (2 * N * Q) :=
        mul_le_mul_of_nonneg_left hD2 (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hn (show (0:ℝ) ≤ 6 * δ * Q by positivity)
      linarith [show 3 * δ * (2 * (N:ℝ) * Q) = 6 * δ * Q * N by ring,
        show 6 * δ * Q * (((n:ℝ) + 1) * k) = 6 * (δ * k) * Q * ((n:ℝ) + 1) by ring]
    have hr1' : (N : ℝ) ≤ ((r : ℝ) + 1) * k := hr1.le
    have hm1' : (N : ℝ) ≤ ((m : ℝ) + 1) * k := by
      rw [div_le_iff₀ hkpos] at hmlo
      linarith [show ((m:ℝ) + 1) * k = m * k + k by ring]
    -- one comparison for each response, for inputs below each other
    have hvr : ∀ a c : ℤ, |(a : ℝ)| ≤ D → |(c : ℝ)| ≤ D →
        |(cutL 0 ω 0 N a c r : ℝ) - (centre lam N k 0).2| ≤ CL * (k : ℝ) ^ 3 * t * D := by
      intro a c ha hc
      have h1 := (le_max_right _ _).trans (hloc a c ha hc 0 hfirst)
      rwa [hcut1] at h1
    have hvm : ∀ a c : ℤ, |(a : ℝ)| ≤ D → |(c : ℝ)| ≤ D →
        |(cutR 0 ω 0 N a c s : ℝ) - (centre lam N k (k - 1)).1|
          ≤ CL * (k : ℝ) ^ 3 * t * D := by
      intro a c ha hc
      have h1 := (le_max_left _ _).trans (hloc a c ha hc (k - 1) hlast)
      rwa [← hs] at h1
    have hcompF : ∀ a a' c c' v : ℤ, a ≤ a' → c ≤ c' → |(a : ℝ)| ≤ 3 * δ * D →
        |(a' : ℝ)| ≤ 3 * δ * D → (a' : ℝ) - a ≤ 3 * δ * D →
        v ∈ [cutL 0 ω 0 N a c r, cutL 0 ω 0 N a' c' r] →
        |(v : ℝ) - (centre lam N k 0).2| ≤ CL * (k : ℝ) ^ 3 * t * D →
        (respS 0 ω 0 N a' c').1 - (respS 0 ω 0 N a c).1
          ≤ 6 * (δ * k) * Q + 2 * (22 * C2 * Lg * (Q * P)) := by
      intro a a' c c' v haa hcc ha ha' hdiff hv hbox
      refine ((hOne ω hsol 0 0 N r a a' c c' hrN haa hcc).1 v hv).trans ?_
      exact P1_AvgSandwich_incF lam ω 0 r a a' v _ _ (hEr a v ha hbox) (hEr a' v ha' hbox)
        (hslope _ r hdiff hr1')
    have hcompG : ∀ a a' c c' v : ℤ, a ≤ a' → c ≤ c' → |(c : ℝ)| ≤ 3 * δ * D →
        |(c' : ℝ)| ≤ 3 * δ * D → (c' : ℝ) - c ≤ 3 * δ * D →
        v ∈ [cutR 0 ω 0 N a c s, cutR 0 ω 0 N a' c' s] →
        |(v : ℝ) - (centre lam N k (k - 1)).1| ≤ CL * (k : ℝ) ^ 3 * t * D →
        (respS 0 ω 0 N a' c').2 - (respS 0 ω 0 N a c).2
          ≤ 6 * (δ * k) * Q + 2 * (44 * C2 * Lg * (Q * P)) := by
      intro a a' c c' v haa hcc hc hc' hdiff hv hbox
      have h1 := (hOne ω hsol 0 0 N m a a' c c' hmN haa hcc).2
      rw [hms, zero_add] at h1
      refine (h1 v hv).trans ?_
      exact P1_AvgSandwich_incG lam ω s m v c c' _ _ (hEm v c hc hbox) (hEm v c' hc' hbox)
        (hslope _ m hdiff hm1')
    -- every input of the averaging box
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (6 + 88 * C2 + 5) * (δ * k + P * Lg) * Q := ⟨_, rfl⟩
    have hεG : 6 * (δ * k) * Q + 2 * (44 * C2 * Lg * (Q * P)) ≤ ε := by
      have h1 : 0 ≤ δ * k * Q := mul_nonneg (mul_nonneg hδ.le hkpos.le) hQ0.le
      have h2 : 0 ≤ P * Lg * Q := mul_nonneg (mul_nonneg hP0 (le_trans zero_le_one hLg1)) hQ0.le
      have h3 : 0 ≤ C2 * (δ * k * Q) := mul_nonneg hC20.le h1
      have e : (6 + 88 * C2 + 5) * (δ * k + P * Lg) * Q
          = 6 * (δ * k) * Q + 2 * (44 * C2 * Lg * (Q * P))
            + (88 * (C2 * (δ * k * Q)) + 5 * (δ * k * Q) + 11 * (P * Lg * Q)) := by ring
      rw [hε, e]
      exact le_add_of_nonneg_right (by linarith only [h1, h2, h3])
    have hεF : 6 * (δ * k) * Q + 2 * (22 * C2 * Lg * (Q * P)) ≤ ε := by
      have h2 : 0 ≤ P * Lg * Q := mul_nonneg (mul_nonneg hP0 (le_trans zero_le_one hLg1)) hQ0.le
      have h4 : 0 ≤ C2 * (P * Lg * Q) := mul_nonneg hC20.le h2
      have e : 2 * (44 * C2 * Lg * (Q * P))
          = 2 * (22 * C2 * Lg * (Q * P)) + 44 * (C2 * (P * Lg * Q)) := by ring
      linarith only [hεG, e, h4]
    have hpt : ∀ a ∈ Finset.range (W + 1), ∀ c ∈ Finset.range (W + 1),
        ((respS 0 ω 0 N d Dl).1 - ε ≤ (respS 0 ω 0 N a c).1 ∧
          (respS 0 ω 0 N a c).1 ≤ (respS 0 ω 0 N 0 0).1 + ε) ∧
        ((respS 0 ω 0 N d Dl).2 - ε ≤ (respS 0 ω 0 N a c).2 ∧
          (respS 0 ω 0 N a c).2 ≤ (respS 0 ω 0 N 0 0).2 + ε) := by
      intro a ha c hc
      have haW : ((a : ℤ) : ℝ) ≤ δ * D := by
        have h1 : a ≤ W := by simpa [Nat.lt_succ_iff] using ha
        exact le_trans (by exact_mod_cast h1) hWle
      have hcW : ((c : ℤ) : ℝ) ≤ δ * D := by
        have h1 : c ≤ W := by simpa [Nat.lt_succ_iff] using hc
        exact le_trans (by exact_mod_cast h1) hWle
      have ha0 : (0 : ℝ) ≤ ((a : ℤ) : ℝ) := by positivity
      have hc0 : (0 : ℝ) ≤ ((c : ℤ) : ℝ) := by positivity
      have hδD0 : 0 ≤ δ * D := by positivity
      have ha3 : |((a : ℤ) : ℝ)| ≤ 3 * δ * D := by rw [abs_of_nonneg ha0]; linarith
      have hc3 : |((c : ℤ) : ℝ)| ≤ 3 * δ * D := by rw [abs_of_nonneg hc0]; linarith
      have haD : |((a : ℤ) : ℝ)| ≤ D := ha3.trans h3D
      have hcD : |((c : ℤ) : ℝ)| ≤ D := hc3.trans h3D
      have h03 : |((0 : ℤ) : ℝ)| ≤ 3 * δ * D := by
        rw [Int.cast_zero, abs_zero]; positivity
      have hd3 : |(d : ℝ)| ≤ 3 * δ * D := by rw [abs_of_nonneg hd0]; exact hdhi3
      have hD3 : |(Dl : ℝ)| ≤ 3 * δ * D := by rw [abs_of_nonneg hDl0]; exact hDlhi
      have had : (a : ℤ) ≤ d := by
        have : ((a : ℤ) : ℝ) ≤ d := haW.trans hdlo1
        exact_mod_cast this
      have hcD' : (c : ℤ) ≤ Dl := by
        have : ((c : ℤ) : ℝ) ≤ Dl := hcW.trans hDllo
        exact_mod_cast this
      have hz : (0 : ℤ) ≤ (a : ℤ) := by positivity
      have hz' : (0 : ℤ) ≤ (c : ℤ) := by positivity
      have low1 := hcompF 0 a 0 c (cutL 0 ω 0 N 0 0 r) hz hz' h03 ha3
        (by rw [Int.cast_zero]; linarith) (by simp) (hvr 0 0 h00 h00)
      have up1 := hcompF a d c Dl (cutL 0 ω 0 N d Dl r) had hcD' ha3 hd3
        (by linarith) (by simp) (hvr d Dl hdD hDD)
      have low2 := hcompG 0 a 0 c (cutR 0 ω 0 N 0 0 s) hz hz' h03 hc3
        (by rw [Int.cast_zero]; linarith) (by simp) (hvm 0 0 h00 h00)
      have up2 := hcompG a d c Dl (cutR 0 ω 0 N d Dl s) had hcD' hc3 hD3
        (by linarith) (by simp) (hvm d Dl hdD hDD)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hav1 := P1_AvgSandwich_avg_between (fun a c => (respS 0 ω 0 N a c).1) W _ _
      (fun a ha c hc => (hpt a ha c hc).1)
    have hav2 := P1_AvgSandwich_avg_between (fun a c => (respS 0 ω 0 N a c).2) W _ _
      (fun a ha c hc => (hpt a ha c hc).2)
    rw [hshift, ← hP, ← hε]
    exact ⟨⟨hav1.1, hav1.2⟩, ⟨hav2.1, hav2.2⟩⟩
  · have hB0' : lawLeft lam {ω | ¬ (SolEnv ω ∧ GoodEnv ω)} = 0 := hB0
    refine le_trans (measure_union_le _ _) (le_trans (add_le_add (le_trans (measure_union_le _ _)
      (add_le_add (le_trans (measure_union_le _ _) (add_le_add (le_trans (measure_union_le _ _)
      (add_le_add hB0'.le hBT)) hBL)) hBF)) hBG) ?_)
    have he : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    rw [zero_add, ← ENNReal.ofReal_add (by positivity) he,
      ← ENNReal.ofReal_add (by positivity) he, ← ENNReal.ofReal_add (by positivity) he]
    apply ENNReal.ofReal_le_ofReal
    rw [← hexp]
    have e : (6 + 88 * C2 + 5) * Real.exp (-t)
        = 11 * Real.exp (-t) + 88 * (C2 * Real.exp (-t)) := by ring
    have h1 : 0 ≤ C2 * Real.exp (-t) := mul_nonneg hC20.le he
    linarith only [e, h1, he]

end ArwHyper

#print axioms ArwHyper.P1_AvgSandwich_holds
