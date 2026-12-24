/-
The corner bound of line 1579 (text lines 1575 to 1581).

The two copies of the stacks (the given one and the one centred at `floor (D a)`) have least
solutions that differ at every site by the shift of the stacks. This is checked on the
supersolution inequalities.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Variance.Steps
import PairedD1.FirstBound.Blocks
import ArwStacks.CountCocycle

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

lemma StripCornerPiece_cocycle (s : ℤ → Bool) (S : Set Bool) (a b : ℤ) :
    count (fun k => s (a + k)) S b = count s S (a + b) - count s S a := by
  rw [CountCocycle_holds.{0} s S a b]
  ring

/-- Every step is a left jump or a right jump. -/
lemma StripCornerPiece_both (e : ℤ → Bool) (q : ℤ) :
    count e {false} q + count e {true} q = q := by
  classical
  have h : ∀ s : Finset ℤ, ((∑ k ∈ s, if e k = false then (1 : ℤ) else 0)
      + ∑ k ∈ s, if e k = true then (1 : ℤ) else 0) = s.card := by
    intro s
    rw [← Finset.sum_add_distrib, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases e k <;> simp
  have h1 := h (Finset.Ioc 0 q)
  have h2 := h (Finset.Ioc q 0)
  rw [Int.card_Ioc] at h1 h2
  simp only [count, Set.mem_singleton_iff]
  omega

lemma StripCornerPiece_abs (e : ℤ → Bool) (q : ℤ) : |count e {false} q| ≤ |q| := by
  have h0 : ∀ S : Set Bool, count e S 0 = 0 := fun S => by simp [count]
  have h1 := StripCornerPiece_both e q
  rcases le_total 0 q with hq | hq
  · have a := L2aAux.count_mono_le e {false} hq
    have b := L2aAux.count_mono_le e {true} hq
    rw [h0] at a b
    rw [abs_of_nonneg a, abs_of_nonneg hq]
    omega
  · have a := L2aAux.count_mono_le e {false} hq
    have b := L2aAux.count_mono_le e {true} hq
    rw [h0] at a b
    rw [abs_of_nonpos a, abs_of_nonpos hq]
    omega

lemma StripCornerPiece_solEnv {ω : LineEnv} (hω : GoodEnv ω) : SolEnv ω := by
  intro u m t
  set h : ℤ → ℤ := fun s => if hs : (s - u - 1).toNat < m then t ⟨_, hs⟩ else 0 with hh
  have e : srcAt h u m 0 0 = t := by
    funext i
    have hi : (u + 1 + (i.1 : ℤ) - u - 1).toNat = i.1 := by omega
    simp only [srcAt, ite_self, add_zero, hh]
    rw [dite_eq_left (show (u + 1 + (i.1 : ℤ) - u - 1).toNat < m by rw [hi]; exact i.2)]
    exact congrArg t (Fin.ext hi)
  have := hω.2.2 h u m 0 0
  rwa [e] at this

/-- The left jumps across the cuts in the two copies. -/
lemma StripCornerPiece_sites {ω : LineEnv} (hω : GoodEnv ω) (h : ℤ → ℤ) (n : ℕ) (d : ℤ)
    (hW : GoodEnv (shiftEnv h h 0 n d 0 ω)) (a c : ℤ) (k : ℕ) (hk : k < n) :
    cutL h (shiftEnv h h 0 n d 0 ω) 0 n a c k
      = cutL h ω 0 n (a + d) (c + dlt h h 0 d 0 ω n) k - dlt h h 0 d 0 ω k := by
  set δ := dlt h h 0 d 0 ω with hδ
  set W := shiftEnv h h 0 n d 0 ω with hWdef
  set Q : ℕ → ℤ := fun i => leftIdx (ω.1 (0 + 1 + (i : ℤ))) (δ i) with hQ
  have hflux : ∀ i, fluxAt h h 0 0 i = 0 := fun i => by simp [fluxAt]
  have hδ0 : δ 0 = d := rfl
  have hδs : ∀ i : ℕ, δ (i + 1) = Q i - δ i := by
    intro i
    have e : δ (i + 1)
        = leftIdx (ω.1 (0 + (i : ℤ) + 1)) (δ i) - δ i + fluxAt h h 0 0 (i + 1) := rfl
    rw [e, hflux, add_zero, show (0 : ℤ) + (i : ℤ) + 1 = 0 + 1 + (i : ℤ) by ring]
  have hL : ∀ i : ℕ, count (ω.1 (0 + 1 + (i : ℤ))) {false} (Q i) = δ i := by
    intro i
    have hex := hω.2.1 (0 + 1 + (i : ℤ)) (δ i)
    simp only [hQ, leftIdx]
    rw [dite_eq_left hex]
    exact hex.choose_spec.2
  have hR : ∀ i : ℕ, count (ω.1 (0 + 1 + (i : ℤ))) {true} (Q i) = δ (i + 1) := by
    intro i
    have := StripCornerPiece_both (ω.1 (0 + 1 + (i : ℤ))) (Q i)
    rw [hL i] at this
    rw [hδs]
    omega
  have hq : ∀ i < n, shiftAt h h 0 n d 0 ω (0 + 1 + (i : ℤ)) = Q i := by
    intro i hi
    have e1 : (0 + 1 + (i : ℤ) - 0 - 1).toNat = i := by omega
    unfold shiftAt
    rw [ite_eq_left (by omega), e1]
  have hW1 : ∀ i < n, W.1 (0 + 1 + (i : ℤ)) = fun x => ω.1 (0 + 1 + (i : ℤ)) (Q i + x) := by
    intro i hi
    funext x
    show ω.1 _ (shiftAt h h 0 n d 0 ω (0 + 1 + (i : ℤ)) + x) = _
    rw [hq i hi]
  have hdp : ∀ (z : ℕ → ℤ), ∀ i < n,
      Lib_Blocks.dp W 0 (fun i => z i - Q i) i = Lib_Blocks.dp ω 0 z i - Q i := by
    intro z i hi
    have e : W.2 (0 + 1 + (i : ℤ)) (z i - Q i) = ω.2 (0 + 1 + (i : ℤ)) (z i) := by
      show ω.2 _ (shiftAt h h 0 n d 0 ω (0 + 1 + (i : ℤ)) + (z i - Q i)) = _
      rw [hq i hi, add_sub_cancel]
    simp only [Lib_Blocks.dp, e]
    ring
  have hfr : ∀ (z : ℕ → ℤ) (k : ℕ), k ≤ n →
      Lib_Blocks.fr W 0 a (Lib_Blocks.dp W 0 (fun i => z i - Q i)) k
        = Lib_Blocks.fr ω 0 (a + d) (Lib_Blocks.dp ω 0 z) k - δ k := by
    intro z k hk
    unfold Lib_Blocks.fr
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      rw [ite_eq_left rfl, ite_eq_left rfl, hδ0]
      ring
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      have hi : i < n := by omega
      have e : (0 : ℤ) + ((i + 1 : ℕ) : ℤ) = 0 + 1 + (i : ℤ) := by push_cast; ring
      rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel, e, hW1 i hi, hdp z i hi,
        StripCornerPiece_cocycle, hR i, add_sub_cancel]
  have hfl : ∀ (z : ℕ → ℤ) (k : ℕ), k ≤ n →
      Lib_Blocks.fl W 0 n c (Lib_Blocks.dp W 0 (fun i => z i - Q i)) k
        = Lib_Blocks.fl ω 0 n (c + δ n) (Lib_Blocks.dp ω 0 z) k - δ k := by
    intro z k hk
    unfold Lib_Blocks.fl
    by_cases h1 : k < n
    · have e : (0 : ℤ) + (k : ℤ) + 1 = 0 + 1 + (k : ℤ) := by ring
      rw [ite_eq_left h1, ite_eq_left h1, e, hW1 k h1, hdp z k h1, StripCornerPiece_cocycle, hL k,
        add_sub_cancel]
    · obtain rfl : k = n := by omega
      rw [ite_eq_right h1, ite_eq_right h1]
      ring
  have hsup : ∀ z : ℕ → ℤ, Lib_Blocks.IsSup h W 0 n a c (fun i => z i - Q i)
      ↔ Lib_Blocks.IsSup h ω 0 n (a + d) (c + δ n) z := by
    intro z
    refine forall₂_congr fun j hj => ?_
    rw [hfr z j (by omega), hfl z (j + 1) (by omega)]
    have h1 := hδs j
    dsimp only
    omega
  have hSω := StripCornerPiece_solEnv hω
  have hSW := StripCornerPiece_solEnv hW
  have h1 := Lib_Blocks.zN_isSup hSω h 0 n (a + d) (c + δ n)
  have h2 := Lib_Blocks.zN_le hSW ((hsup _).2 h1)
  have h3 := Lib_Blocks.zN_isSup hSW h 0 n a c
  have h4 : Lib_Blocks.IsSup h ω 0 n (a + d) (c + δ n)
      (fun i => Lib_Blocks.zN h W 0 n a c i + Q i) := by
    apply (hsup _).1
    simpa only [add_sub_cancel_right] using h3
  have h5 := Lib_Blocks.zN_le hSω h4
  have hz : Lib_Blocks.zN h W 0 n a c k
      = Lib_Blocks.zN h ω 0 n (a + d) (c + δ n) k - Q k := by
    have := h2 k hk
    have := h5 k hk
    omega
  have e : Lib_Blocks.dp W 0 (Lib_Blocks.zN h W 0 n a c) k
      = Lib_Blocks.dp W 0 (fun i => Lib_Blocks.zN h ω 0 n (a + d) (c + δ n) i - Q i) k := by
    simp only [Lib_Blocks.dp, hz]
  rw [Lib_Blocks.cutL_eq, Lib_Blocks.cutL_eq, ← hfl _ k (le_of_lt hk)]
  unfold Lib_Blocks.fl
  rw [ite_eq_left hk, ite_eq_left hk, e]

theorem StripCornerPiece_holds (𝓜 : Set Model) : StripCornerPiece 𝓜 := by
  intro hShift hGood _ hLoc hLaw hTail hScale hRate lam ε₀ S hR
  have hS := hScale lam ε₀ S hR
  have hlam := hR.lam_mem
  obtain ⟨C0, hC0, hloc⟩ :=
    hLoc lam (3 / 8) (5 / 8) 1 Real.sqrt S hS (hRate lam ε₀ S hR) (by norm_num)
  obtain ⟨CT, hCT, htail⟩ := hTail
  refine ⟨2 * C0 + 2, by linarith, ?_⟩
  intro l hl a u hu θ ε hε
  have hl' : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  set n : ℕ → ℕ := fun j => lenAt S j l with hn
  have hN : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hS.n_top
  have hN1 : ∀ᶠ j in atTop, 1 ≤ (S.n j : ℝ) := hN.eventually_ge_atTop 1
  have hbounds : ∀ j, (S.n j : ℝ) * l - 1 ≤ (n j : ℝ) ∧ (n j : ℝ) ≤ (S.n j : ℝ) * l := by
    intro j
    have h0 : 0 ≤ ⌊(S.n j : ℚ) * l⌋ := Int.floor_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) hl.le)
    have hc : (n j : ℝ) = ((⌊(S.n j : ℚ) * l⌋ : ℤ) : ℝ) := by
      have : ((n j : ℕ) : ℤ) = ⌊(S.n j : ℚ) * l⌋ := Int.toNat_of_nonneg h0
      exact_mod_cast this
    have b1 : ((⌊(S.n j : ℚ) * l⌋ : ℤ) : ℝ) ≤ (S.n j : ℝ) * l := by
      exact_mod_cast Int.floor_le ((S.n j : ℚ) * l)
    have b2 : (S.n j : ℝ) * l - 1 ≤ ((⌊(S.n j : ℚ) * l⌋ : ℤ) : ℝ) := by
      exact_mod_cast (Int.sub_one_lt_floor ((S.n j : ℚ) * l)).le
    rw [hc]
    exact ⟨b2, b1⟩
  have hnN : Tendsto (fun j => (n j : ℝ) / S.n j) atTop (𝓝 (l : ℝ)) := by
    have h0 : Tendsto (fun j => (l : ℝ) - ((S.n j : ℝ))⁻¹) atTop (𝓝 (l : ℝ)) := by
      simpa using tendsto_const_nhds.sub hN.inv_tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
    · filter_upwards [hN1] with j hj
      have hp : (0 : ℝ) < S.n j := by linarith
      rw [le_div_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne', mul_comm]
      exact (hbounds j).1
    · filter_upwards [hN1] with j hj
      have hp : (0 : ℝ) < S.n j := by linarith
      rw [div_le_iff₀ hp, mul_comm]
      exact (hbounds j).2
  have hntop : Tendsto (fun j => (n j : ℝ)) atTop atTop := by
    refine (Tendsto.pos_mul_atTop hl' hnN hN).congr' ?_
    filter_upwards [hN1] with j hj
    have hp : (S.n j : ℝ) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hp]
  have hn1 : ∀ᶠ j in atTop, 1 ≤ n j := by
    filter_upwards [hntop.eventually_ge_atTop 1] with j hj
    exact_mod_cast hj
  have hQmono : ∀ j m, 1 ≤ m → S.Q j 1 ≤ S.Q j m := by
    intro j m hm
    have h1 := (hS.ratio j 1 m le_rfl hm).2
    have h2 : (((1 : ℕ) : ℝ) / m) ^ (3 / 8 : ℝ) ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ (by norm_num)
      rw [Nat.cast_one]
      exact div_le_self zero_le_one (by exact_mod_cast hm)
    exact (div_le_one (hS.pos j m hm)).1 (h1.trans h2)
  have hQtop : Tendsto (fun j => S.Q j (n j)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hS.low_top
    filter_upwards [hn1] with j hj
    exact hQmono j _ hj
  have hconv := hS.conv n l hl' hnN
  have hsq : 0 < Real.sqrt l := Real.sqrt_pos.2 hl'
  set M : ℝ := 2 / (l : ℝ) * (2 / Real.sqrt l) * |a| + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  set t : ℝ := max 1 (Real.log (4 / ε)) with ht
  have ht1 : 1 ≤ t := le_max_left _ _
  have htε : 2 * Real.exp (-t) ≤ ε / 2 := by
    have h1 : Real.exp (-t) ≤ Real.exp (-Real.log (4 / ε)) :=
      Real.exp_le_exp.2 (neg_le_neg (le_max_right _ _))
    rw [Real.exp_neg (Real.log (4 / ε)), Real.exp_log (by positivity), inv_div] at h1
    linarith
  have hsmall : ∀ᶠ j in atTop,
      CT * (Real.sqrt (t * M / S.Q j (n j)) + t / S.Q j (n j)) ≤ 1 := by
    have h1 : Tendsto (fun j => t * M / S.Q j (n j)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hQtop
    have h2 : Tendsto (fun j => t / S.Q j (n j)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hQtop
    have h3 := (h1.sqrt.add h2).const_mul CT
    rw [Real.sqrt_zero, add_zero, mul_zero] at h3
    exact h3.eventually_le_const one_pos
  filter_upwards [hloc l hl' n hnN 1 u le_rfl hu θ (ε / 2) (half_pos hε), hn1,
    hQtop.eventually_ge_atTop 1, hsmall, hN1,
    hnN.eventually_const_le (half_lt_self hl'),
    hconv.eventually_const_le (half_lt_self hsq)] with j hj hnj hQ1 hsm hNj hrn hrQ
  set h : ℤ → ℤ := balanced (lam.rho) (θ j) with hh
  set D : ℝ := S.inUnit j with hD
  set d : ℤ := ⌊D * a⌋ with hd
  set Dn : ℝ := bigD (S.Q j) (n j) with hDn
  have hDn' : Dn = ((n j : ℝ) + 1) * S.Q j (n j) := rfl
  have hQ0 : 0 < S.Q j (n j) := by linarith
  have hn0 : (0 : ℝ) ≤ n j := Nat.cast_nonneg _
  have hDn1 : 1 ≤ Dn := by
    rw [hDn']
    exact one_le_mul_of_one_le_of_one_le (by linarith) hQ1
  have hunit : S.unit j = S.Q j (S.n j) := rfl
  have hQN : 0 < S.unit j := by
    rw [hunit]
    exact hS.pos j _ (by exact_mod_cast hNj)
  have hDa : D = S.n j * S.unit j := rfl
  have hD0 : 0 ≤ D := by rw [hDa]; positivity
  have hdD : |(d : ℝ) - D * a| ≤ 1 := by
    have h1 := Int.floor_le (D * a)
    have h2 := Int.lt_floor_add_one (D * a)
    rw [hd, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hdM : |(d : ℝ)| ≤ M * Dn := by
    have h1 : |(d : ℝ)| ≤ D * |a| + 1 := by
      have := abs_sub_abs_le_abs_sub (d : ℝ) (D * a)
      rw [abs_mul, abs_of_nonneg hD0] at this
      linarith
    have h2 : (S.n j : ℝ) ≤ 2 / (l : ℝ) * n j := by
      rw [le_div_iff₀ (by linarith)] at hrn
      rw [div_mul_eq_mul_div, le_div_iff₀ hl']
      linarith
    have h3 : S.unit j ≤ 2 / Real.sqrt l * S.Q j (n j) := by
      rw [le_div_iff₀ hQN] at hrQ
      rw [div_mul_eq_mul_div, le_div_iff₀ hsq]
      linarith
    have h4 : D ≤ 2 / (l : ℝ) * (2 / Real.sqrt l) * Dn := by
      have h5 : D ≤ (2 / (l : ℝ) * n j) * (2 / Real.sqrt l * S.Q j (n j)) := by
        rw [hDa]
        exact mul_le_mul h2 h3 hQN.le (by positivity)
      have h6 : (n j : ℝ) * S.Q j (n j) ≤ Dn := by
        rw [hDn']
        exact mul_le_mul_of_nonneg_right (by linarith) hQ0.le
      have h7 := mul_le_mul_of_nonneg_left h6
        (show (0 : ℝ) ≤ 2 / (l : ℝ) * (2 / Real.sqrt l) by positivity)
      linear_combination h5 + h7
    have h8 := mul_le_mul_of_nonneg_right h4 (abs_nonneg a)
    rw [hM]
    linear_combination h1 + h8 + hDn1
  have htraj : ∀ i, traj h h 0 d 0 i = d := by
    intro i
    simp [traj, fluxAt]
  have hcoarse : CT * (Real.sqrt ((n j : ℝ) * t * |(d : ℝ)|) + (n j : ℝ) * t) ≤ Dn := by
    have h1 : Real.sqrt ((n j : ℝ) * t * |(d : ℝ)|) ≤ Dn * Real.sqrt (t * M / S.Q j (n j)) := by
      have h2 : (n j : ℝ) * t * |(d : ℝ)| ≤ Dn ^ 2 * (t * M / S.Q j (n j)) := by
        have h3 : Dn ^ 2 * (t * M / S.Q j (n j)) = ((n j : ℝ) + 1) * t * (M * Dn) := by
          rw [hDn']
          field_simp
        rw [h3]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hdM
          (abs_nonneg _) (by positivity)
      refine (Real.sqrt_le_sqrt h2).trans ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    have h4 : (n j : ℝ) * t ≤ Dn * (t / S.Q j (n j)) := by
      have h5 : Dn * (t / S.Q j (n j)) = ((n j : ℝ) + 1) * t := by
        rw [hDn']
        field_simp
      rw [h5]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h6 := mul_le_mul_of_nonneg_left (add_le_add h1 h4) hCT.le
    have h7 := mul_le_mul_of_nonneg_left hsm (show (0 : ℝ) ≤ Dn by linarith)
    linear_combination h6 + h7
  -- the three exceptional sets
  set T : Set LineEnv := {ω | ∃ i ≤ n j, Dn < |(dlt h h 0 d 0 ω i : ℝ) - d|} with hTdef
  have hT : lawLeft lam T ≤ ENNReal.ofReal (ε / 2) := by
    have h1 := htail lam hlam h h 0 (n j) d 0 |(d : ℝ)| (fun i _ => by rw [htraj]) t ht1
    refine le_trans (measure_mono fun ω hω => ?_) (h1.trans (ENNReal.ofReal_le_ofReal htε))
    obtain ⟨i, hi, h2⟩ := hω
    refine ⟨i, hi, ?_⟩
    rw [htraj]
    exact lt_of_le_of_lt hcoarse h2
  have hmp := (hLaw lam hlam h h 0 (n j) d 0).2
  set B : Set LineEnv := {ω | ∃ a c : ℤ, |(a : ℝ)| ≤ 1 * Dn ∧ |(c : ℝ)| ≤ 1 * Dn ∧
    ∃ i : Fin (n j), C0 * (1 + u) * Dn
      < |(zsolS h ω 0 (n j) a c i : ℝ)| + |(ysolS h ω 0 (n j) a c i : ℝ)|} with hBdef
  have hB : lawLeft lam (shiftEnv h h 0 (n j) d 0 ⁻¹' B)
      ≤ ENNReal.ofReal (C0 * Real.exp (-u) + ε / 2) := by
    refine le_trans (Measure.le_map_apply hmp.measurable.aemeasurable B) ?_
    rw [hmp.map_eq]
    exact hj
  have hG : lawLeft lam {ω | ¬ GoodEnv ω} = 0 := ae_iff.1 (hGood lam hlam)
  have hsub : {ω : LineEnv | ∃ k < lenAt S j l,
        (2 * C0 + 2) * u * bigD (S.Q j) (lenAt S j l)
          < |(cutL h ω 0 (lenAt S j l) d d k : ℝ) - D * a|}
      ⊆ {ω | ¬ GoodEnv ω} ∪ T ∪ shiftEnv h h 0 (n j) d 0 ⁻¹' B := by
    rintro ω ⟨k, hk, hbad⟩
    replace hk : k < n j := hk
    change (2 * C0 + 2) * u * Dn < |(cutL h ω 0 (n j) d d k : ℝ) - D * a| at hbad
    by_cases hg : GoodEnv ω
    swap
    · exact Or.inl (Or.inl hg)
    by_cases hT' : ω ∈ T
    · exact Or.inl (Or.inr hT')
    refine Or.inr ?_
    have hdl : ∀ i ≤ n j, |(dlt h h 0 d 0 ω i : ℝ) - d| ≤ Dn := by
      intro i hi
      exact not_lt.1 fun hc => hT' ⟨i, hi, hc⟩
    have hW := (hShift ω hg h h 0 (n j) d 0).1
    refine ⟨0, d - dlt h h 0 d 0 ω (n j), ?_, ?_, ⟨k, hk⟩, ?_⟩
    · rw [Int.cast_zero, abs_zero]
      linarith
    · rw [Int.cast_sub, abs_sub_comm, one_mul]
      exact hdl _ le_rfl
    have hsites := StripCornerPiece_sites hg h (n j) d hW 0 (d - dlt h h 0 d 0 ω (n j)) k hk
    rw [zero_add, sub_add_cancel] at hsites
    have hcount : |cutL h (shiftEnv h h 0 (n j) d 0 ω) 0 (n j) 0 (d - dlt h h 0 d 0 ω (n j)) k|
        ≤ |ysolS h (shiftEnv h h 0 (n j) d 0 ω) 0 (n j) 0 (d - dlt h h 0 d 0 ω (n j))
            ⟨k, hk⟩| := by
      unfold cutL
      rw [dite_eq_left hk]
      exact StripCornerPiece_abs _ _
    have hcount' : |(cutL h (shiftEnv h h 0 (n j) d 0 ω) 0 (n j) 0
          (d - dlt h h 0 d 0 ω (n j)) k : ℝ)|
        ≤ |(ysolS h (shiftEnv h h 0 (n j) d 0 ω) 0 (n j) 0 (d - dlt h h 0 d 0 ω (n j))
            ⟨k, hk⟩ : ℝ)| := by
      exact_mod_cast hcount
    have hcut : (cutL h ω 0 (n j) d d k : ℝ)
        = (cutL h (shiftEnv h h 0 (n j) d 0 ω) 0 (n j) 0 (d - dlt h h 0 d 0 ω (n j)) k : ℝ)
          + dlt h h 0 d 0 ω k := by
      rw [hsites]
      push_cast
      ring
    have h1 : |(cutL h ω 0 (n j) d d k : ℝ) - D * a|
        ≤ |(cutL h (shiftEnv h h 0 (n j) d 0 ω) 0 (n j) 0 (d - dlt h h 0 d 0 ω (n j)) k : ℝ)|
          + |(dlt h h 0 d 0 ω k : ℝ) - d| + |(d : ℝ) - D * a| := by
      rw [hcut]
      refine le_trans (le_of_eq (congrArg _ ?_)) (abs_add_three _ _ _)
      ring
    have h2 := hdl k hk.le
    have h3 : C0 * (1 + u) * Dn + 2 * Dn ≤ (2 * C0 + 2) * u * Dn := by
      have h4 : C0 * (1 + u) + 2 ≤ (2 * C0 + 2) * u := by
        have h5 := mul_le_mul_of_nonneg_left hu hC0.le
        linear_combination h5 + 2 * hu
      have h6 := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ Dn by linarith)
      linear_combination h6
    have h7 := abs_nonneg (zsolS h (shiftEnv h h 0 (n j) d 0 ω) 0 (n j) 0
      (d - dlt h h 0 d 0 ω (n j)) ⟨k, hk⟩ : ℝ)
    linarith
  refine le_trans (measure_mono hsub) ?_
  refine le_trans (measure_union_le _ _) ?_
  refine le_trans (add_le_add (measure_union_le _ _) le_rfl) ?_
  rw [hG, zero_add]
  refine le_trans (add_le_add hT hB) ?_
  have h8 : 0 ≤ C0 * Real.exp (-u) := mul_nonneg hC0.le (Real.exp_pos _).le
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h9 := mul_le_mul_of_nonneg_right (show C0 ≤ 2 * C0 + 2 by linarith) (Real.exp_pos (-u)).le
  linarith

end ArwHyper.Variance
