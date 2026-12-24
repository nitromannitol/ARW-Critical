/-
The anchors (line 794): on a grid of centres the shift of the two stacks gives inputs close to the
centres at which the residual is small, and they bracket every input of the box.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements
import PairedD1.LimitFamily.Basics
import ArwStacks.AllMeasurable

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-! ### The responses are measurable -/

lemma AnchorGridStmt_restr (u : ℤ) (m : ℕ) : Measurable (restr u m) := by
  refine Measurable.prodMk ?_ ?_
  · exact Measurable.of_eval fun i => Measurable.of_eval fun k =>
      (measurable_pi_apply k).comp ((measurable_pi_apply _).comp measurable_fst)
  · exact Measurable.of_eval fun i => Measurable.of_eval fun k =>
      (measurable_pi_apply k).comp ((measurable_pi_apply _).comp measurable_snd)

lemma AnchorGridStmt_sol (lam : Model) (θ : ℝ) (u : ℤ) (m : ℕ) (a c : ℤ) :
    Measurable fun ω => sol lam θ ω u m a c := by
  have hy : ∀ t : Fin m → ℤ, Measurable fun e : Env (fun _ : Fin m => Bool) =>
      (lineZ m).ysol e t := by
    intro t
    have hF : Measurable fun p : (Fin m → ℤ) × Env (fun _ : Fin m => Bool) => dep p.2.2 p.1 :=
      measurable_from_prod_countable_right fun z => AllMeas.measurable_dep z
    exact hF.comp ((AllMeas.measurable_zsol (lineZ m) t).prodMk measurable_id)
  exact (hy _).comp (AnchorGridStmt_restr u m)

attribute [local irreducible] ArwStacks.count in
lemma AnchorGridStmt_count (i : ℤ) (S : Set Bool) (l : LineEnv → ℤ) (hl : Measurable l) :
    Measurable fun ω : LineEnv => count (ω.1 i) S (l ω) := by
  have hS : MeasurableSet S := S.toFinite.measurableSet
  have hn : ∀ n : ℤ, Measurable fun ω : LineEnv => count (ω.1 i) S n := fun n =>
    AllMeas.measurable_count (fun ω : LineEnv => ω.1 i)
      (fun k => (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)) S hS n
  refine measurable_to_countable' fun z => ?_
  have e : (fun ω : LineEnv => count (ω.1 i) S (l ω)) ⁻¹' {z}
      = ⋃ n : ℤ, l ⁻¹' {n} ∩ (fun ω : LineEnv => count (ω.1 i) S n) ⁻¹' {z} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      exists_eq_left']
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    (hl (measurableSet_singleton n)).inter (hn n (measurableSet_singleton z))

lemma AnchorGridStmt_resp (lam : Model) (θ : ℝ) (u : ℤ) (m : ℕ) (a c : ℤ) :
    Measurable fun ω => resp lam θ ω u m a c := by
  unfold resp
  split_ifs with h
  · have hcast : Measurable fun z : ℤ => (z : ℝ) := measurable_from_top
    refine Measurable.prodMk (hcast.comp (measurable_const.sub ?_))
      (hcast.comp (measurable_const.sub ?_))
    · exact AnchorGridStmt_count _ _ _ ((measurable_pi_apply _).comp
        (AnchorGridStmt_sol lam θ u m a c))
    · exact AnchorGridStmt_count _ _ _ ((measurable_pi_apply _).comp
        (AnchorGridStmt_sol lam θ u m a c))
  · exact measurable_const

lemma AnchorGridStmt_errZero (lam : Model) (θ : ℝ) (m : ℕ) : Measurable fun ω => errZero lam θ ω m := by
  have h := AnchorGridStmt_resp lam θ 0 m 0 0
  exact (continuous_abs.measurable.comp (measurable_fst.comp h)).max
    (continuous_abs.measurable.comp (measurable_snd.comp h))

/-! ### The tail of the residual at zero input -/

lemma AnchorGridStmt_markov (lam : Model) (θ q s : ℝ) (m : ℕ) (hq : 0 < q)
    (hmom : ∫⁻ ω, ENNReal.ofReal (Real.exp (errZero lam θ ω m / q)) ∂lawLeft lam ≤ 2) :
    lawLeft lam {ω | s * q < errZero lam θ ω m} ≤ ENNReal.ofReal (2 * Real.exp (-s)) := by
  have hf : Measurable fun ω => ENNReal.ofReal (Real.exp (errZero lam θ ω m / q)) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((AnchorGridStmt_errZero lam θ m).div_const q))
  have h1 := (mul_meas_ge_le_lintegral (μ := lawLeft lam) hf
    (ENNReal.ofReal (Real.exp s))).trans hmom
  have h2 : {ω | s * q < errZero lam θ ω m} ⊆
      {ω | ENNReal.ofReal (Real.exp s)
        ≤ ENNReal.ofReal (Real.exp (errZero lam θ ω m / q))} := by
    intro ω hω
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [le_div_iff₀ hq]
    exact le_of_lt hω
  have h3 : ENNReal.ofReal (Real.exp (-s)) * ENNReal.ofReal (Real.exp s) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  calc lawLeft lam {ω | s * q < errZero lam θ ω m}
      ≤ lawLeft lam {ω | ENNReal.ofReal (Real.exp s)
          ≤ ENNReal.ofReal (Real.exp (errZero lam θ ω m / q))} := measure_mono h2
    _ = ENNReal.ofReal (Real.exp (-s)) * (ENNReal.ofReal (Real.exp s)
          * lawLeft lam {ω | ENNReal.ofReal (Real.exp s)
              ≤ ENNReal.ofReal (Real.exp (errZero lam θ ω m / q))}) := by
        rw [← mul_assoc, h3, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-s)) * 2 := mul_le_mul' le_rfl h1
    _ = ENNReal.ofReal (2 * Real.exp (-s)) := by
        rw [mul_comm 2, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_ofNat]

/-! ### The numbers -/

/-- The position error of one centre is at most a quarter of the grid spacing. -/
lemma AnchorGridStmt_position (C γ L q t M V N : ℝ) (hC : 0 < C) (hγ : 0 < γ) (hL : 0 ≤ L)
    (hq : 0 < q) (ht : 1 ≤ t) (hN : 0 ≤ N) (hM : (N + 1) * t * q = M)
    (hV : V ≤ 7 * M) (hq1 : (32 * C / γ ^ 2) ^ 2 * (7 * (1 + L)) ≤ q)
    (hq2 : 32 * C * (1 + L) / γ ^ 2 ≤ q) :
    C * (Real.sqrt (N * (t + L) * V) + N * (t + L)) ≤ γ ^ 2 * M / 16 := by
  have hM0 : 0 ≤ M := by rw [← hM]; positivity
  have htL : t + L ≤ t * (1 + L) := by nlinarith
  have hNt : N * (t + L) ≤ M * (1 + L) / q := by
    have e : M * (1 + L) / q = (N + 1) * (t * (1 + L)) := by
      rw [← hM]; field_simp
    rw [e]
    exact mul_le_mul (by linarith) htL (by linarith) (by linarith)
  have h2 : N * (t + L) ≤ γ ^ 2 * M / (32 * C) := by
    refine hNt.trans ?_
    rw [div_le_iff₀ hq]
    have h3 : 32 * C * (1 + L) ≤ q * γ ^ 2 := (div_le_iff₀ (by positivity)).1 hq2
    have h4 : γ ^ 2 * M / (32 * C) * q = M * (q * γ ^ 2) / (32 * C) := by ring
    rw [h4, le_div_iff₀ (by positivity)]
    calc M * (1 + L) * (32 * C) = M * (32 * C * (1 + L)) := by ring
      _ ≤ M * (q * γ ^ 2) := mul_le_mul_of_nonneg_left h3 hM0
  have h5 : Real.sqrt (N * (t + L) * V) ≤ γ ^ 2 * M / (32 * C) := by
    rw [Real.sqrt_le_left (by positivity)]
    have h6 : N * (t + L) * V ≤ M * (1 + L) / q * (7 * M) := by
      have h7 : 0 ≤ N * (t + L) := mul_nonneg hN (by linarith)
      exact (mul_le_mul_of_nonneg_left hV h7).trans
        (mul_le_mul_of_nonneg_right hNt (by linarith))
    refine h6.trans ?_
    have e : M * (1 + L) / q * (7 * M) = M ^ 2 * (7 * (1 + L)) / q := by ring
    rw [e, div_le_iff₀ hq]
    have h8 : (γ ^ 2 * M / (32 * C)) ^ 2 * q
        = M ^ 2 * q / (32 * C / γ ^ 2) ^ 2 := by
      field_simp
    rw [h8, le_div_iff₀ (by positivity)]
    calc M ^ 2 * (7 * (1 + L)) * (32 * C / γ ^ 2) ^ 2
        = M ^ 2 * ((32 * C / γ ^ 2) ^ 2 * (7 * (1 + L))) := by ring
      _ ≤ M ^ 2 * q := mul_le_mul_of_nonneg_left hq1 (sq_nonneg _)
  calc C * (Real.sqrt (N * (t + L) * V) + N * (t + L))
      ≤ C * (γ ^ 2 * M / (32 * C) + γ ^ 2 * M / (32 * C)) :=
        mul_le_mul_of_nonneg_left (add_le_add h5 h2) hC.le
    _ = γ ^ 2 * M / 16 := by field_simp; ring

/-- The grid has at most `(2 / γ) ^ 7 / 12` centres. -/
lemma AnchorGridStmt_log (γ G : ℝ) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hG : 1 ≤ G)
    (hG9 : G ≤ (9 / γ ^ 2) ^ 2) : Real.log (12 * G) ≤ 7 * Real.log (2 / γ) := by
  have h1 : 12 * G ≤ (2 / γ) ^ 7 := by
    refine (mul_le_mul_of_nonneg_left hG9 (by norm_num)).trans ?_
    have h3 : γ ^ 3 ≤ (1 / 8) ^ 3 := pow_le_pow_left₀ hγ.le hγ8 3
    have e1 : 12 * (9 / γ ^ 2) ^ 2 = 972 * γ ^ 3 / γ ^ 7 := by field_simp; ring
    have e2 : (2 / γ) ^ 7 = 128 / γ ^ 7 := by rw [div_pow]; norm_num
    rw [e1, e2]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    norm_num at h3
    linarith
  refine (Real.log_le_log (by linarith) h1).trans (le_of_eq ?_)
  rw [Real.log_pow]
  norm_num

/-! ### The anchors -/

theorem AnchorGridStmt_holds (𝓜 : Set Model) : AnchorGridStmt 𝓜 := by
  intro change lam b B hcon
  obtain ⟨hlam, hb, -, -⟩ := hcon
  obtain ⟨C, hC, hch⟩ := change lam hlam
  refine ⟨7, by norm_num, fun γ hγ hγ8 => ?_⟩
  set K : ℕ := ⌈4 / γ ^ 2⌉₊ + 2 with hK
  set I : Finset (ℤ × ℤ) := Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K with hI
  set L : ℝ := Real.log (12 * I.card) with hL
  refine ⟨max (max 1 (16 / γ ^ 2))
    (max ((32 * C / γ ^ 2) ^ 2 * (7 * (1 + L))) (32 * C * (1 + L) / γ ^ 2)),
    fun n Q hn hQ hQ1 θ t ht => ?_⟩
  have hγ2 : 0 < γ ^ 2 := by positivity
  have hγ64 : γ ^ 2 ≤ 1 / 64 := by
    have := pow_le_pow_left₀ hγ.le hγ8 2
    norm_num at this ⊢
    exact this
  have h64 : 64 ≤ 1 / γ ^ 2 := by
    rw [le_div_iff₀ hγ2]
    linarith
  have hn16 : (16 : ℝ) ≤ n := by
    refine le_trans ?_ hn
    rw [le_div_iff₀ hγ]
    linarith
  have hn1 : 1 ≤ n := by
    have : (16 : ℕ) ≤ n := by exact_mod_cast hn16
    omega
  set q := Q n with hq
  have hq0 : 0 < q := hQ.pos n hn1 le_rfl
  have hQ1q : Q 1 ≤ q := by
    have h1 := (hQ.ratio 1 n le_rfl hn1 le_rfl).2
    have h2 : (((1 : ℕ) : ℝ) / n) ^ b ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ hb.le
      rw [div_le_one (by linarith)]
      exact_mod_cast hn1
    exact (div_le_one hq0).1 (h1.trans h2)
  have hqQ0 := hQ1.trans hQ1q
  simp only [max_le_iff] at hqQ0
  obtain ⟨⟨hq1, hq16⟩, hqa, hqb⟩ := hqQ0
  set M := t * bigD Q n with hMdef
  have hMe : ((n : ℝ) + 1) * t * q = M := by
    rw [hMdef, bigD, ← hq]
    ring
  have hMn : (n : ℝ) + 1 ≤ M := by
    have h1 : 1 ≤ t * q := one_le_mul_of_one_le_of_one_le ht hq1
    calc (n : ℝ) + 1 = ((n : ℝ) + 1) * 1 := (mul_one _).symm
      _ ≤ ((n : ℝ) + 1) * (t * q) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = M := by rw [← hMe]; ring
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hMn
  set h := γ ^ 2 * M / 4 with hh
  have hh0 : 0 < h := by positivity
  have hhn : 4 * ((n : ℝ) + 1) ≤ h := by
    have h1 : 16 ≤ q * γ ^ 2 := (div_le_iff₀ hγ2).1 hq16
    have h2 : ((n : ℝ) + 1) * 16 ≤ M * γ ^ 2 := by
      calc ((n : ℝ) + 1) * 16 ≤ ((n : ℝ) + 1) * (q * γ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ ((n : ℝ) + 1) * t * (q * γ ^ 2) :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) ht)
              (by positivity)
        _ = M * γ ^ 2 := by rw [← hMe]; ring
    have h3 : h = M * γ ^ 2 / 4 := by rw [hh]; ring
    linarith
  have hh68 : 68 ≤ h := le_trans (by linarith) hhn
  have hhM : 256 * h ≤ M := by
    have : γ ^ 2 * M ≤ 1 / 64 * M := mul_le_mul_of_nonneg_right hγ64 hM0.le
    linarith
  have hKlo : 4 / γ ^ 2 + 2 ≤ (K : ℝ) := by
    rw [hK]
    push_cast
    have := Nat.le_ceil (4 / γ ^ 2)
    linarith
  have hKhi : (K : ℝ) ≤ 4 / γ ^ 2 + 3 := by
    rw [hK]
    push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 / γ ^ 2 by positivity)
    linarith
  have hKh : (K : ℝ) * h ≤ M + 3 * h := by
    refine (mul_le_mul_of_nonneg_right hKhi hh0.le).trans (le_of_eq ?_)
    rw [hh]
    field_simp
  have hcard : (I.card : ℝ) = (2 * (K : ℝ) + 1) ^ 2 := by
    have : I.card = (2 * K + 1) * (2 * K + 1) := by
      rw [hI, Finset.card_product, Int.card_Icc]
      congr 1 <;> omega
    rw [this]
    push_cast
    ring
  have hcard1 : (1 : ℝ) ≤ I.card := by
    rw [hcard]
    exact one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) K; linarith)
  have hcard9 : (I.card : ℝ) ≤ (9 / γ ^ 2) ^ 2 := by
    rw [hcard]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have e1 : 4 / γ ^ 2 = 4 * (1 / γ ^ 2) := by ring
    have e2 : 9 / γ ^ 2 = 9 * (1 / γ ^ 2) := by ring
    rw [e2]
    rw [e1] at hKhi
    linarith
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hL7 : L ≤ 7 * Real.log (2 / γ) := AnchorGridStmt_log γ _ hγ hγ8 hcard1 hcard9
  have hlog0 : 0 ≤ Real.log (2 / γ) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hγ]
    linarith
  -- the centres and the shifts that reach them
  set P : ℤ → ℤ := fun k => ⌊(k : ℝ) * h⌋ with hP
  set J : ℤ × ℤ → ℤ := fun p => round (((P p.2 - P p.1 : ℤ) : ℝ) / ((n : ℝ) + 1)) with hJ
  set D : ℤ × ℤ → ℤ := fun p => P p.1 + J p with hD
  choose T Δ hT _ hid htail using fun p : ℤ × ℤ => hch n hn1 θ (D p) (J p)
  set bad : ℤ × ℤ → Set LineEnv := fun p =>
    ({ω | C * (Real.sqrt (n * (t + L) * (|(D p : ℝ)| + n * |(J p : ℝ)|)) + n * (t + L))
        < |(Δ p ω : ℝ) - D p - n * J p|} ∪
      T p ⁻¹' {ω | (t + L) * q < errZero lam θ ω n}) ∪
    {ω | ¬ ∀ a c : ℤ, resp lam θ ω 0 n (a + D p - J p) (c + Δ p ω)
      = resp lam θ (T p ω) 0 n a c + (-(J p : ℝ), (J p : ℝ))} with hbad
  have hmeas : ∀ p, lawLeft lam (bad p) ≤ ENNReal.ofReal (4 * Real.exp (-(t + L))) := by
    intro p
    have h1 := htail p (t + L) (by linarith)
    have h2 : lawLeft lam (T p ⁻¹' {ω | (t + L) * q < errZero lam θ ω n})
        ≤ ENNReal.ofReal (2 * Real.exp (-(t + L))) := by
      rw [(hT p).measure_preimage (measurableSet_lt measurable_const
        (AnchorGridStmt_errZero lam θ n)).nullMeasurableSet]
      exact AnchorGridStmt_markov lam θ q (t + L) n hq0 (hQ.moment n hn1 le_rfl θ)
    have h3 : lawLeft lam {ω | ¬ ∀ a c : ℤ, resp lam θ ω 0 n (a + D p - J p) (c + Δ p ω)
        = resp lam θ (T p ω) 0 n a c + (-(J p : ℝ), (J p : ℝ))} = 0 := ae_iff.1 (hid p)
    refine (measure_union_le _ _).trans ?_
    rw [h3, add_zero]
    refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hsub : anchorBad lam Q n γ 7 θ t ⊆ ⋃ p ∈ I, bad p := by
    intro ω hω
    by_contra hnot
    refine hω fun a c ha hc => ?_
    have good : ∀ p ∈ I, |(Δ p ω : ℝ) - P p.2| ≤ h / 2 ∧
        resAt lam θ ω 0 n (P p.1) (Δ p ω) ≤ 7 * (t + Real.log (2 / γ)) * q := by
      intro p hp
      have hω' : ω ∉ bad p := fun hc' => hnot (Set.mem_biUnion hp hc')
      simp only [hbad, Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt, not_not,
        Set.mem_preimage] at hω'
      obtain ⟨⟨hpos, herr⟩, hident⟩ := hω'
      have hPb : ∀ k : ℤ, -(K : ℤ) ≤ k → k ≤ K → |(P k : ℝ)| ≤ 2 * M := by
        intro k hk1 hk2
        have hk : |(k : ℝ)| ≤ K := by
          rw [abs_le]
          exact ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩
        have h1 : |(k : ℝ) * h| ≤ M + 3 * h := by
          rw [abs_mul, abs_of_pos hh0]
          exact (mul_le_mul_of_nonneg_right hk hh0.le).trans hKh
        rw [abs_le] at h1 ⊢
        have h2 := Int.floor_le ((k : ℝ) * h)
        have h3 := Int.lt_floor_add_one ((k : ℝ) * h)
        simp only [hP]
        constructor <;> linarith [h1.1, h1.2]
      rw [hI, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      have hP1 := hPb p.1 hp.1.1 hp.1.2
      have hP2 := hPb p.2 hp.2.1 hp.2.2
      have hJr : |((P p.2 - P p.1 : ℤ) : ℝ) / ((n : ℝ) + 1) - (J p : ℝ)| ≤ 1 / 2 :=
        abs_sub_round _
      have hn0 : (0 : ℝ) < n + 1 := by positivity
      have hdist : |((n : ℝ) + 1) * J p - ((P p.2 : ℝ) - P p.1)| ≤ ((n : ℝ) + 1) / 2 := by
        have e : ((n : ℝ) + 1) * J p - ((P p.2 : ℝ) - P p.1)
            = -(((n : ℝ) + 1) * (((P p.2 - P p.1 : ℤ) : ℝ) / ((n : ℝ) + 1) - (J p : ℝ))) := by
          push_cast
          field_simp
          ring
        rw [e, abs_neg, abs_mul, abs_of_pos hn0]
        calc ((n : ℝ) + 1) * _ ≤ ((n : ℝ) + 1) * (1 / 2) := mul_le_mul_of_nonneg_left hJr hn0.le
          _ = _ := by ring
      have hJM : ((n : ℝ) + 1) * |(J p : ℝ)| ≤ 5 * M := by
        have h1 : |((n : ℝ) + 1) * J p| ≤ 5 * M := by
          rw [abs_le] at hdist hP1 hP2 ⊢
          constructor <;> linarith [hdist.1, hdist.2, hP1.1, hP1.2, hP2.1, hP2.2]
        rwa [abs_mul, abs_of_pos hn0] at h1
      have hDp : (D p : ℝ) = (P p.1 : ℝ) + J p := by
        simp only [hD]
        push_cast
        ring
      have hV : |(D p : ℝ)| + n * |(J p : ℝ)| ≤ 7 * M := by
        have h1 : |(D p : ℝ)| ≤ |(P p.1 : ℝ)| + |(J p : ℝ)| := by
          rw [hDp]
          exact abs_add_le _ _
        linarith
      have he : |(Δ p ω : ℝ) - D p - n * J p| ≤ h / 4 := by
        refine hpos.trans (le_trans (AnchorGridStmt_position C γ L q t M _ n hC hγ hL0 hq0 ht
          (Nat.cast_nonneg n) hMe hV hqa hqb) (le_of_eq ?_))
        rw [hh]
        ring
      refine ⟨?_, ?_⟩
      · have e : (Δ p ω : ℝ) - P p.2 = ((Δ p ω : ℝ) - D p - n * J p)
            + (((n : ℝ) + 1) * J p - ((P p.2 : ℝ) - P p.1)) := by
          rw [hDp]
          ring
        rw [e]
        refine (abs_add_le _ _).trans ((add_le_add he hdist).trans ?_)
        linarith
      · have h0 := hident 0 0
        have ea : 0 + D p - J p = P p.1 := by simp only [hD]; ring
        rw [ea, zero_add] at h0
        set e := (Δ p ω : ℝ) - D p - n * J p with hedef
        have hx : ((P p.1 : ℝ) - (Δ p ω : ℝ)) / ((n : ℝ) + 1)
            = -(J p : ℝ) - e / ((n : ℝ) + 1) := by
          rw [hedef, hDp]
          field_simp
          ring
        have hy : ((Δ p ω : ℝ) - (P p.1 : ℝ)) / ((n : ℝ) + 1)
            = (J p : ℝ) + e / ((n : ℝ) + 1) := by
          rw [show (Δ p ω : ℝ) - (P p.1 : ℝ) = -((P p.1 : ℝ) - (Δ p ω : ℝ)) by ring, neg_div, hx]
          ring
        have hen : |e / ((n : ℝ) + 1)| ≤ t * q := by
          rw [abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
          refine he.trans ?_
          have h1 : h ≤ M := by linarith
          have h2 : t * q * ((n : ℝ) + 1) = M := by rw [← hMe]; ring
          linarith
        have hF : |(resp lam θ (T p ω) 0 n 0 0).1| ≤ (t + L) * q :=
          (le_max_left _ _).trans herr
        have hG : |(resp lam θ (T p ω) 0 n 0 0).2| ≤ (t + L) * q :=
          (le_max_right _ _).trans herr
        have hfin : (t + L) * q + t * q ≤ 7 * (t + Real.log (2 / γ)) * q := by
          have : t + L + t ≤ 7 * (t + Real.log (2 / γ)) := by linarith
          calc (t + L) * q + t * q = (t + L + t) * q := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right this hq0.le
        unfold resAt bigger
        rw [h0]
        simp only [Prod.fst_add, Prod.snd_add]
        rw [hx, hy]
        refine max_le ?_ ?_
        · rw [show (resp lam θ (T p ω) 0 n 0 0).1 + -(J p : ℝ) - (-(J p : ℝ) - e / ((n : ℝ) + 1))
              = (resp lam θ (T p ω) 0 n 0 0).1 + e / ((n : ℝ) + 1) by ring]
          exact (abs_add_le _ _).trans ((add_le_add hF hen).trans hfin)
        · rw [show (resp lam θ (T p ω) 0 n 0 0).2 + (J p : ℝ) - ((J p : ℝ) + e / ((n : ℝ) + 1))
              = (resp lam θ (T p ω) 0 n 0 0).2 - e / ((n : ℝ) + 1) by ring]
          exact (abs_sub _ _).trans ((add_le_add hG hen).trans hfin)
    -- the two anchors of one input
    have hcell : ∀ x : ℤ, |(x : ℝ)| ≤ M → ∃ k : ℤ,
        (-(K : ℤ) ≤ k - 1 ∧ k - 1 ≤ K) ∧ (-(K : ℤ) ≤ k + 2 ∧ k + 2 ≤ K) ∧
        (k : ℝ) * h ≤ x ∧ (x : ℝ) - h < (k : ℝ) * h := by
      intro x hx
      set k := ⌊(x : ℝ) / h⌋ with hk
      have h1 : (k : ℝ) ≤ x / h := Int.floor_le _
      have h2 : (x : ℝ) / h < k + 1 := Int.lt_floor_add_one _
      have h3 : |(x : ℝ) / h| ≤ 4 / γ ^ 2 := by
        rw [abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
        refine hx.trans (le_of_eq ?_)
        rw [hh]
        field_simp
      rw [abs_le] at h3
      have h4 : -(K : ℝ) ≤ (k : ℝ) - 1 := by linarith [h3.1]
      have h5 : (k : ℝ) + 2 ≤ K := by linarith [h3.2]
      have h6 : -(K : ℤ) ≤ k - 1 := by exact_mod_cast h4
      have h7 : k + 2 ≤ (K : ℤ) := by exact_mod_cast h5
      refine ⟨k, ⟨h6, by omega⟩, ⟨by omega, h7⟩, (le_div_iff₀ hh0).1 h1, ?_⟩
      have h8 := (div_lt_iff₀ hh0).1 h2
      linarith
    obtain ⟨k, hk1, hk2, hka, hkb⟩ := hcell a ha
    obtain ⟨l, hl1, hl2, hla, hlb⟩ := hcell c hc
    have hlo : (k - 1, l - 1) ∈ I := by
      rw [hI, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨hk1, hl1⟩
    have hhi : (k + 2, l + 2) ∈ I := by
      rw [hI, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨hk2, hl2⟩
    obtain ⟨hclo, hrlo⟩ := good _ hlo
    obtain ⟨hchi, hrhi⟩ := good _ hhi
    have hPf : ∀ m : ℤ, (P m : ℝ) ≤ (m : ℝ) * h ∧ (m : ℝ) * h - 1 < P m := by
      intro m
      refine ⟨Int.floor_le _, ?_⟩
      have := Int.lt_floor_add_one ((m : ℝ) * h)
      simp only [hP]
      linarith
    have a0 := hPf (k - 1)
    have a1 := hPf (k + 2)
    have c0 := hPf (l - 1)
    have c1 := hPf (l + 2)
    push_cast at a0 a1 c0 c1
    rw [abs_le] at hclo hchi ha hc
    have e4 : 4 * γ ^ 2 * t * bigD Q n = 16 * h := by rw [hh, hMdef]; ring
    have e3 : 3 * t * bigD Q n = 3 * M := by rw [hMdef]; ring
    refine ⟨P (k - 1), Δ (k - 1, l - 1) ω, P (k + 2), Δ (k + 2, l + 2) ω,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrlo, hrhi⟩
    · have : (P (k - 1) : ℝ) ≤ a := by linarith [a0.1]
      exact_mod_cast this
    · have : (a : ℝ) ≤ P (k + 2) := by linarith [a1.2]
      exact_mod_cast this
    · have : (Δ (k - 1, l - 1) ω : ℝ) ≤ c := by linarith [c0.1, hclo.2]
      exact_mod_cast this
    · have : (c : ℝ) ≤ Δ (k + 2, l + 2) ω := by linarith [c1.2, hchi.1]
      exact_mod_cast this
    · rw [e4]
      linarith [a1.1, a0.2]
    · rw [e4]
      linarith [c1.1, c0.2, hclo.1, hchi.2]
    · rw [e3, abs_le]
      constructor <;> linarith [a0.1, a0.2, ha.1, ha.2]
    · rw [e3, abs_le]
      constructor <;> linarith [c0.1, c0.2, hclo.1, hclo.2, hc.1, hc.2]
    · rw [e3, abs_le]
      constructor <;> linarith [a1.1, a1.2, ha.1, ha.2]
    · rw [e3, abs_le]
      constructor <;> linarith [c1.1, c1.2, hchi.1, hchi.2, hc.1, hc.2]
  calc lawLeft lam (anchorBad lam Q n γ 7 θ t)
      ≤ lawLeft lam (⋃ p ∈ I, bad p) := measure_mono hsub
    _ ≤ ∑ p ∈ I, lawLeft lam (bad p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ I, ENNReal.ofReal (4 * Real.exp (-(t + L))) :=
        Finset.sum_le_sum fun p _ => hmeas p
    _ = ENNReal.ofReal (Real.exp (-t) / 3) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        have h1 : Real.exp (-(t + L)) = Real.exp (-t) / (12 * I.card) := by
          rw [neg_add, Real.exp_add, Real.exp_neg L, hL,
            Real.exp_log (by linarith), div_eq_mul_inv]
        rw [h1]
        have h2 : (I.card : ℝ) ≠ 0 := by positivity
        field_simp
        ring

end ArwHyper
