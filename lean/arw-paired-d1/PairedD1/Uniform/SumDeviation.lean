/-
The number of times `i < M` after which an integer process stays strictly above its value at `i`
is within `C √M` of its mean `p M` in `L¹`, if the process starts at `0`, goes up by at most one
at a time and is within `C √i` of `p i`, with `p ≥ 1/2`.

The process has probability at most `40 C / √u` of ever being below `-u`: a hit at time `j` is
seen as a deviation at a time of a sequence that grows geometrically. The number counted is at most
the increase of the future minimum of the process.
-/
import PairedD1.Uniform.Statements

open MeasureTheory ProbabilityTheory ArwStacks ArwPoint
open scoped Classical ENNReal

namespace ArwPaired

/-- The times at which the deviation of the process is looked at. -/
private def tm (u : ℕ) : ℕ → ℕ
  | 0 => u
  | k + 1 => (4 * tm u k + 2) / 3

private lemma tm_succ (u k : ℕ) : tm u (k + 1) = (4 * tm u k + 2) / 3 := rfl

private lemma tm_ge (u : ℕ) (hu : 1 ≤ u) (k : ℕ) : u + k ≤ tm u k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [tm_succ]
    omega

private lemma tm_geom (u k : ℕ) : (u : ℝ) * (4 / 3) ^ k ≤ tm u k := by
  induction k with
  | zero => simp [tm]
  | succ k ih =>
    have h : 4 * tm u k ≤ 3 * tm u (k + 1) := by
      rw [tm_succ]
      omega
    have h' : (4 : ℝ) * tm u k ≤ 3 * tm u (k + 1) := by exact_mod_cast h
    rw [pow_succ, ← mul_assoc]
    linarith

private lemma tm_cover (u j : ℕ) (hu : 1 ≤ u) (hj : u ≤ j) :
    ∃ k, tm u k ≤ j ∧ j ≤ tm u (k + 1) := by
  have h : ∃ k, j ≤ tm u (k + 1) := ⟨j, by have := tm_ge u hu (j + 1); omega⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  rcases hk : Nat.find h with _ | k
  · exact hj
  · have := Nat.find_min h (show k < Nat.find h by omega)
    omega

private lemma up_le (f : ℕ → ℤ) (hf : ∀ i, f (i + 1) ≤ f i + 1) (j k : ℕ) (h : j ≤ k) :
    f k ≤ f j + ((k : ℤ) - j) := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have := hf k
    push_cast
    omega

private lemma sum_inv_sqrt (M : ℕ) :
    ∑ u ∈ Finset.Icc 1 M, 1 / Real.sqrt u ≤ 2 * Real.sqrt M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 : (0 : ℝ) < Real.sqrt ((M + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have ha := Real.sq_sqrt (show (0 : ℝ) ≤ (M : ℝ) by positivity)
    have hb := Real.sq_sqrt (show (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) by positivity)
    push_cast at h1 hb ⊢
    have h2 : 1 / Real.sqrt (M + 1) ≤ 2 * (Real.sqrt (M + 1) - Real.sqrt M) := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (Real.sqrt (M + 1) - Real.sqrt M)]
    linarith

/-- The number counted is at most the increase of the future minimum. -/
private lemma count_le (f : ℕ → ℤ) (b : ℤ) (hb : ∀ j, b ≤ f j) (M : ℕ) :
    ∃ j0, (∀ j, f j0 ≤ f j) ∧
      (∑ i ∈ Finset.range M, if ∀ j, i < j → f i < f j then (1 : ℤ) else 0) ≤ f M - f j0 := by
  have hbdd : ∀ i, BddBelow (f '' Set.Ici i) := fun i =>
    ⟨b, by rintro _ ⟨j, -, rfl⟩; exact hb j⟩
  have hne : ∀ i, (f '' Set.Ici i).Nonempty := fun i => ⟨f i, i, Set.self_mem_Ici, rfl⟩
  have hmem : ∀ i, sInf (f '' Set.Ici i) ∈ f '' Set.Ici i := fun i =>
    Int.csInf_mem (hne i) (hbdd i)
  have hle : ∀ i j, i ≤ j → sInf (f '' Set.Ici i) ≤ f j := fun i j h =>
    csInf_le (hbdd i) ⟨j, h, rfl⟩
  have hstep : ∀ i, sInf (f '' Set.Ici i) + (if ∀ j, i < j → f i < f j then (1 : ℤ) else 0)
      ≤ sInf (f '' Set.Ici (i + 1)) := by
    intro i
    obtain ⟨j, hj, hfj⟩ := hmem (i + 1)
    rw [Set.mem_Ici] at hj
    rw [← hfj]
    split_ifs with h
    · have h1 := h j (by omega)
      have h2 := hle i i le_rfl
      omega
    · have := hle i j (by omega)
      omega
  have htel : ∀ n, sInf (f '' Set.Ici 0)
      + (∑ i ∈ Finset.range n, if ∀ j, i < j → f i < f j then (1 : ℤ) else 0)
      ≤ sInf (f '' Set.Ici n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := hstep n
      omega
  obtain ⟨j0, -, hj0⟩ := hmem 0
  refine ⟨j0, fun j => hj0 ▸ hle 0 j (Nat.zero_le j), ?_⟩
  have := htel M
  have := hle M M le_rfl
  omega

/-- L.2000-2008. -/
theorem SumDeviation_holds : SumDeviation := by
  intro C hC
  refine ⟨200 * C + 1, by positivity, ?_⟩
  intro Ω _ μ _ H p hH hae hp1 hp2 hdev hprob M hM
  have hp0 : (0 : ℝ) ≤ p := by linarith
  -- deviations
  have markov : ∀ s : ℕ, 1 ≤ s → ∀ a : ℝ, 0 < a →
      μ {ω | a ≤ |(H ω s : ℝ) - p * s|} ≤ ENNReal.ofReal (C * Real.sqrt s / a) := by
    intro s hs a ha
    have hint : Integrable (fun ω => |(H ω s : ℝ) - p * s|) μ :=
      ((hdev s hs).1.sub (integrable_const _)).abs
    have h := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (Filter.Eventually.of_forall fun ω => abs_nonneg ((H ω s : ℝ) - p * s)) hint a
    refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 ?_
    rw [le_div_iff₀ ha, mul_comm]
    exact h.trans (hdev s hs).2
  set B : ℕ → Set Ω := fun u => {ω | ∃ j, H ω j ≤ -(u : ℤ)} with hBdef
  have hBm : ∀ u, MeasurableSet (B u) := by
    intro u
    have : B u = ⋃ j, {ω | H ω j ≤ -(u : ℤ)} := by
      ext ω
      simp [hBdef]
    rw [this]
    exact MeasurableSet.iUnion fun j => measurableSet_le (hH j) measurable_const
  -- the process is rarely far below `0`
  have hB : ∀ u : ℕ, 1 ≤ u → μ.real (B u) ≤ 40 * C / Real.sqrt u := by
    intro u hu
    have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have hu0 : (0 : ℝ) < (u : ℝ) := by linarith
    have hsu : (0 : ℝ) < Real.sqrt u := Real.sqrt_pos.2 hu0
    set E0 : Set Ω := {ω | (u : ℝ) / 2 ≤ |(H ω u : ℝ) - p * u|} with hE0
    set E : ℕ → Set Ω := fun k =>
      {ω | (tm u k : ℝ) / 3 ≤ |(H ω (tm u (k + 1)) : ℝ) - p * (tm u (k + 1) : ℕ)|} with hE
    have hsub : B u ≤ᵐ[μ] (E0 ∪ ⋃ k, E k : Set Ω) := by
      filter_upwards [hae] with ω hω
      rintro ⟨j, hj⟩
      rcases le_total j u with hju | huj
      · left
        have h1 := up_le (H ω) hω.2 j u hju
        have h2 : H ω u ≤ 0 := by omega
        have h3 : (H ω u : ℝ) ≤ 0 := by exact_mod_cast h2
        have h4 : (1 / 2 : ℝ) * u ≤ p * u := mul_le_mul_of_nonneg_right hp1 hu0.le
        change (u : ℝ) / 2 ≤ |(H ω u : ℝ) - p * u|
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
      · right
        obtain ⟨k, hk1, hk2⟩ := tm_cover u j hu huj
        refine Set.mem_iUnion.2 ⟨k, ?_⟩
        change (tm u k : ℝ) / 3 ≤ |(H ω (tm u (k + 1)) : ℝ) - p * (tm u (k + 1) : ℕ)|
        have h1 := up_le (H ω) hω.2 j (tm u (k + 1)) hk2
        have h2 : H ω (tm u (k + 1)) ≤ -(u : ℤ) + ((tm u (k + 1) : ℤ) - tm u k) := by omega
        have h3 : (H ω (tm u (k + 1)) : ℝ)
            ≤ -(u : ℝ) + ((tm u (k + 1) : ℝ) - tm u k) := by exact_mod_cast h2
        have h4 : 3 * tm u (k + 1) ≤ 4 * tm u k + 2 := by
          rw [tm_succ]
          omega
        have h5 : (3 : ℝ) * tm u (k + 1) ≤ 4 * tm u k + 2 := by exact_mod_cast h4
        have h6 : (1 / 2 : ℝ) * tm u (k + 1) ≤ p * tm u (k + 1) :=
          mul_le_mul_of_nonneg_right hp1 (Nat.cast_nonneg _)
        rw [abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        linarith
    have hm0 : μ E0 ≤ ENNReal.ofReal (2 * C / Real.sqrt u) := by
      refine (markov u hu _ (by positivity)).trans_eq (congrArg _ ?_)
      have := Real.sq_sqrt hu0.le
      field_simp
      rw [this]
    have hmk : ∀ k, μ (E k) ≤ ENNReal.ofReal (5 * C / Real.sqrt u * (867 / 1000) ^ k) := by
      intro k
      have hs : 1 ≤ tm u k := by
        have := tm_ge u hu k
        omega
      have hs0 : (0 : ℝ) < tm u k := by exact_mod_cast hs
      have hT : 1 ≤ tm u (k + 1) := by
        have := tm_ge u hu (k + 1)
        omega
      refine (markov _ hT _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hTs : tm u (k + 1) ≤ 2 * tm u k := by
        rw [tm_succ]
        omega
      have hTsR : (tm u (k + 1) : ℝ) ≤ 2 * tm u k := by exact_mod_cast hTs
      have hss := Real.sq_sqrt hs0.le
      have hsq : (0 : ℝ) < Real.sqrt (tm u k) := Real.sqrt_pos.2 hs0
      have h1 : Real.sqrt (tm u (k + 1)) ≤ 5 / 3 * Real.sqrt (tm u k) := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, hss]
        linarith
      have h2 : Real.sqrt u ≤ (867 / 1000) ^ k * Real.sqrt (tm u k) := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, hss, ← pow_mul, mul_comm k 2, pow_mul]
        have h3 : (1 : ℝ) ≤ (867 / 1000) ^ 2 * (4 / 3) := by norm_num
        have h4 : (1 : ℝ) ≤ ((867 / 1000) ^ 2) ^ k * (4 / 3) ^ k := by
          rw [← mul_pow]
          exact one_le_pow₀ h3
        calc (u : ℝ) = u * 1 := (mul_one _).symm
          _ ≤ u * (((867 / 1000) ^ 2) ^ k * (4 / 3) ^ k) :=
              mul_le_mul_of_nonneg_left h4 hu0.le
          _ = ((867 / 1000) ^ 2) ^ k * (u * (4 / 3) ^ k) := by ring
          _ ≤ ((867 / 1000) ^ 2) ^ k * tm u k :=
              mul_le_mul_of_nonneg_left (tm_geom u k) (by positivity)
      calc C * Real.sqrt (tm u (k + 1)) / ((tm u k : ℝ) / 3)
          ≤ C * (5 / 3 * Real.sqrt (tm u k)) / ((tm u k : ℝ) / 3) := by gcongr
        _ = 5 * C / Real.sqrt (tm u k) := by
            field_simp
            rw [hss]
        _ ≤ 5 * C / Real.sqrt u * (867 / 1000) ^ k := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ hsq hsu, mul_assoc (5 * C)]
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hgeo : HasSum (fun k : ℕ => 5 * C / Real.sqrt u * (867 / 1000) ^ k)
        (5 * C / Real.sqrt u * (1 - 867 / 1000)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htot : μ (B u) ≤ ENNReal.ofReal (40 * C / Real.sqrt u) := by
      calc μ (B u) ≤ μ (E0 ∪ ⋃ k, E k) := measure_mono_ae hsub
        _ ≤ μ E0 + ∑' k, μ (E k) :=
            (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _))
        _ ≤ ENNReal.ofReal (2 * C / Real.sqrt u)
            + ∑' k : ℕ, ENNReal.ofReal (5 * C / Real.sqrt u * (867 / 1000) ^ k) :=
            add_le_add hm0 (ENNReal.tsum_le_tsum hmk)
        _ = ENNReal.ofReal (2 * C / Real.sqrt u
              + 5 * C / Real.sqrt u * (1 - 867 / 1000)⁻¹) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgeo.summable,
              hgeo.tsum_eq, ← ENNReal.ofReal_add (by positivity)
                (mul_nonneg (by positivity) (by norm_num))]
        _ ≤ ENNReal.ofReal (40 * C / Real.sqrt u) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h0 : 0 ≤ C / Real.sqrt u := by positivity
            have e1 : 2 * C / Real.sqrt u = 2 * (C / Real.sqrt u) := by ring
            have e2 : 5 * C / Real.sqrt u = 5 * (C / Real.sqrt u) := by ring
            have e3 : 40 * C / Real.sqrt u = 40 * (C / Real.sqrt u) := by ring
            have e4 : ((1 : ℝ) - 867 / 1000)⁻¹ = 1000 / 133 := by norm_num
            rw [e1, e2, e3, e4]
            linarith
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).1 htot
  -- the number counted
  set A : ℕ → Set Ω := fun i => {ω | ∀ j, i < j → H ω i < H ω j} with hAdef
  have hAm : ∀ i, MeasurableSet (A i) := by
    intro i
    have : A i = ⋂ j, ⋂ (_ : i < j), {ω | H ω i < H ω j} := by
      ext ω
      simp [hAdef]
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hH i) (hH j)
  set S : Ω → ℝ := fun ω => ∑ i ∈ Finset.range M, (A i).indicator (fun _ => (1 : ℝ)) ω with hSdef
  set Y : Ω → ℝ := fun ω => ∑ u ∈ Finset.Icc 1 M, (B u).indicator (fun _ => (1 : ℝ)) ω with hYdef
  have hSint : Integrable S μ :=
    integrable_finsetSum _ fun i _ => (integrable_const (1 : ℝ)).indicator (hAm i)
  have hYint : Integrable Y μ :=
    integrable_finsetSum _ fun u _ => (integrable_const (1 : ℝ)).indicator (hBm u)
  have hSval : ∫ ω, S ω ∂μ = p * M := by
    have h : ∀ i ∈ Finset.range M,
        ∫ ω, (A i).indicator (fun _ => (1 : ℝ)) ω ∂μ = p := by
      intro i _
      rw [integral_indicator_const _ (hAm i), smul_eq_mul, mul_one, measureReal_def]
      change (μ {ω | ∀ j, i < j → H ω i < H ω j}).toReal = p
      rw [hprob i, ENNReal.toReal_ofReal hp0]
    simp only [hSdef]
    rw [integral_finsetSum _ fun i _ => (integrable_const (1 : ℝ)).indicator (hAm i),
      Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hYval : ∫ ω, Y ω ∂μ ≤ 80 * C * Real.sqrt M := by
    simp only [hYdef]
    rw [integral_finsetSum _ fun u _ => (integrable_const (1 : ℝ)).indicator (hBm u)]
    calc ∑ u ∈ Finset.Icc 1 M, ∫ ω, (B u).indicator (fun _ => (1 : ℝ)) ω ∂μ
        ≤ ∑ u ∈ Finset.Icc 1 M, 40 * C * (1 / Real.sqrt u) := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [integral_indicator_const _ (hBm u), smul_eq_mul, mul_one, mul_one_div]
          exact hB u (Finset.mem_Icc.1 hu).1
      _ ≤ 40 * C * (2 * Real.sqrt M) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_inv_sqrt M) (by positivity)
      _ = 80 * C * Real.sqrt M := by ring
  have hHint := (hdev M hM).1.sub (integrable_const (p * (M : ℝ)))
  have hpos : Integrable (fun ω => max ((H ω M : ℝ) - p * M) 0) μ := hHint.pos_part
  have hSpos : Integrable (fun ω => max (S ω - p * M) 0) μ :=
    (hSint.sub (integrable_const (p * (M : ℝ)))).pos_part
  have key : ∀ᵐ ω ∂μ, max (S ω - p * M) 0 ≤ max ((H ω M : ℝ) - p * M) 0 + Y ω := by
    filter_upwards [hae] with ω hω
    have hY0 : 0 ≤ Y ω :=
      Finset.sum_nonneg fun u _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    refine max_le ?_ (add_nonneg (le_max_right _ _) hY0)
    have hpM : 0 ≤ p * (M : ℝ) := by positivity
    by_cases hBM : ω ∈ B M
    · have hY : Y ω = M := by
        have h : ∀ u ∈ Finset.Icc 1 M, (B u).indicator (fun _ => (1 : ℝ)) ω = 1 := by
          intro u hu
          obtain ⟨j, hj⟩ := hBM
          have := (Finset.mem_Icc.1 hu).2
          exact Set.indicator_of_mem (show ω ∈ B u from ⟨j, by omega⟩) _
        simp only [hYdef]
        rw [Finset.sum_congr rfl h]
        simp
      have hS : S ω ≤ M := by
        have h : ∀ i ∈ Finset.range M, (A i).indicator (fun _ => (1 : ℝ)) ω ≤ 1 := fun i _ =>
          Set.indicator_le_self' (fun _ _ => zero_le_one) ω
        simpa [hSdef] using Finset.sum_le_sum h
      have := le_max_right ((H ω M : ℝ) - p * M) 0
      have := le_max_right (0 : ℝ) ((H ω M : ℝ) - p * M)
      have h0 : 0 ≤ max ((H ω M : ℝ) - p * M) 0 := le_max_right _ _
      linarith
    · have hb : ∀ j, -(M : ℤ) + 1 ≤ H ω j := by
        intro j
        have : ¬ H ω j ≤ -(M : ℤ) := fun h => hBM ⟨j, h⟩
        omega
      obtain ⟨j0, hmin, hcount⟩ := count_le (H ω) _ hb M
      have h00 : H ω j0 ≤ 0 := hω.1 ▸ hmin 0
      obtain ⟨v, hv⟩ : ∃ v : ℕ, H ω j0 = -(v : ℤ) := ⟨(-(H ω j0)).toNat, by omega⟩
      have hvM : v ≤ M := by
        have := hb j0
        omega
      have hvY : (v : ℝ) ≤ Y ω := by
        have h : ∀ u ∈ Finset.Icc 1 v, (B u).indicator (fun _ => (1 : ℝ)) ω = 1 := by
          intro u hu
          have := (Finset.mem_Icc.1 hu).2
          exact Set.indicator_of_mem (show ω ∈ B u from ⟨j0, by omega⟩) _
        calc (v : ℝ) = ∑ u ∈ Finset.Icc 1 v, (B u).indicator (fun _ => (1 : ℝ)) ω := by
              rw [Finset.sum_congr rfl h]
              simp
          _ ≤ Y ω :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hvM)
                fun u _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have hS : S ω ≤ (H ω M : ℝ) + v := by
        have e : S ω = ((∑ i ∈ Finset.range M,
            if ∀ j, i < j → H ω i < H ω j then (1 : ℤ) else 0 : ℤ) : ℝ) := by
          simp only [hSdef]
          push_cast
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hAdef, Set.indicator_apply, Set.mem_ofPred_eq]
        have h : (∑ i ∈ Finset.range M,
            if ∀ j, i < j → H ω i < H ω j then (1 : ℤ) else 0) ≤ H ω M + v := by omega
        rw [e]
        exact_mod_cast h
      have := le_max_left ((H ω M : ℝ) - p * M) 0
      linarith
  have hgoal : ∀ ω, (∑ i ∈ Finset.range M,
      if ∀ j, i < j → H ω i < H ω j then (1 : ℝ) else 0) = S ω := by
    intro ω
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hAdef, Set.indicator_apply, Set.mem_ofPred_eq]
  simp only [hgoal]
  have habs : ∀ x : ℝ, |x| = 2 * max x 0 - x := by
    intro x
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, max_eq_left h]
      ring
    · rw [abs_of_nonpos h, max_eq_right h]
      ring
  have hzero : ∫ ω, (S ω - p * M) ∂μ = 0 := by
    rw [integral_sub hSint (integrable_const _), hSval, integral_const, probReal_univ, one_smul,
      sub_self]
  have h1 : ∫ ω, |S ω - p * M| ∂μ = 2 * ∫ ω, max (S ω - p * M) 0 ∂μ := by
    simp only [habs (S _ - p * M)]
    rw [integral_sub (f := fun ω => 2 * max (S ω - p * M) 0) (g := fun ω => S ω - p * M)
      (hSpos.const_mul 2) (hSint.sub (integrable_const _)), integral_const_mul, hzero, sub_zero]
  have h2 : ∫ ω, max ((H ω M : ℝ) - p * M) 0 ∂μ ≤ C * Real.sqrt M := by
    refine le_trans (integral_mono hpos ?_ fun ω => ?_) (hdev M hM).2
    · exact hHint.abs
    · exact max_le (le_abs_self _) (abs_nonneg _)
  have h3 : ∫ ω, max (S ω - p * M) 0 ∂μ
      ≤ ∫ ω, max ((H ω M : ℝ) - p * M) 0 ∂μ + ∫ ω, Y ω ∂μ := by
    rw [← integral_add hpos hYint]
    exact integral_mono_ae hSpos (hpos.add hYint) key
  have h4 : 0 ≤ C * Real.sqrt M := by positivity
  have h5 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  rw [h1]
  linarith

end ArwPaired
