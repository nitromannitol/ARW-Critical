/-
CT05 (l.1773-1775, 1729-1733): from the convergence at one time and the Lipschitz bound in
time to the convergence uniformly on compact time intervals, with a continuous version of
the limit.  The core is stated for a finite-rank family of fields in a Banach space.
-/
import D4.Stage2.MeanTime

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

private lemma CT05_sq3 (a b c : ℝ≥0∞) : (a + b + c) ^ 2 ≤ 9 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have h3 : a + b + c ≤ 3 * max a (max b c) := by
    have e : (3 : ℝ≥0∞) * max a (max b c)
        = max a (max b c) + max a (max b c) + max a (max b c) := by ring
    rw [e]
    exact add_le_add (add_le_add (le_max_left _ _)
      (le_max_of_le_right (le_max_left _ _))) (le_max_of_le_right (le_max_right _ _))
  have hm : max a (max b c) ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
    rcases max_choice a (max b c) with h | h
    · rw [h]; exact le_add_right (le_add_right le_rfl)
    · rcases max_choice b c with h' | h'
      · rw [h, h']; exact le_add_right (le_add_left le_rfl)
      · rw [h, h']; exact le_add_left le_rfl
  calc (a + b + c) ^ 2 ≤ (3 * max a (max b c)) ^ 2 := by gcongr
    _ = 9 * max a (max b c) ^ 2 := by ring
    _ ≤ _ := by gcongr

private lemma CT05_sq_sum {κ : Type*} (F : Finset κ) (a : κ → ℝ≥0∞) :
    (∑ i ∈ F, a i) ^ 2 ≤ (F.card : ℝ≥0∞) ^ 2 * ∑ i ∈ F, a i ^ 2 := by
  have h : ∀ i ∈ F, a i ≤ (∑ j ∈ F, a j ^ 2) ^ (1 / 2 : ℝ) := by
    intro i hi
    have := ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun j => a j ^ 2)
      (fun _ _ => zero_le) hi) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_natCast (a i), ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at this
  have hs := Finset.sum_le_card_nsmul F a _ h
  rw [nsmul_eq_mul] at hs
  calc (∑ i ∈ F, a i) ^ 2 ≤ ((F.card : ℝ≥0∞) * (∑ j ∈ F, a j ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast ((∑ j ∈ F, a j ^ 2) ^ (1 / 2 : ℝ)),
        ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]

variable {Ω : Type} [MeasurableSpace Ω] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H]

private lemma CT05_tri {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a - c‖ₑ ≤ ‖a - b‖ₑ + ‖b - c‖ₑ := by
  rw [← sub_add_sub_cancel a b c]
  exact enorm_add_le _ _

/-- A function that is continuous in finitely many coefficients and measurable in the
sample stays measurable when measurable coefficients are put in. -/
private lemma CT05_meas_coef {ι : Type} [Fintype ι] {c : Ω → ι → ℝ} (hc : Measurable c)
    (u : (ι → ℝ) → Ω → ℝ≥0∞) (hu : ∀ ω, Continuous fun a => u a ω)
    (hm : ∀ a, Measurable (u a)) : Measurable fun ω => u (c ω) ω := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := u) hu hm
  have h2 : Measurable fun ω => (c ω, ω) := hc.prodMk measurable_id
  have h3 := Measurable.comp h h2
  exact h3

/-- The norm of the difference of a finite-rank field and a measurable field. -/
private lemma CT05_norm_meas {ι : Type} [Fintype ι] (e : ι → H) {c : Ω → ι → ℝ}
    (hc : Measurable c) {g : Ω → H} (hg : Measurable g) :
    Measurable fun ω => ‖(∑ i, c ω i • e i) - g ω‖ₑ := by
  have hS : Continuous fun a : ι → ℝ => ∑ i, a i • e i :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  refine CT05_meas_coef hc (fun a ω => ‖(∑ i, a i • e i) - g ω‖ₑ)
    (fun ω => (hS.sub continuous_const).enorm) fun a => ?_
  have h1 : Continuous fun b : H => ‖(∑ i, a i • e i) - b‖ₑ :=
    (continuous_const.sub continuous_id).enorm
  have h2 := Measurable.comp h1.measurable hg
  exact h2

omit [MeasurableSpace H] [BorelSpace H] in
/-- The linear interpolation of a sequence is continuous on `[0, ∞)`. -/
private lemma CT05_interp_cont (a : ℕ → H) :
    ContinuousOn (fun t : ℝ => (1 - (t - ⌊t⌋₊)) • a ⌊t⌋₊ + (t - ⌊t⌋₊) • a (⌊t⌋₊ + 1))
      (Set.Ici 0) := by
  have key : ∀ M : ℕ, ∀ t : ℝ, 0 ≤ t → t < M →
      (1 - (t - ⌊t⌋₊)) • a ⌊t⌋₊ + (t - ⌊t⌋₊) • a (⌊t⌋₊ + 1)
        = a 0 + ∑ j ∈ Finset.range M, max 0 (min 1 (t - j)) • (a (j + 1) - a j) := by
    intro M t ht htM
    set k := ⌊t⌋₊ with hk
    have hk1 : (k : ℝ) ≤ t := Nat.floor_le ht
    have hk2 : t < k + 1 := Nat.lt_floor_add_one t
    have hkM : k < M := (Nat.floor_lt ht).2 htM
    have hsub : Finset.range (k + 1) ⊆ Finset.range M := Finset.range_mono hkM
    rw [← Finset.sum_subset hsub, Finset.sum_range_succ]
    · have h1 : ∑ j ∈ Finset.range k, max 0 (min 1 (t - j)) • (a (j + 1) - a j)
          = a k - a 0 := by
        rw [← Finset.sum_range_sub a k]
        refine Finset.sum_congr rfl fun j hj => ?_
        have : (j : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hj
        rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_smul]
      rw [h1, min_eq_right (by linarith), max_eq_right (by linarith)]
      module
    · intro j _ hj
      have : (k : ℝ) + 1 ≤ j := by
        exact_mod_cast not_lt.1 (fun h => hj (Finset.mem_range.2 h))
      rw [max_eq_left (le_trans (min_le_right _ _) (by linarith)), zero_smul]
  intro t ht
  obtain ⟨M, hM⟩ := exists_nat_gt t
  have hc : Continuous fun t : ℝ =>
      a 0 + ∑ j ∈ Finset.range M, max 0 (min 1 (t - j)) • (a (j + 1) - a j) := by
    refine continuous_const.add (continuous_finsetSum _ fun j _ => Continuous.smul ?_
      continuous_const)
    exact continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))
  refine (hc.continuousWithinAt).congr_of_eventuallyEq ?_ (key M t ht hM)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hM)] with u hu huM
  exact key M u hu huM

/-- Positive rationals, enumerated. -/
private noncomputable def CT05_q (n : ℕ) : ℝ := ((n.unpair.1 : ℝ) + 1) / ((n.unpair.2 : ℝ) + 1)

private lemma CT05_q_pair (i j : ℕ) : CT05_q (Nat.pair i j) = ((i : ℝ) + 1) / ((j : ℝ) + 1) := by
  simp [CT05_q, Nat.unpair_pair]

private lemma CT05_q_pos (n : ℕ) : 0 < CT05_q n := by
  unfold CT05_q; positivity

/-- A sequence of the enumerated rationals that tends to `T`. -/
private noncomputable def CT05_r (T : ℝ) (k : ℕ) : ℝ :=
  CT05_q (Nat.pair ⌊((k : ℝ) + 1) * T⌋₊ k)

private lemma CT05_r_tendsto {T : ℝ} (hT : 0 < T) : Tendsto (CT05_r T) atTop (𝓝 T) := by
  have hb : ∀ k : ℕ, T ≤ CT05_r T k ∧ CT05_r T k ≤ T + 1 / ((k : ℝ) + 1) := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 := Nat.floor_le (show (0 : ℝ) ≤ ((k : ℝ) + 1) * T by positivity)
    have h2 := Nat.lt_floor_add_one (((k : ℝ) + 1) * T)
    rw [CT05_r, CT05_q_pair]
    constructor
    · rw [le_div_iff₀ hk]; linarith
    · rw [div_le_iff₀ hk, add_mul T, one_div, inv_mul_cancel₀ hk.ne']; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun k => (hb k).1) (fun k => (hb k).2)
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add T

/-- The abstract form of cor:time. -/
private lemma CT05_core [CompleteSpace H] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : ℝ → ℝ → Ω → H) (Z : ℝ → Ω → H)
    (hV : ∀ N : ℝ, ∃ (ι : Type) (_ : Fintype ι) (e : ι → H) (c : ℝ → Ω → ι → ℝ),
      (∀ T, Measurable (c T)) ∧ ∀ T ω, V N T ω = ∑ i, c T ω i • e i)
    (hcont : ∀ N ω, ContinuousOn (fun T => V N T ω) (Set.Ioi 0))
    (hZm : ∀ T : ℝ, 0 < T → Measurable (Z T))
    (hZ : ∀ T : ℝ, 0 < T →
      Tendsto (fun N => ∫⁻ ω, ‖V N T ω - Z T ω‖ₑ ^ 2 ∂P) atTop (𝓝 0))
    (hLip : ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ ≤ t₁ → ∃ C : ℝ≥0, ∃ Lip : ℝ → Ω → ℝ≥0∞,
      (∀ N, Measurable (Lip N)) ∧ ∀ᶠ N : ℝ in atTop, ∫⁻ ω, Lip N ω ^ 2 ∂P ≤ C ∧
        ∀ ω, ∀ T ∈ Set.Icc t₀ t₁, ∀ T' ∈ Set.Icc t₀ t₁,
          ‖V N T ω - V N T' ω‖ₑ ≤ Lip N ω * ENNReal.ofReal |T - T'|) :
    ∃ Γ : Ω → ℝ → H, (∀ T : ℝ, 0 < T → Measurable fun ω => Γ ω T) ∧
      (∀ᵐ ω ∂P, ContinuousOn (Γ ω) (Set.Ioi 0)) ∧
      (∀ T : ℝ, 0 < T → ∀ φ : H →L[ℝ] ℝ, ∀ᵐ ω ∂P, φ (Γ ω T) = φ (Z T ω)) ∧
      ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ ≤ t₁ →
        (∀ N : ℝ, AEMeasurable (fun ω => ⨆ T ∈ Set.Icc t₀ t₁, ‖V N T ω - Γ ω T‖ₑ) P) ∧
        Tendsto (fun N => ∫⁻ ω, (⨆ T ∈ Set.Icc t₀ t₁, ‖V N T ω - Γ ω T‖ₑ) ^ 2 ∂P)
          atTop (𝓝 0) := by
  have hmeas : ∀ (N T : ℝ) (g : Ω → H), Measurable g →
      Measurable fun ω => ‖V N T ω - g ω‖ₑ := by
    intro N T g hg
    obtain ⟨ι, _, e, c, hc, hrep⟩ := hV N
    simp only [hrep]
    exact CT05_norm_meas e (hc T) hg
  have hmeasV : ∀ N T T' : ℝ, Measurable fun ω => ‖V N T ω - V N T' ω‖ₑ := by
    intro N T T'
    obtain ⟨ι, _, e, c, hc, hrep⟩ := hV N
    refine hmeas N T _ ?_
    have : Continuous fun a : ι → ℝ => ∑ i, a i • e i :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
    rw [show V N T' = fun ω => ∑ i, c T' ω i • e i from funext (hrep T')]
    exact this.measurable.comp (hc T')
  -- the subsequence
  have hsub : ∀ k : ℕ, ∃ N : ℝ, (k : ℝ) + 1 ≤ N ∧ ∀ n ∈ Finset.range (k + 1),
      ∫⁻ ω, ‖V N (CT05_q n) ω - Z (CT05_q n) ω‖ₑ ^ 2 ∂P ≤ 2⁻¹ ^ k := by
    intro k
    have h1 : ∀ᶠ N : ℝ in atTop, ∀ n ∈ Finset.range (k + 1),
        ∫⁻ ω, ‖V N (CT05_q n) ω - Z (CT05_q n) ω‖ₑ ^ 2 ∂P ≤ 2⁻¹ ^ k :=
      (Finset.eventually_all _).2 fun n _ => ENNReal.tendsto_nhds_zero.1 (hZ _ (CT05_q_pos n)) _
        (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) k)
    exact ((eventually_ge_atTop _).and h1).exists
  choose Nk hNk1 hNk2 using hsub
  have hNk : Tendsto Nk atTop atTop :=
    tendsto_atTop_mono (fun k => le_trans (by linarith) (hNk1 k)) tendsto_natCast_atTop_atTop
  set a : ℕ → ℕ → Ω → ℝ≥0∞ := fun n k ω =>
    ‖V (Nk k) (CT05_q n) ω - Z (CT05_q n) ω‖ₑ with ha
  have ha0 : ∀ᵐ ω ∂P, ∀ n, Tendsto (fun k => a n k ω) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro n
    have hm : ∀ k, Measurable fun ω => a n (k + n) ω ^ 2 := fun k =>
      (hmeas _ _ _ (hZm _ (CT05_q_pos n))).pow_const 2
    have hsum : ∫⁻ ω, ∑' k, a n (k + n) ω ^ 2 ∂P ≠ ∞ := by
      rw [lintegral_tsum fun k => (hm k).aemeasurable]
      refine ne_top_of_le_ne_top (b := ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) ?_
        (ENNReal.tsum_le_tsum fun k => ?_)
      · rw [ENNReal.tsum_geometric]
        simp
      · refine le_trans (hNk2 (k + n) n (Finset.mem_range.2 (by omega))) ?_
        exact pow_le_pow_of_le_one zero_le (by simp) (by omega)
    filter_upwards [ae_lt_top (Measurable.tsum hm) hsum] with ω hω
    have h2 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
    have h3 := h2.ennrpow_const (1 / 2 : ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
    refine (tendsto_add_atTop_iff_nat n).1 (h3.congr fun k => ?_)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  -- the Lipschitz constants along the subsequence
  have hI : ∀ m : ℕ, ∃ C : ℝ≥0, ∃ Lip : ℝ → Ω → ℝ≥0∞,
      (∀ N, Measurable (Lip N)) ∧ ∀ᶠ N : ℝ in atTop, ∫⁻ ω, Lip N ω ^ 2 ∂P ≤ C ∧
        ∀ ω, ∀ T ∈ Set.Icc (1 / ((m : ℝ) + 1)) (m + 1),
          ∀ T' ∈ Set.Icc (1 / ((m : ℝ) + 1)) (m + 1),
          ‖V N T ω - V N T' ω‖ₑ ≤ Lip N ω * ENNReal.ofReal |T - T'| := by
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    refine hLip _ _ (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  choose C Lip hLm hLb using hI
  set L : ℕ → Ω → ℝ≥0∞ := fun m ω => liminf (fun k => Lip m (Nk k) ω) atTop with hL
  have hLmeas : ∀ m, Measurable (L m) := fun m => Measurable.liminf fun k => hLm m _
  have hL2 : ∀ m, ∫⁻ ω, L m ω ^ 2 ∂P ≤ C m := by
    intro m
    have h1 : ∀ ω, L m ω ^ 2 = liminf (fun k => Lip m (Nk k) ω ^ 2) atTop := fun ω =>
      Monotone.map_liminf_of_continuousAt (f := fun x : ℝ≥0∞ => x ^ 2)
        (fun x y h => pow_le_pow_left₀ zero_le h 2) (fun k => Lip m (Nk k) ω)
        (ENNReal.continuous_pow 2).continuousAt
    simp only [h1]
    refine le_trans (lintegral_liminf_le fun k => (hLm m _).pow_const 2) ?_
    exact liminf_le_of_frequently_le'
      ((hNk.eventually (hLb m)).mono fun k hk => hk.1).frequently
  have hLfin : ∀ᵐ ω ∂P, ∀ m, L m ω ≠ ∞ := by
    rw [ae_all_iff]
    intro m
    filter_upwards [ae_lt_top ((hLmeas m).pow_const 2)
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (hL2 m))] with ω hω
    intro h
    rw [h] at hω
    simp at hω
  set Good : Ω → Prop := fun ω =>
    (∀ n, Tendsto (fun k => a n k ω) atTop (𝓝 0)) ∧ ∀ m, L m ω ≠ ∞ with hGood
  set bad : Set Ω := toMeasurable P {ω | ¬ Good ω} with hbad
  have hbadm : MeasurableSet bad := measurableSet_toMeasurable _ _
  have hbad0 : ∀ᵐ ω ∂P, ω ∉ bad := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [hbad, measure_toMeasurable]
    exact ae_iff.1 (ha0.and hLfin)
  have hgood : ∀ ω ∉ bad, Good ω := fun ω h => by
    by_contra hc
    exact h (subset_toMeasurable _ _ hc)
  have hZL : ∀ ω, Good ω → ∀ (m : ℕ) (n n' : ℕ), CT05_q n ∈ Set.Icc (1 / ((m : ℝ) + 1)) (m + 1) →
      CT05_q n' ∈ Set.Icc (1 / ((m : ℝ) + 1)) (m + 1) →
      ‖Z (CT05_q n) ω - Z (CT05_q n') ω‖
        ≤ (L m ω).toReal * |CT05_q n - CT05_q n'| := by
    intro ω hω m n n' hn hn'
    set D := ‖Z (CT05_q n) ω - Z (CT05_q n') ω‖ₑ with hD
    set δ := ENNReal.ofReal |CT05_q n - CT05_q n'| with hδ
    have hu : Tendsto (fun k => D - (a n k ω + a n' k ω)) atTop (𝓝 D) := by
      have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := D))
        ((hω.1 n).add (hω.1 n')) (Or.inl enorm_ne_top)
      simpa using this
    have hle : ∀ᶠ k in atTop, D - (a n k ω + a n' k ω) ≤ Lip m (Nk k) ω * δ := by
      filter_upwards [hNk.eventually (hLb m)] with k hk
      rw [tsub_le_iff_right]
      have e : Z (CT05_q n) ω - Z (CT05_q n') ω
          = -(V (Nk k) (CT05_q n) ω - Z (CT05_q n) ω)
            + (V (Nk k) (CT05_q n) ω - V (Nk k) (CT05_q n') ω)
            + (V (Nk k) (CT05_q n') ω - Z (CT05_q n') ω) := by abel
      rw [hD, e]
      refine le_trans (enorm_add₃_le) ?_
      rw [enorm_neg]
      refine le_trans (add_le_add (add_le_add le_rfl (hk.2 ω _ hn _ hn')) le_rfl) (le_of_eq ?_)
      simp only [ha, hδ]
      ring
    have h1 : D ≤ L m ω * δ :=
      (le_of_eq hu.liminf_eq.symm).trans ((liminf_le_liminf hle).trans
        (le_of_eq ((ENNReal.liminf_mul_const_of_ne_top ENNReal.ofReal_ne_top).trans
          (mul_comm _ _))))
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (hω.2 m) ENNReal.ofReal_ne_top) h1
    simp only [hD, toReal_enorm, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)] at h2
    exact h2
  -- the continuous version
  set Γ : Ω → ℝ → H := fun ω T =>
    bad.indicator (fun _ => 0) ω + badᶜ.indicator
      (fun ω => limUnder atTop fun k => Z (CT05_r T k) ω) ω with hΓ
  have hΓg : ∀ ω ∉ bad, ∀ T, Γ ω T = limUnder atTop fun k => Z (CT05_r T k) ω := by
    intro ω h T
    simp only [hΓ, Set.indicator_of_notMem h, zero_add,
      Set.indicator_of_mem (show ω ∈ badᶜ from h)]
  have hint : ∀ T : ℝ, 0 < T → ∃ m : ℕ, T ∈ Set.Ioo (1 / ((m : ℝ) + 1)) (m + 1) := by
    intro T hT
    obtain ⟨m, hm⟩ := exists_nat_gt (max T T⁻¹)
    refine ⟨m, ?_, by linarith [le_max_left T T⁻¹]⟩
    rw [one_div]
    exact inv_lt_of_inv_lt₀ hT (by linarith [le_max_right T T⁻¹])
  have hrI : ∀ T : ℝ, 0 < T → ∀ m : ℕ, T ∈ Set.Ioo (1 / ((m : ℝ) + 1)) (m + 1) →
      ∀ᶠ k in atTop, CT05_r T k ∈ Set.Icc (1 / ((m : ℝ) + 1)) (m + 1) := fun T hT m hm =>
    ((CT05_r_tendsto hT).eventually (Ioo_mem_nhds hm.1 hm.2)).mono fun _ h =>
      Set.Ioo_subset_Icc_self h
  have hconv : ∀ ω ∉ bad, ∀ T : ℝ, 0 < T →
      Tendsto (fun k => Z (CT05_r T k) ω) atTop (𝓝 (Γ ω T)) := by
    intro ω hω T hT
    obtain ⟨m, hm⟩ := hint T hT
    have hc : CauchySeq fun k => Z (CT05_r T k) ω := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      set K := (L m ω).toReal with hK
      have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
      have h1 : ∀ᶠ k in atTop, |CT05_r T k - T| < ε / (2 * (K + 1)) := by
        have := Metric.tendsto_nhds.1 (CT05_r_tendsto hT) (ε / (2 * (K + 1))) (by positivity)
        simpa [Real.dist_eq] using this
      obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (h1.and (hrI T hT m hm))
      refine ⟨k₀, fun i hi j hj => ?_⟩
      have h2 := hZL ω (hgood ω hω) m _ _ (hk₀ i hi).2 (hk₀ j hj).2
      rw [dist_eq_norm]
      refine lt_of_le_of_lt h2 ?_
      have h3 : |CT05_r T i - CT05_r T j| ≤ ε / (K + 1) := by
        have := abs_sub_le (CT05_r T i) T (CT05_r T j)
        rw [abs_sub_comm T] at this
        have e : ε / (K + 1) = ε / (2 * (K + 1)) + ε / (2 * (K + 1)) := by
          field_simp
          ring
        linarith [(hk₀ i hi).1, (hk₀ j hj).1]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h3 hK0) ?_
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      linarith [show ε * (K + 1) = K * ε + ε by ring]
    rw [hΓg ω hω]
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)
  have hΓL : ∀ ω ∉ bad, ∀ m : ℕ, ∀ T ∈ Set.Ioo (1 / ((m : ℝ) + 1)) (m + 1),
      ∀ T' ∈ Set.Ioo (1 / ((m : ℝ) + 1)) (m + 1),
      ‖Γ ω T - Γ ω T'‖ ≤ (L m ω).toReal * |T - T'| := by
    intro ω hω m T hT T' hT'
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have h0 : 0 < T := hpos.trans hT.1
    have h0' : 0 < T' := hpos.trans hT'.1
    refine le_of_tendsto_of_tendsto ((hconv ω hω T h0).sub (hconv ω hω T' h0')).norm
      ((((CT05_r_tendsto h0).sub (CT05_r_tendsto h0')).abs).const_mul _) ?_
    filter_upwards [hrI T h0 m hT, hrI T' h0' m hT'] with k hk hk'
    exact hZL ω (hgood ω hω) m _ _ hk hk'
  have hΓq : ∀ ω ∉ bad, ∀ n, Γ ω (CT05_q n) = Z (CT05_q n) ω := by
    intro ω hω n
    have h0 := CT05_q_pos n
    obtain ⟨m, hm⟩ := hint _ h0
    refine tendsto_nhds_unique (hconv ω hω _ h0) ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun k => (L m ω).toReal * |CT05_r (CT05_q n) k - CT05_q n|)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [hrI _ h0 m hm] with k hk
      exact hZL ω (hgood ω hω) m _ _ hk (Set.Ioo_subset_Icc_self hm)
    · have := (((CT05_r_tendsto h0).sub_const (CT05_q n)).abs).const_mul (L m ω).toReal
      simpa using this
  have hΓm : ∀ T : ℝ, 0 < T → Measurable fun ω => Γ ω T := by
    intro T hT
    refine measurable_of_tendsto_metrizable
      (f := fun k ω => bad.indicator (fun _ => 0) ω + badᶜ.indicator (Z (CT05_r T k)) ω)
      (fun k => ?_) (tendsto_pi_nhds.2 fun ω => ?_)
    · have e : (fun ω => bad.indicator (fun _ => (0 : H)) ω + badᶜ.indicator (Z (CT05_r T k)) ω)
          = badᶜ.indicator (Z (CT05_r T k)) := by
        funext ω; simp
      rw [e]
      exact (hZm _ (CT05_q_pos _)).indicator hbadm.compl
    · by_cases h : ω ∈ bad
      · have h' : ω ∉ badᶜ := not_not_intro h
        simp only [hΓ, Set.indicator_of_notMem h', Set.indicator_of_mem h, add_zero]
        exact tendsto_const_nhds
      · simp only [Set.indicator_of_notMem h, zero_add,
          Set.indicator_of_mem (show ω ∈ badᶜ from h)]
        exact hconv ω h T hT
  have hΓc : ∀ ω ∉ bad, ContinuousOn (Γ ω) (Set.Ioi 0) := by
    intro ω hω T hT
    obtain ⟨m, hm⟩ := hint T hT
    have hL' : LipschitzOnWith (L m ω).toNNReal (Γ ω)
        (Set.Ioo (1 / ((m : ℝ) + 1)) (m + 1)) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [dist_eq_norm, Real.dist_eq]
      exact hΓL ω hω m x hx y hy
    exact (hL'.continuousOn.continuousAt (Ioo_mem_nhds hm.1 hm.2)).continuousWithinAt
  refine ⟨Γ, hΓm, hbad0.mono hΓc, fun T hT φ => ?_, fun t₀ t₁ ht₀ ht => ?_⟩
  · -- the value of the version at `T` on a continuous linear form
    obtain ⟨m, hm⟩ := hint T hT
    set f : ℕ → Ω → ℝ≥0∞ := fun k ω =>
      ‖φ (Z (CT05_r T k) ω) - φ (Z T ω)‖ₑ ^ 2 with hf
    have hfm : ∀ k, Measurable (f k) := fun k =>
      ((φ.continuous.measurable.comp (hZm _ (CT05_q_pos _))).sub
        (φ.continuous.measurable.comp (hZm T hT))).enorm.pow_const 2
    set B : ℕ → ℝ≥0∞ := fun k =>
      ‖φ‖ₑ ^ 2 * (9 * (C m * ENNReal.ofReal |CT05_r T k - T| ^ 2)) with hB
    have hfB : ∀ᶠ k in atTop, ∫⁻ ω, f k ω ∂P ≤ B k := by
      filter_upwards [hrI T hT m hm] with k hk
      set q := CT05_r T k with hq
      have hq0 : 0 < q := CT05_q_pos _
      set δ := ENNReal.ofReal |q - T| with hδ
      set e₁ : ℝ → Ω → ℝ≥0∞ := fun N ω => ‖V N q ω - Z q ω‖ₑ with he₁
      set e₂ : ℝ → Ω → ℝ≥0∞ := fun N ω => ‖V N T ω - Z T ω‖ₑ with he₂
      have h1 : ∀ᶠ N : ℝ in atTop, ∫⁻ ω, f k ω ∂P ≤ ‖φ‖ₑ ^ 2 * (9 *
          (∫⁻ ω, e₁ N ω ^ 2 ∂P + C m * δ ^ 2 + ∫⁻ ω, e₂ N ω ^ 2 ∂P)) := by
        filter_upwards [hLb m] with N hN
        have hpt : ∀ ω, f k ω ≤ ‖φ‖ₑ ^ 2 * (9 * (e₁ N ω ^ 2 + Lip m N ω ^ 2 * δ ^ 2
            + e₂ N ω ^ 2)) := by
          intro ω
          have e : Z q ω - Z T ω = -(V N q ω - Z q ω) + (V N q ω - V N T ω)
              + (V N T ω - Z T ω) := by abel
          have h2 : ‖Z q ω - Z T ω‖ₑ ≤ e₁ N ω + Lip m N ω * δ + e₂ N ω := by
            rw [e]
            refine le_trans (enorm_add₃_le) ?_
            rw [enorm_neg]
            exact add_le_add (add_le_add le_rfl
              (hN.2 ω _ hk _ (Set.Ioo_subset_Icc_self hm))) le_rfl
          have h3 : f k ω ≤ (‖φ‖ₑ * ‖Z q ω - Z T ω‖ₑ) ^ 2 := by
            simp only [hf, ← hq, ← map_sub]
            exact pow_le_pow_left₀ zero_le (φ.le_opENorm _) 2
          refine le_trans h3 ?_
          rw [mul_pow, ← mul_pow (Lip m N ω)]
          gcongr
          exact le_trans (pow_le_pow_left₀ zero_le h2 2) (CT05_sq3 _ _ _)
        have m1 : Measurable fun ω => e₁ N ω ^ 2 := (hmeas _ _ _ (hZm q hq0)).pow_const 2
        have m2 : Measurable fun ω => e₂ N ω ^ 2 := (hmeas _ _ _ (hZm T hT)).pow_const 2
        have m3 : Measurable fun ω => Lip m N ω ^ 2 * δ ^ 2 :=
          ((hLm m N).pow_const 2).mul_const _
        refine le_trans (lintegral_mono hpt) ?_
        rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_add_left (by fun_prop), lintegral_add_left m1,
          lintegral_mul_const _ ((hLm m N).pow_const 2)]
        gcongr
        exact hN.1
      have h4 : Tendsto (fun N : ℝ => ‖φ‖ₑ ^ 2 * (9 *
          (∫⁻ ω, e₁ N ω ^ 2 ∂P + C m * δ ^ 2 + ∫⁻ ω, e₂ N ω ^ 2 ∂P))) atTop (𝓝 (B k)) := by
        have := (((hZ q hq0).add_const (C m * δ ^ 2)).add (hZ T hT))
        rw [zero_add, add_zero] at this
        exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul this
          (Or.inr ENNReal.ofNat_ne_top)) (Or.inr (ENNReal.pow_ne_top enorm_ne_top))
      exact ge_of_tendsto h4 h1
    have hB0 : Tendsto B atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => ENNReal.ofReal |CT05_r T k - T|) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal (((CT05_r_tendsto hT).sub_const T).abs)
        simpa using this
      have h2 := ENNReal.Tendsto.const_mul (a := (C m : ℝ≥0∞)) (ENNReal.Tendsto.pow (n := 2) h1)
        (Or.inr ENNReal.coe_ne_top)
      rw [zero_pow two_ne_zero, mul_zero] at h2
      have h3 := ENNReal.Tendsto.const_mul (a := (9 : ℝ≥0∞)) h2 (Or.inr ENNReal.ofNat_ne_top)
      rw [mul_zero] at h3
      have h4 := ENNReal.Tendsto.const_mul (a := ‖φ‖ₑ ^ 2) h3
        (Or.inr (ENNReal.pow_ne_top enorm_ne_top))
      rwa [mul_zero] at h4
    have hzero : ∫⁻ ω, liminf (fun k => f k ω) atTop ∂P = 0 := by
      refine nonpos_iff_eq_zero.1 (le_trans (lintegral_liminf_le hfm) ?_)
      refine le_trans (liminf_le_liminf hfB) (le_of_eq hB0.liminf_eq)
    filter_upwards [(lintegral_eq_zero_iff (Measurable.liminf hfm)).1 hzero, hbad0]
      with ω h0 hω
    have h1 : Tendsto (fun k => f k ω) atTop (𝓝 (‖φ (Γ ω T) - φ (Z T ω)‖ₑ ^ 2)) :=
      (ENNReal.continuous_pow 2).continuousAt.tendsto.comp
        (((φ.continuous.tendsto _).comp (hconv ω hω T hT)).sub_const _).enorm
    rw [h1.liminf_eq] at h0
    simpa [sub_eq_zero] using h0
  · -- uniform convergence on `[t₀, t₁]`
    obtain ⟨m, hm⟩ := exists_nat_gt (max (t₁ + 1) t₀⁻¹)
    set e : ℝ → Ω → ℝ≥0∞ := fun N ω => ⨆ T ∈ Set.Icc t₀ t₁, ‖V N T ω - Γ ω T‖ₑ with he
    have hlow : 1 / ((m : ℝ) + 1) < t₀ := by
      rw [one_div]
      exact inv_lt_of_inv_lt₀ ht₀ (by linarith [le_max_right (t₁ + 1) t₀⁻¹])
    have hhigh : t₁ + 1 < m + 1 := by linarith [le_max_left (t₁ + 1) t₀⁻¹]
    have hsubI : Set.Icc t₀ t₁ ⊆ Set.Ioo (1 / ((m : ℝ) + 1)) (m + 1) := fun T hT =>
      ⟨hlow.trans_le hT.1, by linarith [hT.2]⟩
    have hem : ∀ N, AEMeasurable (e N) P := by
      intro N
      obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc t₀ t₁)
      have hg : Measurable fun ω => ⨆ T ∈ D, ‖V N T.1 ω - Γ ω T.1‖ₑ :=
        Measurable.biSup D hDc fun T _ => hmeas _ _ _ (hΓm _ (ht₀.trans_le T.2.1))
      refine ⟨_, hg, hbad0.mono fun ω hω => ?_⟩
      have hsI : Set.Icc t₀ t₁ ⊆ Set.Ioi 0 := fun T hT => ht₀.trans_le hT.1
      have hf : Continuous fun T : Set.Icc t₀ t₁ => ‖V N T.1 ω - Γ ω T.1‖ₑ :=
        (continuousOn_iff_continuous_domRestrict.1
          (((hcont N ω).mono hsI).sub ((hΓc ω hω).mono hsI))).enorm
      refine le_antisymm (iSup₂_le fun T hT => ?_)
        (iSup₂_le fun T _ => le_iSup₂_of_le T.1 T.2 le_rfl)
      have hcl : IsClosed {u : Set.Icc t₀ t₁ | ‖V N u.1 ω - Γ ω u.1‖ₑ
          ≤ ⨆ T ∈ D, ‖V N T.1 ω - Γ ω T.1‖ₑ} := isClosed_le hf continuous_const
      exact hcl.closure_subset_iff.2
        (fun u hu => le_iSup₂ (f := fun (T : Set.Icc t₀ t₁) _ => ‖V N T.1 ω - Γ ω T.1‖ₑ) u hu)
        (hDd ⟨T, hT⟩)
    refine ⟨hem, ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_⟩
    -- a fine grid of enumerated rationals
    have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
    have hδt : Tendsto (fun M : ℕ => 9 * (C m * ENNReal.ofReal (1 / ((M : ℝ) + 1)) ^ 2
        + C m * ENNReal.ofReal (1 / ((M : ℝ) + 1)) ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => ENNReal.ofReal (1 / ((M : ℝ) + 1))) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using this
      have h2 := ENNReal.Tendsto.const_mul (a := (C m : ℝ≥0∞)) (ENNReal.Tendsto.pow (n := 2) h1)
        (Or.inr ENNReal.coe_ne_top)
      rw [zero_pow two_ne_zero, mul_zero] at h2
      have h3 := ENNReal.Tendsto.const_mul (a := (9 : ℝ≥0∞)) (h2.add h2)
        (Or.inr ENNReal.ofNat_ne_top)
      rwa [add_zero, mul_zero] at h3
    obtain ⟨M, hM⟩ := (ENNReal.tendsto_nhds_zero.1 hδt _ (pos_iff_ne_zero.2 hε2)).exists
    set δ := ENNReal.ofReal (1 / ((M : ℝ) + 1)) with hδ
    set F : Finset ℕ := (Finset.range ((m + 1) * (M + 1))).filter
      (fun i => 1 / ((m : ℝ) + 1) ≤ CT05_q (Nat.pair i M)) with hF
    set S : ℝ → Ω → ℝ≥0∞ := fun N ω => ∑ i ∈ F,
      ‖V N (CT05_q (Nat.pair i M)) ω - Z (CT05_q (Nat.pair i M)) ω‖ₑ with hS
    have hSm : ∀ N i, Measurable fun ω =>
        ‖V N (CT05_q (Nat.pair i M)) ω - Z (CT05_q (Nat.pair i M)) ω‖ₑ := fun N i =>
      hmeas _ _ _ (hZm _ (CT05_q_pos _))
    have hS0 : Tendsto (fun N => 9 * ((F.card : ℝ≥0∞) ^ 2 * ∑ i ∈ F,
        ∫⁻ ω, ‖V N (CT05_q (Nat.pair i M)) ω - Z (CT05_q (Nat.pair i M)) ω‖ₑ ^ 2 ∂P))
        atTop (𝓝 0) := by
      have h1 := tendsto_finsetSum F fun i _ => hZ _ (CT05_q_pos (Nat.pair i M))
      rw [Finset.sum_const_zero] at h1
      have h2 := ENNReal.Tendsto.const_mul (a := (F.card : ℝ≥0∞) ^ 2) h1
        (Or.inr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
      rw [mul_zero] at h2
      have h3 := ENNReal.Tendsto.const_mul (a := (9 : ℝ≥0∞)) h2 (Or.inr ENNReal.ofNat_ne_top)
      rwa [mul_zero] at h3
    filter_upwards [hLb m, ENNReal.tendsto_nhds_zero.1 hS0 _ (pos_iff_ne_zero.2 hε2)]
      with N hN hNS
    have hpt : ∀ᵐ ω ∂P, e N ω ^ 2 ≤ 9 * (Lip m N ω ^ 2 * δ ^ 2 + L m ω ^ 2 * δ ^ 2
        + S N ω ^ 2) := by
      filter_upwards [hbad0] with ω hω
      have h1 : e N ω ≤ Lip m N ω * δ + L m ω * δ + S N ω := by
        refine iSup₂_le fun T hT => ?_
        have hT0 : 0 < T := ht₀.trans_le hT.1
        have hM0 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        have hc0 : 0 < ⌈T * ((M : ℝ) + 1)⌉₊ := Nat.ceil_pos.2 (mul_pos hT0 hM0)
        set i := ⌈T * ((M : ℝ) + 1)⌉₊ - 1 with hi
        set p := CT05_q (Nat.pair i M) with hp
        have hpv : p = (⌈T * ((M : ℝ) + 1)⌉₊ : ℝ) / ((M : ℝ) + 1) := by
          rw [hp, CT05_q_pair, hi, Nat.cast_sub hc0]
          simp
        have hp1 : T ≤ p := by
          rw [hpv, le_div_iff₀ hM0]
          exact Nat.le_ceil _
        have hp2 : p ≤ T + 1 / ((M : ℝ) + 1) := by
          rw [hpv, div_le_iff₀ hM0, add_mul, one_div, inv_mul_cancel₀ hM0.ne']
          exact (Nat.ceil_lt_add_one (mul_nonneg hT0.le hM0.le)).le
        have hp3 : 1 / ((M : ℝ) + 1) ≤ 1 := by
          rw [div_le_one hM0]; linarith [Nat.cast_nonneg (α := ℝ) M]
        have hpI : p ∈ Set.Ioo (1 / ((m : ℝ) + 1)) (m + 1) :=
          ⟨(hsubI hT).1.trans_le hp1, by linarith [hT.2]⟩
        have hiF : i ∈ F := by
          refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hpI.1.le⟩
          have : ⌈T * ((M : ℝ) + 1)⌉₊ ≤ (m + 1) * (M + 1) := by
            refine Nat.ceil_le.2 ?_
            push_cast
            exact mul_le_mul_of_nonneg_right (hsubI hT).2.le hM0.le
          omega
        have hdist : |T - p| ≤ 1 / ((M : ℝ) + 1) := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        have h2 : ‖V N T ω - V N p ω‖ₑ ≤ Lip m N ω * δ := by
          refine le_trans (hN.2 ω _ (Set.Ioo_subset_Icc_self (hsubI hT)) _
            (Set.Ioo_subset_Icc_self hpI)) ?_
          gcongr
          exact ENNReal.ofReal_le_ofReal hdist
        have h3 : ‖Γ ω p - Γ ω T‖ₑ ≤ L m ω * δ := by
          have h4 := hΓL ω hω m p hpI T (hsubI hT)
          rw [abs_sub_comm] at h4
          have h5 := ENNReal.ofReal_le_ofReal (h4.trans
            (mul_le_mul_of_nonneg_left hdist ENNReal.toReal_nonneg))
          rwa [ofReal_norm, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal ((hgood ω hω).2 m)] at h5
        have h6 : ‖V N p ω - Γ ω p‖ₑ ≤ S N ω := by
          rw [show Γ ω p = Z p ω from hΓq ω hω _]
          exact Finset.single_le_sum (f := fun i =>
            ‖V N (CT05_q (Nat.pair i M)) ω - Z (CT05_q (Nat.pair i M)) ω‖ₑ)
            (fun _ _ => zero_le) hiF
        have e3 : V N T ω - Γ ω T = (V N T ω - V N p ω) + (Γ ω p - Γ ω T)
            + (V N p ω - Γ ω p) := by abel
        rw [e3]
        exact le_trans (enorm_add₃_le) (add_le_add (add_le_add h2 h3) h6)
      rw [← mul_pow, ← mul_pow]
      exact le_trans (pow_le_pow_left₀ zero_le h1 2) (CT05_sq3 _ _ _)
    have m1 : Measurable fun ω => Lip m N ω ^ 2 * δ ^ 2 := ((hLm m N).pow_const 2).mul_const _
    have m2 : Measurable fun ω => L m ω ^ 2 * δ ^ 2 := ((hLmeas m).pow_const 2).mul_const _
    have m3 : Measurable fun ω => S N ω ^ 2 :=
      (Finset.measurable_sum _ fun i _ => hSm N i).pow_const 2
    have hS2 : ∫⁻ ω, S N ω ^ 2 ∂P ≤ (F.card : ℝ≥0∞) ^ 2 * ∑ i ∈ F,
        ∫⁻ ω, ‖V N (CT05_q (Nat.pair i M)) ω - Z (CT05_q (Nat.pair i M)) ω‖ₑ ^ 2 ∂P := by
      rw [← lintegral_finsetSum _ fun i _ => (hSm N i).pow_const 2,
        ← lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => (hSm N i).pow_const 2)]
      exact lintegral_mono fun ω => CT05_sq_sum _ _
    calc ∫⁻ ω, e N ω ^ 2 ∂P
        ≤ ∫⁻ ω, 9 * (Lip m N ω ^ 2 * δ ^ 2 + L m ω ^ 2 * δ ^ 2 + S N ω ^ 2) ∂P :=
          lintegral_mono_ae hpt
      _ = 9 * ((∫⁻ ω, Lip m N ω ^ 2 ∂P) * δ ^ 2 + (∫⁻ ω, L m ω ^ 2 ∂P) * δ ^ 2
            + ∫⁻ ω, S N ω ^ 2 ∂P) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
            lintegral_add_left m1, lintegral_mul_const _ ((hLm m N).pow_const 2),
            lintegral_mul_const _ ((hLmeas m).pow_const 2)]
      _ ≤ 9 * (C m * δ ^ 2 + C m * δ ^ 2) + 9 * ((F.card : ℝ≥0∞) ^ 2 * ∑ i ∈ F,
            ∫⁻ ω, ‖V N (CT05_q (Nat.pair i M)) ω - Z (CT05_q (Nat.pair i M)) ω‖ₑ ^ 2 ∂P) := by
          rw [mul_add]
          gcongr
          exacts [hN.1, hL2 m]
      _ ≤ ε / 2 + ε / 2 := add_le_add hM hNS
      _ = ε := ENNReal.add_halves ε

omit [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H] in
/-- From the convergence at the grid times and the Lipschitz bound to the convergence at
a fixed time. -/
private lemma CT05_close (P : Measure Ω) (V : ℝ → ℝ → Ω → H) (Z : Ω → H)
    (S : ℝ → ℕ → Ω → H) {T : ℝ} (hT : 0 < T)
    (hVS : ∀ᶠ N : ℝ in atTop, ∀ ω, V N ((⌊T * N ^ 2⌋₊ : ℝ) / N ^ 2) ω = S N ⌊T * N ^ 2⌋₊ ω)
    (hdt : Tendsto (fun N => ∫⁻ ω, ‖S N ⌊T * N ^ 2⌋₊ ω - Z ω‖ₑ ^ 2 ∂P) atTop (𝓝 0))
    (hLip : ∃ C : ℝ≥0, ∃ Lip : ℝ → Ω → ℝ≥0∞,
      (∀ N, Measurable (Lip N)) ∧ ∀ᶠ N : ℝ in atTop, ∫⁻ ω, Lip N ω ^ 2 ∂P ≤ C ∧
        ∀ ω, ∀ t ∈ Set.Icc (T / 2) (T + 1), ∀ t' ∈ Set.Icc (T / 2) (T + 1),
          ‖V N t ω - V N t' ω‖ₑ ≤ Lip N ω * ENNReal.ofReal |t - t'|) :
    Tendsto (fun N => ∫⁻ ω, ‖V N T ω - Z ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) := by
  obtain ⟨C, Lip, hm, hev⟩ := hLip
  have hδ : Tendsto (fun N : ℝ => 9 * (C * ENNReal.ofReal (1 / N ^ 2) ^ 2
      + ∫⁻ ω, ‖S N ⌊T * N ^ 2⌋₊ ω - Z ω‖ₑ ^ 2 ∂P)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℝ => ENNReal.ofReal (1 / N ^ 2)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop (α := ℝ) two_ne_zero))
      simpa [Function.comp_def, one_div] using this
    have h2 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) (ENNReal.Tendsto.pow (n := 2) h1)
      (Or.inr ENNReal.coe_ne_top)
    rw [zero_pow two_ne_zero, mul_zero] at h2
    have h3 := ENNReal.Tendsto.const_mul (a := (9 : ℝ≥0∞)) (h2.add hdt)
      (Or.inr ENNReal.ofNat_ne_top)
    rwa [add_zero, mul_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev, hVS, eventually_ge_atTop 1, eventually_ge_atTop (2 / T)]
    with N hN hVg hN1 hN2
  have hN2' : (0 : ℝ) < N ^ 2 := by positivity
  have hTN : 2 ≤ T * N ^ 2 := by
    rw [div_le_iff₀ hT] at hN2
    nlinarith
  set j := ⌊T * N ^ 2⌋₊ with hj
  set g : ℝ := j / N ^ 2 with hg
  have hj1 : (j : ℝ) ≤ T * N ^ 2 := Nat.floor_le (by positivity)
  have hj2 : T * N ^ 2 < j + 1 := Nat.lt_floor_add_one _
  have hg1 : g ≤ T := by rw [hg, div_le_iff₀ hN2']; exact hj1
  have hg2 : T - 1 / N ^ 2 ≤ g := by
    rw [hg, le_div_iff₀ hN2', sub_mul, one_div, inv_mul_cancel₀ hN2'.ne']; linarith
  have hg3 : T / 2 ≤ g := by
    rw [hg, le_div_iff₀ hN2']; linarith
  have hpt : ∀ ω, ‖V N T ω - Z ω‖ₑ ^ 2 ≤ 9 * (Lip N ω ^ 2 * ENNReal.ofReal (1 / N ^ 2) ^ 2
      + ‖S N j ω - Z ω‖ₑ ^ 2) := by
    intro ω
    have h1 : ‖V N T ω - V N g ω‖ₑ ≤ Lip N ω * ENNReal.ofReal (1 / N ^ 2) := by
      refine le_trans (hN.2 ω T ⟨by linarith, by linarith⟩ g ⟨hg3, by linarith⟩) ?_
      gcongr
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h2 : ‖V N T ω - Z ω‖ₑ ≤ Lip N ω * ENNReal.ofReal (1 / N ^ 2) + ‖S N j ω - Z ω‖ₑ := by
      have h3 := CT05_tri (V N T ω) (V N g ω) (Z ω)
      rw [hVg ω] at h3 h1
      exact le_trans h3 (add_le_add h1 le_rfl)
    refine le_trans (pow_le_pow_left₀ zero_le h2 2) ?_
    have := CT05_sq3 (Lip N ω * ENNReal.ofReal (1 / N ^ 2)) ‖S N j ω - Z ω‖ₑ 0
    simpa [mul_pow] using this
  have m1 : Measurable fun ω => Lip N ω ^ 2 * ENNReal.ofReal (1 / N ^ 2) ^ 2 :=
    ((hm N).pow_const 2).mul_const _
  refine le_trans (lintegral_mono hpt) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left m1,
    lintegral_mul_const _ ((hm N).pow_const 2)]
  gcongr
  exact hN.1

/-! The same two statements for a dual space. There the sums and norms of the general
statements are matched once, for an abstract space, and not for the Sobolev space. -/

private lemma CT05_core_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : ℝ → ℝ → Ω → (E →L[ℝ] ℝ)) (Z : ℝ → Ω → (E →L[ℝ] ℝ))
    (hV : ∀ N : ℝ, ∃ (ι : Type) (_ : Fintype ι) (e : ι → (E →L[ℝ] ℝ)) (c : ℝ → Ω → ι → ℝ),
      (∀ T, Measurable (c T)) ∧ ∀ T ω, V N T ω = ∑ i, c T ω i • e i)
    (hcont : ∀ N ω, ContinuousOn (fun T => V N T ω) (Set.Ioi 0))
    (hZm : ∀ T : ℝ, 0 < T → Measurable (Z T))
    (hZ : ∀ T : ℝ, 0 < T →
      Tendsto (fun N => ∫⁻ ω, ‖V N T ω - Z T ω‖ₑ ^ 2 ∂P) atTop (𝓝 0))
    (hLip : ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ ≤ t₁ → ∃ C : ℝ≥0, ∃ Lip : ℝ → Ω → ℝ≥0∞,
      (∀ N, Measurable (Lip N)) ∧ ∀ᶠ N : ℝ in atTop, ∫⁻ ω, Lip N ω ^ 2 ∂P ≤ C ∧
        ∀ ω, ∀ T ∈ Set.Icc t₀ t₁, ∀ T' ∈ Set.Icc t₀ t₁,
          ‖V N T ω - V N T' ω‖ₑ ≤ Lip N ω * ENNReal.ofReal |T - T'|) :
    ∃ Γ : Ω → ℝ → (E →L[ℝ] ℝ), (∀ T : ℝ, 0 < T → Measurable fun ω => Γ ω T) ∧
      (∀ᵐ ω ∂P, ContinuousOn (Γ ω) (Set.Ioi 0)) ∧
      (∀ T : ℝ, 0 < T → ∀ φ : (E →L[ℝ] ℝ) →L[ℝ] ℝ, ∀ᵐ ω ∂P, φ (Γ ω T) = φ (Z T ω)) ∧
      ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ ≤ t₁ →
        (∀ N : ℝ, AEMeasurable (fun ω => ⨆ T ∈ Set.Icc t₀ t₁, ‖V N T ω - Γ ω T‖ₑ) P) ∧
        Tendsto (fun N => ∫⁻ ω, (⨆ T ∈ Set.Icc t₀ t₁, ‖V N T ω - Γ ω T‖ₑ) ^ 2 ∂P)
          atTop (𝓝 0) :=
  CT05_core P V Z hV hcont hZm hZ hLip

private lemma CT05_close_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (V : ℝ → ℝ → Ω → (E →L[ℝ] ℝ)) (Z : Ω → (E →L[ℝ] ℝ))
    (S : ℝ → ℕ → Ω → (E →L[ℝ] ℝ)) {T : ℝ} (hT : 0 < T)
    (hVS : ∀ᶠ N : ℝ in atTop, ∀ ω, V N ((⌊T * N ^ 2⌋₊ : ℝ) / N ^ 2) ω = S N ⌊T * N ^ 2⌋₊ ω)
    (hdt : Tendsto (fun N => ∫⁻ ω, ‖S N ⌊T * N ^ 2⌋₊ ω - Z ω‖ₑ ^ 2 ∂P) atTop (𝓝 0))
    (hLip : ∃ C : ℝ≥0, ∃ Lip : ℝ → Ω → ℝ≥0∞,
      (∀ N, Measurable (Lip N)) ∧ ∀ᶠ N : ℝ in atTop, ∫⁻ ω, Lip N ω ^ 2 ∂P ≤ C ∧
        ∀ ω, ∀ t ∈ Set.Icc (T / 2) (T + 1), ∀ t' ∈ Set.Icc (T / 2) (T + 1),
          ‖V N t ω - V N t' ω‖ₑ ≤ Lip N ω * ENNReal.ofReal |t - t'|) :
    Tendsto (fun N => ∫⁻ ω, ‖V N T ω - Z ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) :=
  CT05_close P V Z S hT hVS hdt hLip

/-- The lattice field on `U` is a finite combination of the fields of single sites. -/
private lemma CT05_dual_sum {s : ℝ} (hs : 0 ≤ s) {U : Set E4} (hU : IsDomain U) (R : ℝ) :
    ∃ S : Finset Z4, ∀ f : Z4 → ℝ, latticeDomainDual hs hU.2.1 hU.1.measurableSet R f
      = ∑ x : S, f x.1 • latticeDomainDual hs hU.2.1 hU.1.measurableSet R (Pi.single x.1 1) := by
  obtain ⟨M, hM⟩ := hU.2.1.exists_norm_le
  set B : ℤ := ⌈|R| * M⌉ + 1 with hB
  set S : Finset Z4 := Fintype.piFinset fun _ => Finset.Icc (-B) B with hS
  refine ⟨S, fun f => ?_⟩
  have hcell : ∀ z ∈ U, (fun i => ⌊R * z i⌋) ∈ S := by
    intro z hz
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h1 : |R * z i| ≤ |R| * M := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg R)
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le z i).trans (hM z hz)
    have h2 := abs_le.1 (h1.trans (Int.le_ceil (|R| * M)))
    constructor
    · refine Int.le_floor.2 ?_
      rw [hB]; push_cast; linarith [h2.1]
    · refine Int.floor_le_iff.2 ?_
      rw [hB]; push_cast; linarith [h2.2]
  have happ : ∀ (g : Z4 → ℝ) (v : domainSobolevZero hs U),
      latticeDomainDual hs hU.2.1 hU.1.measurableSet R g v
        = ∫ z in U, embed R g z * (domainL2 hs U v.1 : E4 → ℝ) z := by
    intro g v
    simp only [latticeDomainDual, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply']
    refine integral_congr_ae ?_
    filter_upwards [(memLp_embed_restrict hU.2.1 hU.1.measurableSet R g).coeFn_toLp] with z hz
    rw [hz]
    rfl
  refine ContinuousLinearMap.ext fun v => ?_
  have hi : ∀ x : S, Integrable (fun z => f x.1 * (embed R (Pi.single x.1 1) z *
      (domainL2 hs U v.1 : E4 → ℝ) z)) (volume.restrict U) := fun x =>
    (MemLp.integrable_mul (memLp_embed_restrict hU.2.1 hU.1.measurableSet R _)
      (Lp.memLp (domainL2 hs U v.1))).const_mul _
  rw [sum_apply]
  simp only [smul_apply, smul_eq_mul, happ, ← integral_const_mul]
  rw [← integral_finsetSum _ fun x _ => hi x]
  refine setIntegral_congr_fun hU.1.measurableSet fun z hz => ?_
  have h1 : f (fun i => ⌊R * z i⌋)
      = ∑ x : S, f x.1 * (Pi.single x.1 (1 : ℝ) : Z4 → ℝ) (fun i => ⌊R * z i⌋) := by
    rw [Finset.sum_eq_single (⟨_, hcell z hz⟩ : S)]
    · simp
    · intro b _ hb
      rw [Pi.single_eq_of_ne (fun h => hb (Subtype.ext h.symm)), mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  simp only [embed]
  rw [h1, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The interpolated field is a finite-rank function of the configuration. -/
private lemma CT05_interp_rep {s : ℝ} (hs : 0 ≤ s) {U : Set E4} (hU : IsDomain U) (ν R : ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → domainSobolevZero hs U →L[ℝ] ℝ)
      (c : ℝ → (Z4 → ℝ) → ι → ℝ), (∀ T, Measurable (c T)) ∧
      ∀ T τ, interpField hs hU ν R T τ = ∑ i, c T τ i • e i := by
  obtain ⟨S, hS⟩ := CT05_dual_sum hs hU R
  have hm : ∀ j (x : Z4), Measurable fun τ : Z4 → ℝ => centredOdometer ν j τ x := fun j x =>
    (Sandpile.measurable_odometer j x).sub_const _
  refine ⟨S, inferInstance, fun x => latticeDomainDual hs hU.2.1 hU.1.measurableSet R
      (Pi.single x.1 1),
    fun T τ x => (1 - (T * R ^ 2 - ⌊T * R ^ 2⌋₊)) * centredOdometer ν ⌊T * R ^ 2⌋₊ τ x.1
      + (T * R ^ 2 - ⌊T * R ^ 2⌋₊) * centredOdometer ν (⌊T * R ^ 2⌋₊ + 1) τ x.1,
    fun T => measurable_pi_iff.2 fun x => ((hm _ _).const_mul _).add ((hm _ _).const_mul _),
    fun T τ => ?_⟩
  have h : ∀ j, stepField hs hU ν R j τ = ∑ x : S, centredOdometer ν j τ x.1 •
      latticeDomainDual hs hU.2.1 hU.1.measurableSet R (Pi.single x.1 1) := fun j =>
    hS (centredOdometer ν j τ)
  unfold interpField
  rw [h, h, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [smul_smul, smul_smul, ← add_smul]

private lemma CT05_interp_continuous {s : ℝ} (hs : 0 ≤ s) {U : Set E4} (hU : IsDomain U)
    (ν R : ℝ) (τ : Z4 → ℝ) :
    ContinuousOn (fun T => interpField hs hU ν R T τ) (Set.Ioi 0) :=
  (CT05_interp_cont fun j => stepField hs hU ν R j τ).comp
    (continuous_id.mul continuous_const).continuousOn
    (fun _ (hT : 0 < _) => mul_nonneg hT.le (sq_nonneg R))

private lemma CT05_interp_grid {s : ℝ} (hs : 0 ≤ s) {U : Set E4} (hU : IsDomain U)
    (ν : ℝ) {R : ℝ} (hR : R ^ 2 ≠ 0) (j : ℕ) (τ : Z4 → ℝ) :
    interpField hs hU ν R (j / R ^ 2) τ = stepField hs hU ν R j τ := by
  have h1 : (j : ℝ) / R ^ 2 * R ^ 2 = j := div_mul_cancel₀ _ hR
  unfold interpField
  rw [h1, Nat.floor_natCast, sub_self, sub_zero, one_smul, zero_smul, add_zero]

theorem CT05_corTime_holds : CT05_corTime := by
  intro ct02 fixed lip ν hν s hs U hU
  let : MeasurableSpace (domainSobolevZero hs.le U →L[ℝ] ℝ) := borel _
  have : BorelSpace (domainSobolevZero hs.le U →L[ℝ] ℝ) := ⟨rfl⟩
  intro χ hχ Ω _ P _ X F hX Xlim D v W hC Wn hWn
  have hN0 : ∀ N : ℝ, 0 < max N 1 := fun N => lt_of_lt_of_le one_pos (le_max_right _ _)
  have h02 := fun N : ℝ => ct02 Ω P Wn hWn.white ν hν (max N 1) (hN0 N)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → Ω → Z4 → ℝ,
      σ = fun N ω => coupledMasses ν (max N 1) Wn ω := ⟨_, rfl⟩
  have hσm : ∀ N, Measurable (σ N) := fun N => by rw [hσ]; exact (h02 N).1
  obtain ⟨V, hVd⟩ : ∃ V : ℝ → ℝ → Ω → (domainSobolevZero hs.le U →L[ℝ] ℝ),
      V = fun N T ω => interpField hs.le hU.1 ν (max N 1) T (σ N ω) := ⟨_, rfl⟩
  have hZ' := fun (T : ℝ) (hT : 0 < T) =>
    fixed ν hν s hs U hU χ hχ Ω P X F hX Xlim D v W hC Wn hWn T hT
  choose Z0 hZ0m hZ0t hZ0d using hZ'
  set Z : ℝ → Ω → (domainSobolevZero hs.le U →L[ℝ] ℝ) := fun T =>
    if hT : 0 < T then Z0 T hT else 0 with hZd
  have hZeq : ∀ T (hT : 0 < T), Z T = Z0 T hT := fun T hT => dite_eq_left hT
  have hV : ∀ N : ℝ, ∃ (ι : Type) (_ : Fintype ι) (e : ι → domainSobolevZero hs.le U →L[ℝ] ℝ)
      (c : ℝ → Ω → ι → ℝ), (∀ T, Measurable (c T)) ∧ ∀ T ω, V N T ω = ∑ i, c T ω i • e i := by
    intro N
    obtain ⟨ι, _, e, c, hc, hrep⟩ := CT05_interp_rep hs.le hU.1 ν (max N 1)
    exact ⟨ι, inferInstance, e, fun T ω => c T (σ N ω), fun T => (hc T).comp (hσm N),
      fun T ω => by rw [hVd]; exact hrep T (σ N ω)⟩
  have hcont : ∀ N ω, ContinuousOn (fun T => V N T ω) (Set.Ioi 0) := by
    intro N ω
    rw [hVd]
    exact CT05_interp_continuous hs.le hU.1 ν (max N 1) (σ N ω)
  have hLip : ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ ≤ t₁ → ∃ C : ℝ≥0, ∃ Lip : ℝ → Ω → ℝ≥0∞,
      (∀ N, Measurable (Lip N)) ∧ ∀ᶠ N : ℝ in atTop, ∫⁻ ω, Lip N ω ^ 2 ∂P ≤ C ∧
        ∀ ω, ∀ T ∈ Set.Icc t₀ t₁, ∀ T' ∈ Set.Icc t₀ t₁,
          ‖V N T ω - V N T' ω‖ₑ ≤ Lip N ω * ENNReal.ofReal |T - T'| := by
    intro t₀ t₁ h0 h1
    obtain ⟨C, Lip, hm, hev⟩ := lip ν hν s hs U hU t₀ t₁ h0 h1
    refine ⟨C, fun N ω => Lip (max N 1) (σ N ω), fun N => (hm _).comp (hσm N), ?_⟩
    filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
    have e : max N 1 = N := max_eq_left hN1
    refine ⟨?_, fun ω T hT T' hT' => ?_⟩
    · have h2 := (h02 N).2
      rw [e] at h2
      have h3 : σ N = coupledMasses ν N Wn := by rw [hσ]; simp only [e]
      have h4 : Measurable (coupledMasses ν N Wn) := h3 ▸ hσm N
      simp only [e, h3]
      rw [← lintegral_map (f := fun τ => Lip N τ ^ 2) ((hm N).pow_const 2) h4, h2]
      exact hN.1
    · simp only [hVd, e]
      exact hN.2 (σ N ω) T hT T' hT'
  have hZt : ∀ T : ℝ, 0 < T →
      Tendsto (fun N => ∫⁻ ω, ‖V N T ω - Z T ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) := by
    intro T hT
    obtain ⟨hdm, hdt⟩ := hZ0d T hT
    rw [hZeq T hT]
    refine CT05_close_dual P V (Z0 T hT)
      (fun N j ω => stepField hs.le hU.1 ν N j (coupledMasses ν N Wn ω)) hT ?_ hdt
      (hLip (T / 2) (T + 1) (half_pos hT) (by linarith))
    filter_upwards [eventually_ge_atTop 1] with N hN1 ω
    have e : max N 1 = N := max_eq_left hN1
    have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    simp only [hVd, hσ, e]
    exact CT05_interp_grid hs.le hU.1 ν hN2 _ (coupledMasses ν N Wn ω)
  obtain ⟨Γ, hΓm, hΓc, hΓt, hΓu⟩ := CT05_core_dual P V Z hV hcont
    (fun T hT => by rw [hZeq T hT]; exact hZ0m T hT) hZt hLip
  refine ⟨Γ, hΓm, hΓc, fun T hT φ => ?_, fun t₀ t₁ h0 h1 => ?_⟩
  · filter_upwards [hΓt T hT (ContinuousLinearMap.apply ℝ ℝ (domainTestMapZero hs.le U φ)),
      hZ0t T hT φ] with ω h2 h3
    rw [← h3, ← hZeq T hT]
    exact h2
  · obtain ⟨hm, ht⟩ := hΓu t₀ t₁ h0 h1
    refine ⟨fun N hN => ?_, ht.congr' ?_⟩
    · have := hm N
      simpa only [hVd, hσ, max_eq_left hN] using this
    · filter_upwards [eventually_ge_atTop 1] with N hN
      simp only [hVd, hσ, max_eq_left hN]

end D4

#print axioms D4.CT05_corTime_holds
