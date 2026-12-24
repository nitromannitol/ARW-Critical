/-
Second part (lines 1587 to 1589), with the coupling that has an error (l.1074-1080, used at
l.1576): the coupling of the discrete maps for separated squares.

The proof is that of `Variance/StripCouplePiece` of the walk, with two changes. The radii of the windows
are asked to have `b = floor (L D / 2)` unused gaps between them, which the separation of the centres
still gives. The event on which some copy fails at a separated site is added to the bad events; its
probability is at most `n K 3 ^ (-b)`, which tends to zero. The auxiliary lemmas are those of the file for activated random walk.
-/
import PairedD1.Gaps.Statements
import PairedD1.Variance.StripCouple

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwHyper ArwHyper.Variance
open scoped Topology ENNReal NNReal

namespace ArwPaired

/-- The error of the coupling tends to zero: `x * 3 ^ (-floor (L x / 2))` as `x -> ∞`. -/
lemma StripCouplePiece_err {L : ℝ} (hL : 0 < L) (C : ℝ) :
    Tendsto (fun x : ℝ => C * x * (3⁻¹ : ℝ) ^ ⌊L * x / 2⌋₊) atTop (𝓝 0) := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _
    (mul_pos (half_pos hL) h3)).const_mul (3 * |C|)
  rw [mul_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have h2 : (3⁻¹ : ℝ) ^ ⌊L * x / 2⌋₊ ≤ 3 * Real.exp (-(L / 2 * Real.log 3) * x) := by
    have e1 : (3⁻¹ : ℝ) ^ ⌊L * x / 2⌋₊ = Real.exp (⌊L * x / 2⌋₊ * -Real.log 3) := by
      rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num)]
    have e2 : 3 * Real.exp (-(L / 2 * Real.log 3) * x)
        = Real.exp (Real.log 3 + -(L / 2 * Real.log 3) * x) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    rw [e1, e2]
    refine Real.exp_le_exp.2 ?_
    have h4 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (L * x / 2)).le h3.le
    nlinarith only [h4]
  rw [Real.rpow_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hx,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3⁻¹ : ℝ) ^ ⌊L * x / 2⌋₊)]
  refine le_trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg C) hx)) (le_of_eq ?_)
  ring

theorem StripCouplePiece_holds (𝓜 : Set Model) : ArwPaired.StripCouplePiece 𝓜 := by
  intro hSq hId hGood hSL hST hScale hRate hGap lam ε₀ S hrec
  have hlam := hrec.lam_mem
  have hSH := hScale lam ε₀ S hrec
  have hRH := hRate lam ε₀ S hrec
  obtain ⟨CS, hCS, hsq⟩ := hSq lam ε₀ S hrec
  obtain ⟨CT, hCT, htail⟩ := hST
  refine ⟨4 * CS + 4, 2 * CS, by positivity, by positivity, ?_⟩
  intro l hl u hu K α b hb hsep θ ε hε
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  set L : ℝ := (l : ℝ) ^ (3 / 2 : ℝ) with hLdef
  have hL : 0 < L := Real.rpow_pos_of_pos hl' _
  set t : ℝ := max 1 (Real.log (4 * (K + 1) / ε)) with htdef
  have ht : 1 ≤ t := le_max_left _ _
  set ε1 : ℝ := ε / (4 * (K + 1)) with hε1def
  have hε1 : 0 < ε1 := by positivity
  have htexp : Real.exp (-t) ≤ ε1 := by
    have h1 : Real.log (4 * (K + 1) / ε) ≤ t := le_max_right _ _
    have h2 : Real.exp (-t) ≤ Real.exp (-Real.log (4 * (K + 1) / ε)) :=
      Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg (Real.log _), Real.exp_log (by positivity), inv_div] at h2
    exact h2
  set e' : ℝ := min (L / 4) (ε / 2) with he'def
  have he' : 0 < e' := lt_min (by positivity) (by positivity)
  -- the scales
  have hN : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hSH.n_top
  have hunit : Tendsto (fun j => S.unit j) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_
      ((tendsto_rpow_atTop (y := 1 / 4) (by norm_num)).comp hN)
    filter_upwards [hRH (1 / 4) (by norm_num)] with j hj
    have := hj.1
    rwa [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num] at this
  have hD : Tendsto (fun j => S.inUnit j) atTop atTop := hN.atTop_mul_atTop₀ hunit
  have hratio := StripCouplePiece_ratio 𝓜 hSH hunit hl
  rw [← hLdef] at hratio
  have htl : ∀ i : Fin K, ∀ᶠ j in atTop,
      CT * (Real.sqrt (l * t * (|α i| + 1) / S.unit j) + l * t / S.unit j) ≤ e' := by
    intro i
    have hinv : Tendsto (fun j => (S.unit j)⁻¹) atTop (𝓝 0) := hunit.inv_tendsto_atTop
    have h1 : Tendsto (fun j => l * t * (|α i| + 1) / S.unit j) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv.const_mul (l * t * (|α i| + 1))
    have h2 : Tendsto (fun j => l * t / S.unit j) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv.const_mul (l * t)
    have h3 := (h1.sqrt.add h2).const_mul CT
    rw [Real.sqrt_zero, add_zero, mul_zero] at h3
    exact h3.eventually_le_const he'
  have hsqev : ∀ i : Fin K, ∀ᶠ j in atTop,
      lawLeft lam {ω | ∃ a c : ℤ,
          |(a : ℝ)| ≤ (b i + L + L) * S.inUnit j ∧ |(c : ℝ)| ≤ (b i + L + L) * S.inUnit j ∧
          ∃ k < lenAt S j l,
            S.inUnit j * (b i + L) + CS * u * bigD (S.Q j) (lenAt S j l)
              < |(cutL (balanced (lam.rho) (θ j)) ω 0 (lenAt S j l) a c k : ℝ)|}
        ≤ ENNReal.ofReal (CS * Real.exp (-u) + ε1) := fun i =>
    hsq l hl (b i + L) u (add_nonneg (hb i) hL.le) hu θ ε1 hε1
  have herr : ∀ᶠ j in atTop,
      (K : ℝ) * l * S.inUnit j * (3⁻¹ : ℝ) ^ ⌊L * S.inUnit j / 2⌋₊ ≤ ε / (K + 1) :=
    ((StripCouplePiece_err hL ((K : ℝ) * l)).comp hD).eventually_le_const
      (show (0 : ℝ) < ε / (K + 1) by positivity)
  filter_upwards [eventually_all.2 htl, eventually_all.2 hsqev, hunit.eventually_ge_atTop 1,
    hD.eventually_ge_atTop (max 1 (max (8 / L) (2 / ε))),
    hratio.eventually_le_const (show L < 2 * L by linarith),
    hratio.eventually_const_le (show L / 2 < L by linarith), herr]
    with j htlj hsqj hU hDj hr2 hr1 herrj
  -- one level
  set n : ℕ := lenAt S j l with hndef
  set D : ℝ := S.inUnit j with hDdef
  set Dn : ℝ := bigD (S.Q j) n with hDndef
  set h : ℤ → ℤ := balanced (lam.rho) (θ j) with hhdef
  have hD1 : 1 ≤ D := le_trans (le_max_left _ _) hDj
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD1
  have hLD : 8 ≤ L * D := by
    have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hDj
    rwa [div_le_iff₀ hL, mul_comm] at this
  have hεD : 2 ≤ ε * D := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hDj
    rwa [div_le_iff₀ hε, mul_comm] at this
  have hDn2 : Dn ≤ 2 * L * D := by rwa [div_le_iff₀ hD0] at hr2
  have hDn0 : 0 ≤ Dn := by
    rw [le_div_iff₀ hD0] at hr1
    exact le_trans (by positivity) hr1
  set d : Fin K → ℤ := fun i => ⌊D * α i⌋ with hddef
  have hdD : ∀ i, |(d i : ℝ) - D * α i| ≤ 1 := by
    intro i
    have h1 := Int.floor_le (D * α i)
    have h2 := Int.sub_one_lt_floor (D * α i)
    rw [abs_le]
    simp only [hddef]
    exact ⟨by linarith, by linarith⟩
  set M : Fin K → ℝ := fun i => D * (b i + L) + CS * u * Dn with hMdef
  have hM0 : ∀ i, 0 ≤ M i := fun i =>
    add_nonneg (mul_nonneg hD0.le (add_nonneg (hb i) hL.le))
      (mul_nonneg (mul_nonneg hCS.le (le_trans zero_le_one hu)) hDn0)
  set r : Fin K → ℕ := fun i => ⌈M i⌉₊ + 1 with hrdef
  set δ : Fin K → ℕ → LineEnv → ℤ := fun i s ω => dlt h h 0 (d i) 0 ω s with hδdef
  have hδm : ∀ i s, Measurable (δ i s) := fun i s => (hSL lam hlam h h 0 n (d i) 0).1 s
  have hδp : ∀ (i : Fin K) (s : ℕ) (ω ω' : LineEnv),
      (∀ x : ℤ, 1 ≤ x → x ≤ s → ω.1 x = ω'.1 x ∧ ω.2 x = ω'.2 x) → δ i s ω = δ i s ω' := by
    intro i s ω ω'
    simp only [hδdef]
    induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro hag
      have e1 := ih fun x h1 h2 => hag x h1 (by push_cast; omega)
      have e2 := (hag (0 + (s : ℤ) + 1) (by omega) (by push_cast; omega)).1
      simp only [dlt, e1, e2]
  set g : ℕ := ⌊L * D / 2⌋₊ with hgdef
  obtain ⟨Ω', mΩ, μ, ω₀, W, hprob, hω₀m, hWm, hmap, hWmap, hind, hae⟩ :=
    hGap lam hlam n K δ hδm hδp r g
  set B : Set Ω' := {w | ∃ i < n, Separated r (fun j => δ j i (ω₀ w)) g ∧
    ¬ ∀ j, WindowAgrees (ω₀ w) (i + 1) (δ j i (ω₀ w)) (r j) (W j w)} with hBdef
  have hdcm : ∀ i, Measurable fun w => dlt h h 0 (d i) 0 (ω₀ w) n := fun i =>
    (hδm i n).comp hω₀m
  refine ⟨Ω', mΩ, μ, ω₀, W, fun i _ => d i, fun i w => dlt h h 0 (d i) 0 (ω₀ w) n,
    fun _ _ => 0, hprob, hω₀m, hWm, fun _ => measurable_const, hdcm,
    fun _ => measurable_const, hmap, hWmap, hind, ?_⟩
  -- the bad events
  set T : Fin K → Set LineEnv := fun i => {ω | ∃ s ≤ n,
    CT * (Real.sqrt (n * t * |(d i : ℝ)|) + n * t)
      < |(dlt h h 0 (d i) 0 ω s : ℝ) - traj h h 0 (d i) 0 s|} with hTdef
  set Q : Fin K → Set LineEnv := fun i => {ω | ∃ a c : ℤ,
    |(a : ℝ)| ≤ (b i + L + L) * D ∧ |(c : ℝ)| ≤ (b i + L + L) * D ∧
    ∃ k < n, D * (b i + L) + CS * u * Dn < |(cutL h ω 0 n a c k : ℝ)|} with hQdef
  set V : Fin K → LineEnv → LineEnv := fun i => shiftEnv h h 0 n (d i) 0 with hVdef
  have hflux : ∀ s : ℕ, fluxAt h h 0 0 s = 0 := fun s => by simp [fluxAt]
  have htraj : ∀ (i : Fin K) (s : ℕ), traj h h 0 (d i) 0 s = d i := fun i s => by
    simp [traj, hflux]
  have hgood : ∀ᵐ w ∂μ, GoodEnv (ω₀ w) ∧ ∀ i, GoodEnv (W i w) := by
    have h1 : ∀ᵐ w ∂μ, GoodEnv (ω₀ w) :=
      ae_of_ae_map hω₀m.aemeasurable (by rw [hmap]; exact hGood lam hlam)
    have h2 : ∀ᵐ w ∂μ, ∀ i, GoodEnv (W i w) := ae_all_iff.2 fun i =>
      ae_of_ae_map (hWm i).aemeasurable (by rw [hWmap i]; exact hGood lam hlam)
    exact h1.and h2
  have hsub : ∀ᵐ w ∂μ, (∃ i : Fin K,
        ε < |((d i : ℤ) : ℝ) / D - α i| ∨
        ε < |(dlt h h 0 (d i) 0 (ω₀ w) n : ℝ) / D - α i| ∨
        ε < |(0 : ℝ × ℝ).1 / S.unit j - (α i - α i) / l| ∨
        ε < |(0 : ℝ × ℝ).2 / S.unit j - (α i - α i) / l| ∨
        ∃ a c : ℤ, |(a : ℝ) / D - α i| ≤ b i + L ∧ |(c : ℝ) / D - α i| ≤ b i + L ∧
          resp lam (θ j) (ω₀ w) 0 n a c
            ≠ resp lam (θ j) (W i w) 0 n (a - d i) (c - dlt h h 0 (d i) 0 (ω₀ w) n) + 0) →
      w ∈ B ∪ ⋃ i, (ω₀ ⁻¹' T i ∪ ω₀ ⁻¹' (V i ⁻¹' Q i)) ∪ W i ⁻¹' Q i := by
    filter_upwards [hgood] with w hg hbad
    by_contra hout
    rw [Set.mem_union, not_or] at hout
    obtain ⟨hwB, hout⟩ := hout
    simp only [Set.mem_iUnion, not_exists, Set.mem_union, not_or] at hout
    have hT : ∀ i, ∀ s ≤ n, |(dlt h h 0 (d i) 0 (ω₀ w) s : ℝ) - d i| ≤ e' * D := by
      intro i s hs
      have h1 : |(dlt h h 0 (d i) 0 (ω₀ w) s : ℝ) - d i|
          ≤ CT * (Real.sqrt (n * t * |(d i : ℝ)|) + n * t) := by
        by_contra hlt
        refine (hout i).1.1 ⟨s, hs, ?_⟩
        rw [htraj]
        exact not_le.1 hlt
      refine le_trans h1 ?_
      have hn : (n : ℝ) ≤ S.n j * l := (StripCouplePiece_len S j hl).2
      have hU0 : 0 < S.unit j := lt_of_lt_of_le one_pos hU
      have hDU : D = S.n j * S.unit j := rfl
      have hnt : (n : ℝ) * t ≤ D * (l * t / S.unit j) := by
        have e : D * (l * t / S.unit j) = S.n j * l * t := by
          rw [hDU]; field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right hn (le_trans zero_le_one ht)
      have hda : |(d i : ℝ)| ≤ (|α i| + 1) * D := by
        have h2 := abs_sub_abs_le_abs_sub (d i : ℝ) (D * α i)
        rw [abs_mul, abs_of_pos hD0] at h2
        have h3 := hdD i
        nlinarith only [h2, h3, hD1]
      have hsq2 : Real.sqrt (n * t * |(d i : ℝ)|)
          ≤ D * Real.sqrt (l * t * (|α i| + 1) / S.unit j) := by
        have h2 : (n : ℝ) * t * |(d i : ℝ)| ≤ D ^ 2 * (l * t * (|α i| + 1) / S.unit j) := by
          have h3 := mul_le_mul hnt hda (abs_nonneg _)
            (mul_nonneg hD0.le (div_nonneg (mul_nonneg hl'.le (le_trans zero_le_one ht))
              hU0.le))
          refine le_trans h3 (le_of_eq ?_)
          ring
        refine le_trans (Real.sqrt_le_sqrt h2) (le_of_eq ?_)
        rw [Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD0.le]
      have h4 := mul_le_mul_of_nonneg_left (htlj i) hD0.le
      have h5 := mul_le_mul_of_nonneg_left (add_le_add hsq2 hnt) hCT.le
      refine le_trans h5 (le_trans (le_of_eq ?_) (le_trans h4 (le_of_eq (mul_comm _ _))))
      ring
    have he1 : e' * D ≤ L * D / 4 := by
      have := mul_le_mul_of_nonneg_right (min_le_left (L / 4) (ε / 2)) hD0.le
      linarith
    have he2 : e' * D ≤ ε * D / 2 := by
      have := mul_le_mul_of_nonneg_right (min_le_right (L / 4) (ε / 2)) hD0.le
      linarith
    -- the centres are far apart
    have hfar : ∀ i i' : Fin K, i ≠ i' → b i + b i' + (4 * CS + 4) * u * L ≤ |α i - α i'| := by
      intro i i' hne
      have hpos : 0 < (4 * CS + 4) * u * L :=
        mul_pos (mul_pos (by positivity) (lt_of_lt_of_le one_pos hu)) hL
      have key : ∀ p q : Fin K, p ≠ q → α p ≤ α q →
          b p + b q + (4 * CS + 4) * u * L ≤ α q - α p := by
        intro p q hpq hle
        have hbp := hb p
        have hbq := hb q
        have hgap : b p + b q ≤ α q - α p := by
          by_contra hlt
          have h1 := hsep p q hpq (max (α p - b p) (α q - b q))
            ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩
            (max (α p - b p) (α q - b q))
            ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩
          rw [sub_self, abs_zero] at h1
          linarith
        have h1 := hsep p q hpq (α p + b p) ⟨by linarith, le_rfl⟩ (α q - b q)
          ⟨le_rfl, by linarith⟩
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h1
        linarith
      rcases le_total (α i) (α i') with hle | hle
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
        exact key i i' hne hle
      · rw [abs_of_nonneg (sub_nonneg.2 hle)]
        have := key i' i hne.symm hle
        linarith
    have hrM : ∀ i, (r i : ℝ) ≤ M i + 2 := by
      intro i
      have := (Nat.ceil_lt_add_one (hM0 i)).le
      simp only [hrdef]
      push_cast
      linarith
    have hdisj : ∀ s < n, ∀ i i', i ≠ i' →
        (r i : ℤ) + r i' + g < |δ i s (ω₀ w) - δ i' s (ω₀ w)| := by
      intro s hs i i' hne
      have h1 := hT i s hs.le
      have h2 := hT i' s hs.le
      have h3 := hdD i
      have h4 := hdD i'
      have h5 := mul_le_mul_of_nonneg_left (hfar i i' hne) hD0.le
      have h6 : D * |α i - α i'| = |D * α i - D * α i'| := by
        rw [← mul_sub, abs_mul, abs_of_pos hD0]
      have h7 : |D * α i - D * α i'|
          ≤ |(δ i s (ω₀ w) : ℝ) - δ i' s (ω₀ w)| + 2 * (e' * D) + 2 := by
        simp only [hδdef]
        rw [abs_le] at h1 h2 h3 h4
        have h8 := le_abs_self
          ((dlt h h 0 (d i) 0 (ω₀ w) s : ℝ) - dlt h h 0 (d i') 0 (ω₀ w) s)
        have h9 := neg_abs_le
          ((dlt h h 0 (d i) 0 (ω₀ w) s : ℝ) - dlt h h 0 (d i') 0 (ω₀ w) s)
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
      have h10 : (r i : ℝ) + r i' + g < |(δ i s (ω₀ w) : ℝ) - δ i' s (ω₀ w)| := by
        have hg1 : (g : ℝ) ≤ L * D / 2 := Nat.floor_le (by positivity)
        have h11 := hrM i
        have h12 := hrM i'
        have h13 : CS * u * Dn ≤ CS * u * (2 * L * D) :=
          mul_le_mul_of_nonneg_left hDn2 (mul_nonneg hCS.le (le_trans zero_le_one hu))
        have h14 : L * D ≤ u * (L * D) := le_mul_of_one_le_left (mul_nonneg hL.le hD0.le) hu
        have e : D * (b i + b i' + (4 * CS + 4) * u * L)
            = D * b i + D * b i' + 4 * (CS * u * (L * D)) + 4 * (u * (L * D)) := by ring
        have ei : M i = D * b i + L * D + CS * u * Dn := by simp only [hMdef]; ring
        have ei' : M i' = D * b i' + L * D + CS * u * Dn := by simp only [hMdef]; ring
        have e13 : CS * u * (2 * L * D) = 2 * (CS * u * (L * D)) := by ring
        linarith
      exact_mod_cast h10
    obtain ⟨i, hi⟩ := hbad
    rcases hi with hi | hi | hi | hi | ⟨a, c, ha, hc, hne⟩
    · have h1 : |(d i : ℝ) / D - α i| ≤ ε := by
        rw [div_sub' hD0.ne', abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
        exact le_trans (hdD i) (by linarith)
      exact absurd hi (not_lt.2 h1)
    · have h1 : |(dlt h h 0 (d i) 0 (ω₀ w) n : ℝ) / D - α i| ≤ ε := by
        rw [div_sub' hD0.ne', abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
        have h2 := abs_sub_le (dlt h h 0 (d i) 0 (ω₀ w) n : ℝ) (d i) (D * α i)
        have h3 := hT i n le_rfl
        have h4 := hdD i
        linarith
      exact absurd hi (not_lt.2 h1)
    · simp only [Prod.fst_zero, zero_div, sub_self, abs_zero] at hi
      exact absurd hi (not_lt.2 hε.le)
    · simp only [Prod.snd_zero, zero_div, sub_self, abs_zero] at hi
      exact absurd hi (not_lt.2 hε.le)
    · refine hne ?_
      rw [add_zero, StripCouplePiece_resp, StripCouplePiece_resp, ← hhdef]
      set δn : ℤ := dlt h h 0 (d i) 0 (ω₀ w) n with hδn
      obtain ⟨hVg, hVid⟩ := hId (ω₀ w) hg.1 h h 0 n (d i) 0
      have e1 : respS h (ω₀ w) 0 n a c = respS h (V i (ω₀ w)) 0 n (a - d i) (c - δn) := by
        have := hVid (a - d i) (c - δn)
        rw [show a - d i + d i - 0 = a by ring, ← hδn,
          show c - δn + δn = c by ring, hflux] at this
        rw [this]
        simp [hVdef, Prod.ext_iff]
      rw [e1]
      have habs : ∀ x : ℤ, |(x : ℝ) / D - α i| ≤ b i + L → |(x : ℝ) - D * α i| ≤ (b i + L) * D := by
        intro x hx
        rwa [div_sub' hD0.ne', abs_div, abs_of_pos hD0, div_le_iff₀ hD0] at hx
      have ha' : |((a - d i : ℤ) : ℝ)| ≤ (b i + L + L) * D := by
        have h1 := abs_sub_le (a : ℝ) (D * α i) (d i)
        rw [abs_sub_comm (D * α i)] at h1
        have h2 := habs a ha
        have h3 := hdD i
        push_cast
        linarith
      have hc' : |((c - δn : ℤ) : ℝ)| ≤ (b i + L + L) * D := by
        have h1 := abs_sub_le (c : ℝ) (D * α i) δn
        have h2 := abs_sub_le (D * α i) (d i : ℝ) δn
        rw [abs_sub_comm (D * α i) (d i : ℝ), abs_sub_comm (d i : ℝ) (δn : ℝ)] at h2
        have h3 := habs c hc
        have h4 := hdD i
        have h5 := hT i n le_rfl
        rw [← hδn] at h5
        push_cast
        linarith
      have bound : ∀ η : LineEnv, η ∉ Q i → ∀ k : Fin n,
          |count (η.1 (0 + 1 + k.1)) {false} (ysolS h η 0 n (a - d i) (c - δn) k)|
            ≤ (r i : ℤ) - 1 := by
        intro η hη k
        have h1 : |(cutL h η 0 n (a - d i) (c - δn) k.1 : ℝ)| ≤ M i := by
          by_contra hlt
          exact hη ⟨a - d i, c - δn, ha', hc', k.1, k.2, not_le.1 hlt⟩
        have h2 : |cutL h η 0 n (a - d i) (c - δn) k.1| ≤ (⌈M i⌉₊ : ℤ) := by
          have := le_trans h1 (Nat.le_ceil (M i))
          exact_mod_cast this
        have e2 : (r i : ℤ) - 1 = ⌈M i⌉₊ := by simp only [hrdef]; push_cast; ring
        have e3 : cutL h η 0 n (a - d i) (c - δn) k.1
            = count (η.1 (0 + 1 + k.1)) {false} (ysolS h η 0 n (a - d i) (c - δn) k) := by
          unfold cutL
          rw [dite_eq_left k.2, show (0 : ℤ) + k.1 + 1 = 0 + 1 + k.1 by ring]
        rw [e2, ← e3]
        exact h2
      refine StripCouplePiece_equal h (V i (ω₀ w)) (W i w) hVg (hg.2 i) n (r i)
        (by simp [hrdef]) _ _ ?_ (bound _ (hout i).1.2) (bound _ (hout i).2)
      intro s k hk1 hk2
      have hs : WindowAgrees (ω₀ w) (s.1 + 1) (δ i s.1 (ω₀ w)) (r i) (W i w) := by
        by_contra hno
        exact hwB ⟨s.1, s.2, fun i i' hii => hdisj s.1 s.2 i i' hii, fun h => hno (h i)⟩
      have eV : ∀ k : ℤ, (V i (ω₀ w)).1 (0 + 1 + s.1) k
            = (Paths.readFrom (ω₀ w) (s.1 + 1)
                (leftIdx ((ω₀ w).1 (s.1 + 1)) (δ i s.1 (ω₀ w)))).1 k ∧
          (V i (ω₀ w)).2 (0 + 1 + s.1) k
            = (Paths.readFrom (ω₀ w) (s.1 + 1)
                (leftIdx ((ω₀ w).1 (s.1 + 1)) (δ i s.1 (ω₀ w)))).2 k := by
        intro k
        have es : (0 : ℤ) + 1 + s.1 = s.1 + 1 := by ring
        have eq : shiftAt h h 0 n (d i) 0 (ω₀ w) (s.1 + 1)
            = leftIdx ((ω₀ w).1 (s.1 + 1)) (δ i s.1 (ω₀ w)) := by
          unfold shiftAt
          have hs2 := s.2
          rw [ite_eq_left (show (0 : ℤ) < s.1 + 1 ∧ (s.1 : ℤ) + 1 ≤ 0 + n by omega),
            show ((s.1 : ℤ) + 1 - 0 - 1).toNat = s.1 by omega]
        simp only [hVdef, shiftEnv, Paths.readFrom, es, eq, and_self]
      have e1 : (V i (ω₀ w)).1 (0 + 1 + s.1)
          = (Paths.readFrom (ω₀ w) (s.1 + 1)
              (leftIdx ((ω₀ w).1 (s.1 + 1)) (δ i s.1 (ω₀ w)))).1 := funext fun k => (eV k).1
      rw [e1] at hk1 hk2
      have := hs k hk1 hk2
      rw [show (0 : ℤ) + 1 + s.1 = s.1 + 1 by ring]
      have e2 := eV k
      rw [show (0 : ℤ) + 1 + s.1 = s.1 + 1 by ring] at e2
      rw [e2.1, e2.2]
      exact this
  refine le_trans (measure_mono_ae hsub) ?_
  have hone : ∀ i : Fin K, μ ((ω₀ ⁻¹' T i ∪ ω₀ ⁻¹' (V i ⁻¹' Q i)) ∪ W i ⁻¹' Q i)
      ≤ ENNReal.ofReal (2 * ε1 + 2 * (CS * Real.exp (-u) + ε1)) := by
    intro i
    have hQ : lawLeft lam (Q i) ≤ ENNReal.ofReal (CS * Real.exp (-u) + ε1) := hsqj i
    have hQ0 : 0 ≤ CS * Real.exp (-u) + ε1 :=
      add_nonneg (mul_nonneg hCS.le (Real.exp_pos _).le) hε1.le
    have h1 : μ (ω₀ ⁻¹' T i) ≤ ENNReal.ofReal (2 * ε1) := by
      refine le_trans (Measure.le_map_apply hω₀m.aemeasurable _) ?_
      rw [hmap]
      refine le_trans (htail lam hlam h h 0 n (d i) 0 |(d i : ℝ)| (fun s _ => ?_) t ht)
        (ENNReal.ofReal_le_ofReal (by linarith))
      rw [htraj]
    have h2 : μ (ω₀ ⁻¹' (V i ⁻¹' Q i)) ≤ ENNReal.ofReal (CS * Real.exp (-u) + ε1) := by
      refine le_trans (Measure.le_map_apply hω₀m.aemeasurable _) ?_
      rw [hmap]
      have hmp : MeasurePreserving (V i) (lawLeft lam) (lawLeft lam) :=
        (hSL lam hlam h h 0 n (d i) 0).2
      refine le_trans (Measure.le_map_apply hmp.measurable.aemeasurable _) ?_
      rw [hmp.map_eq]
      exact hQ
    have h3 : μ (W i ⁻¹' Q i) ≤ ENNReal.ofReal (CS * Real.exp (-u) + ε1) := by
      refine le_trans (Measure.le_map_apply (hWm i).aemeasurable _) ?_
      rw [hWmap i]
      exact hQ
    refine le_trans (measure_union_le _ _) (le_trans (add_le_add (measure_union_le _ _) le_rfl) ?_)
    refine le_trans (add_le_add (add_le_add h1 h2) h3) (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) hQ0,
      ← ENNReal.ofReal_add (add_nonneg (by positivity) hQ0) hQ0]
    congr 1
    ring
  have hBμ : μ B ≤ ENNReal.ofReal (ε / (K + 1)) := by
    refine le_trans hae ?_
    have e : (n : ℝ≥0∞) * K * (3 : ℝ≥0∞)⁻¹ ^ g
        = ENNReal.ofReal ((n : ℝ) * K * (3⁻¹ : ℝ) ^ g) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    rw [e]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ herrj)
    have hn : (n : ℝ) ≤ l * D := by
      have h1 : (n : ℝ) ≤ S.n j * l := (StripCouplePiece_len S j hl).2
      have h2 : (S.n j : ℝ) ≤ D := by
        have hDU : D = S.n j * S.unit j := rfl
        rw [hDU]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) hU
      nlinarith only [h1, mul_le_mul_of_nonneg_right h2 hl'.le]
    have hnK : (n : ℝ) * K ≤ K * l * D := by
      nlinarith only [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) K)]
    exact mul_le_mul_of_nonneg_right hnK (by positivity)
  have hUμ : μ (⋃ i : Fin K, (ω₀ ⁻¹' T i ∪ ω₀ ⁻¹' (V i ⁻¹' Q i)) ∪ W i ⁻¹' Q i)
      ≤ ENNReal.ofReal ((K : ℝ) * (2 * ε1 + 2 * (CS * Real.exp (-u) + ε1))) := by
    refine le_trans (measure_iUnion_fintype_le _ _)
      (le_trans (Finset.sum_le_sum fun i _ => hone i) (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine le_trans (measure_union_le _ _) (le_trans (add_le_add hBμ hUμ) ?_)
  have hsum0 : 0 ≤ (K : ℝ) * (2 * ε1 + 2 * (CS * Real.exp (-u) + ε1)) := by positivity
  rw [← ENNReal.ofReal_add (by positivity) hsum0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hK : ε / (K + 1) + (K : ℝ) * (4 * ε1) = ε := by
    rw [hε1def]
    field_simp
    ring
  linarith

end ArwPaired
