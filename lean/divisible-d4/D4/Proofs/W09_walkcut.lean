-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
eq:walkcut (l.539-541, l.683-687).  The barrier `g` is crossed by a visited site
with small probability (eq:walkmax).  Below it, a path ending near `m` can exceed a
large `b` only far from both ends; there eq:return is summed over the unit
intervals, and eq:normalization turns the number of steps into `n^{3/2}`.
-/
import D4.Pieces.Walk
import D4.Pieces.Scales

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

private lemma W09_walkcut_walk (x0 : Z4) : IsProbabilityMeasure (Sandpile.walkLaw 4 x0) := by
  have h1 : IsProbabilityMeasure (Sandpile.stepLaw 4) := by
    refine ⟨?_⟩
    unfold Sandpile.stepLaw LatticeProb.instructionLaw
    rw [Measure.smul_apply, Measure.finsetSum_apply]
    simp only [Measure.add_apply, measure_univ, one_add_one_eq_two, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
    rw [mul_comm ((4 : ℕ) : ℝ≥0∞) 2]
    exact ENNReal.inv_mul_cancel (by norm_num) (ENNReal.mul_ne_top (by norm_num) (by norm_num))
  unfold Sandpile.walkLaw
  infer_instance

/-- A union over the positions of the walk, which is independent of the field. -/
private lemma W09_walkcut_sites {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (x0 : Z4) (J : ℕ) (F : Z4 → Set Ω) (c : ℝ≥0∞)
    (hF : ∀ x, P (F x) ≤ c) :
    jointLaw x0 P {p | ∃ i ≤ J, p.2 ∈ F (p.1 i)} ≤ (J + 1 : ℕ) * c := by
  have := W09_walkcut_walk x0
  have hsub : {p : (ℕ → Z4) × Ω | ∃ i ≤ J, p.2 ∈ F (p.1 i)}
      ⊆ ⋃ i ∈ Finset.range (J + 1), ⋃ x : Z4, {X : ℕ → Z4 | X i = x} ×ˢ F x := by
    rintro p ⟨i, hi, hp⟩
    exact Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      (Set.mem_iUnion.2 ⟨p.1 i, rfl, hp⟩)
  have hone : ∀ i : ℕ, ∑' x : Z4, Sandpile.walkLaw 4 x0 {X | X i = x} ≤ 1 := by
    intro i
    rw [← measure_iUnion (μ := Sandpile.walkLaw 4 x0) (f := fun x : Z4 => {X : ℕ → Z4 | X i = x})]
    · exact prob_le_one
    · intro x y hxy
      exact Set.disjoint_left.2 fun X hx hy => hxy (hx.symm.trans hy)
    · exact fun x => measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  unfold jointLaw
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum (g := fun _ => c) fun i _ => ?_).trans ?_
  · refine (measure_iUnion_le _).trans ?_
    calc ∑' x : Z4, (Sandpile.walkLaw 4 x0).prod P ({X : ℕ → Z4 | X i = x} ×ˢ F x)
        ≤ ∑' x : Z4, Sandpile.walkLaw 4 x0 {X | X i = x} * c := by
          refine ENNReal.tsum_le_tsum fun x => ?_
          rw [Measure.prod_prod]
          exact mul_le_mul_right (hF x) _
      _ = (∑' x : Z4, Sandpile.walkLaw 4 x0 {X | X i = x}) * c := ENNReal.tsum_mul_right
      _ ≤ 1 * c := mul_le_mul_left (hone i) _
      _ = c := one_mul c
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- A power of a logarithm is below a small power. -/
private lemma W09_walkcut_log (p : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, 1 ≤ x → (1 + Real.log x) ^ p ≤ D * x ^ ((1 : ℝ) / 4) := by
  set ε : ℝ := 1 / (4 * ((p : ℝ) + 1)) with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨(1 + 1 / ε) ^ p, by positivity, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have h1 : 1 ≤ x ^ ε := Real.one_le_rpow hx hε0.le
  have h2 : 1 + Real.log x ≤ (1 + 1 / ε) * x ^ ε := by
    have := Real.log_le_rpow_div hx0 hε0
    have e : (1 + 1 / ε) * x ^ ε = x ^ ε + x ^ ε / ε := by ring
    linarith
  have h3 : 0 ≤ 1 + Real.log x := by
    have := Real.log_nonneg hx
    linarith
  refine (pow_le_pow_left₀ h3 h2 p).trans ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hx0]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ?_) (by positivity)
  have hp : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  rw [hε, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- A sum of values of `f` at distinct places beyond `M` is at most the tail. -/
private lemma W09_walkcut_tail {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ i, 0 ≤ f i)
    (I : Finset ℕ) (φ : ℕ → ℕ) (M : ℕ) (hφ : Set.InjOn φ I) (hM : ∀ k ∈ I, M ≤ φ k) :
    ∑ k ∈ I, f (φ k) ≤ ∑' i, f (i + M) := by
  have hinj : Set.InjOn (fun k => φ k - M) I := by
    intro a ha b hb hab
    have h1 := hM a ha
    have h2 := hM b hb
    exact hφ ha hb (by simp only at hab; omega)
  have e : ∑ k ∈ I, f (φ k) = ∑ j ∈ I.image (fun k => φ k - M), f (j + M) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun k hk => by rw [Nat.sub_add_cancel (hM k hk)]
  rw [e]
  exact Summable.sum_le_tsum _ (fun i _ => hf0 _) ((summable_nat_add_iff M).2 hf)

/-- The sum over the unit intervals far from both ends. -/
private lemma W09_walkcut_sum {n R D : ℝ} {p M : ℕ} (hn : 1 ≤ n) (hD : 0 ≤ D)
    (hlog : ∀ x : ℝ, 1 ≤ x → (1 + Real.log x) ^ p ≤ D * x ^ ((1 : ℝ) / 4))
    (hR : (M : ℝ) + 3 ≤ R) (I : Finset ℕ)
    (hI : ∀ k ∈ I, (k : ℝ) ≤ n - 2 ∧ R - 1 ≤ min (k : ℝ) (n - k)) :
    ∑ k ∈ I, (1 + Real.log (1 + min (k : ℝ) (n - k))) ^ p /
        ((1 + (k : ℝ)) ^ ((3 : ℝ) / 2) * (1 + n - k) ^ ((3 : ℝ) / 2)) ≤
      D * (2 : ℝ) ^ ((3 : ℝ) / 2) * n ^ (-(3 : ℝ) / 2) *
        (2 * ∑' i : ℕ, ((1 + ((i + M : ℕ) : ℝ)) ^ ((5 : ℝ) / 4))⁻¹) := by
  set f : ℕ → ℝ := fun i => ((1 + (i : ℝ)) ^ ((5 : ℝ) / 4))⁻¹ with hf
  have hf0 : ∀ i, 0 ≤ f i := fun i => by positivity
  have hfs : Summable f := by
    have h := (summable_nat_add_iff 1).2
      (Real.summable_nat_rpow_inv.2 (show (1 : ℝ) < 5 / 4 by norm_num))
    refine h.congr fun i => ?_
    simp only [hf, Nat.cast_add, Nat.cast_one, add_comm]
  have hn0 : 0 < n := by linarith
  set A : ℝ := D * (2 : ℝ) ^ ((3 : ℝ) / 2) * n ^ (-(3 : ℝ) / 2) with hA
  have hA0 : 0 ≤ A := by
    have : (0 : ℝ) ≤ n ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg hn0.le _
    positivity
  have hterm : ∀ k ∈ I, (1 + Real.log (1 + min (k : ℝ) (n - k))) ^ p /
      ((1 + (k : ℝ)) ^ ((3 : ℝ) / 2) * (1 + n - k) ^ ((3 : ℝ) / 2))
      ≤ A * (f k + f (⌊n⌋₊ - k)) := by
    intro k hk
    obtain ⟨hk2, hkR⟩ := hI k hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    set m : ℝ := min (k : ℝ) (n - k) with hm
    have hm0 : 0 ≤ m := le_min hk0 (by linarith)
    set x : ℝ := 1 + m with hx
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have hprod : x * (n / 2) ≤ (1 + (k : ℝ)) * (1 + n - k) := by
      rcases le_total (k : ℝ) (n - k) with h | h
      · rw [hx, hm, min_eq_left h]
        exact mul_le_mul le_rfl (by linarith) (by linarith) (by linarith)
      · rw [hx, hm, min_eq_right h, mul_comm (1 + (k : ℝ))]
        exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have hden : x ^ ((3 : ℝ) / 2) * (n / 2) ^ ((3 : ℝ) / 2)
        ≤ (1 + (k : ℝ)) ^ ((3 : ℝ) / 2) * (1 + n - k) ^ ((3 : ℝ) / 2) := by
      rw [← Real.mul_rpow hx0.le (by linarith), ← Real.mul_rpow (by linarith) (by linarith)]
      exact Real.rpow_le_rpow (mul_nonneg hx0.le (by linarith)) hprod (by norm_num)
    have hden0 : 0 < x ^ ((3 : ℝ) / 2) * (n / 2) ^ ((3 : ℝ) / 2) :=
      mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos (by linarith) _)
    have h1 : (1 + Real.log x) ^ p /
        ((1 + (k : ℝ)) ^ ((3 : ℝ) / 2) * (1 + n - k) ^ ((3 : ℝ) / 2))
        ≤ D * x ^ ((1 : ℝ) / 4) / (x ^ ((3 : ℝ) / 2) * (n / 2) ^ ((3 : ℝ) / 2)) := by
      have h0 : 0 ≤ (1 + Real.log x) ^ p := by
        have := Real.log_nonneg hx1
        positivity
      exact div_le_div₀ (mul_nonneg hD (Real.rpow_nonneg hx0.le _)) (hlog x hx1) hden0 hden
    have h2 : D * x ^ ((1 : ℝ) / 4) / (x ^ ((3 : ℝ) / 2) * (n / 2) ^ ((3 : ℝ) / 2))
        = A * (x ^ ((5 : ℝ) / 4))⁻¹ := by
      have e1 : x ^ ((3 : ℝ) / 2) = x ^ ((1 : ℝ) / 4) * x ^ ((5 : ℝ) / 4) := by
        rw [← Real.rpow_add hx0]
        norm_num
      have e2 : n ^ (-(3 : ℝ) / 2) = (n ^ ((3 : ℝ) / 2))⁻¹ := by
        rw [neg_div, Real.rpow_neg hn0.le]
      have h14 : x ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
      have h54 : x ^ ((5 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
      have hn32 : n ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
      have h232 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      rw [hA, e1, e2, Real.div_rpow hn0.le zero_le_two]
      field_simp
    refine h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left ?_ hA0))
    have hfl : ((⌊n⌋₊ - k : ℕ) : ℝ) ≤ n - k := by
      have hkf : k ≤ ⌊n⌋₊ := Nat.le_floor (by linarith)
      rw [Nat.cast_sub hkf]
      have := Nat.floor_le hn0.le
      linarith
    have h3 : f (⌊n⌋₊ - k) ≥ ((1 + (n - k)) ^ ((5 : ℝ) / 4))⁻¹ := by
      refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) ?_
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h4 : 0 ≤ ((1 + (n - k)) ^ ((5 : ℝ) / 4))⁻¹ :=
      inv_nonneg.2 (Real.rpow_nonneg (by linarith) _)
    rcases le_total (k : ℝ) (n - k) with h | h
    · have e : (x ^ ((5 : ℝ) / 4))⁻¹ = f k := by rw [hx, hm, min_eq_left h]
      rw [e]
      exact le_add_of_nonneg_right (hf0 _)
    · have e : x = 1 + (n - k) := by rw [hx, hm, min_eq_right h]
      rw [e]
      exact le_trans h3 (le_add_of_nonneg_left (hf0 _))
  have hfirst : ∑ k ∈ I, f k ≤ ∑' i, f (i + M) := by
    refine W09_walkcut_tail hfs hf0 I (fun k => k) M (fun a _ b _ h => h) fun k hk => ?_
    have h1 := (hI k hk).2.trans (min_le_left _ _)
    have : (M : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hsecond : ∑ k ∈ I, f (⌊n⌋₊ - k) ≤ ∑' i, f (i + M) := by
    have hle : ∀ k ∈ I, k ≤ ⌊n⌋₊ := fun k hk => Nat.le_floor (by linarith [(hI k hk).1])
    refine W09_walkcut_tail hfs hf0 I (fun k => ⌊n⌋₊ - k) M (fun a ha b hb h => ?_)
      fun k hk => ?_
    · have h1 := hle a ha
      have h2 := hle b hb
      simp only at h
      omega
    · have h1 := (hI k hk).2.trans (min_le_right _ _)
      have h2 : M + k ≤ ⌊n⌋₊ := by
        refine Nat.le_floor ?_
        push_cast
        linarith
      omega
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hA0

/-- W09: eq:walkcut. -/
theorem W09_walkcut_holds (h1 : W07_walkmax) (h2 : W08_return) (h3 : P01_normalization)
    (h4 : S08_variance) : W09_walkcut := by
  intro χ hχ T L hT hL η hη
  obtain ⟨C7, c7, hc7, h7⟩ := h1 χ hχ T hT
  -- the height of the curve
  have hexp : Tendsto (fun B : ℝ => C7 * Real.exp (-c7 * B)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hc7)
    have h' := h.const_mul C7
    rw [mul_zero] at h'
    refine h'.congr fun B => ?_
    simp only [Function.comp_apply, id, neg_mul]
  obtain ⟨B, hBη, hB⟩ := ((hexp.eventually_le_const (half_pos hη)).and
    (eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨⟨C8, p, h8⟩, h8b⟩ := h2 χ hχ B L hB hL
  set C : ℝ := max C8 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  obtain ⟨D, hD0, hlog⟩ := W09_walkcut_log p
  set K : ℝ := (T + 1) * (Real.exp (-2 * cstar χ) + 1) * Real.exp (2 * L) * C * D *
    (2 : ℝ) ^ ((3 : ℝ) / 2) * 2 with hK
  have hK0 : 0 ≤ K := by positivity
  -- how far from the ends
  have htail : Tendsto (fun M : ℕ => K * ∑' i : ℕ, ((1 + ((i + M : ℕ) : ℝ)) ^ ((5 : ℝ) / 4))⁻¹)
      atTop (𝓝 0) := by
    have h := (tendsto_sum_nat_add fun i : ℕ => ((1 + (i : ℝ)) ^ ((5 : ℝ) / 4))⁻¹).const_mul K
    rwa [mul_zero] at h
  obtain ⟨M, hM⟩ := (htail.eventually_le_const (half_pos hη)).exists
  refine ⟨B + 1 + 4 * Real.log ((M : ℝ) + 5), fun b hb => ?_⟩
  have hV : Tendsto (Vsc χ) atTop atTop := (h4 χ hχ).2.2.2.1
  have hP01 := (h3 χ hχ).eventually_le_const
    (show Real.exp (-2 * cstar χ) < Real.exp (-2 * cstar χ) + 1 by linarith)
  filter_upwards [h7, h8, hP01, hV.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)]
    with N hN7 hN8 hNP hn1 hN1
  intro Ω _ P _ h Fl hI x0
  dsimp only
  set n : ℝ := Vsc χ N with hn
  set a : ℝ := slope n with ha
  set J : ℕ := ⌊T * N ^ 2⌋₊ with hJ
  have hn0 : 0 < n := by linarith
  have han : a * n = mlat n := by
    rw [ha]
    unfold slope
    field_simp
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have ha0 : 0 ≤ a := by
    have : 0 ≤ mlat n := by
      have := Real.log_le_sub_one_of_pos hn0
      unfold mlat
      linarith
    exact div_nonneg this hn0.le
  have ha2 : a ≤ 2 := by
    refine (div_le_iff₀ hn0).2 ?_
    unfold mlat
    linarith
  have hb0 : (0 : ℝ) ≤ Real.log ((M : ℝ) + 5) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
  have hBb : B < b := by linarith
  set R : ℝ := Real.exp ((b - B) / 4) - 1 with hR
  have hRM : (M : ℝ) + 3 ≤ R := by
    have h5 : (M : ℝ) + 5 ≤ Real.exp ((b - B) / 4) := by
      have h6 : Real.log ((M : ℝ) + 5) ≤ (b - B) / 4 := by linarith
      have h7' := Real.exp_le_exp.2 h6
      rwa [Real.exp_log (by positivity)] at h7'
    rw [hR]
    linarith
  have hR3 : 3 ≤ R := by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  set I : Finset ℕ := (Finset.range ⌊n⌋₊).filter
    (fun k => 1 ≤ k ∧ (k : ℝ) ≤ n - 2 ∧ R - 1 ≤ min (k : ℝ) (n - k)) with hIdef
  set E : Z4 → ℕ → Set Ω := fun x k => {ω |
    (∀ s ∈ Set.Icc 0 n, h s x ω - a * s ≤ curve n B s) ∧ -L ≤ h n x ω - a * n ∧
    ∃ s ∈ Set.Icc (k : ℝ) (k + 1), b < h s x ω - a * s} with hE
  set F : Z4 → Set Ω := fun x => ⋃ k ∈ I, E x k with hF
  -- one site and one interval
  set c0 : ℝ := Real.exp (-a ^ 2 * n / 2) * Real.exp (2 * L) with hc0
  have hc00 : 0 ≤ c0 := by positivity
  have hone : ∀ x : Z4, ∀ k ∈ I, P (E x k) ≤ ENNReal.ofReal (c0 *
      (C * ((1 + Real.log (1 + min (k : ℝ) (n - k))) ^ p /
        ((1 + (k : ℝ)) ^ ((3 : ℝ) / 2) * (1 + n - k) ^ ((3 : ℝ) / 2))))) := by
    intro x k hk
    obtain ⟨-, hk1, hk2, -⟩ := Finset.mem_filter.1 hk
    have h9 := hN8 Ω P h Fl hI x b hBb k hk1 hk2
    set g : Ω → ℝ≥0∞ := fun ω =>
      ENNReal.ofReal (Real.exp (a * h n x ω - a ^ 2 * n / 2)) with hg
    have hgm : Measurable g :=
      (((hI.measurable_h n x).const_mul a).sub_const _).exp.ennreal_ofReal
    have hle : P (E x k) ≤ ENNReal.ofReal c0 * ∫⁻ ω in E x k, g ω ∂P := by
      rw [← lintegral_const_mul _ hgm, ← setLIntegral_one (μ := P) (E x k)]
      refine setLIntegral_mono (hgm.const_mul _) fun ω hω => ?_
      have hlow : -L ≤ h n x ω - a * n := hω.2.1
      rw [hg, ← ENNReal.ofReal_mul hc00, ENNReal.one_le_ofReal, hc0, ← Real.exp_add,
        ← Real.exp_add]
      refine Real.one_le_exp ?_
      have h10 : 0 ≤ a * (h n x ω - a * n + L) := mul_nonneg ha0 (by linarith)
      have h11 : a * L ≤ 2 * L := mul_le_mul_of_nonneg_right ha2 hL
      have e : -a ^ 2 * n / 2 + 2 * L + (a * h n x ω - a ^ 2 * n / 2)
          = a * (h n x ω - a * n + L) + (2 * L - a * L) := by ring
      linarith
    refine hle.trans ?_
    rw [ENNReal.ofReal_mul hc00]
    refine mul_le_mul_right (h9.trans (ENNReal.ofReal_le_ofReal ?_)) _
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg (pow_nonneg ?_ _) ?_)
    · have : 0 ≤ min (k : ℝ) (n - k) :=
        le_min (Nat.cast_nonneg k) (by linarith)
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + min (k : ℝ) (n - k) by linarith)
      linarith
    · exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (by linarith) _)
  -- one site
  set S : ℝ := ∑' i : ℕ, ((1 + ((i + M : ℕ) : ℝ)) ^ ((5 : ℝ) / 4))⁻¹ with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun i => by positivity
  set π : ℝ := c0 * C * (D * (2 : ℝ) ^ ((3 : ℝ) / 2) * n ^ (-(3 : ℝ) / 2) * (2 * S)) with hπ
  have hsite : ∀ x, P (F x) ≤ ENNReal.ofReal π := by
    intro x
    have hmin : ∀ k ∈ I, 0 ≤ (1 + Real.log (1 + min (k : ℝ) (n - k))) ^ p /
        ((1 + (k : ℝ)) ^ ((3 : ℝ) / 2) * (1 + n - k) ^ ((3 : ℝ) / 2)) := by
      intro k hk
      obtain ⟨-, -, hk2, -⟩ := Finset.mem_filter.1 hk
      have : 0 ≤ min (k : ℝ) (n - k) := le_min (Nat.cast_nonneg k) (by linarith)
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + min (k : ℝ) (n - k) by linarith)
      exact div_nonneg (pow_nonneg (by linarith) _) (mul_nonneg
        (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by linarith) _))
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (hone x)).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun k hk => mul_nonneg hc00 (mul_nonneg hC0 (hmin k hk))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, hπ, mul_assoc c0]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC0) hc00
    exact W09_walkcut_sum hn1 hD0 hlog hRM I fun k hk => (Finset.mem_filter.1 hk).2.2
  -- the event
  set Ecur : Set ((ℕ → Z4) × Ω) := {q | ∃ i ≤ J, ∃ s ∈ Set.Icc 0 n,
    curve n B s < h s (q.1 i) q.2 - a * s} with hEcur
  have hsub : {q : (ℕ → Z4) × Ω | ∃ i ≤ J, mlat n - L ≤ h n (q.1 i) q.2 ∧
      ¬ Below n b h q.2 (q.1 i)} ⊆ Ecur ∪ {q | ∃ i ≤ J, q.2 ∈ F (q.1 i)} := by
    rintro q ⟨i, hi, hend, hnot⟩
    by_cases hcur : q ∈ Ecur
    · exact Or.inl hcur
    refine Or.inr ⟨i, hi, ?_⟩
    set x : Z4 := q.1 i with hx
    have hbelow : ∀ s ∈ Set.Icc 0 n, h s x q.2 - a * s ≤ curve n B s := by
      intro s hs
      refine not_lt.1 fun hlt => hcur ⟨i, hi, s, hs, hlt⟩
    obtain ⟨s, hs, hbs⟩ : ∃ s ∈ Set.Icc 0 n, b < h s x q.2 - a * s := by
      unfold Below at hnot
      push Not at hnot
      exact hnot
    have hfar : R ≤ min s (n - s) := h8b n b hBb s hs (hbs.trans_le (hbelow s hs))
    have hRs : R ≤ s := hfar.trans (min_le_left _ _)
    have hRn : R ≤ n - s := hfar.trans (min_le_right _ _)
    set k : ℕ := ⌊s⌋₊ with hk
    have hks : (k : ℝ) ≤ s := Nat.floor_le hs.1
    have hsk : s < (k : ℝ) + 1 := Nat.lt_floor_add_one s
    have hk2 : (k : ℝ) ≤ n - 2 := by linarith
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) ≤ k := by linarith
      exact_mod_cast this
    have hkI : k ∈ I := by
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hk1, hk2, le_min (by linarith)
        (by linarith)⟩
      have : k + 1 ≤ ⌊n⌋₊ := by
        refine Nat.le_floor ?_
        push_cast
        linarith
      omega
    refine Set.mem_biUnion hkI ⟨hbelow, ?_, s, ⟨hks, hsk.le⟩, hbs⟩
    rw [han]
    linarith
  have hfirst : jointLaw x0 P Ecur ≤ ENNReal.ofReal (η / 2) :=
    (hN7 Ω P h Fl hI x0 B hB).1.trans (ENNReal.ofReal_le_ofReal hBη)
  have hsecond : jointLaw x0 P {q | ∃ i ≤ J, q.2 ∈ F (q.1 i)} ≤ ENNReal.ofReal (η / 2) := by
    refine (W09_walkcut_sites P x0 J F _ hsite).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hM)
    have hJN : ((J + 1 : ℕ) : ℝ) ≤ (T + 1) * N ^ 2 := by
      have h12 : (J : ℝ) ≤ T * N ^ 2 := Nat.floor_le (by positivity)
      have h13 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN1
      push_cast
      linarith
    have hπ0 : 0 ≤ π := by
      have : (0 : ℝ) ≤ n ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg hn0.le _
      positivity
    refine (mul_le_mul_of_nonneg_right hJN hπ0).trans ?_
    have e : (T + 1) * N ^ 2 * π =
        (N ^ 2 * Real.exp (-a ^ 2 * n / 2) * n ^ (-(3 : ℝ) / 2)) *
          ((T + 1) * Real.exp (2 * L) * C * D * (2 : ℝ) ^ ((3 : ℝ) / 2) * 2 * S) := by
      rw [hπ, hc0]
      ring
    have e' : K * S = (Real.exp (-2 * cstar χ) + 1) *
        ((T + 1) * Real.exp (2 * L) * C * D * (2 : ℝ) ^ ((3 : ℝ) / 2) * 2 * S) := by
      rw [hK]
      ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_right hNP (by positivity)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hfirst hsecond).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]

end D4
