-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
P06 (eq:meso, both parts, and the whole lattice with a Gaussian factor,
l.405-412, l.460-470).  Sites are grouped in shells of unit width in
`l = V(|y|/R)`; a shell has `O(e^{4l})` sites and P05 bounds each of them.  The
site `0` is covered by the one-point bound, and beyond `R N` the two events are
independent.  S08 gives `V(t) = log t + O(1)`.
-/
import D4.Pieces.Scales

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type} [MeasurableSpace Ω]

private theorem P06_meso_coord (y : Z4) (i : Fin 4) : |((y i : ℤ) : ℝ)| ≤ ‖toE y‖ := by
  have h := PiLp.norm_apply_le (toE y) i
  simpa [toE, Real.norm_eq_abs] using h

private theorem P06_meso_normsq (y : Z4) : ‖toE y‖ ^ 2 = ∑ i : Fin 4, ((y i : ℤ) : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [toE, Real.norm_eq_abs, sq_abs]

/-- The box that holds the ball of radius `ρ`. -/
private noncomputable def P06_meso_box (ρ : ℝ) : Finset Z4 :=
  Fintype.piFinset fun _ => Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊

private theorem P06_meso_mem_box {ρ : ℝ} {y : Z4} (hy : ‖toE y‖ ≤ ρ) : y ∈ P06_meso_box ρ := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h1 : (((y i).natAbs : ℕ) : ℝ) ≤ ρ := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact (P06_meso_coord y i).trans hy
  have h2 : (y i).natAbs ≤ ⌊ρ⌋₊ := Nat.le_floor h1
  omega

private theorem P06_meso_card_box {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((P06_meso_box ρ).card : ℝ) ≤ (2 * ρ + 1) ^ 4 := by
  have h : (P06_meso_box ρ).card = (2 * ⌊ρ⌋₊ + 1) ^ 4 := by
    rw [P06_meso_box, Fintype.card_piFinset]
    have h1 : (Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊).card = 2 * ⌊ρ⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.prod_const, h1, Finset.card_univ, Fintype.card_fin]
  rw [h]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le hρ]) 4

/-- The events at sites further apart than the range are independent. -/
private theorem P06_meso_indep (χ : 𝓢(ℝ, ℝ)) (R N b L : ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ)
    (H : IsLatticeInput χ N P h Fl)
    (hR : ∀ t : ℝ, 0 < t → ∀ x : Z4, R * t < ‖toE x‖ → Klat χ t x = 0)
    (hR0 : 0 ≤ R) (hτ : ∀ s : ℝ, 0 ≤ s → 0 ≤ tau χ s) (hn : 0 ≤ Vsc χ N)
    (y : Z4) (hy : R * N < ‖toE y‖) :
    (P {ω | Ev (Vsc χ N) b L h ω 0 ∧ Ev (Vsc χ N) b L h ω y}).toReal =
      (P {ω | Ev (Vsc χ N) b L h ω 0}).toReal * (P {ω | Ev (Vsc χ N) b L h ω y}).toReal := by
  set n := Vsc χ N with hndef
  set c : ℝ → ℝ := fun s => max 0 (min s n) with hc
  have hcI : ∀ s, c s ∈ Set.Icc 0 n := fun s => ⟨le_max_left _ _, max_le hn (min_le_right _ _)⟩
  have hcov : ∀ s s' : ℝ, covariance (h s 0) (h s' y) P = 0 := by
    intro s s'
    have hgl : ∀ (t : ℝ) (x : Z4), ∫ ω, h t x ω ∂P = 0 := H.centred_h
    have hmul : covariance (h s 0) (h s' y) P = ∫ ω, h s 0 ω * h s' y ω ∂P := by
      rw [covariance]
      simp [hgl]
    have hcl : (fun ω => h s 0 ω * h s' y ω) = fun ω => h (c s) 0 ω * h (c s') y ω := by
      funext ω
      rw [H.clamp s 0 ω, H.clamp s' y ω]
    rw [hmul, hcl, H.cov_h (c s) (hcI s) (c s') (hcI s') 0 y, covH]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    have h0 : 0 ≤ tau χ (n - min (c s) (c s')) :=
      hτ _ (by linarith [min_le_left (c s) (c s'), (hcI s).2])
    have ht0 : 0 < t := lt_of_le_of_lt h0 ht.1
    have hnorm : ‖toE (0 - y)‖ = ‖toE y‖ := by
      have : toE (0 - y) = -toE y := by
        ext i
        simp [toE]
      rw [this, norm_neg]
    rw [hR t ht0 (0 - y) (by
      rw [hnorm]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht.2 hR0) hy), zero_div]
  have hjoint : IsGaussianProcess (Sum.elim (fun s => h s 0) (fun s => h s y)) P := by
    classical
    refine H.gaussian.of_isGaussianProcess fun s => ?_
    rcases s with s | s
    · exact ⟨{Sum.inl (s, 0)}, ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : ({Sum.inl (s, (0 : Z4))} : Finset (ℝ × Z4 ⊕ Z4)) => ℝ)
        ⟨Sum.inl (s, 0), by simp⟩, fun ω => by simp [Finset.restrict]⟩
    · exact ⟨{Sum.inl (s, y)}, ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : ({Sum.inl (s, y)} : Finset (ℝ × Z4 ⊕ Z4)) => ℝ)
        ⟨Sum.inl (s, y), by simp⟩, fun ω => by simp [Finset.restrict]⟩
  have hind := hjoint.indepFun_of_covariance_eq_zero
    (fun s => (H.measurable_h s 0).aemeasurable) (fun s => (H.measurable_h s y).aemeasurable) hcov
  set E : Set (ℝ → ℝ) := {f | (∀ q : ℚ, f (c q) - slope n * c q ≤ b) ∧ mlat n - L ≤ f n} with hE
  have hEm : MeasurableSet E := by
    have h1 : E = (⋂ q : ℚ, {f : ℝ → ℝ | f (c q) - slope n * c q ≤ b}) ∩
        {f : ℝ → ℝ | mlat n - L ≤ f n} := by
      ext f
      simp [hE]
    rw [h1]
    exact (MeasurableSet.iInter fun q =>
      measurableSet_le ((measurable_pi_apply _).sub_const _) measurable_const).inter
      (measurableSet_le measurable_const (measurable_pi_apply _))
  have hiff : ∀ (x : Z4) (ω : Ω), Ev n b L h ω x ↔ (fun s => h s x ω) ∈ E := by
    intro x ω
    unfold Ev Below
    refine and_congr ⟨fun hb q => hb (c q) (hcI q), fun hb s hs => ?_⟩ Iff.rfl
    have hcont : Continuous fun t : ℝ => h (c t) x ω - slope n * c t := by
      have hcc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
      exact ((H.continuous x ω).comp hcc).sub (continuous_const.mul hcc)
    have hcl : IsClosed {t : ℝ | h (c t) x ω - slope n * c t ≤ b} :=
      isClosed_le hcont continuous_const
    have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ {t : ℝ | h (c t) x ω - slope n * c t ≤ b} := by
      rintro _ ⟨q, rfl⟩
      exact hb q
    have hs' : s ∈ {t : ℝ | h (c t) x ω - slope n * c t ≤ b} :=
      (hcl.closure_subset_iff.2 hsub) (Rat.denseRange_cast s)
    have hcs : c s = s := by
      simp only [hc]
      rw [min_eq_left hs.2, max_eq_right hs.1]
    simpa only [Set.mem_ofPred_eq, hcs] using hs'
  have h0 : {ω | Ev n b L h ω 0} = (fun ω s => h s 0 ω) ⁻¹' E := by
    ext ω; exact hiff 0 ω
  have hy' : {ω | Ev n b L h ω y} = (fun ω s => h s y ω) ⁻¹' E := by
    ext ω; exact hiff y ω
  have hboth : {ω | Ev n b L h ω 0 ∧ Ev n b L h ω y} =
      (fun ω s => h s 0 ω) ⁻¹' E ∩ (fun ω s => h s y ω) ⁻¹' E := by
    rw [← h0, ← hy']
    rfl
  rw [hboth, h0, hy', hind.measure_inter_preimage_eq_mul _ _ hEm hEm, ENNReal.toReal_mul]

/-- The shell bound (l.466-468). -/
private theorem P06_meso_term (n l : ℝ) (j J : ℕ) (hn : 1 ≤ n) (hl0 : 0 ≤ l) (hl : l ≤ n)
    (hj : (j : ℝ) ≤ l) (hj' : l < j + 1) (hJ : (J : ℝ) ≤ n) (hjJ : j ≤ J) :
    n ^ ((3 : ℝ) / 2) * Real.exp (3 / 2 * (l / n * Real.log n)) *
        (1 + (n - l)) ^ (-(3 : ℝ) / 2) * (1 + l) ^ (-(3 : ℝ)) ≤
      32 * ((1 + ((J - j : ℕ) : ℝ)) ^ (-(3 : ℝ) / 2) + (1 + (j : ℝ)) ^ (-(3 : ℝ) / 2)) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hln : 0 ≤ Real.log n := Real.log_nonneg hn
  have hk0 : 0 < 1 + (n - l) := by linarith
  have hl1 : 0 < 1 + l := by linarith
  have h2 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := 2) (y := 3 / 2) (z := 2) one_le_two
      (by norm_num)
    refine h.trans (le_of_eq ?_)
    rw [Real.rpow_two]; norm_num
  set A := (1 + ((J - j : ℕ) : ℝ)) ^ (-(3 : ℝ) / 2) with hA
  set B := (1 + (j : ℝ)) ^ (-(3 : ℝ) / 2) with hB
  have hA0 : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  have hB0 : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  rcases le_total l (n / 2) with h | h
  · have hbern : (1 + n) ^ (l / n) ≤ 1 + l := by
      have h1 := rpow_one_add_le_one_add_mul_self (s := n) (p := l / n) (by linarith)
        (by positivity) ((div_le_one hn0).2 hl)
      rwa [div_mul_cancel₀ _ hn0.ne'] at h1
    have hlog : l / n * Real.log n ≤ Real.log (1 + l) := by
      have h1 := Real.log_le_log (by positivity) hbern
      rw [Real.log_rpow (by linarith)] at h1
      exact (mul_le_mul_of_nonneg_left (Real.log_le_log hn0 (by linarith)) (by positivity)).trans h1
    have he : Real.exp (3 / 2 * (l / n * Real.log n)) ≤ (1 + l) ^ ((3 : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos hl1]
      refine Real.exp_le_exp.2 ?_
      linarith
    have hk : n ^ ((3 : ℝ) / 2) * (1 + (n - l)) ^ (-(3 : ℝ) / 2) ≤ 4 := by
      have h1 : (1 + (n - l)) ^ (-(3 : ℝ) / 2) ≤ (n / 2) ^ (-(3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_trans (le_of_eq ?_) h2)
      rw [Real.div_rpow hn0.le zero_le_two, show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring,
        Real.rpow_neg hn0.le, Real.rpow_neg zero_le_two]
      field_simp
    have hll : (1 + l) ^ ((3 : ℝ) / 2) * (1 + l) ^ (-(3 : ℝ)) ≤ B := by
      rw [← Real.rpow_add hl1, show (3 : ℝ) / 2 + -3 = -(3 : ℝ) / 2 by ring]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    calc n ^ ((3 : ℝ) / 2) * Real.exp (3 / 2 * (l / n * Real.log n)) *
          (1 + (n - l)) ^ (-(3 : ℝ) / 2) * (1 + l) ^ (-(3 : ℝ))
        = (n ^ ((3 : ℝ) / 2) * (1 + (n - l)) ^ (-(3 : ℝ) / 2)) *
            (Real.exp (3 / 2 * (l / n * Real.log n)) * (1 + l) ^ (-(3 : ℝ))) := by ring
      _ ≤ 4 * B := mul_le_mul hk ((mul_le_mul_of_nonneg_right he
            (Real.rpow_nonneg hl1.le _)).trans hll)
            (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hl1.le _)) (by norm_num)
      _ ≤ 32 * (A + B) := by linarith
  · have he : Real.exp (3 / 2 * (l / n * Real.log n)) ≤ n ^ ((3 : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos hn0]
      refine Real.exp_le_exp.2 ?_
      have : l / n * Real.log n ≤ Real.log n := mul_le_of_le_one_left hln ((div_le_one hn0).2 hl)
      linarith
    have h3 : n ^ ((3 : ℝ) / 2) * Real.exp (3 / 2 * (l / n * Real.log n)) *
        (1 + l) ^ (-(3 : ℝ)) ≤ 8 := by
      have h1 : (1 + l) ^ (-(3 : ℝ)) ≤ (n / 2) ^ (-(3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) h1
        (Real.rpow_nonneg hl1.le _) (by positivity)).trans (le_of_eq ?_)
      rw [← Real.rpow_add hn0, show (3 : ℝ) / 2 + 3 / 2 = 3 by norm_num,
        Real.div_rpow hn0.le zero_le_two, Real.rpow_neg hn0.le, Real.rpow_neg zero_le_two,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      field_simp
      norm_num
    have h4 : (1 + (n - l)) ^ (-(3 : ℝ) / 2) ≤ 4 * A := by
      have hJj : 1 + ((J - j : ℕ) : ℝ) ≤ 2 * (1 + (n - l)) := by
        rw [Nat.cast_sub hjJ]
        linarith
      have h1 : (2 * (1 + (n - l))) ^ (-(3 : ℝ) / 2) ≤ A :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hJj (by norm_num)
      rw [Real.mul_rpow zero_le_two hk0.le] at h1
      have h5 : (2 : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add two_pos, show (3 : ℝ) / 2 + -(3 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
      have h6 := mul_le_mul h2 h1 (by positivity) (by norm_num : (0 : ℝ) ≤ 4)
      rwa [← mul_assoc, h5, one_mul] at h6
    calc n ^ ((3 : ℝ) / 2) * Real.exp (3 / 2 * (l / n * Real.log n)) *
          (1 + (n - l)) ^ (-(3 : ℝ) / 2) * (1 + l) ^ (-(3 : ℝ))
        = (n ^ ((3 : ℝ) / 2) * Real.exp (3 / 2 * (l / n * Real.log n)) * (1 + l) ^ (-(3 : ℝ))) *
            (1 + (n - l)) ^ (-(3 : ℝ) / 2) := by ring
      _ ≤ 8 * (4 * A) := mul_le_mul h3 h4 (Real.rpow_nonneg hk0.le _) (by norm_num)
      _ ≤ 32 * (A + B) := by linarith

/-- A finite sum over indices `≥ m` is at most the tail of the series. -/
private theorem P06_meso_tail (f : ℕ → ℝ) (hf : Summable f) (hf0 : ∀ i, 0 ≤ f i) (m : ℕ)
    (T : Finset ℕ) (g : ℕ → ℕ) (hg : Set.InjOn g T) (hm : ∀ i ∈ T, m ≤ g i) :
    ∑ i ∈ T, f (g i) ≤ ∑' i : ℕ, f (i + m) := by
  have hinj : Set.InjOn (fun i => g i - m) T := by
    intro a ha c hc hac
    have h1 := hm a ha
    have h2 := hm c hc
    exact hg ha hc (by simp only at hac; omega)
  have h : ∑ i ∈ T, f (g i) = ∑ k ∈ T.image (fun i => g i - m), f (k + m) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.sub_add_cancel (hm i hi)]
  rw [h]
  exact ((summable_nat_add_iff m).2 hf).sum_le_tsum _ fun i _ => hf0 _

/-- The one dimensional sum behind the lattice sum. -/
private theorem P06_meso_line (α : ℝ) (hα : 0 < α) (N : ℝ) (hN : 1 ≤ N) (M : ℕ) :
    ∑ z ∈ Finset.Icc (-(M : ℤ)) M,
        (1 + |(z : ℝ)|) ^ (-(1 : ℝ) / 2) * Real.exp (-α * (z : ℝ) ^ 2 / N ^ 2) ≤
      (9 + 2 * (1 + α⁻¹)) * N ^ ((1 : ℝ) / 2) := by
  have hN0 : (0 : ℝ) < N := by linarith
  set g : ℤ → ℝ := fun z =>
    (1 + |(z : ℝ)|) ^ (-(1 : ℝ) / 2) * Real.exp (-α * (z : ℝ) ^ 2 / N ^ 2) with hg
  have hg0 : ∀ z, 0 ≤ g z := fun z =>
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have heven : ∀ z, g (-z) = g z := by
    intro z
    simp [hg]
  have hsplit : ∀ K : ℕ, ∑ z ∈ Finset.Icc (-(K : ℤ)) K, g z =
      g 0 + 2 * ∑ m ∈ Finset.range K, g ((m : ℤ) + 1) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have h1 : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
          insert (-((K : ℤ) + 1)) (insert ((K : ℤ) + 1) (Finset.Icc (-(K : ℤ)) K)) := by
        ext z
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Finset.sum_range_succ,
        heven]
      ring
  set s := N ^ ((1 : ℝ) / 2) with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow hN (by norm_num)
  have hss : s * s = N := by
    rw [hs, ← Real.rpow_add hN0]
    norm_num
  have hsq : s = Real.sqrt N := by rw [hs, Real.sqrt_eq_rpow]
  have hsmall : ∀ K : ℕ, ∑ m ∈ Finset.range K, ((m : ℝ) + 2) ^ (-(1 : ℝ) / 2) ≤
      2 * Real.sqrt ((K : ℝ) + 1) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have h1 : ((K : ℝ) + 2) ^ (-(1 : ℝ) / 2) = (Real.sqrt ((K : ℝ) + 2))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
        congr 1; ring
      have h2 : (Real.sqrt ((K : ℝ) + 2))⁻¹ ≤
          2 * Real.sqrt ((K : ℝ) + 2) - 2 * Real.sqrt ((K : ℝ) + 1) := by
        have ha : 0 < Real.sqrt ((K : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
        have hb : 0 ≤ Real.sqrt ((K : ℝ) + 1) := Real.sqrt_nonneg _
        rw [inv_le_iff_one_le_mul₀ ha]
        have e1 := Real.mul_self_sqrt (show (0 : ℝ) ≤ (K : ℝ) + 2 by positivity)
        have e2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ (K : ℝ) + 1 by positivity)
        nlinarith [sq_nonneg (Real.sqrt ((K : ℝ) + 2) - Real.sqrt ((K : ℝ) + 1))]
      have h3 : ((K + 1 : ℕ) : ℝ) + 1 = (K : ℝ) + 2 := by push_cast; ring
      rw [h1, h3]
      linarith
  set K0 := ⌊N⌋₊ with hK0
  set x := α / N with hx
  have hx0 : 0 < x := div_pos hα hN0
  have hr : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeo : ∑ m ∈ Finset.range M, Real.exp (-x) ^ m ≤ (1 + α⁻¹) * N := by
    have h1 : ∑ m ∈ Finset.range M, Real.exp (-x) ^ m ≤ (1 - Real.exp (-x))⁻¹ := by
      rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le hr]
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le hr).sum_le_tsum _
        fun i _ => pow_nonneg (Real.exp_pos _).le _
    have h2 : x / (1 + x) ≤ 1 - Real.exp (-x) := by
      have h3 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])
      have h4 : x / (1 + x) = 1 - (1 + x)⁻¹ := by
        field_simp
        ring
      linarith
    have h5 : (1 - Real.exp (-x))⁻¹ ≤ (x / (1 + x))⁻¹ := inv_anti₀ (by positivity) h2
    have h6 : (x / (1 + x))⁻¹ = 1 + α⁻¹ * N := by
      rw [hx]
      field_simp
      ring
    have h7 : 1 + α⁻¹ * N ≤ (1 + α⁻¹) * N := by nlinarith [inv_pos.2 hα]
    linarith
  have hterm : ∀ m : ℕ, g ((m : ℤ) + 1) ≤
      (if m < K0 then ((m : ℝ) + 2) ^ (-(1 : ℝ) / 2) else 0) + s⁻¹ * Real.exp (-x) ^ m := by
    intro m
    have hm : |(((m : ℤ) + 1 : ℤ) : ℝ)| = (m : ℝ) + 1 := by
      push_cast
      exact abs_of_nonneg (by positivity)
    have he : (((m : ℤ) + 1 : ℤ) : ℝ) ^ 2 = ((m : ℝ) + 1) ^ 2 := by push_cast; ring
    have hgm : g ((m : ℤ) + 1) = ((m : ℝ) + 2) ^ (-(1 : ℝ) / 2) *
        Real.exp (-α * ((m : ℝ) + 1) ^ 2 / N ^ 2) := by
      simp only [hg]
      rw [hm, he, show 1 + ((m : ℝ) + 1) = (m : ℝ) + 2 by ring]
    have hle1 : Real.exp (-α * ((m : ℝ) + 1) ^ 2 / N ^ 2) ≤ 1 := by
      refine Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _))
      have := mul_nonneg hα.le (sq_nonneg ((m : ℝ) + 1))
      linarith
    have hpos : 0 ≤ s⁻¹ * Real.exp (-x) ^ m :=
      mul_nonneg (inv_nonneg.2 (by positivity)) (pow_nonneg (Real.exp_pos _).le _)
    rw [hgm]
    split_ifs with h
    · have := mul_le_of_le_one_right (Real.rpow_nonneg (show (0 : ℝ) ≤ (m : ℝ) + 2 by positivity)
        (-(1 : ℝ) / 2)) hle1
      linarith
    · have hNm : N ≤ (m : ℝ) + 1 := by
        have h1 : N < (K0 : ℝ) + 1 := Nat.lt_floor_add_one N
        have h2 : (K0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast not_lt.1 h
        linarith
      have h3 : ((m : ℝ) + 2) ^ (-(1 : ℝ) / 2) ≤ s⁻¹ := by
        rw [hs, ← Real.rpow_neg hN0.le, show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring]
        exact Real.rpow_le_rpow_of_nonpos hN0 (by linarith) (by norm_num)
      have h4 : Real.exp (-α * ((m : ℝ) + 1) ^ 2 / N ^ 2) ≤ Real.exp (-x) ^ m := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        have h5 : (m : ℝ) * N ≤ ((m : ℝ) + 1) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hNm (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity)
          nlinarith
        have h6 : (m : ℝ) * -x = -α * ((m : ℝ) * N) / N ^ 2 := by
          rw [hx]
          field_simp
        rw [h6]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        have := mul_le_mul_of_nonneg_left h5 hα.le
        linarith
      rw [zero_add]
      exact mul_le_mul h3 h4 (Real.exp_pos _).le (inv_nonneg.2 (by positivity))
  have hsum : ∑ m ∈ Finset.range M, g ((m : ℤ) + 1) ≤ 4 * s + (1 + α⁻¹) * s := by
    refine (Finset.sum_le_sum fun m _ => hterm m).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add ?_ ?_
    · rw [← Finset.sum_filter]
      have hsub : (Finset.range M).filter (fun m => m < K0) ⊆ Finset.range K0 := by
        intro m hm
        exact Finset.mem_range.2 (Finset.mem_filter.1 hm).2
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
        Real.rpow_nonneg (by positivity) _).trans ((hsmall K0).trans ?_)
      have h1 : Real.sqrt ((K0 : ℝ) + 1) ≤ 2 * s := by
        rw [hsq, show (2 : ℝ) * Real.sqrt N = Real.sqrt (4 * N) by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq zero_le_two]]
        refine Real.sqrt_le_sqrt ?_
        have : (K0 : ℝ) ≤ N := Nat.floor_le hN0.le
        linarith
      linarith
    · refine (mul_le_mul_of_nonneg_left hgeo (inv_nonneg.2 (by positivity))).trans (le_of_eq ?_)
      have h1 : s⁻¹ * N = s := by
        rw [← hss]
        field_simp
      rw [mul_left_comm, h1]
  have hg00 : g 0 = 1 := by simp [hg]
  rw [hsplit M, hg00]
  have hα1 : (0 : ℝ) ≤ α⁻¹ := (inv_pos.2 hα).le
  nlinarith

/-- `∑ (1+|y|)^{-2} e^{-α|y|²/N²} = O(N²)` in four dimensions. -/
private theorem P06_meso_lattice (α : ℝ) (hα : 0 < α) : ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℝ, 1 ≤ N →
    ∀ u : Finset Z4, ∑ y ∈ u,
      ((1 + ‖toE y‖) ^ 2)⁻¹ * Real.exp (-α * ‖toE y‖ ^ 2 / N ^ 2) ≤ K * N ^ 2 := by
  have hα1 : (0 : ℝ) ≤ α⁻¹ := (inv_pos.2 hα).le
  set K1 : ℝ := 9 + 2 * (1 + α⁻¹) with hK1
  have hK10 : 0 ≤ K1 := by positivity
  refine ⟨K1 ^ 4, by positivity, fun N hN u => ?_⟩
  have hN0 : (0 : ℝ) < N := by linarith
  set g : ℤ → ℝ := fun z =>
    (1 + |(z : ℝ)|) ^ (-(1 : ℝ) / 2) * Real.exp (-α * (z : ℝ) ^ 2 / N ^ 2) with hg
  have hg0 : ∀ z, 0 ≤ g z := fun z =>
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have hpt : ∀ y : Z4, ((1 + ‖toE y‖) ^ 2)⁻¹ * Real.exp (-α * ‖toE y‖ ^ 2 / N ^ 2) ≤
      ∏ i : Fin 4, g (y i) := by
    intro y
    simp only [hg]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    have h1 : ∑ i : Fin 4, -α * ((y i : ℤ) : ℝ) ^ 2 / N ^ 2 = -α * ‖toE y‖ ^ 2 / N ^ 2 := by
      rw [P06_meso_normsq, Finset.mul_sum, Finset.sum_div]
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h2 : ∏ _i : Fin 4, (1 + ‖toE y‖) ^ (-(1 : ℝ) / 2) = ((1 + ‖toE y‖) ^ 2)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast
        ((1 + ‖toE y‖) ^ (-(1 : ℝ) / 2)) 4, ← Real.rpow_mul (by positivity),
        show -(1 : ℝ) / 2 * ((4 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_natCast]
    rw [← h2]
    refine Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (by positivity) _) fun i _ => ?_
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [P06_meso_coord y i]) (by norm_num)
  set M := u.sup fun y => Finset.univ.sup fun i : Fin 4 => (y i).natAbs with hM
  have hsub : u ⊆ Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(M : ℤ)) M := by
    intro y hy
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h1 : (y i).natAbs ≤ M :=
      le_trans (Finset.le_sup (f := fun i : Fin 4 => (y i).natAbs) (Finset.mem_univ i))
        (Finset.le_sup (f := fun y : Z4 => Finset.univ.sup fun i : Fin 4 => (y i).natAbs) hy)
    omega
  refine (Finset.sum_le_sum fun y _ => hpt y).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ =>
      Finset.prod_nonneg fun i _ => hg0 _).trans ?_)
  rw [← Finset.prod_univ_sum (fun _ : Fin 4 => Finset.Icc (-(M : ℤ)) M) fun _ z => g z,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ∑ z ∈ Finset.Icc (-(M : ℤ)) M, g z ≤ K1 * N ^ ((1 : ℝ) / 2) :=
    P06_meso_line α hα N hN M
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun z _ => hg0 z) h1 4).trans (le_of_eq ?_)
  rw [mul_pow, ← Real.rpow_natCast (N ^ ((1 : ℝ) / 2)) 4, ← Real.rpow_mul hN0.le,
    show (1 : ℝ) / 2 * ((4 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem P06_meso_holds (h05 : P05_pairPoint) (h01 : P01_normalization) (h04 : P04_onePoint)
    (h02 : S02_range) (h08 : S08_variance) : P06_meso := by
  intro χ hχ b L hb hL
  obtain ⟨R, hR1, hRK, -⟩ := h02 χ hχ
  obtain ⟨hcont, hmono, hV0, htop, hint, htau, Ce, hCe⟩ := h08 χ hχ
  obtain ⟨C5', h5⟩ := h05 χ hχ b L hb hL R hR1 hRK
  obtain ⟨c4, C4', -, h4⟩ := h04 χ hχ b L hb hL
  have hR0 : 0 < R := by linarith
  set C5 := max C5' 0 with hC5
  set C4 := max C4' 0 with hC4
  set C1 := Real.exp (-2 * cstar χ) + 1 with hC1
  set c0 := |cstar χ| with hc0
  set Ce0 := max Ce 0 with hCe0
  have hC50 : 0 ≤ C5 := le_max_right _ _
  have hC40 : 0 ≤ C4 := le_max_right _ _
  have hC10 : 0 ≤ C1 := by positivity
  have hCe00 : 0 ≤ Ce0 := le_max_right _ _
  have hc00 : 0 ≤ c0 := abs_nonneg _
  -- `V` on the half line
  have hVmono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → Vsc χ s ≤ Vsc χ t := fun s t hs hst =>
    hmono.monotoneOn (Set.mem_Ici.2 hs) (Set.mem_Ici.2 (hs.trans hst)) hst
  have hVnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Vsc χ t := fun t ht => hV0 ▸ hVmono 0 t le_rfl ht
  have hVlog : ∀ t : ℝ, 1 ≤ t → |Vsc χ t - Real.log t - cstar χ| ≤ Ce0 := by
    intro t ht
    refine (hCe t ht).trans ?_
    have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht
    calc Ce / t ^ 2 ≤ Ce0 / t ^ 2 := by gcongr; exact le_max_left _ _
      _ ≤ Ce0 := div_le_self hCe00 ht2
  set M0 := max (c0 + Ce0) (Vsc χ 1) with hM0
  set K1 := R * Real.exp (1 + c0 + Ce0) with hK1
  have hK10 : 0 ≤ K1 := by positivity
  set A := Real.exp (2 * M0) * C5 * C1 * 32 with hA
  have hA0 : 0 ≤ A := by positivity
  set B := (2 * K1 + 1) ^ 4 * A with hB
  have hB0 : 0 ≤ B := by positivity
  set f : ℕ → ℝ := fun i => (1 + (i : ℝ)) ^ (-(3 : ℝ) / 2) with hf
  have hf0 : ∀ i, 0 ≤ f i := fun i => Real.rpow_nonneg (by positivity) _
  have hfs : Summable f := by
    have h := (summable_nat_add_iff 1).2
      (Real.summable_nat_rpow.2 (show -(3 : ℝ) / 2 < -1 by norm_num))
    refine h.congr fun i => ?_
    simp only [hf]
    push_cast
    rw [add_comm]
  set S := ∑' i, f i with hS
  have hS0 : 0 ≤ S := tsum_nonneg hf0
  -- the large `N`
  have hgood : ∀ᶠ N : ℝ in atTop, 1 ≤ N ∧ 1 ≤ Vsc χ N ∧
      N ^ 2 * Real.exp (-(slope (Vsc χ N)) ^ 2 * Vsc χ N / 2) * Vsc χ N ^ (-(3 : ℝ) / 2) ≤ C1 := by
    have h1 := (h01 χ hχ).eventually_le_const
      (show Real.exp (-2 * cstar χ) < C1 by rw [hC1]; linarith)
    filter_upwards [eventually_ge_atTop (1 : ℝ), htop.eventually_ge_atTop 1, h1] with N a1 a2 a3
    exact ⟨a1, a2, a3⟩
  -- the finite sums away from `0` and within the range
  have hshell : ∀ᶠ N : ℝ in atTop,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
      ∀ u : Finset Z4, (∀ y ∈ u, 0 < ‖toE y‖ ∧ ‖toE y‖ ≤ R * N) →
        ∑ y ∈ u, pairWeight χ N b L P h y ≤
          B * ∑ j ∈ u.image (fun y => ⌊Vsc χ (‖toE y‖ / R)⌋₊),
            (f (⌊Vsc χ N⌋₊ - j) + f j) := by
    filter_upwards [h5, hgood] with N hN5 hN
    obtain ⟨hN1, hn1, hNe⟩ := hN
    intro Ω _ P _ h Fl H u hu
    set n := Vsc χ N with hn
    set J := ⌊n⌋₊ with hJ
    set a := slope n with ha
    have hn0 : (0 : ℝ) < n := by linarith
    have hN0 : (0 : ℝ) < N := by linarith
    have haeq : a = 2 - 3 / 4 * Real.log n / n := by
      rw [ha, slope, mlat]
      field_simp
    have hlfacts : ∀ y ∈ u, 0 ≤ Vsc χ (‖toE y‖ / R) ∧ Vsc χ (‖toE y‖ / R) ≤ n := by
      intro y hy
      have ht0 : 0 ≤ ‖toE y‖ / R := div_nonneg (norm_nonneg _) hR0.le
      refine ⟨hVnn _ ht0, hVmono _ _ ht0 ?_⟩
      rw [div_le_iff₀ hR0, mul_comm]
      exact (hu y hy).2
    have hjJ : ∀ y ∈ u, ⌊Vsc χ (‖toE y‖ / R)⌋₊ ≤ J := fun y hy =>
      Nat.floor_mono (hlfacts y hy).2
    have hpt : ∀ y ∈ u, pairWeight χ N b L P h y ≤
        A * Real.exp (-4 * (⌊Vsc χ (‖toE y‖ / R)⌋₊ : ℝ)) *
          (f (J - ⌊Vsc χ (‖toE y‖ / R)⌋₊) + f ⌊Vsc χ (‖toE y‖ / R)⌋₊) := by
      intro y hy
      obtain ⟨hl0, hln⟩ := hlfacts y hy
      set l := Vsc χ (‖toE y‖ / R) with hl
      set j := ⌊l⌋₊ with hj
      have hjl : (j : ℝ) ≤ l := Nat.floor_le hl0
      have hjl' : l < j + 1 := Nat.lt_floor_add_one l
      have hP := hN5 Ω P h Fl H y (hu y hy).1 (hu y hy).2
      have hP' : (P {ω | Ev n b L h ω 0 ∧ Ev n b L h ω y}).toReal ≤
          C5 * Real.exp (-a ^ 2 * (n + l) / 2) *
            (1 + (n - l)) ^ (-(3 : ℝ) / 2) * (1 + l) ^ (-(3 : ℝ)) := by
        have he : 2 * n - (n - l) = n + l := by ring
        refine le_trans hP ?_
        have h1 : 0 ≤ (1 + (n - l)) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
        have h2 : 0 ≤ (1 + l) ^ (-(3 : ℝ)) := Real.rpow_nonneg (by linarith) _
        change C5' * Real.exp (-a ^ 2 * (2 * n - (n - l)) / 2) *
          (1 + (n - l)) ^ (-(3 : ℝ) / 2) * (1 + l) ^ (-(3 : ℝ)) ≤ _
        rw [he]
        gcongr
        exact le_max_left _ _
      have hdist : ((1 + ‖toE y‖) ^ 2)⁻¹ ≤ Real.exp (2 * M0) * Real.exp (-2 * l) := by
        have h1 : l ≤ Real.log (1 + ‖toE y‖) + M0 := by
          have hlog0 : 0 ≤ Real.log (1 + ‖toE y‖) :=
            Real.log_nonneg (by linarith [norm_nonneg (toE y)])
          rcases le_total 1 (‖toE y‖ / R) with ht | ht
          · have h2 := (abs_le.1 (hVlog _ ht)).2
            have h3 : Real.log (‖toE y‖ / R) ≤ Real.log (1 + ‖toE y‖) :=
              Real.log_le_log (by linarith)
                ((div_le_self (norm_nonneg _) hR1).trans (by linarith))
            have h4 : cstar χ ≤ c0 := le_abs_self _
            have h5 : c0 + Ce0 ≤ M0 := le_max_left _ _
            linarith
          · have h2 : l ≤ Vsc χ 1 := hVmono _ _ (div_nonneg (norm_nonneg _) hR0.le) ht
            have h3 : Vsc χ 1 ≤ M0 := le_max_right _ _
            linarith
        have hpos : 0 < 1 + ‖toE y‖ := by linarith [norm_nonneg (toE y)]
        have h2 : ((1 + ‖toE y‖) ^ 2)⁻¹ = Real.exp (-2 * Real.log (1 + ‖toE y‖)) := by
          rw [neg_mul, Real.exp_neg, show 2 * Real.log (1 + ‖toE y‖) =
            Real.log ((1 + ‖toE y‖) ^ 2) by rw [Real.log_pow]; norm_num,
            Real.exp_log (by positivity)]
        rw [h2, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have hNexp : N ^ 2 * Real.exp (-a ^ 2 * n / 2) ≤ C1 * n ^ ((3 : ℝ) / 2) := by
        have hp : (0 : ℝ) < n ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hn0 _
        rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hn0.le,
          ← div_eq_mul_inv, div_le_iff₀ hp] at hNe
        exact hNe
      have hquad : Real.exp (-a ^ 2 * l / 2) ≤
          Real.exp (-2 * l) * Real.exp (3 / 2 * (l / n * Real.log n)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 : -a ^ 2 * l / 2 = -2 * l + 2 * (3 / 4 * Real.log n / n) * l
            - (3 / 4 * Real.log n / n) ^ 2 * l / 2 := by rw [haeq]; ring
        have h2 : 2 * (3 / 4 * Real.log n / n) * l = 3 / 2 * (l / n * Real.log n) := by ring
        have h3 : 0 ≤ (3 / 4 * Real.log n / n) ^ 2 * l / 2 := by positivity
        linarith
      have hsplit : Real.exp (-a ^ 2 * (n + l) / 2) =
          Real.exp (-a ^ 2 * n / 2) * Real.exp (-a ^ 2 * l / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hterm := P06_meso_term n l j J hn1 hl0 hln hjl hjl' (Nat.floor_le hn0.le) (hjJ y hy)
      have he4 : Real.exp (-4 * l) ≤ Real.exp (-4 * (j : ℝ)) := Real.exp_le_exp.2 (by linarith)
      have h44 : Real.exp (-2 * l) * Real.exp (-2 * l) = Real.exp (-4 * l) := by
        rw [← Real.exp_add]; congr 1; ring
      set u1 := (1 + (n - l)) ^ (-(3 : ℝ) / 2) with hu1
      set u2 := (1 + l) ^ (-(3 : ℝ)) with hu2
      have hu10 : 0 ≤ u1 := Real.rpow_nonneg (by linarith) _
      have hu20 : 0 ≤ u2 := Real.rpow_nonneg (by linarith) _
      set w := Real.exp (3 / 2 * (l / n * Real.log n)) with hw
      have hw0 : 0 ≤ w := (Real.exp_pos _).le
      have hF0 : 0 ≤ f (J - j) + f j := add_nonneg (hf0 _) (hf0 _)
      calc pairWeight χ N b L P h y
          = ((1 + ‖toE y‖) ^ 2)⁻¹ *
              (N ^ 2 * (P {ω | Ev n b L h ω 0 ∧ Ev n b L h ω y}).toReal) := by
            rw [pairWeight, ← hn]; ring
        _ ≤ (Real.exp (2 * M0) * Real.exp (-2 * l)) *
              (N ^ 2 * (C5 * (Real.exp (-a ^ 2 * n / 2) *
                (Real.exp (-2 * l) * w)) * u1 * u2)) := by
            refine mul_le_mul hdist (mul_le_mul_of_nonneg_left (hP'.trans ?_) (sq_nonneg _))
              (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) (by positivity)
            rw [hsplit]
            gcongr
        _ = Real.exp (2 * M0) * C5 * (N ^ 2 * Real.exp (-a ^ 2 * n / 2)) *
              (Real.exp (-2 * l) * Real.exp (-2 * l)) * (w * u1 * u2) := by ring
        _ ≤ Real.exp (2 * M0) * C5 * (C1 * n ^ ((3 : ℝ) / 2)) *
              Real.exp (-4 * (j : ℝ)) * (w * u1 * u2) := by
            rw [h44]
            have h1 : 0 ≤ w * u1 * u2 := mul_nonneg (mul_nonneg hw0 hu10) hu20
            gcongr
        _ = Real.exp (2 * M0) * C5 * C1 * Real.exp (-4 * (j : ℝ)) *
              (n ^ ((3 : ℝ) / 2) * w * u1 * u2) := by ring
        _ ≤ Real.exp (2 * M0) * C5 * C1 * Real.exp (-4 * (j : ℝ)) *
              (32 * (f (J - j) + f j)) :=
            mul_le_mul_of_nonneg_left hterm (by positivity)
        _ = A * Real.exp (-4 * (j : ℝ)) * (f (J - j) + f j) := by rw [hA]; ring
    set jf : Z4 → ℕ := fun y => ⌊Vsc χ (‖toE y‖ / R)⌋₊ with hjf
    rw [← Finset.sum_fiberwise_of_maps_to (s := u) (t := u.image jf) (g := jf)
      (fun y hy => Finset.mem_image_of_mem _ hy), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hF0 : 0 ≤ f (J - j) + f j := add_nonneg (hf0 _) (hf0 _)
    have hcount : (((u.filter fun y => jf y = j).card : ℕ) : ℝ) ≤
        (2 * K1 + 1) ^ 4 * Real.exp (4 * (j : ℝ)) := by
      have hsub : (u.filter fun y => jf y = j) ⊆ P06_meso_box (K1 * Real.exp j) := by
        intro y hy
        obtain ⟨hyu, hyj⟩ := Finset.mem_filter.1 hy
        refine P06_meso_mem_box ?_
        have hlj : Vsc χ (‖toE y‖ / R) < (j : ℝ) + 1 := by
          rw [← hyj]; exact Nat.lt_floor_add_one _
        have hej : (1 : ℝ) ≤ Real.exp j := Real.one_le_exp (Nat.cast_nonneg _)
        rcases le_total 1 (‖toE y‖ / R) with ht | ht
        · have h2 := (abs_le.1 (hVlog _ ht)).1
          have h3 : cstar χ ≥ -c0 := neg_abs_le _
          have h4 : Real.log (‖toE y‖ / R) ≤ 1 + c0 + Ce0 + j := by linarith
          have h5 := (Real.log_le_iff_le_exp (by linarith)).1 h4
          rw [div_le_iff₀ hR0, Real.exp_add] at h5
          exact h5.trans (le_of_eq (by rw [hK1]; ring))
        · have h2 : ‖toE y‖ ≤ R := by
            rwa [div_le_one hR0] at ht
          have h3 : R ≤ K1 := le_mul_of_one_le_right hR0.le
            (Real.one_le_exp (by positivity))
          exact h2.trans (h3.trans (le_mul_of_one_le_right hK10 hej))
      have hej : (1 : ℝ) ≤ Real.exp j := Real.one_le_exp (Nat.cast_nonneg _)
      refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans
        ((P06_meso_card_box (mul_nonneg hK10 (Real.exp_pos _).le)).trans ?_)
      have h1 : 2 * (K1 * Real.exp j) + 1 ≤ (2 * K1 + 1) * Real.exp j := by nlinarith
      refine (pow_le_pow_left₀ (by positivity) h1 4).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
    refine (Finset.sum_le_card_nsmul _ _ (A * Real.exp (-4 * (j : ℝ)) * (f (J - j) + f j))
      fun y hy => ?_).trans ?_
    · obtain ⟨hyu, hyj⟩ := Finset.mem_filter.1 hy
      have h1 := hpt y hyu
      have h2 : ⌊Vsc χ (‖toE y‖ / R)⌋₊ = j := hyj
      rwa [h2] at h1
    · rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hcount
        (mul_nonneg (mul_nonneg hA0 (Real.exp_pos _).le) hF0)).trans (le_of_eq ?_)
      have h1 : Real.exp (4 * (j : ℝ)) * Real.exp (-4 * (j : ℝ)) = 1 := by
        rw [← Real.exp_add, show 4 * (j : ℝ) + -4 * (j : ℝ) = 0 by ring, Real.exp_zero]
      calc (2 * K1 + 1) ^ 4 * Real.exp (4 * (j : ℝ)) *
            (A * Real.exp (-4 * (j : ℝ)) * (f (J - j) + f j))
          = (2 * K1 + 1) ^ 4 * A * (Real.exp (4 * (j : ℝ)) * Real.exp (-4 * (j : ℝ))) *
              (f (J - j) + f j) := by ring
        _ = B * (f (J - j) + f j) := by rw [h1, mul_one, hB]
  have hw0 : ∀ (N : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (h : ℝ → Z4 → Ω → ℝ) (y : Z4), 0 ≤ pairWeight χ N b L P h y := by
    intro N Ω _ P h y
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.2 (sq_nonneg _))) ENNReal.toReal_nonneg
  -- all the sites within the range
  have hnear : ∀ᶠ N : ℝ in atTop,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
      ∀ u : Finset Z4, (∀ y ∈ u, ‖toE y‖ ≤ R * N) →
        ∑ y ∈ u, pairWeight χ N b L P h y ≤ C4 + B * (2 * S) := by
    filter_upwards [hshell, h4, hgood] with N hsh hN4 hN
    obtain ⟨hN1, hn1, -⟩ := hN
    intro Ω _ P _ h Fl H u hu
    rw [← Finset.sum_filter_add_sum_filter_not u (fun y => y = 0)]
    refine add_le_add ?_ ?_
    · have hsub : u.filter (fun y => y = 0) ⊆ {0} := by
        intro y hy
        exact Finset.mem_singleton.2 (Finset.mem_filter.1 hy).2
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hw0 N Ω P h y).trans ?_
      rw [Finset.sum_singleton, pairWeight]
      have h1 : ‖toE (0 : Z4)‖ = 0 := by
        have : toE (0 : Z4) = 0 := by
          ext i
          simp [toE]
        rw [this, norm_zero]
      have h2 : {ω | Ev (Vsc χ N) b L h ω 0 ∧ Ev (Vsc χ N) b L h ω 0} =
          {ω | Ev (Vsc χ N) b L h ω 0} := by
        ext ω
        exact and_self_iff
      rw [h1, h2, add_zero, one_pow, inv_one, mul_one]
      exact (hN4 Ω P h Fl H 0).2.1.trans (le_max_left _ _)
    · set v := u.filter (fun y => ¬y = 0) with hv
      have hvpos : ∀ y ∈ v, 0 < ‖toE y‖ ∧ ‖toE y‖ ≤ R * N := by
        intro y hy
        obtain ⟨hyu, hy0⟩ := Finset.mem_filter.1 hy
        refine ⟨norm_pos_iff.2 fun h0 => hy0 ?_, hu y hyu⟩
        funext i
        have h1 := P06_meso_coord y i
        rw [h0, norm_zero] at h1
        have h2 : ((y i : ℤ) : ℝ) = 0 := abs_nonpos_iff.1 h1
        simpa using h2
      refine (hsh Ω P h Fl H v hvpos).trans (mul_le_mul_of_nonneg_left ?_ hB0)
      set T := v.image (fun y => ⌊Vsc χ (‖toE y‖ / R)⌋₊) with hT
      set J := ⌊Vsc χ N⌋₊ with hJ
      have hTJ : ∀ j ∈ T, j ≤ J := by
        intro j hj
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hj
        have ht0 : 0 ≤ ‖toE y‖ / R := div_nonneg (norm_nonneg _) hR0.le
        refine Nat.floor_mono (hVmono _ _ ht0 ?_)
        rw [div_le_iff₀ hR0, mul_comm]
        exact (hvpos y hy).2
      rw [Finset.sum_add_distrib]
      have h1 : ∑ j ∈ T, f (J - j) ≤ S := by
        have h := P06_meso_tail f hfs hf0 0 T (fun j => J - j) (fun a ha c hc hac => by
          have e1 := hTJ a ha
          have e2 := hTJ c hc
          simp only at hac
          omega) (fun _ _ => Nat.zero_le _)
        simpa using h
      have h2 : ∑ j ∈ T, f j ≤ S := hfs.sum_le_tsum _ fun i _ => hf0 i
      linarith
  -- the sites beyond the range
  have hfar : ∀ᶠ N : ℝ in atTop,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
      ∀ y : Z4, R * N < ‖toE y‖ →
        pairWeight χ N b L P h y ≤ C4 ^ 2 * (N ^ 2)⁻¹ * ((1 + ‖toE y‖) ^ 2)⁻¹ := by
    filter_upwards [h4, hgood] with N hN4 hN
    obtain ⟨hN1, hn1, -⟩ := hN
    intro Ω _ P _ h Fl H y hy
    have hN0 : (0 : ℝ) < N := by linarith
    have hp : ∀ x : Z4, (P {ω | Ev (Vsc χ N) b L h ω x}).toReal ≤ C4 / N ^ 2 := by
      intro x
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (hN4 Ω P h Fl H x).2.1.trans (le_max_left _ _)
    rw [pairWeight, P06_meso_indep χ R N b L P h Fl H hRK hR0.le
      (fun s hs => (htau s hs).1) (by linarith) y hy]
    have h1 := mul_le_mul (hp 0) (hp y) ENNReal.toReal_nonneg (div_nonneg hC40 (sq_nonneg _))
    refine (mul_le_mul_of_nonneg_left h1
      (mul_nonneg (sq_nonneg _) (inv_nonneg.2 (sq_nonneg _)))).trans (le_of_eq ?_)
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · -- the ball of radius `C0 N`
    intro C0
    refine ⟨C4 + B * (2 * S) + C4 ^ 2 * (2 * |C0| + 1) ^ 4, ?_⟩
    filter_upwards [hnear, hfar, hgood] with N hn' hf' hN
    obtain ⟨hN1, -, -⟩ := hN
    intro Ω _ P _ h Fl H
    have hN0 : (0 : ℝ) < N := by linarith
    refine Real.tsum_le_of_sum_le (fun y => Set.indicator_nonneg (fun y _ => hw0 N Ω P h y) y)
      fun u => ?_
    rw [Finset.sum_indicator_eq_sum_filter]
    set v := u.filter (fun y => y ∈ {y : Z4 | ‖toE y‖ ≤ C0 * N}) with hv
    rw [← Finset.sum_filter_add_sum_filter_not v (fun y => ‖toE y‖ ≤ R * N)]
    refine add_le_add (hn' Ω P h Fl H _ fun y hy => (Finset.mem_filter.1 hy).2) ?_
    set w := v.filter (fun y => ¬‖toE y‖ ≤ R * N) with hw
    have hρ : (0 : ℝ) ≤ |C0| * N := mul_nonneg (abs_nonneg _) hN0.le
    have hsub : w ⊆ P06_meso_box (|C0| * N) := by
      intro y hy
      have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hy).1).2
      refine P06_meso_mem_box (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN0.le))
    have hpt : ∀ y ∈ w, pairWeight χ N b L P h y ≤ C4 ^ 2 * (N ^ 4)⁻¹ := by
      intro y hy
      have h1 : R * N < ‖toE y‖ := not_le.1 (Finset.mem_filter.1 hy).2
      refine (hf' Ω P h Fl H y h1).trans ?_
      have h2 : ((1 + ‖toE y‖) ^ 2)⁻¹ ≤ (N ^ 2)⁻¹ := by
        refine inv_anti₀ (by positivity) (pow_le_pow_left₀ hN0.le ?_ 2)
        have : N ≤ R * N := le_mul_of_one_le_left hN0.le hR1
        linarith
      refine (mul_le_mul_of_nonneg_left h2
        (mul_nonneg (sq_nonneg _) (inv_nonneg.2 (sq_nonneg _)))).trans (le_of_eq ?_)
      field_simp
    refine (Finset.sum_le_card_nsmul _ _ _ hpt).trans ?_
    rw [nsmul_eq_mul]
    have hcard : ((w.card : ℕ) : ℝ) ≤ (2 * |C0| + 1) ^ 4 * N ^ 4 := by
      refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans
        ((P06_meso_card_box hρ).trans ?_)
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 4
      nlinarith
    refine (mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (sq_nonneg _) (inv_nonneg.2 (by positivity)))).trans (le_of_eq ?_)
    field_simp
  · -- the tail between `H` and `ε N`
    intro η hη
    have htail : Tendsto (fun m : ℕ => B * ∑' i : ℕ, f (i + m)) atTop (𝓝 0) := by
      have h := (tendsto_sum_nat_add f).const_mul B
      rwa [mul_zero] at h
    obtain ⟨m, hm⟩ := (htail.eventually_le_const (half_pos hη)).exists
    set ε := Real.exp (-((m : ℝ) + 2 * Ce0)) with hε
    set H0 := R * Real.exp ((m : ℝ) + c0 + Ce0 + 1) with hH0
    have hε0 : 0 < ε := Real.exp_pos _
    have hε1 : ε ≤ 1 := Real.exp_le_one_iff.2 (by
      have := Nat.cast_nonneg (α := ℝ) m
      linarith)
    refine ⟨ε, hε0, H0, ?_⟩
    filter_upwards [hshell, hgood, eventually_ge_atTop ε⁻¹] with N hsh hN hNε
    obtain ⟨hN1, hn1, -⟩ := hN
    intro Ω _ P _ h Fl H
    have hN0 : (0 : ℝ) < N := by linarith
    have hεN : 1 ≤ ε * N := by
      have h := mul_le_mul_of_nonneg_left hNε hε0.le
      rwa [mul_inv_cancel₀ hε0.ne'] at h
    refine Real.tsum_le_of_sum_le (fun y => Set.indicator_nonneg (fun y _ => hw0 N Ω P h y) y)
      fun u => ?_
    rw [Finset.sum_indicator_eq_sum_filter]
    set v := u.filter (fun y => y ∈ {y : Z4 | H0 < ‖toE y‖ ∧ ‖toE y‖ ≤ ε * N}) with hv
    have hmem : ∀ y ∈ v, H0 < ‖toE y‖ ∧ ‖toE y‖ ≤ ε * N := fun y hy => (Finset.mem_filter.1 hy).2
    have hH00 : 0 < H0 := mul_pos hR0 (Real.exp_pos _)
    have hvpos : ∀ y ∈ v, 0 < ‖toE y‖ ∧ ‖toE y‖ ≤ R * N := by
      intro y hy
      obtain ⟨h1, h2⟩ := hmem y hy
      refine ⟨hH00.trans h1, h2.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (hε1.trans hR1) hN0.le
    refine (hsh Ω P h Fl H v hvpos).trans ?_
    set T := v.image (fun y => ⌊Vsc χ (‖toE y‖ / R)⌋₊) with hT
    set J := ⌊Vsc χ N⌋₊ with hJ
    have hT' : ∀ j ∈ T, m ≤ j ∧ j + m ≤ J := by
      intro j hj
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨h1, h2⟩ := hmem y hy
      have ht0 : 0 ≤ ‖toE y‖ / R := div_nonneg (norm_nonneg _) hR0.le
      have ht1 : Real.exp ((m : ℝ) + c0 + Ce0 + 1) ≤ ‖toE y‖ / R := by
        rw [le_div_iff₀ hR0, mul_comm]
        exact h1.le
      have ht2 : 1 ≤ ‖toE y‖ / R := (Real.one_le_exp (by positivity)).trans ht1
      have hlow : (m : ℝ) ≤ Vsc χ (‖toE y‖ / R) := by
        have h3 := (abs_le.1 (hVlog _ ht2)).1
        have h4 := (Real.le_log_iff_exp_le (by linarith)).2 ht1
        have h5 : -c0 ≤ cstar χ := neg_abs_le _
        linarith
      have hupp : Vsc χ (‖toE y‖ / R) + m ≤ Vsc χ N := by
        have h3 : Vsc χ (‖toE y‖ / R) ≤ Vsc χ (ε * N) :=
          hVmono _ _ ht0 ((div_le_self (norm_nonneg _) hR1).trans h2)
        have h4 := (abs_le.1 (hVlog _ hεN)).2
        have h5 := (abs_le.1 (hVlog _ hN1)).1
        have h6 : Real.log (ε * N) = -((m : ℝ) + 2 * Ce0) + Real.log N := by
          rw [Real.log_mul hε0.ne' hN0.ne', hε, Real.log_exp]
        linarith
      refine ⟨Nat.le_floor hlow, Nat.le_floor ?_⟩
      rw [Nat.cast_add]
      have h3 : (⌊Vsc χ (‖toE y‖ / R)⌋₊ : ℝ) ≤ Vsc χ (‖toE y‖ / R) :=
        Nat.floor_le (hVnn _ ht0)
      linarith
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j ∈ T, f (J - j) ≤ ∑' i : ℕ, f (i + m) :=
      P06_meso_tail f hfs hf0 m T (fun j => J - j) (fun a ha c hc hac => by
        have e1 := (hT' a ha).2
        have e2 := (hT' c hc).2
        simp only at hac
        omega) (fun j hj => by
          have := (hT' j hj).2
          omega)
    have h2 : ∑ j ∈ T, f j ≤ ∑' i : ℕ, f (i + m) :=
      P06_meso_tail f hfs hf0 m T id Function.injective_id.injOn (fun j hj => (hT' j hj).1)
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hB0
    linarith
  · -- the whole lattice with a Gaussian factor
    intro T c hT hc
    obtain ⟨K, hK0, hK⟩ := P06_meso_lattice (c / T) (div_pos hc hT)
    set Cf := C4 + B * (2 * S) + C4 ^ 2 * K with hCf
    refine ⟨Cf, ?_⟩
    filter_upwards [hnear, hfar, hgood] with N hn' hf' hN
    obtain ⟨hN1, -, -⟩ := hN
    intro Ω _ P _ h Fl H
    have hN0 : (0 : ℝ) < N := by linarith
    have hnn : ∀ y : Z4, 0 ≤ pairWeight χ N b L P h y * Real.exp (-c * ‖toE y‖ ^ 2 / (T * N ^ 2)) :=
      fun y => mul_nonneg (hw0 N Ω P h y) (Real.exp_pos _).le
    have hfin : ∀ u : Finset Z4, ∑ y ∈ u,
        pairWeight χ N b L P h y * Real.exp (-c * ‖toE y‖ ^ 2 / (T * N ^ 2)) ≤ Cf := by
      intro u
      rw [← Finset.sum_filter_add_sum_filter_not u (fun y => ‖toE y‖ ≤ R * N)]
      refine add_le_add ?_ ?_
      · refine (Finset.sum_le_sum fun y _ => ?_).trans
          (hn' Ω P h Fl H _ fun y hy => (Finset.mem_filter.1 hy).2)
        refine mul_le_of_le_one_right (hw0 N Ω P h y) (Real.exp_le_one_iff.2 ?_)
        refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_nonneg hT.le (sq_nonneg _))
        have := mul_nonneg hc.le (sq_nonneg ‖toE y‖)
        linarith
      · set w := u.filter (fun y => ¬‖toE y‖ ≤ R * N) with hw
        have hpt : ∀ y ∈ w,
            pairWeight χ N b L P h y * Real.exp (-c * ‖toE y‖ ^ 2 / (T * N ^ 2)) ≤
              C4 ^ 2 * (N ^ 2)⁻¹ * (((1 + ‖toE y‖) ^ 2)⁻¹ *
                Real.exp (-(c / T) * ‖toE y‖ ^ 2 / N ^ 2)) := by
          intro y hy
          have h1 : R * N < ‖toE y‖ := not_le.1 (Finset.mem_filter.1 hy).2
          have he : -c * ‖toE y‖ ^ 2 / (T * N ^ 2) = -(c / T) * ‖toE y‖ ^ 2 / N ^ 2 := by
            field_simp
          rw [he, ← mul_assoc (C4 ^ 2 * (N ^ 2)⁻¹)]
          exact mul_le_mul_of_nonneg_right (hf' Ω P h Fl H y h1) (Real.exp_pos _).le
        refine (Finset.sum_le_sum hpt).trans ?_
        rw [← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (hK N hN1 w)
          (mul_nonneg (sq_nonneg _) (inv_nonneg.2 (sq_nonneg _)))).trans (le_of_eq ?_)
        field_simp
    exact ⟨summable_of_sum_le hnn hfin, Real.tsum_le_of_sum_le hnn hfin⟩

end D4
