import D4.Pieces.Scales

/-!
# Facts on the kernels, the clock and the lattice covariances, used by the coupling
-/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

lemma S14_coupling_measK (χ : 𝓢(ℝ, ℝ)) (hpos : ∀ t, 0 ≤ χ t) (x : Z4) :
    Measurable fun t => Klat χ t x := by
  have hθ : Continuous theta := by
    unfold theta lam
    exact Real.continuous_arccos.comp ((continuous_finsetSum _ fun i _ =>
      Real.continuous_cos.comp (PiLp.continuous_apply 2 _ i)).div_const _)
  have hts : Measurable fun p : ℝ × E4 =>
      ∑' j : ℤ, χ (p.1 * (theta p.2 + 2 * Real.pi * j)) := by
    have e : (fun p : ℝ × E4 => ∑' j : ℤ, χ (p.1 * (theta p.2 + 2 * Real.pi * j)))
        = fun p => (∑' j : ℤ, ENNReal.ofReal (χ (p.1 * (theta p.2 + 2 * Real.pi * j)))).toReal := by
      funext p
      rw [ENNReal.tsum_toReal_eq (fun j => ENNReal.ofReal_ne_top)]
      exact tsum_congr fun j => (ENNReal.toReal_ofReal (hpos _)).symm
    rw [e]
    refine (Measurable.tsum fun j => ?_).ennreal_toReal
    have : Continuous fun p : ℝ × E4 => χ (p.1 * (theta p.2 + 2 * Real.pi * j)) :=
      χ.continuous.comp (continuous_fst.mul ((hθ.comp continuous_snd).add continuous_const))
    exact this.measurable.ennreal_ofReal
  have hK : Measurable fun p : ℝ × E4 => Real.cos (inner ℝ (toE x) p.2) * Khat χ p.1 p.2 := by
    unfold Khat
    have h1 : Continuous fun p : ℝ × E4 => Real.cos (inner ℝ (toE x) p.2) :=
      Real.continuous_cos.comp (continuous_const.inner continuous_snd)
    have h2 : Continuous fun p : ℝ × E4 =>
        4 * nuStar ^ 2 * (p.1 ^ 4 / moment χ 4 + p.1 ^ 2 / (6 * moment χ 2)) := by fun_prop
    exact h1.measurable.mul (h2.measurable.mul hts)
  unfold Klat
  exact ((hK.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict torusBox)).measurable).const_mul _

/-- The analytic facts on the kernels that the coupling uses. -/
structure S14_coupling_K (χ : 𝓢(ℝ, ℝ)) (B C : ℝ) : Prop where
  C0 : 0 ≤ C
  meas : ∀ x : Z4, Measurable fun t => Klat χ t x
  pos : ∀ t : ℝ, 0 < t → 0 < Klat χ t 0
  le0 : ∀ t : ℝ, 0 < t → ∀ x : Z4, |Klat χ t x| ≤ Klat χ t 0
  bdd : ∀ t : ℝ, 0 < t → Klat χ t 0 ≤ B
  diff : ∀ t : ℝ, 1 ≤ t → ∀ x : Z4, 0 ≤ Klat χ t 0 - Klat χ t x ∧
    Klat χ t 0 - Klat χ t x ≤ C * ‖toE x‖ ^ 2 / t ^ 2
  near : ∀ t : ℝ, 1 ≤ t → ∀ x : Z4, |Klat χ t x - kappa χ (t⁻¹ • toE x)| ≤ C / t ^ 2
  kcont : Continuous (kappa χ)
  k0 : kappa χ 0 = 1
  V0 : Vsc χ 0 = 0
  Vmono : StrictMonoOn (Vsc χ) (Set.Ici 0)
  Vint : ∀ t : ℝ, 0 < t → IntegrableOn (fun q => Klat χ q 0 / q) (Set.Ioc 0 t)
  tau : ∀ s : ℝ, 0 ≤ s → 0 ≤ D4.tau χ s ∧ Vsc χ (D4.tau χ s) = s
  Vlog : ∀ N : ℝ, 1 ≤ N → |Vsc χ N - Real.log N - cstar χ| ≤ C / N ^ 2

lemma S14_coupling_facts (h2 : S03_origin) (h3 : S06_scalebounds) (h4 : S07_kappa)
    (h5 : S08_variance) (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) : ∃ B C, S14_coupling_K χ B C := by
  obtain ⟨hK, C3, hC3⟩ := h2 χ hχ
  obtain ⟨C6, hC6⟩ := h3 χ hχ
  obtain ⟨hkc, hk0, -⟩ := h4 χ hχ
  obtain ⟨-, hVm, hV0, -, hVi, htau, C8, hC8⟩ := h5 χ hχ
  set C := max (max C6 C8) 0 with hC
  have c6 : C6 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have c8 : C8 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have C0 : 0 ≤ C := le_max_right _ _
  refine ⟨max C3 (1 + C) , C, C0, S14_coupling_measK χ hχ.nonneg, fun t ht => (hK t ht).1,
    fun t ht => (hK t ht).2, ?_, ?_, ?_, hkc, hk0, hV0, hVm, hVi, htau, ?_⟩
  · intro t ht
    rcases le_or_gt t 1 with h | h
    · refine le_trans (hC3 t ⟨ht, h⟩) (le_trans ?_ (le_max_left _ _))
      have hC3' : 0 ≤ C3 := by
        have := le_trans (hK 1 one_pos).1.le (hC3 1 ⟨one_pos, le_refl _⟩)
        linarith
      nlinarith
    · have h6 := (hC6 t h.le).1 0
      have e : (t⁻¹ • toE (0 : Z4)) = 0 := by
        have : toE (0 : Z4) = 0 := by
          unfold toE; ext i; simp
        rw [this, smul_zero]
      rw [e, hk0] at h6
      have h7 : C6 / t ^ 2 ≤ C := by
        have ht2 : (1 : ℝ) ≤ t ^ 2 := by nlinarith
        calc C6 / t ^ 2 ≤ C / t ^ 2 := div_le_div_of_nonneg_right c6 (by positivity)
          _ ≤ C / 1 := div_le_div_of_nonneg_left C0 one_pos ht2
          _ = C := div_one _
      have := (abs_le.mp h6).2
      exact le_trans (by linarith) (le_max_right _ _)
  · intro t ht x
    have h := (hC6 t ht).2 x
    refine ⟨h.1, h.2.trans ?_⟩
    have hm : min 1 (‖toE x‖ ^ 2 / t ^ 2) ≤ ‖toE x‖ ^ 2 / t ^ 2 := min_le_right _ _
    have hm0 : 0 ≤ min 1 (‖toE x‖ ^ 2 / t ^ 2) := le_min zero_le_one (by positivity)
    calc C6 * min 1 (‖toE x‖ ^ 2 / t ^ 2) ≤ C * min 1 (‖toE x‖ ^ 2 / t ^ 2) :=
          mul_le_mul_of_nonneg_right c6 hm0
      _ ≤ C * (‖toE x‖ ^ 2 / t ^ 2) := mul_le_mul_of_nonneg_left hm C0
      _ = C * ‖toE x‖ ^ 2 / t ^ 2 := by ring
  · intro t ht x
    exact ((hC6 t ht).1 x).trans (div_le_div_of_nonneg_right c6 (by positivity))
  · intro N hN
    exact (hC8 N hN).trans (div_le_div_of_nonneg_right c8 (by positivity))

variable {χ : 𝓢(ℝ, ℝ)} {B C : ℝ}

lemma S14_coupling_intK (K : S14_coupling_K χ B C) (x : Z4) {a N : ℝ} (ha : 0 ≤ a)
    (hN : 0 < N) : IntegrableOn (fun t => Klat χ t x / t) (Set.Ioc a N) := by
  refine IntegrableOn.mono_set ?_ (Set.Ioc_subset_Ioc_left ha)
  refine Integrable.mono' (K.Vint N hN) ((K.meas x).div measurable_id).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1]
  exact div_le_div_of_nonneg_right (K.le0 t ht.1 x) ht.1.le

lemma S14_coupling_int0 (K : S14_coupling_K χ B C) {a N : ℝ} (ha : 0 ≤ a) (haN : a ≤ N)
    (hN : 0 < N) : ∫ t in Set.Ioc a N, Klat χ t 0 / t = Vsc χ N - Vsc χ a := by
  have hu : Set.Ioc (0 : ℝ) N = Set.Ioc 0 a ∪ Set.Ioc a N := (Set.Ioc_union_Ioc_eq_Ioc ha haN).symm
  have hi := S14_coupling_intK K 0 (le_refl (0 : ℝ)) hN
  rw [hu] at hi
  have h := setIntegral_union (f := fun t => Klat χ t 0 / t) (μ := volume)
    (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi.left_of_union hi.right_of_union
  rw [← hu] at h
  unfold Vsc
  linarith

lemma S14_coupling_tauV (K : S14_coupling_K χ B C) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Vsc χ t ∧ tau χ (Vsc χ t) = t := by
  have h0 : 0 ≤ Vsc χ t := by
    have := K.Vmono.monotoneOn (Set.self_mem_Ici) ht ht
    rwa [K.V0] at this
  have h := K.tau _ h0
  exact ⟨h0, K.Vmono.injOn h.1 ht h.2⟩

lemma S14_coupling_tau_le (K : S14_coupling_K χ B C) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : s ≤ Vsc χ t) : tau χ s ≤ t := by
  have h1 := K.tau s hs
  exact (K.Vmono.le_iff_le h1.1 ht).1 (h1.2.le.trans h)

lemma S14_coupling_le_tau (K : S14_coupling_K χ B C) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : Vsc χ t ≤ s) : t ≤ tau χ s := by
  have h1 := K.tau s hs
  exact (K.Vmono.le_iff_le ht h1.1).1 (h.trans h1.2.ge)

/-- For large `N` and `0 ≤ μ ≤ S` the time `τ(V N - μ)` is comparable with `N`. -/
lemma S14_coupling_taubig (K : S14_coupling_K χ B C) (S : ℝ) (hS : 0 ≤ S) :
    ∃ c N0 : ℝ, 0 < c ∧ 1 ≤ N0 ∧ ∀ N, N0 ≤ N → ∀ μ, 0 ≤ μ → μ ≤ S →
      0 ≤ Vsc χ N - μ ∧ 1 ≤ tau χ (Vsc χ N - μ) ∧ c * N ≤ tau χ (Vsc χ N - μ) ∧
      tau χ (Vsc χ N - μ) ≤ N := by
  have C0 := K.C0
  set c := Real.exp (-S - 2 * C) with hc
  have cpos : 0 < c := Real.exp_pos _
  have c1 : c ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine ⟨c, Real.exp (S + 2 * C), cpos, Real.one_le_exp (by linarith), fun N hN μ hμ hμS => ?_⟩
  have N1 : 1 ≤ N := le_trans (Real.one_le_exp (by linarith)) hN
  have Npos : 0 < N := lt_of_lt_of_le one_pos N1
  have cN1 : 1 ≤ c * N := by
    have h := mul_le_mul_of_nonneg_left hN cpos.le
    have e : c * Real.exp (S + 2 * C) = 1 := by
      rw [hc, ← Real.exp_add]
      have : -S - 2 * C + (S + 2 * C) = 0 := by ring
      rw [this, Real.exp_zero]
    rwa [e] at h
  have cN0 : 0 ≤ c * N := le_trans zero_le_one cN1
  have hdiv : ∀ t : ℝ, 1 ≤ t → C / t ^ 2 ≤ C := fun t ht =>
    calc C / t ^ 2 ≤ C / 1 := div_le_div_of_nonneg_left C0 one_pos (by nlinarith)
      _ = C := div_one _
  have h1 := (abs_le.mp ((K.Vlog (c * N) cN1).trans (hdiv _ cN1))).2
  have h2 := (abs_le.mp ((K.Vlog N N1).trans (hdiv _ N1))).1
  have hlog : Real.log (c * N) = -S - 2 * C + Real.log N := by
    rw [Real.log_mul cpos.ne' Npos.ne', hc, Real.log_exp]
  have key : Vsc χ (c * N) ≤ Vsc χ N - μ := by linarith
  have Vc := (S14_coupling_tauV K cN0).1
  have hnn : 0 ≤ Vsc χ N - μ := Vc.trans key
  have low := S14_coupling_le_tau K hnn cN0 key
  exact ⟨hnn, cN1.trans low, low, S14_coupling_tau_le K hnn Npos.le (by linarith)⟩

/-- The tail of `(K_t(0) - K_t(x))/t`. -/
lemma S14_coupling_tail (K : S14_coupling_K χ B C) (x : Z4) {N : ℝ} (hN : 1 ≤ N) :
    IntegrableOn (fun t => (Klat χ t 0 - Klat χ t x) / t) (Set.Ioi N) ∧
    0 ≤ ∫ t in Set.Ioi N, (Klat χ t 0 - Klat χ t x) / t ∧
    ∫ t in Set.Ioi N, (Klat χ t 0 - Klat χ t x) / t ≤ C * ‖toE x‖ ^ 2 / (2 * N ^ 2) := by
  have C0 := K.C0
  have Npos : 0 < N := lt_of_lt_of_le one_pos hN
  set A := C * ‖toE x‖ ^ 2 with hA
  have hbnd : ∀ t ∈ Set.Ioi N, 0 ≤ (Klat χ t 0 - Klat χ t x) / t ∧
      (Klat χ t 0 - Klat χ t x) / t ≤ A * t ^ (-3 : ℝ) := by
    intro t ht
    have t1 : 1 ≤ t := hN.trans (le_of_lt ht)
    have tpos : 0 < t := lt_of_lt_of_le one_pos t1
    have h := K.diff t t1 x
    refine ⟨div_nonneg h.1 tpos.le, ?_⟩
    have e : A * t ^ (-3 : ℝ) = A / t ^ 2 / t := by
      rw [Real.rpow_neg tpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right h.2 tpos.le
  have hg : IntegrableOn (fun t : ℝ => A * t ^ (-3 : ℝ)) (Set.Ioi N) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) Npos).const_mul A
  have hf : IntegrableOn (fun t => (Klat χ t 0 - Klat χ t x) / t) (Set.Ioi N) := by
    refine Integrable.mono' hg
      (((K.meas 0).sub (K.meas x)).div measurable_id).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hbnd t ht).1]
    exact (hbnd t ht).2
  refine ⟨hf, setIntegral_nonneg measurableSet_Ioi fun t ht => (hbnd t ht).1, ?_⟩
  refine (setIntegral_mono_on hf hg measurableSet_Ioi fun t ht => (hbnd t ht).2).trans ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) Npos]
  have e : (-N ^ ((-3 : ℝ) + 1) / ((-3 : ℝ) + 1)) = 1 / (2 * N ^ 2) := by
    rw [show (-3 : ℝ) + 1 = -(((2 : ℕ)) : ℝ) by norm_num, Real.rpow_neg Npos.le,
      Real.rpow_natCast]
    push_cast
    field_simp
  rw [e, mul_one_div]

end D4
