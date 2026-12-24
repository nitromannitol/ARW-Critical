/-
Concentration of the number of visits of the walks to a site of a cube: Markov's inequality for the
exponential moments, with the diagonal value of the Green function of order `gBound d m`, which is `m` for `d = 1` and `log (2 m)` for
`d ≥ 2`.
-/
import ArwPoint.PiecesA
import ArwDensity.OdoVMeas
import ArwStacks.GreenBasic

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks
open scoped ENNReal

namespace ArwPoint

variable (d : ℕ)

private lemma measurable_visits (V : Finset (Site d)) (h : Site d → ℕ) (x : Site d) :
    Measurable fun a : Site d → ℕ → Fin d × Bool => ((walkOdo d V h a x).toNat : ℝ) := by
  have hst : Measurable fun a : Site d → ℕ → Fin d × Bool =>
      ((h, fun y k => some (a y k)) : Stacks d) :=
    measurable_const.prodMk (Measurable.of_eval fun y => Measurable.of_eval fun k =>
      (measurable_of_finite fun p : Fin d × Bool => (some p : Instr d)).comp
        ((measurable_pi_apply k).comp (measurable_pi_apply y)))
  exact (measurable_of_countable fun n : ℕ∞ => (n.toNat : ℝ)).comp
    ((odoVMeas_holds d V x).comp hst)

/-- Markov's inequality for an exponential moment. -/
private lemma meas_le_exp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → ℝ)
    (hN : Measurable N) (θ s K : ℝ)
    (hK : ∫⁻ a, ENNReal.ofReal (Real.exp (θ * N a)) ∂μ ≤ ENNReal.ofReal (Real.exp K)) :
    μ {a | s ≤ θ * N a} ≤ ENNReal.ofReal (Real.exp (K - s)) := by
  have hf : Measurable fun a => ENNReal.ofReal (Real.exp (θ * N a)) :=
    (Real.measurable_exp.comp (hN.const_mul θ)).ennreal_ofReal
  have h1 := (mul_meas_ge_le_lintegral₀ (μ := μ) hf.aemeasurable
    (ENNReal.ofReal (Real.exp s))).trans hK
  have h2 : {a | s ≤ θ * N a}
      ⊆ {a | ENNReal.ofReal (Real.exp s) ≤ ENNReal.ofReal (Real.exp (θ * N a))} :=
    fun a ha => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ha)
  have h3 := (mul_le_mul_right (measure_mono h2) _).trans h1
  have h4 := mul_le_mul_right h3 (ENNReal.ofReal (Real.exp (-s)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, ENNReal.ofReal_one, one_mul] at h4
  rwa [show K - s = -s + K by ring]

/-- The exponent of the exponential moments for a small argument. -/
private lemma exponent_le (g k s : ℝ) (hg : 1 ≤ g) (hk : |k| ≤ g) (hs : |s| ≤ 1 / (4 * g)) :
    k * (Real.exp s - 1) < 1 ∧
      (Real.exp s - 1) / (1 - k * (Real.exp s - 1)) ≤ s + 9 * g * s ^ 2 := by
  have hg0 : 0 < g := lt_of_lt_of_le one_pos hg
  have hs4 : 4 * g * |s| ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hs
    linarith
  have hs1 : |s| ≤ 1 := by
    have : |s| * 1 ≤ |s| * (4 * g) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s)
    linarith
  set x := Real.exp s - 1 with hx
  have hx2 : |x| ≤ 2 * |s| := Real.abs_exp_sub_one_le hs1
  have hxs : x ≤ s + s ^ 2 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hs1)).2
    rw [hx]
    linarith
  have hkx : |k * x| ≤ 1 / 2 := by
    rw [abs_mul]
    refine (mul_le_mul hk hx2 (abs_nonneg _) hg0.le).trans ?_
    linarith
  have h1 : k * x ≤ 1 / 2 := (le_abs_self _).trans hkx
  refine ⟨by linarith, ?_⟩
  have h2 : (0 : ℝ) < 1 - k * x := by linarith
  have h3 : k * x ^ 2 ≤ 4 * g * s ^ 2 := by
    have h4 : x ^ 2 ≤ (2 * |s|) ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) hx2 2
    rw [mul_pow, sq_abs] at h4
    refine (mul_le_mul_of_nonneg_right ((le_abs_self k).trans hk) (sq_nonneg x)).trans ?_
    refine (mul_le_mul_of_nonneg_left h4 hg0.le).trans (le_of_eq ?_)
    ring
  have h5 : x / (1 - k * x) = x + k * x ^ 2 / (1 - k * x) := by
    rw [div_eq_iff h2.ne', add_mul, div_mul_cancel₀ _ h2.ne']
    ring
  have h6 : k * x ^ 2 / (1 - k * x) ≤ 8 * g * s ^ 2 := by
    rw [div_le_iff₀ h2]
    have h7 : 8 * g * s ^ 2 * (1 / 2) ≤ 8 * g * s ^ 2 * (1 - k * x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h8 : s ^ 2 ≤ g * s ^ 2 := le_mul_of_one_le_left (sq_nonneg s) hg
  rw [h5]
  linarith

theorem PieceWalkConc_holds : PieceWalkConc := by
  intro hmgf _ d _ hd
  obtain ⟨C, hC, hG⟩ := GreenBasicAll_holds d hd
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K := C + 1 / Real.log 2 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨1 / (36 * K), by positivity, fun m hm z h => ?_⟩
  set Q := ArwDensity.shift d z (cube d m) with hQdef
  intro j t ht w
  have hQ := (hG m hm z Q subset_rfl).2
  set G := greenMat d Q j j with hGdef
  have hgr : greenAt d Q j j = G := dite_eq_left ⟨j.2, j.2⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set L := gBound d m with hL
  have hL2 : Real.log 2 ≤ L := by
    rcases eq_or_lt_of_le hd with h1 | h2
    · rw [hL, ← h1, gBound_one]
      have := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) two_pos
      linarith
    · rw [hL, gBound_of_two_le h2]
      exact Real.log_le_log two_pos (by linarith)
  have hL0 : 0 < L := lt_of_lt_of_le hl2 hL2
  set g := K * L with hg
  have hg1 : 1 ≤ g := by
    have h1 : 1 / Real.log 2 * Real.log 2 = 1 := by
      field_simp
    have h2 : 1 / Real.log 2 * Real.log 2 ≤ K * L :=
      mul_le_mul (by rw [hK]; linarith) hL2 hl2.le hK0.le
    linarith
  have hg0 : 0 < g := lt_of_lt_of_le one_pos hg1
  have hGg : G ≤ g := (hQ j j).2.2.trans (mul_le_mul_of_nonneg_right
    (by rw [hK]; exact le_add_of_nonneg_right (by positivity)) hL0.le)
  have hk : |G - 1| ≤ g := abs_le.2 ⟨by linarith [(hQ j j).1], by linarith⟩
  have hw : 0 ≤ w := Finset.sum_nonneg fun i _ => mul_nonneg (hQ j i).1 (Nat.cast_nonneg _)
  have hwt : 0 < w + t := by linarith
  set θ := t / (18 * g * (w + t)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθg : θ ≤ 1 / (4 * g) := by
    rw [hθ, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 ≤ g * (18 * w + 14 * t) := mul_nonneg hg0.le (by linarith)
    linarith
  set N : (Site d → ℕ → Fin d × Bool) → ℝ := fun a => ((walkOdo d Q h a j).toNat : ℝ) with hN
  have hNm : Measurable N := measurable_visits d Q h j
  have hmom : ∀ s : ℝ, |s| = θ →
      (∀ᵐ a ∂arrowMeasure d, walkOdo d Q h a j ≠ ⊤) ∧
      ∫⁻ a, ENNReal.ofReal (Real.exp (s * N a)) ∂arrowMeasure d
        ≤ ENNReal.ofReal (Real.exp ((s + 9 * g * θ ^ 2) * w)) := by
    intro s hs
    have he := exponent_le g (G - 1) s hg1 hk (hs.le.trans hθg)
    have h1 := hmgf d hd Q h j s (by rw [hgr]; exact he.1)
    rw [hgr] at h1
    refine ⟨h1.1, h1.2.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))⟩
    have h2 : s ^ 2 = θ ^ 2 := by rw [← sq_abs, hs]
    exact mul_le_mul_of_nonneg_right (h2 ▸ he.2) hw
  have hbound : -(θ * t) + 9 * g * θ ^ 2 * w ≤ -(1 / (36 * K)) * t ^ 2 / (L * (w + t)) := by
    have h1 : -(1 / (36 * K)) * t ^ 2 / (L * (w + t)) = -(t ^ 2 / (36 * g * (w + t))) := by
      rw [hg]
      field_simp
    have h2 : θ * t = 2 * (t ^ 2 / (36 * g * (w + t))) := by
      rw [hθ]
      field_simp
      ring
    have h3 : 9 * g * θ ^ 2 * w = t ^ 2 / (36 * g * (w + t)) * (w / (w + t)) := by
      rw [hθ]
      field_simp
      ring
    have h4 : t ^ 2 / (36 * g * (w + t)) * (w / (w + t)) ≤ t ^ 2 / (36 * g * (w + t)) :=
      mul_le_of_le_one_right (by positivity) ((div_le_one hwt).2 (by linarith))
    rw [h1, h2, h3]
    linarith
  have htop : arrowMeasure d {a | walkOdo d Q h a j = ⊤} = 0 := by
    have := (hmom θ (abs_of_pos hθ0)).1
    simpa [ae_iff] using this
  have hup : arrowMeasure d {a | θ * (w + t) ≤ θ * N a}
      ≤ ENNReal.ofReal (Real.exp (-(1 / (36 * K)) * t ^ 2 / (L * (w + t)))) := by
    refine (meas_le_exp _ N hNm θ _ _ (hmom θ (abs_of_pos hθ0)).2).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    linarith
  have hlow : arrowMeasure d {a | -θ * (w - t) ≤ -θ * N a}
      ≤ ENNReal.ofReal (Real.exp (-(1 / (36 * K)) * t ^ 2 / (L * (w + t)))) := by
    refine (meas_le_exp _ N hNm (-θ) _ _
      (hmom (-θ) (by rw [abs_neg, abs_of_pos hθ0])).2).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    linarith
  have hsub : {a : Site d → ℕ → Fin d × Bool |
        ∀ n : ℕ, walkOdo d Q h a j = n → t ≤ |(n : ℝ) - w|} ⊆
      {a | walkOdo d Q h a j = ⊤} ∪
        ({a | θ * (w + t) ≤ θ * N a} ∪ {a | -θ * (w - t) ≤ -θ * N a}) := by
    intro a ha
    by_cases hfin : walkOdo d Q h a j = ⊤
    · exact Or.inl hfin
    refine Or.inr ?_
    have h1 : t ≤ |N a - w| := ha _ (ENat.natCast_toNat hfin).symm
    rcases le_abs.1 h1 with h2 | h2
    · exact Or.inl (mul_le_mul_of_nonneg_left (by linarith) hθ0.le)
    · have h3 := mul_le_mul_of_nonneg_left h2 hθ0.le
      refine Or.inr (show -θ * (w - t) ≤ -θ * N a by linarith)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [htop, zero_add]
  refine (measure_union_le _ _).trans ((add_le_add hup hlow).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← two_mul]

end ArwPoint
