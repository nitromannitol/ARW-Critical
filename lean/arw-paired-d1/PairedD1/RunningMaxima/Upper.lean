/-
Step 1 of `records:le:trial` (hyperuniformity.tex, lines 1495 to 1523): the near response of the
whole right side is bounded at the prescribed inputs. A path for the whole interval is cut at
`ε R`, `(ε + τ) R` and `R`; on each piece the two end derivatives are close to the chord slope,
and `records:eq:tailcond` bounds the normalized position at `R` from below.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.RunningMaxima.Statements

open Filter MeasureTheory Set
open scoped Topology

namespace ArwHyper.RunningMaxima

open ArwHyper ArwHyper.Paths

section Ends

variable {Ω : Type} {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {ω : Ω}

/-- The two end derivatives of a path on a piece `(x', y']` are within `Φ` of the chord slope, in
normalized coordinates, if the normalized residuals are at most `Φ` near the positions. -/
lemma UpperPiece_ends {x y : ℚ} {a c : ℝ} {p p' : ℝ → ℝ} (hp : IsPath F G ω x y a c p p')
    (x' y' : ℚ) (hx : x ≤ x') (hxy : x' < y') (hy : y' ≤ y) {D r h s lam u v : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hlam : D / ((y' : ℝ) - x') = r / lam)
    (hu : p x' = s - x' * h + u * D) (hv : p y' = s - y' * h + v * D)
    (Φ : ℝ × ℝ → ℝ) (hΦ : ContinuousAt Φ (u, v))
    (hb : ∀ᶠ z in 𝓝 (u, v), |(nres F G D r h s x' y' z.1 z.2 ω).1|
      + |(nres F G D r h s x' y' z.1 z.2 ω).2| ≤ Φ z) :
    |(p' x' + h) / r - (v - u) / lam| ≤ Φ (u, v) ∧
      |(p' y' + h) / r - (v - u) / lam| ≤ Φ (u, v) := by
  have hl : (0 : ℝ) < (y' : ℝ) - x' := sub_pos.2 (by exact_mod_cast hxy)
  set σ : ℝ × ℝ → ℝ := fun z => (z.2 - z.1) / lam with hσ
  -- the two responses through the normalized residuals
  have hid : ∀ z : ℝ × ℝ,
      F x' y' (s - x' * h + z.1 * D) (s - y' * h + z.2 * D) ω
        = r * (nres F G D r h s x' y' z.1 z.2 ω).1 + h - r * σ z ∧
      G x' y' (s - x' * h + z.1 * D) (s - y' * h + z.2 * D) ω
        = r * (nres F G D r h s x' y' z.1 z.2 ω).2 - h + r * σ z := by
    intro z
    have hslope : ((s - x' * h + z.1 * D) - (s - y' * h + z.2 * D)) / ((y' : ℝ) - x')
        = h - r * σ z := by
      have e : ((s - x' * h + z.1 * D) - (s - y' * h + z.2 * D)) / ((y' : ℝ) - x')
          = h - (z.2 - z.1) * (D / ((y' : ℝ) - x')) := by
        field_simp
        ring
      rw [e, hlam]
      simp only [hσ]
      ring
    have hslope' : ((s - y' * h + z.2 * D) - (s - x' * h + z.1 * D)) / ((y' : ℝ) - x')
        = -(h - r * σ z) := by
      rw [← hslope, ← neg_div, neg_sub]
    unfold nres resid
    simp only [hslope, hslope']
    constructor
    · rw [mul_div_cancel₀ _ hr.ne']; ring
    · rw [mul_div_cancel₀ _ hr.ne']; ring
  have hres : ∀ᶠ z in 𝓝 (u, v), |(nres F G D r h s x' y' z.1 z.2 ω).1| ≤ Φ z ∧
      |(nres F G D r h s x' y' z.1 z.2 ω).2| ≤ Φ z := by
    refine hb.mono fun z hz => ⟨?_, ?_⟩
    · exact (le_add_of_nonneg_right (abs_nonneg _)).trans hz
    · exact (le_add_of_nonneg_left (abs_nonneg _)).trans hz
  have h0 := hres.self_of_nhds
  -- positions of the inputs
  set τ : ℝ × ℝ → ℝ × ℝ := fun w => ((w.1 - (s - x' * h)) / D, (w.2 - (s - y' * h)) / D) with hτ
  have hτc : Continuous τ := by
    simp only [hτ]; fun_prop
  have hτ0 : τ (p x', p y') = (u, v) := by
    simp only [hτ, hu, hv]
    ext <;> simp [hD.ne']
  have hτinv : ∀ w : ℝ × ℝ, s - x' * h + (τ w).1 * D = w.1 ∧ s - y' * h + (τ w).2 * D = w.2 := by
    intro w
    simp only [hτ, div_mul_cancel₀ _ hD.ne']
    constructor <;> ring
  have hne : (𝓝[Ioi (p x') ×ˢ Ioi (p y')] (p x', p y')).NeBot := by
    rw [nhdsWithin_prod_eq]; infer_instance
  have hlim : Tendsto τ (𝓝[Ioi (p x') ×ˢ Ioi (p y')] (p x', p y')) (𝓝 (u, v)) := by
    rw [← hτ0]
    exact (hτc.tendsto _).mono_left nhdsWithin_le_nhds
  have hσc : Continuous σ := by
    simp only [hσ]; fun_prop
  have hσ0 : σ (u, v) = (v - u) / lam := rfl
  have hcont : Tendsto (fun w => Φ (τ w)) (𝓝[Ioi (p x') ×ˢ Ioi (p y')] (p x', p y'))
      (𝓝 (Φ (u, v))) := hΦ.tendsto.comp hlim
  have hcσ : Tendsto (fun w => σ (τ w)) (𝓝[Ioi (p x') ×ˢ Ioi (p y')] (p x', p y'))
      (𝓝 (σ (u, v))) := (hσc.tendsto _).comp hlim
  have hwF : F x' y' (p x') (p y') ω
      = r * (nres F G D r h s x' y' u v ω).1 + h - r * σ (u, v) := by
    rw [hu, hv]; exact (hid (u, v)).1
  have hwG : G x' y' (p x') (p y') ω
      = r * (nres F G D r h s x' y' u v ω).2 - h + r * σ (u, v) := by
    rw [hu, hv]; exact (hid (u, v)).2
  -- the four bounds
  have low1 : r * σ (u, v) - h - r * Φ (u, v) ≤ p' x' := by
    have := hp.lowF x' y' hx hxy hy
    rw [hwF] at this
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h0.1) hr.le
    linarith
  have up2 : p' y' ≤ r * σ (u, v) - h + r * Φ (u, v) := by
    have := hp.highG x' y' hx hxy hy
    rw [hwG] at this
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h0.2) hr.le
    linarith
  have up1 : p' x' ≤ r * σ (u, v) - h + r * Φ (u, v) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hlim2 : Tendsto (fun w => r * σ (τ w) - h + r * Φ (τ w) + ε)
        (𝓝[Ioi (p x') ×ˢ Ioi (p y')] (p x', p y'))
        (𝓝 (r * σ (u, v) - h + r * Φ (u, v) + ε)) :=
      (((hcσ.const_mul r).sub_const h).add (hcont.const_mul r)).add_const ε
    refine ge_of_tendsto hlim2 ?_
    filter_upwards [hp.highF x' y' hx hxy hy ε hε, hlim.eventually hres] with w hw hw'
    have e := (hid (τ w)).1
    rw [(hτinv w).1, (hτinv w).2] at e
    rw [e] at hw
    have := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hw'.1) hr.le
    linarith
  have low2 : r * σ (u, v) - h - r * Φ (u, v) ≤ p' y' := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hlim2 : Tendsto (fun w => r * σ (τ w) - h - r * Φ (τ w))
        (𝓝[Ioi (p x') ×ˢ Ioi (p y')] (p x', p y'))
        (𝓝 (r * σ (u, v) - h - r * Φ (u, v))) :=
      ((hcσ.const_mul r).sub_const h).sub (hcont.const_mul r)
    refine le_of_tendsto hlim2 ?_
    filter_upwards [hp.lowG x' y' hx hxy hy ε hε, hlim.eventually hres] with w hw hw'
    have e := (hid (τ w)).2
    rw [(hτinv w).1, (hτinv w).2] at e
    rw [e] at hw
    have := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hw'.2) hr.le
    linarith
  rw [← hσ0]
  have key : ∀ z : ℝ, r * σ (u, v) - h - r * Φ (u, v) ≤ z →
      z ≤ r * σ (u, v) - h + r * Φ (u, v) → |(z + h) / r - σ (u, v)| ≤ Φ (u, v) := by
    intro z h1 h2
    rw [abs_sub_le_iff, sub_le_iff_le_add', div_le_iff₀ hr, sub_le_comm, le_div_iff₀ hr]
    constructor <;> nlinarith
  exact ⟨key _ low1 up1, key _ low2 up2⟩

end Ends

/-! ### Arithmetic -/

/-- A logarithm is eventually below any line. -/
lemma UpperPiece_loglin {a X : ℝ} (ha : 0 ≤ a) (hX : 0 ≤ X) :
    a * (1 + Real.log (2 + X)) ≤ X / 2 + (1 + a * Real.log (2 + 4 * a)) := by
  have h1 := Real.log_le_sub_one_of_pos (x := (2 + X) / (2 + 4 * a)) (by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h1
  have h2 : a * ((2 + X) / (2 + 4 * a)) ≤ (2 + X) / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 ha]

/-- `log (a b) <= log a' + log b'` with constants: the only form used below. -/
lemma UpperPiece_logmul {z w c : ℝ} (hz : 0 < z) (hw : 0 < w) (hc : 0 < c) (hle : z ≤ c * w) :
    Real.log z ≤ Real.log c + Real.log w := by
  rw [← Real.log_mul hc.ne' hw.ne']
  exact Real.log_le_log hz hle

set_option maxHeartbeats 800000 in
/-- The deterministic part of step 1: `v i` are the normalized derivatives at the four points,
`σ i` the chord slopes, `ε + τ` the relative length before the third piece. -/
lemma UpperPiece_core {C₆ C₇ c₀ C₄ K N θ B Q e X ε τ x1 x2 v0 v1 v2 v3 s1 s2 s3 J E2 : ℝ}
    (hC₆ : 0 < C₆) (hC₇ : 0 < C₇) (hc₀ : 0 < c₀)
    (hK : K = 10 * C₆ + 10 * C₇ + 1) (hN : N = max C₄ (Real.exp (max 1 (18 * K / c₀))))
    (hθ : 0 < θ) (hB : 0 ≤ B) (hQ0 : 0 ≤ Q)
    (hθN : 100 * K * (θ * (N + 1)) ≤ 1 / 8) (hθB : 100 * K * (θ * B) ≤ 1 / 8)
    (hθQ : 100 * K * (θ * Q) ≤ 1 / 8) (hQ : 12 * K * B ≤ Q)
    (he : 0 ≤ e) (he1 : e ≤ 1 / 8)
    (hε : 0 ≤ ε) (hεθ : ε ≤ θ) (hτ : 0 ≤ τ) (hτθ : τ ≤ θ)
    (hx1 : x1 = e + ε * s1) (hx2 : x2 = x1 + τ * s2) (hX : X - x2 = (1 - ε - τ) * s3)
    (h01 : |v0 - s1| ≤ C₆ * (1 + Real.log (2 + (e + |x1|))))
    (h11 : |v1 - s1| ≤ C₆ * (1 + Real.log (2 + (e + |x1|))))
    (h12 : |v1 - s2| ≤ E2) (h22 : |v2 - s2| ≤ E2)
    (hE2 : E2 ≤ C₇ * (B + 6 + Real.log (2 + (|x1| + |x2|))))
    (hsm : |x1| < 1 → |x2| < 1 → |v1 - s2| ≤ C₇ ∧ |v2 - s2| ≤ C₇)
    (h23 : |v2 - s3| ≤ C₆ * (1 + Real.log (2 + (|x2| + |X|))))
    (h33 : |v3 - s3| ≤ C₆ * (1 + Real.log (2 + (|x2| + |X|))))
    (hJ : 0 ≤ v3 + J)
    (htail : X ≤ -C₄ → X + J ≤ -c₀ * Real.log (2 + |X|) ^ 2) :
    -v0 ≤ N + 2 + 3 * K * (1 + Real.log (2 + N)) + 3 * K * Real.log (2 + 4 * (3 * K)) := by
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hN0 : 0 < N := hN ▸ lt_max_of_lt_right (Real.exp_pos _)
  have hθ8 : θ ≤ 1 / 8 := by
    have h1 : θ * 1 ≤ θ * (N + 1) := by gcongr; linarith
    have h2 : 1 * (θ * (N + 1)) ≤ 100 * K * (θ * (N + 1)) := by gcongr; linarith
    linarith
  set l := Real.log (2 + |X|) with hl
  have hl0 : 0 ≤ l := Real.log_nonneg (by have := abs_nonneg X; linarith)
  set Y := |x1| + |x2| with hY
  have hY0 : 0 ≤ Y := by positivity
  set E1 := C₆ * (1 + Real.log (2 + (e + |x1|))) with hE1
  set E3 := C₆ * (1 + Real.log (2 + (|x2| + |X|))) with hE3
  have hE10 : 0 ≤ E1 := (abs_nonneg _).trans h01
  have hE30 : 0 ≤ E3 := (abs_nonneg _).trans h23
  -- chord slopes against the whole slope
  have hslopes : ∀ E : ℝ, |v1 - s2| ≤ E → |v2 - s2| ≤ E →
      |s1 - (X - e)| ≤ 2 * (E1 + E + E3) ∧ |s2 - (X - e)| ≤ 2 * (E1 + E + E3) ∧
      |s3 - (X - e)| ≤ 2 * (ε + τ) * (E1 + E + E3) := by
    intro E g1 g2
    have hE0 : 0 ≤ E := (abs_nonneg _).trans g1
    have d12 : |s1 - s2| ≤ E1 + E := by
      have := abs_sub_le s1 v1 s2
      rw [abs_sub_comm s1 v1] at this
      linarith
    have d23 : |s2 - s3| ≤ E + E3 := by
      have := abs_sub_le s2 v2 s3
      rw [abs_sub_comm s2 v2] at this
      linarith
    have d13 : |s1 - s3| ≤ E1 + 2 * E + E3 := by
      have := abs_sub_le s1 s2 s3
      linarith
    have hw : X - e = ε * s1 + τ * s2 + (1 - ε - τ) * s3 := by
      rw [← hX, hx2, hx1]; ring
    have hρ : 0 ≤ 1 - ε - τ := by linarith
    have comb : ∀ (b1 b2 b3 M : ℝ), |b1| ≤ M → |b2| ≤ M → |b3| ≤ M →
        |ε * b1 + τ * b2 + (1 - ε - τ) * b3| ≤ M := by
      intro b1 b2 b3 M m1 m2 m3
      calc |ε * b1 + τ * b2 + (1 - ε - τ) * b3|
          ≤ |ε * b1| + |τ * b2| + |(1 - ε - τ) * b3| := abs_add_three _ _ _
        _ = ε * |b1| + τ * |b2| + (1 - ε - τ) * |b3| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hε, abs_of_nonneg hτ, abs_of_nonneg hρ]
        _ ≤ ε * M + τ * M + (1 - ε - τ) * M := by
            gcongr
        _ = M := by ring
    have hz : ∀ t : ℝ, |t - t| ≤ 2 * (E1 + E + E3) := by
      intro t; rw [sub_self, abs_zero]; positivity
    refine ⟨?_, ?_, ?_⟩
    · have e1 : s1 - (X - e) = ε * (s1 - s1) + τ * (s1 - s2) + (1 - ε - τ) * (s1 - s3) := by
        rw [hw]; ring
      rw [e1]
      exact comb _ _ _ _ (hz _) (by linarith) (by linarith)
    · have e2 : s2 - (X - e) = ε * (s2 - s1) + τ * (s2 - s2) + (1 - ε - τ) * (s2 - s3) := by
        rw [hw]; ring
      rw [e2]
      exact comb _ _ _ _ (by rw [abs_sub_comm]; linarith) (hz _) (by linarith)
    · have e3 : s3 - (X - e) = ε * (s3 - s1) + τ * (s3 - s2) := by
        rw [hw]; ring
      have m1 : |s3 - s1| ≤ 2 * (E1 + E + E3) := by rw [abs_sub_comm]; linarith
      have m2 : |s3 - s2| ≤ 2 * (E1 + E + E3) := by rw [abs_sub_comm]; linarith
      rw [e3]
      calc |ε * (s3 - s1) + τ * (s3 - s2)| ≤ |ε * (s3 - s1)| + |τ * (s3 - s2)| := abs_add_le _ _
        _ = ε * |s3 - s1| + τ * |s3 - s2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hε, abs_of_nonneg hτ]
        _ ≤ ε * (2 * (E1 + E + E3)) + τ * (2 * (E1 + E + E3)) := by gcongr
        _ = 2 * (ε + τ) * (E1 + E + E3) := by ring
  obtain ⟨g1, g2, -⟩ := hslopes E2 h12 h22
  have hE20 : 0 ≤ E2 := (abs_nonneg _).trans h12
  set S := E1 + E2 + E3 with hS
  have hS0 : 0 ≤ S := by positivity
  -- first bounds on the errors, linear in `Y`
  have hXa : 0 ≤ |X| := abs_nonneg X
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) two_pos; linarith
  have hlin : ∀ z w : ℝ, 0 ≤ z → 2 ≤ w → Real.log (w + z) ≤ Real.log w + z / 2 := by
    intro z w hz hw
    have hw0 : (0 : ℝ) < w := by linarith
    have h1 := Real.log_le_sub_one_of_pos (x := (w + z) / w) (by positivity)
    rw [Real.log_div (by positivity) hw0.ne'] at h1
    have h2 : (w + z) / w - 1 = z / w := by field_simp; ring
    have h3 : z / w ≤ z / 2 := by gcongr
    linarith
  have hx1Y : |x1| ≤ Y := le_add_of_nonneg_right (abs_nonneg _)
  have hx2Y : |x2| ≤ Y := le_add_of_nonneg_left (abs_nonneg _)
  have h2X : Real.log 2 ≤ l := Real.log_le_log two_pos (by linarith)
  have hE1a : E1 ≤ C₆ * (2 + l + Y) := by
    refine mul_le_mul_of_nonneg_left ?_ hC₆.le
    have h1 := hlin (e + |x1|) 2 (by positivity) le_rfl
    have := abs_nonneg x1
    linarith
  have hE3a : E3 ≤ C₆ * (1 + l + Y) := by
    refine mul_le_mul_of_nonneg_left ?_ hC₆.le
    have h1 := hlin |x2| (2 + |X|) (abs_nonneg _) (by linarith)
    rw [show 2 + |X| + |x2| = 2 + (|x2| + |X|) by ring] at h1
    have := abs_nonneg x2
    linarith
  have hE2a : E2 ≤ C₇ * (B + 7 + Y) := by
    refine hE2.trans (mul_le_mul_of_nonneg_left ?_ hC₇.le)
    have h1 := hlin Y 2 hY0 le_rfl
    linarith
  have hSa : S ≤ K * (1 + l + B + Y) := by
    have key : C₆ * (2 + l + Y) + C₇ * (B + 7 + Y) + C₆ * (1 + l + Y)
        ≤ K * (1 + l + B + Y) := by
      rw [hK]
      linarith [mul_nonneg hC₆.le hl0, mul_nonneg hC₆.le hB, mul_nonneg hC₆.le hY0,
        mul_nonneg hC₇.le hl0, mul_nonneg hC₇.le hB, mul_nonneg hC₇.le hY0]
    linarith
  have hθ0 := hθ.le
  -- the two intermediate positions
  have hb1 : |s1| ≤ |X| + e + 2 * S := by
    have := abs_sub_abs_le_abs_sub s1 (X - e)
    have := abs_sub X e
    rw [abs_of_nonneg he] at this
    linarith
  have hb2 : |s2| ≤ |X| + e + 2 * S := by
    have := abs_sub_abs_le_abs_sub s2 (X - e)
    have := abs_sub X e
    rw [abs_of_nonneg he] at this
    linarith
  have hYS : Y ≤ 2 * e + 4 * θ * (|X| + e + 2 * S) := by
    have a1 : |x1| ≤ e + θ * (|X| + e + 2 * S) := by
      rw [hx1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg he, abs_of_nonneg hε]
      gcongr
    have a2 : |x2| ≤ |x1| + θ * (|X| + e + 2 * S) := by
      rw [hx2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hτ]
      gcongr
    have : 0 ≤ θ * (|X| + e + 2 * S) := by positivity
    linarith
  have hlX : l ≤ 1 + |X| := by
    have := Real.log_le_sub_one_of_pos (x := 2 + |X|) (by positivity)
    linarith
  -- absorb `Y`
  have hθK : 100 * (θ * K) ≤ 1 := by
    have h1 : θ * 1 ≤ θ * (N + 1) := by gcongr; linarith
    have h2 : K * (θ * 1) ≤ K * (θ * (N + 1)) := by gcongr
    linarith
  have hlX : l ≤ 1 + |X| := by
    have := Real.log_le_sub_one_of_pos (x := 2 + |X|) (by positivity)
    linarith
  have hY1 : Y ≤ 4 * e + 100 * K * (θ * (|X| + 1 + B)) := by
    have h1 : θ * S ≤ θ * (K * (1 + l + B + Y)) := by gcongr
    have h2 : θ * K * Y ≤ 1 / 100 * Y := by gcongr; linarith
    have h3 : θ * K * l ≤ θ * K * (1 + |X|) := by gcongr
    have h4 : θ * e ≤ θ * (1 / 8) := by gcongr
    have h5 : θ * 1 ≤ θ * K := by gcongr
    have h6 : θ * |X| * 1 ≤ θ * |X| * K := by gcongr
    linarith [mul_nonneg hθ0 hXa, mul_nonneg (mul_nonneg hθ0 hK0.le) hXa,
      mul_nonneg (mul_nonneg hθ0 hK0.le) hB, mul_nonneg hθ0 hK0.le]
  -- the errors are logarithmic once `Y <= 2 + |X|`
  have hθKone : 100 * K * θ ≤ 1 := by linarith
  have hY2 : Y ≤ 2 + |X| := by
    have h1 : 100 * K * θ * |X| ≤ 1 * |X| := by gcongr
    have e1 : 100 * K * (θ * (|X| + 1 + B))
        = 100 * K * θ * |X| + 100 * K * θ + 100 * K * (θ * B) := by ring
    rw [e1] at hY1
    linarith
  have hlogY : ∀ z w : ℝ, 0 < z → z ≤ 3 * (2 + |X|) → w = Real.log z → w ≤ 2 + l := by
    intro z w hz hle hw
    have h1 := UpperPiece_logmul hz (w := 2 + |X|) (by positivity) (c := 3) (by norm_num) hle
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (x := 3) (by norm_num); linarith
    linarith
  have hE1b : E1 ≤ C₆ * (3 + l) := by
    refine mul_le_mul_of_nonneg_left ?_ hC₆.le
    have := hlogY (2 + (e + |x1|)) _ (by positivity) (by linarith) rfl
    linarith
  have hE3b : E3 ≤ C₆ * (3 + l) := by
    refine mul_le_mul_of_nonneg_left ?_ hC₆.le
    have := hlogY (2 + (|x2| + |X|)) _ (by positivity) (by linarith) rfl
    linarith
  have hE2b : E2 ≤ C₇ * (B + 8 + l) := by
    refine hE2.trans (mul_le_mul_of_nonneg_left ?_ hC₇.le)
    have := hlogY (2 + Y) _ (by positivity) (by linarith) rfl
    linarith
  -- the position at `R` is bounded below
  have hθ1 : θ ≤ 1 := by linarith
  have hXlow : -N ≤ X := by
    have h3 : |s3 - (X - e)| ≤ 2 * (ε + τ) * S := (hslopes E2 h12 h22).2.2
    have hSb : S ≤ K * (1 + l) + K * B := by
      have key : C₆ * (3 + l) + C₇ * (B + 8 + l) + C₆ * (3 + l) ≤ K * (1 + l) + K * B := by
        rw [hK]
        linarith [mul_nonneg hC₆.le hl0, mul_nonneg hC₆.le hB, mul_nonneg hC₇.le hl0,
          mul_nonneg hC₇.le hB]
      linarith
    have h4 : 2 * (ε + τ) * S ≤ 6 * K * (1 + l) := by
      have h5 : 2 * (ε + τ) * S ≤ 4 * θ * (K * (1 + l) + K * B) :=
        mul_le_mul (by linarith) hSb hS0 (by positivity)
      have h6 : θ * (K * (1 + l)) ≤ 1 / 8 * (K * (1 + l)) :=
        mul_le_mul_of_nonneg_right hθ8 (by positivity)
      have h7 : K * 1 ≤ K * (1 + l) := by gcongr; linarith
      have h8 : K * (θ * B) = θ * (K * B) := by ring
      linarith
    have h8 : E3 ≤ 3 * C₆ * (1 + l) := by
      have h1 := mul_nonneg hC₆.le hl0
      linarith
    have hv3 : v3 ≤ X - e + 9 * K * (1 + l) := by
      have a1 := (le_abs_self _).trans h33
      have a2 := (le_abs_self _).trans h3
      have a3 : 3 * C₆ * (1 + l) ≤ 3 * K * (1 + l) := by gcongr; linarith
      linarith
    by_contra hcon
    push Not at hcon
    have hC4 : C₄ ≤ N := hN ▸ le_max_left _ _
    have ht := htail (by linarith)
    have hXn : X < 0 := by linarith
    have hbig : max 1 (18 * K / c₀) < l := by
      rw [hl, Real.lt_log_iff_exp_lt (by positivity), abs_of_neg hXn]
      have : Real.exp (max 1 (18 * K / c₀)) ≤ N := hN ▸ le_max_right _ _
      linarith
    have hl1 : 1 < l := (le_max_left _ _).trans_lt hbig
    have hl2 : 18 * K < l * c₀ := (div_lt_iff₀ hc₀).1 ((le_max_right _ _).trans_lt hbig)
    have h9 : c₀ * l ^ 2 ≤ 9 * K * (1 + l) := by linarith
    have h10 : 9 * K * (1 + l) ≤ 9 * K * (2 * l) := by gcongr; linarith
    have h11 : 18 * K * l < l * c₀ * l := mul_lt_mul_of_pos_right hl2 (by linarith)
    linarith
  -- the near response
  have hlogN : X ≤ 0 → l ≤ Real.log (2 + N) := by
    intro h
    refine Real.log_le_log (by positivity) ?_
    rw [abs_of_nonpos h]; linarith
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 3 * K := ⟨_, rfl⟩
  rw [← ha₀]
  have ha0 : 0 ≤ a₀ := by rw [ha₀]; positivity
  have hlogN0 : 0 ≤ Real.log (2 + N) := Real.log_nonneg (by linarith)
  have hlog4 : 0 ≤ a₀ * Real.log (2 + 4 * a₀) :=
    mul_nonneg ha0 (Real.log_nonneg (by linarith))
  have hfinal : ∀ T : ℝ, -v0 ≤ -X + 1 + a₀ * (1 + l) + T →
      (0 < X → -X / 2 + T ≤ 0) → (X ≤ 0 → T ≤ 0) →
      -v0 ≤ N + 2 + a₀ * (1 + Real.log (2 + N)) + a₀ * Real.log (2 + 4 * a₀) := by
    intro T h1 h2 h3
    rcases le_or_gt X 0 with h | h
    · have h4 : a₀ * (1 + l) ≤ a₀ * (1 + Real.log (2 + N)) := by
        gcongr; exact hlogN h
      have := h3 h
      linarith
    · have h4 := UpperPiece_loglin ha0 h.le
      rw [show l = Real.log (2 + X) by rw [hl, abs_of_pos h]]  at h1
      have := h2 h
      have : 0 ≤ a₀ * (1 + Real.log (2 + N)) := mul_nonneg ha0 (by linarith)
      linarith
  have hv0 : ∀ E : ℝ, |v1 - s2| ≤ E → |v2 - s2| ≤ E → -v0 ≤ -X + e + 3 * (E1 + E + E3) := by
    intro E k1 k2
    have a1 := (neg_le_abs _).trans ((hslopes E k1 k2).1)
    have a2 := (neg_le_abs _).trans h01
    have : 0 ≤ E := (abs_nonneg _).trans k1
    linarith
  rcases le_or_gt X Q with hXQ | hXQ
  · -- the intermediate positions are in the unit box
    have h1 : |x1| + |x2| < 1 := by
      have hXabs : |X| ≤ N + Q := abs_le.2 ⟨by linarith, by linarith⟩
      have h2 : θ * (|X| + 1 + B) ≤ θ * (N + 1) + θ * Q + θ * B := by
        have : θ * (|X| + 1 + B) ≤ θ * ((N + 1) + Q + B) :=
          mul_le_mul_of_nonneg_left (by linarith) hθ.le
        linarith
      have h3 : 100 * K * (θ * (|X| + 1 + B))
          ≤ 100 * K * (θ * (N + 1) + θ * Q + θ * B) := by gcongr
      linarith
    obtain ⟨k1, k2⟩ := hsm (by have := abs_nonneg x2; linarith) (by have := abs_nonneg x1; linarith)
    have := hv0 C₇ k1 k2
    refine hfinal 0 ?_ (fun h => by linarith) (fun _ => le_rfl)
    have hsum : 3 * (E1 + C₇ + E3) ≤ a₀ * (1 + l) := by
      have key : 3 * (C₆ * (3 + l) + C₇ + C₆ * (3 + l)) ≤ a₀ * (1 + l) := by
        rw [ha₀, hK]
        linarith [mul_nonneg hC₆.le hl0, mul_nonneg hC₇.le hl0]
      linarith
    linarith
  · have := hv0 E2 h12 h22
    have hKB : 0 ≤ K * B := by positivity
    refine hfinal (3 * K * B) ?_ (fun h => by linarith) (fun h => by linarith)
    have hsum : 3 * S ≤ a₀ * (1 + l) + 3 * K * B := by
      have key : 3 * (C₆ * (3 + l) + C₇ * (B + 8 + l) + C₆ * (3 + l))
          ≤ a₀ * (1 + l) + 3 * K * B := by
        rw [ha₀, hK]
        linarith [mul_nonneg hC₆.le hl0, mul_nonneg hC₇.le hl0, mul_nonneg hC₆.le hB,
          mul_nonneg hC₇.le hB]
      linarith
    linarith

/-- A positive power is small near zero. -/
lemma UpperPiece_small (C : ℝ) {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), C * θ ^ p ≤ ε := by
  have h1 : Tendsto (fun θ : ℝ => C * θ ^ p) (𝓝[>] 0) (𝓝 (C * (0 : ℝ) ^ p)) :=
    (((Real.continuous_rpow_const hp.le).tendsto 0).const_mul C).mono_left nhdsWithin_le_nhds
  rw [Real.zero_rpow hp.ne', mul_zero] at h1
  exact h1.eventually (eventually_le_nhds hε)

/-- The logarithm of `records:eq:crude` at small `θ`. -/
lemma UpperPiece_crude {θ Y : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hY : 0 ≤ Y) :
    θ ^ (9 / 20 : ℝ) * Real.log (2 + Y / θ ^ (31 / 20 : ℝ)) ≤ 6 + Real.log (2 + Y) := by
  have hp : 0 < θ ^ (31 / 20 : ℝ) := Real.rpow_pos_of_pos hθ _
  have hp1 : θ ^ (31 / 20 : ℝ) ≤ 1 := Real.rpow_le_one hθ.le hθ1 (by norm_num)
  have hb : 0 < θ ^ (9 / 20 : ℝ) := Real.rpow_pos_of_pos hθ _
  have hb1 : θ ^ (9 / 20 : ℝ) ≤ 1 := Real.rpow_le_one hθ.le hθ1 (by norm_num)
  have h1 : Real.log (2 + Y / θ ^ (31 / 20 : ℝ))
      ≤ Real.log (2 + Y) - (31 / 20) * Real.log θ := by
    rw [← Real.log_rpow hθ, ← Real.log_div (by positivity) hp.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [le_div_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    linarith
  -- `θ^b log (1/θ) <= 1/b`
  have h2 : θ ^ (9 / 20 : ℝ) * (-Real.log θ) ≤ 20 / 9 := by
    have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 hb)
    rw [Real.log_inv, Real.log_rpow hθ] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hb.le
    rw [mul_sub, mul_inv_cancel₀ hb.ne', mul_one] at h4
    linarith
  have h5 : 0 ≤ Real.log (2 + Y) := Real.log_nonneg (by linarith)
  have h6 : θ ^ (9 / 20 : ℝ) * Real.log (2 + Y) ≤ 1 * Real.log (2 + Y) :=
    mul_le_mul_of_nonneg_right hb1 h5
  have h7 := mul_le_mul_of_nonneg_left h1 hb.le
  linarith

/-- The size of `B = k θ^b`. -/
lemma UpperPiece_kOf {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    (kOf θ : ℝ) * θ ^ (9 / 20 : ℝ) ≤ 2 * θ ^ (-(53 / 60) : ℝ) := by
  have h1 : (1 : ℝ) ≤ θ ^ (-(4 / 3) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hθ hθ1 (by norm_num)
  have h2 : (kOf θ : ℝ) ≤ 2 * θ ^ (-(4 / 3) : ℝ) := by
    have := (Nat.ceil_lt_add_one (zero_le_one.trans h1)).le
    unfold kOf
    linarith
  refine (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hθ.le _)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hθ]
  norm_num

set_option maxHeartbeats 800000 in
theorem UpperPiece_holds : UpperPiece := by
  intro Ω _ P _ F G q κ hU A₀ c₀ C₄ C₆ C₇ _ hc₀ _ hC₆ hC₇
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 10 * C₆ + 10 * C₇ + 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = max C₄ (Real.exp (max 1 (18 * K / c₀))) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  have hN0 : 0 < N := hN ▸ lt_max_of_lt_right (Real.exp_pos _)
  have hlogN : 0 ≤ Real.log (2 + N) := Real.log_nonneg (by linarith)
  have hlogK : 0 ≤ Real.log (2 + 4 * (3 * K)) := Real.log_nonneg (by linarith)
  refine ⟨N + 2 + 3 * K * (1 + Real.log (2 + N)) + 3 * K * Real.log (2 + 4 * (3 * K)),
    by positivity, ?_⟩
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ≤ 1 ∧ 100 * K * (N + 1) * θ ^ (1 : ℝ) ≤ 1 / 8 ∧
      200 * K * θ ^ (7 / 60 : ℝ) ≤ 1 / 8 ∧ 100 * K * θ ^ (1 / 20 : ℝ) ≤ 1 / 8 ∧
      24 * K * θ ^ (1 / 15 : ℝ) ≤ 1 := by
    refine ((eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds).and
      ((UpperPiece_small _ one_pos (by norm_num)).and
      ((UpperPiece_small _ (by norm_num) (by norm_num)).and
      ((UpperPiece_small _ (by norm_num) (by norm_num)).and
      (UpperPiece_small _ (by norm_num) one_pos))))
  obtain ⟨θ₀, hθ₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  refine ⟨θ₀, hθ₀, fun θ hθq hθle => ?_⟩
  have hθ : (0 : ℝ) < θ := by exact_mod_cast hθq
  obtain ⟨hθ1, c1, c2, c3, c4⟩ := hsub ⟨hθ, hθle⟩
  rw [Real.rpow_one] at c1
  -- the conditions of the core lemma
  have hθN : 100 * K * ((θ : ℝ) * (N + 1)) ≤ 1 / 8 := by linarith
  have hkB := UpperPiece_kOf hθ hθ1
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = (kOf (θ : ℝ) : ℝ) * (θ : ℝ) ^ (9 / 20 : ℝ) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = (θ : ℝ) ^ (-(19 / 20) : ℝ) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQdef]; positivity
  have hθB : 100 * K * ((θ : ℝ) * B) ≤ 1 / 8 := by
    have h1 : (θ : ℝ) * B ≤ 2 * (θ : ℝ) ^ (7 / 60 : ℝ) := by
      rw [hBdef]
      refine (mul_le_mul_of_nonneg_left hkB hθ.le).trans_eq ?_
      rw [show (7 / 60 : ℝ) = 1 + (-(53 / 60)) by norm_num, Real.rpow_add hθ, Real.rpow_one]
      ring
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 100 * K by positivity)
    linarith
  have hθQ : 100 * K * ((θ : ℝ) * Q) ≤ 1 / 8 := by
    have h1 : (θ : ℝ) * Q = (θ : ℝ) ^ (1 / 20 : ℝ) := by
      rw [hQdef, show (1 / 20 : ℝ) = 1 + (-(19 / 20)) by norm_num, Real.rpow_add hθ,
        Real.rpow_one]
    rw [h1]; exact c3
  have hQ : 12 * K * B ≤ Q := by
    have h1 : (θ : ℝ) ^ (-(53 / 60) : ℝ) = Q * (θ : ℝ) ^ (1 / 15 : ℝ) := by
      rw [hQdef, ← Real.rpow_add hθ]; norm_num
    have h2 : 12 * K * B ≤ 12 * K * (2 * (Q * (θ : ℝ) ^ (1 / 15 : ℝ))) := by
      rw [← h1, hBdef]
      exact mul_le_mul_of_nonneg_left hkB (by positivity)
    have h3 := mul_le_mul_of_nonneg_left c4 hQ0
    linarith
  refine ⟨max 4 (⌈(θ : ℝ)⁻¹⌉₊ + 1), fun L hL j hj => ?_⟩
  have hL4 : 4 ≤ L := (le_max_left _ _).trans hL
  have hLθ : (θ : ℝ)⁻¹ ≤ L := by
    have h1 : ⌈(θ : ℝ)⁻¹⌉₊ ≤ L := (Nat.le_succ _).trans ((le_max_right _ _).trans hL)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hj16 : j ≤ L / 16 := (Finset.mem_Icc.1 hj).2
  filter_upwards [hU.family.path] with ω hpath
  intro r T s b hr1 hr2 hT h hFirst hCrude hSmall hThird hTail e he0 he
  obtain ⟨R, hR⟩ : ∃ R : ℚ, R = dyad j := ⟨_, rfl⟩
  have hR0q : 0 < R := by rw [hR]; unfold dyad; positivity
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR0q
  have hR1 : (R : ℝ) ≤ 1 := by
    rw [hR]; unfold dyad; push_cast
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hqR : 0 < q R := hU.family.q_pos _ hR0
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Dq q (R : ℝ) := ⟨_, rfl⟩
  have hD' : D = (R : ℝ) * q R := hD
  have hD0 : 0 < D := by rw [hD']; positivity
  have hRh : (s : ℝ) - R * h = x0 F q A₀ R T s b ω := by
    have : h = (s - x0 F q A₀ R T s b ω) / R := by
      show h0 F q A₀ (dyad j) T s b ω = _
      rw [← hR]; rfl
    rw [this]
    field_simp
    ring
  unfold First at hFirst
  unfold Third at hThird
  unfold TailCond at hTail
  rw [← hR] at hr1 hr2 hT hFirst hThird hTail he hCrude hSmall
  rw [← hD] at hFirst hThird hCrude hSmall he
  have hh : h = h0 F q A₀ R T s b ω := by
    show h0 F q A₀ (dyad j) T s b ω = _
    rw [hR]
  -- the three lengths
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ((L : ℝ) ^ 10)⁻¹ := ⟨_, rfl⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεθ : ε ≤ θ := by
    have h1 : (θ : ℝ)⁻¹ ≤ (L : ℝ) ^ 10 :=
      hLθ.trans (le_self_pow₀ (by exact_mod_cast (show 1 ≤ L by omega)) (by norm_num))
    rw [hε]
    exact inv_le_of_inv_le₀ hθ h1
  have hc1 : (cut1 L j : ℝ) = ε * R := by
    unfold cut1; rw [← hR, hε]; push_cast; ring
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (r : ℝ) / R := ⟨_, rfl⟩
  have hr1' : (θ : ℝ) / 2 ≤ (r : ℝ) / R := by exact_mod_cast hr1
  have hr2' : (r : ℝ) / R ≤ θ := by exact_mod_cast hr2
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  have hτθ : τ ≤ θ := by rw [hτ]; exact hr2'
  have hrR : (r : ℝ) = τ * R := by rw [hτ, div_mul_cancel₀ _ hR0.ne']
  have hθ8 : (θ : ℝ) ≤ 1 / 8 := by
    have h1 : (θ : ℝ) * 1 ≤ θ * (N + 1) := mul_le_mul_of_nonneg_left (by linarith) hθ.le
    have h2 : 1 * ((θ : ℝ) * (N + 1)) ≤ 100 * K * (θ * (N + 1)) :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (by positivity)
    linarith
  have hρ : 0 < 1 - ε - τ := by linarith
  have q1 : (0 : ℚ) < cut1 L j := by
    have : (0 : ℝ) < (cut1 L j : ℝ) := by rw [hc1]; positivity
    exact_mod_cast this
  have q2 : cut1 L j < cut1 L j + r := by
    have : (0 : ℝ) < (r : ℝ) := by rw [hrR]; positivity
    have : (0 : ℚ) < r := by exact_mod_cast this
    linarith
  have q3 : cut1 L j + r < R := by
    have : (cut1 L j : ℝ) + r < R := by
      rw [hc1, hrR]
      have := mul_pos hρ hR0
      linarith
    exact_mod_cast this
  have q4 : (0 : ℚ) < T := by linarith
  -- `e` is small
  have he8 : e ≤ 1 / 8 := by
    have hqge : (R : ℝ) ≤ q R := by
      have h1 := (hU.ratio (R : ℝ) 1 hR0 hR1).1
      rw [hU.one, div_one, div_one] at h1
      refine le_trans ?_ h1
      conv_lhs => rw [← Real.rpow_one (R : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_ge hR0 hR1 (by norm_num)
    have h2 : ((1 : ℝ) / 2) ^ (2 * j) ≤ D := by
      have h3 : (R : ℝ) = (1 / 2) ^ j := by rw [hR]; unfold dyad; push_cast; rfl
      rw [hD', two_mul, pow_add, ← h3]
      exact mul_le_mul_of_nonneg_left hqge hR0.le
    have h4 : (2 : ℝ) ^ (-(L : ℤ)) = (1 / 2) ^ L := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    refine he.trans ?_
    rw [h4, div_le_iff₀ hD0]
    have h5 : ((1 : ℝ) / 2) ^ L ≤ (1 / 2) ^ (3 + 2 * j) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_add] at h5
    have h6 : ((1 : ℝ) / 2) ^ 3 = 1 / 8 := by norm_num
    rw [h6] at h5
    linarith
  -- the path and its positions at the cuts
  obtain ⟨p, p', hp, -⟩ := hpath 0 T q4 (s + e * D) b
  obtain ⟨x1, hx1⟩ : ∃ x1 : ℝ, x1 = (p (cut1 L j : ℚ) - (s - (cut1 L j : ℚ) * h)) / D :=
    ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x2 : ℝ,
      x2 = (p ((cut1 L j + r : ℚ) : ℝ) - (s - ((cut1 L j + r : ℚ) : ℝ) * h)) / D := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (p (R : ℝ) - (s - R * h)) / D := ⟨_, rfl⟩
  have e1 : p (cut1 L j : ℚ) = s - (cut1 L j : ℚ) * h + x1 * D := by
    rw [hx1, div_mul_cancel₀ _ hD0.ne']; ring
  have e2 : p ((cut1 L j + r : ℚ) : ℝ) = s - ((cut1 L j + r : ℚ) : ℝ) * h + x2 * D := by
    rw [hx2, div_mul_cancel₀ _ hD0.ne']; ring
  have e3 : p (R : ℝ) = s - R * h + X * D := by
    rw [hX, div_mul_cancel₀ _ hD0.ne']; ring
  have e0 : p ((0 : ℚ) : ℝ) = s - ((0 : ℚ) : ℝ) * h + e * D := by
    rw [hp.left]; simp
  have hLam : ∀ w : ℝ × ℝ, ContinuousAt (fun z : ℝ × ℝ => C₆ * Lam (|z.1| + |z.2|)) w := by
    intro w
    unfold Lam
    refine continuousAt_const.mul (continuousAt_const.add (ContinuousAt.log (by fun_prop) ?_))
    positivity
  -- first piece
  have P1 := UpperPiece_ends hp 0 (cut1 L j) le_rfl q1 (by linarith) (D := D) (r := q R)
    (h := h) (s := s) (lam := ε) (u := e) (v := x1) hD0 hqR
    (by rw [Rat.cast_zero, sub_zero, hc1, hD']; field_simp) e0 e1
    (fun z => C₆ * Lam (|z.1| + |z.2|)) (hLam _)
    (Eventually.of_forall fun z => hFirst z.1 z.2)
  -- third piece
  have P3 := UpperPiece_ends hp (cut1 L j + r) R (by linarith) q3 hT.le (D := D) (r := q R)
    (h := h) (s := s) (lam := 1 - ε - τ) (u := x2) (v := X) hD0 hqR
    (by
      have : (R : ℝ) - ((cut1 L j + r : ℚ) : ℝ) = (1 - ε - τ) * R := by
        push_cast; rw [hc1, hrR]; ring
      rw [this, hD']; field_simp) e2 e3
    (fun z => C₆ * Lam (|z.1| + |z.2|)) (hLam _)
    (Eventually.of_forall fun z => hThird z.1 z.2)
  -- second piece, with the crude and with the small bound
  have hlen2 : D / (((cut1 L j + r : ℚ) : ℝ) - (cut1 L j : ℚ)) = q R / τ := by
    have : ((cut1 L j + r : ℚ) : ℝ) - (cut1 L j : ℚ) = τ * R := by
      push_cast; rw [hrR]; ring
    rw [this, hD']; field_simp
  have P2 := UpperPiece_ends hp (cut1 L j) (cut1 L j + r) q1.le q2 (by linarith) (D := D)
    (r := q R) (h := h) (s := s) (lam := τ) (u := x1) (v := x2) hD0 hqR hlen2 e1 e2
    (fun z => C₇ * (θ : ℝ) ^ (9 / 20 : ℝ)
      * (kOf (θ : ℝ) + Real.log (2 + (|z.1| + |z.2|) / (θ : ℝ) ^ (31 / 20 : ℝ))))
    (by
      refine continuousAt_const.mul (continuousAt_const.add (ContinuousAt.log (by fun_prop) ?_))
      positivity)
    (Eventually.of_forall fun z => hCrude z.1 z.2)
  have P2s : |x1| < 1 → |x2| < 1 →
      |(p' (cut1 L j : ℚ) + h) / q R - (x2 - x1) / τ| ≤ C₇ ∧
        |(p' ((cut1 L j + r : ℚ) : ℝ) + h) / q R - (x2 - x1) / τ| ≤ C₇ := by
    intro a1 a2
    refine UpperPiece_ends hp (cut1 L j) (cut1 L j + r) q1.le q2 (by linarith) (D := D)
      (r := q R) (h := h) (s := s) (lam := τ) (u := x1) (v := x2) hD0 hqR hlen2 e1 e2
      (fun _ => C₇) continuousAt_const ?_
    have m1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (x1, x2), |z.1| < 1 :=
      (continuous_fst.abs.tendsto (x1, x2)).eventually (eventually_lt_nhds a1)
    have m2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (x1, x2), |z.2| < 1 :=
      (continuous_snd.abs.tendsto (x1, x2)).eventually (eventually_lt_nhds a2)
    filter_upwards [m1, m2] with z z1 z2
    exact hSmall z.1 z.2 z1.le z2.le
  -- the position at `R` against the farther portion
  have hJ : 0 ≤ (p' (R : ℝ) + h) / q R
      + (F R T (x0 F q A₀ R T s b ω + X * Dq q R) b ω - h0 F q A₀ R T s b ω) / q R := by
    have h1 := hp.lowF R T hR0q.le hT le_rfl
    rw [hp.right, e3, hRh, hD] at h1
    rw [← hh, ← add_div]
    exact div_nonneg (by linarith) hqR.le
  have hLame : C₆ * Lam (|e| + |x1|) = C₆ * (1 + Real.log (2 + (e + |x1|))) := by
    unfold Lam
    rw [abs_of_nonneg he0, abs_of_nonneg (show 0 ≤ e + |x1| by positivity)]
  have hLam3 : C₆ * Lam (|x2| + |X|) = C₆ * (1 + Real.log (2 + (|x2| + |X|))) := by
    unfold Lam
    rw [abs_of_nonneg (show 0 ≤ |x2| + |X| by positivity)]
  have hE2 : C₇ * (θ : ℝ) ^ (9 / 20 : ℝ)
      * (kOf (θ : ℝ) + Real.log (2 + (|x1| + |x2|) / (θ : ℝ) ^ (31 / 20 : ℝ)))
      ≤ C₇ * (B + 6 + Real.log (2 + (|x1| + |x2|))) := by
    have h1 := UpperPiece_crude hθ hθ1 (show 0 ≤ |x1| + |x2| by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 hC₇.le
    rw [hBdef]
    linarith
  have hv0 : (F 0 T (s + e * D) b ω - h) / q R = -((p' ((0 : ℚ) : ℝ) + h) / q R) := by
    rw [hp.derivLeft]; ring
  rw [← hR, ← hD, hv0]
  refine UpperPiece_core (C₄ := C₄) (K := K) (θ := θ) (B := B) (Q := Q) (e := e) (X := X)
    (ε := ε) (τ := τ) (x1 := x1) (x2 := x2)
    (s1 := (x1 - e) / ε) (s2 := (x2 - x1) / τ) (s3 := (X - x2) / (1 - ε - τ))
    hC₆ hC₇ hc₀ hK hN hθ hB0 hQ0 hθN hθB hθQ hQ he0 he8 hε0.le hεθ hτ0.le hτθ
    (by field_simp; ring) (by field_simp; ring) (by field_simp)
    (P1.1.trans_eq hLame) (P1.2.trans_eq hLame) P2.1 P2.2 hE2 P2s
    (P3.1.trans_eq hLam3) (P3.2.trans_eq hLam3) hJ (hTail.2 X)

end ArwHyper.RunningMaxima
