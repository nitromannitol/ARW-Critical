/-
Lines 1686 to 1691 and 1697 to 1707: outside probability `O(K^(-50))`,
all maximisers of `H + J` below `v` lie in the window `Log^20`, and the two running maxima for the
two samples of the current interval differ by at most a constant times `sqrt m Log`.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Variance.Steps

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

/-- The residuals of a map of length `l` at all inputs, with `K = Log`. -/
private def MaxWindowPiece_good (Cb K : ℝ) (l : ℚ) (d : MapData) : Prop :=
  ∀ x y : ℝ, |(d.ev x y).1 - (x - y) / l| ≤ Cb * Real.sqrt l * (63 * K + Real.log (2 + |x| + |y|))
    ∧ |(d.ev x y).2 - (y - x) / l| ≤ Cb * Real.sqrt l * (63 * K + Real.log (2 + |x| + |y|))

private lemma MaxWindowPiece_log {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Real.log y ≤ y / c + Real.log c := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hc)
  rw [Real.log_div hy.ne' hc.ne'] at h
  linarith

private lemma MaxWindowPiece_logpow {x K : ℝ} {n : ℕ} (hx : 0 < x) (_hK : 0 < K) (h : x ≤ K ^ n)
    (hlog : Real.log K ≤ K) : Real.log x ≤ n * K := by
  refine (Real.log_le_log hx h).trans ?_
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)

/-- A box event of small probability contains the failure of the residual bound. -/
private lemma MaxWindowPiece_box {Cb K : ℝ} {l : ℚ} (hCb : 0 < Cb) (hl : 0 < (l : ℝ))
    (hlow : Real.log (1 + 1 / (l : ℝ) ^ (3 / 2 : ℝ)) ≤ 3 * K) :
    {d : MapData | ¬ MaxWindowPiece_good Cb K l d} ⊆
      {d | ∃ a c : ℝ, Cb * Real.sqrt l * (60 * K + Real.log (2 + (|a| + |c|) / (l : ℝ) ^ (3 / 2 : ℝ)))
        < bigger (residD l d a c)} := by
  intro d hd
  simp only [Set.mem_ofPred_eq, MaxWindowPiece_good, not_forall] at hd ⊢
  obtain ⟨x, y, h⟩ := hd
  refine ⟨x, y, lt_of_not_ge fun hle => h ?_⟩
  set s : ℝ := (l : ℝ) ^ (3 / 2 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hl _
  have hX : 0 ≤ |x| + |y| := by positivity
  have h1 : 2 + (|x| + |y|) / s ≤ (2 + |x| + |y|) * (1 + 1 / s) := by
    have e : (2 + |x| + |y|) * (1 + 1 / s)
        = 2 + (|x| + |y|) / s + (|x| + |y| + 2 / s) := by ring
    have : 0 ≤ 2 / s := by positivity
    linarith
  have h2 : Real.log (2 + (|x| + |y|) / s) ≤ Real.log (2 + |x| + |y|) + 3 * K := by
    refine (Real.log_le_log (by positivity) h1).trans ?_
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith
  have h3 : bigger (residD l d x y) ≤ Cb * Real.sqrt l * (63 * K + Real.log (2 + |x| + |y|)) :=
    hle.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  exact max_le_iff.1 h3

/-- An upper semicontinuous function that is small far to the left attains its maximum below `v`,
and only in the window. -/
private lemma MaxWindowPiece_max (h : ℝ → ℝ) (hu : UpperSemicontinuous h) (v W : ℝ) (hv : |v| ≤ W)
    (hlt : ∀ z < -W, h z < h v) :
    MaximizersIn h v W ∧ ∃ z, z ≤ v ∧ |z| ≤ W ∧ (∀ y ≤ v, h y ≤ h z) ∧ sSup (h '' Set.Iic v) = h z := by
  have hvW := abs_le.1 hv
  obtain ⟨z, hz, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn (s := Set.Icc (-W) v)
    ⟨v, hvW.1, le_rfl⟩ isCompact_Icc (hu.upperSemicontinuousOn _)
  have hall : ∀ y ≤ v, h y ≤ h z := by
    intro y hy
    rcases lt_or_ge y (-W) with hyW | hyW
    · exact (hlt y hyW).le.trans (hmax ⟨hvW.1, le_rfl⟩)
    · exact hmax ⟨hyW, hy⟩
  have hwin : ∀ w ≤ v, (∀ y ≤ v, h y ≤ h w) → |w| ≤ W := by
    intro w hw hwmax
    refine abs_le.2 ⟨le_of_not_gt fun hc => ?_, hw.trans hvW.2⟩
    exact absurd (hwmax v le_rfl) (not_le.2 (hlt w hc))
  refine ⟨⟨⟨z, hz.2, hall⟩, hwin⟩, z, hz.2, hwin z hz.2 hall, hall, ?_⟩
  refine IsGreatest.csSup_eq ⟨⟨z, hz.2, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hall y hy

private lemma MaxWindowPiece_gcut {l δ y y' : ℝ} (hl : 0 ≤ l) (hδ : 0 < δ) :
    |gcut l δ y - gcut l δ y'| ≤ l / δ * |y - y'| := by
  unfold gcut
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (by positivity) ?_
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_nonneg hl, abs_of_pos hδ]
  ring

/-- The position of the path at the internal cut is polynomial in `Log`. -/
private lemma MaxWindowPiece_cut {Cb K T Z : ℝ} {t n : ℚ} {p g : MapData} {a z r : ℝ}
    (hCb : 0 < Cb) (hT : 0 < T) (ht : 0 < (t : ℝ)) (htn : (t : ℝ) ≤ n) (hnT : (n : ℝ) ≤ T)
    (hK : 0 ≤ K) (ha : |a| ≤ 1) (hz : |z| ≤ Z)
    (hp : MaxWindowPiece_good Cb K t p) (hg : MaxWindowPiece_good Cb K n g)
    (hle : (g.ev a z).1 ≤ (p.ev a r).1)
    (habove : AboveLe (fun w => (p.ev w.1 w.2).1) (a, r) (g.ev a z).1) :
    |r| ≤ 7 + 2 * Z + 2 * (T * (Cb * Real.sqrt T))
      * (126 * K + Real.log (3 + Z) + |Real.log (2 * (T * (Cb * Real.sqrt T)))|) := by
  have hn : (0 : ℝ) < n := lt_of_lt_of_le ht htn
  have htT : (t : ℝ) ≤ T := htn.trans hnT
  have hZ : 0 ≤ Z := (abs_nonneg _).trans hz
  -- the lower bound of the piece passes to the limit from above
  have hlim : (a - r) / t - Cb * Real.sqrt t * (63 * K + Real.log (2 + |a| + |r|))
      ≤ (g.ev a z).1 := by
    have : (𝓝[Set.Ioi a ×ˢ Set.Ioi r] (a, r)).NeBot := by
      rw [nhdsWithin_prod_eq]; infer_instance
    have hcont : ContinuousAt (fun w : ℝ × ℝ => (w.1 - w.2) / t
        - Cb * Real.sqrt t * (63 * K + Real.log (2 + |w.1| + |w.2|))) (a, r) := by
      have hlog : ContinuousAt (fun w : ℝ × ℝ => Real.log (2 + |w.1| + |w.2|)) (a, r) :=
        ContinuousAt.log (by fun_prop) (by positivity)
      fun_prop
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine le_of_tendsto (hcont.mono_left (nhdsWithin_le_nhds (s := Set.Ioi a ×ˢ Set.Ioi r))) ?_
    filter_upwards [habove ε hε] with w hw
    have := (abs_le.1 (hp w.1 w.2).1).1
    linarith
  have hup := (abs_le.1 (hp a r).1).2
  have hw := abs_le.1 (hg a z).1
  set Bp : ℝ := Cb * Real.sqrt t * (63 * K + Real.log (2 + |a| + |r|)) with hBp
  set Bw : ℝ := Cb * Real.sqrt n * (63 * K + Real.log (2 + |a| + |z|)) with hBw
  have hlp : 0 ≤ Real.log (2 + |a| + |r|) :=
    Real.log_nonneg (by have := abs_nonneg a; have := abs_nonneg r; linarith)
  have hlw : 0 ≤ Real.log (2 + |a| + |z|) :=
    Real.log_nonneg (by have := abs_nonneg a; have := abs_nonneg z; linarith)
  have hBp0 : 0 ≤ Bp := by positivity
  have hBw0 : 0 ≤ Bw := by positivity
  have hdiff : |(a - r) / t - (a - z) / n| ≤ Bw + Bp := by
    rw [abs_le]
    constructor <;> linarith [hw.1, hw.2]
  have hmul : |(a - r) - t / n * (a - z)| ≤ t * (Bw + Bp) := by
    have e : (a - r) - t / n * (a - z) = t * ((a - r) / t - (a - z) / n) := by
      field_simp
    rw [e, abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left hdiff ht.le
  have hfrac : |(t : ℝ) / n * (a - z)| ≤ |a - z| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t / n)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hn).2 htn)
  have haz : |a - z| ≤ 1 + Z := (abs_sub _ _).trans (by linarith)
  have hr : |r| ≤ 2 + Z + T * (Bw + Bp) := by
    have h1 : |a - r| ≤ |a - z| + t * (Bw + Bp) := by
      have := abs_sub_abs_le_abs_sub (a - r) (t / n * (a - z))
      linarith
    have h2 : |r| ≤ |a| + |a - r| := by
      have := abs_sub_abs_le_abs_sub r a
      rw [abs_sub_comm r a] at this
      linarith
    have h3 : (t : ℝ) * (Bw + Bp) ≤ T * (Bw + Bp) :=
      mul_le_mul_of_nonneg_right htT (by positivity)
    linarith
  set D : ℝ := T * (Cb * Real.sqrt T) with hD
  have hD0 : 0 < D := by positivity
  have hBw' : Bw ≤ Cb * Real.sqrt T * (63 * K + Real.log (3 + Z)) := by
    have h1 : Real.log (2 + |a| + |z|) ≤ Real.log (3 + Z) :=
      Real.log_le_log (by positivity) (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnT) hCb.le) (by linarith)
      (by positivity) (by positivity)
  have hBp' : Bp ≤ Cb * Real.sqrt T * (63 * K + Real.log (3 + |r|)) := by
    have h1 : Real.log (2 + |a| + |r|) ≤ Real.log (3 + |r|) :=
      Real.log_le_log (by positivity) (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htT) hCb.le) (by linarith)
      (by positivity) (by positivity)
  have hsum : T * (Bw + Bp)
      ≤ D * (126 * K + Real.log (3 + Z)) + D * Real.log (3 + |r|) := by
    have := mul_le_mul_of_nonneg_left (add_le_add hBw' hBp') hT.le
    refine this.trans (le_of_eq ?_)
    rw [hD]; ring
  have hlogr : D * Real.log (3 + |r|) ≤ (3 + |r|) / 2 + D * Real.log (2 * D) := by
    have := mul_le_mul_of_nonneg_left
      (MaxWindowPiece_log (y := 3 + |r|) (c := 2 * D) (by positivity) (by positivity)) hD0.le
    refine this.trans (le_of_eq ?_)
    field_simp
  have habs : D * Real.log (2 * D) ≤ D * |Real.log (2 * D)| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hD0.le
  linarith

/-- The short interval comparison of lines 1697 to 1703: with the other sample of the current
interval, the right response of the prefix at a slightly smaller input is not much smaller. -/
private lemma MaxWindowPiece_short {Cb K T : ℝ} {t m : ℚ} {p b b' : MapData} {a z : ℝ}
    (hCb : 0 < Cb) (hT : 0 < T) (ht : 0 < (t : ℝ)) (hm : 0 < (m : ℝ))
    (hnT : (t : ℝ) + m ≤ T) (hK : 1 ≤ K) (hlogK : Real.log K ≤ K)
    (hK11 : 11 + 2 * (T * (Cb * Real.sqrt T))
      * (147 + |Real.log (2 * (T * (Cb * Real.sqrt T)))|) ≤ K)
    (ha : |a| ≤ 1) (hz : |z| ≤ K ^ 20)
    (hsmall : 3 * m * (100 * Cb * Real.sqrt m * K) ≤ 1)
    (hpath : ∀ a c : ℝ, ∃ r s : ℝ,
      ((glue p b).ev a c).1 ≤ (p.ev a r).1 ∧
      AboveLe (fun w => (p.ev w.1 w.2).1) (a, r) ((glue p b).ev a c).1 ∧
      s ≤ (p.ev a r).2 ∧ -s ≤ (b.ev r c).1 ∧ ((glue p b).ev a c).2 ≤ (b.ev r c).2)
    (hglue : ∀ a c r : ℝ, 0 < (p.ev a r).2 + (b'.ev r c).1 →
      (b'.ev r c).2 ≤ ((glue p b').ev a c).2)
    (hp : MaxWindowPiece_good Cb K t p) (hb : MaxWindowPiece_good Cb K m b)
    (hb' : MaxWindowPiece_good Cb K m b') (hg : MaxWindowPiece_good Cb K (t + m) (glue p b)) :
    ((glue p b).ev a z).2 - 5 * (100 * Cb * Real.sqrt m * K)
      ≤ ((glue p b').ev a (z - 3 * m * (100 * Cb * Real.sqrt m * K))).2 := by
  set E : ℝ := 100 * Cb * Real.sqrt m * K with hE
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hE0 : 0 < E := by positivity
  obtain ⟨r, s, h1, h2, h3, h4, h5⟩ := hpath a z
  have hn : ((t + m : ℚ) : ℝ) = (t : ℝ) + m := by push_cast; ring
  have hcut := MaxWindowPiece_cut (T := T) (Z := K ^ 20) (t := t) (n := t + m) hCb hT ht
    (by rw [hn]; linarith) (by rw [hn]; exact hnT) hK0.le ha hz hp hg h1 h2
  set D : ℝ := T * (Cb * Real.sqrt T) with hD
  have hD0 : 0 < D := by positivity
  have h20 : 1 ≤ K ^ 20 := one_le_pow₀ hK
  have h11 : (11 : ℝ) ≤ K := by
    have : 0 ≤ 2 * D * (147 + |Real.log (2 * D)|) := by positivity
    linarith
  have hr : |r| ≤ K ^ 21 := by
    have hl : Real.log (3 + K ^ 20) ≤ 21 * K := by
      have h : 3 + K ^ 20 ≤ K ^ 21 := by
        have : 11 * K ^ 20 ≤ K * K ^ 20 := mul_le_mul_of_nonneg_right h11 (by positivity)
        have e : K ^ 21 = K * K ^ 20 := by ring
        linarith
      exact_mod_cast MaxWindowPiece_logpow (n := 21) (by positivity) hK0 h hlogK
    have hin : 126 * K + Real.log (3 + K ^ 20) + |Real.log (2 * D)|
        ≤ (147 + |Real.log (2 * D)|) * K := by
      have : |Real.log (2 * D)| ≤ |Real.log (2 * D)| * K := le_mul_of_one_le_right (abs_nonneg _) hK
      linarith
    have hin' : (147 + |Real.log (2 * D)|) * K ≤ (147 + |Real.log (2 * D)|) * K ^ 20 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hK (by norm_num)) (by positivity)
    have hmain := mul_le_mul_of_nonneg_left (hin.trans hin') (by positivity : (0 : ℝ) ≤ 2 * D)
    have hfin : (11 + 2 * D * (147 + |Real.log (2 * D)|)) * K ^ 20 ≤ K * K ^ 20 :=
      mul_le_mul_of_nonneg_right hK11 (by positivity)
    have e : K ^ 21 = K * K ^ 20 := by ring
    linarith
  -- the residuals of the two samples at the cut
  set z' : ℝ := z - 3 * m * E with hz'
  have h3mE : 0 ≤ 3 * m * E := by positivity
  have hzz : |z'| ≤ 2 * K ^ 20 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg h3mE]
    linarith
  have hbound : ∀ y : ℝ, |y| ≤ 2 * K ^ 20 →
      Cb * Real.sqrt m * (63 * K + Real.log (2 + |r| + |y|)) ≤ E := by
    intro y hy
    have hl : Real.log (2 + |r| + |y|) ≤ 22 * K := by
      have h : 2 + |r| + |y| ≤ K ^ 22 := by
        have e1 : K ^ 21 = K * K ^ 20 := by ring
        have e2 : K ^ 22 = K * K ^ 21 := by ring
        have h21 : K ^ 20 ≤ K ^ 21 := pow_le_pow_right₀ hK (by norm_num)
        have : 11 * K ^ 21 ≤ K * K ^ 21 := mul_le_mul_of_nonneg_right h11 (by positivity)
        linarith
      exact_mod_cast MaxWindowPiece_logpow (n := 22) (by positivity) hK0 h hlogK
    have : Cb * Real.sqrt m * (63 * K + Real.log (2 + |r| + |y|))
        ≤ Cb * Real.sqrt m * (100 * K) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine this.trans (le_of_eq ?_)
    rw [hE]; ring
  have hzK : |z| ≤ 2 * K ^ 20 := by linarith
  have u := abs_le.1 ((hb r z).1.trans (hbound z hzK))
  have v := abs_le.1 ((hb r z).2.trans (hbound z hzK))
  have u' := abs_le.1 ((hb' r z').1.trans (hbound z' hzz))
  have v' := abs_le.1 ((hb' r z').2.trans (hbound z' hzz))
  have e1 : (r - z') / m = (r - z) / m + 3 * E := by
    rw [hz']; field_simp; ring
  have e2 : (z' - r) / m = (z - r) / m - 3 * E := by
    rw [hz']; field_simp; ring
  have hF : (b.ev r z).1 + E ≤ (b'.ev r z').1 := by
    linarith [u.2, u'.1]
  have hG : (b.ev r z).2 - 5 * E ≤ (b'.ev r z').2 := by
    linarith [v.2, v'.1]
  have hpos : 0 < (p.ev a r).2 + (b'.ev r z').1 := by linarith
  have := hglue a z' r hpos
  linarith

/-- A measure preserving map does not increase the measure of a preimage. -/
private lemma MaxWindowPiece_pre {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ρ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f ρ ν) (s : Set β) :
    ρ (f ⁻¹' s) ≤ ν s := by
  refine (Measure.le_map_apply hf.measurable.aemeasurable s).trans (le_of_eq ?_)
  rw [hf.map_eq]

set_option maxHeartbeats 2000000 in
theorem MaxWindowPiece_holds : MaxWindowPiece := by
  intro _ hGM μ hL hP hNear δ hδ hδ1 T hT
  obtain ⟨Cb, hCb, hbox⟩ := hP.box
  obtain ⟨Cn, L₀, hCn, hnear⟩ := hNear 30
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  set C₂ : ℝ := 100 * Cb with hC₂
  set C₃ : ℝ := (T : ℝ) / δ * (8 * C₂ + 64 * Cn) + 1 with hC₃
  set D : ℝ := (T : ℝ) * (Cb * Real.sqrt T) with hD
  set D' : ℝ := 2 * (Cb * Real.sqrt T) with hD'
  have hC₂0 : 0 < C₂ := by positivity
  have hD0 : 0 < D := by positivity
  have hD'0 : 0 < D' := by positivity
  refine ⟨6 * Cb + Cn, C₃, by positivity, by positivity, ?_⟩
  set K₁ : ℝ := 11 + 2 * D * (147 + |Real.log (2 * D)|) with hK₁
  set K₂ : ℝ := (T : ℝ) * (3 + 137 * D' + D' * |Real.log (D' * T)|) + 4 with hK₂
  set K₀ : ℝ := max (max K₁ K₂) (max (L₀ : ℝ) T) with hK₀
  set N₀ : ℝ := max (max 2 (1 / (T : ℝ))) (1 / (T : ℝ) ^ 3) with hN₀
  set ε₀ : ℝ := min (1 / 4) (1 / (9 * C₂ ^ 2 + 1)) / T with hε₀
  have hε₀0 : 0 < ε₀ := div_pos (lt_min (by norm_num) (by positivity)) hTr
  have hN : Tendsto (fun k : ℕ => (k : ℝ) ^ 4) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have ev1 : ∀ᶠ k : ℕ in atTop, K₀ ≤ Lg k :=
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop K₀
  have ev2 : ∀ᶠ k : ℕ in atTop, N₀ ≤ (k : ℝ) ^ 4 := hN.eventually_ge_atTop N₀
  have ev3 : ∀ᶠ k : ℕ in atTop, Lg k ^ 4 / (k : ℝ) ^ 4 ≤ ε₀ := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp hN
    filter_upwards [h.eventually_le_const hε₀0] with k hk
    simpa [Lg, Function.comp_def] using hk
  filter_upwards [ev1, ev2, ev3] with k hk1 hk2 hk3 j hj
  obtain ⟨hjN, hpre, hpost⟩ := hj
  set K : ℝ := Lg k with hK
  set N : ℝ := (k : ℝ) ^ 4 with hNdef
  set t : ℚ := preLen T k j with ht
  set m : ℚ := stepLen T k with hm
  set l : ℚ := postLen T k j with hl
  -- the size of `Log`
  have hK1' : K₁ ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk1
  have hK2' : K₂ ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk1
  have hKL : (L₀ : ℝ) ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk1
  have hKT : (T : ℝ) ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk1
  have h11 : (11 : ℝ) ≤ K := by
    have : 0 ≤ 2 * D * (147 + |Real.log (2 * D)|) := by positivity
    linarith
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hK0 : (0 : ℝ) < K := by linarith
  have hlogK : Real.log K ≤ K := Real.log_le_self hK0.le
  have hN2 : (2 : ℝ) ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk2
  have hNT : 1 / (T : ℝ) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk2
  have hNT3 : 1 / (T : ℝ) ^ 3 ≤ N := le_trans (le_max_right _ _) hk2
  have hN0 : (0 : ℝ) < N := by linarith
  have hKN : K = Real.log N := rfl
  have hmr : (m : ℝ) = T / N := by
    rw [hm, hNdef]; unfold stepLen; push_cast; ring
  have hm0 : (0 : ℝ) < m := by rw [hmr]; positivity
  have hm0q : 0 < m := by exact_mod_cast hm0
  -- the three lengths
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) hpre
  have hl0 : (0 : ℝ) < l := lt_of_lt_of_le (by positivity) hpost
  have ht0q : 0 < t := by exact_mod_cast ht0
  have hl0q : 0 < l := by exact_mod_cast hl0
  have hjr : (j : ℝ) + 1 ≤ N := by
    rw [hNdef]; exact_mod_cast Nat.succ_le_of_lt hjN
  have htm : (t : ℝ) = j * m := by
    rw [ht, hm]; unfold preLen; push_cast; ring
  have hlm : (l : ℝ) = ((k ^ 4 - 1 - j : ℕ) : ℝ) * m := by
    rw [hl, hm]; unfold postLen; push_cast; ring
  have hNm : N * m = T := by
    rw [hmr]; field_simp
  have htT : (t : ℝ) + m ≤ T := by
    have := mul_le_mul_of_nonneg_right hjr hm0.le
    rw [htm]; linarith
  have hlT : (l : ℝ) ≤ T := by
    have h : ((k ^ 4 - 1 - j : ℕ) : ℝ) ≤ N := by
      rw [hNdef]
      exact_mod_cast (show k ^ 4 - 1 - j ≤ k ^ 4 by omega)
    have := mul_le_mul_of_nonneg_right h hm0.le
    rw [hlm]; linarith
  have hmt : (m : ℝ) ≤ t := by
    have hj0 : j ≠ 0 := by
      intro h
      rw [htm, h] at ht0
      simp at ht0
    have : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj0
    rw [htm]
    exact le_mul_of_one_le_left hm0.le this
  have hml : (m : ℝ) ≤ l := by
    have h0 : k ^ 4 - 1 - j ≠ 0 := by
      intro h
      rw [hlm, h] at hl0
      simp at hl0
    have : (1 : ℝ) ≤ ((k ^ 4 - 1 - j : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    rw [hlm]
    exact le_mul_of_one_le_left hm0.le this
  -- the step is very short
  have hmK4 : (m : ℝ) * K ^ 4 ≤ min (1 / 4) (1 / (9 * C₂ ^ 2 + 1)) := by
    have h := mul_le_mul_of_nonneg_left hk3 hTr.le
    have e1 : (T : ℝ) * (K ^ 4 / N) = m * K ^ 4 := by rw [hmr]; ring
    have e2 : (T : ℝ) * ε₀ = min (1 / 4) (1 / (9 * C₂ ^ 2 + 1)) := by
      rw [hε₀]; field_simp
    rwa [e1, e2] at h
  have hmK : (m : ℝ) * K ≤ 1 / (9 * C₂ ^ 2 + 1) :=
    le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hK1 (by norm_num)) hm0.le)
      (hmK4.trans (min_le_right _ _))
  have hsmall : 3 * m * (100 * Cb * Real.sqrt m * K) ≤ 1 := by
    have h1 : (m : ℝ) * K ≤ 1 := by
      refine hmK.trans ?_
      rw [div_le_one (by positivity)]
      nlinarith
    have h2 : 3 * C₂ * Real.sqrt m ≤ 1 := by
      have hmle : (m : ℝ) ≤ 1 / (9 * C₂ ^ 2 + 1) :=
        le_trans (le_mul_of_one_le_right hm0.le hK1) hmK
      rw [le_div_iff₀ (by positivity)] at hmle
      have hsq : (3 * C₂ * Real.sqrt m) ^ 2 ≤ 1 := by
        rw [mul_pow, Real.sq_sqrt hm0.le]
        nlinarith
      nlinarith [Real.sqrt_nonneg (m : ℝ)]
    have e : 3 * m * (100 * Cb * Real.sqrt m * K) = (3 * C₂ * Real.sqrt m) * (m * K) := by
      rw [hC₂]; ring
    rw [e]
    calc (3 * C₂ * Real.sqrt m) * (m * K) ≤ 1 * 1 :=
          mul_le_mul h2 h1 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hmhalf : m < l / 2 := by
    have h1 : (m : ℝ) * K ^ 4 ≤ 1 / 4 := hmK4.trans (min_le_left _ _)
    have h2 : (K ^ 4)⁻¹ ≤ (l : ℝ) := hpost
    have h3 : (m : ℝ) ≤ (1 / 4) * (K ^ 4)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h1
    have h4 : (m : ℝ) < l / 2 := by
      have : (0 : ℝ) < (K ^ 4)⁻¹ := by positivity
      linarith
    exact_mod_cast h4
  -- logarithms of the inverse lengths
  have hinv : 1 / (m : ℝ) = N / T := by rw [hmr, one_div_div]
  have hNinv : 1 / (T : ℝ) ≤ N := hNT
  have hlog1 : ∀ d : ℚ, (m : ℝ) ≤ d → Real.log (1 + 1 / (d : ℝ) ^ (3 / 2 : ℝ)) ≤ 3 * K := by
    intro d hmd
    have hd0 : (0 : ℝ) < d := lt_of_lt_of_le hm0 hmd
    have h1 : 1 / (d : ℝ) ^ (3 / 2 : ℝ) ≤ N ^ 2 := by
      have h2 : 1 / (d : ℝ) ^ (3 / 2 : ℝ) ≤ (N / T) ^ (3 / 2 : ℝ) := by
        rw [← hinv, one_div (m : ℝ), Real.inv_rpow hm0.le, one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos hm0 _)
          (Real.rpow_le_rpow hm0.le hmd (by norm_num))
      refine h2.trans ?_
      have h3 : ((N / T) ^ (3 / 2 : ℝ)) ^ 2 = (N / T) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h4 : (N / T) ^ 3 ≤ (N ^ 2) ^ 2 := by
        have e : (N / T) ^ 3 = N ^ 3 * (1 / (T : ℝ) ^ 3) := by ring
        have e' : (N ^ 2) ^ 2 = N ^ 3 * N := by ring
        rw [e, e']
        exact mul_le_mul_of_nonneg_left hNT3 (by positivity)
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h3.le.trans h4)
    have h5 : 1 + 1 / (d : ℝ) ^ (3 / 2 : ℝ) ≤ N ^ 3 := by
      have : 2 * N ^ 2 ≤ N * N ^ 2 := mul_le_mul_of_nonneg_right hN2 (by positivity)
      have e : N ^ 3 = N * N ^ 2 := by ring
      have : 1 ≤ N ^ 2 := one_le_pow₀ (by linarith)
      linarith
    have h6 : 0 < 1 / (d : ℝ) ^ (3 / 2 : ℝ) :=
      div_pos one_pos (Real.rpow_pos_of_pos hd0 _)
    refine (Real.log_le_log (by linarith) h5).trans (le_of_eq ?_)
    rw [Real.log_pow, hKN]; norm_num
  have hlog2 : Real.log (2 + 1 / (m : ℝ)) ≤ 3 * K := by
    have h1 : 2 + 1 / (m : ℝ) ≤ N ^ 3 := by
      have h2 : N / T ≤ N * N := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hNT hN0.le
      have h3 : 4 ≤ N * N := by nlinarith
      have h4 : 2 * (N * N) ≤ N * (N * N) := mul_le_mul_of_nonneg_right hN2 (by positivity)
      have e : N ^ 3 = N * (N * N) := by ring
      rw [hinv]; linarith
    have h0 : 0 < 2 + 1 / (m : ℝ) := by
      have : 0 ≤ 1 / (m : ℝ) := by positivity
      linarith
    refine (Real.log_le_log h0 h1).trans (le_of_eq ?_)
    rw [Real.log_pow, hKN]; norm_num
  -- the laws
  have htmq : (((t + m : ℚ)) : ℝ) = (t : ℝ) + m := by push_cast; ring
  have htm0 : 0 < t + m := by positivity
  have := hL.prob t ht0q
  have := hL.prob m hm0q
  have := hL.prob l hl0q
  have := hL.prob (t + m) htm0
  set ρ := (μ t).prod ((μ m).prod ((μ m).prod (μ l))) with hρ
  have f1 : MeasurePreserving (fun q : MapData × MapData × MapData × MapData => q.1) ρ (μ t) :=
    measurePreserving_fst
  have s1 : MeasurePreserving (fun q : MapData × MapData × MapData × MapData => q.2) ρ
      ((μ m).prod ((μ m).prod (μ l))) := measurePreserving_snd
  have f2 : MeasurePreserving (fun q : MapData × MapData × MapData × MapData => q.2.1) ρ (μ m) :=
    measurePreserving_fst.comp s1
  have s2 : MeasurePreserving (fun q : MapData × MapData × MapData × MapData => q.2.2) ρ
      ((μ m).prod (μ l)) := measurePreserving_snd.comp s1
  have f3 : MeasurePreserving (fun q : MapData × MapData × MapData × MapData => q.2.2.1) ρ (μ m) :=
    measurePreserving_fst.comp s2
  have f4 : MeasurePreserving (fun q : MapData × MapData × MapData × MapData => q.2.2.2) ρ (μ l) :=
    measurePreserving_snd.comp s2
  have g2 : MeasurePreserving (fun q : MapData × MapData × MapData × MapData => (q.1, q.2.1)) ρ
      ((μ t).prod (μ m)) :=
    ((MeasurePreserving.id (μ t)).prod
      (measurePreserving_fst (μ := μ m) (ν := (μ m).prod (μ l)))).comp
      (MeasurePreserving.id ρ)
  have g3 : MeasurePreserving (fun q : MapData × MapData × MapData × MapData => (q.1, q.2.2.1)) ρ
      ((μ t).prod (μ m)) :=
    ((MeasurePreserving.id (μ t)).prod
      ((measurePreserving_fst (μ := μ m) (ν := μ l)).comp
        (measurePreserving_snd (μ := μ m) (ν := (μ m).prod (μ l))))).comp
      (MeasurePreserving.id ρ)
  -- the almost sure properties
  have hglued := hL.glued t m ht0q hm0q
  have hglm : Measurable fun p : MapData × MapData => glue p.1 p.2 := hGM
  have huscg : ∀ᵐ p ∂(μ t).prod (μ m),
      UpperSemicontinuous (fun x : ℝ × ℝ => ((glue p.1 p.2).ev x.1 x.2).2) := by
    have h := hL.usc (t + m) htm0
    rw [hglued] at h
    exact (ae_of_ae_map hglm.aemeasurable h).mono fun _ hp => hp.2
  have hae : ∀ᵐ q ∂ρ,
      UpperSemicontinuous (fun x : ℝ × ℝ => ((glue q.1 q.2.1).ev x.1 x.2).2) ∧
      UpperSemicontinuous (fun x : ℝ × ℝ => ((glue q.1 q.2.2.1).ev x.1 x.2).2) ∧
      UpperSemicontinuous (fun x : ℝ × ℝ => (q.2.2.2.ev x.1 x.2).1) := by
    filter_upwards [g2.quasiMeasurePreserving.ae huscg, g3.quasiMeasurePreserving.ae huscg,
      f4.quasiMeasurePreserving.ae (hL.usc l hl0q)] with q h1 h2 h3
    exact ⟨h1, h2, h3.1⟩
  have haep := hP.path2 t m ht0q hm0q
  have haeg := hP.glue2 t m ht0q hm0q
  -- the bad events
  set box : ℚ → Set MapData := fun d => {e | ¬ MaxWindowPiece_good Cb K d e} with hboxdef
  set L : ℕ := ⌈60 * K⌉₊ with hLdef
  set inc : Set MapData := {d | ∃ a c a' c' : ℝ, |a| ≤ (L : ℝ) ^ 30 + 2 ∧
      |c| ≤ (L : ℝ) ^ 30 + 2 ∧ |a'| ≤ (L : ℝ) ^ 30 + 2 ∧ |c'| ≤ (L : ℝ) ^ 30 + 2 ∧
      a ≤ a' ∧ c ≤ c' ∧ (a' - a) / m + Cn * Real.sqrt m * (L + Real.log (2 + 1 / (m : ℝ)))
        < (d.ev a' c').1 - (d.ev a c).1} with hinc
  have hLge : 60 * K ≤ (L : ℝ) := Nat.le_ceil _
  have hLle : (L : ℝ) ≤ 61 * K := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 60 * K by positivity)
    rw [← hLdef] at this
    linarith
  have hKleL : K ≤ (L : ℝ) := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hpbox : ∀ d : ℚ, 0 < d → (m : ℝ) ≤ d →
      μ d (box d) ≤ ENNReal.ofReal (Cb * Real.exp (-(60 * K))) := by
    intro d hd hmd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    exact (measure_mono (MaxWindowPiece_box hCb hd0 (hlog1 d hmd))).trans
      (hbox d hd (60 * K) (by linarith))
  have hpinc : μ l inc ≤ ENNReal.ofReal (Cn * Real.exp (-(60 * K))) := by
    have h1 : (l : ℝ) ≤ (L : ℝ) ^ 30 :=
      hlT.trans (hKT.trans (hKleL.trans (le_self_pow₀ hL1 (by norm_num))))
    have h2 : (l : ℝ)⁻¹ ≤ (L : ℝ) ^ 30 := by
      have h3 : (l : ℝ)⁻¹ ≤ K ^ 4 := inv_le_of_inv_le₀ (by positivity) hpost
      exact h3.trans ((pow_le_pow_left₀ hK0.le hKleL 4).trans (pow_le_pow_right₀ hL1 (by norm_num)))
    have hL0 : L₀ ≤ L := by
      have : (L₀ : ℝ) ≤ L := hKL.trans hKleL
      exact_mod_cast this
    refine (hnear L hL0 l h1 h2 m hm0q hmhalf).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hCn.le
  have hpglue : ∀ g : MapData × MapData × MapData × MapData → MapData × MapData,
      MeasurePreserving g ρ ((μ t).prod (μ m)) →
      ρ (g ⁻¹' ((fun p : MapData × MapData => glue p.1 p.2) ⁻¹' box (t + m)))
        ≤ ENNReal.ofReal (Cb * Real.exp (-(60 * K))) := by
    intro g hg
    refine (MaxWindowPiece_pre hg _).trans ?_
    refine (Measure.le_map_apply hglm.aemeasurable _).trans ?_
    rw [← hglued]
    exact hpbox (t + m) htm0 (by rw [htmq]; linarith)
  set U : Set (MapData × MapData × MapData × MapData) :=
    (fun q => q.1) ⁻¹' box t ∪ (fun q => q.2.1) ⁻¹' box m ∪ (fun q => q.2.2.1) ⁻¹' box m
      ∪ (fun q => (q.1, q.2.1)) ⁻¹' ((fun p : MapData × MapData => glue p.1 p.2) ⁻¹' box (t + m))
      ∪ (fun q => (q.1, q.2.2.1)) ⁻¹'
          ((fun p : MapData × MapData => glue p.1 p.2) ⁻¹' box (t + m))
      ∪ (fun q => q.2.2.2) ⁻¹' box l ∪ (fun q => q.2.2.2) ⁻¹' inc with hU
  have hUm : ρ U ≤ ENNReal.ofReal ((6 * Cb + Cn) * (N ^ 50)⁻¹) := by
    set e : ℝ := Real.exp (-(60 * K)) with he
    have h1 := (MaxWindowPiece_pre f1 (box t)).trans (hpbox t ht0q hmt)
    have h2 := (MaxWindowPiece_pre f2 (box m)).trans (hpbox m hm0q le_rfl)
    have h3 := (MaxWindowPiece_pre f3 (box m)).trans (hpbox m hm0q le_rfl)
    have h4 := hpglue _ g2
    have h5 := hpglue _ g3
    have h6 := (MaxWindowPiece_pre f4 (box l)).trans (hpbox l hl0q hml)
    have h7 := (MaxWindowPiece_pre f4 inc).trans hpinc
    have hsum : ρ U ≤ ENNReal.ofReal (Cb * e) + ENNReal.ofReal (Cb * e) + ENNReal.ofReal (Cb * e)
        + ENNReal.ofReal (Cb * e) + ENNReal.ofReal (Cb * e) + ENNReal.ofReal (Cb * e)
        + ENNReal.ofReal (Cn * e) := by
      refine (measure_union_le _ _).trans (add_le_add ?_ h7)
      refine (measure_union_le _ _).trans (add_le_add ?_ h6)
      refine (measure_union_le _ _).trans (add_le_add ?_ h5)
      refine (measure_union_le _ _).trans (add_le_add ?_ h4)
      refine (measure_union_le _ _).trans (add_le_add ?_ h3)
      exact (measure_union_le _ _).trans (add_le_add h1 h2)
    have hCbe : 0 ≤ Cb * e := by positivity
    have hCne : 0 ≤ Cn * e := by positivity
    refine hsum.trans ?_
    rw [← ENNReal.ofReal_add hCbe hCbe, ← ENNReal.ofReal_add (by positivity) hCbe,
      ← ENNReal.ofReal_add (by positivity) hCbe, ← ENNReal.ofReal_add (by positivity) hCbe,
      ← ENNReal.ofReal_add (by positivity) hCbe, ← ENNReal.ofReal_add (by positivity) hCne]
    refine ENNReal.ofReal_le_ofReal ?_
    have hee : e ≤ (N ^ 50)⁻¹ := by
      have h60 : e = (N ^ 60)⁻¹ := by
        rw [he, Real.exp_neg, hKN, show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hN0]
      rw [h60]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    have := mul_le_mul_of_nonneg_left hee (show 0 ≤ 6 * Cb + Cn by positivity)
    linarith
  refine le_trans (measure_mono_ae ?_) hUm
  filter_upwards [hae, g2.quasiMeasurePreserving.ae haep, g3.quasiMeasurePreserving.ae haep,
    g2.quasiMeasurePreserving.ae haeg, g3.quasiMeasurePreserving.ae haeg]
    with q hu hp2 hp3 hg2 hg3 hbad
  by_contra hnot
  apply hbad
  simp only [hU, hboxdef, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or,
    not_not] at hnot
  obtain ⟨⟨⟨⟨⟨⟨gp, gb⟩, gb'⟩, gg⟩, gg'⟩, gr⟩, ginc⟩ := hnot
  obtain ⟨p, b, b', r⟩ := q
  dsimp only at hu hp2 hp3 hg2 hg3 gp gb gb' gg gg' gr ginc ⊢
  intro a ha v hv
  have ha1 : |a| ≤ 1 := by
    rw [abs_of_nonneg ha.1]; exact ha.2.trans hδ1
  set E : ℝ := 100 * Cb * Real.sqrt m * K with hE
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
  have hE0 : 0 < E := by positivity
  -- the maximisers for either sample
  have hwin : ∀ c : MapData, MaxWindowPiece_good Cb K (t + m) (glue p c) →
      UpperSemicontinuous (fun x : ℝ × ℝ => ((glue p c).ev x.1 x.2).2) →
      MaximizersIn (sumHJ (glue p c) r a) v (K ^ 20) ∧
        ∃ z, z ≤ v ∧ |z| ≤ K ^ 20 ∧ (∀ y ≤ v, sumHJ (glue p c) r a y ≤ sumHJ (glue p c) r a z)
          ∧ sSup (sumHJ (glue p c) r a '' Set.Iic v) = sumHJ (glue p c) r a z := by
    intro c hc huc
    have husc : UpperSemicontinuous (sumHJ (glue p c) r a) := by
      have h1 : UpperSemicontinuous fun z : ℝ => ((glue p c).ev a z).2 :=
        huc.comp (g := fun z : ℝ => (a, z)) (by fun_prop)
      have h2 : UpperSemicontinuous fun z : ℝ => (r.ev z 0).1 :=
        hu.2.2.comp (g := fun z : ℝ => (z, (0 : ℝ))) (by fun_prop)
      exact h1.add h2
    have hv20 : |v| ≤ K ^ 20 := hv.trans (pow_le_pow_right₀ hK1 (by norm_num))
    refine MaxWindowPiece_max _ husc v (K ^ 20) hv20 fun z hz => ?_
    have h20 : (0 : ℝ) < K ^ 20 := by positivity
    have hz0 : z < 0 := by linarith
    have habsz : |z| = -z := abs_of_neg hz0
    have hnT : (((t + m : ℚ)) : ℝ) ≤ T := by rw [htmq]; exact htT
    have hn0 : (0 : ℝ) < ((t + m : ℚ) : ℝ) := by rw [htmq]; positivity
    have htn : (t : ℝ) ≤ ((t + m : ℚ) : ℝ) := by rw [htmq]; linarith
    -- above, far to the left
    have hup : sumHJ (glue p c) r a z
        ≤ 2 * z / T + D' * (63 * K + Real.log (3 + |z|)) := by
      have h1 := (abs_le.1 (hc a z).2).2
      have h2 := (abs_le.1 (gr z 0).1).2
      have e1 : (z - a) / ((t + m : ℚ) : ℝ) ≤ z / T := by
        refine le_trans (div_le_div_of_nonneg_right (by linarith [ha.1] : z - a ≤ z) hn0.le) ?_
        rw [div_le_div_iff₀ hn0 hTr]
        exact mul_le_mul_of_nonpos_left hnT hz0.le
      have e2 : (z - 0) / (l : ℝ) ≤ z / T := by
        rw [sub_zero, div_le_div_iff₀ hl0 hTr]
        exact mul_le_mul_of_nonpos_left hlT hz0.le
      have b1 : Cb * Real.sqrt ((t + m : ℚ) : ℝ) * (63 * K + Real.log (2 + |a| + |z|))
          ≤ Cb * Real.sqrt T * (63 * K + Real.log (3 + |z|)) := by
        have hl1 : Real.log (2 + |a| + |z|) ≤ Real.log (3 + |z|) :=
          Real.log_le_log (by positivity) (by linarith)
        have hl2 : 0 ≤ Real.log (2 + |a| + |z|) :=
          Real.log_nonneg (by have := abs_nonneg a; have := abs_nonneg z; linarith)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnT) hCb.le)
          (by linarith) (by positivity) (by positivity)
      have b2 : Cb * Real.sqrt (l : ℝ) * (63 * K + Real.log (2 + |z| + |(0 : ℝ)|))
          ≤ Cb * Real.sqrt T * (63 * K + Real.log (3 + |z|)) := by
        have hl1 : Real.log (2 + |z| + |(0 : ℝ)|) ≤ Real.log (3 + |z|) := by
          rw [abs_zero]
          exact Real.log_le_log (by positivity) (by linarith)
        have hl2 : 0 ≤ Real.log (2 + |z| + |(0 : ℝ)|) := by
          rw [abs_zero]
          exact Real.log_nonneg (by have := abs_nonneg z; linarith)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlT) hCb.le)
          (by linarith) (by positivity) (by positivity)
      have e : 2 * z / T + D' * (63 * K + Real.log (3 + |z|))
          = (z / T + Cb * Real.sqrt T * (63 * K + Real.log (3 + |z|)))
            + (z / T + Cb * Real.sqrt T * (63 * K + Real.log (3 + |z|))) := by
        rw [hD']; ring
      rw [e]
      unfold sumHJ
      have q2 : (r.ev z 0).1 ≤ z / T + Cb * Real.sqrt T * (63 * K + Real.log (3 + |z|)) :=
        (sub_le_iff_le_add.1 h2).trans ((add_le_add b2 e2).trans (le_of_eq (add_comm _ _)))
      exact add_le_add (by linarith) q2
    -- below, at `v`
    have hlow : -(3 * K ^ 14) - D' * (74 * K) ≤ sumHJ (glue p c) r a v := by
      have h1 := (abs_le.1 (hc a v).2).1
      have h2 := (abs_le.1 (gr v 0).1).1
      have hv10 := abs_le.1 hv
      have h10 : 1 ≤ K ^ 10 := one_le_pow₀ hK1
      have e14 : K ^ 14 = K ^ 10 * K ^ 4 := by ring
      have i1 : ((t + m : ℚ) : ℝ)⁻¹ ≤ K ^ 4 :=
        inv_le_of_inv_le₀ (by positivity) (le_trans hpre htn)
      have i2 : (l : ℝ)⁻¹ ≤ K ^ 4 := inv_le_of_inv_le₀ (by positivity) hpost
      have e1 : -(2 * K ^ 14) ≤ (v - a) / ((t + m : ℚ) : ℝ) := by
        have h3 : -(2 * K ^ 10) ≤ v - a := by linarith [ha.2]
        refine le_trans ?_ (div_le_div_of_nonneg_right h3 hn0.le)
        rw [neg_div, neg_le_neg_iff, div_eq_mul_inv, e14, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left i1 (by positivity)
      have e2 : -(K ^ 14) ≤ (v - 0) / (l : ℝ) := by
        rw [sub_zero]
        refine le_trans ?_ (div_le_div_of_nonneg_right hv10.1 hl0.le)
        rw [neg_div, neg_le_neg_iff, div_eq_mul_inv, e14]
        exact mul_le_mul_of_nonneg_left i2 (by positivity)
      have hlv : Real.log (3 + K ^ 10) ≤ 11 * K := by
        have h : 3 + K ^ 10 ≤ K ^ 11 := by
          have : 11 * K ^ 10 ≤ K * K ^ 10 := mul_le_mul_of_nonneg_right h11 (by positivity)
          have e : K ^ 11 = K * K ^ 10 := by ring
          linarith
        exact_mod_cast MaxWindowPiece_logpow (n := 11) (by positivity) hK0 h hlogK
      have b1 : Cb * Real.sqrt ((t + m : ℚ) : ℝ) * (63 * K + Real.log (2 + |a| + |v|))
          ≤ Cb * Real.sqrt T * (74 * K) := by
        have hl1 : Real.log (2 + |a| + |v|) ≤ Real.log (3 + K ^ 10) :=
          Real.log_le_log (by positivity) (by linarith)
        have hl2 : 0 ≤ Real.log (2 + |a| + |v|) :=
          Real.log_nonneg (by have := abs_nonneg a; have := abs_nonneg v; linarith)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnT) hCb.le)
          (by linarith) (by positivity) (by positivity)
      have b2 : Cb * Real.sqrt (l : ℝ) * (63 * K + Real.log (2 + |v| + |(0 : ℝ)|))
          ≤ Cb * Real.sqrt T * (74 * K) := by
        have hl1 : Real.log (2 + |v| + |(0 : ℝ)|) ≤ Real.log (3 + K ^ 10) := by
          rw [abs_zero]
          exact Real.log_le_log (by positivity) (by linarith)
        have hl2 : 0 ≤ Real.log (2 + |v| + |(0 : ℝ)|) := by
          rw [abs_zero]
          exact Real.log_nonneg (by have := abs_nonneg v; linarith)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlT) hCb.le)
          (by linarith) (by positivity) (by positivity)
      have e : -(3 * K ^ 14) - D' * (74 * K)
          = (-(2 * K ^ 14) - Cb * Real.sqrt T * (74 * K))
            + (-(K ^ 14) - Cb * Real.sqrt T * (74 * K)) := by
        rw [hD']; ring
      rw [e]
      unfold sumHJ
      have q2 : -(K ^ 14) - Cb * Real.sqrt T * (74 * K) ≤ (r.ev v 0).1 :=
        ((le_of_eq (sub_eq_add_neg _ _)).trans (add_le_add e2 (neg_le_neg b2))).trans
          ((le_of_eq (add_comm _ _)).trans (le_sub_iff_add_le.1 h2))
      exact add_le_add (by linarith) q2
    refine lt_of_le_of_lt hup (lt_of_lt_of_le ?_ hlow)
    -- the window is wide enough
    have hlz : D' * Real.log (3 + |z|) ≤ (3 + |z|) / T + D' * |Real.log (D' * T)| := by
      have h1 := mul_le_mul_of_nonneg_left
        (MaxWindowPiece_log (y := 3 + |z|) (c := D' * T) (by positivity) (by positivity)) hD'0.le
      have h2 : D' * Real.log (D' * T) ≤ D' * |Real.log (D' * T)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hD'0.le
      have e : D' * ((3 + |z|) / (D' * T) + Real.log (D' * T))
          = (3 + |z|) / T + D' * Real.log (D' * T) := by
        field_simp
      linarith
    have h14 : 1 ≤ K ^ 14 := one_le_pow₀ hK1
    have hK14 : K ≤ K ^ 14 := le_self_pow₀ hK1 (by norm_num)
    set A : ℝ := D' * |Real.log (D' * T)| with hA
    have hA0 : 0 ≤ A := by positivity
    have hbig : 3 / (T : ℝ) + 137 * D' * K + A + 3 * K ^ 14 < K ^ 20 / T := by
      rw [lt_div_iff₀ hTr]
      have e : (3 / (T : ℝ) + 137 * D' * K + A + 3 * K ^ 14) * T
          = 3 + T * (137 * D' * K + A + 3 * K ^ 14) := by
        field_simp
        ring
      rw [e]
      have h1 : 137 * D' * K + A + 3 * K ^ 14 ≤ (3 + 137 * D' + A) * K ^ 14 := by
        have a1 : 137 * D' * K ≤ 137 * D' * K ^ 14 :=
          mul_le_mul_of_nonneg_left hK14 (by positivity)
        have a2 : A ≤ A * K ^ 14 := le_mul_of_one_le_right hA0 h14
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hTr.le
      have h3 : K₂ * K ^ 14 ≤ K * K ^ 14 := mul_le_mul_of_nonneg_right hK2' (by positivity)
      have h4 : K * K ^ 14 ≤ K ^ 20 := by
        have e' : K * K ^ 14 = K ^ 15 := by ring
        rw [e']
        exact pow_le_pow_right₀ hK1 (by norm_num)
      have e'' : K₂ * K ^ 14 = T * ((3 + 137 * D' + A) * K ^ 14) + 4 * K ^ 14 := by
        rw [hK₂]; ring
      linarith
    have hzw : K ^ 20 / T < |z| / T := div_lt_div_of_pos_right (by linarith) hTr
    have e1 : 2 * z / (T : ℝ) = -(|z| / T) - |z| / T := by rw [habsz]; ring
    have e2 : (3 + |z|) / (T : ℝ) = 3 / T + |z| / T := by ring
    rw [mul_add, e1]
    linarith
  have hw := hwin b gg hu.1
  have hw' := hwin b' gg' hu.2.1
  refine ⟨hw.1, hw'.1, ?_⟩
  obtain ⟨z, hzv, hz, hzmax, hzsup⟩ := hw.2
  obtain ⟨z', hzv', hz', hzmax', hzsup'⟩ := hw'.2
  -- the increase of the response of the rest
  have hJ : ∀ y : ℝ, |y| ≤ K ^ 20 →
      (r.ev y 0).1 - (r.ev (y - 3 * m * E) 0).1 ≤ 3 * E + 64 * Cn * Real.sqrt m * K := by
    intro y hy
    have h3mE : 0 ≤ 3 * m * E := by positivity
    have h21 : 2 * K ^ 20 ≤ (L : ℝ) ^ 30 := by
      have h1 : 2 * K ^ 20 ≤ K ^ 21 := by
        have : 2 * K ^ 20 ≤ K * K ^ 20 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have e : K ^ 21 = K * K ^ 20 := by ring
        linarith
      exact h1.trans ((pow_le_pow_left₀ hK0.le hKleL 21).trans
        (pow_le_pow_right₀ hL1 (by norm_num)))
    have h20 : 1 ≤ K ^ 20 := one_le_pow₀ hK1
    have hy1 : |y - 3 * m * E| ≤ (L : ℝ) ^ 30 + 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg h3mE]
      linarith
    have hy2 : |y| ≤ (L : ℝ) ^ 30 + 2 := by linarith
    have h0 : |(0 : ℝ)| ≤ (L : ℝ) ^ 30 + 2 := by
      rw [abs_zero]; positivity
    have hinc' : (r.ev y 0).1 - (r.ev (y - 3 * m * E) 0).1
        ≤ (y - (y - 3 * m * E)) / m + Cn * Real.sqrt m * (L + Real.log (2 + 1 / (m : ℝ))) :=
      le_of_not_gt fun hc => ginc ⟨y - 3 * m * E, 0, y, 0, hy1, h0, hy2, h0, by linarith, le_rfl, hc⟩
    have e : (y - (y - 3 * m * E)) / (m : ℝ) = 3 * E := by
      field_simp
      ring
    have h2 : Cn * Real.sqrt m * (L + Real.log (2 + 1 / (m : ℝ))) ≤ Cn * Real.sqrt m * (64 * K) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [e] at hinc'
    linarith
  -- either maximum is at least the other one minus the error
  have hcmp : ∀ (c c' : MapData) (y : ℝ), |y| ≤ K ^ 20 →
      (∀ a c₀ : ℝ, ∃ x s : ℝ,
        ((glue p c).ev a c₀).1 ≤ (p.ev a x).1 ∧
        AboveLe (fun w => (p.ev w.1 w.2).1) (a, x) ((glue p c).ev a c₀).1 ∧
        s ≤ (p.ev a x).2 ∧ -s ≤ (c.ev x c₀).1 ∧ ((glue p c).ev a c₀).2 ≤ (c.ev x c₀).2) →
      (∀ a c₀ x : ℝ, 0 < (p.ev a x).2 + (c'.ev x c₀).1 →
        (c'.ev x c₀).2 ≤ ((glue p c').ev a c₀).2) →
      MaxWindowPiece_good Cb K m c → MaxWindowPiece_good Cb K m c' →
      MaxWindowPiece_good Cb K (t + m) (glue p c) →
      sumHJ (glue p c) r a y - (8 * E + 64 * Cn * Real.sqrt m * K)
        ≤ sumHJ (glue p c') r a (y - 3 * m * E) := by
    intro c c' y hy h1 h2 hc hc' hcg
    have hs := MaxWindowPiece_short (T := T) (t := t) (m := m) (a := a) (z := y) hCb hTr ht0 hm0
      htT hK1 hlogK hK1' ha1 hy hsmall h1 h2 gp hc hc' hcg
    have := hJ y hy
    rw [← hE] at hs
    unfold sumHJ
    linarith
  have path : ∀ c : MapData,
      (∀ a c₀ : ℝ, ∃ x s : ℝ,
        ((glue p c).ev a c₀).1 ≤ (p.ev a x).1 ∧
        AboveLe (fun w => (p.ev w.1 w.2).1) (a, x) ((glue p c).ev a c₀).1 ∧
        s ≤ (p.ev a x).2 ∧ AboveLe (fun w => (p.ev w.1 w.2).2) (a, x) s ∧
        -s ≤ (c.ev x c₀).1 ∧ AboveLe (fun w => (c.ev w.1 w.2).1) (x, c₀) (-s) ∧
        ((glue p c).ev a c₀).2 ≤ (c.ev x c₀).2 ∧
        AboveLe (fun w => (c.ev w.1 w.2).2) (x, c₀) ((glue p c).ev a c₀).2) →
      ∀ a c₀ : ℝ, ∃ x s : ℝ,
        ((glue p c).ev a c₀).1 ≤ (p.ev a x).1 ∧
        AboveLe (fun w => (p.ev w.1 w.2).1) (a, x) ((glue p c).ev a c₀).1 ∧
        s ≤ (p.ev a x).2 ∧ -s ≤ (c.ev x c₀).1 ∧ ((glue p c).ev a c₀).2 ≤ (c.ev x c₀).2 := by
    intro c h a c₀
    obtain ⟨x, s, h1, h2, h3, _, h5, _, h7, _⟩ := h a c₀
    exact ⟨x, s, h1, h2, h3, h5, h7⟩
  have c1 := hcmp b b' z hz (path b hp2) (fun a c₀ x h => (hg3 a c₀ x h).2) gb gb' gg
  have c2 := hcmp b' b z' hz' (path b' hp3) (fun a c₀ x h => (hg2 a c₀ x h).2) gb' gb gg'
  have h3mE : 0 ≤ 3 * m * E := by positivity
  have d1 := hzmax' (z - 3 * m * E) (by linarith)
  have d2 := hzmax (z' - 3 * m * E) (by linarith)
  have hM : |Mval (glue p b) r a v - Mval (glue p b') r a v|
      ≤ (8 * C₂ + 64 * Cn) * (Real.sqrt m * K) := by
    have e : (8 * C₂ + 64 * Cn) * (Real.sqrt m * K) = 8 * E + 64 * Cn * Real.sqrt m * K := by
      rw [hE, hC₂]; ring
    unfold Mval
    rw [hzsup, hzsup', e, abs_le]
    constructor <;> linarith
  refine (MaxWindowPiece_gcut hl0.le hδ).trans ?_
  have h1 : (l : ℝ) / δ ≤ T / δ := div_le_div_of_nonneg_right hlT hδ.le
  have h2 := mul_le_mul h1 hM (abs_nonneg _) (by positivity)
  refine h2.trans ?_
  have h3 : 0 ≤ Real.sqrt m * K := by positivity
  have e : C₃ * Real.sqrt m * K
      = T / δ * ((8 * C₂ + 64 * Cn) * (Real.sqrt m * K)) + Real.sqrt m * K := by
    rw [hC₃]; ring
  linarith

end ArwHyper.Variance

#print axioms ArwHyper.Variance.MaxWindowPiece_holds
