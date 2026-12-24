import PairedD1.Common.ModelMeasure
import PairedD1.RunningMaxima.Statements

/-!
# The first and third pieces (lines 1482 to 1485)

At a deterministic slope the bound at all inputs gives the event of a piece. The slope of the first
piece is random, but it is a function of the data of the farther portion, which is independent of
the map of the first piece.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.RunningMaxima

open ArwHyper ArwHyper.Paths

/-- The bound at all inputs of one piece gives the event of the piece. -/
private lemma OuterPiece_det {Ω : Type} (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ)
    (x y : ℚ) (D r h s C Ct t : ℝ) (ω : Ω)
    (hl : (0 : ℝ) < (y : ℝ) - x) (hq : 0 < q ((y : ℝ) - x)) (hr : 0 < r) (hCt : 0 < Ct)
    (hρ : 1 ≤ D / (((y : ℝ) - x) * q ((y : ℝ) - x)))
    (h1 : 2 * Ct * (q ((y : ℝ) - x) / r)
        * (t + Real.log (D / (((y : ℝ) - x) * q ((y : ℝ) - x)))) ≤ C)
    (h2 : 2 * Ct * (q ((y : ℝ) - x) / r) ≤ C)
    (hb : ∀ a c : ℝ, bigger (resid F G x y a c ω) ≤ Ct * q ((y : ℝ) - x)
      * (t + Real.log (2 + (|a - (s - x * h)| + |c - (s - y * h)|)
          / (((y : ℝ) - x) * q ((y : ℝ) - x))))) :
    Outer F G D r h s C x y ω := by
  intro u v
  set l : ℝ := (y : ℝ) - x with hldef
  set ρ : ℝ := D / (l * q l) with hρdef
  have hD : 0 < D := by
    have := (le_div_iff₀ (mul_pos hl hq)).1 hρ
    linarith [mul_pos hl hq]
  set w : ℝ := |u| + |v| with hw
  have hw0 : 0 ≤ w := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h3 := hb (s - x * h + u * D) (s - y * h + v * D)
  have e1 : (|s - x * h + u * D - (s - x * h)| + |s - y * h + v * D - (s - y * h)|)
      / (l * q l) = w * ρ := by
    rw [add_sub_cancel_left, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos hD, hρdef, hw]
    ring
  rw [e1] at h3
  have h4 : Real.log (2 + w * ρ) ≤ Real.log ρ + Real.log (2 + w) := by
    have hρ0 : 0 < ρ := lt_of_lt_of_le one_pos hρ
    rw [← Real.log_mul hρ0.ne' (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    nlinarith
  have h5 : bigger (resid F G x y (s - x * h + u * D) (s - y * h + v * D) ω)
      ≤ Ct * q l * (t + Real.log ρ + Real.log (2 + w)) := by
    refine h3.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_pos hCt hq).le)
  have h6 : 0 ≤ Real.log (2 + w) := Real.log_nonneg (by linarith)
  unfold nres Lam
  rw [abs_of_nonneg hw0]
  dsimp only
  rw [abs_div, abs_div, abs_of_pos hr, ← add_div, div_le_iff₀ hr]
  have h7 : |(resid F G x y (s - x * h + u * D) (s - y * h + v * D) ω).1|
      + |(resid F G x y (s - x * h + u * D) (s - y * h + v * D) ω).2|
      ≤ 2 * (Ct * q l * (t + Real.log ρ + Real.log (2 + w))) := by
    rw [two_mul]
    exact add_le_add ((le_max_left _ _).trans h5) ((le_max_right _ _).trans h5)
  refine h7.trans ?_
  have h8 : 2 * (Ct * q l * (t + Real.log ρ + Real.log (2 + w)))
      = (2 * Ct * (q l / r) * (t + Real.log ρ)
          + 2 * Ct * (q l / r) * Real.log (2 + w)) * r := by
    field_simp
  rw [h8]
  refine mul_le_mul_of_nonneg_right ?_ hr.le
  have h9 := mul_le_mul_of_nonneg_right h2 h6
  linarith

/-- The unit at a smaller length against the unit at a larger one. -/
private lemma OuterPiece_ratio {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {q : ℝ → ℝ} {κ : ℝ} (hU : Units P F G q κ) (l R : ℝ)
    (hl : 0 < l) (hlR : l ≤ R) :
    q l / q R ≤ 1 ∧ 1 ≤ R * q R / (l * q l) ∧ R * q R / (l * q l) ≤ (R / l) ^ 2 := by
  have hR : 0 < R := lt_of_lt_of_le hl hlR
  have hql : 0 < q l := hU.family.q_pos _ hl
  have hqR : 0 < q R := hU.family.q_pos _ hR
  have hx : 0 < l / R := div_pos hl hR
  have hx1 : l / R ≤ 1 := (div_le_one hR).2 hlR
  have h := hU.ratio l R hl hlR
  have h1 : q l / q R ≤ 1 := h.2.trans (Real.rpow_le_one hx.le hx1 (by norm_num))
  have h2 : l / R ≤ q l / q R := by
    refine le_trans ?_ h.1
    conv_lhs => rw [← Real.rpow_one (l / R)]
    exact Real.rpow_le_rpow_of_exponent_ge hx hx1 (by norm_num)
  have h3 : q l ≤ q R := (div_le_one hqR).1 h1
  refine ⟨h1, ?_, ?_⟩
  · rw [one_le_div (mul_pos hl hql)]
    exact mul_le_mul hlR h3 hql.le hR.le
  · have h4 : l * q R ≤ q l * R := (div_le_div_iff₀ hR hqR).1 h2
    rw [div_pow, div_le_div_iff₀ (mul_pos hl hql) (pow_pos hl 2)]
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hR.le hl.le)
    nlinarith [h5]

theorem OuterPiece_holds : OuterPiece := by
  intro hE hD hCr Ω _ P _ F G q κ hU
  have hfam := hU.family
  obtain ⟨Ct, hCt, htail⟩ := hfam.tail
  set t₃ : ℝ := max 1 (10 * Ct) with ht₃
  have ht31 : (1 : ℝ) ≤ t₃ := le_max_left _ _
  set C₆ : ℝ := max (42 * Ct) (2 * Ct * (t₃ + 3)) with hC₆
  have hC42 : 42 * Ct ≤ C₆ := le_max_left _ _
  have hC3 : 2 * Ct * (t₃ + 3) ≤ C₆ := le_max_right _ _
  have hC2 : 2 * Ct ≤ C₆ := by linarith
  have hC₆pos : 0 < C₆ := by linarith
  refine ⟨C₆, Ct, hC₆pos, hCt, 2, fun L hL j _ => ?_⟩
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLq : (0 : ℚ) < (L : ℚ) := by exact_mod_cast (show 0 < L by omega)
  have hL10 : (1024 : ℝ) ≤ (L : ℝ) ^ 10 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 10
    norm_num at h
    exact h
  have hR0q : (0 : ℚ) < dyad j := by unfold dyad; positivity
  have hR0 : (0 : ℝ) < (dyad j : ℝ) := by exact_mod_cast hR0q
  set R : ℝ := (dyad j : ℝ) with hRdef
  have hqR : 0 < q R := hfam.q_pos _ hR0
  have hDq : Dq q R = R * q R := rfl
  have hcutR : (cut1 L j : ℝ) = R / (L : ℝ) ^ 10 := by
    rw [hRdef]
    unfold cut1
    push_cast
    ring
  have hcut0q : (0 : ℚ) < cut1 L j := by unfold cut1; exact div_pos hR0q (pow_pos hLq 10)
  have hcut0 : (0 : ℝ) < (cut1 L j : ℝ) := by exact_mod_cast hcut0q
  have hcut4 : (cut1 L j : ℝ) ≤ R / 4 := by
    rw [hcutR]
    exact div_le_div_of_nonneg_left hR0.le (by norm_num) (by linarith)
  have hcutle : cut1 L j ≤ dyad j := by
    have h : (cut1 L j : ℝ) ≤ (dyad j : ℝ) := by rw [← hRdef]; linarith
    exact_mod_cast h
  refine ⟨fun T A₀ s b hT => ?_, fun r h s hr hr4 => ?_⟩
  · -- the first piece, at the random slope
    set x : ℚ := 0 with hx
    set y : ℚ := cut1 L j with hy
    have hxy : x < y := hcut0q
    set l : ℝ := (y : ℝ) - x with hldef
    have hly : l = R / (L : ℝ) ^ 10 := by
      rw [hldef, hx, Rat.cast_zero, sub_zero, hcutR]
    have hl : 0 < l := by rw [hly]; positivity
    have hlR : l ≤ R := by
      rw [hly]
      exact div_le_self hR0.le (by linarith)
    have hql : 0 < q l := hfam.q_pos _ hl
    have hratio := OuterPiece_ratio hU l R hl hlR
    set ρ : ℝ := R * q R / (l * q l) with hρdef
    have hRl : R / l = (L : ℝ) ^ 10 := by
      rw [hly]
      field_simp
    have hlogρ : Real.log ρ ≤ 20 * (L : ℝ) ^ 2 := by
      have h1 : ρ ≤ (L : ℝ) ^ 20 := by
        refine hratio.2.2.trans (le_of_eq ?_)
        rw [hRl, ← pow_mul]
      have h2 := Real.log_le_log (lt_of_lt_of_le one_pos hratio.2.1) h1
      rw [Real.log_pow] at h2
      have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L by linarith)
      have h4 : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
      push_cast at h2
      linarith
    -- the unit ratio beats the confidence
    have hκ : q l / q R ≤ 1 / (L : ℝ) ^ 2 := by
      have h := (hU.ratio l R hl hlR).2
      have hz : l / R = (1 / (L : ℝ)) ^ 10 := by
        rw [hly, div_pow, one_pow]
        field_simp
      have hz0 : 0 < l / R := div_pos hl hR0
      have hz1 : l / R ≤ 1 := (div_le_one hR0).2 hlR
      refine h.trans ((Real.rpow_le_rpow_of_exponent_ge hz0 hz1
        (show (1 / 5 : ℝ) ≤ 9 / 20 by norm_num)).trans (le_of_eq ?_))
      rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((10 : ℕ) : ℝ) * (1 / 5) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        div_pow, one_pow]
    set t : ℝ := (L : ℝ) ^ 2 with htdef
    have ht1 : 1 ≤ t := by
      rw [htdef]
      nlinarith
    have hlog0 : 0 ≤ Real.log ρ := Real.log_nonneg hratio.2.1
    have h2 : 2 * Ct * (q l / q R) ≤ C₆ := by
      have := mul_le_mul_of_nonneg_left hratio.1 (show 0 ≤ 2 * Ct by linarith)
      linarith
    have h1 : 2 * Ct * (q l / q R) * (t + Real.log ρ) ≤ C₆ := by
      have h3 : t + Real.log ρ ≤ 21 * t := by linarith
      have h4 : (q l / q R) * (t + Real.log ρ) ≤ 1 / t * (21 * t) :=
        mul_le_mul hκ h3 (by linarith) (by positivity)
      have h5 : 1 / t * (21 * t) = 21 := by
        have : t ≠ 0 := by positivity
        field_simp
      have h6 := mul_le_mul_of_nonneg_left (h4.trans_eq h5) (show 0 ≤ 2 * Ct by linarith)
      rw [mul_assoc]
      linarith
    -- the event of the piece in terms of its data and the slope
    set D : ℝ := Dq q R with hDdef
    let Good : ℝ → MapData → Prop := fun h d => ∀ u v : ℚ,
      |((d.ev (s - x * h + u * D) (s - y * h + v * D)).1
          - ((s - x * h + u * D) - (s - y * h + v * D)) / l) / q R|
        + |((d.ev (s - x * h + u * D) (s - y * h + v * D)).2
          - ((s - y * h + v * D) - (s - x * h + u * D)) / l) / q R|
        ≤ C₆ * Lam (|(u : ℝ)| + |(v : ℝ)|)
    have hdata := hD Ω P F G hfam.toMapFamily x y hxy
    have hres : ∀ᵐ ω ∂P, ∀ a c : ℝ,
        resid F G x y a c ω = (((dataOf F G x y ω).ev a c).1 - (a - c) / l,
          ((dataOf F G x y ω).ev a c).2 - (c - a) / l) := by
      filter_upwards [hdata.2] with ω hω a c
      rw [hω a c]
      unfold resid
      rw [hldef]
    have hfix : ∀ h : ℝ, P {ω | ¬ Good h (dataOf F G x y ω)}
        ≤ ENNReal.ofReal (Ct * Real.exp (-t)) := by
      intro h
      refine le_trans (measure_mono_ae ?_) (htail x y hxy (s - x * h) (s - y * h) t ht1)
      filter_upwards [hres] with ω hω hbad
      by_contra hcon
      simp only [not_exists, not_lt] at hcon
      have hO : Outer F G D (q R) h s C₆ x y ω :=
        OuterPiece_det F G q x y D (q R) h s C₆ Ct t ω hl hql hqR hCt
          hratio.2.1 h1 h2 hcon
      refine hbad fun u v => ?_
      have h3 := hO u v
      unfold nres at h3
      dsimp only at h3
      rw [hω] at h3
      exact h3
    have hgood : ∀ᵐ ω ∂P, ∀ h : ℝ, Good h (dataOf F G x y ω) → Outer F G D (q R) h s C₆ x y ω := by
      filter_upwards [hres, hfam.fromBelow x y hxy] with ω hω hbelow h hg u v
      have hDpos : 0 < D := mul_pos hR0 hqR
      set a : ℝ := s - x * h + u * D with ha
      set c : ℝ := s - y * h + v * D with hc
      let un : ℕ → ℚ := fun n => below u n
      let vn : ℕ → ℚ := fun n => below v n
      have hbel : ∀ z : ℝ, (∀ n, (below z n : ℝ) < z) ∧
          Tendsto (fun n => (below z n : ℝ)) atTop (𝓝 z) := by
        intro z
        have hlt : ∀ n, (below z n : ℝ) < z := by
          intro n
          have h2 : (0 : ℝ) < 2 ^ n := by positivity
          have h3 : ((⌈z * 2 ^ n⌉ - 1 : ℤ) : ℝ) < z * 2 ^ n := by
            push_cast
            linarith [Int.ceil_lt_add_one (z * 2 ^ n)]
          unfold below
          rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat, div_lt_iff₀ h2]
          exact h3
        refine ⟨hlt, ?_⟩
        have hge : ∀ n, z - (1 / 2) ^ n ≤ (below z n : ℝ) := by
          intro n
          have h2 : (0 : ℝ) < 2 ^ n := by positivity
          unfold below
          rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat, le_div_iff₀ h2,
            sub_mul, one_div, inv_pow, inv_mul_cancel₀ h2.ne']
          push_cast
          linarith [Int.le_ceil (z * 2 ^ n)]
        have h4 : Tendsto (fun n : ℕ => z - (1 / 2 : ℝ) ^ n) atTop (𝓝 (z - 0)) :=
          tendsto_const_nhds.sub
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        rw [sub_zero] at h4
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le h4 tendsto_const_nhds hge
          fun n => (hlt n).le
      have huv : ∀ z : ℝ, Tendsto (fun n => (below z n : ℝ)) atTop (𝓝 z) := fun z => (hbel z).2
      have han : Tendsto (fun n => s - x * h + (un n : ℝ) * D) atTop (𝓝 a) :=
        ((huv u).mul_const D).const_add _
      have hcn : Tendsto (fun n => s - y * h + (vn n : ℝ) * D) atTop (𝓝 c) :=
        ((huv v).mul_const D).const_add _
      have hin : Tendsto (fun n => (s - x * h + (un n : ℝ) * D, s - y * h + (vn n : ℝ) * D))
          atTop (𝓝[Iio a ×ˢ Iio c] (a, c)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨han.prodMk_nhds hcn, Eventually.of_forall fun n => ?_⟩
        refine ⟨?_, ?_⟩
        · change s - x * h + (un n : ℝ) * D < s - x * h + u * D
          have := mul_lt_mul_of_pos_right ((hbel u).1 n) hDpos
          linarith
        · change s - y * h + (vn n : ℝ) * D < s - y * h + v * D
          have := mul_lt_mul_of_pos_right ((hbel v).1 n) hDpos
          linarith
      have hFG := (hbelow a c).comp hin
      have hL1 : Tendsto (fun n => (resid F G x y (s - x * h + (un n : ℝ) * D)
          (s - y * h + (vn n : ℝ) * D) ω).1) atTop (𝓝 (resid F G x y a c ω).1) := by
        unfold resid
        exact hFG.fst_nhds.sub ((han.sub hcn).div_const _)
      have hL2' : Tendsto (fun n => (resid F G x y (s - x * h + (un n : ℝ) * D)
          (s - y * h + (vn n : ℝ) * D) ω).2) atTop (𝓝 (resid F G x y a c ω).2) := by
        unfold resid
        exact hFG.snd_nhds.sub ((hcn.sub han).div_const _)
      have hlhs := ((hL1.div_const (q R)).abs).add ((hL2'.div_const (q R)).abs)
      have hrhs : Tendsto (fun n => C₆ * Lam (|(un n : ℝ)| + |(vn n : ℝ)|)) atTop
          (𝓝 (C₆ * Lam (|u| + |v|))) := by
        have h5 : Tendsto (fun n => |(|(un n : ℝ)| + |(vn n : ℝ)|)|) atTop
            (𝓝 (|(|u| + |v|)|)) := ((huv u).abs.add (huv v).abs).abs
        have h6 := ((h5.const_add 2).log (by positivity)).const_add 1
        exact h6.const_mul C₆
      unfold nres
      dsimp only
      refine le_of_tendsto_of_tendsto' hlhs hrhs fun n => ?_
      have h7 := hg (un n) (vn n)
      rw [hω]
      exact h7
    -- independence of the first piece and the farther portion
    have hRT : dyad j < T := hT
    obtain ⟨X, hXm, hX⟩ := (hCr Ω P F G q κ hU (dyad j) T hR0q hRT A₀).2
    have hfar := hD Ω P F G hfam.toMapFamily (dyad j) T hRT
    set H : MapData → ℝ := fun d => (s - X (s, b, d)) / R with hHdef
    have hHm : Measurable H :=
      (measurable_const.sub (hXm.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id)))).div_const _
    have hind : IndepFun (dataOf F G (dyad j) T) (dataOf F G x y) P := by
      have hp : StrictMono (![0, dyad j, T] : Fin 3 → ℚ) := by
        refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
        fin_cases i
        · exact hR0q
        · exact hRT
      have h := (hfam.indep 2 ![0, dyad j, T] hp).indepFun
        (show (1 : Fin 2) ≠ 0 by decide)
      have e1 : (![0, dyad j, T] : Fin 3 → ℚ) (1 : Fin 2).castSucc ≤ dyad j ∧ dyad j < T
          ∧ T ≤ (![0, dyad j, T] : Fin 3 → ℚ) (1 : Fin 2).succ := ⟨le_refl _, hRT, le_refl _⟩
      have e0 : (![0, dyad j, T] : Fin 3 → ℚ) (0 : Fin 2).castSucc ≤ x ∧ x < y
          ∧ y ≤ (![0, dyad j, T] : Fin 3 → ℚ) (0 : Fin 2).succ := ⟨le_refl _, hxy, hcutle⟩
      exact h.comp (φ := fun v (p : ℚ × ℚ) => v ⟨(dyad j, T), e1⟩ p.1 p.2)
        (ψ := fun v (p : ℚ × ℚ) => v ⟨(x, y), e0⟩ p.1 p.2)
        (measurable_pi_iff.2 fun p =>
          (measurable_pi_apply _).comp ((measurable_pi_apply _).comp (measurable_pi_apply _)))
        (measurable_pi_iff.2 fun p =>
          (measurable_pi_apply _).comp ((measurable_pi_apply _).comp (measurable_pi_apply _)))
    set B : Set (MapData × MapData) := {p | ¬ Good (H p.1) p.2} with hBdef
    have hBm : MeasurableSet B := by
      have hGm : MeasurableSet {p : MapData × MapData | Good (H p.1) p.2} := by
        have h : {p : MapData × MapData | Good (H p.1) p.2} = ⋂ u : ℚ, ⋂ v : ℚ,
            {p : MapData × MapData |
              |((p.2.ev (s - x * H p.1 + u * D) (s - y * H p.1 + v * D)).1
                  - ((s - x * H p.1 + u * D) - (s - y * H p.1 + v * D)) / l) / q R|
                + |((p.2.ev (s - x * H p.1 + u * D) (s - y * H p.1 + v * D)).2
                  - ((s - y * H p.1 + v * D) - (s - x * H p.1 + u * D)) / l) / q R|
                ≤ C₆ * Lam (|(u : ℝ)| + |(v : ℝ)|)} := by
          ext p
          simp only [Good, Set.mem_ofPred_eq, Set.mem_iInter]
        rw [h]
        refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
        have hA : Measurable fun p : MapData × MapData => s - x * H p.1 + u * D :=
          (measurable_const.sub ((hHm.comp measurable_fst).const_mul _)).add_const _
        have hC' : Measurable fun p : MapData × MapData => s - y * H p.1 + v * D :=
          (measurable_const.sub ((hHm.comp measurable_fst).const_mul _)).add_const _
        have hev : Measurable fun p : MapData × MapData =>
            p.2.ev (s - x * H p.1 + u * D) (s - y * H p.1 + v * D) :=
          hE.comp (measurable_snd.prodMk (hA.prodMk hC'))
        refine measurableSet_le ?_ measurable_const
        exact (continuous_abs.measurable.comp
            ((hev.fst.sub ((hA.sub hC').div_const _)).div_const _)).add
          (continuous_abs.measurable.comp
            ((hev.snd.sub ((hC'.sub hA).div_const _)).div_const _))
      exact hGm.compl
    have hsub : P {ω | ¬ First F G q C₆ L j (h0 F q A₀ (dyad j) T s b ω) s ω}
        ≤ P {ω | (dataOf F G (dyad j) T ω, dataOf F G x y ω) ∈ B} := by
      refine measure_mono_ae ?_
      filter_upwards [hgood, hX] with ω hg hXω hbad hG
      apply hbad
      have hH : H (dataOf F G (dyad j) T ω) = h0 F q A₀ (dyad j) T s b ω := by
        simp only [hHdef, hXω, h0, hRdef]
      rw [hH] at hG
      exact hg _ hG
    refine hsub.trans ?_
    have hmY : Measurable (dataOf F G (dyad j) T) := hfar.1
    have hmd : Measurable (dataOf F G x y) := hdata.1
    have hpair := (indepFun_iff_map_prod_eq_prod_map_map hmY.aemeasurable hmd.aemeasurable).1 hind
    have hprob : IsProbabilityMeasure (P.map (dataOf F G (dyad j) T)) :=
      (Measure.isProbabilityMeasure_map_iff hmY.aemeasurable).2 inferInstance
    have h3 : P {ω | (dataOf F G (dyad j) T ω, dataOf F G x y ω) ∈ B}
        = ((P.map (dataOf F G (dyad j) T)).prod (P.map (dataOf F G x y))) B := by
      rw [← hpair, Measure.map_apply (hmY.prodMk hmd) hBm]
      rfl
    rw [h3, Measure.prod_apply hBm]
    refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal (Ct * Real.exp (-t)))
      fun e => ?_) ?_
    · rw [Measure.map_apply hmd (measurable_prodMk_left hBm)]
      exact hfix (H e)
    · rw [lintegral_const, measure_univ, mul_one]
  · -- the third piece
    set x : ℚ := cut1 L j + r with hx
    set y : ℚ := dyad j with hy
    have hrR : (r : ℝ) ≤ R / 4 := by
      rw [hRdef]
      have h : ((r : ℚ) : ℝ) ≤ ((dyad j / 4 : ℚ) : ℝ) := by exact_mod_cast hr4
      simpa using h
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    set l : ℝ := (y : ℝ) - x with hldef
    have hly : l = R - (cut1 L j : ℝ) - r := by
      rw [hldef, hx, hy, hRdef, Rat.cast_add]
      ring
    have hl2 : R / 2 ≤ l := by linarith
    have hl : 0 < l := by linarith
    have hlR : l ≤ R := by linarith
    have hxy : x < y := by
      have h : (x : ℝ) < (y : ℝ) := by linarith
      exact_mod_cast h
    have hql : 0 < q l := hfam.q_pos _ hl
    have hratio := OuterPiece_ratio hU l R hl hlR
    set ρ : ℝ := R * q R / (l * q l) with hρdef
    have hlogρ : Real.log ρ ≤ 3 := by
      have h1 : R / l ≤ 2 := by
        rw [div_le_iff₀ hl]
        linarith
      have h2 : ρ ≤ 4 :=
        hratio.2.2.trans ((pow_le_pow_left₀ (div_pos hR0 hl).le h1 2).trans (by norm_num))
      have h3 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hratio.2.1)
      linarith
    have hlog0 : 0 ≤ Real.log ρ := Real.log_nonneg hratio.2.1
    have h2 : 2 * Ct * (q l / q R) ≤ C₆ := by
      have := mul_le_mul_of_nonneg_left hratio.1 (show 0 ≤ 2 * Ct by linarith)
      linarith
    have h1 : 2 * Ct * (q l / q R) * (t₃ + Real.log ρ) ≤ C₆ := by
      have h3 : 2 * Ct * (q l / q R) ≤ 2 * Ct := by
        have := mul_le_mul_of_nonneg_left hratio.1 (show 0 ≤ 2 * Ct by linarith)
        linarith
      exact (mul_le_mul h3 (by linarith : t₃ + Real.log ρ ≤ t₃ + 3) (by linarith)
        (by linarith)).trans hC3
    have hbad : P {ω | ¬ Third F G q C₆ L j r h s ω} ≤ ENNReal.ofReal (1 / 10) := by
      refine le_trans (measure_mono ?_) ((htail x y hxy (s - x * h) (s - y * h) t₃ ht31).trans
        (ENNReal.ofReal_le_ofReal ?_))
      · intro ω hω
        by_contra hcon
        simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hcon
        refine hω ?_
        exact OuterPiece_det F G q x y (Dq q R) (q R) h s C₆ Ct t₃ ω hl hql hqR hCt
          hratio.2.1 h1 h2 hcon
      · have h3 : t₃ ≤ Real.exp t₃ := by linarith [Real.add_one_le_exp t₃]
        have h4 : 10 * Ct ≤ Real.exp t₃ := (le_max_right _ _).trans h3
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        linarith
    have h5 := measure_univ_le_add_compl (μ := P) {ω | Third F G q C₆ L j r h s ω}
    rw [measure_univ] at h5
    have h6 : (1 : ℝ≥0∞) ≤ P {ω | Third F G q C₆ L j r h s ω} + ENNReal.ofReal (1 / 10) :=
      h5.trans (add_le_add le_rfl hbad)
    have h7 : (1 : ℝ≥0∞) = ENNReal.ofReal (9 / 10) + ENNReal.ofReal (1 / 10) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num, ENNReal.ofReal_one]
    rw [h7] at h6
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h6

end ArwHyper.RunningMaxima
