/-
Lines 928-929: the limiting maps are continuous at every deterministic input pair, and
the copies converge there. The oscillation bound for the discrete maps passes to the copies, then
to the rational values of the limit, then to its extension from below.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.LimitFamily.Basics
import PairedD1.LimitFamily.DiscreteMeasurable

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The number of sites of `(x, y]` at level `j`. -/
private noncomputable def L6c_m (S : Scales) (j : ℕ) (x y : ℚ) : ℕ :=
  (⌊(S.n j : ℚ) * y⌋ - ⌊(S.n j : ℚ) * x⌋).toNat

private lemma L6c_sites (S : Scales) (j : ℕ) (x y : ℚ) (h : x < y) :
    (S.n j : ℝ) * ((y : ℝ) - x) - 1 ≤ L6c_m S j x y ∧
      (L6c_m S j x y : ℝ) ≤ (S.n j : ℝ) * ((y : ℝ) - x) + 1 := by
  have hmono : ⌊(S.n j : ℚ) * x⌋ ≤ ⌊(S.n j : ℚ) * y⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _))
  have hm : (L6c_m S j x y : ℤ) = ⌊(S.n j : ℚ) * y⌋ - ⌊(S.n j : ℚ) * x⌋ :=
    Int.toNat_of_nonneg (by omega)
  have hm' : (L6c_m S j x y : ℝ)
      = (⌊(S.n j : ℚ) * y⌋ : ℝ) - (⌊(S.n j : ℚ) * x⌋ : ℝ) := by exact_mod_cast hm
  have key : ∀ z : ℚ, (S.n j : ℝ) * z - 1 ≤ (⌊(S.n j : ℚ) * z⌋ : ℝ) ∧
      (⌊(S.n j : ℚ) * z⌋ : ℝ) ≤ (S.n j : ℝ) * z := by
    intro z
    have h1 : (S.n j : ℚ) * z - 1 ≤ (⌊(S.n j : ℚ) * z⌋ : ℚ) := (Int.sub_one_lt_floor _).le
    have h2 : (⌊(S.n j : ℚ) * z⌋ : ℚ) ≤ (S.n j : ℚ) * z := Int.floor_le _
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  obtain ⟨hx1, hx2⟩ := key x
  obtain ⟨hy1, hy2⟩ := key y
  constructor <;> rw [hm'] <;> linarith

/-- The scales along the subsequence for a macroscopic interval. -/
private lemma L6c_scales (𝓜 : Set Model) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales} (hS : ScaleHyp 𝓜 lam b B κ q S)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (x y : ℚ) (hxy : x < y) :
    Tendsto (fun j => (L6c_m S (φ j) x y : ℝ) / S.n (φ j)) atTop (𝓝 ((y : ℝ) - x)) ∧
    Tendsto (fun j => L6c_m S (φ j) x y) atTop atTop ∧
    Tendsto (fun j => (S.n (φ j) : ℝ)) atTop atTop ∧
    Tendsto (fun j => S.unit (φ j)) atTop atTop ∧ 0 < q ((y : ℝ) - x) ∧
    Tendsto (fun j => S.Q (φ j) (L6c_m S (φ j) x y) / S.unit (φ j)) atTop
      (𝓝 (q ((y : ℝ) - x))) := by
  have hl : (0 : ℝ) < (y : ℝ) - x := sub_pos.2 (by exact_mod_cast hxy)
  set l : ℝ := (y : ℝ) - x with hldef
  have hB : 0 ≤ B := hS.b_pos.le.trans hS.b_le
  have hn : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hS.n_top
  have hn1 : ∀ᶠ j in atTop, (1 : ℝ) ≤ S.n j := hn.eventually_ge_atTop 1
  have hratio : Tendsto (fun j => (L6c_m S j x y : ℝ) / S.n j) atTop (𝓝 l) := by
    have h0 : Tendsto (fun j => ((S.n j : ℝ))⁻¹) atTop (𝓝 0) := hn.inv_tendsto_atTop
    have h1 := (tendsto_const_nhds (x := l)).sub h0
    have h2 := (tendsto_const_nhds (x := l)).add h0
    rw [sub_zero] at h1
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
    · filter_upwards [hn1] with j hj
      have hpos : (0 : ℝ) < S.n j := one_pos.trans_le hj
      have h := (L6c_sites S j x y hxy).1
      rw [← hldef] at h
      rw [le_div_iff₀ hpos, sub_mul, inv_mul_cancel₀ hpos.ne']
      linarith
    · filter_upwards [hn1] with j hj
      have hpos : (0 : ℝ) < S.n j := one_pos.trans_le hj
      have h := (L6c_sites S j x y hxy).2
      rw [← hldef] at h
      rw [div_le_iff₀ hpos, add_mul, inv_mul_cancel₀ hpos.ne']
      linarith
  have hm : Tendsto (fun j => L6c_m S j x y) atTop atTop := by
    refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono (fun j => (L6c_sites S j x y hxy).1) ?_)
    exact tendsto_atTop_add_const_right _ _ (hn.atTop_mul_const hl)
  have hu : Tendsto (fun j => S.unit j) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hS.low_top
    filter_upwards [hS.n_top.eventually_ge_atTop 1] with j hj
    have hpos : (0 : ℝ) < S.n j := by exact_mod_cast hj
    have h := (hS.ratio j 1 (S.n j) le_rfl hj).2
    have h1 : (((1 : ℕ) : ℝ) / S.n j) ^ b ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ hS.b_pos.le
      rw [div_le_one hpos]
      exact_mod_cast hj
    exact (div_le_one (hS.pos j _ hj)).1 (h.trans h1)
  have hconv : Tendsto (fun j => S.Q j (L6c_m S j x y) / S.unit j) atTop (𝓝 (q l)) :=
    hS.conv (fun j => L6c_m S j x y) l hl hratio
  have hq : 0 < q l := by
    have hmin : 0 < min (l / 2) 1 := lt_min (by linarith) one_pos
    refine (Real.rpow_pos_of_pos hmin B).trans_le (ge_of_tendsto hconv ?_)
    filter_upwards [hm.eventually_ge_atTop 1, hS.n_top.eventually_ge_atTop 1,
      hratio.eventually (lt_mem_nhds (half_lt_self hl))] with j hm1 hnj hhalf
    have hnpos : (0 : ℝ) < S.n j := by exact_mod_cast hnj
    have hmpos : (0 : ℝ) < L6c_m S j x y := by exact_mod_cast hm1
    have hQn : 0 < S.unit j := hS.pos j _ hnj
    rcases le_total (L6c_m S j x y) (S.n j) with h | h
    · refine le_trans ?_ (hS.ratio j _ _ hm1 h).1
      exact Real.rpow_le_rpow hmin.le ((min_le_left _ _).trans hhalf.le) hB
    · have h1 := (hS.ratio j _ _ hnj h).2
      have h2 : ((S.n j : ℝ) / L6c_m S j x y) ^ b ≤ 1 := by
        refine Real.rpow_le_one (by positivity) ?_ hS.b_pos.le
        rw [div_le_one hmpos]
        exact_mod_cast h
      have h3 : S.unit j ≤ S.Q j (L6c_m S j x y) :=
        (div_le_one (hS.pos j _ hm1)).1 (h1.trans h2)
      refine (Real.rpow_le_one hmin.le (min_le_right _ _) hB).trans ?_
      rwa [one_le_div hQn]
  exact ⟨hratio.comp hφ.tendsto_atTop, hm.comp hφ.tendsto_atTop, hn.comp hφ.tendsto_atTop,
    hu.comp hφ.tendsto_atTop, hq, hconv.comp hφ.tendsto_atTop⟩

private lemma L6c_floor (D : ℕ → ℝ) (hD : Tendsto D atTop atTop) (z : ℝ) :
    Tendsto (fun j => (⌊D j * z⌋ : ℝ) / D j) atTop (𝓝 z) := by
  have h0 : Tendsto (fun j => (D j)⁻¹) atTop (𝓝 0) := hD.inv_tendsto_atTop
  have h1 := (tendsto_const_nhds (x := z)).sub h0
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [hD.eventually_gt_atTop 0] with j hj
    rw [le_div_iff₀ hj, sub_mul, inv_mul_cancel₀ hj.ne', mul_comm]
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [hD.eventually_gt_atTop 0] with j hj
    rw [div_le_iff₀ hj, mul_comm z]
    exact Int.floor_le _

/-- The integer input of a rational representative. -/
private lemma L6c_ratIn (D : ℝ) (hD : 0 < D) (z : ℤ) : ⌊D * (ratIn D z : ℝ)⌋ = z := by
  have hex : ∃ a' : ℚ, ⌊D * a'⌋ = z := by
    obtain ⟨w, hw1, hw2⟩ := exists_rat_btwn (show (z : ℝ) / D < ((z : ℝ) + 1) / D from
      div_lt_div_of_pos_right (lt_add_one _) hD)
    refine ⟨w, Int.floor_eq_iff.2 ⟨?_, ?_⟩⟩
    · rw [div_lt_iff₀ hD, mul_comm] at hw1
      exact hw1.le
    · rwa [lt_div_iff₀ hD, mul_comm] at hw2
  unfold ratIn
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- The two responses of the family at a rational input pair. -/
private def L6c_val (z : Coord → ℝ) (x y : ℚ) (p : ℚ × ℚ) : ℝ × ℝ :=
  (z (vc x y p.1 p.2 false), z (vc x y p.1 p.2 true))

private lemma L6c_val_meas (x y : ℚ) (p : ℚ × ℚ) : Measurable fun z => L6c_val z x y p :=
  (measurable_pi_apply _).prodMk (measurable_pi_apply _)

private lemma L6c_val_coord (lam : Model) (S : Scales) (j : ℕ) (x y : ℚ) (hxy : x < y)
    (p : ℚ × ℚ) (ω : LineEnv) :
    L6c_val (coord lam S j ω) x y p
      = discAt lam (S.θ j) S j x y ⌊S.inUnit j * p.1⌋ ⌊S.inUnit j * p.2⌋ ω := by
  have h : ∀ s : Bool, coord lam S j ω (vc x y p.1 p.2 s)
      = pick s (discAt lam (S.θ j) S j x y ⌊S.inUnit j * p.1⌋ ⌊S.inUnit j * p.2⌋ ω) := by
    intro s
    change (if x < y then _ else _) = _
    rw [ite_eq_left hxy]
  unfold L6c_val
  rw [h, h]
  rfl

/-- The copies at one level have the law of the discrete family. -/
private lemma L6c_law (𝓜 : Set Model) (sh : LineShiftStmt 𝓜) {lam : Model} (hlam : lam ∈ 𝓜) {S : Scales} {φ : ℕ → ℕ} (r : Rep lam S φ) (j : ℕ)
    (E : Set (Coord → ℝ)) (hE : MeasurableSet E) :
    r.P {ω | r.Yd j ω ∈ E} = lawLeft lam {ω | coord lam S (φ j) ω ∈ E} := by
  have hcoord : AEMeasurable (fun ω => coord lam S (φ j) ω) (lawLeft lam) :=
    (L5a_holds 𝓜 sh lam S hlam (φ j)).aemeasurable
  change r.P (r.Yd j ⁻¹' E) = lawLeft lam ((fun ω => coord lam S (φ j) ω) ⁻¹' E)
  rw [← Measure.map_apply (r.meas_d j) hE, r.law j, Measure.map_apply_of_aemeasurable hcoord hE]

/-- The oscillation bound at the level of the interval `(x, y]`, in input units. -/
private lemma L6c_osc (𝓜 : Set Model) (sh : LineShiftStmt 𝓜) (osc : OscStmt 𝓜) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ}
    {S : Scales} (hS : ScaleHyp 𝓜 lam b B κ q S) (φ : ℕ → ℕ) (hφ : StrictMono φ) (x y : ℚ)
    (hxy : x < y) (α γ ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, lawLeft lam {ω | ∃ a c a' c' : ℤ,
      |(a : ℝ) / S.inUnit (φ j) - α| ≤ δ ∧ |(c : ℝ) / S.inUnit (φ j) - γ| ≤ δ ∧
      |(a' : ℝ) / S.inUnit (φ j) - α| ≤ δ ∧ |(c' : ℝ) / S.inUnit (φ j) - γ| ≤ δ ∧
      ε < ‖discAt lam (S.θ (φ j)) S (φ j) x y a c ω
        - discAt lam (S.θ (φ j)) S (φ j) x y a' c' ω‖} ≤ ENNReal.ofReal η := by
  have hlam := hS.lam_mem
  obtain ⟨hmn, hmtop, hntop, hutop, hq, hQu⟩ := L6c_scales 𝓜 hS φ hφ x y hxy
  have hl : (0 : ℝ) < (y : ℝ) - x := sub_pos.2 (by exact_mod_cast hxy)
  set l : ℝ := (y : ℝ) - x with hldef
  set k : ℝ := l * q l with hkdef
  have hk : 0 < k := mul_pos hl hq
  let m : ℕ → ℕ := fun j => L6c_m S (φ j) x y
  let U : ℕ → ℝ := fun j => S.unit (φ j)
  let D : ℕ → ℝ := fun j => S.inUnit (φ j)
  let BD : ℕ → ℝ := fun j => bigD (S.Q (φ j)) (m j)
  have hDtop : Tendsto D atTop atTop := hntop.atTop_mul_atTop₀ hutop
  have hBD : Tendsto (fun j => BD j / D j) atTop (𝓝 k) := by
    have h0 : Tendsto (fun j => ((S.n (φ j) : ℝ))⁻¹) atTop (𝓝 0) := hntop.inv_tendsto_atTop
    have h1 := (hmn.add h0).mul hQu
    rw [add_zero] at h1
    refine h1.congr fun j => ?_
    change _ = ((m j : ℝ) + 1) * S.Q (φ j) (m j) / ((S.n (φ j) : ℝ) * U j)
    rw [mul_div_mul_comm, add_div, one_div]
  set ε₀ : ℝ := min η (ε / (q l + 1)) with hε₀def
  have hq1 : 0 < q l + 1 := by linarith
  have hε₀ : 0 < ε₀ := lt_min hη (div_pos hε hq1)
  obtain ⟨δ₀, Q₀, m₀, hδ₀, hosc⟩ :=
    osc lam b B ⟨hlam, hS.b_pos, hS.b_le, hS.B_lt⟩ (α / k) (γ / k) ε₀ hε₀
  have hδ : 0 < δ₀ * k / 4 := by positivity
  refine ⟨δ₀ * k / 4, hδ, ?_⟩
  have hnear : ∀ w : ℝ, ∀ᶠ j in atTop, ∀ z : ℤ, |(z : ℝ) / D j - w| ≤ δ₀ * k / 4 →
      |(z : ℝ) - w / k * BD j| ≤ δ₀ * BD j := by
    intro w
    have h1 : Tendsto (fun j => w / k * (BD j / D j)) atTop (𝓝 w) := by
      have h := hBD.const_mul (w / k)
      rwa [div_mul_cancel₀ _ hk.ne'] at h
    filter_upwards [hDtop.eventually_gt_atTop 0, hBD.eventually (lt_mem_nhds (half_lt_self hk)),
      (Metric.tendsto_nhds.1 h1) _ hδ] with j hD hB hw z hz
    rw [Real.dist_eq, abs_sub_comm] at hw
    have h2 := abs_sub_le ((z : ℝ) / D j) w (w / k * (BD j / D j))
    have h3 : k / 2 * D j ≤ BD j := ((lt_div_iff₀ hD).1 hB).le
    have e : (z : ℝ) - w / k * BD j = ((z : ℝ) / D j - w / k * (BD j / D j)) * D j := by
      field_simp
    rw [e, abs_mul, abs_of_pos hD]
    have h4 : |(z : ℝ) / D j - w / k * (BD j / D j)| ≤ δ₀ * (k / 2) := by linarith
    refine (mul_le_mul_of_nonneg_right h4 hD.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 hδ₀.le
  filter_upwards [hnear α, hnear γ, hQu.eventually (gt_mem_nhds (lt_add_one (q l))),
    (hS.low_top.comp hφ.tendsto_atTop).eventually_ge_atTop Q₀,
    hmtop.eventually_ge_atTop (max m₀ 1), hutop.eventually_gt_atTop 0] with j ha hc hQ hQ0 hm hu
  have hm1 : 1 ≤ m j := (le_max_right _ _).trans hm
  have hsc : ScalesUpTo lam b B (S.Q (φ j)) (m j) :=
    ⟨fun i hi _ => hS.pos _ i hi, fun i i' h1 h2 _ => hS.ratio _ i i' h1 h2,
      fun i hi _ θ => hS.moment _ i hi θ⟩
  have hQpos : 0 < S.Q (φ j) (m j) := hS.pos _ _ hm1
  set u : ℤ := ⌊(S.n (φ j) : ℚ) * x⌋ with hudef
  set θ' : ℝ := S.θ (φ j) + u * lam.rho with hθ'
  have hO := hosc (m j) (S.Q (φ j)) hsc hQ0 (m j) ((le_max_left _ _).trans hm) hm1 le_rfl θ'
  have hd : ∀ (ω : LineEnv) (a c : ℤ), discAt lam (S.θ (φ j)) S (φ j) x y a c ω
      = (U j)⁻¹ • resp lam θ' (trans u ω) 0 (m j) a c := by
    intro ω a c
    rw [← (sh lam hlam).2.2 (S.θ (φ j)) ω u (m j) a c]
    exact Prod.ext (div_eq_inv_mul _ _) (div_eq_inv_mul _ _)
  have hT := ((sh lam hlam).2.1 u)
  refine le_trans (measure_mono (t := trans u ⁻¹' {ω | ∃ a c a' c' : ℤ,
      |(a : ℝ) - α / k * BD j| ≤ δ₀ * BD j ∧ |(c : ℝ) - γ / k * BD j| ≤ δ₀ * BD j ∧
      |(a' : ℝ) - α / k * BD j| ≤ δ₀ * BD j ∧ |(c' : ℝ) - γ / k * BD j| ≤ δ₀ * BD j ∧
      ε₀ * S.Q (φ j) (m j)
        < bigger (resp lam θ' ω 0 (m j) a c - resp lam θ' ω 0 (m j) a' c')}) ?_) ?_
  · rintro ω ⟨a, c, a', c', h1, h2, h3, h4, h5⟩
    refine ⟨a, c, a', c', ha a h1, hc c h2, ha a' h3, hc c' h4, ?_⟩
    rw [hd, hd, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu),
      inv_mul_eq_div, lt_div_iff₀ hu] at h5
    refine lt_of_le_of_lt ?_ h5
    have h6 : ε₀ * S.Q (φ j) (m j) ≤ ε / (q l + 1) * ((q l + 1) * U j) :=
      mul_le_mul (min_le_right _ _) ((div_lt_iff₀ hu).1 hQ).le hQpos.le
        (div_nonneg hε.le hq1.le)
    rwa [← mul_assoc, div_mul_cancel₀ _ hq1.ne'] at h6
  · refine (Measure.le_map_apply hT.measurable.aemeasurable _).trans ?_
    rw [hT.map_eq]
    exact hO.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))

private lemma L6c_neBot (a c : ℝ) : (ratBelow a c).NeBot := by
  refine comap_neBot fun t ht => ?_
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 ht
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_self a hε)
  obtain ⟨p', hp1', hp2'⟩ := exists_rat_btwn (sub_lt_self c hε)
  refine ⟨(p, p'), h ⟨?_, hp2, hp2'⟩⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> linarith

theorem L6c_holds (𝓜 : Set Model) : L6c 𝓜 := by
  intro sh osc ext rises lam b B κ q S hS φ hφ r x y hxy α γ
  have hsmall := rises.1 lam b B κ q S hS φ hφ r x y hxy
  obtain ⟨-, -, hntop, hutop, -, -⟩ := L6c_scales 𝓜 hS φ hφ x y hxy
  have hDtop : Tendsto (fun j => S.inUnit (φ j)) atTop atTop := hntop.atTop_mul_atTop₀ hutop
  let near : ℝ → ℚ × ℚ → Prop := fun δ p => |(p.1 : ℝ) - α| < δ ∧ |(p.2 : ℝ) - γ| < δ
  have hnear_ex : ∀ δ : ℝ, 0 < δ → ∃ p, near δ p := by
    intro δ hδ
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show α - δ < α + δ by linarith)
    obtain ⟨p', hp1', hp2'⟩ := exists_rat_btwn (show γ - δ < γ + δ by linarith)
    exact ⟨(p, p'), abs_lt.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩,
      abs_lt.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩⟩
  have hfloor : ∀ (w z δ : ℝ), |w - z| < δ → ∀ᶠ j in atTop,
      |(⌊S.inUnit (φ j) * w⌋ : ℝ) / S.inUnit (φ j) - z| ≤ δ := by
    intro w z δ h
    have h1 := ((L6c_floor _ hDtop w).sub_const z).abs
    exact (h1.eventually (gt_mem_nhds h)).mono fun j hj => hj.le
  have hconv : ∀ᵐ ω ∂r.P, ∀ p : ℚ × ℚ,
      Tendsto (fun j => L6c_val (r.Yd j ω) x y p) atTop (𝓝 (L6c_val (r.Y ω) x y p)) := by
    filter_upwards [r.conv] with ω h p
    exact (tendsto_pi_nhds.1 h _).prodMk_nhds (tendsto_pi_nhds.1 h _)
  -- oscillation of the rational values of the limit near `(α, γ)`
  have hbad : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧ r.P {ω | ∃ p p' : ℚ × ℚ,
      near δ p ∧ near δ p' ∧ ε < ‖L6c_val (r.Y ω) x y p - L6c_val (r.Y ω) x y p'‖}
        ≤ ENNReal.ofReal η := by
    intro ε η hε hη
    obtain ⟨δ, hδ, hK⟩ := L6c_osc 𝓜 sh osc hS φ hφ x y hxy α γ ε η hε hη
    refine ⟨δ, hδ, ?_⟩
    let T := {t : (ℚ × ℚ) × (ℚ × ℚ) // near δ t.1 ∧ near δ t.2}
    let E : T → Set r.Ω := fun t =>
      {ω | ε < ‖L6c_val (r.Y ω) x y t.1.1 - L6c_val (r.Y ω) x y t.1.2‖}
    let s : Finset T → Set r.Ω := fun F => ⋃ t ∈ F, E t
    have hs : Monotone s := fun F F' h => Set.biUnion_subset_biUnion_left h
    have hsub : {ω | ∃ p p' : ℚ × ℚ, near δ p ∧ near δ p' ∧
        ε < ‖L6c_val (r.Y ω) x y p - L6c_val (r.Y ω) x y p'‖} ⊆ ⋃ F, s F := by
      rintro ω ⟨p, p', h1, h2, h3⟩
      refine Set.mem_iUnion.2 ⟨{⟨(p, p'), h1, h2⟩}, ?_⟩
      exact Set.mem_biUnion (Finset.mem_singleton_self _) h3
    refine (measure_mono hsub).trans ?_
    rw [hs.directed_le.measure_iUnion]
    refine iSup_le fun F => ?_
    let G : ℕ → Set r.Ω := fun j => {ω | r.Yd j ω ∈
      ⋃ t ∈ F, {z | ε < ‖L6c_val z x y t.1.1 - L6c_val z x y t.1.2‖}}
    have hG : ∀ᶠ j in atTop, r.P (G j) ≤ ENNReal.ofReal η := by
      have h1 : ∀ᶠ j in atTop, ∀ t ∈ F,
          |(⌊S.inUnit (φ j) * t.1.1.1⌋ : ℝ) / S.inUnit (φ j) - α| ≤ δ ∧
          |(⌊S.inUnit (φ j) * t.1.1.2⌋ : ℝ) / S.inUnit (φ j) - γ| ≤ δ ∧
          |(⌊S.inUnit (φ j) * t.1.2.1⌋ : ℝ) / S.inUnit (φ j) - α| ≤ δ ∧
          |(⌊S.inUnit (φ j) * t.1.2.2⌋ : ℝ) / S.inUnit (φ j) - γ| ≤ δ := by
        refine (Finset.eventually_all F).2 fun t _ => ?_
        filter_upwards [hfloor _ _ _ t.2.1.1, hfloor _ _ _ t.2.1.2, hfloor _ _ _ t.2.2.1,
          hfloor _ _ _ t.2.2.2] with j a b c d
        exact ⟨a, b, c, d⟩
      filter_upwards [hK, h1] with j hj h
      have hE : MeasurableSet
          (⋃ t ∈ F, {z : Coord → ℝ | ε < ‖L6c_val z x y t.1.1 - L6c_val z x y t.1.2‖}) :=
        Finset.measurableSet_biUnion F fun t _ => measurableSet_lt measurable_const
          ((L6c_val_meas x y _).sub (L6c_val_meas x y _)).norm
      change r.P {ω | r.Yd j ω ∈ _} ≤ _
      rw [L6c_law 𝓜 sh hS.lam_mem r j _ hE]
      refine le_trans (measure_mono fun ω hω => ?_) hj
      obtain ⟨t, ht, h3⟩ := Set.mem_iUnion₂.1 hω
      rw [Set.mem_ofPred_eq, L6c_val_coord _ _ _ _ _ hxy, L6c_val_coord _ _ _ _ _ hxy] at h3
      exact ⟨_, _, _, _, (h t ht).1, (h t ht).2.1, (h t ht).2.2.1, (h t ht).2.2.2, h3⟩
    have hlim : ∀ᵐ ω ∂r.P, ω ∈ s F → ω ∈ ⋃ N, ⋂ j ∈ Set.Ici N, G j := by
      filter_upwards [hconv] with ω h hω
      obtain ⟨t, ht, h3⟩ := Set.mem_iUnion₂.1 hω
      have h4 := (((h t.1.1).sub (h t.1.2)).norm).eventually (lt_mem_nhds h3)
      obtain ⟨N, hN⟩ := eventually_atTop.1 h4
      exact Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 fun j hj =>
        Set.mem_biUnion ht (hN j hj)⟩
    refine (measure_mono_ae hlim).trans ?_
    have hmono : Monotone fun N => ⋂ j ∈ Set.Ici N, G j := fun N N' h =>
      Set.biInter_subset_biInter_left (Set.Ici_subset_Ici.2 h)
    rw [hmono.measure_iUnion]
    refine iSup_le fun N => ?_
    obtain ⟨j, hj, hjN⟩ := (hG.and (eventually_ge_atTop N)).exists
    exact (measure_mono (Set.biInter_subset_of_mem hjN)).trans hj
  have hosc : ∀ᵐ ω ∂r.P, ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ p p', near δ p → near δ p' →
      ‖L6c_val (r.Y ω) x y p - L6c_val (r.Y ω) x y p'‖ ≤ 1 / ((n : ℝ) + 1) := by
    refine ae_all_iff.2 fun n => ae_iff.2 (le_antisymm ?_ bot_le)
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨δ, hδ, h⟩ := hbad (1 / ((n : ℝ) + 1)) η (by positivity) (by exact_mod_cast hη)
    rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
    refine le_trans (measure_mono fun ω hω => ?_) h
    by_contra hcon
    refine hω ⟨δ, hδ, fun p p' hp hp' => ?_⟩
    by_contra hlt
    exact hcon ⟨p, p', hp, hp', not_le.1 hlt⟩
  -- the extension from below is the limit of the rational values
  have hext : ∀ᵐ ω ∂r.P, ∀ p : ℝ × ℝ,
      Tendsto (fun w : ℚ × ℚ => L6c_val (r.Y ω) x y w) (ratBelow p.1 p.2)
        (𝓝 (limF r x y p.1 p.2 ω, limG r x y p.1 p.2 ω)) := by
    filter_upwards [hsmall] with ω h p
    exact (((ext _ h.1).1 p.1 p.2)).prodMk_nhds ((ext _ h.2.1).1 p.1 p.2)
  have hinto : ∀ (p : ℝ × ℝ) (δ : ℝ), |p.1 - α| < δ → |p.2 - γ| < δ →
      ∀ᶠ w in ratBelow p.1 p.2, near δ w := by
    intro p δ h1 h2
    have h3 : Tendsto (fun w : ℚ × ℚ => ((w.1 : ℝ), (w.2 : ℝ))) (ratBelow p.1 p.2)
        (𝓝 (p.1, p.2)) := tendsto_comap.mono_right nhdsWithin_le_nhds
    have h4 := (h3.fst_nhds.sub_const α).abs.eventually (gt_mem_nhds h1)
    have h5 := (h3.snd_nhds.sub_const γ).abs.eventually (gt_mem_nhds h2)
    exact h4.and h5
  have hclose : ∀ᵐ ω ∂r.P, ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ × ℝ, |p.1 - α| < δ →
      |p.2 - γ| < δ → ∀ w, near δ w →
      ‖(limF r x y p.1 p.2 ω, limG r x y p.1 p.2 ω) - L6c_val (r.Y ω) x y w‖
        ≤ 1 / ((n : ℝ) + 1) := by
    filter_upwards [hosc, hext] with ω h1 h2 n
    obtain ⟨δ, hδ, h⟩ := h1 n
    refine ⟨δ, hδ, fun p hp1 hp2 w hw => ?_⟩
    have := L6c_neBot p.1 p.2
    refine le_of_tendsto ((h2 p).sub_const _).norm ?_
    exact (hinto p δ hp1 hp2).mono fun w' hw' => h w' w hw' hw
  refine ⟨?_, fun a c ha hc ε hε => ?_⟩
  · filter_upwards [hclose] with ω h
    refine Metric.continuousAt_iff.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨δ, hδ, h'⟩ := h n
    refine ⟨δ, hδ, fun p hp => ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hp
    obtain ⟨w, hw⟩ := hnear_ex δ hδ
    have h1 := h' p hp.1 hp.2 w hw
    have h2 := h' (α, γ) (by simpa using hδ) (by simpa using hδ) w hw
    rw [← dist_eq_norm] at h1 h2
    have h3 := dist_triangle_right (limF r x y p.1 p.2 ω, limG r x y p.1 p.2 ω)
      (limF r x y α γ ω, limG r x y α γ ω) (L6c_val (r.Y ω) x y w)
    exact lt_of_le_of_lt h3 (by linarith)
  · refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
    obtain ⟨ρ, hρ0, hρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hη
    have hρpos : (0 : ℝ) < ρ := by exact_mod_cast hρ0
    have h3 : (0 : ℝ) < ρ / 3 := by positivity
    have he : (0 : ℝ) < ε / 3 := by positivity
    obtain ⟨δ₁, hδ₁, h1⟩ := hbad (ε / 4) (ρ / 3) (by positivity) h3
    obtain ⟨δ₂, hδ₂, h2⟩ := L6c_osc 𝓜 sh osc hS φ hφ x y hxy α γ (ε / 3) (ρ / 3) he h3
    obtain ⟨w, hw⟩ := hnear_ex (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
    have hw1 : near δ₁ w := ⟨hw.1.trans_le (min_le_left _ _), hw.2.trans_le (min_le_left _ _)⟩
    have hw2 : near δ₂ w := ⟨hw.1.trans_le (min_le_right _ _), hw.2.trans_le (min_le_right _ _)⟩
    set L : r.Ω → ℝ × ℝ := fun ω => (limF r x y α γ ω, limG r x y α γ ω) with hL
    -- the limit at the fixed rational point
    have hC : r.P {ω | ε / 3 < ‖L6c_val (r.Y ω) x y w - L ω‖} ≤ ENNReal.ofReal (ρ / 3) := by
      refine le_trans (measure_mono_ae ?_) h1
      filter_upwards [hext] with ω h hω
      have := L6c_neBot α γ
      have h4 : ε / 4 < ‖L6c_val (r.Y ω) x y w - L ω‖ := lt_trans (by linarith) hω
      have h5 := (((h (α, γ)).const_sub (L6c_val (r.Y ω) x y w)).norm).eventually
        (lt_mem_nhds h4)
      obtain ⟨w', h6, h7⟩ := (h5.and (hinto (α, γ) δ₁ (by simpa using hδ₁)
        (by simpa using hδ₁))).exists
      exact ⟨w, w', hw1, h7, h6⟩
    -- the copies at the fixed rational point
    have hmeas : ∀ j, Measurable fun ω => L6c_val (r.Yd j ω) x y w := fun j =>
      (L6c_val_meas x y w).comp (r.meas_d j)
    have hB : ∀ᶠ j in atTop, r.P {ω | ε / 3 ≤
        ‖L6c_val (r.Yd j ω) x y w - L6c_val (r.Y ω) x y w‖} ≤ ENNReal.ofReal (ρ / 3) := by
      have h4 : TendstoInMeasure r.P (fun j ω => L6c_val (r.Yd j ω) x y w) atTop
          (fun ω => L6c_val (r.Y ω) x y w) :=
        tendstoInMeasure_of_tendsto_ae (fun j => (hmeas j).aestronglyMeasurable)
          (hconv.mono fun ω h => h w)
      exact ENNReal.tendsto_nhds_zero.1 (tendstoInMeasure_iff_norm.1 h4 _ he) _
        (ENNReal.ofReal_pos.2 h3)
    filter_upwards [h2, hB, hDtop.eventually_gt_atTop 0,
      (Metric.tendsto_nhds.1 ha) δ₂ hδ₂, (Metric.tendsto_nhds.1 hc) δ₂ hδ₂,
      hfloor _ _ _ hw2.1, hfloor _ _ _ hw2.2] with j hj hjB hD haj hcj hf1 hf2
    rw [Real.dist_eq] at haj hcj
    let v : ℚ × ℚ := (ratIn (S.inUnit (φ j)) (a j), ratIn (S.inUnit (φ j)) (c j))
    have hA : r.P {ω | ε / 3 < ‖L6c_val (r.Yd j ω) x y v - L6c_val (r.Yd j ω) x y w‖}
        ≤ ENNReal.ofReal (ρ / 3) := by
      have hE : MeasurableSet
          {z : Coord → ℝ | ε / 3 < ‖L6c_val z x y v - L6c_val z x y w‖} :=
        measurableSet_lt measurable_const
          ((L6c_val_meas x y _).sub (L6c_val_meas x y _)).norm
      refine le_of_eq_of_le (L6c_law 𝓜 sh hS.lam_mem r j _ hE) (le_trans (measure_mono fun ω hω => ?_) hj)
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, L6c_val_coord _ _ _ _ _ hxy,
        L6c_val_coord _ _ _ _ _ hxy] at hω
      simp only [v, L6c_ratIn _ hD] at hω
      exact ⟨_, _, _, _, haj.le, hcj.le, hf1, hf2, hω⟩
    have hsub : {ω | ε < bigger (ydisc r j x y (a j) (c j) ω - L ω)} ⊆
        {ω | ε / 3 < ‖L6c_val (r.Yd j ω) x y v - L6c_val (r.Yd j ω) x y w‖} ∪
        {ω | ε / 3 ≤ ‖L6c_val (r.Yd j ω) x y w - L6c_val (r.Y ω) x y w‖} ∪
        {ω | ε / 3 < ‖L6c_val (r.Y ω) x y w - L ω‖} := by
      intro ω hω
      change ε < ‖L6c_val (r.Yd j ω) x y v - L ω‖ at hω
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hcon
      obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
      rw [← dist_eq_norm] at hω c1 c2 c3
      have c4 := dist_triangle4 (L6c_val (r.Yd j ω) x y v) (L6c_val (r.Yd j ω) x y w)
        (L6c_val (r.Y ω) x y w) (L ω)
      linarith
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add ((measure_union_le _ _).trans (add_le_add hA hjB)) hC).trans ?_
    rw [← ENNReal.ofReal_add h3.le h3.le, ← ENNReal.ofReal_add (by positivity) h3.le]
    refine le_trans (le_of_eq ?_) hρ.le
    rw [show (ρ : ℝ) / 3 + ρ / 3 + ρ / 3 = ρ by ring, ENNReal.ofReal_coe_nnreal]

end ArwHyper
