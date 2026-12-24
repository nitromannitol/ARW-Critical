/-
Line 931: exponential tails for the residual of the limit over a box of inputs.

The box bound at zero input passes to the limit along finitely many rational inputs, then to all
real inputs from strictly below, and translation invariance moves the box to any centre.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps
import PairedD1.LimitFamily.Basics
import PairedD1.LimitFamily.DiscreteMeasurable

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The number of sites of `(x, y]` at level `j`. -/
private noncomputable def L9c_m (S : Scales) (j : ℕ) (x y : ℚ) : ℕ :=
  (⌊(S.n j : ℚ) * y⌋ - ⌊(S.n j : ℚ) * x⌋).toNat

/-- The number of sites of `(x, y]`, divided by the spatial unit, tends to `y - x`. -/
private lemma L9c_sites {S : Scales} (hn : Tendsto S.n atTop atTop) (x y : ℚ) (h : x < y) :
    Tendsto (fun j => (L9c_m S j x y : ℝ) / S.n j) atTop (𝓝 ((y : ℝ) - x)) := by
  have hN : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have bounds : ∀ j, (S.n j : ℝ) * ((y : ℝ) - x) - 1 ≤ L9c_m S j x y ∧
      (L9c_m S j x y : ℝ) ≤ (S.n j : ℝ) * ((y : ℝ) - x) + 1 := by
    intro j
    have hmono : ⌊(S.n j : ℚ) * x⌋ ≤ ⌊(S.n j : ℚ) * y⌋ :=
      Int.floor_mono (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _))
    have hm : (L9c_m S j x y : ℤ) = ⌊(S.n j : ℚ) * y⌋ - ⌊(S.n j : ℚ) * x⌋ :=
      Int.toNat_of_nonneg (by omega)
    have hm' : (L9c_m S j x y : ℝ)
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
  have h0 : Tendsto (fun j => ((S.n j : ℝ))⁻¹) atTop (𝓝 0) := hN.inv_tendsto_atTop
  have hlo := (tendsto_const_nhds (x := (y : ℝ) - x)).sub h0
  have hhi := (tendsto_const_nhds (x := (y : ℝ) - x)).add h0
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hN.eventually_gt_atTop 0] with j hj
    rw [le_div_iff₀ hj, sub_mul, inv_mul_cancel₀ hj.ne', mul_comm]
    exact (bounds j).1
  · filter_upwards [hN.eventually_gt_atTop 0] with j hj
    rw [div_le_iff₀ hj, add_mul, inv_mul_cancel₀ hj.ne', mul_comm ((y : ℝ) - x)]
    exact (bounds j).2

/-- The units at the length of `(x, y]`: the limit `q (y - x)` is positive. -/
private lemma L9c_units (𝓜 : Set Model) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales} (hS : ScaleHyp 𝓜 lam b B κ q S)
    (x y : ℚ) (hxy : x < y) :
    0 < q ((y : ℝ) - x) ∧
      Tendsto (fun j => S.Q j (L9c_m S j x y) / S.unit j) atTop (𝓝 (q ((y : ℝ) - x))) ∧
      ∀ᶠ j in atTop, 1 ≤ L9c_m S j x y ∧ 1 ≤ S.n j ∧ 0 < S.unit j ∧ S.Q j 1 ≤ S.unit j := by
  have hl : (0 : ℝ) < (y : ℝ) - x := sub_pos.2 (by exact_mod_cast hxy)
  have hsites := L9c_sites hS.n_top x y hxy
  have hlim := hS.conv (fun j => L9c_m S j x y) _ hl hsites
  set l : ℝ := (y : ℝ) - x with hldef
  have hB : 0 ≤ B := hS.b_pos.le.trans hS.b_le
  have hev : ∀ᶠ j in atTop, 1 ≤ L9c_m S j x y ∧ 1 ≤ S.n j ∧
      l / 2 ≤ (L9c_m S j x y : ℝ) / S.n j := by
    filter_upwards [hsites.eventually_const_le (half_lt_self hl),
      hS.n_top.eventually_ge_atTop 1] with j hj hn
    refine ⟨?_, hn, hj⟩
    rcases Nat.eq_zero_or_pos (L9c_m S j x y) with h | h
    · rw [h, Nat.cast_zero, zero_div] at hj
      linarith
    · exact h
  have hunit : ∀ j, 1 ≤ S.n j → 0 < S.unit j ∧ S.Q j 1 ≤ S.unit j := by
    intro j hn
    have hu : 0 < S.unit j := hS.pos j _ hn
    have hnpos : (0 : ℝ) < S.n j := by exact_mod_cast hn
    have h1 : (((1 : ℕ) : ℝ) / S.n j) ^ b ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ hS.b_pos.le
      rw [div_le_one hnpos]
      exact_mod_cast hn
    exact ⟨hu, (div_le_one hu).1 ((hS.ratio j 1 (S.n j) le_rfl hn).2.trans h1)⟩
  refine ⟨?_, hlim, ?_⟩
  · have hmin : 0 < min (l / 2) 1 := lt_min (by linarith) one_pos
    refine (Real.rpow_pos_of_pos hmin B).trans_le (ge_of_tendsto hlim ?_)
    filter_upwards [hev] with j hj
    obtain ⟨hm1, hn1, hmn⟩ := hj
    set m := L9c_m S j x y
    have hu : 0 < S.unit j := (hunit j hn1).1
    have hnpos : (0 : ℝ) < S.n j := by exact_mod_cast hn1
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    rw [le_div_iff₀ hu]
    rcases le_total m (S.n j) with h | h
    · have h1 := (hS.ratio j m (S.n j) hm1 h).1
      change _ ≤ S.Q j m / S.unit j at h1
      have hc : (min (l / 2) 1) ^ B ≤ ((m : ℝ) / S.n j) ^ B :=
        Real.rpow_le_rpow hmin.le ((min_le_left _ _).trans hmn) hB
      exact (le_div_iff₀ hu).1 (hc.trans h1)
    · have h2 := (hS.ratio j (S.n j) m hn1 h).2
      change S.unit j / S.Q j m ≤ _ at h2
      have h3 : ((S.n j : ℝ) / m) ^ b ≤ 1 := by
        refine Real.rpow_le_one (by positivity) ?_ hS.b_pos.le
        rw [div_le_one hmpos]
        exact_mod_cast h
      have hnQ : S.unit j ≤ S.Q j m := (div_le_one (hS.pos j m hm1)).1 (h2.trans h3)
      exact (mul_le_of_le_one_left hu.le
        (Real.rpow_le_one hmin.le (min_le_right _ _) hB)).trans hnQ
  · filter_upwards [hev] with j hj
    exact ⟨hj.1, hj.2.1, hunit j hj.2.1⟩

private lemma L9c_floor (D : ℕ → ℝ) (hD : Tendsto D atTop atTop) (z : ℝ) :
    Tendsto (fun j => (⌊D j * z⌋ : ℝ) / D j) atTop (𝓝 z) := by
  have h0 := (tendsto_const_nhds (x := z)).sub hD.inv_tendsto_atTop
  rw [sub_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
  · filter_upwards [hD.eventually_gt_atTop 0] with j hj
    rw [le_div_iff₀ hj, Pi.inv_apply, sub_mul, inv_mul_cancel₀ hj.ne', mul_comm]
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [hD.eventually_gt_atTop 0] with j hj
    rw [div_le_iff₀ hj, mul_comm z]
    exact Int.floor_le _

/-- An event on the responses of the sites after `u` is at most as likely as the same event on the
sites after `0`, at the phase that goes with the shift. -/
private lemma L9c_shift (𝓜 : Set Model) (sh : LineShiftStmt 𝓜) (lam : Model) (hl : lam ∈ 𝓜) (θ : ℝ) (u : ℤ) (m : ℕ)
    (P : (ℤ → ℤ → ℝ × ℝ) → Prop) :
    lawLeft lam {ω | P (resp lam θ ω u m)}
      ≤ lawLeft lam {ω | P (resp lam (θ + u * lam.rho) ω 0 m)} := by
  obtain ⟨-, mp, eq⟩ := sh lam hl
  have e : {ω | P (resp lam θ ω u m)}
      = trans u ⁻¹' {ω | P (resp lam (θ + u * lam.rho) ω 0 m)} := by
    ext ω
    have : resp lam θ ω u m = resp lam (θ + u * lam.rho) (trans u ω) 0 m := by
      funext a c
      exact eq θ ω u m a c
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, this]
  rw [e]
  exact (Measure.le_map_apply (mp u).measurable.aemeasurable _).trans_eq (by rw [(mp u).map_eq])

/-- The size of the residual on `(x, y]` at the rational inputs `p`, read from a family. -/
private noncomputable def L9c_g (x y : ℚ) (p : ℚ × ℚ) (Z : Coord → ℝ) : ℝ :=
  bigger (Z (vc x y p.1 p.2 false) - ((p.1 : ℝ) - p.2) / ((y : ℝ) - x),
    Z (vc x y p.1 p.2 true) - ((p.2 : ℝ) - p.1) / ((y : ℝ) - x))

private lemma L9c_bigger : Continuous bigger := by
  unfold bigger
  fun_prop

/-- The bound for finitely many rational inputs around zero. -/
private lemma L9c_fin (𝓜 : Set Model) (sh : LineShiftStmt 𝓜) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales}
    (hS : ScaleHyp 𝓜 lam b B κ q S) {φ : ℕ → ℕ} (hφ : StrictMono φ) (r : Rep lam S φ) {C : ℝ}
    (hC : 0 < C)
    (hbox : ∃ Q0 : ℝ, ∀ (n : ℕ) (Q : ℕ → ℝ), 1 ≤ n → ScalesUpTo lam b B Q n → Q0 ≤ Q 1 →
      ∀ θ t p₁ p₂ : ℝ, 1 ≤ t →
        |p₁| ≤ 3 * t * ((n + 1) * Q n) → |p₂| ≤ 3 * t * ((n + 1) * Q n) →
        lawLeft lam {ω | ∃ a c : ℤ, |(a : ℝ) - p₁| ≤ 3 * t * ((n + 1) * Q n) ∧
            |(c : ℝ) - p₂| ≤ 3 * t * ((n + 1) * Q n) ∧
            C * (t + Real.log (2 + 3)) * Q n < resAt lam θ ω 0 n a c}
          ≤ ENNReal.ofReal (Real.exp (-t)))
    (x y : ℚ) (hxy : x < y) (t : ℝ) (ht : 1 ≤ t) (F : Finset (ℚ × ℚ))
    (hF : ∀ p ∈ F, |(p.1 : ℝ)| ≤ 2 * (((y : ℝ) - x) * q ((y : ℝ) - x)) ∧
      |(p.2 : ℝ)| ≤ 2 * (((y : ℝ) - x) * q ((y : ℝ) - x))) :
    r.P {ω | ∃ p ∈ F, (C * (1 + Real.log 5) + 1) * t * q ((y : ℝ) - x) < L9c_g x y p (r.Y ω)}
      ≤ ENNReal.ofReal (Real.exp (-t)) := by
  have hl : (0 : ℝ) < (y : ℝ) - x := sub_pos.2 (by exact_mod_cast hxy)
  obtain ⟨hq, hQlim, hev⟩ := L9c_units 𝓜 hS x y hxy
  have hsites := L9c_sites hS.n_top x y hxy
  obtain ⟨Q0, hQ⟩ := hbox
  set l : ℝ := (y : ℝ) - x with hldef
  set A : ℝ := C * (1 + Real.log 5) with hAdef
  have hlog : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hA : 0 < A := mul_pos hC (by linarith)
  set U : Set (Coord → ℝ) := {Z | ∃ p ∈ F, (A + 1) * t * q l < L9c_g x y p Z} with hUdef
  have hU : IsOpen U := by
    have : U = ⋃ p ∈ F, {Z | (A + 1) * t * q l < L9c_g x y p Z} := by
      ext Z
      simp [hUdef]
    rw [this]
    refine isOpen_biUnion fun p _ => isOpen_lt continuous_const (L9c_bigger.comp ?_)
    fun_prop
  have disc : ∀ᶠ k in atTop,
      lawLeft lam {ω | coord lam S k ω ∈ U} ≤ ENNReal.ofReal (Real.exp (-t)) := by
    have hn : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hS.n_top
    have hD : Tendsto S.inUnit atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hS.low_top
      filter_upwards [hev] with j hj
      obtain ⟨-, hn1, hu, h1⟩ := hj
      exact h1.trans (le_mul_of_one_le_left hu.le (by exact_mod_cast hn1))
    have hm1n : Tendsto (fun j => ((L9c_m S j x y : ℝ) + 1) / S.n j) atTop (𝓝 l) := by
      have := hsites.add hn.inv_tendsto_atTop
      rw [add_zero] at this
      refine this.congr fun j => ?_
      rw [Pi.inv_apply, add_div, one_div]
    have hsize : ∀ z : ℚ, |(z : ℝ)| ≤ 2 * (l * q l) → ∀ᶠ j in atTop,
        |(⌊S.inUnit j * z⌋ : ℝ)| ≤ 3 * (((L9c_m S j x y : ℝ) + 1) * S.Q j (L9c_m S j x y)) := by
      intro z hz
      have h1 := ((L9c_floor _ hD (z : ℝ)).abs).sub ((hm1n.mul hQlim).const_mul 3)
      have h2 : |(z : ℝ)| - 3 * (l * q l) < 0 := by
        have := mul_pos hl hq
        linarith
      filter_upwards [h1.eventually_lt_const h2, hev] with j hj hj'
      obtain ⟨-, hn1, hu, -⟩ := hj'
      have hnpos : (0 : ℝ) < S.n j := by exact_mod_cast hn1
      have hDpos : 0 < S.inUnit j := mul_pos hnpos hu
      have e : ((L9c_m S j x y : ℝ) + 1) / S.n j * (S.Q j (L9c_m S j x y) / S.unit j)
          = ((L9c_m S j x y : ℝ) + 1) * S.Q j (L9c_m S j x y) / S.inUnit j :=
        div_mul_div_comm _ _ _ _
      rw [e, abs_div, abs_of_pos hDpos, mul_div_assoc', sub_neg,
        div_lt_div_iff_of_pos_right hDpos] at hj
      exact hj.le
    have haff : ∀ p : ℚ × ℚ, ∀ᶠ j in atTop,
        |((⌊S.inUnit j * p.1⌋ : ℝ) - ⌊S.inUnit j * p.2⌋) / ((L9c_m S j x y : ℝ) + 1) / S.unit j
          - ((p.1 : ℝ) - p.2) / l| < q l / 2 := by
      intro p
      have h1 := (((L9c_floor _ hD (p.1 : ℝ)).sub (L9c_floor _ hD (p.2 : ℝ))).div hm1n hl.ne').sub
        (tendsto_const_nhds (x := ((p.1 : ℝ) - p.2) / l))
      rw [sub_self] at h1
      have h2 := h1.abs
      rw [abs_zero] at h2
      filter_upwards [h2.eventually_lt_const (half_pos hq), hev] with j hj hj'
      obtain ⟨-, hn1, hu, -⟩ := hj'
      have hnpos : (0 : ℝ) < S.n j := by exact_mod_cast hn1
      have hm1pos : (0 : ℝ) < (L9c_m S j x y : ℝ) + 1 := by positivity
      refine lt_of_eq_of_lt ?_ hj
      congr 2
      simp only [Pi.div_apply, Scales.inUnit]
      field_simp
    have hratio : ∀ᶠ j in atTop,
        A * (S.Q j (L9c_m S j x y) / S.unit j) < A * q l + q l / 2 :=
      (hQlim.const_mul A).eventually_lt_const (by linarith)
    filter_upwards [hev, hS.low_top.eventually_ge_atTop Q0, hratio,
      (Finset.eventually_all F).2 fun p hp => (hsize p.1 (hF p hp).1),
      (Finset.eventually_all F).2 fun p hp => (hsize p.2 (hF p hp).2),
      (Finset.eventually_all F).2 fun p _ => haff p] with k hk hQ0 hr h1 h2 h3
    obtain ⟨hm1, hn1, hu, -⟩ := hk
    set m := L9c_m S k x y with hmdef
    set u : ℤ := ⌊(S.n k : ℚ) * x⌋ with hudef
    set Φ : (ℤ → ℤ → ℝ × ℝ) → Prop := fun R => ∃ p ∈ F, (A + 1) * t * q l <
      bigger ((R ⌊S.inUnit k * p.1⌋ ⌊S.inUnit k * p.2⌋).1 / S.unit k - ((p.1 : ℝ) - p.2) / l,
        (R ⌊S.inUnit k * p.1⌋ ⌊S.inUnit k * p.2⌋).2 / S.unit k - ((p.2 : ℝ) - p.1) / l) with hΦ
    have hco : ∀ (ω : LineEnv) (a c : ℚ) (s : Bool), coord lam S k ω (vc x y a c s)
        = pick s (discAt lam (S.θ k) S k x y ⌊S.inUnit k * a⌋ ⌊S.inUnit k * c⌋ ω) :=
      fun ω a c s => ite_eq_left hxy
    have e : {ω | coord lam S k ω ∈ U} = {ω | Φ (resp lam (S.θ k) ω u m)} := by
      ext ω
      refine exists_congr fun p => and_congr_right fun _ => ?_
      unfold L9c_g
      rw [hco, hco]
      rfl
    rw [e]
    refine (L9c_shift 𝓜 sh lam hS.lam_mem (S.θ k) u m Φ).trans ?_
    have hsc : ScalesUpTo lam b B (S.Q k) m :=
      ⟨fun i hi _ => hS.pos k i hi, fun i i' h h' _ => hS.ratio k i i' h h',
        fun i hi _ θ => hS.moment k i hi θ⟩
    have hQm : 0 < S.Q k m := hS.pos k m hm1
    have hbase : 0 ≤ ((m : ℝ) + 1) * S.Q k m := mul_nonneg (by positivity) hQm.le
    have h0 : |(0 : ℝ)| ≤ 3 * t * (((m : ℝ) + 1) * S.Q k m) := by
      rw [abs_zero]
      exact mul_nonneg (by linarith) hbase
    refine (measure_mono ?_).trans (hQ m (S.Q k) hm1 hsc hQ0
      (S.θ k + u * lam.rho) t 0 0 ht h0 h0)
    intro ω hω
    obtain ⟨p, hp, hgt⟩ := hω
    set a : ℤ := ⌊S.inUnit k * p.1⌋ with hadef
    set c : ℤ := ⌊S.inUnit k * p.2⌋ with hcdef
    have hbig : 3 * (((m : ℝ) + 1) * S.Q k m) ≤ 3 * t * (((m : ℝ) + 1) * S.Q k m) :=
      mul_le_mul_of_nonneg_right (by linarith) hbase
    refine ⟨a, c, ?_, ?_, ?_⟩
    · rw [sub_zero]
      exact (h1 p hp).trans hbig
    · rw [sub_zero]
      exact (h2 p hp).trans hbig
    by_contra hle
    rw [not_lt, show (2 : ℝ) + 3 = 5 by norm_num] at hle
    set θ' : ℝ := S.θ k + u * lam.rho
    have hmain : C * (t + Real.log 5) * S.Q k m / S.unit k ≤ t * (A * q l + q l / 2) := by
      have h4 : C * (t + Real.log 5) ≤ t * A := by
        have h5 : t + Real.log 5 ≤ t * (1 + Real.log 5) := by
          have := mul_le_mul_of_nonneg_right ht hlog
          linarith
        calc C * (t + Real.log 5) ≤ C * (t * (1 + Real.log 5)) :=
              mul_le_mul_of_nonneg_left h5 hC.le
          _ = t * A := by rw [hAdef]; ring
      calc C * (t + Real.log 5) * S.Q k m / S.unit k
          ≤ t * A * S.Q k m / S.unit k :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hQm.le) hu.le
        _ = t * (A * (S.Q k m / S.unit k)) := by ring
        _ ≤ t * (A * q l + q l / 2) := mul_le_mul_of_nonneg_left hr.le (by linarith)
    have part : ∀ v w α : ℝ, |v - w| ≤ C * (t + Real.log 5) * S.Q k m →
        |w / S.unit k - α| < q l / 2 → |v / S.unit k - α| ≤ (A + 1) * t * q l := by
      intro v w α hv hw
      have e1 : v / S.unit k - α = (v - w) / S.unit k + (w / S.unit k - α) := by ring
      have h4 : |(v - w) / S.unit k| ≤ t * (A * q l + q l / 2) := by
        rw [abs_div, abs_of_pos hu]
        exact (div_le_div_of_nonneg_right hv hu.le).trans hmain
      have h5 : q l / 2 ≤ t * (q l / 2) := le_mul_of_one_le_left (half_pos hq).le ht
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      linarith
    refine absurd hgt (not_lt.2 (max_le ?_ ?_))
    · exact part _ _ _ ((le_max_left _ _).trans hle) (h3 p hp)
    · refine part _ _ _ ((le_max_right _ _).trans hle) ?_
      rw [← abs_neg]
      refine lt_of_eq_of_lt ?_ (h3 p hp)
      congr 1
      ring
  have copies : ∀ᶠ j in atTop, r.P (r.Yd j ⁻¹' U) ≤ ENNReal.ofReal (Real.exp (-t)) := by
    filter_upwards [hφ.tendsto_atTop.eventually disc] with j hj
    rw [← Measure.map_apply (r.meas_d j) hU.measurableSet, r.law j]
    have hm : Measurable fun ω => coord lam S (φ j) ω := L5a_holds 𝓜 sh lam S hS.lam_mem (φ j)
    rw [Measure.map_apply hm hU.measurableSet]
    exact hj
  obtain ⟨N, hN⟩ := eventually_atTop.1 copies
  have hsub : ∀ᵐ ω ∂r.P, ω ∈ r.Y ⁻¹' U →
      ω ∈ ⋃ n, ⋂ j, ⋂ (_ : N + n ≤ j), r.Yd j ⁻¹' U := by
    filter_upwards [r.conv] with ω hω hω'
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hω.eventually_mem (hU.mem_nhds hω'))
    exact mem_iUnion.2 ⟨n, mem_iInter₂.2 fun j hj => hn j (by omega)⟩
  refine (measure_mono_ae (t := ⋃ n, ⋂ j, ⋂ (_ : N + n ≤ j), r.Yd j ⁻¹' U) hsub).trans ?_
  have mono : Monotone fun n => ⋂ j, ⋂ (_ : N + n ≤ j), r.Yd j ⁻¹' U :=
    fun n n' h => subset_iInter₂ fun j hj => iInter₂_subset j (by omega)
  rw [mono.measure_iUnion]
  exact iSup_le fun n => (measure_mono (iInter₂_subset (N + n) le_rfl)).trans (hN _ (by omega))

theorem L9c_holds (𝓜 : Set Model) : L9c 𝓜 := by
  intro box sh ext rises _ sinp lam b B κ q S hS φ hφ r
  obtain ⟨C, hC, hbox⟩ := box lam b B hS.lam_mem hS.b_pos hS.b_le hS.B_lt
  have hlog : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hK : 0 < C * (1 + Real.log 5) + 1 := by
    have := mul_nonneg hC.le (show 0 ≤ 1 + Real.log 5 by linarith)
    linarith
  refine ⟨_, hK, fun x y hxy a₀ c₀ t ht => ?_⟩
  have hl : (0 : ℝ) < (y : ℝ) - x := sub_pos.2 (by exact_mod_cast hxy)
  have hq := (L9c_units 𝓜 hS x y hxy).1
  set l : ℝ := (y : ℝ) - x with hldef
  set w : ℝ := l * q l with hwdef
  have hw : 0 < w := mul_pos hl hq
  set K : ℝ := C * (1 + Real.log 5) + 1 with hKdef
  -- countably many rational inputs
  have count : r.P {ω | ∃ p : ℚ × ℚ, (|(p.1 : ℝ)| ≤ 2 * w ∧ |(p.2 : ℝ)| ≤ 2 * w) ∧
      K * t * q l < L9c_g x y p (r.Y ω)} ≤ ENNReal.ofReal (Real.exp (-t)) := by
    classical
    obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℚ)
    set F : ℕ → Finset (ℚ × ℚ) := fun n => ((Finset.range n).image e).filter
      fun p => |(p.1 : ℝ)| ≤ 2 * w ∧ |(p.2 : ℝ)| ≤ 2 * w with hFdef
    have mono : Monotone fun n => {ω | ∃ p ∈ F n, K * t * q l < L9c_g x y p (r.Y ω)} := by
      rintro n n' h ω ⟨p, hp, hg⟩
      exact ⟨p, Finset.filter_subset_filter _
        (Finset.image_subset_image (Finset.range_mono h)) hp, hg⟩
    have sub : {ω | ∃ p : ℚ × ℚ, (|(p.1 : ℝ)| ≤ 2 * w ∧ |(p.2 : ℝ)| ≤ 2 * w) ∧
        K * t * q l < L9c_g x y p (r.Y ω)}
        ⊆ ⋃ n, {ω | ∃ p ∈ F n, K * t * q l < L9c_g x y p (r.Y ω)} := by
      rintro ω ⟨p, hp, hg⟩
      obtain ⟨k, rfl⟩ := he p
      exact mem_iUnion.2 ⟨k + 1, e k, Finset.mem_filter.2
        ⟨Finset.mem_image_of_mem _ (Finset.self_mem_range_succ k), hp⟩, hg⟩
    refine (measure_mono sub).trans ?_
    rw [mono.measure_iUnion]
    exact iSup_le fun n => L9c_fin 𝓜 sh hS hφ r hC (hbox 3 (by norm_num)) x y hxy t ht (F n)
      fun p hp => (Finset.mem_filter.1 hp).2
  have small := rises.1 lam b B κ q S hS φ hφ r x y hxy
  -- the residual field, seen from the point `(α, γ)`
  set G : ℝ → ℝ → r.Ω → ℝ × ℝ → ℝ × ℝ :=
    fun α γ ω p => resid (limF r) (limG r) x y (p.1 + α) (p.2 + γ) ω with hGdef
  have hG : ∀ α γ, Measurable (G α γ) := by
    intro α γ
    refine Measurable.of_eval fun p => ?_
    have hF : Measurable fun ω => limF r x y (p.1 + α) (p.2 + γ) ω :=
      Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limF r x y z.1.1 z.1.2 z.2)
        (f := fun ω => ((p.1 + α, p.2 + γ), ω)) (measurable_limF r x y)
        (measurable_const.prodMk measurable_id)
    have hF' : Measurable fun ω => limG r x y (p.1 + α) (p.2 + γ) ω :=
      Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limG r x y z.1.1 z.1.2 z.2)
        (f := fun ω => ((p.1 + α, p.2 + γ), ω)) (measurable_limG r x y)
        (measurable_const.prodMk measurable_id)
    exact (hF.sub_const _).prodMk (hF'.sub_const _)
  have inv : r.P.map (G a₀ c₀) = r.P.map (G 0 0) := by
    have h := sinp lam b B κ q S hS φ hφ r x y hxy a₀ c₀
    have e : G 0 0 = fun ω (p : ℝ × ℝ) => resid (limF r) (limG r) x y p.1 p.2 ω := by
      funext ω p
      simp [hGdef]
    rw [e]
    exact h
  set V : Set (ℝ × ℝ → ℝ × ℝ) := ⋃ (p : ℚ × ℚ) (_ : |(p.1 : ℝ)| < 3 / 2 * w ∧
    |(p.2 : ℝ)| < 3 / 2 * w), {H | K * t * q l < bigger (H ((p.1 : ℝ), (p.2 : ℝ)))} with hVdef
  have hV : MeasurableSet V :=
    MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (L9c_bigger.measurable.comp (measurable_pi_apply _))
  -- from real inputs to rational shifts of the centre
  have up : ∀ᵐ ω ∂r.P, ω ∈ {ω | ∃ a c : ℝ, |a - a₀| ≤ w ∧ |c - c₀| ≤ w ∧
      K * t * q l < bigger (resid (limF r) (limG r) x y a c ω)} → ω ∈ G a₀ c₀ ⁻¹' V := by
    filter_upwards [small] with ω h
    rintro ⟨a, c, ha, hc, hg⟩
    have e1 := (ext _ h.1).2.1 a c
    have e2 := (ext _ h.2.1).2.1 a c
    have aff : ∀ f : ℝ × ℝ → ℝ, Continuous f →
        Tendsto f (𝓝[Iio a ×ˢ Iio c] (a, c)) (𝓝 (f (a, c))) :=
      fun f hf => (hf.tendsto _).mono_left nhdsWithin_le_nhds
    -- the residual at `ω` as a function that is never unfolded below
    obtain ⟨R, hR⟩ : ∃ R : ℝ × ℝ → ℝ × ℝ,
        R = fun z => resid (limF r) (limG r) x y z.1 z.2 ω := ⟨_, rfl⟩
    have hres : Tendsto R (𝓝[Iio a ×ˢ Iio c] (a, c)) (𝓝 (R (a, c))) := by
      rw [hR]
      exact (e1.sub (aff (fun z => (z.1 - z.2) / l) (by fun_prop))).prodMk_nhds
        (e2.sub (aff (fun z => (z.2 - z.1) / l) (by fun_prop)))
    have hg' : K * t * q l < bigger (R (a, c)) := by
      rw [hR]
      exact hg
    have ev := ((L9c_bigger.tendsto _).comp hres).eventually_const_lt hg'
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 ev
    set δ : ℝ := min ε (w / 2) with hδdef
    have hδ : 0 < δ := lt_min hε (half_pos hw)
    have hδε : δ ≤ ε := min_le_left _ _
    have hδw : δ ≤ w / 2 := min_le_right _ _
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show a - a₀ - δ < a - a₀ by linarith)
    obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (show c - c₀ - δ < c - c₀ by linarith)
    have hmem : (((s : ℝ) + a₀, (v : ℝ) + c₀) : ℝ × ℝ)
        ∈ Metric.ball (a, c) ε ∩ Iio a ×ˢ Iio c := by
      refine ⟨?_, show (s : ℝ) + a₀ < a by linarith, show (v : ℝ) + c₀ < c by linarith⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> linarith
    have hs : |(s : ℝ)| < 3 / 2 * w := by
      rw [abs_le] at ha
      rw [abs_lt]
      constructor <;> linarith [ha.1, ha.2]
    have hv : |(v : ℝ)| < 3 / 2 * w := by
      rw [abs_le] at hc
      rw [abs_lt]
      constructor <;> linarith [hc.1, hc.2]
    have hbig : K * t * q l < bigger (R ((s : ℝ) + a₀, (v : ℝ) + c₀)) := hsub hmem
    have eG : G a₀ c₀ ω ((s : ℝ), (v : ℝ)) = R ((s : ℝ) + a₀, (v : ℝ) + c₀) := by
      simp only [hGdef, hR]
    change G a₀ c₀ ω ∈ V
    rw [hVdef]
    refine mem_iUnion₂.2 ⟨(s, v), ⟨hs, hv⟩, ?_⟩
    change K * t * q l < bigger (G a₀ c₀ ω ((s : ℝ), (v : ℝ)))
    rw [eG]
    exact hbig
  -- from rational shifts to rational inputs
  have down : ∀ᵐ ω ∂r.P, ω ∈ G 0 0 ⁻¹' V → ω ∈ {ω | ∃ p : ℚ × ℚ,
      (|(p.1 : ℝ)| ≤ 2 * w ∧ |(p.2 : ℝ)| ≤ 2 * w) ∧ K * t * q l < L9c_g x y p (r.Y ω)} := by
    filter_upwards [small] with ω h hω
    obtain ⟨p, hp, hg⟩ := mem_iUnion₂.1 hω
    change K * t * q l < bigger (resid (limF r) (limG r) x y ((p.1 : ℝ) + 0) ((p.2 : ℝ) + 0) ω)
      at hg
    rw [add_zero, add_zero] at hg
    set s : ℝ := (p.1 : ℝ) with hsdef
    set v : ℝ := (p.2 : ℝ) with hvdef
    have e1 := (ext _ h.1).1 s v
    have e2 := (ext _ h.2.1).1 s v
    have hcast : Tendsto (fun z : ℚ × ℚ => ((z.1 : ℝ), (z.2 : ℝ))) (ratBelow s v) (𝓝 (s, v)) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    have aff : ∀ f : ℝ × ℝ → ℝ, Continuous f →
        Tendsto (fun z : ℚ × ℚ => f ((z.1 : ℝ), (z.2 : ℝ))) (ratBelow s v) (𝓝 (f (s, v))) :=
      fun f hf => (hf.tendsto _).comp hcast
    have hres : Tendsto (fun z : ℚ × ℚ =>
        (r.Y ω (vc x y z.1 z.2 false) - ((z.1 : ℝ) - z.2) / l,
          r.Y ω (vc x y z.1 z.2 true) - ((z.2 : ℝ) - z.1) / l))
        (ratBelow s v) (𝓝 (resid (limF r) (limG r) x y s v ω)) :=
      (e1.sub (aff (fun z => (z.1 - z.2) / l) (by fun_prop))).prodMk_nhds
        (e2.sub (aff (fun z => (z.2 - z.1) / l) (by fun_prop)))
    have ev := ((L9c_bigger.tendsto _).comp hres).eventually_const_lt hg
    obtain ⟨T, hT, hTsub⟩ := mem_comap.1 ev
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hT
    set δ : ℝ := min ε (w / 2) with hδdef
    have hδ : 0 < δ := lt_min hε (half_pos hw)
    have hδε : δ ≤ ε := min_le_left _ _
    have hδw : δ ≤ w / 2 := min_le_right _ _
    obtain ⟨z, hz1, hz2⟩ := exists_rat_btwn (show s - δ < s by linarith)
    obtain ⟨z', hz1', hz2'⟩ := exists_rat_btwn (show v - δ < v by linarith)
    have hmem : (((z : ℝ), (z' : ℝ)) : ℝ × ℝ) ∈ Metric.ball (s, v) ε ∩ Iio s ×ˢ Iio v := by
      refine ⟨?_, hz2, hz2'⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> linarith
    refine ⟨(z, z'), ⟨?_, ?_⟩, hTsub (show (z, z') ∈ _ from hsub hmem)⟩
    · have := abs_lt.1 hp.1
      rw [abs_le]
      constructor <;> dsimp only <;> linarith [this.1, this.2]
    · have := abs_lt.1 hp.2
      rw [abs_le]
      constructor <;> dsimp only <;> linarith [this.1, this.2]
  refine (measure_mono_ae (t := G a₀ c₀ ⁻¹' V) up).trans ?_
  rw [← Measure.map_apply (hG _ _) hV, inv, Measure.map_apply (hG _ _) hV]
  exact (measure_mono_ae down).trans count

end ArwHyper
