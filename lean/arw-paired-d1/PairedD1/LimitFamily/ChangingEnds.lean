/-
Activated random walk in dimension one, `L8b2` of `critical:pr:limit`: changing the two
ends of an interval by `o(n)` sites changes the normalized responses by `o_P(1)`.

The interval is cut into a core, common to the two lengths that are compared, and a short portion at
the other end. The cut input is close to the outer input (`ShortCutStmt`), so the core responses of
the two intervals are close (`OscStmt`), and the short portion adds only its own residual, which is
small by the box bound. Two such steps, with the right end fixed and then with the left end fixed,
give the statement.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps
import PairedD1.LimitFamily.Basics

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

private lemma l8b2_bigger (p : ℝ × ℝ) : bigger p = ‖p‖ := rfl

private lemma l8b2_respI (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    ((respI lam θ ω u m a c).1 : ℝ) = (resp lam θ ω u m a c).1 ∧
      ((respI lam θ ω u m a c).2 : ℝ) = (resp lam θ ω u m a c).2 := by
  have h : ∃ p : ℤ × ℤ, resp lam θ ω u m a c = ((p.1 : ℝ), (p.2 : ℝ)) := by
    unfold resp
    split_ifs
    · exact ⟨(_, _), rfl⟩
    · exact ⟨(_, _), rfl⟩
  obtain ⟨p, hp⟩ := h
  unfold respI
  rw [hp]
  simp only [Int.floor_intCast, and_self]

/-- The inputs of the core: the cut input replaces the input on the side of the short portion. -/
private def l8b2_core (side : Bool) (a c z : ℤ) : ℤ × ℤ := if side then (a, z) else (z, c)

/-- The left end of an interval of `m` sites with one fixed end `E`. -/
private def l8b2_left (side : Bool) (E : ℤ) (m : ℕ) : ℤ := if side then E else E - m

/-- One cut, with the core on the left (`side = true`) or on the right. -/
private lemma l8b2_cut (𝓜 : Set Model) (hcut : LineCutStmt 𝓜) {lam : Model} (hl : lam ∈ 𝓜) :
    ∀ᵐ ω ∂lawLeft lam, ∀ (side : Bool) (θ : ℝ) (u : ℤ) (k m : ℕ), 0 < k → k < m → ∀ a c z : ℤ,
      z = (if side then (cutInt lam θ ω u k m a c).1
        else (cutInt lam θ ω u (m - k) m a c).1 - (cutInt lam θ ω u (m - k) m a c).2) →
      ∀ K : ℝ × ℝ, K = resp lam θ ω (if side then u else u + ((m - k : ℕ) : ℤ)) k
          (l8b2_core side a c z).1 (l8b2_core side a c z).2 →
      ∀ e : ℤ, e = (if side then c else a) →
      ∃ x₁ x₂ : ℤ, |(x₁ : ℝ) - e| ≤ |(z : ℝ) - e| + ‖K‖ ∧ |(x₂ : ℝ) - e| ≤ |(z : ℝ) - e| + ‖K‖ ∧
        ∀ S : ℝ × ℝ, S = resp lam θ ω (if side then u + k else u) (m - k) x₁ x₂ →
          resp lam θ ω u m a c = K + (if side then (0, S.1 + S.2) else (S.1 + S.2, 0)) := by
  filter_upwards [hcut lam hl] with ω h side θ u k m hk hkm a c z hz K hK e he
  have hK1 : |K.1| ≤ ‖K‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le K
  have hK2 : |K.2| ≤ ‖K‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le K
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte, l8b2_core] at hz hK he ⊢
    have h' := h θ u (m - k) m (by omega) (by omega) a c
    simp only at h'
    obtain ⟨-, hs, hb, hr⟩ := h'
    have e1 : m - (m - k) = k := by omega
    rw [e1] at hb hr
    set s := (cutInt lam θ ω u (m - k) m a c).1
    set hh := (cutInt lam θ ω u (m - k) m a c).2
    rw [hs] at hb
    rw [← hz] at hb hr
    have hbR : (hh : ℝ) + K.1 = 0 := by
      have := congrArg (fun t : ℤ => (t : ℝ)) hb
      simp only [Int.cast_add, Int.cast_zero] at this
      rw [(l8b2_respI _ _ _ _ _ _ _).1, ← hK] at this
      exact this
    have hsR : (((resp lam θ ω u (m - k) a s).2) : ℝ) = (hh : ℝ) := by
      rw [← (l8b2_respI _ _ _ _ _ _ _).2, hs]
    have hzR : (s : ℝ) = z + hh := by
      have : s = z + hh := by omega
      exact_mod_cast this
    refine ⟨a, s, ?_, ?_, ?_⟩
    · rw [he, sub_self, abs_zero]; positivity
    · rw [he, hzR]
      have h1 : |(hh : ℝ)| = |K.1| := by
        rw [show (hh : ℝ) = -K.1 by linarith, abs_neg]
      calc |(z : ℝ) + hh - a| = |((z : ℝ) - a) + hh| := by ring_nf
        _ ≤ |(z : ℝ) - a| + |(hh : ℝ)| := abs_add_le _ _
        _ ≤ |(z : ℝ) - a| + ‖K‖ := by rw [h1]; linarith
    · intro S hS
      rw [hr, ← hK, ← hS]
      have h2 : S.2 = (hh : ℝ) := by rw [hS]; exact hsR
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add]; linarith
      · simp only [Prod.snd_add, add_zero]
  · simp only [↓reduceIte, l8b2_core] at hz hK he ⊢
    have h' := h θ u k m hk hkm a c
    simp only at h'
    obtain ⟨-, hs, hb, hr⟩ := h'
    set s := (cutInt lam θ ω u k m a c).1
    set hh := (cutInt lam θ ω u k m a c).2
    rw [hs] at hb
    rw [← hz] at hs hb hr
    have hsR : K.2 = (hh : ℝ) := by
      rw [hK, ← (l8b2_respI _ _ _ _ _ _ _).2, hs]
    have hbR : (hh : ℝ) + (resp lam θ ω (u + k) (m - k) (z - hh) c).1 = 0 := by
      have := congrArg (fun t : ℤ => (t : ℝ)) hb
      simp only [Int.cast_add, Int.cast_zero] at this
      rw [(l8b2_respI _ _ _ _ _ _ _).1] at this
      exact this
    refine ⟨z - hh, c, ?_, ?_, ?_⟩
    · rw [he]
      have h1 : |(hh : ℝ)| = |K.2| := by rw [hsR]
      calc |((z - hh : ℤ) : ℝ) - c| = |((z : ℝ) - c) + (-(hh : ℝ))| := by push_cast; ring_nf
        _ ≤ |(z : ℝ) - c| + |-(hh : ℝ)| := abs_add_le _ _
        _ ≤ |(z : ℝ) - c| + ‖K‖ := by rw [abs_neg, h1]; linarith
    · rw [he, sub_self, abs_zero]; positivity
    · intro S hS
      rw [hr, ← hK, ← hS]
      have h2 : S.1 = -(hh : ℝ) := by rw [hS]; linarith
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, add_zero]
      · simp only [Prod.snd_add]; linarith

/-- The two affine terms of the residual cancel in the sum of the two responses. -/
private lemma l8b2_sum (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    |(resp lam θ ω u m a c).1 + (resp lam θ ω u m a c).2| ≤ 2 * resAt lam θ ω u m a c := by
  set R := resp lam θ ω u m a c with hR
  set A : ℝ := ((a : ℝ) - c) / (m + 1) with hA
  have h1 : |R.1 - A| ≤ resAt lam θ ω u m a c := le_max_left _ _
  have h2 : |R.2 - ((c : ℝ) - a) / (m + 1)| ≤ resAt lam θ ω u m a c := le_max_right _ _
  have h3 : R.1 + R.2 = (R.1 - A) + (R.2 - ((c : ℝ) - a) / (m + 1)) := by rw [hA]; ring
  rw [h3]
  calc |(R.1 - A) + (R.2 - ((c : ℝ) - a) / (m + 1))|
      ≤ |R.1 - A| + |R.2 - ((c : ℝ) - a) / (m + 1)| := abs_add_le _ _
    _ ≤ 2 * resAt lam θ ω u m a c := by linarith

/-- A length that is of order `n` tends to infinity. -/
private lemma l8b2_top {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop) {l : ℝ} (hl : 0 < l)
    (h : Tendsto (fun j => (m j : ℝ) / n j) atTop (𝓝 l)) : Tendsto m atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  have hn' : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  refine (h.pos_mul_atTop hl hn').congr' ?_
  filter_upwards [hn.eventually_ge_atTop 1] with j hj
  have : (n j : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n j := by exact_mod_cast hj
    linarith
  field_simp

section Scale

variable {𝓜 : Set Model}

variable {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales} (hS : ScaleHyp 𝓜 lam b B κ q S)

include hS

private lemma l8b2_upTo (j N : ℕ) : ScalesUpTo lam b B (S.Q j) N :=
  ⟨fun m h _ => hS.pos j m h, fun k m h h' _ => hS.ratio j k m h h',
    fun m h _ θ => hS.moment j m h θ⟩

private lemma l8b2_unit_top : Tendsto S.unit atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ hS.low_top
  filter_upwards [hS.n_top.eventually_ge_atTop 1] with j hj
  have hQn : 0 < S.Q j (S.n j) := hS.pos j _ hj
  have h := (hS.ratio j 1 (S.n j) le_rfl hj).2
  have h1 : (((1 : ℕ) : ℝ) / (S.n j : ℝ)) ^ b ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ hS.b_pos.le
    have : (1 : ℝ) ≤ S.n j := by exact_mod_cast hj
    rw [Nat.cast_one, div_le_one (by linarith)]
    exact this
  have h2 := h.trans h1
  rw [div_le_one hQn] at h2
  exact h2

private lemma l8b2_floor {l : ℝ} (hl : 0 ≤ l) :
    Tendsto (fun j => ((⌊l * (S.n j : ℝ)⌋₊ : ℕ) : ℝ) / S.n j) atTop (𝓝 l) :=
  (tendsto_nat_floor_mul_div_atTop hl).comp (tendsto_natCast_atTop_atTop.comp hS.n_top)

private lemma l8b2_qpos {l : ℝ} (hl : 0 < l) : 0 < q l := by
  set m : ℕ → ℕ := fun j => ⌊l * (S.n j : ℝ)⌋₊
  have hm : Tendsto (fun j => (m j : ℝ) / S.n j) atTop (𝓝 l) := l8b2_floor hS hl.le
  have hmt : Tendsto m atTop atTop := l8b2_top hS.n_top hl hm
  have hQ := hS.conv m l hl hm
  have hlow : Tendsto (fun j => min (((m j : ℝ) / S.n j) ^ B) (((m j : ℝ) / S.n j) ^ b)) atTop
      (𝓝 (min (l ^ B) (l ^ b))) :=
    (hm.rpow_const (Or.inl hl.ne')).min (hm.rpow_const (Or.inl hl.ne'))
  have hle : min (l ^ B) (l ^ b) ≤ q l := by
    refine le_of_tendsto_of_tendsto hlow hQ ?_
    filter_upwards [hS.n_top.eventually_ge_atTop 1, hmt.eventually_ge_atTop 1] with j hn hm1
    have hQn : 0 < S.Q j (S.n j) := hS.pos j _ hn
    have hQm : 0 < S.Q j (m j) := hS.pos j _ hm1
    unfold Scales.unit
    rcases le_total (m j) (S.n j) with h | h
    · exact (min_le_left _ _).trans (hS.ratio j (m j) (S.n j) hm1 h).1
    · refine (min_le_right _ _).trans ?_
      have h1 := (hS.ratio j (S.n j) (m j) hn h).2
      have hnm : (0 : ℝ) < (S.n j : ℝ) / m j := by
        have h3 : (0 : ℝ) < S.n j := by exact_mod_cast hn
        have h4 : (0 : ℝ) < m j := by exact_mod_cast hm1
        positivity
      have h2 := inv_anti₀ (div_pos hQn hQm) h1
      rw [inv_div, ← Real.inv_rpow hnm.le, inv_div] at h2
      exact h2
  exact lt_of_lt_of_le (lt_min (Real.rpow_pos_of_pos hl _) (Real.rpow_pos_of_pos hl _)) hle

private lemma l8b2_qratio {l' l : ℝ} (hl' : 0 < l') (h : l' ≤ l) :
    q l * (l' / l) ^ B ≤ q l' ∧ q l' ≤ q l * (l' / l) ^ b := by
  have hl : 0 < l := lt_of_lt_of_le hl' h
  set m : ℕ → ℕ := fun j => ⌊l * (S.n j : ℝ)⌋₊
  set m' : ℕ → ℕ := fun j => ⌊l' * (S.n j : ℝ)⌋₊
  have hm : Tendsto (fun j => (m j : ℝ) / S.n j) atTop (𝓝 l) := l8b2_floor hS hl.le
  have hm' : Tendsto (fun j => (m' j : ℝ) / S.n j) atTop (𝓝 l') := l8b2_floor hS hl'.le
  have hmt' : Tendsto m' atTop atTop := l8b2_top hS.n_top hl' hm'
  have hq := l8b2_qpos hS hl
  have hratio : Tendsto (fun j => (m' j : ℝ) / m j) atTop (𝓝 (l' / l)) := by
    refine (hm'.div hm hl.ne').congr' ?_
    filter_upwards [hS.n_top.eventually_ge_atTop 1] with j hj
    have : (S.n j : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ S.n j := by exact_mod_cast hj
      linarith
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ this]
  have hQ : Tendsto (fun j => S.Q j (m' j) / S.Q j (m j)) atTop (𝓝 (q l' / q l)) := by
    refine ((hS.conv m' l' hl' hm').div (hS.conv m l hl hm) hq.ne').congr' ?_
    filter_upwards [hS.n_top.eventually_ge_atTop 1] with j hj
    have : S.unit j ≠ 0 := (hS.pos j _ hj).ne'
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ this]
  have hev : ∀ᶠ j in atTop, ((m' j : ℝ) / m j) ^ B ≤ S.Q j (m' j) / S.Q j (m j) ∧
      S.Q j (m' j) / S.Q j (m j) ≤ ((m' j : ℝ) / m j) ^ b := by
    filter_upwards [hmt'.eventually_ge_atTop 1] with j hj
    exact hS.ratio j (m' j) (m j) hj
      (Nat.floor_le_floor (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))
  have hpos : 0 < l' / l := div_pos hl' hl
  have h1 : (l' / l) ^ B ≤ q l' / q l :=
    le_of_tendsto_of_tendsto (hratio.rpow_const (Or.inl hpos.ne')) hQ
      (hev.mono fun _ hj => hj.1)
  have h2 : q l' / q l ≤ (l' / l) ^ b :=
    le_of_tendsto_of_tendsto hQ (hratio.rpow_const (Or.inl hpos.ne'))
      (hev.mono fun _ hj => hj.2)
  rw [le_div_iff₀ hq] at h1
  rw [div_le_iff₀ hq] at h2
  exact ⟨by linarith, by linarith⟩

/-- The input unit at a length of order `l n`. -/
private lemma l8b2_D {m : ℕ → ℕ} {l : ℝ} (hl : 0 < l)
    (hm : Tendsto (fun j => (m j : ℝ) / S.n j) atTop (𝓝 l)) :
    Tendsto (fun j => bigD (S.Q j) (m j) / S.inUnit j) atTop (𝓝 (l * q l)) := by
  have hn : Tendsto (fun j => (S.n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hS.n_top
  have h1 : Tendsto (fun j => ((m j : ℝ) + 1) / S.n j) atTop (𝓝 (l + 0)) := by
    refine (hm.add (tendsto_inv_atTop_zero.comp hn)).congr fun j => ?_
    simp only [Function.comp_apply]
    ring
  rw [add_zero] at h1
  refine (h1.mul (hS.conv m l hl hm)).congr fun j => ?_
  unfold bigD Scales.inUnit
  rw [div_mul_div_comm]

private lemma l8b2_inUnit_top : Tendsto S.inUnit atTop atTop := by
  have hn : Tendsto (fun j => (S.n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hS.n_top
  exact hn.atTop_mul_atTop₀ (l8b2_unit_top hS)

private lemma l8b2_input (x : ℝ) :
    Tendsto (fun j => (⌊S.inUnit j * x⌋ : ℝ) / S.inUnit j) atTop (𝓝 x) := by
  have hU := l8b2_inUnit_top hS
  have h0 : Tendsto (fun j => x - (S.inUnit j)⁻¹) atTop (𝓝 (x - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hU)
  rw [sub_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
  · filter_upwards [hU.eventually_gt_atTop 0] with j hj
    rw [le_div_iff₀ hj, sub_mul, inv_mul_cancel₀ hj.ne', mul_comm x]
    linarith [Int.lt_floor_add_one (S.inUnit j * x)]
  · filter_upwards [hU.eventually_gt_atTop 0] with j hj
    rw [div_le_iff₀ hj, mul_comm x]
    exact Int.floor_le _

end Scale

set_option maxHeartbeats 4000000 in
/-- Two lengths of order `l n` that differ by `o(n)`, with one end in common. -/
private lemma l8b2_same (𝓜 : Set Model) (hbox : BoxBound 𝓜) (hshift : LineShiftStmt 𝓜) (hcut : LineCutStmt 𝓜)
    (hshort : ShortCutStmt 𝓜) (hosc : OscStmt 𝓜) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales}
    (hS : ScaleHyp 𝓜 lam b B κ q S) (α γ : ℝ) (side : Bool) (E : ℕ → ℤ) (mA mB : ℕ → ℕ)
    {l : ℝ} (hl : 0 < l)
    (hA : Tendsto (fun j => (mA j : ℝ) / S.n j) atTop (𝓝 l))
    (hB : Tendsto (fun j => (mB j : ℝ) / S.n j) atTop (𝓝 l))
    (θ : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun j => lawLeft lam {ω | ε < bigger
      (resp lam (θ j) ω (l8b2_left side (E j) (mB j)) (mB j)
          ⌊S.inUnit j * α⌋ ⌊S.inUnit j * γ⌋
        - resp lam (θ j) ω (l8b2_left side (E j) (mA j)) (mA j)
          ⌊S.inUnit j * α⌋ ⌊S.inUnit j * γ⌋) / S.unit j}) atTop (𝓝 0) := by
  have hlam := hS.lam_mem
  have hb := hS.b_pos
  have hbB := hS.b_le
  have hB1 := hS.B_lt
  have hC : Consts 𝓜 lam b B := ⟨hlam, hb, hbB, hB1⟩
  have hq : 0 < q l := l8b2_qpos hS hl
  have hlq : 0 < l * q l := mul_pos hl hq
  set α0 := α / (l * q l) with hα0
  set γ0 := γ / (l * q l) with hγ0
  rw [ENNReal.tendsto_nhds_zero]
  intro p0 hp0
  obtain ⟨p, hp, hp1, hpp⟩ : ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ENNReal.ofReal p ≤ p0 := by
    have hne : min p0 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    refine ⟨(min p0 1).toReal, ENNReal.toReal_pos (lt_min hp0 one_pos).ne' hne, ?_, ?_⟩
    · have := ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right p0 1)
      rwa [ENNReal.toReal_one] at this
    · rw [ENNReal.ofReal_toReal hne]; exact min_le_left _ _
  set t : ℝ := max 1 (Real.log (8 / p)) with htdef
  have ht1 : 1 ≤ t := le_max_left _ _
  have hexp : Real.exp (-t) ≤ p / 8 := by
    have h1 : Real.log (8 / p) ≤ t := le_max_right _ _
    have h8 : 0 < 8 / p := by positivity
    calc Real.exp (-t) ≤ Real.exp (-Real.log (8 / p)) := Real.exp_le_exp.2 (by linarith)
      _ = p / 8 := by rw [Real.exp_neg, Real.exp_log h8, inv_div]
  set ε' := min (p / 8) (ε / (8 * q l)) with hε'def
  have hε' : 0 < ε' := lt_min (by positivity) (by positivity)
  have hε'1 : ε' ≤ 1 := (min_le_left _ _).trans (by linarith)
  obtain ⟨δ0, Q0o, m0o, hδ0, hOsc⟩ := hosc lam b B hC α0 γ0 ε' hε'
  set δ := min δ0 1 with hδdef
  have hδ : 0 < δ := lt_min hδ0 one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  set A := 2 * (|α| + |γ|) / (l * q l) + 1 with hAdef
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨M, η0, hη0, hSC⟩ := hshort lam b B A hC hA0 (p / 8) (by positivity)
  obtain ⟨C, hCpos, hBox⟩ := hbox lam b B hlam hb hbB hB1
  set H := |α0| + |γ0| + 2 with hHdef
  have hH1 : 1 ≤ H := by rw [hHdef]; linarith [abs_nonneg α0, abs_nonneg γ0]
  set M1 := H + C * (t + Real.log (2 + H)) with hM1def
  have hlogH : 0 ≤ Real.log (2 + H) := Real.log_nonneg (by linarith)
  have hM1 : 0 ≤ M1 := by
    have : 0 ≤ C * (t + Real.log (2 + H)) := mul_nonneg hCpos.le (by linarith)
    linarith
  set M2 := (M1 + 1) * (2 * q l) with hM2def
  have hM2 : 0 ≤ M2 := by positivity
  set Hs := 4 * H + 2 * (1 + 2 * M2 / q l) + 1 with hHsdef
  have hHs1 : 1 ≤ Hs := by
    have : 0 ≤ 2 * M2 / q l := by positivity
    rw [hHsdef]; linarith
  -- the choice of the length of the short portion
  have h0 : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hrel : Tendsto (fun η : ℝ => 1 - 3 * η / 2) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun η : ℝ => 1 - 3 * η / 2) (𝓝[>] 0) (𝓝 (1 - 3 * 0 / 2)) :=
      tendsto_const_nhds.sub ((h0.const_mul 3).div_const 2)
    simpa using this
  have hlη : Tendsto (fun η : ℝ => (1 - 3 * η / 2) * l) (𝓝[>] 0) (𝓝 l) := by
    simpa using hrel.mul_const l
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η < 1 / 3 ∧ η ≤ η0 := by
    filter_upwards [self_mem_nhdsWithin, h0.eventually_lt_const (show (0:ℝ) < 1 / 3 by norm_num),
      h0.eventually_lt_const hη0] with η h1 h2 h3
    exact ⟨h1, h2, h3.le⟩
  have hqη : Tendsto (fun η : ℝ => q ((1 - 3 * η / 2) * l)) (𝓝[>] 0) (𝓝 (q l)) := by
    have hlim : ∀ r : ℝ, Tendsto (fun η : ℝ => q l * (1 - 3 * η / 2) ^ r) (𝓝[>] 0) (𝓝 (q l)) := by
      intro r
      have := (hrel.rpow_const (p := r) (Or.inl one_ne_zero)).const_mul (q l)
      simpa using this
    have hb' : ∀ᶠ η in 𝓝[>] (0 : ℝ),
        q l * (1 - 3 * η / 2) ^ B ≤ q ((1 - 3 * η / 2) * l) ∧
          q ((1 - 3 * η / 2) * l) ≤ q l * (1 - 3 * η / 2) ^ b := by
      filter_upwards [hsmall] with η hη
      have h1 : 0 < 1 - 3 * η / 2 := by linarith [hη.2.1]
      have h2 := l8b2_qratio hS (l' := (1 - 3 * η / 2) * l) (l := l) (mul_pos h1 hl)
        (mul_le_of_le_one_left hl.le (by linarith [hη.1]))
      rwa [mul_div_cancel_right₀ _ hl.ne'] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim B) (hlim b)
      (hb'.mono fun _ h => h.1) (hb'.mono fun _ h => h.2)
  have hLQ : Tendsto (fun η : ℝ => (1 - 3 * η / 2) * l * q ((1 - 3 * η / 2) * l)) (𝓝[>] 0)
      (𝓝 (l * q l)) := hlη.mul hqη
  have hcenter : ∀ x : ℝ, Tendsto
      (fun η : ℝ => x / ((1 - 3 * η / 2) * l * q ((1 - 3 * η / 2) * l))) (𝓝[>] 0)
      (𝓝 (x / (l * q l))) := fun x => tendsto_const_nhds.div hLQ hlq.ne'
  have hlog : Tendsto (fun η : ℝ => |M| * (η * (1 + Real.log (1 / η)))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ => η + Real.negMulLog η) (𝓝[>] 0) (𝓝 0) := by
      have := h0.add ((Real.continuous_negMulLog.tendsto 0).comp h0)
      simpa using this
    have h2 := h1.const_mul |M|
    rw [mul_zero] at h2
    refine h2.congr fun η => ?_
    rw [one_div, Real.log_inv, Real.negMulLog]
    ring
  have hT : Tendsto (fun η : ℝ => 8 * C * q l * (t + Real.log (2 + Hs) + 2 * Real.log (1 / η))
      * (2 * η) ^ b) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ => η ^ b) (𝓝[>] 0) (𝓝 0) := by
      have := h0.rpow_const (p := b) (Or.inr hb.le)
      rwa [Real.zero_rpow hb.ne'] at this
    have h2 := tendsto_log_mul_rpow_nhdsGT_zero hb
    have h3 := ((h1.const_mul (t + Real.log (2 + Hs))).sub (h2.const_mul 2)).const_mul
      (8 * C * q l * (2 : ℝ) ^ b)
    simp only [mul_zero, sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hsmall] with η hη
    rw [Real.mul_rpow (by norm_num) hη.1.le, one_div, Real.log_inv]
    ring
  have hchoose : ∀ᶠ η in 𝓝[>] (0 : ℝ), (0 < η ∧ η < 1 / 3 ∧ η ≤ η0) ∧
      |α / ((1 - 3 * η / 2) * l * q ((1 - 3 * η / 2) * l)) - α0| < δ / 4 ∧
      |γ / ((1 - 3 * η / 2) * l * q ((1 - 3 * η / 2) * l)) - γ0| < δ / 4 ∧
      q ((1 - 3 * η / 2) * l) < 3 / 2 * q l ∧
      l * q l < 2 * ((1 - 3 * η / 2) * l * q ((1 - 3 * η / 2) * l)) ∧
      (1 - 3 * η / 2) * l * q ((1 - 3 * η / 2) * l) < 3 / 2 * (l * q l) ∧
      |M| * (η * (1 + Real.log (1 / η))) < min (δ / 12) 1 ∧
      8 * C * q l * (t + Real.log (2 + Hs) + 2 * Real.log (1 / η)) * (2 * η) ^ b < ε / 4 := by
    have hd : ∀ x : ℝ, ∀ᶠ η in 𝓝[>] (0 : ℝ),
        |x / ((1 - 3 * η / 2) * l * q ((1 - 3 * η / 2) * l)) - x / (l * q l)| < δ / 4 := by
      intro x
      have := Metric.tendsto_nhds.1 (hcenter x) (δ / 4) (by positivity)
      simpa only [Real.dist_eq] using this
    filter_upwards [hsmall, hd α, hd γ,
      hqη.eventually_lt_const (show q l < 3 / 2 * q l by linarith),
      hLQ.eventually_const_lt (show l * q l / 2 < l * q l by linarith),
      hLQ.eventually_lt_const (show l * q l < 3 / 2 * (l * q l) by linarith),
      hlog.eventually_lt_const (show (0:ℝ) < min (δ / 12) 1 from lt_min (by positivity) one_pos),
      hT.eventually_lt_const (show (0:ℝ) < ε / 4 by positivity)] with η h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, by linarith, h6, h7, h8⟩
  obtain ⟨η, ⟨hη, hη3, hηη0⟩, hcα, hcγ, hqlt, hLQlow, hLQup, hMsmall, hTsmall⟩ := hchoose.exists
  have hη1 : η ≤ 1 := by linarith
  set lη := (1 - 3 * η / 2) * l with hlηdef
  have hlηpos : 0 < lη := mul_pos (by linarith) hl
  have hqlη : 0 < q lη := l8b2_qpos hS hlηpos
  have hMη : M * η * (1 + Real.log (1 / η)) ≤ |M| * (η * (1 + Real.log (1 / η))) := by
    have h1 : 0 ≤ Real.log (1 / η) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hη]; linarith
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self M) (mul_nonneg hη.le (by linarith))
  obtain ⟨Q0s, m0s, hSCη⟩ := hSC η hη hηη0
  obtain ⟨Q0c, hBoxc⟩ := hBox H hH1
  set H3 := Hs / η ^ 2 with hH3def
  have hH3H : Hs ≤ H3 := by
    rw [hH3def, le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right (by linarith) (pow_le_one₀ hη.le hη1)
  have hH31 : 1 ≤ H3 := hHs1.trans hH3H
  obtain ⟨Q0h, hBoxh⟩ := hBox H3 hH31
  have hlogH3 : Real.log (2 + H3) ≤ Real.log (2 + Hs) + 2 * Real.log (1 / η) := by
    have h2 : (0:ℝ) < η ^ 2 := by positivity
    have h3 : 2 + H3 ≤ (2 + Hs) / η ^ 2 := by
      rw [add_div, ← hH3def]
      have : (2:ℝ) ≤ 2 / η ^ 2 := by
        rw [le_div_iff₀ h2]; nlinarith [pow_le_one₀ (n := 2) hη.le hη1]
      linarith
    have h4 := Real.log_le_log (by linarith) h3
    rw [Real.log_div (by linarith) h2.ne', Real.log_pow] at h4
    rw [one_div, Real.log_inv]
    push_cast at h4
    linarith
  -- the core length
  set k : ℕ → ℕ := fun j => ⌊(1 - 3 * η / 2) * (mA j : ℝ)⌋₊ with hkdef
  have hmAt : Tendsto mA atTop atTop := l8b2_top hS.n_top hl hA
  have hmBt : Tendsto mB atTop atTop := l8b2_top hS.n_top hl hB
  have hk : Tendsto (fun j => (k j : ℝ) / S.n j) atTop (𝓝 lη) := by
    have h1 : Tendsto (fun j => (k j : ℝ) / mA j) atTop (𝓝 (1 - 3 * η / 2)) :=
      (tendsto_nat_floor_mul_div_atTop (by linarith : (0:ℝ) ≤ 1 - 3 * η / 2)).comp
        (tendsto_natCast_atTop_atTop.comp hmAt)
    refine (h1.mul hA).congr' ?_
    filter_upwards [hmAt.eventually_ge_atTop 1] with j hj
    have : (mA j : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ mA j := by exact_mod_cast hj
      linarith
    field_simp
  have hkt : Tendsto k atTop atTop := l8b2_top hS.n_top hlηpos hk
  -- what holds for large `j`, for each of the two lengths
  have hlen : ∀ m : ℕ → ℕ, Tendsto (fun j => (m j : ℝ) / S.n j) atTop (𝓝 l) →
      ∀ᶠ j in atTop, (m0s ≤ m j ∧ k j < m j ∧ 1 ≤ m j) ∧
        (η * m j ≤ ((m j - k j : ℕ) : ℝ) ∧ ((m j - k j : ℕ) : ℝ) ≤ 2 * η * m j) ∧
        bigD (S.Q j) (m j) ≤ 3 * bigD (S.Q j) (k j) ∧
        bigD (S.Q j) (k j) ≤ 2 * bigD (S.Q j) (m j) ∧
        |(⌊S.inUnit j * α⌋ : ℝ)| ≤ A * bigD (S.Q j) (m j) ∧
        |(⌊S.inUnit j * γ⌋ : ℝ)| ≤ A * bigD (S.Q j) (m j) ∧
        (q l / 2 * S.unit j ≤ S.Q j (m j) ∧ S.Q j (m j) ≤ 2 * q l * S.unit j) := by
    intro m hm
    have hmt : Tendsto m atTop atTop := l8b2_top hS.n_top hl hm
    have hdiff : Tendsto (fun j => ((m j : ℝ) - k j) / S.n j) atTop (𝓝 (l - lη)) := by
      refine (hm.sub hk).congr fun j => ?_
      rw [sub_div]
    have hlow : Tendsto (fun j => η * ((m j : ℝ) / S.n j)) atTop (𝓝 (η * l)) := hm.const_mul η
    have hup : Tendsto (fun j => 2 * η * ((m j : ℝ) / S.n j)) atTop (𝓝 (2 * η * l)) :=
      hm.const_mul (2 * η)
    have hmid : l - lη = 3 / 2 * η * l := by rw [hlηdef]; ring
    have hηl : 0 < η * l := mul_pos hη hl
    have hDm := l8b2_D hS hl hm
    have hDk := l8b2_D hS hlηpos hk
    have hQm := hS.conv m l hl hm
    have hinput : ∀ x : ℝ, |x| ≤ |α| + |γ| → ∀ᶠ j in atTop,
        |(⌊S.inUnit j * x⌋ : ℝ)| ≤ A * bigD (S.Q j) (m j) := by
      intro x hx
      have h1 : Tendsto (fun j => |(⌊S.inUnit j * x⌋ : ℝ) / S.inUnit j|
          / (bigD (S.Q j) (m j) / S.inUnit j)) atTop (𝓝 (|x| / (l * q l))) :=
        (l8b2_input hS x).abs.div hDm hlq.ne'
      have h2 : |x| / (l * q l) < A := by
        rw [hAdef]
        have : |x| / (l * q l) ≤ 2 * (|α| + |γ|) / (l * q l) := by
          apply div_le_div_of_nonneg_right _ hlq.le
          linarith [abs_nonneg x]
        linarith
      filter_upwards [h1.eventually_lt_const h2, (l8b2_inUnit_top hS).eventually_gt_atTop 0,
        hmt.eventually_ge_atTop 1] with j hj hU hm1
      have hD : 0 < bigD (S.Q j) (m j) := by
        unfold bigD
        exact mul_pos (by positivity) (hS.pos j _ hm1)
      rw [abs_div, abs_of_pos hU, div_div_div_cancel_right₀ hU.ne', div_lt_iff₀ hD] at hj
      exact hj.le
    filter_upwards [hmt.eventually_ge_atTop (max m0s 1),
      hS.n_top.eventually_ge_atTop 1,
      Tendsto.eventually_lt hlow hdiff (by rw [hmid]; linarith),
      Tendsto.eventually_lt hdiff hup (by rw [hmid]; linarith),
      Tendsto.eventually_lt hDm (hDk.const_mul 3) (by linarith),
      Tendsto.eventually_lt hDk (hDm.const_mul 2) (by linarith),
      hinput α (le_add_of_nonneg_right (abs_nonneg γ)),
      hinput γ (le_add_of_nonneg_left (abs_nonneg α)),
      hQm.eventually_const_lt (show q l / 2 < q l by linarith),
      hQm.eventually_lt_const (show q l < 2 * q l by linarith),
      (l8b2_inUnit_top hS).eventually_gt_atTop 0] with j hm0 hn h1 h2 h3 h4 h5 h6 h7 h8 hU
    have hn0 : (0:ℝ) < S.n j := by exact_mod_cast hn
    have hu0 : 0 < S.unit j := hS.pos j _ hn
    have hm1 : 1 ≤ m j := le_trans (le_max_right _ _) hm0
    have h1' : η * (m j : ℝ) < (m j : ℝ) - k j := by
      rw [← mul_div_assoc] at h1
      exact (div_lt_div_iff_of_pos_right hn0).1 h1
    have h2' : (m j : ℝ) - k j < 2 * η * (m j : ℝ) := by
      rw [← mul_div_assoc] at h2
      exact (div_lt_div_iff_of_pos_right hn0).1 h2
    have hkm : k j < m j := by
      have : (0:ℝ) ≤ η * (m j : ℝ) := by positivity
      have : (k j : ℝ) < m j := by linarith
      exact_mod_cast this
    have hcast : ((m j - k j : ℕ) : ℝ) = (m j : ℝ) - k j := by
      rw [Nat.cast_sub hkm.le]
    refine ⟨⟨le_trans (le_max_left _ _) hm0, hkm, hm1⟩, ?_, ?_, ?_, h5, h6, ?_, ?_⟩
    · rw [hcast]; exact ⟨h1'.le, h2'.le⟩
    · rw [← mul_div_assoc] at h3
      exact ((div_lt_div_iff_of_pos_right hU).1 h3).le
    · rw [← mul_div_assoc] at h4
      exact ((div_lt_div_iff_of_pos_right hU).1 h4).le
    · rw [lt_div_iff₀ hu0] at h7; exact h7.le
    · rw [div_lt_iff₀ hu0] at h8; exact h8.le
  have hnear : ∀ x : ℝ, |x / (lη * q lη) - x / (l * q l)| < δ / 4 → ∀ᶠ j in atTop,
      |(⌊S.inUnit j * x⌋ : ℝ) - x / (l * q l) * bigD (S.Q j) (k j)|
        ≤ δ / 2 * bigD (S.Q j) (k j) := by
    intro x hx
    have h1 : Tendsto (fun j => (⌊S.inUnit j * x⌋ : ℝ) / S.inUnit j
        / (bigD (S.Q j) (k j) / S.inUnit j)) atTop (𝓝 (x / (lη * q lη))) :=
      (l8b2_input hS x).div (l8b2_D hS hlηpos hk) (mul_pos hlηpos hqlη).ne'
    have h2 := Metric.tendsto_nhds.1 h1 (δ / 4) (by positivity)
    filter_upwards [h2, (l8b2_inUnit_top hS).eventually_gt_atTop 0,
      hkt.eventually_ge_atTop 1] with j hj hU hk1
    have hD : 0 < bigD (S.Q j) (k j) := by
      unfold bigD
      exact mul_pos (by positivity) (hS.pos j _ hk1)
    rw [Real.dist_eq, div_div_div_cancel_right₀ hU.ne'] at hj
    have h3 : |(⌊S.inUnit j * x⌋ : ℝ) / bigD (S.Q j) (k j) - x / (l * q l)| ≤ δ / 2 := by
      have := abs_sub_le ((⌊S.inUnit j * x⌋ : ℝ) / bigD (S.Q j) (k j)) (x / (lη * q lη))
        (x / (l * q l))
      linarith
    have h4 : (⌊S.inUnit j * x⌋ : ℝ) - x / (l * q l) * bigD (S.Q j) (k j)
        = ((⌊S.inUnit j * x⌋ : ℝ) / bigD (S.Q j) (k j) - x / (l * q l))
          * bigD (S.Q j) (k j) := by
      rw [sub_mul, div_mul_cancel₀ _ hD.ne']
    rw [h4, abs_mul, abs_of_pos hD]
    exact mul_le_mul_of_nonneg_right h3 hD.le
  have hQk : ∀ᶠ j in atTop, S.Q j (k j) ≤ 2 * q l * S.unit j := by
    have h1 := hS.conv k lη hlηpos hk
    filter_upwards [h1.eventually_lt_const (show q lη < 2 * q l by linarith),
      hS.n_top.eventually_ge_atTop 1] with j hj hn
    have hu0 : 0 < S.unit j := hS.pos j _ hn
    rw [div_lt_iff₀ hu0] at hj
    exact hj.le
  filter_upwards [hlen mA hA, hlen mB hB, hnear α hcα, hnear γ hcγ, hQk,
    hS.n_top.eventually_ge_atTop 1, hkt.eventually_ge_atTop (max m0o 1),
    hS.low_top.eventually_ge_atTop (max (max Q0o Q0s) (max Q0c Q0h))]
    with j hjA hjB hna hnc hQkj hn hk0 hlow
  have hQ0o : Q0o ≤ S.Q j 1 := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hlow
  have hQ0s : Q0s ≤ S.Q j 1 := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hlow
  have hQ0c : Q0c ≤ S.Q j 1 := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hlow
  have hQ0h : Q0h ≤ S.Q j 1 := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hlow
  have hk1 : 1 ≤ k j := le_trans (le_max_right _ _) hk0
  have hkm0 : m0o ≤ k j := le_trans (le_max_left _ _) hk0
  set a : ℤ := ⌊S.inUnit j * α⌋ with ha
  set c : ℤ := ⌊S.inUnit j * γ⌋ with hc
  set U := S.unit j with hUdef
  have hU : 0 < U := hS.pos j _ hn
  set Dk := bigD (S.Q j) (k j) with hDkdef
  have hQkpos : 0 < S.Q j (k j) := hS.pos j _ hk1
  have hDk : 0 < Dk := by
    rw [hDkdef]; unfold bigD
    exact mul_pos (by positivity) hQkpos
  have hDkQ : Dk / ((k j : ℝ) + 1) = S.Q j (k j) := by
    rw [hDkdef]; unfold bigD
    rw [mul_div_cancel_left₀]
    positivity
  set e : ℤ := if side then c else a with he
  set e0 : ℝ := if side then γ0 else α0 with he0
  set uc : ℤ := if side then E j else E j - k j with huc
  set θ' : ℝ := θ j + (uc : ℝ) * lam.rho with hθ'
  have haD : |(a : ℝ) - α0 * Dk| ≤ δ / 2 * Dk := hna
  have hcD : |(c : ℝ) - γ0 * Dk| ≤ δ / 2 * Dk := hnc
  have heD : |(e : ℝ) - e0 * Dk| ≤ δ / 2 * Dk := by
    rw [he, he0]; cases side <;> simpa using ‹_›
  have hbound : ∀ (x : ℤ) (x0 : ℝ), |(x : ℝ) - x0 * Dk| ≤ δ / 2 * Dk →
      |(x : ℝ)| ≤ (|x0| + 1) * Dk := by
    intro x x0 hx
    have h1 : |(x : ℝ)| ≤ |(x : ℝ) - x0 * Dk| + |x0 * Dk| := by
      have := abs_add_le ((x : ℝ) - x0 * Dk) (x0 * Dk)
      rwa [sub_add_cancel] at this
    rw [abs_mul, abs_of_pos hDk] at h1
    have h2 : δ / 2 * Dk ≤ 1 * Dk := mul_le_mul_of_nonneg_right (by linarith) hDk.le
    linarith
  have haB : |(a : ℝ)| ≤ (|α0| + 1) * Dk := hbound a α0 haD
  have hcB : |(c : ℝ)| ≤ (|γ0| + 1) * Dk := hbound c γ0 hcD
  have heH : |(e : ℝ)| ≤ H * Dk := by
    refine (hbound e e0 heD).trans (mul_le_mul_of_nonneg_right ?_ hDk.le)
    have : |e0| ≤ |α0| + |γ0| := by
      rw [he0]; split_ifs <;> linarith [abs_nonneg α0, abs_nonneg γ0]
    linarith
  have hHt : H * Dk ≤ H * t * Dk :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) ht1) hDk.le
  -- the events
  set z : ℕ → ℤ → LineEnv → ℤ := fun m u ω =>
    if side then (cutInt lam (θ j) ω u (k j) m a c).1
    else (cutInt lam (θ j) ω u (m - k j) m a c).1 - (cutInt lam (θ j) ω u (m - k j) m a c).2
    with hz
  set SC : ℕ → Set LineEnv := fun m => {ω | M * η * (1 + Real.log (1 / η)) * bigD (S.Q j) m
    < |(z m (l8b2_left side (E j) m) ω : ℝ) - e|} with hSCdef
  set O : Set LineEnv := {ω | ∃ a1 c1 a2 c2 : ℤ,
    |(a1 : ℝ) - α0 * Dk| ≤ δ0 * Dk ∧ |(c1 : ℝ) - γ0 * Dk| ≤ δ0 * Dk ∧
    |(a2 : ℝ) - α0 * Dk| ≤ δ0 * Dk ∧ |(c2 : ℝ) - γ0 * Dk| ≤ δ0 * Dk ∧
    ε' * S.Q j (k j)
      < bigger (resp lam θ' ω 0 (k j) a1 c1 - resp lam θ' ω 0 (k j) a2 c2)} with hOdef
  set BK : Set LineEnv := {ω | ∃ a' c' : ℤ, |(a' : ℝ) - a| ≤ H * t * Dk ∧
    |(c' : ℝ) - c| ≤ H * t * Dk ∧
    C * (t + Real.log (2 + H)) * S.Q j (k j) < resAt lam θ' ω 0 (k j) a' c'} with hBKdef
  set us : ℕ → ℤ := fun m =>
    if side then l8b2_left side (E j) m + k j else l8b2_left side (E j) m with hus
  set BH : ℕ → Set LineEnv := fun m => {ω | ∃ a' c' : ℤ,
    |(a' : ℝ) - e| ≤ H3 * t * bigD (S.Q j) (m - k j) ∧
    |(c' : ℝ) - e| ≤ H3 * t * bigD (S.Q j) (m - k j) ∧
    C * (t + Real.log (2 + H3)) * S.Q j (m - k j)
      < resAt lam (θ j + (us m : ℝ) * lam.rho) ω 0 (m - k j) a' c'} with hBHdef
  have hmap : ∀ (u : ℤ) (s : Set LineEnv), lawLeft lam (trans u ⁻¹' s) ≤ lawLeft lam s := by
    intro u s
    have h1 := (hshift lam hlam).2.1 u
    exact (Measure.le_map_apply h1.measurable.aemeasurable s).trans_eq (by rw [h1.map_eq])
  -- their probabilities
  have hPSC : ∀ m : ℕ, (m0s ≤ m ∧ k j < m ∧ 1 ≤ m) →
      (η * m ≤ ((m - k j : ℕ) : ℝ) ∧ ((m - k j : ℕ) : ℝ) ≤ 2 * η * m) →
      |(a : ℝ)| ≤ A * bigD (S.Q j) m → |(c : ℝ)| ≤ A * bigD (S.Q j) m →
      lawLeft lam (SC m) ≤ ENNReal.ofReal (p / 8) := by
    intro m hm hL haA hcA
    have hkm := hm.2.1
    rw [hSCdef, hz, he]
    cases side
    · have h := hSCη m (S.Q j) (l8b2_upTo hS j m) hQ0s (θ j) (l8b2_left false (E j) m)
        (m - k j) m hm.1 le_rfl (by omega) (by omega) a c haA hcA
      exact h.2 hL.1 hL.2
    · have h := hSCη m (S.Q j) (l8b2_upTo hS j m) hQ0s (θ j) (l8b2_left true (E j) m)
        (k j) m hm.1 le_rfl (by omega) hkm a c haA hcA
      exact h.1 hL.1 hL.2
  have hPO : lawLeft lam (trans uc ⁻¹' O) ≤ ENNReal.ofReal (p / 8) := by
    refine (hmap uc O).trans ?_
    refine (hOsc (k j) (S.Q j) (l8b2_upTo hS j _) hQ0o (k j) hkm0 hk1 le_rfl θ').trans ?_
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hPBK : lawLeft lam (trans uc ⁻¹' BK) ≤ ENNReal.ofReal (p / 8) := by
    refine (hmap uc BK).trans ?_
    have h := hBoxc (k j) (S.Q j) hk1 (l8b2_upTo hS j _) hQ0c θ' t a c ht1
      (haB.trans ((mul_le_mul_of_nonneg_right (by
        rw [hHdef]; linarith [abs_nonneg γ0]) hDk.le).trans hHt))
      (hcB.trans ((mul_le_mul_of_nonneg_right (by
        rw [hHdef]; linarith [abs_nonneg α0]) hDk.le).trans hHt))
    exact h.trans (ENNReal.ofReal_le_ofReal hexp)
  -- the sizes of the short portion
  have hDL : ∀ m : ℕ, (m0s ≤ m ∧ k j < m ∧ 1 ≤ m) →
      η * m ≤ ((m - k j : ℕ) : ℝ) → bigD (S.Q j) m ≤ bigD (S.Q j) (m - k j) / η ^ 2 := by
    intro m hm hL
    set L := m - k j with hLdef
    have hL1 : 1 ≤ L := by have := hm.2.1; omega
    have hLm : L ≤ m := by omega
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm.2.2
    have hQm : 0 < S.Q j m := hS.pos j _ hm.2.2
    have h1 : η * S.Q j m ≤ S.Q j L := by
      have h2 := (hS.ratio j L m hL1 hLm).1
      have h3 : η ≤ ((L : ℝ) / m) ^ B := by
        have h4 : η ≤ (L : ℝ) / m := by rw [le_div_iff₀ hm0]; exact hL
        have h5 : η ^ (1:ℝ) ≤ η ^ B := Real.rpow_le_rpow_of_exponent_ge hη hη1 hB1.le
        rw [Real.rpow_one] at h5
        exact h5.trans (Real.rpow_le_rpow hη.le h4 (hb.le.trans hbB))
      have := h3.trans h2
      rwa [le_div_iff₀ hQm] at this
    have h6 : η * ((m : ℝ) + 1) ≤ (L : ℝ) + 1 := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    unfold bigD
    calc ((m : ℝ) + 1) * S.Q j m * η ^ 2 = (η * ((m : ℝ) + 1)) * (η * S.Q j m) := by ring
      _ ≤ ((L : ℝ) + 1) * S.Q j L := mul_le_mul h6 h1 (by positivity) (by positivity)
  have hPBH : ∀ m : ℕ, (m0s ≤ m ∧ k j < m ∧ 1 ≤ m) →
      η * m ≤ ((m - k j : ℕ) : ℝ) → Dk ≤ 2 * bigD (S.Q j) m →
      lawLeft lam (trans (us m) ⁻¹' BH m) ≤ ENNReal.ofReal (p / 8) := by
    intro m hm hL hDkm
    refine (hmap _ _).trans ?_
    have hL1 : 1 ≤ m - k j := by have := hm.2.1; omega
    have hD := hDL m hm hL
    set DL := bigD (S.Q j) (m - k j) with hDLdef
    have hDLpos : 0 < DL := by
      rw [hDLdef]; unfold bigD
      exact mul_pos (by positivity) (hS.pos j _ hL1)
    have heL : |(e : ℝ)| ≤ H3 * t * DL := by
      have h1 : |(e : ℝ)| ≤ 2 * H * (DL / η ^ 2) := by
        have h2 : H * Dk ≤ H * (2 * (DL / η ^ 2)) :=
          mul_le_mul_of_nonneg_left (hDkm.trans (by linarith)) (by linarith)
        linarith
      have h3 : 2 * H * (DL / η ^ 2) ≤ H3 * DL := by
        have h4 : 2 * H ≤ Hs := by
          have : 0 ≤ 2 * M2 / q l := by positivity
          rw [hHsdef]; linarith
        rw [hH3def, div_mul_eq_mul_div, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hDLpos.le)
          (by positivity)
      refine h1.trans (h3.trans (mul_le_mul_of_nonneg_right ?_ hDLpos.le))
      exact le_mul_of_one_le_right (by linarith) ht1
    have h := hBoxh (m - k j) (S.Q j) hL1 (l8b2_upTo hS j _) hQ0h
      (θ j + (us m : ℝ) * lam.rho) t e e ht1 heL heL
    exact h.trans (ENNReal.ofReal_le_ofReal hexp)
  -- on the good event
  set N : Set LineEnv := {ω | ¬ ∀ (side : Bool) (θ : ℝ) (u : ℤ) (k m : ℕ), 0 < k → k < m →
      ∀ a c z : ℤ,
      z = (if side then (cutInt lam θ ω u k m a c).1
        else (cutInt lam θ ω u (m - k) m a c).1 - (cutInt lam θ ω u (m - k) m a c).2) →
      ∀ K : ℝ × ℝ, K = resp lam θ ω (if side then u else u + ((m - k : ℕ) : ℤ)) k
          (l8b2_core side a c z).1 (l8b2_core side a c z).2 →
      ∀ e : ℤ, e = (if side then c else a) →
      ∃ x₁ x₂ : ℤ, |(x₁ : ℝ) - e| ≤ |(z : ℝ) - e| + ‖K‖ ∧ |(x₂ : ℝ) - e| ≤ |(z : ℝ) - e| + ‖K‖ ∧
        ∀ S : ℝ × ℝ, S = resp lam θ ω (if side then u + k else u) (m - k) x₁ x₂ →
          resp lam θ ω u m a c = K + (if side then (0, S.1 + S.2) else (S.1 + S.2, 0))} with hN
  have hPN : lawLeft lam N = 0 := ae_iff.1 (l8b2_cut 𝓜 hcut hlam)
  have hsub : {ω | ε < bigger
      (resp lam (θ j) ω (l8b2_left side (E j) (mB j)) (mB j) a c
        - resp lam (θ j) ω (l8b2_left side (E j) (mA j)) (mA j) a c) / U} ⊆
      N ∪ SC (mA j) ∪ SC (mB j) ∪ trans uc ⁻¹' O ∪ trans uc ⁻¹' BK
        ∪ trans (us (mA j)) ⁻¹' BH (mA j) ∪ trans (us (mB j)) ⁻¹' BH (mB j) := by
    intro ω hω
    by_contra hbad
    simp only [Set.mem_union, not_or] at hbad
    obtain ⟨⟨⟨⟨⟨⟨hωN, hSCA⟩, hSCB⟩, hO⟩, hBK⟩, hBHA⟩, hBHB⟩ := hbad
    have hcutω := not_not.1 hωN
    set Kf : ℤ → ℝ × ℝ := fun w =>
      resp lam (θ j) ω uc (k j) (l8b2_core side a c w).1 (l8b2_core side a c w).2 with hKf
    have hKshift : ∀ w : ℤ, Kf w
        = resp lam θ' (trans uc ω) 0 (k j) (l8b2_core side a c w).1 (l8b2_core side a c w).2 :=
      fun w => (hshift lam hlam).2.2 (θ j) ω uc (k j) _ _
    have hce : l8b2_core side a c e = (a, c) := by
      rw [he]; unfold l8b2_core; cases side <;> rfl
    have hKe : ‖Kf e‖ ≤ M1 * S.Q j (k j) := by
      have hres : resAt lam θ' (trans uc ω) 0 (k j) a c
          ≤ C * (t + Real.log (2 + H)) * S.Q j (k j) := by
        by_contra h
        push Not at h
        refine hBK ⟨a, c, ?_, ?_, h⟩
        · rw [sub_self, abs_zero]; exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hDk.le
        · rw [sub_self, abs_zero]; exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hDk.le
      have haff : (|(a : ℝ)| + |(c : ℝ)|) / ((k j : ℝ) + 1) ≤ H * S.Q j (k j) := by
        rw [← hDkQ, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : (|α0| + 1) * Dk + (|γ0| + 1) * Dk = H * Dk := by rw [hHdef]; ring
        linarith
      have h1 : ∀ x y : ℤ, |(x : ℝ)| + |(y : ℝ)| = |(a : ℝ)| + |(c : ℝ)| →
          |((x : ℝ) - y) / ((k j : ℝ) + 1)| ≤ H * S.Q j (k j) := by
        intro x y hxy
        rw [abs_div, abs_of_pos (show (0:ℝ) < (k j : ℝ) + 1 by positivity)]
        refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) haff
        rw [← hxy]; exact abs_sub _ _
      have h2 : ∀ (r v : ℝ), |r - v| ≤ C * (t + Real.log (2 + H)) * S.Q j (k j) →
          |v| ≤ H * S.Q j (k j) → |r| ≤ M1 * S.Q j (k j) := by
        intro r v hr hv
        have := abs_add_le (r - v) v
        rw [sub_add_cancel] at this
        rw [hM1def, add_mul]; linarith
      rw [hKshift e, hce]
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · rw [Real.norm_eq_abs]
        exact h2 _ _ ((le_max_left _ _).trans hres) (h1 a c rfl)
      · rw [Real.norm_eq_abs]
        exact h2 _ _ ((le_max_right _ _).trans hres) (h1 c a (add_comm _ _))
    have key : ∀ m : ℕ, (m0s ≤ m ∧ k j < m ∧ 1 ≤ m) →
        (η * m ≤ ((m - k j : ℕ) : ℝ) ∧ ((m - k j : ℕ) : ℝ) ≤ 2 * η * m) →
        bigD (S.Q j) m ≤ 3 * Dk → (q l / 2 * U ≤ S.Q j m ∧ S.Q j m ≤ 2 * q l * U) →
        ω ∉ SC m → ω ∉ trans (us m) ⁻¹' BH m →
        ∃ (w : ℤ) (T : ℝ), ‖Kf w - Kf e‖ ≤ ε' * S.Q j (k j) ∧ |T| ≤ ε / 8 * U ∧
          resp lam (θ j) ω (l8b2_left side (E j) m) m a c
            = Kf w + (if side then (0, T) else (T, 0)) := by
      intro m hm hL hDm hQm hSCm hBHm
      have hkm := hm.2.1
      have hL1 : 1 ≤ m - k j := by omega
      have hQmpos : 0 < S.Q j m := hS.pos j _ hm.2.2
      have hDmpos : 0 < bigD (S.Q j) m := by unfold bigD; exact mul_pos (by positivity) hQmpos
      set w := z m (l8b2_left side (E j) m) ω with hw
      have hwe : |(w : ℝ) - e| ≤ |M| * (η * (1 + Real.log (1 / η))) * bigD (S.Q j) m :=
        (not_lt.1 hSCm).trans (mul_le_mul_of_nonneg_right hMη hDmpos.le)
      have hweD : |(w : ℝ) - e| ≤ bigD (S.Q j) m := by
        refine hwe.trans (mul_le_of_le_one_left hDmpos.le ?_)
        exact (hMsmall.le).trans (min_le_right _ _)
      have hwek : |(w : ℝ) - e| ≤ δ / 4 * Dk := by
        refine hwe.trans ?_
        have h1 : |M| * (η * (1 + Real.log (1 / η))) ≤ δ / 12 :=
          (hMsmall.le).trans (min_le_left _ _)
        calc |M| * (η * (1 + Real.log (1 / η))) * bigD (S.Q j) m
            ≤ δ / 12 * (3 * Dk) := mul_le_mul h1 hDm hDmpos.le (by positivity)
          _ = δ / 4 * Dk := by ring
      have hwD : |(w : ℝ) - e0 * Dk| ≤ δ * Dk := by
        have := abs_sub_le (w : ℝ) e (e0 * Dk)
        have h2 : δ / 4 * Dk + δ / 2 * Dk ≤ δ * Dk := by nlinarith [mul_pos hδ hDk]
        linarith
      have hδD : δ * Dk ≤ δ0 * Dk := mul_le_mul_of_nonneg_right (min_le_left _ _) hDk.le
      have haδ : |(a : ℝ) - α0 * Dk| ≤ δ0 * Dk :=
        haD.trans ((mul_le_mul_of_nonneg_right (by linarith) hDk.le).trans hδD)
      have hcδ : |(c : ℝ) - γ0 * Dk| ≤ δ0 * Dk :=
        hcD.trans ((mul_le_mul_of_nonneg_right (by linarith) hDk.le).trans hδD)
      have hcore : |((l8b2_core side a c w).1 : ℝ) - α0 * Dk| ≤ δ0 * Dk ∧
          |((l8b2_core side a c w).2 : ℝ) - γ0 * Dk| ≤ δ0 * Dk := by
        have h3 : |(w : ℝ) - e0 * Dk| ≤ δ0 * Dk := hwD.trans hδD
        rw [he0] at h3
        unfold l8b2_core
        cases side
        · exact ⟨by simpa using h3, by simpa using hcδ⟩
        · exact ⟨by simpa using haδ, by simpa using h3⟩
      have hdiff : ‖Kf w - Kf e‖ ≤ ε' * S.Q j (k j) := by
        rw [hKshift w, hKshift e, hce]
        by_contra h
        push Not at h
        exact hO ⟨_, _, a, c, hcore.1, hcore.2, haδ, hcδ, h⟩
      have hKw : ‖Kf w‖ ≤ (M1 + 1) * S.Q j (k j) := by
        have h1 := norm_le_norm_add_norm_sub' (Kf w) (Kf e)
        have h2 : ε' * S.Q j (k j) ≤ 1 * S.Q j (k j) :=
          mul_le_mul_of_nonneg_right hε'1 hQkpos.le
        linarith
      have hKwm : ‖Kf w‖ ≤ 2 * M2 / q l * bigD (S.Q j) m := by
        have h1 : (M1 + 1) * S.Q j (k j) ≤ M2 * U := by
          rw [hM2def, mul_assoc]
          exact mul_le_mul_of_nonneg_left hQkj (by linarith)
        have h2 : M2 * U ≤ 2 * M2 / q l * S.Q j m := by
          have h3 : 2 * M2 / q l * (q l / 2 * U) = M2 * U := by
            field_simp
          rw [← h3]
          exact mul_le_mul_of_nonneg_left hQm.1 (by positivity)
        have h4 : S.Q j m ≤ bigD (S.Q j) m := by
          unfold bigD
          exact le_mul_of_one_le_left hQmpos.le (by
            have : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg _
            linarith)
        exact hKw.trans (h1.trans (h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity))))
      have huc' : (if side then l8b2_left side (E j) m
          else l8b2_left side (E j) m + ((m - k j : ℕ) : ℤ)) = uc := by
        rw [huc]; unfold l8b2_left
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Nat.cast_sub hkm.le]; ring
        · simp only [↓reduceIte]
      obtain ⟨x₁, x₂, hx₁, hx₂, hsum⟩ := hcutω side (θ j) (l8b2_left side (E j) m) (k j) m
        (by omega) hkm a c w (by rw [hw, hz]) (Kf w) (by rw [huc']) e he
      set R := resp lam (θ j) ω (us m) (m - k j) x₁ x₂ with hR
      refine ⟨w, R.1 + R.2, hdiff, ?_, hsum R (by rw [hR, hus])⟩
      have hD := hDL m hm hL.1
      set DL := bigD (S.Q j) (m - k j) with hDLdef
      have hQL : 0 < S.Q j (m - k j) := hS.pos j _ hL1
      have hDLpos : 0 < DL := by rw [hDLdef]; unfold bigD; exact mul_pos (by positivity) hQL
      have hxb : ∀ x : ℤ, |(x : ℝ) - e| ≤ |(w : ℝ) - e| + ‖Kf w‖ →
          |(x : ℝ) - e| ≤ H3 * t * DL := by
        intro x hx
        have h1 : |(x : ℝ) - e| ≤ (1 + 2 * M2 / q l) * (DL / η ^ 2) := by
          have h2 : |(x : ℝ) - e| ≤ (1 + 2 * M2 / q l) * bigD (S.Q j) m := by
            rw [add_mul, one_mul]; linarith
          exact h2.trans (mul_le_mul_of_nonneg_left hD (by positivity))
        have h3 : (1 + 2 * M2 / q l) * (DL / η ^ 2) ≤ H3 * DL := by
          have h4 : 1 + 2 * M2 / q l ≤ Hs := by
            have : 0 ≤ 2 * M2 / q l := by positivity
            rw [hHsdef]; linarith
          rw [hH3def, div_mul_eq_mul_div, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hDLpos.le)
            (by positivity)
        refine h1.trans (h3.trans (mul_le_mul_of_nonneg_right ?_ hDLpos.le))
        exact le_mul_of_one_le_right (by linarith) ht1
      have hres : resAt lam (θ j + (us m : ℝ) * lam.rho) (trans (us m) ω) 0 (m - k j)
          x₁ x₂ ≤ C * (t + Real.log (2 + H3)) * S.Q j (m - k j) := by
        by_contra h
        push Not at h
        exact hBHm ⟨x₁, x₂, hxb x₁ hx₁, hxb x₂ hx₂, h⟩
      have hT2 : |R.1 + R.2| ≤ 2 * (C * (t + Real.log (2 + H3)) * S.Q j (m - k j)) := by
        have h1 := l8b2_sum lam (θ j + (us m : ℝ) * lam.rho) (trans (us m) ω) 0
          (m - k j) x₁ x₂
        rw [← (hshift lam hlam).2.2 (θ j) ω (us m) (m - k j) x₁ x₂] at h1
        rw [hR]
        exact h1.trans (by linarith)
      have hQLm : S.Q j (m - k j) ≤ (2 * η) ^ b * (2 * q l * U) := by
        have hm0 : (0:ℝ) < m := by exact_mod_cast hm.2.2
        have h1 := (hS.ratio j (m - k j) m hL1 (Nat.sub_le _ _)).2
        rw [div_le_iff₀ hQmpos] at h1
        have h2 : (((m - k j : ℕ) : ℝ) / m) ^ b ≤ (2 * η) ^ b := by
          refine Real.rpow_le_rpow (by positivity) ?_ hb.le
          rw [div_le_iff₀ hm0]; exact hL.2
        exact h1.trans (mul_le_mul h2 hQm.2 hQmpos.le (by positivity))
      refine hT2.trans ?_
      set X := t + Real.log (2 + Hs) + 2 * Real.log (1 / η) with hX
      have hXle : t + Real.log (2 + H3) ≤ X := by rw [hX]; linarith
      have hX0 : 0 ≤ t + Real.log (2 + H3) := by
        have : 0 ≤ Real.log (2 + H3) := Real.log_nonneg (by linarith)
        linarith
      have h5 : C * (t + Real.log (2 + H3)) * S.Q j (m - k j)
          ≤ C * X * ((2 * η) ^ b * (2 * q l * U)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hXle hCpos.le) hQLm hQL.le
          (mul_nonneg hCpos.le (hX0.trans hXle))
      have h6 : 8 * C * q l * X * (2 * η) ^ b * U ≤ ε / 4 * U :=
        mul_le_mul_of_nonneg_right hTsmall.le hU.le
      have h7 : 2 * (C * X * ((2 * η) ^ b * (2 * q l * U)))
          = (8 * C * q l * X * (2 * η) ^ b * U) / 2 := by ring
      linarith
    obtain ⟨hA1, hA2, hA3, -, -, -, hA4⟩ := hjA
    obtain ⟨hB1', hB2, hB3, -, -, -, hB4⟩ := hjB
    obtain ⟨wA, TA, hdA, hTA, heqA⟩ := key (mA j) hA1 hA2 hA3 hA4 hSCA hBHA
    obtain ⟨wB, TB, hdB, hTB, heqB⟩ := key (mB j) hB1' hB2 hB3 hB4 hSCB hBHB
    have hv : ∀ T : ℝ, ‖(if side then ((0 : ℝ), T) else (T, 0))‖ = |T| := by
      intro T
      split_ifs <;> simp [Prod.norm_def, Real.norm_eq_abs]
    have hfin : ‖resp lam (θ j) ω (l8b2_left side (E j) (mB j)) (mB j) a c
        - resp lam (θ j) ω (l8b2_left side (E j) (mA j)) (mA j) a c‖ ≤ ε * U := by
      rw [heqA, heqB]
      set vA : ℝ × ℝ := if side then (0, TA) else (TA, 0) with hvA
      set vB : ℝ × ℝ := if side then (0, TB) else (TB, 0) with hvB
      have h1 : (Kf wB + vB) - (Kf wA + vA) = (Kf wB - Kf e) - (Kf wA - Kf e) + (vB - vA) := by
        abel
      rw [h1]
      have h2 := norm_add_le ((Kf wB - Kf e) - (Kf wA - Kf e)) (vB - vA)
      have h3 := norm_sub_le (Kf wB - Kf e) (Kf wA - Kf e)
      have h4 := norm_sub_le vB vA
      have h5 : ‖vA‖ ≤ ε / 8 * U := by rw [hvA, hv]; exact hTA
      have h6 : ‖vB‖ ≤ ε / 8 * U := by rw [hvB, hv]; exact hTB
      have h7 : ε' * S.Q j (k j) ≤ ε / (8 * q l) * (2 * q l * U) :=
        mul_le_mul (min_le_right _ _) hQkj hQkpos.le (by positivity)
      have h8 : ε / (8 * q l) * (2 * q l * U) = ε / 4 * U := by
        field_simp
        ring
      have h9 : 0 ≤ ε * U := by positivity
      linarith
    have hlt : ε < bigger (resp lam (θ j) ω (l8b2_left side (E j) (mB j)) (mB j) a c
        - resp lam (θ j) ω (l8b2_left side (E j) (mA j)) (mA j) a c) / U := hω
    rw [l8b2_bigger, lt_div_iff₀ hU] at hlt
    linarith
  obtain ⟨hA1, hA2, -, hA3, hA5, hA6, -⟩ := hjA
  obtain ⟨hB1', hB2, -, hB3, hB5, hB6, -⟩ := hjB
  refine (measure_mono hsub).trans (le_trans ?_ hpp)
  have hun : ∀ (s s' : Set LineEnv) (x y : ℝ), 0 ≤ x → 0 ≤ y →
      lawLeft lam s ≤ ENNReal.ofReal x → lawLeft lam s' ≤ ENNReal.ofReal y →
      lawLeft lam (s ∪ s') ≤ ENNReal.ofReal (x + y) := by
    intro s s' x y hx hy h1 h2
    rw [ENNReal.ofReal_add hx hy]
    exact (measure_union_le _ _).trans (add_le_add h1 h2)
  have hp8 : 0 ≤ p / 8 := by positivity
  have h1 := hun N (SC (mA j)) 0 (p / 8) le_rfl hp8 (by rw [hPN]; exact zero_le)
    (hPSC _ hA1 hA2 hA5 hA6)
  have h2 := hun _ (SC (mB j)) _ (p / 8) (by positivity) hp8 h1 (hPSC _ hB1' hB2 hB5 hB6)
  have h3 := hun _ _ _ (p / 8) (by positivity) hp8 h2 hPO
  have h4 := hun _ _ _ (p / 8) (by positivity) hp8 h3 hPBK
  have h5 := hun _ _ _ (p / 8) (by positivity) hp8 h4 (hPBH _ hA1 hA2.1 hA3)
  have h6 := hun _ _ _ (p / 8) (by positivity) hp8 h5 (hPBH _ hB1' hB2.1 hB3)
  exact h6.trans (ENNReal.ofReal_le_ofReal (by linarith))

theorem L8b2_holds (𝓜 : Set Model) : L8b2 𝓜 := by
  intro hbox _ hshift hcut hshort hosc lam b B κ q S hS α γ u u' m m' l hl hm hu hm' θ ε hε
  set m2 : ℕ → ℕ := fun j => (u j + m j - u' j).toNat with hm2def
  have h2R : Tendsto (fun j => ((u j + m j - u' j : ℤ) : ℝ) / S.n j) atTop (𝓝 l) := by
    have := hm.sub hu
    rw [sub_zero] at this
    refine this.congr fun j => ?_
    push_cast
    ring
  have hpos : ∀ᶠ j in atTop, (m2 j : ℤ) = u j + m j - u' j := by
    filter_upwards [h2R.eventually_const_lt hl] with j hj
    have h1 : (0:ℝ) ≤ ((u j + m j - u' j : ℤ) : ℝ) := by
      by_contra h
      push Not at h
      have := div_nonpos_of_nonpos_of_nonneg h.le (Nat.cast_nonneg (α := ℝ) (S.n j))
      linarith
    have h2 : (0:ℤ) ≤ u j + m j - u' j := by exact_mod_cast h1
    exact Int.toNat_of_nonneg h2
  have h2 : Tendsto (fun j => (m2 j : ℝ) / S.n j) atTop (𝓝 l) := by
    refine h2R.congr' ?_
    filter_upwards [hpos] with j hj
    rw [← hj, Int.cast_natCast]
  have h3 : Tendsto (fun j => (m' j : ℝ) / S.n j) atTop (𝓝 l) := by
    have := hm'.add hm
    rw [zero_add] at this
    refine this.congr fun j => ?_
    ring
  have s1 := l8b2_same 𝓜 hbox hshift hcut hshort hosc hS α γ false (fun j => u j + m j) m m2 hl
    hm h2 θ (ε / 2) (by positivity)
  have s2 := l8b2_same 𝓜 hbox hshift hcut hshort hosc hS α γ true u' m2 m' hl
    h2 h3 θ (ε / 2) (by positivity)
  have hsum := s1.add s2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hpos, hS.n_top.eventually_ge_atTop 1] with j hj hn
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  have hU : 0 < S.unit j := hS.pos j _ hn
  have e1 : l8b2_left false (u j + m j) (m j) = u j := by
    unfold l8b2_left; simp
  have e2 : l8b2_left false (u j + m j) (m2 j) = u' j := by
    unfold l8b2_left
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hj]; ring
  have e3 : ∀ n : ℕ, l8b2_left true (u' j) n = u' j := fun n => by unfold l8b2_left; simp
  simp only [Set.mem_union, Set.mem_ofPred_eq, e1, e2, e3]
  have hω' : ε < bigger (resp lam (θ j) ω (u' j) (m' j) ⌊S.inUnit j * α⌋ ⌊S.inUnit j * γ⌋ -
      resp lam (θ j) ω (u j) (m j) ⌊S.inUnit j * α⌋ ⌊S.inUnit j * γ⌋) / S.unit j := hω
  by_contra h
  push Not at h
  obtain ⟨h4, h5⟩ := h
  rw [div_le_iff₀ hU, l8b2_bigger] at h4 h5
  rw [l8b2_bigger, lt_div_iff₀ hU] at hω'
  have := norm_sub_le_norm_sub_add_norm_sub
    (resp lam (θ j) ω (u' j) (m' j) ⌊S.inUnit j * α⌋ ⌊S.inUnit j * γ⌋)
    (resp lam (θ j) ω (u' j) (m2 j) ⌊S.inUnit j * α⌋ ⌊S.inUnit j * γ⌋)
    (resp lam (θ j) ω (u j) (m j) ⌊S.inUnit j * α⌋ ⌊S.inUnit j * γ⌋)
  linarith

end ArwHyper

#print axioms ArwHyper.L8b2_holds
