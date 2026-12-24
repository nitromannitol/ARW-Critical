/-
Lines 922-925: the rational values of the limit have small increases and are monotone in
the opposite input. The relations are proved for the discrete family, carried to the copies through
their laws and then passed to the limit.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.LimitFamily.Basics
import PairedD1.LimitFamily.DiscreteMeasurable

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

section Scale

variable {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales}

/-- The response unit dominates the unit at length one. -/
private lemma L6b_unit_ge (𝓜 : Set Model) (hS : ScaleHyp 𝓜 lam b B κ q S) (j : ℕ) (hn : 1 ≤ S.n j) :
    S.Q j 1 ≤ S.unit j := by
  have h := (hS.ratio j 1 (S.n j) le_rfl hn).2
  have h1 : (((1 : ℕ) : ℝ) / (S.n j)) ^ b ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ hS.b_pos.le
    rw [Nat.cast_one, div_le_one (by exact_mod_cast hn)]
    exact_mod_cast hn
  have h2 := h.trans h1
  rwa [div_le_one (hS.pos j _ hn)] at h2

private lemma L6b_inUnit_top (𝓜 : Set Model) (hS : ScaleHyp 𝓜 lam b B κ q S) :
    Tendsto (fun j => S.inUnit j) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ hS.low_top
  filter_upwards [hS.n_top.eventually_ge_atTop 1, hS.low_top.eventually_ge_atTop 0] with j hn h0
  have h := L6b_unit_ge 𝓜 hS j hn
  have h1 : (1 : ℝ) ≤ S.n j := by exact_mod_cast hn
  calc S.Q j 1 ≤ S.unit j := h
    _ = 1 * S.unit j := (one_mul _).symm
    _ ≤ S.n j * S.unit j := mul_le_mul_of_nonneg_right h1 (h0.trans h)

/-- Response units at comparable lengths are comparable. -/
private lemma L6b_ratio (𝓜 : Set Model) (hS : ScaleHyp 𝓜 lam b B κ q S) (j m : ℕ) (hn : 1 ≤ S.n j) (hm : 1 ≤ m)
    {s₁ s₂ : ℝ} (h1 : 0 < s₁) (hs1 : s₁ ≤ (m : ℝ) / S.n j) (hs2 : (m : ℝ) / S.n j ≤ s₂) :
    min (s₁ ^ B) (s₁ ^ b) * S.unit j ≤ S.Q j m ∧ S.Q j m ≤ max (s₂ ^ B) (s₂ ^ b) * S.unit j := by
  have hb := hS.b_pos.le
  have hB : 0 ≤ B := hb.trans hS.b_le
  have hu : 0 < S.unit j := hS.pos j _ hn
  have hQ : 0 < S.Q j m := hS.pos j m hm
  set s : ℝ := (m : ℝ) / S.n j with hs
  have hs0 : 0 < s := h1.trans_le hs1
  have key : min (s ^ B) (s ^ b) ≤ S.Q j m / S.unit j ∧
      S.Q j m / S.unit j ≤ max (s ^ B) (s ^ b) := by
    rcases le_total m (S.n j) with h | h
    · obtain ⟨k1, k2⟩ := hS.ratio j m (S.n j) hm h
      exact ⟨(min_le_left _ _).trans k1, le_trans k2 (le_max_right _ _)⟩
    · obtain ⟨k1, k2⟩ := hS.ratio j (S.n j) m hn h
      have hinv : ((S.n j : ℝ) / m) = s⁻¹ := by rw [hs, inv_div]
      rw [hinv, Real.inv_rpow hs0.le] at k1 k2
      have e : S.Q j m / S.unit j = (S.unit j / S.Q j m)⁻¹ := (inv_div _ _).symm
      have hpos : 0 < S.unit j / S.Q j m := div_pos hu hQ
      constructor
      · refine (min_le_right _ _).trans ?_
        rw [e]
        exact (le_inv_comm₀ (Real.rpow_pos_of_pos hs0 _) hpos).2 k2
      · refine le_trans ?_ (le_max_left _ _)
        rw [e]
        exact (inv_le_comm₀ hpos (Real.rpow_pos_of_pos hs0 _)).2 k1
  constructor
  · rw [← le_div_iff₀ hu]
    exact (min_le_min (Real.rpow_le_rpow h1.le hs1 hB) (Real.rpow_le_rpow h1.le hs1 hb)).trans
      key.1
  · rw [← div_le_iff₀ hu]
    exact key.2.trans
      (max_le_max (Real.rpow_le_rpow hs0.le hs2 hB) (Real.rpow_le_rpow hs0.le hs2 hb))

end Scale

section Family

variable {lam : Model} {S : Scales} {φ : ℕ → ℕ} (r : Rep lam S φ)
  (hm : ∀ j, Measurable fun ω => coord lam S j ω)

include hm in
private lemma L6b_aem (j : ℕ) :
    AEMeasurable (fun ω => coord lam S (φ j) ω) (lawLeft lam) := (hm (φ j)).aemeasurable

include hm in
/-- A closed relation that the discrete family satisfies at all large levels holds in the limit. -/
private lemma L6b_closed (T : Set (Coord → ℝ)) (hT : IsClosed T) (hTm : MeasurableSet T)
    (h : ∀ᶠ j in atTop, ∀ᵐ ω ∂lawLeft lam, coord lam S (φ j) ω ∈ T) :
    ∀ᵐ ω ∂r.P, r.Y ω ∈ T := by
  have hd : ∀ᵐ ω ∂r.P, ∀ᶠ j in atTop, r.Yd j ω ∈ T := by
    obtain ⟨J, hJ⟩ := eventually_atTop.1 h
    have : ∀ᵐ ω ∂r.P, ∀ j, J ≤ j → r.Yd j ω ∈ T := by
      refine ae_all_iff.2 fun j => ?_
      by_cases hj : J ≤ j
      · have h1 : ∀ᵐ z ∂(r.P.map (r.Yd j)), z ∈ T := by
          rw [r.law j]
          exact (ae_map_iff (L6b_aem hm j) hTm).2 (hJ j hj)
        exact (ae_of_ae_map (r.meas_d j).aemeasurable h1).mono fun ω hω _ => hω
      · exact Eventually.of_forall fun ω h => absurd h hj
    exact this.mono fun ω hω => eventually_atTop.2 ⟨J, hω⟩
  filter_upwards [hd, r.conv] with ω h1 h2
  exact hT.mem_of_tendsto h2 h1

end Family

private lemma L6b_le_closed (i k : Coord) :
    IsClosed {z : Coord → ℝ | z i ≤ z k} ∧ MeasurableSet {z : Coord → ℝ | z i ≤ z k} :=
  ⟨isClosed_le (continuous_apply i) (continuous_apply k),
    measurableSet_le (measurable_pi_apply i) (measurable_pi_apply k)⟩

private lemma L6b_rise_nonneg (lam : Model) (θ : ℝ) (S : Scales) (j : ℕ) (x y : ℚ) (K k : ℕ) (ω : LineEnv) :
    0 ≤ riseSup lam θ S j x y K k ω :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

private lemma L6b_rise_anti (lam : Model) (θ : ℝ) (S : Scales) (j : ℕ) (x y : ℚ) (K : ℕ) {k k' : ℕ}
    (hk : k ≤ k') (ω : LineEnv) (h0 : 0 ≤ S.inUnit j) :
    riseSup lam θ S j x y K k' ω ≤ riseSup lam θ S j x y K k ω := by
  have hd : S.inUnit j / 2 ^ k' ≤ S.inUnit j / 2 ^ k :=
    div_le_div_of_nonneg_left h0 (by positivity) (pow_le_pow_right₀ one_le_two hk)
  refine (Finset.fold_max_le _).2 ⟨L6b_rise_nonneg _ _ _ _ _ _ _ _ _, fun p hp => ?_⟩
  refine (Finset.le_fold_max _).2 ?_
  split_ifs with h
  · refine Or.inr ⟨p, hp, ?_⟩
    rw [ite_eq_left ⟨h.1, h.2.1, h.2.2.1.trans hd, h.2.2.2.trans hd⟩]
  · exact Or.inl le_rfl

/-- At rational inputs in the box and at mesh `2 ^ -(k+1)`, the increases of both responses are at
most the largest increase at mesh `2 ^ -k`. -/
private lemma L6b_rise_bound (lam : Model) (S : Scales) (j : ℕ) (ω : LineEnv) (x y : ℚ) (hxy : x < y)
    (K k : ℕ) (p p' : ℚ × ℚ) (hD : (2 : ℝ) ^ (k + 1) ≤ S.inUnit j)
    (hp1 : |(p.1 : ℝ)| ≤ K - 1) (hp2 : |(p.2 : ℝ)| ≤ K - 1)
    (hp1' : |(p'.1 : ℝ)| ≤ K - 1) (hp2' : |(p'.2 : ℝ)| ≤ K - 1) (hle : p ≤ p')
    (hd1 : (p'.1 : ℝ) - p.1 ≤ (1 / 2) ^ (k + 1)) (hd2 : (p'.2 : ℝ) - p.2 ≤ (1 / 2) ^ (k + 1))
    (s : Bool) :
    coord lam S j ω (vc x y p'.1 p'.2 s) - coord lam S j ω (vc x y p.1 p.2 s)
      ≤ coord lam S j ω (rc x y K k) := by
  have h2 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ one_le_two
  have hD1 : 1 ≤ S.inUnit j := h2.trans hD
  have hD0 : 0 ≤ S.inUnit j := zero_le_one.trans hD1
  set D := S.inUnit j with hDdef
  have hmem : ∀ a : ℚ, |(a : ℝ)| ≤ K - 1 →
      ⌊D * a⌋ ∈ Finset.Icc (-⌊(K : ℝ) * D⌋) ⌊(K : ℝ) * D⌋ := by
    intro a ha
    obtain ⟨a1, a2⟩ := abs_le.1 ha
    have u1 : D * a ≤ D * (K - 1) := mul_le_mul_of_nonneg_left a2 hD0
    have u2 : D * (-(K - 1)) ≤ D * a := mul_le_mul_of_nonneg_left a1 hD0
    have hf := Int.lt_floor_add_one ((K : ℝ) * D)
    refine Finset.mem_Icc.2 ⟨Int.le_floor.2 ?_, Int.floor_le_floor (by nlinarith)⟩
    push_cast
    nlinarith
  have hfl : ∀ a a' : ℚ, (a' : ℝ) - a ≤ (1 / 2) ^ (k + 1) →
      ((⌊D * a'⌋ - ⌊D * a⌋ : ℤ) : ℝ) ≤ D / 2 ^ k := by
    intro a a' h
    have f1 := Int.floor_le (D * a')
    have f2 := Int.lt_floor_add_one (D * a)
    have m := mul_le_mul_of_nonneg_left h hD0
    have e : D * (1 / 2) ^ (k + 1) = D / 2 ^ (k + 1) := by
      rw [div_pow, one_pow, mul_one_div]
    have g : (1 : ℝ) ≤ D / 2 ^ (k + 1) := (one_le_div (by positivity)).2 hD
    have e2 : D / 2 ^ k = D / 2 ^ (k + 1) + D / 2 ^ (k + 1) := by
      rw [pow_succ]; ring
    push_cast
    nlinarith
  have hmono : ∀ a a' : ℚ, a ≤ a' → ⌊D * a⌋ ≤ ⌊D * a'⌋ := fun a a' h =>
    Int.floor_le_floor (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hD0)
  have hco : ∀ a c : ℚ, coord lam S j ω (vc x y a c s)
      = pick s (discAt lam (S.θ j) S j x y ⌊D * a⌋ ⌊D * c⌋ ω) := by
    intro a c
    simp only [coord, vc, ite_eq_left hxy, hDdef]
  have hrc : coord lam S j ω (rc x y K k) = riseSup lam (S.θ j) S j x y K k ω := by
    simp only [coord, rc, ite_eq_left hxy]
  rw [hco, hco, hrc]
  refine (Finset.le_fold_max _).2
    (Or.inr ⟨((⌊D * p.1⌋, ⌊D * p.2⌋), (⌊D * p'.1⌋, ⌊D * p'.2⌋)), ?_, ?_⟩)
  · simp only [Finset.mem_product]
    exact ⟨⟨hmem _ hp1, hmem _ hp2⟩, hmem _ hp1', hmem _ hp2'⟩
  · rw [ite_eq_left ⟨hmono _ _ hle.1, hmono _ _ hle.2, hfl _ _ hd1, hfl _ _ hd2⟩]
    cases s
    · exact le_max_left _ _
    · exact le_max_right _ _

private lemma L6b_small {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Tendsto (fun γ : ℝ => γ ^ b * (t + Real.log (2 / γ))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun γ : ℝ => γ ^ b) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto
    rw [Real.zero_rpow hb.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := tendsto_log_mul_rpow_nhdsGT_zero hb
  have h3 := (h1.mul_const (t + Real.log 2)).sub h2
  rw [zero_mul, sub_zero] at h3
  refine h3.congr' (eventually_nhdsWithin_of_forall fun γ (hγ : 0 < γ) => ?_)
  dsimp only
  rw [Real.log_div two_ne_zero hγ.ne']
  ring

/-- The largest increase at a fine mesh is small with high probability, at all large levels. -/
private lemma L6b_prob (𝓜 : Set Model) (hshift : LineShiftStmt 𝓜) (hinc : IncreaseStmt 𝓜) {lam : Model} {b B κ : ℝ}
    {q : ℝ → ℝ} {S : Scales} (hS : ScaleHyp 𝓜 lam b B κ q S) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (x y : ℚ) (hxy : x < y) (K : ℕ) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ k : ℕ, ∀ᶠ j in atTop,
      lawLeft lam {ω | ε < coord lam S (φ j) ω (rc x y K k)} ≤ ENNReal.ofReal η := by
  set l : ℝ := (y : ℝ) - x with hl
  have hl0 : 0 < l := sub_pos.2 (by exact_mod_cast hxy)
  set r₁ := min ((l / 2) ^ B) ((l / 2) ^ b) with hr₁
  set R := max ((2 * l) ^ B) ((2 * l) ^ b) with hR
  have hr0 : 0 < r₁ := lt_min (Real.rpow_pos_of_pos (half_pos hl0) _)
    (Real.rpow_pos_of_pos (half_pos hl0) _)
  have hR0 : 0 < R := lt_max_of_lt_left (Real.rpow_pos_of_pos (by linarith) _)
  set c₀ := l / 2 * r₁ with hc₀
  have hc0 : 0 < c₀ := mul_pos (half_pos hl0) hr0
  obtain ⟨C, hC, hinc⟩ := hinc lam b B ⟨hS.lam_mem, hS.b_pos, hS.b_le, hS.B_lt⟩
  obtain ⟨CL, hCL, hinc⟩ := hinc (max 1 (K / c₀)) (le_max_left _ _)
  set t := max 1 (Real.log (C / η)) with ht
  have htail : C * Real.exp (-t) ≤ η := by
    have h1 : Real.exp (-t) ≤ η / C := by
      have : Real.exp (-t) ≤ Real.exp (-Real.log (C / η)) :=
        Real.exp_le_exp.2 (neg_le_neg (le_max_right _ _))
      rwa [Real.exp_neg (Real.log (C / η)), Real.exp_log (div_pos hC hη), inv_div] at this
    calc C * Real.exp (-t) ≤ C * (η / C) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = η := mul_div_cancel₀ _ hC.ne'
  obtain ⟨γ, ⟨hγsmall, hγ4⟩, hγ0⟩ :
      ∃ γ : ℝ, (γ ^ b * (t + Real.log (2 / γ)) < ε / (2 * (CL * R)) ∧ γ < 1 / 4) ∧ 0 < γ := by
    have h1 := (L6b_small hS.b_pos t).eventually_lt_const
      (show (0 : ℝ) < ε / (2 * (CL * R)) by positivity)
    have h2 : ∀ᶠ γ : ℝ in 𝓝[>] 0, γ < 1 / 4 :=
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4)).filter_mono nhdsWithin_le_nhds
    exact ((h1.and h2).and (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  obtain ⟨Q0, m0, hinc⟩ := hinc γ hγ0 hγ4
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 / 2 : ℝ) ^ k < ε * (γ * c₀) / (2 * (CL * R)) :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  refine ⟨k, ?_⟩
  have hm := L5a_holds 𝓜 hshift lam S hS.lam_mem
  have hφt := hφ.tendsto_atTop
  have hnt : Tendsto (fun j => (S.n (φ j) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hS.n_top.comp hφt)
  filter_upwards [(hS.n_top.comp hφt).eventually_ge_atTop 1,
    hnt.eventually_ge_atTop (2 / l), hnt.eventually_ge_atTop (2 * m0 / l),
    (hS.low_top.comp hφt).eventually_ge_atTop (max Q0 0)] with j hn hnl hnm hQ
  simp only [Function.comp] at hn hQ
  set J := φ j with hJ
  set u : ℤ := ⌊(S.n J : ℚ) * x⌋ with hu
  set m' : ℤ := ⌊(S.n J : ℚ) * y⌋ - u with hm'
  have hnl' : 2 ≤ (S.n J : ℝ) * l := by
    rw [div_le_iff₀ hl0] at hnl; linarith
  have hnm' : 2 * (m0 : ℝ) ≤ (S.n J : ℝ) * l := by
    rw [div_le_iff₀ hl0] at hnm; linarith
  have hfl : ∀ z : ℚ, ((S.n J : ℝ) * z - 1 < (⌊(S.n J : ℚ) * z⌋ : ℝ)) ∧
      ((⌊(S.n J : ℚ) * z⌋ : ℝ) ≤ (S.n J : ℝ) * z) := by
    intro z
    have h1 := Int.sub_one_lt_floor ((S.n J : ℚ) * z)
    have h2 := Int.floor_le ((S.n J : ℚ) * z)
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hm1 : (S.n J : ℝ) * l - 1 < (m' : ℝ) ∧ (m' : ℝ) < (S.n J : ℝ) * l + 1 := by
    have a := hfl x
    have c := hfl y
    have e : (S.n J : ℝ) * l = (S.n J : ℝ) * y - (S.n J : ℝ) * x := by rw [hl]; ring
    rw [hm', hu]
    push_cast
    exact ⟨by linarith [a.2, c.1], by linarith [a.1, c.2]⟩
  have hm'pos : 0 < m' := by
    have : (0 : ℝ) < m' := by linarith [hm1.1]
    exact_mod_cast this
  set m := m'.toNat with hm
  have hmm : (m : ℝ) = (m' : ℝ) := by
    have : ((m : ℕ) : ℤ) = m' := Int.toNat_of_nonneg hm'pos.le
    exact_mod_cast this
  have hmlow : (S.n J : ℝ) * l / 2 ≤ m := by rw [hmm]; linarith [hm1.1]
  have hmup : (m : ℝ) ≤ 2 * ((S.n J : ℝ) * l) := by rw [hmm]; linarith [hm1.2]
  have hm_1 : 1 ≤ m := by omega
  have hm_0 : m0 ≤ m := by
    have : (m0 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hnpos : (0 : ℝ) < S.n J := by exact_mod_cast hn
  obtain ⟨hQlow, hQup⟩ := L6b_ratio 𝓜 hS J m hn hm_1 (half_pos hl0)
    (show l / 2 ≤ (m : ℝ) / S.n J by rw [le_div_iff₀ hnpos]; linarith)
    (show (m : ℝ) / S.n J ≤ 2 * l by rw [div_le_iff₀ hnpos]; linarith)
  rw [← hr₁] at hQlow
  rw [← hR] at hQup
  have hunit : 0 < S.unit J := hS.pos J _ hn
  have hQm : 0 < S.Q J m := hS.pos J m hm_1
  have hD : 0 < S.inUnit J := mul_pos hnpos hunit
  have hbig : c₀ * S.inUnit J ≤ bigD (S.Q J) m := by
    have h1 : (S.n J : ℝ) * l / 2 ≤ (m : ℝ) + 1 := by linarith
    have := mul_le_mul h1 hQlow (mul_nonneg hr0.le hunit.le) (by positivity)
    unfold bigD Scales.inUnit
    rw [hc₀]
    linarith
  have hscales : ScalesUpTo lam b B (S.Q J) m :=
    ⟨fun i hi _ => hS.pos J i hi, fun i i' hi hii _ => hS.ratio J i i' hi hii,
      fun i hi _ θ => hS.moment J i hi θ⟩
  set θ' := S.θ J + u * lam.rho with hθ'
  have hmain := hinc m (S.Q J) hscales ((le_max_left _ _).trans hQ) m hm_0 hm_1 le_rfl θ' t
    (le_max_left _ _)
  refine le_trans ?_ (hmain.trans (ENNReal.ofReal_le_ofReal htail))
  obtain ⟨_, hmp, hsh⟩ := hshift lam hS.lam_mem
  refine le_trans (measure_mono ?_) ((Measure.le_map_apply (hmp u).measurable.aemeasurable _).trans
    (le_of_eq (by rw [(hmp u).map_eq])))
  intro ω hω
  simp only [Set.mem_ofPred_eq, coord, rc, ite_eq_left hxy] at hω
  obtain h | ⟨p, hp, h⟩ := (Finset.lt_fold_max _).1 hω
  · exact absurd h (not_lt.2 hε.le)
  split_ifs at h with hc
  swap
  · exact absurd h (not_lt.2 hε.le)
  obtain ⟨c1, c2, c3, c4⟩ := hc
  simp only [Finset.mem_product, Finset.mem_Icc] at hp
  obtain ⟨⟨h11, h12⟩, h21, h22⟩ := hp
  have hbox : ∀ v : ℤ, -⌊(K : ℝ) * S.inUnit J⌋ ≤ v ∧ v ≤ ⌊(K : ℝ) * S.inUnit J⌋ →
      |(v : ℝ)| ≤ max 1 (K / c₀) * bigD (S.Q J) m := by
    intro v hv
    have f := Int.floor_le ((K : ℝ) * S.inUnit J)
    have v1 : (v : ℝ) ≤ (⌊(K : ℝ) * S.inUnit J⌋ : ℝ) := by exact_mod_cast hv.2
    have v2 : -(⌊(K : ℝ) * S.inUnit J⌋ : ℝ) ≤ v := by exact_mod_cast hv.1
    have hv' : |(v : ℝ)| ≤ K * S.inUnit J := abs_le.2 ⟨by linarith, by linarith⟩
    have e : (K : ℝ) * S.inUnit J = K / c₀ * (c₀ * S.inUnit J) := by
      field_simp
    exact hv'.trans (e.le.trans (mul_le_mul (le_max_right _ _) hbig (by positivity)
      (le_trans zero_le_one (le_max_left _ _))))
  show ∃ a c a' c' : ℤ, _
  refine ⟨p.1.1, p.1.2, p.2.1, p.2.2, hbox _ h11, hbox _ h12, hbox _ h21, hbox _ h22, c1, c2, ?_⟩
  have hresp : ∀ a c : ℤ, resp lam (S.θ J) ω u m a c = resp lam θ' (trans u ω) 0 m a c :=
    fun a c => hsh _ _ _ _ _ _
  have hdisc : ∀ a c : ℤ, discAt lam (S.θ J) S J x y a c ω
      = ((resp lam θ' (trans u ω) 0 m a c).1 / S.unit J,
        (resp lam θ' (trans u ω) 0 m a c).2 / S.unit J) := by
    intro a c
    rw [← hresp]
    rfl
  simp only [hdisc, div_sub_div_same] at h
  have hbD : 0 < bigD (S.Q J) m := lt_of_lt_of_le (mul_pos hc0 hD) hbig
  have hfrac : max ((p.2.1 : ℝ) - p.1.1) ((p.2.2 : ℝ) - p.1.2) / (γ * bigD (S.Q J) m)
      ≤ (1 / 2) ^ k / (γ * c₀) := by
    have h1 : max ((p.2.1 : ℝ) - p.1.1) ((p.2.2 : ℝ) - p.1.2) ≤ S.inUnit J / 2 ^ k := by
      refine max_le ?_ ?_
      · exact_mod_cast c3
      · exact_mod_cast c4
    rw [div_le_div_iff₀ (mul_pos hγ0 hbD) (mul_pos hγ0 hc0)]
    have e : (1 / 2 : ℝ) ^ k * (γ * bigD (S.Q J) m)
        = γ * bigD (S.Q J) m / 2 ^ k := by
      rw [div_pow, one_pow]; ring
    rw [e]
    calc max ((p.2.1 : ℝ) - p.1.1) ((p.2.2 : ℝ) - p.1.2) * (γ * c₀)
        ≤ S.inUnit J / 2 ^ k * (γ * c₀) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = γ * (c₀ * S.inUnit J) / 2 ^ k := by ring
      _ ≤ γ * bigD (S.Q J) m / 2 ^ k :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbig hγ0.le) (by positivity)
  have hsum : CL * (max ((p.2.1 : ℝ) - p.1.1) ((p.2.2 : ℝ) - p.1.2) / (γ * bigD (S.Q J) m)
      + γ ^ b * (t + Real.log (2 / γ))) * S.Q J m ≤ ε * S.unit J := by
    have h1 : (1 / 2 : ℝ) ^ k / (γ * c₀) ≤ ε / (2 * (CL * R)) := by
      rw [div_le_iff₀ (mul_pos hγ0 hc0)]
      exact hk.le.trans (by rw [div_mul_eq_mul_div])
    have h2 : max ((p.2.1 : ℝ) - p.1.1) ((p.2.2 : ℝ) - p.1.2) / (γ * bigD (S.Q J) m)
        + γ ^ b * (t + Real.log (2 / γ)) ≤ ε / (CL * R) := by
      have e : ε / (CL * R) = ε / (2 * (CL * R)) + ε / (2 * (CL * R)) := by
        field_simp; ring
      rw [e]
      exact add_le_add (hfrac.trans h1) hγsmall.le
    calc _ ≤ CL * (ε / (CL * R)) * S.Q J m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCL.le) hQm.le
      _ = ε / R * S.Q J m := by field_simp
      _ ≤ ε / R * (R * S.unit J) := mul_le_mul_of_nonneg_left hQup (by positivity)
      _ = ε * S.unit J := by field_simp
  refine lt_of_le_of_lt hsum ?_
  rcases lt_max_iff.1 h with h | h
  · exact lt_max_of_lt_left ((lt_div_iff₀ hunit).1 h)
  · exact lt_max_of_lt_right ((lt_div_iff₀ hunit).1 h)

theorem L6b_holds (𝓜 : Set Model) : L6b 𝓜 := by
  intro hsolve hshift hinc lam b B κ q S hS φ hφ r x y hxy
  have hφt := hφ.tendsto_atTop
  have hm := L5a_holds 𝓜 hshift lam S hS.lam_mem
  have hDt : Tendsto (fun j => S.inUnit (φ j)) atTop atTop := (L6b_inUnit_top 𝓜 hS).comp hφt
  have hD0 : ∀ᶠ j in atTop, 0 ≤ S.inUnit (φ j) := hDt.eventually_ge_atTop 0
  have hn1 : ∀ᶠ j in atTop, 1 ≤ S.n (φ j) := (hS.n_top.comp hφt).eventually_ge_atTop 1
  have hco : ∀ (j : ℕ) (ω : LineEnv) (a c : ℚ) (s : Bool), coord lam S j ω (vc x y a c s)
      = pick s (discAt lam (S.θ j) S j x y ⌊S.inUnit j * a⌋ ⌊S.inUnit j * c⌋ ω) := by
    intro j ω a c s
    simp only [coord, vc, ite_eq_left hxy]
  have hrc : ∀ (j : ℕ) (ω : LineEnv) (K k : ℕ), coord lam S j ω (rc x y K k)
      = riseSup lam (S.θ j) S j x y K k ω := by
    intro j ω K k
    simp only [coord, rc, ite_eq_left hxy]
  -- monotonicity in the opposite input
  have antiL : ∀ᵐ ω ∂r.P, ∀ a c c' : ℚ, c ≤ c' →
      r.Y ω (vc x y a c' false) ≤ r.Y ω (vc x y a c false) := by
    simp only [ae_all_iff]
    intro a c c' hcc
    refine L6b_closed r hm _ (L6b_le_closed _ _).1 (L6b_le_closed _ _).2 ?_
    filter_upwards [hD0, hn1] with j hj hn
    filter_upwards [hsolve lam hS.lam_mem] with ω hω
    have hf : ⌊S.inUnit (φ j) * c⌋ ≤ ⌊S.inUnit (φ j) * c'⌋ :=
      Int.floor_le_floor (mul_le_mul_of_nonneg_left (by exact_mod_cast hcc) hj)
    simp only [hco, pick, Bool.false_eq_true, ite_false, discAt]
    exact div_le_div_of_nonneg_right ((hω _ _ _).2.1 _ hf) (hS.pos _ _ hn).le
  have antiR : ∀ᵐ ω ∂r.P, ∀ c a a' : ℚ, a ≤ a' →
      r.Y ω (vc x y a' c true) ≤ r.Y ω (vc x y a c true) := by
    simp only [ae_all_iff]
    intro c a a' haa
    refine L6b_closed r hm _ (L6b_le_closed _ _).1 (L6b_le_closed _ _).2 ?_
    filter_upwards [hD0, hn1] with j hj hn
    filter_upwards [hsolve lam hS.lam_mem] with ω hω
    have hf : ⌊S.inUnit (φ j) * a⌋ ≤ ⌊S.inUnit (φ j) * a'⌋ :=
      Int.floor_le_floor (mul_le_mul_of_nonneg_left (by exact_mod_cast haa) hj)
    simp only [hco, pick, ite_true, discAt]
    exact div_le_div_of_nonneg_right ((hω _ _ _).2.2.1 _ hf) (hS.pos _ _ hn).le
  -- the largest increases: nonnegative, decreasing in the mesh, and bounding the increases
  have nonneg : ∀ᵐ ω ∂r.P, ∀ K k : ℕ, 0 ≤ r.Y ω (rc x y K k) := by
    simp only [ae_all_iff]
    intro K k
    refine L6b_closed r hm {z | 0 ≤ z (rc x y K k)}
      (isClosed_le continuous_const (continuous_apply _))
      (measurableSet_le measurable_const (measurable_pi_apply _))
      (Eventually.of_forall fun j => Eventually.of_forall fun ω => ?_)
    simp only [Set.mem_ofPred_eq, hrc]
    exact L6b_rise_nonneg _ _ _ _ _ _ _ _ _
  have anti : ∀ᵐ ω ∂r.P, ∀ K k k' : ℕ, k ≤ k' →
      r.Y ω (rc x y K k') ≤ r.Y ω (rc x y K k) := by
    simp only [ae_all_iff]
    intro K k k' hk
    refine L6b_closed r hm _ (L6b_le_closed _ _).1 (L6b_le_closed _ _).2 ?_
    filter_upwards [hD0] with j hj
    refine Eventually.of_forall fun ω => ?_
    simp only [hrc]
    exact L6b_rise_anti _ _ _ _ _ _ _ hk _ hj
  have bound : ∀ᵐ ω ∂r.P, ∀ (K k : ℕ) (p p' : ℚ × ℚ), |(p.1 : ℝ)| ≤ K - 1 →
      |(p.2 : ℝ)| ≤ K - 1 → |(p'.1 : ℝ)| ≤ K - 1 → |(p'.2 : ℝ)| ≤ K - 1 → p ≤ p' →
      (p'.1 : ℝ) - p.1 ≤ (1 / 2) ^ (k + 1) → (p'.2 : ℝ) - p.2 ≤ (1 / 2) ^ (k + 1) → ∀ s : Bool,
      r.Y ω (vc x y p'.1 p'.2 s) - r.Y ω (vc x y p.1 p.2 s) ≤ r.Y ω (rc x y K k) := by
    simp only [ae_all_iff]
    intro K k p p' h1 h2 h3 h4 h5 h6 h7 s
    refine L6b_closed r hm
      {z | z (vc x y p'.1 p'.2 s) - z (vc x y p.1 p.2 s) ≤ z (rc x y K k)}
      (isClosed_le (by fun_prop) (continuous_apply _))
      (measurableSet_le (by fun_prop) (measurable_pi_apply _)) ?_
    filter_upwards [hDt.eventually_ge_atTop (2 ^ (k + 1))] with j hj
    exact Eventually.of_forall fun ω =>
      L6b_rise_bound lam S (φ j) ω x y hxy K k p p' hj h1 h2 h3 h4 h5 h6 h7 s
  -- the largest increases tend to zero
  have small : ∀ᵐ ω ∂r.P, ∀ K n : ℕ, ∃ k : ℕ, r.Y ω (rc x y K k) ≤ 1 / (n + 1) := by
    simp only [ae_all_iff]
    intro K n
    set ε : ℝ := 1 / (n + 1) with hε
    have hε0 : 0 < ε := by positivity
    have hzero : r.P {ω | ∀ k : ℕ, ε < r.Y ω (rc x y K k)} = 0 := by
      refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_)
      rw [zero_add]
      obtain ⟨k, hk⟩ := L6b_prob 𝓜 hshift hinc hS hφ x y hxy K ε η hε0 (by exact_mod_cast hη)
      rw [ENNReal.ofReal_coe_nnreal] at hk
      obtain ⟨J, hJ⟩ := eventually_atTop.1 hk
      set A : ℕ → Set r.Ω := fun j => {ω | ε < r.Yd j ω (rc x y K k)} with hA
      have hAle : ∀ j, J ≤ j → r.P (A j) ≤ η := by
        intro j hj
        have hs : MeasurableSet {z : Coord → ℝ | ε < z (rc x y K k)} :=
          measurableSet_lt measurable_const (measurable_pi_apply _)
        have e : r.P (A j) = lawLeft lam {ω | ε < coord lam S (φ j) ω (rc x y K k)} := by
          have h1 := Measure.map_apply (μ := r.P) (r.meas_d j) hs
          rw [r.law j, Measure.map_apply_of_aemeasurable (L6b_aem hm j) hs] at h1
          exact h1.symm
        rw [e]
        exact hJ j hj
      have hsub : ∀ᵐ ω ∂r.P, (∀ k : ℕ, ε < r.Y ω (rc x y K k)) → ω ∈ ⋃ N, ⋂ j ≥ N, A j := by
        filter_upwards [r.conv] with ω hω h
        have := (tendsto_pi_nhds.1 hω (rc x y K k)).eventually_const_lt (h k)
        obtain ⟨N, hN⟩ := eventually_atTop.1 this
        exact Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 hN⟩
      refine (measure_mono_ae hsub).trans ?_
      have hmono : Monotone fun N => ⋂ j ≥ N, A j := fun N N' h =>
        Set.subset_iInter₂ fun j hj => Set.biInter_subset_of_mem (le_trans h hj)
      rw [hmono.measure_iUnion]
      refine iSup_le fun N => ?_
      exact (measure_mono (Set.biInter_subset_of_mem (le_max_left N J))).trans
        (hAle _ (le_max_right N J))
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with ω hω
    simpa only [Set.mem_ofPred_eq, not_forall, not_lt] using hω
  filter_upwards [antiL, antiR, nonneg, anti, bound, small] with ω hL hR h0 ha hb hs
  have lim : ∀ K : ℕ, Tendsto (fun k => r.Y ω (rc x y K k)) atTop (𝓝 0) := by
    intro K
    refine Metric.tendsto_atTop.2 fun e he => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
    obtain ⟨k, hk⟩ := hs K n
    refine ⟨k, fun k' hk' => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 K k')]
    exact lt_of_le_of_lt ((ha K k k' hk').trans hk) hn
  have rise : ∀ s : Bool, SmallRise (fun a c => r.Y ω (vc x y a c s)) := by
    intro s M e he
    obtain ⟨K, hK⟩ := exists_nat_ge (M + 1)
    obtain ⟨k, hk⟩ := ((lim K).eventually_le_const he).exists
    refine ⟨(1 / 2) ^ (k + 1), by positivity, fun p p' h1 h2 h3 h4 h5 h6 h7 => ?_⟩
    have g : M ≤ (K : ℝ) - 1 := by linarith
    exact (hb K k p p' (h1.trans g) (h2.trans g) (h3.trans g) (h4.trans g) h5 h6 h7 s).trans hk
  exact ⟨rise false, rise true, fun a c c' h => hL a c c' h, fun c a a' h => hR c a a' h, lim⟩

end ArwHyper

#print axioms ArwHyper.L6b_holds
