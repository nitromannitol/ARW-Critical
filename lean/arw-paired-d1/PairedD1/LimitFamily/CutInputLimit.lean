/-
Lines 942-948: the discrete cut input converges to the first crossing of the
limiting functions. Above: at a rational where `H + J` is positive the discrete inequality holds,
so the least discrete input is below it. Below: a limit point of the discrete inputs satisfies
`H + J >= 0`, and the two levels of `H + J` agree.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.LimitFamily.CutCommon

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper.L10c1aAux

open ArwHyper.CutCommon

/-! ### The rises on coordinates -/

/-- What the coordinate `rc` bounds, for the left response and the first input. -/
def riseSet (S : Scales) (j : ℕ) (x y : ℚ) (K k : ℕ) : Set (Coord → ℝ) :=
  {z | ∀ t t' c : ℤ, |(t : ℝ)| ≤ K * S.inUnit j → |(t' : ℝ)| ≤ K * S.inUnit j →
    |(c : ℝ)| ≤ K * S.inUnit j → t ≤ t' → ((t' - t : ℤ) : ℝ) ≤ S.inUnit j / 2 ^ k →
    z (vc x y (ratIn (S.inUnit j) t') (ratIn (S.inUnit j) c) false)
      - z (vc x y (ratIn (S.inUnit j) t) (ratIn (S.inUnit j) c) false) ≤ z (rc x y K k)}

theorem measurableSet_riseSet (S : Scales) (j : ℕ) (x y : ℚ) (K k : ℕ) :
    MeasurableSet (riseSet S j x y K k) := by
  unfold riseSet
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun t => MeasurableSet.iInter fun t' => MeasurableSet.iInter fun c =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (by fun_prop) (measurable_pi_apply _)

theorem coord_mem_riseSet (lam : Model) (S : Scales) (j : ℕ) (x y : ℚ) (hxy : x < y)
    (hD : 0 < S.inUnit j) (K k : ℕ) (ω : LineEnv) : coord lam S j ω ∈ riseSet S j x y K k := by
  intro t t' c ht ht' hc htt hd
  have hrc : coord lam S j ω (rc x y K k) = riseSup lam (S.θ j) S j x y K k ω := by
    simp only [coord, rc, ite_eq_left hxy]
  have hmem : ∀ i : ℤ, |(i : ℝ)| ≤ K * S.inUnit j →
      i ∈ Finset.Icc (-⌊(K : ℝ) * S.inUnit j⌋) ⌊(K : ℝ) * S.inUnit j⌋ := by
    intro i hi
    rw [abs_le] at hi
    refine Finset.mem_Icc.2 ⟨?_, Int.le_floor.2 hi.2⟩
    have : -i ≤ ⌊(K : ℝ) * S.inUnit j⌋ := Int.le_floor.2 (by push_cast; linarith [hi.1])
    omega
  rw [hrc, coord_vc j x y hxy hD, coord_vc j x y hxy hD]
  unfold riseSup
  refine (Finset.le_fold_max _).2 (Or.inr ⟨((t, c), (t', c)), ?_, ?_⟩)
  · exact Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨hmem t ht, hmem c hc⟩,
      Finset.mem_product.2 ⟨hmem t' ht', hmem c hc⟩⟩
  · have h0 : (((c - c : ℤ)) : ℝ) ≤ S.inUnit j / 2 ^ k := by
      rw [sub_self, Int.cast_zero]
      positivity
    rw [ite_eq_left ⟨htt, le_rfl, hd, h0⟩]
    exact le_max_left _ _

variable {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales} {φ : ℕ → ℕ} (r : Rep lam S φ)

/-! ### Above -/

/-- Continuity of a pair at a point gives convergence of its first part along dyadic shifts. -/
theorem tendsto_shift (f g : ℝ → ℝ → ℝ) (v γ : ℝ)
    (h : ContinuousAt (fun p : ℝ × ℝ => (f p.1 p.2, g p.1 p.2)) (v, γ)) :
    Tendsto (fun m : ℕ => |f (v + (1 / 2) ^ m) γ - f v γ|) atTop (𝓝 0) := by
  have hv : Tendsto (fun m : ℕ => (v + (1 / 2) ^ m, γ)) atTop (𝓝 (v, γ)) := by
    refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have h1 : Tendsto (fun m : ℕ => f (v + (1 / 2) ^ m) γ) atTop (𝓝 (f v γ)) :=
    h.fst.tendsto.comp hv
  have h2 := (h1.sub_const (f v γ)).abs
  rwa [sub_self, abs_zero] at h2

/-- One environment at one level: if the cut identity and the rise bound hold and `H + J` is
positive with a margin at a rational, then the discrete cut input is below that rational. -/
theorem le_of_cut (S : Scales) (j : ℕ) (x w y : ℚ) (a c : ℤ) (z : Coord → ℝ) (K k : ℕ)
    (v v' : ℚ) (γ M τ δ G F F' : ℝ) (_hn : (0 : ℝ) < S.n j) (hU : 0 < S.unit j)
    (hD : 0 < S.inUnit j) (hτ : 0 < τ) (hM : 0 ≤ M)
    (hcut : z ∈ cutSet S j x w y a c) (hrise : z ∈ riseSet S j w y K k)
    (hH : ∀ g : ℤ, z (vc x w (ratIn (S.inUnit j) a) (ratIn (S.inUnit j) ⌊S.inUnit j * v⌋) true)
      = (g : ℝ) / S.unit j → |(g : ℝ) / S.unit j - G| ≤ τ / 4)
    (hG : |G| ≤ M) (hT : τ < G + F)
    (hJ : |z (vc w y (ratIn (S.inUnit j) ⌊S.inUnit j * v'⌋) (ratIn (S.inUnit j) c) false) - F'|
      ≤ τ / 4)
    (hFF : |F' - F| ≤ τ / 4) (hrk : z (rc w y K k) ≤ τ / 4)
    (hv' : (v' : ℝ) = v + δ) (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδk : 2 * δ ≤ 1 / 2 ^ k)
    (hroom : 1 + (M + τ) * S.unit j ≤ S.inUnit j * δ)
    (hK : |(v : ℝ)| + |γ| + 2 ≤ K) (hc : |(c : ℝ)| ≤ (|γ| + 1) * S.inUnit j) :
    z (cc x w y (ratIn (S.inUnit j) a) (ratIn (S.inUnit j) c) false) ≤ v := by
  obtain ⟨hex, s, h, es, -, -, -, hmin⟩ := hcut
  obtain ⟨g, hg⟩ := hex ⌊S.inUnit j * v⌋
  have hH' := hH g hg
  set D : ℝ := S.inUnit j with hDdef
  set U : ℝ := S.unit j with hUdef
  have hgb : |(g : ℝ)| ≤ (M + τ) * U := by
    have h2 : |(g : ℝ) / U| ≤ M + τ := by
      have := abs_sub_abs_le_abs_sub ((g : ℝ) / U) G
      linarith
    rwa [abs_div, abs_of_pos hU, div_le_iff₀ hU] at h2
  set t : ℤ := ⌊D * (v : ℝ)⌋ - g with ht
  set t' : ℤ := ⌊D * (v' : ℝ)⌋ with ht'
  have htr : (t : ℝ) = (⌊D * (v : ℝ)⌋ : ℝ) - g := by
    rw [ht]
    push_cast
    rfl
  have f1 := Int.floor_le (D * (v : ℝ))
  have f2 := Int.sub_one_lt_floor (D * (v : ℝ))
  have f3 : (t' : ℝ) ≤ D * (v' : ℝ) := Int.floor_le _
  have f4 : D * (v' : ℝ) - 1 < (t' : ℝ) := Int.sub_one_lt_floor _
  have hg1 := (abs_le.1 hgb).1
  have hg2 := (abs_le.1 hgb).2
  have hv'D : D * (v' : ℝ) = D * v + D * δ := by rw [hv']; ring
  have hgU : 0 ≤ (M + τ) * U := mul_nonneg (by linarith) hU.le
  have htt : t ≤ t' := by
    have : (t : ℝ) ≤ t' := by linarith
    exact_mod_cast this
  have hdist : ((t' - t : ℤ) : ℝ) ≤ D / 2 ^ k := by
    have h2 := mul_le_mul_of_nonneg_left hδk hD.le
    rw [mul_one_div] at h2
    push_cast
    linarith
  have hDv1 := mul_le_mul_of_nonneg_left (neg_abs_le (v : ℝ)) hD.le
  have hDv2 := mul_le_mul_of_nonneg_left (le_abs_self (v : ℝ)) hD.le
  have hDδ := mul_le_mul_of_nonneg_left hδ1 hD.le
  have hDK := mul_le_mul_of_nonneg_left hK hD.le
  have hDγ : 0 ≤ D * |γ| := mul_nonneg hD.le (abs_nonneg _)
  have htbox : |(t : ℝ)| ≤ K * D := by
    rw [abs_le]
    constructor <;> linarith
  have ht'box : |(t' : ℝ)| ≤ K * D := by
    rw [abs_le]
    constructor <;> linarith
  have hcbox : |(c : ℝ)| ≤ K * D := by
    refine hc.trans ?_
    rw [mul_comm (K : ℝ)]
    have := mul_nonneg hD.le (abs_nonneg (v : ℝ))
    linarith
  have hr := hrise t t' c htbox ht'box hcbox htt hdist
  rw [← hDdef] at hr
  have hHJ : 0 ≤ (g : ℝ) / U + z (vc w y (ratIn D t) (ratIn D c) false) := by
    have hr' : z (vc w y (ratIn D t') (ratIn D c) false)
        - z (vc w y (ratIn D t) (ratIn D c) false) ≤ z (rc w y K k) := hr
    linarith [(abs_le.1 hH').1, (abs_le.1 hJ).1, (abs_le.1 hFF).1]
  have hsv := hmin ⌊D * (v : ℝ)⌋ g hg hHJ
  rw [es, div_le_iff₀ hD, mul_comm]
  exact le_trans (by exact_mod_cast hsv) f1

/-- At a rational where `H + J` exceeds a positive margin, the discrete cut input is below that
rational, up to a small probability. -/
theorem upper_at (𝓜 : Set Model) (lineCut : LineCutStmt 𝓜) (lineShift : LineShiftStmt 𝓜) (rises : RisesStmt 𝓜)
    (points : PointsStmt 𝓜) (hS : ScaleHyp 𝓜 lam b B κ q S) (hφ : StrictMono φ) (x w y : ℚ)
    (hxw : x < w) (hwy : w < y) (α γ : ℝ) (a c : ℕ → ℤ)
    (ha : Tendsto (fun j => (a j : ℝ) / S.inUnit (φ j)) atTop (𝓝 α))
    (hc : Tendsto (fun j => (c j : ℝ) / S.inUnit (φ j)) atTop (𝓝 γ))
    (v : ℚ) (τ : ℝ) (hτ : 0 < τ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ j in atTop, r.P {ω | τ < crossSum r x w y α γ ω v ∧
      (v : ℝ) < (ycut r j x w y (a j) (c j) ω).1} ≤ ENNReal.ofReal η := by
  set D : ℕ → ℝ := fun j => S.inUnit (φ j) with hDdef
  have hDtop : Tendsto D atTop atTop := (inUnit_top 𝓜 hS).comp hφ.tendsto_atTop
  have hntop : Tendsto (fun j => (S.n (φ j) : ℝ)) atTop atTop :=
    (n_top 𝓜 hS).comp hφ.tendsto_atTop
  have hη7 : 0 < η / 7 := by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℕ, r.P {ω | (M : ℝ) < |limG r x w α v ω|} ≤ ENNReal.ofReal (η / 7) := by
    have h := tendsto_of_ae_eventually_notMem r.P (fun M : ℕ => {ω | (M : ℝ) < |limG r x w α v ω|})
      (fun M => measurableSet_lt measurable_const (measurable_limG_at r _ _ _ _).abs)
      (Eventually.of_forall fun ω => by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |limG r x w α v ω|]
          with M hM
        exact not_lt.2 hM)
    exact (eventually_le_of_tendsto_zero h _ hη7).exists
  set K : ℕ := ⌈|(v : ℝ)| + |γ|⌉₊ + 2 with hKdef
  have hK : |(v : ℝ)| + |γ| + 2 ≤ K := by
    rw [hKdef]
    push_cast
    linarith [Nat.le_ceil (|(v : ℝ)| + |γ|)]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, r.P {ω | τ / 8 ≤ r.Y ω (rc w y K k)} ≤ ENNReal.ofReal (η / 7) := by
    have h := tendsto_of_ae_eventually_notMem r.P
      (fun k : ℕ => {ω | τ / 8 ≤ r.Y ω (rc w y K k)})
      (fun k => measurableSet_le measurable_const (measurable_coordY r _))
      (by
        filter_upwards [rises.1 lam b B κ q S hS φ hφ r w y hwy] with ω hω
        filter_upwards [(hω.2.2.2.2 K).eventually_lt_const (show (0 : ℝ) < τ / 8 by positivity)]
          with k hk
        exact not_le.2 hk)
    exact (eventually_le_of_tendsto_zero h _ hη7).exists
  obtain ⟨m, hkm, hm⟩ : ∃ m : ℕ, k + 1 ≤ m ∧
      r.P {ω | τ / 4 < |limF r w y ((v : ℝ) + (1 / 2) ^ m) γ ω - limF r w y v γ ω|}
        ≤ ENNReal.ofReal (η / 7) := by
    have hpt := (points lam b B κ q S hS φ hφ r w y hwy (v : ℝ) γ).1
    have h := tendsto_of_ae_eventually_notMem r.P
      (fun m : ℕ => {ω | τ / 4 < |limF r w y ((v : ℝ) + (1 / 2) ^ m) γ ω - limF r w y v γ ω|})
      (fun m => measurableSet_lt measurable_const
        ((measurable_limF_at r _ _ _ _).sub (measurable_limF_at r _ _ _ _)).abs)
      (by
        filter_upwards [hpt] with ω hω
        have h2 := tendsto_shift (fun p q => limF r w y p q ω) (fun p q => limG r w y p q ω)
          (v : ℝ) γ hω
        filter_upwards [h2.eventually_lt_const (show (0 : ℝ) < τ / 4 by positivity)] with m hm
        exact not_lt.2 hm.le)
    obtain ⟨m, h1, h2⟩ :=
      ((eventually_ge_atTop (k + 1)).and (eventually_le_of_tendsto_zero h _ hη7)).exists
    exact ⟨m, h1, h2⟩
  set δ : ℝ := (1 / 2) ^ m with hδdef
  set v' : ℚ := v + (1 / 2) ^ m with hv'def
  have hv' : (v' : ℝ) = v + δ := by
    rw [hv'def, hδdef]
    push_cast
    rfl
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hδk : 2 * δ ≤ 1 / 2 ^ k := by
    have h1 : δ ≤ (1 / 2) ^ (k + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hkm
    rw [pow_succ, div_pow, one_pow] at h1
    linarith
  have h1 := (points lam b B κ q S hS φ hφ r x w hxw α (v : ℝ)).2 a
    (fun j => ⌊D j * (v : ℝ)⌋) ha (tendsto_floor_div D hDtop _) (τ / 4) (by positivity)
  have h3 := (points lam b B κ q S hS φ hφ r w y hwy (v' : ℝ) γ).2
    (fun j => ⌊D j * (v' : ℝ)⌋) c (tendsto_floor_div D hDtop _) hc (τ / 4) (by positivity)
  have h5 := tendsto_of_ae_eventually_notMem r.P
    (fun j => {ω | τ / 8 < |r.Yd j ω (rc w y K k) - r.Y ω (rc w y K k)|})
    (fun j => measurableSet_lt measurable_const
      ((measurable_Yd r _ _).sub (measurable_coordY r _)).abs)
    (by
      filter_upwards [ae_conv r (rc w y K k)] with ω hω
      have h2 := (hω.sub_const (r.Y ω (rc w y K k))).abs
      rw [sub_self, abs_zero] at h2
      filter_upwards [h2.eventually_lt_const (show (0 : ℝ) < τ / 8 by positivity)] with j hj
      exact not_lt.2 hj.le)
  have h6 := tendsto_of_ae_eventually_notMem r.P
    (fun j => {ω | r.Yd j ω ∉ cutSet S (φ j) x w y (a j) (c j)})
    (fun j => ((measurableSet_cutSet _ _ _ _ _ _).preimage (r.meas_d j)).compl)
    (by
      filter_upwards [ae_cutSet (𝓜 := 𝓜) r lineCut lineShift hS hφ x w y hxw hwy a c] with ω hω
      filter_upwards [hω] with j hj
      exact fun h => h hj)
  have hsmall : Tendsto (fun j => (D j)⁻¹ + ((M : ℝ) + τ) / S.n (φ j)) atTop (𝓝 0) := by
    simpa using hDtop.inv_tendsto_atTop.add (hntop.const_div_atTop ((M : ℝ) + τ))
  filter_upwards [eventually_le_of_tendsto_zero h1 _ hη7, eventually_le_of_tendsto_zero h3 _ hη7,
    eventually_le_of_tendsto_zero h5 _ hη7, eventually_le_of_tendsto_zero h6 _ hη7,
    hsmall.eventually_le_const hδ0, hφ.tendsto_atTop.eventually (pos_units 𝓜 hS),
    hc.abs.eventually_le_const (show |γ| < |γ| + 1 by linarith)] with j e1 e3 e5 e6 hsm hpos hcj
  obtain ⟨hn, hU, hD⟩ := hpos
  have hrise : ∀ᵐ ω ∂r.P, r.Yd j ω ∈ riseSet S (φ j) w y K k :=
    ae_transfer (𝓜 := 𝓜) r lineShift hS.lam_mem j _ (measurableSet_riseSet _ _ _ _ _ _)
      (Eventually.of_forall fun ω => coord_mem_riseSet _ _ _ _ _ hwy hD _ _ ω)
  obtain ⟨E1, hE1⟩ : ∃ E : Set r.Ω, E = {ω | τ / 4 < bigger (ydisc r j x w (a j) ⌊D j * (v : ℝ)⌋ ω
    - (limF r x w α v ω, limG r x w α v ω))} := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E : Set r.Ω, E = {ω | (M : ℝ) < |limG r x w α v ω|} := ⟨_, rfl⟩
  obtain ⟨E3, hE3⟩ : ∃ E : Set r.Ω, E = {ω | τ / 4 < bigger (ydisc r j w y ⌊D j * (v' : ℝ)⌋ (c j) ω
    - (limF r w y v' γ ω, limG r w y v' γ ω))} := ⟨_, rfl⟩
  obtain ⟨E4, hE4⟩ : ∃ E : Set r.Ω, E = {ω | τ / 4 < |limF r w y ((v : ℝ) + δ) γ ω - limF r w y v γ ω|} := ⟨_, rfl⟩
  obtain ⟨E5, hE5⟩ : ∃ E : Set r.Ω, E = {ω | τ / 8 ≤ r.Y ω (rc w y K k)} := ⟨_, rfl⟩
  obtain ⟨E6, hE6⟩ : ∃ E : Set r.Ω, E = {ω | τ / 8 < |r.Yd j ω (rc w y K k) - r.Y ω (rc w y K k)|} := ⟨_, rfl⟩
  obtain ⟨E7, hE7⟩ : ∃ E : Set r.Ω, E = {ω | r.Yd j ω ∉ cutSet S (φ j) x w y (a j) (c j)} := ⟨_, rfl⟩
  have hsub : {ω | τ < crossSum r x w y α γ ω v ∧ (v : ℝ) < (ycut r j x w y (a j) (c j) ω).1}
      ≤ᵐ[r.P] (E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 ∪ E6 ∪ E7 : Set r.Ω) := by
    filter_upwards [hrise] with ω hω
    rintro ⟨hT, hs⟩
    by_contra hbad
    simp only [Set.mem_union, not_or] at hbad
    obtain ⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩ := hbad
    change τ < limG r x w α v ω + limF r w y v γ ω at hT
    rw [hE1, Set.mem_ofPred_eq, not_lt] at n1
    rw [hE2, Set.mem_ofPred_eq, not_lt] at n2
    rw [hE3, Set.mem_ofPred_eq, not_lt] at n3
    rw [hE4, Set.mem_ofPred_eq, not_lt, ← hv'] at n4
    rw [hE5, Set.mem_ofPred_eq, not_le] at n5
    rw [hE6, Set.mem_ofPred_eq, not_lt] at n6
    rw [hE7, Set.mem_ofPred_eq] at n7
    have hrk : r.Yd j ω (rc w y K k) ≤ τ / 4 := by
      have := (abs_le.1 n6).2
      linarith
    have hDU : S.inUnit (φ j) = S.n (φ j) * S.unit (φ j) := rfl
    have hroom : 1 + ((M : ℝ) + τ) * S.unit (φ j) ≤ S.inUnit (φ j) * δ := by
      have := mul_le_mul_of_nonneg_left hsm hD.le
      change S.inUnit (φ j) * ((S.inUnit (φ j))⁻¹ + ((M : ℝ) + τ) / S.n (φ j))
        ≤ S.inUnit (φ j) * δ at this
      rw [mul_add, mul_inv_cancel₀ (show S.inUnit (φ j) ≠ 0 from hD.ne')] at this
      have e : S.inUnit (φ j) * (((M : ℝ) + τ) / S.n (φ j)) = ((M : ℝ) + τ) * S.unit (φ j) := by
        rw [hDU]
        field_simp
      linarith
    have hcj' : |(c j : ℝ)| ≤ (|γ| + 1) * S.inUnit (φ j) := by
      change |(c j : ℝ) / S.inUnit (φ j)| ≤ |γ| + 1 at hcj
      rwa [abs_div, abs_of_pos hD, div_le_iff₀ hD] at hcj
    have h9 : ∀ g : ℤ, r.Yd j ω (vc x w (ratIn (S.inUnit (φ j)) (a j))
        (ratIn (S.inUnit (φ j)) ⌊S.inUnit (φ j) * v⌋) true) = (g : ℝ) / S.unit (φ j) →
        |(g : ℝ) / S.unit (φ j) - limG r x w α v ω| ≤ τ / 4 := by
      intro g hg
      have := (le_max_right _ _).trans n1
      change |r.Yd j ω (vc x w (ratIn (S.inUnit (φ j)) (a j))
        (ratIn (S.inUnit (φ j)) ⌊S.inUnit (φ j) * v⌋) true) - limG r x w α v ω| ≤ τ / 4 at this
      rwa [hg] at this
    have h10 : |r.Yd j ω (vc w y (ratIn (S.inUnit (φ j)) ⌊S.inUnit (φ j) * v'⌋)
        (ratIn (S.inUnit (φ j)) (c j)) false) - limF r w y v' γ ω| ≤ τ / 4 :=
      (le_max_left _ _).trans n3
    have hle := le_of_cut S (φ j) x w y (a j) (c j) (r.Yd j ω) K k v v' γ M τ δ
      (limG r x w α v ω) (limF r w y v γ ω) (limF r w y v' γ ω) hn hU hD hτ (Nat.cast_nonneg M)
      (not_not.1 n7) hω h9 n2 hT h10 n4 hrk hv' hδ0.le hδ1 hδk hroom hK hcj'
    exact absurd hs (not_lt.2 hle)
  replace e1 : r.P E1 ≤ ENNReal.ofReal (η / 7) := by rw [hE1]; exact e1
  replace e3 : r.P E3 ≤ ENNReal.ofReal (η / 7) := by rw [hE3]; exact e3
  replace e5 : r.P E6 ≤ ENNReal.ofReal (η / 7) := by rw [hE6]; exact e5
  replace e6 : r.P E7 ≤ ENNReal.ofReal (η / 7) := by rw [hE7]; exact e6
  replace hM : r.P E2 ≤ ENNReal.ofReal (η / 7) := by rw [hE2]; exact hM
  replace hk : r.P E5 ≤ ENNReal.ofReal (η / 7) := by rw [hE5]; exact hk
  replace hm : r.P E4 ≤ ENNReal.ofReal (η / 7) := by rw [hE4]; exact hm
  refine (measure_mono_ae hsub).trans ?_
  have h7 : ENNReal.ofReal η = ENNReal.ofReal (η / 7) + ENNReal.ofReal (η / 7)
      + ENNReal.ofReal (η / 7) + ENNReal.ofReal (η / 7) + ENNReal.ofReal (η / 7)
      + ENNReal.ofReal (η / 7) + ENNReal.ofReal (η / 7) := by
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [h7]
  refine (measure_union_le _ _).trans (add_le_add ?_ e6)
  refine (measure_union_le _ _).trans (add_le_add ?_ e5)
  refine (measure_union_le _ _).trans (add_le_add ?_ hk)
  refine (measure_union_le _ _).trans (add_le_add ?_ hm)
  refine (measure_union_le _ _).trans (add_le_add ?_ e3)
  exact (measure_union_le _ _).trans (add_le_add e1 hM)

theorem upper (𝓜 : Set Model) (lineCut : LineCutStmt 𝓜) (lineShift : LineShiftStmt 𝓜) (ext : ExtStmt)
    (rises : RisesStmt 𝓜) (points : PointsStmt 𝓜) (boxT : BoxTailStmt 𝓜) (tails : TailsStmt 𝓜)
    (hS : ScaleHyp 𝓜 lam b B κ q S) (hφ : StrictMono φ) (x w y : ℚ) (hxw : x < w) (hwy : w < y)
    (α γ : ℝ) (a c : ℕ → ℤ)
    (ha : Tendsto (fun j => (a j : ℝ) / S.inUnit (φ j)) atTop (𝓝 α))
    (hc : Tendsto (fun j => (c j : ℝ) / S.inUnit (φ j)) atTop (𝓝 γ))
    (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ j in atTop, r.P {ω | limR r x w y α γ ω + ε < (ycut r j x w y (a j) (c j) ω).1}
      ≤ ENNReal.ofReal η := by
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℕ)
  set A : ℕ → Set r.Ω := fun i => {ω | ((e i).1 : ℝ) < limR r x w y α γ ω + ε ∧
    1 / (((e i).2 : ℝ) + 1) < crossSum r x w y α γ ω (e i).1} with hA
  have hAm : ∀ i, MeasurableSet (A i) := fun i =>
    (measurableSet_lt measurable_const ((measurable_limR r x w y α γ).add_const ε)).inter
      (measurableSet_lt measurable_const (measurable_crossSum r x w y α γ _))
  have hcov := tendsto_of_ae_eventually_notMem r.P (fun N => (⋃ i ∈ Finset.range N, A i)ᶜ)
    (fun N => (Finset.measurableSet_biUnion _ fun i _ => hAm i).compl)
    (by
      filter_upwards [ae_crossFacts (𝓜 := 𝓜) r ext rises boxT tails hS hφ x w y hxw hwy α γ] with ω hω
      obtain ⟨v, -, hv2, hv3⟩ := hω.near ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hv3
      obtain ⟨i, hi⟩ := he (v, n)
      filter_upwards [eventually_gt_atTop i] with N hN
      refine fun h => h (Set.mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hN, ?_⟩)
      simp only [hA, hi, Set.mem_ofPred_eq]
      exact ⟨hv2, hn⟩)
  obtain ⟨N, hN⟩ := (eventually_le_of_tendsto_zero hcov (η / 2) (by positivity)).exists
  have hη' : 0 < η / 2 / (N + 1) := by positivity
  have hall : ∀ᶠ j in atTop, ∀ i ∈ Finset.range N,
      r.P {ω | 1 / (((e i).2 : ℝ) + 1) < crossSum r x w y α γ ω (e i).1 ∧
        (((e i).1 : ℚ) : ℝ) < (ycut r j x w y (a j) (c j) ω).1}
        ≤ ENNReal.ofReal (η / 2 / (N + 1)) :=
    (Finset.range N).eventually_all.2 fun i _ => upper_at (𝓜 := 𝓜) r lineCut lineShift rises points hS hφ
      x w y hxw hwy α γ a c ha hc (e i).1 _ (by positivity) _ hη'
  filter_upwards [hall] with j hj
  have hsub : {ω | limR r x w y α γ ω + ε < (ycut r j x w y (a j) (c j) ω).1}
      ⊆ (⋃ i ∈ Finset.range N, A i)ᶜ ∪ ⋃ i ∈ Finset.range N,
        {ω | 1 / (((e i).2 : ℝ) + 1) < crossSum r x w y α γ ω (e i).1 ∧
          (((e i).1 : ℚ) : ℝ) < (ycut r j x w y (a j) (c j) ω).1} := by
    intro ω hω
    by_cases h : ω ∈ ⋃ i ∈ Finset.range N, A i
    · obtain ⟨i, hi, h1, h2⟩ := Set.mem_iUnion₂.1 h
      exact Or.inr (Set.mem_iUnion₂.2 ⟨i, hi, h2, h1.trans hω⟩)
    · exact Or.inl h
  have hsum : ∑ i ∈ Finset.range N, ENNReal.ofReal (η / 2 / (N + 1)) ≤ ENNReal.ofReal (η / 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => hη'.le, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
        add_le_add hN ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hj).trans hsum))
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-! ### Below -/

theorem lower (𝓜 : Set Model) (lineCut : LineCutStmt 𝓜) (lineShift : LineShiftStmt 𝓜) (ext : ExtStmt)
    (rises : RisesStmt 𝓜) (boxT : BoxTailStmt 𝓜) (tails : TailsStmt 𝓜) (levelZero : LevelZeroStmt 𝓜)
    (hS : ScaleHyp 𝓜 lam b B κ q S) (hφ : StrictMono φ) (x w y : ℚ) (hxw : x < w) (hwy : w < y)
    (α γ : ℝ) (a c : ℕ → ℤ)
    (ha : Tendsto (fun j => (a j : ℝ) / S.inUnit (φ j)) atTop (𝓝 α))
    (hc : Tendsto (fun j => (c j : ℝ) / S.inUnit (φ j)) atTop (𝓝 γ))
    (ε : ℝ) (hε : 0 < ε) (K : ℝ) :
    Tendsto (fun j => r.P {ω | |(ycut r j x w y (a j) (c j) ω).1| ≤ K ∧
      |(ycut r j x w y (a j) (c j) ω).2| ≤ K ∧
      (ycut r j x w y (a j) (c j) ω).1 < limR r x w y α γ ω - ε}) atTop (𝓝 0) := by
  have hm1 : ∀ j, Measurable fun ω => (ycut r j x w y (a j) (c j) ω).1 := fun j =>
    measurable_Yd r _ _
  have hm2 : ∀ j, Measurable fun ω => (ycut r j x w y (a j) (c j) ω).2 := fun j =>
    measurable_Yd r _ _
  refine tendsto_of_ae_eventually_notMem r.P _ (fun j => ?_) ?_
  · exact (measurableSet_le (hm1 j).abs measurable_const).inter
      ((measurableSet_le (hm2 j).abs measurable_const).inter
        (measurableSet_lt (hm1 j) ((measurable_limR r x w y α γ).sub_const ε)))
  filter_upwards [ae_uscAlong (𝓜 := 𝓜) r lineCut lineShift rises hS hφ x w y hxw hwy α γ a c ha hc,
    ae_crossFacts (𝓜 := 𝓜) r ext rises boxT tails hS hφ x w y hxw hwy α γ,
    levelZero lam b B κ q S hS φ hφ r x w y hxw hwy α γ] with ω husc hcf hlz
  by_contra hfreq
  rw [not_eventually] at hfreq
  simp only [not_not] at hfreq
  obtain ⟨ψ, hψ, hP⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨z, -, χ, hχ, hz⟩ := (isCompact_Icc (a := -K) (b := K)).tendsto_subseq
    (x := fun n => (ycut r (ψ n) x w y (a (ψ n)) (c (ψ n)) ω).1)
    (fun n => abs_le.1 (hP n).1)
  have hzZ : z ≤ limR r x w y α γ ω - ε :=
    le_of_tendsto' hz fun n => (hP (χ n)).2.2.le
  have hb := husc (fun n => ψ (χ n)) (hψ.comp hχ) z K hz (fun n => (hP (χ n)).2.1)
  have hT : 0 ≤ crossSum r x w y α γ ω z := by
    change 0 ≤ limG r x w α z ω + limF r w y z γ ω
    refine le_of_forall_pos_le_add fun d hd => ?_
    obtain ⟨n, h1, h2⟩ := (hb (d / 2) (by positivity)).exists
    linarith
  have hZz : limR r x w y α γ ω ≤ z := by
    rw [hcf.eq_sInf, hlz.1]
    exact csInf_le hcf.bdd hT
  linarith

end ArwHyper.L10c1aAux

namespace ArwHyper

open ArwHyper.CutCommon ArwHyper.L10c1aAux

theorem L10c1a_holds (𝓜 : Set Model) : L10c1a 𝓜 := by
  intro lineCut lineShift cutT _ ext rises points _ boxT tails levelZero lam
    b B κ q S hS φ hφ r x w y hxw hwy α γ a c ha hc ε hε
  refine tendsto_zero_of_ofReal _ fun η hη => ?_
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨K, hK⟩ := tight (𝓜 := 𝓜) r cutT lineShift hS hφ x w y hxw hwy α γ a c ha hc (η / 3) hη3
  filter_upwards [hK, eventually_le_of_tendsto_zero
      (lower (𝓜 := 𝓜) r lineCut lineShift ext rises boxT tails levelZero hS hφ x w y hxw hwy α γ a c ha hc
        ε hε K) _ hη3,
    upper (𝓜 := 𝓜) r lineCut lineShift ext rises points boxT tails hS hφ x w y hxw hwy α γ a c ha hc
      ε hε (η / 3) hη3] with j h1 h2 h3
  have h : ENNReal.ofReal η
      = ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) := by
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [h]
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) h3))
  rcases lt_abs.1 (show ε < |(ycut r j x w y (a j) (c j) ω).1 - limR r x w y α γ ω| from hω)
    with h4 | h4
  · exact Or.inr (show limR r x w y α γ ω + ε < (ycut r j x w y (a j) (c j) ω).1 by linarith)
  · by_cases h5 : K < |(ycut r j x w y (a j) (c j) ω).1| ∨ K < |(ycut r j x w y (a j) (c j) ω).2|
    · exact Or.inl (Or.inl h5)
    · rw [not_or, not_lt, not_lt] at h5
      exact Or.inl (Or.inr ⟨h5.1, h5.2, by linarith⟩)

end ArwHyper

#print axioms ArwHyper.L10c1a_holds
