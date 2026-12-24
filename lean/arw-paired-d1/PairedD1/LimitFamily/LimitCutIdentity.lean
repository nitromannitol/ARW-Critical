/-
Lines 893-903 and 950: the cut identity of the limit. The first crossing comes from
the crossing statement and level zero. The two responses come from the exact cut of the discrete
system along a subsequence: the discrete cut input tends to the crossing, and the discrete response
there is squeezed between its values at rational inputs on both sides, up to the largest increase.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.LimitFamily.Basics
import PairedD1.LimitFamily.DiscreteMeasurable

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- Countably many sequences that converge in probability converge almost surely along one
common subsequence. -/
private lemma L10c2_sub {Ω ι E : Type*} [MeasurableSpace Ω] [Countable ι] [Nonempty ι]
    [SeminormedAddCommGroup E] (P : Measure Ω) (f : ι → ℕ → Ω → E) (g : ι → Ω → E)
    (h : ∀ i, ∀ ε : ℝ, 0 < ε → Tendsto (fun j => P {ω | ε < ‖f i j ω - g i ω‖}) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n => f i (k n) ω) atTop (𝓝 (g i ω)) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  have hev : ∀ n : ℕ, ∀ᶠ j in atTop, ∀ i ∈ Finset.range (n + 1),
      P {ω | (1 / 2 : ℝ) ^ n < ‖f (e i) j ω - g (e i) ω‖} ≤ (4⁻¹ : ℝ≥0∞) ^ n := by
    intro n
    refine (Finset.range (n + 1)).eventually_all.2 fun i _ => ?_
    exact ENNReal.tendsto_nhds_zero.1 (h (e i) _ (by positivity)) _
      (ENNReal.pow_pos (by simp) _)
  obtain ⟨k, hk, hkP⟩ := extraction_forall_of_eventually' (fun n => (hev n).exists_forall_of_atTop)
  refine ⟨k, hk, ?_⟩
  set s : ℕ → Set Ω := fun n => ⋃ i ∈ Finset.range (n + 1),
    {ω | (1 / 2 : ℝ) ^ n < ‖f (e i) (k n) ω - g (e i) ω‖} with hs
  have hsum : ∑' n, P (s n) ≠ ∞ := by
    have hle : ∀ n, P (s n) ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
      intro n
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (hkP n)).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h2 : ((n + 1 : ℕ) : ℝ≥0∞) ≤ 2 ^ n := by
        exact_mod_cast Nat.lt_two_pow_self (n := n)
      refine (mul_le_mul' h2 le_rfl).trans (le_of_eq ?_)
      rw [← mul_pow]
      congr 1
      rw [show (4⁻¹ : ℝ≥0∞) = 2⁻¹ * 2⁻¹ by
        rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]; norm_num,
        ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)).ne'
  filter_upwards [ae_eventually_notMem hsum] with ω hω i
  obtain ⟨m, rfl⟩ := he i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  filter_upwards [hω, eventually_ge_atTop m] with n hn hmn
  by_contra hc
  exact hn (Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le hmn)) (not_le.1 hc))

private lemma L10c2_floor {D : ℕ → ℝ} (hD : Tendsto D atTop atTop) (v : ℕ → ℝ) {σ : ℝ}
    (hv : Tendsto v atTop (𝓝 σ)) : Tendsto (fun j => (⌊D j * v j⌋ : ℝ) / D j) atTop (𝓝 σ) := by
  have h0 : Tendsto (fun j => v j - (D j)⁻¹) atTop (𝓝 σ) := by
    simpa using hv.sub hD.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 hv ?_ ?_
  · filter_upwards [hD.eventually_gt_atTop 0] with j hj
    rw [le_div_iff₀ hj, sub_mul, inv_mul_cancel₀ hj.ne', mul_comm]
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [hD.eventually_gt_atTop 0] with j hj
    rw [div_le_iff₀ hj, mul_comm (v j)]
    exact Int.floor_le _

/-- A discrete map with small increases, read at inputs that tend to a point of continuity of the
limit, tends to the value there. -/
private lemma L10c2_squeeze {D : ℕ → ℝ} (hD : Tendsto D atTop atTop) (g : ℕ → ℤ → ℝ)
    (f : ℝ → ℝ) (s : ℕ → ℤ) {σ : ℝ} (hs : Tendsto (fun j => (s j : ℝ) / D j) atTop (𝓝 σ))
    (hg : ∀ v : ℚ, Tendsto (fun j => g j ⌊D j * v⌋) atTop (𝓝 (f v))) (hf : ContinuousAt f σ)
    (hrise : ∀ M ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ t t' : ℤ,
      |(t : ℝ)| ≤ M * D j → |(t' : ℝ)| ≤ M * D j → t ≤ t' → (t' : ℝ) - t ≤ δ * D j →
      g j t' - g j t ≤ ε) :
    Tendsto (fun j => g j (s j)) atTop (𝓝 (f σ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hηf⟩ := Metric.continuousAt_iff.1 hf (ε / 4) (by positivity)
  obtain ⟨δ, hδ, hr⟩ := hrise (|σ| + η + 1) (ε / 4) (by positivity)
  obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (show σ - min η δ < σ by
    linarith [lt_min hη hδ])
  obtain ⟨v', hv1', hv2'⟩ := exists_rat_btwn (show σ < σ + min η δ by
    linarith [lt_min hη hδ])
  have hnear : ∀ z : ℝ, |z - σ| < η → |f z - f σ| < ε / 4 := by
    intro z hz
    simpa [Real.dist_eq] using hηf (x := z) (by simpa [Real.dist_eq] using hz)
  have m1 := min_le_left η δ
  have m2 := min_le_right η δ
  have h1 := hnear v (abs_lt.2 ⟨by linarith, by linarith⟩)
  have h2 := hnear v' (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hvM : |(v : ℝ)| < |σ| + η + 1 := by
    rw [abs_lt]
    constructor <;> linarith [neg_abs_le σ, le_abs_self σ]
  have hvM' : |(v' : ℝ)| < |σ| + η + 1 := by
    rw [abs_lt]
    constructor <;> linarith [neg_abs_le σ, le_abs_self σ]
  have hsM : |σ| < |σ| + η + 1 := by linarith
  have fl : ∀ u : ℝ, Tendsto (fun j => (⌊D j * u⌋ : ℝ) / D j) atTop (𝓝 u) := fun u =>
    L10c2_floor hD _ tendsto_const_nhds
  have hs1 : Tendsto (fun j => ((s j : ℝ) + 1) / D j) atTop (𝓝 σ) := by
    have := hs.add hD.inv_tendsto_atTop
    rw [add_zero] at this
    refine this.congr fun j => ?_
    simp [add_div]
  filter_upwards [hr, hD.eventually_gt_atTop 0,
    hs.eventually_const_lt hv2, hs1.eventually_lt_const hv1',
    (hs.sub (fl v)).eventually_lt_const (show σ - v < δ by linarith),
    ((fl v').sub hs).eventually_lt_const (show (v' : ℝ) - σ < δ by linarith),
    (fl v).abs.eventually_lt_const hvM, (fl v').abs.eventually_lt_const hvM',
    hs.abs.eventually_lt_const hsM,
    Metric.tendsto_nhds.1 (hg v) (ε / 4) (by positivity),
    Metric.tendsto_nhds.1 (hg v') (ε / 4) (by positivity)]
    with j hrj hDj hlo hhi hd1 hd2 hb1 hb2 hb3 hg1 hg2
  have bnd : ∀ t : ℤ, |(t : ℝ) / D j| < |σ| + η + 1 → |(t : ℝ)| ≤ (|σ| + η + 1) * D j := by
    intro t ht
    rw [abs_div, abs_of_pos hDj, div_lt_iff₀ hDj] at ht
    exact ht.le
  have le1 : ⌊D j * v⌋ ≤ s j := by
    have : (⌊D j * v⌋ : ℝ) ≤ (s j : ℝ) := by
      refine (Int.floor_le _).trans ?_
      rw [lt_div_iff₀ hDj] at hlo
      linarith [mul_comm (D j) (v : ℝ)]
    exact_mod_cast this
  have le2 : s j ≤ ⌊D j * v'⌋ := by
    rw [Int.le_floor]
    rw [div_lt_iff₀ hDj] at hhi
    linarith [mul_comm (D j) (v' : ℝ)]
  rw [← sub_div, div_lt_iff₀ hDj] at hd1 hd2
  have r1 := hrj _ _ (bnd _ hb1) (bnd _ hb3) le1 hd1.le
  have r2 := hrj _ _ (bnd _ hb3) (bnd _ hb2) le2 hd2.le
  rw [Real.dist_eq, abs_lt] at hg1 hg2
  rw [abs_lt] at h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hg1.1, hg1.2, hg2.1, hg2.2, h1.1, h1.2, h2.1, h2.2]

private lemma L10c2_ratIn {D : ℝ} (hD : 0 < D) (t : ℤ) : ⌊D * (ratIn D t : ℝ)⌋ = t := by
  have h : ∃ q : ℚ, ⌊D * (q : ℝ)⌋ = t := by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (t : ℝ) / D < (t + 1) / D by
      exact div_lt_div_of_pos_right (lt_add_one _) hD)
    rw [div_lt_iff₀ hD, mul_comm] at h1
    rw [lt_div_iff₀ hD, mul_comm] at h2
    exact ⟨q, Int.floor_eq_iff.2 ⟨h1.le, h2⟩⟩
  unfold ratIn
  rw [dite_eq_left h]
  exact h.choose_spec

/-- An almost sure property of the family of the model holds for its copies. -/
private lemma L10c2_copy {lam : Model} {S : Scales} {φ : ℕ → ℕ} (r : Rep lam S φ) (j : ℕ)
    (hm : Measurable fun ω => coord lam S (φ j) ω)
    (p : (Coord → ℝ) → Prop) (hp : MeasurableSet {z | p z})
    (h : ∀ᵐ ω ∂lawLeft lam, p (coord lam S (φ j) ω)) : ∀ᵐ ω ∂r.P, p (r.Yd j ω) := by
  have h' := (ae_map_iff hm.aemeasurable hp).2 h
  rw [← r.law j] at h'
  exact ae_of_ae_map (r.meas_d j).aemeasurable h'

/-- Increases of the family are bounded by its largest increase. -/
private def L10c2_Rise (D : ℝ) (z : Coord → ℝ) : Prop :=
  ∀ x y : ℚ, x < y → ∀ (K k : ℕ) (t₁ t₂ t₃ t₄ : ℤ),
    |t₁| ≤ ⌊(K : ℝ) * D⌋ → |t₂| ≤ ⌊(K : ℝ) * D⌋ → |t₃| ≤ ⌊(K : ℝ) * D⌋ →
    |t₄| ≤ ⌊(K : ℝ) * D⌋ → t₁ ≤ t₃ → t₂ ≤ t₄ → ((t₃ - t₁ : ℤ) : ℝ) ≤ D / 2 ^ k →
    ((t₄ - t₂ : ℤ) : ℝ) ≤ D / 2 ^ k → ∀ b : Bool,
    z (vc x y (ratIn D t₃) (ratIn D t₄) b) - z (vc x y (ratIn D t₁) (ratIn D t₂) b)
      ≤ z (rc x y K k)

private lemma L10c2_Rise_meas (D : ℝ) : MeasurableSet {z | L10c2_Rise D z} := by
  unfold L10c2_Rise
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun K => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun t₁ => MeasurableSet.iInter fun t₂ =>
    MeasurableSet.iInter fun t₃ => MeasurableSet.iInter fun t₄ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun b => ?_
  refine measurableSet_le ?_ (measurable_pi_apply _)
  exact (measurable_pi_apply (vc x y (ratIn D t₃) (ratIn D t₄) b)).sub
    (measurable_pi_apply (vc x y (ratIn D t₁) (ratIn D t₂) b))

private lemma L10c2_Rise_coord (lam : Model) (S : Scales) (j : ℕ) (hD : 0 < S.inUnit j)
    (ω : LineEnv) : L10c2_Rise (S.inUnit j) (coord lam S j ω) := by
  intro x y hxy K k t₁ t₂ t₃ t₄ h₁ h₂ h₃ h₄ h13 h24 d1 d2 b
  have hv : ∀ t t' : ℤ, coord lam S j ω (vc x y (ratIn (S.inUnit j) t) (ratIn (S.inUnit j) t') b)
      = pick b (discAt lam (S.θ j) S j x y t t' ω) := by
    intro t t'
    simp only [coord, vc, ite_eq_left hxy, L10c2_ratIn hD]
  have hr : coord lam S j ω (rc x y K k) = riseSup lam (S.θ j) S j x y K k ω := by
    simp only [coord, rc, ite_eq_left hxy]
  rw [hv, hv, hr]
  unfold riseSup
  refine (Finset.le_fold_max _).2 (Or.inr ⟨((t₁, t₂), (t₃, t₄)), ?_, ?_⟩)
  · simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨abs_le.1 h₁, abs_le.1 h₂⟩, abs_le.1 h₃, abs_le.1 h₄⟩
  · rw [ite_eq_left ⟨h13, h24, d1, d2⟩]
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _

/-- The exact cut of the discrete system, read on the family. -/
private def L10c2_Cut (D Q : ℝ) (x w y : ℚ) (z : Coord → ℝ) : Prop :=
  ∀ A C : ℤ,
    z (vc x y (ratIn D A) (ratIn D C) false)
        = z (vc x w (ratIn D A)
            (ratIn D ⌊D * z (cc x w y (ratIn D A) (ratIn D C) false)⌋) false) ∧
    z (vc x y (ratIn D A) (ratIn D C) true)
        = z (vc w y (ratIn D (⌊D * z (cc x w y (ratIn D A) (ratIn D C) false)⌋
            - ⌊Q * z (cc x w y (ratIn D A) (ratIn D C) true)⌋)) (ratIn D C) true)

private lemma L10c2_Cut_meas (D Q : ℝ) (x w y : ℚ) : MeasurableSet {z | L10c2_Cut D Q x w y z} := by
  unfold L10c2_Cut
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun A => MeasurableSet.iInter fun C => ?_
  have hs : Measurable fun z : Coord → ℝ => ⌊D * z (cc x w y (ratIn D A) (ratIn D C) false)⌋ :=
    ((measurable_pi_apply _).const_mul _).floor
  have hh : Measurable fun z : Coord → ℝ => ⌊Q * z (cc x w y (ratIn D A) (ratIn D C) true)⌋ :=
    ((measurable_pi_apply _).const_mul _).floor
  have hev : ∀ idx : ℤ → Coord, Measurable fun p : ℤ × (Coord → ℝ) => p.2 (idx p.1) :=
    fun idx => measurable_from_prod_countable_right fun n => measurable_pi_apply (idx n)
  refine MeasurableSet.inter ?_ ?_
  · exact measurableSet_eq_fun (measurable_pi_apply _)
      ((hev fun n => vc x w (ratIn D A) (ratIn D n) false).comp (hs.prodMk measurable_id))
  · exact measurableSet_eq_fun (measurable_pi_apply _)
      ((hev fun n => vc w y (ratIn D n) (ratIn D C) true).comp
        ((hs.sub hh).prodMk measurable_id))

private lemma L10c2_Cut_coord (𝓜 : Set Model) (cut : LineCutStmt 𝓜) (lam : Model) (hlam : lam ∈ 𝓜) (S : Scales) (j : ℕ)
    (hD : 0 < S.inUnit j) (hQ : 0 < S.unit j) (x w y : ℚ) (hxw : x < w) (hwy : w < y)
    (hk : ⌊(S.n j : ℚ) * x⌋ < ⌊(S.n j : ℚ) * w⌋) (hm : ⌊(S.n j : ℚ) * w⌋ < ⌊(S.n j : ℚ) * y⌋) :
    ∀ᵐ ω ∂lawLeft lam, L10c2_Cut (S.inUnit j) (S.unit j) x w y (coord lam S j ω) := by
  filter_upwards [cut lam hlam] with ω hω A C
  have hxy : x < y := hxw.trans hwy
  set u : ℤ := ⌊(S.n j : ℚ) * x⌋ with hu
  set k : ℕ := (⌊(S.n j : ℚ) * w⌋ - u).toNat with hkdef
  set m : ℕ := (⌊(S.n j : ℚ) * y⌋ - u).toNat with hmdef
  have h0k : 0 < k := by omega
  have hkm : k < m := by omega
  have huk : ⌊(S.n j : ℚ) * w⌋ = u + k := by omega
  have hmk : (⌊(S.n j : ℚ) * y⌋ - ⌊(S.n j : ℚ) * w⌋).toNat = m - k := by omega
  have hcc : ∀ b : Bool, coord lam S j ω (cc x w y (ratIn (S.inUnit j) A) (ratIn (S.inUnit j) C) b)
      = pick b (((cutInt lam (S.θ j) ω u k m A C).1 : ℝ) / S.inUnit j,
          ((cutInt lam (S.θ j) ω u k m A C).2 : ℝ) / S.unit j) := by
    intro b
    simp only [coord, cc, dite_eq_left (And.intro hxw hwy)]
    congr 1
    unfold discCut cutInt
    simp only [L10c2_ratIn hD, ← hu, ← hkdef, ← hmdef, dite_eq_left (And.intro h0k hkm)]
    all_goals rfl
  have hs : ⌊S.inUnit j * coord lam S j ω
      (cc x w y (ratIn (S.inUnit j) A) (ratIn (S.inUnit j) C) false)⌋
      = (cutInt lam (S.θ j) ω u k m A C).1 := by
    rw [hcc]
    simp only [pick, Bool.false_eq_true, ite_false]
    rw [mul_div_cancel₀ _ hD.ne', Int.floor_intCast]
  have hh : ⌊S.unit j * coord lam S j ω
      (cc x w y (ratIn (S.inUnit j) A) (ratIn (S.inUnit j) C) true)⌋
      = (cutInt lam (S.θ j) ω u k m A C).2 := by
    rw [hcc]
    simp only [pick, ite_true]
    rw [mul_div_cancel₀ _ hQ.ne', Int.floor_intCast]
  have hid := (hω (S.θ j) u k m h0k hkm A C).2.2.2
  rw [hs, hh]
  have hv : ∀ (x' y' : ℚ), x' < y' → ∀ (t t' : ℤ) (b : Bool),
      coord lam S j ω (vc x' y' (ratIn (S.inUnit j) t) (ratIn (S.inUnit j) t') b)
        = pick b (discAt lam (S.θ j) S j x' y' t t' ω) := by
    intro x' y' h' t t' b
    simp only [coord, vc, ite_eq_left h', L10c2_ratIn hD]
  rw [hv x y hxy, hv x y hxy, hv x w hxw, hv w y hwy]
  unfold discAt
  simp only [← hu, ← hkdef, ← hmdef]
  rw [huk] at hmk ⊢
  rw [hmk, hid]
  exact ⟨rfl, rfl⟩

private lemma L10c2_scales (𝓜 : Set Model) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales} (hS : ScaleHyp 𝓜 lam b B κ q S) :
    Tendsto S.unit atTop atTop ∧ Tendsto S.inUnit atTop atTop := by
  have hn : ∀ᶠ j in atTop, 1 ≤ S.n j := hS.n_top.eventually_ge_atTop 1
  have hU : Tendsto S.unit atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hS.low_top
    filter_upwards [hn] with j hj
    have h := (hS.ratio j 1 (S.n j) le_rfl hj).2
    have h1 : (((1 : ℕ) : ℝ) / (S.n j : ℝ)) ^ b ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ hS.b_pos.le
      rw [Nat.cast_one]
      exact div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity)
    have := (div_le_one (hS.pos j _ hj)).1 (h.trans h1)
    exact this
  refine ⟨hU, tendsto_atTop_mono' _ ?_ hU⟩
  filter_upwards [hn, hU.eventually_ge_atTop 0] with j hj h0
  exact le_mul_of_one_le_left h0 (by exact_mod_cast hj)

/-- The smallness of increases in the form that the squeeze uses. -/
private lemma L10c2_rise {D : ℕ → ℝ} (hD : Tendsto D atTop atTop) {z : ℕ → Coord → ℝ}
    {Y : Coord → ℝ} (hz : Tendsto z atTop (𝓝 Y))
    (hR : ∀ᶠ j in atTop, L10c2_Rise (D j) (z j)) {x y : ℚ} (hxy : x < y)
    (hY : ∀ K : ℕ, Tendsto (fun k => Y (rc x y K k)) atTop (𝓝 0)) (bb : Bool)
    (A : ℕ → ℤ) {α : ℝ} (hA : Tendsto (fun j => (A j : ℝ) / D j) atTop (𝓝 α)) (M ε : ℝ)
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ t t' : ℤ,
      |(t : ℝ)| ≤ M * D j → |(t' : ℝ)| ≤ M * D j → t ≤ t' → (t' : ℝ) - t ≤ δ * D j →
      z j (vc x y (ratIn (D j) (A j)) (ratIn (D j) t') bb)
          - z j (vc x y (ratIn (D j) (A j)) (ratIn (D j) t) bb) ≤ ε ∧
      z j (vc x y (ratIn (D j) t') (ratIn (D j) (A j)) bb)
          - z j (vc x y (ratIn (D j) t) (ratIn (D j) (A j)) bb) ≤ ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max M (|α| + 1))
  obtain ⟨k, hk⟩ := ((hY K).eventually_lt_const hε).exists
  refine ⟨(1 / 2) ^ k, by positivity, ?_⟩
  have hzk := ((tendsto_pi_nhds.1 hz) (rc x y K k)).eventually_lt_const hk
  filter_upwards [hR, hzk, hD.eventually_gt_atTop 0,
    hA.abs.eventually_lt_const (lt_add_one |α|)] with j hRj hzj hDj hAj t t' ht ht' htt hd
  have box : ∀ t : ℤ, |(t : ℝ)| ≤ (K : ℝ) * D j → |t| ≤ ⌊(K : ℝ) * D j⌋ := by
    intro t h
    rw [Int.le_floor, Int.cast_abs]
    exact h
  have bM : ∀ t : ℤ, |(t : ℝ)| ≤ M * D j → |t| ≤ ⌊(K : ℝ) * D j⌋ := fun t h =>
    box t (h.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hK.le) hDj.le))
  have bA : |A j| ≤ ⌊(K : ℝ) * D j⌋ := by
    refine box _ ?_
    rw [abs_div, abs_of_pos hDj, div_lt_iff₀ hDj] at hAj
    exact hAj.le.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hK.le) hDj.le)
  have hd' : ((t' - t : ℤ) : ℝ) ≤ D j / 2 ^ k := by
    rw [div_eq_mul_inv, ← inv_pow, ← one_div, mul_comm, Int.cast_sub]
    exact hd
  have h0 : ((A j - A j : ℤ) : ℝ) ≤ D j / 2 ^ k := by
    rw [sub_self, Int.cast_zero]
    positivity
  constructor
  · exact (hRj x y hxy K k (A j) t (A j) t' bA (bM t ht) bA (bM t' ht') le_rfl htt h0 hd' bb).trans
      hzj.le
  · exact (hRj x y hxy K k t (A j) t' (A j) (bM t ht) bA (bM t' ht') bA htt le_rfl hd' h0 bb).trans
      hzj.le

set_option maxHeartbeats 800000 in
attribute [local irreducible] ext2 in
theorem L10c2_holds (𝓜 : Set Model) : L10c2 𝓜 := by
  intro cut shift ext rises points crossing boxTail tails level cutProb
    lam b B κ q S hS φ hφ r x w y hxw hwy a c
  have hxy : x < y := hxw.trans hwy
  obtain ⟨hU, hI⟩ := L10c2_scales 𝓜 hS
  set D : ℕ → ℝ := fun j => S.inUnit (φ j) with hDdef
  set Q : ℕ → ℝ := fun j => S.unit (φ j) with hQdef
  have hD : Tendsto D atTop atTop := hI.comp hφ.tendsto_atTop
  have hQ : Tendsto Q atTop atTop := hU.comp hφ.tendsto_atTop
  have hn : Tendsto (fun j => (S.n (φ j) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hS.n_top.comp hφ.tendsto_atTop)
  set A : ℕ → ℤ := fun j => ⌊D j * a⌋ with hAdef
  set C : ℕ → ℤ := fun j => ⌊D j * c⌋ with hCdef
  have hA : Tendsto (fun j => (A j : ℝ) / D j) atTop (𝓝 a) := L10c2_floor hD _ tendsto_const_nhds
  have hC : Tendsto (fun j => (C j : ℝ) / D j) atTop (𝓝 c) := L10c2_floor hD _ tendsto_const_nhds
  have hrat : ∀ v : ℝ, Tendsto (fun j => (⌊D j * v⌋ : ℝ) / D j) atTop (𝓝 v) := fun v =>
    L10c2_floor hD _ tendsto_const_nhds
  -- the pieces on the representation
  have small := rises.1 lam b B κ q S hS φ hφ r
  have pts := points lam b B κ q S hS φ hφ r
  have htl := tails lam b B κ q S hS φ hφ r (boxTail lam b B κ q S hS φ hφ r) x w y hxw hwy a c
  have hlv := level lam b B κ q S hS φ hφ r x w y hxw hwy a c
  have hcp := cutProb lam b B κ q S hS φ hφ r x w y hxw hwy a c A C hA hC
  -- one subsequence for all the convergences in probability
  let f : Bool × Option ℚ → ℕ → r.Ω → ℝ × ℝ := fun i j ω =>
    match i with
    | (false, none) => ydisc r j x y (A j) (C j) ω
    | (true, none) => ycut r j x w y (A j) (C j) ω
    | (false, some v) => ydisc r j x w (A j) ⌊D j * v⌋ ω
    | (true, some v) => ydisc r j w y ⌊D j * v⌋ (C j) ω
  let g : Bool × Option ℚ → r.Ω → ℝ × ℝ := fun i ω =>
    match i with
    | (false, none) => (limF r x y a c ω, limG r x y a c ω)
    | (true, none) => (limR r x w y a c ω, limG r x w a (limR r x w y a c ω) ω)
    | (false, some v) => (limF r x w a v ω, limG r x w a v ω)
    | (true, some v) => (limF r w y v c ω, limG r w y v c ω)
  have hfg : ∀ i, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j => r.P {ω | ε < ‖f i j ω - g i ω‖}) atTop (𝓝 0) := by
    rintro ⟨s, _ | v⟩ ε hε <;> cases s
    · exact (pts x y hxy a c).2 A C hA hC ε hε
    · exact hcp ε hε
    · exact (pts x w hxw a v).2 A _ hA (hrat v) ε hε
    · exact (pts w y hwy v c).2 _ C (hrat v) hC ε hε
  obtain ⟨k, hk, hae⟩ := L10c2_sub r.P f g hfg
  -- the exact facts on the copies
  have hgood : ∀ᶠ j in atTop, 0 < D j ∧ 0 < Q j ∧
      ⌊(S.n (φ j) : ℚ) * x⌋ < ⌊(S.n (φ j) : ℚ) * w⌋ ∧
      ⌊(S.n (φ j) : ℚ) * w⌋ < ⌊(S.n (φ j) : ℚ) * y⌋ := by
    have hfl : ∀ s t : ℚ, s < t → ∀ᶠ j in atTop,
        ⌊(S.n (φ j) : ℚ) * s⌋ < ⌊(S.n (φ j) : ℚ) * t⌋ := by
      intro s t hst
      have hst' : (0 : ℝ) < (t : ℝ) - s := sub_pos.2 (by exact_mod_cast hst)
      filter_upwards [(hn.atTop_mul_const hst').eventually_ge_atTop 1] with j hj
      have h1 : (S.n (φ j) : ℚ) * s + 1 ≤ (S.n (φ j) : ℚ) * t := by
        have : (S.n (φ j) : ℝ) * s + 1 ≤ (S.n (φ j) : ℝ) * t := by
          rw [mul_sub] at hj
          linarith
        exact_mod_cast this
      have h2 := Int.floor_le_floor h1
      rw [Int.floor_add_one] at h2
      omega
    filter_upwards [hD.eventually_gt_atTop 0, hQ.eventually_gt_atTop 0, hfl x w hxw,
      hfl w y hwy] with j h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  have hcopy : ∀ᵐ ω ∂r.P, ∀ᶠ j in atTop,
      L10c2_Rise (D j) (r.Yd j ω) ∧ L10c2_Cut (D j) (Q j) x w y (r.Yd j ω) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hgood
    have : ∀ j, ∀ᵐ ω ∂r.P, N ≤ j →
        L10c2_Rise (D j) (r.Yd j ω) ∧ L10c2_Cut (D j) (Q j) x w y (r.Yd j ω) := by
      intro j
      by_cases hj : N ≤ j
      · obtain ⟨h1, h2, h3, h4⟩ := hN j hj
        have e1 := L10c2_copy r j (L5a_holds 𝓜 shift lam S hS.lam_mem _) _ (L10c2_Rise_meas (D j))
          (Eventually.of_forall (L10c2_Rise_coord lam S (φ j) h1))
        have e2 := L10c2_copy r j (L5a_holds 𝓜 shift lam S hS.lam_mem _) _ (L10c2_Cut_meas (D j) (Q j) x w y)
          (L10c2_Cut_coord 𝓜 cut lam hS.lam_mem S (φ j) h1 h2 x w y hxw hwy h3 h4)
        filter_upwards [e1, e2] with ω a1 a2 _ using ⟨a1, a2⟩
      · exact Eventually.of_forall fun _ h => absurd h hj
    filter_upwards [ae_all_iff.2 this] with ω hω
    filter_upwards [eventually_ge_atTop N] with j hj using hω j hj
  filter_upwards [small x w hxw, small w y hwy, htl, hlv, hae, hcopy, r.conv]
    with ω s1 s2 htω hlω haω hcω hconv
  obtain ⟨sF1, sG1, aF1, -, rise1⟩ := s1
  obtain ⟨sF2, sG2, -, aG2, rise2⟩ := s2
  -- the first crossing
  have eG1 := ext _ sG1
  have eF2 := ext _ sF2
  set T : ℝ → ℝ := fun s => crossSum r x w y a c ω s with hTdef
  have husc : UpperSemicontinuous T := by
    have h1 : UpperSemicontinuous fun s : ℝ => limG r x w a s ω := by
      have u : UpperSemicontinuous fun p : ℝ × ℝ => limG r x w p.1 p.2 ω := eG1.2.2.1
      have v : Continuous fun s : ℝ => (a, s) := continuous_const.prodMk continuous_id
      exact u.comp v
    have h2 : UpperSemicontinuous fun s : ℝ => limF r w y s c ω := by
      have u : UpperSemicontinuous fun p : ℝ × ℝ => limF r w y p.1 p.2 ω := eF2.2.2.1
      have v : Continuous fun s : ℝ => (s, c) := continuous_id.prodMk continuous_const
      exact u.comp v
    exact h1.add h2
  have hsmall : ∀ M ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s s' : ℝ, |s| ≤ M → |s'| ≤ M → s ≤ s' →
      s' - s ≤ δ → T s' - T s ≤ ε := by
    intro M ε hε
    obtain ⟨δ1, hδ1, h1⟩ := eG1.2.2.2.1 (max M |a|) (ε / 2) (half_pos hε)
    obtain ⟨δ2, hδ2, h2⟩ := eF2.2.2.2.1 (max M |c|) (ε / 2) (half_pos hε)
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun s s' hs hs' hss hd => ?_⟩
    have i1 := h1 (a, s) (a, s') (le_max_right _ _) (hs.trans (le_max_left _ _))
      (le_max_right _ _) (hs'.trans (le_max_left _ _)) ⟨le_rfl, hss⟩
      (by change a - a ≤ δ1; rw [sub_self]; exact hδ1.le) (hd.trans (min_le_left _ _))
    have i2 := h2 (s, c) (s', c) (hs.trans (le_max_left _ _)) (le_max_right _ _)
      (hs'.trans (le_max_left _ _)) (le_max_right _ _) ⟨hss, le_rfl⟩ (hd.trans (min_le_right _ _))
      (by change c - c ≤ δ2; rw [sub_self]; exact hδ2.le)
    change limG r x w a s' ω + limF r w y s' c ω - (limG r x w a s ω + limF r w y s c ω) ≤ ε
    change limG r x w a s' ω - limG r x w a s ω ≤ ε / 2 at i1
    change limF r w y s' c ω - limF r w y s c ω ≤ ε / 2 at i2
    linarith
  have hg_anti : Antitone fun s => limF r x w a s ω := (ext _ sF1).2.2.2.2.2.2.1 aF1 a
  have hh_anti : Antitone fun s => limG r w y s c ω := (ext _ sG2).2.2.2.2.2.2.2 aG2 c
  have hcross := (crossing T _ _ husc hsmall htω.1 htω.2 hg_anti hh_anti).1 0
  set rs : ℝ := sInf {s | 0 ≤ T s} with hrs
  obtain ⟨hlev, hcontF, hcontG⟩ := hlω
  have hlev' : sInf {s | 0 < T s} = rs := hlev
  change ContinuousAt (fun s => limF r x w a s ω) rs at hcontF
  change ContinuousAt (fun s => limG r w y s c ω) rs at hcontG
  -- the infimum over the rationals is the crossing
  have hbdd : BddBelow {s | 0 < T s} := by
    obtain ⟨M, hM⟩ := eventually_atBot.1 (htω.1.eventually_lt_atBot 0)
    refine ⟨M, fun s hs => le_of_not_ge fun hsM => ?_⟩
    exact lt_asymm (show 0 < T s from hs) (hM s hsM)
  have hne : {s | 0 < T s}.Nonempty := (htω.2.eventually_gt_atTop 0).exists
  have hR : limR r x w y a c ω = rs := by
    have hinf : (⨅ (s : ℚ) (_ : 0 < limG r x w a s ω + limF r w y s c ω), (((s : ℝ)) : EReal))
        = (rs : EReal) := by
      refine le_antisymm ?_ (le_iInf₂ fun s hs => ?_)
      · refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
        have hz' : sInf {s | 0 < T s} < z := by rw [hlev']; exact_mod_cast hz
        obtain ⟨t, ht, htz⟩ := exists_lt_of_csInf_lt hne hz'
        have hleft : Tendsto T (𝓝[<] t) (𝓝 (T t)) :=
          (eG1.2.2.2.2.1 a t).add (eF2.2.2.2.2.2.1 t c)
        obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
          (hleft.eventually_const_lt (show 0 < T t from ht))
        obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (show l < t from hl)
        have hv : 0 < T v := hsub ⟨hv1, hv2⟩
        exact (iInf₂_le v hv).trans (by exact_mod_cast (hv2.trans htz).le)
      · have : sInf {s | 0 < T s} ≤ (s : ℝ) := csInf_le hbdd hs
        rw [hlev'] at this
        exact_mod_cast this
    unfold limR
    rw [hinf, EReal.toReal_coe]
  -- the two responses
  have hkt := hk.tendsto_atTop
  have hz : Tendsto (fun n => r.Yd (k n) ω) atTop (𝓝 (r.Y ω)) := hconv.comp hkt
  have hz1 := hcω.mono fun j h => h.1
  have hcut := hkt.eventually (hcω.mono fun j h => h.2)
  have hDk : Tendsto (fun n => D (k n)) atTop atTop := hD.comp hkt
  set s : ℕ → ℤ := fun n => ⌊D (k n) * (ycut r (k n) x w y (A (k n)) (C (k n)) ω).1⌋ with hsdef
  set h : ℕ → ℤ := fun n => ⌊Q (k n) * (ycut r (k n) x w y (A (k n)) (C (k n)) ω).2⌋ with hhdef
  have hyc := haω (true, none)
  change Tendsto (fun n => ycut r (k n) x w y (A (k n)) (C (k n)) ω) atTop
    (𝓝 (limR r x w y a c ω, limG r x w a (limR r x w y a c ω) ω)) at hyc
  rw [Prod.tendsto_iff] at hyc
  have hs : Tendsto (fun n => (s n : ℝ) / D (k n)) atTop (𝓝 rs) := by
    rw [← hR]
    exact L10c2_floor hDk _ hyc.1
  have hhD : Tendsto (fun n => (h n : ℝ) / D (k n)) atTop (𝓝 0) := by
    have hQk : Tendsto (fun n => Q (k n)) atTop atTop := hQ.comp hkt
    have h1 : Tendsto (fun n => (h n : ℝ) / Q (k n)) atTop
        (𝓝 (limG r x w a (limR r x w y a c ω) ω)) := L10c2_floor hQk _ hyc.2
    have h2 := h1.mul ((hn.comp hkt).inv_tendsto_atTop)
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hQk.eventually_gt_atTop 0] with n hQn
    have : D (k n) = (S.n (φ (k n)) : ℝ) * Q (k n) := rfl
    rw [this, Pi.inv_apply, Function.comp_apply, ← div_eq_mul_inv, div_div, mul_comm (Q (k n))]
  have ht : Tendsto (fun n => ((s n - h n : ℤ) : ℝ) / D (k n)) atTop (𝓝 rs) := by
    have := hs.sub hhD
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    rw [Int.cast_sub, sub_div]
  have hF : limF r x y a c ω = limF r x w a rs ω := by
    have hsq : Tendsto (fun n => (ydisc r (k n) x w (A (k n)) (s n) ω).1) atTop
        (𝓝 (limF r x w a rs ω)) := by
      refine L10c2_squeeze hDk (fun n t => (ydisc r (k n) x w (A (k n)) t ω).1)
        (fun v => limF r x w a v ω) s hs (fun v => ?_) hcontF (fun M ε hε => ?_)
      · have := haω (false, some v)
        exact (Prod.tendsto_iff _ _).1 this |>.1
      · obtain ⟨δ, hδ, hev⟩ := L10c2_rise hDk hz (hkt.eventually hz1) hxw rise1 false
          (fun n => A (k n)) (hA.comp hkt) M ε hε
        exact ⟨δ, hδ, hev.mono fun n hn t t' h1 h2 h3 h4 => (hn t t' h1 h2 h3 h4).1⟩
    have hwhole := (Prod.tendsto_iff _ _).1 (haω (false, none)) |>.1
    refine tendsto_nhds_unique (hwhole.congr' ?_) hsq
    filter_upwards [hcut] with n hn
    exact (hn (A (k n)) (C (k n))).1
  have hG : limG r x y a c ω = limG r w y rs c ω := by
    have hsq : Tendsto (fun n => (ydisc r (k n) w y (s n - h n) (C (k n)) ω).2) atTop
        (𝓝 (limG r w y rs c ω)) := by
      refine L10c2_squeeze hDk (fun n t => (ydisc r (k n) w y t (C (k n)) ω).2)
        (fun v => limG r w y v c ω) (fun n => s n - h n) ht (fun v => ?_) hcontG
        (fun M ε hε => ?_)
      · have := haω (true, some v)
        exact (Prod.tendsto_iff _ _).1 this |>.2
      · obtain ⟨δ, hδ, hev⟩ := L10c2_rise hDk hz (hkt.eventually hz1) hwy rise2 true
          (fun n => C (k n)) (hC.comp hkt) M ε hε
        exact ⟨δ, hδ, hev.mono fun n hn t t' h1 h2 h3 h4 => (hn t t' h1 h2 h3 h4).2⟩
    have hwhole := (Prod.tendsto_iff _ _).1 (haω (false, none)) |>.2
    refine tendsto_nhds_unique (hwhole.congr' ?_) hsq
    filter_upwards [hcut] with n hn
    exact (hn (A (k n)) (C (k n))).2
  rw [hR]
  exact ⟨hcross.1.isGLB, hcross.2, hF, hG, hcontF, hcontG⟩

#print axioms L10c2_holds

end ArwHyper
