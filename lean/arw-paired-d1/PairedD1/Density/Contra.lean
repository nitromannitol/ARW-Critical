/-
The two contradictions for a large window: a bounded nonnegative weak solution of `-½ U'' = g`
with `U 0 ≥ 1` cannot have `g` negative and constant where it is positive, nor `g` positive and
bounded below on the whole window.
-/
import PairedD1.Density.WeakConvex
import Mathlib.Analysis.Convex.Deriv

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

private lemma prim_const (k x : ℝ) : ∫ t in (0 : ℝ)..x, 2 * ∫ _ in (0 : ℝ)..t, k = k * x ^ 2 := by
  have e : (fun t : ℝ => 2 * ∫ _ in (0 : ℝ)..t, k) = fun t => 2 * k * t := by
    funext t
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- A negative constant right side on the positivity set. -/
private lemma case_neg {M p ρ A qa : ℝ} {U : ℝ → ℝ} {a b : ℝ} (hpρ : p < ρ) (hA : 1 ≤ A)
    (hbig : M + 1 < (ρ - p) * (A / 2) ^ 2) (hU : ContinuousOn U (Set.Ioo (-A) A))
    (hb : ∀ x ∈ Set.Ioo (-A) A, 0 ≤ U x ∧ U x ≤ M) (h1 : 1 ≤ U 0)
    (hpos : ∀ x ∈ Set.Ioo (-A) A, 0 < U x → x ∈ Set.Ioo a b)
    (hw : WeakEq a b U (fun x => if 0 < U x then p + qstar qa qa x - ρ else 0)) : False := by
  have hsub : Set.Icc (-(A / 2)) (A / 2) ⊆ Set.Ioo (-A) A := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hUc := hU.mono hsub
  -- the component of the positivity set which contains the origin
  set T1 : Set ℝ := insert (-(A / 2)) (Set.Icc (-(A / 2)) 0 ∩ U ⁻¹' {0}) with hT1
  set T2 : Set ℝ := insert (A / 2) (Set.Icc 0 (A / 2) ∩ U ⁻¹' {0}) with hT2
  have c1 : IsCompact T1 := by
    have hs : Set.Icc (-(A / 2)) 0 ⊆ Set.Icc (-(A / 2)) (A / 2) :=
      Set.Icc_subset_Icc_right (by linarith)
    exact (isCompact_Icc.of_isClosed_subset
      ((hUc.mono hs).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      Set.inter_subset_left).insert _
  have c2 : IsCompact T2 := by
    have hs : Set.Icc 0 (A / 2) ⊆ Set.Icc (-(A / 2)) (A / 2) :=
      Set.Icc_subset_Icc_left (by linarith)
    exact (isCompact_Icc.of_isClosed_subset
      ((hUc.mono hs).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      Set.inter_subset_left).insert _
  obtain ⟨x1, hx1, max1⟩ := c1.exists_isGreatest ⟨_, Set.mem_insert _ _⟩
  obtain ⟨x2, hx2, min2⟩ := c2.exists_isLeast ⟨_, Set.mem_insert _ _⟩
  have r1 : -(A / 2) ≤ x1 := max1 (Set.mem_insert _ _)
  have r2 : x2 ≤ A / 2 := min2 (Set.mem_insert _ _)
  have s1 : x1 < 0 := by
    rcases hx1 with h | ⟨h, h0⟩
    · linarith
    · refine lt_of_le_of_ne h.2 fun e => ?_
      have : U x1 = 0 := h0
      rw [e] at this
      linarith
  have s2 : 0 < x2 := by
    rcases hx2 with h | ⟨h, h0⟩
    · linarith
    · refine lt_of_le_of_ne h.1 fun e => ?_
      have : U x2 = 0 := h0
      rw [← e] at this
      linarith
  have hI : Set.Icc x1 x2 ⊆ Set.Ioo (-A) A := (Set.Icc_subset_Icc r1 r2).trans hsub
  have hUpos : ∀ x ∈ Set.Ioo x1 x2, 0 < U x := by
    intro x hx
    have hxA := hI (Set.Ioo_subset_Icc_self hx)
    refine lt_of_le_of_ne (hb x hxA).1 fun h => ?_
    rcases le_or_gt x 0 with h0 | h0
    · have : x ∈ T1 := Or.inr ⟨⟨by linarith [hx.1], h0⟩, h.symm⟩
      exact absurd (max1 this) (not_le.2 hx.1)
    · have : x ∈ T2 := Or.inr ⟨⟨h0.le, by linarith [hx.2]⟩, h.symm⟩
      exact absurd (min2 this) (not_le.2 hx.2)
  have hIab : Set.Ioo x1 x2 ⊆ Set.Ioo a b := fun x hx =>
    hpos x (hI (Set.Ioo_subset_Icc_self hx)) (hUpos x hx)
  have hw' : WeakEq x1 x2 U (fun _ => p - ρ) := by
    intro f hf hfc hfs
    refine (hw f hf hfc (hfs.trans hIab)).trans (integral_congr_ae ?_)
    filter_upwards [volume.ae_ne qa] with x hx
    by_cases hf0 : f x = 0
    · simp [hf0]
    have hxI := hfs (subset_tsupport f hf0)
    have hq : qstar qa qa x = 0 := by
      unfold qstar
      exact ite_eq_right fun h => hx (le_antisymm h.2 h.1)
    rw [ite_eq_left (hUpos x hxI), hq, add_zero]
  have h12 : x1 < x2 := s1.trans s2
  obtain ⟨c, d, hr⟩ := WeakConvex_repr h12 (hU.mono (Set.Ioo_subset_Icc_self.trans hI))
    (g := fun _ => p - ρ) (K := |p - ρ|) measurable_const (fun _ => le_rfl) hw' 0
  have heq : Set.EqOn U (fun x => c + d * x + (ρ - p) * x ^ 2) (Set.Icc x1 x2) := by
    have h0 : Set.EqOn U (fun x => c + d * x + (ρ - p) * x ^ 2) (Set.Ioo x1 x2) := by
      intro x hx
      rw [hr x hx, prim_const]
      ring
    refine h0.of_subset_closure (hU.mono hI) (by fun_prop) Set.Ioo_subset_Icc_self ?_
    rw [closure_Ioo h12.ne]
  have hM : 0 ≤ M := (hb 0 ⟨by linarith, by linarith⟩).1.trans (hb 0 ⟨by linarith, by linarith⟩).2
  have end1 : c + d * x1 < 1 := by
    have e : U x1 = c + d * x1 + (ρ - p) * x1 ^ 2 := heq ⟨le_rfl, h12.le⟩
    rcases hx1 with h | ⟨_, h0⟩
    · have hle := (hb x1 (hI ⟨le_rfl, h12.le⟩)).2
      have : x1 ^ 2 = (A / 2) ^ 2 := by rw [h]; ring
      rw [this] at e
      linarith
    · have : U x1 = 0 := h0
      have : 0 ≤ (ρ - p) * x1 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith
  have end2 : c + d * x2 < 1 := by
    have e : U x2 = c + d * x2 + (ρ - p) * x2 ^ 2 := heq ⟨h12.le, le_rfl⟩
    rcases hx2 with h | ⟨_, h0⟩
    · have hle := (hb x2 (hI ⟨h12.le, le_rfl⟩)).2
      have : x2 ^ 2 = (A / 2) ^ 2 := by rw [h]
      rw [this] at e
      linarith
    · have : U x2 = 0 := h0
      have : 0 ≤ (ρ - p) * x2 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith
  have e0 : U 0 = c := by
    have := heq (x := 0) ⟨s1.le, s2.le⟩
    simpa using this
  have h3 : (x2 - x1) * c = x2 * (c + d * x1) + (-x1) * (c + d * x2) := by ring
  have h4 : x2 * (c + d * x1) < x2 * 1 := mul_lt_mul_of_pos_left end1 s2
  have h5 : (-x1) * (c + d * x2) < (-x1) * 1 := mul_lt_mul_of_pos_left end2 (by linarith)
  have h6 : (x2 - x1) * 1 ≤ (x2 - x1) * c :=
    mul_le_mul_of_nonneg_left (e0 ▸ h1) (by linarith)
  linarith

/-- A right side bounded below by a positive constant where `U` is positive, on all of the
window. -/
private lemma case_pos {M p ρ A qa qb : ℝ} {U : ℝ → ℝ} (hpρ : ρ < p) (hA : 1 ≤ A)
    (hbig : M + 1 < (p - ρ) * (A / 2) ^ 2) (hU : ContinuousOn U (Set.Ioo (-A) A))
    (hb : ∀ x ∈ Set.Ioo (-A) A, 0 ≤ U x ∧ U x ≤ M) (h1 : 1 ≤ U 0)
    (hw : WeakEq (-A) A U (fun x => if 0 < U x then p + qstar qa qb x - ρ else 0)) : False := by
  have hAA : -A < A := by linarith
  set V : ℝ → ℝ := (Set.Ioo (-A) A).piecewise U (fun _ => 0) with hV
  have hVm : Measurable V :=
    hU.measurable_piecewise continuousOn_const measurableSet_Ioo
  have hVU : ∀ x ∈ Set.Ioo (-A) A, V x = U x := fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  set g : ℝ → ℝ := fun x => if 0 < V x then p + qstar qa qb x - ρ else 0 with hg
  have hqm : Measurable (qstar qa qb) :=
    Measurable.ite measurableSet_Icc measurable_const measurable_const
  have hgm : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_const hVm)
      ((measurable_const.add hqm).sub measurable_const) measurable_const
  have hq : ∀ x, 0 ≤ qstar qa qb x ∧ qstar qa qb x ≤ 2 := by
    intro x
    unfold qstar
    split_ifs <;> norm_num
  have hg0 : ∀ x, 0 ≤ g x := by
    intro x
    simp only [hg]
    split_ifs
    · linarith [(hq x).1]
    · exact le_rfl
  have hgK : ∀ x, |g x| ≤ p - ρ + 2 := by
    intro x
    rw [abs_of_nonneg (hg0 x)]
    simp only [hg]
    split_ifs
    · linarith [(hq x).2]
    · linarith
  have hw' : WeakEq (-A) A U g := by
    intro f hf hfc hfs
    refine (hw f hf hfc hfs).trans (integral_congr_ae (ae_of_all _ fun x => ?_))
    by_cases hf0 : f x = 0
    · simp [hf0]
    simp only [hg, hVU x (hfs (subset_tsupport f hf0))]
  obtain ⟨c, d, hr⟩ := WeakConvex_repr hAA hU hgm hgK hw' 0
  have hgi := WeakConvex_intble hgm hgK
  set G : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s with hG
  have hGc : Continuous G := intervalIntegral.continuous_primitive hgi 0
  have hGc2 : Continuous (fun t => 2 * G t) := continuous_const.mul hGc
  set H : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, 2 * G t with hH
  have hHd : ∀ x, HasDerivAt H (2 * G x) x := fun x =>
    (hGc2.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hdiff : Differentiable ℝ H := fun x => (hHd x).differentiableAt
  have hGsub : ∀ u v, G v - G u = ∫ s in u..v, g s := fun u v =>
    intervalIntegral.integral_interval_sub_left (hgi 0 v) (hgi 0 u)
  have hconv : ConvexOn ℝ Set.univ H := by
    refine Monotone.convexOn_univ_of_deriv hdiff fun u v huv => ?_
    rw [(hHd u).deriv, (hHd v).deriv]
    have : 0 ≤ ∫ s in u..v, g s := intervalIntegral.integral_nonneg huv fun x _ => hg0 x
    linarith [hGsub u v]
  have hH0 : H 0 = 0 := intervalIntegral.integral_same
  have h0A : (0 : ℝ) ∈ Set.Ioo (-A) A := ⟨by linarith, by linarith⟩
  have e0 : U 0 = c := by
    have := hr 0 h0A
    change U 0 = c + d * 0 - H 0 at this
    rw [hH0] at this
    linarith
  -- `U` is concave, so it is positive everywhere
  have hUpos : ∀ x ∈ Set.Ioo (-A) A, 0 < U x := by
    intro x hx
    obtain ⟨z, hz, t, ht0, ht1, hxz⟩ : ∃ z ∈ Set.Ioo (-A) A, ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧
        x = t * z := by
      have hax : |x| < A := abs_lt.2 hx
      set w : ℝ := (|x| + A) / 2 with hw0
      have hw1 : |x| < w := by rw [hw0]; linarith
      have hw2 : w < A := by rw [hw0]; linarith
      have hwpos : 0 < w := lt_of_le_of_lt (abs_nonneg x) hw1
      rcases le_or_gt 0 x with h | h
      · refine ⟨w, ⟨by linarith, hw2⟩, x / w, div_nonneg h hwpos.le, ?_, ?_⟩
        · rw [div_lt_one hwpos]
          exact (le_abs_self x).trans_lt hw1
        · field_simp
      · refine ⟨-w, ⟨by linarith, by linarith⟩, -x / w, div_nonneg (by linarith) hwpos.le,
          ?_, ?_⟩
        · rw [div_lt_one hwpos]
          exact (neg_le_abs x).trans_lt hw1
        · field_simp
    have hc := hconv.2 (Set.mem_univ z) (Set.mem_univ (0 : ℝ)) ht0 (by linarith : 0 ≤ 1 - t)
      (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, hH0] at hc
    rw [← hxz] at hc
    have ex : U x = c + d * x - H x := hr x hx
    have ez : U z = c + d * z - H z := hr z hz
    have hUz := (hb z hz).1
    have key : (1 - t) * U 0 + t * U z ≤ U x := by
      rw [ex, e0, ez, hxz]
      rw [hxz] at hc
      linarith
    have : (1 - t) * 1 ≤ (1 - t) * U 0 := mul_le_mul_of_nonneg_left h1 (by linarith)
    have : 0 ≤ t * U z := mul_nonneg ht0 hUz
    linarith
  -- now the right side is at least `p - ρ`
  set H2 : ℝ → ℝ := fun x => H x - (p - ρ) * x ^ 2 with hH2
  have hH2d : ∀ x, HasDerivAt H2 (2 * G x - 2 * (p - ρ) * x) x := by
    intro x
    have h := (hHd x).sub ((hasDerivAt_pow 2 x).const_mul (p - ρ))
    have e : 2 * G x - (p - ρ) * (((2 : ℕ) : ℝ) * x ^ (2 - 1))
        = 2 * G x - 2 * (p - ρ) * x := by
      push_cast
      ring
    rwa [e] at h
  have hconv2 : ConvexOn ℝ (Set.Ioo (-A) A) H2 := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ioo _ _)
      (fun x _ => (hH2d x).continuousAt.continuousWithinAt)
      (fun x _ => (hH2d x).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ioo]
    intro u hu v hv huv
    rw [(hH2d u).deriv, (hH2d v).deriv]
    have h : ∫ _ in u..v, (p - ρ) ≤ ∫ s in u..v, g s := by
      refine intervalIntegral.integral_mono_on huv intervalIntegrable_const (hgi u v)
        fun x hx => ?_
      have hxA : x ∈ Set.Ioo (-A) A :=
        ⟨lt_of_lt_of_le hu.1 hx.1, lt_of_le_of_lt hx.2 hv.2⟩
      have : 0 < V x := by rw [hVU x hxA]; exact hUpos x hxA
      simp only [hg, ite_eq_left this]
      linarith [(hq x).1]
    rw [intervalIntegral.integral_const, smul_eq_mul, ← hGsub] at h
    linarith
  have hP : A / 2 ∈ Set.Ioo (-A) A := ⟨by linarith, by linarith⟩
  have hN : -(A / 2) ∈ Set.Ioo (-A) A := ⟨by linarith, by linarith⟩
  have hmid := hconv2.2 hN hP (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have e00 : (1 / 2 : ℝ) • (-(A / 2)) + (1 / 2 : ℝ) • (A / 2) = 0 := by
    simp only [smul_eq_mul]
    ring
  rw [e00] at hmid
  simp only [hH2, smul_eq_mul, hH0] at hmid
  have eP : U (A / 2) = c + d * (A / 2) - H (A / 2) := hr _ hP
  have eN : U (-(A / 2)) = c + d * (-(A / 2)) - H (-(A / 2)) := hr _ hN
  have hUP := (hb _ hP).1
  have hUN := (hb _ hN).1
  have hU0 := (hb 0 h0A).2
  have hsq : (-(A / 2)) ^ 2 = (A / 2) ^ 2 := by ring
  rw [hsq] at hmid
  linarith

theorem Contra_holds : Contra := by
  intro p ρ hne M _
  have hk : 0 < |ρ - p| := abs_pos.2 (sub_ne_zero.2 hne.symm)
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * ((M : ℝ) + 1) / |ρ - p|)
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hA : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hbig : (M : ℝ) + 1 < |ρ - p| * (((n + 1 : ℕ) : ℝ) / 2) ^ 2 := by
    rw [div_lt_iff₀ hk] at hn
    set A : ℝ := ((n + 1 : ℕ) : ℝ) with hAdef
    have h2 : (n : ℝ) ≤ A ^ 2 := by
      have : (n : ℝ) ≤ A := by rw [hAdef]; push_cast; linarith
      exact this.trans (le_self_pow₀ hA two_ne_zero)
    have h3 : (n : ℝ) * |ρ - p| ≤ A ^ 2 * |ρ - p| := mul_le_mul_of_nonneg_right h2 hk.le
    have h4 : |ρ - p| * (A / 2) ^ 2 = A ^ 2 * |ρ - p| / 4 := by ring
    rw [h4]
    linarith
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  intro U a b qa qb hU hb h1 _ _ _ _ hpos hw hcase
  rcases hcase with ⟨hpρ, hq⟩ | ⟨hpρ, ha, hb'⟩
  · subst hq
    rw [abs_of_pos (by linarith : 0 < ρ - p)] at hbig
    exact case_neg hpρ hA hbig hU hb h1 hpos hw
  · rw [abs_of_neg (by linarith : ρ - p < 0), neg_sub] at hbig
    subst ha
    rw [hb'] at hw
    exact case_pos hpρ hA hbig hU hb h1 hw

end ArwPaired
