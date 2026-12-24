import PairedD1.Common.ModelMeasure
import PairedD1.RunningMaxima.Statements

/-!
# The first crossing is attained and measurable (lines 1408 to 1413 and 1455)

The position `x + R J(x)` is upper semicontinuous and continuous from the left, and it has a
linear drift because the residual grows at most logarithmically. So the first crossing of a level
is attained, and `x₀ ≤ t` says that the level is approached at rational points below `t`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.RunningMaxima

open ArwHyper ArwHyper.Paths

/-- The deterministic part: a function with a linear drift which is upper semicontinuous and
continuous from the left. -/
private lemma CrossPiece_det (f : ℝ → ℝ) (lam C ℓ : ℝ) (husc : UpperSemicontinuous f)
    (hleft : ∀ a, Tendsto f (𝓝[<] a) (𝓝 (f a))) (hlam : 1 ≤ lam)
    (hdrift : ∀ x, |f x - lam * x| ≤ |x| / 2 + C) :
    {x | ℓ ≤ f x}.Nonempty ∧ BddBelow {x | ℓ ≤ f x} ∧ f (sInf {x | ℓ ≤ f x}) = ℓ ∧
      ∀ t : ℚ, sInf {x | ℓ ≤ f x} ≤ t ↔
        ∀ n : ℕ, ∃ x : ℚ, x < t ∧ ℓ - 1 / ((n : ℝ) + 1) ≤ f x := by
  have hbdd : ∀ ℓ' x, ℓ' ≤ f x → min 0 (2 * (ℓ' - C)) ≤ x := by
    intro ℓ' x hx
    rcases le_or_gt 0 x with h | h
    · exact (min_le_left _ _).trans h
    · have h1 := (abs_le.1 (hdrift x)).2
      rw [abs_of_neg h] at h1
      have h2 : lam * x ≤ 1 * x := mul_le_mul_of_nonpos_right hlam h.le
      exact (min_le_right _ _).trans (by linarith)
  have hne : {x | ℓ ≤ f x}.Nonempty := by
    refine ⟨max 0 (2 * (ℓ + C)), ?_⟩
    have h0 : (0 : ℝ) ≤ max 0 (2 * (ℓ + C)) := le_max_left _ _
    have h1 := (abs_le.1 (hdrift (max 0 (2 * (ℓ + C))))).1
    rw [abs_of_nonneg h0] at h1
    have h2 : 1 * max 0 (2 * (ℓ + C)) ≤ lam * max 0 (2 * (ℓ + C)) :=
      mul_le_mul_of_nonneg_right hlam h0
    have h3 : 2 * (ℓ + C) ≤ max 0 (2 * (ℓ + C)) := le_max_right _ _
    change ℓ ≤ f (max 0 (2 * (ℓ + C)))
    linarith
  have hb : BddBelow {x | ℓ ≤ f x} := ⟨_, fun x hx => hbdd ℓ x hx⟩
  have hclosed : IsClosed {x | ℓ ≤ f x} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hx' : f x < ℓ := not_le.1 hx
    filter_upwards [husc x ℓ hx'] with y hy
    exact not_le.2 hy
  have hmem : ℓ ≤ f (sInf {x | ℓ ≤ f x}) := hclosed.csInf_mem hne hb
  have heq : f (sInf {x | ℓ ≤ f x}) = ℓ := by
    refine le_antisymm ?_ hmem
    refine le_of_tendsto (hleft _) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    by_contra h
    exact absurd (csInf_le hb (show ℓ ≤ f y from (not_le.1 h).le)) (not_le.2 hy)
  refine ⟨hne, hb, heq, fun t => ⟨fun ht n => ?_, fun h => ?_⟩⟩
  · have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h1 : ∀ᶠ y in 𝓝[<] (sInf {x | ℓ ≤ f x}), ℓ - 1 / ((n : ℝ) + 1) < f y :=
      (hleft _).eventually (eventually_gt_nhds (by rw [heq]; linarith))
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h1
    obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show l < sInf {x | ℓ ≤ f x} from hl)
    refine ⟨x, ?_, (hsub ⟨hx1, hx2⟩ : _).le⟩
    exact_mod_cast hx2.trans_le ht
  · set m : ℝ := min 0 (2 * (ℓ - 1 - C)) with hm
    have hpt : ∀ n : ℕ, ∃ x : ℚ, (x : ℝ) ∈ Icc m (t : ℝ) ∧ ℓ - 1 / ((n : ℝ) + 1) ≤ f x := by
      intro n
      obtain ⟨x, hxt, hx⟩ := h n
      refine ⟨x, ⟨hbdd (ℓ - 1) x (le_trans ?_ hx), by exact_mod_cast hxt.le⟩, hx⟩
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      linarith
    have hIne : (Icc m (t : ℝ)).Nonempty := by
      obtain ⟨x, hx, _⟩ := hpt 0
      exact ⟨x, hx⟩
    obtain ⟨z, hz, hmax⟩ := (husc.upperSemicontinuousOn (Icc m (t : ℝ))).exists_isMaxOn hIne
      isCompact_Icc
    have hz' : ℓ ≤ f z := by
      by_contra hcon
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hcon))
      obtain ⟨x, hx, hfx⟩ := hpt n
      have h1 : f x ≤ f z := hmax hx
      linarith
    exact (csInf_le hb hz').trans hz.2

/-- The residual is at most logarithmic in the inputs, at all inputs at once. -/
private lemma CrossPiece_log {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (htail : TailBound P F G q) (x y : ℚ)
    (hxy : x < y) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂P, ∃ n : ℕ, ∀ a c : ℝ, bigger (resid F G x y a c ω)
      ≤ C * q (y - x) * (((n : ℝ) + 1)
          + Real.log (2 + (|a - 0| + |c - 0|) / (((y : ℝ) - x) * q (y - x)))) := by
  obtain ⟨C, hC, h⟩ := htail
  refine ⟨C, hC, ?_⟩
  rw [ae_iff]
  refine le_antisymm ?_ bot_le
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C * Real.exp (-((n : ℝ) + 1)))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
    rw [mul_zero] at h2
    have h3 := ENNReal.tendsto_ofReal h2
    rwa [ENNReal.ofReal_zero] at h3
  refine ge_of_tendsto' hlim fun n => ?_
  refine (measure_mono ?_).trans (h x y hxy 0 0 ((n : ℝ) + 1)
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
  intro ω hω
  simp only [Set.mem_ofPred_eq, not_exists, not_forall, not_le] at hω ⊢
  exact hω n

/-- A logarithm lies below every line of positive slope, up to a constant. -/
private lemma CrossPiece_logline (z M : ℝ) (hz : 0 < z) (hM : 0 < M) :
    Real.log z ≤ z / M + Real.log M := by
  have h := Real.log_le_sub_one_of_pos (div_pos hz hM)
  rw [Real.log_div hz.ne' hM.ne'] at h
  linarith

theorem CrossPiece_holds : CrossPiece := by
  intro hE hD Ω _ P _ F G q κ hU R T hR hRT A₀
  have hfam := hU.family
  obtain ⟨C, hC, hlog⟩ := CrossPiece_log P F G q hfam.tail R T hRT
  have hL : (0 : ℝ) < (T : ℝ) - R := by
    have : (R : ℝ) < T := by exact_mod_cast hRT
    linarith
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hq : 0 < q ((T : ℝ) - R) := hfam.q_pos _ hL
  have hdata := (hD Ω P F G hfam.toMapFamily R T hRT).2
  -- the facts at one sample point
  have hgood : ∀ᵐ ω ∂P, ∀ s b : ℝ,
      let f : ℝ → ℝ := fun x => x + (R : ℝ) * F R T x b ω
      let ℓ : ℝ := s - A₀ * Dq q R
      {x | ℓ ≤ f x}.Nonempty ∧ BddBelow {x | ℓ ≤ f x} ∧ f (sInf {x | ℓ ≤ f x}) = ℓ ∧
        ∀ t : ℚ, sInf {x | ℓ ≤ f x} ≤ t ↔
          ∀ n : ℕ, ∃ x : ℚ, x < t ∧ ℓ - 1 / ((n : ℝ) + 1) ≤ f x := by
    filter_upwards [hlog, hfam.usc R T hRT, hfam.sepCont R T hRT] with ω hlogω husc hsep
    intro s b f ℓ
    obtain ⟨n, hn⟩ := hlogω
    have hfusc : UpperSemicontinuous f := by
      intro x y hy
      have hδ : 0 < (y - f x) / 2 := by linarith
      have h1 := husc.1 (x, b) (F R T x b ω + (y - f x) / 2 / R)
        (lt_add_of_pos_right _ (div_pos hδ hR'))
      have h2 : ∀ᶠ x' in 𝓝 x, F R T x' b ω < F R T x b ω + (y - f x) / 2 / R :=
        (Continuous.prodMk continuous_id continuous_const).continuousAt.eventually h1
      filter_upwards [h2, eventually_lt_nhds (show x < x + (y - f x) / 2 by linarith)]
        with x' hx' hx''
      have h3 := mul_lt_mul_of_pos_left hx' hR'
      rw [mul_add, mul_div_cancel₀ _ hR'.ne'] at h3
      have h4 : f x = x + (R : ℝ) * F R T x b ω := rfl
      change x' + (R : ℝ) * F R T x' b ω < y
      linarith
    have hfleft : ∀ a, Tendsto f (𝓝[<] a) (𝓝 (f a)) := by
      intro a
      have h1 : Tendsto (fun a' => F R T a' b ω) (𝓝[<] a) (𝓝 (F R T a b ω)) :=
        ((hsep a b).2).fst_nhds
      exact (tendsto_id.mono_left nhdsWithin_le_nhds).add (h1.const_mul _)
    set D : ℝ := ((T : ℝ) - R) * q ((T : ℝ) - R) with hDdef
    have hDpos : 0 < D := mul_pos hL hq
    set K : ℝ := C * q ((T : ℝ) - R) with hKdef
    have hK : 0 < K := mul_pos hC hq
    set M : ℝ := 2 * R * K / D + 1 with hMdef
    have hM : 0 < M := by
      have : 0 ≤ 2 * R * K / D := by positivity
      linarith
    have hlam : (1 : ℝ) ≤ 1 + R / ((T : ℝ) - R) := by
      have : (0 : ℝ) ≤ R / ((T : ℝ) - R) := (div_pos hR' hL).le
      linarith
    have hdrift : ∀ x, |f x - (1 + R / ((T : ℝ) - R)) * x| ≤ |x| / 2
        + (R * |b| / ((T : ℝ) - R)
          + R * K * (((n : ℝ) + 1) + (2 + |b| / D) / M + Real.log M)) := by
      intro x
      have h1 := hn x b
      rw [sub_zero, sub_zero] at h1
      have h2 : |F R T x b ω - (x - b) / ((T : ℝ) - R)| ≤ K * (((n : ℝ) + 1)
          + Real.log (2 + (|x| + |b|) / D)) := by
        refine le_trans ?_ h1
        unfold bigger resid
        push_cast
        exact le_max_left _ _
      have hz : (0 : ℝ) < 2 + (|x| + |b|) / D := by
        have : 0 ≤ (|x| + |b|) / D := by positivity
        linarith
      have h3 := CrossPiece_logline _ M hz hM
      have h4 : |F R T x b ω - (x - b) / ((T : ℝ) - R)| ≤ K * (((n : ℝ) + 1)
          + (2 + (|x| + |b|) / D) / M + Real.log M) := by
        refine h2.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
        linarith
      have h5 : f x - (1 + R / ((T : ℝ) - R)) * x
          = R * (F R T x b ω - (x - b) / ((T : ℝ) - R)) - R * b / ((T : ℝ) - R) := by
        change x + (R : ℝ) * F R T x b ω - _ = _
        ring
      have h6 : R * K * (|x| / D / M) ≤ |x| / 2 := by
        have h7 : 2 * R * K ≤ D * M := by
          have : D * M = 2 * R * K + D := by
            rw [hMdef]
            field_simp
          linarith
        rw [div_div, mul_div_assoc', div_le_iff₀ (mul_pos hDpos hM)]
        have := mul_le_mul_of_nonneg_right h7 (abs_nonneg x)
        linarith
      have h8 : R * K * (((n : ℝ) + 1) + (2 + (|x| + |b|) / D) / M + Real.log M)
          = R * K * (((n : ℝ) + 1) + (2 + |b| / D) / M + Real.log M)
            + R * K * (|x| / D / M) := by ring
      rw [h5]
      refine (abs_sub _ _).trans ?_
      have h9 : |R * b / ((T : ℝ) - R)| = R * |b| / ((T : ℝ) - R) := by
        rw [abs_div, abs_mul, abs_of_pos hR', abs_of_pos hL]
      rw [abs_mul, abs_of_pos hR', h9]
      have h10 := mul_le_mul_of_nonneg_left h4 hR'.le
      rw [← mul_assoc, h8] at h10
      linarith
    exact CrossPiece_det f _ _ ℓ hfusc hfleft hlam hdrift
  refine ⟨?_, ?_⟩
  · filter_upwards [hgood] with ω h s b
    have h' := h s b
    exact ⟨h'.1, h'.2.1, h'.2.2.1⟩
  -- the crossing as a function of the data
  classical
  let cond : ℚ → ℝ × ℝ × MapData → Prop := fun t p =>
    ∀ n : ℕ, ∃ x : ℚ, x < t ∧
      p.1 - A₀ * Dq q R - 1 / ((n : ℝ) + 1) ≤ x + (R : ℝ) * (p.2.2.ev x p.2.1).1
  have hcond : ∀ t, MeasurableSet {p | cond t p} := by
    intro t
    have h : {p | cond t p} = ⋂ n : ℕ, ⋃ x : ℚ, ⋃ _ : x < t,
        {p : ℝ × ℝ × MapData | p.1 - A₀ * Dq q R - 1 / ((n : ℝ) + 1)
          ≤ x + (R : ℝ) * (p.2.2.ev x p.2.1).1} := by
      ext p
      simp only [cond, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
    rw [h]
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun x =>
      MeasurableSet.iUnion fun _ => ?_
    refine measurableSet_le ((measurable_fst.sub_const _).sub_const _) ?_
    have hev : Measurable fun p : ℝ × ℝ × MapData => p.2.2.ev x p.2.1 :=
      hE.comp ((measurable_snd.comp measurable_snd).prodMk
        (measurable_const.prodMk (measurable_fst.comp measurable_snd)))
    exact (hev.fst.const_mul _).const_add _
  refine ⟨fun p => (⨅ t : ℚ, if cond t p then ((t : ℝ) : EReal) else ⊤).toReal, ?_, ?_⟩
  · refine measurable_ereal_toReal.comp (Measurable.iInf fun t => ?_)
    exact Measurable.ite (hcond t) measurable_const measurable_const
  · filter_upwards [hgood, hdata] with ω h hev s b
    have h' := h s b
    have hc : ∀ t : ℚ, cond t (s, b, dataOf F G R T ω) ↔ x0 F q A₀ R T s b ω ≤ t := by
      intro t
      refine Iff.trans ?_ (h'.2.2.2 t).symm
      simp only [cond, hev]
    have hinf : (⨅ t : ℚ, if cond t (s, b, dataOf F G R T ω) then ((t : ℝ) : EReal) else ⊤)
        = (x0 F q A₀ R T s b ω : EReal) := by
      refine le_antisymm ?_ (le_iInf fun t => ?_)
      · refine le_of_forall_gt_imp_ge_of_dense fun z hz => ?_
        obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_rat_btwn.1 hz
        have ht : x0 F q A₀ R T s b ω ≤ t := (EReal.coe_lt_coe_iff.1 ht1).le
        refine iInf_le_of_le t ?_
        rw [ite_eq_left ((hc t).2 ht)]
        exact ht2.le
      · split_ifs with ht
        · exact EReal.coe_le_coe_iff.2 ((hc t).1 ht)
        · exact le_top
    change (⨅ t : ℚ, if cond t (s, b, dataOf F G R T ω) then ((t : ℝ) : EReal) else ⊤).toReal = _
    rw [hinf, EReal.toReal_coe]

end ArwHyper.RunningMaxima
