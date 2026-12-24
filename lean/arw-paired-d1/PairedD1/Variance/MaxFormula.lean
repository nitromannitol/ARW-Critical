import PairedD1.Common.ModelMeasure
import PairedD1.Variance.Steps
import PairedD1.Variance.GoodEvent

/-!
The formula with running maxima, `hyperuniformity:le:max`, first claim (lines 1682 to 1695 of the
source): the change of the response on replacing the current interval is, up to an error that is
small in mean square, an integral of differences of `g` over the measure `nu`.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

/-! ### Dyadic points below a real number -/

theorem MaxFormulaPiece_below_lt (a : ℝ) (n : ℕ) : (below a n : ℝ) < a := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  unfold below
  push_cast
  rw [div_lt_iff₀ h2]
  have := Int.ceil_lt_add_one (a * 2 ^ n)
  linarith

theorem MaxFormulaPiece_le_below (a : ℝ) (n : ℕ) : a - (1 / 2 : ℝ) ^ n ≤ below a n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  unfold below
  push_cast
  rw [le_div_iff₀ h2, sub_mul, div_pow, one_pow, one_div_mul_cancel h2.ne']
  have := Int.le_ceil (a * 2 ^ n)
  linarith

theorem MaxFormulaPiece_below_tendsto (a : ℝ) :
    Tendsto (fun n => (below a n : ℝ)) atTop (𝓝 a) := by
  have h : Tendsto (fun n : ℕ => a - (1 / 2 : ℝ) ^ n) atTop (𝓝 (a - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => MaxFormulaPiece_le_below a n) (fun n => (MaxFormulaPiece_below_lt a n).le)

/-- The map is continuous from below at every input pair. -/
def MaxFormulaPiece_FB (d : MapData) : Prop := ∀ a c : ℝ,
  Tendsto (fun p : ℝ × ℝ => d.ev p.1 p.2) (𝓝[Set.Iio a ×ˢ Set.Iio c] (a, c)) (𝓝 (d.ev a c))

theorem MaxFormulaPiece_ev_lim {d : MapData} (hd : MaxFormulaPiece_FB d) (a c s : ℝ) :
    Tendsto (fun n => d.ev (below a n) ((below c n : ℝ) + s)) atTop (𝓝 (d.ev a (c + s))) := by
  refine Tendsto.comp (g := fun p : ℝ × ℝ => d.ev p.1 p.2)
    (f := fun n => ((below a n : ℝ), (below c n : ℝ) + s)) (hd a (c + s))
    (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · exact (MaxFormulaPiece_below_tendsto a).prodMk_nhds
      ((MaxFormulaPiece_below_tendsto c).add_const s)
  · refine Eventually.of_forall fun n => ⟨MaxFormulaPiece_below_lt a n, ?_⟩
    have := MaxFormulaPiece_below_lt c n
    show (below c n : ℝ) + s < c + s
    linarith

/-! ### Shifting the right input of the right map -/

/-- The map with the right input shifted by `c`, centred again. -/
noncomputable def MaxFormulaPiece_shift (l : ℚ) (c : ℝ) (d : MapData) : MapData := fun p =>
  ((d.ev p.1 (p.2 + c)).1 + c / l, (d.ev p.1 (p.2 + c)).2 - c / l)

/-- The map with the right input shifted by `c`. -/
noncomputable def MaxFormulaPiece_rho (c : ℝ) (d : MapData) : MapData := fun p =>
  d.ev p.1 (p.2 + c)

/-- Undoes the centring of a shifted map. -/
noncomputable def MaxFormulaPiece_tau (l : ℚ) (c : ℝ) (d : MapData) : MapData := fun p =>
  ((d p).1 - c / l, (d p).2 + c / l)

theorem MaxFormulaPiece_tau_shift (l : ℚ) (c : ℝ) (d : MapData) :
    MaxFormulaPiece_tau l c (MaxFormulaPiece_shift l c d) = MaxFormulaPiece_rho c d := by
  funext p
  simp only [MaxFormulaPiece_tau, MaxFormulaPiece_shift, MaxFormulaPiece_rho,
    add_sub_cancel_right, sub_add_cancel]

theorem MaxFormulaPiece_shift_ev {d : MapData} (hd : MaxFormulaPiece_FB d) (l : ℚ) (c z w : ℝ) :
    (MaxFormulaPiece_shift l c d).ev z w
      = ((d.ev z (w + c)).1 + c / l, (d.ev z (w + c)).2 - c / l) := by
  have h := MaxFormulaPiece_ev_lim hd z w c
  have h' := (h.fst_nhds.add_const (c / (l : ℝ))).prodMk_nhds (h.snd_nhds.sub_const (c / (l : ℝ)))
  exact h'.limUnder_eq

theorem MaxFormulaPiece_rho_ev {d : MapData} (hd : MaxFormulaPiece_FB d) (c z w : ℝ) :
    (MaxFormulaPiece_rho c d).ev z w = d.ev z (w + c) :=
  (MaxFormulaPiece_ev_lim hd z w c).limUnder_eq

theorem MaxFormulaPiece_shift_shift {d : MapData} (hd : MaxFormulaPiece_FB d)
    (hv : ∀ a c : ℚ, d.ev a c = d (a, c)) (l : ℚ) (c : ℝ) :
    MaxFormulaPiece_shift l c (MaxFormulaPiece_shift l (-c) d) = d := by
  funext p
  have h : (MaxFormulaPiece_shift l (-c) d).ev p.1 ((p.2 : ℝ) + c)
      = ((d p).1 + -c / l, (d p).2 - -c / l) := by
    rw [MaxFormulaPiece_shift_ev hd, add_neg_cancel_right, hv]
  show (((MaxFormulaPiece_shift l (-c) d).ev p.1 ((p.2 : ℝ) + c)).1 + c / l,
    ((MaxFormulaPiece_shift l (-c) d).ev p.1 ((p.2 : ℝ) + c)).2 - c / l) = d p
  rw [h]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem MaxFormulaPiece_ev_meas (hE : EvMeasurableStmt) (x y : ℝ) :
    Measurable fun d : MapData => d.ev x y :=
  hE.comp (measurable_id.prodMk (measurable_const : Measurable fun _ : MapData => (x, y)))

theorem MaxFormulaPiece_shift_meas (hE : EvMeasurableStmt) (l : ℚ) (c : ℝ) :
    Measurable (MaxFormulaPiece_shift l c) := by
  refine Measurable.of_eval fun p => ?_
  exact ((MaxFormulaPiece_ev_meas hE _ _).fst.add_const _).prodMk
    ((MaxFormulaPiece_ev_meas hE _ _).snd.sub_const _)

/-- The shift preserves the law of the map, by invariance of the residual field. -/
theorem MaxFormulaPiece_shift_law (hE : EvMeasurableStmt) {μ : ℚ → Measure MapData} (lw : Laws μ)
    {l : ℚ} (hl : 0 < l) (c : ℝ) :
    MeasurePreserving (MaxFormulaPiece_shift l c) (μ l) (μ l) := by
  refine ⟨MaxFormulaPiece_shift_meas hE l c, ?_⟩
  have hR : ∀ α γ : ℝ, Measurable fun d : MapData => fun p : ℚ × ℚ =>
      residD l d (p.1 + α) (p.2 + γ) := by
    intro α γ
    refine Measurable.of_eval fun p => ?_
    exact ((MaxFormulaPiece_ev_meas hE _ _).fst.sub_const _).prodMk
      ((MaxFormulaPiece_ev_meas hE _ _).snd.sub_const _)
  have hR0 : Measurable fun d : MapData => fun p : ℚ × ℚ => residD l d p.1 p.2 := by
    simpa only [add_zero] using hR 0 0
  set A : (ℚ × ℚ → ℝ × ℝ) → MapData := fun f p =>
    ((f p).1 + ((p.1 : ℝ) - p.2) / l, (f p).2 + ((p.2 : ℝ) - p.1) / l) with hA
  have hAm : Measurable A := by
    refine Measurable.of_eval fun p => ?_
    exact ((measurable_pi_apply p).fst.add_const _).prodMk
      ((measurable_pi_apply p).snd.add_const _)
  have h1 : A ∘ (fun d : MapData => fun p : ℚ × ℚ => residD l d (p.1 + 0) (p.2 + c))
      = MaxFormulaPiece_shift l c := by
    funext d p
    simp only [Function.comp_apply, hA, residD, MaxFormulaPiece_shift, add_zero]
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  have h2 : A ∘ (fun d : MapData => fun p : ℚ × ℚ => residD l d p.1 p.2) =ᵐ[μ l] id := by
    filter_upwards [lw.version l hl] with d hd
    funext p
    simp only [Function.comp_apply, hA, residD, id_eq, hd]
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  rw [← h1, ← Measure.map_map hAm (hR 0 c), lw.invariant l hl 0 c, Measure.map_map hAm hR0,
    Measure.map_congr h2, Measure.map_id]

/-! ### The cut position from a sum which is continuous from the left -/

theorem MaxFormulaPiece_cutPos {d e : MapData} {a w : ℚ} {S : ℝ → ℝ} {r : ℝ}
    (husc : UpperSemicontinuous S) (hleft : ∀ s, Tendsto S (𝓝[<] s) (𝓝 (S s)))
    (hS : ∀ q : ℚ, cutSum d e a w q = S q) (hr : IsGLB {s | 0 ≤ S s} r)
    (hne : {s | 0 ≤ S s}.Nonempty) : cutPos d e a w = r := by
  have hfwd : ∀ q ∈ crossedBy d e a w, ∃ s ≤ (q : ℝ), 0 ≤ S s := by
    rintro q ⟨N, hN⟩
    have hne' : (Set.Icc (-(N : ℝ)) q).Nonempty := by
      obtain ⟨s, h1, h2, _⟩ := hN 0
      refine ⟨(s : ℝ), ?_, by exact_mod_cast h2⟩
      have := (Rat.cast_le (K := ℝ)).mpr h1
      simpa using this
    obtain ⟨z, hz, hmax⟩ := (husc.upperSemicontinuousOn _).exists_isMaxOn hne' isCompact_Icc
    refine ⟨z, hz.2, ?_⟩
    by_contra hneg
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < -S z by linarith)
    obtain ⟨s, h1, h2, h3⟩ := hN n
    have hsm : (s : ℝ) ∈ Set.Icc (-(N : ℝ)) q := by
      refine ⟨?_, by exact_mod_cast h2⟩
      have := (Rat.cast_le (K := ℝ)).mpr h1
      simpa using this
    have h4 : S s ≤ S z := hmax hsm
    rw [hS] at h3
    linarith
  have hbwd : ∀ q : ℚ, ∀ s ≤ (q : ℝ), 0 ≤ S s → q ∈ crossedBy d e a w := by
    intro q s hsq hs
    refine ⟨⌈|s|⌉₊ + 1, fun n => ?_⟩
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hev : ∀ᶠ t in 𝓝[<] s, -(1 / ((n : ℝ) + 1)) < S t :=
      (hleft s).eventually_const_lt (by linarith)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (show max u (s - 1) < s from
      max_lt hu (by linarith))
    have htu : u < (t : ℝ) := (le_max_left _ _).trans_lt ht1
    have hts : s - 1 < (t : ℝ) := (le_max_right _ _).trans_lt ht1
    refine ⟨t, ?_, ?_, ?_⟩
    · have h1 : |s| ≤ (⌈|s|⌉₊ : ℝ) := Nat.le_ceil _
      have h2 := neg_abs_le s
      have h3 : (-((⌈|s|⌉₊ + 1 : ℕ) : ℚ) : ℝ) ≤ (t : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h3
    · have : (t : ℝ) ≤ q := (ht2.le).trans hsq
      exact_mod_cast this
    · have h1 : -(1 / ((n : ℝ) + 1)) < S t := hsub ⟨htu, ht2⟩
      rw [← hS] at h1
      exact h1
  have hI : IsGLB (((↑) : ℚ → ℝ) '' crossedBy d e a w) r := by
    constructor
    · rintro x ⟨q, hq, rfl⟩
      obtain ⟨s, hsq, hs⟩ := hfwd q hq
      exact (hr.1 hs).trans hsq
    · intro b hb
      refine hr.2 fun s hs => ?_
      by_contra hbs
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (not_le.mp hbs)
      exact absurd (hb ⟨q, hbwd q s hq1.le hs, rfl⟩) (not_le.mpr hq2)
  have hIne : (((↑) : ℚ → ℝ) '' crossedBy d e a w).Nonempty := by
    obtain ⟨s, hs⟩ := hne
    obtain ⟨q, hq⟩ := exists_rat_gt s
    exact ⟨(q : ℝ), q, hbwd q s hq.le hs, rfl⟩
  exact hI.csInf_eq hIne

/-! ### Gluing with the right input of the right map shifted -/

theorem MaxFormulaPiece_glue_shift {pb r : MapData} (c : ℝ)
    (hpv : ∀ a c : ℚ, pb.ev a c = pb (a, c))
    (hpl : ∀ a : ℚ, ∀ s : ℝ, Tendsto (fun s' => pb.ev a s') (𝓝[<] s) (𝓝 (pb.ev a s)))
    (hpu : UpperSemicontinuous fun p : ℝ × ℝ => (pb.ev p.1 p.2).2)
    (hrf : MaxFormulaPiece_FB r)
    (hrl : ∀ w : ℚ, ∀ z : ℝ,
      Tendsto (fun z' => r.ev z' ((w : ℝ) + c)) (𝓝[<] z) (𝓝 (r.ev z ((w : ℝ) + c))))
    (hru : UpperSemicontinuous fun p : ℝ × ℝ => (r.ev p.1 p.2).1)
    (hcut : ∀ a w : ℚ, ∃ ρ : ℝ,
      IsGLB {s : ℝ | 0 ≤ (pb.ev a s).2 + (r.ev s ((w : ℝ) + c)).1} ρ ∧
      (pb.ev a ρ).2 + (r.ev ρ ((w : ℝ) + c)).1 = 0 ∧
      (glue pb r).ev a ((w : ℝ) + c) = ((pb.ev a ρ).1, (r.ev ρ ((w : ℝ) + c)).2))
    (hgf : MaxFormulaPiece_FB (glue pb r)) (a : ℝ) :
    (glue pb (MaxFormulaPiece_rho c r)).ev a 0 = (glue pb r).ev a c := by
  have hrat : ∀ a' w : ℚ,
      glue pb (MaxFormulaPiece_rho c r) (a', w) = (glue pb r).ev a' ((w : ℝ) + c) := by
    intro a' w
    obtain ⟨ρ, hglb, hzero, hval⟩ := hcut a' w
    set S : ℝ → ℝ := fun s => (pb.ev a' s).2 + (r.ev s ((w : ℝ) + c)).1 with hSdef
    have husc : UpperSemicontinuous S := by
      have h1 : UpperSemicontinuous fun s : ℝ => (pb.ev a' s).2 :=
        hpu.comp (g := fun s : ℝ => (((a' : ℝ)), s)) (by fun_prop)
      have h2 : UpperSemicontinuous fun s : ℝ => (r.ev s ((w : ℝ) + c)).1 :=
        hru.comp (g := fun s : ℝ => (s, (w : ℝ) + c)) (by fun_prop)
      exact h1.add h2
    have hleft : ∀ s, Tendsto S (𝓝[<] s) (𝓝 (S s)) := fun s =>
      (hpl a' s).snd_nhds.add (hrl w s).fst_nhds
    have hS : ∀ q : ℚ, cutSum pb (MaxFormulaPiece_rho c r) a' w q = S q := by
      intro q
      simp only [cutSum, hSdef, hpv, MaxFormulaPiece_rho]
    have hpos : cutPos pb (MaxFormulaPiece_rho c r) a' w = ρ :=
      MaxFormulaPiece_cutPos husc hleft hS hglb ⟨ρ, hzero.ge⟩
    rw [hval]
    simp only [glue, hpos, MaxFormulaPiece_rho_ev hrf]
  have h := MaxFormulaPiece_ev_lim hgf a 0 c
  rw [zero_add] at h
  have h' : Tendsto (fun n => glue pb (MaxFormulaPiece_rho c r) (below a n, below 0 n)) atTop
      (𝓝 ((glue pb r).ev a c)) :=
    h.congr fun n => (hrat _ _).symm
  exact h'.limUnder_eq

end ArwHyper.Variance

namespace ArwHyper.Variance

/-! ### The running maximum through rational points -/

/-- The supremum of `H + J` over the rational points below `v`. -/
noncomputable def MaxFormulaPiece_sup (pb r : MapData) (a v : ℝ) : EReal :=
  ⨆ q : ℚ, if (q : ℝ) < v then ((sumHJ pb r a q : ℝ) : EReal) else ⊥

noncomputable def MaxFormulaPiece_Mq (pb r : MapData) (a v : ℝ) : ℝ :=
  (MaxFormulaPiece_sup pb r a v).toReal

theorem MaxFormulaPiece_sup_fin {pb r : MapData} {a v : ℝ}
    (hb : BddAbove (sumHJ pb r a '' Set.Iic v)) :
    MaxFormulaPiece_sup pb r a v ≠ ⊥ ∧ MaxFormulaPiece_sup pb r a v ≠ ⊤ ∧
      MaxFormulaPiece_sup pb r a v ≤ ((Mval pb r a v : ℝ) : EReal) := by
  have hle : MaxFormulaPiece_sup pb r a v ≤ ((Mval pb r a v : ℝ) : EReal) := by
    refine iSup_le fun q => ?_
    split_ifs with h
    · exact EReal.coe_le_coe_iff.mpr (le_csSup hb ⟨q, h.le, rfl⟩)
    · exact bot_le
  refine ⟨?_, ne_top_of_le_ne_top (EReal.coe_ne_top _) hle, hle⟩
  obtain ⟨q, hq⟩ := exists_rat_lt v
  have h1 : ((sumHJ pb r a q : ℝ) : EReal) ≤ MaxFormulaPiece_sup pb r a v := by
    refine le_iSup_of_le q ?_
    rw [ite_eq_left hq]
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h1

theorem MaxFormulaPiece_Mq_le {pb r : MapData} {a v : ℝ}
    (hb : BddAbove (sumHJ pb r a '' Set.Iic v)) :
    MaxFormulaPiece_Mq pb r a v ≤ Mval pb r a v := by
  obtain ⟨h1, _, h3⟩ := MaxFormulaPiece_sup_fin hb
  have := EReal.toReal_le_toReal h3 h1 (EReal.coe_ne_top _)
  simpa only [MaxFormulaPiece_Mq, EReal.toReal_coe] using this

theorem MaxFormulaPiece_Mq_eq {pb r : MapData} {a v : ℝ}
    (hb : BddAbove (sumHJ pb r a '' Set.Iic v))
    (hl : ∀ z, Tendsto (sumHJ pb r a) (𝓝[<] z) (𝓝 (sumHJ pb r a z))) :
    MaxFormulaPiece_Mq pb r a v = Mval pb r a v := by
  refine le_antisymm (MaxFormulaPiece_Mq_le hb) ?_
  obtain ⟨h1, h2, _⟩ := MaxFormulaPiece_sup_fin hb
  refine csSup_le (Set.Nonempty.image _ ⟨v, le_refl v⟩) ?_
  rintro x ⟨y, hy, rfl⟩
  have ht : Tendsto (fun n => (below y n : ℝ)) atTop (𝓝[<] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨MaxFormulaPiece_below_tendsto y,
      Eventually.of_forall fun n => MaxFormulaPiece_below_lt y n⟩
  refine le_of_tendsto' ((hl y).comp ht) fun n => ?_
  have hq : (below y n : ℝ) < v := (MaxFormulaPiece_below_lt y n).trans_le hy
  have h3 : ((sumHJ pb r a (below y n) : ℝ) : EReal) ≤ MaxFormulaPiece_sup pb r a v := by
    refine le_iSup_of_le (below y n) ?_
    rw [ite_eq_left hq]
  have := EReal.toReal_le_toReal h3 (EReal.coe_ne_bot _) h2
  simpa only [MaxFormulaPiece_Mq, EReal.toReal_coe, Function.comp_apply] using this

theorem MaxFormulaPiece_Mq_anti {pb r : MapData} {a a' v : ℝ} (haa : a' ≤ a)
    (hanti : ∀ c : ℝ, Antitone fun a => (pb.ev a c).2)
    (hb : BddAbove (sumHJ pb r a '' Set.Iic v)) (hb' : BddAbove (sumHJ pb r a' '' Set.Iic v)) :
    MaxFormulaPiece_Mq pb r a v ≤ MaxFormulaPiece_Mq pb r a' v := by
  refine EReal.toReal_le_toReal ?_ (MaxFormulaPiece_sup_fin hb).1 (MaxFormulaPiece_sup_fin hb').2.1
  refine iSup_mono fun q => ?_
  split_ifs
  · refine EReal.coe_le_coe_iff.mpr ?_
    unfold sumHJ
    have := hanti q haa
    simp only at this
    linarith
  · exact le_rfl

theorem MaxFormulaPiece_Mq_meas (hE : EvMeasurableStmt) :
    Measurable fun x : (MapData × MapData × ℝ) × ℝ =>
      MaxFormulaPiece_Mq x.1.1 x.1.2.1 x.1.2.2 x.2 := by
  refine measurable_ereal_toReal.comp (Measurable.iSup fun q => ?_)
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  refine measurable_coe_real_ereal.comp (Measurable.add ?_ ?_)
  · have : Measurable fun x : (MapData × MapData × ℝ) × ℝ => (x.1.1, (x.1.2.2, (q : ℝ))) := by
      fun_prop
    exact (hE.comp this).snd
  · have : Measurable fun x : (MapData × MapData × ℝ) × ℝ => (x.1.2.1, ((q : ℝ), (0 : ℝ))) := by
      fun_prop
    exact (hE.comp this).fst

/-! ### The sum `H + J` when both residuals are bounded -/

theorem MaxFormulaPiece_sum_bound {K T : ℝ} {k : ℕ} {L1 l : ℚ} {pb r : MapData} (hK : 0 ≤ K)
    (hΛ : 0 ≤ Lg k) (_hL1 : 0 < L1) (_hl : 0 < l) (hL1T : (L1 : ℝ) ≤ T) (hlT : (l : ℝ) ≤ T)
    (hp : GoodAt K k L1 pb) (hr : GoodAt K k l r) (a z : ℝ) :
    |sumHJ pb r a z - ((z - a) / L1 + z / l)|
      ≤ 2 * (K * Real.sqrt T) * (Lg k + Real.log (2 + |a| + |z|)) := by
  have h1 := (goodEvent_resp hp a z).2
  have h2 := (goodEvent_resp hr z 0).1
  rw [abs_zero, add_zero, sub_zero] at h2
  have hza := abs_nonneg a
  have hzz := abs_nonneg z
  have hlog : Real.log (2 + |z|) ≤ Real.log (2 + |a| + |z|) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog0 : 0 ≤ Real.log (2 + |z|) := Real.log_nonneg (by linarith)
  have hlog1 : 0 ≤ Real.log (2 + |a| + |z|) := Real.log_nonneg (by linarith)
  have h3 : K * Real.sqrt L1 * (Lg k + Real.log (2 + |a| + |z|))
      ≤ K * Real.sqrt T * (Lg k + Real.log (2 + |a| + |z|)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL1T) hK)
      (by linarith)
  have h4 : K * Real.sqrt l * (Lg k + Real.log (2 + |z|))
      ≤ K * Real.sqrt T * (Lg k + Real.log (2 + |a| + |z|)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlT) hK) (by linarith)
      (by linarith) (mul_nonneg hK (Real.sqrt_nonneg _))
  have e : sumHJ pb r a z - ((z - a) / L1 + z / l)
      = ((pb.ev a z).2 - (z - a) / L1) + ((r.ev z 0).1 - z / l) := by
    unfold sumHJ
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

theorem MaxFormulaPiece_bdd {K T : ℝ} {k : ℕ} {L1 l : ℚ} {pb r : MapData} (hK : 0 ≤ K)
    (hΛ : 0 ≤ Lg k) (hL1 : 0 < L1) (hl : 0 < l) (hL1T : (L1 : ℝ) ≤ T) (hlT : (l : ℝ) ≤ T)
    (hp : GoodAt K k L1 pb) (hr : GoodAt K k l r) (a v : ℝ) :
    BddAbove (sumHJ pb r a '' Set.Iic v) := by
  have hL1r : (0 : ℝ) < L1 := by exact_mod_cast hL1
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl
  set B : ℝ := K * Real.sqrt T with hBdef
  have hB : 0 ≤ B := mul_nonneg hK (Real.sqrt_nonneg _)
  set m : ℝ := (L1 : ℝ)⁻¹ + (l : ℝ)⁻¹ with hm
  have hm0 : 0 < m := add_pos (inv_pos.mpr hL1r) (inv_pos.mpr hlr)
  set M : ℝ := 2 * B / m + 1 with hM
  have hq : 0 ≤ 2 * B / m := div_nonneg (by linarith) hm0.le
  have hM1 : 1 ≤ M := by rw [hM]; linarith
  have hM0 : 0 < M := by linarith
  have hmM : 2 * B ≤ m * M := by
    rw [hM, mul_add, mul_one, mul_div_cancel₀ _ hm0.ne']
    linarith
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hM1
  refine ⟨|a| / L1 + 2 * B * (Lg k + Real.log (2 + |a|)) + m * |v|
    + 2 * B * Real.log (1 + |v|) + 2 * B + 2 * B * Real.log M, ?_⟩
  rintro x ⟨z, hz, rfl⟩
  have h := (abs_le.mp (MaxFormulaPiece_sum_bound hK hΛ hL1 hl hL1T hlT hp hr a z)).2
  have ha := abs_nonneg a
  have hzz := abs_nonneg z
  have hlog : Real.log (2 + |a| + |z|) ≤ Real.log (2 + |a|) + Real.log (1 + |z|) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hlin : (z - a) / L1 + z / l ≤ |a| / L1 + m * z := by
    have h1 : -a / L1 ≤ |a| / L1 := div_le_div_of_nonneg_right (neg_le_abs a) hL1r.le
    have e : (z - a) / L1 + z / l = -a / L1 + m * z := by rw [hm]; ring
    linarith
  have hkey : m * z + 2 * B * Real.log (1 + |z|)
      ≤ m * |v| + 2 * B * Real.log (1 + |v|) + 2 * B + 2 * B * Real.log M := by
    have hv0 : 0 ≤ Real.log (1 + |v|) := Real.log_nonneg (by linarith [abs_nonneg v])
    rcases le_total 0 z with hz0 | hz0
    · have hzv : |z| ≤ |v| := by
        rw [abs_of_nonneg hz0]
        exact le_trans hz (le_abs_self v)
      have h1 : m * z ≤ m * |v| :=
        mul_le_mul_of_nonneg_left (le_trans hz (le_abs_self v)) hm0.le
      have h2 : Real.log (1 + |z|) ≤ Real.log (1 + |v|) :=
        Real.log_le_log (by linarith) (by linarith)
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * B by linarith)
      have h4 := mul_nonneg (show 0 ≤ 2 * B by linarith) hlM
      linarith
    · have hw : |z| = -z := abs_of_nonpos hz0
      have h1 : Real.log (1 + |z|) ≤ (1 + |z|) / M + Real.log M := by
        have h2 := Real.log_le_sub_one_of_pos (div_pos (show 0 < 1 + |z| by positivity) hM0)
        rw [Real.log_div (by positivity) hM0.ne'] at h2
        linarith
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * B by linarith)
      have h4 : 2 * B * ((1 + |z|) / M) ≤ 2 * B + m * |z| := by
        rw [mul_div_assoc', div_le_iff₀ hM0]
        have h5 := mul_le_mul_of_nonneg_right hmM hzz
        have h6 := mul_le_mul_of_nonneg_left hM1 (show 0 ≤ 2 * B by linarith)
        have h7 := mul_nonneg (mul_nonneg hm0.le hzz) hM0.le
        nlinarith
      have h8 := mul_nonneg hm0.le (abs_nonneg v)
      have h9 := mul_nonneg (show 0 ≤ 2 * B by linarith) hv0
      rw [hw] at h3 h4
      rw [hw]
      nlinarith
  have h10 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * B by linarith)
  nlinarith

theorem MaxFormulaPiece_log_sqrt {w : ℝ} (hw : 1 ≤ w) : Real.log (3 + w) ≤ 4 * Real.sqrt w := by
  have h0 : (0 : ℝ) < 3 + w := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h0)
  rw [Real.log_sqrt h0.le] at h1
  have h2 : Real.sqrt (3 + w) ≤ 2 * Real.sqrt w := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  linarith

/-- The window: the sum is negative left of `-Log ^ 10`, it reaches the level at
`Log ^ 10 / 2`, and the mass of the window is at most `Log ^ 20`. -/
theorem MaxFormulaPiece_window {K T δ : ℝ} {k : ℕ} {L1 l : ℚ} {pb r : MapData} (hK : 0 ≤ K)
    (hL1 : 0 < L1) (hl : 0 < l) (hL1T : (L1 : ℝ) ≤ T) (hlT : (l : ℝ) ≤ T)
    (hp : GoodAt K k L1 pb) (hr : GoodAt K k l r) (hδ : δ ≤ 1)
    (hΛ1 : 10 * (K * Real.sqrt T) + 3 ≤ Lg k) (hΛ2 : T * (2 + 10 * (K * Real.sqrt T)) ≤ Lg k)
    (hΛ3 : 5 * T * (K * Real.sqrt T) < Lg k)
    (hi1 : (Lg k ^ 4)⁻¹ ≤ (L1 : ℝ)) (hi2 : (Lg k ^ 4)⁻¹ ≤ (l : ℝ))
    {a c : ℝ} (ha : a ∈ Set.Icc 0 δ) (hc : c ∈ Set.Icc 0 δ) :
    (∀ z ≤ -(Lg k ^ 10), sumHJ pb r a z < 0) ∧
      c / l ≤ sumHJ pb r a (Lg k ^ 10 / 2) ∧
      (r.ev (-(Lg k ^ 10)) 0).2 - (r.ev (Lg k ^ 10) 0).2 ≤ Lg k ^ 20 := by
  set B : ℝ := K * Real.sqrt T with hBdef
  have hB : 0 ≤ B := mul_nonneg hK (Real.sqrt_nonneg _)
  set Λ : ℝ := Lg k with hΛdef
  have hΛ : 1 ≤ Λ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hL1r : (0 : ℝ) < L1 := by exact_mod_cast hL1
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl
  have hT : (0 : ℝ) < T := hlr.trans_le hlT
  have ha0 : 0 ≤ a := ha.1
  have ha1 : a ≤ 1 := ha.2.trans hδ
  have hc0 : 0 ≤ c := hc.1
  have hc1 : c ≤ 1 := hc.2.trans hδ
  have hi1' : (L1 : ℝ)⁻¹ ≤ Λ ^ 4 := inv_le_of_inv_le₀ (by positivity) hi1
  have hi2' : (l : ℝ)⁻¹ ≤ Λ ^ 4 := inv_le_of_inv_le₀ (by positivity) hi2
  have hΛ10 : 1 ≤ Λ ^ 10 := one_le_pow₀ hΛ
  have hsum := fun z => abs_le.mp
    (MaxFormulaPiece_sum_bound hK (hΛ0.le) hL1 hl hL1T hlT hp hr a z)
  have hlogz : ∀ z : ℝ, Real.log (2 + |a| + |z|) ≤ Real.log (3 + |z|) := by
    intro z
    have h1 : |a| ≤ 1 := by rw [abs_of_nonneg ha0]; exact ha1
    exact Real.log_le_log (by positivity) (by linarith)
  have hsqrt : Real.sqrt (Λ ^ 10) = Λ ^ 5 := by
    rw [show Λ ^ 10 = (Λ ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hΛ5 : Λ ≤ Λ ^ 5 := le_self_pow₀ hΛ (by norm_num)
  refine ⟨fun z hz => ?_, ?_, ?_⟩
  · set w : ℝ := -z with hw
    have hwΛ : Λ ^ 10 ≤ w := by linarith
    have hw1 : 1 ≤ w := hΛ10.trans hwΛ
    have hw0 : 0 ≤ w := by linarith
    have habs : |z| = w := by rw [hw]; exact abs_of_nonpos (by linarith)
    have hs5 : Λ ^ 5 ≤ Real.sqrt w := by
      rw [← hsqrt]
      exact Real.sqrt_le_sqrt hwΛ
    have hsw : Λ ≤ Real.sqrt w := hΛ5.trans hs5
    have hs0 : 0 < Real.sqrt w := Real.sqrt_pos.mpr (by linarith)
    have hmain : T * B * (Λ + Real.log (3 + w)) < w := by
      have h1 := MaxFormulaPiece_log_sqrt hw1
      have h2 : T * B * (Λ + Real.log (3 + w)) ≤ 5 * T * B * Real.sqrt w := by
        have := mul_le_mul_of_nonneg_left (show Λ + Real.log (3 + w) ≤ 5 * Real.sqrt w by
          linarith) (mul_nonneg hT.le hB)
        nlinarith
      have h3 : 5 * T * B * Real.sqrt w < Real.sqrt w * Real.sqrt w :=
        mul_lt_mul_of_pos_right (hΛ3.trans_le hsw) hs0
      rw [Real.mul_self_sqrt hw0] at h3
      linarith
    have hlin : (z - a) / L1 + z / l ≤ -(2 * w / T) := by
      have h1 : (z - a) / L1 ≤ -(w / T) := by
        have e : (z - a) / L1 = -((w + a) / L1) := by rw [hw]; ring
        have h2 : w / T ≤ (w + a) / L1 := by
          rw [div_le_div_iff₀ hT hL1r]
          exact mul_le_mul (by linarith) hL1T hL1r.le (by linarith)
        linarith
      have h3 : z / l ≤ -(w / T) := by
        have e : z / l = -(w / l) := by rw [hw]; ring
        have h2 : w / T ≤ w / l := div_le_div_of_nonneg_left hw0 hlr hlT
        linarith
      have e : -(2 * w / T) = -(w / T) + -(w / T) := by ring
      linarith
    have h4 : 2 * B * (Λ + Real.log (2 + |a| + |z|)) < 2 * w / T := by
      have h5 := hlogz z
      rw [habs] at h5 ⊢
      rw [lt_div_iff₀ hT]
      have h6 := mul_le_mul_of_nonneg_left (show Λ + Real.log (2 + |a| + w)
        ≤ Λ + Real.log (3 + w) by linarith) (mul_nonneg hT.le hB)
      nlinarith
    have h7 := (hsum z).2
    linarith
  · set h : ℝ := Λ ^ 10 / 2 with hh
    have hh0 : 0 ≤ h := by positivity
    have habs : |h| = h := abs_of_nonneg hh0
    have hlog : Real.log (2 + |a| + |h|) ≤ 4 * Λ ^ 5 := by
      refine (hlogz h).trans ?_
      rw [habs]
      have h1 : Real.log (3 + h) ≤ Real.log (3 + Λ ^ 10) :=
        Real.log_le_log (by linarith) (by rw [hh]; linarith)
      have h2 := MaxFormulaPiece_log_sqrt hΛ10
      rw [hsqrt] at h2
      exact h1.trans h2
    have h1 : c / l ≤ Λ ^ 4 := by
      rw [div_eq_mul_inv]
      have := mul_le_mul hc1 hi2' (inv_nonneg.mpr hlr.le) zero_le_one
      linarith
    have h2 : h / T ≤ h / L1 := div_le_div_of_nonneg_left hh0 hL1r hL1T
    have h3 : h / T ≤ h / l := div_le_div_of_nonneg_left hh0 hlr hlT
    have h4 : a / L1 ≤ Λ ^ 4 := by
      rw [div_eq_mul_inv]
      have := mul_le_mul ha1 hi1' (inv_nonneg.mpr hL1r.le) zero_le_one
      linarith
    have h5 : 2 * Λ ^ 4 + 10 * B * Λ ^ 5 ≤ 2 * h / T := by
      rw [hh, le_div_iff₀ hT]
      have h6 : Λ ^ 4 ≤ Λ ^ 5 := pow_le_pow_right₀ hΛ (by norm_num)
      have h7 : (2 + 10 * B) * T * Λ ^ 5 ≤ Λ * Λ ^ 5 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h8 : Λ * Λ ^ 5 ≤ Λ ^ 10 := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hΛ (by norm_num)
      have h9 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * T by linarith)
      nlinarith
    have h10 := (hsum h).1
    have h11 : 2 * B * (Λ + Real.log (2 + |a| + |h|)) ≤ 10 * B * Λ ^ 5 := by
      have := mul_le_mul_of_nonneg_left (show Λ + Real.log (2 + |a| + |h|) ≤ 5 * Λ ^ 5 by
        linarith) (show 0 ≤ 2 * B by linarith)
      linarith
    have e : (h - a) / L1 + h / l = h / L1 - a / L1 + h / l := by ring
    have e' : 2 * h / T = h / T + h / T := by ring
    linarith
  · have h1 := (goodEvent_resp hr (-(Λ ^ 10)) 0).2
    have h2 := (goodEvent_resp hr (Λ ^ 10) 0).2
    have hV : |Λ ^ 10| = Λ ^ 10 := abs_of_nonneg (by positivity)
    rw [abs_neg, hV, abs_zero, add_zero, ← hΛdef] at h1
    rw [hV, abs_zero, add_zero, ← hΛdef] at h2
    have hlog : Real.log (2 + Λ ^ 10) ≤ 4 * Λ ^ 5 := by
      have h3 : Real.log (2 + Λ ^ 10) ≤ Real.log (3 + Λ ^ 10) :=
        Real.log_le_log (by positivity) (by linarith)
      have h4 := MaxFormulaPiece_log_sqrt hΛ10
      rw [hsqrt] at h4
      exact h3.trans h4
    have hlog0 : 0 ≤ Real.log (2 + Λ ^ 10) := Real.log_nonneg (by linarith)
    have h5 : K * Real.sqrt l * (Λ + Real.log (2 + Λ ^ 10)) ≤ B * (5 * Λ ^ 5) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlT) hK) (by linarith)
        (by linarith) hB
    have h6 : Λ ^ 10 / l ≤ Λ ^ 14 := by
      rw [div_eq_mul_inv, show Λ ^ 14 = Λ ^ 10 * Λ ^ 4 by ring]
      exact mul_le_mul_of_nonneg_left hi2' (by positivity)
    have h7 : 2 * Λ ^ 14 + 10 * B * Λ ^ 5 ≤ Λ ^ 20 := by
      have h8 : Λ ^ 5 ≤ Λ ^ 14 := pow_le_pow_right₀ hΛ (by norm_num)
      have h9 : (2 + 10 * B) * Λ ^ 14 ≤ Λ * Λ ^ 14 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h10 : Λ * Λ ^ 14 ≤ Λ ^ 20 := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hΛ (by norm_num)
      have h11 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 10 * B by linarith)
      linarith
    have h12 := (abs_le.mp h1).2
    have h13 := (abs_le.mp h2).1
    have e1 : (-(Λ ^ 10) - 0) / (l : ℝ) = -(Λ ^ 10 / l) := by ring
    have e2 : (0 - -(Λ ^ 10)) / (l : ℝ) = Λ ^ 10 / l := by ring
    have e3 : (0 - Λ ^ 10) / (l : ℝ) = -(Λ ^ 10 / l) := by ring
    rw [e2] at h12
    rw [e3] at h13
    linarith

end ArwHyper.Variance

namespace ArwHyper.Variance

/-! ### The measure `nu` as a kernel -/

/-- `Z z = G_R(z, 0)` is nonincreasing and continuous from the left. -/
def MaxFormulaPiece_Reg (r : MapData) : Prop :=
  Antitone (fun z => (r.ev z 0).2) ∧
    ∀ z, Tendsto (fun z' => (r.ev z' 0).2) (𝓝[<] z) (𝓝 ((r.ev z 0).2))

theorem MaxFormulaPiece_muZ {r : MapData} (hr : MaxFormulaPiece_Reg r) (u v : ℝ) :
    muZ r (Set.Ico u v) = ENNReal.ofReal ((r.ev u 0).2 - (r.ev v 0).2) := by
  have h : Monotone fun z => -(r.ev z 0).2 := fun x y hxy => neg_le_neg (hr.1 hxy)
  have hleft : ∀ x : ℝ, Function.leftLim h.stieltjesFunction x = -(r.ev x 0).2 := by
    intro x
    have h1 : Function.leftLim (fun z => -(r.ev z 0).2) x = -(r.ev x 0).2 :=
      leftLim_eq_of_tendsto (hr.2 x).neg
    have h2 : ⇑h.stieltjesFunction = Function.rightLim fun z => -(r.ev z 0).2 :=
      funext fun z => h.stieltjesFunction_eq z
    rw [h2, leftLim_rightLim, h1]
    rw [h1]
    exact (hr.2 x).neg
  unfold muZ
  rw [dite_eq_left h, StieltjesFunction.measure_Ico, hleft, hleft]
  congr 1
  ring

open Classical in
/-- `nu`, set to `0` on a measurable set containing the maps that are not regular. -/
noncomputable def MaxFormulaPiece_kap (N0 : Set MapData) (L : ℝ) (r : MapData) : Measure ℝ :=
  if r ∈ N0 then 0 else nu L r

theorem MaxFormulaPiece_kap_univ {N0 : Set MapData} {L : ℝ} (r : MapData) :
    MaxFormulaPiece_kap N0 L r Set.univ ≤ ENNReal.ofReal (L ^ 20) := by
  unfold MaxFormulaPiece_kap nu
  split_ifs with h1 h2
  · simp
  · rw [Measure.restrict_apply_univ]
    exact h2
  · simp

theorem MaxFormulaPiece_kap_Ico {N0 : Set MapData} {L : ℝ}
    (hreg : ∀ r ∉ N0, MaxFormulaPiece_Reg r) (r : MapData) (hr : r ∉ N0) (u v : ℝ) :
    MaxFormulaPiece_kap N0 L r (Set.Ico u v)
      = if ENNReal.ofReal ((r.ev (-(L ^ 10)) 0).2 - (r.ev (L ^ 10) 0).2)
            ≤ ENNReal.ofReal (L ^ 20)
        then ENNReal.ofReal ((r.ev (max u (-(L ^ 10))) 0).2 - (r.ev (min v (L ^ 10)) 0).2)
        else 0 := by
  unfold MaxFormulaPiece_kap nu
  rw [ite_eq_right hr, MaxFormulaPiece_muZ (hreg r hr)]
  split_ifs with h
  · rw [Measure.restrict_apply measurableSet_Ico, Set.Ico_inter_Ico,
      MaxFormulaPiece_muZ (hreg r hr)]
  · simp

theorem MaxFormulaPiece_kap_meas (hE : EvMeasurableStmt) {N0 : Set MapData} {L : ℝ}
    (hN0 : MeasurableSet N0) (hreg : ∀ r ∉ N0, MaxFormulaPiece_Reg r) :
    Measurable (MaxFormulaPiece_kap N0 L) := by
  classical
  have hZ : ∀ x : ℝ, Measurable fun r : MapData => (r.ev x 0).2 := fun x =>
    (MaxFormulaPiece_ev_meas hE x 0).snd
  have : ∀ r, IsFiniteMeasure (MaxFormulaPiece_kap N0 L r) := fun r =>
    ⟨(MaxFormulaPiece_kap_univ r).trans_lt ENNReal.ofReal_lt_top⟩
  have hset : MeasurableSet {r : MapData |
      ENNReal.ofReal ((r.ev (-(L ^ 10)) 0).2 - (r.ev (L ^ 10) 0).2) ≤ ENNReal.ofReal (L ^ 20)} :=
    measurableSet_le (ENNReal.measurable_ofReal.comp ((hZ _).sub (hZ _))) measurable_const
  have hIco : ∀ u v : ℝ, Measurable fun r => MaxFormulaPiece_kap N0 L r (Set.Ico u v) := by
    intro u v
    have e : (fun r => MaxFormulaPiece_kap N0 L r (Set.Ico u v)) = fun r =>
        if r ∈ N0 then 0 else
          if ENNReal.ofReal ((r.ev (-(L ^ 10)) 0).2 - (r.ev (L ^ 10) 0).2)
              ≤ ENNReal.ofReal (L ^ 20)
          then ENNReal.ofReal ((r.ev (max u (-(L ^ 10))) 0).2 - (r.ev (min v (L ^ 10)) 0).2)
          else 0 := by
      funext r
      by_cases hr : r ∈ N0
      · simp [MaxFormulaPiece_kap, hr]
      · rw [ite_eq_right hr, MaxFormulaPiece_kap_Ico hreg r hr]
    rw [e]
    exact Measurable.ite hN0 measurable_const
      (Measurable.ite hset (ENNReal.measurable_ofReal.comp ((hZ _).sub (hZ _))) measurable_const)
  have huniv : Measurable fun r => MaxFormulaPiece_kap N0 L r Set.univ := by
    have e : (fun r => MaxFormulaPiece_kap N0 L r Set.univ) = fun r =>
        if r ∈ N0 then 0 else
          if ENNReal.ofReal ((r.ev (-(L ^ 10)) 0).2 - (r.ev (L ^ 10) 0).2)
              ≤ ENNReal.ofReal (L ^ 20)
          then ENNReal.ofReal ((r.ev (-(L ^ 10)) 0).2 - (r.ev (L ^ 10) 0).2)
          else 0 := by
      funext r
      by_cases hr : r ∈ N0
      · simp [MaxFormulaPiece_kap, hr]
      · rw [ite_eq_right hr]
        unfold MaxFormulaPiece_kap nu
        rw [ite_eq_right hr, MaxFormulaPiece_muZ (hreg r hr)]
        split_ifs with h
        · rw [Measure.restrict_apply_univ, MaxFormulaPiece_muZ (hreg r hr)]
        · simp
    rw [e]
    exact Measurable.ite hN0 measurable_const
      (Measurable.ite hset (ENNReal.measurable_ofReal.comp ((hZ _).sub (hZ _))) measurable_const)
  exact Measurable.measure_of_isPiSystem (borel_eq_generateFrom_Ico ℝ ▸ BorelSpace.measurable_eq)
    (isPiSystem_Ico (id : ℝ → ℝ) id) (by
      rintro s ⟨u, v, _, rfl⟩
      exact hIco u v) huniv

/-! ### The function `g` averaged against `nu` -/

theorem MaxFormulaPiece_gcut_meas (l δ : ℝ) : Measurable (gcut l δ) := by
  unfold gcut
  fun_prop

theorem MaxFormulaPiece_gcut_mem (l δ y : ℝ) : gcut l δ y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem MaxFormulaPiece_gcut_mono {l δ : ℝ} (hl : 0 ≤ l) (hδ : 0 ≤ δ) : Monotone (gcut l δ) := by
  intro x y h
  unfold gcut
  exact min_le_min le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hl) hδ))

/-- The uniform law on `[0, δ]`. -/
noncomputable def MaxFormulaPiece_U (δ : ℝ) : Measure ℝ :=
  (ENNReal.ofReal δ)⁻¹ • volume.restrict (Set.Icc 0 δ)

theorem MaxFormulaPiece_U_prob {δ : ℝ} (hδ : 0 < δ) :
    IsProbabilityMeasure (MaxFormulaPiece_U δ) := by
  constructor
  rw [MaxFormulaPiece_U, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
    sub_zero, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hδ).ne' ENNReal.ofReal_ne_top]

theorem MaxFormulaPiece_U_integral {δ : ℝ} (hδ : 0 < δ) (f : ℝ → ℝ) :
    ∫ x, f x ∂MaxFormulaPiece_U δ = δ⁻¹ * ∫ x in Set.Icc 0 δ, f x := by
  rw [MaxFormulaPiece_U, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hδ.le, smul_eq_mul]

theorem MaxFormulaPiece_U_ae {δ : ℝ} : ∀ᵐ x ∂MaxFormulaPiece_U δ, x ∈ Set.Icc 0 δ :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

theorem MaxFormulaPiece_U_countable {δ : ℝ} {s : Set ℝ} (hs : s.Countable) :
    MaxFormulaPiece_U δ s = 0 := by
  rw [MaxFormulaPiece_U, Measure.smul_apply,
    Measure.restrict_le_self.absolutelyContinuous (hs.measure_zero volume), smul_zero]

/-- The uniform law gives `(-inf, y]` the mass `min 1 (max 0 (y / δ))`. -/
theorem MaxFormulaPiece_U_Iic {δ : ℝ} (hδ : 0 < δ) {l : ℝ} (hl : 0 < l) (y : ℝ) :
    (MaxFormulaPiece_U δ).real {c | c / l ≤ y} = gcut l δ y := by
  have hset : {c : ℝ | c / l ≤ y} = Set.Iic (l * y) := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    rw [div_le_iff₀ hl, mul_comm]
  have hI : Set.Iic (l * y) ∩ Set.Icc 0 δ = Set.Icc 0 (min δ (l * y)) := by
    ext c
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
    tauto
  rw [hset, measureReal_def, MaxFormulaPiece_U, Measure.smul_apply,
    Measure.restrict_apply measurableSet_Iic, hI, Real.volume_Icc, sub_zero, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hδ.le,
    ENNReal.toReal_ofReal', gcut]
  rcases le_total (l * y) 0 with h | h
  · have h1 : min δ (l * y) ≤ 0 := (min_le_right _ _).trans h
    have h2 : l * y / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hδ.le
    rw [max_eq_right h1, max_eq_left h2, mul_zero, min_eq_right zero_le_one]
  · have h1 : 0 ≤ min δ (l * y) := le_min hδ.le h
    have h2 : 0 ≤ l * y / δ := div_nonneg h hδ.le
    rw [max_eq_left h1, max_eq_right h2, mul_min_of_nonneg _ _ (inv_nonneg.mpr hδ.le),
      inv_mul_cancel₀ hδ.ne', inv_mul_eq_div]

/-! ### Two inequalities for integrals -/

theorem MaxFormulaPiece_jensen {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {f : α → ℝ} (hf : AEStronglyMeasurable f P) :
    ENNReal.ofReal ((∫ x, f x ∂P) ^ 2) ≤ ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P := by
  by_cases htop : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P = ⊤
  · rw [htop]
    exact le_top
  have hsq : Integrable (fun x => f x ^ 2) P :=
    (lintegral_ofReal_ne_top_iff_integrable (hf.pow 2)
      (Eventually.of_forall fun x => sq_nonneg (f x))).mp htop
  have h2 : MemLp f 2 P := (memLp_two_iff_integrable_sq hf).mpr hsq
  rw [← ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun x => sq_nonneg (f x))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := variance_nonneg f P
  rw [variance_eq_sub h2] at h3
  simp only [Pi.pow_apply] at h3
  linarith

theorem MaxFormulaPiece_quartic (a b c : ℝ) :
    (a + b + c) ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  have h1 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  have h2 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (a ^ 2 - c ^ 2)]
  have h3 := pow_le_pow_left₀ (sq_nonneg (a + b + c)) h1 2
  nlinarith

/-- Integrability for almost every first variable from a bound on fourth moments. -/
theorem MaxFormulaPiece_int3 {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (P : Measure α) (R : Measure β) (U : Measure γ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure R] [IsProbabilityMeasure U] {f : α → β → γ → ℝ}
    (hf : Measurable fun q : (α × β) × γ => f q.1.1 q.1.2 q.2) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ᵐ u ∂U, ∫⁻ x, ENNReal.ofReal (f x.1 x.2 u ^ 4) ∂(P.prod R) ≤ C) :
    ∀ᵐ a ∂P, Integrable (fun z : β × γ => f a z.1 z.2) (R.prod U) := by
  set F : α × β × γ → ℝ≥0∞ := fun q => ENNReal.ofReal (f q.1 q.2.1 q.2.2 ^ 4) with hF
  have hf' : Measurable fun q : α × β × γ => f q.1 q.2.1 q.2.2 :=
    hf.comp (MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ)).symm.measurable
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp (hf'.pow_const 4)
  have htot : ∫⁻ q, F q ∂P.prod (R.prod U) ≤ C := by
    rw [← (measurePreserving_prodAssoc P R U).lintegral_comp hFm,
      lintegral_prod_symm' _ (show Measurable fun q : (α × β) × γ =>
        F (MeasurableEquiv.prodAssoc q) from hFm.comp MeasurableEquiv.prodAssoc.measurable)]
    calc ∫⁻ u, ∫⁻ x, F (MeasurableEquiv.prodAssoc (x, u)) ∂P.prod R ∂U
        ≤ ∫⁻ _, C ∂U := lintegral_mono_ae h
      _ = C := by rw [lintegral_const, measure_univ, mul_one]
  rw [lintegral_prod _ hFm.aemeasurable] at htot
  have hfin : ∀ᵐ a ∂P, (∫⁻ z, F (a, z) ∂(R.prod U)) < ⊤ :=
    ae_lt_top hFm.lintegral_prod_right' (ne_top_of_le_ne_top hC htot)
  filter_upwards [hfin] with a ha
  have hm : Measurable fun z : β × γ => f a z.1 z.2 :=
    hf'.comp (measurable_const.prodMk measurable_id)
  have h4 : Integrable (fun z : β × γ => f a z.1 z.2 ^ 4) (R.prod U) :=
    (lintegral_ofReal_ne_top_iff_integrable (hm.pow_const 4).aestronglyMeasurable
      (Eventually.of_forall fun z => by positivity)).mp ha.ne
  refine Integrable.mono' (h4.add (integrable_const 1)) hm.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  have h1 := sq_nonneg (|f a z.1 z.2| - 1)
  have h2 := sq_nonneg (f a z.1 z.2 ^ 2 - 1)
  have h3 := sq_abs (f a z.1 z.2)
  nlinarith

end ArwHyper.Variance

namespace ArwHyper.Variance

/-! ### The estimate at one step -/

/-- `H(a)`, the integral of `g` of the running maximum against `nu`. -/
noncomputable def MaxFormulaPiece_H (κ : Kernel MapData ℝ) (l δ : ℝ) (pb r : MapData) (a : ℝ) : ℝ :=
  ∫ v, gcut l δ (MaxFormulaPiece_Mq pb r a v) ∂κ r

/-- The mass of the set where the running maximum has reached the level `c / l`. -/
noncomputable def MaxFormulaPiece_Y (κ : Kernel MapData ℝ) (l : ℝ) (pb r : MapData) (a c : ℝ) : ℝ :=
  (κ r).real {v | c / l ≤ MaxFormulaPiece_Mq pb r a v}

theorem MaxFormulaPiece_H_meas (hE : EvMeasurableStmt) (κ : Kernel MapData ℝ) [IsFiniteKernel κ]
    (l δ : ℝ) : Measurable fun x : MapData × MapData × ℝ =>
      MaxFormulaPiece_H κ l δ x.1 x.2.1 x.2.2 := by
  have hf : StronglyMeasurable fun y : (MapData × MapData × ℝ) × ℝ =>
      gcut l δ (MaxFormulaPiece_Mq y.1.1 y.1.2.1 y.1.2.2 y.2) :=
    ((MaxFormulaPiece_gcut_meas l δ).comp (MaxFormulaPiece_Mq_meas hE)).stronglyMeasurable
  exact (StronglyMeasurable.integral_kernel_prod_right'
    (κ := κ.comap (fun x : MapData × MapData × ℝ => x.2.1) measurable_snd.fst) hf).measurable

theorem MaxFormulaPiece_Y_meas (hE : EvMeasurableStmt) (κ : Kernel MapData ℝ) [IsFiniteKernel κ]
    (l : ℝ) : Measurable fun x : MapData × MapData × ℝ × ℝ =>
      MaxFormulaPiece_Y κ l x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hf : MeasurableSet {y : (MapData × MapData × ℝ × ℝ) × ℝ |
      y.1.2.2.2 / l ≤ MaxFormulaPiece_Mq y.1.1 y.1.2.1 y.1.2.2.1 y.2} := by
    refine measurableSet_le (by fun_prop) ?_
    have : Measurable fun y : (MapData × MapData × ℝ × ℝ) × ℝ =>
        ((y.1.1, y.1.2.1, y.1.2.2.1), y.2) := by fun_prop
    exact (MaxFormulaPiece_Mq_meas hE).comp this
  exact (Kernel.measurable_kernel_prodMk_left
    (κ := κ.comap (fun x : MapData × MapData × ℝ × ℝ => x.2.1) measurable_snd.fst) hf).ennreal_toReal

/-- What is used of the preceding part joined with the current interval, `pb`. -/
structure MaxFormulaPiece_GoodP (K : ℝ) (k : ℕ) (L1 : ℚ) (pb : MapData) : Prop where
  ver : ∀ a c : ℚ, pb.ev a c = pb (a, c)
  left : ∀ a : ℚ, ∀ s : ℝ, Tendsto (fun s' => pb.ev a s') (𝓝[<] s) (𝓝 (pb.ev a s))
  usc : UpperSemicontinuous fun p : ℝ × ℝ => (pb.ev p.1 p.2).2
  anti : ∀ c : ℝ, Antitone fun a => (pb.ev a c).2
  good : GoodAt K k L1 pb

theorem MaxFormulaPiece_GoodP_left {K : ℝ} {k : ℕ} {L1 : ℚ} {pb r : MapData}
    (h : MaxFormulaPiece_GoodP K k L1 pb) (_hr : MaxFormulaPiece_Reg r)
    (hrl : ∀ z : ℝ, Tendsto (fun z' => r.ev z' ((0 : ℚ) : ℝ)) (𝓝[<] z) (𝓝 (r.ev z ((0 : ℚ) : ℝ))))
    (a : ℚ) (z : ℝ) : Tendsto (sumHJ pb r a) (𝓝[<] z) (𝓝 (sumHJ pb r a z)) := by
  have h2 := (hrl z).fst_nhds
  rw [Rat.cast_zero] at h2
  exact (h.left a z).snd_nhds.add h2

/-- `H` is the integral of the running maximum over all real points, except at countably many
`a`. -/
theorem MaxFormulaPiece_H_eq {K T : ℝ} {k : ℕ} {L1 l : ℚ} {pb r : MapData} (hK : 0 ≤ K)
    (hΛ : 0 ≤ Lg k) (hL1 : 0 < L1) (hl : 0 < l) (hL1T : (L1 : ℝ) ≤ T) (hlT : (l : ℝ) ≤ T)
    (hp : MaxFormulaPiece_GoodP K k L1 pb) (hr : GoodAt K k l r)
    (hreg : MaxFormulaPiece_Reg r)
    (hrl : ∀ z : ℝ, Tendsto (fun z' => r.ev z' ((0 : ℚ) : ℝ)) (𝓝[<] z) (𝓝 (r.ev z ((0 : ℚ) : ℝ))))
    (κ : Kernel MapData ℝ) [IsFiniteKernel κ] {lc δ : ℝ} (hlc : 0 ≤ lc) (hδ : 0 ≤ δ) (a : ℝ) :
    MaxFormulaPiece_H κ lc δ pb r a ≤ ∫ v, gcut lc δ (Mval pb r a v) ∂κ r ∧
      ∀ a' : ℚ, (a' : ℝ) < a →
        ∫ v, gcut lc δ (Mval pb r a v) ∂κ r ≤ MaxFormulaPiece_H κ lc δ pb r a' := by
  have hb : ∀ x v : ℝ, BddAbove (sumHJ pb r x '' Set.Iic v) := fun x v =>
    MaxFormulaPiece_bdd hK hΛ hL1 hl hL1T hlT hp.good hr x v
  have hmono : ∀ x : ℝ, Monotone (Mval pb r x) := by
    intro x v w hvw
    exact csSup_le_csSup (hb x w) (Set.Nonempty.image _ ⟨v, le_refl v⟩)
      (Set.image_mono (Set.Iic_subset_Iic.mpr hvw))
  have hint : ∀ f : ℝ → ℝ, Measurable f → Integrable (fun v => gcut lc δ (f v)) (κ r) := by
    intro f hf
    refine Integrable.of_bound
      ((MaxFormulaPiece_gcut_meas lc δ).comp hf).aestronglyMeasurable 1
      (Eventually.of_forall fun v => ?_)
    have h := MaxFormulaPiece_gcut_mem lc δ (f v)
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hMq : ∀ x : ℝ, Measurable fun v => MaxFormulaPiece_Mq pb r x v := by
    intro x
    refine measurable_ereal_toReal.comp (Measurable.iSup fun q => ?_)
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const
  refine ⟨?_, fun a' ha' => ?_⟩
  · exact integral_mono (hint _ (hMq a)) (hint _ (hmono a).measurable) fun v =>
      MaxFormulaPiece_gcut_mono hlc hδ (MaxFormulaPiece_Mq_le (hb a v))
  · refine integral_mono (hint _ (hmono a).measurable) (hint _ (hMq a')) fun v =>
      MaxFormulaPiece_gcut_mono hlc hδ ?_
    rw [MaxFormulaPiece_Mq_eq (hb a' v)
      (fun z => MaxFormulaPiece_GoodP_left hp hreg hrl a' z)]
    refine csSup_le (Set.Nonempty.image _ ⟨v, le_refl v⟩) ?_
    rintro x ⟨z, hz, rfl⟩
    refine le_trans ?_ (le_csSup (hb a' v) ⟨z, hz, rfl⟩)
    unfold sumHJ
    have := hp.anti z ha'.le
    simp only at this
    linarith

theorem MaxFormulaPiece_H_anti {K T : ℝ} {k : ℕ} {L1 l : ℚ} {pb r : MapData} (hK : 0 ≤ K)
    (hΛ : 0 ≤ Lg k) (hL1 : 0 < L1) (hl : 0 < l) (hL1T : (L1 : ℝ) ≤ T) (hlT : (l : ℝ) ≤ T)
    (hp : MaxFormulaPiece_GoodP K k L1 pb) (hr : GoodAt K k l r)
    (κ : Kernel MapData ℝ) [IsFiniteKernel κ] {lc δ : ℝ} (hlc : 0 ≤ lc) (hδ : 0 ≤ δ) :
    Antitone (MaxFormulaPiece_H κ lc δ pb r) := by
  intro x y hxy
  have hb : ∀ x v : ℝ, BddAbove (sumHJ pb r x '' Set.Iic v) := fun x v =>
    MaxFormulaPiece_bdd hK hΛ hL1 hl hL1T hlT hp.good hr x v
  have hint : ∀ x : ℝ,
      Integrable (fun v => gcut lc δ (MaxFormulaPiece_Mq pb r x v)) (κ r) := by
    intro x
    have hMq : Measurable fun v => MaxFormulaPiece_Mq pb r x v := by
      refine measurable_ereal_toReal.comp (Measurable.iSup fun q => ?_)
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        measurable_const
    refine Integrable.of_bound
      ((MaxFormulaPiece_gcut_meas lc δ).comp hMq).aestronglyMeasurable 1
      (Eventually.of_forall fun v => ?_)
    have h := MaxFormulaPiece_gcut_mem lc δ (MaxFormulaPiece_Mq pb r x v)
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  exact integral_mono (hint y) (hint x) fun v =>
    MaxFormulaPiece_gcut_mono hlc hδ (MaxFormulaPiece_Mq_anti hxy hp.anti (hb y v) (hb x v))

/-- `int Y dc = H`. -/
theorem MaxFormulaPiece_int_Y (_hE : EvMeasurableStmt) (κ : Kernel MapData ℝ) [IsFiniteKernel κ]
    {l δ : ℝ} (hl : 0 < l) (hδ : 0 < δ) (pb r : MapData) (a : ℝ) :
    ∫ c, MaxFormulaPiece_Y κ l pb r a c ∂MaxFormulaPiece_U δ
      = MaxFormulaPiece_H κ l δ pb r a := by
  have := MaxFormulaPiece_U_prob hδ
  have hMq : Measurable fun v => MaxFormulaPiece_Mq pb r a v := by
    refine measurable_ereal_toReal.comp (Measurable.iSup fun q => ?_)
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const
  set E : Set (ℝ × ℝ) := {p | p.1 / l ≤ MaxFormulaPiece_Mq pb r a p.2} with hEdef
  have hEm : MeasurableSet E :=
    measurableSet_le (measurable_fst.div_const l) (hMq.comp measurable_snd)
  have hf : Integrable (Function.uncurry fun c v => E.indicator (fun _ => (1 : ℝ)) (c, v))
      ((MaxFormulaPiece_U δ).prod (κ r)) := (integrable_const (1 : ℝ)).indicator hEm
  have h1 : ∀ c, MaxFormulaPiece_Y κ l pb r a c
      = ∫ v, E.indicator (fun _ => (1 : ℝ)) (c, v) ∂κ r := by
    intro c
    unfold MaxFormulaPiece_Y
    rw [← integral_indicator_one (measurableSet_le measurable_const hMq)]
    rfl
  have h2 : ∀ v, ∫ c, E.indicator (fun _ => (1 : ℝ)) (c, v) ∂MaxFormulaPiece_U δ
      = gcut l δ (MaxFormulaPiece_Mq pb r a v) := by
    intro v
    have hs : MeasurableSet {c : ℝ | c / l ≤ MaxFormulaPiece_Mq pb r a v} :=
      measurableSet_le (measurable_id'.div_const l) measurable_const
    rw [← MaxFormulaPiece_U_Iic hδ hl, ← integral_indicator_one hs]
    rfl
  simp only [h1]
  rw [integral_integral_swap hf]
  simp only [h2]
  rfl

/-- The formula with running maxima in the good case: the response is `Z(V) + c / l + Y`. -/
theorem MaxFormulaPiece_good {K T δ : ℝ} {k : ℕ} {L1 l : ℚ} {pb r : MapData} (hK : 0 ≤ K)
    (hL1 : 0 < L1) (hl : 0 < l) (hL1T : (L1 : ℝ) ≤ T) (hlT : (l : ℝ) ≤ T)
    (hp : MaxFormulaPiece_GoodP K k L1 pb) (hr : GoodAt K k l r) (hδ : δ ≤ 1)
    (hΛ1 : 10 * (K * Real.sqrt T) + 3 ≤ Lg k) (hΛ2 : T * (2 + 10 * (K * Real.sqrt T)) ≤ Lg k)
    (hΛ3 : 5 * T * (K * Real.sqrt T) < Lg k)
    (hi1 : (Lg k ^ 4)⁻¹ ≤ (L1 : ℝ)) (hi2 : (Lg k ^ 4)⁻¹ ≤ (l : ℝ))
    (hreg : MaxFormulaPiece_Reg r)
    (_hrl : ∀ z : ℝ, Tendsto (fun z' => r.ev z' ((0 : ℚ) : ℝ)) (𝓝[<] z) (𝓝 (r.ev z ((0 : ℚ) : ℝ))))
    (hru : UpperSemicontinuous fun p : ℝ × ℝ => (r.ev p.1 p.2).1)
    {x c X : ℝ} (hx : x ∈ Set.Icc 0 δ) (hc : c ∈ Set.Icc 0 δ)
    (hxl : ∀ z, Tendsto (sumHJ pb r x) (𝓝[<] z) (𝓝 (sumHJ pb r x z)))
    (hatt : ∀ v : ℝ, |v| ≤ Lg k ^ 10 → ∃ z ≤ v, ∀ y ≤ v, sumHJ pb r x y ≤ sumHJ pb r x z)
    (hX : ∀ ρ, IsGLB {s | c / l ≤ sumHJ pb r x s} ρ → X = (r.ev ρ 0).2 + c / l)
    (N0 : Set MapData) (hN0 : r ∉ N0) (_hregN : ∀ r ∉ N0, MaxFormulaPiece_Reg r)
    (κ : Kernel MapData ℝ) (hκ : κ r = MaxFormulaPiece_kap N0 (Lg k) r) :
    X = (r.ev (Lg k ^ 10) 0).2 + c / l + MaxFormulaPiece_Y κ l pb r x c ∧
      MaxFormulaPiece_Y κ l pb r x c ∈ Set.Icc 0 (Lg k ^ 20) := by
  set B : ℝ := K * Real.sqrt T with hBdef
  have hB : 0 ≤ B := mul_nonneg hK (Real.sqrt_nonneg _)
  have hΛ : 1 ≤ Lg k := by linarith
  have hΛ0 : (0 : ℝ) ≤ Lg k := by linarith
  set V : ℝ := Lg k ^ 10 with hV
  have hV1 : 1 ≤ V := one_le_pow₀ hΛ
  obtain ⟨hα, hβ, hγ⟩ := MaxFormulaPiece_window hK hL1 hl hL1T hlT hp.good hr hδ hΛ1 hΛ2
    hΛ3 hi1 hi2 hx hc
  set S : ℝ → ℝ := sumHJ pb r x with hS
  have husc : UpperSemicontinuous S := by
    have h1 : UpperSemicontinuous fun s : ℝ => (pb.ev x s).2 :=
      hp.usc.comp (g := fun s : ℝ => (x, s)) (by fun_prop)
    have h2 : UpperSemicontinuous fun s : ℝ => (r.ev s 0).1 :=
      hru.comp (g := fun s : ℝ => (s, (0 : ℝ))) (by fun_prop)
    exact h1.add h2
  set E : Set ℝ := {s | c / l ≤ S s} with hEdef
  have hclosed : IsClosed E := husc.isClosed_preimage (c / l)
  have hbelow : ∀ s ∈ E, -V < s := by
    intro s hs
    by_contra h
    have h1 := hα s (not_lt.mp h)
    have h2 : 0 ≤ c / l := div_nonneg hc.1 (by exact_mod_cast hl.le)
    exact absurd (h2.trans hs) (not_le.mpr h1)
  have hmem : V / 2 ∈ E := hβ
  have hbdd : BddBelow E := ⟨-V, fun s hs => (hbelow s hs).le⟩
  set ρ : ℝ := sInf E with hρ
  have hρE : ρ ∈ E := hclosed.csInf_mem ⟨_, hmem⟩ hbdd
  have hglb : IsGLB E ρ := isGLB_csInf ⟨_, hmem⟩ hbdd
  have hρV : ρ ≤ V / 2 := csInf_le hbdd hmem
  have hρV' : -V < ρ := hbelow ρ hρE
  have hXρ := hX ρ hglb
  have hb : ∀ v : ℝ, BddAbove (S '' Set.Iic v) := fun v =>
    MaxFormulaPiece_bdd hK hΛ0 hL1 hl hL1T hlT hp.good hr x v
  have hset : {v | c / l ≤ MaxFormulaPiece_Mq pb r x v} ∩ Set.Ico (-V) V = Set.Ico ρ V := by
    have key : ∀ v ∈ Set.Ico (-V) V, (c / l ≤ MaxFormulaPiece_Mq pb r x v ↔ ρ ≤ v) := by
      intro v hv
      have hvV : |v| ≤ V := abs_le.mpr ⟨hv.1, hv.2.le⟩
      obtain ⟨z, hzv, hz⟩ := hatt v hvV
      have hbz := hb v
      have hEq := MaxFormulaPiece_Mq_eq hbz hxl
      have hMq : MaxFormulaPiece_Mq pb r x v ≤ S z := by
        rw [hEq]
        refine csSup_le (Set.Nonempty.image _ ⟨v, le_refl v⟩) ?_
        rintro y ⟨w, hw, rfl⟩
        exact hz w hw
      have hMq' : S z ≤ MaxFormulaPiece_Mq pb r x v := by
        rw [hEq]
        exact le_csSup hbz ⟨z, hzv, rfl⟩
      constructor
      · intro h
        exact (csInf_le hbdd (show z ∈ E from h.trans hMq)).trans hzv
      · intro h
        exact (show c / l ≤ S ρ from hρE).trans ((hz ρ h).trans hMq')
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(key v h2).mp h1, h2.2⟩
    · intro h
      have h2 : v ∈ Set.Ico (-V) V := ⟨(hρV'.trans_le h.1).le, h.2⟩
      exact ⟨(key v h2).mpr h.1, h2⟩
  have hZanti := hreg.1
  have hZV : (r.ev V 0).2 ≤ (r.ev ρ 0).2 := hZanti (by linarith)
  have hZρ : (r.ev ρ 0).2 ≤ (r.ev (-V) 0).2 := hZanti hρV'.le
  have hcap : muZ r (Set.Ico (-V) V) ≤ ENNReal.ofReal (Lg k ^ 20) := by
    rw [MaxFormulaPiece_muZ hreg]
    exact ENNReal.ofReal_le_ofReal hγ
  have hMqm : Measurable fun v => MaxFormulaPiece_Mq pb r x v := by
    refine measurable_ereal_toReal.comp (Measurable.iSup fun q => ?_)
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const
  have hY : MaxFormulaPiece_Y κ l pb r x c = (r.ev ρ 0).2 - (r.ev V 0).2 := by
    unfold MaxFormulaPiece_Y
    rw [hκ, measureReal_def, MaxFormulaPiece_kap, ite_eq_right hN0, nu, ← hV, ite_eq_left hcap,
      Measure.restrict_apply (measurableSet_le measurable_const hMqm), hset,
      MaxFormulaPiece_muZ hreg, ENNReal.toReal_ofReal (by linarith)]
  refine ⟨by rw [hXρ, hY]; ring, ?_⟩
  rw [hY]
  exact ⟨by linarith, by linarith⟩

end ArwHyper.Variance

namespace ArwHyper.Variance

/-! ### Almost sure bounds and moments -/

theorem MaxFormulaPiece_good_mono {K K' : ℝ} {k : ℕ} {d : ℚ} {e : MapData} (h : K ≤ K')
    (hΛ : 0 ≤ Lg k) (he : GoodAt K k d e) : GoodAt K' k d e := by
  intro x y
  have h0 : 0 ≤ Lg k + Real.log (2 + |x| + |y|) :=
    add_nonneg hΛ (Real.log_nonneg (by linarith [abs_nonneg x, abs_nonneg y]))
  exact (he x y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)) h0)

theorem MaxFormulaPiece_ae_good {μ : ℚ → Measure MapData} (lp : LawPaths μ) {d : ℚ} (hd : 0 < d)
    {k : ℕ} (hΛ : 1 ≤ Lg k) :
    ∀ᵐ e ∂μ d, ∃ K : ℝ, 0 ≤ K ∧ GoodAt K k d e := by
  obtain ⟨C, hC, hbox⟩ := lp.box
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  set bad : ℕ → Set MapData := fun n => {e | ∃ a c : ℝ,
    C * Real.sqrt d * (((n : ℝ) + 1) + Real.log (2 + (|a| + |c|) / (d : ℝ) ^ (3 / 2 : ℝ)))
      < bigger (residD d e a c)} with hbad
  have hsub : {e | ¬ ∃ K : ℝ, 0 ≤ K ∧ GoodAt K k d e} ⊆ ⋂ n, bad n := by
    intro e he
    refine Set.mem_iInter.mpr fun n => ?_
    by_contra hn
    apply he
    set L1 : ℝ := Real.log (1 + ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹) with hL1
    have hd32 : 0 < (d : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hdr _
    have hL10 : 0 ≤ L1 := Real.log_nonneg (by
      have := inv_nonneg.mpr hd32.le
      linarith)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨C * ((n : ℝ) + 2 + L1), mul_nonneg hC.le (by linarith), fun x y => ?_⟩
    have hle : bigger (residD d e x y) ≤ C * Real.sqrt d *
        (((n : ℝ) + 1) + Real.log (2 + (|x| + |y|) / (d : ℝ) ^ (3 / 2 : ℝ))) :=
      le_of_not_gt fun hlt => hn ⟨x, y, hlt⟩
    refine hle.trans ?_
    have hX0 : 0 ≤ |x| + |y| := by positivity
    have hXe : 2 + |x| + |y| = 2 + (|x| + |y|) := by ring
    rw [hXe]
    set X : ℝ := |x| + |y| with hX
    have harg : 2 + X / (d : ℝ) ^ (3 / 2 : ℝ)
        ≤ (2 + X) * (1 + ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
      rw [div_eq_mul_inv]
      nlinarith [inv_nonneg.mpr hd32.le, hX0]
    have hlog : Real.log (2 + X / (d : ℝ) ^ (3 / 2 : ℝ)) ≤ Real.log (2 + X) + L1 := by
      have h1 := Real.log_le_log (by
        have := div_nonneg hX0 hd32.le
        linarith) harg
      rwa [Real.log_mul (by linarith) (by
        have := inv_nonneg.mpr hd32.le
        intro h
        linarith), ← hL1] at h1
    have hlX : 0 ≤ Real.log (2 + X) := Real.log_nonneg (by linarith)
    have hsum : ((n : ℝ) + 1) + Real.log (2 + X / (d : ℝ) ^ (3 / 2 : ℝ))
        ≤ ((n : ℝ) + 2 + L1) * (Lg k + Real.log (2 + X)) := by
      have h1 : (n : ℝ) + 1 + L1 ≤ ((n : ℝ) + 1 + L1) * Lg k :=
        le_mul_of_one_le_right (by linarith) hΛ
      have h2 : 0 ≤ ((n : ℝ) + 1 + L1) * Real.log (2 + X) := mul_nonneg (by linarith) hlX
      nlinarith
    calc C * Real.sqrt d * (((n : ℝ) + 1) + Real.log (2 + X / (d : ℝ) ^ (3 / 2 : ℝ)))
        ≤ C * Real.sqrt d * (((n : ℝ) + 2 + L1) * (Lg k + Real.log (2 + X))) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg hC.le (Real.sqrt_nonneg _))
      _ = C * ((n : ℝ) + 2 + L1) * Real.sqrt d * (Lg k + Real.log (2 + X)) := by ring
  have hle : ∀ n : ℕ, μ d (⋂ n, bad n) ≤ ENNReal.ofReal (C * Real.exp (-((n : ℝ) + 1))) :=
    fun n => (measure_mono (Set.iInter_subset _ n)).trans
      (hbox d hd ((n : ℝ) + 1) (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]))
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C * Real.exp (-((n : ℝ) + 1)))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 := ENNReal.tendsto_ofReal (h1.const_mul C)
    rwa [mul_zero, ENNReal.ofReal_zero] at h2
  rw [ae_iff]
  exact measure_mono_null hsub (le_antisymm (ge_of_tendsto' hlim hle) bot_le)

theorem MaxFormulaPiece_moment {μ : ℚ → Measure MapData} (lw : Laws μ) {T : ℚ} (hT : 0 < T)
    {Cm : ℝ≥0} (hCm : ∀ l : ℚ, 0 < l → ∀ a c : ℝ,
      ∫⁻ d, ENNReal.ofReal (Real.exp (1 * bigger (residD l d a c) / Real.sqrt l)) ∂μ l ≤ Cm)
    {δ a c : ℝ} (ha : a ∈ Set.Icc 0 δ) (hc : c ∈ Set.Icc 0 δ) :
    ∫⁻ d, ENNReal.ofReal ((d.ev a c).2 ^ 4) ∂μ T
      ≤ ENNReal.ofReal (192 * (T : ℝ) ^ 2 * Cm + 8 * (δ / T) ^ 4) := by
  have := lw.prob T hT
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hδ0 : 0 ≤ δ := ha.1.trans ha.2
  have hpt : ∀ d : MapData, ENNReal.ofReal ((d.ev a c).2 ^ 4)
      ≤ ENNReal.ofReal (192 * (T : ℝ) ^ 2)
          * ENNReal.ofReal (Real.exp (1 * bigger (residD T d a c) / Real.sqrt T))
        + ENNReal.ofReal (8 * (δ / T) ^ 4) := by
    intro d
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set b : ℝ := bigger (residD T d a c) with hb
    have hb0 : 0 ≤ b := (abs_nonneg _).trans (le_max_left _ _)
    set y : ℝ := b / Real.sqrt T with hy
    have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTr
    have hy0 : 0 ≤ y := div_nonneg hb0 hs.le
    have h1y : 1 * b / Real.sqrt T = y := by rw [one_mul]
    rw [h1y]
    have hexp : y ^ 4 ≤ 24 * Real.exp y := by
      have h := Real.pow_div_factorial_le_exp y hy0 4
      rw [show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial]] at h
      linarith
    have hb4 : b ^ 4 = y ^ 4 * (T : ℝ) ^ 2 := by
      have e : b = y * Real.sqrt T := by rw [hy, div_mul_cancel₀ _ hs.ne']
      have e2 : Real.sqrt T ^ 4 = (T : ℝ) ^ 2 := by
        rw [show Real.sqrt T ^ 4 = (Real.sqrt T ^ 2) ^ 2 by ring, Real.sq_sqrt hTr.le]
      rw [e, mul_pow, e2]
    set u : ℝ := (residD T d a c).2 with hu
    set w : ℝ := (c - a) / T with hw
    have hev : (d.ev a c).2 = u + w := by
      rw [hu, hw]
      unfold residD
      ring
    have hub : u ^ 4 ≤ b ^ 4 := by
      have h1 : |u| ≤ b := le_max_right _ _
      have h2 := pow_le_pow_left₀ (abs_nonneg u) h1 4
      rwa [Even.pow_abs (by decide)] at h2
    have hwb : w ^ 4 ≤ (δ / T) ^ 4 := by
      have h1 : |w| ≤ δ / T := by
        rw [hw, abs_div, abs_of_pos hTr]
        refine div_le_div_of_nonneg_right ?_ hTr.le
        rw [abs_le]
        constructor <;> linarith [ha.1, ha.2, hc.1, hc.2]
      have h2 := pow_le_pow_left₀ (abs_nonneg w) h1 4
      rwa [Even.pow_abs (by decide)] at h2
    have h8 : (u + w) ^ 4 ≤ 8 * (u ^ 4 + w ^ 4) := by
      have h1 : (u + w) ^ 2 ≤ 2 * (u ^ 2 + w ^ 2) := by nlinarith [sq_nonneg (u - w)]
      have h2 := pow_le_pow_left₀ (sq_nonneg (u + w)) h1 2
      nlinarith [sq_nonneg (u ^ 2 - w ^ 2)]
    rw [hev]
    have h9 := mul_le_mul_of_nonneg_right hexp (sq_nonneg (T : ℝ))
    nlinarith
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const, measure_univ, mul_one]
  have hC0 : (Cm : ℝ≥0∞) = ENNReal.ofReal (Cm : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
  have h := mul_le_mul_right (hCm T hT a c) (ENNReal.ofReal (192 * (T : ℝ) ^ 2))
  rw [hC0, ← ENNReal.ofReal_mul (by positivity)] at h
  rw [ENNReal.ofReal_add (mul_nonneg (by positivity) Cm.coe_nonneg) (by positivity)]
  exact add_le_add h le_rfl

end ArwHyper.Variance

namespace ArwHyper.Variance

attribute [local irreducible] MapData.ev glue in
set_option maxHeartbeats 1000000 in
/-- The change of the current interval at one interior step. -/
theorem MaxFormulaPiece_step (hE : EvMeasurableStmt) (hGM : GlueMeasurableStmt)
    {μ : ℚ → Measure MapData} (lw : Laws μ) (lp : LawPaths μ) {δ K Ct lam C4 : ℝ} {εw : ℝ≥0∞}
    {T : ℚ} {k j : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hK : 0 ≤ K) (hlam : 0 < lam)
    (hm : 0 < stepLen T k) (ht : 0 < preLen T k j) (hl : 0 < postLen T k j)
    (hsum : preLen T k j + stepLen T k + postLen T k j = T)
    (hi1 : (Lg k ^ 4)⁻¹ ≤ ((preLen T k j + stepLen T k : ℚ) : ℝ))
    (hi2 : (Lg k ^ 4)⁻¹ ≤ (postLen T k j : ℝ))
    (hΛ1 : 10 * (K * Real.sqrt T) + 3 ≤ Lg k) (hΛ2 : T * (2 + 10 * (K * Real.sqrt T)) ≤ Lg k)
    (hΛ3 : 5 * T * (K * Real.sqrt T) < Lg k)
    (hbadP : μ (preLen T k j + stepLen T k)
        {e | ¬ GoodAt K k (preLen T k j + stepLen T k) e}
      ≤ ENNReal.ofReal (Ct * Real.exp (-(70 * Lg k))))
    (hbadR : μ (postLen T k j) {e | ¬ GoodAt K k (postLen T k j) e}
      ≤ ENNReal.ofReal (Ct * Real.exp (-(70 * Lg k))))
    (hmom : ∀ a c : ℝ, a ∈ Set.Icc 0 δ → c ∈ Set.Icc 0 δ →
      ∫⁻ d, ENNReal.ofReal ((d.ev a c).2 ^ 4) ∂μ T ≤ ENNReal.ofReal C4)
    (hwin : ((μ (preLen T k j)).prod ((μ (stepLen T k)).prod ((μ (stepLen T k)).prod
          (μ (postLen T k j)))))
        {q | ¬ ∀ a ∈ Set.Icc 0 δ, ∀ v : ℝ, |v| ≤ Lg k ^ 10 →
          (∃ z ≤ v, ∀ y ≤ v, sumHJ (glue q.1 q.2.1) q.2.2.2 a y
              ≤ sumHJ (glue q.1 q.2.1) q.2.2.2 a z) ∧
          (∃ z ≤ v, ∀ y ≤ v, sumHJ (glue q.1 q.2.2.1) q.2.2.2 a y
              ≤ sumHJ (glue q.1 q.2.2.1) q.2.2.2 a z)} ≤ εw) :
    AEMeasurable (fun q : MapData × MapData × MapData => Dval μ δ T k j q.1 q.2.1 q.2.2)
      ((μ (preLen T k j)).prod ((μ (stepLen T k)).prod (μ (stepLen T k)))) ∧
    ∫⁻ q, ENNReal.ofReal ((fval μ δ (preLen T k j) (postLen T k j) q.1 q.2.1
          - fval μ δ (preLen T k j) (postLen T k j) q.1 q.2.2
          - Dval μ δ T k j q.1 q.2.1 q.2.2) ^ 2)
        ∂(μ (preLen T k j)).prod ((μ (stepLen T k)).prod (μ (stepLen T k)))
      ≤ ENNReal.ofReal lam * (3 * ENNReal.ofReal (Ct * Real.exp (-(70 * Lg k))) + εw)
        + ENNReal.ofReal (27 / (4 * lam)) * (2 * ENNReal.ofReal C4 + ENNReal.ofReal (Lg k ^ 80)) := by
  unfold Dval
  set t : ℚ := preLen T k j with htdef
  set m : ℚ := stepLen T k with hmdef
  set l : ℚ := postLen T k j with hldef
  have hL1 : 0 < t + m := add_pos ht hm
  have hL1T : t + m ≤ T := by linarith
  have hlT : l ≤ T := by linarith
  have hT : 0 < T := by linarith
  have hL1Tr : ((t + m : ℚ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hL1T
  have hlTr : (l : ℝ) ≤ (T : ℝ) := by exact_mod_cast hlT
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl
  have hB : 0 ≤ K * Real.sqrt T := mul_nonneg hK (Real.sqrt_nonneg _)
  have hΛ : 1 ≤ Lg k := by linarith
  have hΛ0 : 0 ≤ Lg k := by linarith
  have := lw.prob t ht
  have := lw.prob m hm
  have := lw.prob l hl
  have := lw.prob T hT
  have := lw.prob (t + m) hL1
  have := MaxFormulaPiece_U_prob hδ
  set Pt : Measure MapData := μ t with hPt
  set Pm : Measure MapData := μ m with hPm
  set R : Measure MapData := μ l with hR
  set P1 : Measure MapData := μ (t + m) with hP1
  set U1 : Measure ℝ := MaxFormulaPiece_U δ with hU1
  set U : Measure (ℝ × ℝ) := U1.prod U1 with hU
  set D3 : Measure (MapData × MapData × MapData) := Pt.prod (Pm.prod Pm) with hD3
  -- the gluing maps preserve the laws
  have hg1 : MeasurePreserving (fun p : MapData × MapData => glue p.1 p.2) (Pt.prod Pm) P1 :=
    ⟨hGM, (lw.glued t m ht hm).symm⟩
  have hgT : MeasurePreserving (fun p : MapData × MapData => glue p.1 p.2) (P1.prod R) (μ T) := by
    refine ⟨hGM, ?_⟩
    have h := lw.glued (t + m) l hL1 hl
    rw [hsum] at h
    exact h.symm
  have hφ1 : MeasurePreserving
      (fun q : MapData × MapData × MapData => glue q.1 q.2.1) D3 P1 :=
    hg1.comp ((MeasurePreserving.id Pt).prod (measurePreserving_fst (μ := Pm) (ν := Pm)))
  have hφ2 : MeasurePreserving
      (fun q : MapData × MapData × MapData => glue q.1 q.2.2) D3 P1 :=
    hg1.comp ((MeasurePreserving.id Pt).prod (measurePreserving_snd (μ := Pm) (ν := Pm)))
  -- the set of maps which are not regular
  have hregae : ∀ᵐ r ∂ R, MaxFormulaPiece_Reg r := by
    filter_upwards [lw.opposite l hl, lw.lineRight l hl 0] with r h1 h2
    exact ⟨h1.2 0, fun z => (h2 z).snd_nhds⟩
  set N0 : Set MapData := toMeasurable R {r | ¬ MaxFormulaPiece_Reg r} with hN0
  have hN0m : MeasurableSet N0 := measurableSet_toMeasurable _ _
  have hN00 : R N0 = 0 := by rw [hN0, measure_toMeasurable]; exact ae_iff.mp hregae
  have hregN : ∀ r ∉ N0, MaxFormulaPiece_Reg r := fun r hr => by
    by_contra h
    exact hr (subset_toMeasurable _ _ h)
  have hN0ae : ∀ᵐ r ∂ R, r ∉ N0 := measure_eq_zero_iff_ae_notMem.mp hN00
  set κ : Kernel MapData ℝ :=
    ⟨MaxFormulaPiece_kap N0 (Lg k), MaxFormulaPiece_kap_meas hE hN0m hregN⟩ with hκ
  have : IsFiniteKernel κ :=
    ⟨⟨ENNReal.ofReal (Lg k ^ 20), ENNReal.ofReal_lt_top, MaxFormulaPiece_kap_univ⟩⟩
  -- the two responses
  obtain ⟨G, hGdef⟩ : ∃ G : MapData → MapData → ℝ × ℝ → ℝ,
      G = fun pb r u => ((glue pb r).ev u.1 u.2).2 := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X : MapData → MapData → ℝ × ℝ → ℝ,
      X = fun pb r u => ((glue pb (MaxFormulaPiece_tau l u.2 r)).ev u.1 0).2 := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : MapData → MapData → ℝ × ℝ → ℝ,
      Y = fun pb r u => MaxFormulaPiece_Y κ l pb r u.1 u.2 := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H : MapData → MapData → ℝ → ℝ,
      H = fun pb r a => MaxFormulaPiece_H κ l δ pb r a := ⟨_, rfl⟩
  have hGm : Measurable fun y : (MapData × MapData) × (ℝ × ℝ) => G y.1.1 y.1.2 y.2 := by
    have h1 : Measurable fun y : (MapData × MapData) × (ℝ × ℝ) =>
        (glue y.1.1 y.1.2, y.2) := (hGM.comp measurable_fst).prodMk measurable_snd
    simp only [hGdef]
    exact (hE.comp h1).snd
  have htau : Measurable fun y : MapData × ℝ => MaxFormulaPiece_tau l y.2 y.1 := by
    refine Measurable.of_eval fun p => ?_
    have h1 : Measurable fun y : MapData × ℝ => y.1 p :=
      (measurable_pi_apply p).comp measurable_fst
    exact (h1.fst.sub (measurable_snd.div_const _)).prodMk
      (h1.snd.add (measurable_snd.div_const _))
  have hXm : Measurable fun y : (MapData × MapData) × (ℝ × ℝ) => X y.1.1 y.1.2 y.2 := by
    have h1 : Measurable fun y : (MapData × MapData) × (ℝ × ℝ) =>
        (y.1.1, MaxFormulaPiece_tau l y.2.2 y.1.2) :=
      measurable_fst.fst.prodMk (htau.comp (measurable_fst.snd.prodMk measurable_snd.snd))
    have h2 : Measurable fun y : (MapData × MapData) × (ℝ × ℝ) =>
        (glue y.1.1 (MaxFormulaPiece_tau l y.2.2 y.1.2), (y.2.1, (0 : ℝ))) :=
      (hGM.comp h1).prodMk (measurable_snd.fst.prodMk measurable_const)
    simp only [hXdef]
    exact (hE.comp h2).snd
  have hYm : Measurable fun y : (MapData × MapData) × (ℝ × ℝ) => Y y.1.1 y.1.2 y.2 := by
    have h1 : Measurable fun y : (MapData × MapData) × (ℝ × ℝ) =>
        (y.1.1, y.1.2, y.2.1, y.2.2) := by fun_prop
    simp only [hYdef]
    exact (MaxFormulaPiece_Y_meas hE κ l).comp h1
  have hHm : Measurable fun y : MapData × MapData × ℝ => H y.1 y.2.1 y.2.2 := by
    simp only [hHdef]
    exact MaxFormulaPiece_H_meas hE κ l δ
  have hY01 : ∀ pb r u, Y pb r u ∈ Set.Icc 0 (Lg k ^ 20) := by
    intro pb r u
    simp only [hYdef, MaxFormulaPiece_Y]
    refine ⟨measureReal_nonneg, ?_⟩
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    exact (measure_mono (Set.subset_univ _)).trans (MaxFormulaPiece_kap_univ r)
  have hUae : ∀ᵐ u ∂U, u.1 ∈ Set.Icc 0 δ ∧ u.2 ∈ Set.Icc 0 δ :=
    (Measure.quasiMeasurePreserving_fst.ae MaxFormulaPiece_U_ae).and
      (Measure.quasiMeasurePreserving_snd.ae MaxFormulaPiece_U_ae)
  -- the shift of the right input
  have hshift : ∀ c : ℝ, MeasurePreserving (MaxFormulaPiece_shift l c) R R := fun c =>
    MaxFormulaPiece_shift_law hE lw hl c
  have hrbase : ∀ᵐ r ∂ R, MaxFormulaPiece_FB r ∧ ∀ a c : ℚ, r.ev a c = r (a, c) :=
    (lw.fromBelow l hl).and (lw.version l hl)
  have hident : ∀ a c : ℝ, ∀ᵐ y ∂P1.prod R,
      X y.1 (MaxFormulaPiece_shift l c y.2) (a, c) = G y.1 y.2 (a, c) := by
    intro a c
    have hp : ∀ᵐ pb ∂P1, (∀ a c : ℚ, pb.ev a c = pb (a, c)) ∧
        (∀ a : ℚ, ∀ s : ℝ, Tendsto (fun s' => pb.ev a s') (𝓝[<] s) (𝓝 (pb.ev a s))) ∧
        UpperSemicontinuous (fun p : ℝ × ℝ => (pb.ev p.1 p.2).2) := by
      filter_upwards [lw.version (t + m) hL1,
        ae_all_iff.mpr (fun a : ℚ => lw.lineLeft (t + m) hL1 (a : ℝ)),
        lw.usc (t + m) hL1] with pb h1 h2 h3
      exact ⟨h1, h2, h3.2⟩
    have hr : ∀ᵐ r ∂ R, MaxFormulaPiece_FB r ∧ (∀ w : ℚ, ∀ z : ℝ,
          Tendsto (fun z' => r.ev z' ((w : ℝ) + c)) (𝓝[<] z) (𝓝 (r.ev z ((w : ℝ) + c)))) ∧
        UpperSemicontinuous (fun p : ℝ × ℝ => (r.ev p.1 p.2).1) := by
      filter_upwards [lw.fromBelow l hl,
        ae_all_iff.mpr (fun w : ℚ => lw.lineRight l hl ((w : ℝ) + c)),
        lw.usc l hl] with r h1 h2 h3
      exact ⟨h1, h2, h3.1⟩
    have hcut : ∀ᵐ y ∂P1.prod R, ∀ q : ℚ × ℚ, ∃ ρ : ℝ,
        IsGLB {s : ℝ | 0 ≤ (y.1.ev q.1 s).2 + (y.2.ev s ((q.2 : ℝ) + c)).1} ρ ∧
        (y.1.ev q.1 ρ).2 + (y.2.ev ρ ((q.2 : ℝ) + c)).1 = 0 ∧
        (glue y.1 y.2).ev q.1 ((q.2 : ℝ) + c)
          = ((y.1.ev q.1 ρ).1, (y.2.ev ρ ((q.2 : ℝ) + c)).2) :=
      ae_all_iff.mpr fun q => lw.cut (t + m) l hL1 hl (q.1 : ℝ) ((q.2 : ℝ) + c)
    have hfbT : ∀ᵐ y ∂P1.prod R, MaxFormulaPiece_FB (glue y.1 y.2) := by
      have h : ∀ᵐ d ∂(P1.prod R).map (fun p : MapData × MapData => glue p.1 p.2),
          MaxFormulaPiece_FB d := by
        rw [hgT.map_eq]
        exact lw.fromBelow T hT
      exact ae_of_ae_map hGM.aemeasurable h
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,
      Measure.quasiMeasurePreserving_snd.ae hr, hcut, hfbT] with y h1 h2 h3 h4
    have h := MaxFormulaPiece_glue_shift (pb := y.1) (r := y.2) c h1.1 h1.2.1 h1.2.2 h2.1
      h2.2.1 h2.2.2 (fun a w => h3 (a, w)) h4 a
    simp only [hXdef, hGdef, MaxFormulaPiece_tau_shift]
    rw [h]
  have hΨ : ∀ c : ℝ, MeasurePreserving
      (Prod.map id (MaxFormulaPiece_shift l (-c))) (P1.prod R) (P1.prod R) := fun c =>
    (MeasurePreserving.id P1).prod (hshift (-c))
  have hXG : ∀ a c : ℝ, ∀ᵐ y ∂P1.prod R,
      X y.1 y.2 (a, c) = G y.1 (MaxFormulaPiece_shift l (-c) y.2) (a, c) := by
    intro a c
    filter_upwards [(hΨ c).quasiMeasurePreserving.ae (hident a c),
      Measure.quasiMeasurePreserving_snd.ae hrbase] with y h1 h2
    simp only [Prod.map_fst, Prod.map_snd, id_eq] at h1
    rwa [MaxFormulaPiece_shift_shift h2.1 h2.2] at h1
  have hrule : ∀ a c : ℝ, ∀ᵐ y ∂P1.prod R, ∀ ρ,
      IsGLB {s | c / l ≤ sumHJ y.1 y.2 a s} ρ → X y.1 y.2 (a, c) = (y.2.ev ρ 0).2 + c / l := by
    intro a c
    filter_upwards [hXG a c, (hΨ c).quasiMeasurePreserving.ae (lw.cut (t + m) l hL1 hl a c),
      Measure.quasiMeasurePreserving_snd.ae hrbase] with y h1 h2 h3 ρ hρ
    simp only [Prod.map_fst, Prod.map_snd, id_eq] at h2
    obtain ⟨ρ₁, hglb, _, hval⟩ := h2
    have hev : ∀ s : ℝ, (MaxFormulaPiece_shift l (-c) y.2).ev s c
        = ((y.2.ev s 0).1 + -c / l, (y.2.ev s 0).2 - -c / l) := by
      intro s
      rw [MaxFormulaPiece_shift_ev h3.1, add_neg_cancel]
    have hset : {s : ℝ | 0 ≤ (y.1.ev a s).2 + ((MaxFormulaPiece_shift l (-c) y.2).ev s c).1}
        = {s | c / l ≤ sumHJ y.1 y.2 a s} := by
      ext s
      simp only [Set.mem_ofPred_eq, hev, sumHJ, neg_div]
      constructor <;> intro h <;> linarith
    rw [hset] at hglb
    have hρeq : ρ₁ = ρ := hglb.unique hρ
    rw [h1]
    simp only [hGdef]
    rw [hval, hρeq, hev]
    simp only [neg_div, sub_neg_eq_add]
  -- fourth moments
  have hG4 : ∀ u : ℝ × ℝ, u.1 ∈ Set.Icc 0 δ → u.2 ∈ Set.Icc 0 δ →
      ∫⁻ y, ENNReal.ofReal (G y.1 y.2 u ^ 4) ∂P1.prod R ≤ ENNReal.ofReal C4 := by
    intro u h1 h2
    simp only [hGdef]
    have hf : Measurable fun d : MapData => ENNReal.ofReal ((d.ev u.1 u.2).2 ^ 4) :=
      ENNReal.measurable_ofReal.comp ((MaxFormulaPiece_ev_meas hE u.1 u.2).snd.pow_const 4)
    have h := hgT.lintegral_comp hf
    exact h.le.trans (hmom u.1 u.2 h1 h2)
  have hX4 : ∀ u : ℝ × ℝ, u.1 ∈ Set.Icc 0 δ → u.2 ∈ Set.Icc 0 δ →
      ∫⁻ y, ENNReal.ofReal (X y.1 y.2 u ^ 4) ∂P1.prod R ≤ ENNReal.ofReal C4 := by
    intro u h1 h2
    have hf : Measurable fun y : MapData × MapData => ENNReal.ofReal (G y.1 y.2 u ^ 4) :=
      ENNReal.measurable_ofReal.comp
        ((hGm.comp (measurable_id.prodMk measurable_const)).pow_const 4)
    have h : ∫⁻ y, ENNReal.ofReal (X y.1 y.2 u ^ 4) ∂P1.prod R
        = ∫⁻ y, ENNReal.ofReal (G y.1 y.2 u ^ 4) ∂P1.prod R := by
      rw [← (hΨ u.2).lintegral_comp hf]
      refine lintegral_congr_ae ?_
      filter_upwards [hXG u.1 u.2] with y hy
      simp only [Prod.mk.eta] at hy
      rw [hy]
      simp only [Prod.map_fst, Prod.map_snd, id_eq]
    rw [h]
    exact hG4 u h1 h2
  -- the response of the whole interval in terms of `X`
  have hGint : ∀ᵐ pb ∂P1, Integrable (fun z => G pb z.1 z.2) (R.prod U) :=
    MaxFormulaPiece_int3 P1 R U (f := G) hGm ENNReal.ofReal_ne_top
      (hUae.mono fun u hu => hG4 u hu.1 hu.2)
  have hXint : ∀ᵐ pb ∂P1, Integrable (fun z => X pb z.1 z.2) (R.prod U) :=
    MaxFormulaPiece_int3 P1 R U (f := X) hXm ENNReal.ofReal_ne_top
      (hUae.mono fun u hu => hX4 u hu.1 hu.2)
  have hIXG : ∀ᵐ pb ∂P1, ∀ᵐ u ∂U, ∫ r, X pb r u ∂ R = ∫ r, G pb r u ∂ R := by
    have hfix : ∀ u : ℝ × ℝ, ∀ᵐ pb ∂P1, ∫ r, X pb r u ∂ R = ∫ r, G pb r u ∂ R := by
      intro u
      filter_upwards [Measure.ae_ae_of_ae_prod (hXG u.1 u.2)] with pb hpb
      have hf : Measurable fun r => G pb r u :=
        hGm.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
      have h := integral_map (μ := R) (hshift (-u.2)).measurable.aemeasurable
        (f := fun r => G pb r u) hf.aestronglyMeasurable
      rw [(hshift (-u.2)).map_eq] at h
      rw [h]
      exact integral_congr_ae (Filter.Eventually.mono hpb fun r hr => by
        simpa only [Prod.mk.eta] using hr)
    have hm1 : ∀ F : MapData → MapData → ℝ × ℝ → ℝ,
        (Measurable fun y : (MapData × MapData) × (ℝ × ℝ) => F y.1.1 y.1.2 y.2) →
        Measurable fun w : (ℝ × ℝ) × MapData => ∫ r, F w.2 r w.1 ∂ R := by
      intro F hF
      have h1 : Measurable fun z : ((ℝ × ℝ) × MapData) × MapData => F z.1.2 z.2 z.1.1 := by
        have h2 : Measurable fun z : ((ℝ × ℝ) × MapData) × MapData =>
            ((z.1.2, z.2), z.1.1) := by fun_prop
        exact hF.comp h2
      exact (StronglyMeasurable.integral_prod_right' (ν := R) h1.stronglyMeasurable).measurable
    exact (Measure.ae_ae_comm (μ := U) (ν := P1)
      (p := fun u pb => ∫ r, X pb r u ∂ R = ∫ r, G pb r u ∂ R)
      (measurableSet_eq_fun (hm1 X hXm) (hm1 G hGm))).mp (Eventually.of_forall hfix)
  have hfv : ∀ᵐ pb ∂P1, Integrable (fun z => X pb z.1 z.2) (R.prod U) ∧
      ∫ r, Yof δ (glue pb r) ∂ R = ∫ z, X pb z.1 z.2 ∂ R.prod U := by
    filter_upwards [hGint, hXint, hIXG] with pb h1 h2 h3
    refine ⟨h2, ?_⟩
    have hY : ∀ᵐ r ∂ R, Yof δ (glue pb r) = ∫ u, G pb r u ∂U := by
      filter_upwards [h1.prod_right_ae] with r hr
      rw [hU, integral_prod _ (hU ▸ hr)]
      simp only [hU1, MaxFormulaPiece_U_integral hδ, hGdef]
      rw [integral_const_mul]
      unfold Yof
      rw [← mul_assoc, ← mul_inv, ← sq]
    rw [integral_congr_ae hY, integral_integral (f := fun r u => G pb r u) h1,
      integral_prod_symm _ h1, integral_prod_symm _ h2]
    exact integral_congr_ae (h3.mono fun u hu => hu.symm)
  -- the integrand of `D`
  have hHU : ∀ pb r a, H pb r a ∈ Set.Icc 0 (Lg k ^ 20) := by
    intro pb r a
    simp only [hHdef, MaxFormulaPiece_H]
    have h0 : ∀ v, 0 ≤ gcut l δ (MaxFormulaPiece_Mq pb r a v) := fun v =>
      (MaxFormulaPiece_gcut_mem _ _ _).1
    refine ⟨integral_nonneg h0, ?_⟩
    have h := norm_integral_le_of_norm_le_const (μ := κ r)
      (f := fun v => gcut l δ (MaxFormulaPiece_Mq pb r a v)) (C := 1)
      (Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 v)]
        exact (MaxFormulaPiece_gcut_mem _ _ _).2)
    rw [one_mul] at h
    refine (le_abs_self _).trans (h.trans ?_)
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (MaxFormulaPiece_kap_univ r)
  have hHeq : ∀ᵐ pb ∂P1, ∀ᵐ a ∂U1, ∀ᵐ r ∂ R,
      ∫ v, gcut l δ (Mval pb r a v) ∂nu (Lg k) r = H pb r a ∧
        Integrable (fun v => gcut l δ (Mval pb r a v)) (nu (Lg k) r) := by
    filter_upwards [lw.version (t + m) hL1,
      ae_all_iff.mpr (fun a : ℚ => lw.lineLeft (t + m) hL1 (a : ℝ)),
      lw.usc (t + m) hL1, lw.opposite (t + m) hL1,
      MaxFormulaPiece_ae_good lp hL1 hΛ] with pb h1 h2 h3 h4 h5
    obtain ⟨K1, hK1, hg1'⟩ := h5
    have hrr : ∀ᵐ r ∂ R, ∃ K' : ℝ, 0 ≤ K' ∧ MaxFormulaPiece_GoodP K' k (t + m) pb ∧
        GoodAt K' k l r ∧ r ∉ N0 ∧ (∀ z : ℝ,
          Tendsto (fun z' => r.ev z' ((0 : ℚ) : ℝ)) (𝓝[<] z) (𝓝 (r.ev z ((0 : ℚ) : ℝ)))) := by
      filter_upwards [MaxFormulaPiece_ae_good lp hl hΛ, hN0ae,
        lw.lineRight l hl ((0 : ℚ) : ℝ)] with r hr hn hlr'
      obtain ⟨K2, hK2, hg2⟩ := hr
      exact ⟨max K1 K2, le_max_of_le_left hK1,
        ⟨h1, h2, h3.2, h4.2, MaxFormulaPiece_good_mono (le_max_left _ _) hΛ0 hg1'⟩,
        MaxFormulaPiece_good_mono (le_max_right _ _) hΛ0 hg2, hn, hlr'⟩
    set E : Set (ℝ × MapData) := {w | ∃ ε : ℚ, 0 < ε ∧ ∀ a' : ℚ, (a' : ℝ) < w.1 →
      H pb w.2 w.1 + ε ≤ H pb w.2 a'} with hEdef
    have hEm : MeasurableSet E := by
      have hH1 : Measurable fun w : ℝ × MapData => H pb w.2 w.1 :=
        hHm.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
      have hH2 : ∀ a' : ℚ, Measurable fun w : ℝ × MapData => H pb w.2 a' := fun a' =>
        hHm.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_const))
      have e : E = ⋃ ε : ℚ, ⋃ _ : 0 < ε, ⋂ a' : ℚ,
          {w : ℝ × MapData | (a' : ℝ) < w.1 → H pb w.2 w.1 + ε ≤ H pb w.2 a'} := by
        ext w
        simp only [hEdef, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
      rw [e]
      refine MeasurableSet.iUnion fun ε => MeasurableSet.iUnion fun _ =>
        MeasurableSet.iInter fun a' => ?_
      have h6 : MeasurableSet {w : ℝ × MapData | (a' : ℝ) < w.1} :=
        measurableSet_lt measurable_const measurable_fst
      have h7 : MeasurableSet {w : ℝ × MapData | H pb w.2 w.1 + ε ≤ H pb w.2 a'} :=
        measurableSet_le (hH1.add_const _) (hH2 a')
      have e2 : {w : ℝ × MapData | (a' : ℝ) < w.1 → H pb w.2 w.1 + ε ≤ H pb w.2 a'}
          = {w : ℝ × MapData | (a' : ℝ) < w.1}ᶜ
            ∪ {w : ℝ × MapData | H pb w.2 w.1 + ε ≤ H pb w.2 a'} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, imp_iff_not_or]
      rw [e2]
      exact h6.compl.union h7
    have hsec : ∀ᵐ r ∂ R, ∀ᵐ a ∂U1, (a, r) ∉ E := by
      filter_upwards [hrr] with r hr
      obtain ⟨K', hK', hp, hgr, _, _⟩ := hr
      have hanti : Antitone (H pb r) := by
        simp only [hHdef]
        exact MaxFormulaPiece_H_anti hK' hΛ0 hL1 hl hL1Tr hlTr hp hgr κ hlr.le hδ.le
      refine measure_eq_zero_iff_ae_notMem.mp (MaxFormulaPiece_U_countable
        (s := {a | (a, r) ∈ E}) (hanti.countable_not_continuousAt.mono ?_))
      intro a ha hcont
      obtain ⟨ε, hε, h⟩ := ha
      have hlim : Tendsto (fun n => H pb r (below a n)) atTop (𝓝 (H pb r a)) :=
        hcont.tendsto.comp (MaxFormulaPiece_below_tendsto a)
      have h8 : H pb r a + ε ≤ H pb r a :=
        ge_of_tendsto' hlim fun n => h _ (MaxFormulaPiece_below_lt a n)
      have h9 : (0 : ℝ) < ε := by exact_mod_cast hε
      linarith
    have hswap : ∀ᵐ a ∂U1, ∀ᵐ r ∂ R, (a, r) ∉ E :=
      (Measure.ae_ae_comm (μ := U1) (ν := R) (p := fun a r => (a, r) ∉ E) hEm.compl).mpr hsec
    filter_upwards [hswap] with a ha
    filter_upwards [ha, hrr] with r hnE hr
    obtain ⟨K', hK', hp, hgr, hn, hlr'⟩ := hr
    have hnu : κ r = nu (Lg k) r := ite_eq_right hn
    have hq := MaxFormulaPiece_H_eq hK' hΛ0 hL1 hl hL1Tr hlTr hp hgr (hregN r hn) hlr' κ
      hlr.le hδ.le a
    rw [hnu] at hq
    have hHa : H pb r a ≤ ∫ v, gcut l δ (Mval pb r a v) ∂nu (Lg k) r := by
      have h := hq.1
      simp only [MaxFormulaPiece_H, hnu] at h
      simpa only [hHdef, MaxFormulaPiece_H, hnu] using h
    have hHa' : ∀ a' : ℚ, (a' : ℝ) < a →
        ∫ v, gcut l δ (Mval pb r a v) ∂nu (Lg k) r ≤ H pb r a' := by
      intro a' ha'
      have h := hq.2 a' ha'
      simpa only [hHdef, MaxFormulaPiece_H, hnu] using h
    refine ⟨le_antisymm ?_ hHa, ?_⟩
    · by_contra hlt
      obtain ⟨ε, hε1, hε2⟩ := exists_rat_btwn (show (0 : ℝ)
        < ∫ v, gcut l δ (Mval pb r a v) ∂nu (Lg k) r - H pb r a by linarith [not_le.mp hlt])
      refine hnE ⟨ε, by exact_mod_cast hε1, fun a' ha' => ?_⟩
      have := hHa' a' ha'
      linarith
    · have hmono : Monotone (Mval pb r a) := by
        intro v w hvw
        have hb : BddAbove (sumHJ pb r a '' Set.Iic w) :=
          MaxFormulaPiece_bdd hK' hΛ0 hL1 hl hL1Tr hlTr hp.good hgr a w
        exact csSup_le_csSup hb (Set.Nonempty.image _ ⟨v, le_refl v⟩)
          (Set.image_mono (Set.Iic_subset_Iic.mpr hvw))
      have : IsFiniteMeasure (nu (Lg k) r) := hnu ▸ inferInstance
      refine Integrable.of_bound
        ((MaxFormulaPiece_gcut_meas l δ).comp hmono.measurable).aestronglyMeasurable 1
        (Eventually.of_forall fun v => ?_)
      have h := MaxFormulaPiece_gcut_mem l δ (Mval pb r a v)
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2
  -- the measurable form of `D`
  obtain ⟨Dt, hDtdef⟩ : ∃ Dt : MapData × MapData × MapData → ℝ, Dt = fun q =>
      ∫ a, ∫ r, (H (glue q.1 q.2.1) r a - H (glue q.1 q.2.2) r a) ∂ R ∂U1 := ⟨_, rfl⟩
  have hDtm : Measurable Dt := by
    have h1 : Measurable fun z : ((MapData × MapData × MapData) × ℝ) × MapData =>
        H (glue z.1.1.1 z.1.1.2.1) z.2 z.1.2
          - H (glue z.1.1.1 z.1.1.2.2) z.2 z.1.2 := by
      refine Measurable.sub ?_ ?_
      · have h2 : Measurable fun z : ((MapData × MapData × MapData) × ℝ) × MapData =>
            (glue z.1.1.1 z.1.1.2.1, z.2, z.1.2) :=
          (hGM.comp (measurable_fst.fst.fst.prodMk measurable_fst.fst.snd.fst)).prodMk
            (measurable_snd.prodMk measurable_fst.snd)
        exact hHm.comp h2
      · have h2 : Measurable fun z : ((MapData × MapData × MapData) × ℝ) × MapData =>
            (glue z.1.1.1 z.1.1.2.2, z.2, z.1.2) :=
          (hGM.comp (measurable_fst.fst.fst.prodMk measurable_fst.fst.snd.snd)).prodMk
            (measurable_snd.prodMk measurable_fst.snd)
        exact hHm.comp h2
    have h3 := StronglyMeasurable.integral_prod_right' (ν := R) h1.stronglyMeasurable
    simp only [hDtdef]
    exact (StronglyMeasurable.integral_prod_right' (ν := U1) h3).measurable
  have hDt : ∀ᵐ q ∂D3, avgA δ (fun a => ∫ r, (∫ v,
        (gcut l δ (Mval (glue q.1 q.2.1) r a v) - gcut l δ (Mval (glue q.1 q.2.2) r a v))
          ∂nu (Lg k) r) ∂ R) = Dt q := by
    filter_upwards [hφ1.quasiMeasurePreserving.ae hHeq, hφ2.quasiMeasurePreserving.ae hHeq]
      with q h1 h2
    unfold avgA
    simp only [hDtdef]
    rw [← MaxFormulaPiece_U_integral hδ]
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with a ha1 ha2
    refine integral_congr_ae ?_
    filter_upwards [ha1, ha2] with r hr1 hr2
    rw [integral_sub hr1.2 hr2.2, hr1.1, hr2.1]
  refine ⟨hDtm.aemeasurable.congr (hDt.mono fun q hq => hq.symm), ?_⟩
  -- the error as an integral
  obtain ⟨e, hedef⟩ : ∃ e : (MapData × MapData × MapData) × MapData → ℝ × ℝ → ℝ,
      e = fun x u => (X (glue x.1.1 x.1.2.1) x.2 u - X (glue x.1.1 x.1.2.2) x.2 u)
        - (Y (glue x.1.1 x.1.2.1) x.2 u - Y (glue x.1.1 x.1.2.2) x.2 u) := ⟨_, rfl⟩
  have hem : Measurable fun w : ((MapData × MapData × MapData) × MapData) × (ℝ × ℝ) =>
      e w.1 w.2 := by
    have h1 : Measurable fun w : ((MapData × MapData × MapData) × MapData) × (ℝ × ℝ) =>
        ((glue w.1.1.1 w.1.1.2.1, w.1.2), w.2) :=
      ((hGM.comp (measurable_fst.fst.fst.prodMk measurable_fst.fst.snd.fst)).prodMk
        measurable_fst.snd).prodMk measurable_snd
    have h2 : Measurable fun w : ((MapData × MapData × MapData) × MapData) × (ℝ × ℝ) =>
        ((glue w.1.1.1 w.1.1.2.2, w.1.2), w.2) :=
      ((hGM.comp (measurable_fst.fst.fst.prodMk measurable_fst.fst.snd.snd)).prodMk
        measurable_fst.snd).prodMk measurable_snd
    simp only [hedef]
    exact ((hXm.comp h1).sub (hXm.comp h2)).sub ((hYm.comp h1).sub (hYm.comp h2))
  have hYint : ∀ pb : MapData, Integrable (fun z : MapData × ℝ × ℝ => Y pb z.1 z.2) (R.prod U) := by
    intro pb
    have h1 : Measurable fun z : MapData × ℝ × ℝ => Y pb z.1 z.2 :=
      hYm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    refine Integrable.of_bound h1.aestronglyMeasurable (Lg k ^ 20)
      (Eventually.of_forall fun z => ?_)
    have h := hY01 pb z.1 z.2
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hHint : ∀ pb : MapData,
      Integrable (Function.uncurry fun a r => H pb r a) (U1.prod R) := by
    intro pb
    have h1 : Measurable fun w : ℝ × MapData => H pb w.2 w.1 :=
      hHm.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
    refine Integrable.of_bound h1.aestronglyMeasurable (Lg k ^ 20)
      (Eventually.of_forall fun w => ?_)
    have h := hHU pb w.2 w.1
    rw [Real.norm_eq_abs]
    exact (abs_of_nonneg h.1).le.trans h.2
  have hYH : ∀ pb : MapData, ∫ z, Y pb z.1 z.2 ∂ R.prod U = ∫ a, ∫ r, H pb r a ∂ R ∂U1 := by
    intro pb
    rw [integral_prod _ (hYint pb), integral_integral_swap (hHint pb)]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    have h1 : Integrable (fun u : ℝ × ℝ => Y pb r u) (U1.prod U1) := by
      have h2 : Measurable fun u : ℝ × ℝ => Y pb r u :=
        hYm.comp ((measurable_const (a := (pb, r))).prodMk measurable_id)
      refine Integrable.of_bound h2.aestronglyMeasurable (Lg k ^ 20)
        (Eventually.of_forall fun u => ?_)
      have h := hY01 pb r u
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2
    show ∫ u, Y pb r u ∂U = ∫ a, H pb r a ∂U1
    rw [hU, integral_prod _ h1]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only [hYdef, hHdef]
    exact MaxFormulaPiece_int_Y hE κ hlr hδ pb r a
  have herr : ∀ᵐ q ∂D3, ENNReal.ofReal ((fval μ δ t l q.1 q.2.1 - fval μ δ t l q.1 q.2.2
        - avgA δ (fun a => ∫ r, (∫ v, (gcut l δ (Mval (glue q.1 q.2.1) r a v)
            - gcut l δ (Mval (glue q.1 q.2.2) r a v)) ∂nu (Lg k) r) ∂ R)) ^ 2)
      ≤ ∫⁻ z, ENNReal.ofReal (e (q, z.1) z.2 ^ 2) ∂ R.prod U := by
    filter_upwards [hDt, hφ1.quasiMeasurePreserving.ae hfv,
      hφ2.quasiMeasurePreserving.ae hfv] with q h1 h2 h3
    have hf : ∀ b : MapData, fval μ δ t l q.1 b = ∫ r, Yof δ (glue (glue q.1 b) r) ∂ R := by
      intro b
      unfold fval join3 lawAt
      simp only [ite_eq_right ht.ne', ite_eq_right hl.ne', ← hR]
    have hXd : Integrable (fun z : MapData × ℝ × ℝ => X (glue q.1 q.2.1) z.1 z.2
        - X (glue q.1 q.2.2) z.1 z.2) (R.prod U) := h2.1.sub h3.1
    have hYd : Integrable (fun z : MapData × ℝ × ℝ => Y (glue q.1 q.2.1) z.1 z.2
        - Y (glue q.1 q.2.2) z.1 z.2) (R.prod U) := (hYint _).sub (hYint _)
    have hD : Dt q = ∫ z, (Y (glue q.1 q.2.1) z.1 z.2 - Y (glue q.1 q.2.2) z.1 z.2) ∂ R.prod U := by
      rw [integral_sub (hYint _) (hYint _), hYH, hYH]
      simp only [hDtdef]
      have hi : ∀ pb : MapData, ∀ a : ℝ, Integrable (fun r => H pb r a) R := by
        intro pb a
        have h4 : Measurable fun r => H pb r a :=
          hHm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
        refine Integrable.of_bound h4.aestronglyMeasurable (Lg k ^ 20)
          (Eventually.of_forall fun r => ?_)
        have h := hHU pb r a
        rw [Real.norm_eq_abs, abs_of_nonneg h.1]
        exact h.2
      rw [← integral_sub]
      · refine integral_congr_ae (Eventually.of_forall fun a => ?_)
        exact integral_sub (hi _ a) (hi _ a)
      · exact (hHint _).integral_prod_left
      · exact (hHint _).integral_prod_left
    have hE' : fval μ δ t l q.1 q.2.1 - fval μ δ t l q.1 q.2.2 - Dt q
        = ∫ z, e (q, z.1) z.2 ∂ R.prod U := by
      rw [hf, hf, h2.2, h3.2, ← integral_sub h2.1 h3.1, hD, ← integral_sub hXd hYd]
      simp only [hedef]
    rw [h1, hE']
    simp only [hedef]
    exact MaxFormulaPiece_jensen (R.prod U) (hXd.sub hYd).aestronglyMeasurable
  -- the estimate for one pair of exterior inputs
  have hbound : ∀ᵐ u ∂U, ∫⁻ x, ENNReal.ofReal (e x u ^ 2) ∂D3.prod R
      ≤ ENNReal.ofReal lam * (3 * ENNReal.ofReal (Ct * Real.exp (-(70 * Lg k))) + εw)
        + ENNReal.ofReal (27 / (4 * lam))
          * (2 * ENNReal.ofReal C4 + ENNReal.ofReal (Lg k ^ 80)) := by
    filter_upwards [hUae] with u hu
    set τ : ℝ≥0∞ := ENNReal.ofReal (Ct * Real.exp (-(70 * Lg k))) with hτ
    have hΘ1 : MeasurePreserving (fun x : (MapData × MapData × MapData) × MapData =>
        (glue x.1.1 x.1.2.1, x.2)) (D3.prod R) (P1.prod R) :=
      hφ1.prod (MeasurePreserving.id R)
    have hΘ2 : MeasurePreserving (fun x : (MapData × MapData × MapData) × MapData =>
        (glue x.1.1 x.1.2.2, x.2)) (D3.prod R) (P1.prod R) :=
      hφ2.prod (MeasurePreserving.id R)
    set D4 : Measure (MapData × MapData × MapData × MapData) := Pt.prod (Pm.prod (Pm.prod R))
      with hD4
    have hΦ : MeasurePreserving (fun x : (MapData × MapData × MapData) × MapData =>
        (x.1.1, x.1.2.1, x.1.2.2, x.2)) (D3.prod R) D4 := by
      have h1 := measurePreserving_prodAssoc Pt (Pm.prod Pm) R
      have h2 := (MeasurePreserving.id Pt).prod (measurePreserving_prodAssoc Pm Pm R)
      exact h2.comp h1
    set BP : Set MapData := toMeasurable P1 {e | ¬ GoodAt K k (t + m) e} with hBP
    set BR : Set MapData := toMeasurable R {e | ¬ GoodAt K k l e} with hBR
    set BW : Set (MapData × MapData × MapData × MapData) := toMeasurable D4
      {q | ¬ ∀ a ∈ Set.Icc 0 δ, ∀ v : ℝ, |v| ≤ Lg k ^ 10 →
        (∃ z ≤ v, ∀ y ≤ v, sumHJ (glue q.1 q.2.1) q.2.2.2 a y
            ≤ sumHJ (glue q.1 q.2.1) q.2.2.2 a z) ∧
        (∃ z ≤ v, ∀ y ≤ v, sumHJ (glue q.1 q.2.2.1) q.2.2.2 a y
            ≤ sumHJ (glue q.1 q.2.2.1) q.2.2.2 a z)} with hBW
    set N : Set ((MapData × MapData × MapData) × MapData) :=
      (fun x => glue x.1.1 x.1.2.1) ⁻¹' BP ∪ (fun x => glue x.1.1 x.1.2.2) ⁻¹' BP
        ∪ Prod.snd ⁻¹' BR ∪ (fun x => (x.1.1, x.1.2.1, x.1.2.2, x.2)) ⁻¹' BW with hN
    have hm1 : Measurable fun x : (MapData × MapData × MapData) × MapData =>
        glue x.1.1 x.1.2.1 := hΘ1.measurable.fst
    have hm2 : Measurable fun x : (MapData × MapData × MapData) × MapData =>
        glue x.1.1 x.1.2.2 := hΘ2.measurable.fst
    have hBPm : MeasurableSet BP := measurableSet_toMeasurable _ _
    have hBRm : MeasurableSet BR := measurableSet_toMeasurable _ _
    have hBWm : MeasurableSet BW := measurableSet_toMeasurable _ _
    have hNm : MeasurableSet N :=
      (((hm1 hBPm).union (hm2 hBPm)).union (measurable_snd hBRm)).union (hΦ.measurable hBWm)
    have hBP0 : P1 BP ≤ τ := by rw [hBP, measure_toMeasurable]; exact hbadP
    have hBR0 : R BR ≤ τ := by rw [hBR, measure_toMeasurable]; exact hbadR
    have hBW0 : D4 BW ≤ εw := by rw [hBW, measure_toMeasurable]; exact hwin
    have hNmeas : (D3.prod R) N ≤ 3 * τ + εw := by
      have m1 : (D3.prod R) ((fun x => glue x.1.1 x.1.2.1) ⁻¹' BP) ≤ τ := by
        have h := (hφ1.comp (measurePreserving_fst (μ := D3) (ν := R))).measure_preimage
          hBPm.nullMeasurableSet
        exact h.le.trans hBP0
      have m2 : (D3.prod R) ((fun x => glue x.1.1 x.1.2.2) ⁻¹' BP) ≤ τ := by
        have h := (hφ2.comp (measurePreserving_fst (μ := D3) (ν := R))).measure_preimage
          hBPm.nullMeasurableSet
        exact h.le.trans hBP0
      have m3 : (D3.prod R) (Prod.snd ⁻¹' BR) ≤ τ :=
        ((measurePreserving_snd (μ := D3) (ν := R)).measure_preimage
          hBRm.nullMeasurableSet).le.trans hBR0
      have m4 : (D3.prod R) ((fun x => (x.1.1, x.1.2.1, x.1.2.2, x.2)) ⁻¹' BW) ≤ εw :=
        (hΦ.measure_preimage hBWm.nullMeasurableSet).le.trans hBW0
      have h3 : 3 * τ = τ + τ + τ := by ring
      rw [h3]
      refine (measure_union_le _ _).trans (add_le_add ?_ m4)
      refine (measure_union_le _ _).trans (add_le_add ?_ m3)
      exact (measure_union_le _ _).trans (add_le_add m1 m2)
    -- the facts which hold almost surely
    have hpae : ∀ᵐ pb ∂P1, (∀ a c : ℚ, pb.ev a c = pb (a, c)) ∧
        (∀ a : ℚ, ∀ s : ℝ, Tendsto (fun s' => pb.ev a s') (𝓝[<] s) (𝓝 (pb.ev a s))) ∧
        UpperSemicontinuous (fun p : ℝ × ℝ => (pb.ev p.1 p.2).2) ∧
        (∀ c : ℝ, Antitone fun a => (pb.ev a c).2) ∧
        (∀ s : ℝ, Tendsto (fun s' => pb.ev u.1 s') (𝓝[<] s) (𝓝 (pb.ev u.1 s))) := by
      filter_upwards [lw.version (t + m) hL1,
        ae_all_iff.mpr (fun a : ℚ => lw.lineLeft (t + m) hL1 (a : ℝ)),
        lw.usc (t + m) hL1, lw.opposite (t + m) hL1, lw.lineLeft (t + m) hL1 u.1]
        with pb h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3.2, h4.2, h5⟩
    have hrae : ∀ᵐ r ∂ R, r ∉ N0 ∧ (∀ z : ℝ,
          Tendsto (fun z' => r.ev z' ((0 : ℚ) : ℝ)) (𝓝[<] z) (𝓝 (r.ev z ((0 : ℚ) : ℝ)))) ∧
        UpperSemicontinuous (fun p : ℝ × ℝ => (r.ev p.1 p.2).1) := by
      filter_upwards [hN0ae, lw.lineRight l hl ((0 : ℚ) : ℝ), lw.usc l hl] with r h1 h2 h3
      exact ⟨h1, h2, h3.1⟩
    have hpt : ∀ᵐ x ∂D3.prod R, ENNReal.ofReal (e x u ^ 2)
        ≤ N.indicator (fun _ => ENNReal.ofReal lam) x
          + ENNReal.ofReal (27 / (4 * lam))
            * (ENNReal.ofReal (X (glue x.1.1 x.1.2.1) x.2 u ^ 4)
              + ENNReal.ofReal (X (glue x.1.1 x.1.2.2) x.2 u ^ 4)
              + ENNReal.ofReal (Lg k ^ 80)) := by
      filter_upwards [hΘ1.quasiMeasurePreserving.ae
          (Measure.quasiMeasurePreserving_fst.ae hpae),
        hΘ2.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae hpae),
        Measure.quasiMeasurePreserving_snd.ae hrae,
        hΘ1.quasiMeasurePreserving.ae (hrule u.1 u.2),
        hΘ2.quasiMeasurePreserving.ae (hrule u.1 u.2)] with x h1 h2 h3 h4 h5
      by_cases hx : x ∈ N
      · rw [Set.indicator_of_mem hx]
        have hYb : |Y (glue x.1.1 x.1.2.1) x.2 u - Y (glue x.1.1 x.1.2.2) x.2 u| ≤ Lg k ^ 20 := by
          have a1 := hY01 (glue x.1.1 x.1.2.1) x.2 u
          have a2 := hY01 (glue x.1.1 x.1.2.2) x.2 u
          rw [abs_le]
          constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
        set X1 : ℝ := X (glue x.1.1 x.1.2.1) x.2 u with hX1
        set X2 : ℝ := X (glue x.1.1 x.1.2.2) x.2 u with hX2
        have habs : |e x u| ≤ |X1| + |X2| + Lg k ^ 20 := by
          simp only [hedef, ← hX1, ← hX2]
          refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) hYb)
        have h4th : e x u ^ 4 ≤ 27 * (X1 ^ 4 + X2 ^ 4 + Lg k ^ 80) := by
          have a1 := pow_le_pow_left₀ (abs_nonneg _) habs 4
          rw [Even.pow_abs (by decide)] at a1
          refine a1.trans ((MaxFormulaPiece_quartic _ _ _).trans_eq ?_)
          rw [Even.pow_abs (by decide), Even.pow_abs (by decide), ← pow_mul]
        have hsq : e x u ^ 2 ≤ lam + 27 / (4 * lam) * (X1 ^ 4 + X2 ^ 4 + Lg k ^ 80) := by
          have a1 : e x u ^ 2 ≤ lam + e x u ^ 4 / (4 * lam) := by
            have a2 : lam + e x u ^ 4 / (4 * lam) - e x u ^ 2
                = (e x u ^ 2 - 2 * lam) ^ 2 / (4 * lam) := by
              field_simp
              ring
            have a3 : 0 ≤ (e x u ^ 2 - 2 * lam) ^ 2 / (4 * lam) :=
              div_nonneg (sq_nonneg _) (by linarith)
            linarith
          have a4 : e x u ^ 4 / (4 * lam) ≤ 27 * (X1 ^ 4 + X2 ^ 4 + Lg k ^ 80) / (4 * lam) :=
            div_le_div_of_nonneg_right h4th (by linarith)
          have a5 : 27 * (X1 ^ 4 + X2 ^ 4 + Lg k ^ 80) / (4 * lam)
              = 27 / (4 * lam) * (X1 ^ 4 + X2 ^ 4 + Lg k ^ 80) := by ring
          linarith
        have hn1 : 0 ≤ X1 ^ 4 := by positivity
        have hn2 : 0 ≤ X2 ^ 4 := by positivity
        have hn3 : 0 ≤ Lg k ^ 80 := by positivity
        have hn4 : 0 ≤ 27 / (4 * lam) := div_nonneg (by norm_num) (by linarith)
        rw [← ENNReal.ofReal_add hn1 hn2, ← ENNReal.ofReal_add (add_nonneg hn1 hn2) hn3,
          ← ENNReal.ofReal_mul hn4, ← ENNReal.ofReal_add hlam.le
          (mul_nonneg hn4 (add_nonneg (add_nonneg hn1 hn2) hn3))]
        exact ENNReal.ofReal_le_ofReal hsq
      · have hx' := hx
        simp only [hN, Set.mem_union, Set.mem_preimage, not_or] at hx'
        obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hx'
        have g1 : GoodAt K k (t + m) (glue x.1.1 x.1.2.1) := by
          by_contra h
          exact n1 (subset_toMeasurable _ _ h)
        have g2 : GoodAt K k (t + m) (glue x.1.1 x.1.2.2) := by
          by_contra h
          exact n2 (subset_toMeasurable _ _ h)
        have g3 : GoodAt K k l x.2 := by
          by_contra h
          exact n3 (subset_toMeasurable _ _ h)
        have g4 : ∀ a ∈ Set.Icc 0 δ, ∀ v : ℝ, |v| ≤ Lg k ^ 10 →
            (∃ z ≤ v, ∀ y ≤ v, sumHJ (glue x.1.1 x.1.2.1) x.2 a y
                ≤ sumHJ (glue x.1.1 x.1.2.1) x.2 a z) ∧
            (∃ z ≤ v, ∀ y ≤ v, sumHJ (glue x.1.1 x.1.2.2) x.2 a y
                ≤ sumHJ (glue x.1.1 x.1.2.2) x.2 a z) := by
          by_contra h
          exact n4 (subset_toMeasurable _ _ h)
        have key : ∀ pb : MapData, ((∀ a c : ℚ, pb.ev a c = pb (a, c)) ∧
              (∀ a : ℚ, ∀ s : ℝ, Tendsto (fun s' => pb.ev a s') (𝓝[<] s) (𝓝 (pb.ev a s))) ∧
              UpperSemicontinuous (fun p : ℝ × ℝ => (pb.ev p.1 p.2).2) ∧
              (∀ c : ℝ, Antitone fun a => (pb.ev a c).2) ∧
              (∀ s : ℝ, Tendsto (fun s' => pb.ev u.1 s') (𝓝[<] s) (𝓝 (pb.ev u.1 s)))) →
            GoodAt K k (t + m) pb →
            (∀ v : ℝ, |v| ≤ Lg k ^ 10 → ∃ z ≤ v, ∀ y ≤ v,
              sumHJ pb x.2 u.1 y ≤ sumHJ pb x.2 u.1 z) →
            (∀ ρ, IsGLB {s | u.2 / l ≤ sumHJ pb x.2 u.1 s} ρ →
              X pb x.2 u = (x.2.ev ρ 0).2 + u.2 / l) →
            X pb x.2 u = (x.2.ev (Lg k ^ 10) 0).2 + u.2 / l + Y pb x.2 u := by
          intro pb p1 p2 p3 p4
          have hp : MaxFormulaPiece_GoodP K k (t + m) pb :=
            ⟨p1.1, p1.2.1, p1.2.2.1, p1.2.2.2.1, p2⟩
          have hxl : ∀ z, Tendsto (sumHJ pb x.2 u.1) (𝓝[<] z) (𝓝 (sumHJ pb x.2 u.1 z)) := by
            intro z
            have a1 := (h3.2.1 z).fst_nhds
            rw [Rat.cast_zero] at a1
            exact (p1.2.2.2.2 z).snd_nhds.add a1
          have hg := (MaxFormulaPiece_good hK hL1 hl hL1Tr hlTr hp g3 hδ1 hΛ1 hΛ2 hΛ3 hi1 hi2
            (hregN _ h3.1) h3.2.1 h3.2.2 hu.1 hu.2 hxl p3 p4 N0 h3.1 hregN κ rfl).1
          simpa only [hYdef] using hg
        have k1 := key _ h1 g1 (fun v hv => (g4 u.1 hu.1 v hv).1) h4
        have k2 := key _ h2 g2 (fun v hv => (g4 u.1 hu.1 v hv).2) h5
        have h0 : e x u = 0 := by
          simp only [hedef]
          rw [k1, k2]
          ring
        rw [h0]
        simp
    have hXm1 : Measurable fun x : (MapData × MapData × MapData) × MapData =>
        ENNReal.ofReal (X (glue x.1.1 x.1.2.1) x.2 u ^ 4) :=
      ENNReal.measurable_ofReal.comp
        ((hXm.comp (hΘ1.measurable.prodMk measurable_const)).pow_const 4)
    have hXm2 : Measurable fun x : (MapData × MapData × MapData) × MapData =>
        ENNReal.ofReal (X (glue x.1.1 x.1.2.2) x.2 u ^ 4) :=
      ENNReal.measurable_ofReal.comp
        ((hXm.comp (hΘ2.measurable.prodMk measurable_const)).pow_const 4)
    have hI : ∀ Θ : (MapData × MapData × MapData) × MapData → MapData × MapData,
        MeasurePreserving Θ (D3.prod R) (P1.prod R) →
        ∫⁻ x, ENNReal.ofReal (X (Θ x).1 (Θ x).2 u ^ 4) ∂D3.prod R ≤ ENNReal.ofReal C4 := by
      intro Θ hΘ
      have hf : Measurable fun y : MapData × MapData => ENNReal.ofReal (X y.1 y.2 u ^ 4) :=
        ENNReal.measurable_ofReal.comp
          ((hXm.comp (measurable_id.prodMk measurable_const)).pow_const 4)
      rw [hΘ.lintegral_comp hf]
      exact hX4 u hu.1 hu.2
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_add_left (measurable_const.indicator hNm), lintegral_indicator_const hNm,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const,
      lintegral_add_left hXm1, lintegral_const, measure_univ, mul_one]
    refine add_le_add (mul_le_mul_right hNmeas _) (mul_le_mul_right ?_ _)
    rw [two_mul]
    exact add_le_add (add_le_add (hI _ hΘ1) (hI _ hΘ2)) le_rfl
  -- the order of integration
  refine (lintegral_mono_ae herr).trans ?_
  have hFm : Measurable fun w : ((MapData × MapData × MapData) × MapData) × (ℝ × ℝ) =>
      ENNReal.ofReal (e w.1 w.2 ^ 2) :=
    ENNReal.measurable_ofReal.comp (hem.pow_const 2)
  have hFm' : Measurable fun w : (MapData × MapData × MapData) × MapData × ℝ × ℝ =>
      ENNReal.ofReal (e (w.1, w.2.1) w.2.2 ^ 2) :=
    hFm.comp (MeasurableEquiv.prodAssoc (α := MapData × MapData × MapData) (β := MapData)
      (γ := ℝ × ℝ)).symm.measurable
  have hswap : ∫⁻ q, ∫⁻ z, ENNReal.ofReal (e (q, z.1) z.2 ^ 2) ∂ R.prod U ∂D3
      = ∫⁻ u, ∫⁻ x, ENNReal.ofReal (e x u ^ 2) ∂D3.prod R ∂U := by
    have h1 := lintegral_prod (μ := D3) (ν := R.prod U) _ hFm'.aemeasurable
    have h2 := (measurePreserving_prodAssoc D3 R U).lintegral_comp hFm'
    have h3 := lintegral_prod_symm' (μ := D3.prod R) (ν := U) _ hFm
    exact h1.symm.trans (h2.symm.trans h3)
  rw [hswap]
  refine (lintegral_mono_ae hbound).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

/-! ### The formula at all interior steps -/

theorem MaxFormulaPiece_holds : MaxFormulaPiece := by
  intro hE hGM μ lw lp hw δ hδ hδ1 T hT
  obtain ⟨Cw, _, hCw, _, hwin⟩ := hw δ hδ hδ1 T hT
  obtain ⟨K, Ct, hK, hCt, htail⟩ := goodEvent_tail lp T hT
  obtain ⟨Cm, hCm⟩ := lw.moments 1
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  set C4 : ℝ := 192 * (T : ℝ) ^ 2 * Cm + 8 * (δ / T) ^ 4 with hC4
  have hC40 : 0 ≤ C4 :=
    add_nonneg (mul_nonneg (by positivity) Cm.coe_nonneg) (by positivity)
  refine ⟨3 * Ct + Cw + 14 * C4 + 7, by positivity, ?_⟩
  have hN : Tendsto (fun k : ℕ => (k : ℝ) ^ 4) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hLg : Tendsto Lg atTop atTop := Real.tendsto_log_atTop.comp hN
  have h80 : ∀ᶠ k : ℕ in atTop, Lg k ^ 80 ≤ (k : ℝ) ^ 4 := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 80 one_ne_zero).comp hN
    filter_upwards [h.eventually_le_const zero_lt_one, eventually_ge_atTop 1] with k hk hk1
    have h0 : (0 : ℝ) < (k : ℝ) ^ 4 := by
      have : (0 : ℝ) < k := by exact_mod_cast hk1
      positivity
    simp only [Function.comp_apply, one_mul, add_zero] at hk
    rw [div_le_one h0] at hk
    exact hk
  set B : ℝ := K * Real.sqrt T with hB
  have hB0 : 0 ≤ B := mul_nonneg hK.le (Real.sqrt_nonneg _)
  filter_upwards [hwin, hLg.eventually_ge_atTop (10 * B + 3),
    hLg.eventually_ge_atTop (T * (2 + 10 * B)), hLg.eventually_gt_atTop (5 * T * B),
    h80, eventually_ge_atTop 2] with k hwk h1 h2 h3 h4 hk2 j hj
  obtain ⟨hjk, hpre, hpost⟩ := hj
  have hΛ : 1 ≤ Lg k := by linarith
  have hΛ4 : (0 : ℝ) < (Lg k ^ 4)⁻¹ := inv_pos.mpr (pow_pos (by linarith) 4)
  have hk0 : (0 : ℚ) < (k : ℚ) ^ 4 := by
    have : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
    positivity
  have hm : 0 < stepLen T k := div_pos hT hk0
  have ht : 0 < preLen T k j := by exact_mod_cast hΛ4.trans_le hpre
  have hl : 0 < postLen T k j := by exact_mod_cast hΛ4.trans_le hpost
  have hsum : preLen T k j + stepLen T k + postLen T k j = T := by
    have hjk' : j ≤ k ^ 4 - 1 := by omega
    have h1k : 1 ≤ k ^ 4 := by omega
    unfold preLen postLen stepLen
    rw [Nat.cast_sub hjk', Nat.cast_sub h1k]
    push_cast
    have := hk0.ne'
    field_simp
    ring
  have hmpre : stepLen T k ≤ preLen T k j := by
    have hj0 : j ≠ 0 := by
      rintro rfl
      simp [preLen] at ht
    have : (1 : ℚ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
    exact le_mul_of_one_le_left hm.le this
  have hmpost : stepLen T k ≤ postLen T k j := by
    have hj0 : k ^ 4 - 1 - j ≠ 0 := by
      intro h
      rw [postLen, h] at hl
      simp at hl
    have : (1 : ℚ) ≤ ((k ^ 4 - 1 - j : ℕ) : ℚ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
    exact le_mul_of_one_le_left hm.le this
  have hi1 : (Lg k ^ 4)⁻¹ ≤ ((preLen T k j + stepLen T k : ℚ) : ℝ) := by
    refine hpre.trans ?_
    exact_mod_cast le_add_of_nonneg_right hm.le
  have hstep : T / (k : ℚ) ^ 4 = stepLen T k := rfl
  have hwk' := hwk j ⟨hjk, hpre, hpost⟩
  have hstepmain := MaxFormulaPiece_step hE hGM lw lp (δ := δ) (K := K) (Ct := Ct)
    (lam := ((k : ℝ) ^ 4) ^ 25) (C4 := C4)
    (εw := ENNReal.ofReal (Cw * (((k : ℝ) ^ 4) ^ 50)⁻¹)) hδ hδ1 hK.le
    (by
      have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      positivity)
    hm ht hl hsum hi1 hpost h1 h2 h3
    (htail k hk2 _ (by rw [hstep]; exact hmpre.trans (le_add_of_nonneg_right hm.le))
      (by linarith))
    (htail k hk2 _ (by rw [hstep]; exact hmpost) (by linarith))
    (fun a c ha hc => MaxFormulaPiece_moment lw hT hCm ha hc)
    (by
      refine le_trans (measure_mono ?_) hwk'
      intro q hq h
      exact hq fun a ha v hv => ⟨(h a ha v hv).1.1, (h a ha v hv).2.1.1⟩)
  refine ⟨hstepmain.1, hstepmain.2.trans ?_⟩
  set N : ℝ := (k : ℝ) ^ 4 with hNdef
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    exact one_le_pow₀ this
  have hN0 : 0 < N := by linarith
  have hexp : Real.exp (-(70 * Lg k)) = (N ^ 70)⁻¹ := by
    have e1 : Lg k = Real.log N := rfl
    rw [e1, Real.exp_neg, show (70 : ℝ) * Real.log N = ((70 : ℕ) : ℝ) * Real.log N by norm_num,
      Real.exp_nat_mul, Real.exp_log hN0]
  have hΛ80 : 0 ≤ Lg k ^ 80 := by positivity
  rw [hexp]
  have h27 : 0 ≤ 27 / (4 * N ^ 25) := by positivity
  have e3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hτ0 : 0 ≤ Ct * (N ^ 70)⁻¹ := by positivity
  have hw0 : 0 ≤ Cw * (N ^ 50)⁻¹ := by positivity
  rw [e3, e2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) hw0,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) hΛ80, ← ENNReal.ofReal_mul h27,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow : ∀ n : ℕ, 20 ≤ n → (N ^ n)⁻¹ ≤ (N ^ 20)⁻¹ := fun n hn =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hN1 hn)
  have t1 : N ^ 25 * (3 * (Ct * (N ^ 70)⁻¹)) ≤ 3 * Ct * (N ^ 20)⁻¹ := by
    have e : N ^ 25 * (3 * (Ct * (N ^ 70)⁻¹)) = 3 * Ct * (N ^ 45)⁻¹ := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (hpow 45 (by norm_num)) (by positivity)
  have t2 : N ^ 25 * (Cw * (N ^ 50)⁻¹) ≤ Cw * (N ^ 20)⁻¹ := by
    have e : N ^ 25 * (Cw * (N ^ 50)⁻¹) = Cw * (N ^ 25)⁻¹ := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (hpow 25 (by norm_num)) hCw.le
  have t3 : 27 / (4 * N ^ 25) * (2 * C4 + Lg k ^ 80) ≤ (14 * C4 + 7) * (N ^ 20)⁻¹ := by
    have a1 : 2 * C4 + Lg k ^ 80 ≤ (2 * C4 + 1) * N := by
      have := mul_le_mul_of_nonneg_left hN1 (show 0 ≤ 2 * C4 by linarith)
      nlinarith
    have a2 := mul_le_mul_of_nonneg_left a1 h27
    have e : 27 / (4 * N ^ 25) * ((2 * C4 + 1) * N) = 27 / 4 * (2 * C4 + 1) * (N ^ 24)⁻¹ := by
      field_simp
    rw [e] at a2
    refine a2.trans (mul_le_mul (by linarith) (hpow 24 (by norm_num)) (by positivity)
      (by linarith))
  have e : (3 * Ct + Cw + 14 * C4 + 7) * (N ^ 20)⁻¹
      = 3 * Ct * (N ^ 20)⁻¹ + Cw * (N ^ 20)⁻¹ + (14 * C4 + 7) * (N ^ 20)⁻¹ := by ring
  rw [mul_add, e]
  linarith

end ArwHyper.Variance
