/-
What both pieces on the convergence of the discrete cut use: the scales along a subsequence, the
transfer from the environment to a representation, the cut identity on a representation, the
facts on the limiting cut input, and the tightness of the discrete cut (lines 938-950).
-/
import PairedD1.Common.ModelMeasure
import PairedD1.LimitFamily.Basics
import PairedD1.LimitFamily.DiscreteMeasurable

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper.CutCommon

/-! ### Two facts on measures -/

theorem tendsto_zero_of_ofReal (f : ℕ → ℝ≥0∞)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, f j ≤ ENNReal.ofReal η) :
    Tendsto f atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  obtain ⟨d, -, hd0, hde⟩ := ENNReal.lt_iff_exists_real_btwn.1 he
  filter_upwards [h d (ENNReal.ofReal_pos.1 hd0)] with j hj
  exact hj.trans hde.le

/-- Events that almost surely occur finitely often have probabilities that tend to zero. -/
theorem tendsto_of_ae_eventually_notMem {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (B : ℕ → Set Ω) (hB : ∀ j, MeasurableSet (B j))
    (h : ∀ᵐ ω ∂P, ∀ᶠ j in atTop, ω ∉ B j) : Tendsto (fun j => P (B j)) atTop (𝓝 0) := by
  set C : ℕ → Set Ω := fun j => ⋃ i, ⋃ (_ : j ≤ i), B i with hC
  have hanti : Antitone C := fun j k hjk =>
    Set.iUnion₂_subset fun i hi => Set.subset_iUnion₂ (s := fun i _ => B i) i (hjk.trans hi)
  have hm : ∀ j, MeasurableSet (C j) := fun j =>
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hB i
  have h0 : P (⋂ j, C j) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with ω hω hmem
    obtain ⟨j, hj⟩ := eventually_atTop.1 hω
    obtain ⟨i, hi, hiB⟩ := Set.mem_iUnion₂.1 (Set.mem_iInter.1 hmem j)
    exact hj i hi hiB
  have ht : Tendsto (fun j => P (C j)) atTop (𝓝 (P (⋂ j, C j))) :=
    tendsto_measure_iInter_atTop (fun j => (hm j).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
  rw [h0] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
    fun j => measure_mono (Set.subset_iUnion₂ (s := fun i _ => B i) j le_rfl)

/-! ### Scales -/

theorem tendsto_floor_div (D : ℕ → ℝ) (hD : Tendsto D atTop atTop) (v : ℝ) :
    Tendsto (fun j => (⌊D j * v⌋ : ℝ) / D j) atTop (𝓝 v) := by
  have h0 : Tendsto (fun j => v - (D j)⁻¹) atTop (𝓝 v) := by
    simpa using tendsto_const_nhds.sub hD.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
  · filter_upwards [hD.eventually_gt_atTop 0] with j hj
    rw [le_div_iff₀ hj, sub_mul, inv_mul_cancel₀ hj.ne']
    linarith [Int.sub_one_lt_floor (D j * v)]
  · filter_upwards [hD.eventually_gt_atTop 0] with j hj
    rw [div_le_iff₀ hj, mul_comm v]
    exact Int.floor_le _

/-- The number of sites of `(x, y]` at level `j`. -/
def len (S : Scales) (j : ℕ) (x y : ℚ) : ℕ := (⌊(S.n j : ℚ) * y⌋ - ⌊(S.n j : ℚ) * x⌋).toNat

theorem floor_cast_mul (n : ℕ) (x : ℚ) : ⌊(n : ℚ) * x⌋ = ⌊(n : ℝ) * (x : ℝ)⌋ := by
  rw [← Rat.floor_cast (α := ℝ)]
  push_cast
  rfl

variable {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales} {φ : ℕ → ℕ}

theorem scalesUpTo (𝓜 : Set Model) (hS : ScaleHyp 𝓜 lam b B κ q S) (j n : ℕ) : ScalesUpTo lam b B (S.Q j) n :=
  ⟨fun m h _ => hS.pos j m h, fun k m h1 h2 _ => hS.ratio j k m h1 h2,
    fun m h _ θ => hS.moment j m h θ⟩

theorem consts (𝓜 : Set Model) (hS : ScaleHyp 𝓜 lam b B κ q S) : Consts 𝓜 lam b B :=
  ⟨hS.lam_mem, hS.b_pos, hS.b_le, hS.B_lt⟩

theorem n_top (𝓜 : Set Model) (hS : ScaleHyp 𝓜 lam b B κ q S) : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp hS.n_top

theorem Q_one_le (𝓜 : Set Model) (hS : ScaleHyp 𝓜 lam b B κ q S) (j n : ℕ) (hn : 1 ≤ n) : S.Q j 1 ≤ S.Q j n := by
  have h := (hS.ratio j 1 n le_rfl hn).2
  have h1 : (((1 : ℕ) : ℝ) / n) ^ b ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ hS.b_pos.le
    rw [div_le_one (by exact_mod_cast hn)]
    exact_mod_cast hn
  have := h.trans h1
  rwa [div_le_one (hS.pos j n hn)] at this

theorem unit_top (𝓜 : Set Model) (hS : ScaleHyp 𝓜 lam b B κ q S) : Tendsto (fun j => S.unit j) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ hS.low_top
  filter_upwards [hS.n_top.eventually_ge_atTop 1] with j hj
  exact (Q_one_le 𝓜) hS _ _ hj

theorem inUnit_top (𝓜 : Set Model) (hS : ScaleHyp 𝓜 lam b B κ q S) :
    Tendsto (fun j => S.inUnit j) atTop atTop :=
  (n_top 𝓜 hS).atTop_mul_atTop₀ (unit_top 𝓜 hS)

theorem pos_units (𝓜 : Set Model) (hS : ScaleHyp 𝓜 lam b B κ q S) :
    ∀ᶠ j in atTop, 0 < (S.n j : ℝ) ∧ 0 < S.unit j ∧ 0 < S.inUnit j := by
  filter_upwards [(n_top 𝓜 hS).eventually_gt_atTop 0, (unit_top 𝓜 hS).eventually_gt_atTop 0]
    with j h1 h2
  exact ⟨h1, h2, mul_pos h1 h2⟩

theorem len_tendsto (𝓜 : Set Model) (hS : ScaleHyp 𝓜 lam b B κ q S) (x y : ℚ) (h : x < y) :
    Tendsto (fun j => (len S j x y : ℝ) / S.n j) atTop (𝓝 ((y : ℝ) - x)) := by
  have ht := (tendsto_floor_div _ (n_top 𝓜 hS) (y : ℝ)).sub
    (tendsto_floor_div _ (n_top 𝓜 hS) (x : ℝ))
  refine ht.congr fun j => ?_
  have hle : ⌊(S.n j : ℚ) * x⌋ ≤ ⌊(S.n j : ℚ) * y⌋ :=
    Int.floor_le_floor (mul_le_mul_of_nonneg_left h.le (by positivity))
  have hc : ((len S j x y : ℕ) : ℤ) = ⌊(S.n j : ℚ) * y⌋ - ⌊(S.n j : ℚ) * x⌋ :=
    Int.toNat_of_nonneg (by omega)
  have hc' : (len S j x y : ℝ) = (⌊(S.n j : ℝ) * (y : ℝ)⌋ : ℝ) - ⌊(S.n j : ℝ) * (x : ℝ)⌋ := by
    rw [← floor_cast_mul, ← floor_cast_mul]
    exact_mod_cast hc
  rw [hc', sub_div]

theorem len_top (𝓜 : Set Model) (hS : ScaleHyp 𝓜 lam b B κ q S) (x y : ℚ) (h : x < y) :
    Tendsto (fun j => len S j x y) atTop atTop := by
  have hxy : (0 : ℝ) < (y : ℝ) - x := by
    have : (x : ℝ) < y := by exact_mod_cast h
    linarith
  have ht : Tendsto (fun j => (len S j x y : ℝ)) atTop atTop := by
    refine (Tendsto.pos_mul_atTop hxy (len_tendsto 𝓜 hS x y h) (n_top 𝓜 hS)).congr' ?_
    filter_upwards [(n_top 𝓜 hS).eventually_gt_atTop 0] with j hj
    exact div_mul_cancel₀ _ hj.ne'
  exact tendsto_natCast_atTop_iff.1 ht

theorem Q_len (𝓜 : Set Model) (hS : ScaleHyp 𝓜 lam b B κ q S) (x y : ℚ) (h : x < y) :
    Tendsto (fun j => S.Q j (len S j x y) / S.unit j) atTop (𝓝 (q ((y : ℝ) - x))) := by
  have hxy : (0 : ℝ) < (y : ℝ) - x := by
    have : (x : ℝ) < y := by exact_mod_cast h
    linarith
  exact hS.conv (fun j => len S j x y) _ hxy (len_tendsto 𝓜 hS x y h)

theorem q_len_pos (𝓜 : Set Model) (hS : ScaleHyp 𝓜 lam b B κ q S) (x y : ℚ) (h : x < y) :
    0 < q ((y : ℝ) - x) := by
  set l : ℝ := (y : ℝ) - x with hl
  have hl0 : 0 < l := by
    have : (x : ℝ) < y := by exact_mod_cast h
    linarith
  have ht := len_tendsto 𝓜 hS x y h
  rw [← hl] at ht
  have hmin : Tendsto (fun j => min (((len S j x y : ℝ) / S.n j) ^ B)
      (((len S j x y : ℝ) / S.n j) ^ b)) atTop (𝓝 (min (l ^ B) (l ^ b))) :=
    (ht.rpow_const (Or.inl hl0.ne')).min (ht.rpow_const (Or.inl hl0.ne'))
  have hq := Q_len 𝓜 hS x y h
  rw [← hl] at hq
  refine lt_of_lt_of_le (lt_min (Real.rpow_pos_of_pos hl0 _) (Real.rpow_pos_of_pos hl0 _))
    (le_of_tendsto_of_tendsto hmin hq ?_)
  filter_upwards [(len_top 𝓜 hS x y h).eventually_ge_atTop 1, hS.n_top.eventually_ge_atTop 1]
    with j hm hn
  have hmpos : (0 : ℝ) < len S j x y := by exact_mod_cast hm
  have hnpos : (0 : ℝ) < S.n j := by exact_mod_cast hn
  rcases le_total (len S j x y) (S.n j) with hc | hc
  · exact (min_le_left _ _).trans (hS.ratio j _ _ hm hc).1
  · refine (min_le_right _ _).trans ?_
    have h2 := (hS.ratio j _ _ hn hc).2
    have hQm := hS.pos j _ hm
    have hQn := hS.pos j _ hn
    have hr : ((len S j x y : ℝ) / S.n j) ^ b = (((S.n j : ℝ) / len S j x y) ^ b)⁻¹ := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    rw [hr]
    have h3 := inv_anti₀ (div_pos hQn hQm) h2
    rwa [inv_div] at h3

/-- The box radius of an interval, in input units. -/
theorem bigD_len (𝓜 : Set Model) (hS : ScaleHyp 𝓜 lam b B κ q S) (x y : ℚ) (h : x < y) :
    Tendsto (fun j => bigD (S.Q j) (len S j x y) / S.inUnit j) atTop
      (𝓝 (((y : ℝ) - x) * q ((y : ℝ) - x))) := by
  have h1 : Tendsto (fun j => ((len S j x y : ℝ) + 1) / S.n j) atTop (𝓝 ((y : ℝ) - x)) := by
    have := (len_tendsto 𝓜 hS x y h).add (n_top 𝓜 hS).inv_tendsto_atTop
    rw [add_zero] at this
    refine this.congr fun j => ?_
    simp only [Pi.inv_apply]
    rw [add_div, one_div]
  refine (h1.mul (Q_len 𝓜 hS x y h)).congr fun j => ?_
  rw [div_mul_div_comm]
  rfl

/-! ### The representation -/

variable (r : Rep lam S φ)

theorem transfer (𝓜 : Set Model) (lineShift : LineShiftStmt 𝓜) (hlam : lam ∈ 𝓜) (j : ℕ) (A : Set (Coord → ℝ))
    (hA : MeasurableSet A) :
    r.P {ω | r.Yd j ω ∈ A} = lawLeft lam {ω | coord lam S (φ j) ω ∈ A} := by
  have h1 : (r.P.map (r.Yd j)) A = r.P {ω | r.Yd j ω ∈ A} :=
    Measure.map_apply (r.meas_d j) hA
  have h2 : ((lawLeft lam).map fun ω => coord lam S (φ j) ω) A
      = lawLeft lam {ω | coord lam S (φ j) ω ∈ A} :=
    Measure.map_apply (L5a_holds 𝓜 lineShift lam S hlam (φ j)) hA
  rw [← h1, ← h2, r.law j]

theorem ae_transfer (𝓜 : Set Model) (lineShift : LineShiftStmt 𝓜) (hlam : lam ∈ 𝓜) (j : ℕ) (A : Set (Coord → ℝ))
    (hA : MeasurableSet A) (h : ∀ᵐ ω ∂lawLeft lam, coord lam S (φ j) ω ∈ A) : ∀ᵐ ω ∂r.P, r.Yd j ω ∈ A := by
  rw [ae_iff] at h ⊢
  exact (transfer (𝓜 := 𝓜) r lineShift hlam j Aᶜ hA.compl).trans h

/-! ### Reading the coordinates -/

theorem floor_ratIn (D : ℝ) (hD : 0 < D) (a : ℤ) : ⌊D * (ratIn D a : ℝ)⌋ = a := by
  have h : ∃ a' : ℚ, ⌊D * (a' : ℝ)⌋ = a := by
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (show (a : ℝ) / D < (a + 1) / D by gcongr; linarith)
    refine ⟨t, Int.floor_eq_iff.2 ⟨?_, ?_⟩⟩
    · rw [div_lt_iff₀ hD] at ht1
      linarith
    · rw [lt_div_iff₀ hD] at ht2
      linarith
  unfold ratIn
  rw [dite_eq_left h]
  exact h.choose_spec

theorem coord_vc (j : ℕ) (x y : ℚ) (h : x < y) (hD : 0 < S.inUnit j) (a c : ℤ) (s : Bool)
    (ω : LineEnv) :
    coord lam S j ω (vc x y (ratIn (S.inUnit j) a) (ratIn (S.inUnit j) c) s)
      = pick s (discAt lam (S.θ j) S j x y a c ω) := by
  simp only [coord, vc, ite_eq_left h, floor_ratIn _ hD]

theorem coord_cc (j : ℕ) (x w y : ℚ) (hxw : x < w) (hwy : w < y) (hD : 0 < S.inUnit j)
    (hk : 0 < len S j x w) (hkm : len S j x w < len S j x y) (a c : ℤ) (s : Bool) (ω : LineEnv) :
    coord lam S j ω (cc x w y (ratIn (S.inUnit j) a) (ratIn (S.inUnit j) c) s)
      = pick s
        (((cutInt lam (S.θ j) ω ⌊(S.n j : ℚ) * x⌋ (len S j x w) (len S j x y) a c).1 : ℝ)
            / S.inUnit j,
          ((cutInt lam (S.θ j) ω ⌊(S.n j : ℚ) * x⌋ (len S j x w) (len S j x y) a c).2 : ℝ)
            / S.unit j) := by
  have h : x < w ∧ w < y := ⟨hxw, hwy⟩
  have hk' : 0 < len S j x w ∧ len S j x w < len S j x y := ⟨hk, hkm⟩
  unfold len at hk'
  simp only [coord, cc, dite_eq_left h]
  congr 1
  unfold discCut cutInt len
  simp only [dite_eq_left hk', floor_ratIn _ hD]

theorem resp_int (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    ((respI lam θ ω u m a c).1 : ℝ) = (resp lam θ ω u m a c).1 ∧
    ((respI lam θ ω u m a c).2 : ℝ) = (resp lam θ ω u m a c).2 := by
  unfold respI resp
  split_ifs <;> simp only [Int.floor_intCast, and_self]

theorem len_split (j : ℕ) (x w y : ℚ) (hwy : w < y) (hk : 0 < len S j x w) :
    ⌊(S.n j : ℚ) * x⌋ + len S j x w = ⌊(S.n j : ℚ) * w⌋ ∧
      len S j x y = len S j x w + len S j w y := by
  have h : ⌊(S.n j : ℚ) * w⌋ ≤ ⌊(S.n j : ℚ) * y⌋ :=
    Int.floor_le_floor (mul_le_mul_of_nonneg_left hwy.le (by positivity))
  unfold len at hk ⊢
  omega

/-! ### The cut identity on coordinates -/

/-- Lines 943-946 on the countable family at level `j`: the cut input is the least `s` with
`H s + J (s - H s) >= 0`, and there is equality at it. -/
def cutSet (S : Scales) (j : ℕ) (x w y : ℚ) (a c : ℤ) : Set (Coord → ℝ) :=
  {z | (∀ v : ℤ, ∃ g : ℤ,
      z (vc x w (ratIn (S.inUnit j) a) (ratIn (S.inUnit j) v) true) = (g : ℝ) / S.unit j) ∧
    ∃ s h : ℤ,
      z (cc x w y (ratIn (S.inUnit j) a) (ratIn (S.inUnit j) c) false) = (s : ℝ) / S.inUnit j ∧
      z (cc x w y (ratIn (S.inUnit j) a) (ratIn (S.inUnit j) c) true) = (h : ℝ) / S.unit j ∧
      z (vc x w (ratIn (S.inUnit j) a) (ratIn (S.inUnit j) s) true) = (h : ℝ) / S.unit j ∧
      z (vc w y (ratIn (S.inUnit j) (s - h)) (ratIn (S.inUnit j) c) false)
        = -((h : ℝ) / S.unit j) ∧
      ∀ v g : ℤ,
        z (vc x w (ratIn (S.inUnit j) a) (ratIn (S.inUnit j) v) true) = (g : ℝ) / S.unit j →
        0 ≤ (g : ℝ) / S.unit j
          + z (vc w y (ratIn (S.inUnit j) (v - g)) (ratIn (S.inUnit j) c) false) → s ≤ v}

theorem measurableSet_cutSet (j : ℕ) (x w y : ℚ) (a c : ℤ) :
    MeasurableSet (cutSet S j x w y a c) := by
  have he : ∀ (i : Coord) (t : ℝ), Measurable fun z : Coord → ℝ => z i = t := fun i t =>
    measurableSet_setOfPred.1 (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
  refine measurableSet_setOfPred.2 (Measurable.and (Measurable.forall fun v =>
    Measurable.exists fun g => he _ _) (Measurable.exists fun s => Measurable.exists fun h =>
    (he _ _).and ((he _ _).and ((he _ _).and ((he _ _).and ?_)))))
  refine Measurable.forall fun v => Measurable.forall fun g => (he _ _).imp
    (Measurable.imp ?_ measurable_const)
  exact measurableSet_setOfPred.1 (measurableSet_le measurable_const
    (measurable_const.add (measurable_pi_apply _)))

theorem coord_mem_cutSet (𝓜 : Set Model) (lineCut : LineCutStmt 𝓜) (hlam : lam ∈ 𝓜) (j : ℕ) (x w y : ℚ)
    (hxw : x < w) (hwy : w < y) (hD : 0 < S.inUnit j) (hQ : 0 < S.unit j)
    (hk : 0 < len S j x w) (hk2 : 0 < len S j w y) (a c : ℤ) :
    ∀ᵐ ω ∂lawLeft lam, coord lam S j ω ∈ cutSet S j x w y a c := by
  obtain ⟨hu, hm⟩ := len_split (S := S) j x w y hwy hk
  have hkm : len S j x w < len S j x y := by omega
  have hsub : len S j x y - len S j x w = len S j w y := by omega
  filter_upwards [lineCut lam hlam] with ω hω
  obtain ⟨hleast, hH, hsum, -⟩ := hω (S.θ j) ⌊(S.n j : ℚ) * x⌋ _ _ hk hkm a c
  rw [hu, hsub] at hleast hsum
  beta_reduce at hleast hH hsum
  set s := (cutInt lam (S.θ j) ω ⌊(S.n j : ℚ) * x⌋ (len S j x w) (len S j x y) a c).1 with hs
  set h := (cutInt lam (S.θ j) ω ⌊(S.n j : ℚ) * x⌋ (len S j x w) (len S j x y) a c).2 with hh
  have hHc : ∀ v : ℤ, coord lam S j ω (vc x w (ratIn (S.inUnit j) a) (ratIn (S.inUnit j) v) true)
      = ((respI lam (S.θ j) ω ⌊(S.n j : ℚ) * x⌋ (len S j x w) a v).2 : ℝ) / S.unit j := by
    intro v
    rw [coord_vc j x w hxw hD, (resp_int _ _ _ _ _ _ _).2]
    rfl
  have hJc : ∀ t : ℤ, coord lam S j ω (vc w y (ratIn (S.inUnit j) t) (ratIn (S.inUnit j) c) false)
      = ((respI lam (S.θ j) ω ⌊(S.n j : ℚ) * w⌋ (len S j w y) t c).1 : ℝ) / S.unit j := by
    intro t
    rw [coord_vc j w y hwy hD, (resp_int _ _ _ _ _ _ _).1]
    rfl
  have hH' : (respI lam (S.θ j) ω ⌊(S.n j : ℚ) * x⌋ (len S j x w) a s).2 = h := hH
  have hsum' : (respI lam (S.θ j) ω ⌊(S.n j : ℚ) * x⌋ (len S j x w) a s).2
      + (respI lam (S.θ j) ω ⌊(S.n j : ℚ) * w⌋ (len S j w y)
        (s - (respI lam (S.θ j) ω ⌊(S.n j : ℚ) * x⌋ (len S j x w) a s).2) c).1 = 0 := hsum
  rw [hH'] at hsum'
  refine ⟨fun v => ⟨_, hHc v⟩, s, h, ?_, ?_, ?_, ?_, ?_⟩
  · rw [coord_cc j x w y hxw hwy hD hk hkm]
    rfl
  · rw [coord_cc j x w y hxw hwy hD hk hkm]
    rfl
  · rw [hHc]
    exact congrArg (fun z : ℤ => (z : ℝ) / S.unit j) hH'
  · rw [hJc]
    have : (respI lam (S.θ j) ω ⌊(S.n j : ℚ) * w⌋ (len S j w y) (s - h) c).1 = -h := by
      omega
    rw [this, Int.cast_neg, neg_div]
  · intro v g hg hle
    rw [hHc, div_left_inj' hQ.ne', Int.cast_inj] at hg
    rw [hJc, ← add_div, le_div_iff₀ hQ, zero_mul] at hle
    refine hleast.2 ?_
    rw [← hg] at hle
    exact_mod_cast hle

/-- The cut identity holds for the copies at all large levels. -/
theorem ae_cutSet (𝓜 : Set Model) (lineCut : LineCutStmt 𝓜) (lineShift : LineShiftStmt 𝓜) (hS : ScaleHyp 𝓜 lam b B κ q S) (hφ : StrictMono φ)
    (x w y : ℚ) (hxw : x < w) (hwy : w < y) (a c : ℕ → ℤ) :
    ∀ᵐ ω ∂r.P, ∀ᶠ j in atTop, r.Yd j ω ∈ cutSet S (φ j) x w y (a j) (c j) := by
  have hev : ∀ᶠ j in atTop, 0 < S.inUnit (φ j) ∧ 0 < S.unit (φ j) ∧ 0 < len S (φ j) x w ∧
      0 < len S (φ j) w y := by
    refine hφ.tendsto_atTop.eventually (p := fun j => 0 < S.inUnit j ∧ 0 < S.unit j ∧
      0 < len S j x w ∧ 0 < len S j w y) ?_
    filter_upwards [pos_units 𝓜 hS, (len_top 𝓜 hS x w hxw).eventually_gt_atTop 0,
      (len_top 𝓜 hS w y hwy).eventually_gt_atTop 0] with j h1 h2 h3
    exact ⟨h1.2.2, h1.2.1, h2, h3⟩
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hev
  have h : ∀ᵐ ω ∂r.P, ∀ j, J ≤ j → r.Yd j ω ∈ cutSet S (φ j) x w y (a j) (c j) := by
    refine ae_all_iff.2 fun j => ?_
    by_cases hj : J ≤ j
    · obtain ⟨h1, h2, h3, h4⟩ := hJ j hj
      filter_upwards [ae_transfer (𝓜 := 𝓜) r lineShift hS.lam_mem j _ (measurableSet_cutSet _ _ _ _ _ _)
        (coord_mem_cutSet (𝓜 := 𝓜) lineCut hS.lam_mem (φ j) x w y hxw hwy h1 h2 h3 h4 (a j) (c j))]
        with ω hω _ using hω
    · exact Eventually.of_forall fun ω h => absurd h hj
  filter_upwards [h] with ω hω
  exact eventually_atTop.2 ⟨J, hω⟩

/-! ### The limiting cut input -/

theorem measurable_crossSum (x w y : ℚ) (a c s : ℝ) :
    Measurable fun ω => crossSum r x w y a c ω s := by
  have hG : Measurable fun ω => limG r x w a s ω :=
    Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limG r x w z.1.1 z.1.2 z.2)
      (f := fun ω => ((a, s), ω)) (measurable_limG r x w) measurable_prodMk_left
  have hF : Measurable fun ω => limF r w y s c ω :=
    Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limF r w y z.1.1 z.1.2 z.2)
      (f := fun ω => ((s, c), ω)) (measurable_limF r w y) measurable_prodMk_left
  exact hG.add hF

/-- The limiting cut input is the infimum of the real levels at which `H + J` is positive. -/
structure CrossFacts (T : ℝ → ℝ) (z : ℝ) : Prop where
  le_of_pos : ∀ s : ℝ, 0 < T s → z ≤ s
  near : ∀ ε : ℝ, 0 < ε → ∃ v : ℚ, z ≤ v ∧ (v : ℝ) < z + ε ∧ 0 < T v
  nonpos : T z ≤ 0
  eq_sInf : z = sInf {s | 0 < T s}
  bdd : BddBelow {s | 0 ≤ T s}

theorem crossFacts_of (T : ℝ → ℝ) (hl : ∀ s, Tendsto T (𝓝[<] s) (𝓝 (T s)))
    (hbot : Tendsto T atBot atBot) (htop : Tendsto T atTop atTop) :
    CrossFacts T (⨅ (s : ℚ) (_ : 0 < T s), (((s : ℝ)) : EReal)).toReal := by
  obtain ⟨M, hM⟩ := eventually_atBot.1 (hbot.eventually_lt_atBot 0)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htop.eventually_gt_atTop 0)
  set U : Set ℝ := {t | ∃ s : ℚ, 0 < T s ∧ t = s} with hU
  have hne : U.Nonempty := by
    obtain ⟨s, hs⟩ := exists_rat_gt N
    exact ⟨s, s, hN _ hs.le, rfl⟩
  have hbdd : BddBelow U := by
    refine ⟨M, ?_⟩
    rintro t ⟨s, hs, rfl⟩
    by_contra h
    exact absurd (hM _ (not_le.1 h).le) (not_lt.2 hs.le)
  have hz : (⨅ (s : ℚ) (_ : 0 < T s), (((s : ℝ)) : EReal)).toReal = sInf U := by
    set E : EReal := ⨅ (s : ℚ) (_ : 0 < T s), (((s : ℝ)) : EReal) with hE
    have h1 : ((sInf U : ℝ) : EReal) ≤ E :=
      le_iInf₂ fun s hs => EReal.coe_le_coe_iff.2 (csInf_le hbdd ⟨s, hs, rfl⟩)
    obtain ⟨t, s, hs, rfl⟩ := hne
    have h2 : E ≤ ((s : ℝ) : EReal) := iInf₂_le s hs
    have htop' : E ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) h2
    have hbot' : E ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h1
    have hc : ((E.toReal : ℝ) : EReal) = E := EReal.coe_toReal htop' hbot'
    refine le_antisymm (le_csInf ⟨_, s, hs, rfl⟩ ?_) (EReal.coe_le_coe_iff.1 (hc.symm ▸ h1))
    rintro t ⟨s', hs', rfl⟩
    refine EReal.coe_le_coe_iff.1 ?_
    rw [hc]
    exact iInf₂_le s' hs'
  rw [hz]
  have hle : ∀ s : ℝ, 0 < T s → sInf U ≤ s := by
    intro s hs
    have : ∀ᶠ t in 𝓝[<] s, 0 < T t := (hl s).eventually_const_lt hs
    obtain ⟨l, hls, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 this
    obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (Set.mem_Iio.1 hls)
    exact (csInf_le hbdd ⟨v, hsub ⟨hv1, hv2⟩, rfl⟩).trans hv2.le
  have hbddT : BddBelow {s | 0 ≤ T s} := by
    refine ⟨M, fun s hs => ?_⟩
    by_contra h
    exact absurd (hM _ (not_le.1 h).le) (not_lt.2 hs)
  refine ⟨hle, ?_, ?_, ?_, hbddT⟩
  · intro ε hε
    obtain ⟨t, ⟨v, hv, rfl⟩, ht⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf U) hε)
    exact ⟨v, csInf_le hbdd ⟨v, hv, rfl⟩, ht, hv⟩
  · by_contra h
    have : ∀ᶠ t in 𝓝[<] (sInf U), 0 < T t := (hl _).eventually_const_lt (not_le.1 h)
    obtain ⟨l, hls, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 this
    obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (Set.mem_Iio.1 hls)
    exact absurd (csInf_le hbdd ⟨v, hsub ⟨hv1, hv2⟩, rfl⟩) (not_le.2 hv2)
  · have hne' : {s : ℝ | 0 < T s}.Nonempty := by
      obtain ⟨t, s, hs, rfl⟩ := hne
      exact ⟨s, hs⟩
    refine le_antisymm (le_csInf hne' hle) (le_csInf hne ?_)
    rintro t ⟨s, hs, rfl⟩
    exact csInf_le ⟨sInf U, hle⟩ hs

theorem ae_crossFacts (𝓜 : Set Model) (ext : ExtStmt) (rises : RisesStmt 𝓜) (boxT : BoxTailStmt 𝓜)
    (tails : TailsStmt 𝓜) (hS : ScaleHyp 𝓜 lam b B κ q S) (hφ : StrictMono φ) (x w y : ℚ)
    (hxw : x < w) (hwy : w < y) (a c : ℝ) :
    ∀ᵐ ω ∂r.P, CrossFacts (crossSum r x w y a c ω) (limR r x w y a c ω) := by
  filter_upwards [rises.1 lam b B κ q S hS φ hφ r x w hxw,
    rises.1 lam b B κ q S hS φ hφ r w y hwy,
    tails lam b B κ q S hS φ hφ r (boxT lam b B κ q S hS φ hφ r) x w y hxw hwy a c]
    with ω h1 h2 h3
  refine crossFacts_of _ (fun s => ?_) h3.1 h3.2
  exact ((ext _ h1.2.1).2.2.2.2.1 a s).add ((ext _ h2.1).2.2.2.2.2.1 s c)

/-! ### Tightness of the discrete cut, line 948 -/

theorem tight (𝓜 : Set Model) (cutT : CutTightStmt 𝓜) (lineShift : LineShiftStmt 𝓜) (hS : ScaleHyp 𝓜 lam b B κ q S) (hφ : StrictMono φ)
    (x w y : ℚ) (hxw : x < w) (hwy : w < y) (α γ : ℝ) (a c : ℕ → ℤ)
    (ha : Tendsto (fun j => (a j : ℝ) / S.inUnit (φ j)) atTop (𝓝 α))
    (hc : Tendsto (fun j => (c j : ℝ) / S.inUnit (φ j)) atTop (𝓝 γ)) (η : ℝ) (hη : 0 < η) :
    ∃ K : ℝ, ∀ᶠ j in atTop, r.P {ω | K < |(ycut r j x w y (a j) (c j) ω).1| ∨
      K < |(ycut r j x w y (a j) (c j) ω).2|} ≤ ENNReal.ofReal η := by
  have hxy : x < y := hxw.trans hwy
  have hl : (0 : ℝ) < (y : ℝ) - x := by
    have : (x : ℝ) < y := by exact_mod_cast hxy
    linarith
  have hl1 : (0 : ℝ) < (w : ℝ) - x := by
    have : (x : ℝ) < w := by exact_mod_cast hxw
    linarith
  have hl2 : (0 : ℝ) < (y : ℝ) - w := by
    have : (w : ℝ) < y := by exact_mod_cast hwy
    linarith
  have hq : 0 < q ((y : ℝ) - x) := q_len_pos 𝓜 hS x y hxy
  set ρ : ℝ := ((y : ℝ) - x) * q ((y : ℝ) - x) with hρ
  have hρ0 : 0 < ρ := mul_pos hl hq
  set τ : ℝ := min ((w : ℝ) - x) ((y : ℝ) - w) / (2 * ((y : ℝ) - x)) with hτ
  have hτ0 : 0 < τ := div_pos (lt_min hl1 hl2) (by linarith)
  set A : ℝ := (|α| + |γ| + 1) * (2 / ρ) with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨K, Q0, m0, hK⟩ := cutT lam b B τ A (consts 𝓜 hS) hτ0 hA0 η hη
  set K' : ℝ := max (|K| * (2 * ρ)) (|K| * (2 * q ((y : ℝ) - x))) with hK'
  refine ⟨K', ?_⟩
  have hφt := hφ.tendsto_atTop
  have hsum : ∀ j, 0 < len S j x w → len S j x y = len S j x w + len S j w y := fun j h =>
    (len_split j x w y hwy h).2
  have e1 : ∀ᶠ j in atTop, max m0 1 ≤ len S j x w ∧ max m0 1 ≤ len S j w y ∧
      τ * len S j x y ≤ len S j x w ∧ τ * len S j x y ≤ len S j w y ∧ Q0 ≤ S.Q j 1 ∧
      ρ / 2 ≤ bigD (S.Q j) (len S j x y) / S.inUnit j ∧
      bigD (S.Q j) (len S j x y) / S.inUnit j ≤ 2 * ρ ∧
      S.Q j (len S j x y) / S.unit j ≤ 2 * q ((y : ℝ) - x) := by
    have hfrac : ∀ u v : ℚ, u < v → τ < ((v : ℝ) - u) / ((y : ℝ) - x) →
        ∀ᶠ j in atTop, τ * len S j x y ≤ len S j u v := by
      intro u v huv h
      have ht := (len_tendsto 𝓜 hS u v huv).div (len_tendsto 𝓜 hS x y hxy) hl.ne'
      filter_upwards [ht.eventually_const_lt h, (n_top 𝓜 hS).eventually_gt_atTop 0,
        (len_top 𝓜 hS x y hxy).eventually_gt_atTop 0] with j hj hn hm
      have hm' : (0 : ℝ) < len S j x y := by exact_mod_cast hm
      simp only [Pi.div_apply] at hj
      rw [div_div_div_cancel_right₀ hn.ne', lt_div_iff₀ hm'] at hj
      exact hj.le
    have hτ1 : τ < ((w : ℝ) - x) / ((y : ℝ) - x) := by
      rw [hτ, div_lt_div_iff₀ (by linarith) hl]
      nlinarith [min_le_left ((w : ℝ) - x) ((y : ℝ) - w), lt_min hl1 hl2]
    have hτ2 : τ < ((y : ℝ) - w) / ((y : ℝ) - x) := by
      rw [hτ, div_lt_div_iff₀ (by linarith) hl]
      nlinarith [min_le_right ((w : ℝ) - x) ((y : ℝ) - w), lt_min hl1 hl2]
    have hD := bigD_len 𝓜 hS x y hxy
    rw [← hρ] at hD
    filter_upwards [(len_top 𝓜 hS x w hxw).eventually_ge_atTop (max m0 1),
      (len_top 𝓜 hS w y hwy).eventually_ge_atTop (max m0 1), hfrac x w hxw hτ1,
      hfrac w y hwy hτ2, hS.low_top.eventually_ge_atTop Q0,
      hD.eventually_const_le (show ρ / 2 < ρ by linarith),
      hD.eventually_le_const (show ρ < 2 * ρ by linarith),
      (Q_len 𝓜 hS x y hxy).eventually_le_const
        (show q ((y : ℝ) - x) < 2 * q ((y : ℝ) - x) by linarith)] with j h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have e2 : ∀ᶠ j in atTop, |(a j : ℝ) / S.inUnit (φ j)| ≤ |α| + |γ| + 1 ∧
      |(c j : ℝ) / S.inUnit (φ j)| ≤ |α| + |γ| + 1 := by
    filter_upwards [ha.abs.eventually_le_const (show |α| < |α| + |γ| + 1 by
        linarith [abs_nonneg γ]),
      hc.abs.eventually_le_const (show |γ| < |α| + |γ| + 1 by linarith [abs_nonneg α])]
      with j h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hφt.eventually e1, hφt.eventually (pos_units 𝓜 hS), e2] with j h1 hp h2
  obtain ⟨hk, hk2, hτk, hτk2, hQ0, hlo, hhi, hQm⟩ := h1
  obtain ⟨-, hQ, hD⟩ := hp
  obtain ⟨ha', hc'⟩ := h2
  have hk0 : 0 < len S (φ j) x w := lt_of_lt_of_le (by omega) hk
  have hk20 : 0 < len S (φ j) w y := lt_of_lt_of_le (by omega) hk2
  have hm := hsum (φ j) hk0
  have hkm : len S (φ j) x w < len S (φ j) x y := by omega
  have hsub : len S (φ j) x y - len S (φ j) x w = len S (φ j) w y := by omega
  have hin : ∀ z : ℤ, |(z : ℝ) / S.inUnit (φ j)| ≤ |α| + |γ| + 1 →
      |(z : ℝ)| ≤ A * bigD (S.Q (φ j)) (len S (φ j) x y) := by
    intro z hz
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD] at hz
    refine hz.trans ?_
    rw [hA, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_div_iff₀ hD] at hlo
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ0]
    linarith
  have key := hK (len S (φ j) x y) (S.Q (φ j)) (scalesUpTo 𝓜 hS _ _) hQ0 (S.θ (φ j))
    ⌊(S.n (φ j) : ℚ) * x⌋ (len S (φ j) x w) (len S (φ j) x y) (le_trans (le_max_left _ _) hk)
    (by rw [hsub]; exact le_trans (le_max_left _ _) hk2) hk0 hkm le_rfl hτk
    (by rw [hsub]; exact hτk2) (a j) (c j) (hin _ ha') (hin _ hc')
  set E : Set (Coord → ℝ) := {z |
    K' < |z (cc x w y (ratIn (S.inUnit (φ j)) (a j)) (ratIn (S.inUnit (φ j)) (c j)) false)| ∨
    K' < |z (cc x w y (ratIn (S.inUnit (φ j)) (a j)) (ratIn (S.inUnit (φ j)) (c j)) true)|} with hE
  have hEm : MeasurableSet E :=
    (measurableSet_lt measurable_const (measurable_pi_apply _).abs).union
      (measurableSet_lt measurable_const (measurable_pi_apply _).abs)
  change r.P {ω | r.Yd j ω ∈ E} ≤ _
  rw [transfer (𝓜 := 𝓜) r lineShift hS.lam_mem j E hEm]
  refine le_trans (measure_mono fun ω hω => ?_) key
  simp only [hE, Set.mem_ofPred_eq,
    coord_cc (φ j) x w y hxw hwy hD hk0 hkm, pick, Bool.false_eq_true, ite_false, ite_true,
    abs_div, abs_of_pos hD, abs_of_pos hQ, lt_div_iff₀ hD, lt_div_iff₀ hQ] at hω ⊢
  have hbig : 0 ≤ bigD (S.Q (φ j)) (len S (φ j) x y) :=
    (mul_nonneg (by positivity) (hS.pos _ _ (by omega)).le)
  refine hω.imp (fun h => lt_of_le_of_lt ?_ h) (fun h => lt_of_le_of_lt ?_ h)
  · rw [div_le_iff₀ hD] at hhi
    calc K * bigD (S.Q (φ j)) (len S (φ j) x y)
        ≤ |K| * bigD (S.Q (φ j)) (len S (φ j) x y) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hbig
      _ ≤ |K| * (2 * ρ * S.inUnit (φ j)) := mul_le_mul_of_nonneg_left hhi (abs_nonneg _)
      _ = |K| * (2 * ρ) * S.inUnit (φ j) := by ring
      _ ≤ K' * S.inUnit (φ j) := mul_le_mul_of_nonneg_right (le_max_left _ _) hD.le
  · rw [div_le_iff₀ hQ] at hQm
    calc K * S.Q (φ j) (len S (φ j) x y)
        ≤ |K| * S.Q (φ j) (len S (φ j) x y) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (hS.pos _ _ (by omega)).le
      _ ≤ |K| * (2 * q ((y : ℝ) - x) * S.unit (φ j)) :=
          mul_le_mul_of_nonneg_left hQm (abs_nonneg _)
      _ = |K| * (2 * q ((y : ℝ) - x)) * S.unit (φ j) := by ring
      _ ≤ K' * S.unit (φ j) := mul_le_mul_of_nonneg_right (le_max_right _ _) hQ.le

theorem tendsto_floor_div' (D : ℕ → ℝ) (hD : Tendsto D atTop atTop) (w : ℕ → ℝ) (v : ℝ)
    (hw : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun j => (⌊D j * w j⌋ : ℝ) / D j) atTop (𝓝 v) := by
  have h0 : Tendsto (fun j => w j - (D j)⁻¹) atTop (𝓝 v) := by
    simpa using hw.sub hD.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 hw ?_ ?_
  · filter_upwards [hD.eventually_gt_atTop 0] with j hj
    rw [le_div_iff₀ hj, sub_mul, inv_mul_cancel₀ hj.ne']
    linarith [Int.sub_one_lt_floor (D j * w j)]
  · filter_upwards [hD.eventually_gt_atTop 0] with j hj
    rw [div_le_iff₀ hj, mul_comm (w j)]
    exact Int.floor_le _

/-- A sequence that agrees with a convergent subsequence on its indices and is the limit
elsewhere converges. -/
theorem tendsto_extend (f : ℕ → ℝ) (v : ℝ) (κ : ℕ → ℕ) (hκ : StrictMono κ)
    (h : Tendsto (fun n => f (κ n)) atTop (𝓝 v)) [DecidablePred (· ∈ Set.range κ)] :
    Tendsto (fun j => if j ∈ Set.range κ then f j else v) atTop (𝓝 v) := by
  refine tendsto_def.2 fun U hU => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_mem hU)
  filter_upwards [eventually_gt_atTop (κ N)] with j hj
  simp only [Set.mem_preimage]
  split_ifs with hr
  · obtain ⟨n, rfl⟩ := hr
    exact hN n (hκ.lt_iff_lt.1 hj).le
  · exact mem_of_mem_nhds hU

theorem measurable_limF_at (x y : ℚ) (a c : ℝ) : Measurable fun ω => limF r x y a c ω :=
  Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limF r x y z.1.1 z.1.2 z.2)
    (f := fun ω => ((a, c), ω)) (measurable_limF r x y) measurable_prodMk_left

theorem measurable_limG_at (x y : ℚ) (a c : ℝ) : Measurable fun ω => limG r x y a c ω :=
  Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limG r x y z.1.1 z.1.2 z.2)
    (f := fun ω => ((a, c), ω)) (measurable_limG r x y) measurable_prodMk_left

theorem measurable_Yd (j : ℕ) (i : Coord) : Measurable fun ω => r.Yd j ω i :=
  (measurable_pi_apply i).comp (r.meas_d j)

theorem ae_conv (i : Coord) : ∀ᵐ ω ∂r.P, Tendsto (fun j => r.Yd j ω i) atTop (𝓝 (r.Y ω i)) := by
  filter_upwards [r.conv] with ω hω
  exact tendsto_pi_nhds.1 hω i

theorem eventually_le_of_tendsto_zero {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) (η : ℝ)
    (hη : 0 < η) : ∀ᶠ j in atTop, f j ≤ ENNReal.ofReal η :=
  h.eventually_le_const (ENNReal.ofReal_pos.2 hη)

/-! ### Upper semicontinuity along a subsequence -/

/-- Along indices where the discrete cut input converges and the flux is bounded, the flux and
its negative are asymptotically at most the two limiting fluxes at the limit point. -/
theorem ae_uscAlong (𝓜 : Set Model) (lineCut : LineCutStmt 𝓜) (lineShift : LineShiftStmt 𝓜) (rises : RisesStmt 𝓜)
    (hS : ScaleHyp 𝓜 lam b B κ q S) (hφ : StrictMono φ) (x w y : ℚ) (hxw : x < w) (hwy : w < y)
    (α γ : ℝ) (a c : ℕ → ℤ)
    (ha : Tendsto (fun j => (a j : ℝ) / S.inUnit (φ j)) atTop (𝓝 α))
    (hc : Tendsto (fun j => (c j : ℝ) / S.inUnit (φ j)) atTop (𝓝 γ)) :
    ∀ᵐ ω ∂r.P, ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ z K : ℝ,
      Tendsto (fun n => (ycut r (ψ n) x w y (a (ψ n)) (c (ψ n)) ω).1) atTop (𝓝 z) →
      (∀ n, |(ycut r (ψ n) x w y (a (ψ n)) (c (ψ n)) ω).2| ≤ K) → ∀ d : ℝ, 0 < d →
      ∀ᶠ n in atTop,
        (ycut r (ψ n) x w y (a (ψ n)) (c (ψ n)) ω).2 ≤ limG r x w α z ω + d ∧
        -(ycut r (ψ n) x w y (a (ψ n)) (c (ψ n)) ω).2 ≤ limF r w y z γ ω + d := by
  have hDtop : Tendsto (fun j => S.inUnit (φ j)) atTop atTop :=
    (inUnit_top 𝓜 hS).comp hφ.tendsto_atTop
  have hntop : Tendsto (fun j => (S.n (φ j) : ℝ)) atTop atTop :=
    (n_top 𝓜 hS).comp hφ.tendsto_atTop
  filter_upwards [ae_cutSet (𝓜 := 𝓜) r lineCut lineShift hS hφ x w y hxw hwy a c,
    (rises.2) lam b B κ q S hS φ hφ r x w hxw, (rises.2) lam b B κ q S hS φ hφ r w y hwy]
    with ω hcut hu1 hu2
  intro ψ hψ z K hz hK d hd
  classical
  set s1 : ℕ → ℝ := fun j => (ycut r j x w y (a j) (c j) ω).1 with hs1
  set s2 : ℕ → ℝ := fun j => (ycut r j x w y (a j) (c j) ω).1
    - (ycut r j x w y (a j) (c j) ω).2 / S.n (φ j) with hs2
  have hs1t : Tendsto (fun n => s1 (ψ n)) atTop (𝓝 z) := hz
  have hs2t : Tendsto (fun n => s2 (ψ n)) atTop (𝓝 z) := by
    have h0 : Tendsto (fun n => (ycut r (ψ n) x w y (a (ψ n)) (c (ψ n)) ω).2
        / S.n (φ (ψ n))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n => K / S.n (φ (ψ n))) (fun n => ?_)
        ((hntop.comp hψ.tendsto_atTop).const_div_atTop K)
      rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (hK n) (Nat.cast_nonneg _)
    have := hs1t.sub h0
    rwa [sub_zero] at this
  set c1 : ℕ → ℤ := fun j => ⌊S.inUnit (φ j) * (if j ∈ Set.range ψ then s1 j else z)⌋ with hc1
  set t1 : ℕ → ℤ := fun j => ⌊S.inUnit (φ j) * (if j ∈ Set.range ψ then s2 j else z)⌋ with ht1
  have hc1t : Tendsto (fun j => (c1 j : ℝ) / S.inUnit (φ j)) atTop (𝓝 z) :=
    tendsto_floor_div' _ hDtop _ _ (tendsto_extend s1 z ψ hψ hs1t)
  have ht1t : Tendsto (fun j => (t1 j : ℝ) / S.inUnit (φ j)) atTop (𝓝 z) :=
    tendsto_floor_div' _ hDtop _ _ (tendsto_extend s2 z ψ hψ hs2t)
  have g1 := hψ.tendsto_atTop.eventually (hu1 a c1 α z ha hc1t d hd)
  have g2 := hψ.tendsto_atTop.eventually (hu2 t1 c z γ ht1t hc d hd)
  filter_upwards [g1, g2, hψ.tendsto_atTop.eventually hcut,
    hψ.tendsto_atTop.eventually (hφ.tendsto_atTop.eventually (pos_units 𝓜 hS))] with n h1 h2 h3 h4
  set j := ψ n with hj
  have hjr : j ∈ Set.range ψ := ⟨n, rfl⟩
  obtain ⟨hn, hU, hD⟩ := h4
  obtain ⟨-, s, h, es, eh, eH, eJ, -⟩ := h3
  have hy1 : (ycut r j x w y (a j) (c j) ω).1 = (s : ℝ) / S.inUnit (φ j) := es
  have hy2 : (ycut r j x w y (a j) (c j) ω).2 = (h : ℝ) / S.unit (φ j) := eh
  have hc1j : c1 j = s := by
    have : S.inUnit (φ j) * s1 j = s := by
      simp only [hs1, hy1]
      exact mul_div_cancel₀ _ hD.ne'
    simp only [hc1, ite_eq_left hjr, this, Int.floor_intCast]
  have ht1j : t1 j = s - h := by
    have : S.inUnit (φ j) * s2 j = ((s - h : ℤ) : ℝ) := by
      have hDU : S.inUnit (φ j) = S.n (φ j) * S.unit (φ j) := rfl
      have hn0 : (S.n (φ j) : ℝ) ≠ 0 := hn.ne'
      have hU0 : S.unit (φ j) ≠ 0 := hU.ne'
      simp only [hs2, hy1, hy2, hDU]
      push_cast
      field_simp
    simp only [ht1, ite_eq_left hjr, this, Int.floor_intCast]
  have k1 : (h : ℝ) / S.unit (φ j) ≤ limG r x w α z ω + d := by
    have := h1.2
    change r.Yd j ω (vc x w (ratIn (S.inUnit (φ j)) (a j)) (ratIn (S.inUnit (φ j)) (c1 j)) true)
      ≤ limG r x w α z ω + d at this
    rwa [hc1j, eH] at this
  have k2 : -((h : ℝ) / S.unit (φ j)) ≤ limF r w y z γ ω + d := by
    have := h2.1
    change r.Yd j ω (vc w y (ratIn (S.inUnit (φ j)) (t1 j)) (ratIn (S.inUnit (φ j)) (c j)) false)
      ≤ limF r w y z γ ω + d at this
    rwa [ht1j, eJ] at this
  rw [hy2]
  exact ⟨k1, k2⟩

end ArwHyper.CutCommon
