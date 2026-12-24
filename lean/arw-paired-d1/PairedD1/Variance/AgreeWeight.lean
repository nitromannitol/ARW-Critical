/-
`AgreeWeightPiece`: the second claim of `hyperuniformity:le:agree`, lines 1739 to 1743, with the
proof of lines 1746 to 1760 and 1768 to 1788.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Variance.Steps
import PairedD1.Variance.Agree

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

attribute [local irreducible] ArwHyper.glue ArwHyper.MapData.ev

/-! ### Cells and offsets -/

theorem AgreeWeightPiece_mem_cells {k i : ℕ} {n : ℤ} {z0 : ℝ} (hk : 1 ≤ k)
    (h : z0 ∈ cellC k i n) (hz : |z0| ≤ Lg k ^ 20) : n ∈ cells k i := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hw : 0 < gridW k := by unfold gridW; positivity
  have hm : 0 ≤ marg k := by unfold marg; positivity
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := abs_le.1 hz
  unfold cells
  rw [Finset.mem_Icc]
  constructor
  · have : ⌈(-(Lg k ^ 20) - offs k i) / gridW k⌉ ≤ n + 1 := by
      refine Int.ceil_le.2 ?_
      rw [div_le_iff₀ hw]
      push_cast
      linarith
    omega
  · refine Int.le_floor.2 ?_
    rw [le_div_iff₀ hw]
    linarith

/-- A point of the window lies outside all open cells for at most `k ^ 3 + 1` offsets,
lines 1768 to 1772. -/
theorem AgreeWeightPiece_offsets {k : ℕ} (hk : 1 ≤ k) (z0 : ℝ) (hz : |z0| ≤ Lg k ^ 20)
    (s : Finset (Fin (k ^ 4)))
    (hs : ∀ i ∈ s, ∀ n ∈ cells k i, z0 ∉ cellC k i n) : s.card ≤ k ^ 3 + 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set K : ℤ := (k : ℤ) ^ 4 with hK
  have hK0 : 0 < K := by
    have : (0 : ℤ) < k := by exact_mod_cast hk
    positivity
  set u : ℝ := (z0 * (k : ℝ) ^ 2 + 1 / (2 * k)) * (k : ℝ) ^ 4 with hu
  set N : ℤ := ⌊u⌋ with hN
  have hmem : ∀ i ∈ s, (N - (i : ℕ)) % K ≤ (k : ℤ) ^ 3 := by
    intro i hi
    by_contra hcon
    set j : ℤ := (N - (i : ℕ)) % K with hj
    set q : ℤ := (N - (i : ℕ)) / K with hq
    have hdiv : K * q + j = N - (i : ℕ) := Int.mul_ediv_add_emod _ _
    have hj1 : (k : ℤ) ^ 3 + 1 ≤ j := by omega
    have hj2 : j + 1 ≤ K := Int.emod_lt_of_pos _ hK0
    have hj1' : (k : ℝ) ^ 3 + 1 ≤ (j : ℝ) := by exact_mod_cast hj1
    have hj2' : (j : ℝ) + 1 ≤ (k : ℝ) ^ 4 := by
      have : ((j + 1 : ℤ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj2
      simpa [hK] using this
    have hf1 : (N : ℝ) ≤ u := Int.floor_le u
    have hf2 : u < (N : ℝ) + 1 := Int.lt_floor_add_one u
    have hN' : (N : ℝ) = (k : ℝ) ^ 4 * q + j + (i : ℕ) := by
      have : (N : ℤ) = K * q + j + (i : ℕ) := by omega
      have h := congrArg (fun x : ℤ => (x : ℝ)) this
      simpa [hK] using h
    have hlow : (k : ℝ) ^ 4 * q + (i : ℕ) + (k : ℝ) ^ 3 < u - 0 := by linarith
    have hhigh : u < (k : ℝ) ^ 4 * q + (i : ℕ) + (k : ℝ) ^ 4 := by linarith
    have hcell : z0 ∈ cellC k i q := by
      have hk4 : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
      have e1 : offs k i + q * gridW k + marg k / 2
          = ((k : ℝ) ^ 4 * q + (i : ℕ) + (k : ℝ) ^ 3 / 2) / ((k : ℝ) ^ 2 * (k : ℝ) ^ 4) := by
        unfold offs gridW marg
        field_simp
        ring
      have e2 : offs k i + (q + 1) * gridW k - marg k / 2
          = ((k : ℝ) ^ 4 * q + (i : ℕ) + (k : ℝ) ^ 4 - (k : ℝ) ^ 3 / 2)
            / ((k : ℝ) ^ 2 * (k : ℝ) ^ 4) := by
        unfold offs gridW marg
        field_simp
        ring
      have e3 : z0 = (u - (k : ℝ) ^ 3 / 2) / ((k : ℝ) ^ 2 * (k : ℝ) ^ 4) := by
        rw [hu]
        field_simp
        ring
      refine ⟨?_, ?_⟩
      · rw [e1, e3]
        exact div_lt_div_of_pos_right (by linarith) (by positivity)
      · rw [e2, e3]
        exact div_lt_div_of_pos_right (by linarith) (by positivity)
    exact hs i hi q (AgreeWeightPiece_mem_cells hk hcell hz) hcell
  have hcard : s.card ≤ (Finset.Icc (0 : ℤ) ((k : ℤ) ^ 3)).card := by
    refine Finset.card_le_card_of_injOn (fun i => (N - (i : ℕ)) % K) (fun i hi => ?_) ?_
    · rw [Finset.coe_Icc]
      exact ⟨Int.emod_nonneg _ hK0.ne', hmem i hi⟩
    · intro i _ i' _ h
      have h1 : K ∣ ((N - (i' : ℕ)) - (N - (i : ℕ))) := Int.ModEq.dvd h
      have h2 : ((N - (i' : ℕ)) - (N - (i : ℕ)) : ℤ) = ((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ) := by ring
      rw [h2] at h1
      have hi1 : ((i : ℕ) : ℤ) < K := by rw [hK]; exact_mod_cast i.2
      have hi2 : ((i' : ℕ) : ℤ) < K := by rw [hK]; exact_mod_cast i'.2
      have h3 : ((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ) = 0 := by
        refine Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.2 ⟨by omega, by omega⟩)
      exact Fin.ext (by omega)
  refine hcard.trans (le_of_eq ?_)
  rw [Int.card_Icc, sub_zero]
  have : ((k : ℤ) ^ 3 + 1) = ((k ^ 3 + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]

/-! ### The rational supremum of `H + J` -/

/-- The supremum of `H + J` over the rationals of `C` up to `v`. -/
noncomputable def AgreeWeightPiece_sup (C : Set ℝ) (p b r : MapData) (a v : ℝ) : EReal :=
  open Classical in
  ⨆ z : ℚ, if (z : ℝ) ∈ C ∧ (z : ℝ) ≤ v then ((sumHJ (glue p b) r a z : ℝ) : EReal) else ⊥

theorem AgreeWeightPiece_le_sup {C : Set ℝ} {p b r : MapData} {a v : ℝ} {z : ℚ}
    (h1 : (z : ℝ) ∈ C) (h2 : (z : ℝ) ≤ v) :
    ((sumHJ (glue p b) r a z : ℝ) : EReal) ≤ AgreeWeightPiece_sup C p b r a v := by
  classical
  exact le_iSup_of_le z (by rw [ite_eq_left ⟨h1, h2⟩])

theorem AgreeWeightPiece_sup_le {C : Set ℝ} {p b r : MapData} {a v : ℝ} {x : EReal}
    (h : ∀ z : ℚ, (z : ℝ) ∈ C → (z : ℝ) ≤ v → ((sumHJ (glue p b) r a z : ℝ) : EReal) ≤ x) :
    AgreeWeightPiece_sup C p b r a v ≤ x := by
  classical
  refine iSup_le fun z => ?_
  split_ifs with hz
  · exact h z hz.1 hz.2
  · exact bot_le

/-- With a copy that agrees on a cell, `M_i` is the supremum of `H + J`, line 1760. -/
theorem AgreeWeightPiece_mcopy {p b e r : MapData} {I C : Set ℝ} {a v : ℝ}
    (h : ∀ z : ℚ, (z : ℝ) ∈ C → (z : ℝ) ≤ v → Hcopy p e I a z = (((glue p b).ev a z).2 : EReal)) :
    Mcopy p e r I C a v = AgreeWeightPiece_sup C p b r a v := by
  refine le_antisymm (iSup_le fun z => ?_) (AgreeWeightPiece_sup_le fun z h1 h2 => ?_)
  · rw [h z.1 z.2.1 z.2.2, ← EReal.coe_add]
    exact AgreeWeightPiece_le_sup z.2.1 z.2.2
  · refine le_iSup_of_le ⟨z, h1, h2⟩ ?_
    rw [h z h1 h2, ← EReal.coe_add]
    rfl

/-- The supremum is reached on any open cell that holds a point as high as `M`. -/
theorem AgreeWeightPiece_reach {p b r : MapData} {a v lo hi z0 : ℝ}
    (happ : Lib_Agree_Approx (sumHJ (glue p b) r a)) (h0 : z0 ∈ Set.Ioo lo hi) (hv : z0 ≤ v) :
    ((sumHJ (glue p b) r a z0 : ℝ) : EReal)
      ≤ AgreeWeightPiece_sup (Set.Ioo lo hi) p b r a v := by
  by_contra hcon
  obtain ⟨x, hx1, hx2⟩ := EReal.exists_between_coe_real (not_le.1 hcon)
  have hx : x < sumHJ (glue p b) r a z0 := EReal.coe_lt_coe_iff.1 hx2
  obtain ⟨z, hz1, hz2, hz3⟩ := happ z0 lo h0.1 (sumHJ (glue p b) r a z0 - x) (by linarith)
  have h1 := AgreeWeightPiece_le_sup (C := Set.Ioo lo hi) (p := p) (b := b) (r := r) (a := a)
    (v := v) (z := z) ⟨hz1, hz2.trans h0.2⟩ (hz2.le.trans hv)
  have h2 : ((x : ℝ) : EReal) < ((sumHJ (glue p b) r a z : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.2 (by linarith)
  exact absurd (h2.trans_le (h1.trans hx1.le)) (lt_irrefl _)

/-- A cell on which the supremum is as large as the maximum holds a record, lines 1775 to 1780. -/
theorem AgreeWeightPiece_record {p b r : MapData} {k i L : ℕ} {n : ℤ} {a v M : ℝ} (hk : 1 ≤ k)
    (hL : (2 : ℝ) ^ L ≤ (k : ℝ) ^ 2)
    (husc : UpperSemicontinuous fun z => sumHJ (glue p b) r a z)
    (hM : ∀ y ≤ v, sumHJ (glue p b) r a y ≤ M)
    (hge : (M : EReal) ≤ AgreeWeightPiece_sup (cellC k i n) p b r a v) :
    ∃ z ∈ Set.Icc (offs k i + n * gridW k + marg k / 4)
        (offs k i + n * gridW k + marg k / 4 + (2 : ℝ) ^ (-(L : ℤ))),
      RunMax (fun y => ((glue p b).ev a y).2 + (r.ev y 0).1) z := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hm : 0 ≤ marg k := by unfold marg; positivity
  set lo : ℝ := offs k i + n * gridW k with hlo
  have hcell : cellC k i n = Set.Ioo (lo + marg k / 2) (lo + gridW k - marg k / 2) := by
    unfold cellC
    congr 1
    simp only [hlo]
    ring
  set S : Set ℝ := Set.Icc (lo + marg k / 2) (min v (lo + gridW k - marg k / 2)) with hS
  have hsub : ∀ z : ℚ, (z : ℝ) ∈ cellC k i n → (z : ℝ) ≤ v → (z : ℝ) ∈ S := by
    intro z h1 h2
    rw [hcell] at h1
    exact ⟨h1.1.le, le_min h2 h1.2.le⟩
  have hne : S.Nonempty := by
    by_contra hcon
    have : AgreeWeightPiece_sup (cellC k i n) p b r a v ≤ ⊥ :=
      AgreeWeightPiece_sup_le fun z h1 h2 => absurd ⟨_, hsub z h1 h2⟩ hcon
    exact absurd (hge.trans this) (not_le.2 (EReal.bot_lt_coe M))
  obtain ⟨w, hwS, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn hne
    (show IsCompact S from isCompact_Icc) (husc.upperSemicontinuousOn S)
  have hMw : M ≤ sumHJ (glue p b) r a w := by
    refine EReal.coe_le_coe_iff.1 (hge.trans (AgreeWeightPiece_sup_le fun z h1 h2 => ?_))
    exact EReal.coe_le_coe_iff.2 (hmax (hsub z h1 h2))
  have hwv : w ≤ v := hwS.2.trans (min_le_left _ _)
  refine ⟨w, ⟨?_, ?_⟩, fun y hy => (hM y (hy.le.trans hwv)).trans hMw⟩
  · have := hwS.1
    linarith
  · have h1 : w ≤ lo + gridW k - marg k / 2 := hwS.2.trans (min_le_right _ _)
    have h2 : gridW k ≤ (2 : ℝ) ^ (-(L : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      exact inv_anti₀ (by positivity) hL
    linarith

/-! ### The count of the maximal cells, lines 1768 to 1786 -/

/-- At one point of the window: a cell that is not below the maximum is one of few. -/
theorem AgreeWeightPiece_count {p b r : MapData} {k : ℕ} (hk : 1 ≤ k) {a v : ℝ}
    (happ : Lib_Agree_Approx (sumHJ (glue p b) r a))
    (hmax : MaximizersIn (sumHJ (glue p b) r a) v (Lg k ^ 20)) (s : Finset (Fin (k ^ 4)))
    (hs : ∀ i ∈ s, ∀ n ∈ cells k i, AgreeWeightPiece_sup (cellC k i n) p b r a v
      < AgreeWeightPiece_sup Set.univ p b r a v) : s.card ≤ k ^ 3 + 1 := by
  obtain ⟨⟨z0, hz0, htop⟩, hloc⟩ := hmax
  refine AgreeWeightPiece_offsets hk z0 (hloc z0 hz0 htop) s fun i hi n hn hz => ?_
  have h1 : AgreeWeightPiece_sup Set.univ p b r a v
      ≤ ((sumHJ (glue p b) r a z0 : ℝ) : EReal) :=
    AgreeWeightPiece_sup_le fun z _ h => EReal.coe_le_coe_iff.2 (htop z h)
  have h2 := AgreeWeightPiece_reach (p := p) (b := b) (r := r) (a := a) (v := v) happ hz hz0
  exact absurd (hs i hi n hn) (not_lt.2 (h1.trans h2))

/-! ### Measurability -/

theorem AgreeWeightPiece_sup_measurable (hev : EvMeasurableStmt) (hGM : GlueMeasurableStmt)
    (C : Set ℝ) :
    Measurable fun y : ((MapData × MapData) × (ℝ × MapData)) × ℝ =>
      AgreeWeightPiece_sup C y.1.1.1 y.1.1.2 y.1.2.2 y.1.2.1 y.2 := by
  classical
  unfold AgreeWeightPiece_sup
  refine Measurable.iSup fun z => ?_
  have hg : Measurable fun y : ((MapData × MapData) × (ℝ × MapData)) × ℝ =>
      glue y.1.1.1 y.1.1.2 :=
    (show Measurable fun x : MapData × MapData => glue x.1 x.2 from hGM).comp
      measurable_fst.fst
  have h1 := hev.comp (hg.prodMk
    ((measurable_fst.snd.fst).prodMk
      (measurable_const (β := ((MapData × MapData) × (ℝ × MapData)) × ℝ) (a := (z : ℝ)))))
  have hr : Measurable fun y : ((MapData × MapData) × (ℝ × MapData)) × ℝ => y.1.2.2 :=
    measurable_fst.snd.snd
  have h2 := hev.comp (hr.prodMk
    (measurable_const (β := ((MapData × MapData) × (ℝ × MapData)) × ℝ) (a := ((z : ℝ), (0 : ℝ)))))
  have h3 : Measurable fun y : ((MapData × MapData) × (ℝ × MapData)) × ℝ =>
      sumHJ (glue y.1.1.1 y.1.1.2) y.1.2.2 y.1.2.1 z := by
    unfold sumHJ
    exact h1.snd.add h2.fst
  refine Measurable.ite ?_ h3.coe_real_ereal measurable_const
  exact (MeasurableSet.const _).inter (measurableSet_le measurable_const measurable_snd)

/-- The set where every cell of offset `i` stays below the maximum. -/
def AgreeWeightPiece_bad (k i : ℕ) : Set (((MapData × MapData) × (ℝ × MapData)) × ℝ) :=
  {y | ∀ n ∈ cells k i,
    AgreeWeightPiece_sup (cellC k i n) y.1.1.1 y.1.1.2 y.1.2.2 y.1.2.1 y.2
      < AgreeWeightPiece_sup Set.univ y.1.1.1 y.1.1.2 y.1.2.2 y.1.2.1 y.2}

theorem AgreeWeightPiece_bad_measurable (hev : EvMeasurableStmt) (hGM : GlueMeasurableStmt)
    (k i : ℕ) : MeasurableSet (AgreeWeightPiece_bad k i) := by
  have : AgreeWeightPiece_bad k i = ⋂ n ∈ cells k i, {y |
      AgreeWeightPiece_sup (cellC k i n) y.1.1.1 y.1.1.2 y.1.2.2 y.1.2.1 y.2
        < AgreeWeightPiece_sup Set.univ y.1.1.1 y.1.1.2 y.1.2.2 y.1.2.1 y.2} := by
    ext y
    simp [AgreeWeightPiece_bad]
  rw [this]
  exact Finset.measurableSet_biInter _ fun n _ =>
    measurableSet_lt (AgreeWeightPiece_sup_measurable hev hGM _)
      (AgreeWeightPiece_sup_measurable hev hGM _)

/-! ### The limit -/

theorem AgreeWeightPiece_stretched (N : ℕ) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => x ^ N * Real.exp (-(c * x / Real.log (2 + x)))) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.sqrt x ^ (2 * (N : ℝ)) *
      Real.exp (-(c / 4) * Real.sqrt x)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * (N : ℝ)) (c / 4) (by linarith)).comp
      Real.tendsto_sqrt_atTop
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : (0 : ℝ) ≤ x := by linarith
    have hs : 1 ≤ Real.sqrt x := Real.one_le_sqrt.2 hx
    have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
    have e : Real.sqrt x ^ (2 * (N : ℝ)) = x ^ N := by
      rw [show (2 * (N : ℝ)) = ((2 * N : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        pow_mul, Real.sq_sqrt hx0]
    rw [e]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have hlog0 : 0 < Real.log (2 + x) := Real.log_pos (by linarith)
    have hlog : Real.log (2 + x) ≤ 4 * Real.sqrt x := by
      have h1 : Real.log (Real.sqrt (2 + x)) ≤ Real.sqrt (2 + x) := by
        have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (show (0 : ℝ) < 2 + x by linarith))
        linarith
      rw [Real.log_sqrt (by linarith)] at h1
      have h2 : Real.sqrt (2 + x) ≤ 2 * Real.sqrt x := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hx0]
        linarith
      linarith
    have h3 : c / 4 * Real.sqrt x ≤ c * x / Real.log (2 + x) := by
      rw [le_div_iff₀ hlog0]
      have := mul_le_mul_of_nonneg_left hlog
        (show 0 ≤ c / 4 * Real.sqrt x by positivity)
      nlinarith
    linarith

/-- The level of the dyadic record statement. -/
def AgreeWeightPiece_level (k : ℕ) : ℕ := 2 * Nat.log 2 k

theorem AgreeWeightPiece_level_tendsto : Tendsto AgreeWeightPiece_level atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ⟨2 ^ b, fun k hk => ?_⟩
  have : b ≤ Nat.log 2 k := Nat.le_log_of_pow_le one_lt_two hk
  unfold AgreeWeightPiece_level
  omega

theorem AgreeWeightPiece_level_pow {k : ℕ} (hk : k ≠ 0) :
    (2 : ℝ) ^ (AgreeWeightPiece_level k) ≤ (k : ℝ) ^ 2 := by
  unfold AgreeWeightPiece_level
  rw [mul_comm, pow_mul]
  have : (2 : ℝ) ^ Nat.log 2 k ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hk
  gcongr

theorem AgreeWeightPiece_Lg_level {k : ℕ} (h : 5 ≤ AgreeWeightPiece_level k) :
    Lg k ≤ 2 * (AgreeWeightPiece_level k : ℝ) := by
  have hk : k ≠ 0 := by
    rintro rfl
    simp [AgreeWeightPiece_level] at h
  have h1 : (k : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 k + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two k).le
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 : Lg k = 4 * Real.log k := by simp [Lg, Real.log_pow]
  have h4 := Real.log_two_lt_d9
  have h5 : (5 : ℝ) ≤ (AgreeWeightPiece_level k : ℝ) := by exact_mod_cast h
  have h6 : (AgreeWeightPiece_level k : ℝ) = 2 * (Nat.log 2 k : ℝ) := by
    simp [AgreeWeightPiece_level]
  have h7 : ((Nat.log 2 k + 1 : ℕ) : ℝ) * Real.log 2
      ≤ ((Nat.log 2 k : ℝ) + 1) * 0.7 := by
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [h3]
  rw [h6] at h5 ⊢
  linarith

/-- All the error terms together are `o (Lg ^ -N)`. -/
theorem AgreeWeightPiece_limit (N : ℕ) (A B c : ℝ) (hc : 0 < c) :
    Tendsto (fun k : ℕ => Lg k ^ N * (A * (k : ℝ)⁻¹ + B * Real.exp (-(c *
      (AgreeWeightPiece_level k : ℝ) / Real.log (2 + (AgreeWeightPiece_level k : ℝ))))))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => Lg k ^ N * (k : ℝ)⁻¹) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 N one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h' := h.const_mul (4 ^ N : ℝ)
    rw [mul_zero] at h'
    refine h'.congr fun k => ?_
    simp only [Function.comp_apply, one_mul, add_zero, Lg, Real.log_pow, mul_pow,
      Nat.cast_ofNat, div_eq_mul_inv]
    ring
  have h2 : Tendsto (fun k : ℕ => Lg k ^ N * Real.exp (-(c *
      (AgreeWeightPiece_level k : ℝ) / Real.log (2 + (AgreeWeightPiece_level k : ℝ)))))
      atTop (𝓝 0) := by
    have hl : Tendsto (fun k => (AgreeWeightPiece_level k : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp AgreeWeightPiece_level_tendsto
    have h := ((AgreeWeightPiece_stretched N c hc).comp hl).const_mul (2 ^ N : ℝ)
    rw [mul_zero] at h
    refine squeeze_zero' ?_ ?_ h
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have : 0 ≤ Lg k := Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hk))
      positivity
    · filter_upwards [eventually_ge_atTop 1,
        AgreeWeightPiece_level_tendsto.eventually_ge_atTop 5] with k hk hL
      have h0 : 0 ≤ Lg k := Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hk))
      simp only [Function.comp_apply]
      rw [← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ h0 (AgreeWeightPiece_Lg_level hL) N) (Real.exp_pos _).le
  have h := (h1.const_mul A).add (h2.const_mul B)
  rw [mul_zero, mul_zero, add_zero] at h
  exact h.congr fun k => by ring

/-! ### The claim -/

theorem AgreeWeightPiece_holds : AgreeWeightPiece := by
  intro hev hGM μ hμ hlp hrec hwin δ hδ hδ1 T hT ε hε power
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨Cw, C3, hCw, -, hw⟩ := hwin δ hδ hδ1 T hT
  obtain ⟨Kg, Cg, hKg, hCg, hgood⟩ := goodEvent_tail hlp T hT
  obtain ⟨Cr, cr, L₀, hCr, hcr, hr⟩ := hrec 22
  have hlim := AgreeWeightPiece_limit (20 + power) (3 + 2 * Cw + 4 * Cg) (3 * Cr) cr
    hcr
  filter_upwards [hw, Lib_Agree_near T hT Kg hKg, hlim.eventually (eventually_le_nhds hε),
    eventually_ge_atTop 2, AgreeWeightPiece_level_tendsto.eventually_ge_atTop L₀,
    AgreeWeightPiece_level_tendsto.eventually_ge_atTop 2048,
    AgreeWeightPiece_level_tendsto.eventually_ge_atTop ⌈(T : ℝ)⌉₊] with
    k hwk hnear hfin hk2 hL0 hL2048 hLT
  intro j hj Γ hΓ
  -- the numbers at this level
  have hk1 : 1 ≤ k := by omega
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk0r : (0 : ℝ) < k := by linarith
  set L : ℕ := AgreeWeightPiece_level k with hLdef
  have hLr : (2048 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2048
  have hLTr : (T : ℝ) ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hLT)
  set Λ : ℝ := Lg k with hΛdef
  have hΛ1 : 1 ≤ Λ := goodEvent_one_le_Lg hk2
  have hΛL : Λ ≤ 2 * (L : ℝ) := AgreeWeightPiece_Lg_level (by omega)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by linarith
  have hL22 : (L : ℝ) ≤ (L : ℝ) ^ 22 := le_self_pow₀ hL1 (by norm_num)
  have hΛ20 : Λ ^ 20 + 1 ≤ (L : ℝ) ^ 22 := by
    have h1 : Λ ^ 20 ≤ 2 ^ 20 * (L : ℝ) ^ 20 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) hΛL 20
    have h2 : (2 : ℝ) ^ 22 ≤ (L : ℝ) ^ 2 := by
      have : (2048 : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hLr 2
      norm_num at this ⊢
      linarith
    have h3 : (1 : ℝ) ≤ (L : ℝ) ^ 20 := one_le_pow₀ hL1
    have h4 : (L : ℝ) ^ 22 = (L : ℝ) ^ 2 * (L : ℝ) ^ 20 := by ring
    have h5 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ (L : ℝ) ^ 20 by positivity)
    rw [h4]
    norm_num at h1 h5 ⊢
    linarith
  have hΛ4 : Λ ^ 4 ≤ (L : ℝ) ^ 22 := by
    have h1 : Λ ^ 4 ≤ Λ ^ 20 := pow_le_pow_right₀ hΛ1 (by norm_num)
    linarith
  obtain ⟨hjk, htl, hll⟩ := hj
  set t : ℚ := preLen T k j with htdef
  set m : ℚ := stepLen T k with hmdef
  set l : ℚ := postLen T k j with hldef
  have hinv : (0 : ℝ) < (Λ ^ 4)⁻¹ := by positivity
  have htr : (0 : ℝ) < t := lt_of_lt_of_le hinv htl
  have hlr : (0 : ℝ) < l := lt_of_lt_of_le hinv hll
  have ht : 0 < t := by exact_mod_cast htr
  have hl : 0 < l := by exact_mod_cast hlr
  have hm : 0 < m := by
    rw [hmdef]
    unfold stepLen
    have : (0 : ℚ) < k := by exact_mod_cast hk1
    positivity
  have hmk : ((k : ℚ) ^ 4) * m = T := by
    rw [hmdef]
    unfold stepLen
    have : (k : ℚ) ≠ 0 := by
      have : (0 : ℚ) < k := by exact_mod_cast hk1
      exact this.ne'
    field_simp
  have htj : t = (j : ℚ) * m := rfl
  have htmT : t + m ≤ T := by
    have h1 : ((j : ℚ) + 1) ≤ (k : ℚ) ^ 4 := by exact_mod_cast hjk
    have h2 := mul_le_mul_of_nonneg_right h1 hm.le
    rw [htj, ← hmk]
    linarith
  have htT : t ≤ T := by linarith
  have hmt : m ≤ t := by
    have h1 : j ≠ 0 := by
      rintro rfl
      rw [htj] at ht
      simp at ht
    have h2 : (1 : ℚ) ≤ j := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 h1)
    rw [htj]
    exact le_mul_of_one_le_left hm.le h2
  have hmT : m ≤ T := hmt.trans htT
  have hlT : l ≤ T := by
    have h1 : ((k ^ 4 - 1 - j : ℕ) : ℚ) ≤ (k : ℚ) ^ 4 := by
      exact_mod_cast (show k ^ 4 - 1 - j ≤ k ^ 4 by omega)
    have h2 := mul_le_mul_of_nonneg_right h1 hm.le
    rw [hmk] at h2
    exact h2
  have htm : 0 < t + m := add_pos ht hm
  have := hμ.prob t ht
  have := hμ.prob m hm
  have := hμ.prob l hl
  have := hμ.prob (t + m) htm
  have hΓp : ∀ i, IsProbabilityMeasure (Γ i) := by
    intro i
    refine ⟨?_⟩
    have h1 : (Γ i).map Prod.fst Set.univ = 1 := by
      rw [(hΓ i).1]
      exact measure_univ
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h1
  -- the measurable version of the window measure
  have hopp : ∀ᵐ r ∂μ l, Antitone fun z : ℝ => (r.ev z 0).2 := by
    filter_upwards [hμ.opposite l hl] with r h
    exact h.2 0
  obtain ⟨κ, hκ, hκae⟩ := Lib_Agree_nu hev (μ l) hopp Λ
  have : IsFiniteKernel κ := ⟨⟨_, ENNReal.ofReal_lt_top, hκ⟩⟩
  set Q : ℝ≥0∞ := ENNReal.ofReal (Λ ^ 20) with hQ
  set ρ : ℝ≥0∞ := ENNReal.ofReal (Cr * Real.exp (-(cr * L / Real.log (2 + L)))) with hρ
  set μx : Measure (MapData × MapData) := (μ t).prod (μ m) with hμx
  set κ' : Kernel ((MapData × MapData) × (ℝ × MapData)) ℝ :=
    κ.comap (fun y => y.2.2) measurable_snd.snd with hκ'
  set h : Fin (k ^ 4) → ((MapData × MapData) × (ℝ × MapData)) → ℝ≥0∞ :=
    fun i y => κ' y (Prod.mk y ⁻¹' AgreeWeightPiece_bad k i) with hhdef
  have hhm : ∀ i, Measurable (h i) := fun i =>
    Kernel.measurable_kernel_prodMk_left (AgreeWeightPiece_bad_measurable hev hGM k i)
  have hhQ : ∀ i y, h i y ≤ Q := fun i y => (measure_mono (Set.subset_univ _)).trans (hκ _)
  -- the failure of the claim on the maximisers
  set E : Set (MapData × MapData × MapData × MapData) := {q | ¬ ∀ a ∈ Set.Icc 0 δ, ∀ v : ℝ,
    |v| ≤ Λ ^ 10 →
      MaximizersIn (sumHJ (glue q.1 q.2.1) q.2.2.2 a) v (Λ ^ 20) ∧
      MaximizersIn (sumHJ (glue q.1 q.2.2.1) q.2.2.2 a) v (Λ ^ 20) ∧
      |gcut l δ (Mval (glue q.1 q.2.1) q.2.2.2 a v)
          - gcut l δ (Mval (glue q.1 q.2.2.1) q.2.2.2 a v)|
        ≤ C3 * Real.sqrt m * Λ} with hE
  set S : Set (MapData × MapData × MapData × MapData) :=
    toMeasurable ((μ t).prod ((μ m).prod ((μ m).prod (μ l)))) E with hSdef
  have hSm : MeasurableSet S := measurableSet_toMeasurable _ _
  set ψ : ((MapData × MapData) × MapData) × MapData → ℝ≥0∞ :=
    fun w => S.indicator 1 (w.1.1.1, w.1.1.2, w.2, w.1.2) with hψ
  have hψm : Measurable ψ := by
    refine (measurable_one.indicator hSm).comp ?_
    exact measurable_fst.fst.fst.prodMk
      (measurable_fst.fst.snd.prodMk (measurable_snd.prodMk measurable_fst.snd))
  set φ : (MapData × MapData) × MapData → ℝ≥0∞ := fun w => ∫⁻ b', ψ (w, b') ∂μ m with hφ
  have hφm : Measurable φ := hψm.lintegral_prod_right'
  set Φ : MapData × MapData → ℝ≥0∞ := fun x => ∫⁻ r, φ (x, r) ∂μ l with hΦ
  have hΦm : Measurable Φ := hφm.lintegral_prod_right'
  have hEΦ : ∫⁻ x, Φ x ∂μx ≤ ENNReal.ofReal (Cw * (k : ℝ)⁻¹) := by
    have h1 : ∫⁻ x, Φ x ∂μx
        = ((μ t).prod ((μ m).prod ((μ m).prod (μ l)))) S := by
      rw [← lintegral_indicator_one hSm, lintegral_prod _
        (measurable_one.indicator hSm).aemeasurable, hμx,
        lintegral_prod _ hΦm.aemeasurable]
      refine lintegral_congr fun p => ?_
      have hsec : Measurable fun q : MapData × MapData × MapData =>
          S.indicator (1 : MapData × MapData × MapData × MapData → ℝ≥0∞) (p, q) :=
        (measurable_one.indicator hSm).comp measurable_prodMk_left
      rw [lintegral_prod _ hsec.aemeasurable]
      refine lintegral_congr fun b => ?_
      have hsec2 : Measurable fun q : MapData × MapData =>
          S.indicator (1 : MapData × MapData × MapData × MapData → ℝ≥0∞) (p, b, q) :=
        hsec.comp measurable_prodMk_left
      rw [lintegral_prod _ hsec2.aemeasurable]
      simp only [hΦ, hφ, hψ]
      exact lintegral_lintegral_swap (f := fun r b' => S.indicator (1 : MapData × MapData × MapData × MapData → ℝ≥0∞) (p, b, b', r))
        (hsec2.comp measurable_swap).aemeasurable
    rw [h1, hSdef, measure_toMeasurable]
    refine hwk j ⟨hjk, htl, hll⟩ |>.trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (inv_anti₀ hk0r ?_) hCw.le
    rw [← pow_mul]
    exact le_self_pow₀ hk1r (by norm_num)
  -- the failures that concern the prefix and the current interval
  set D : Set MapData := {d | ¬ ∀ a b s : ℝ, |a| ≤ (L : ℝ) ^ 22 → |b| ≤ (L : ℝ) ^ 22 →
    |s| ≤ (L : ℝ) ^ 22 → μ l {e | ∃ z ∈ Set.Icc s (s + (2 : ℝ) ^ (-(L : ℤ))),
      RunMax (fun y => (d.ev a y).2 + (e.ev y b).1) z} ≤ ρ} with hD
  have htmr : (0 : ℝ) < (t + m : ℚ) := by exact_mod_cast htm
  have hDm : μ (t + m) D ≤ ENNReal.ofReal (Cr * Real.exp (-(cr * L))) := by
    refine hr L hL0 (t + m) l htm hl ?_ ?_ ?_ ?_
    · have : ((t + m : ℚ) : ℝ) ≤ T := by exact_mod_cast htmT
      linarith
    · have h1 : ((t + m : ℚ) : ℝ)⁻¹ ≤ Λ ^ 4 := by
        refine inv_le_of_inv_le₀ (by positivity) (htl.trans ?_)
        push_cast
        have : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.le
        linarith
      exact h1.trans hΛ4
    · have : (l : ℝ) ≤ T := by exact_mod_cast hlT
      linarith
    · exact (inv_le_of_inv_le₀ (by positivity) hll).trans hΛ4
  set D' : Set MapData := toMeasurable (μ (t + m)) D with hD'
  set gl : MapData × MapData → MapData := fun x => glue x.1 x.2 with hgl
  have hglm : Measurable gl := hGM
  have hDgl : μx (gl ⁻¹' D') ≤ ENNReal.ofReal (Cr * Real.exp (-(cr * L))) := by
    have h1 : μ (t + m) = μx.map gl := hμ.glued t m ht hm
    rw [← Measure.map_apply hglm (measurableSet_toMeasurable _ _), ← h1]
    exact (measure_toMeasurable D).le.trans hDm
  set P : MapData × MapData → Prop := fun x => Lib_Agree_Glued x.1 x.2 with hP
  have hPae : ∀ᵐ x ∂μx, P x := Lib_Agree_cut hGM hμ ht hm
  set N : Set (MapData × MapData) := {x | ¬ GoodAt Kg k t x.1} ∪
    {x | ¬ GoodAt Kg k m x.2} ∪ {x | ¬ P x} with hN
  have hNm : μx N ≤ ENNReal.ofReal (2 * Cg * (k : ℝ)⁻¹) := by
    have hexp : Real.exp (-(70 * Λ)) ≤ (k : ℝ)⁻¹ := by
      have h1 : Real.log k ≤ Λ := by
        have : Λ = 4 * Real.log k := by simp [hΛdef, Lg, Real.log_pow]
        have := Real.log_nonneg hk1r
        linarith
      have h2 : Real.exp (-(70 * Λ)) ≤ Real.exp (-Real.log k) :=
        Real.exp_le_exp.2 (by linarith)
      rwa [Real.exp_neg (Real.log k), Real.exp_log hk0r] at h2
    have hbound : ENNReal.ofReal (Cg * Real.exp (-(70 * Λ))) ≤ ENNReal.ofReal (Cg * (k : ℝ)⁻¹) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp hCg.le)
    have h1 : μx {x | ¬ GoodAt Kg k t x.1} ≤ ENNReal.ofReal (Cg * (k : ℝ)⁻¹) := by
      have e : {x : MapData × MapData | ¬ GoodAt Kg k t x.1}
          = {d | ¬ GoodAt Kg k t d} ×ˢ Set.univ := by
        ext x
        simp
      rw [e, hμx, Measure.prod_prod, measure_univ, mul_one]
      exact (hgood k hk2 t (by rw [← hmdef] at *; exact hmt) htT).trans hbound
    have h2 : μx {x | ¬ GoodAt Kg k m x.2} ≤ ENNReal.ofReal (Cg * (k : ℝ)⁻¹) := by
      have e : {x : MapData × MapData | ¬ GoodAt Kg k m x.2}
          = Set.univ ×ˢ {d | ¬ GoodAt Kg k m d} := by
        ext x
        simp
      rw [e, hμx, Measure.prod_prod, measure_univ, one_mul]
      exact (hgood k hk2 m (le_of_eq rfl) hmT).trans hbound
    have h3 : μx {x | ¬ P x} = 0 := ae_iff.1 hPae
    refine (measure_union_le _ _).trans ?_
    rw [h3, add_zero]
    refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  set Bad : Set (MapData × MapData) := toMeasurable μx N ∪ gl ⁻¹' D' with hBad
  have hBadm : MeasurableSet Bad :=
    (measurableSet_toMeasurable _ _).union (hglm (measurableSet_toMeasurable _ _))
  have hBadμ : μx Bad ≤ ENNReal.ofReal (2 * Cg * (k : ℝ)⁻¹)
      + ENNReal.ofReal (Cr * Real.exp (-(cr * L))) := by
    refine (measure_union_le _ _).trans (add_le_add ?_ hDgl)
    rw [measure_toMeasurable]
    exact hNm
  -- the failure of the coupling
  set Ec : (i : Fin (k ^ 4)) → Set (MapData × (cells k i → MapData)) := fun i =>
    toMeasurable (Γ i) {q | ∃ n : cells k i, ∃ a ∈ cellI k i n, ∃ c ∈ cellI k i n,
      q.1.ev a c ≠ (q.2 n).ev a c} with hEc
  have hEcm : ∀ i, MeasurableSet (Ec i) := fun i => measurableSet_toMeasurable _ _
  have hEcμ : ∀ i, Γ i (Ec i) ≤ ENNReal.ofReal ((k : ℝ)⁻¹) := by
    intro i
    rw [hEc]
    simp only [measure_toMeasurable]
    refine (hΓ i).2.2.trans (ENNReal.ofReal_le_ofReal (inv_anti₀ hk0r ?_))
    rw [← pow_mul]
    exact le_self_pow₀ hk1r (by norm_num)
  -- the main part
  set ν2 : Measure (ℝ × MapData) := (volume.restrict (Set.Icc 0 δ)).prod (μ l) with hν2
  set X : Fin (k ^ 4) → MapData × MapData → ℝ≥0∞ :=
    fun i x => ENNReal.ofReal δ⁻¹ * ∫⁻ w, h i (x, w) ∂ν2 with hX
  have hXm : ∀ i, Measurable (X i) := fun i =>
    (Measurable.lintegral_prod_right' (ν := ν2) (hhm i)).const_mul _
  have hvol : (volume.restrict (Set.Icc (0 : ℝ) δ)) Set.univ = ENNReal.ofReal δ := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
  have hδδ : ENNReal.ofReal δ⁻¹ * ENNReal.ofReal δ = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hδ.ne', ENNReal.ofReal_one]
  have hδ2 : ∀ c : ℝ≥0∞, ENNReal.ofReal δ⁻¹ * (c * ENNReal.ofReal δ) = c := by
    intro c
    rw [mul_comm c, ← mul_assoc, hδδ, one_mul]
  have hν2u : ν2 Set.univ = ENNReal.ofReal δ := by
    rw [hν2, ← Set.univ_prod_univ, Measure.prod_prod, hvol, measure_univ, mul_one]
  have hXQ : ∀ i x, X i x ≤ Q := by
    intro i x
    refine (mul_le_mul_right (lintegral_mono fun w => hhQ i (x, w)) _).trans (le_of_eq ?_)
    rw [lintegral_const, hν2u, hδ2]
  -- the bound of one weight
  have hW : ∀ (i : Fin (k ^ 4)) (p : MapData) (e : cells k i → MapData) (n : cells k i),
      ENNReal.ofReal (Wcopy μ δ T k j i p e n) ≤ ENNReal.ofReal δ⁻¹ *
        ∫⁻ a in Set.Icc 0 δ, ∫⁻ r, nu Λ r
          {v | IsFirst (fun n' => Mcopy p (e n') r (cellI k i n') (cellC k i n') a v) n} ∂μ l := by
    intro i p e n
    unfold Wcopy avgA
    rw [ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right ?_ _
    refine (Real.ofReal_le_enorm _).trans ((enorm_integral_le_lintegral_enorm _).trans ?_)
    refine lintegral_mono fun a => ?_
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun r => ?_)
    rw [Real.enorm_of_nonneg measureReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have hWQ : ∀ (i : Fin (k ^ 4)) (p : MapData) (e : cells k i → MapData),
      (⨆ n : cells k i, ENNReal.ofReal (Wcopy μ δ T k j i p e n)) ≤ Q := by
    intro i p e
    refine iSup_le fun n => (hW i p e n).trans ?_
    have h1 : ∀ a : ℝ, ∫⁻ r, nu Λ r
        {v | IsFirst (fun n' => Mcopy p (e n') r (cellI k i n') (cellC k i n') a v) n} ∂μ l ≤ Q := by
      intro a
      refine (lintegral_mono fun r =>
        (measure_mono (Set.subset_univ _)).trans (Lib_Agree_nu_univ Λ r)).trans (le_of_eq ?_)
      rw [lintegral_const, measure_univ, mul_one]
    refine (mul_le_mul_right (lintegral_mono h1) _).trans (le_of_eq ?_)
    rw [lintegral_const, hvol, hδ2]
  -- the facts at a good prefix and interval
  have hfacts : ∀ x ∉ Bad, P x ∧ GoodAt Kg k t x.1 ∧ GoodAt Kg k m x.2 ∧
      glue x.1 x.2 ∉ D := by
    intro x hx
    have h1 : x ∉ N := fun h => hx (Or.inl (subset_toMeasurable _ _ h))
    have h2 : glue x.1 x.2 ∉ D := fun h => hx (Or.inr (subset_toMeasurable _ _ h))
    simp only [hN, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h1
    exact ⟨h1.2, h1.1.1, h1.1.2, h2⟩
  have happ : ∀ x, P x → ∀ᵐ a : ℝ, ∀ J : ℝ → ℝ, (∀ z : ℝ, Tendsto J (𝓝[<] z) (𝓝 (J z))) →
      Lib_Agree_Approx fun z => ((glue x.1 x.2).ev a z).2 + J z := by
    intro x hx
    exact Lib_Agree_left (fun a z => ((glue x.1 x.2).ev a z).2) hx.opposite
      fun a z => (hx.fromBelow a z).snd_nhds
  have hrgood : ∀ᵐ r ∂μ l, κ r = nu Λ r ∧
      (∀ z : ℝ, Tendsto (fun z' => (r.ev z' 0).1) (𝓝[<] z) (𝓝 (r.ev z 0).1)) ∧
      UpperSemicontinuous fun z : ℝ => (r.ev z 0).1 := by
    have h0 := hμ.lineRight l hl 0
    filter_upwards [hκae, h0, hμ.usc l hl] with r h1 h2 h3
    refine ⟨h1, fun z => (h2 z).fst_nhds, ?_⟩
    have hc : Continuous fun z : ℝ => (z, (0 : ℝ)) := by fun_prop
    exact h3.1.comp hc
  have hwindow : ∀ (r : MapData), ∀ᵐ v ∂nu Λ r, |v| ≤ Λ ^ 10 := by
    intro r
    unfold nu
    split_ifs
    · filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
      exact abs_le.2 ⟨hv.1, hv.2.le⟩
    · simp
  -- the sum of the main parts over the offsets
  have hsum : ∀ x ∉ Bad, ∑ i, X i x ≤ Q * ((k : ℝ≥0∞) ^ 3 + 1)
      + Q * (k : ℝ≥0∞) ^ 4 * Φ x := by
    intro x hx
    obtain ⟨hPx, -, -, -⟩ := hfacts x hx
    have hpt : ∀ᵐ a ∂volume.restrict (Set.Icc 0 δ), ∀ᵐ r ∂μ l,
        ∑ i, h i (x, (a, r)) ≤ Q * ((k : ℝ≥0∞) ^ 3 + 1) + Q * (k : ℝ≥0∞) ^ 4 * φ (x, r) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (happ x hPx)]
        with a ha happa
      filter_upwards [hrgood] with r hr'
      obtain ⟨hκr, hJl, -⟩ := hr'
      by_cases hF : ∀ a ∈ Set.Icc 0 δ, ∀ v : ℝ, |v| ≤ Λ ^ 10 →
          MaximizersIn (sumHJ (glue x.1 x.2) r a) v (Λ ^ 20)
      · refine le_trans ?_ (le_add_right le_rfl)
        have h1 : ∀ i, h i (x, (a, r))
            = ∫⁻ v, {v | ((x, (a, r)), v) ∈ AgreeWeightPiece_bad k i}.indicator 1 v ∂κ r := by
          intro i
          have hm' : MeasurableSet {v | ((x, (a, r)), v) ∈ AgreeWeightPiece_bad k i} :=
            (AgreeWeightPiece_bad_measurable hev hGM k i).preimage measurable_prodMk_left
          rw [lintegral_indicator_one hm']
          rfl
        have h2 : ∀ i : Fin (k ^ 4), Measurable fun v =>
            {v | ((x, (a, r)), v) ∈ AgreeWeightPiece_bad k i}.indicator (1 : ℝ → ℝ≥0∞) v :=
          fun i => measurable_one.indicator
            ((AgreeWeightPiece_bad_measurable hev hGM k i).preimage measurable_prodMk_left)
        simp only [h1]
        rw [← lintegral_finsetSum _ fun i _ => h2 i]
        have h3 : ∀ᵐ v ∂κ r, ∑ i : Fin (k ^ 4),
            {v | ((x, (a, r)), v) ∈ AgreeWeightPiece_bad k i}.indicator (1 : ℝ → ℝ≥0∞) v
              ≤ (k : ℝ≥0∞) ^ 3 + 1 := by
          rw [hκr]
          filter_upwards [hwindow r] with v hv
          classical
          have h4 : ∑ i : Fin (k ^ 4),
              {v | ((x, (a, r)), v) ∈ AgreeWeightPiece_bad k i}.indicator (1 : ℝ → ℝ≥0∞) v
              = ((Finset.univ.filter fun i : Fin (k ^ 4) =>
                  ((x, (a, r)), v) ∈ AgreeWeightPiece_bad k i).card : ℝ≥0∞) := by
            rw [Finset.card_filter]
            push_cast
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Set.indicator_apply]
          rw [h4]
          have h5 := AgreeWeightPiece_count hk1 (p := x.1) (b := x.2) (r := r) (a := a) (v := v)
            (happa _ hJl) (hF a ha v hv)
            (Finset.univ.filter fun i : Fin (k ^ 4) =>
              ((x, (a, r)), v) ∈ AgreeWeightPiece_bad k i)
            fun i hi => (Finset.mem_filter.1 hi).2
          exact_mod_cast h5
        refine (lintegral_mono_ae h3).trans ?_
        rw [lintegral_const, mul_comm]
        exact mul_le_mul_left (hκ r) _
      · have h1 : φ (x, r) = 1 := by
          have h2 : ∀ b', ψ ((x, r), b') = 1 := by
            intro b'
            have h3 : (x.1, x.2, b', r) ∈ E := by
              intro hc
              exact hF fun a ha v hv => (hc a ha v hv).1
            exact Set.indicator_of_mem (subset_toMeasurable _ _ h3) _
          simp only [hφ, h2, lintegral_one, measure_univ]
        refine le_trans ?_ (le_add_left le_rfl)
        rw [h1, mul_one]
        refine (Finset.sum_le_sum fun i _ => hhQ i (x, (a, r))).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        push_cast
        ring
    have hsm : Measurable fun w : ℝ × MapData => ∑ i, h i (x, w) :=
      Finset.measurable_sum _ fun i _ => (hhm i).comp measurable_prodMk_left
    have h1 : ∑ i, X i x = ENNReal.ofReal δ⁻¹ *
        ∫⁻ a in Set.Icc 0 δ, ∫⁻ r, ∑ i, h i (x, (a, r)) ∂μ l := by
      simp only [hX]
      rw [← Finset.mul_sum, ← lintegral_finsetSum (f := fun i w => h i (x, w)) _
        fun i _ => (hhm i).comp measurable_prodMk_left, hν2, lintegral_prod _ hsm.aemeasurable]
    have h2 : ∀ a : ℝ, ∫⁻ r, Q * ((k : ℝ≥0∞) ^ 3 + 1) + Q * (k : ℝ≥0∞) ^ 4 * φ (x, r) ∂μ l
        = Q * ((k : ℝ≥0∞) ^ 3 + 1) + Q * (k : ℝ≥0∞) ^ 4 * Φ x := by
      intro _
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ (show Measurable fun r => φ (x, r) from
          hφm.comp measurable_prodMk_left)]
    rw [h1]
    refine (mul_le_mul_right (lintegral_mono_ae (hpt.mono fun a ha =>
      (lintegral_mono_ae ha).trans (h2 a).le)) _).trans (le_of_eq ?_)
    rw [lintegral_const, hvol, hδ2]
  -- the bound of the largest weight at a good point
  have hkey : ∀ (i : Fin (k ^ 4)) (p : MapData) (q : MapData × (cells k i → MapData)),
      (p, q.1) ∉ Bad → q ∉ Ec i →
      (⨆ n : cells k i, ENNReal.ofReal (Wcopy μ δ T k j i p q.2 n))
        ≤ X i (p, q.1) + Q * (Φ (p, q.1) + ρ) := by
    intro i p q hx hq
    obtain ⟨hPx, hGp, hGb, hDx⟩ := hfacts _ hx
    set x : MapData × MapData := (p, q.1) with hxdef
    have hagree : ∀ n : cells k i, ∀ u ∈ cellI k i n, ∀ c ∈ cellI k i n,
        q.1.ev u c = (q.2 n).ev u c := by
      intro n u hu c hc
      by_contra hne
      exact hq (subset_toMeasurable _ _ ⟨n, u, hu, c, hc, hne⟩)
    have hD1 : ∀ a b s : ℝ, |a| ≤ (L : ℝ) ^ 22 → |b| ≤ (L : ℝ) ^ 22 → |s| ≤ (L : ℝ) ^ 22 →
        μ l {e | ∃ z ∈ Set.Icc s (s + (2 : ℝ) ^ (-(L : ℤ))),
          RunMax (fun y => ((glue x.1 x.2).ev a y).2 + (e.ev y b).1) z} ≤ ρ := by
      by_contra hc
      exact hDx hc
    refine iSup_le fun n => (hW i p q.2 n).trans ?_
    set s : ℝ := offs k i + (n : ℤ) * gridW k + marg k / 4 with hs
    set R : ℝ → Set MapData := fun a => {r | ∃ z ∈ Set.Icc s (s + (2 : ℝ) ^ (-(L : ℤ))),
      RunMax (fun y => ((glue x.1 x.2).ev a y).2 + (r.ev y 0).1) z} with hR
    have hsL : |s| ≤ (L : ℝ) ^ 22 := by
      refine le_trans ?_ hΛ20
      have hn := Finset.mem_Icc.1 n.2
      have hw0 : 0 < gridW k := by unfold gridW; positivity
      have hw1 : gridW k ≤ 1 := by
        unfold gridW
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hk1r)
      have hmg0 : 0 ≤ marg k := by unfold marg; positivity
      have hmg1 : marg k ≤ 1 := by
        unfold marg
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hk1r)
      have h1 : ((n : ℤ) : ℝ) * gridW k ≤ Λ ^ 20 - offs k i :=
        (le_div_iff₀ hw0).1 (Int.le_floor.1 hn.2)
      have h2 : -(Λ ^ 20) - offs k i ≤ (((n : ℤ) : ℝ) + 1) * gridW k := by
        have h3 : ⌈(-(Lg k ^ 20) - offs k i) / gridW k⌉ ≤ (n : ℤ) + 1 := by omega
        have h4 := Int.ceil_le.1 h3
        push_cast at h4
        exact (div_le_iff₀ hw0).1 h4
      refine abs_le.2 ⟨?_, ?_⟩
      · simp only [hs]
        linarith
      · simp only [hs]
        linarith
    have hpt : ∀ᵐ a ∂volume.restrict (Set.Icc 0 δ),
        ∫⁻ r, nu Λ r {v | IsFirst (fun n' => Mcopy p (q.2 n') r (cellI k i n') (cellC k i n') a v)
          n} ∂μ l ≤ (∫⁻ r, h i (x, (a, r)) ∂μ l) + Q * (Φ x + ρ) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (happ x hPx)]
        with a ha happa
      have haL : |a| ≤ (L : ℝ) ^ 22 := by
        rw [abs_of_nonneg ha.1]
        exact ha.2.trans (hδ1.trans (hL1.trans hL22))
      have h0L : |(0 : ℝ)| ≤ (L : ℝ) ^ 22 := by
        rw [abs_zero]
        positivity
      have hRρ : μ l (R a) ≤ ρ := hD1 a 0 s haL h0L hsL
      have hr1 : ∀ᵐ r ∂μ l,
          nu Λ r {v | IsFirst (fun n' => Mcopy p (q.2 n') r (cellI k i n') (cellC k i n') a v) n}
            ≤ (h i (x, (a, r)) + Q * φ (x, r)) + (R a).indicator (fun _ => Q) r := by
        filter_upwards [hrgood] with r hr'
        obtain ⟨hκr, hJl, hJu⟩ := hr'
        have hQr : nu Λ r {v | IsFirst
            (fun n' => Mcopy p (q.2 n') r (cellI k i n') (cellC k i n') a v) n} ≤ Q :=
          (measure_mono (Set.subset_univ _)).trans (Lib_Agree_nu_univ Λ r)
        by_cases hF : ∀ a ∈ Set.Icc 0 δ, ∀ v : ℝ, |v| ≤ Λ ^ 10 →
            MaximizersIn (sumHJ (glue x.1 x.2) r a) v (Λ ^ 20)
        swap
        · have h1 : φ (x, r) = 1 := by
            have h2 : ∀ b', ψ ((x, r), b') = 1 := by
              intro b'
              have h3 : (x.1, x.2, b', r) ∈ E := by
                intro hc
                exact hF fun a ha v hv => (hc a ha v hv).1
              exact Set.indicator_of_mem (subset_toMeasurable _ _ h3) _
            simp only [hφ, h2, lintegral_one, measure_univ]
          refine hQr.trans (le_add_right (le_add_left ?_))
          rw [h1, mul_one]
        by_cases hRr : r ∈ R a
        · rw [Set.indicator_of_mem hRr]
          exact hQr.trans (le_add_left le_rfl)
        refine le_add_right (le_add_right ?_)
        change _ ≤ κ r (Prod.mk (x, (a, r)) ⁻¹' AgreeWeightPiece_bad k i)
        rw [hκr]
        refine measure_mono_ae ?_
        filter_upwards [hwindow r] with v hv hfirst
        change ((x, (a, r)), v) ∈ AgreeWeightPiece_bad k i
        by_contra hnot
        have hmax := hF a ha v hv
        have happr : Lib_Agree_Approx (sumHJ (glue x.1 x.2) r a) := happa _ hJl
        have hmc : ∀ n' : cells k i,
            Mcopy p (q.2 n') r (cellI k i n') (cellC k i n') a v
              = AgreeWeightPiece_sup (cellC k i n') x.1 x.2 r a v := by
          intro n'
          refine AgreeWeightPiece_mcopy fun z hz hzv => ?_
          refine Lib_Agree_Hcopy (b := q.1) hz (hPx.cut a z) (fun r' h0 => ?_) (hagree n')
          have hzb : |(z : ℝ)| ≤ Λ ^ 20 + 1 := by
            obtain ⟨hz1, hz2⟩ := hz
            have hn' := Finset.mem_Icc.1 n'.2
            have hw0 : 0 < gridW k := by unfold gridW; positivity
            have hmg0 : 0 ≤ marg k := by unfold marg; positivity
            have hw1 : gridW k ≤ 1 := by
              unfold gridW
              exact inv_le_one_of_one_le₀ (one_le_pow₀ hk1r)
            have h1 : ((n' : ℤ) : ℝ) * gridW k ≤ Λ ^ 20 - offs k i :=
              (le_div_iff₀ hw0).1 (Int.le_floor.1 hn'.2)
            have h2 : -(Λ ^ 20) - offs k i ≤ (((n' : ℤ) : ℝ) + 1) * gridW k := by
              have h3 : ⌈(-(Lg k ^ 20) - offs k i) / gridW k⌉ ≤ (n' : ℤ) + 1 := by omega
              have h4 := Int.ceil_le.1 h3
              push_cast at h4
              exact (div_le_iff₀ hw0).1 h4
            exact abs_le.2 ⟨by linarith, by linarith⟩
          have ha1 : |a| ≤ 1 := by
            rw [abs_of_nonneg ha.1]
            exact ha.2.trans hδ1
          exact hnear t htl htT p q.1 hGp hGb a z r' ha1 hzb h0
        have hnot' : ∃ n' ∈ cells k i, AgreeWeightPiece_sup Set.univ x.1 x.2 r a v
            ≤ AgreeWeightPiece_sup (cellC k i n') x.1 x.2 r a v := by
          by_contra hc
          exact hnot fun n' hn' => not_le.1 fun hle => hc ⟨n', hn', hle⟩
        obtain ⟨n', hn', hle⟩ := hnot'
        obtain ⟨⟨z0, hz0, htop⟩, -⟩ := hmax
        have hM1 : ((sumHJ (glue x.1 x.2) r a z0 : ℝ) : EReal)
            ≤ AgreeWeightPiece_sup Set.univ x.1 x.2 r a v := by
          have := AgreeWeightPiece_reach (p := x.1) (b := x.2) (r := r) (a := a) (v := v)
            (lo := z0 - 1) (hi := z0 + 1) happr ⟨by linarith, by linarith⟩ hz0
          refine this.trans (AgreeWeightPiece_sup_le fun z _ h => ?_)
          exact AgreeWeightPiece_le_sup (Set.mem_univ _) h
        have hM2 : ((sumHJ (glue x.1 x.2) r a z0 : ℝ) : EReal)
            ≤ AgreeWeightPiece_sup (cellC k i n) x.1 x.2 r a v := by
          have h1 := hfirst.1 ⟨n', hn'⟩
          simp only [hmc] at h1
          exact hM1.trans (hle.trans h1)
        have husc : UpperSemicontinuous fun z => sumHJ (glue x.1 x.2) r a z := by
          have hc : Continuous fun z : ℝ => (a, z) := by fun_prop
          have h1 : UpperSemicontinuous fun z : ℝ => ((glue x.1 x.2).ev a z).2 :=
            hPx.usc.comp hc
          exact h1.add hJu
        exact hRr (AgreeWeightPiece_record (k := k) (i := i) (L := L) (n := (n : ℤ)) hk1
          (AgreeWeightPiece_level_pow (by omega)) husc htop hM2)
      have hm1 : Measurable fun r => h i (x, (a, r)) :=
        (hhm i).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have hm2 : Measurable fun r => Q * φ (x, r) :=
        (hφm.comp measurable_prodMk_left).const_mul _
      refine (lintegral_mono_ae hr1).trans ?_
      rw [lintegral_add_left (show Measurable fun r => h i (x, (a, r)) + Q * φ (x, r) from
        hm1.add hm2), lintegral_add_left hm1,
        lintegral_const_mul _ (show Measurable fun r => φ (x, r) from
          hφm.comp measurable_prodMk_left), mul_add, add_assoc]
      exact add_le_add le_rfl (add_le_add le_rfl
        ((lintegral_indicator_const_le _ _).trans (mul_le_mul_right hRρ _)))
    have hXx : X i x = ENNReal.ofReal δ⁻¹ *
        ∫⁻ a in Set.Icc 0 δ, ∫⁻ r, h i (x, (a, r)) ∂μ l := by
      simp only [hX]
      rw [hν2, lintegral_prod (fun w => h i (x, w))
        (show Measurable fun w => h i (x, w) from (hhm i).comp measurable_prodMk_left).aemeasurable]
    have hm3 : Measurable fun a => ∫⁻ r, h i (x, (a, r)) ∂μ l :=
      Measurable.lintegral_prod_right' (f := fun w : ℝ × MapData => h i (x, w))
        ((hhm i).comp measurable_prodMk_left)
    refine (mul_le_mul_right (lintegral_mono_ae hpt) _).trans (le_of_eq ?_)
    rw [lintegral_add_left hm3, lintegral_const, hvol, mul_add, ← hXx, hδ2]
  -- one offset, integrated
  set Z : Fin (k ^ 4) → MapData × MapData → ℝ≥0∞ :=
    fun i x => X i x + Q * (Φ x + ρ) + Bad.indicator (fun _ => Q) x with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i =>
    ((hXm i).add ((hΦm.add_const _).const_mul _)).add (measurable_const.indicator hBadm)
  have hone : ∀ i : Fin (k ^ 4),
      ∫⁻ p, ∫⁻ e, ⨆ n : cells k i, ENNReal.ofReal (Wcopy μ δ T k j i p e n)
          ∂(Measure.pi fun _ : cells k i => μ m) ∂μ t
        ≤ (∫⁻ x, Z i x ∂μx) + Q * ENNReal.ofReal ((k : ℝ)⁻¹) := by
    intro i
    have := hΓp i
    have h1 : ∀ p, ∫⁻ e, ⨆ n : cells k i, ENNReal.ofReal (Wcopy μ δ T k j i p e n)
        ∂(Measure.pi fun _ : cells k i => μ m)
        ≤ (∫⁻ b, Z i (p, b) ∂μ m) + Q * ENNReal.ofReal ((k : ℝ)⁻¹) := by
      intro p
      rw [← (hΓ i).2.1]
      refine (lintegral_map_le _ measurable_snd.aemeasurable).trans ?_
      have h2 : ∀ q : MapData × (cells k i → MapData),
          (⨆ n : cells k i, ENNReal.ofReal (Wcopy μ δ T k j i p q.2 n))
            ≤ Z i (p, q.1) + (Ec i).indicator (fun _ => Q) q := by
        intro q
        by_cases hx : (p, q.1) ∈ Bad
        · refine (hWQ i p q.2).trans (le_add_right ?_)
          simp only [hZ, Set.indicator_of_mem hx]
          exact le_add_left le_rfl
        by_cases hq : q ∈ Ec i
        · rw [Set.indicator_of_mem hq]
          exact (hWQ i p q.2).trans (le_add_left le_rfl)
        exact (hkey i p q hx hq).trans (le_add_right (le_add_right le_rfl))
      refine (lintegral_mono h2).trans ?_
      have hZp : Measurable fun b => Z i (p, b) := (hZm i).comp measurable_prodMk_left
      rw [lintegral_add_left (show Measurable fun q : MapData × (cells k i → MapData) =>
        Z i (p, q.1) from hZp.comp measurable_fst), ← lintegral_map hZp measurable_fst, (hΓ i).1]
      exact add_le_add le_rfl ((lintegral_indicator_const_le _ _).trans
        (mul_le_mul_right (hEcμ i) _))
    refine (lintegral_mono h1).trans (le_of_eq ?_)
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, hμx,
      lintegral_prod _ (hZm i).aemeasurable]
  -- the sum over the offsets
  set K : ℝ≥0∞ := (k : ℝ≥0∞) ^ 4 with hK
  set F : ℝ≥0∞ := ENNReal.ofReal (Cw * (k : ℝ)⁻¹) with hF
  set G : ℝ≥0∞ := ENNReal.ofReal (2 * Cg * (k : ℝ)⁻¹)
    + ENNReal.ofReal (Cr * Real.exp (-(cr * L))) with hG
  have hZsum : ∑ i, ∫⁻ x, Z i x ∂μx ≤ Q * ((k : ℝ≥0∞) ^ 3 + 1)
      + K * (Q * (2 * F + 2 * G + ρ)) := by
    rw [← lintegral_finsetSum _ fun i _ => hZm i]
    have h1 : ∀ x, ∑ i, Z i x ≤ (Q * ((k : ℝ≥0∞) ^ 3 + 1) + K * Q * ρ)
        + (2 * (K * Q) * Φ x + Bad.indicator (fun _ => 2 * (K * Q)) x) := by
      intro x
      have h2 : ∑ i, Z i x = (∑ i, X i x) + K * (Q * (Φ x + ρ))
          + K * Bad.indicator (fun _ => Q) x := by
        simp only [hZ]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp [hK]
      rw [h2]
      by_cases hx : x ∈ Bad
      · have h3 : ∑ i, X i x ≤ K * Q := by
          refine (Finset.sum_le_sum fun i _ => hXQ i x).trans (le_of_eq ?_)
          simp [hK]
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        refine (add_le_add (add_le_add h3 le_rfl) le_rfl).trans ?_
        have e : K * Q + K * (Q * (Φ x + ρ)) + K * Q
            = K * Q * ρ + (K * Q * Φ x + 2 * (K * Q)) := by ring
        rw [e]
        refine add_le_add (le_add_left le_rfl) (add_le_add ?_ le_rfl)
        exact mul_le_mul_left (le_mul_of_one_le_left zero_le one_le_two) _
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, add_zero, add_zero]
        refine (add_le_add (hsum x hx) le_rfl).trans (le_of_eq ?_)
        rw [hK]
        ring
    refine (lintegral_mono h1).trans ?_
    have := (show IsProbabilityMeasure μx by rw [hμx]; infer_instance)
    rw [lintegral_add_left measurable_const, lintegral_add_left (hΦm.const_mul _),
      lintegral_const, measure_univ, mul_one, lintegral_const_mul _ hΦm]
    refine (add_le_add le_rfl (add_le_add (mul_le_mul_right hEΦ _)
      ((lintegral_indicator_const_le _ _).trans (mul_le_mul_right hBadμ _)))).trans (le_of_eq ?_)
    ring
  have htotal : ∑ i : Fin (k ^ 4), ∫⁻ p, ∫⁻ e, ⨆ n : cells k i,
        ENNReal.ofReal (Wcopy μ δ T k j i p e n)
          ∂(Measure.pi fun _ : cells k i => μ m) ∂μ t
      ≤ Q * ((k : ℝ≥0∞) ^ 3 + 1)
        + K * (Q * (2 * F + 2 * G + ρ + ENNReal.ofReal ((k : ℝ)⁻¹))) := by
    refine (Finset.sum_le_sum fun i _ => hone i).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    refine (add_le_add hZsum le_rfl).trans (le_of_eq ?_)
    rw [hK]
    push_cast
    ring
  have hK0 : K ≠ 0 := by
    rw [hK]
    exact pow_ne_zero _ (by exact_mod_cast (show k ≠ 0 by omega))
  have hKt : K ≠ ⊤ := by
    rw [hK]
    exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  refine ENNReal.div_le_of_le_mul (htotal.trans ?_)
  -- the numbers
  set y : ℝ := (k : ℝ)⁻¹ with hy
  set z : ℝ := Real.exp (-(cr * L / Real.log (2 + L))) with hz
  have hy0 : 0 ≤ y := by positivity
  have hz0 : 0 ≤ z := (Real.exp_pos _).le
  have hexpz : Real.exp (-(cr * L)) ≤ z := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    refine div_le_self (by positivity) ?_
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hGle : G ≤ ENNReal.ofReal (2 * Cg * y + Cr * z) := by
    rw [hG, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl (mul_le_mul_of_nonneg_left hexpz hCr.le))
  have h13 : (k : ℝ≥0∞) ^ 3 + 1 ≤ K * ENNReal.ofReal (2 * y) := by
    have e1 : (k : ℝ≥0∞) ^ 3 + 1 = ENNReal.ofReal ((k : ℝ) ^ 3 + 1) := by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    have e2 : K = ENNReal.ofReal ((k : ℝ) ^ 4) := by
      rw [hK, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
    rw [e1, e2, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e3 : (k : ℝ) ^ 4 * (2 * y) = 2 * (k : ℝ) ^ 3 := by
      rw [hy]
      field_simp
    have := one_le_pow₀ (M₀ := ℝ) (n := 3) hk1r
    linarith
  have hinner : ENNReal.ofReal (2 * y) + (2 * F + 2 * G + ρ + ENNReal.ofReal y)
      ≤ ENNReal.ofReal ((3 + 2 * Cw + 4 * Cg) * y + 3 * Cr * z) := by
    have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have hρ' : ρ = ENNReal.ofReal (Cr * z) := rfl
    have h2F : 2 * F = ENNReal.ofReal (2 * (Cw * y)) := by
      rw [e2, hF, ← ENNReal.ofReal_mul (by norm_num)]
    have h2G : 2 * G ≤ ENNReal.ofReal (2 * (2 * Cg * y + Cr * z)) := by
      refine (mul_le_mul_right hGle _).trans (le_of_eq ?_)
      rw [e2, ← ENNReal.ofReal_mul (by norm_num)]
    rw [h2F, hρ']
    refine (add_le_add le_rfl (add_le_add (add_le_add (add_le_add le_rfl h2G) le_rfl)
      le_rfl)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hfinal : Λ ^ 20 * ((3 + 2 * Cw + 4 * Cg) * y + 3 * Cr * z) ≤ ε * (Λ ^ power)⁻¹ := by
    have hΛp : 0 < Λ ^ power := by positivity
    rw [← div_eq_mul_inv ε, le_div_iff₀ hΛp]
    have h1 : Λ ^ (20 + power) * ((3 + 2 * Cw + 4 * Cg) * y + 3 * Cr * z) ≤ ε := hfin
    rw [pow_add] at h1
    linarith [h1]
  calc Q * ((k : ℝ≥0∞) ^ 3 + 1) + K * (Q * (2 * F + 2 * G + ρ + ENNReal.ofReal y))
      ≤ Q * (K * ENNReal.ofReal (2 * y)) + K * (Q * (2 * F + 2 * G + ρ + ENNReal.ofReal y)) :=
        add_le_add (mul_le_mul_right h13 _) le_rfl
    _ = K * (Q * (ENNReal.ofReal (2 * y) + (2 * F + 2 * G + ρ + ENNReal.ofReal y))) := by ring
    _ ≤ K * (Q * ENNReal.ofReal ((3 + 2 * Cw + 4 * Cg) * y + 3 * Cr * z)) :=
        mul_le_mul_right (mul_le_mul_right hinner _) _
    _ ≤ K * ENNReal.ofReal (ε * (Λ ^ power)⁻¹) := by
        refine mul_le_mul_right ?_ _
        rw [hQ, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hfinal
    _ = ENNReal.ofReal (ε * (Λ ^ power)⁻¹) * K := mul_comm _ _

#print axioms AgreeWeightPiece_holds

end ArwHyper.Variance
