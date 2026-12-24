import HyperuniformD1.Variance.Statements
import HyperuniformD1.Balanced.Statements

/-!
`Hyperuniform` from named hypotheses, each proved in one of the parts. This is the root of the whole
proof.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

/-- The number of steps whose preceding part is shorter than `c`. -/
theorem sum_short_le {T : ℚ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) {c B : ℝ} (hc : 0 ≤ c)
    (hB : 0 ≤ B) :
    ∑ j ∈ Finset.range (k ^ 4), (if (preLen T k j : ℝ) < c then B else 0)
      ≤ (c / (stepLen T k : ℝ) + 1) * B := by
  have hk4 : (0 : ℚ) < (k : ℚ) ^ 4 := by
    have : (0 : ℚ) < k := by exact_mod_cast hk
    positivity
  have hm : (0 : ℝ) < (stepLen T k : ℝ) := by
    have : 0 < stepLen T k := div_pos hT hk4
    exact_mod_cast this
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hB
  have hsub : (Finset.range (k ^ 4)).filter (fun j => (preLen T k j : ℝ) < c)
      ⊆ Finset.range ⌈c / (stepLen T k : ℝ)⌉₊ := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_range, Nat.lt_ceil, lt_div_iff₀ hm]
    simpa [preLen] using hj.2
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_range] at h1
  calc _ ≤ (⌈c / (stepLen T k : ℝ)⌉₊ : ℝ) := by exact_mod_cast h1
    _ ≤ c / (stepLen T k : ℝ) + 1 := (Nat.ceil_lt_add_one (div_nonneg hc hm.le)).le

/-- The rough bound at every step and the small bound at the interior steps make `Var Y` vanish. -/
theorem evariance_Yof_eq_zero {μ : ℚ → Measure MapData} (hs : SumStmt μ) (hr : RoughStmt μ)
    (hm : SmallStmt μ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {T : ℚ} (hT : 0 < T) :
    evariance (Yof δ) (μ T) = 0 := by
  obtain ⟨C, hC, hrough⟩ := hr δ hδ hδ1 T hT
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  set ε₀ : ℝ := (ε : ℝ) / (2 * T) with hε₀def
  have hε₀ : 0 < ε₀ := by positivity
  have hsmall := hm δ hδ hδ1 T hT ε₀ hε₀
  -- the two error terms of the end steps tend to zero
  have hpow : Tendsto (fun k : ℕ => (k : ℝ) ^ 4) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hLg : Tendsto Lg atTop atTop := Real.tendsto_log_atTop.comp hpow
  have e1 : Tendsto (fun k : ℕ => 2 * C * (Lg k ^ 2)⁻¹) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hLg).inv_tendsto_atTop
    simpa using this.const_mul (2 * C)
  have e2 : Tendsto (fun k : ℕ => 2 * C * T * (Lg k ^ 2 / (k : ℝ) ^ 4)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hpow
    have h' : Tendsto (fun k : ℕ => Lg k ^ 2 / (k : ℝ) ^ 4) atTop (𝓝 0) := by
      refine h.congr fun k => ?_
      simp [Lg, Function.comp]
    simpa using h'.const_mul (2 * C * T)
  have e : ∀ᶠ k : ℕ in atTop,
      2 * C * (Lg k ^ 2)⁻¹ + 2 * C * T * (Lg k ^ 2 / (k : ℝ) ^ 4) < (ε : ℝ) / 2 := by
    have := e1.add e2
    rw [add_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  obtain ⟨k, hk1, hkr, hks, hke, hkL⟩ : ∃ k : ℕ, 1 ≤ k ∧
      (∀ j < k ^ 4, stepCost μ δ T k j ≤ ENNReal.ofReal (C * stepLen T k * Lg k ^ 2)) ∧
      (∀ j, Interior T k j → stepCost μ δ T k j ≤ ENNReal.ofReal (ε₀ * stepLen T k)) ∧
      2 * C * (Lg k ^ 2)⁻¹ + 2 * C * T * (Lg k ^ 2 / (k : ℝ) ^ 4) < (ε : ℝ) / 2 ∧
      0 < Lg k :=
    ((eventually_ge_atTop 1).and (hrough.and (hsmall.and
      (e.and (hLg.eventually_gt_atTop 0))))).exists
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hstep : (stepLen T k : ℝ) = (T : ℝ) / (k : ℝ) ^ 4 := by simp [stepLen]
  have hmpos : (0 : ℝ) < (stepLen T k : ℝ) := by rw [hstep]; positivity
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, (stepLen T k : ℝ) = m := ⟨_, rfl⟩
  rw [hmdef] at hstep hmpos hkr hks
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, (Lg k ^ 4)⁻¹ = c := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, C * m * Lg k ^ 2 = B := ⟨_, rfl⟩
  have hc : 0 ≤ c := by rw [← hcdef]; positivity
  have hB : 0 ≤ B := by rw [← hBdef]; positivity
  let b : ℕ → ℝ := fun j => ε₀ * m + (if (preLen T k j : ℝ) < c then B else 0)
    + (if (postLen T k j : ℝ) < c then B else 0)
  have hb0 : ∀ j, 0 ≤ b j := by
    intro j
    have h1 : 0 ≤ ε₀ * m := by positivity
    have h2 : 0 ≤ (if (preLen T k j : ℝ) < c then B else 0) := by split <;> [exact hB; exact le_rfl]
    have h3 : 0 ≤ (if (postLen T k j : ℝ) < c then B else 0) := by
        split <;> [exact hB; exact le_rfl]
    positivity
  have hcost : ∀ j ∈ Finset.range (k ^ 4), stepCost μ δ T k j ≤ ENNReal.ofReal (b j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h2 : 0 ≤ (if (preLen T k j : ℝ) < c then B else 0) := by split <;> [exact hB; exact le_rfl]
    have h3 : 0 ≤ (if (postLen T k j : ℝ) < c then B else 0) := by
        split <;> [exact hB; exact le_rfl]
    have h1 : 0 ≤ ε₀ * m := by positivity
    by_cases hI : Interior T k j
    · exact (hks j hI).trans (ENNReal.ofReal_le_ofReal (by simp only [b]; linarith))
    · refine (hkr j hj).trans (ENNReal.ofReal_le_ofReal ?_)
      by_cases hp : (preLen T k j : ℝ) < c
      · simp only [b, ite_eq_left hp, hBdef]; linarith
      · by_cases hq : (postLen T k j : ℝ) < c
        · simp only [b, ite_eq_left hq, hBdef]; linarith
        · refine absurd ⟨hj, ?_, ?_⟩ hI
          · rw [hcdef]; exact not_lt.1 hp
          · rw [hcdef]; exact not_lt.1 hq
  have hpost : ∑ j ∈ Finset.range (k ^ 4), (if (postLen T k j : ℝ) < c then B else 0)
      = ∑ j ∈ Finset.range (k ^ 4), (if (preLen T k j : ℝ) < c then B else 0) :=
    Finset.sum_range_reflect (fun j => if (preLen T k j : ℝ) < c then B else 0) (k ^ 4)
  have hshort := sum_short_le hT hk1 hc hB
  rw [hmdef] at hshort
  have hsum : ∑ j ∈ Finset.range (k ^ 4), b j ≤ (ε : ℝ) := by
    have hKm : ((k ^ 4 : ℕ) : ℝ) * (ε₀ * m) = (ε : ℝ) / 2 := by
      rw [hstep, hε₀def]; push_cast; field_simp
    have hcB : (c / m + 1) * B = C * (Lg k ^ 2)⁻¹ + C * T * (Lg k ^ 2 / (k : ℝ) ^ 4) := by
      have h1 : c / m * B = C * (Lg k ^ 2)⁻¹ := by
        rw [← hcdef, ← hBdef]; field_simp
      have h2 : B = C * T * (Lg k ^ 2 / (k : ℝ) ^ 4) := by
        rw [← hBdef, hstep]; ring
      rw [add_mul, one_mul, h1]; rw [h2]
    simp only [b, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hpost, hKm]
    rw [hcB] at hshort
    linarith
  rw [(hs δ hδ hδ1 T hT k hk1).2]
  calc ∑ j ∈ Finset.range (k ^ 4), stepCost μ δ T k j
      ≤ ∑ j ∈ Finset.range (k ^ 4), ENNReal.ofReal (b j) := Finset.sum_le_sum hcost
    _ = ENNReal.ofReal (∑ j ∈ Finset.range (k ^ 4), b j) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ => hb0 j).symm
    _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hsum
    _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

/-- The headline. -/
theorem hyperuniform_of
    -- the limiting family and its inputs: `LeastOnLine` and the four from balanced inputs
    (hL : LimitRoot) (hLeast : LeastOnLine) (hBox : BoxBound) (hUnif : UniformMoment)
    (hChange : ChangeOrigins) (hPhase : PhaseChange)
    -- balanced inputs
    (hExist : RecordsExist) (hScale : RecordsScaleHyp) (hTail : CritTwo)
    (hShiftLaw : ShiftLaw) (hShiftTail : ShiftTail) (hRate : RecordsRate)
    -- paths
    (hFam : NeedFamily) (hReflect : Paths.ReflectStmt)
    (hLocal : Paths.LocalStmt) (hGap : Paths.GapCoupling) (hLimit : Paths.LimitCoupling)
    -- the changes of origin, and restriction to a part
    (hShiftId : ShiftId) (hGood : GoodAE) (hRestriction : Restriction)
    -- the maps of intervals
    (hBelow : BelowStmt) (hEv : EvMeasurableStmt) (hGlueM : GlueMeasurableStmt)
    (hData : DataStmt) (hGlue : GlueStmt) (hPieces : PiecesLawStmt) (hGlueLaw : GlueLawStmt)
    -- lengths and running maxima
    (hNear : ForBoth NeedNearIncrease)
    -- running maxima
    (hRecords : ForBoth NeedRecords)
    -- the statements of the variance reduction
    (hLaws : LawsPiece) (hStrip : StripPiece) (hOrient : OrientPiece) (hSum : SumPiece)
    (hRough : RoughPiece) (hMax : MaxPiece) (hAgree : AgreePiece) (hSmall : SmallPiece)
    (hEnd : EndStmt) :
    Hyperuniform := by
  have strip : ForBoth Strip :=
    hStrip hEv hData hReflect hShiftId hGood hRestriction hLocal hGap hLimit hShiftLaw hShiftTail
        hScale hRate hFam
  have laws := hLaws hBelow hEv hGlueM hData hGlue hPieces hGlueLaw
  intro lam hlam ν hν
  by_cases hb : ∃ β : ℝ, β < 1 / 2 ∧ HasBound lam β
  · obtain ⟨β, hβ, h⟩ := hb
    have h0 : max β 0 < 1 / 2 := max_lt hβ (by norm_num)
    obtain ⟨c, C, hc, hC, ht⟩ := hTail lam β ((max β 0 + 1 / 2) / 2) hlam hβ h
      (by linarith) (by linarith)
    exact hEnd lam _ c C (by linarith) hc hC ν hν (ht ν hν)
  · exfalso
    obtain ⟨ε, S, hS⟩ := hExist lam hlam fun β hβ h => hb ⟨β, hβ, h⟩
    obtain ⟨φ, hφ, Ω, _, P, _, F, G, R, hF⟩ :=
      hL hLeast hBox hUnif hChange hPhase lam _ _ _ _ S (hScale lam ε S hS)
    have get : ∀ {X : (Ω : Type) → [MeasurableSpace Ω] → Measure Ω →
          (ℚ → ℚ → ℝ → ℝ → Ω → ℝ) → (ℚ → ℚ → ℝ → ℝ → Ω → ℝ) → Prop},
        ForRecords X → X Ω P F G :=
      fun h => h lam ε S hS φ hφ Ω P F G R hF
    have fam : FullFamily P F G Real.sqrt 1 := get hFam
    have famR := hReflect Ω P F G _ _ fam
    have zero : ∀ μ : ℚ → Measure MapData, Laws μ → LawPaths μ → NeedNearIncrease μ →
        NeedRecords μ → Strip μ →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ T : ℚ, 0 < T → evariance (Yof δ) (μ T) = 0 := by
      intro μ l p n r s δ hδ hδ1 T hT
      have hmax := hMax hEv hGlueM μ l p n
      have hagree := hAgree hEv hGlueM μ l p r hmax
      exact evariance_Yof_eq_zero (hSum hEv hGlueM μ l p) (hRough hBelow hEv hGlueM μ l p)
        (hSmall hEv hGlueM μ l p s hmax hagree) hδ hδ1 hT
    obtain ⟨T, hT, δ, hδ, hδ1, hpos⟩ := get (hOrient hEv hData hReflect hFam)
    obtain ⟨l, p⟩ := laws Ω P F G fam
    obtain ⟨l', p'⟩ := laws Ω P _ _ famR
    rcases hpos with h | h
    · exact h (zero _ l p (get hNear).1 (get hRecords).1 (get strip).1 δ hδ hδ1 T hT)
    · exact h (zero _ l' p' (get hNear).2 (get hRecords).2 (get strip).2 δ hδ hδ1 T hT)

end ArwHyper.Variance
