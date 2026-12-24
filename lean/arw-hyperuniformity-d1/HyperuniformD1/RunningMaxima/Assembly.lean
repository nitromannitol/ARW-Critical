import HyperuniformD1.RunningMaxima.Statements

/-!
Running maxima: the assembly from the statements of this part and from what it takes from the parts
on paths and on lengths.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.RunningMaxima

open ArwHyper ArwHyper.Paths

theorem reflect_reflect {Ω : Type} (T : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) : reflect (reflect T) = T := by
  funext x y a c ω
  simp [reflect]

theorem Regular.mono {Ω : Type} {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {q : ℝ → ℝ} {K α β C₀ C₁ : ℝ}
    {j : ℕ} {ω : Ω} (h : Regular F G q K α β C₀ j ω) (hle : C₀ ≤ C₁) :
    Regular F G q K α β C₁ j ω := by
  obtain ⟨z, h1, h2, h3⟩ := h
  exact ⟨z, h1, h2, h3.trans hle⟩

/-! ### Arithmetic of the scales -/

theorem pow_small (M : ℕ) :
    ∀ᶠ L : ℕ in atTop, 2 * (L : ℝ) ^ M < ((2 : ℝ) ^ ((1 : ℝ) / 200)) ^ L := by
  have hr : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 200) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  have h := tendsto_pow_const_div_const_pow_of_one_lt M hr
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with L hL
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ ((1 : ℝ) / 200)) ^ L := by positivity
  rw [div_lt_iff₀ hpos] at hL
  linarith

/-- A dyadic length with index at least `L / 200` is below half of any `T >= L^(-M)`. -/
theorem dyad_lt {L M n : ℕ} {T : ℚ} (hpow : 2 * (L : ℝ) ^ M < ((2 : ℝ) ^ ((1 : ℝ) / 200)) ^ L)
    (hn : (L : ℝ) / 200 ≤ n) (hT : 0 < T) (hTl : (T : ℝ)⁻¹ ≤ (L : ℝ) ^ M) :
    dyad n < T / 2 := by
  have h2 : ((2 : ℝ) ^ ((1 : ℝ) / 200)) ^ L ≤ (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) n]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have h3 : 2 * (T : ℝ)⁻¹ < (2 : ℝ) ^ n := by linarith
  have h4 : ((1 : ℝ) / 2) ^ n < (T : ℝ) / 2 := by
    rw [div_pow, one_pow, div_lt_div_iff₀ (by positivity) (by norm_num), one_mul]
    have := mul_lt_mul_of_pos_left h3 hT'
    rwa [mul_left_comm, mul_inv_cancel₀ hT'.ne', mul_one] at this
  have h5 : ((dyad n : ℚ) : ℝ) < ((T / 2 : ℚ) : ℝ) := by
    simpa [dyad] using h4
  exact_mod_cast h5

theorem dyad_pos (n : ℕ) : 0 < dyad n := by
  unfold dyad
  positivity

theorem le_of_mem_scales {L j : ℕ} (h : j ∈ scales L) : (L : ℝ) / 200 ≤ j := by
  rw [scales, Finset.mem_Icc] at h
  exact (Nat.le_ceil _).trans (by exact_mod_cast h.1)

theorem card_le_of_scales {L : ℕ} (hL : 2 ≤ L) {J : Finset ℕ} (h : J ⊆ scales L) :
    J.card ≤ L := by
  refine (Finset.card_le_card h).trans ?_
  rw [scales, Nat.card_Icc]
  omega

/-! ### The running maxima for a family -/

set_option maxHeartbeats 1000000 in
theorem family_records (hEv : EvMeasurableStmt) (hData : DataStmt) (hCross : CrossStmt)
    (hUp : UpPiece) (hTiny : TinyPiece) (hMany : ManyPiece)
    (hAlong : AlongPiece) (hTail : TailCondPiece) (hJ : JsetPiece) (hOut : OuterPiece)
    (hSucc : SuccessPiece) (hUpper : UpperPiece) (hLower : LowerPiece) (hCount : CountPiece)
    (hEnd : EndPiece) (hHigh : Paths.HighStmt)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (κ κ' : ℝ) (hU : Units P F G q κ)
    (hU' : Units P (reflect G) (reflect F) q κ') : FamilyRecords P F G := by
  intro M
  -- the constants, in the order in which they are chosen
  obtain ⟨K₂, hK₂, hT₂⟩ := hU.family.tail
  obtain ⟨K₁, hK₁, hT₁⟩ := hU'.family.tail
  have hq : ∀ r : ℝ, 0 < r → 0 < q r := hU.family.q_pos
  obtain ⟨κs, p₀, η, Cs, hκs, hp₀, hp₀1, hη, hCs, hJθ⟩ := hJ Ω P F G q κ hU
  obtain ⟨Cz₁, m₁, Lz₁, hCz₁, hsize₁⟩ := (hUp Ω P (reflect G) (reflect F) q κ' hU').2 M
  obtain ⟨Cz₂, m₂, Lz₂, hCz₂, hsize₂⟩ := (hUp Ω P F G q κ hU).2 M
  obtain ⟨Cu, Lu, hCu, hinc⟩ := (hUp Ω P (reflect G) (reflect F) q κ' hU').1 M
  obtain ⟨Cm₁, cm₁, C₀₁, Lm₁, hCm₁, hcm₁, hmany₁⟩ :=
    hMany Ω P (reflect G) (reflect F) q κ' hU' K₁ hK₁ hT₁ (M + m₁ + m₂ + 2) (κs / 8)
      (by positivity)
  obtain ⟨Cm₂, cm₂, C₀₂, Lm₂, hCm₂, hcm₂, hmany₂⟩ :=
    hMany Ω P F G q κ hU K₂ hK₂ hT₂ (M + m₁ + m₂ + 2) (κs / 8) (by positivity)
  obtain ⟨C₂, C₃, W₀, hC₂, hC₃, hW₀, halong⟩ :=
    hAlong Ω P (reflect G) (reflect F) q κ' hU' K₁ hK₁ (max C₀₁ C₀₂)
  obtain ⟨A₀, C₄, c₀, hA₀, hC₄, hc₀, htc⟩ :=
    hTail hAlong hCross Ω P F G q κ hU ⟨κ', hU'⟩ K₁ K₂ hK₁ hK₂ (max C₀₁ C₀₂)
  obtain ⟨C₆, Co, hC₆, hCo, Lo, hout⟩ := hOut hEv hData hCross Ω P F G q κ hU
  obtain ⟨C₇, Wsep, hC₇, hsucc⟩ := hSucc hHigh Ω P F G q κ hU C₆ p₀ η Cs hC₆ hp₀ hp₀1 hη hCs
    ⟨Lo, fun L hL j hj => (hout L hL j hj).2⟩
  obtain ⟨C₉, hC₉, θ₁, hθ₁, hupper⟩ := hUpper Ω P F G q κ hU A₀ c₀ C₄ C₆ C₇ hA₀ hc₀ hC₄ hC₆ hC₇
  obtain ⟨W, Mg, hWmin, hW, hMg, θ₂, hθ₂, hlower⟩ :=
    hLower Ω P F G q κ hU A₀ c₀ C₄ C₆ C₉ C₃ (max W₀ Wsep) hA₀ hc₀ hC₄ hC₆ hC₉ hC₃
  obtain ⟨θ₀, hθ₀, hsucc'⟩ := hsucc W Mg ((le_max_right _ _).trans hWmin) hMg
  obtain ⟨θ, hθpos, hθle⟩ :
      ∃ θ : ℚ, 0 < θ ∧ (θ : ℝ) ≤ min (min θ₀ θ₁) (min θ₂ (1 / 4)) := by
    obtain ⟨θ, h1, h2⟩ := exists_rat_btwn
      (show (0 : ℝ) < min (min θ₀ θ₁) (min θ₂ (1 / 4)) by
        exact lt_min (lt_min hθ₀ hθ₁) (lt_min hθ₂ (by norm_num)))
    exact ⟨θ, by exact_mod_cast h1, h2.le⟩
  have hθ0 : (θ : ℝ) ≤ θ₀ := hθle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hθ1 : (θ : ℝ) ≤ θ₁ := hθle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hθ2 : (θ : ℝ) ≤ θ₂ := hθle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθ4 : (θ : ℝ) ≤ 1 / 4 := hθle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hθ4' : θ ≤ 1 / 4 := by
    have h : (θ : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by simpa using hθ4
    exact_mod_cast h
  obtain ⟨LJ, hJL⟩ := hJθ θ hθpos hθ4'
  obtain ⟨LU, hupperL⟩ := hupper θ hθpos hθ1
  obtain ⟨LL, hlowerL⟩ := hlower θ hθpos hθ2
  obtain ⟨LS, hsuccL⟩ := hsucc' θ hθpos hθ0
  have hp : (0 : ℝ) < p₀ ^ kOf θ / 3 := by positivity
  have hp1 : p₀ ^ kOf θ / 3 ≤ (1 : ℝ) := by
    have := pow_le_one₀ (n := kOf θ) hp₀.le hp₀1
    linarith
  obtain ⟨LC, hcountL⟩ := hCount hEv hData hCross Ω P F G q κ hU A₀ c₀ C₄ C₆ C₇ W Mg θ
    (p₀ ^ kOf θ / 3)
    (by exact_mod_cast hθpos) hθ4 hp hp1
  obtain ⟨LT, htiny⟩ := hTiny Ω P F G q κ hU Cu hCu
  obtain ⟨cE, CE, Le, hcE, hCE, hendL⟩ := hEnd κs (p₀ ^ kOf θ / 3)
    (max Co (Cm₂ + Cz₂)) (min 1 cm₂) hκs hp hp1 (lt_max_of_lt_left hCo)
    (lt_min one_pos hcm₂)
  -- one bound on `L`
  have hev : ∀ᶠ L : ℕ in atTop, 2 ≤ L ∧ Lz₁ ≤ L ∧ Lz₂ ≤ L ∧ Lu ≤ L ∧ Lm₁ ≤ L ∧ Lm₂ ≤ L ∧
      Lo ≤ L ∧ LJ ≤ L ∧ LU ≤ L ∧ LL ≤ L ∧ LS ≤ L ∧ LC ≤ L ∧ LT ≤ L ∧ Le ≤ L ∧
      2 * (L : ℝ) ^ M < ((2 : ℝ) ^ ((1 : ℝ) / 200)) ^ L := by
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop Lz₁, eventually_ge_atTop Lz₂,
      eventually_ge_atTop Lu, eventually_ge_atTop Lm₁, eventually_ge_atTop Lm₂,
      eventually_ge_atTop Lo, eventually_ge_atTop LJ, eventually_ge_atTop LU,
      eventually_ge_atTop LL, eventually_ge_atTop LS, eventually_ge_atTop LC,
      eventually_ge_atTop LT, eventually_ge_atTop Le, pow_small M]
      with L h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hev
  refine ⟨max CE (Cz₁ + Cu + Cm₁), min cE (min 1 cm₁), L₀, lt_max_of_lt_left hCE,
    lt_min hcE (lt_min one_pos hcm₁), ?_⟩
  intro L hL T₁ T₂ hT1 hT2 _ hT1l _ hT2l
  obtain ⟨hL2, hLz₁, hLz₂, hLu, hLm₁, hLm₂, hLo, hLJ, hLU, hLL, hLS, hLC, hLT, hLe, hpow⟩ :=
    hL₀ L hL
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hlog : 0 < Real.log (2 + L) := Real.log_pos (by linarith)
  -- the indices and the lengths of the middle intervals
  obtain ⟨J, hJsub, hJcard, hJdata⟩ := hJL L hLJ
  choose! l u v hl hlo hhi huv huvC hpulse using hJdata
  have hr4 : ∀ j ∈ J, 0 < (kOf θ : ℚ) * l j ∧ (kOf θ : ℚ) * l j ≤ dyad j / 4 := by
    intro j hj
    have hd := dyad_pos j
    have h1 : θ / 2 ≤ (kOf θ : ℚ) * l j / dyad j := hlo j hj
    have h2 : (kOf θ : ℚ) * l j / dyad j ≤ θ := hhi j hj
    refine ⟨?_, ?_⟩
    · have h3 : 0 < (kOf θ : ℚ) * l j / dyad j := lt_of_lt_of_le (by positivity) h1
      have h4 := mul_pos h3 hd
      rwa [div_mul_cancel₀ _ hd.ne'] at h4
    · have h3 := (div_le_iff₀ hd).1 (h2.trans hθ4')
      linarith
  -- the exceptional set on the left
  set E₁ : Set Ω := {ω | ∃ a c : ℝ, |a| ≤ (L : ℝ) ^ M + 2 ∧ |c| ≤ (L : ℝ) ^ M + 2 ∧
    (L : ℝ) ^ m₁ < |reflect G 0 T₁ a c ω|} with hE₁
  set E₂ : Set Ω := {ω | ∃ a c a' c' : ℝ, |a| ≤ (L : ℝ) ^ M + 2 ∧ |c| ≤ (L : ℝ) ^ M + 2 ∧
    |a'| ≤ (L : ℝ) ^ M + 2 ∧ |c'| ≤ (L : ℝ) ^ M + 2 ∧ a ≤ a' ∧ c ≤ c' ∧
    (a' - a) / (dyad ((L + 1) / 2) : ℝ) + Cu * Real.sqrt (dyad ((L + 1) / 2)) *
      (L + Real.log (2 + 1 / (dyad ((L + 1) / 2) : ℝ)))
      < reflect G 0 T₁ a' c' ω - reflect G 0 T₁ a c ω} with hE₂
  set E₃ : Set Ω := {ω | ∃ α β : ℝ, |α| + |β| ≤ (L : ℝ) ^ (M + m₁ + m₂ + 2) ∧
    κs / 8 * L < ({j : ℕ | j ∈ scales L ∧
      ¬ Regular (reflect G) (reflect F) q K₁ α β C₀₁ j ω}.ncard : ℝ)} with hE₃
  have hr2 : ∀ T : ℚ, 0 < T → (T : ℝ)⁻¹ ≤ (L : ℝ) ^ M → dyad ((L + 1) / 2) < T / 2 := by
    intro T hT hTl
    refine dyad_lt hpow ?_ hT hTl
    have h : L ≤ 2 * ((L + 1) / 2) := by omega
    have h' : (L : ℝ) ≤ 2 * (((L + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have hPE₁ : P E₁ ≤ ENNReal.ofReal (Cz₁ * Real.exp (-(L : ℝ))) :=
    hsize₁ L hLz₁ T₁ hT1 (by assumption) hT1l
  have hPE₂ : P E₂ ≤ ENNReal.ofReal (Cu * Real.exp (-(L : ℝ))) :=
    hinc L hLu T₁ hT1 (by assumption) hT1l _ (dyad_pos _) (hr2 T₁ hT1 hT1l)
  have hPE₃ : P E₃ ≤ ENNReal.ofReal (Cm₁ * Real.exp (-(cm₁ * L))) := hmany₁ L hLm₁
  have hgood : ∀ᵐ ω ∂P,
      (∀ (α β : ℝ) (j : ℕ), Regular (reflect G) (reflect F) q K₁ α β (max C₀₁ C₀₂) j ω →
        (∀ a c : ℝ, bigger (resid (reflect G) (reflect F) 0 (dyad j) a c ω) ≤ C₂ * q (dyad j) *
            (1 + Real.log (2 + (|a - α| + |c - (α + β * dyad j)|) / Dq q (dyad j)))) ∧
        ∀ (T : ℚ) (c : ℝ), dyad j < T → β = -reflect G 0 T α c ω →
          (∀ p p' : ℝ → ℝ, IsPath (reflect G) (reflect F) ω 0 T α c p p' →
            |p (dyad j) - (α + β * dyad j)| ≤ C₂ * Dq q (dyad j) ∧
            |p' (dyad j) - β| ≤ C₂ * q (dyad j)) ∧
          ∀ w : ℝ, W₀ ≤ w → reflect G 0 T α c ω - C₃ * (1 + w) * q (dyad j)
              ≤ reflect G 0 T (α - w * Dq q (dyad j)) c ω) ∧
      ∀ᵐ ω' ∂P, ∀ (j : ℕ) (T₁ T₂ : ℚ) (a b s z : ℝ), dyad j < T₁ → dyad j < T₂ →
        s ≤ z → z - s ≤ Dq q (dyad j) →
        G (-T₁) 0 a z ω ≤ G (-T₁) 0 a s ω + q (dyad j) →
        Variance.RunMax (fun y => G (-T₁) 0 a y ω + F 0 T₂ y b ω') z →
        Regular (reflect G) (reflect F) q K₁ s (-G (-T₁) 0 a s ω) (max C₀₁ C₀₂) j ω →
        Regular F G q K₂ z (-F 0 T₂ z b ω') (max C₀₁ C₀₂) j ω' →
        TailCond F q A₀ c₀ C₄ (dyad j) T₂ s b ω' := by
    filter_upwards [halong, htc] with ω h1 h2
    exact ⟨h1, h2⟩
  -- outside the exceptional sets, the bound holds for all `a`, `b`, `s`
  have hsub : {ω | ¬ ∀ a b s : ℝ, |a| ≤ (L : ℝ) ^ M → |b| ≤ (L : ℝ) ^ M → |s| ≤ (L : ℝ) ^ M →
      P {ω' | ∃ z ∈ Icc s (s + (2 : ℝ) ^ (-(L : ℤ))),
          Variance.RunMax (fun y => G (-T₁) 0 a y ω + F 0 T₂ y b ω') z}
        ≤ ENNReal.ofReal (max CE (Cz₁ + Cu + Cm₁) *
          Real.exp (-(min cE (min 1 cm₁) * L / Real.log (2 + L))))}
      ⊆ E₁ ∪ E₂ ∪ E₃ ∪ {ω | ¬ ((∀ (α β : ℝ) (j : ℕ),
        Regular (reflect G) (reflect F) q K₁ α β (max C₀₁ C₀₂) j ω →
        (∀ a c : ℝ, bigger (resid (reflect G) (reflect F) 0 (dyad j) a c ω) ≤ C₂ * q (dyad j) *
            (1 + Real.log (2 + (|a - α| + |c - (α + β * dyad j)|) / Dq q (dyad j)))) ∧
        ∀ (T : ℚ) (c : ℝ), dyad j < T → β = -reflect G 0 T α c ω →
          (∀ p p' : ℝ → ℝ, IsPath (reflect G) (reflect F) ω 0 T α c p p' →
            |p (dyad j) - (α + β * dyad j)| ≤ C₂ * Dq q (dyad j) ∧
            |p' (dyad j) - β| ≤ C₂ * q (dyad j)) ∧
          ∀ w : ℝ, W₀ ≤ w → reflect G 0 T α c ω - C₃ * (1 + w) * q (dyad j)
              ≤ reflect G 0 T (α - w * Dq q (dyad j)) c ω) ∧
        ∀ᵐ ω' ∂P, ∀ (j : ℕ) (T₁ T₂ : ℚ) (a b s z : ℝ), dyad j < T₁ → dyad j < T₂ →
          s ≤ z → z - s ≤ Dq q (dyad j) →
          G (-T₁) 0 a z ω ≤ G (-T₁) 0 a s ω + q (dyad j) →
          Variance.RunMax (fun y => G (-T₁) 0 a y ω + F 0 T₂ y b ω') z →
          Regular (reflect G) (reflect F) q K₁ s (-G (-T₁) 0 a s ω) (max C₀₁ C₀₂) j ω →
          Regular F G q K₂ z (-F 0 T₂ z b ω') (max C₀₁ C₀₂) j ω' →
          TailCond F q A₀ c₀ C₄ (dyad j) T₂ s b ω')} := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
    obtain ⟨⟨⟨hE1, hE2⟩, hE3⟩, halongω, htcω⟩ := hcon
    apply hω
    intro a b s ha hb hs
    have hLM : (0 : ℝ) ≤ (L : ℝ) ^ M := by positivity
    have ha2 : |a| ≤ (L : ℝ) ^ M + 2 := by linarith
    have hb2 : |b| ≤ (L : ℝ) ^ M + 2 := by linarith
    have hs2 : |s| ≤ (L : ℝ) ^ M + 2 := by linarith
    -- the left side: its slope and its irregular scales do not use the right realization
    have hbig : ∀ (α : ℝ) (β : ℝ) (m : ℕ), |α| ≤ (L : ℝ) ^ M + 1 → |β| ≤ (L : ℝ) ^ m →
        m ≤ M + m₁ + m₂ → |α| + |β| ≤ (L : ℝ) ^ (M + m₁ + m₂ + 2) := by
      intro α β m hα hβ hm
      have h6 : (L : ℝ) ^ M ≤ (L : ℝ) ^ (M + m₁ + m₂) := pow_le_pow_right₀ hL1 (by omega)
      have h7 : (L : ℝ) ^ m ≤ (L : ℝ) ^ (M + m₁ + m₂) := pow_le_pow_right₀ hL1 hm
      have h8 : (1 : ℝ) ≤ (L : ℝ) ^ (M + m₁ + m₂) := one_le_pow₀ hL1
      have h9 : (3 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
      rw [pow_add (L : ℝ) (M + m₁ + m₂) 2]
      nlinarith [mul_le_mul_of_nonneg_left h9 (le_trans zero_le_one h8)]
    have hsizeL : |G (-T₁) 0 a s ω| ≤ (L : ℝ) ^ m₁ := by
      by_contra h
      apply hE1
      refine ⟨s, a, hs2, ha2, ?_⟩
      simpa [reflect] using lt_of_not_ge h
    set irrL : Set ℕ := {j : ℕ | j ∈ scales L ∧
      ¬ Regular (reflect G) (reflect F) q K₁ s (-G (-T₁) 0 a s ω) C₀₁ j ω} with hirrL
    have hcL : (irrL.ncard : ℝ) ≤ κs / 8 * L := by
      by_contra h
      refine hE3 ⟨s, -G (-T₁) 0 a s ω, ?_, lt_of_not_ge h⟩
      exact hbig _ _ m₁ (hs.trans (by linarith)) (by rwa [abs_neg]) (by omega)
    classical
    set J' : Finset ℕ := J.filter (fun j => j ∉ irrL) with hJ'
    have hJ'J : J' ⊆ J := Finset.filter_subset _ _
    -- the exceptional sets on the right
    set B₁ : Set Ω := {ω' | ∃ a c : ℝ, |a| ≤ (L : ℝ) ^ M + 2 ∧ |c| ≤ (L : ℝ) ^ M + 2 ∧
      (L : ℝ) ^ m₂ < |F 0 T₂ a c ω'|} with hB₁
    set B₂ : Set Ω := {ω' | ∃ α β : ℝ, |α| + |β| ≤ (L : ℝ) ^ (M + m₁ + m₂ + 2) ∧
      κs / 8 * L < ({j : ℕ | j ∈ scales L ∧ ¬ Regular F G q K₂ α β C₀₂ j ω'}.ncard : ℝ)} with hB₂
    set B₃ : Set Ω := ⋃ j ∈ J,
      {ω' | ¬ First F G q C₆ L j (h0 F q A₀ (dyad j) T₂ s b ω') s ω'} with hB₃
    set n : ℕ := ⌈3 * κs * L / 4⌉₊ with hn
    set B₄ : Set Ω := {ω' | n ≤ {j : ℕ | j ∈ J' ∧ TailCond F q A₀ c₀ C₄ (dyad j) T₂ s b ω'}.ncard ∧
      ∀ j ∈ J', TailCond F q A₀ c₀ C₄ (dyad j) T₂ s b ω' →
        ¬ Success F G q C₆ C₇ W Mg θ L j (kOf θ * l j) (h0 F q A₀ (dyad j) T₂ s b ω') s ω'}
      with hB₄
    set N : Set Ω := {ω' | ¬ ((∀ (j : ℕ) (T₁ T₂ : ℚ) (a b s z : ℝ), dyad j < T₁ → dyad j < T₂ →
        s ≤ z → z - s ≤ Dq q (dyad j) →
        G (-T₁) 0 a z ω ≤ G (-T₁) 0 a s ω + q (dyad j) →
        Variance.RunMax (fun y => G (-T₁) 0 a y ω + F 0 T₂ y b ω') z →
        Regular (reflect G) (reflect F) q K₁ s (-G (-T₁) 0 a s ω) (max C₀₁ C₀₂) j ω →
        Regular F G q K₂ z (-F 0 T₂ z b ω') (max C₀₁ C₀₂) j ω' →
        TailCond F q A₀ c₀ C₄ (dyad j) T₂ s b ω') ∧
      (∀ j ∈ scales L, ∀ (r T : ℚ) (s b : ℝ), θ / 2 ≤ r / dyad j → r / dyad j ≤ θ →
        dyad j < T →
        let h := h0 F q A₀ (dyad j) T s b ω'
        First F G q C₆ L j h s ω' →
        Crude F G (Dq q (dyad j)) (q (dyad j)) h s C₇ θ (kOf θ) (cut1 L j) (cut1 L j + r) ω' →
        Small F G (Dq q (dyad j)) (q (dyad j)) h s C₇ (cut1 L j) (cut1 L j + r) ω' →
        Third F G q C₆ L j r h s ω' →
        TailCond F q A₀ c₀ C₄ (dyad j) T s b ω' →
        ∀ e : ℝ, 0 ≤ e → e ≤ (2 : ℝ) ^ (-(L : ℤ)) / Dq q (dyad j) →
          (F 0 T (s + e * Dq q (dyad j)) b ω' - h) / q (dyad j) ≤ C₉) ∧
      (∀ j ∈ scales L, ∀ (r T : ℚ) (s b : ℝ), θ / 2 ≤ r / dyad j → r / dyad j ≤ θ →
        dyad j < T →
        let h := h0 F q A₀ (dyad j) T s b ω'
        First F G q C₆ L j h s ω' →
        Large F G (Dq q (dyad j)) (q (dyad j)) h s Mg (zeta L W Mg) (cut1 L j) (cut1 L j + r) ω' →
        Third F G q C₆ L j r h s ω' →
        TailCond F q A₀ c₀ C₄ (dyad j) T s b ω' →
        C₉ + 1 + C₃ * (1 + W) < (F 0 T (s - W * Dq q (dyad j)) b ω' - h) / q (dyad j)))} with hN
    have hPN : P N = 0 := by
      have hu : ∀ᵐ ω' ∂P, ∀ j ∈ scales L, _ :=
        (Finset.eventually_all (scales L)).2 fun j hj => hupperL L hLU j hj
      have hlw : ∀ᵐ ω' ∂P, ∀ j ∈ scales L, _ :=
        (Finset.eventually_all (scales L)).2 fun j hj => hlowerL L hLL j hj
      refine ae_iff.1 ?_
      filter_upwards [htcω, hu, hlw] with ω' h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have hincl : {ω' | ∃ z ∈ Icc s (s + (2 : ℝ) ^ (-(L : ℤ))),
        Variance.RunMax (fun y => G (-T₁) 0 a y ω + F 0 T₂ y b ω') z}
        ⊆ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ N := by
      rintro ω' ⟨z, hz, hmax⟩
      by_contra hcon
      simp only [mem_union, not_or] at hcon
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hcon
      rw [hN, mem_ofPred_eq, not_not] at h5
      obtain ⟨htcω', hupω', hlowω'⟩ := h5
      have h2L : (2 : ℝ) ^ (-(L : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have hsz : s ≤ z := hz.1
      have hz1 : |z| ≤ (L : ℝ) ^ M + 1 := by
        have h6 := abs_le.1 hs
        rw [abs_le]
        constructor
        · linarith [hz.1]
        · linarith [hz.2]
      have hz2 : |z| ≤ (L : ℝ) ^ M + 2 := by linarith
      have hsizeR : |F 0 T₂ z b ω'| ≤ (L : ℝ) ^ m₂ := by
        by_contra h
        exact h1 ⟨z, b, hz2, hb2, lt_of_not_ge h⟩
      -- the irregular scales on the right
      set irrR : Set ℕ := {j : ℕ | j ∈ scales L ∧
        ¬ Regular F G q K₂ z (-F 0 T₂ z b ω') C₀₂ j ω'} with hirrR
      have hcR : (irrR.ncard : ℝ) ≤ κs / 8 * L := by
        by_contra h
        refine h2 ⟨z, -F 0 T₂ z b ω', ?_, lt_of_not_ge h⟩
        exact hbig _ _ m₂ hz1 (by rwa [abs_neg]) (by omega)
      -- the scales are small against the intervals
      have hdT : ∀ j ∈ J, ∀ T : ℚ, 0 < T → (T : ℝ)⁻¹ ≤ (L : ℝ) ^ M → dyad j < T := by
        intro j hj T hT hTl
        have h6 := dyad_lt hpow (le_of_mem_scales (hJsub hj)) hT hTl
        linarith
      -- every other scale of `J` has the tail condition
      set good : Set ℕ := {j : ℕ | j ∈ J' ∧ TailCond F q A₀ c₀ C₄ (dyad j) T₂ s b ω'}
        with hgoodset
      have htail : ∀ j ∈ J, j ∉ irrL → j ∉ irrR → TailCond F q A₀ c₀ C₄ (dyad j) T₂ s b ω' := by
        intro j hj hjL hjR
        have hRL : Regular (reflect G) (reflect F) q K₁ s (-G (-T₁) 0 a s ω) C₀₁ j ω := by
          by_contra h
          exact hjL ⟨hJsub hj, h⟩
        have hRR : Regular F G q K₂ z (-F 0 T₂ z b ω') C₀₂ j ω' := by
          by_contra h
          exact hjR ⟨hJsub hj, h⟩
        obtain ⟨htiny1, htiny2⟩ := htiny L hLT j (hJsub hj)
        have hzs : z - s ≤ (2 : ℝ) ^ (-(L : ℤ)) := by linarith [hz.2]
        have hzsD : z - s ≤ Dq q (dyad j) := hzs.trans htiny2
        have hinc' : G (-T₁) 0 a z ω ≤ G (-T₁) 0 a s ω + q (dyad j) := by
          by_contra h
          apply hE2
          refine ⟨s, a, z, a, hs2, ha2, hz2, ha2, hsz, le_rfl, ?_⟩
          have h6 : (z - s) / (dyad ((L + 1) / 2) : ℝ)
              ≤ (2 : ℝ) ^ (-(L : ℤ)) / (dyad ((L + 1) / 2) : ℝ) :=
            div_le_div_of_nonneg_right hzs (by exact_mod_cast (dyad_pos _).le)
          have h7 : q (dyad j) < G (-T₁) 0 a z ω - G (-T₁) 0 a s ω := by
            have := lt_of_not_ge h
            linarith
          simpa [reflect] using lt_of_le_of_lt ((add_le_add h6 le_rfl).trans htiny1) h7
        exact htcω' j T₁ T₂ a b s z (hdT j hj T₁ hT1 hT1l) (hdT j hj T₂ hT2 hT2l) hsz hzsD hinc'
          hmax (hRL.mono (le_max_left _ _)) (hRR.mono (le_max_right _ _))
      have hcount : n ≤ good.ncard := by
        have hfin : good.Finite := J'.finite_toSet.subset fun j hj => hj.1
        have hfinL : irrL.Finite := (scales L).finite_toSet.subset fun j hj => hj.1
        have hfinR : irrR.Finite := (scales L).finite_toSet.subset fun j hj => hj.1
        have hsubJ : (J : Set ℕ) ⊆ good ∪ irrL ∪ irrR := by
          intro j hj
          by_cases hjL : j ∈ irrL
          · exact Or.inl (Or.inr hjL)
          by_cases hjR : j ∈ irrR
          · exact Or.inr hjR
          exact Or.inl (Or.inl ⟨Finset.mem_filter.2 ⟨hj, hjL⟩, htail j hj hjL hjR⟩)
        have h6 : J.card ≤ good.ncard + irrL.ncard + irrR.ncard := by
          rw [← Set.ncard_coe_finset]
          refine (Set.ncard_le_ncard hsubJ ((hfin.union hfinL).union hfinR)).trans ?_
          exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
        have h7 : (J.card : ℝ) ≤ good.ncard + irrL.ncard + irrR.ncard := by exact_mod_cast h6
        rw [hn, Nat.ceil_le]
        linarith
      -- one eligible scale succeeds, and then `z` is not a running maximum
      have h6 : ¬ ∀ j ∈ J', TailCond F q A₀ c₀ C₄ (dyad j) T₂ s b ω' →
          ¬ Success F G q C₆ C₇ W Mg θ L j (kOf θ * l j) (h0 F q A₀ (dyad j) T₂ s b ω') s ω' :=
        fun h => h4 ⟨hcount, h⟩
      push Not at h6
      obtain ⟨j, hj', htcj, hsucc⟩ := h6
      obtain ⟨hj, hjL⟩ := Finset.mem_filter.1 hj'
      have hjsc := hJsub hj
      have hdj : (0 : ℚ) < dyad j := dyad_pos j
      have hqR : 0 < q (dyad j) := hq _ (by exact_mod_cast hdj)
      have hDR : 0 < Dq q (dyad j) := mul_pos (by exact_mod_cast hdj) hqR
      have hfirst : First F G q C₆ L j (h0 F q A₀ (dyad j) T₂ s b ω') s ω' := by
        by_contra h
        exact h3 (mem_biUnion hj h)
      obtain ⟨hcrude, hsmall, hlarge, hthird'⟩ := hsucc
      have hdT2 := hdT j hj T₂ hT2 hT2l
      have hdT1 := hdT j hj T₁ hT1 hT1l
      set h := h0 F q A₀ (dyad j) T₂ s b ω' with hh
      have hzs : z - s ≤ (2 : ℝ) ^ (-(L : ℤ)) := by linarith [hz.2]
      obtain ⟨htiny1, htiny2⟩ := htiny L hLT j hjsc
      have hup := hupω' j hjsc (kOf θ * l j) T₂ s b (hlo j hj) (hhi j hj) hdT2 hfirst hcrude
        hsmall hthird' htcj ((z - s) / Dq q (dyad j)) (div_nonneg (by linarith) hDR.le)
        (div_le_div_of_nonneg_right hzs hDR.le)
      have hlow := hlowω' j hjsc (kOf θ * l j) T₂ s b (hlo j hj) (hhi j hj) hdT2 hfirst hlarge
        hthird' htcj
      rw [show s + (z - s) / Dq q (dyad j) * Dq q (dyad j) = z by
        rw [div_mul_cancel₀ _ hDR.ne']; ring] at hup
      rw [← hh] at hup hlow
      rw [div_le_iff₀ hqR] at hup
      rw [lt_div_iff₀ hqR] at hlow
      have hreg : Regular (reflect G) (reflect F) q K₁ s (-G (-T₁) 0 a s ω) (max C₀₁ C₀₂) j ω := by
        have hRL : Regular (reflect G) (reflect F) q K₁ s (-G (-T₁) 0 a s ω) C₀₁ j ω := by
          by_contra h'
          exact hjL ⟨hjsc, h'⟩
        exact hRL.mono (le_max_left _ _)
      have hal := ((halongω s (-G (-T₁) 0 a s ω) j hreg).2 T₁ a hdT1 (by simp [reflect])).2 W
        ((le_max_left _ _).trans hWmin)
      have hal' : G (-T₁) 0 a s ω - C₃ * (1 + W) * q (dyad j)
          ≤ G (-T₁) 0 a (s - W * Dq q (dyad j)) ω := by
        simpa [reflect] using hal
      have hzq : G (-T₁) 0 a z ω ≤ G (-T₁) 0 a s ω + q (dyad j) := by
        by_contra h'
        apply hE2
        refine ⟨s, a, z, a, hs2, ha2, hz2, ha2, hsz, le_rfl, ?_⟩
        have h8 : (z - s) / (dyad ((L + 1) / 2) : ℝ)
            ≤ (2 : ℝ) ^ (-(L : ℤ)) / (dyad ((L + 1) / 2) : ℝ) :=
          div_le_div_of_nonneg_right hzs (by exact_mod_cast (dyad_pos _).le)
        have h9 : q (dyad j) < G (-T₁) 0 a z ω - G (-T₁) 0 a s ω := by
          have := lt_of_not_ge h'
          linarith
        simpa [reflect] using lt_of_le_of_lt ((add_le_add h8 le_rfl).trans htiny1) h9
      have hWD : s - W * Dq q (dyad j) < z := by
        have := mul_pos hW hDR
        linarith
      have hm := hmax _ hWD
      nlinarith
    -- the sum of the errors on the right
    have hPB₁ : P B₁ ≤ ENNReal.ofReal (Cz₂ * Real.exp (-(L : ℝ))) :=
      hsize₂ L hLz₂ T₂ hT2 (by assumption) hT2l
    have hPB₂ : P B₂ ≤ ENNReal.ofReal (Cm₂ * Real.exp (-(cm₂ * L))) := hmany₂ L hLm₂
    have hPB₃ : P B₃ ≤ ENNReal.ofReal (Co * L * Real.exp (-(L : ℝ) ^ 2)) := by
      refine (measure_biUnion_finset_le J _).trans ?_
      have h6 : ∀ j ∈ J,
          P {ω' | ¬ First F G q C₆ L j (h0 F q A₀ (dyad j) T₂ s b ω') s ω'}
            ≤ ENNReal.ofReal (Co * Real.exp (-(L : ℝ) ^ 2)) := by
        intro j hj
        have h7 := dyad_lt hpow (le_of_mem_scales (hJsub hj)) hT2 hT2l
        exact (hout L hLo j (hJsub hj)).1 T₂ A₀ s b (by linarith)
      refine (Finset.sum_le_card_nsmul J _ _ h6).trans ?_
      rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg (α := ℝ) J.card)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h8 : (J.card : ℝ) ≤ L := by exact_mod_cast card_le_of_scales hL2 hJsub
      have h9 := mul_le_mul_of_nonneg_right h8
        (mul_nonneg hCo.le (Real.exp_pos (-(L : ℝ) ^ 2)).le)
      linarith
    have hPB₄ : P B₄ ≤ ENNReal.ofReal
        (classes L * (1 - p₀ ^ kOf θ / 3) ^ ((n : ℝ) / classes L)) := by
      refine hcountL L hLC J' (hJ'J.trans hJsub) (fun j => kOf θ * l j)
        (fun j hj => hr4 j (hJ'J hj)) T₂ s b ?_ ?_ n
      · intro j hj
        have h7 := dyad_lt hpow (le_of_mem_scales (hJsub (hJ'J hj))) hT2 hT2l
        linarith
      · intro j hj' h
        have hj := hJ'J hj'
        exact hsuccL L hLS j (hJsub hj) (l j) (u j) (v j) h s (hl j hj) (hlo j hj) (hhi j hj)
          (huv j hj) (huvC j hj) (hpulse j hj)
    have h0q : (0 : ℝ) ≤ classes L * (1 - p₀ ^ kOf θ / 3) ^ ((n : ℝ) / classes L) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _)
    refine (measure_mono hincl).trans ?_
    refine (show P (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ N) ≤ ENNReal.ofReal (Cz₂ * Real.exp (-(L : ℝ)))
        + ENNReal.ofReal (Cm₂ * Real.exp (-(cm₂ * L)))
        + ENNReal.ofReal (Co * L * Real.exp (-(L : ℝ) ^ 2))
        + ENNReal.ofReal (classes L * (1 - p₀ ^ kOf θ / 3) ^ ((n : ℝ) / classes L)) + 0 from
      (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add hPB₁ hPB₂)) hPB₃)) hPB₄)) hPN.le)).trans ?_
    have n1 : (0 : ℝ) ≤ Cz₂ * Real.exp (-(L : ℝ)) := mul_nonneg hCz₂.le (Real.exp_pos _).le
    have n2 : (0 : ℝ) ≤ Cm₂ * Real.exp (-(cm₂ * L)) := mul_nonneg hCm₂.le (Real.exp_pos _).le
    have n3 : (0 : ℝ) ≤ Co * L * Real.exp (-(L : ℝ) ^ 2) :=
      mul_nonneg (mul_nonneg hCo.le (Nat.cast_nonneg L)) (Real.exp_pos _).le
    rw [add_zero, ← ENNReal.ofReal_add n1 n2, ← ENNReal.ofReal_add (add_nonneg n1 n2) n3,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg n1 n2) n3) h0q]
    refine ENNReal.ofReal_le_ofReal ?_
    have hend := hendL L hLe
    rw [← hn] at hend
    have e1 : Real.exp (-(L : ℝ)) ≤ Real.exp (-(min 1 cm₂ * L)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have := mul_le_mul_of_nonneg_right (min_le_left 1 cm₂) (Nat.cast_nonneg (α := ℝ) L)
      linarith
    have e2 : Real.exp (-(cm₂ * L)) ≤ Real.exp (-(min 1 cm₂ * L)) :=
      Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right (min_le_right 1 cm₂) (Nat.cast_nonneg L)))
    have e3 : Co * L * Real.exp (-(L : ℝ) ^ 2)
        ≤ max Co (Cm₂ + Cz₂) * L * Real.exp (-(L : ℝ) ^ 2) := by
      gcongr
      exact le_max_left _ _
    have e4 : Cz₂ * Real.exp (-(L : ℝ)) + Cm₂ * Real.exp (-(cm₂ * L))
        ≤ max Co (Cm₂ + Cz₂) * Real.exp (-(min 1 cm₂ * L)) := by
      have h6 := mul_le_mul_of_nonneg_left e1 hCz₂.le
      have h7 := mul_le_mul_of_nonneg_left e2 hCm₂.le
      have h8 := mul_le_mul_of_nonneg_right (le_max_right Co (Cm₂ + Cz₂))
        (Real.exp_pos (-(min 1 cm₂ * L))).le
      linarith
    have e5 : CE * Real.exp (-(cE * L / Real.log (2 + L)))
        ≤ max CE (Cz₁ + Cu + Cm₁) *
          Real.exp (-(min cE (min 1 cm₁) * L / Real.log (2 + L))) := by
      refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (neg_le_neg ?_))
        (Real.exp_pos _).le (le_trans hCE.le (le_max_left _ _))
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg L)) hlog.le
    linarith
  -- the sum of the errors on the left
  refine (measure_mono hsub).trans ?_
  have hPN : P {ω | ¬ ((∀ (α β : ℝ) (j : ℕ),
        Regular (reflect G) (reflect F) q K₁ α β (max C₀₁ C₀₂) j ω →
        (∀ a c : ℝ, bigger (resid (reflect G) (reflect F) 0 (dyad j) a c ω) ≤ C₂ * q (dyad j) *
            (1 + Real.log (2 + (|a - α| + |c - (α + β * dyad j)|) / Dq q (dyad j)))) ∧
        ∀ (T : ℚ) (c : ℝ), dyad j < T → β = -reflect G 0 T α c ω →
          (∀ p p' : ℝ → ℝ, IsPath (reflect G) (reflect F) ω 0 T α c p p' →
            |p (dyad j) - (α + β * dyad j)| ≤ C₂ * Dq q (dyad j) ∧
            |p' (dyad j) - β| ≤ C₂ * q (dyad j)) ∧
          ∀ w : ℝ, W₀ ≤ w → reflect G 0 T α c ω - C₃ * (1 + w) * q (dyad j)
              ≤ reflect G 0 T (α - w * Dq q (dyad j)) c ω) ∧
        ∀ᵐ ω' ∂P, ∀ (j : ℕ) (T₁ T₂ : ℚ) (a b s z : ℝ), dyad j < T₁ → dyad j < T₂ →
          s ≤ z → z - s ≤ Dq q (dyad j) →
          G (-T₁) 0 a z ω ≤ G (-T₁) 0 a s ω + q (dyad j) →
          Variance.RunMax (fun y => G (-T₁) 0 a y ω + F 0 T₂ y b ω') z →
          Regular (reflect G) (reflect F) q K₁ s (-G (-T₁) 0 a s ω) (max C₀₁ C₀₂) j ω →
          Regular F G q K₂ z (-F 0 T₂ z b ω') (max C₀₁ C₀₂) j ω' →
          TailCond F q A₀ c₀ C₄ (dyad j) T₂ s b ω')} = 0 := ae_iff.1 hgood
  refine (show P (E₁ ∪ E₂ ∪ E₃ ∪ _) ≤ ENNReal.ofReal (Cz₁ * Real.exp (-(L : ℝ)))
      + ENNReal.ofReal (Cu * Real.exp (-(L : ℝ)))
      + ENNReal.ofReal (Cm₁ * Real.exp (-(cm₁ * L))) + 0 from
    (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add hPE₁ hPE₂)) hPE₃)) hPN.le)).trans ?_
  have m1 : (0 : ℝ) ≤ Cz₁ * Real.exp (-(L : ℝ)) := mul_nonneg hCz₁.le (Real.exp_pos _).le
  have m2 : (0 : ℝ) ≤ Cu * Real.exp (-(L : ℝ)) := mul_nonneg hCu.le (Real.exp_pos _).le
  have m3 : (0 : ℝ) ≤ Cm₁ * Real.exp (-(cm₁ * L)) := mul_nonneg hCm₁.le (Real.exp_pos _).le
  rw [add_zero, ← ENNReal.ofReal_add m1 m2, ← ENNReal.ofReal_add (add_nonneg m1 m2) m3]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc : min cE (min 1 cm₁) ≤ min 1 cm₁ := min_le_right _ _
  have e1 : Real.exp (-(L : ℝ)) ≤ Real.exp (-(min cE (min 1 cm₁) * L)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have := mul_le_mul_of_nonneg_right (hc.trans (min_le_left _ _)) (Nat.cast_nonneg (α := ℝ) L)
    linarith
  have e2 : Real.exp (-(cm₁ * L)) ≤ Real.exp (-(min cE (min 1 cm₁) * L)) :=
    Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right (hc.trans (min_le_right _ _)) (Nat.cast_nonneg L)))
  have h6 := mul_le_mul_of_nonneg_left e1 hCz₁.le
  have h7 := mul_le_mul_of_nonneg_left e1 hCu.le
  have h8 := mul_le_mul_of_nonneg_left e2 hCm₁.le
  have h9 := mul_le_mul_of_nonneg_right (le_max_right CE (Cz₁ + Cu + Cm₁))
    (Real.exp_pos (-(min cE (min 1 cm₁) * L))).le
  linarith

/-! ### The theorem of the part on running maxima -/

theorem assembly (hUnits : NeedUnits) (hRefl : Paths.ReflectStmt) (hHigh : Paths.HighStmt)
    (hReflect : ReflectPiece) (hUp : UpPiece) (hTiny : TinyPiece) (hMany : ManyPiece)
    (hAlong : AlongPiece) (hTail : TailCondPiece) (hJ : JsetPiece) (hOut : OuterPiece)
    (hSucc : SuccessPiece) (hUpper : UpperPiece) (hLower : LowerPiece) (hCount : CountPiece)
    (hEnd : EndPiece) (hAn : AnalyticPiece) (hTI : TransferIncreasePiece)
    (hTR : TransferRecordsPiece) (hEv : EvMeasurableStmt) (hData : DataStmt)
    (hCross : CrossPiece) : MainStmt := by
  have recs : FamilyStmt := by
    intro Ω _ P _ F G q κ hU
    obtain ⟨κ', hU'⟩ := hReflect hRefl Ω P F G q κ hU
    exact family_records hEv hData (hCross hEv hData) hUp hTiny hMany hAlong hTail hJ hOut hSucc
      hUpper
      hLower hCount hEnd hHigh P F G q κ κ' hU hU'
  constructor
  · intro lam ε S hS φ hφ Ω _ P _ F G R hlim
    obtain ⟨q, κ, hU⟩ := hUnits lam ε S hS φ hφ Ω P F G R hlim
    obtain ⟨κ', hU'⟩ := hReflect hRefl Ω P F G q κ hU
    exact ⟨hTI hAn hEv hData Ω P F G q κ hU (hUp Ω P F G q κ hU).1,
      hTI hAn hEv hData Ω P (reflect G) (reflect F) q κ' hU'
        (hUp Ω P (reflect G) (reflect F) q κ' hU').1⟩
  · intro lam ε S hS φ hφ Ω _ P _ F G R hlim
    obtain ⟨q, κ, hU⟩ := hUnits lam ε S hS φ hφ Ω P F G R hlim
    obtain ⟨κ', hU'⟩ := hReflect hRefl Ω P F G q κ hU
    exact ⟨hTR hAn hEv hData Ω P F G q κ hU (recs Ω P F G q κ hU),
      hTR hAn hEv hData Ω P (reflect G) (reflect F) q κ' hU'
        (recs Ω P (reflect G) (reflect F) q κ' hU')⟩

end ArwHyper.RunningMaxima
