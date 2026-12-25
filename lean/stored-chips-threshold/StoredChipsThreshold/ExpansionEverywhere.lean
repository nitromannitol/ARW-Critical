import StoredChipsThreshold.BumpLowerTest

/-!
`ExpansionEverywhere`, the expansion at all sites. At the inner sites it is `InnerExpansion`. At the
outer sites, `(1 - β) r < |x| ≤ r + 1`, the cube has the radius `L = ⌊θ r⌋`, and the lower bound for
`H_Q w_r` of `ExitDisplacement` enters the estimate (raw). First `θ` is small, then `β`.
-/

open MeasureTheory
open scoped NNReal ENNReal
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule Concentration centred)

namespace HeightStacks.Threshold

variable {d : ℕ}

private lemma normSq_le_of_expandFail {R : Rule} {a : ℝ} (ha : 0 < a) {r : ℕ} {x : Site d}
    {ω : (Site d → ℕ) × DirSt d × HtSt R d} (hω : ω ∈ expandFail a r x) :
    normSq x ≤ ((r : ℝ) + 1) ^ 2 := by
  by_contra hlt
  obtain ⟨t', -, -, h⟩ := hω
  have h0 : bump a (r + 1) x = 0 := max_eq_right (by
    push_cast
    exact mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith [not_le.1 hlt]))
  rw [h0, Nat.ceil_zero, Nat.cast_zero] at h
  exact not_lt_bot h

/-- The arithmetic for the outer sites, with `k = d √d`, `M = a d + B d + 1` and `n = |x|`. -/
private lemma outer_gain {a k M θ β r L n : ℝ} (ha : 0 < a) (hk : 0 < k) (hθ : 0 < θ)
    (hβ : β ≤ 1 / 2) (hM : 0 < M) (hMθ : M * θ ≤ a / (4 * k) / 4)
    (hβθ : 8 * a * β ≤ a / (4 * k) * θ) (hr : 1 ≤ r) (hrθ : 12 * a ≤ a / (4 * k) * θ * r)
    (hL0 : 0 ≤ L) (hL : L ≤ θ * r) (hL2 : θ * r ≤ 2 * L) (hn : (1 - β) * r ≤ n) :
    a * ((r + 1) ^ 2 - n ^ 2) ≤ a * (n * L / k - (2 * r + 1)) - M * L ^ 2 := by
  have hr0 : 0 < r := by linarith
  set κ : ℝ := a / (4 * k) with hκ
  have hκ0 : 0 < κ := by positivity
  have h1 : κ * θ * r ^ 2 ≤ a * (n * L / k) := by
    have e1 : a * (n * L / k) = 4 * κ * (n * L) := by rw [hκ]; field_simp
    have e2 : r / 2 * (θ * r / 2) ≤ n * L := by
      have : r / 2 ≤ n := le_trans (by nlinarith) hn
      have : θ * r / 2 ≤ L := by linarith
      gcongr
      exact le_trans (by positivity) ‹r / 2 ≤ n›
    rw [e1]
    calc κ * θ * r ^ 2 = 4 * κ * (r / 2 * (θ * r / 2)) := by ring
      _ ≤ _ := by gcongr
  have h2 : M * L ^ 2 ≤ κ / 4 * θ * r ^ 2 := by
    calc M * L ^ 2 ≤ M * (θ * r) ^ 2 := by gcongr
      _ = M * θ * (θ * r ^ 2) := by ring
      _ ≤ κ / 4 * (θ * r ^ 2) := by gcongr
      _ = _ := by ring
  have h3 : a * (r ^ 2 - n ^ 2) ≤ κ * θ / 4 * r ^ 2 := by
    have e1 : ((1 - β) * r) ^ 2 ≤ n ^ 2 := by
      have : 0 ≤ (1 - β) * r := mul_nonneg (by linarith) hr0.le
      gcongr
    have e2 : r ^ 2 - n ^ 2 ≤ 2 * β * r ^ 2 := by nlinarith [mul_nonneg (sq_nonneg β) (sq_nonneg r)]
    calc a * (r ^ 2 - n ^ 2) ≤ a * (2 * β * r ^ 2) := by gcongr
      _ = 8 * a * β / 4 * r ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h4 : 12 * a * r ≤ κ * θ * r ^ 2 := by
    calc 12 * a * r ≤ κ * θ * r * r := by gcongr
      _ = _ := by ring
  have h5 : a * 1 ≤ a * r := by gcongr
  nlinarith

/-- `ExpansionEverywhere`. The premise `HarmonicExtension` of the implication in
`ThresholdFromClaims` is not needed: it enters through `ExitDisplacement` only. -/
theorem expansionEverywhere_holds : Iid.InnerExpansion → ExitDisplacement → Iid.RawEstimate →
    Iid.LimitsUnderFixation → KilledWalkGreenBounds → Iid.ExpansionEverywhere := by
  intro h6a1 h6a2 h3b h6b1 killedWalkGreenBounds R d _ ρ hρ ν p hν hp N
  have hν1 := hν.prob
  have hprob : IsProbabilityMeasure (iidLaw R d ν) := testLaw_prob R d ν
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hin := h6a1 R d ρ hρ ν p hν hp
  obtain ⟨a, haeq⟩ : ∃ a : ℝ, a = ((p : ℝ) - ρ) / 2 := ⟨_, rfl⟩
  have ha : 0 < a := by linarith
  rw [← haeq] at hin ⊢
  -- the constants
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = d * Real.sqrt d := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = a * d + R.B * d + 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨θ, hθ0, hMθ⟩ : ∃ θ : ℝ, 0 < θ ∧ M * θ ≤ a / (4 * k) / 4 :=
    ⟨a / (4 * k) / 4 / M, by positivity, (mul_div_cancel₀ _ hM0.ne').le⟩
  obtain ⟨β, hβ0, hβ1, hβθ⟩ : ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧ 8 * a * β ≤ a / (4 * k) * θ := by
    refine ⟨min (1 / 2) (a / (4 * k) * θ / (8 * a)), by positivity, min_le_left _ _, ?_⟩
    calc 8 * a * min (1 / 2) (a / (4 * k) * θ / (8 * a))
        ≤ 8 * a * (a / (4 * k) * θ / (8 * a)) := by gcongr; exact min_le_right _ _
      _ = _ := mul_div_cancel₀ _ (by positivity)
  obtain ⟨Ca, hCa⟩ := hin β (N + d) hβ0 (by linarith)
  obtain ⟨Cb, hCb⟩ := h3b R d ν p hν (4 * (a + 1) / θ ^ 2) 1 (N + d) one_pos
  obtain ⟨r₀, hr₀⟩ := exists_nat_ge (1 / θ + 12 * a / (a / (4 * k) * θ))
  set C : ℝ := |Ca| + |Cb| * (2 / θ) ^ (N + d) with hC
  -- one site
  have hsite : ∀ r : ℕ, 1 ≤ r → r₀ ≤ r → ∀ x : Site d,
      iidLaw R d ν (expandFail a r x) ≤ ENNReal.ofReal (C / (r : ℝ) ^ (N + d)) := by
    intro r hr hr0 x
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    rcases le_or_gt (normSq x) (((1 - β) * r) ^ 2) with hx | hx
    · refine (hCa r hr x hx).trans (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right ?_ (by positivity)))
      exact (le_abs_self Ca).trans (le_add_of_nonneg_right (by positivity))
    rcases Set.eq_empty_or_nonempty (expandFail (R := R) a r x) with he | ⟨ω₀, hω₀⟩
    · rw [he, measure_empty]
      exact bot_le
    have hx1 := normSq_le_of_expandFail ha hω₀
    have hr2 : 1 / θ + 12 * a / (a / (4 * k) * θ) ≤ r := hr₀.trans (by exact_mod_cast hr0)
    have h1 : 1 ≤ θ * r := by
      have : 1 / θ ≤ r := le_trans (le_add_of_nonneg_right (by positivity)) hr2
      rwa [div_le_iff₀ hθ0, mul_comm] at this
    have h2 : 12 * a ≤ a / (4 * k) * θ * r := by
      have : 12 * a / (a / (4 * k) * θ) ≤ r :=
        le_trans (le_add_of_nonneg_left (by positivity)) hr2
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    obtain ⟨hL1, hL2, hL3⟩ := floor_bounds h1
    set L := ⌊θ * r⌋₊ with hL
    have hxQ := self_mem_centred x hL1
    refine (measure_mono ?_).trans ((negligible_scale hθ0 hr hL3
      (hCb L hL1 x (fun y => ⌈bump a r y⌉₊) fun y _ => ceil_bump_le ha.le hθ0 hr hL3 y)).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (le_add_of_nonneg_left (abs_nonneg Ca)) (by positivity))))
    refine fun ω hω => ⟨x, hxQ, ?_⟩
    rintro ⟨n, hn, hb⟩
    refine absurd (test_lt_of_expandFail h6b1 hω hL1 hn) (not_lt.2 ?_)
    obtain ⟨G, -, hG⟩ := gpot_one_le killedWalkGreenBounds d
    have h3 := harm_mono (hG x L hL1).2 (fun y => Nat.le_ceil (bump a r y)) hxQ
    have h4 := (h6a2 d x L hL1).2 a r ha hx1
    have h5 := (gpot_testEta (hG x L hL1).2 (fun y => ⌈bump a r y⌉₊) ω hxQ).2
    have h6 : (R.B : ℝ) * gpot (centred x L) 1 x ≤ R.B * (d * (L : ℝ) ^ 2) := by
      gcongr
      exact ((killedWalkGreenBounds d).2.2 x L hL1).2
    have h7 : 0 ≤ (p : ℝ) * gpot (centred x L) 1 x := mul_nonneg p.2 ((hG x L hL1).1 x).1
    have h8 := (abs_le.1 hb).1
    have hroot : (1 - β) * r ≤ Real.sqrt (normSq x) := Real.le_sqrt_of_sq_le hx.le
    have h9 := outer_gain ha hk0 hθ0 hβ1 hM0 hMθ hβθ hr1 h2 (Nat.cast_nonneg L) hL2 hL3 hroot
    rw [Real.sq_sqrt (normSq_nonneg x), hM] at h9
    rw [← hk] at h4
    refine max_le ?_ (Nat.cast_nonneg n)
    push_cast
    linarith
  -- all sites
  refine ⟨|(5 ^ d * C)| + (r₀ : ℝ) ^ N, fun r hr => negligible_of_large hr r₀ fun hr0 => ?_⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  set S : Finset (Site d) := Fintype.piFinset fun _ => Finset.Icc (-((r : ℤ) + 1)) (r + 1) with hS
  have hcard : (S.card : ℝ) ≤ (5 * r) ^ d := by
    have h1 : S.card = (2 * r + 3) ^ d := by
      rw [hS, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ,
        Fintype.card_fin]
      congr 1
      omega
    rw [h1]
    push_cast
    gcongr
    linarith
  have hsub : (⋃ x : Site d, expandFail (R := R) a r x) ⊆ ⋃ x ∈ S, expandFail (R := R) a r x := by
    refine Set.iUnion_subset fun x ω hω => Set.mem_biUnion (Finset.mem_coe.2 ?_) hω
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_)
    have h1 : (x i : ℝ) ^ 2 ≤ ((r : ℝ) + 1) ^ 2 :=
      (Finset.single_le_sum (f := fun i => (x i : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)).trans (normSq_le_of_expandFail ha hω)
    exact_mod_cast abs_le_of_sq_le_sq h1 (by positivity)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le S _).trans
    ((Finset.sum_le_card_nsmul S _ _ fun x _ => hsite r hr hr0 x).trans ?_))
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (S.card : ℝ) * (C / (r : ℝ) ^ (N + d)) ≤ (5 * r) ^ d * (C / (r : ℝ) ^ (N + d)) := by gcongr
    _ = 5 ^ d * C / (r : ℝ) ^ N := by
      rw [mul_pow, pow_add]
      field_simp

end HeightStacks.Threshold
