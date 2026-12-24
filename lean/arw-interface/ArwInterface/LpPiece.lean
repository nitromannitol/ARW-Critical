/-
The `L^p` bounds for the slopes and the remainder, from the bound for the centred particle number
of an interval. Only the balance identities and the laws of the two states are used.
-/
import ArwInterface.ConsPieces

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwInterface

open Process

/-- The sum of a `0-1` variable over `(k, l]` is the number of particles of the interval. -/
private lemma sum_Ioc_eq_countIn {n k l : ℕ} (hln : l ≤ n) (z : ℕ → ℕ) (hz : ∀ j, z j ≤ 1)
    (hkl : k ≤ l) :
    (∑ j ∈ Finset.Ioc k l, (z j : ℝ))
      = (ArwHyper.countIn (dom n) (ArwHyper.seg ((k : ℤ) + 1) (l - k))
          (fun x => decide (z (((x : Site 1) 0).toNat) = 1)) : ℝ) := by
  classical
  have h1 : (∑ j ∈ Finset.Ioc k l, z j) = ((Finset.Ioc k l).filter fun j => z j = 1).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hz j
    split_ifs <;> omega
  have hmem : ∀ (a : ℤ) (m : ℕ) (x : Site 1), x ∈ ArwHyper.seg a m ↔ a ≤ x 0 ∧ x 0 < a + m := by
    intro a m x
    unfold ArwHyper.seg
    rw [Finset.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact Finset.mem_Ico.1 hw
    · intro h
      exact ⟨x 0, Finset.mem_Ico.2 h, funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩
  have hsite : ∀ x : Site 1, (fun _ => x 0) = x :=
    fun x => funext fun i => by rw [Subsingleton.elim i 0]
  rw [← Nat.cast_sum, h1]
  congr 1
  unfold ArwHyper.countIn
  symm
  refine Finset.card_bij (fun v _ => ((v : Site 1) 0).toNat) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, hmem] at hv
    refine Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ?_, hv.2⟩
    omega
  · intro v hv w hw h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem] at hv hw
    have h0 : (v : Site 1) 0 = (w : Site 1) 0 := by omega
    exact Subtype.ext (by rw [← hsite (v : Site 1), ← hsite (w : Site 1), h0])
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_Ioc] at hj
    have hd : (fun _ => (j : ℤ) : Site 1) ∈ dom n := by
      unfold dom
      rw [hmem]
      omega
    refine ⟨⟨_, hd⟩, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, hmem,
      Int.toNat_natCast]
    exact ⟨by omega, hj.2⟩

/-- A state with values in `{0, 1}` whose patterns have the stationary weights has the law
`firstLaw`. -/
private lemma map_state_eq_firstLaw {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (lam : ℝ)
    (n : ℕ) (z : ℕ → Ω → ℕ) (hz : ∀ j, Measurable (z j)) (h01 : ∀ᵐ ω ∂P, ∀ j, z j ω ≤ 1)
    (hlaw : ∀ y : dom n → Bool,
      P {ω | ∀ x : dom n, z (((x : Site 1) 0).toNat) ω = if y x then 1 else 0}
        = ENNReal.ofReal (wired 1 lam (dom n) y)) :
    Measurable (fun ω (x : dom n) => decide (z (((x : Site 1) 0).toNat) ω = 1)) ∧
      P.map (fun ω (x : dom n) => decide (z (((x : Site 1) 0).toNat) ω = 1)) = firstLaw lam n := by
  classical
  have hY : Measurable fun ω (x : dom n) => decide (z (((x : Site 1) 0).toNat) ω = 1) :=
    Measurable.of_eval fun x =>
      (Measurable.of_discrete (f := fun a : ℕ => decide (a = 1))).comp (hz _)
  refine ⟨hY, Measure.ext_of_singleton fun y => ?_⟩
  have hR : firstLaw lam n {y} = ENNReal.ofReal (wired 1 lam (dom n) y) := by
    rw [firstLaw, Measure.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single y]
    · simp
    · intro w _ hw
      simp [hw]
    · exact fun h => (h (Finset.mem_univ y)).elim
  rw [Measure.map_apply hY (measurableSet_singleton y), hR, ← hlaw y]
  refine measure_congr (Filter.eventuallyEqSet_iff.2 (h01.mono fun ω hω => ?_))
  show (fun x : dom n => decide (z (((x : Site 1) 0).toNat) ω = 1)) = y ↔
    ∀ x : dom n, z (((x : Site 1) 0).toNat) ω = if y x then 1 else 0
  rw [funext_iff]
  refine forall_congr' fun x => ?_
  have := hω (((x : Site 1) 0).toNat)
  cases y x
  · simp
    omega
  · simp

theorem LpPiece_holds : LpPiece := by
  intro hH lam β hlam hE Φ hB hBal hLaw p hp
  have hβ : 0 < β := by
    obtain ⟨c, C, hβ, -⟩ := hE
    exact hβ
  obtain ⟨C₀, hC₀⟩ := hH lam β hlam hE p hp
  set C : ℝ := 4 * max C₀ 0 with hCdef
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (le_max_right _ _)
  have hq : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  refine ⟨C, fun n => ?_⟩
  obtain ⟨-, hmeas, -, hae⟩ := hB n
  set q : ℝ≥0∞ := ENNReal.ofReal p with hqdef
  -- the remainder is a function of the two states, and vanishes at both ends
  have hR : ∀ i ≤ n + 1, Φ.R n i =ᵐ[Φ.P n]
      fun ω => ∑ j ∈ Finset.Icc 1 n, G n i j * ((Φ.xi n j ω : ℝ) - Φ.eta n j ω) := fun i hi =>
    (hBal n).mono fun ω h => h.2.1 i hi
  have hR0 : Φ.R n 0 =ᵐ[Φ.P n] 0 := by
    refine (hR 0 (Nat.zero_le _)).trans (Filter.Eventually.of_forall fun ω => ?_)
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [G]
  have hRn : Φ.R n (n + 1) =ᵐ[Φ.P n] 0 := by
    refine (hR (n + 1) le_rfl).trans (Filter.Eventually.of_forall fun ω => ?_)
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : (j : ℝ) ≤ (n : ℝ) + 1 := by
      have := (Finset.mem_Icc.1 hj).2
      exact_mod_cast le_trans this (Nat.le_succ n)
    have : G n (n + 1) j = 0 := by
      unfold G
      rw [Nat.cast_add_one, max_eq_left hj', sub_self, mul_zero, zero_div]
    rw [this, zero_mul]
  -- increments of the slopes
  have hinc : ∀ k l : ℕ, k < l → l ≤ n →
      eLpNorm (fun ω => Φ.D n l ω - Φ.D n k ω) q (Φ.P n)
        ≤ ENNReal.ofReal (C * ((l : ℝ) - k) ^ β) := by
    intro k l hkl hln
    set N : (dom n → Bool) → ℝ := fun y =>
      (ArwHyper.countIn (dom n) (ArwHyper.seg ((k : ℤ) + 1) (l - k)) y : ℝ) with hNdef
    set Z : (dom n → Bool) → ℝ := fun y => N y - ∫ z, N z ∂firstLaw lam n with hZdef
    have hZm : ∀ μ : Measure (dom n → Bool), AEStronglyMeasurable Z μ := fun μ =>
      (Measurable.of_discrete (f := Z)).aestronglyMeasurable
    have h01x : ∀ᵐ ω ∂Φ.P n, ∀ j, Φ.xi n j ω ≤ 1 :=
      hae.mono fun ω h j => (h.2.1 j).1
    have h01e : ∀ᵐ ω ∂Φ.P n, ∀ j, Φ.eta n j ω ≤ 1 :=
      hae.mono fun ω h j => (h.2.1 j).2
    obtain ⟨hYm, hYlaw⟩ := map_state_eq_firstLaw (Φ.P n) lam n (Φ.xi n)
      (fun j => (hmeas j).2.2.1) h01x (fun y => (hLaw n y).1)
    obtain ⟨hWm, hWlaw⟩ := map_state_eq_firstLaw (Φ.P n) lam n (Φ.eta n)
      (fun j => (hmeas j).2.2.2) h01e (fun y => (hLaw n y).2)
    set Y := fun ω (x : dom n) => decide (Φ.xi n (((x : Site 1) 0).toNat) ω = 1) with hYdef
    set W := fun ω (x : dom n) => decide (Φ.eta n (((x : Site 1) 0).toNat) ω = 1) with hWdef
    have hD : (fun ω => Φ.D n l ω - Φ.D n k ω)
        =ᵐ[Φ.P n] (-2 : ℝ) • (Z ∘ Y - Z ∘ W) := by
      filter_upwards [hBal n, hae] with ω h h'
      rw [h.2.2 k l hkl hln,
        sum_Ioc_eq_countIn hln (fun j => Φ.xi n j ω) (fun j => (h'.2.1 j).1) hkl.le,
        sum_Ioc_eq_countIn hln (fun j => Φ.eta n j ω) (fun j => (h'.2.1 j).2) hkl.le]
      simp only [Pi.smul_apply, Pi.sub_apply, Function.comp_apply, smul_eq_mul, hZdef, hNdef,
        hYdef, hWdef]
      ring
    have hZY : eLpNorm (Z ∘ Y) q (Φ.P n) = eLpNorm Z q (firstLaw lam n) := by
      rw [← hYlaw, eLpNorm_map_measure (hZm _) hYm.aemeasurable]
    have hZW : eLpNorm (Z ∘ W) q (Φ.P n) = eLpNorm Z q (firstLaw lam n) := by
      rw [← hWlaw, eLpNorm_map_measure (hZm _) hWm.aemeasurable]
    have hZb : eLpNorm Z q (firstLaw lam n)
        ≤ ENNReal.ofReal (max C₀ 0 * ((l : ℝ) - k) ^ β) := by
      refine (hC₀ n k l hkl hln).trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ?_ _)
      exact sub_nonneg.2 (by exact_mod_cast hkl.le)
    rw [eLpNorm_congr_ae hD, eLpNorm_const_smul]
    have h2 : ‖(-2 : ℝ)‖ₑ = 2 := by
      rw [enorm_neg, Real.enorm_of_nonneg zero_le_two, ENNReal.ofReal_ofNat]
    rw [h2]
    refine (mul_le_mul_right (eLpNorm_sub_le hq) _).trans ?_
    rw [hZY, hZW]
    refine (mul_le_mul_right (add_le_add hZb hZb) _).trans_eq ?_
    rw [← two_mul, ← mul_assoc, show (2 : ℝ≥0∞) * 2 = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), hCdef, mul_assoc]
  -- the slopes sum to zero, so each is an average of increments
  have hsum : ∀ᵐ ω ∂Φ.P n, ∑ l ∈ Finset.range (n + 1), Φ.D n l ω = 0 := by
    filter_upwards [hR0, hRn] with ω h0 h1
    rw [show (∑ l ∈ Finset.range (n + 1), Φ.D n l ω) = Φ.R n (n + 1) ω - Φ.R n 0 ω from
      Finset.sum_range_sub (fun i => Φ.R n i ω) (n + 1), h0, h1]
    simp
  have hslope : ∀ k ≤ n, eLpNorm (Φ.D n k) q (Φ.P n) ≤ ENNReal.ofReal (C * (n : ℝ) ^ β) := by
    intro k hk
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have havg : Φ.D n k =ᵐ[Φ.P n] ((n : ℝ) + 1)⁻¹ •
        ∑ l ∈ Finset.range (n + 1), fun ω => Φ.D n k ω - Φ.D n l ω := by
      filter_upwards [hsum] with ω h
      rw [Pi.smul_apply, Finset.sum_apply, Finset.sum_sub_distrib, h, sub_zero,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, smul_eq_mul, Nat.cast_add_one,
        inv_mul_cancel_left₀ hn1.ne']
    have hterm : ∀ l ∈ Finset.range (n + 1),
        eLpNorm (fun ω => Φ.D n k ω - Φ.D n l ω) q (Φ.P n)
          ≤ ENNReal.ofReal (C * (n : ℝ) ^ β) := by
      intro l hl
      have hln : l ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      have hmono : ∀ a b : ℕ, a < b → b ≤ n →
          ENNReal.ofReal (C * ((b : ℝ) - a) ^ β) ≤ ENNReal.ofReal (C * (n : ℝ) ^ β) := by
        intro a b hab hbn
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC)
        refine Real.rpow_le_rpow (sub_nonneg.2 (by exact_mod_cast hab.le)) ?_ hβ.le
        have h1 : (b : ℝ) ≤ n := by exact_mod_cast hbn
        have h2 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
        linarith
      rcases lt_trichotomy l k with h | h | h
      · exact (hinc l k h hk).trans (hmono l k h hk)
      · subst h
        simp
      · have hcomm : eLpNorm (fun ω => Φ.D n k ω - Φ.D n l ω) q (Φ.P n)
            = eLpNorm (fun ω => Φ.D n l ω - Φ.D n k ω) q (Φ.P n) :=
          eLpNorm_sub_comm (Φ.D n k) (Φ.D n l) q (Φ.P n)
        rw [hcomm]
        exact (hinc k l h hln).trans (hmono k l h hln)
    rw [eLpNorm_congr_ae havg, eLpNorm_const_smul,
      Real.enorm_of_nonneg (inv_nonneg.2 hn1.le)]
    refine (mul_le_mul_right ((eLpNorm_sum_le hq).trans (Finset.sum_le_sum hterm)) _).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast (n + 1), ← ENNReal.ofReal_mul (inv_nonneg.2 hn1.le),
      Nat.cast_add_one, inv_mul_cancel₀ hn1.ne', ENNReal.ofReal_one, one_mul]
  refine ⟨fun k l hkl hln => ?_, fun k hk => ?_, fun i hi => ?_⟩
  · exact ⟨(hinc k l hkl hln).trans_lt ENNReal.ofReal_lt_top, hinc k l hkl hln⟩
  · exact ⟨(hslope k hk).trans_lt ENNReal.ofReal_lt_top, hslope k hk⟩
  -- the remainder is a sum of slopes from either end
  obtain ⟨hi1, hin⟩ := Finset.mem_Icc.1 hi
  have hterms : ∀ t : Finset ℕ, (∀ k ∈ t, k ≤ n) →
      eLpNorm (∑ k ∈ t, Φ.D n k) q (Φ.P n)
        ≤ ENNReal.ofReal (C * (t.card : ℝ) * (n : ℝ) ^ β) := by
    intro t ht
    refine (eLpNorm_sum_le hq).trans ((Finset.sum_le_sum fun k hk => hslope k (ht k hk)).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast t.card,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    ring_nf
  have hleft : Φ.R n i =ᵐ[Φ.P n] ∑ k ∈ Finset.range i, Φ.D n k := by
    filter_upwards [hR0] with ω h0
    rw [Finset.sum_apply, show (∑ k ∈ Finset.range i, Φ.D n k ω) = Φ.R n i ω - Φ.R n 0 ω from
      Finset.sum_range_sub (fun j => Φ.R n j ω) i, h0]
    simp
  have hright : Φ.R n i =ᵐ[Φ.P n] -∑ k ∈ Finset.Ico i (n + 1), Φ.D n k := by
    filter_upwards [hRn] with ω h1
    rw [Pi.neg_apply, Finset.sum_apply,
      show (∑ k ∈ Finset.Ico i (n + 1), Φ.D n k ω) = Φ.R n (n + 1) ω - Φ.R n i ω from
        Finset.sum_Ico_sub (fun j => Φ.R n j ω) (le_trans hin (Nat.le_succ n)), h1]
    simp
  have hbound : eLpNorm (Φ.R n i) q (Φ.P n) ≤ ENNReal.ofReal (C * s n i * (n : ℝ) ^ β) := by
    have hcast : (((n + 1 - i : ℕ)) : ℝ) = (n : ℝ) + 1 - i := by
      rw [Nat.cast_sub (le_trans hin (Nat.le_succ n)), Nat.cast_add_one]
    unfold s
    rcases le_total (i : ℝ) ((n : ℝ) + 1 - i) with h | h
    · rw [min_eq_left h, eLpNorm_congr_ae hleft]
      have := hterms (Finset.range i) fun k hk => by
        have := Finset.mem_range.1 hk
        omega
      rwa [Finset.card_range] at this
    · rw [min_eq_right h, eLpNorm_congr_ae hright, eLpNorm_neg]
      have := hterms (Finset.Ico i (n + 1)) fun k hk => by
        have := Finset.mem_Ico.1 hk
        omega
      rwa [Nat.card_Ico, hcast] at this
  exact ⟨hbound.trans_lt ENNReal.ofReal_lt_top, hbound⟩

end ArwInterface
