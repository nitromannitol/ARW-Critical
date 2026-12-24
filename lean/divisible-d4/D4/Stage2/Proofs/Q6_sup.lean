/-
Q6_sup (l.1842-1857): `B_r(0) = S_r Y_N(0) - m` is bounded in `L⁴` for `j/2 ≤ r ≤ j`,
with `N = √j`.  Upper side: the maxima along the walk of the field (W07) and of the
pinned field (S12).  Lower side: the stopping rule of Q5 with horizon `j/4`.
-/
import D4.Stage2.Large
import D4.Pieces.Walk
import D4.Pieces.Scales
import D4.Proofs.Shared.SvalRec
import D4.Proofs.Shared.MaxMoment
import Sandpile.External.MaxDisplacementProved

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

private lemma Q6_sup_at_meas {Ω : Type*} [MeasurableSpace Ω] (g : Z4 → Ω → ℝ)
    (hg : ∀ y, Measurable (g y)) (i : ℕ) :
    Measurable fun p : (ℕ → Z4) × Ω => g (p.1 i) p.2 := by
  have h1 : Measurable fun q : Ω × Z4 => g q.2 q.1 :=
    measurable_from_prod_countable_left fun y => hg y
  exact h1.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))

private lemma Q6_sup_sval_meas {Ω : Type*} [MeasurableSpace Ω] (H : Ω → Z4 → ℝ)
    (hm : ∀ x, Measurable fun ω => H ω x) (r : ℕ) :
    ∀ x, Measurable fun ω => Sval (H ω) r x := by
  induction r with
  | zero => intro x; simpa only [shared_sval_zero] using hm x
  | succ n ih =>
      intro x
      simp only [shared_sval_succ]
      unfold LatticeProb.walkOp LatticeProb.nbrSum
      exact (hm x).max ((Finset.measurable_sum _ fun i _ => (ih _).add (ih _)).div_const _)

private lemma Q6_sup_three (a b c : ℝ) : (a + b + c) ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  have h1 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  calc (a + b + c) ^ 4 = ((a + b + c) ^ 2) ^ 2 := by ring
    _ ≤ (3 * (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ ≤ 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by
        nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2),
          sq_nonneg (a ^ 2 - c ^ 2)]

/-- At a fixed outcome: `S_r (f + g) (0) - m` against the two maxima of the walk and the
deficit at the time of a stopping rule. -/
private lemma Q6_sup_abs (f g : Z4 → ℝ) (r j : ℕ) (hr : r ≤ j) (m : ℝ) (σ : (ℕ → Z4) → ℕ)
    (hσ : Sandpile.IsWalkStopping σ) (hσr : ∀ X, σ X ≤ r) :
    ENNReal.ofReal ((Sval (fun y => f y + g y) r 0 - m) ^ 4) ≤
      ∫⁻ X, ENNReal.ofReal ((MaxMoment_mx j (fun y => max (f y - m) 0) X
        + max (m - f (X (σ X))) 0 + MaxMoment_mx j (fun y => |g y|) X) ^ 4)
        ∂(Sandpile.walkLaw 4 0) := by
  have := MaxMoment_walkProb 0
  set W : (ℕ → Z4) → ℝ := fun X => MaxMoment_mx j (fun y => max (f y - m) 0) X
    + max (m - f (X (σ X))) 0 + MaxMoment_mx j (fun y => |g y|) X with hW
  have hM0 : ∀ X, 0 ≤ MaxMoment_mx j (fun y => max (f y - m) 0) X := fun X =>
    le_trans (le_max_right _ _) (MaxMoment_le_mx (Nat.zero_le j) (fun y => max (f y - m) 0) X)
  have hG0 : ∀ X, 0 ≤ MaxMoment_mx j (fun y => |g y|) X := fun X =>
    le_trans (abs_nonneg _) (MaxMoment_le_mx (Nat.zero_le j) (fun y => |g y|) X)
  have hW0 : ∀ X, 0 ≤ W X := fun X =>
    add_nonneg (add_nonneg (hM0 X) (le_max_right _ _)) (hG0 X)
  have hstop : ∀ τ : (ℕ → Z4) → ℕ, Sandpile.IsWalkStopping τ → (∀ X, τ X ≤ r) →
      ∀ X Y : ℕ → Z4, (∀ i ≤ j, X i = Y i) → X (τ X) = Y (τ Y) := by
    intro τ hτ hτr X Y h
    have e : τ Y = τ X :=
      hτ (τ X) X Y (fun i hi => h i (hi.trans ((hτr X).trans hr))) rfl
    rw [e]
    exact h _ ((hτr X).trans hr)
  have hWdep : ∀ X Y : ℕ → Z4, (∀ i ≤ j, X i = Y i) → W X = W Y := by
    intro X Y h
    simp only [hW]
    rw [MaxMoment_mx_dep j _ h, MaxMoment_mx_dep j (fun y => |g y|) h, hstop σ hσ hσr X Y h]
  have hWi : Integrable W (Sandpile.walkLaw 4 0) := shared_integrable_walk j 0 W hWdep
  have hW4i : Integrable (fun X => W X ^ 4) (Sandpile.walkLaw 4 0) :=
    shared_integrable_walk j 0 _ fun X Y h => by rw [hWdep X Y h]
  have hHi : ∀ τ : (ℕ → Z4) → ℕ, Sandpile.IsWalkStopping τ → (∀ X, τ X ≤ r) →
      Integrable (fun X => f (X (τ X)) + g (X (τ X))) (Sandpile.walkLaw 4 0) :=
    fun τ hτ hτr => shared_integrable_walk j 0 _ fun X Y h => by rw [hstop τ hτ hτr X Y h]
  have hup : Sval (fun y => f y + g y) r 0 ≤ m + ∫ X, W X ∂(Sandpile.walkLaw 4 0) := by
    unfold Sval Sandpile.stoppingSup
    refine csSup_le ⟨_, σ, hσ, hσr, rfl⟩ ?_
    rintro a ⟨τ, hτ, hτr, rfl⟩
    have e : ∫ X, (m + W X) ∂(Sandpile.walkLaw 4 0) = m + ∫ X, W X ∂(Sandpile.walkLaw 4 0) := by
      rw [integral_add (integrable_const m) hWi, integral_const, probReal_univ, one_smul]
    rw [← e]
    refine integral_mono (hHi τ hτ hτr) ((integrable_const m).add hWi) fun X => ?_
    have hτj : τ X ≤ j := (hτr X).trans hr
    have h1 : max (f (X (τ X)) - m) 0 ≤ MaxMoment_mx j (fun y => max (f y - m) 0) X :=
      MaxMoment_le_mx hτj (fun y => max (f y - m) 0) X
    have h2 : |g (X (τ X))| ≤ MaxMoment_mx j (fun y => |g y|) X :=
      MaxMoment_le_mx hτj (fun y => |g y|) X
    have h3 : 0 ≤ max (m - f (X (σ X))) 0 := le_max_right _ _
    simp only [hW]
    linarith [le_max_left (f (X (τ X)) - m) 0, le_abs_self (g (X (τ X)))]
  have hlow : m - ∫ X, W X ∂(Sandpile.walkLaw 4 0) ≤ Sval (fun y => f y + g y) r 0 := by
    refine le_trans ?_ (shared_le_sval (fun y => f y + g y) r 0 σ hσ hσr)
    have e : ∫ X, (m - W X) ∂(Sandpile.walkLaw 4 0) = m - ∫ X, W X ∂(Sandpile.walkLaw 4 0) := by
      rw [integral_sub (integrable_const m) hWi, integral_const, probReal_univ, one_smul]
    rw [← e]
    refine integral_mono ((integrable_const m).sub hWi) (hHi σ hσ hσr) fun X => ?_
    have h2 : |g (X (σ X))| ≤ MaxMoment_mx j (fun y => |g y|) X :=
      MaxMoment_le_mx ((hσr X).trans hr) (fun y => |g y|) X
    simp only [hW]
    linarith [hM0 X, le_max_left (m - f (X (σ X))) 0, neg_abs_le (g (X (σ X)))]
  have habs : |Sval (fun y => f y + g y) r 0 - m| ≤ ∫ X, W X ∂(Sandpile.walkLaw 4 0) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have hJ : (∫ X, W X ∂(Sandpile.walkLaw 4 0)) ^ 4 ≤ ∫ X, W X ^ 4 ∂(Sandpile.walkLaw 4 0) :=
    (convexOn_pow 4).map_integral_le (continuousOn_pow 4) isClosed_Ici
      (ae_of_all _ hW0) hWi hW4i
  rw [← ofReal_integral_eq_lintegral_ofReal hW4i
    (ae_of_all _ fun X => pow_nonneg (hW0 X) 4)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hJ)
  rw [← Even.pow_abs (⟨2, rfl⟩ : Even 4)]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 4

theorem Q6_sup_holds (h5 : Q5_fourth) (h7 : W07_walkmax) (h12 : S12_pinnedGrowthLattice) :
    Q6_sup := by
  intro χ hχ
  obtain ⟨C5, h5'⟩ := h5 χ hχ (1 / 4) (by norm_num)
  obtain ⟨Cw, cw, hcw, hw⟩ := h7 χ hχ 1 one_pos
  obtain ⟨Cp, hCp⟩ := h12 χ hχ
  obtain ⟨Cm, cm, hCm, hcm, hmax⟩ := Sandpile.External.maxDisplacement 4 (by norm_num)
  obtain ⟨KM, hKM0, hKM⟩ := MaxMoment_moment Cw cw hcw 4
  obtain ⟨KD, hKD0, hKD⟩ := MaxMoment_moment Cm cm hcm 8
  set KG : ℝ := max (Cp 8) 0 / 2 + 64 + 64 * KD with hKG
  have hKG0 : 0 ≤ KG := by
    have := le_max_right (Cp 8) 0
    positivity
  have hC0 : 0 ≤ 27 * (KM + max C5 0 + KG) := by
    have := le_max_right C5 0
    positivity
  refine ⟨27 * (KM + max C5 0 + KG), ?_⟩
  have hs : Tendsto (fun j : ℕ => Real.sqrt j) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually h5', hs.eventually hw, eventually_ge_atTop 1] with j h5j hwj hj1
  intro Ω _ P _ h Fl hI r hr1 hr2
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Real.sqrt j := ⟨_, rfl⟩
  rw [← hN] at h5j hwj hI ⊢
  have hN2 : N ^ 2 = (j : ℝ) := by rw [hN]; exact Real.sq_sqrt (Nat.cast_nonneg j)
  have hN1 : 1 ≤ N := by
    have h1 := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj1)
    rwa [Real.sqrt_one, ← hN] at h1
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN1
  have hJ : ⌊(1 : ℝ) * N ^ 2⌋₊ = j := by rw [one_mul, hN2, Nat.floor_natCast]
  have hQ : ⌊(1 / 4 : ℝ) * N ^ 2⌋₊ ≤ r := by
    have e : ⌊(1 / 4 : ℝ) * N ^ 2⌋₊ = j / 4 := by
      rw [hN2, one_div_mul_eq_div]
      exact_mod_cast Nat.floor_div_eq_div (K := ℝ) j 4
    omega
  obtain ⟨σ, hσm, hσs, hσb, hσi⟩ := h5j Ω P h Fl hI 0
  have hwB := fun B hB => (hwj Ω P h Fl hI 0 B hB).2
  have := MaxMoment_walkProb 0
  have hjp : IsProbabilityMeasure (jointLaw (0 : Z4) P) := by
    unfold jointLaw
    infer_instance
  set n := Vsc χ N with hn
  set m := mlat n with hm
  set M : (ℕ → Z4) × Ω → ℝ := fun p =>
    MaxMoment_mx j (fun y => max (h n y p.2 - m) 0) p.1 with hM
  set G : (ℕ → Z4) × Ω → ℝ := fun p => MaxMoment_mx j (fun y => |Fl y p.2|) p.1 with hG
  set D : (ℕ → Z4) × Ω → ℝ := fun p => max (m - h n (p.1 (σ p.2 p.1)) p.2) 0 with hD
  have hMm : Measurable M := MaxMoment_mx_meas2 j (fun y ω => max (h n y ω - m) 0)
    (fun y => ((hI.measurable_h _ y).sub_const _).max measurable_const)
  have hGm : Measurable G := MaxMoment_mx_meas2 j (fun y ω => |Fl y ω|)
    (fun y => (hI.measurable_F y).abs)
  have hDm : Measurable D := by
    have h1 : Measurable fun q : ((ℕ → Z4) × Ω) × ℕ => h n (q.1.1 q.2) q.1.2 :=
      measurable_from_prod_countable_left fun i =>
        Q6_sup_at_meas (fun y ω => h n y ω) (fun y => hI.measurable_h n y) i
    have h2 : Measurable fun p : (ℕ → Z4) × Ω => σ p.2 p.1 := hσm.comp measurable_swap
    exact ((h1.comp (measurable_id.prodMk h2)).const_sub m).max measurable_const
  -- the maximum of the field
  have hM4 : ∫⁻ p, ENNReal.ofReal (M p ^ 4) ∂(jointLaw (0 : Z4) P) ≤ ENNReal.ofReal KM := by
    refine hKM _ (jointLaw (0 : Z4) P) M (fun p => le_trans (le_max_right _ _)
      (MaxMoment_le_mx (Nat.zero_le j) (fun y => max (h n y p.2 - m) 0) p.1))
      (fun B hB => ?_) hMm
    refine (measure_mono fun p hp => ?_).trans (hwB B hB)
    obtain ⟨i, hi, h1⟩ := MaxMoment_lt_mx (show B < M p from hp)
    rcases lt_max_iff.1 h1 with h2 | h2
    · exact ⟨i, hi.trans_eq hJ.symm, h2⟩
    · exact absurd h2 (not_lt.2 (le_trans zero_le_one hB))
  -- the deficit at the stopping time
  have hD4 : ∫⁻ p, ENNReal.ofReal (D p ^ 4) ∂(jointLaw (0 : Z4) P)
      ≤ ENNReal.ofReal (max C5 0) :=
    hσi.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  -- the maximum of the pinned field
  set E : (ℕ → Z4) → ℝ := fun X =>
    MaxMoment_mx j (fun y => Sandpile.External.latticeDist y 0) X / N with hE
  have hEm : Measurable E := (MaxMoment_mx_meas j _).div_const N
  have hE0 : ∀ X, 0 ≤ E X := fun X => div_nonneg (le_trans (Real.sqrt_nonneg _)
    (MaxMoment_le_mx (Nat.zero_le j) (fun y => Sandpile.External.latticeDist y 0) X)) hN0.le
  have hE8 : ∫⁻ X, ENNReal.ofReal (E X ^ 8) ∂(Sandpile.walkLaw 4 (0 : Z4))
      ≤ ENNReal.ofReal KD := by
    refine hKD _ (Sandpile.walkLaw 4 0) E hE0 (fun B hB => ?_) hEm
    have hR : 1 ≤ B * N := one_le_mul_of_one_le_of_one_le hB hN1
    have hsub : {X : ℕ → Z4 | B < E X} ⊆
        {X | ∃ k ≤ j, B * N ≤ Sandpile.External.latticeDist (X k) 0} := by
      intro X hX
      have h1 : B * N < MaxMoment_mx j (fun y => Sandpile.External.latticeDist y 0) X :=
        (lt_div_iff₀ hN0).1 hX
      obtain ⟨i, hi, h2⟩ := MaxMoment_lt_mx h1
      exact ⟨i, hi, h2.le⟩
    refine (measure_mono hsub).trans
      ((hmax j (B * N) hj1 hR 0).trans (ENNReal.ofReal_le_ofReal ?_))
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
    have e : -cm * (B * N) ^ 2 / (j : ℝ) = -cm * B ^ 2 := by
      rw [mul_pow, hN2]
      field_simp
    have hB2 : B ≤ B ^ 2 := by nlinarith
    rw [e]
    have h3 : Real.exp (-cm * B ^ 2) ≤ Real.exp (-cm * B) :=
      Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hB2 hcm.le])
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hG4 : ∫⁻ p, ENNReal.ofReal (G p ^ 4) ∂(jointLaw (0 : Z4) P) ≤ ENNReal.ofReal KG := by
    obtain ⟨CN, hCN, hCNp⟩ := hCp N hN1 Ω P h Fl hI
    have h8 := hCNp 8 (by norm_num)
    have h8i : Integrable (fun ω => |CN ω| ^ 8) P := by
      simpa only [Real.norm_eq_abs] using h8.1.integrable_norm_pow (by norm_num)
    have hfi : Integrable (fun ω => |CN ω| ^ 8 / 2 + (64 + 64 * KD)) P :=
      (h8i.div_const 2).add (integrable_const _)
    unfold jointLaw
    rw [lintegral_prod_symm (fun p => ENNReal.ofReal (G p ^ 4))
      (hGm.pow_const 4).ennreal_ofReal.aemeasurable]
    have hin : ∀ᵐ ω ∂P, ∫⁻ X, ENNReal.ofReal (G (X, ω) ^ 4) ∂(Sandpile.walkLaw 4 (0 : Z4))
        ≤ ENNReal.ofReal (|CN ω| ^ 8 / 2 + (64 + 64 * KD)) := by
      filter_upwards [hCN] with ω hω
      have hpt : ∀ X, ENNReal.ofReal (G (X, ω) ^ 4) ≤
          ENNReal.ofReal (|CN ω| ^ 8 / 2 + 64) + ENNReal.ofReal 64 * ENNReal.ofReal (E X ^ 8) := by
        intro X
        have hlog0 : 0 ≤ Real.log (2 + E X) := Real.log_nonneg (by linarith [hE0 X])
        have h1 : G (X, ω) ≤ |CN ω| * Real.log (2 + E X) := by
          refine MaxMoment_mx_le fun i hi => (hω (X i)).trans ?_
          have hdist : Sandpile.External.latticeDist (X i) 0 = ‖toE (X i)‖ := by
            unfold Sandpile.External.latticeDist
            rw [EuclideanSpace.norm_eq]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [toE]
          have h2 : ‖toE (X i)‖ / N ≤ E X := by
            rw [← hdist]
            exact div_le_div_of_nonneg_right
              (MaxMoment_le_mx hi (fun y => Sandpile.External.latticeDist y 0) X) hN0.le
          have h3 : 0 ≤ ‖toE (X i)‖ / N := div_nonneg (norm_nonneg _) hN0.le
          exact mul_le_mul (le_abs_self _)
            (Real.log_le_log (by linarith) (by linarith))
            (Real.log_nonneg (by linarith)) (abs_nonneg _)
        have hG0 : 0 ≤ G (X, ω) :=
          le_trans (abs_nonneg _) (MaxMoment_le_mx (Nat.zero_le j) (fun y => |Fl y ω|) X)
        have h4 : Real.log (2 + E X) ≤ 1 + E X := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + E X by linarith [hE0 X])
          linarith
        have h5 : Real.log (2 + E X) ^ 8 ≤ 128 * (1 + E X ^ 8) := by
          have h6 := add_pow_le (zero_le_one' ℝ) (hE0 X) 8
          rw [one_pow] at h6
          norm_num at h6
          exact (pow_le_pow_left₀ hlog0 h4 8).trans h6
        have h7 : G (X, ω) ^ 4 ≤ (|CN ω| ^ 8 / 2 + 64) + 64 * E X ^ 8 := by
          have h9 := pow_le_pow_left₀ hG0 h1 4
          rw [mul_pow] at h9
          have h10 := two_mul_le_add_sq (|CN ω| ^ 4) (Real.log (2 + E X) ^ 4)
          have e1 : (|CN ω| ^ 4) ^ 2 = |CN ω| ^ 8 := by ring
          have e2 : (Real.log (2 + E X) ^ 4) ^ 2 = Real.log (2 + E X) ^ 8 := by ring
          rw [e1, e2] at h10
          linarith
        have h11 : (0 : ℝ) ≤ E X ^ 8 := pow_nonneg (hE0 X) 8
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        exact ENNReal.ofReal_le_ofReal h7
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ (hEm.pow_const 8).ennreal_ofReal]
      refine (add_le_add le_rfl (mul_le_mul' le_rfl hE8)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
        (by positivity), add_assoc]
    refine (lintegral_mono_ae hin).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun ω => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_add (h8i.div_const 2) (integrable_const _), integral_div, integral_const,
      probReal_univ, one_smul, hKG]
    have := h8.2.trans (le_max_left (Cp 8) 0)
    linarith
  intro B
  have hB : B = fun ω => Sval (fun y => h n y ω + Fl y ω) r 0 - m := rfl
  have hBm : Measurable B := by
    rw [hB]
    exact (Q6_sup_sval_meas (fun ω y => h n y ω + Fl y ω)
      (fun y => (hI.measurable_h _ y).add (hI.measurable_F y)) r 0).sub_const _
  have hWm : Measurable fun p => ENNReal.ofReal ((M p + D p + G p) ^ 4) :=
    (((hMm.add hDm).add hGm).pow_const 4).ennreal_ofReal
  have hlt : ∫⁻ ω, ENNReal.ofReal (B ω ^ 4) ∂P
      ≤ ENNReal.ofReal (27 * (KM + max C5 0 + KG)) := by
    have h1 : ∫⁻ ω, ENNReal.ofReal (B ω ^ 4) ∂P
        ≤ ∫⁻ p, ENNReal.ofReal ((M p + D p + G p) ^ 4) ∂(jointLaw (0 : Z4) P) := by
      unfold jointLaw
      rw [lintegral_prod_symm _ hWm.aemeasurable]
      exact lintegral_mono fun ω =>
        Q6_sup_abs (fun y => h n y ω) (fun y => Fl y ω) r j hr2 m (σ ω) (hσs ω)
          (fun X => (hσb ω X).trans hQ)
    have h2 : ∀ p, ENNReal.ofReal ((M p + D p + G p) ^ 4) ≤ ENNReal.ofReal 27 *
        (ENNReal.ofReal (M p ^ 4) + ENNReal.ofReal (D p ^ 4) + ENNReal.ofReal (G p ^ 4)) := by
      intro p
      have a1 : (0 : ℝ) ≤ M p ^ 4 := Even.pow_nonneg ⟨2, rfl⟩ _
      have a2 : (0 : ℝ) ≤ D p ^ 4 := Even.pow_nonneg ⟨2, rfl⟩ _
      have a3 : (0 : ℝ) ≤ G p ^ 4 := Even.pow_nonneg ⟨2, rfl⟩ _
      rw [← ENNReal.ofReal_add a1 a2, ← ENNReal.ofReal_add (add_nonneg a1 a2) a3,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (Q6_sup_three _ _ _)
    have m1 : Measurable fun p => ENNReal.ofReal (M p ^ 4) := (hMm.pow_const 4).ennreal_ofReal
    have m2 : Measurable fun p => ENNReal.ofReal (D p ^ 4) := (hDm.pow_const 4).ennreal_ofReal
    have m3 : Measurable fun p => ENNReal.ofReal (G p ^ 4) := (hGm.pow_const 4).ennreal_ofReal
    refine h1.trans ((lintegral_mono h2).trans ?_)
    rw [lintegral_const_mul _ (show Measurable (fun p => ENNReal.ofReal (M p ^ 4)
        + ENNReal.ofReal (D p ^ 4) + ENNReal.ofReal (G p ^ 4)) from (m1.add m2).add m3),
      lintegral_add_right _ m3, lintegral_add_right _ m2]
    refine (mul_le_mul' le_rfl (add_le_add (add_le_add hM4 hD4) hG4)).trans_eq ?_
    have := le_max_right C5 0
    rw [← ENNReal.ofReal_add hKM0 this, ← ENNReal.ofReal_add (add_nonneg hKM0 this) hKG0,
      ← ENNReal.ofReal_mul (by norm_num)]
  have h4 : ∀ ω, 0 ≤ B ω ^ 4 := fun ω => Even.pow_nonneg ⟨2, rfl⟩ _
  have hInt : Integrable (fun ω => B ω ^ 4) P :=
    ⟨(hBm.pow_const 4).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ h4)).2 (hlt.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨?_, ?_⟩
  · refine (integrable_norm_rpow_iff hBm.aestronglyMeasurable (p := 4) (by norm_num)
      (by norm_num)).1 (hInt.congr (ae_of_all _ fun ω => ?_))
    show B ω ^ 4 = ‖B ω‖ ^ (4 : ℝ≥0∞).toReal
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs,
      show (OfNat.ofNat 4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Even.pow_abs (⟨2, rfl⟩ : Even 4)]
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h4) (hBm.pow_const 4).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hC0 hlt

end D4

#print axioms D4.Q6_sup_holds
