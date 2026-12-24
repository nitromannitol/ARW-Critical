/-
`SolveStmt`: the Poisson equation with the reward of the states as right-hand side. The solutions
for the indicators of the states, after `r = s + zτ`, are combined with the polynomials which give
the reward of each state.
-/
import HighDimSeeded.Lower.Cuts.Local
import HighDimSeeded.Lower.Proofs.Shared.EvBound

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

/-- A polynomial in `(r, p, τ)` read as one in `(z, p, τ)` through `r = a + zτ`. -/
private noncomputable def shiftR (a : ℝ) (P : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.aeval ![MvPolynomial.C a + MvPolynomial.X 0 * MvPolynomial.X 2,
    MvPolynomial.X 1, MvPolynomial.X 2] P

private lemma ev_shiftR (a z p τ : ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    ev (shiftR a P) z p τ = ev P (a + z * τ) p τ := by
  unfold ev shiftR
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hP]
    congr 1
    fin_cases n <;> simp

/-- A function which does not vanish at `τ = 0` on the box and is Lipschitz in `τ` there stays
away from `0` near `τ = 0`. The function is abstract so that nothing unfolds it. -/
private lemma away (g : ℝ → ℝ → ℝ → ℝ) (L : ℝ)
    (hc : Continuous fun x : ℝ × ℝ => |g x.1 x.2 0|)
    (hlip : ∀ z p τ : ℝ, |z| ≤ 2 → p ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ τ → τ ≤ 1 →
      |g z p 0 - g z p τ| ≤ L * τ)
    (h : ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Icc (0 : ℝ) 1 → g z p 0 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d in atTop, ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Icc (0 : ℝ) 1 →
      c ≤ |g z p (tauOf d)| := by
  obtain ⟨x, hx, hmin⟩ := ((isCompact_Icc (a := (-2 : ℝ)) (b := 2)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_isMinOn
    ⟨(0, 0), ⟨by norm_num, by norm_num⟩, ⟨le_rfl, zero_le_one⟩⟩ hc.continuousOn
  have hm : 0 < |g x.1 x.2 0| := abs_pos.2 (h x.1 x.2 (abs_le.2 hx.1) hx.2)
  refine ⟨|g x.1 x.2 0| / 2, half_pos hm, ?_⟩
  filter_upwards [EvBound.tau_small 1 one_pos, EvBound.tau_small L (half_pos hm)]
    with d h1 h2 z p hz hp
  have hτ : 0 ≤ tauOf d := by unfold tauOf; positivity
  have h4 := hlip z p (tauOf d) hz hp hτ (by rwa [one_mul] at h1)
  have h5 : |g x.1 x.2 0| ≤ |g z p 0| :=
    isMinOn_iff.1 hmin (z, p) ⟨abs_le.1 hz, hp⟩
  have h6 := abs_sub_abs_le_abs_sub (g z p 0) (g z p (tauOf d))
  linarith only [h2, h4, h5, h6]

private lemma ev_away (Δ : MvPolynomial (Fin 3) ℝ)
    (h : ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Icc (0 : ℝ) 1 → ev Δ z p 0 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d in atTop, ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Icc (0 : ℝ) 1 →
      c ≤ |ev Δ z p (tauOf d)| := by
  obtain ⟨_, L, _, _, hlip⟩ := EvBound.ev_lip Δ
  refine away (ev Δ) L ?_ (fun z p τ hz hp hτ0 hτ1 => ?_) h
  · have : Continuous fun x : ℝ × ℝ => MvPolynomial.eval ![x.1, x.2, 0] Δ := by
      refine (MvPolynomial.continuous_eval Δ).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
      · exact continuous_const
    exact this.abs
  · have hz3 : |z| ≤ 3 := hz.trans (by norm_num)
    have hp3 : |p| ≤ 3 := abs_le.2 ⟨by linarith only [hp.1], by linarith only [hp.2]⟩
    have h0 : |(0 : ℝ)| ≤ 3 := by norm_num
    have hτ3 : |τ| ≤ 3 := by
      rw [abs_of_nonneg hτ0]
      exact hτ1.trans (by norm_num)
    have h4 := (hlip z p 0 z p τ hz3 hp3 h0 hz3 hp3 hτ3).2
    rwa [sub_self, sub_self, abs_zero, zero_add, zero_add, zero_sub, abs_neg,
      abs_of_nonneg hτ0] at h4

theorem SolveStmt_holds : SolveStmt := by
  intro hPois hCnt lam hlam H L L₀ Ps hH hker
  classical
  obtain ⟨hpoly, hbound⟩ := hCnt lam hlam H L L₀ Ps hker
  choose F d₁ hF using fun s : State H => hpoly s.1
  choose Na Δs NV hΔ0 hsol using fun s : State H =>
    hPois lam hlam H hH (fun t => if t = s then 1 else 0)
  set a := sOf lam with ha
  have ha01 : 0 ≤ a ∧ a ≤ 1 := by
    rw [ha]
    unfold sOf
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have hne : ∀ s, ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Icc (0 : ℝ) 1 →
      ev (shiftR a (Δs s)) z p 0 ≠ 0 := by
    intro s z p _ hp
    rw [ev_shiftR, mul_zero, add_zero]
    exact hΔ0 s p hp
  set Δ := ∏ s, shiftR a (Δs s) with hΔ
  set N := ∑ s, F s * shiftR a (Na s) * ∏ u ∈ Finset.univ.erase s, shiftR a (Δs u) with hN
  have hevΔ : ∀ z p τ : ℝ, ev Δ z p τ = ∏ s, ev (Δs s) (a + z * τ) p τ := by
    intro z p τ
    simp only [← ev_shiftR]
    simp only [hΔ, ev, map_prod]
  have hevN : ∀ z p τ : ℝ, ev N z p τ = ∑ s, ev (F s) z p τ * ev (Na s) (a + z * τ) p τ *
      ∏ u ∈ Finset.univ.erase s, ev (Δs u) (a + z * τ) p τ := by
    intro z p τ
    simp only [← ev_shiftR]
    simp only [hN, ev, map_sum, map_mul, map_prod]
  refine ⟨N, Δ, fun z p hz hp => ?_, fun p₀ hp₀ => ?_⟩
  · rw [hevΔ]
    refine Finset.prod_ne_zero_iff.2 fun s _ => ?_
    rw [← ev_shiftR]
    exact hne s z p hz hp
  obtain ⟨C₀, d₂, hC₀⟩ := hbound p₀ hp₀
  choose c hc hev using fun s => ev_away _ (hne s)
  choose B Lip hB _ hlip using fun x : State H × State H => EvBound.ev_lip (NV x.1 x.2)
  set K : ℝ := ∑ t : State H, ∑ s : State H, B (s, t) / c s with hK
  have hK0 : 0 ≤ K :=
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun s _ => div_nonneg (hB _) (hc s).le
  obtain ⟨d₃, h₃⟩ := eventually_atTop.1
    ((eventually_all.2 hev).and (EvBound.tau_small 1 one_pos))
  refine ⟨max C₀ 0 * K, mul_nonneg (le_max_right _ _) hK0,
    max (max (Finset.univ.sup d₁) d₂) d₃, fun d hd => ?_⟩
  choose n₁ hn₁ using fun s : State H =>
    hF s d ((Finset.le_sup (f := d₁) (Finset.mem_univ s)).trans (by omega))
  obtain ⟨n₂, hn₂⟩ := hC₀ d (by omega)
  obtain ⟨hlow, hτ1⟩ := h₃ d (by omega)
  refine ⟨max (Finset.univ.sup n₁) n₂, fun n hn z p hz hp => ?_⟩
  intro τ r
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp₀.le.trans hp.1, hp.2.le⟩
  have hτ0 : 0 ≤ τ := by simp only [τ, tauOf]; positivity
  have hτ : τ ≤ 1 := by simpa using hτ1
  have hr : r = a + z * τ := rfl
  have hΔr : ∀ s, c s ≤ |ev (Δs s) r p τ| := by
    intro s
    rw [hr, ← ev_shiftR]
    exact hlow s z p hz hp01
  have hΔne : ∀ s, ev (Δs s) r p τ ≠ 0 := fun s =>
    abs_pos.1 ((hc s).trans_le (hΔr s))
  set f : State H → ℝ := fun s => ev (F s) z p τ with hf
  set W : State H → State H → ℝ := fun s t => ev (NV s t) r p τ / ev (Δs s) r p τ with hW
  have hfR : ∀ s : State H, f s = fR d n H L Ps (bCoef lam p z * τ ^ 3) r p τ s.1 := fun s =>
    (hn₁ s n (((Finset.le_sup (f := n₁) (Finset.mem_univ s)).trans (le_max_left _ _)).trans hn)
      z p).symm
  have hfb : ∀ s : State H, |f s| ≤ max C₀ 0 * τ ^ 3 := by
    intro s
    rw [hfR s]
    exact (hn₂ n ((le_max_right _ _).trans hn) z p hz hp s.1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hτ0 3))
  have hratio : ev N z p τ / ev Δ z p τ = ∑ s, f s * (ev (Na s) r p τ / ev (Δs s) r p τ) := by
    rw [hevN, hevΔ, ← hr, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun u => ev (Δs u) r p τ) (Finset.mem_univ s),
      mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.2 fun u _ => hΔne u), mul_div_assoc]
  set V : State H → ℝ := fun t => ∑ s, f s * W s t with hV
  have hlin : ∀ w : State H → ℝ, w ⬝ᵥ V = ∑ s, f s * (w ⬝ᵥ W s) := by
    intro w
    simp only [dotProduct, hV, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  refine ⟨V, fun t => ?_, ?_, fun t => ?_⟩
  · have hM : (matAt lam H r p τ).mulVec V t
        = ∑ s, f s * (matAt lam H r p τ).mulVec (W s) t := hlin _
    have heq : ∀ s, W s t - (matAt lam H r p τ).mulVec (W s) t
        + ev (Na s) r p τ / ev (Δs s) r p τ * stateFirst t = if t = s then 1 else 0 := by
      intro s
      refine ((hsol s r p τ (hΔne s)).1 t).trans ?_
      split_ifs <;> simp [ev]
    rw [hM, hratio, ← hfR t, Finset.sum_mul]
    simp only [hV]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    calc _ = ∑ s, f s * (if t = s then 1 else 0) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← heq s]
          ring
      _ = f t := by simp
  · rw [hlin]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [(hsol s r p τ (hΔne s)).2, mul_zero]
  · have hr3 : |r| ≤ 3 := by
      rw [hr]
      have h1 : |z * τ| ≤ 2 * 1 := by
        rw [abs_mul, abs_of_nonneg hτ0]
        exact mul_le_mul hz hτ hτ0 (by norm_num)
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg ha01.1]
      linarith [ha01.2]
    have hp3 : |p| ≤ 3 := abs_le.2 ⟨by linarith [hp01.1], by linarith [hp01.2]⟩
    have hτ3 : |τ| ≤ 3 := by rw [abs_of_nonneg hτ0]; linarith
    have hWb : ∀ s, |W s t| ≤ B (s, t) / c s := by
      intro s
      simp only [hW, abs_div]
      exact div_le_div₀ (hB _) (hlip (s, t) r p τ r p τ hr3 hp3 hτ3 hr3 hp3 hτ3).1 (hc s)
        (hΔr s)
    have htK : ∑ s, B (s, t) / c s ≤ K :=
      Finset.single_le_sum (f := fun t => ∑ s, B (s, t) / c s)
        (fun _ _ => Finset.sum_nonneg fun s _ => div_nonneg (hB _) (hc s).le) (Finset.mem_univ t)
    calc |V t| ≤ ∑ s, |f s * W s t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s, max C₀ 0 * τ ^ 3 * (B (s, t) / c s) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hfb s) (hWb s) (abs_nonneg _)
            (mul_nonneg (le_max_right _ _) (pow_nonneg hτ0 3))
      _ = max C₀ 0 * τ ^ 3 * ∑ s, B (s, t) / c s := by rw [Finset.mul_sum]
      _ ≤ max C₀ 0 * τ ^ 3 * K :=
          mul_le_mul_of_nonneg_left htK (mul_nonneg (le_max_right _ _) (pow_nonneg hτ0 3))
      _ = max C₀ 0 * K * τ ^ 3 := by ring

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.SolveStmt_holds
