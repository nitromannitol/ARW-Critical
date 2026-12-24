/-
The expansion of `A_h` and of the column `V` (lines 126 to 129), from the bounds on the operator,
the rank identities and the linear system.

`ν` applied to `eq:aug` with `f = 0` and `c = 1` gives `1 = -a + ν (M V)`, and `ν (M V)` is `b` up
to `O(δ)`. Then `h` steps of the equation give `V = M ^ h V - a ∑_{k < h} M ^ k F`, where `M ^ h V`
is `W` up to `O(δ)` and `a` is `O(δ + |1 - b|)`; and `ν W = b ^ h + O(δ)`.
-/
import LongRange.Tree.RealOps

open MeasureTheory ArwMonotonicity

namespace ArwLongrange
namespace StageB

/-- The bounds on `b` and on the parameters near the real ones. -/
lemma nearPar_bounds {lam ρ : ℝ} {r p : ℂ} (hlam : 0 < lam) (hρ : ρ ≤ 1 / 64)
    (H : NearPar lam ρ r p) :
    sOf lam ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r‖ ≤ 2 ∧ ‖p‖ ≤ 2 ∧ 1 / 32 ≤ ‖bOf lam r p‖ ∧
      ‖bOf lam r p‖ ≤ 2 := by
  obtain ⟨hr, x, hx, hp⟩ := H
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
    unfold sOf
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have hsn : ‖(sOf lam : ℂ)‖ = sOf lam := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs.1]
  have hxn : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (by norm_num) hx.1)]
  have hr2 : ‖r‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub (sOf lam : ℂ) r
    rw [norm_sub_rev, hsn] at this
    linarith [hs.2]
  have hp1 : ‖p‖ ≤ 1 + ρ := by
    have := norm_le_norm_add_norm_sub (x : ℂ) p
    rw [norm_sub_rev, hxn] at this
    linarith [hx.2]
  have hp0 : 3 / 64 ≤ ‖p‖ := by
    have := norm_le_norm_add_norm_sub p (x : ℂ)
    rw [hxn] at this
    linarith [hx.1]
  have hur : (uOf lam : ℂ) + r - 1 = r - (sOf lam : ℂ) := by
    unfold uOf; push_cast; ring
  have hm1 : ‖(uOf lam : ℂ) + r‖ ≤ 1 + ρ := by
    have := norm_le_norm_add_norm_sub (1 : ℂ) ((uOf lam : ℂ) + r)
    rw [norm_sub_rev, hur, norm_one] at this
    linarith
  have hm0 : 63 / 64 ≤ ‖(uOf lam : ℂ) + r‖ := by
    have := norm_le_norm_add_norm_sub ((uOf lam : ℂ) + r) (1 : ℂ)
    rw [hur, norm_one] at this
    linarith
  have hb : ‖bOf lam r p‖ = ‖p‖ * ‖(uOf lam : ℂ) + r‖ := norm_mul _ _
  refine ⟨hs, hr2, by linarith, ?_, ?_⟩
  · rw [hb]
    have := mul_le_mul hp0 hm0 (by norm_num) (norm_nonneg p)
    linarith
  · rw [hb]
    have := mul_le_mul hp1 hm1 (norm_nonneg _) (by linarith [norm_nonneg p] : (0 : ℝ) ≤ 1 + ρ)
    have h2 : (1 + ρ) * (1 + ρ) ≤ (65 / 64) * (65 / 64) :=
      mul_le_mul (by linarith) (by linarith) (by linarith [norm_nonneg p])
        (by norm_num)
    linarith

/-- `b ^ h - 1` is at most a multiple of `b - 1`. -/
lemma norm_one_sub_pow_le {b : ℂ} (hb : ‖b‖ ≤ 2) (h : ℕ) :
    ‖1 - b ^ h‖ ≤ h * 2 ^ h * ‖1 - b‖ := by
  rw [← geom_sum_mul_neg b h, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range h, ‖b ^ k‖ ≤ ∑ _k ∈ Finset.range h, (2 : ℝ) ^ h := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) hb k).trans
          (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hk).le)
    _ = h * 2 ^ h := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **`eq:A`**, from the bounds on the operator, the rank identities and the linear system. -/
theorem expansionPiece_of (hOp : OperatorPiece) (hRank : RankPiece) (hSys : SystemPiece) :
    ExpansionPiece := by
  intro h hh lam hlam
  obtain ⟨CO, hCO, HO⟩ := hOp h hh
  obtain ⟨δ₁, ρ₁, CS, hδ₁, hρ₁, hCS, HS⟩ := hSys h hh lam hlam
  obtain ⟨δ₂, ρ₂, CR, hδ₂, hρ₂, hCR, HR⟩ := hRank h hh lam hlam
  set K : ℝ := h * (1 + CO) ^ h with hK
  set M1 : ℝ := 2 ^ h * 2 * (2 * 32 ^ h) with hM1
  have hK0 : 0 ≤ K := by positivity
  have hM10 : 0 ≤ M1 := by positivity
  set C : ℝ := CR * CS * (1 + K) + K + M1 * (CR + h * 2 ^ h) + 1 with hC
  have hC0 : 0 < C := by positivity
  have hsmall : (0 : ℝ) < (1 / 32) ^ h / (2 * CR) := by positivity
  refine ⟨min (min δ₁ δ₂) ((1 / 32) ^ h / (2 * CR)), min (min ρ₁ ρ₂) (1 / 64), C,
    lt_min (lt_min hδ₁ hδ₂) hsmall, lt_min (lt_min hρ₁ hρ₂) (by norm_num), hC0, ?_⟩
  intro G _ _ P δ hP hδ r p hnear
  have hδ0 : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
  have hδ₁' : δ ≤ δ₁ := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₂' : δ ≤ δ₂ := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδs : CR * δ ≤ (1 / 32) ^ h / 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * CR)).1 (hδ.trans (min_le_right _ _))
    linarith
  have mono : ∀ ρ', min (min ρ₁ ρ₂) (1 / 64) ≤ ρ' → NearPar lam ρ' r p := fun ρ' hρ' => by
    obtain ⟨hr, x, hx, hp⟩ := hnear
    exact ⟨hr.trans hρ', x, hx, hp.trans hρ'⟩
  have hn₁ := mono ρ₁ ((min_le_left _ _).trans (min_le_left _ _))
  have hn₂ := mono ρ₂ ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨hs, hr2, hp2, hb0, hb2⟩ := nearPar_bounds hlam (min_le_right _ _) hnear
  set s := sOf lam with hsdef
  set b := bOf lam r p with hbdef
  obtain ⟨hνF, -, HL⟩ := HO G P δ hP s hs r p hr2 hp2
  have HRk := HR G P δ hP hδ₂' r p hn₂
  obtain ⟨HRf, -, HRW⟩ := HRk
  -- the operator: bounds and linearity
  have hMb : ∀ (f : TState G h → ℂ) (B : ℝ), Bdd B f → Bdd (CO * B) (meanOp P s r p f) :=
    fun f B hf => (HL f f B hf hf).1
  have hMk : ∀ (f : TState G h → ℂ) (B : ℝ), Bdd B f → ∀ k,
      Bdd (CO ^ k * B) ((meanOp P s r p)^[k] f) := by
    intro f B hf k
    induction k with
    | zero => simpa using hf
    | succ k ih =>
        rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
        exact hMb _ _ ih
  have hlin : ∀ (f g : TState G h → ℂ) (B₁ B₂ : ℝ), Bdd B₁ f → Bdd B₂ g → ∀ c : ℂ,
      (∀ t, meanOp P s r p (fun x => c * f x + g x) t
        = c * meanOp P s r p f t + meanOp P s r p g t) ∧
      nu P s r p (fun x => c * f x + g x) = c * nu P s r p f + nu P s r p g := by
    intro f g B₁ B₂ hf hg c
    have H := (HL f g (max B₁ B₂) (fun t => (hf t).trans (le_max_left _ _))
      (fun t => (hg t).trans (le_max_right _ _))).2.2.2.2 c
    exact ⟨H.1, H.2.1⟩
  have hF : Bdd 1 (Ffun (G := G) (h := h) : TState G h → ℂ) := fun t => by
    unfold Ffun; split_ifs <;> simp
  -- every solution is bounded and satisfies the two estimates
  have hzero : Bdd (0 : ℝ) (fun _ : TState G h => (0 : ℂ)) := fun t => by simp
  obtain ⟨V₀, a₀, hsol₀, hV₀, ha₀, huniq⟩ := HS G P δ hP hδ₁' r p hn₁ (fun _ => 0) 1 0 hzero
  rw [zero_add, norm_one, mul_one] at hV₀ ha₀
  have key : ∀ (V : TState G h → ℂ) (a : ℂ), IsSol P s r p (fun _ => 0) 1 V a →
      ‖-a - (1 - b)‖ ≤ CR * CS * δ ∧
      ∀ t, ‖V t - Wfun t / nu P s r p (Wfun (G := G) (h := h))‖ ≤ C * (δ + ‖1 - b‖) := by
    intro V a hsol
    obtain ⟨hVeq, haeq⟩ := huniq V a hsol
    have hV : Bdd CS V := hVeq ▸ hV₀
    have ha : ‖a‖ ≤ CS := haeq ▸ ha₀
    have hMV := hMb V CS hV
    have heq : V = fun x => (-a) * Ffun x + meanOp P s r p V x := by
      funext x
      linear_combination hsol.2.1 x
    have hν : (1 : ℂ) = -a + nu P s r p (meanOp P s r p V) := by
      have H := (hlin Ffun (meanOp P s r p V) 1 (CO * CS) hF hMV (-a)).2
      rw [← heq, hsol.2.2, hνF, mul_one] at H
      exact H
    have h1 : ‖-a - (1 - b)‖ ≤ CR * CS * δ := by
      have H := (HRf V CS hV).2
      rw [hsol.2.2, mul_one] at H
      have e : -a - (1 - b) = -(nu P s r p (meanOp P s r p V) - b) := by
        linear_combination -hν
      rw [e, norm_neg]
      exact H.trans_eq (by ring)
    refine ⟨h1, fun t => ?_⟩
    -- `h` steps of the equation
    have hstep : ∀ k, (meanOp P s r p)^[k] V = fun x =>
        (-a) * (meanOp P s r p)^[k] Ffun x + (meanOp P s r p)^[k + 1] V x := by
      intro k
      induction k with
      | zero => simpa using heq
      | succ k ih =>
          funext x
          conv_lhs => rw [Function.iterate_succ_apply', ih]
          rw [(hlin _ _ _ _ (hMk Ffun 1 hF k) (hMk V CS hV (k + 1)) (-a)).1 x,
            ← Function.iterate_succ_apply' (meanOp P s r p) k,
            ← Function.iterate_succ_apply' (meanOp P s r p) (k + 1)]
    have hsum : ∀ n, V t = (-a) * (∑ k ∈ Finset.range n, (meanOp P s r p)^[k] Ffun t)
        + (meanOp P s r p)^[n] V t := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          have H := congrFun (hstep n) t
          rw [Finset.sum_range_succ]
          linear_combination ih + H
    have hS : ‖∑ k ∈ Finset.range h, (meanOp P s r p)^[k] (Ffun (G := G) (h := h)) t‖ ≤ K := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.range h, ‖(meanOp P s r p)^[k] (Ffun (G := G) (h := h)) t‖
          ≤ ∑ _k ∈ Finset.range h, (1 + CO) ^ h := by
            refine Finset.sum_le_sum fun k hk => ?_
            refine (hMk Ffun 1 hF k t).trans ?_
            rw [mul_one]
            exact (pow_le_pow_left₀ hCO.le (by linarith) k).trans
              (pow_le_pow_right₀ (by linarith) (Finset.mem_range.1 hk).le)
        _ = K := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have haa : ‖a‖ ≤ ‖1 - b‖ + CR * CS * δ := by
      have := norm_le_norm_add_norm_sub (1 - b) (-a)
      rw [norm_neg, norm_sub_rev (1 - b) (-a)] at this
      linarith
    have hpow := (HRf V CS hV).1 t
    rw [hsol.2.2, mul_one] at hpow
    have hVW : ‖V t - Wfun t‖ ≤ (‖1 - b‖ + CR * CS * δ) * K + CR * CS * δ := by
      have e : V t - Wfun t = (-a) * (∑ k ∈ Finset.range h, (meanOp P s r p)^[k] Ffun t)
          + ((meanOp P s r p)^[h] V t - Wfun t) := by
        linear_combination hsum h
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hpow.trans_eq (by ring)))
      rw [norm_mul, norm_neg]
      exact mul_le_mul haa hS (norm_nonneg _) (by positivity)
    -- `ν W` is near `b ^ h`, hence away from `0`, and near `1` when `b` is
    set w := nu P s r p (Wfun (G := G) (h := h)) with hw
    have hwlow : (1 / 32) ^ h / 2 ≤ ‖w‖ := by
      have h3 : (1 / 32 : ℝ) ^ h ≤ ‖b ^ h‖ := by
        rw [norm_pow]; exact pow_le_pow_left₀ (by norm_num) hb0 h
      have h4 := norm_le_norm_add_norm_sub w (b ^ h)
      linarith
    have hwpos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hwlow
    have hwne : w ≠ 0 := norm_pos_iff.1 hwpos
    have hw1 : ‖w - 1‖ ≤ CR * δ + h * 2 ^ h * ‖1 - b‖ := by
      have e : w - 1 = (w - b ^ h) + -(1 - b ^ h) := by ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add HRW ?_)
      rw [norm_neg]
      exact norm_one_sub_pow_le hb2 h
    have hWn : ‖(Wfun t : ℂ)‖ ≤ 2 ^ h * 2 := by
      unfold Wfun
      rw [Complex.norm_natCast]
      exact_mod_cast frontier_le_two_pow t
    have hWw : ‖Wfun t - Wfun t / w‖ ≤ M1 * (CR * δ + h * 2 ^ h * ‖1 - b‖) := by
      have e : (Wfun t : ℂ) - Wfun t / w = Wfun t * (w - 1) * w⁻¹ := by
        field_simp
      have hinv : ‖w‖⁻¹ ≤ 2 * 32 ^ h := by
        refine (inv_anti₀ (by positivity) hwlow).trans_eq ?_
        rw [one_div, inv_pow, inv_div, div_inv_eq_mul]
      rw [e, norm_mul, norm_mul, norm_inv]
      calc ‖(Wfun t : ℂ)‖ * ‖w - 1‖ * ‖w‖⁻¹
          ≤ 2 ^ h * 2 * (CR * δ + h * 2 ^ h * ‖1 - b‖) * (2 * 32 ^ h) := by
            refine mul_le_mul (mul_le_mul hWn hw1 (norm_nonneg _) (by positivity)) hinv
              (by positivity) (by positivity)
        _ = M1 * (CR * δ + h * 2 ^ h * ‖1 - b‖) := by rw [hM1]; ring
    have htot : ‖V t - Wfun t / w‖
        ≤ (‖1 - b‖ + CR * CS * δ) * K + CR * CS * δ
          + M1 * (CR * δ + h * 2 ^ h * ‖1 - b‖) := by
      have e : V t - Wfun t / w = (V t - Wfun t) + (Wfun t - Wfun t / w) := by ring
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add hVW hWw)
    refine htot.trans ?_
    have hx : 0 ≤ ‖1 - b‖ := norm_nonneg _
    have hhp : (0 : ℝ) ≤ h * 2 ^ h := by positivity
    have c1 : CR * CS * (1 + K) + M1 * CR ≤ C := by
      have : 0 ≤ M1 * (h * 2 ^ h) := by positivity
      rw [hC]; linarith
    have c2 : K + M1 * (h * 2 ^ h) ≤ C := by
      have h5 : 0 ≤ CR * CS * (1 + K) := by positivity
      have h6 : 0 ≤ M1 * CR := by positivity
      rw [hC]; linarith
    have d1 := mul_le_mul_of_nonneg_right c1 hδ0
    have d2 := mul_le_mul_of_nonneg_right c2 hx
    linarith
  have hex : ∃ Va : (TState G h → ℂ) × ℂ, IsSol P s r p (fun _ => 0) 1 Va.1 Va.2 :=
    ⟨(V₀, a₀), hsol₀⟩
  refine ⟨?_, fun V a hsol => (key V a hsol).2⟩
  have hA : branchA P s r p h = -hex.choose.2 := by
    unfold branchA; rw [dite_eq_left hex]
  rw [hA]
  refine (key _ _ hex.choose_spec).1.trans (mul_le_mul_of_nonneg_right ?_ hδ0)
  have h5 : 0 ≤ CR * CS * K := by positivity
  have h6 : 0 ≤ M1 * (CR + h * 2 ^ h) := by positivity
  rw [hC]; linarith

end StageB
end ArwLongrange
