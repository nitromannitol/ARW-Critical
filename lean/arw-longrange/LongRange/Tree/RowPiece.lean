/-
**The nonnegative summable left eigenvector** (line 132). The rank identities are applied in
the dual, on the functionals given by a summable row. Positivity: `M ^ h` contracts the kernel of
the row, so `ν M ^ (h k) f` has the sign of the row of `f` for large `k`.
-/
import LongRange.Tree.ColumnCore
import LongRange.Tree.OperatorPiece
import LongRange.Tree.OrderPiece
import LongRange.Tree.SummableRows
import LongRange.Tree.MeanCont

open ArwMonotonicity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

/-- `eigen_of_rank` in the dual, on a Banach space `F` of functionals which contains `N` and is
preserved by composition with `M`. `F` is a type of its own, mapped into the dual by `J`. -/
lemma dual_eigen (K : ℝ) (hK : 1 ≤ K) (h : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
        [NormedSpace ℝ F] [CompleteSpace F] (M : E →L[ℝ] E) (N : E →L[ℝ] ℝ) (W : E) (b ε : ℝ)
        (J : F →L[ℝ] (E →L[ℝ] ℝ)) (T : F →L[ℝ] F) (n : F), (∀ l, ‖J l‖ = ‖l‖) →
        (∀ l, J (T l) = (J l).comp M) → J n = N →
        ‖N‖ ≤ K → ‖W‖ ≤ K → 0 ≤ ε → ε ≤ ε₀ → |b - 1| ≤ ε₀ →
        ‖M ^ h - N.smulRight W‖ ≤ ε → ‖M W - b • W‖ ≤ ε → |N W - b ^ h| ≤ ε →
          ∃ (l₀ : F) (γ μ : ℝ), 1 / 2 ≤ μ ∧ J l₀ W = μ ∧
            (∀ f, J l₀ ((M ^ h) f) = μ * J l₀ f) ∧ (∀ f, J l₀ (M f) = γ * J l₀ f) ∧
            ‖J l₀ - N‖ ≤ 4 * K * ε := by
  obtain ⟨ε₀, hε₀, -, heig⟩ := eigen_of_rank K hK h
  refine ⟨ε₀, hε₀, ?_⟩
  intro E F _ _ _ _ _ M N W b ε J T n hJ hJT hJn hNn hWn hε0 hε hb hrank hMW hNW
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  set ν : F →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ W).comp J with hν
  have hνa : ∀ l, ν l = J l W := fun l => rfl
  have hpow : ∀ (k : ℕ) (l : F), J ((T ^ k) l) = (J l).comp (M ^ k) := by
    intro k
    induction k with
    | zero => intro l; rfl
    | succ k ih =>
      intro l
      rw [pow_succ, pow_succ']
      change J ((T ^ k) (T l)) = _
      rw [ih, hJT]; rfl
  have hd1 : ‖T ^ h - ν.smulRight n‖ ≤ ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ hε0 fun l => ?_
    rw [← hJ]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε0 (norm_nonneg _)) fun f => ?_
    have e : J ((T ^ h - ν.smulRight n) l) f = J l ((M ^ h - N.smulRight W) f) := by
      have e1 : (T ^ h - ν.smulRight n) l = (T ^ h) l - ν l • n := rfl
      have e2 : (M ^ h - N.smulRight W) f = (M ^ h) f - N f • W := rfl
      rw [e1, e2, map_sub J, map_smul J, hpow, hJn, map_sub (J l), map_smul (J l), hνa]
      change J l ((M ^ h) f) - J l W * N f = J l ((M ^ h) f) - N f * J l W
      rw [mul_comm]
    rw [e, ← hJ]
    refine ((J l).le_opNorm _).trans ?_
    have := mul_le_mul_of_nonneg_left ((M ^ h - N.smulRight W).le_of_opNorm_le hrank f)
      (norm_nonneg (J l))
    linarith
  have hd2 : ∀ l : F, |ν (T l) - b * ν l| ≤ ε * ‖l‖ := by
    intro l
    have e : ν (T l) - b * ν l = J l (M W - b • W) := by
      rw [hνa, hνa, hJT, map_sub, map_smul, smul_eq_mul]; rfl
    rw [e, ← Real.norm_eq_abs, mul_comm, ← hJ]
    exact ((J l).le_opNorm _).trans (mul_le_mul_of_nonneg_left hMW (norm_nonneg _))
  have hνn : ‖ν‖ ≤ K := by
    refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun l => ?_
    rw [mul_comm, hνa, ← hJ]
    exact ((J l).le_opNorm W).trans (mul_le_mul_of_nonneg_left hWn (norm_nonneg _))
  have hn : ‖n‖ ≤ K := by rwa [← hJ, hJn]
  have hνW : |ν n - b ^ h| ≤ ε := by rwa [hνa, hJn]
  obtain ⟨l₀, γ, μ, hμ, hμv, hlh, hlT, hlN, -⟩ := heig F T ν n b ε hνn hn hε0 hε hb hd1 hd2 hνW
  refine ⟨l₀, γ, μ, hμ, hμv, fun f => ?_, fun f => ?_, ?_⟩
  · have h1 := congrArg (fun x => J x f) hlh
    simp only [hpow, map_smul] at h1
    exact h1
  · have h1 := congrArg (fun x => J x f) hlT
    simp only [hJT, map_smul] at h1
    exact h1
  · rw [← hJn, ← map_sub, hJ]
    exact hlN

/-- The row is nonnegative on a cone which `M` preserves and on which `N` is nonnegative:
`M ^ h` contracts its kernel. -/
lemma row_nonneg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Pos : E → Prop)
    (M : E →L[ℝ] E) (N l₀ : E →L[ℝ] ℝ) (W V : E) (K ε γ μ : ℝ) (h : ℕ)
    (hpos : ∀ f, Pos f → Pos (M f) ∧ 0 ≤ N f) (hK : 1 ≤ K) (hNn : ‖N‖ ≤ K) (hWn : ‖W‖ ≤ K)
    (hε0 : 0 ≤ ε) (h32 : 32 * K ^ 2 * ε ≤ 1) (hrank : ‖M ^ h - N.smulRight W‖ ≤ ε)
    (hlN : ‖l₀ - N‖ ≤ 4 * K * ε) (hMV : M V = γ • V) (h₀h : ∀ f, l₀ ((M ^ h) f) = μ * l₀ f)
    (hμ : 1 / 2 ≤ μ) (hL : 0 < l₀ V) (hNV : 0 < N V) : ∀ f, Pos f → 0 ≤ l₀ f := by
  intro f hf
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hposn : ∀ (n : ℕ) f, Pos f → Pos ((M ^ n) f) := by
    intro n
    induction n with
    | zero => exact fun f hf => hf
    | succ n ih =>
      intro f hf
      rw [pow_succ]
      exact ih (M f) (hpos f hf).1
  have hVn : ∀ n : ℕ, (M ^ n) V = γ ^ n • V := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, one_smul]; rfl
    | succ n ih =>
      rw [pow_succ]
      change (M ^ n) (M V) = _
      rw [hMV, map_smul, ih, smul_smul, pow_succ']
  have hμγ : γ ^ h = μ := by
    have h1 := h₀h V
    rw [hVn, map_smul, smul_eq_mul] at h1
    exact mul_right_cancel₀ hL.ne' h1
  have hker : ∀ g, l₀ g = 0 → ‖(M ^ h) g‖ ≤ 1 / 4 * ‖g‖ ∧ l₀ ((M ^ h) g) = 0 := by
    intro g hg
    refine ⟨?_, by rw [h₀h, hg, mul_zero]⟩
    have e : (M ^ h) g = (M ^ h - N.smulRight W) g + N g • W :=
      (sub_add_cancel ((M ^ h) g) (N g • W)).symm
    have h1 : ‖(M ^ h - N.smulRight W) g‖ ≤ ε * ‖g‖ :=
      (M ^ h - N.smulRight W).le_of_opNorm_le hrank g
    have h2 : ‖N g • W‖ ≤ 4 * K * ε * ‖g‖ * K := by
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul ?_ hWn (norm_nonneg _) (by positivity)
      have : |l₀ g - N g| ≤ 4 * K * ε * ‖g‖ := (l₀ - N).le_of_opNorm_le hlN g
      rwa [hg, zero_sub, abs_neg] at this
    have h3 : ε + 4 * K * ε * K ≤ 1 / 4 := by
      have : ε ≤ K ^ 2 * ε := le_mul_of_one_le_left hε0 (one_le_pow₀ hK)
      linarith
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have := mul_le_mul_of_nonneg_right h3 (norm_nonneg g)
    linarith
  have hkern : ∀ (k : ℕ) g, l₀ g = 0 → ‖((M ^ h) ^ k) g‖ ≤ (1 / 4) ^ k * ‖g‖ := by
    intro k
    induction k with
    | zero => intro g _; rw [pow_zero, pow_zero, one_mul]; exact le_rfl
    | succ k ih =>
      intro g hg
      rw [pow_succ]
      refine (ih _ (hker g hg).2).trans ?_
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hker g hg).1 (by positivity)
  set c : ℝ := l₀ f / l₀ V with hc
  set g : E := f - c • V with hg
  have hcl : c * l₀ V = l₀ f := div_mul_cancel₀ _ hL.ne'
  have hg0 : l₀ g = 0 := by rw [hg, map_sub, map_smul, smul_eq_mul, hcl, sub_self]
  have key : ∀ k : ℕ, 0 ≤ c * N V + K * ‖g‖ * (1 / 2) ^ k := by
    intro k
    have e : ((M ^ h) ^ k) f = (c * μ ^ k) • V + ((M ^ h) ^ k) g := by
      have h1 : ((M ^ h) ^ k) V = μ ^ k • V := by rw [← pow_mul, hVn, pow_mul, hμγ]
      rw [hg, map_sub, map_smul, h1, smul_smul, add_sub_cancel]
    have h0 : 0 ≤ N (((M ^ h) ^ k) f) := by
      rw [← pow_mul]
      exact (hpos _ (hposn _ f hf)).2
    rw [e, map_add, map_smul, smul_eq_mul] at h0
    have h1 : N (((M ^ h) ^ k) g) ≤ K * ((1 / 4) ^ k * ‖g‖) :=
      (le_abs_self _).trans ((N.le_opNorm _).trans
        (mul_le_mul hNn (hkern k g hg0) (norm_nonneg _) hK0))
    have h2 : ((1 : ℝ) / 4) ^ k ≤ μ ^ k * (1 / 2) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by linarith) k
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hK0 (norm_nonneg g))
    have h4 : 0 ≤ μ ^ k * (c * N V + K * ‖g‖ * (1 / 2) ^ k) := by linarith
    exact nonneg_of_mul_nonneg_right h4 (pow_pos (by linarith : (0 : ℝ) < μ) k)
  have hlim : Tendsto (fun k : ℕ => c * N V + K * ‖g‖ * (1 / 2) ^ k) atTop (𝓝 (c * N V)) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (K * ‖g‖)).const_add (c * N V)
    simpa using this
  have h1 : 0 ≤ c * N V := ge_of_tendsto' hlim key
  have h2 : 0 ≤ c := nonneg_of_mul_nonneg_left h1 hNV
  rw [← hcl]
  exact mul_nonneg h2 hL.le

private lemma ratio_le {a b L Z x y z : ℝ} (hL : 1 / 4 ≤ L) (hZ : 1 / 4 ≤ Z) (h1 : |a - b| ≤ x)
    (h2 : |b| ≤ y) (h3 : |Z - L| ≤ z) : |a / L - b / Z| ≤ 4 * x + 16 * (y * z) := by
  have hL0 : 0 < L := by linarith
  have hZ0 : 0 < Z := by linarith
  have e : a / L - b / Z = (a - b) / L + b * (Z - L) / (L * Z) := by
    field_simp; ring
  have t1 : |(a - b) / L| ≤ 4 * x := by
    rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    have := mul_le_mul_of_nonneg_left hL ((abs_nonneg _).trans h1)
    linarith
  have t2 : |b * (Z - L) / (L * Z)| ≤ 16 * (y * z) := by
    rw [abs_div, abs_of_pos (mul_pos hL0 hZ0), div_le_iff₀ (mul_pos hL0 hZ0), abs_mul]
    have h5 : 0 ≤ y * z := mul_nonneg ((abs_nonneg _).trans h2) ((abs_nonneg _).trans h3)
    have h4 : 1 / 16 ≤ L * Z := by
      have := mul_le_mul hL hZ (by norm_num) hL0.le
      linarith
    have := mul_le_mul_of_nonneg_left h4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) h5)
    have := mul_le_mul h2 h3 (abs_nonneg _) ((abs_nonneg _).trans h2)
    linarith
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add t1 t2)

/-- `N` is a summable row, and composition with `M` preserves them. -/
lemma real_rows {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} [DecidableEq (TState G h)] {δ : ℝ}
    {P : G → ℝ} (hP : IsStepLaw P δ) (s r p : ℝ) (M : Linf (TState G h) →L[ℝ] Linf (TState G h))
    (N : Linf (TState G h) →L[ℝ] ℝ) (hM : ∀ f t, M f t = meanOp P s r p f t)
    (hN : ∀ f, N f = nu P s r p f) :
    N ∈ rowSpace (TState G h) ∧ ∀ l ∈ rowSpace (TState G h), l.comp M ∈ rowSpace (TState G h) := by
  have htr : ∀ (f : Linf (TState G h)) t,
      Tendsto (fun F => truncTo f F t) atTop (𝓝 (f t)) := by
    intro f t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop {t}] with F hF
    rw [truncTo_apply]
    exact (ite_eq_left (hF (Finset.mem_singleton_self t))).symm
  have htrn : ∀ (f : Linf (TState G h)) F t, |truncTo f F t| ≤ ‖f‖ := fun f F t =>
    (lp.norm_apply_le_norm ENNReal.top_ne_zero (truncTo f F) t).trans (norm_truncTo_le f F)
  refine ⟨mem_rowSpace_of_tendsto N fun f => ?_, fun l hl => comp_mem_rowSpace hl M fun f t => ?_⟩
  · have := nu_tendsto hP s r p (fun F => ⇑(truncTo f F)) ⇑f ‖f‖ (norm_nonneg _) (htrn f) (htr f)
    simpa only [hN] using this
  · simp only [hM]
    exact meanOp_tendsto hP s r p (fun F => ⇑(truncTo f F)) ⇑f ‖f‖ (norm_nonneg _)
      (htrn f) (htr f) t

/-- `M` and `ν` are positive. -/
lemma real_pos {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} (hh : 1 ≤ h) {δ : ℝ}
    {P : G → ℝ} (hP : IsStepLaw P δ) {s r p : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (M : Linf (TState G h) →L[ℝ] Linf (TState G h)) (N : Linf (TState G h) →L[ℝ] ℝ)
    (hM : ∀ f t, M f t = meanOp P s r p f t) (hN : ∀ f, N f = nu P s r p f)
    (f : Linf (TState G h)) (hf : ∀ t, 0 ≤ f t) : (∀ t, 0 ≤ M f t) ∧ 0 ≤ N f := by
  set c : ℝ := ‖f‖ + 1 with hc
  have hc0 : 0 < c := by positivity
  set g : Linf (TState G h) := c⁻¹ • f with hg
  have hg0 : ∀ t, 0 ≤ g t := fun t => mul_nonneg (inv_nonneg.2 hc0.le) (hf t)
  have hg1 : ∀ t, g t ≤ 1 := by
    intro t
    have h1 : f t ≤ c :=
      (le_abs_self _).trans ((lp.norm_apply_le_norm ENNReal.top_ne_zero f t).trans (by linarith))
    change c⁻¹ * f t ≤ 1
    rw [inv_mul_le_iff₀ hc0, mul_one]
    exact h1
  have hO := OrderPiece_holds h hh G P δ hP s hs r hr p hp (fun t => g t) (fun t => g t) hg0
    (fun _ => le_rfl) hg1
  have hfg : f = c • g := by rw [hg, smul_inv_smul₀ hc0.ne']
  refine ⟨fun t => ?_, ?_⟩
  · rw [hfg, map_smul]
    change 0 ≤ c * M g t
    rw [hM]
    exact mul_nonneg hc0.le (hO.2.1 t).1
  · rw [hfg, map_smul, smul_eq_mul, hN]
    exact mul_nonneg hc0.le hO.2.2.1

set_option maxHeartbeats 400000 in
-- one long assembly over the space of bounded functions
theorem RowPiece_holds : RowPiece := by
  classical
  intro hRank h hh lam hlam C₀ hC₀
  obtain ⟨C₁, hC₁, hOp⟩ := OperatorPiece_holds h hh
  obtain ⟨δR, ρR, C₂, hδR, hρR, hC₂, hRank⟩ := hRank h hh lam hlam
  set K : ℝ := max (max 1 C₁) (2 ^ h * 2) with hK
  have hK1 : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKC : C₁ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK1
  obtain ⟨ε₀, hε₀, heig⟩ := dual_eigen K hK1 h
  have hs0 : 0 < sOf lam := by
    unfold sOf
    positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by linarith)]
    linarith
  set ρ : ℝ := min (min (min ρR (ε₀ / 2)) (1 / 16)) (min (sOf lam) (1 - sOf lam)) with hρ
  have hρ0 : 0 < ρ :=
    lt_min (lt_min (lt_min hρR (by positivity)) (by norm_num)) (lt_min hs0 (by linarith))
  have hρR' : ρ ≤ ρR := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρε : ρ ≤ ε₀ / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ16 : ρ ≤ 1 / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hρs : ρ ≤ sOf lam := (min_le_right _ _).trans (min_le_left _ _)
  have hρu : ρ ≤ 1 - sOf lam := (min_le_right _ _).trans (min_le_right _ _)
  set δ₀ : ℝ := min (min δR (ε₀ / C₂)) (min (1 / (32 * K ^ 2 * C₂)) (1 / (8 * K * C₀))) with hδ₀
  have hδ₀0 : 0 < δ₀ :=
    lt_min (lt_min hδR (by positivity)) (lt_min (by positivity) (by positivity))
  refine ⟨δ₀, ρ, 16 * K * C₂ + 16 * K * (K * C₀ + 8 * K ^ 2 * C₂), hδ₀0, hρ0, by positivity, ?_⟩
  intro G _ _ P δ hP hδ r p hr hp γ V ⟨_, _, _, hVW, hVe⟩
  have hδ0 : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
  have hδR' : δ ≤ δR := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  set ε : ℝ := C₂ * δ with hε
  have hε0 : 0 ≤ ε := mul_nonneg hC₂.le hδ0
  have hεε : ε ≤ ε₀ := by
    have h1 : δ ≤ ε₀ / C₂ := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hC₂] at h1
    linarith
  have h32 : 32 * K ^ 2 * ε ≤ 1 := by
    have h1 : δ ≤ 1 / (32 * K ^ 2 * C₂) := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have h8 : K * C₀ * δ ≤ 1 / 8 := by
    have h1 : δ ≤ 1 / (8 * K * C₀) := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := by
    have := abs_le.1 hr
    exact ⟨by linarith, by linarith⟩
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  have hs01 : sOf lam ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
  have hr2 : ‖(r : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr01.1]
    linarith [hr01.2]
  have hp2 : ‖(p : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hp01.1]
    linarith [hp01.2]
  have hnear : NearPar lam ρR (r : ℂ) (p : ℂ) := by
    refine ⟨?_, p, ⟨by linarith [hp.1], hp.2⟩, by simpa using hρR.le⟩
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hr.trans hρR'
  have hbb : |bOf lam r p - 1| ≤ ε₀ := by
    have e : bOf lam r p - 1 = p * (r - sOf lam) + (p - 1) := by
      simp [bOf, uOf]
      ring
    have h1 : |p * (r - sOf lam)| ≤ ρ := by
      rw [abs_mul, abs_of_nonneg hp01.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hp01.2).trans hr
    have h2 : |p - 1| ≤ ρ := abs_le.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  have hR := hRank G P δ hP hδR' (r : ℂ) (p : ℂ) hnear
  obtain ⟨M, N, hM, hN, hNn⟩ := real_ops (h := h) P (sOf lam) r p C₁ hC₁.le (fun f g B hf hg => by
    have := (hOp G P δ hP (sOf lam) hs01 r p hr2 hp2).2.2 f g B hf hg
    exact ⟨this.1, this.2.1, fun c => ⟨(this.2.2.2.2 c).1, (this.2.2.2.2 c).2.1⟩⟩)
  -- `W` and `V` as bounded functions
  have hWle : ∀ t : TState G h, ‖(Wfun t : ℝ)‖ ≤ 2 ^ h * 2 := by
    intro t
    rw [Wfun, Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast frontier_le_two_pow t
  have hWmem : Memℓp (fun t : TState G h => (Wfun t : ℝ)) ∞ := by
    refine memℓp_infty ⟨2 ^ h * 2, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hWle t
  set W : Linf (TState G h) := ⟨_, hWmem⟩ with hW
  have hWn : ‖W‖ ≤ K :=
    (lp.norm_le_of_forall_le (by positivity) hWle).trans (le_max_right _ _)
  have hC₀δ : C₀ * δ ≤ 1 / 8 := by
    refine le_trans ?_ h8
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hC₀.le hδ0) hK1
  have hVle : ∀ t, ‖V t‖ ≤ 2 * K := by
    intro t
    have h1 : ‖(Wfun t : ℝ)‖ ≤ K := (hWle t).trans (le_max_right _ _)
    have h2 : ‖V t - Wfun t‖ ≤ C₀ * δ := hVW t
    have := norm_le_norm_add_norm_sub' (V t) (Wfun t : ℝ)
    linarith
  have hVmem : Memℓp V ∞ := by
    refine memℓp_infty ⟨2 * K, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hVle t
  set V' : Linf (TState G h) := ⟨V, hVmem⟩ with hV'
  have hV'n : ‖V'‖ ≤ 2 * K := lp.norm_le_of_forall_le (by positivity) hVle
  have hV'W : ‖V' - W‖ ≤ C₀ * δ :=
    lp.norm_le_of_forall_le (mul_nonneg hC₀.le hδ0) fun t => hVW t
  have hMV : M V' = γ • V' := by
    refine lp.ext (funext fun t => ?_)
    rw [hM]
    exact hVe t
  have hpow : ∀ (n : ℕ) f, ⇑((M ^ n) f) = (meanOp P (sOf lam) r p)^[n] ⇑f := by
    intro n
    induction n with
    | zero => intro f; rfl
    | succ n ih =>
      intro f
      rw [pow_succ, Function.iterate_succ_apply]
      change ⇑((M ^ n) (M f)) = _
      rw [ih]
      congr 1
      exact funext (hM f)
  have hbdd : ∀ f : Linf (TState G h), Bdd ‖f‖ (fun x => ((f x : ℝ) : ℂ)) := by
    intro f t
    rw [Complex.norm_real]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero f t
  -- the rank identities
  have hrank1 : ‖M ^ h - N.smulRight W‖ ≤ ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ hε0 fun f => ?_
    refine lp.norm_le_of_forall_le (mul_nonneg hε0 (norm_nonneg _)) fun t => ?_
    have h1 := (hR.1 _ _ (hbdd f)).1 t
    rw [iterate_meanOp_cast, nu_cast, Wfun_cast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real] at h1
    have e : ((M ^ h - N.smulRight W) f) t = (meanOp P (sOf lam) r p)^[h] (fun x => f x) t
        - Wfun t * nu P (sOf lam) r p (fun x => f x) := by
      change (M ^ h) f t - N f * Wfun t = _
      rw [hpow, hN, mul_comm]
    rw [e]
    exact h1
  have hWfun : (Wfun (G := G) (h := h) : TState G h → ℂ) = fun x => ((Wfun x : ℝ) : ℂ) :=
    funext Wfun_cast
  have hMW : ‖M W - bOf lam r p • W‖ ≤ ε := by
    refine lp.norm_le_of_forall_le hε0 fun t => ?_
    have h1 := hR.2.1 t
    rw [hWfun, meanOp_cast, bOf_cast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real] at h1
    have e : (M W - bOf lam r p • W) t
        = meanOp P (sOf lam) r p Wfun t - bOf lam r p * Wfun t := by
      change M W t - bOf lam r p * Wfun t = _
      rw [hM]
    rw [e]
    exact h1
  have hNWb : |N W - bOf lam r p ^ h| ≤ ε := by
    have h1 := hR.2.2
    rw [hWfun, nu_cast, bOf_cast, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      Complex.norm_real] at h1
    rw [hN]
    exact h1
  obtain ⟨hNS, hMS⟩ := real_rows (h := h) hP (sOf lam) r p M N hM hN
  have : CompleteSpace (rowSpace (TState G h)) := isClosed_rowSpace.completeSpace_coe
  let T : rowSpace (TState G h) →L[ℝ] rowSpace (TState G h) :=
    (((ContinuousLinearMap.compL ℝ (Linf (TState G h)) (Linf (TState G h)) ℝ).flip M).comp
      (rowSpace (TState G h)).subtypeL).codRestrict _ fun l => hMS _ l.2
  obtain ⟨l₀s, γ', μ, hμ, h₀W, h₀h, h₀M, h₀N⟩ := heig (Linf (TState G h))
    (rowSpace (TState G h)) M N W (bOf lam r p) ε (rowSpace (TState G h)).subtypeL T ⟨N, hNS⟩
    (fun _ => rfl) (fun _ => rfl) rfl (hNn.trans hKC) hWn hε0 hεε hbb hrank1 hMW hNWb
  set l₀ : Linf (TState G h) →L[ℝ] ℝ := l₀s.1 with hl₀
  have hlS : l₀ ∈ rowSpace (TState G h) := l₀s.2
  change l₀ W = μ at h₀W
  change ∀ f, l₀ ((M ^ h) f) = μ * l₀ f at h₀h
  change ∀ f, l₀ (M f) = γ' * l₀ f at h₀M
  change ‖l₀ - N‖ ≤ 4 * K * ε at h₀N
  have hdiff : ∀ f, |l₀ f - N f| ≤ 4 * K * ε * ‖f‖ := fun f =>
    (l₀ - N).le_of_opNorm_le h₀N f
  have hεK : 4 * K * ε * K ≤ 1 / 8 := by linarith
  have hεK2 : 4 * K * ε * (2 * K) ≤ 1 / 4 := by linarith
  have h₀V : 1 / 4 ≤ l₀ V' := by
    have h1 : ‖l₀‖ ≤ 2 * K := by
      have h2 := norm_le_norm_add_norm_sub' l₀ N
      have h3 : 4 * K * ε ≤ 4 * K * ε * K := le_mul_of_one_le_right (by positivity) hK1
      linarith [hNn.trans hKC]
    have h2 : |l₀ (V' - W)| ≤ 2 * K * (C₀ * δ) :=
      (l₀.le_opNorm _).trans (mul_le_mul h1 hV'W (norm_nonneg _) (by positivity))
    rw [map_sub, h₀W] at h2
    have := (abs_le.1 h2).1
    linarith
  have hL : 0 < l₀ V' := by linarith
  have hγγ : γ' = γ := by
    have h1 := h₀M V'
    rw [hMV, map_smul, smul_eq_mul] at h1
    exact (mul_right_cancel₀ hL.ne' h1).symm
  have hNW : 3 / 8 ≤ N W := by
    have h1 := (hdiff W).trans (mul_le_mul_of_nonneg_left hWn (by positivity))
    rw [h₀W] at h1
    have := (abs_le.1 h1).2
    linarith
  have hNVW : |N W - N V'| ≤ K * C₀ * δ := by
    rw [← map_sub, ← Real.norm_eq_abs, mul_assoc]
    refine (N.le_opNorm _).trans (mul_le_mul (hNn.trans hKC) ?_ (norm_nonneg _) hK0.le)
    rw [norm_sub_rev]
    exact hV'W
  have hNV : 1 / 4 ≤ N V' := by
    have := (abs_le.1 hNVW).2
    linarith
  have h₀pos : ∀ f : Linf (TState G h), (∀ t, 0 ≤ f t) → 0 ≤ l₀ f :=
    row_nonneg (fun f => ∀ t, 0 ≤ f t) M N l₀ W V' K ε γ μ h
      (real_pos hh hP hs01 hr01 hp01 M N hM hN) hK1 (hNn.trans hKC) hWn hε0 h32 hrank1 h₀N hMV
      h₀h hμ hL (by linarith)
  -- the row
  set l : TState G h → ℝ := fun t => l₀ (unitAt t) / l₀ V' with hl
  have hrs : ∀ (f : TState G h → ℝ) (B : ℝ), Bdd B f →
      ∃ F : Linf (TState G h), ⇑F = f ∧ ‖F‖ ≤ B ∧ rowSum l f = l₀ F / l₀ V' := by
    intro f B hf
    have hmem : Memℓp f ∞ := by
      refine memℓp_infty ⟨B, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact hf t
    have hB : 0 ≤ B := (norm_nonneg _).trans (hf fun _ => blank)
    refine ⟨⟨f, hmem⟩, rfl, lp.norm_le_of_forall_le hB hf, ?_⟩
    rw [rowSum, ← ((hlS ⟨f, hmem⟩).div_const (l₀ V')).tsum_eq]
    refine tsum_congr fun t => ?_
    change l₀ (unitAt t) / l₀ V' * f t = f t * l₀ (unitAt t) / l₀ V'
    ring
  have hunit : ∀ t u : TState G h, (0 : ℝ) ≤ unitAt t u := by
    intro t u
    rw [unitAt, lp.coeFn_single, Pi.single_apply]
    split_ifs <;> norm_num
  refine ⟨l, fun t => div_nonneg (h₀pos _ (hunit t)) hL.le,
    (summable_abs_unit l₀).of_abs.div_const _, fun f B hf => ?_, ?_, fun f B hf => ?_⟩
  · obtain ⟨F, hF, hFn, hrow⟩ := hrs f B hf
    have e1 : nu P (sOf lam) r p f = N F := by rw [hN, hF]
    have e2 : nu P (sOf lam) r p (Wfun (G := G) (h := h)) = N W := (hN W).symm
    have h1 : |l₀ F - N F| ≤ 4 * K * ε * B :=
      (hdiff F).trans (mul_le_mul_of_nonneg_left hFn (by positivity))
    have h2 : |N F| ≤ K * B := (N.le_opNorm F).trans (mul_le_mul (hNn.trans hKC) hFn
      (norm_nonneg _) hK0.le)
    have h3 : |N W - l₀ V'| ≤ K * C₀ * δ + 4 * K * ε * (2 * K) := by
      refine (abs_sub_le _ (N V') _).trans (add_le_add hNVW ?_)
      rw [abs_sub_comm]
      exact (hdiff V').trans (mul_le_mul_of_nonneg_left hV'n (by positivity))
    rw [hrow, e1, e2]
    refine (ratio_le h₀V (by linarith : (1 : ℝ) / 4 ≤ N W) h1 h2 h3).trans (le_of_eq ?_)
    rw [hε]
    ring
  · obtain ⟨F, hF, -, hrow⟩ := hrs V (2 * K) hVle
    have : F = V' := lp.ext hF
    rw [hrow, this, div_self hL.ne']
  · obtain ⟨F, hF, -, hrow⟩ := hrs f B hf
    have e : meanOp P (sOf lam) r p f = ⇑(M F) := by
      rw [← hF]
      exact (funext (hM F)).symm
    obtain ⟨F', hF', -, hrow'⟩ := hrs (meanOp P (sOf lam) r p f) ‖M F‖ (fun t => by
      rw [e]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero (M F) t)
    have : F' = M F := lp.ext (hF'.trans e)
    rw [hrow', hrow, this, h₀M, hγγ, mul_div_assoc]

end StageB
end ArwLongrange
