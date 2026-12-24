/-
At the critical point the tree of states dies: the only solution in `[0, 1]` of the survival
equation is zero.

At `τ = 0` the mean matrix satisfies `M ^ h = W νᵀ`, so a solution `f` lies below `(ν · f) W`,
equals it on the support of `ν`, and the quadratic term of the equation vanishes there. This term
is `(ν · f)² s u`.
-/
import HighDimSeeded.TailPieces

set_option autoImplicit false

open Filter MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal Matrix

namespace ArwHighDim.Seeded

private lemma tau_lim_critDies : Tendsto tauOf atTop (𝓝 0) := by
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at h
  refine h.congr fun d => ?_
  unfold tauOf
  ring

private lemma ev_lim_critDies (P : MvPolynomial (Fin 3) ℝ) (r p : ℝ) :
    Tendsto (fun d => ev P r p (tauOf d)) atTop (𝓝 (ev P r p 0)) := by
  have hc : Continuous fun τ : ℝ => (![r, p, τ] : Fin 3 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_id
  exact (((MvPolynomial.continuous_eval P).comp hc).tendsto 0).comp tau_lim_critDies

private lemma sum_child_critDies {S : Type} [Fintype S] [DecidableEq S] (c : Option S)
    (f : S → ℝ) : ∑ t, (if c = some t then 1 else 0) * f t = c.elim 0 f := by
  cases c with
  | none => simp
  | some x => simp

private lemma pow_nonneg_critDies {S : Type} [Fintype S] [DecidableEq S] (M : Matrix S S ℝ)
    (hM : ∀ s t, 0 ≤ M s t) (n : ℕ) : ∀ s t, 0 ≤ (M ^ n) s t := by
  induction n with
  | zero =>
    intro s t
    rw [pow_zero, Matrix.one_apply]
    split <;> norm_num
  | succ n ih =>
    intro s t
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (ih _ _) (hM _ _)

theorem CritDiesStmt_holds (hQ : QuadIdStmt) : CritDiesStmt := by
  intro hST hSR lam hlam h hh f hf hfix t
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by linarith)]
    linarith
  have hQ' := hQ lam hlam h hh
  set s := sOf lam with hs
  set o := offAt lam h s 1 0 with ho
  set M := matAt lam h s 1 0 with hMdef
  set ν := initAt lam h false s 1 0 with hνdef
  set W : State h → ℝ := stateWidth with hWdef
  -- the branching tree at `τ = 0`, as a limit
  have hS : ∀ᶠ d in atTop, IsOff (offAt lam h s 1 (tauOf d)) ∧
      ∀ t t', matAt lam h s 1 (tauOf d) t t' = ∑ c, offAt lam h s 1 (tauOf d) t c *
        ((if c.1 = some t' then 1 else 0) + (if c.2 = some t' then 1 else 0)) := by
    filter_upwards [eventually_ge_atTop (2 ^ (h + 1))] with d hd
    have h1 := hST lam hlam h (by omega) d hd s ⟨hs0.le, hs1.le⟩ 1 ⟨zero_le_one, le_rfl⟩ false
    exact ⟨h1.1, h1.2.1⟩
  have hoev : ∀ t c, Tendsto (fun d => offAt lam h s 1 (tauOf d) t c) atTop (𝓝 (o t c)) :=
    fun t c => ev_lim_critDies _ _ _
  have hMev : ∀ t t', Tendsto (fun d => matAt lam h s 1 (tauOf d) t t') atTop (𝓝 (M t t')) :=
    fun t t' => ev_lim_critDies _ _ _
  have ho0 : ∀ t c, 0 ≤ o t c := fun t c =>
    ge_of_tendsto (hoev t c) (hS.mono fun d hd => hd.1.1 t c)
  have ho1 : ∀ t, ∑ c, o t c = 1 := fun t =>
    tendsto_nhds_unique (tendsto_finsetSum _ fun c _ => hoev t c)
      (tendsto_const_nhds.congr' (hS.mono fun d hd => (hd.1.2 t).symm))
  have hMo : ∀ t t', M t t' = ∑ c, o t c *
      ((if c.1 = some t' then 1 else 0) + (if c.2 = some t' then 1 else 0)) := fun t t' =>
    tendsto_nhds_unique (hMev t t')
      ((tendsto_finsetSum _ fun c _ => (hoev t c).mul_const _).congr'
        (hS.mono fun d hd => (hd.2 t t').symm))
  -- the rank one structure at `τ = 0`
  have hSR' := hSR lam hlam h (by omega) s 1
  have hone : (1 : ℝ) * (uOf lam + s) = 1 := by rw [hs]; unfold uOf; ring
  rw [hone, one_pow, one_smul] at hSR'
  obtain ⟨hpow, hMW, hνW, -, -⟩ := hSR'
  change M ^ h = Matrix.vecMulVec W ν at hpow
  change M *ᵥ W = W at hMW
  change ν ⬝ᵥ W = 1 at hνW
  have hW0 : ∀ t, 0 ≤ W t := by
    intro t
    refine Finset.sum_nonneg fun k _ => ?_
    split
    · cases t.1 k with
      | none => simp
      | some n => exact add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  have hM0 : ∀ t t', 0 ≤ M t t' := by
    intro t t'
    rw [hMo]
    refine Finset.sum_nonneg fun c _ => mul_nonneg (ho0 _ _) (add_nonneg ?_ ?_)
    · split <;> norm_num
    · split <;> norm_num
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, 0 < W t₀ := by
    by_contra hc
    have : ν ⬝ᵥ W = 0 := Finset.sum_eq_zero fun t _ => by
      rw [le_antisymm (not_lt.1 fun e => hc ⟨t, e⟩) (hW0 t), mul_zero]
    rw [hνW] at this
    exact one_ne_zero this
  have hν0 : ∀ t, 0 ≤ ν t := by
    intro t
    have h1 := pow_nonneg_critDies M hM0 h t₀ t
    rw [hpow, Matrix.vecMulVec_apply] at h1
    exact nonneg_of_mul_nonneg_right h1 ht₀
  -- the survival equation
  set B : State h → ℝ := fun t => ∑ c, o t c * (c.1.elim 0 f * c.2.elim 0 f) with hBdef
  have hchild : ∀ (c : Option (State h)) (g : State h → ℝ), (∀ t, 0 ≤ g t) → 0 ≤ c.elim 0 g := by
    intro c g hg
    cases c with
    | none => exact le_rfl
    | some x => exact hg x
  have hMf : ∀ t, (M *ᵥ f) t = ∑ c, o t c * (c.1.elim 0 f + c.2.elim 0 f) := by
    intro t
    change ∑ t', M t t' * f t' = _
    simp only [hMo, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← sum_child_critDies c.1 f, ← sum_child_critDies c.2 f, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun t' _ => by ring
  have hfB : ∀ t, f t = (M *ᵥ f) t - B t := by
    intro t
    have h1 : gwG o f t = 1 - ((M *ᵥ f) t - B t) := by
      rw [hMf, hBdef]
      dsimp only
      rw [← Finset.sum_sub_distrib]
      conv_rhs => rw [← ho1 t]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    have h2 := hfix t
    rw [h1] at h2
    linarith
  have hB0 : ∀ t, 0 ≤ B t := fun t => Finset.sum_nonneg fun c _ =>
    mul_nonneg (ho0 _ _) (mul_nonneg (hchild _ _ fun t => (hf t).1) (hchild _ _ fun t => (hf t).1))
  have hfM : ∀ t, f t ≤ (M *ᵥ f) t := fun t => by linarith [hfB t, hB0 t]
  have hfpow : ∀ n t, f t ≤ ((M ^ n) *ᵥ f) t := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact (hfM t).trans (Finset.sum_le_sum fun t' _ =>
        mul_le_mul_of_nonneg_left (ih t') (hM0 _ _))
  set g : ℝ := ν ⬝ᵥ f with hgdef
  have hg0 : 0 ≤ g := Finset.sum_nonneg fun t _ => mul_nonneg (hν0 t) (hf t).1
  have hfW : ∀ t, f t ≤ g * W t := by
    intro t
    refine (hfpow h t).trans (le_of_eq ?_)
    rw [hpow, hgdef]
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t' _ => by ring
  -- `ν` is stationary
  have hνM : ν ᵥ* M = ν := by
    have h1 : M ^ (h + 1) = Matrix.vecMulVec W ν := by
      rw [pow_succ', hpow, Matrix.mul_vecMulVec, hMW]
    have h2 : M ^ (h + 1) = Matrix.vecMulVec W (ν ᵥ* M) := by
      rw [pow_succ, hpow, Matrix.vecMulVec_mul]
    funext t
    have h3 := congrFun (congrFun (h2.symm.trans h1) t₀) t
    rw [Matrix.vecMulVec_apply, Matrix.vecMulVec_apply] at h3
    exact mul_left_cancel₀ ht₀.ne' h3
  have hνB : ∀ t, ν t * B t = 0 := by
    have h1 : ∑ t, ν t * B t = 0 := by
      have e : ∑ t, ν t * B t = ν ⬝ᵥ (M *ᵥ f) - ν ⬝ᵥ f := by
        simp only [dotProduct, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        have h2 : B t = (M *ᵥ f) t - f t := by linarith [hfB t]
        rw [h2, mul_sub]
      rw [e, Matrix.dotProduct_mulVec, hνM, sub_self]
    exact fun t => (Finset.sum_eq_zero_iff_of_nonneg fun t _ => mul_nonneg (hν0 t) (hB0 t)).1 h1
      t (Finset.mem_univ t)
  have hfg : ∀ t, 0 < ν t → f t = g * W t := by
    intro t ht
    have h1 : ∑ t, ν t * (g * W t - f t) = 0 := by
      have e : ∑ t, ν t * (g * W t - f t) = g * (ν ⬝ᵥ W) - ν ⬝ᵥ f := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [e, hνW, mul_one, ← hgdef, sub_self]
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
      mul_nonneg (hν0 t) (sub_nonneg.2 (hfW t))).1 h1 t (Finset.mem_univ t)
    have h3 := (mul_eq_zero.1 h2).resolve_left ht.ne'
    linarith
  -- the support of `ν` is closed under taking children
  have hclosed : ∀ t c, 0 < ν t → 0 < o t c → ∀ t', c.1 = some t' ∨ c.2 = some t' → 0 < ν t' := by
    intro t c ht hc t' hct
    have h1 : 0 < M t t' := by
      rw [hMo]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun c _ => mul_nonneg (ho0 t c)
        (add_nonneg (by split <;> norm_num) (by split <;> norm_num))) (Finset.mem_univ c))
      refine mul_pos hc ?_
      rcases hct with e | e
      · exact add_pos_of_pos_of_nonneg (by rw [ite_eq_left e]; norm_num) (by split <;> norm_num)
      · exact add_pos_of_nonneg_of_pos (by split <;> norm_num) (by rw [ite_eq_left e]; norm_num)
    have h2 : ν t * M t t' ≤ (ν ᵥ* M) t' :=
      Finset.single_le_sum (f := fun a => ν a * M a t')
        (fun a _ => mul_nonneg (hν0 a) (hM0 _ _)) (Finset.mem_univ t)
    rw [hνM] at h2
    exact lt_of_lt_of_le (mul_pos ht h1) h2
  have hquad : ∀ t, ν t * B t
      = g ^ 2 * (ν t * ∑ c, o t c * (c.1.elim 0 W * c.2.elim 0 W)) := by
    intro t
    rcases (hν0 t).lt_or_eq with ht | ht
    swap
    · rw [← ht]; ring
    have e : B t = g ^ 2 * ∑ c, o t c * (c.1.elim 0 W * c.2.elim 0 W) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rcases (ho0 t c).lt_or_eq with hc | hc
      swap
      · rw [← hc]; ring
      have h1 : c.1.elim 0 f = g * c.1.elim 0 W := by
        cases e : c.1 with
        | none => simp
        | some x => exact hfg x (hclosed t c ht hc x (Or.inl e))
      have h2 : c.2.elim 0 f = g * c.2.elim 0 W := by
        cases e : c.2 with
        | none => simp
        | some x => exact hfg x (hclosed t c ht hc x (Or.inr e))
      rw [h1, h2]
      ring
    rw [e]
    ring
  have hg : g = 0 := by
    have h1 : ∑ t, ν t * B t = 0 := Finset.sum_eq_zero fun t _ => hνB t
    simp only [hquad, ← Finset.mul_sum] at h1
    rw [hQ'] at h1
    have hu : 0 < uOf lam := by
      unfold uOf
      rw [← hs]
      linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h1).resolve_right (mul_pos hs0 hu).ne')
  have h1 := hfW t
  rw [hg, zero_mul] at h1
  exact le_antisymm h1 (hf t).1

end ArwHighDim.Seeded
