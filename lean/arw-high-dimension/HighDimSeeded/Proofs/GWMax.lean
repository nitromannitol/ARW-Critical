/-
The survival probability of the branching tree is above every subsolution of the fixed point
equation: the probabilities of reaching the generation `n` are the iterates of the equation.
-/
import HighDimSeeded.Proofs.GWFix

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

namespace GWTree

/-- `1` if the generation `n` is empty and `0` otherwise. -/
noncomputable def extinct {S : Type} (n : ℕ) (t : S) (ξ : ℕ → S → Off S) : ℝ :=
  ∏ k ∈ genSet n, (gwType t ξ k).elim 1 fun _ => 0

theorem extinct_nonneg {S : Type} (n : ℕ) (t : S) (ξ : ℕ → S → Off S) : 0 ≤ extinct n t ξ :=
  Finset.prod_nonneg fun k _ => by cases gwType t ξ k <;> simp

theorem extinct_le_one {S : Type} (n : ℕ) (t : S) (ξ : ℕ → S → Off S) : extinct n t ξ ≤ 1 :=
  Finset.prod_le_one₀ (fun k _ => by cases gwType t ξ k <;> simp)
    fun k _ => by cases gwType t ξ k <;> simp

theorem measurable_extinct {S : Type} [Finite S] (n : ℕ) (t : S) :
    Measurable (extinct (S := S) n t) :=
  Finset.measurable_prod _ fun k _ => measurable_gwType_comp t k fun o => o.elim 1 fun _ => 0

theorem extinct_zero {S : Type} (t : S) (ξ : ℕ → S → Off S) : extinct 0 t ξ = 0 := by
  refine Finset.prod_eq_zero (i := 0) ((mem_genSet 0 0).2 (gen_eq 0 0 (by norm_num) (by norm_num)))
    ?_
  simp [gwType_zero]

theorem extinct_succ {S : Type} (n : ℕ) (t : S) (ξ : ℕ → S → Off S) :
    extinct (n + 1) t ξ =
      (ξ 0 t).1.elim 1 (fun s => extinct n s fun i => ξ (subIx 0 i)) *
        (ξ 0 t).2.elim 1 (fun s => extinct n s fun i => ξ (subIx 1 i)) := by
  have hdis : Disjoint ((genSet n).image (subIx 0)) ((genSet n).image (subIx 1)) := by
    simp only [Finset.disjoint_left, Finset.mem_image]
    rintro k ⟨a, _, rfl⟩ ⟨b, _, h⟩
    exact subIx_ne a b h.symm
  have hsub : ∀ w, w < 2 → (∏ j ∈ genSet n, (gwType t ξ (subIx w j)).elim (1 : ℝ) fun _ => 0) =
      (childOf w (ξ 0 t)).elim 1 (fun s => extinct n s fun i => ξ (subIx w i)) := by
    intro w hw
    simp only [gwType_subIx t ξ w hw]
    cases childOf w (ξ 0 t) with
    | none => simp
    | some s => rfl
  have h : extinct (n + 1) t ξ =
      (∏ j ∈ genSet n, (gwType t ξ (subIx 0 j)).elim (1 : ℝ) fun _ => 0) *
        ∏ j ∈ genSet n, (gwType t ξ (subIx 1 j)).elim (1 : ℝ) fun _ => 0 := by
    unfold extinct
    rw [genSet_succ, Finset.prod_union hdis,
      Finset.prod_image (subIx_inj 0 (by omega)).injOn,
      Finset.prod_image (subIx_inj 1 (by omega)).injOn]
  rw [h, hsub 0 (by omega), hsub 1 (by omega)]
  rfl

/-- A finite tree has an empty generation from some point on. -/
theorem eventually_extinct {S : Type} (t : S) (ξ : ℕ → S → Off S) (h : size t ξ ≠ ⊤) :
    ∀ᶠ n in atTop, extinct n t ξ = 1 := by
  have hfin : {k : ℕ | (gwType t ξ k).isSome = true}.Finite := by
    refine (ENNReal.finite_const_le_of_tsum_ne_top h one_ne_zero).subset fun k hk => ?_
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hk
    simp [hu]
  obtain ⟨N, hN⟩ := (hfin.image gen).bddAbove
  refine eventually_atTop.2 ⟨N + 1, fun n hn => Finset.prod_eq_one fun k hk => ?_⟩
  cases hu : gwType t ξ k with
  | none => rfl
  | some u =>
    have hk' : gen k ≤ N := hN ⟨k, by simp [hu], rfl⟩
    rw [mem_genSet] at hk
    omega

end GWTree

open GWTree

theorem GWMaxStmt_holds : GWMaxStmt := by
  intro S _ _ off hoff f hf hsub t
  have : ∀ s, IsProbabilityMeasure (offOne off s) := isProb_offOne hoff
  have : IsProbabilityMeasure (gwLaw off) := by
    have hlaw : gwLaw off = Measure.infinitePi fun _ : ℕ => Measure.pi (offOne off) := rfl
    rw [hlaw]
    infer_instance
  have hi : ∀ (n : ℕ) (s : S), Integrable (extinct n s) (gwLaw off) := fun n s =>
    Integrable.of_bound (measurable_extinct n s).aestronglyMeasurable 1 (ae_of_all _ fun η => by
      rw [Real.norm_of_nonneg (extinct_nonneg _ _ _)]
      exact extinct_le_one _ _ _)
  set p : ℕ → S → ℝ := fun n s => 1 - ∫ η, extinct n s η ∂gwLaw off with hp
  have hp1 : ∀ n s, p n s ≤ 1 := fun n s => by
    have : 0 ≤ ∫ η, extinct n s η ∂gwLaw off := integral_nonneg fun η => extinct_nonneg _ _ _
    simp only [hp]
    linarith
  have hp0 : ∀ s, p 0 s = 1 := fun s => by simp [hp, extinct_zero]
  have hrec : ∀ n s, p (n + 1) s = 1 - gwG off (p n) s := by
    intro n s
    set F : Option S → (ℕ → S → Off S) → ℝ := fun o η => o.elim 1 fun u => extinct n u η with hF
    have hFm : ∀ o, Measurable (F o) := by
      rintro (_ | u)
      · exact measurable_const
      · exact measurable_extinct n u
    have hFb : ∀ o η, ‖F o η‖ ≤ 1 := by
      rintro (_ | u) η
      · simp [hF]
      · simp only [hF, Option.elim_some]
        rw [Real.norm_of_nonneg (extinct_nonneg _ _ _)]
        exact extinct_le_one _ _ _
    have hsplit := integral_split hoff s F hFm hFb (extinct (n + 1) s) (measurable_extinct _ _)
      (fun ξ => extinct_succ n s ξ)
    have hG : ∀ o : Option S, (∫ η, F o η ∂gwLaw off) = 1 - o.elim 0 (p n) := by
      rintro (_ | u)
      · simp [hF]
      · simp only [hF, hp, Option.elim_some]
        ring
    have h : p (n + 1) s = 1 - ∫ η, extinct (n + 1) s η ∂gwLaw off := rfl
    rw [h, hsplit]
    simp only [hG, gwG]
  have hle : ∀ n s, f s ≤ p n s := by
    intro n
    induction n with
    | zero => exact fun s => (hp0 s).symm ▸ (hf s).2
    | succ n ih =>
      intro s
      rw [hrec]
      refine (hsub s).trans (sub_le_sub_left ?_ 1)
      refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (hoff.1 s c)
      have key : ∀ o : Option S, 0 ≤ 1 - o.elim 0 (p n) ∧ 1 - o.elim 0 (p n) ≤ 1 - o.elim 0 f := by
        rintro (_ | u)
        · simp
        · exact ⟨sub_nonneg.2 (hp1 n u), sub_le_sub_left (ih u) 1⟩
      exact mul_le_mul (key c.1).2 (key c.2).2 (key c.2).1 ((key c.1).1.trans (key c.1).2)
  -- the limit of the probabilities of reaching the generation `n`
  set g : (ℕ → S → Off S) → ℝ := fun η => 1 - expNeg 0 (size t η) with hg
  have hgm : Measurable g := measurable_const.sub ((measurable_expNeg 0).comp (measurable_size t))
  have hq : gwQ off 0 t = ∫ η, g η ∂gwLaw off := by
    unfold gwQ
    simp only [tsum_genSum, hg]
  have hg0 : ∀ η, 0 ≤ g η ∧ g η ≤ 1 := fun η => by
    have h1 := expNeg_nonneg 0 (size t η)
    have h2 := expNeg_le_one (le_refl (0 : ℝ)) (size t η)
    exact ⟨by simp only [hg]; linarith, by simp only [hg]; linarith⟩
  have hlim : Tendsto (fun n => ∫ η, max (1 - extinct n t η) (g η) ∂gwLaw off) atTop
      (𝓝 (∫ η, g η ∂gwLaw off)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((measurable_const.sub (measurable_extinct n t)).max hgm).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun η => ?_) (ae_of_all _ fun η => ?_)
    · have h1 := extinct_nonneg n t η
      rw [Real.norm_of_nonneg (le_max_of_le_right (hg0 η).1)]
      exact max_le (by linarith) (hg0 η).2
    · by_cases h : size t η = ⊤
      · have hg1 : g η = 1 := by simp [hg, expNeg, h]
        refine tendsto_const_nhds.congr fun n => ?_
        have h1 := extinct_nonneg n t η
        rw [hg1, max_eq_right (by linarith)]
      · have hg1 : g η = 0 := by simp [hg, expNeg, h]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_extinct t η h] with n hn
        simp [hn, hg1]
  rw [hq]
  refine ge_of_tendsto' hlim fun n => (hle n t).trans ?_
  have h1 : p n t = ∫ η, (1 - extinct n t η) ∂gwLaw off := by
    rw [integral_sub (integrable_const _) (hi n t)]
    simp [hp]
  rw [h1]
  refine integral_mono ((integrable_const _).sub (hi n t)) ?_ fun η => le_max_left _ _
  refine Integrable.of_bound ((measurable_const.sub (measurable_extinct n t)).max
    hgm).aestronglyMeasurable 1 (ae_of_all _ fun η => ?_)
  have h2 := extinct_nonneg n t η
  rw [Real.norm_of_nonneg (le_max_of_le_right (hg0 η).1)]
  exact max_le (by linarith) (hg0 η).2

end ArwHighDim.Seeded
