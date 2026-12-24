/-
The branching tree of finitely many types: the tree splits at the root into two independent
trees, and hence the Laplace transform of its size satisfies the fixed point equation.
-/
import HighDimSeeded.Proofs.Shared.GWTree

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

namespace GWTree

theorem integral_offOne {S : Type} [Fintype S] [DecidableEq S]
    {off : S → Option S × Option S → ℝ} (hoff : IsOff off) (t : S) (g : Off S → ℝ) :
    ∫ c, g c ∂offOne off t = ∑ c : Option S × Option S, off t c * g c := by
  unfold offOne
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun c _ => ?_
    have h : ∫ x, g x ∂Measure.dirac (α := Off S) c = g c := integral_dirac g c
    rw [integral_smul_measure, h, ENNReal.toReal_ofReal (hoff.1 t c), smul_eq_mul]
  · intro c _
    have : IsProbabilityMeasure (Measure.dirac (α := Off S) c) := Measure.dirac.isProbabilityMeasure
    have hI : Integrable g (Measure.dirac (α := Off S) c) := Integrable.of_finite
    exact hI.smul_measure ENNReal.ofReal_ne_top

/-! ## The two subtrees of the root in the heap -/

/-- A function of the tree which factors over the two subtrees of the root. -/
theorem integral_split {S : Type} [Fintype S] [DecidableEq S]
    {off : S → Option S × Option S → ℝ} (hoff : IsOff off) (t : S)
    (F : Option S → (ℕ → S → Off S) → ℝ) (_hF : ∀ o, Measurable (F o)) (hb : ∀ o η, ‖F o η‖ ≤ 1)
    (Φ : (ℕ → S → Off S) → ℝ) (hΦm : Measurable Φ)
    (hΦ : ∀ ξ, Φ ξ = F (ξ 0 t).1 (fun i => ξ (subIx 0 i)) * F (ξ 0 t).2 (fun i => ξ (subIx 1 i))) :
    ∫ ξ, Φ ξ ∂gwLaw off =
      ∑ c : Option S × Option S,
        off t c * ((∫ η, F c.1 η ∂gwLaw off) * (∫ η, F c.2 η ∂gwLaw off)) := by
  have : ∀ s, IsProbabilityMeasure (offOne off s) := isProb_offOne hoff
  have hlaw : gwLaw off = Measure.infinitePi fun _ : ℕ => Measure.pi (offOne off) := rfl
  set μ : Measure (S → Off S) := Measure.pi (offOne off) with hμ
  set P : Measure (ℕ → S → Off S) := Measure.infinitePi fun _ : ℕ => μ with hP
  rw [hlaw]
  have hglue : (μ.prod (P.prod P)).map glue = P := map_glue μ
  have h1 : ∫ ξ, Φ ξ ∂P = ∫ p, Φ (glue p) ∂(μ.prod (P.prod P)) := by
    conv_lhs => rw [← hglue]
    exact integral_map measurable_glue.aemeasurable hΦm.aestronglyMeasurable
  have h2 : ∀ p : (S → Off S) × (ℕ → S → Off S) × (ℕ → S → Off S),
      Φ (glue p) = F (p.1 t).1 p.2.1 * F (p.1 t).2 p.2.2 := fun p => by
    rw [hΦ, glue_zero, glue_left, glue_right]
  have hint : Integrable (fun p => Φ (glue p)) (μ.prod (P.prod P)) := by
    refine Integrable.of_bound (hΦm.comp measurable_glue).aestronglyMeasurable 1
      (ae_of_all _ fun p => ?_)
    rw [h2, norm_mul]
    exact (mul_le_mul (hb _ _) (hb _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [h1, integral_prod _ hint]
  have h3 : ∀ a : S → Off S, (∫ q, Φ (glue (a, q)) ∂(P.prod P)) =
      (fun c : Off S => (∫ η, F c.1 η ∂P) * (∫ η, F c.2 η ∂P)) (a t) := fun a => by
    simp only [h2]
    exact integral_prod_mul (F (a t).1) (F (a t).2)
  rw [integral_congr_ae (ae_of_all _ h3),
    ← integral_offOne hoff t (fun c : Off S => (∫ η, F c.1 η ∂P) * (∫ η, F c.2 η ∂P))]
  have hev := (measurePreserving_eval (offOne off) t)
  rw [← hev.map_eq]
  exact (integral_map hev.measurable.aemeasurable
    (measurable_of_countable
      (fun c : Off S => (∫ η, F c.1 η ∂P) * (∫ η, F c.2 η ∂P))).aestronglyMeasurable).symm

/-! ## The size of the tree -/

/-- The number of vertices of the tree. -/
noncomputable def size {S : Type} (t : S) (ξ : ℕ → S → Off S) : ℝ≥0∞ :=
  ∑' k, (gwType t ξ k).elim 0 fun _ => 1

theorem tsum_genSum {S : Type} (t : S) (ξ : ℕ → S → Off S) :
    (∑' n, ENNReal.ofReal (genSum t ξ (fun _ => 1) n)) = size t ξ := by
  have h : ∀ n, ENNReal.ofReal (genSum t ξ (fun _ => 1) n) =
      ∑' k, if gen k = n then (gwType t ξ k).elim 0 (fun _ => (1 : ℝ≥0∞)) else 0 := by
    intro n
    rw [tsum_eq_sum (s := genSet n) fun k hk => ite_eq_right fun h => hk ((mem_genSet k n).2 h)]
    unfold genSum
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by cases gwType t ξ k <;> simp]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ite_eq_left ((mem_genSet k n).1 hk)]
    cases gwType t ξ k <;> simp
  simp only [h]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun k => ?_
  rw [tsum_eq_single (gen k) fun n hn => ite_eq_right (Ne.symm hn), ite_eq_left rfl]

theorem size_split {S : Type} (t : S) (ξ : ℕ → S → Off S) :
    size t ξ = 1 + ((ξ 0 t).1.elim 0 (fun s => size s fun i => ξ (subIx 0 i)) +
      (ξ 0 t).2.elim 0 (fun s => size s fun i => ξ (subIx 1 i))) := by
  have hsub : ∀ w, w < 2 → (∑' j, (gwType t ξ (subIx w j)).elim 0 fun _ => (1 : ℝ≥0∞)) =
      (childOf w (ξ 0 t)).elim 0 (fun s => size s fun i => ξ (subIx w i)) := by
    intro w hw
    simp only [gwType_subIx t ξ w hw]
    cases childOf w (ξ 0 t) with
    | none => simp
    | some s => rfl
  unfold size
  rw [← splitEquiv.tsum_eq fun k => (gwType t ξ k).elim 0 fun _ => (1 : ℝ≥0∞),
    Summable.tsum_sum ENNReal.summable ENNReal.summable,
    Summable.tsum_sum ENNReal.summable ENNReal.summable]
  congr 1
  · rw [tsum_eq_single () fun b hb => (hb rfl).elim]
    simp only [splitEquiv_apply, splitFun, Sum.elim_inl, gwType_zero, Option.elim_some]
  · simp only [splitEquiv_apply, splitFun, Sum.elim_inr, Sum.elim_inl]
    rw [hsub 0 (by omega), hsub 1 (by omega)]
    rfl

theorem measurable_size {S : Type} [Finite S] (t : S) : Measurable (size (S := S) t) :=
  Measurable.tsum fun k => measurable_gwType_comp t k fun o => o.elim 0 fun _ => 1

theorem measurable_expNeg (z : ℝ) : Measurable (expNeg z) :=
  Measurable.ite (measurableSet_singleton ⊤) measurable_const
    (Real.measurable_exp.comp (measurable_const.mul ENNReal.measurable_toReal))

theorem expNeg_nonneg (z : ℝ) (X : ℝ≥0∞) : 0 ≤ expNeg z X := by
  unfold expNeg
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem expNeg_le_one {z : ℝ} (hz : 0 ≤ z) (X : ℝ≥0∞) : expNeg z X ≤ 1 := by
  unfold expNeg
  split_ifs
  · exact zero_le_one
  · rw [Real.exp_le_one_iff]
    have := mul_nonneg hz (ENNReal.toReal_nonneg (a := X))
    linarith

theorem expNeg_zero (z : ℝ) : expNeg z 0 = 1 := by simp [expNeg]

theorem expNeg_one (z : ℝ) : expNeg z 1 = Real.exp (-z) := by simp [expNeg]

theorem expNeg_add (z : ℝ) (X Y : ℝ≥0∞) : expNeg z (X + Y) = expNeg z X * expNeg z Y := by
  unfold expNeg
  by_cases hX : X = ⊤
  · simp [hX]
  by_cases hY : Y = ⊤
  · simp [hY]
  rw [ite_eq_right (ENNReal.add_ne_top.2 ⟨hX, hY⟩), ite_eq_right hX, ite_eq_right hY, ENNReal.toReal_add hX hY,
    ← Real.exp_add]
  ring_nf

end GWTree

open GWTree

theorem GWFixStmt_holds : GWFixStmt := by
  intro S _ _ off hoff z hz t
  have : ∀ s, IsProbabilityMeasure (offOne off s) := isProb_offOne hoff
  have : IsProbabilityMeasure (gwLaw off) := by
    have hlaw : gwLaw off = Measure.infinitePi fun _ : ℕ => Measure.pi (offOne off) := rfl
    rw [hlaw]
    infer_instance
  set F : Option S → (ℕ → S → Off S) → ℝ := fun o η => o.elim 1 fun s => expNeg z (size s η)
    with hF
  have hFm : ∀ o, Measurable (F o) := by
    rintro (_ | s)
    · exact measurable_const
    · exact (measurable_expNeg z).comp (measurable_size s)
  have hFb : ∀ o η, ‖F o η‖ ≤ 1 := by
    rintro (_ | s) η
    · simp [hF]
    · simp only [hF, Option.elim_some]
      rw [Real.norm_of_nonneg (expNeg_nonneg _ _)]
      exact expNeg_le_one hz _
  have hi : ∀ s, Integrable (fun η => expNeg z (size s η)) (gwLaw off) := fun s =>
    Integrable.of_bound (hFm (some s)).aestronglyMeasurable 1 (ae_of_all _ fun η => hFb (some s) η)
  have hq : ∀ s, gwQ off z s = 1 - ∫ η, expNeg z (size s η) ∂gwLaw off := by
    intro s
    unfold gwQ
    simp only [tsum_genSum]
    rw [integral_sub (integrable_const _) (hi s)]
    simp
  have hG : ∀ o : Option S, (∫ η, F o η ∂gwLaw off) = 1 - o.elim 0 (gwQ off z) := by
    rintro (_ | s)
    · simp [hF]
    · simp only [hF, Option.elim_some, hq]
      ring
  have h0 : 0 ≤ ∫ η, expNeg z (size t η) ∂gwLaw off :=
    integral_nonneg fun η => expNeg_nonneg _ _
  have h1 : ∫ η, expNeg z (size t η) ∂gwLaw off ≤ 1 := by
    have := integral_mono (hi t) (integrable_const (1 : ℝ)) fun η => expNeg_le_one hz _
    simpa using this
  refine ⟨by rw [hq]; linarith, by rw [hq]; linarith, ?_⟩
  have hsplit := integral_split hoff t F hFm hFb (fun ξ => F (ξ 0 t).1 (fun i => ξ (subIx 0 i)) *
    F (ξ 0 t).2 (fun i => ξ (subIx 1 i))) ?_ (fun ξ => rfl)
  · have hrec : ∀ ξ : ℕ → S → Off S, expNeg z (size t ξ) = Real.exp (-z) *
        (F (ξ 0 t).1 (fun i => ξ (subIx 0 i)) * F (ξ 0 t).2 (fun i => ξ (subIx 1 i))) := by
      intro ξ
      rw [size_split, expNeg_add, expNeg_add, expNeg_one]
      have h : ∀ (o : Option S) (η : ℕ → S → Off S),
          expNeg z (o.elim 0 fun s => size s η) = F o η := by
        rintro (_ | s) η
        · exact expNeg_zero z
        · rfl
      rw [h, h]
    have h2 : ∫ η, expNeg z (size t η) ∂gwLaw off = Real.exp (-z) * gwG off (gwQ off z) t := by
      rw [integral_congr_ae (ae_of_all _ hrec), integral_const_mul, hsplit]
      simp only [hG, gwG]
    rw [hq, h2]
  · have hmeas : ∀ (w : ℕ) (g : Off S → Option S),
        Measurable fun ξ : ℕ → S → Off S => F (g (ξ 0 t)) (fun i => ξ (subIx w i)) := by
      intro w g
      have hsh : Measurable fun ξ : ℕ → S → Off S => fun i => ξ (subIx w i) :=
        Measurable.of_eval fun i => measurable_pi_apply _
      have h2 : Measurable fun p : Off S × (ℕ → S → Off S) => F (g p.1) p.2 :=
        measurable_from_prod_countable_right fun c => hFm (g c)
      exact h2.comp (((measurable_pi_apply t).comp (measurable_pi_apply 0)).prodMk hsh)
    exact (hmeas 0 Prod.fst).mul (hmeas 1 Prod.snd)

end ArwHighDim.Seeded
