/-
(R1) is exact: the sleeper bit at a site of `C` which the weak stabilization does not visit was
never read. It may be drawn again, and then its centred value averages to zero.
-/
import HighDimSeeded.Lower.Pieces3
import HighDimSeeded.Lower.Proofs.Shared.Centred
import ArwDensity.StackProb

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

open Centred TreeLaw

theorem R1ExactPiece_holds : R1ExactPiece := by
  classical
  intro abel meas unread d n lam r p hd hlam hr hp α S F C j hwf hj
  have hjS : j ∉ S := Finset.disjoint_left.1 hwf.2 hj
  have hc := isProbabilityMeasure_coin hr
  have hI : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have hμ : IsProbabilityMeasure (lawT d n lam r p) := by
    unfold lawT lawKV
    infer_instance
  -- the integrand reads only which sites are occupied and which are visited
  let vis : KEnvV (Torus d n) d → Torus d n → Bool := fun κ x => decide (κ ∈ visT α S x)
  have hvis : ∀ κ x, vis κ x = true ↔ κ ∈ visT α S x := fun κ x => decide_eq_true_iff
  let occ : KEnvV (Torus d n) d → Torus d n → Bool := fun κ => occW (holdT α S κ).1
  let g : (Torus d n → Bool) → (Torus d n → Bool) → ℝ := fun o v =>
    (∏ i ∈ F, if v i = true then (1 : ℝ) else 0) *
      ∏ x ∈ C, ((if o x = true then (1 : ℝ) else 0) - r)
  let k : (Torus d n → Bool) → (Torus d n → Bool) → ℝ := fun o v =>
    if v j = true then 0 else g o v
  have hg : ∀ κ, (∏ i ∈ F, ind (visT α S i) κ) * ∏ x ∈ C, (ind (occT α S x) κ - r)
      = g (occ κ) (vis κ) := by
    intro κ
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
      (Finset.prod_congr rfl fun x _ => ?_)
    · by_cases h : κ ∈ visT α S i <;> simp [ind, vis, h]
    · by_cases h : occW (holdT α S κ).1 x = true <;> simp [ind, occT, occ, h]
  have hgk : ∀ o v, |g o v| ≤ 1 := by
    intro o v
    simp only [g]
    rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
    refine (mul_le_mul
      (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_)
      (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun x _ => ?_)
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · split_ifs <;> simp
    · rw [abs_le]
      split_ifs <;> constructor <;> linarith [hr.1, hr.2]
  have hk1 : ∀ o v, |k o v| ≤ 1 := by
    intro o v
    simp only [k]
    split_ifs
    · simp
    · exact hgk o v
  have hvm : Measurable vis := by
    refine Measurable.of_eval fun x => measurable_to_bool ?_
    have e : (fun κ => vis κ x) ⁻¹' {true} = visT α S x := by
      ext κ
      exact hvis κ x
    rw [e]
    exact (meas d n α 0 S j x).1
  have hom : Measurable occ :=
    Measurable.of_eval fun x => measurable_to_bool (meas d n α 0 S j x).2.1
  have hpair : Measurable fun κ => (occ κ, vis κ) := hom.prodMk hvm
  have hRm : Measurable fun κ => g (occ κ) (vis κ) :=
    (Measurable.of_discrete (f := fun q : (Torus d n → Bool) × (Torus d n → Bool) =>
      g q.1 q.2)).comp hpair
  have hKm : Measurable fun κ => k (occ κ) (vis κ) :=
    (Measurable.of_discrete (f := fun q : (Torus d n → Bool) × (Torus d n → Bool) =>
      k q.1 q.2)).comp hpair
  have hKint : Integrable (fun κ => k (occ κ) (vis κ)) (lawT d n lam r p) :=
    Integrable.of_bound hKm.aestronglyMeasurable 1
      (ae_of_all _ fun κ => (Real.norm_eq_abs _).le.trans (hk1 _ _))
  have hRint : Integrable (fun κ => g (occ κ) (vis κ)) (lawT d n lam r p) :=
    Integrable.of_bound hRm.aestronglyMeasurable 1
      (ae_of_all _ fun κ => (Real.norm_eq_abs _).le.trans (hgk _ _))
  have hnn : ∀ o v, 0 ≤ k o v + 1 := fun o v => by linarith [(abs_le.1 (hk1 o v)).1]
  -- the bit at `j` is unread, so `k` has mean zero
  have h0 : ∫ κ, k (occ κ) (vis κ) ∂lawT d n lam r p = 0 := by
    have U := unread d n lam r p hd hlam hr hp α S vis hvis
      (fun c v => ENNReal.ofReal (k (occW c) v + 1))
    have inner : ∀ κ : KEnvV (Torus d n) d,
        ∫⁻ κ', ENNReal.ofReal (k (occW fun x => if vis κ x = true then (holdT α S κ).1 x
          else if κ'.1.1 x = true then none else some 0) (vis κ) + 1) ∂lawT d n lam r p = 1 := by
      intro κ
      let o : (Torus d n → Bool) → Torus d n → Bool := fun b =>
        occW fun x => if vis κ x = true then (holdT α S κ).1 x
          else if b x = true then none else some 0
      have hb : MeasurePreserving (fun κ' : KEnvV (Torus d n) d => κ'.1.1)
          (lawT d n lam r p) (Measure.infinitePi fun _ : Torus d n => coin r) := by
        unfold lawT lawKV
        exact measurePreserving_fst.comp measurePreserving_fst
      have hmean : ∫ b, k (o b) (vis κ) ∂Measure.infinitePi (fun _ : Torus d n => coin r)
          = 0 := by
        by_cases hv : vis κ j = true
        · simp [k, hv]
        have hoj : ∀ b, o b j = b j := by
          intro b
          cases hbj : b j <;> simp [o, occW, hv, hbj]
        have e : ∀ b, k (o b) (vis κ) = ((if b j = true then (1 : ℝ) else 0) - r) *
            ((∏ i ∈ F, if vis κ i = true then (1 : ℝ) else 0) *
              ∏ x ∈ C.erase j, ((if o b x = true then (1 : ℝ) else 0) - r)) := by
          intro b
          simp only [k, ite_eq_right hv, g]
          rw [← Finset.mul_prod_erase C _ hj, mul_left_comm, hoj]
        simp_rw [e]
        refine integral_centred_pi hr j _ fun b t => ?_
        refine congrArg _ (Finset.prod_congr rfl fun x hx => ?_)
        have hxj : x ≠ j := Finset.ne_of_mem_erase hx
        simp only [o, occW, Function.update_of_ne hxj]
      have hmap := lintegral_map (μ := lawT d n lam r p)
        (f := fun b => ENNReal.ofReal (k (o b) (vis κ) + 1)) Measurable.of_discrete hb.measurable
      rw [hb.map_eq] at hmap
      refine hmap.symm.trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
        (ae_of_all _ fun b => hnn _ _), integral_add Integrable.of_finite (integrable_const _),
        hmean]
      simp
    have h1 : ∫⁻ κ, ENNReal.ofReal (k (occ κ) (vis κ) + 1) ∂lawT d n lam r p = 1 := by
      refine U.trans ?_
      simp only [inner, lintegral_const, measure_univ, mul_one]
    have h2 : ∫ κ, (k (occ κ) (vis κ) + 1) ∂lawT d n lam r p = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun κ => hnn _ _)
        (hKm.add_const 1).aestronglyMeasurable, h1, ENNReal.toReal_one]
    rw [integral_add hKint (integrable_const _)] at h2
    simpa using h2
  -- off the event that `j` is visited with `j` held, `j` is not visited at all
  have e : (fun κ => ind (visT α (insert j S) j) κ * (∏ i ∈ F, ind (visT α S i) κ) *
        ∏ x ∈ C, (ind (occT α S x) κ - r))
      =ᵐ[lawT d n lam r p] fun κ => g (occ κ) (vis κ) - k (occ κ) (vis κ) := by
    filter_upwards [abel d n lam r p hd hlam hr hp α S j hjS] with κ hκ
    rw [mul_assoc, hg]
    by_cases h : κ ∈ visT α (insert j S) j
    · have hv : vis κ j = true := (hvis κ j).2 (((hκ.2 h).2 j).2 (Or.inl h))
      simp [ind, h, k, hv]
    · have hv : ¬ vis κ j = true := fun hv => h (((hκ.1 h).2 j).1 ((hvis κ j).1 hv))
      simp [ind, h, k, hv]
  unfold Lf
  rw [integral_congr_ae e, integral_sub hRint hKint, h0, sub_zero]
  exact integral_congr_ae (ae_of_all _ hg)

end ArwHighDim.Seeded.Lower
