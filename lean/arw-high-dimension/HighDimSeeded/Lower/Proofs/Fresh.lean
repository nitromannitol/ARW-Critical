/-
After the weak stabilization the unused instructions and coins are fresh (o.318, o.333). Split
over the state, the counts and the visited set: the part with given values reads only the
instructions and coins below the counts (`Shared/HoldLocal`), so `FixedFreshStmt` applies.
-/
import HighDimSeeded.Lower.Proofs.Shared.HoldLocal
import HighDimSeeded.Lower.Proofs.FixedFresh
import HighDimSeeded.Proofs.MeasW

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

open LowerCut

theorem FreshStmt_of (least : LeastStmt) (meas : MeasStmt) : FreshStmt := by
  intro d n lam r p hd hlam hr hp α S f hf vis hvis
  set μ := lawT d n lam r p with hμ
  have hex : ∀ᵐ κ ∂μ, ∃ l, LegalW tstep Set.univ ↑S α κ l ∧ StableW tstep Set.univ ↑S α κ l :=
    (least d n lam r p hd hlam hr hp α S).mono fun κ ⟨l, h1, h2, _⟩ => ⟨l, h1, h2⟩
  set A : Conf (Torus d n) × (Torus d n → ℕ) × (Torus d n → Bool) → Set (KEnvV (Torus d n) d) :=
    fun i => {κ | (∃ l, LegalW tstep Set.univ ↑S α κ l ∧ StableW tstep Set.univ ↑S α κ l) ∧
      holdT α S κ = (i.1, i.2.1) ∧ vis κ = i.2.2} with hA
  have hm : ∀ i, MeasurableSet (A i) := by
    intro i
    have h1 := (MeasWStmt_holds (Torus d n) d tstep Set.univ ↑S α).1
    have h2 := (meas d n α 0 S 0 0).2.2.2.2.2 i.1 i.2.1
    have h3 : MeasurableSet {κ | vis κ = i.2.2} := by
      have : {κ | vis κ = i.2.2}
          = ⋂ x, {κ | (κ ∈ visT α S x) ↔ i.2.2 x = true} := by
        ext κ
        rw [Set.mem_iInter]
        change vis κ = i.2.2 ↔ ∀ x, (κ ∈ visT α S x ↔ i.2.2 x = true)
        refine ⟨fun h x => by rw [← h, hvis], fun h => funext fun x => ?_⟩
        rw [Bool.eq_iff_iff, hvis]
        exact h x
      rw [this]
      refine MeasurableSet.iInter fun x => ?_
      have hv := (meas d n α 0 S 0 x).1
      cases i.2.2 x
      · simp only [Bool.false_eq_true, iff_false]
        exact hv.compl
      · simp only [iff_true]
        exact hv
    exact h1.inter (h2.inter h3)
  have hdis : Pairwise (Function.onFun Disjoint A) := by
    intro i i' h
    refine Set.disjoint_left.2 fun κ h1 h2 => h ?_
    have e1 := h1.2.1.symm.trans h2.2.1
    have e2 := h1.2.2.symm.trans h2.2.2
    rw [Prod.mk.injEq] at e1
    exact Prod.ext e1.1 (Prod.ext e1.2 e2)
  have hsplit : ∀ F : KEnvV (Torus d n) d → ℝ≥0∞, ∫⁻ κ, F κ ∂μ = ∑' i, ∫⁻ κ in A i, F κ ∂μ := by
    intro F
    have hc : ∀ᵐ κ ∂μ, κ ∈ ⋃ i, A i := hex.mono fun κ h =>
      Set.mem_iUnion.2 ⟨((holdT α S κ).1, (holdT α S κ).2, vis κ), h, rfl, rfl⟩
    rw [← lintegral_iUnion hm hdis, Measure.restrict_eq_self_of_ae_mem hc]
  rw [hsplit, hsplit]
  refine tsum_congr fun i => ?_
  have hdep : ∀ κ κ' : KEnvV (Torus d n) d, κ'.1.1 = κ.1.1 →
      AgreeBelow i.2.1 (insOf κ) (insOf κ') → κ ∈ A i → κ' ∈ A i := by
    rintro κ κ' h1 h2 ⟨h3, h4, h5⟩
    have h := holdT_below α S h3 h1 (by rwa [h4])
    refine ⟨h.1, h.2.1.trans h4, ?_⟩
    rw [← h5]
    funext x
    rw [Bool.eq_iff_iff, hvis, hvis]
    exact h.2.2 x
  have hL : ∫⁻ κ in A i, f (holdT α S κ).1 (vis κ) (shiftK κ (holdT α S κ).2) ∂μ
      = ∫⁻ κ in A i, f i.1 i.2.2 (shiftK κ i.2.1) ∂μ :=
    setLIntegral_congr_fun (hm i) fun κ h => by rw [h.2.1, h.2.2]
  have hR : ∫⁻ κ in A i, (∫⁻ κ', f (holdT α S κ).1 (vis κ) (κ'.1.2, κ'.2) ∂μ) ∂μ
      = ∫⁻ _ in A i, (∫⁻ κ', f i.1 i.2.2 (insOf κ') ∂μ) ∂μ :=
    setLIntegral_congr_fun (hm i) fun κ h => by
      rw [h.2.1, h.2.2]
      rfl
  rw [hL, hR, setLIntegral_const, mul_comm]
  exact FixedFreshStmt_holds d n lam r p hd hlam hr hp i.2.1 (A i) (hm i) hdep _ (hf _ _)

end ArwHighDim.Seeded.Lower
