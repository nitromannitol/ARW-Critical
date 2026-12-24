/-
The exact probability of a two-step first return (`d4:lem:expansion`, l.259-260): the return from
a held state with unused stacks, averaged over the state which the releases leave.
-/
import HighDimSeeded.Proofs.Shared.RetPath
import HighDimSeeded.Proofs.Shared.RetReduce

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace TwoRet

variable {d : ℕ}

private theorem phi_nonneg {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (η : Site d → Option ℕ) (v : Site d) :
    0 ≤ Sq_phi d lam p η v := by
  have hu0 := (Sq_uOf_pos lam hlam).le
  have hτ0 := (Sq_tau_pos d hd).le
  have hu1 : uOf lam ≤ 1 := by
    unfold uOf
    linarith [Sq_sOf_nonneg lam hlam]
  have hτ1 : tauOf d ≤ 1 := by linarith [Sq_tau_le d hd]
  have h1 : uOf lam * p * tauOf d ≤ 1 :=
    (mul_le_of_le_one_right (mul_nonneg hu0 hp.1) hτ1).trans
      ((mul_le_of_le_one_right hu0 hp.2).trans hu1)
  have h2 : 0 ≤ 1 - uOf lam * p * tauOf d := by linarith
  have hp0 := hp.1
  unfold Sq_phi
  positivity

/-- The weak stabilization with `v` held ends in the state after the first part of the release
list. -/
private theorem holdK_eq (hL : LeastWStmt) {κ : KEnv d} (hκ : WalkBounded κ) (v : Site d) :
    (holdK nbr Set.univ {v} (δ₀ d) κ).1 = relSt κ (relList v κ 0) := by
  have hleg : LegalW nbr Set.univ {v} (δ₀ d) κ (relList v κ 0) := by
    have key : ∀ l : List (Site d), l = relExt {v} κ [] → ∀ (k : ℕ) (hk : k < l.length),
        keepsW {v} l[k] < actives ((runListK nbr (δ₀ d) κ (l.take k)).1 l[k]) := by
      intro l hl k hk
      unfold relExt at hl
      split_ifs at hl with h
      · rw [List.nil_append] at hl
        subst hl
        simpa using h.choose_spec.1 k hk
      · subst hl
        exact absurd hk (by simp)
    exact fun k hk => ⟨Set.mem_univ _, key _ rfl k hk⟩
  have hstab : StableW nbr Set.univ {v} (δ₀ d) κ (relList v κ 0) :=
    fun x _ => RetReduce.stable_relList hκ v 0 x
  rw [(hL (Site d) d nbr Set.univ {v} (δ₀ d) κ _ hleg hstab).2.1]
  rfl

end TwoRet

open TwoRet in
theorem TwoRetStmt_holds : TwoRetStmt := by
  classical
  intro hL _ F d lam r p hd hlam hr hp hfin v
  obtain ⟨E, hE⟩ : ∃ E : Set ((Site d → Option ℕ) × ((Site d → ℕ → Instr d) ×
      (Site d → ℕ → Bool))),
      E = {z | HeldState v z.1 ∧ ∃ e : Fin d × Bool, RetFrom z.1 z.2 v {nbr v e}} := ⟨_, rfl⟩
  have hEm : letI : MeasurableSpace (Option ℕ) := ⊤
      MeasurableSet E := by
    let : MeasurableSpace (Option ℕ) := ⊤
    have h1 : MeasurableSet {z : (Site d → Option ℕ) × ((Site d → ℕ → Instr d) ×
        (Site d → ℕ → Bool)) | HeldState v z.1} :=
      measurable_fst (RetReduce.measurableSet_heldState v)
    have h2 : MeasurableSet (⋃ e : Fin d × Bool, {z : (Site d → Option ℕ) ×
        ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) | RetFrom z.1 z.2 v {nbr v e}}) :=
      MeasurableSet.iUnion fun e => RetReduce.measurableSet_retFrom v {nbr v e}
    have h3 := h1.inter h2
    rw [hE]
    simpa only [Set.ofPred_and, Set.ofPred_exists] using h3
  have hae : {κ : KEnv d | TwoRet v 0 κ} =ᵐ[lawK d lam r p]
      {κ | (relSt κ (relList v κ 0), kShift κ (relCount v κ 0)) ∈ E} := by
    refine Filter.eventuallyEqSet_iff.2 (hfin.mono fun κ hκ => ?_)
    rw [hE]
    simp only [Set.mem_ofPred_eq, TwoRet, RetReduce.held_iff_heldState hκ,
      RetReduce.retAt_iff hκ]
  rw [measureReal_congr hae, RetReduce.real_past_fresh F hd hlam hr hp hfin v 0 E hEm]
  refine integral_congr_ae (hfin.mono fun κ hκ => ?_)
  dsimp only
  by_cases hH : Held v 0 κ
  swap
  · have h0 : {ξ | (relSt κ (relList v κ 0), ξ) ∈ E} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ξ h => hH ?_
      rw [hE] at h
      exact (RetReduce.held_iff_heldState hκ v 0).2 h.1
    rw [h0, measureReal_empty, ite_eq_right hH]
  have hS := (RetReduce.held_iff_heldState hκ v 0).1 hH
  have h1 : {ξ | (relSt κ (relList v κ 0), ξ) ∈ E} =
      {ξ | ∃ e, RetFrom (relSt κ (relList v κ 0)) ξ v {nbr v e}} := by
    ext ξ
    simp [hE, hS]
  rw [ite_eq_left hH, h1, measureReal_def, Sq_twoStep lam p hd hlam hp _ v hS,
    ENNReal.toReal_ofReal (phi_nonneg hd hlam hp _ v), holdK_eq hL hκ v]
  rfl

end ArwHighDim.Seeded
