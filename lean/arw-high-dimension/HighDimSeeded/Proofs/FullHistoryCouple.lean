import HighDimSeeded.UpperPieces
import HighDimSeeded.Proofs.BranchLaplace
import HighDimSeeded.Proofs.Shared.Index

/-! Full and truncated history agree when no far pair of retained vertices meets. -/

open MeasureTheory ArwMonotonicity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace FullHistory

export Index (gen_parent gen_iterate gen_eq_zero below_zero top_top alive_zero retained_of_alive)

variable {d : ℕ}

/-! ## The exploration -/

variable (seed : Bool) (h : ℕ∞) (ω : Marks d)

lemma alive_pos {k : ℕ} (hk : k ≠ 0) :
    (data seed h ω k).1 = ((data seed h ω (parent k)).1 && (ω k).2.2.2 &&
      decide (childNo k + (ω (parent k)).2.1.toNat < 1 + (data seed h ω (parent k)).2.toNat)) := by
  conv_lhs => rw [data]
  simp only [dite_eq_right hk]

/-- The earlier visits which the vertex `k` consults. -/
noncomputable def prior (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun j =>
    (data seed h ω j).1 = true ∧ Below (top h k) j ∧ pos ω j = pos ω k

lemma old_eq (k : ℕ) : (data seed h ω k).2 =
    if hp : (prior seed h ω k).Nonempty then (ω ((prior seed h ω k).max' hp)).2.1
    else if seed && k == 0 then false else (ω k).2.2.1 := by
  have e : (((Finset.range k).attach.filter fun j =>
      (data seed h ω j.1).1 = true ∧ Below (top h k) j.1 ∧ pos ω j.1 = pos ω k).map
      ⟨Subtype.val, Subtype.val_injective⟩) = prior seed h ω k := by
    ext j
    simp [prior]
    tauto
  conv_lhs => rw [data]
  dsimp only
  rw [e]

/-! ## The coupling -/

variable (n : ℕ)

lemma data_full (far : ∀ j k, j < k → Retained ω j → Retained ω k → pos ω j = pos ω k →
    Below (top (n : ℕ∞) k) j) (k : ℕ) :
    (data false ⊤ ω k).1 = (data false n ω k).1 ∧
      ((data false n ω k).1 = true → data false ⊤ ω k = data false n ω k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h1 : (data false ⊤ ω k).1 = (data false n ω k).1 := by
      rcases eq_or_ne k 0 with rfl | hk
      · rw [alive_zero, alive_zero]
      have hp := ih (parent k) (by unfold parent; omega)
      rw [alive_pos false ⊤ ω hk, alive_pos false n ω hk]
      cases hb : (data false n ω (parent k)).1
      · rw [hp.1, hb]
        simp
      · rw [hp.2 hb, hb]
    refine ⟨h1, fun ha => Prod.ext h1 ?_⟩
    have e : prior false ⊤ ω k = prior false n ω k := by
      refine Finset.filter_congr fun j hj => ?_
      rw [(ih j (Finset.mem_range.1 hj)).1, top_top]
      refine and_congr_right fun hja => ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨below_zero j, h.2⟩⟩
      exact far j k (Finset.mem_range.1 hj) (retained_of_alive _ _ _ _ hja)
        (retained_of_alive _ _ _ _ ha) h.2
    rw [old_eq, old_eq, e]

open scoped Classical in
lemma counts_eq (far : ∀ j k, j < k → Retained ω j → Retained ω k → pos ω j = pos ω k →
    Below (top (n : ℕ∞) k) j) :
    newCount false ⊤ ω = newCount false (n : ℕ∞) ω ∧
      jumpTotal false ⊤ ω = jumpTotal false (n : ℕ∞) ω := by
  have ha (k : ℕ) : Alive false ⊤ ω k ↔ Alive false n ω k := by
    unfold Alive
    rw [(data_full ω n far k).1]
  constructor
  · refine tsum_congr fun k => ?_
    refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    rw [ha]
    refine and_congr_right fun hk => forall₂_congr fun j hj => ?_
    rw [ha, top_top]
    refine imp_congr_right fun hja => ⟨fun h _ => h (below_zero j), fun h _ hpos => ?_⟩
    exact h (far j k hj (retained_of_alive _ _ _ _ hja) (retained_of_alive _ _ _ _ hk) hpos) hpos
  · refine tsum_congr fun k => ?_
    by_cases hk : Alive false n ω k
    · rw [ite_eq_left ((ha k).2 hk), ite_eq_left hk]
      unfold emitted
      rw [(data_full ω n far k).2 hk]
    · rw [ite_eq_right (mt (ha k).1 hk), ite_eq_right hk]

/-! ## Measurability -/

lemma retained_congr {ω ω' : Marks d} (k : ℕ) (hω : ∀ j ≤ k, (ω j).2.2.2 = (ω' j).2.2.2) :
    Retained ω k ↔ Retained ω' k := by
  refine forall₂_congr fun m _ => ?_
  rw [hω _ (Index.iterate_parent_le m k)]

open scoped Classical in
lemma measurable_retained (k : ℕ) :
    Measurable fun ω : Marks d => if Retained ω k then (1 : ℝ≥0∞) else 0 := by
  refine BranchLaplace.measurable_of_agree _ k fun ω ω' hω => ?_
  exact ite_congr (propext (retained_congr k fun j hj => by rw [hω j hj]))
    (fun _ => rfl) fun _ => rfl

lemma measurableSet_retained (k : ℕ) : MeasurableSet {ω : Marks d | Retained ω k} := by
  classical
  have := measurable_retained (d := d) k (measurableSet_singleton 1)
  simpa [Set.preimage] using this

open scoped Classical in
lemma measurable_farHit (j k : ℕ) :
    Measurable fun ω : Marks d => if FarHit n ω j k then (1 : ℝ≥0∞) else 0 := by
  refine BranchLaplace.measurable_of_agree _ (max j k) fun ω ω' hω => ?_
  have hj : ∀ i ≤ j, ω i = ω' i := fun i hi => hω i (hi.trans (le_max_left _ _))
  have hk : ∀ i ≤ k, ω i = ω' i := fun i hi => hω i (hi.trans (le_max_right _ _))
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  unfold FarHit
  rw [retained_congr j fun i hi => by rw [hj i hi], retained_congr k fun i hi => by rw [hk i hi],
    (BranchLaplace.agree_pos_data false ⊤ ω ω' j hj).1,
    (BranchLaplace.agree_pos_data false ⊤ ω ω' k hk).1]

/-! ## Names that other files use -/

lemma iterate_gen (k : ℕ) : parent^[gen k] k = 0 := Index.iterate_parent_gen k

lemma iterate_le (m k : ℕ) : parent^[m] k ≤ k := Index.iterate_parent_le m k

end FullHistory

open FullHistory in
theorem FullHistoryCoupleStmt_holds : FullHistoryCoupleStmt := by
  classical
  intro d h
  refine ⟨Measurable.tsum measurable_retained,
    Measurable.tsum fun z => measurable_farHit h z.1 z.2, fun ω => ⟨fun h' => ?_,
    fun h0 => ?_⟩⟩
  · constructor
    · refine ENNReal.tsum_le_tsum fun k => ?_
      by_cases hk : Alive false h' ω k
      · rw [ite_eq_left (retained_of_alive _ _ _ _ hk)]
        split_ifs <;> simp
      · rw [ite_eq_right fun hh => hk hh.1]
        exact zero_le
    · unfold retN
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun k => ?_
      by_cases hk : Alive false h' ω k
      · rw [ite_eq_left hk, ite_eq_left (retained_of_alive _ _ _ _ hk), mul_one]
        have : emitted false h' ω k ≤ 2 := by
          unfold emitted
          have := Bool.toNat_le (data false h' ω k).2
          omega
        exact_mod_cast this
      · rw [ite_eq_right hk]
        exact zero_le
  · refine counts_eq ω h fun j k hjk hj hk hpos => ?_
    by_contra hB
    have := ENNReal.tsum_eq_zero.1 h0 (j, k)
    rw [ite_eq_left (show FarHit h ω j k from ⟨hjk, hj, hk, hB, hpos⟩)] at this
    exact one_ne_zero this

end ArwHighDim.Seeded
