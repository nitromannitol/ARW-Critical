/-
Up to the exit the full history and the depth `h` give the same tree (l.200-201). Outside the event
of `CoupleGoal`, the two trees agree through the generation `n` as soon as one of them has at most
`D^B` vertices before that generation, since the existence of a vertex is read from the data of its
parent. Up to the first exit there are at most `2^h + D^{a₀} D^{m₀} ≤ D^B` such vertices.
-/
import HighDimSeeded.UpperPieces
import HighDimSeeded.Proofs.BranchLaplace

set_option autoImplicit false

open Filter MeasureTheory ArwMonotonicity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace CoupleExitProof

variable {d : ℕ}

/-- No vertex among the first `N` of the tree of depth `h` has different data with full history. -/
def Agreed (ω : Marks d) (h N : ℕ) : Prop :=
  ∀ v, Alive true (h : ℕ∞) ω v → rankA true (h : ℕ∞) ω v < N → data true ⊤ ω v = data true h ω v

lemma Ntr_le (s : ℕ∞) (ω : Marks d) (m : ℕ) : Ntr s ω m ≤ 2 ^ m := by
  classical
  refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
  rw [genSet, Nat.card_Ico, pow_succ]
  have := Nat.one_le_two_pow (n := m)
  omega

lemma Ntr_congr {s t : ℕ∞} {ω : Marks d} {m : ℕ}
    (h : ∀ v, gen v = m → (Alive true s ω v ↔ Alive true t ω v)) : Ntr s ω m = Ntr t ω m := by
  classical
  unfold Ntr
  refine congrArg _ (Finset.filter_congr fun v hv => h v ?_)
  have h1 := VStep.gen_lt_iff v m
  have h2 := VStep.gen_lt_iff v (m + 1)
  rw [genSet, Finset.mem_Ico] at hv
  omega

/-- The rank of a vertex of the generation `n` is below the number of vertices up to `n`. -/
lemma rankA_lt (s : ℕ∞) (ω : Marks d) (p : ℕ) (hp : Alive true s ω p) :
    rankA true s ω p < ∑ m ∈ Finset.range (gen p + 1), Ntr s ω m := by
  classical
  have hmem : ∀ j, gen j ≤ gen p → Alive true s ω j → j ∈ (Finset.range (gen p + 1)).biUnion
      fun m => (genSet m).filter fun k => Alive true s ω k := by
    intro j hj ha
    refine Finset.mem_biUnion.2 ⟨gen j, Finset.mem_range.2 (by omega),
      Finset.mem_filter.2 ⟨?_, ha⟩⟩
    have h1 := VStep.gen_lt_iff j (gen j)
    have h2 := VStep.gen_lt_iff j (gen j + 1)
    rw [genSet, Finset.mem_Ico]
    omega
  refine lt_of_lt_of_le (Finset.card_lt_card ?_) (Finset.card_biUnion_le
    (s := Finset.range (gen p + 1)) (t := fun m => (genSet m).filter fun k => Alive true s ω k))
  refine ⟨fun j hj => ?_, fun hsub => ?_⟩
  · rw [Finset.mem_filter, Finset.mem_range] at hj
    have hle : j + 1 ≤ p + 1 := Nat.succ_le_succ hj.1.le
    refine hmem j ?_ hj.2
    simpa only [gen, Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) hle
  · have := hsub (hmem p le_rfl hp)
    exact lt_irrefl _ (Finset.mem_range.1 (Finset.mem_filter.1 this).1)

/-- The trees agree through the generation `n` if one of them is small before `n`. -/
lemma agree {ω : Marks d} {h N : ℕ} (hA : Agreed ω h N) (s : ℕ∞) (hs : s = ⊤ ∨ s = h) (n : ℕ)
    (hn : ∑ m ∈ Finset.range n, Ntr s ω m ≤ N) :
    ∀ v, gen v ≤ n → (Alive true ⊤ ω v ↔ Alive true (h : ℕ∞) ω v) := by
  have key : ∀ k ≤ n, ∀ v, gen v ≤ k → (Alive true ⊤ ω v ↔ Alive true (h : ℕ∞) ω v) := by
    intro k
    induction k with
    | zero =>
      intro _ v hv
      have h1 := (VStep.gen_lt_iff v 1).2 (by omega)
      have : v = 0 := by omega
      subst this
      exact iff_of_true (BranchLaplace.alive_zero _ _ _) (BranchLaplace.alive_zero _ _ _)
    | succ k ih =>
      intro hk v hv
      have ih' := ih (by omega)
      rcases Nat.lt_or_ge (gen v) (k + 1) with hlt | hge
      · exact ih' v (by omega)
      have hv0 : v ≠ 0 := by
        rintro rfl
        have : gen 0 = 0 := by simp [gen, Nat.log2_eq_log_two]
        omega
      obtain ⟨p, c, hc, e, hp, -⟩ := VStep.eq_child v hv0
      have hgp : gen p = k := by
        have := VStep.gen_child p c hc
        rw [← e] at this
        omega
      by_cases ha : Alive true (h : ℕ∞) ω p
      · have hrank : rankA true (h : ℕ∞) ω p < N := by
          refine (rankA_lt _ _ _ ha).trans_le (le_trans ?_ hn)
          rw [hgp]
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun m hm => ?_))
            (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hk))
          rcases hs with rfl | rfl
          · rw [Finset.mem_range] at hm
            exact (Ntr_congr fun u hu => ih' u (by omega)).symm
          · rfl
        have hd := hA p ha hrank
        unfold Alive
        rw [BranchLaplace.data_eq true ⊤ ω v, BranchLaplace.data_eq true h ω v]
        simp only [ite_eq_right hv0, hp, hd]
      · have ha' : ¬ Alive true ⊤ ω p := fun h' => ha ((ih' p hgp.le).1 h')
        exact iff_of_false (fun h' => ha' (hp ▸ VStep.alive_parent _ _ _ _ hv0 h'))
          (fun h' => ha (hp ▸ VStep.alive_parent _ _ _ _ hv0 h'))
  exact key n le_rfl

/-- The counts of the two trees agree up to the time `T`, if before `T` one of them has not left
`[0, M)`. -/
lemma counts {ω : Marks d} {h N M A : ℕ} (hA : Agreed ω h N) (hN : 2 ^ h + A * M ≤ N) (s : ℕ∞)
    (hs : s = ⊤ ∨ s = h) (T : ℕ) (hT : T ≤ A) (hsmall : ∀ j < T, Ntr s ω (j + h) < M) :
    ∀ j ≤ T, Ntr ⊤ ω (j + h) = Ntr (h : ℕ∞) ω (j + h) := by
  intro j hj
  have hsum : ∑ m ∈ Finset.range (h + T), Ntr s ω m ≤ N := by
    rw [Finset.sum_range_add]
    refine le_trans (add_le_add ?_ ?_) hN
    · refine (Finset.sum_le_sum fun m _ => Ntr_le s ω m).trans ?_
      exact (Nat.geomSum_lt le_rfl fun m hm => Finset.mem_range.1 hm).le
    · refine (Finset.sum_le_card_nsmul _ _ M fun i hi => ?_).trans ?_
      · rw [add_comm]
        exact (hsmall i (Finset.mem_range.1 hi)).le
      · rw [Finset.card_range, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hT
  exact Ntr_congr fun v hv => agree hA s hs (h + T) hsum v (by omega)

/-- Outside the event of `CoupleGoal` both exits are the same for the two trees. -/
lemma exits {ω : Marks d} {h N M A : ℕ} (hA : Agreed ω h N) (hN : 2 ^ h + A * M ≤ N) :
    (UpAt ⊤ ω h M A ↔ UpAt (h : ℕ∞) ω h M A) ∧
      (NoExit ⊤ ω h M A ↔ NoExit (h : ℕ∞) ω h M A) := by
  have up : ∀ s t : ℕ∞, (s = ⊤ ∨ s = h) → (t = ⊤ ∨ t = h) → UpAt s ω h M A → UpAt t ω h M A := by
    rintro s t hs ht ⟨T, hT, hM, hlt⟩
    have E := counts hA hN s hs T hT fun j hj => (hlt j hj).2
    have E' : ∀ j ≤ T, Ntr s ω (j + h) = Ntr t ω (j + h) := by
      intro j hj
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      exacts [rfl, E j hj, (E j hj).symm, rfl]
    refine ⟨T, hT, E' T le_rfl ▸ hM, fun j hj => E' j hj.le ▸ hlt j hj⟩
  have no : ∀ s t : ℕ∞, (s = ⊤ ∨ s = h) → (t = ⊤ ∨ t = h) → NoExit s ω h M A →
      NoExit t ω h M A := by
    intro s t hs ht H j hj
    have E := counts hA hN s hs A le_rfl (fun i hi => (H i hi.le).2) j hj
    have E' : Ntr s ω (j + h) = Ntr t ω (j + h) := by
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      exacts [rfl, E, E.symm, rfl]
    exact E' ▸ H j hj
  exact ⟨⟨up _ _ (Or.inl rfl) (Or.inr rfl), up _ _ (Or.inr rfl) (Or.inl rfl)⟩,
    ⟨no _ _ (Or.inl rfl) (Or.inr rfl), no _ _ (Or.inr rfl) (Or.inl rfl)⟩⟩

end CoupleExitProof

open CoupleExitProof in
theorem CoupleExitStmt_holds : CoupleExitStmt := by
  intro couple lam hlam k h hk h4 hh
  obtain ⟨ρ, hρ, H⟩ := couple lam hlam k h hk h4 hh
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [H, eventually_ge_atTop (2 ^ h)] with d Hd hd r hr
  have : IsProbabilityMeasure (marksLaw d lam r 1) := by unfold marksLaw; infer_instance
  refine le_trans (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)) (Hd r hr true)
  by_contra hE
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_or, not_not] at hE
  refine hω (exits (N := (2 * d) ^ Bk k) (fun v ha hr => (hE v ha hr).1) ?_)
  have hD : 2 ≤ 2 * d := by
    have := Nat.one_le_two_pow (n := h)
    omega
  have h1 : 2 ^ h ≤ (2 * d) ^ (a₀ k + m₀ k) := by
    refine le_trans (by omega : 2 ^ h ≤ 2 * d) ?_
    exact Nat.le_self_pow (by unfold a₀; omega) _
  calc 2 ^ h + (2 * d) ^ a₀ k * (2 * d) ^ m₀ k
      ≤ (2 * d) ^ (a₀ k + m₀ k) * 2 := by rw [← pow_add]; omega
    _ ≤ (2 * d) ^ (a₀ k + m₀ k + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_left _ hD
    _ ≤ (2 * d) ^ Bk k :=
        Nat.pow_le_pow_right (by omega) (by unfold a₀ m₀ Bk; omega)

end ArwHighDim.Seeded
