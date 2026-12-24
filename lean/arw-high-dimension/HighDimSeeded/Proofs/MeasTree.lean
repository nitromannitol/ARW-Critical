/-
The number of new visits and the number of jumps of the tree are measurable functions of the
marks.
-/
import HighDimSeeded.TailPieces

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

variable {d : ℕ}

/-- The data of the vertex `k`, with the earlier vertices listed as a filter. -/
lemma data_eq (seed : Bool) (h : ℕ∞) (m : Marks d) (k : ℕ) :
    data seed h m k =
      (if k = 0 then true
        else (data seed h m (parent k)).1 && (m k).2.2.2 &&
          decide (childNo k + (m (parent k)).2.1.toNat < 1 + (data seed h m (parent k)).2.toNat),
      if hp : ((Finset.range k).filter fun j => (data seed h m j).1 = true ∧
          Below (top h k) j ∧ pos m j = pos m k).Nonempty then
        (m (((Finset.range k).filter fun j => (data seed h m j).1 = true ∧
          Below (top h k) j ∧ pos m j = pos m k).max' hp)).2.1
      else if seed && k == 0 then false else (m k).2.2.1) := by
  have e : (((Finset.range k).attach.filter fun j =>
      (data seed h m j.1).1 = true ∧ Below (top h k) j.1 ∧ pos m j.1 = pos m k).map
      ⟨Subtype.val, Subtype.val_injective⟩) = (Finset.range k).filter fun j =>
        (data seed h m j).1 = true ∧ Below (top h k) j ∧ pos m j = pos m k := by
    ext j
    simp
    tauto
  rw [data]
  dsimp only
  simp only [e, dite_eq_ite]

/-- The position and the data of `k` depend only on the marks of the vertices up to `k`. -/
lemma agree_pos_data (seed : Bool) (h : ℕ∞) (ω ω' : Marks d) (k : ℕ)
    (hω : ∀ j ≤ k, ω j = ω' j) : pos ω k = pos ω' k ∧ data seed h ω k = data seed h ω' k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have ih' : ∀ j < k, pos ω j = pos ω' j ∧ data seed h ω j = data seed h ω' j :=
      fun j hj => ih j hj fun i hi => hω i (hi.trans hj.le)
    have hpos : pos ω k = pos ω' k := by
      cases k with
      | zero => rw [pos, pos]
      | succ n =>
        have : parent (n + 1) < n + 1 := by unfold parent; omega
        rw [pos, pos, (ih' _ this).1, hω _ le_rfl]
    refine ⟨hpos, ?_⟩
    have hP : ((Finset.range k).filter fun j => (data seed h ω j).1 = true ∧
          Below (top h k) j ∧ pos ω j = pos ω k)
        = (Finset.range k).filter fun j => (data seed h ω' j).1 = true ∧
          Below (top h k) j ∧ pos ω' j = pos ω' k := by
      refine Finset.filter_congr fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [(ih' j hj).2, (ih' j hj).1, hpos]
    rw [data_eq seed h ω, data_eq seed h ω']
    refine Prod.ext ?_ ?_
    · dsimp only
      split_ifs with hk
      · rfl
      have hpk : parent k < k := by unfold parent; omega
      rw [(ih' _ hpk).2, hω k le_rfl, hω _ hpk.le]
    · dsimp only
      simp only [hP]
      split_ifs with h1 h2
      · have := Finset.max'_mem _ h1
        rw [Finset.mem_filter, Finset.mem_range] at this
        rw [hω _ this.1.le]
      · rfl
      · rw [hω k le_rfl]

/-- A function of the marks of the vertices up to `k` is measurable. -/
lemma measurable_of_agree {γ : Type*} [MeasurableSpace γ] (f : Marks d → γ) (k : ℕ)
    (hf : ∀ ω ω' : Marks d, (∀ j ≤ k, ω j = ω' j) → f ω = f ω') : Measurable f := by
  intro s _
  let F : Marks d → (Fin (k + 1) → Mark d) := fun ω j => ω j
  have hF : Measurable F := Measurable.of_eval fun j => measurable_pi_apply _
  have : f ⁻¹' s = F ⁻¹' (F '' (f ⁻¹' s)) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro ω ⟨ω', h', he⟩
    have : f ω' = f ω := hf _ _ fun j hj => congrFun he ⟨j, by omega⟩
    rwa [Set.mem_preimage, this] at h'
  rw [this]
  exact hF (Set.to_countable _).measurableSet

/-- A pattern in range depends on finitely many marks. -/
lemma vraw_agree_lt (m : ℕ) (seed : Bool) (h : ℕ) (ω ω' : Marks d) (v K j : ℕ)
    (hjK : 2 * (j + v * 2 ^ gen j) + 2 ≤ K) (hω : ∀ j ≤ K, ω j = ω' j) :
    vraw m seed h ω v j = vraw m seed h ω' v j := by
  classical
  have A : ∀ k ≤ K, data seed h ω k = data seed h ω' k ∧ ω k = ω' k ∧ pos ω k = pos ω' k := by
    intro k hk
    have H := agree_pos_data seed h ω ω' k fun i hi => hω i (hi.trans hk)
    exact ⟨H.2, hω k hk, H.1⟩
  have hAl : ∀ k ≤ K, Alive seed h ω k = Alive seed h ω' k := fun k hk => by
    unfold Alive; rw [(A k hk).1]
  have hNew : ∀ k ≤ K, IsNew seed h ω k = IsNew seed h ω' k := fun k hk => by
    unfold IsNew
    refine propext (forall₂_congr fun i hi => ?_)
    have hiK := hi.le.trans hk
    rw [hAl i hiK, (A i hiK).2.2, (A k hk).2.2]
  have hsub : ∀ i ≤ j, i + v * 2 ^ gen i ≤ K := by
    intro i hi
    have h1 : gen i ≤ gen j := by
      unfold gen
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact Nat.log_mono_right (by omega)
    have h2 := Nat.mul_le_mul_left v (Nat.pow_le_pow_right two_pos h1)
    omega
  have hex : ∀ i ≤ j, Alive seed h ω (i + v * 2 ^ gen i) = Alive seed h ω' (i + v * 2 ^ gen i) :=
    fun i hi => hAl _ (hsub i hi)
  have he : ∀ i ≤ j, ω (i + v * 2 ^ gen i) = ω' (i + v * 2 ^ gen i) :=
    fun i hi => (A _ (hsub i hi)).2.1
  have hsj := hsub j le_rfl
  unfold vraw
  dsimp only
  simp only [hex j le_rfl]
  refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  have hc : ((Finset.range (j + 1)).filter fun i => i ≠ 0 ∧ Alive seed h ω (i + v * 2 ^ gen i) ∧
        ((ω (i + v * 2 ^ gen i)).1 = (ω (j + v * 2 ^ gen j)).1 ∨
          (ω (i + v * 2 ^ gen i)).1 = -(ω (j + v * 2 ^ gen j)).1))
      = (Finset.range (j + 1)).filter fun i => i ≠ 0 ∧ Alive seed h ω' (i + v * 2 ^ gen i) ∧
        ((ω' (i + v * 2 ^ gen i)).1 = (ω' (j + v * 2 ^ gen j)).1 ∨
          (ω' (i + v * 2 ^ gen i)).1 = -(ω' (j + v * 2 ^ gen j)).1) := by
    refine Finset.filter_congr fun i hi => ?_
    have hij : i ≤ j := by rw [Finset.mem_range] at hi; omega
    rw [hex i hij, he i hij, he j le_rfl]
  simp only [hc]
  generalize hi0 : (if hs : ((Finset.range (j + 1)).filter fun i => i ≠ 0 ∧
      Alive seed h ω' (i + v * 2 ^ gen i) ∧
        ((ω' (i + v * 2 ^ gen i)).1 = (ω' (j + v * 2 ^ gen j)).1 ∨
          (ω' (i + v * 2 ^ gen i)).1 = -(ω' (j + v * 2 ^ gen j)).1)).Nonempty
    then Finset.min' _ hs else j) = i0
  have hi0j : i0 ≤ j := by
    rw [← hi0]
    split_ifs with hs
    · have := (Finset.mem_filter.1 (Finset.min'_mem _ hs)).1
      rw [Finset.mem_range] at this
      omega
    · exact le_rfl
  have hu : ((Finset.range i0).filter fun i => i ≠ 0 ∧ Alive seed h ω (i + v * 2 ^ gen i) ∧
        ∀ i' < i, i' ≠ 0 → Alive seed h ω (i' + v * 2 ^ gen i') →
          ¬((ω (i' + v * 2 ^ gen i')).1 = (ω (i + v * 2 ^ gen i)).1 ∨
            (ω (i' + v * 2 ^ gen i')).1 = -(ω (i + v * 2 ^ gen i)).1))
      = (Finset.range i0).filter fun i => i ≠ 0 ∧ Alive seed h ω' (i + v * 2 ^ gen i) ∧
        ∀ i' < i, i' ≠ 0 → Alive seed h ω' (i' + v * 2 ^ gen i') →
          ¬((ω' (i' + v * 2 ^ gen i')).1 = (ω' (i + v * 2 ^ gen i)).1 ∨
            (ω' (i' + v * 2 ^ gen i')).1 = -(ω' (i + v * 2 ^ gen i)).1) := by
    refine Finset.filter_congr fun i hi => ?_
    have hij : i ≤ j := by rw [Finset.mem_range] at hi; omega
    rw [hex i hij, he i hij]
    refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun i' hi' => ?_
    have hi'j : i' ≤ j := hi'.le.trans hij
    rw [hex i' hi'j, he i' hi'j]
  have h1 : 2 * (j + v * 2 ^ gen j) + 1 ≤ K := by omega
  have h2 : 2 * (j + v * 2 ^ gen j) + 2 ≤ K := hjK
  rw [hu, (A _ hsj).1, (A _ hsj).2.1, he i0 hi0j, hNew _ hsj, hAl _ h1, hAl _ h2]

theorem MeasTreeStmt_holds : MeasTreeStmt := by
  intro d seed h
  classical
  constructor
  · unfold newCount
    refine Measurable.tsum fun k => ?_
    refine measurable_of_agree _ k fun ω ω' hω => ?_
    have H : ∀ j ≤ k, pos ω j = pos ω' j ∧ data seed h ω j = data seed h ω' j :=
      fun j hj => agree_pos_data seed h ω ω' j fun i hi => hω i (hi.trans hj)
    have h1 : (Alive seed h ω k ∧ IsNew seed h ω k) ↔
        (Alive seed h ω' k ∧ IsNew seed h ω' k) := by
      unfold IsNew Alive
      rw [(H k le_rfl).2]
      refine and_congr_right fun _ => forall₂_congr fun j hj => ?_
      rw [(H j hj.le).2, (H j hj.le).1, (H k le_rfl).1]
    exact if_congr h1 rfl rfl
  · unfold jumpTotal
    refine Measurable.tsum fun k => ?_
    refine measurable_of_agree _ k fun ω ω' hω => ?_
    have H := agree_pos_data seed h ω ω' k hω
    unfold Alive emitted
    rw [H.2, hω k le_rfl]

end ArwHighDim.Seeded
