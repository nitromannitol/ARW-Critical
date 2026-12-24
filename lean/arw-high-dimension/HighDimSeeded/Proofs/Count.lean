/-
The counts of the tree read from the states: a state exists exactly at an existing vertex, and the
width of the state of a vertex counts its descendants `h` generations below.
-/
import HighDimSeeded.UpperPieces
import HighDimSeeded.Proofs.VStep
import HighDimSeeded.Proofs.Shared.Index

set_option autoImplicit false

open ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace CountPiece

open VStep
export Index (sum_genSet_add sum_genSet_succ)

/-! ## Descendants of a vertex -/

variable {d : ℕ} (h : ℕ) (ω : Marks d)

/-- `1` if the vertex `u` exists, else `0`. -/
noncomputable def ind (u : ℕ) : ℝ := by
  classical exact if Alive true h ω u then 1 else 0

lemma ind_of_not {u : ℕ} (hu : ¬ Alive true h ω u) : ind h ω u = 0 := by
  classical exact ite_eq_right hu

/-- The kid flags of the pattern at `j` count the children of the vertex `j` of the subtree. -/
lemma kids_vraw (v j : ℕ) (hj : j < 2 ^ h - 1) :
    (vraw h true h ω v j).elim (0 : ℝ) (fun n => ((n.kid 0).toNat : ℝ) + (n.kid 1).toNat)
      = ind h ω (2 * sub v j + 1) + ind h ω (2 * sub v j + 2) := by
  classical
  by_cases ha : Alive true h ω (sub v j)
  · have : ∃ st, vraw h true h ω v j = some (st, bits true h ω (sub v j)) := by
      by_cases hj0 : j = 0
      · subst hj0
        rw [sub_zero] at ha ⊢
        exact ⟨_, vraw_root true h ω h v hj ha⟩
      · exact ⟨_, vraw_of_pos true h ω h v j hj0 hj ha⟩
    obtain ⟨st, hst⟩ := this
    have hb : ∀ P : Prop, [Decidable P] → ((decide P).toNat : ℝ) = if P then 1 else 0 := by
      intro P _
      by_cases hP : P <;> simp [hP]
    rw [hst]
    simp only [Option.elim_some, Node.kid, bits, ind]
    simp [hb]
  · have h0 : ∀ c < 2, ¬ Alive true h ω (2 * sub v j + 1 + c) := by
      intro c _ hac
      have := alive_parent true h ω (2 * sub v j + 1 + c) (by omega) hac
      have e : parent (2 * sub v j + 1 + c) = sub v j := by unfold parent; omega
      exact ha (e ▸ this)
    rw [vraw_of_not true h ω h v j (fun hh => ha hh.2), ind_of_not h ω (h0 0 two_pos),
      ind_of_not h ω (h0 1 one_lt_two)]
    simp

/-- The width of the state of `v` counts its descendants `h` generations below. -/
lemma width_vstate (hh : 1 ≤ h) (v : ℕ) :
    (vstate true h ω v).elim 0 stateWidth = ∑ i ∈ genSet h, ind h ω (sub v i) := by
  classical
  by_cases ha : Alive true h ω v
  swap
  · have h0 : vstate true h ω v = none := by
      unfold vstate
      exact ite_eq_right ha
    rw [h0, Finset.sum_eq_zero fun i _ => ind_of_not h ω fun hi => ha (Index.alive_of_sub v i hi)]
    rfl
  have hs : vstate true h ω v
      = some ⟨fun j => vraw h true h ω v j.val, isState_of_alive true h ω v ha⟩ := by
    unfold vstate
    dsimp only
    rw [ite_eq_left ha, dite_eq_left (isState_of_alive true h ω v ha)]
  have hsub : (Finset.range (2 ^ h - 1)).filter (fun k => gen k = h - 1) = genSet (h - 1) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_range, gen_lt_iff]
    constructor
    · rintro ⟨-, hk⟩
      rw [Index.mem_genSet_iff, ← hk]
      exact gen_bounds k
    · intro hk
      rw [Index.gen_of_mem_genSet hk]
      omega
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  rw [hs, Option.elim_some, sum_genSet_succ]
  unfold stateWidth
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun k => if gen k = m + 1 - 1 then
      (vraw (m + 1) true (m + 1) ω v k).elim (0 : ℝ)
        (fun n => ((n.kid 0).toNat : ℝ) + (n.kid 1).toNat) else 0), ← Finset.sum_filter, hsub,
    Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < 2 ^ (m + 1) - 1 := by
    rw [gen_lt_iff, Index.gen_of_mem_genSet hk]
    omega
  rw [kids_vraw (m + 1) ω v k hk']
  have e1 : sub v (2 * k + 1) = 2 * sub v k + 1 := sub_child v k 0 two_pos
  have e2 : sub v (2 * k + 2) = 2 * sub v k + 2 := sub_child v k 1 one_lt_two
  rw [e1, e2]

lemma Ntr_eq_sum (n : ℕ) : (Ntr h ω n : ℝ) = ∑ v ∈ genSet n, ind h ω v := by
  classical
  unfold Ntr ind
  rw [Finset.sum_boole]

/-! ## Names that other files use -/

lemma alive_of_sub (v i : ℕ) (ha : Alive true h ω (sub v i)) : Alive true h ω v :=
  Index.alive_of_sub v i ha

lemma gen_of_mem {n v : ℕ} (hv : v ∈ genSet n) : gen v = n := Index.gen_of_mem_genSet hv

lemma mem_genSet (n v : ℕ) : v ∈ genSet n ↔ 2 ^ n ≤ v + 1 ∧ v + 1 < 2 ^ (n + 1) :=
  Index.mem_genSet_iff n v

end CountPiece

open CountPiece

theorem CountStmt_holds : CountStmt := by
  intro d h ω hh hd
  classical
  refine ⟨fun n => ?_, fun j => ?_⟩
  · rw [Ntr_eq_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hv := (VStepStmt_holds d true h ω v hh hd).1
    by_cases ha : Alive true h ω v
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (hv.2 ha)
      rw [ht, ind]
      exact ite_eq_left ha
    · have : vstate true h ω v = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => ha (hv.1 hs)
      rw [this, ind_of_not h ω ha]
      rfl
  · rw [Ntr_eq_sum, Index.sum_genSet_add]
    exact Finset.sum_congr rfl fun v _ => (width_vstate h ω hh v).symm

end ArwHighDim.Seeded
