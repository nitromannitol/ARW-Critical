/-
The class of the oriented state of a vertex is its state: renumbering the axes of the true
directions in the order of first appearance gives the pattern `vraw`.
-/
import HighDimSeeded.Cuts.ManyToOne
import HighDimSeeded.Proofs.VStep
import HighDimSeeded.Proofs.VLaw

set_option autoImplicit false

open ArwMonotonicity ArwThreshold

namespace ArwHighDim.Seeded

namespace OClass

/-- The direction of a step to a neighbour is read back by `odir`. -/
private lemma nbr_odir {d : ℕ} [NeZero d] {x : Site d} (hx : ∃ e, x = nbr (0 : Site d) e) :
    nbr (0 : Site d) (odir x) = x := by
  obtain ⟨e, he⟩ := hx
  exact Classical.epsilon_spec (p := fun e => nbr (0 : Site d) e = x) ⟨e, he.symm⟩

end OClass

theorem OClassStmt_holds : OClassStmt := by
  intro d _ h _ ω hω v
  classical
  funext ⟨j, hj⟩
  have hstp : ∀ k, nbr (0 : Site d) (odir (ω k).1) = (ω k).1 := fun k => OClass.nbr_odir (hω k).1
  have hsub : ∀ i, VStep.sub v i = osub v i := fun _ => rfl
  set t : OState d h := ostate h ω v with ht
  -- the nodes of the oriented state
  have hsome : ∀ i (hi : i < 2 ^ h - 1), Alive false h ω (osub v i) →
      oForest t i = some (odir (ω (osub v i)).1, VStep.bits false h ω (osub v i)) := by
    intro i hi ha
    rw [oForest, dite_eq_left hi, ht]
    show (if Alive false h ω (osub v i) then _ else none) = _
    rw [ite_eq_left ha]
    rfl
  have hnone : ∀ i, ¬ Alive false h ω (osub v i) → oForest t i = none := by
    intro i ha
    unfold oForest
    split
    · rw [ht]
      show (if Alive false h ω (osub v i) then _ else none) = _
      rw [ite_eq_right ha]
    · rfl
  have htj : t ⟨j, hj⟩ = oForest t j := by rw [oForest, dite_eq_left hj]
  by_cases ha : Alive false h ω (osub v j)
  swap
  · rw [VStep.vraw_of_not false h ω h v j (fun hh => ha hh.2), oCanon, htj, hnone j ha]
    rfl
  rw [oCanon, htj, hsome j hj ha, Option.map_some]
  dsimp only
  by_cases hj0 : j = 0
  · subst hj0
    have ha' : Alive false h ω v := by rwa [osub_zero] at ha
    rw [ite_eq_left rfl, VStep.vraw_root false h ω h v hj ha', osub_zero]
  rw [ite_eq_right hj0, VStep.vraw_of_pos false h ω h v j hj0 hj ha]
  set P := VStep.Present false h ω v with hP
  set R := VStep.Same ω v with hR
  have hRe : Equivalence R := VStep.same_equiv ω v
  have hPj : P j := ⟨hj0, ha⟩
  have haxis : ∀ a b, R a b ↔ (odir (ω (osub v a)).1).1 = (odir (ω (osub v b)).1).1 := by
    intro a b
    rw [← VLawAux.nbr_same_iff, hstp, hstp]
    rfl
  obtain ⟨hle, hlead, hrel⟩ := VStep.fst_spec hRe hPj
  set i0 := VStep.fst P R j with hi0
  have hi0lt : i0 < 2 ^ h - 1 := lt_of_le_of_lt hle hj
  have hi0a : Alive false h ω (osub v i0) := hlead.1.2
  have hcand : ((Finset.range (j + 1)).filter fun i => i ≠ 0 ∧ (oForest t i).elim false
      (fun m => decide (m.1.1 = (odir (ω (osub v j)).1).1)) = true) = VStep.mates P R j := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, VStep.mem_mates, Nat.lt_succ_iff]
    refine and_congr_right fun hij => ?_
    by_cases hia : Alive false h ω (osub v i)
    · rw [hsome i (lt_of_le_of_lt hij hj) hia, haxis]
      simp only [Option.elim_some, decide_eq_true_eq]
      exact and_congr_left' ⟨fun h0 => ⟨h0, hia⟩, fun hp => hp.1⟩
    · rw [hnone i hia]
      simp only [Option.elim_none, Bool.false_eq_true, and_false, false_iff]
      exact fun hh => hia hh.1.2
  have hfirst : (if hs : ((Finset.range (j + 1)).filter fun i => i ≠ 0 ∧ (oForest t i).elim false
      (fun m => decide (m.1.1 = (odir (ω (osub v j)).1).1)) = true).Nonempty
      then ((Finset.range (j + 1)).filter fun i => i ≠ 0 ∧ (oForest t i).elim false
      (fun m => decide (m.1.1 = (odir (ω (osub v j)).1).1)) = true).min' hs else j) = i0 := by
    simp only [hcand]
    rfl
  have hcount : (((Finset.range i0).filter fun i => i ≠ 0).biUnion fun i =>
      (oForest t i).elim ∅ (fun m => {m.1.1})).card = VStep.numb P R i0 := by
    have himage : (((Finset.range i0).filter fun i => i ≠ 0).biUnion fun i =>
        (oForest t i).elim ∅ (fun m => {m.1.1}))
          = ((Finset.range i0).filter P).image fun i => (odir (ω (osub v i)).1).1 := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨i, ⟨hi, h0⟩, hm⟩
        by_cases hia : Alive false h ω (osub v i)
        · rw [hsome i (hi.trans hi0lt) hia, Option.elim_some, Finset.mem_singleton] at hm
          exact ⟨i, ⟨hi, h0, hia⟩, hm.symm⟩
        · rw [hnone i hia] at hm
          simp at hm
      · rintro ⟨i, ⟨hi, h0, hia⟩, rfl⟩
        refine ⟨i, ⟨hi, h0⟩, ?_⟩
        rw [hsome i (hi.trans hi0lt) hia]
        exact Finset.mem_singleton_self _
    rw [himage]
    exact VStep.card_image_eq_numb hRe _ _ _
      (fun i => by rw [Finset.mem_filter, Finset.mem_range])
      (fun a b _ _ _ _ => (haxis a b).symm)
  have hsign : (oForest t i0).elim true (fun m => m.1.2) = (odir (ω (osub v i0)).1).2 := by
    rw [hsome i0 hi0lt hi0a]
    rfl
  rw [hfirst, hcount, hsign]
  have hiff : ((odir (ω (osub v i0)).1).2 = (odir (ω (osub v j)).1).2)
      ↔ VStep.stp ω v j = VStep.stp ω v i0 := by
    show _ ↔ (ω (osub v j)).1 = (ω (osub v i0)).1
    have hax := (haxis i0 j).1 hrel
    constructor
    · intro h2
      rw [← hstp (osub v j), ← hstp (osub v i0), Prod.ext hax h2]
    · intro h2
      rw [h2]
  unfold VStep.axno VStep.sgn
  rw [← hP, ← hR, ← hi0, hsub, decide_eq_decide.2 hiff]

end ArwHighDim.Seeded
