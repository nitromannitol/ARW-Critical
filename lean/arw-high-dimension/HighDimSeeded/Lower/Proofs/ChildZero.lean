/-
The potential of a record vanishes when the record has just become complete (`PotZeroStmt`): the
mean over the draws on `Z^d` of the vertices at depth `H` is `matAt` at the state of the record.
The record below `q` is read as an oriented state, whose class forest is related to `Z^d`.
-/
import HighDimSeeded.Lower.Proofs.ChildPotStmt
import HighDimSeeded.Lower.Proofs.Shared.HeapState
import HighDimSeeded.Proofs.InitLaw
import HighDimSeeded.Proofs.StateTreeAsm
import HighDimSeeded.Proofs.OLump

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Matrix

namespace ArwHighDim.Seeded.Lower.LowerCut

namespace ChildPot

open ArwHighDim.Seeded.Init (RForest rexp rcanon rpending radd wt emb ADraw canon_eq)
open ArwHighDim.Seeded.OLumpAux (zf oCanon_eq canon_shift rel_shift isSome_rel)

variable {d n H : ℕ}

/-! ## The state of a record and its forest on `Z^d` -/

/-- The record below `q` as an oriented state; the root gets the direction `e0`. -/
private def heapO (H : ℕ) (l : List (Rec d n)) (q : Rec d n) (e0 : Fin d × Bool) : OState d H :=
  fun j => (heapR l q j.val).map fun v => (v.2.getD e0, bitsR H l v.1 j.val)

/-- The forest of a record and its state are related: that of the oriented state, which differs
only in the site at the root. -/
private lemma rel_record (hd : 0 < d) (l : List (Rec d n)) (q : Rec d n)
    (hdeep : ∀ k, 2 ^ H - 1 ≤ k → k < 2 ^ (H + 1) - 1 → heapR l q k = none) :
    ∃ a δ, Init.Rel (ofState (stateR H l q)) (realF H l q) (2 ^ H - 1) a δ := by
  have h2 : 2 ^ H ≤ 2 ^ (H + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ H)
  set e0 : Fin d × Bool := (⟨0, hd⟩, true)
  set t := heapO H l q e0 with ht
  set G := zf (oForest t) with hG
  have hlt : ∀ j < 2 ^ H - 1, G j = (heapR l q j).map fun v =>
      (nbr (0 : Site d) (v.2.getD e0), bitsR H l v.1 j) := fun j hj => by
    simp [hG, zf, oForest, hj, ht, heapO, Option.map_map, Function.comp_def]
  have hge : ∀ j, ¬ j < 2 ^ H - 1 → G j = none := fun j hj => by
    simp [hG, zf, oForest, hj]
  have hst : stateR H l q = oCanon t := by
    rw [oCanon_eq, ← hG]
    refine (rcanon_of_heap H l q G (fun j hj hv => ?_) (fun j hj v hv => ?_)).symm
    · rw [hlt j hj, hv, Option.map_none]
    refine ⟨_, by rw [hlt j hj, hv]; rfl, fun hj0 => ?_⟩
    obtain ⟨x, hx⟩ := heapR_jump l q j hj0 v hv
    rw [hx]
    rfl
  obtain ⟨a, δ, -, R⟩ := ArwHighDim.Seeded.OLumpAux.rel_state hd t
  rw [← hst, ← hG] at R
  -- `realF` differs from `G` only in the site at the root
  have key : ∀ j, (realF H l q j).map Prod.snd = (G j).map Prod.snd ∧
      (j ≠ 0 → realF H l q j = G j) := by
    intro j
    unfold realF
    by_cases hj : j < 2 ^ H - 1
    · rw [ite_eq_left (show j < 2 ^ (H + 1) - 1 by omega), hlt j hj, Option.map_map,
        Option.map_map]
      refine ⟨rfl, fun hj0 => Option.map_congr fun v hv => ?_⟩
      obtain ⟨x, hx⟩ := heapR_jump l q j hj0 v hv
      rw [hx]
      rfl
    rw [hge j hj]
    by_cases h : j < 2 ^ (H + 1) - 1
    · rw [ite_eq_left h, hdeep j (by omega) h]
      exact ⟨rfl, fun _ => rfl⟩
    rw [ite_eq_right h]
    exact ⟨rfl, fun _ => rfl⟩
  have hnone : ∀ j, realF H l q j = none ↔ G j = none := fun j => by
    simpa only [Option.map_eq_none_iff] using Iff.of_eq (congrArg (· = none) (key j).1)
  refine ⟨a, δ, ⟨R.axes, R.le, R.inj, fun j => (R.none j).trans (hnone j).symm,
    fun j x y hx hy => ?_, fun j x y hj hx hy => R.step j x y hj hx (by rwa [(key j).2 hj] at hy),
    R.tail⟩⟩
  have h := (key j).1
  rw [hy, Option.map_some, eq_comm, Option.map_eq_some_iff] at h
  obtain ⟨z, hz, e⟩ := h
  exact (R.rest j x z hx hz).trans e

/-! ## The draws of the last generation -/

private lemma radd_other (G : RForest d) (k j : ℕ) (x : Init.RDraw d) (h : j ≠ k) :
    radd G k x j = G j := by
  unfold radd
  exact Function.update_of_ne h _ _

private lemma radd_self (G : RForest d) (k : ℕ) (x : Init.RDraw d) :
    (radd G k x k).isSome = true := by
  unfold radd
  simp

private lemma rpending_radd (G : RForest d) (k j : ℕ) (x : Init.RDraw d) (h : parent j ≠ k) :
    rpending (radd G k x) j = rpending G j := by
  unfold rpending
  rw [radd_other G k _ x h]

/-- Vertices which are not pending may be left out. -/
private lemma rexp_filter (s r p : ℝ) (φ : RForest d → ℝ) (P : ℕ → Bool) (ks : List ℕ)
    (G : RForest d) (hpar : ∀ k ∈ ks, parent k ∉ ks)
    (hP : ∀ k ∈ ks, rpending G k = true → P k = true) :
    rexp s r p φ (ks.filter P) G = rexp s r p φ ks G := by
  induction ks generalizing G with
  | nil => rfl
  | cons k ks ih =>
    have hpar' : ∀ j ∈ ks, parent j ∉ ks := fun j hj h =>
      hpar j (List.mem_cons_of_mem _ hj) (List.mem_cons_of_mem _ h)
    have hne : ∀ j ∈ ks, parent j ≠ k := fun j hj h =>
      hpar j (List.mem_cons_of_mem _ hj) (h ▸ List.mem_cons_self ..)
    have hP' : ∀ j ∈ ks, rpending G j = true → P j = true := fun j hj =>
      hP j (List.mem_cons_of_mem _ hj)
    by_cases hk : rpending G k = true
    · rw [List.filter_cons_of_pos (hP k (List.mem_cons_self ..) hk)]
      simp only [rexp, ite_eq_left hk]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [ih _ hpar' fun j hj => by rw [rpending_radd G k j _ (hne j hj)]; exact hP' j hj]
    · cases hPk : P k with
      | true =>
        rw [List.filter_cons_of_pos hPk]
        simp only [rexp, ite_eq_right hk]
        exact ih G hpar' hP'
      | false =>
        rw [List.filter_cons_of_neg (by simp [hPk])]
        simp only [rexp, ite_eq_right hk]
        exact ih G hpar' hP'

/-- Two functions which agree on all the forests that can be reached have the same mean. -/
private lemma rexp_reach (s r p : ℝ) (φ ψ : RForest d → ℝ) (ks : List ℕ) (G : RForest d)
    (hnd : ks.Nodup) (hpar : ∀ k ∈ ks, parent k ∉ ks) (hG : ∀ k ∈ ks, G k = none)
    (h : ∀ G' : RForest d, (∀ j, j ∉ ks → G' j = G j) →
      (∀ j ∈ ks, (G' j).isSome = rpending G j) → φ G' = ψ G') :
    rexp s r p φ ks G = rexp s r p ψ ks G := by
  induction ks generalizing G with
  | nil => exact h G (fun _ _ => rfl) (by simp)
  | cons k ks ih =>
    obtain ⟨hk, hnd'⟩ := List.nodup_cons.1 hnd
    have hpar' : ∀ j ∈ ks, parent j ∉ ks := fun j hj x =>
      hpar j (List.mem_cons_of_mem _ hj) (List.mem_cons_of_mem _ x)
    have hne : ∀ j ∈ ks, parent j ≠ k := fun j hj x =>
      hpar j (List.mem_cons_of_mem _ hj) (x ▸ List.mem_cons_self ..)
    simp only [rexp]
    split_ifs with hp
    · refine Finset.sum_congr rfl fun v _ => ?_
      refine congrArg _ (ih _ hnd' hpar' (fun j hj => ?_) fun G' h1 h2 => h G' ?_ ?_)
      · rw [radd_other G k j _ (fun e => hk (e ▸ hj))]
        exact hG j (List.mem_cons_of_mem _ hj)
      · intro j hj
        rw [List.mem_cons, not_or] at hj
        rw [h1 j hj.2, radd_other G k j _ hj.1]
      · intro j hj
        rcases List.mem_cons.1 hj with rfl | hj
        · rw [h1 j hk, radd_self, hp]
        · rw [h2 j hj, rpending_radd G k j _ (hne j hj)]
    · refine ih G hnd' hpar' (fun j hj => hG j (List.mem_cons_of_mem _ hj))
        fun G' h1 h2 => h G' (fun j hj => h1 j (fun x => hj (List.mem_cons_of_mem _ x))) ?_
      intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · rw [h1 j hk, hG j (List.mem_cons_self ..), Bool.eq_false_iff.2 hp]
        rfl
      · exact h2 j hj

/-! ## The matrix applied to a function of the states -/

private lemma matAt_mulVec (lam r p τ : ℝ) (V : State H → ℝ) (t : State H) :
    (matAt lam H r p τ *ᵥ V) t = ev (explore lam (fun F => ∑ w : Fin 2,
      if (F (w.val + 1)).isSome then
        (MvPolynomial.C (vR V (canon F (subIx w.val))) : MvPolynomial (Fin 3) ℝ) else 0)
      (List.range' (2 ^ H - 1) (2 ^ H)) (ofState t.1)) r p τ := by
  classical
  have hΦ : (fun F : Forest H => ∑ w : Fin 2, if (F (w.val + 1)).isSome then
        (MvPolynomial.C (vR V (canon F (subIx w.val))) : MvPolynomial (Fin 3) ℝ) else 0)
      = fun F => ∑ t' : State H, MvPolynomial.C (V t') *
        ∑ w : Fin 2, if (F (w.val + 1)).isSome ∧ canon F (subIx w.val) = t'.1 then 1 else 0 := by
    funext F
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : (F (w.val + 1)).isSome = true
    swap
    · simp [hw]
    simp only [hw, true_and, ite_true, mul_ite, mul_one, mul_zero]
    unfold vR
    split_ifs with hs
    · rw [Finset.sum_eq_single ⟨_, hs⟩]
      · rw [ite_eq_left rfl]
      · intro b _ hb
        exact ite_eq_right fun e => hb (Subtype.ext e.symm)
      · simp
    · rw [map_zero]
      refine (Finset.sum_eq_zero fun b _ => ite_eq_right fun e => hs ?_).symm
      rw [e]
      exact b.2
  rw [hΦ, StateTree.explore_sum lam Finset.univ (fun t' => MvPolynomial.C (V t'))]
  simp only [Matrix.mulVec, dotProduct, matAt, Matrix.map_apply, stateMat, ev, map_sum, map_mul,
    MvPolynomial.eval_C]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-! ## The statement -/

theorem PotZeroStmt_holds : PotZeroStmt := by
  intro d n H hH hhd lam r p _ _ _ V P q hst hdeep hpend
  have h2 : 2 ^ (H + 1) = 2 * 2 ^ H := by rw [pow_succ]; ring
  have h1 : 2 ≤ 2 ^ H := le_self_pow₀ one_le_two (by omega)
  have hd : 0 < d := by omega
  set ks := List.range' (2 ^ H - 1) (2 ^ H) with hks
  set G := realF H P.2 q with hG
  have hmem : ∀ k, k ∈ ks ↔ 2 ^ H - 1 ≤ k ∧ k < 2 ^ (H + 1) - 1 := by
    intro k
    rw [hks, List.mem_range'_1]
    omega
  have hpar : ∀ k ∈ ks, parent k ∉ ks := by
    intro k hk h
    rw [hmem] at hk h
    unfold parent at h
    omega
  have hGnone : ∀ k ∈ ks, G k = none := by
    intro k hk
    rw [hmem] at hk
    rw [hG]
    unfold realF
    rw [ite_eq_left hk.2, hdeep k hk.1 hk.2, Option.map_none]
  have hP : ∀ k ∈ ks, rpending G k = true →
      decide (∃ x ∈ P.1.queue, nameAt P.2 q k = some x.2) = true := by
    intro k hk hp
    have hk' := (hmem k).1 hk
    have hgen : gen (parent k) + 1 = H := by
      rw [ArwHighDim.Seeded.Init.gen_parent (by omega), gen_of_mem H k hk]
    have hpk : parent k < 2 ^ (H + 1) - 1 := by unfold parent; omega
    have hany : (heapR P.2 q (parent k)).any (fun v => keptO v.1.2.2 (childNo k)) = true := by
      unfold rpending at hp
      rw [hG] at hp
      unfold realF at hp
      rw [ite_eq_left hpk] at hp
      cases hv : heapR P.2 q (parent k) with
      | none => rw [hv] at hp; simp at hp
      | some v =>
        rw [hv] at hp
        simp only [Option.map_some, Option.elim_some, hgen, lt_irrefl, ite_false] at hp
        have hc : childNo k = 0 ∨ childNo k = 1 := by unfold childNo; omega
        rcases hc with hc | hc <;> simpa [hc] using hp
    exact (List.mem_filter.1 (hpend k hk'.1 hk'.2 hany)).2
  -- the last generation is complete after the draws, so nothing is trimmed
  have htrim : rexp (sOf lam) r p (kidV H V) ks G
      = rexp (sOf lam) r p (fun G' => ∑ w : Fin 2, if (G' (w.val + 1)).isSome then
          vR V (rcanon H (OLumpAux.shift H G' w.val)) else 0) ks G := by
    refine rexp_reach _ _ _ _ _ ks G List.nodup_range' hpar hGnone fun G' hout hin => ?_
    have htr : trim H G' = G' := by
      funext k
      unfold trim
      cases hk : G' k with
      | none => rfl
      | some a =>
        rw [Option.map_some]
        congr 1
        split_ifs with hg
        swap
        · rfl
        have hg' := (ArwHighDim.Seeded.VStep.gen_lt_iff k H).2 (by omega)
        have hkn : k ∉ ks := by rw [hmem]; omega
        have hGk : G k = some a := by rw [← hout k hkn, hk]
        have hkid : ∀ c < 2, (G' (2 * k + 1 + c)).isSome = rpending G (2 * k + 1 + c) := by
          intro c hc
          refine hin _ ((hmem _).2 ?_)
          have := (ArwHighDim.Seeded.VLawAux.le_gen_iff (k := k) (m := H - 1)).1 (by omega)
          have e : 2 ^ H = 2 * 2 ^ (H - 1) := by
            rw [← pow_succ']; congr 1; omega
          omega
        have h0 : (G' (2 * k + 1)).isSome = a.2.2.2.2.1 := by
          rw [show 2 * k + 1 = 2 * k + 1 + 0 by rfl, hkid 0 (by omega)]
          unfold rpending
          rw [ArwHighDim.Seeded.VLawAux.parent_child (by omega),
            ArwHighDim.Seeded.VLawAux.childNo_child (by omega), hGk]
          rfl
        have h3 : (G' (2 * k + 2)).isSome = a.2.2.2.2.2 := by
          rw [show 2 * k + 2 = 2 * k + 1 + 1 by rfl, hkid 1 (by omega)]
          unfold rpending
          rw [ArwHighDim.Seeded.VLawAux.parent_child (by omega),
            ArwHighDim.Seeded.VLawAux.childNo_child (by omega), hGk]
          rfl
        rw [h0, h3]
    have hsub : ∀ w : ℕ, G' ∘ subIx w = OLumpAux.shift H G' w := by
      intro w
      funext j
      unfold OLumpAux.shift
      split_ifs with hj
      · rfl
      have hg := (ArwHighDim.Seeded.VLawAux.le_gen_iff (k := j) (m := H)).2 (by omega)
      have hbig : 2 ^ (H + 1) - 1 ≤ subIx w j := by
        have := Nat.pow_le_pow_right two_pos hg
        have := Nat.le_mul_of_pos_left (2 ^ gen j) (Nat.succ_pos w)
        unfold subIx
        rw [Nat.succ_eq_add_one] at this
        omega
      have hout' : subIx w j ∉ ks := by rw [hmem]; omega
      show G' (subIx w j) = none
      rw [hout _ hout', hG]
      unfold realF
      rw [ite_eq_right (by omega)]
    unfold kidV
    simp only [htr, hsub]
  obtain ⟨a, δ, R⟩ := rel_record hd P.2 q hdeep
  have hmain := ArwHighDim.Seeded.Init.rexp_eq_explore (h := H) hd hhd lam r p
    (fun F => ∑ w : Fin 2, if (F (w.val + 1)).isSome then
      MvPolynomial.C (vR V (canon F (subIx w.val))) else 0)
    (fun G' => ∑ w : Fin 2,
      if (G' (w.val + 1)).isSome then vR V (rcanon H (OLumpAux.shift H G' w.val)) else 0)
    (fun F G' k' a' δ' R' => by
      simp only [ev, map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hc : canon F (subIx w.val) = rcanon H (OLumpAux.shift H G' w.val) := by
        rw [canon_shift]
        exact canon_eq (rel_shift R' w.val)
      rw [isSome_rel R' (w.val + 1), hc]
      split_ifs <;> simp)
    (2 ^ H) (2 ^ H - 1) (by omega) (by omega) _ G a δ R (by have := R.le; omega)
  unfold pot
  rw [show pend H P q = ks.filter fun k => decide (∃ x ∈ P.1.queue, nameAt P.2 q k = some x.2)
      from rfl, ← hG, rexp_filter _ _ _ _ _ ks G hpar hP, htrim, hmain, sub_eq_zero]
  have hR : vR (matAt lam H r p (tauOf d) *ᵥ V) (stateR H P.2 q)
      = (matAt lam H r p (tauOf d) *ᵥ V) ⟨_, hst⟩ := by
    unfold vR
    rw [dite_eq_left_of_eq_true (eq_true hst)]
  rw [hR, matAt_mulVec]

end ChildPot

end ArwHighDim.Seeded.Lower.LowerCut
