/-
The coefficient of `Q({v, w})` after two release steps: only `(R1)` at `v` and then `(R1)` at `w`
reach it, and the sum runs over the sets of centred bits left by the first release.
-/
import HighDimSeeded.Lower.Cuts.AdjPath

set_option autoImplicit false

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

private lemma adjAlg_path (E : Finset (Torus d n)) (x : Rel d n) (S : Finset (Torus d n))
    (h : ¬ x.1 ⊆ S) : pathC S E x = 0 := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    rw [pathC, Finset.sum_eq_zero, zero_div]
    intro j _
    have hj := (Finset.mem_sdiff.1 j.2).1
    have hne : x ≠ (S, E, j.val) := by
      rintro rfl
      exact h (Finset.Subset.refl _)
    rw [ih _ (Finset.erase_ssubset hj) fun h' => h (h'.trans (Finset.erase_subset _ _))]
    simp [hne]

private lemma adjAlg_conv (x : Rel d n) (F : Finset (Torus d n)) (h : ¬ x.1 ⊆ F) :
    convC F x = 0 := by
  induction F using Finset.strongInduction with
  | _ F ih =>
    rw [convC, neg_eq_zero]
    refine Finset.sum_eq_zero fun E _ => ?_
    have hE := Finset.mem_ssubsets.1 (Finset.mem_filter.1 E.2).1
    rw [ih _ hE fun h' => h (h'.trans hE.subset), adjAlg_path _ x F h]
    simp

/-- The second release step from the term with one held site. -/
private lemma adjAlg_second (lam r p : ℝ) (b₀ : ℕ) (v w : Torus d n) (hw : w ≠ v)
    (C : Finset (Torus d n)) :
    (∑ t' : Term d n, if t'.2.2 = ∅ ∧ t'.2.1 = {v, w} then
        Next lam r p b₀ ({v}, {v}, C) t' else 0)
      = if w ∈ C then adj2 lam r p b₀ v w C / (C.card : ℝ) else 0 := by
  have hpair : insert w ({v} : Finset (Torus d n)) = {v, w} := Finset.pair_comm _ _
  have hwS : w ∉ ({v} : Finset (Torus d n)) := by simpa using hw
  have hT : ∀ t' : Term d n,
      (if t'.2.2 = ∅ ∧ t'.2.1 = {v, w} then Next lam r p b₀ ({v}, {v}, C) t' else 0)
        = if t' = ({v, w}, {v, w}, ∅) then
            (if w ∈ C then adj2 lam r p b₀ v w C / (C.card : ℝ) else 0) else 0 := by
    rintro ⟨S', F', C'⟩
    by_cases hP : C' = ∅ ∧ F' = {v, w}
    swap
    · have hne : (S', F', C') ≠ ({v, w}, {v, w}, ∅) := by
        simp only [ne_eq, Prod.mk.injEq]
        exact fun h => hP ⟨h.2.2, h.2.1⟩
      simp [hP, hne]
    obtain ⟨rfl, rfl⟩ := hP
    have hiff : ((S', ({v, w} : Finset (Torus d n)), (∅ : Finset (Torus d n)))
        = ({v, w}, {v, w}, ∅)) ↔ S' = {v, w} := by simp
    simp only [and_self, ite_true, hiff]
    by_cases hC : C.Nonempty
    · have hK : ∀ j ∈ C, j ≠ w →
          K1 lam r p b₀ ({v}, {v}, C) j (S', {v, w}, ∅) = 0 := by
        intro j _ hj
        refine ite_eq_right_iff.2 fun h => absurd (h.2.1 (by simp : w ∈ ({v, w} : Finset _))) ?_
        rw [h.1]
        simp [hw, Ne.symm hj]
      have hsum : (∑ j ∈ C, K1 lam r p b₀ ({v}, {v}, C) j (S', {v, w}, ∅))
          = if w ∈ C then K1 lam r p b₀ ({v}, {v}, C) w (S', {v, w}, ∅) else 0 := by
        split_ifs with hwC
        · exact Finset.sum_eq_single w hK fun h => absurd hwC h
        · exact Finset.sum_eq_zero fun j hj => hK j hj fun h => hwC (h ▸ hj)
      have hw1 : K1 lam r p b₀ ({v}, {v}, C) w (S', {v, w}, ∅)
          = if S' = {v, w} then adj2 lam r p b₀ v w C else 0 := by
        unfold K1 adj2
        refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
        simp only [hpair]
        refine ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩
        · rw [h]
        · exact Finset.disjoint_empty_left _
      rw [Next, ite_eq_left_iff.2 fun h => absurd hC h, hsum, hw1]
      split_ifs <;> simp
    · have hwC : w ∉ C := fun h => hC ⟨w, h⟩
      have h0 : (∑ x : Rel d n, freeC {v} {v} x *
          K2 lam r p b₀ (x.1, x.2.1, ∅) x.2.2 (S', {v, w}, ∅)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x.1 ⊆ {v}
        · refine mul_eq_zero_of_right _ (ite_eq_right_iff.2 fun h => absurd (h.2.1
            (by simp : w ∈ ({v, w} : Finset _))) ?_)
          rw [h.1]
          exact fun h' => hwS (hx h')
        · rw [freeC, adjAlg_conv x _ hx, adjAlg_path _ x _ hx]
          simp
      rw [Next, ite_eq_right_iff.2 fun h => absurd h hC, h0]
      simp [hwC]
  rw [Finset.sum_congr rfl fun t' _ => hT t', Finset.sum_ite_eq']
  simp

theorem AdjAlgStmt_holds : AdjAlgStmt := by
  intro d n lam r p b₀ v w hw
  have h1 : ∀ t : Term d n,
      Phi lam r p b₀ v 1 t = K1 lam r p b₀ (∅, ∅, {v}) v t := by
    intro t
    simp [Phi, Next]
    rw [Finset.sum_eq_single ((∅, ∅, {v}) : Term d n)]
    · simp
    · intro t' _ ht'
      simp [ht']
    · simp
  have h2 : ∀ t' : Term d n, Phi lam r p b₀ v 2 t'
      = ∑ t : Term d n, Phi lam r p b₀ v 1 t * Next lam r p b₀ t t' := fun _ => rfl
  have hswap : aC lam r p b₀ v 2 {v, w}
      = ∑ t : Term d n, Phi lam r p b₀ v 1 t *
          ∑ t' : Term d n, if t'.2.2 = ∅ ∧ t'.2.1 = {v, w} then Next lam r p b₀ t t' else 0 := by
    simp only [aC, h2, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => ?_
    split_ifs <;> simp
  set S := Finset.univ.filter (fun Cs : Finset (Torus d n) => w ∈ Cs ∧ v ∉ Cs) with hS
  let g : Finset (Torus d n) → Term d n := fun Cs => ({v}, {v}, Cs)
  have key : ∀ t : Term d n, (Phi lam r p b₀ v 1 t *
      ∑ t' : Term d n, if t'.2.2 = ∅ ∧ t'.2.1 = {v, w} then Next lam r p b₀ t t' else 0)
        = if t ∈ S.image g then
            adj1 lam r p b₀ v t.2.2 * adj2 lam r p b₀ v w t.2.2 / (t.2.2.card : ℝ)
          else 0 := by
    rintro ⟨A, F, C⟩
    have himg : (A, F, C) ∈ S.image g ↔ A = {v} ∧ F = {v} ∧ w ∈ C ∧ v ∉ C := by
      simp only [Finset.mem_image, hS, Finset.mem_filter, Finset.mem_univ, true_and, g,
        Prod.mk.injEq]
      constructor
      · rintro ⟨Cs, h, hA, hF, rfl⟩
        exact ⟨hA.symm, hF.symm, h⟩
      · rintro ⟨hA, hF, h⟩
        exact ⟨C, h, hA.symm, hF.symm, rfl⟩
    rw [h1]
    by_cases hc : A = {v} ∧ F ⊆ A ∧ Disjoint C A
    swap
    · have h0 : K1 lam r p b₀ (∅, ∅, {v}) v (A, F, C) = 0 :=
        ite_eq_right_iff.2 fun h => absurd h hc
      have hni : (A, F, C) ∉ S.image g := by
        rw [himg]
        rintro ⟨hA, hF, _, hvC⟩
        refine hc ⟨hA, ?_, ?_⟩
        · rw [hA, hF]
        · rw [hA]
          exact Finset.disjoint_singleton_right.2 hvC
      rw [h0, zero_mul, ite_eq_right_iff.2 fun h => absurd h hni]
    obtain ⟨rfl, hF, hd⟩ := hc
    have hvC : v ∉ C := Finset.disjoint_singleton_right.1 hd
    have h0 : K1 lam r p b₀ (∅, ∅, {v}) v ({v}, F, C)
        = coefM lam r p (G1 r b₀ ∅ ∅ {v} v) F C :=
      ite_eq_left_iff.2 fun h => absurd ⟨rfl, hF, hd⟩ h
    rw [h0]
    rcases Finset.subset_singleton_iff.1 hF with rfl | rfl
    · have hz : coefM lam r p (G1 r b₀ ∅ ∅ {v} v) ∅ C = 0 := by
        simp [coefM, G1]
      have hni : (({v}, ∅, C) : Term d n) ∉ S.image g := by
        rw [himg]
        exact fun h => Finset.singleton_ne_empty v h.2.1.symm
      rw [hz, zero_mul, ite_eq_right_iff.2 fun h => absurd h hni]
    · rw [adjAlg_second lam r p b₀ v w hw C]
      by_cases hwC : w ∈ C
      · have hi : (({v}, {v}, C) : Term d n) ∈ S.image g := himg.2 ⟨rfl, rfl, hwC, hvC⟩
        rw [ite_eq_left_iff.2 fun h => absurd hwC h, ite_eq_left_iff.2 fun h => absurd hi h]
        exact (mul_div_assoc _ _ _).symm
      · have hni : (({v}, {v}, C) : Term d n) ∉ S.image g := fun h => hwC (himg.1 h).2.2.1
        rw [ite_eq_right_iff.2 fun h => absurd h hwC, ite_eq_right_iff.2 fun h => absurd h hni,
          mul_zero]
  rw [hswap, Finset.sum_congr rfl fun t _ => key t, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_image]
  intro a _ b _ h
  exact (Prod.mk.inj (Prod.mk.inj h).2).2

end ArwHighDim.Seeded.Lower.LowerCut
