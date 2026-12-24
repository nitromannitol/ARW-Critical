/-
The coefficient of a set through two sites after at most two releases (lines 190-195 and 217-221 of
the text).
-/
import LongRange.StageBReleasePair

set_option autoImplicit false

open ArwMonotonicity ArwDensity

namespace ArwLongrange.StageB.Release

namespace LevelTwo

variable {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℝ} {s p r : ℝ} {D : ℕ}

/-- A sum against the measure after one release is a sum over roots and `C`. -/
lemma levelOne_sum (h1 : LevelOnePiece) (F : Term V → ℝ) :
    ∑ τ : Term V, mu P s p r D 1 τ * F τ =
      ∑ v : V, ∑ C ∈ Finset.univ.filter (fun C : Finset V => v ∉ C),
        mu P s p r D 1 ({v}, {v}, C) * F ({v}, {v}, C) := by
  set g : (_ : V) × Finset V → Term V := fun q => ({q.1}, {q.1}, q.2) with hg
  set T := (Finset.univ : Finset V).sigma fun v => Finset.univ.filter fun C : Finset V => v ∉ C
    with hT
  have hinj : Set.InjOn g T := by
    rintro ⟨a, A⟩ _ ⟨b, B⟩ _ h
    simp only [hg, Prod.mk.injEq, Finset.singleton_inj] at h
    obtain ⟨rfl, -, rfl⟩ := h
    rfl
  rw [Finset.sum_sigma']
  change _ = ∑ q ∈ T, mu P s p r D 1 (g q) * F (g q)
  rw [← Finset.sum_image (f := fun τ => mu P s p r D 1 τ * F τ) hinj]
  refine (Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ => ?_).symm
  by_contra h
  obtain ⟨v, e1, e2, e3⟩ := (h1 V P s p r D).2 τ (left_ne_zero_of_mul h)
  refine hτ (Finset.mem_image.2 ⟨⟨v, τ.2.2⟩, by simp [hT, e3], ?_⟩)
  exact Prod.ext e1.symm (Prod.ext e2.symm rfl)

/-- A level-one term with no centred bit produces nothing. -/
lemma step_noBit (v : V) (τ' : Term V) : step P s p r D ({v}, {v}, ∅) τ' = 0 := by
  have h : ∀ E ∈ ({v} : Finset V).powerset, E.ssubsets.erase ∅ = ∅ := by
    intro E hE
    refine Finset.eq_empty_of_forall_notMem fun E' h => ?_
    rw [Finset.mem_erase, Finset.mem_ssubsets] at h
    have h1 := Finset.card_lt_card h.2
    have h2 := Finset.card_le_card (Finset.mem_powerset.1 hE)
    have h3 := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h.1)
    rw [Finset.card_singleton] at h2
    omega
  have hg : gamma P s p r D {v} {v} τ' = 0 := by
    rw [gamma, Finset.sdiff_self]
    rfl
  unfold step
  dsimp only
  rw [ite_eq_left rfl, hg, Finset.sum_eq_zero fun E hE => by rw [h E hE, Finset.sum_empty],
    neg_zero, add_zero]

/-- No coefficient on a coordinate which is not read. -/
lemma cf_free (ρ : V → ℝ) (f : (V → Bool) → ℝ) (B : Finset V) (j : V) (hj : j ∈ B)
    (hf : ∀ x b, f (Function.update x j b) = f x) : cf ρ f B = 0 := by
  unfold cf
  refine Finset.sum_ninvolution (fun x => Function.update x j (!x j)) (fun x => ?_)
    (fun x _ h => ?_) (fun x => Finset.mem_univ _) (fun x => ?_)
  · rw [hf, ← mul_add]
    refine mul_eq_zero_of_right _ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have e : ∏ i ∈ Finset.univ.erase j,
          (if i ∈ B then (if Function.update x j (!x j) i then (1 : ℝ) else -1)
            else (if Function.update x j (!x j) i then ρ i else 1 - ρ i))
        = ∏ i ∈ Finset.univ.erase j,
          (if i ∈ B then (if x i then (1 : ℝ) else -1) else (if x i then ρ i else 1 - ρ i)) :=
      Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [e, ← add_mul, ite_eq_left hj, ite_eq_left hj, Function.update_self]
    cases x j <;> simp
  · have := congrFun h j
    simp at this
  · simp

/-- `phiOne` does not read the coordinate of the released site when it carries no flag. -/
lemma phi_free (S F C : Finset V) (j : V) (hj : j ∉ F) (x : V → Bool) (b : Bool) :
    phiOne P s p r D S F C j (Function.update x j b) = phiOne P s p r D S F C j x := by
  unfold phiOne phiRel
  refine Finset.sum_congr rfl fun z _ => congrArg _ (Finset.sum_congr rfl fun E hE => ?_)
  have e1 : (∏ i ∈ E, if Function.update x j b i then (0 : ℝ) else 1)
      = ∏ i ∈ E, if x i then (0 : ℝ) else 1 :=
    Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne]
      rintro rfl
      exact hj (Finset.mem_powerset.1 hE hi)
  have e2 : heldBits S (Function.update x j b) z
      = Function.update (heldBits S x z) j (if j ∈ S then b || z j else b) := by
    funext i
    rcases eq_or_ne i j with rfl | h
    · simp [heldBits]
    · simp [heldBits, Function.update_of_ne h]
  have e3 : ∀ g a c, relTrunc P s p D S E j g (Function.update a j c)
      = relTrunc P s p D S E j g a := fun g a c => by
    simp only [relTrunc, Function.update_idem]
  rw [e1, e2, e3]

/-- Which `B` of `put` give the term of the pair. -/
lemma put_target (v w j : V) (B : Finset V) (hvw : v ≠ w) (_hj : j ≠ v) :
    (({v, w}, {v, w}, ∅) : Term V) = (insert j {v}, insert j (B ∩ {v}), B \ insert j {v}) ↔
      j = w ∧ (B = {v} ∨ B = {v, w}) := by
  have _ := ‹Fintype V›
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hw : w ∈ insert j ({v} : Finset V) :=
      h1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
    have hjw : j = w := by
      rcases Finset.mem_insert.1 hw with h | h
      · exact h.symm
      · exact absurd (Finset.mem_singleton.1 h) hvw.symm
    subst hjw
    refine ⟨rfl, ?_⟩
    have hv : v ∈ B := by
      have : v ∈ insert j (B ∩ {v}) := h2 ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.1 this with h | h
      · exact absurd h hvw
      · exact (Finset.mem_inter.1 h).1
    have hsub : B ⊆ {v, j} := by
      rw [Finset.pair_comm]
      exact Finset.sdiff_eq_empty_iff_subset.1 h3.symm
    by_cases hw : j ∈ B
    · exact .inr (hsub.antisymm
        (Finset.insert_subset_iff.2 ⟨hv, Finset.singleton_subset_iff.2 hw⟩))
    · refine .inl (Finset.Subset.antisymm (fun i hi => ?_) (Finset.singleton_subset_iff.2 hv))
      rcases Finset.mem_insert.1 (hsub hi) with h | h
      · exact Finset.mem_singleton.2 h
      · exact absurd (Finset.mem_singleton.1 h ▸ hi) hw
  · rintro ⟨rfl, rfl | rfl⟩
    · refine ⟨Finset.pair_comm _ _, ?_, ?_⟩
      · rw [Finset.inter_self]
        exact Finset.pair_comm _ _
      · exact (Finset.sdiff_eq_empty_iff_subset.2 (by simp)).symm
    · refine ⟨Finset.pair_comm _ _, ?_, ?_⟩
      · rw [Finset.inter_singleton_of_mem (Finset.mem_insert_self _ _)]
        exact Finset.pair_comm _ _
      · rw [Finset.pair_comm, Finset.sdiff_self]

/-- One step from `({v}, {v}, C)` into the pair term. -/
lemma step_pair (v w : V) (C : Finset V) (hvw : v ≠ w) (hv : v ∉ C) :
    step P s p r D ({v}, {v}, C) ({v, w}, {v, w}, ∅) =
      if w ∈ C then (C.card : ℝ)⁻¹ * val2 P s p r D v w C else 0 := by
  rcases eq_or_ne C ∅ with rfl | hC
  · rw [step_noBit, ite_eq_right (Finset.notMem_empty w)]
  have hput : ∀ j ∈ C, put r {v} j (phiOne P s p r D {v} {v} C j) ({v, w}, {v, w}, ∅)
      = if j = w then val2 P s p r D v w C else 0 := by
    intro j hj
    have hjv : j ≠ v := fun h => hv (h ▸ hj)
    unfold put
    simp only [put_target v w j _ hvw hjv]
    split_ifs with h
    · subst h
      simp only [true_and]
      have hne : ({v} : Finset V) ≠ {v, j} := fun e => by
        have : j ∈ ({v} : Finset V) := e ▸ by simp
        exact hvw (Finset.mem_singleton.1 this).symm
      have hf : Finset.univ.filter (fun B : Finset V => B = {v} ∨ B = {v, j})
          = {{v}, {v, j}} := by
        ext B
        simp
      rw [← Finset.sum_filter, hf, Finset.sum_pair hne,
        cf_free _ _ {v, j} j (by simp) (phi_free _ _ _ _ (by simpa using hjv)), add_zero]
      rfl
    · exact Finset.sum_eq_zero fun B _ => ite_eq_right fun c => h c.1
  unfold step
  dsimp only
  rw [ite_eq_right hC]
  unfold stepOne
  rw [Finset.sum_congr rfl hput, Finset.sum_ite_eq']
  split_ifs <;> simp

/-- The only set through `v` and `w` produced at level two is `{v, w}`. -/
lemma step_shape (u v w : V) (C S A : Finset V) (hvw : v ≠ w) (hv : v ∈ A) (hw : w ∈ A)
    (h : step P s p r D ({u}, {u}, C) (S, A, ∅) ≠ 0) :
    u ∈ ({v, w} : Finset V) ∧ S = {v, w} ∧ A = {v, w} := by
  rcases eq_or_ne C ∅ with rfl | hC
  · exact absurd (step_noBit u _) h
  unfold step at h
  dsimp only at h
  rw [ite_eq_right hC] at h
  unfold stepOne at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  obtain ⟨B, -, hB⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  obtain ⟨e, -⟩ := ite_ne_right_iff.1 hB
  simp only [Prod.mk.injEq] at e
  obtain ⟨hS, hA, -⟩ := e
  have hAS : A ⊆ {j, u} := by
    rw [hA]
    exact Finset.insert_subset_insert _ Finset.inter_subset_right
  have hvwA : ({v, w} : Finset V) ⊆ A :=
    Finset.insert_subset_iff.2 ⟨hv, Finset.singleton_subset_iff.2 hw⟩
  have e2 : ({v, w} : Finset V) = {j, u} := Finset.eq_of_subset_of_card_le (hvwA.trans hAS)
    (by rw [Finset.card_pair hvw]; exact Finset.card_le_two)
  exact ⟨e2 ▸ by simp, hS.trans e2.symm, (hAS.trans e2.symm.subset).antisymm hvwA⟩

end LevelTwo

open LevelTwo in
theorem LevelTwoPiece_holds : LevelTwoPiece := by
  intro h1 V _ _ P s p r D v w hvw
  have two : ∀ τ' : Term V, mu P s p r D 2 τ' =
      ∑ u : V, ∑ C ∈ Finset.univ.filter (fun C : Finset V => u ∉ C),
        mu P s p r D 1 ({u}, {u}, C) * step P s p r D ({u}, {u}, C) τ' :=
    fun τ' => levelOne_sum h1 fun τ => step P s p r D τ τ'
  have half : ∀ a b : V, a ≠ b → ∑ C ∈ Finset.univ.filter (fun C : Finset V => a ∉ C),
      mu P s p r D 1 ({a}, {a}, C) * step P s p r D ({a}, {a}, C) ({a, b}, {a, b}, ∅)
        = pairT P s p r D a b := by
    intro a b hab
    rw [pairT, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun C _ => ?_
    by_cases ha : a ∈ C
    · simp [ha]
    · rw [ite_eq_left ha, step_pair a b C hab ha]
      by_cases hb : b ∈ C
      · rw [ite_eq_left hb, ite_eq_left ⟨hb, ha⟩]
        ring
      · rw [ite_eq_right hb, ite_eq_right fun c => hb c.1, mul_zero]
  refine ⟨?_, fun A hv hw => ?_⟩
  · rw [two, ← Finset.sum_subset (Finset.subset_univ {v, w}), Finset.sum_pair hvw, half v w hvw,
      Finset.pair_comm v w, half w v hvw.symm]
    intro u _ hu
    refine Finset.sum_eq_zero fun C _ => mul_eq_zero_of_right _ ?_
    by_contra h
    exact hu (step_shape u v w C _ _ hvw (by simp) (by simp) h).1
  have one : ∑ S : Finset V, mu P s p r D 1 (S, A, ∅) = 0 := by
    refine Finset.sum_eq_zero fun S _ => ?_
    by_contra h
    obtain ⟨u, -, e, -⟩ := (h1 V P s p r D).2 _ h
    have e' : A = {u} := e
    rw [e', Finset.mem_singleton] at hv hw
    exact hvw (hv.trans hw.symm)
  have shape : ∀ S, mu P s p r D 2 (S, A, ∅) ≠ 0 → S = {v, w} ∧ A = {v, w} := by
    intro S h
    rw [two] at h
    obtain ⟨u, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨C, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (step_shape u v w C S A hvw hv hw (right_ne_zero_of_mul h)).2
  rw [coef, show Finset.Ico 1 3 = {1, 2} from rfl, Finset.sum_pair (by decide), one, zero_add]
  split_ifs with hA
  · subst hA
    refine Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun S _ hS => ?_
    by_contra h
    exact hS (shape S h).1
  · refine Finset.sum_eq_zero fun S _ => ?_
    by_contra h
    exact hA (shape S h).2

end ArwLongrange.StageB.Release
