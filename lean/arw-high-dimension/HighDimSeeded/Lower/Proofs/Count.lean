/-
`CountStmt`, a part of the row `PolyStmt` (o.390-393): a coherent family of polynomials averaged
over all words is a polynomial in `1 / (2 d)`.

A word of dimension `m + D` comes from a word on `m + |I|` axes by an embedding of the axes which
fixes the first `m`; the number of such pairs depends only on how many other axes the word uses.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Cuts.Poly

set_option autoImplicit false

namespace ArwHighDim.Seeded.Lower.LowerCut

open Finset MvPolynomial

namespace Count

variable {m k D : ℕ}

/-- The first `m` axes fixed, the other `k` sent by `e`. -/
def lift (e : Fin k ↪ Fin D) : Fin (m + k) ↪ Fin (m + D) :=
  finSumFinEquiv.symm.toEmbedding.trans
    (((Function.Embedding.refl (Fin m)).sumMap e).trans finSumFinEquiv.toEmbedding)

lemma lift_castAdd (e : Fin k ↪ Fin D) (a : Fin m) :
    lift e (Fin.castAdd k a) = Fin.castAdd D a := by
  simp [lift]

lemma lift_natAdd (e : Fin k ↪ Fin D) (j : Fin k) :
    lift e (Fin.natAdd m j) = Fin.natAdd m (e j) := by
  simp [lift]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The axes beyond the first `m` that a word uses. -/
def used (w : I → Fin (m + D) × Bool) : Finset (Fin D) :=
  univ.filter fun j => ∃ i, (w i).1 = Fin.natAdd m j

omit [DecidableEq I] in
lemma mem_used (w : I → Fin (m + D) × Bool) (j : Fin D) :
    j ∈ used w ↔ ∃ i, (w i).1 = Fin.natAdd m j := by
  simp [used]

omit [DecidableEq I] in
lemma card_used_le (w : I → Fin (m + D) × Bool) : (used w).card ≤ Fintype.card I := by
  have h : (used w).map ⟨Fin.natAdd m, Fin.natAdd_injective D m⟩ ⊆ univ.image fun i => (w i).1 := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_map.1 ha
    obtain ⟨i, hi⟩ := (mem_used w j).1 hj
    exact mem_image.2 ⟨i, mem_univ _, hi⟩
  have := (card_le_card h).trans card_image_le
  rwa [card_map, card_univ] at this

omit [DecidableEq I] in
lemma used_relab (e : Fin k ↪ Fin D) (w : I → Fin (m + k) × Bool) :
    used (relab (lift e) (fun _ => false) w) = (used w).map e := by
  ext j
  rw [mem_used, Finset.mem_map]
  simp only [mem_used]
  constructor
  · rintro ⟨i, hi⟩
    change lift e (w i).1 = _ at hi
    obtain ⟨a, ha⟩ | ⟨a, ha⟩ : (∃ a, (w i).1 = Fin.castAdd k a) ∨ ∃ a, (w i).1 = Fin.natAdd m a :=
      Fin.addCases (motive := fun x => (∃ a, x = Fin.castAdd k a) ∨ ∃ a, x = Fin.natAdd m a)
        (fun a => Or.inl ⟨a, rfl⟩) (fun a => Or.inr ⟨a, rfl⟩) (w i).1
    · rw [ha, lift_castAdd] at hi
      have := congrArg Fin.val hi
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    · rw [ha, lift_natAdd] at hi
      exact ⟨a, ⟨i, ha⟩, Fin.natAdd_injective D m hi⟩
  · rintro ⟨a, ⟨i, hi⟩, rfl⟩
    exact ⟨i, show lift e (w i).1 = _ by rw [hi, lift_natAdd]⟩

/-- The number of embeddings whose range holds `U`. -/
noncomputable def holding (k : ℕ) (U : Finset (Fin D)) : ℕ :=
  (univ.filter fun e : Fin k ↪ Fin D => U ⊆ univ.map e).card

lemma holding_congr {U V : Finset (Fin D)} (h : U.card = V.card) : holding k U = holding k V := by
  classical
  set σ : Equiv.Perm (Fin D) := (equivOfCardEq h).extendSubtype with hσ
  have hUV : U.map σ.toEmbedding = V := by
    refine eq_of_subset_of_card_le (fun a ha => ?_) (by rw [card_map, h])
    obtain ⟨b, hb, rfl⟩ := mem_map.1 ha
    exact Equiv.extendSubtype_mem _ b hb
  refine card_equiv (Equiv.embeddingCongr (Equiv.refl (Fin k)) σ) fun e => ?_
  have he : Equiv.embeddingCongr (Equiv.refl (Fin k)) σ e = e.trans σ.toEmbedding := by
    ext a
    rfl
  simp only [mem_filter, mem_univ, true_and]
  rw [he, ← map_map, ← hUV, map_subset_map]

lemma holding_mul (U : Finset (Fin D)) :
    holding k U * D.choose U.card = D.descFactorial k * k.choose U.card := by
  calc holding k U * D.choose U.card
      = ∑ V ∈ powersetCard U.card (univ : Finset (Fin D)), holding k V := by
        rw [sum_congr rfl fun V hV => holding_congr (mem_powersetCard.1 hV).2, sum_const,
          card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    _ = ∑ e : Fin k ↪ Fin D, ∑ V ∈ powersetCard U.card (univ : Finset (Fin D)),
          if V ⊆ univ.map e then 1 else 0 := by
        rw [sum_comm]
        simp only [holding, card_filter]
    _ = ∑ _e : Fin k ↪ Fin D, k.choose U.card := by
        refine sum_congr rfl fun e _ => ?_
        have : (powersetCard U.card (univ : Finset (Fin D))).filter (fun V => V ⊆ univ.map e)
            = powersetCard U.card (univ.map e) := by
          ext V
          simp [mem_powersetCard, and_comm]
        rw [← card_filter, this, card_powersetCard, card_map, card_univ, Fintype.card_fin]
    _ = D.descFactorial k * k.choose U.card := by
        rw [sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
          smul_eq_mul]

/-- The pairs which give the word `w` are as many as the embeddings holding its axes. -/
lemma card_fibre (w : I → Fin (m + D) × Bool) :
    (univ.filter fun x : (Fin k ↪ Fin D) × (I → Fin (m + k) × Bool) =>
      relab (lift x.1) (fun _ => false) x.2 = w).card = holding k (used w) := by
  refine card_bij (fun x _ => x.1) (fun x hx => ?_) (fun x hx y hy hxy => ?_) (fun e he => ?_)
  · refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [← (mem_filter.1 hx).2, used_relab]
    exact map_subset_map.2 (subset_univ _)
  · have h := (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm
    refine Prod.ext hxy (funext fun i => ?_)
    have hi := congrFun h i
    simp only [relab, Bool.false_xor, Prod.mk.injEq, ← hxy] at hi
    exact Prod.ext ((lift x.1).injective hi.1) hi.2
  · have hsub := (mem_filter.1 he).2
    have h : ∀ i, ∃ a : Fin (m + k), lift e a = (w i).1 := by
      intro i
      obtain ⟨a, ha⟩ | ⟨j, hj⟩ :
          (∃ a, (w i).1 = Fin.castAdd D a) ∨ ∃ j, (w i).1 = Fin.natAdd m j :=
        Fin.addCases (motive := fun x => (∃ a, x = Fin.castAdd D a) ∨ ∃ j, x = Fin.natAdd m j)
          (fun a => Or.inl ⟨a, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) (w i).1
      · exact ⟨Fin.castAdd k a, by rw [lift_castAdd, ha]⟩
      · obtain ⟨b, _, hb⟩ := mem_map.1 (hsub ((mem_used w j).2 ⟨i, hj⟩))
        exact ⟨Fin.natAdd m b, by rw [lift_natAdd, hb, hj]⟩
    choose a ha using h
    refine ⟨(e, fun i => (a i, (w i).2)), mem_filter.2 ⟨mem_univ _, funext fun i => ?_⟩, rfl⟩
    simp only [relab, Bool.false_xor, ha]

/-- The sum over the words of dimension `m + D` as a sum over the words on `m + k` axes. -/
lemma sum_words (g : (I → Fin (m + D) × Bool) → ℝ) (h : (I → Fin (m + k) × Bool) → ℝ)
    (hk : Fintype.card I = k) (hD : k ≤ D)
    (hg : ∀ (e : Fin k ↪ Fin D) w, g (relab (lift e) (fun _ => false) w) = h w) :
    ∑ w, g w = ∑ w, h w * ((D.choose (used w).card : ℝ) / k.choose (used w).card) := by
  have hdesc : (D.descFactorial k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 hD).ne'
  have hval : ∀ U : Finset (Fin D), U.card ≤ k →
      (holding k U : ℝ) = D.descFactorial k * k.choose U.card / D.choose U.card := by
    intro U hU
    have : (D.choose U.card : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (hU.trans hD)).ne'
    rw [eq_div_iff this]
    exact_mod_cast holding_mul (k := k) U
  have hne : ∀ U : Finset (Fin D), U.card ≤ k → (holding k U : ℝ) ≠ 0 := by
    intro U hU
    rw [hval U hU]
    refine div_ne_zero (mul_ne_zero hdesc ?_) ?_
    · exact_mod_cast (Nat.choose_pos hU).ne'
    · exact_mod_cast (Nat.choose_pos (hU.trans hD)).ne'
  have h1 : ∑ w, g w = ∑ x : (Fin k ↪ Fin D) × (I → Fin (m + k) × Bool),
      g (relab (lift x.1) (fun _ => false) x.2)
        / holding k (used (relab (lift x.1) (fun _ => false) x.2)) := by
    rw [← sum_fiberwise (univ : Finset ((Fin k ↪ Fin D) × (I → Fin (m + k) × Bool)))
      (fun x => relab (lift x.1) (fun _ => false) x.2)]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_congr rfl (g := fun _ => g w / holding k (used w)) fun x hx => by
        rw [(mem_filter.1 hx).2],
      sum_const, card_fibre, nsmul_eq_mul,
      mul_div_cancel₀ _ (hne _ (hk ▸ card_used_le w))]
  rw [h1, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun w _ => ?_
  have hw : (used w).card ≤ k := hk ▸ card_used_le w
  have h2 : ∀ e : Fin k ↪ Fin D, g (relab (lift e) (fun _ => false) w)
        / holding k (used (relab (lift e) (fun _ => false) w))
      = h w * (D.choose (used w).card) / (D.descFactorial k * k.choose (used w).card) := by
    intro e
    rw [hg, used_relab, hval _ (by rwa [card_map]), card_map, div_div_eq_mul_div]
  rw [sum_congr rfl fun e _ => h2 e, sum_const, card_univ, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc', mul_div_mul_left _ _ hdesc,
    mul_div_assoc]

end Count

open _root_.ArwHighDim.Seeded.Lower.LowerCut.Count

theorem CountStmt_holds : CountStmt := by
  intro I _ _ m f hf
  set k := Fintype.card I with hk
  let M : (I → Fin (m + k) × Bool) → ℕ := fun w => (used w).card
  refine ⟨∑ w : I → Fin (m + k) × Bool,
    bind₁ ![X 0, X 1, 0] (f (m + k) w) * C ((k.descFactorial (M w) : ℝ))⁻¹ * X 2 ^ (k - M w)
      * ∏ i ∈ range (M w), (C (1 / 2) - C ((m + i : ℕ) : ℝ) * X 2), ?_⟩
  intro d hd hd0 r p
  obtain ⟨D, rfl⟩ : ∃ D, d = m + D := ⟨d - m, by omega⟩
  have hD : k ≤ D := by omega
  rw [sum_words (k := k) (fun w => ev (f (m + D) w) r p 0) (fun w => ev (f (m + k) w) r p 0)
    hk.symm hD fun e w => by
      rw [hf (m + D) (lift e) (fun _ => false) fun a => ?_]
      refine Fin.addCases (fun b _ => ?_) (fun j hj => ?_) a
      · rw [lift_castAdd]
        exact ⟨rfl, rfl⟩
      · simp only [Fin.val_natAdd] at hj
        omega]
  set τ := tauOf (m + D) with hτ
  have hsub : ∀ Q : MvPolynomial (Fin 3) ℝ,
      eval ![r, p, τ] (bind₁ ![X 0, X 1, 0] Q) = ev Q r p 0 := by
    intro Q
    have : (fun i => eval ![r, p, τ] ((![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 3) ℝ) i))
        = ![r, p, 0] := by
      funext i
      fin_cases i <;> simp
    rw [ev, ← this]
    exact eval₂Hom_bind₁ _ _ _ _
  rw [ev, map_sum, sum_div]
  refine sum_congr rfl fun w _ => ?_
  have hMk : M w ≤ k := card_used_le w
  simp only [map_mul, map_pow, map_prod, map_sub, eval_C, eval_X, hsub]
  have h2d : (2 * ((m + D : ℕ) : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < ((m + D : ℕ) : ℝ) := by exact_mod_cast hd0
    positivity
  have hτ1 : τ * (2 * ((m + D : ℕ) : ℝ)) = 1 := by
    rw [hτ, tauOf]
    exact one_div_mul_cancel h2d
  have hprod : (∏ i ∈ range (M w), (1 / 2 - ((m + i : ℕ) : ℝ) * ![r, p, τ] 2))
      = τ ^ M w * D.descFactorial (M w) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, pow_eq_prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have hiD : i ≤ D := by
      have := mem_range.1 hi
      omega
    have h2 : ![r, p, τ] 2 = τ := rfl
    rw [h2, Nat.cast_sub hiD]
    push_cast at hτ1 ⊢
    linear_combination (-1 / 2 : ℝ) * hτ1
  have h2 : ![r, p, τ] 2 = τ := rfl
  rw [hprod, h2]
  have hc : (D.choose (M w) : ℝ) / k.choose (M w)
      = D.descFactorial (M w) / k.descFactorial (M w) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_left _ _ (by exact_mod_cast (Nat.factorial_pos _).ne')]
  have hpow : τ ^ (k - M w) * τ ^ M w = τ ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hMk]
  have hinv : ((2 * ((m + D : ℕ) : ℝ)) ^ k)⁻¹ = τ ^ k := by
    rw [hτ, tauOf, one_div, inv_pow]
  change ev (f (m + k) w) r p 0 * ((D.choose (M w) : ℝ) / k.choose (M w)) / _ = _
  rw [hc, div_eq_mul_inv _ ((2 * ((m + D : ℕ) : ℝ)) ^ k), hinv, ← hpow]
  ring

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.CountStmt_holds
