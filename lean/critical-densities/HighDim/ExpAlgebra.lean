/-
Sums and products of expansions (piece `ExpAlgebra` of Pieces.lean).
-/
import HighDim.Pieces
import HighDim.Shared

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim
namespace ExpAlg

variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}

/-! ### Connectedness -/

omit [Fintype V] in
theorem conn_iff (U : Finset (Finset V)) :
    Conn U ↔ ∀ P : Finset V → Prop, (∀ A ∈ U, ∀ B ∈ U, ¬ Disjoint A B → (P A ↔ P B)) →
      ∀ A ∈ U, ∀ B ∈ U, (P A ↔ P B) := by
  constructor
  · intro h P hP
    have key : ∀ A ∈ U, ∀ B ∈ U, P A → P B := by
      intro A hA B hB hPA
      by_contra hPB
      have hsub : U.filter P ⊂ U :=
        (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2
          ⟨B, hB, fun h' => hPB (Finset.mem_filter.1 h').2⟩
      obtain ⟨X, hX, Y, hY, hXY⟩ := h _ hsub ⟨A, Finset.mem_filter.2 ⟨hA, hPA⟩⟩
      rw [Finset.mem_sdiff, Finset.mem_filter] at hY
      rw [Finset.mem_filter] at hX
      exact hY.2 ⟨hY.1, (hP X hX.1 Y hY.1 hXY).1 hX.2⟩
    exact fun A hA B hB => ⟨key A hA B hB, key B hB A hA⟩
  · intro h T hT hne
    by_contra hcon
    obtain ⟨A, hA⟩ := hne
    obtain ⟨B, hB, hBT⟩ := Finset.exists_of_ssubset hT
    have := h (fun X => X ∈ T) (by
      intro X hX Y hY hXY
      constructor
      · intro hXT
        by_contra hYT
        exact hcon ⟨X, hXT, Y, Finset.mem_sdiff.2 ⟨hY, hYT⟩, hXY⟩
      · intro hYT
        by_contra hXT
        exact hcon ⟨Y, hYT, X, Finset.mem_sdiff.2 ⟨hX, hXT⟩, fun d => hXY d.symm⟩)
      A (hT.subset hA) B hB
    exact hBT (this.1 hA)

omit [Fintype V] in
/-- A family whose members all meet one of them is connected. -/
theorem conn_hub (U : Finset (Finset V)) (W : Finset V) (hW : W ∈ U)
    (h : ∀ Y ∈ U, Y = W ∨ ¬ Disjoint Y W) : Conn U := by
  rw [conn_iff]
  intro P hP A hA B hB
  have key : ∀ Y ∈ U, (P Y ↔ P W) := by
    intro Y hY
    rcases h Y hY with rfl | hYW
    · rfl
    · exact hP Y hY W hW hYW
  rw [key A hA, key B hB]

omit [Fintype V] in
theorem conn_glue (W : Finset V) (A B I : Finset (Finset V)) (hI : I ⊆ B)
    (hIW : ∀ S ∈ I, ¬ Disjoint S W) (hA : Conn (insert W A))
    (hB : Conn (insert (I.biUnion id) B)) (hne : ∀ Y ∈ B, Y.Nonempty) :
    Conn (insert W (A ∪ B)) := by
  rw [conn_iff]
  intro P hP
  have hsubA : insert W A ⊆ insert W (A ∪ B) :=
    Finset.insert_subset_insert _ Finset.subset_union_left
  have hmemB : ∀ Y ∈ B, Y ∈ insert W (A ∪ B) := fun Y hY =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ hY)
  have hWmem : W ∈ insert W (A ∪ B) := Finset.mem_insert_self _ _
  have h1 : ∀ Y ∈ insert W A, (P Y ↔ P W) := fun Y hY =>
    (conn_iff _).1 hA P (fun X hX Z hZ h => hP X (hsubA hX) Z (hsubA hZ) h) Y hY W
      (Finset.mem_insert_self _ _)
  have hSW : ∀ S ∈ I, (P S ↔ P W) := fun S hS =>
    hP S (hmemB S (hI hS)) W hWmem (hIW S hS)
  set J := I.biUnion id with hJ
  have hJmeet : ∀ Z, ¬ Disjoint J Z → ∃ S ∈ I, ¬ Disjoint S Z := by
    intro Z hZ
    obtain ⟨v, hvJ, hvZ⟩ := Finset.not_disjoint_iff.1 hZ
    obtain ⟨S, hS, hvS⟩ := Finset.mem_biUnion.1 hvJ
    exact ⟨S, hS, Finset.not_disjoint_iff.2 ⟨v, hvS, hvZ⟩⟩
  have hJZ : ∀ Z ∈ B, ¬ Disjoint J Z → (P Z ↔ P W) := by
    intro Z hZ h
    obtain ⟨S, hS, hSZ⟩ := hJmeet Z h
    rw [← hP S (hmemB S (hI hS)) Z (hmemB Z hZ) hSZ]
    exact hSW S hS
  have h2 : ∀ Y ∈ B, (P Y ↔ P W) := by
    intro Y hY
    by_cases hYJ : Y = J
    · refine hJZ Y hY ?_
      rw [← hYJ, disjoint_self]
      exact (hne Y hY).ne_empty
    have hstep : ∀ X ∈ insert J B, ∀ Z ∈ insert J B, ¬ Disjoint X Z →
        (X = J ∨ (X ∈ B ∧ (P X ↔ P W))) → (Z = J ∨ (Z ∈ B ∧ (P Z ↔ P W))) := by
      intro X _ Z hZ hXZ hQ
      by_cases hZJ : Z = J
      · exact Or.inl hZJ
      have hZB : Z ∈ B := (Finset.mem_insert.1 hZ).resolve_left hZJ
      refine Or.inr ⟨hZB, ?_⟩
      rcases hQ with rfl | ⟨hXB, hXP⟩
      · exact hJZ Z hZB hXZ
      · rw [← hP X (hmemB X hXB) Z (hmemB Z hZB) hXZ]
        exact hXP
    have := (conn_iff _).1 hB (fun X => X = J ∨ (X ∈ B ∧ (P X ↔ P W)))
      (fun X hX Z hZ h => ⟨hstep X hX Z hZ h, hstep Z hZ X hX (fun d => h d.symm)⟩)
      J (Finset.mem_insert_self _ _) Y (Finset.mem_insert_of_mem hY)
    rcases this.1 (Or.inl rfl) with h | h
    · exact absurd h hYJ
    · exact h.2
  have key : ∀ Y ∈ insert W (A ∪ B), (P Y ↔ P W) := by
    intro Y hY
    rcases Finset.mem_insert.1 hY with rfl | hY
    · rfl
    rcases Finset.mem_union.1 hY with hY | hY
    · exact h1 Y (Finset.mem_insert_of_mem hY)
    · exact h2 Y hY
  intro X hX Y hY
  rw [key X hX, key Y hY]

/-! ### Tuples -/

theorem fverts_eq (I : Finset (Spec V ℓ)) :
    fverts I = (I.image fun S => sverts S.1).biUnion id := by
  ext v
  simp only [fverts, sverts, slots, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, id]
  constructor
  · rintro (⟨a, ⟨S, hS, ha⟩, rfl⟩ | ⟨a, ⟨S, hS, ha⟩, rfl⟩)
    · exact ⟨_, ⟨S, hS, rfl⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)⟩
    · exact ⟨_, ⟨S, hS, rfl⟩, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)⟩
  · rintro ⟨W, ⟨S, hS, rfl⟩, hv⟩
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      exact Or.inl ⟨a, ⟨S, hS, ha⟩, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      exact Or.inr ⟨a, ⟨S, hS, ha⟩, rfl⟩

theorem tunion_append (a b : List (Finset (Spec V ℓ))) :
    tunion (a ++ b) = tunion a ∪ tunion b := by
  induction a with
  | nil => simp [tunion]
  | cons F a ih => rw [List.cons_append, tunion_cons, tunion_cons, ih, Finset.union_assoc]

theorem card_tunion_le (τ : List (Finset (Spec V ℓ))) : (tunion τ).card ≤ tevents τ := by
  induction τ with
  | nil => simp [tunion, tevents]
  | cons F τ ih =>
    rw [tunion_cons]
    refine (Finset.card_union_le _ _).trans ?_
    simpa [tevents] using ih

theorem tevents_append (a b : List (Finset (Spec V ℓ))) :
    tevents (a ++ b) = tevents a + tevents b := by
  simp [tevents]

theorem tval_append (β : ℝ → Measure (ℤ → Bool)) (x : Matrix V V ℝ) (t : ℝ)
    (a b : List (Finset (Spec V ℓ))) : tval β x t (a ++ b) = tval β x t a * tval β x t b := by
  simp [tval]

theorem tval_nonneg (β : ℝ → Measure (ℤ → Bool)) (x : Matrix V V ℝ) (t : ℝ)
    (τ : List (Finset (Spec V ℓ))) : 0 ≤ tval β x t τ := by
  refine List.prod_nonneg fun y hy => ?_
  obtain ⟨F, _, rfl⟩ := List.mem_map.1 hy
  exact ENNReal.toReal_nonneg

theorem connTo_append (F : Finset (Spec V ℓ)) (a b : List (Finset (Spec V ℓ)))
    (ha : ConnTo (fverts F) a)
    (hb : ∃ I ⊆ tunion b, (∀ S ∈ I, ¬ Disjoint (sverts S.1) (fverts F)) ∧ ConnTo (fverts I) b) :
    ConnTo (fverts F) (a ++ b) := by
  obtain ⟨I, hI, hIW, hb⟩ := hb
  set f : Spec V ℓ → Finset V := fun S => sverts S.1 with hf
  have h1 : ∀ S ∈ I.image f, ¬ Disjoint S (fverts F) := by
    intro W hW
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hW
    exact hIW S hS
  have h2 : ∀ Y ∈ (tunion b).image f, Y.Nonempty := by
    intro Y hY
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.1 hY
    exact sverts_nonempty S
  have h3 : Conn (insert ((I.image f).biUnion id) ((tunion b).image f)) := by
    rw [← fverts_eq I]
    exact hb
  have h4 : Conn (insert (fverts F) ((tunion a).image f)) := ha
  have h5 := conn_glue (fverts F) ((tunion a).image f) ((tunion b).image f) (I.image f)
    (Finset.image_subset_image hI) h1 h4 h3 h2
  rw [← Finset.image_union, ← tunion_append] at h5
  exact h5

/-! ### Collecting the pairs of tuples with the same concatenation -/

abbrev Tup (V : Type) [Fintype V] [DecidableEq V] (ℓ : ℕ) := List (Finset (Spec V ℓ))

noncomputable def push (Q : Finset (Tup V ℓ × Tup V ℓ)) (w : Tup V ℓ × Tup V ℓ → ℝ)
    (τ : Tup V ℓ) : ℝ :=
  ∑ q ∈ Q.filter (fun q => q.1 ++ q.2 = τ), w q

noncomputable def cat (Q : Finset (Tup V ℓ × Tup V ℓ)) : Finset (Tup V ℓ) :=
  Q.image fun q => q.1 ++ q.2

theorem push_eq_zero (Q : Finset (Tup V ℓ × Tup V ℓ)) (w) (τ : Tup V ℓ) (h : τ ∉ cat Q) :
    push Q w τ = 0 := by
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [Finset.mem_filter] at hq
  exact absurd (Finset.mem_image.2 ⟨q, hq.1, hq.2⟩) h

theorem sum_push (Q : Finset (Tup V ℓ × Tup V ℓ)) (w) (S : Finset (Tup V ℓ)) (hS : cat Q ⊆ S)
    (v : Tup V ℓ → ℝ) :
    ∑ τ ∈ S, push Q w τ * v τ = ∑ q ∈ Q, w q * v (q.1 ++ q.2) := by
  rw [← Finset.sum_subset hS (fun τ _ h => by rw [push_eq_zero Q w τ h, zero_mul])]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : Tup V ℓ × Tup V ℓ => q.1 ++ q.2)
    (t := cat Q) (fun q hq => Finset.mem_image_of_mem _ hq)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [push, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [(Finset.mem_filter.1 hq).2]

theorem abs_push_le (Q : Finset (Tup V ℓ × Tup V ℓ)) (w) (M : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hQ : ∀ q ∈ Q, q.1.length ≤ M ∧ |w q| ≤ K) (τ : Tup V ℓ) :
    |push Q w τ| ≤ (M + 1 : ℕ) * K := by
  have hcard : (Q.filter fun q => q.1 ++ q.2 = τ).card ≤ M + 1 := by
    refine (Finset.card_le_card_of_injOn (t := Finset.range (M + 1)) (fun q => q.1.length)
      (fun q hq => ?_) (fun q hq q' hq' h => ?_)).trans_eq (Finset.card_range _)
    · have := (hQ q (Finset.mem_filter.1 hq).1).1
      exact Finset.mem_range.2 (Nat.lt_succ_of_le this)
    · have e := (Finset.mem_filter.1 hq).2.trans (Finset.mem_filter.1 hq').2.symm
      obtain ⟨e1, e2⟩ := List.append_inj e h
      exact Prod.ext e1 e2
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ K
    (fun q hq => (hQ q (Finset.mem_filter.1 hq).1).2)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hK

/-! ### The three operations -/

theorem prod_clause (M : ℕ) (C : ℝ) : ∃ M' : ℕ, ∃ C' : ℝ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (ℓ : ℕ)
      (E₁ E₂ : Exp V ℓ) (F : Finset (Spec V ℓ)) (m₁ m₂ : ℕ),
      E₁.Fits M C m₁ F → E₂.Hangs M C m₂ (fverts F) →
      ∃ E : Exp V ℓ, E.Fits M' C' (min m₁ (F.card + m₂)) F ∧
        (E₁.T = ∅ → E₂.T = ∅ → E.T = ∅ ∧ E.Coeffs C' (m₁ + m₂)) ∧
        ∀ (β : ℝ → Measure (ℤ → Bool)) (x : Matrix V V ℝ) (t a₁ a₂ : ℝ),
          E₁.Approx β x t a₁ → E₂.Approx β x t a₂ → E.Approx β x t (a₁ * a₂) := by
  refine ⟨2 * M, 3 * ((M + 1 : ℕ) * (C * C)), ?_⟩
  intro V _ _ ℓ E₁ E₂ F m₁ m₂ h₁ h₂
  obtain ⟨s₁, b₁, e₁⟩ := h₁
  obtain ⟨s₂, b₂, e₂⟩ := h₂
  have hC : 0 ≤ C := (abs_nonneg _).trans (b₁ []).1
  have hCC : 0 ≤ C * C := mul_nonneg hC hC
  set w0 : Tup V ℓ × Tup V ℓ → ℝ := fun q => E₁.c q.1 * E₂.c q.2 with hw0
  set w1 : Tup V ℓ × Tup V ℓ → ℝ := fun q => |E₁.c q.1| * E₂.r q.2 with hw1
  set w2 : Tup V ℓ × Tup V ℓ → ℝ := fun q => E₁.r q.1 * |E₂.c q.2| with hw2
  set w3 : Tup V ℓ × Tup V ℓ → ℝ := fun q => E₁.r q.1 * E₂.r q.2 with hw3
  have n1 : ∀ q, 0 ≤ w1 q := fun q => mul_nonneg (abs_nonneg _) (b₂ _).2.1
  have n2 : ∀ q, 0 ≤ w2 q := fun q => mul_nonneg (b₁ _).2.1 (abs_nonneg _)
  have n3 : ∀ q, 0 ≤ w3 q := fun q => mul_nonneg (b₁ _).2.1 (b₂ _).2.1
  have u0 : ∀ q, |w0 q| ≤ C * C := fun q => by
    rw [hw0]; simp only [abs_mul]
    exact mul_le_mul (b₁ _).1 (b₂ _).1 (abs_nonneg _) hC
  have u1 : ∀ q, |w1 q| ≤ C * C := fun q => by
    rw [abs_of_nonneg (n1 q)]
    exact mul_le_mul (b₁ _).1 (b₂ _).2.2 (b₂ _).2.1 hC
  have u2 : ∀ q, |w2 q| ≤ C * C := fun q => by
    rw [abs_of_nonneg (n2 q)]
    exact mul_le_mul (b₁ _).2.2 (b₂ _).1 (abs_nonneg _) hC
  have u3 : ∀ q, |w3 q| ≤ C * C := fun q => by
    rw [abs_of_nonneg (n3 q)]
    exact mul_le_mul (b₁ _).2.2 (b₂ _).2.2 (b₂ _).2.1 hC
  have bd : ∀ (A B : Finset (Tup V ℓ)) (w), A ⊆ E₁.T ∪ E₁.R → (∀ q, |w q| ≤ C * C) →
      ∀ τ, |push (A ×ˢ B) w τ| ≤ (M + 1 : ℕ) * (C * C) := by
    intro A B w hA hw τ
    exact abs_push_le _ _ M _ hCC
      (fun q hq => ⟨(s₁ _ (hA (Finset.mem_product.1 hq).1)).1, hw q⟩) τ
  have nn : ∀ (Q : Finset (Tup V ℓ × Tup V ℓ)) (w), (∀ q, 0 ≤ w q) → ∀ τ, 0 ≤ push Q w τ :=
    fun Q w hw τ => Finset.sum_nonneg fun q _ => hw q
  set T := cat (E₁.T ×ˢ E₂.T) with hT
  set R := cat (E₁.T ×ˢ E₂.R) ∪ cat (E₁.R ×ˢ E₂.T) ∪ cat (E₁.R ×ˢ E₂.R) with hR
  set r : Tup V ℓ → ℝ := fun τ => push (E₁.T ×ˢ E₂.R) w1 τ + push (E₁.R ×ˢ E₂.T) w2 τ
    + push (E₁.R ×ˢ E₂.R) w3 τ with hr
  have hcoef : ∀ τ, |push (E₁.T ×ˢ E₂.T) w0 τ| ≤ 3 * ((M + 1 : ℕ) * (C * C)) ∧ 0 ≤ r τ ∧
      r τ ≤ 3 * ((M + 1 : ℕ) * (C * C)) := by
    intro τ
    have hK : (0 : ℝ) ≤ (M + 1 : ℕ) * (C * C) := mul_nonneg (Nat.cast_nonneg _) hCC
    refine ⟨?_, ?_, ?_⟩
    · have := bd E₁.T E₂.T w0 Finset.subset_union_left u0 τ
      linarith
    · exact add_nonneg (add_nonneg (nn _ _ n1 τ) (nn _ _ n2 τ)) (nn _ _ n3 τ)
    · have a1 := (le_abs_self _).trans (bd E₁.T E₂.R w1 Finset.subset_union_left u1 τ)
      have a2 := (le_abs_self _).trans (bd E₁.R E₂.T w2 Finset.subset_union_right u2 τ)
      have a3 := (le_abs_self _).trans (bd E₁.R E₂.R w3 Finset.subset_union_right u3 τ)
      rw [hr]; simp only; linarith
  have shape : ∀ a ∈ E₁.T ∪ E₁.R, ∀ b ∈ E₂.T ∪ E₂.R,
      (a ++ b).length ≤ 2 * M ∧ (∀ G ∈ a ++ b, G.card ≤ 2 * M) ∧ F ⊆ tunion (a ++ b) ∧
        ConnTo (fverts F) (a ++ b) := by
    intro a ha b hb
    obtain ⟨al, ac, aF, aconn⟩ := s₁ a ha
    obtain ⟨bl, bc, bI⟩ := s₂ b hb
    refine ⟨by rw [List.length_append]; omega, ?_, ?_, connTo_append F a b aconn bI⟩
    · intro G hG
      rcases List.mem_append.1 hG with hG | hG
      · have := ac G hG; omega
      · have := bc G hG; omega
    · rw [tunion_append]
      exact aF.trans Finset.subset_union_left
  have memcat : ∀ (A B : Finset (Tup V ℓ)), A ⊆ E₁.T ∪ E₁.R → B ⊆ E₂.T ∪ E₂.R → ∀ τ ∈ cat (A ×ˢ B),
      τ.length ≤ 2 * M ∧ (∀ G ∈ τ, G.card ≤ 2 * M) ∧ F ⊆ tunion τ ∧ ConnTo (fverts F) τ := by
    intro A B hA hB τ hτ
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hτ
    obtain ⟨qa, qb⟩ := Finset.mem_product.1 hq
    exact shape _ (hA qa) _ (hB qb)
  have hFa : ∀ a ∈ E₁.T, F.card ≤ tevents a := fun a ha =>
    (Finset.card_le_card (s₁ a (Finset.mem_union_left _ ha)).2.2.1).trans (card_tunion_le a)
  have ev : ∀ τ ∈ R, (τ ∈ cat (E₁.T ×ˢ E₂.R) ∧ F.card + m₂ ≤ tevents τ) ∨
      (τ ∈ cat (E₁.R ×ˢ E₂.T) ∧ m₁ ≤ tevents τ) ∨
      (τ ∈ cat (E₁.R ×ˢ E₂.R) ∧ m₁ + m₂ ≤ tevents τ) := by
    intro τ hτ
    rw [hR, Finset.mem_union, Finset.mem_union] at hτ
    rcases hτ with (hτ | hτ) | hτ
    · refine Or.inl ⟨hτ, ?_⟩
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hτ
      obtain ⟨qa, qb⟩ := Finset.mem_product.1 hq
      rw [tevents_append]
      exact add_le_add (hFa _ qa) (e₂ _ qb)
    · refine Or.inr (Or.inl ⟨hτ, ?_⟩)
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hτ
      obtain ⟨qa, _⟩ := Finset.mem_product.1 hq
      rw [tevents_append]
      exact (e₁ _ qa).trans (Nat.le_add_right _ _)
    · refine Or.inr (Or.inr ⟨hτ, ?_⟩)
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hτ
      obtain ⟨qa, qb⟩ := Finset.mem_product.1 hq
      rw [tevents_append]
      exact add_le_add (e₁ _ qa) (e₂ _ qb)
  refine ⟨⟨T, R, push (E₁.T ×ˢ E₂.T) w0, r⟩, ⟨?_, hcoef, ?_⟩, ?_, ?_⟩
  · intro τ hτ
    rw [Finset.mem_union] at hτ
    rcases hτ with hτ | hτ
    · exact memcat _ _ Finset.subset_union_left Finset.subset_union_left τ hτ
    · change τ ∈ R at hτ
      rw [hR, Finset.mem_union, Finset.mem_union] at hτ
      rcases hτ with (hτ | hτ) | hτ
      · exact memcat _ _ Finset.subset_union_left Finset.subset_union_right τ hτ
      · exact memcat _ _ Finset.subset_union_right Finset.subset_union_left τ hτ
      · exact memcat _ _ Finset.subset_union_right Finset.subset_union_right τ hτ
  · intro τ hτ
    rcases ev τ hτ with h | h | h
    · exact (min_le_right _ _).trans h.2
    · exact (min_le_left _ _).trans h.2
    · exact (min_le_left _ _).trans ((Nat.le_add_right _ _).trans h.2)
  · intro h1 h2
    refine ⟨by simp [hT, cat, h1], hcoef, fun τ hτ => ?_⟩
    rcases ev τ hτ with h | h | h
    · rw [h1] at h; simp [cat] at h
    · rw [h2] at h; simp [cat] at h
    · exact h.2
  · intro β x t a₁ a₂ ha₁ ha₂
    unfold Exp.Approx at ha₁ ha₂ ⊢
    simp only
    set v : Tup V ℓ → ℝ := tval β x t with hv
    have v0 : ∀ τ, 0 ≤ v τ := tval_nonneg β x t
    have va : ∀ a b : Tup V ℓ, v (a ++ b) = v a * v b := tval_append β x t
    set S₁ := ∑ τ ∈ E₁.T, E₁.c τ * v τ with hS₁
    set S₂ := ∑ τ ∈ E₂.T, E₂.c τ * v τ with hS₂
    set ρ₁ := ∑ τ ∈ E₁.R, E₁.r τ * v τ with hρ₁
    set ρ₂ := ∑ τ ∈ E₂.R, E₂.r τ * v τ with hρ₂
    set P₁ := ∑ τ ∈ E₁.T, |E₁.c τ| * v τ with hP₁
    set P₂ := ∑ τ ∈ E₂.T, |E₂.c τ| * v τ with hP₂
    have split : ∀ (A B : Finset (Tup V ℓ)) (f g : Tup V ℓ → ℝ),
        ∑ q ∈ A ×ˢ B, f q.1 * g q.2 * v (q.1 ++ q.2)
          = (∑ a ∈ A, f a * v a) * (∑ b ∈ B, g b * v b) := by
      intro A B f g
      rw [Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [va]; ring
    have main : ∑ τ ∈ T, push (E₁.T ×ˢ E₂.T) w0 τ * v τ = S₁ * S₂ := by
      rw [sum_push _ _ _ (by rw [hT]), hw0]
      exact split _ _ _ _
    have rest : ∑ τ ∈ R, r τ * v τ = P₁ * ρ₂ + ρ₁ * P₂ + ρ₁ * ρ₂ := by
      rw [hr]
      simp only [add_mul, Finset.sum_add_distrib]
      have k1 : cat (E₁.T ×ˢ E₂.R) ⊆ R := fun τ h =>
        Finset.mem_union_left _ (Finset.mem_union_left _ h)
      have k2 : cat (E₁.R ×ˢ E₂.T) ⊆ R := fun τ h =>
        Finset.mem_union_left _ (Finset.mem_union_right _ h)
      have k3 : cat (E₁.R ×ˢ E₂.R) ⊆ R := fun τ h => Finset.mem_union_right _ h
      rw [sum_push _ _ R k1, sum_push _ _ R k2, sum_push _ _ R k3, hw1, hw2, hw3]
      rw [split _ _ (fun a => abs (E₁.c a)) E₂.r,
        split _ _ E₁.r (fun b => abs (E₂.c b)),
        split _ _ E₁.r E₂.r]
    rw [main, rest]
    have hS1 : |S₁| ≤ P₁ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun τ _ => ?_))
      rw [abs_mul, abs_of_nonneg (v0 τ)]
    have hS2 : |S₂| ≤ P₂ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun τ _ => ?_))
      rw [abs_mul, abs_of_nonneg (v0 τ)]
    have r1 : 0 ≤ ρ₁ := (abs_nonneg _).trans ha₁
    have r2 : 0 ≤ ρ₂ := (abs_nonneg _).trans ha₂
    have P10 : 0 ≤ P₁ := (abs_nonneg _).trans hS1
    have id3 : a₁ * a₂ - S₁ * S₂
        = S₁ * (a₂ - S₂) + (a₁ - S₁) * S₂ + (a₁ - S₁) * (a₂ - S₂) := by ring
    rw [id3]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]; exact mul_le_mul hS1 ha₂ (abs_nonneg _) P10
    · rw [abs_mul]; exact mul_le_mul ha₁ hS2 (abs_nonneg _) r1
    · rw [abs_mul]; exact mul_le_mul ha₁ ha₂ (abs_nonneg _) r1

theorem finsum_clause (V : Type) [Fintype V] [DecidableEq V] (ℓ : ℕ) (ι : Type) [DecidableEq ι]
    (J : Finset ι) (E : ι → Exp V ℓ) (C : ℝ) (m N : ℕ) (hC : 0 ≤ C)
    (hE : ∀ i ∈ J, (E i).Coeffs C m)
    (hN : ∀ τ, (J.filter fun i => τ ∈ (E i).T ∪ (E i).R).card ≤ N) :
    ∃ E' : Exp V ℓ, E'.T ⊆ J.biUnion (fun i => (E i).T) ∧
      E'.R ⊆ J.biUnion (fun i => (E i).R) ∧ E'.Coeffs (N * C) m ∧
      ∀ (β : ℝ → Measure (ℤ → Bool)) (x : Matrix V V ℝ) (t : ℝ) (a : ι → ℝ),
        (∀ i ∈ J, (E i).Approx β x t (a i)) → E'.Approx β x t (∑ i ∈ J, a i) := by
  have bound : ∀ (τ : Tup V ℓ) (f : ι → ℝ), (∀ i ∈ J, |f i| ≤ C) →
      (∀ i ∈ J, f i ≠ 0 → τ ∈ (E i).T ∪ (E i).R) → |∑ i ∈ J, f i| ≤ N * C := by
    intro τ f hf hs
    rw [← Finset.sum_filter_of_ne hs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ C
      (fun i hi => hf i (Finset.mem_filter.1 hi).1)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN τ) hC
  have swap : ∀ (A : ι → Finset (Tup V ℓ)) (f : ι → Tup V ℓ → ℝ) (v : Tup V ℓ → ℝ),
      ∑ τ ∈ J.biUnion A, (∑ i ∈ J, if τ ∈ A i then f i τ else 0) * v τ
        = ∑ i ∈ J, ∑ τ ∈ A i, f i τ * v τ := by
    intro A f v
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.subset_biUnion_of_mem A hi)]
  refine ⟨⟨J.biUnion (fun i => (E i).T), J.biUnion (fun i => (E i).R),
    fun τ => ∑ i ∈ J, if τ ∈ (E i).T then (E i).c τ else 0,
    fun τ => ∑ i ∈ J, if τ ∈ (E i).R then (E i).r τ else 0⟩,
    Finset.Subset.refl _, Finset.Subset.refl _, ⟨fun τ => ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · refine bound τ _ (fun i hi => ?_) (fun i _ h => ?_)
    · split_ifs
      · exact ((hE i hi).1 τ).1
      · simpa using hC
    · split_ifs at h with h'
      · exact Finset.mem_union_left _ h'
      · exact absurd rfl h
  · refine Finset.sum_nonneg fun i hi => ?_
    split_ifs
    · exact ((hE i hi).1 τ).2.1
    · exact le_rfl
  · refine (le_abs_self _).trans (bound τ _ (fun i hi => ?_) (fun i _ h => ?_))
    · split_ifs
      · rw [abs_of_nonneg ((hE i hi).1 τ).2.1]
        exact ((hE i hi).1 τ).2.2
      · simpa using hC
    · split_ifs at h with h'
      · exact Finset.mem_union_right _ h'
      · exact absurd rfl h
  · intro τ hτ
    obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.1 hτ
    exact (hE i hi).2 τ h
  · intro β x t a ha
    unfold Exp.Approx at ha ⊢
    simp only
    rw [swap (fun i => (E i).T) (fun i => (E i).c), swap (fun i => (E i).R) (fun i => (E i).r),
      ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ha)

end ExpAlg

open ExpAlg in
theorem ExpAlgebra_holds : ExpAlgebra := by
  refine ⟨prod_clause, fun M C => ?_, fun V _ _ ℓ ι _ J E C m N => finsum_clause V ℓ ι J E C m N⟩
  refine ⟨M, (2 : ℕ) * C, fun V _ _ ℓ E₁ E₂ F m h₁ h₂ => ?_⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans (h₁.2.1 []).1
  set E : Bool → Exp V ℓ := fun b => cond b E₁ E₂ with hE
  have hco : ∀ i ∈ Finset.univ, (E i).Coeffs C m := by
    rintro (_ | _) _
    · exact h₂.2
    · exact h₁.2
  obtain ⟨E', hT, hR, hco', happ⟩ := finsum_clause V ℓ Bool Finset.univ E C m 2 hC hco
    (fun τ => (Finset.card_filter_le _ _).trans (by simp))
  refine ⟨E', ⟨fun τ hτ => ?_, hco'⟩, fun t1 t2 => ?_, fun β x t a₁ a₂ ha₁ ha₂ => ?_⟩
  · have : ∃ i, τ ∈ (E i).T ∪ (E i).R := by
      rcases Finset.mem_union.1 hτ with hτ | hτ
      · obtain ⟨i, _, h⟩ := Finset.mem_biUnion.1 (hT hτ)
        exact ⟨i, Finset.mem_union_left _ h⟩
      · obtain ⟨i, _, h⟩ := Finset.mem_biUnion.1 (hR hτ)
        exact ⟨i, Finset.mem_union_right _ h⟩
    obtain ⟨(_ | _), h⟩ := this
    · exact h₂.1 τ h
    · exact h₁.1 τ h
  · refine Finset.subset_empty.1 (hT.trans ?_)
    intro τ hτ
    obtain ⟨(_ | _), _, h⟩ := Finset.mem_biUnion.1 hτ
    · change τ ∈ E₂.T at h; rwa [t2] at h
    · change τ ∈ E₁.T at h; rwa [t1] at h
  · have := happ β x t (fun b => cond b a₁ a₂) (by
      rintro (_ | _) _
      · exact ha₂
      · exact ha₁)
    simpa using this

end ArwHighDim
