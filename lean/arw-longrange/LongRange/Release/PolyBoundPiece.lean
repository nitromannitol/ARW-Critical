/-
The bound per site of the coefficients (`PolyBoundPiece`, line 186 of the text): the sum of the
coefficients of the sets through one site is bounded uniformly in the graph.

The coefficient of a set of `q` or more sites vanishes, so only smaller sets are summed. Then the
measure is split by its roots. The part from the root `w` is the part from the root `0` translated
by `w`, its mass is at most `K ^ a`, and a given site lies in the translate of a set of fewer than
`q` sites for at most `q` translations.
-/
import LongRange.StageBReleasePoly
import LongRange.StageBReleaseRoot

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

namespace PolyBoundRow

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## The row sum of one step -/

/-- There are at most `8 ^ |T|` terms with all sites in `T`. -/
lemma card_terms (T : Finset V) :
    (Finset.univ.filter fun τ : Term V => sites τ ⊆ T).card ≤ 8 ^ T.card := by
  have h : (Finset.univ.filter fun τ : Term V => sites τ ⊆ T) ⊆
      T.powerset ×ˢ T.powerset ×ˢ T.powerset := by
    intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sites,
      Finset.union_subset_iff] at hτ
    simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨hτ.1.1, hτ.1.2, hτ.2⟩
  refine (Finset.card_le_card h).trans (le_of_eq ?_)
  rw [Finset.card_product, Finset.card_product, Finset.card_powerset,
    show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_mul]
  ring

omit [DecidableEq V] in
private lemma pathW_total [AddCommGroup V] {P : V → V → ℝ} (hR : ∀ a, ∑ b, P a b = 1) (D : ℕ) :
    ∑ Y : Fin (2 ^ D) → V, pathW P D Y = 1 := by
  unfold pathW
  rw [← Fintype.prod_sum fun (_ : Fin (2 ^ D)) v => P 0 v]
  simp [hR]

/-- The sum of the entries of one step from a term which occurs is bounded uniformly. -/
lemma row_bound (hStep : StepBound) {lam : ℝ} (hlam : 0 < lam) (q D : ℕ) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (p r : ℝ),
    (∀ x y, 0 ≤ P x y) → (∀ x, ∑ y, P x y = 1) → (∀ x y z, P (x + z) (y + z) = P x y) →
    p ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
    ∀ τ : Term V, Valid q D τ → ∑ τ' : Term V, |step P (sOf lam) p r D τ τ'| ≤ K := by
  obtain ⟨K, hK, h⟩ := hStep lam hlam q D
  set N := 2 * q + 1 + q * 2 ^ D with hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine ⟨(N : ℝ) + K * ((N : ℝ) * (8 : ℝ) ^ (N + 2 ^ D)),
    add_pos hNpos (mul_pos hK (mul_pos hNpos (by positivity))), ?_⟩
  intro V _ _ _ P p r h0 h1 hT hp hr τ hτ
  have hsites : (sites τ).card ≤ N := by
    have e : sites τ = τ.1 ∪ τ.2.2 := by unfold sites; rw [Finset.union_eq_left.2 hτ.1]
    rw [e]
    refine (Finset.card_union_le _ _).trans ?_
    have := hτ.2.2.1
    have := hτ.2.2.2
    omega
  have hC : τ.2.2.card ≤ N := (Finset.card_le_card Finset.subset_union_right).trans hsites
  have hsr : |sOf lam - r| ≤ 1 := by
    have hs0 : 0 ≤ sOf lam := div_nonneg hlam.le (by linarith)
    have hs1 : sOf lam ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    exact abs_sub_le_iff.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hfirst : ∑ τ' : Term V,
      (if ∃ j ∈ τ.2.2, τ' = (insert j τ.1, insert j τ.2.1, τ.2.2.erase j)
        then |sOf lam - r| else 0) ≤ (N : ℝ) := by
    refine (Finset.sum_le_sum (g := fun τ' => ∑ j ∈ τ.2.2,
      if τ' = (insert j τ.1, insert j τ.2.1, τ.2.2.erase j) then (1 : ℝ) else 0)
      fun τ' _ => ?_).trans ?_
    · have hnn : ∀ j ∈ τ.2.2, (0 : ℝ) ≤
          if τ' = (insert j τ.1, insert j τ.2.1, τ.2.2.erase j) then 1 else 0 :=
        fun _ _ => by split_ifs <;> norm_num
      split_ifs with hex
      · obtain ⟨j, hj, e⟩ := hex
        exact hsr.trans (le_of_eq_of_le (ite_eq_left e).symm (Finset.single_le_sum hnn hj))
      · exact Finset.sum_nonneg hnn
    · rw [Finset.sum_comm]
      simpa using (Nat.cast_le (α := ℝ)).2 hC
  refine (Finset.sum_le_sum fun τ' _ => h V P p r h0 h1 hT hp hr τ hτ τ').trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := sites τ)]
  refine add_le_add hfirst (mul_le_mul_of_nonneg_left ?_ hK.le)
  refine (Finset.sum_le_card_nsmul _ _ ((8 : ℝ) ^ (N + 2 ^ D)) fun j _ => ?_).trans ?_
  · rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun Y => pathW P D Y * (8 : ℝ) ^ (N + 2 ^ D))
      fun Y _ => ?_).trans (by rw [← Finset.sum_mul, pathW_total h1, one_mul])
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => h0 _ _)
    set T := sites τ ∪ (Finset.range (2 ^ D)).image (posY D j Y) with hTdef
    have hTcard : T.card ≤ N + 2 ^ D := by
      refine (Finset.card_union_le _ _).trans (add_le_add hsites ?_)
      exact Finset.card_image_le.trans (Finset.card_range _).le
    refine (Finset.sum_le_sum (g := fun τ' : Term V => if sites τ' ⊆ T then (1 : ℝ) else 0)
      fun τ' _ => ?_).trans ?_
    · split_ifs with ha hb
      · exact le_rfl
      · exact absurd ha.2 hb
      · exact zero_le_one
      · exact le_rfl
    · rw [Finset.sum_boole]
      exact_mod_cast (card_terms T).trans (Nat.pow_le_pow_right (by norm_num) hTcard)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsites) (by positivity)

/-! ## The measure from one root -/

open Classical in
/-- The step from the terms which occur only. -/
noncomputable def stepV (q : ℕ) (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (τ τ' : Term V) : ℝ :=
  if Valid q D τ then step P s p r D τ τ' else 0

/-- The coefficient measure after `a` releases from the single root `w`. -/
noncomputable def muAt (q : ℕ) (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (w : V) : ℕ → Term V → ℝ
  | 0, τ => if τ = (∅, ∅, {w}) then 1 else 0
  | a + 1, τ' => ∑ τ : Term V, muAt q P s p r D w a τ * stepV q P s p r D τ τ'

lemma mu_split (hSupport : SupportPiece) (P : V → V → ℝ) (s p r : ℝ) (q D : ℕ) :
    ∀ a, a < q → ∀ τ : Term V, mu P s p r D a τ = ∑ w, muAt q P s p r D w a τ
  | 0, _, τ => by
    simp only [mu, muAt]
    split_ifs with h
    · obtain ⟨v, rfl⟩ := h
      simp [Prod.ext_iff]
    · exact (Finset.sum_eq_zero fun w _ => ite_eq_right fun e => h ⟨w, e⟩).symm
  | a + 1, ha, τ' => by
    simp only [mu, muAt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.sum_mul, ← mu_split hSupport P s p r q D a (by omega) τ]
    by_cases h : mu P s p r D a τ = 0
    · simp [h]
    obtain ⟨h1, h2, h3, -, h4⟩ := hSupport V P s p r D a τ h
    have : a * 2 ^ D ≤ q * 2 ^ D := Nat.mul_le_mul_right _ (by omega)
    rw [stepV, ite_eq_left ⟨h1, h2, by omega, by omega⟩]

lemma muAt_mass (P : V → V → ℝ) (s p r : ℝ) (q D : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hrow : ∀ τ : Term V, Valid q D τ → ∑ τ', |step P s p r D τ τ'| ≤ K) (w : V) :
    ∀ a, ∑ τ : Term V, |muAt q P s p r D w a τ| ≤ K ^ a
  | 0 => by
    have e : ∀ τ : Term V, |muAt q P s p r D w 0 τ| =
        if τ = (∅, ∅, {w}) then (1 : ℝ) else 0 := fun τ => by
      simp only [muAt]
      split_ifs <;> simp
    simp [e]
  | a + 1 => by
    have hV : ∀ τ : Term V, ∑ τ', |stepV q P s p r D τ τ'| ≤ K := fun τ => by
      unfold stepV
      split_ifs with h
      exacts [hrow τ h, by simpa using hK]
    calc ∑ τ' : Term V, |muAt q P s p r D w (a + 1) τ'|
        ≤ ∑ τ' : Term V, ∑ τ : Term V,
            |muAt q P s p r D w a τ| * |stepV q P s p r D τ τ'| := by
          refine Finset.sum_le_sum fun τ' _ => ?_
          simp only [muAt]
          exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun τ _ => abs_mul _ _)
      _ = ∑ τ : Term V, |muAt q P s p r D w a τ| * ∑ τ', |stepV q P s p r D τ τ'| := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ ≤ ∑ τ : Term V, |muAt q P s p r D w a τ| * K :=
          Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hV τ) (abs_nonneg _)
      _ ≤ K ^ a * K := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (muAt_mass P s p r q D hK hrow w a) hK
      _ = K ^ (a + 1) := (pow_succ K a).symm

/-! ## Translation -/

variable [AddCommGroup V]

/-- The translation of terms by `z`, with its inverse. -/
def shiftEquiv (z : V) : Term V ≃ Term V where
  toFun := shiftT z
  invFun := shiftT (-z)
  left_inv τ := by
    simp only [shiftT, Finset.image_image, Function.comp_def, add_neg_cancel_right,
      Finset.image_id', Prod.mk.eta]
  right_inv τ := by
    simp only [shiftT, Finset.image_image, Function.comp_def, neg_add_cancel_right,
      Finset.image_id', Prod.mk.eta]

omit [Fintype V] in
lemma valid_shift (q D : ℕ) (z : V) (τ : Term V) : Valid q D (shiftT z τ) ↔ Valid q D τ := by
  have hz : Function.Injective fun x : V => x + z := add_left_injective z
  simp only [Valid, shiftT, Finset.image_subset_image_iff hz, Finset.disjoint_image hz,
    Finset.card_image_of_injective _ hz]

lemma muAt_shift (hShift : StepShift) (P : V → V → ℝ) (s p r : ℝ) (q D : ℕ)
    (hT : ∀ x y u, P (x + u) (y + u) = P x y) (w : V) :
    ∀ (a : ℕ) (τ : Term V),
      muAt q P s p r D w a τ = muAt q P s p r D 0 a (shiftT (-w) τ)
  | 0, τ => by
    simp only [muAt]
    refine if_congr ?_ rfl rfl
    rw [← (shiftEquiv (-w)).injective.eq_iff]
    simp [shiftEquiv, shiftT]
  | a + 1, τ' => by
    simp only [muAt]
    rw [← (shiftEquiv (-w)).sum_comp
      (fun τ => muAt q P s p r D 0 a τ * stepV q P s p r D τ (shiftT (-w) τ'))]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have e : stepV q P s p r D (shiftT (-w) τ) (shiftT (-w) τ') = stepV q P s p r D τ τ' := by
      unfold stepV
      rw [hShift V P s p r D (-w) hT τ τ']
      by_cases h : Valid q D τ
      · rw [ite_eq_left ((valid_shift q D (-w) τ).2 h), ite_eq_left h]
      · rw [ite_eq_right fun h' => h ((valid_shift q D (-w) τ).1 h'), ite_eq_right h]
    change _ = muAt q P s p r D 0 a (shiftT (-w) τ) *
      stepV q P s p r D (shiftT (-w) τ) (shiftT (-w) τ')
    rw [e, ← muAt_shift hShift P s p r q D hT w a τ]

/-- Summed over the translations, the terms `(S, A, ∅)` with `A` of fewer than `q` sites through a
given site cost at most `q` times the whole mass. -/
lemma through_le (g : Term V → ℝ) (hg : ∀ τ, 0 ≤ g τ) (q : ℕ) (v : V) :
    ∑ w : V, ∑ A ∈ Finset.univ.filter (fun A : Finset V => v ∈ A ∧ A.card < q),
      ∑ S : Finset V, g (shiftT (-w) (S, A, ∅)) ≤ (q : ℝ) * ∑ τ : Term V, g τ := by
  set G : Finset V → ℝ := fun A => ∑ S : Finset V, g (S, A, ∅) with hG
  have hGnn : ∀ A, 0 ≤ G A := fun A => Finset.sum_nonneg fun S _ => hg _
  have hS : ∀ (w : V) (A : Finset V),
      ∑ S : Finset V, g (shiftT (-w) (S, A, ∅)) = G (A.image (· + -w)) := by
    intro w A
    simp only [hG]
    rw [← (Equiv.addRight (-w)).finsetCongr.sum_comp
      (fun S => g (S, A.image (· + -w), ∅))]
    simp [shiftT, Finset.map_eq_image]
  have hA : ∀ w : V,
      ∑ A ∈ Finset.univ.filter (fun A : Finset V => v ∈ A ∧ A.card < q), G (A.image (· + -w)) =
        ∑ A : Finset V, if v + -w ∈ A ∧ A.card < q then G A else 0 := by
    intro w
    rw [Finset.sum_filter, ← (Equiv.addRight (-w)).finsetCongr.sum_comp
      (fun A => if v + -w ∈ A ∧ A.card < q then G A else 0)]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hm : v + -w ∈ A.map (Equiv.addRight (-w)).toEmbedding ↔ v ∈ A :=
      Finset.mem_map' (Equiv.addRight (-w)).toEmbedding
    have hi : A.map (Equiv.addRight (-w)).toEmbedding = A.image (· + -w) :=
      Finset.map_eq_image _ _
    simp only [Equiv.finsetCongr_apply, hm, Finset.card_map]
    rw [hi]
  simp only [hS, hA]
  rw [Finset.sum_comm]
  have hone : ∀ A : Finset V,
      ∑ w : V, (if v + -w ∈ A ∧ A.card < q then G A else 0) ≤ (q : ℝ) * G A := by
    intro A
    by_cases h : A.card < q
    · have hcard : (Finset.univ.filter fun w : V => v + -w ∈ A).card ≤ q := by
        refine (Finset.card_le_card_of_injOn (fun w => v + -w) (t := A)
          (fun w hw => ?_) (fun a _ b _ e => neg_injective (add_left_cancel e))).trans h.le
        simpa using hw
      simp only [h, and_true]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hGnn A)
    · simp only [h, and_false, ite_false, Finset.sum_const_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (hGnn A)
  refine (Finset.sum_le_sum fun A _ => hone A).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [hG, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun A _ =>
    Finset.single_le_sum (f := fun C => g (S, A, C)) (fun _ _ => hg _) (Finset.mem_univ ∅)

end PolyBoundRow

open PolyBoundRow in
theorem PolyBoundPiece_holds : PolyBoundPiece := by
  intro hShift hSupport hStep lam hlam q _
  obtain ⟨K, hK, hrow⟩ := row_bound hStep hlam q (2 * q)
  refine ⟨∑ a ∈ Finset.Ico 1 q, (q : ℝ) * K ^ a,
    Finset.sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hK.le _), ?_⟩
  intro V _ _ _ P p r h0 h1 hT hp hr v
  have hsub : (Finset.univ.filter fun A : Finset V => v ∈ A ∧ A.card < q) ⊆
      Finset.univ.filter fun A => v ∈ A := fun A hA =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hA).2.1⟩
  rw [← Finset.sum_subset hsub fun A hA hn => by
    rw [coef_eq_zero hSupport q P (sOf lam) p r (2 * q) A
      (Or.inr (not_lt.1 fun h => hn (Finset.mem_filter.2
        ⟨Finset.mem_univ _, (Finset.mem_filter.1 hA).2, h⟩))), abs_zero]]
  refine (Finset.sum_le_sum (g := fun A => ∑ a ∈ Finset.Ico 1 q, ∑ S : Finset V, ∑ w : V,
    |muAt q P (sOf lam) p r (2 * q) w a (S, A, ∅)|) fun A _ => ?_).trans ?_
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
    rw [mu_split hSupport P (sOf lam) p r q (2 * q) a (Finset.mem_Ico.1 ha).2]
    exact Finset.abs_sum_le_sum_abs _ _
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_congr rfl fun A _ => Finset.sum_comm, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun A _ =>
    Finset.sum_congr rfl fun S _ => congrArg abs
      (muAt_shift hShift.1 P (sOf lam) p r q (2 * q) hT w a (S, A, ∅))]
  refine (through_le (fun τ => |muAt q P (sOf lam) p r (2 * q) 0 a τ|)
    (fun _ => abs_nonneg _) q v).trans ?_
  exact mul_le_mul_of_nonneg_left
    (muAt_mass P (sOf lam) p r q (2 * q) hK.le (hrow V P p r h0 h1 hT hp hr) 0 a)
    (Nat.cast_nonneg _)

end Release
end StageB
end ArwLongrange
