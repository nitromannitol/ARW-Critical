/-
The step of the nested cubes (lines 173-175).  A cube fails only if two children fail, or a child
has a bad half among its available vertices, or a first half misses the set of another child.
-/
import LongRange.Seed.CubeBad
import LongRange.WalkMassPiece
import LongRange.MarkLaws

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Cube

variable {d : ℕ} {α a : ℝ} [IsProbabilityMeasure (coin a)] [IsProbabilityMeasure (stepLaw d α)]
  [IsProbabilityMeasure (coin (1 / 2))]

omit [IsProbabilityMeasure (coin (1 / 2))] in
/-- The three ways in which a cube of level `n + 1` can fail. -/
lemma fails_sub (m T : ℕ) (A : ℝ) (n : ℕ) :
    Fails (d := d) m T A (n + 1) 0 ⊆
      (⋃ e ∈ (Finset.univ : Finset (Fin d → Fin 8)).offDiag,
          Fails m T A n (corner m n 0 e.1) ∩ Fails m T A n (corner m n 0 e.2)) ∪
      (⋃ κ : Fin d → Fin 8, ⋃ o : Finset (Site d) × Finset (Site d),
        {x | cubeData m T A x.1 x.2 n (corner m n 0 κ) = some o} ∩
          {x | 3 * (half (x.2 n) o.2 true).card < o.2.card ∨
            3 * (half (x.2 n) o.2 false).card < o.2.card}) ∪
      (⋃ e ∈ (Finset.univ : Finset (Fin d → Fin 8)).offDiag,
        ⋃ o : (Finset (Site d) × Finset (Site d)) × (Finset (Site d) × Finset (Site d)),
          {x | cubeData m T A x.1 x.2 n (corner m n 0 e.1) = some o.1 ∧
            cubeData m T A x.1 x.2 n (corner m n 0 e.2) = some o.2} ∩
              Missed T n o.1.2 o.2.1) := by
  classical
  intro x hx
  by_contra h
  simp only [Set.mem_union, not_or] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  set child := fun κ => cubeData m T A x.1 x.2 n (corner m n 0 κ) with hchild
  have hn : ¬Cond T x.1 (x.2 n) child := by
    intro hc
    change cubeData m T A x.1 x.2 (n + 1) 0 = none at hx
    rw [cubeData_succ, ite_eq_left hc] at hx
    exact Option.some_ne_none _ hx
  refine hn ⟨?_, fun κ hκ => ?_⟩
  · have hle : (Finset.univ.filter fun κ => ¬(child κ).isSome).card ≤ 1 := by
      refine Finset.card_le_one.2 fun κ hκ κ' hκ' => by_contra fun hne => h1 ?_
      refine Set.mem_iUnion₂.2 ⟨(κ, κ'),
        Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩, ?_, ?_⟩
      · exact Option.not_isSome_iff_eq_none.1 (Finset.mem_filter.1 hκ).2
      · exact Option.not_isSome_iff_eq_none.1 (Finset.mem_filter.1 hκ').2
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin d → Fin 8))) (fun κ => (child κ).isSome = true)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hsum
    unfold good
    omega
  · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hκ).2
    have hav : avOf (child κ) = o.2 := by rw [ho]; rfl
    have hbad : ¬(3 * (half (x.2 n) o.2 true).card < o.2.card ∨
        3 * (half (x.2 n) o.2 false).card < o.2.card) := fun hb =>
      h2 (Set.mem_iUnion.2 ⟨κ, Set.mem_iUnion.2 ⟨o, ho, hb⟩⟩)
    rw [not_or, not_lt, not_lt] at hbad
    rw [hav]
    refine ⟨hbad.1, hbad.2, fun κ' hκ' hne => ?_⟩
    obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hκ').2
    have hsel : selOf (child κ') = o'.1 := by rw [ho']; rfl
    rw [hsel]
    by_contra hE
    exact h3 (Set.mem_iUnion₂.2 ⟨(κ, κ'),
      Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hne.symm⟩,
      Set.mem_iUnion.2 ⟨(o, o'), ⟨ho, ho'⟩, hbad.1, hE⟩⟩)

/-- The recursion for the failure probability. -/
lemma step (hC : ConnectPiece) (hd : 1 ≤ d) (m T : ℕ) {A : ℝ} (hA : 0 ≤ A) (n : ℕ)
    (h0 : ∀ y : Site d, 0 ≤ stepP α y) (heps : 0 ≤ eps d α) (hα : 0 ≤ α) {c : ℝ}
    (hc1 : c ≤ 1 / 18) (hc2 : c ≤ Real.sqrt d ^ (-((d : ℝ) + α)) / 6) :
    (law d α a).real (Fails m T A (n + 1) 0)
      ≤ ((8 : ℝ) ^ d) ^ 2 * (law d α a).real (Fails m T A n 0) ^ 2
        + ((8 : ℝ) ^ d) ^ 2 * Real.exp (-(c * A * (((8 : ℝ) ^ d - 1) / 3) ^ n))
        + ((8 : ℝ) ^ d) ^ 2 * Real.exp (-(c * T * eps d α * A ^ 2
            * ((((8 : ℝ) ^ d - 1) ^ 2) / 3) ^ n
            / ((8 : ℝ) ^ (n + 1) * (m : ℝ)) ^ ((d : ℝ) + α))) := by
  set q := (law d α a).real (Fails m T A n 0) with hq
  set D : ℝ := (8 : ℝ) ^ d with hD
  set E1 := Real.exp (-(c * A * ((D - 1) / 3) ^ n)) with hE1
  set E2 := Real.exp (-(c * T * eps d α * A ^ 2 * (((D - 1) ^ 2) / 3) ^ n
    / ((8 : ℝ) ^ (n + 1) * (m : ℝ)) ^ ((d : ℝ) + α))) with hE2
  have hD8 : (8 : ℝ) ≤ D := by
    calc (8 : ℝ) = 8 ^ 1 := by norm_num
      _ ≤ D := pow_le_pow_right₀ (by norm_num) hd
  have hcard : ((Finset.univ : Finset (Fin d → Fin 8)).card : ℝ) = D := by
    simp [hD]
  have hoff : ((Finset.univ : Finset (Fin d → Fin 8)).offDiag.card : ℝ) ≤ D ^ 2 := by
    have h : (Finset.univ : Finset (Fin d → Fin 8)).offDiag.card
        ≤ (Finset.univ : Finset (Fin d → Fin 8)).card
          * (Finset.univ : Finset (Fin d → Fin 8)).card := by
      rw [Finset.offDiag_card]
      exact Nat.sub_le _ _
    rw [sq, ← hcard]
    exact_mod_cast h
  have P1 : (law d α a).real (⋃ e ∈ (Finset.univ : Finset (Fin d → Fin 8)).offDiag,
      Fails m T A n (corner m n 0 e.1) ∩ Fails m T A n (corner m n 0 e.2)) ≤ D ^ 2 * q ^ 2 := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (q ^ 2) fun e he => ?_).trans ?_
    · have hne := (Finset.mem_offDiag.1 he).2.2
      rw [real_fails_two m T A hC hd hA n _ _ fun v h h' => hne (child_eq h h'), sq]
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hoff (sq_nonneg _)
  have P2 : (law d α a).real (⋃ κ : Fin d → Fin 8, ⋃ o : Finset (Site d) × Finset (Site d),
      {x | cubeData m T A x.1 x.2 n (corner m n 0 κ) = some o} ∩
        {x | 3 * (half (x.2 n) o.2 true).card < o.2.card ∨
          3 * (half (x.2 n) o.2 false).card < o.2.card}) ≤ D ^ 2 * E1 := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 * E1) fun κ _ => ?_).trans ?_
    · refine (bad_halves hC hd m T hA n _).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by norm_num))
      have hX : (0 : ℝ) ≤ A * ((D - 1) / 3) ^ n :=
        mul_nonneg hA (pow_nonneg (by linarith) _)
      have := mul_le_mul_of_nonneg_right hc1 hX
      rw [← mul_assoc, ← mul_assoc] at this
      rw [hD] at this ⊢
      linarith
    · rw [nsmul_eq_mul, hcard]
      have h2 : D * 2 ≤ D ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
  have P3 : (law d α a).real (⋃ e ∈ (Finset.univ : Finset (Fin d → Fin 8)).offDiag,
      ⋃ o : (Finset (Site d) × Finset (Site d)) × (Finset (Site d) × Finset (Site d)),
        {x | cubeData m T A x.1 x.2 n (corner m n 0 e.1) = some o.1 ∧
          cubeData m T A x.1 x.2 n (corner m n 0 e.2) = some o.2} ∩
            Missed T n o.1.2 o.2.1) ≤ D ^ 2 * E2 := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ E2 fun e he => ?_).trans ?_
    · exact missed_pair hC hd m T hA n h0 heps hα hc2 (Finset.mem_offDiag.1 he).2.2
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hoff (Real.exp_nonneg _)
  exact (measureReal_mono (fails_sub m T A n)).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add P1 P2)) P3))

end Cube

theorem CubeStepPiece_holds : CubeStepPiece := by
  intro hC d hd k _
  obtain ⟨-, c0, C0, hc0, -, hw⟩ := WalkMassPiece_holds d hd
  have hsd : 1 ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hd
  set c : ℝ := min (1 / 18) (Real.sqrt d ^ (-((d : ℝ) + 1)) / 6) with hc
  have hcpos : 0 < c :=
    lt_min (by norm_num) (div_pos (Real.rpow_pos_of_pos (by linarith) _) (by norm_num))
  refine ⟨c, ((8 : ℝ) ^ d) ^ 2, 1 / 4, hcpos, by positivity, by norm_num, ?_⟩
  intro α hα a ha n
  obtain ⟨h1, -, h3, h4⟩ := hw α hα
  have heps : 0 < eps d α := lt_of_lt_of_le (mul_pos hc0 hα.1) h1
  have ha0 : 0 ≤ a := (pow_nonneg heps.le _).trans ha.1
  have := Short.MarkLaws.coin_prob ha0 ha.2
  have := Short.MarkLaws.coin_prob (p := 1 / 2) (by norm_num) (by norm_num)
  have := Short.StepLawFacts.prob α (fun y => (h3 y).1) h4
  have hc2 : c ≤ Real.sqrt d ^ (-((d : ℝ) + α)) / 6 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hsd (by linarith [hα.2])) (by norm_num))
  have hA : 0 ≤ a * (cubeSide d k α : ℝ) ^ d / 2 := by positivity
  exact Cube.step hC hd _ _ hA n (fun y => (h3 y).1) heps.le hα.1.le (min_le_left _ _) hc2

end StageB
end ArwLongrange
