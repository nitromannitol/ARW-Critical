/-
No repeat outside the ancestor subtree (line 144): a union over the cases. There are at most
`4 ^ (h / 2 + 1) (L + 1) ^ 3` of them, and each has probability at most `C ε ^ (h / 2)`.
-/
import LongRange.Seed.CoincidenceCover
import LongRange.StepLaw
import LongRange.MarkLaws
import LongRange.WalkMassPiece

open MeasureTheory Filter ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace StageB

open Coinc in
theorem CoincidencePiece_holds : CoincidencePiece := by
  intro hW d hd lam hlam k h hk hh
  set B := seedB d k with hBdef
  set m := h / 2 with hmdef
  have h2h : 2 ≤ h := by omega
  have hm : 5 * (B + k + 1) ≤ m := by omega
  obtain ⟨C, hC, hwalk⟩ := hW WalkMassPiece_holds d hd m (by omega)
  obtain ⟨-, c₀, C₀, hc₀, hcC, hmass⟩ := WalkMassPiece_holds d hd
  have hC₀ : 0 < C₀ := hc₀.trans_le hcC
  set A : ℝ := 108 * 4 ^ m * C with hA
  have hApos : 0 < A := by positivity
  refine ⟨min (1 / 4) (min 1 A⁻¹ / C₀),
    lt_min (by norm_num) (div_pos (lt_min one_pos (inv_pos.2 hApos)) hC₀),
    fun α hα r hr K _ => ?_⟩
  have hα4 : α ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨hα.1, hα.2.trans (min_le_left _ _)⟩
  obtain ⟨hlo, hhi, hP, hsum⟩ := hmass α hα4
  have hε : 0 < eps d α := (mul_pos hc₀ hα.1).trans_le hlo
  have hεs : eps d α ≤ min 1 A⁻¹ := by
    refine hhi.trans ?_
    have := (le_div_iff₀ hC₀).1 (hα.2.trans (min_le_right _ _))
    rwa [mul_comm] at this
  have hε1 : eps d α ≤ 1 := hεs.trans (min_le_left _ _)
  have hAε : A * eps d α ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (hεs.trans (min_le_right _ _)) hApos.le
    rwa [mul_inv_cancel₀ hApos.ne'] at this
  have := Short.MarkLaws.coin_prob hr.1 hr.2
  have := Short.MarkLaws.coin_prob (Short.MarkLaws.sOf_nonneg hlam)
    (Short.MarkLaws.sOf_lt_one hlam).le
  have := Short.StepLawFacts.prob α (fun x => (hP x).1) hsum
  set ν : Measure (Mark d) := (coin r).prod ((coin (sOf lam)).prod (stepLaw d α)) with hν
  set p : Site d → ℝ≥0∞ := fun y => ENNReal.ofReal (stepP α y) with hpdef
  have hp : ∀ z, ν {m | m.2.2 = z} = p z := by
    intro z
    have e : {m : Mark d | m.2.2 = z} = Set.univ ×ˢ (Set.univ ×ˢ {z}) := by
      ext ⟨a, b, c⟩; simp
    rw [e, hν, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, one_mul,
      Short.StepLawFacts.single]
  have hE : ∀ y, WalkConv.E p m y ≤ ENNReal.ofReal (C * eps d α ^ m) := by
    intro y
    have h0 : ∀ x : Site d, 0 ≤ stepP α x := fun x => (hP x).1
    have hle : WalkConv.E p m y ≤ 1 :=
      WalkConv.E_le_one (stepP α) h0 hsum.summable hsum.tsum_eq.le m y
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle), hpdef,
      ← WalkConv.conv_eq (stepP α) h0 hsum.summable hsum.tsum_eq.le]
    exact ENNReal.ofReal_le_ofReal ((hwalk α hα4).2.2.1 y).2
  set L := seedL d k α with hLdef
  have hsmall : ((L : ℝ) + 1) * (4 * 4 ^ m * (L : ℝ) ^ 2) * (C * eps d α ^ m)
      ≤ eps d α ^ (2 * k + 1) := by
    set X : ℝ := (eps d α)⁻¹ ^ B with hX
    have hX1 : 1 ≤ X := one_le_pow₀ ((one_le_inv₀ hε).2 hε1)
    have hL : (L : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hXε : X ^ 3 * eps d α ^ (3 * B) = 1 := by
      rw [hX, ← pow_mul, mul_comm B 3, ← mul_pow, inv_mul_cancel₀ hε.ne', one_pow]
    have hεm : eps d α ^ m ≤ eps d α ^ (3 * B) * eps d α ^ (2 * k + 1) * eps d α := by
      rw [← pow_add, ← pow_succ]
      exact pow_le_pow_of_le_one hε.le hε1 (by omega)
    have h3 : ((L : ℝ) + 1) * (L : ℝ) ^ 2 ≤ 27 * X ^ 3 := by
      have h4 : (L : ℝ) + 1 ≤ 3 * X := by linarith
      calc ((L : ℝ) + 1) * (L : ℝ) ^ 2 ≤ (3 * X) * (3 * X) ^ 2 := by
            gcongr
            linarith
        _ = 27 * X ^ 3 := by ring
    calc ((L : ℝ) + 1) * (4 * 4 ^ m * (L : ℝ) ^ 2) * (C * eps d α ^ m)
        = (((L : ℝ) + 1) * (L : ℝ) ^ 2) * (4 * 4 ^ m * C) * eps d α ^ m := by ring
      _ ≤ (27 * X ^ 3) * (4 * 4 ^ m * C)
            * (eps d α ^ (3 * B) * eps d α ^ (2 * k + 1) * eps d α) := by gcongr
      _ = (A * eps d α) * (X ^ 3 * eps d α ^ (3 * B)) * eps d α ^ (2 * k + 1) := by
          rw [hA]; ring
      _ ≤ 1 * eps d α ^ (2 * k + 1) := by
          rw [hXε, mul_one]; gcongr
      _ = _ := one_mul _
  have main : ∀ τ : (List (Fin 2) → Mark d) → List (Fin 2) → Mark d,
      (∀ ω c m, c ≠ [] → τ (Function.update ω c m) = Function.update (τ ω) c m) →
      (∀ ω c, c ≠ [] → τ ω c = ω c) →
      (∀ ω ω' (j : ℕ), (∀ w : List (Fin 2), w.length ≤ j → ω w = ω' w) →
        ∀ w : List (Fin 2), w.length ≤ j → τ ω w = τ ω' w) →
      (markLaw d lam α r).real {ω | ¬ NoOutsideRepeat K h L (τ ω)} ≤ eps d α ^ (2 * k + 1) := by
    intro τ h2 h1 h3
    refine ENNReal.toReal_le_of_le_ofReal (pow_nonneg hε.le _) ?_
    have hsub : {ω | ¬ NoOutsideRepeat K h L (τ ω)} ⊆ ⋃ i ∈ Finset.Ioc h L,
        ⋃ σ : Fin L × (Fin m → Fin 2) × (Fin L ⊕ Fin L × words m),
          {ω | ∃ u v, pick σ (gen K h (τ ω) (i - m)) = some (u, v) ∧
            site (τ ω) (u ++ List.ofFn σ.2.1) = site (τ ω) v} := by
      intro ω hω
      obtain ⟨i, hi, σ, hσ⟩ := cover K h h2h (τ ω) L hω
      exact Set.mem_biUnion hi (Set.mem_iUnion.2 ⟨σ, hσ⟩)
    have hcard : (Fintype.card (Fin L × (Fin m → Fin 2) × (Fin L ⊕ Fin L × words m)) : ℝ)
        ≤ 4 * 4 ^ m * (L : ℝ) ^ 2 := by
      have hw : ((words m).card : ℝ) ≤ 2 * 2 ^ m := by
        rw [← pow_succ']; exact_mod_cast card_words m
      have h1m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      have e4 : (4 : ℝ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun,
        Fintype.card_coe]
      push_cast
      calc (L : ℝ) * (2 ^ m * (L + L * (words m).card))
          ≤ (L : ℝ) * (2 ^ m * (L * 2 ^ m + L * (2 * 2 ^ m))) := by
            gcongr
            exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1m
        _ ≤ 4 * 4 ^ m * (L : ℝ) ^ 2 := by
            rw [e4]
            nlinarith [mul_nonneg (sq_nonneg (L : ℝ)) (mul_nonneg (pow_nonneg (zero_le_two (α := ℝ)) m)
              (pow_nonneg (zero_le_two (α := ℝ)) m))]
    have hmark : markLaw d lam α r = Measure.infinitePi (fun _ : List (Fin 2) => ν) := rfl
    have hone : ∀ i ∈ Finset.Ioc h L, markLaw d lam α r
        (⋃ σ : Fin L × (Fin m → Fin 2) × (Fin L ⊕ Fin L × words m),
          {ω | ∃ u v, pick σ (gen K h (τ ω) (i - m)) = some (u, v) ∧
            site (τ ω) (u ++ List.ofFn σ.2.1) = site (τ ω) v})
        ≤ ENNReal.ofReal ((4 * 4 ^ m * (L : ℝ) ^ 2) * (C * eps d α ^ m)) := by
      intro i _
      refine (measure_iUnion_fintype_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (C * eps d α ^ m)) fun σ _ => ?_).trans ?_
      · rw [hmark]
        exact case_le K h ν p hp τ h2 h1 h3 σ _ hE
      · rw [nsmul_eq_mul, Finset.card_univ, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hcard (mul_nonneg hC.le (pow_nonneg hε.le _)))
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ _ hone).trans ?_
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hsmall)
    rw [mul_assoc ((L : ℝ) + 1)]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity)
      (mul_nonneg hC.le (pow_nonneg hε.le _)))
    rw [Nat.card_Ioc]
    exact_mod_cast (Nat.sub_le L h).trans (Nat.le_succ L)
  refine ⟨main id (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ e w hw => e w hw),
    main rootZero (fun ω c mk hc => ?_) (fun ω c hc => ?_) (fun ω ω' j e w hw => ?_)⟩
  · unfold rootZero
    rw [Function.update_of_ne (Ne.symm hc), Function.update_comm hc]
  · exact Function.update_of_ne hc _ _
  · unfold rootZero
    by_cases h0 : w = []
    · subst h0
      simp [e [] hw]
    · rw [Function.update_of_ne h0, Function.update_of_ne h0, e w hw]

end StageB
end ArwLongrange
