/-
A step matrix on a fixed finite set whose entries are all small enough is small. Every
elementary event uses at least one arrow, so its probability is at most the largest entry; there
are only finitely many specifications, so the sums in the definition of smallness are at most
their number times that entry.
-/
import HighDim.Pieces
import HighDim.Shared

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical
namespace ArwHighDim

variable {V : Type} [Fintype V] [DecidableEq V]

/-- An elementary event uses at least one arrow, so its probability is at most any bound
`y ≤ 1` on the entries. -/
private lemma probI_single_le (hF : Factorization) (β : ℝ → Measure (ℤ → Bool))
    [∀ t, IsProbabilityMeasure (β t)] (x : Matrix V V ℝ) (t : ℝ) {ℓ : ℕ} (y : ℝ)
    (hx : Sub x) (hy : ∀ i j, x i j ≤ y) (hy1 : y ≤ 1) (S : Spec V ℓ) :
    probI β x t {S} ≤ y := by
  have : IsProbabilityMeasure (bitsT (V := V) β t) := by unfold bitsT; infer_instance
  have hb1 : bitP β {S} t ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  obtain ⟨a, ha⟩ := S.2.nonempty
  have hy0 : 0 ≤ y := (hx.1 a.1 a.2.2).trans (hy _ _)
  rw [(hF β V x hx t ℓ).1 {S}]
  simp only [slots, Finset.singleton_biUnion]
  split_ifs
  · rw [← Finset.mul_prod_erase _ _ ha]
    have h0 : ∀ b ∈ S.1.erase a, 0 ≤ x b.1 b.2.2 := fun b _ => hx.1 _ _
    have hR : ∏ b ∈ S.1.erase a, x b.1 b.2.2 ≤ 1 :=
      Finset.prod_le_one₀ h0 fun b _ => (hy _ _).trans hy1
    calc _ ≤ x a.1 a.2.2 * ∏ b ∈ S.1.erase a, x b.1 b.2.2 :=
          mul_le_of_le_one_right (mul_nonneg (hx.1 _ _) (Finset.prod_nonneg h0)) hb1
      _ ≤ x a.1 a.2.2 := mul_le_of_le_one_right (hx.1 _ _) hR
      _ ≤ y := hy _ _
  · rw [zero_mul]; exact hy0

/-- The probability to avoid a family of elementary events is at least one minus the sum of
their probabilities. -/
private lemma avoid_ge (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (x : Matrix V V ℝ) (t : ℝ) {ℓ : ℕ} (G : Finset (Spec V ℓ)) :
    1 - ∑ S ∈ G, probI β x t {S} ≤ (mu β x t (avoid G)).toReal := by
  have := isProbability_mu β x t
  have hsub : (avoid G)ᶜ ⊆ ⋃ S ∈ G, Elem S := by
    intro ω hω
    simp only [avoid, Set.mem_compl_iff, Set.mem_iInter, not_forall, not_not] at hω
    obtain ⟨S, hS, h⟩ := hω
    exact Set.mem_iUnion₂.2 ⟨S, hS, h⟩
  have h1 := measureReal_union_le (μ := mu β x t) (avoid G) (avoid G)ᶜ
  rw [Set.union_compl_self, probReal_univ] at h1
  have h2 := (measureReal_mono (μ := mu β x t) hsub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le G Elem)
  have h3 : ∑ S ∈ G, probI β x t {S} = ∑ S ∈ G, (mu β x t).real (Elem S) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    change (mu β x t (inter {S})).toReal = _
    rw [show inter {S} = Elem S by ext ω; simp [inter]]
    rfl
  rw [h3]
  change _ ≤ (mu β x t).real (avoid G)
  linarith

/-- The choice of the bound on the entries, for `c = 4 (ℓ + 1) (B + 1)` and `N` the number of
specifications. -/
private lemma choose_bound (c N : ℝ) (hc : 4 ≤ c) (hN : 0 ≤ N) :
    0 < 1 / (c * (N + 1)) ∧ 1 / (c * (N + 1)) ≤ 1 ∧ N * (1 / (c * (N + 1))) ≤ 1 / c ∧
      1 / c ≤ 1 / 4 := by
  have hp : 0 < c * (N + 1) := mul_pos (by linarith) (by linarith)
  refine ⟨one_div_pos.2 hp, (div_le_one₀ hp).2 (by nlinarith), ?_,
    one_div_le_one_div_of_le (by norm_num) hc⟩
  rw [mul_one_div, div_le_div_iff₀ hp (by linarith)]
  nlinarith

/-- **A13**. A step matrix on a fixed finite set with small enough entries is small. -/
theorem TinySmall_holds : TinySmall := by
  intro hF V _ _ ℓ B
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hc : (4 : ℝ) ≤ 4 * (ℓ + 1) * (B + 1) := by nlinarith [mul_nonneg hl hB]
  obtain ⟨hy0, hy1, hNy, hc4⟩ :=
    choose_bound _ (Fintype.card (Spec V ℓ) : ℝ) hc (Nat.cast_nonneg _)
  refine ⟨_, hy0, fun β _ x t hx hy => ?_⟩
  have hS := probI_single_le hF β x t (ℓ := ℓ) _ hx hy hy1
  have hsum : ∀ G : Finset (Spec V ℓ),
      ∑ S ∈ G, probI β x t {S} ≤ 1 / (4 * (ℓ + 1) * (B + 1)) := by
    intro G
    refine (Finset.sum_le_card_nsmul G _ _ fun S _ => hS S).trans ?_
    rw [nsmul_eq_mul]
    refine le_trans ?_ hNy
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ G) hy0.le
  refine ⟨fun G F _ => ?_, fun v => hsum _⟩
  have := isProbability_mu β x t
  have hA : 3 / 4 ≤ (mu β x t (avoid G)).toReal := by
    linarith [avoid_ge β x t G, hsum G]
  have hP0 : 0 ≤ probI β x t F := ENNReal.toReal_nonneg
  have hnum : (mu β x t (inter F ∩ avoid G)).toReal ≤ probI β x t F :=
    measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
  refine ⟨by linarith, ?_⟩
  unfold condP
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end ArwHighDim
