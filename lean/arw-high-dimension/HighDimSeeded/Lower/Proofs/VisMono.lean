/-
The row `VisMonoStmt`: holding more sites visits fewer, so a term with a required visit is at most
the probability of that visit with no site held.
-/
import HighDimSeeded.Lower.Cuts.Expand
import HighDimSeeded.Lower.Cuts.Propag
import HighDimSeeded.Proofs.MeasW

set_option autoImplicit false

open MeasureTheory

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

private lemma ind_mem {Ω : Type} (A : Set Ω) (ω : Ω) : 0 ≤ ind A ω ∧ ind A ω ≤ 1 := by
  unfold ind
  by_cases h : ω ∈ A <;> simp [h]

private lemma visT_anti (α : Torus d n →₀ ℕ) (S : Finset (Torus d n)) (x : Torus d n) :
    (visT α S x : Set (KEnvV (Torus d n) d)) ⊆ visT α ∅ x := by
  rintro κ ⟨hD, l, hl, ha⟩
  refine ⟨hD, l, fun k h => ⟨(hl k h).1, lt_of_le_of_lt ?_ (hl k h).2⟩, ha⟩
  simp [keepsW]

theorem VisMonoStmt_holds : VisMonoStmt := by
  intro d n lam r p hd hlam hr _ α t hwf hne
  have := prop_prob (n := n) (p := p) hd hlam hr
  obtain ⟨i, hi⟩ := hne
  have hQ : ∀ j : Torus d n, Qf lam r p α {j} = ∫ κ, ind (visT α ∅ j) κ ∂lawT d n lam r p := by
    intro j
    unfold Qf Lf
    simp only [Finset.prod_singleton, Finset.prod_empty, mul_one]
  have hQ0 : ∀ j : Torus d n, 0 ≤ Qf lam r p α {j} := fun j => by
    rw [hQ]
    exact integral_nonneg fun κ => (ind_mem _ _).1
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => hQ0 j) (hwf.1 hi))
  rw [hQ]
  have hmeas : MeasurableSet (visT α ∅ i : Set (KEnvV (Torus d n) d)) :=
    ((MeasWStmt_holds (Torus d n) d tstep Set.univ ∅ α).2 i).1.congr (by simp [visT])
  have hint : Integrable (fun κ => ind (visT α ∅ i) κ) (lawT d n lam r p) :=
    (integrable_const (1 : ℝ)).indicator hmeas
  unfold Lt Lf
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun κ => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |∏ j ∈ t.2.1, ind (visT α t.1 j) κ| ≤ ind (visT α ∅ i) κ := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => (ind_mem _ _).1),
      ← Finset.mul_prod_erase t.2.1 _ hi]
    refine (mul_le_of_le_one_right (ind_mem _ _).1
      (Finset.prod_le_one₀ (fun _ _ => (ind_mem _ _).1) fun _ _ => (ind_mem _ _).2)).trans ?_
    exact Set.indicator_le_indicator_of_subset (visT_anti α t.1 i) (fun _ => zero_le_one) κ
  have h2 : |∏ x ∈ t.2.2, (ind (occT α t.1 x) κ - r)| ≤ 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun x _ => ?_
    have h3 := ind_mem (occT α t.1 x) κ
    rw [abs_le]
    exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans h1

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.VisMonoStmt_holds
