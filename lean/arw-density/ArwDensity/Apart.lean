import ArwDensity.FamilyWired
import ArwDensity.StabRelabel
import ArwDensity.StabApart
/-!
The wired law on two sets of sites without neighbours outside them is a product.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

variable {d : ℕ} {lam : ℝ}

/-- The sites of `U` which lie in `A`. -/
private def part (U A : Finset (Site d)) : Finset U :=
  Finset.univ.filter fun u : U => (u : Site d) ∈ A

private lemma mem_part {U A : Finset (Site d)} {u : U} : u ∈ part U A ↔ (u : Site d) ∈ A := by
  simp [part]

private def partEquiv {U A : Finset (Site d)} (hA : A ⊆ U) : A ≃ part U A where
  toFun a := ⟨⟨a, hA a.2⟩, mem_part.mpr a.2⟩
  invFun u := ⟨(u.1 : Site d), mem_part.mp u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The mean of a function of the wired pattern, as a stabilization. -/
private lemma sum_wired_mul (hd : 1 ≤ d) (hlam : 0 < lam) (A : Finset (Site d))
    (g : (A → Bool) → ℝ) :
    ∑ a, wired d lam A a * g a
      = stab (grid d lam A) Finset.univ (fun ζ => g (pattern ζ)) (fun _ => some 1) := by
  have h := sum_lawFrom_mul (gridAdmissible d hd lam hlam A) (fun ζ => g (pattern ζ))
    (fun _ => some 1)
  rw [← h]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e : pattern (ofPattern z) = z := by
    funext i
    unfold pattern ofPattern
    cases z i <;> rfl
  rw [e]
  rfl

private lemma stab_part (hd : 1 ≤ d) (hlam : 0 < lam) {U A : Finset (Site d)} (hA : A ⊆ U)
    (g : (A → Bool) → ℝ) :
    stab ((grid d lam U).restrict (part U A)) Finset.univ
        (fun ζ => g (pattern (ζ ∘ partEquiv hA))) (fun _ => some 1)
      = ∑ a, wired d lam A a * g a := by
  have hN := restrictAdmissible _ _ (gridAdmissible d hd lam hlam U) (part U A)
  have hg : ((grid d lam U).restrict (part U A)).relabel (partEquiv hA) = grid d lam A :=
    grid_relabel_restrict A U (partEquiv hA) (fun _ => rfl)
  have h := stab_relabel _ hN (partEquiv hA) Finset.univ
    (fun ζ => g (pattern (ζ ∘ partEquiv hA))) (fun _ => some 1)
  rw [hg, Finset.map_univ_equiv] at h
  rw [sum_wired_mul hd hlam, ← h]
  have e : (fun ζ : Conf A => g (pattern ((ζ ∘ (partEquiv hA).symm) ∘ partEquiv hA)))
      = fun ζ => g (pattern ζ) := by
    funext ζ
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  rw [e]
  rfl

lemma wired_apart (hd : 1 ≤ d) (hlam : 0 < lam) (U A B : Finset (Site d)) (hA : A ⊆ U)
    (hB : B ⊆ U) (hAB : Disjoint A B)
    (hAn : ∀ x ∈ A, ∀ y ∈ U, y ∉ A → ¬ Adj x y)
    (hBn : ∀ x ∈ B, ∀ y ∈ U, y ∉ B → ¬ Adj x y)
    (g : (A → Bool) → ℝ) (h : (B → Bool) → ℝ) :
    ∑ y, wired d lam U y * (g (fun a => y ⟨a, hA a.2⟩) * h (fun b => y ⟨b, hB b.2⟩))
      = (∑ a, wired d lam A a * g a) * ∑ b, wired d lam B b * h b := by
  have hN := gridAdmissible d hd lam hlam U
  have hsym : ∀ x y : Site d, Adj x y → Adj y x := by
    intro x y hxy
    unfold Adj at hxy ⊢
    rw [← hxy]
    exact Finset.sum_congr rfl fun k _ => by omega
  have closed : ∀ C : Finset (Site d), (∀ x ∈ C, ∀ y ∈ U, y ∉ C → ¬ Adj x y) →
      ∀ i ∈ part U C, ∀ j ∉ part U C,
        (grid d lam U).P i j = 0 ∧ (grid d lam U).P j i = 0 := by
    intro C hC i hi j hj
    have hn : ¬ Adj (i : Site d) (j : Site d) :=
      hC _ (mem_part.mp hi) _ j.2 (fun h => hj (mem_part.mpr h))
    exact ⟨ite_eq_right hn, ite_eq_right fun h => hn (hsym _ _ h)⟩
  have hdis : Disjoint (part U A) (part U B) := by
    rw [Finset.disjoint_left]
    intro u huA huB
    exact Finset.disjoint_left.mp hAB (mem_part.mp huA) (mem_part.mp huB)
  have hap := stab_apart (grid d lam U) hN (part U A) (part U B) hdis (closed A hAn)
    (closed B hBn) (fun ζ => g (pattern (ζ ∘ partEquiv hA)))
    (fun ζ => h (pattern (ζ ∘ partEquiv hB))) (fun _ => some 1)
  rw [stab_part hd hlam hA, stab_part hd hlam hB] at hap
  rw [← hap, sum_wired_mul hd hlam U (fun y =>
    g (fun a => y ⟨a, hA a.2⟩) * h (fun b => y ⟨b, hB b.2⟩))]
  rfl

#print axioms wired_apart

end ArwDensity
