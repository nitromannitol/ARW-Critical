import LongRange.Release.TreeNoHitPiece
import LongRange.Release.CubeMeanPiece

/-!
# The second release along a path which never comes back to the released site

Nothing happens at the held site, or the first jump goes to it (line 235 of the text).
-/

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- With no occupied address nothing is run. -/
private lemma run_empty (s p r : ℝ) (H : Finset V) (X : ℕ → V) (g : TrSt V → ℝ) (n : ℕ) :
    ∀ (k : ℕ) (σ : TrSt V), σ.occ = ∅ → treeRun s p r H X g n k σ = g σ := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    intro k σ h
    rw [treeRun, ite_eq_right (by simp [h])]
    exact ih (k + 1) σ h

omit [Fintype V] in
/-- Once the flag of the held site is set, a run which never comes to `w` returns the centred bit
of `w`. -/
private lemma run_held (s p r : ℝ) (X : ℕ → V) (v w : V) (n : ℕ) :
    ∀ (k : ℕ) (σ : TrSt V), (∀ l ∈ Finset.Ico k (k + n), X l ≠ w) → σ.flag v = true →
      treeRun s p r {v} X (endProd r {v} {w}) n k σ = (if σ.bit w then (1 : ℝ) else 0) - r := by
  induction n with
  | zero =>
    intro k σ _ hf
    simp [treeRun, endProd, hf]
  | succ n ih =>
    intro k σ hX hf
    have hk : X k ≠ w := hX k (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    have hX' : ∀ l ∈ Finset.Ico (k + 1) (k + 1 + n), X l ≠ w := fun l hl =>
      hX l (by rw [Finset.mem_Ico] at hl ⊢; omega)
    rw [treeRun]
    split_ifs with hocc hbit hbit
    all_goals first
      | (have h1 : ∀ b z r₁ r₂ : Bool,
            treeRun s p r {v} X (endProd r {v} {w}) n (k + 1) (trNext {v} (X k) k b z r₁ r₂ σ) =
              (if σ.bit w then (1 : ℝ) else 0) - r := by
          intro b z r₁ r₂
          have hb : (trNext {v} (X k) k b z r₁ r₂ σ).bit w = σ.bit w := by
            simp only [trNext]
            split_ifs
            · rfl
            · exact Function.update_of_ne hk.symm _ _
          have hf' : (trNext {v} (X k) k b z r₁ r₂ σ).flag v = true := by
            simp only [trNext, Function.update_apply]
            split_ifs
            · rfl
            · exact hf
          rw [ih (k + 1) _ hX' hf', hb]
         unfold trStep
         simp only [h1, ← Finset.sum_mul, ← Finset.mul_sum, TreeRows.sum_bw, mul_one, one_mul,
           hbit, ite_true, Bool.false_eq_true, ite_false])
      | (rw [ih (k + 1) σ hX' hf]
         simp [hbit])

/-- The value along a path whose first jump goes to the held site. -/
private lemma held_val (s p r : ℝ) (D : ℕ) (hD : 1 ≤ D) (X : ℕ → V) (v w : V) (hvw : v ≠ w)
    (hw : ¬Visits D X w) (h1 : X 1 = v) (x : V → Bool) :
    treeVal s p r D {v} X w x (endProd r {v} {w}) =
      (s - r + r * (1 - s) * p) * (if x v then (1 : ℝ) else 0) - r * (1 - s) * p := by
  have h2 : 2 ≤ 2 ^ D := by
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hD
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ D - 1 = m + 1 := ⟨2 ^ D - 2, by omega⟩
  have h0 : ∀ b r₁ : Bool, (!b && r₁) = false →
      treeRun s p r {v} X (endProd r {v} {w}) (2 ^ D - 1) 1 (TreeRows.startAt w x b r₁) =
        (if x v then (1 : ℝ) else 0) * ((if b then (1 : ℝ) else 0) - r) := by
    intro b r₁ h
    have hocc : (TreeRows.startAt w x b r₁).occ = ∅ := by
      change (if !b && r₁ then ({1} : Finset ℕ) else ∅) = ∅
      rw [h]
      rfl
    rw [run_empty _ _ _ _ _ _ _ _ _ hocc,
      TreeRows.endProd_startAt _ _ _ _ _ _ _ (by simpa using hvw.symm)]
    simp
  have hj : treeRun s p r {v} X (endProd r {v} {w}) (2 ^ D - 1) 1
      (TreeRows.startAt w x false true) = -r := by
    have hocc : 1 ∈ (TreeRows.startAt w x false true).occ := Finset.mem_singleton_self 1
    have hX : ∀ l ∈ Finset.Ico (1 + 1) (1 + 1 + m), X l ≠ w := by
      intro l hl h
      rw [Finset.mem_Ico] at hl
      exact hw ⟨l, Finset.mem_Ico.2 ⟨by omega, by omega⟩, h⟩
    have h3 : ∀ b z r₁ r₂ : Bool, treeRun s p r {v} X (endProd r {v} {w}) m (1 + 1)
        (trNext {v} v 1 b z r₁ r₂ (TreeRows.startAt w x false true)) = -r := by
      intro b z r₁ r₂
      have hf : (trNext {v} v 1 b z r₁ r₂ (TreeRows.startAt w x false true)).flag v = true :=
        Function.update_self _ _ _
      have hb : (trNext {v} v 1 b z r₁ r₂ (TreeRows.startAt w x false true)).bit w = false := by
        simp only [trNext, Finset.mem_singleton, ite_true]
        exact Function.update_self _ _ _
      rw [run_held _ _ _ _ _ _ _ _ _ hX hf, hb]
      simp
    rw [hm, treeRun, ite_eq_left hocc, h1]
    unfold trStep
    simp only [h3, ← Finset.sum_mul, ← Finset.mul_sum, TreeRows.sum_bw, mul_one, one_mul]
  rw [treeVal, TreeRows.trStart_eq]
  simp only [Fintype.sum_bool]
  rw [h0 true true rfl, h0 true false rfl, h0 false false rfl, hj]
  simp only [bw, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- The coefficient of a flag whose difference is constant is that constant. -/
private lemma cf_of_diff (ρ : V → ℝ) (f : (V → Bool) → ℝ) (v : V) (c : ℝ)
    (h : ∀ x : V → Bool, f (Function.update x v true) - f (Function.update x v false) = c) :
    cf ρ f {v} = c := by
  rw [CubeMeanPiece_holds.1]
  unfold cmean
  simp only [h]
  rw [← Finset.mul_sum, ← Fintype.prod_sum fun i b => bw (ρ i) b]
  simp only [TreeRows.sum_bw, Finset.prod_const_one, mul_one]

theorem SecondLeadPiece_holds : SecondLeadPiece := by
  intro V _ _ s p r D hD X v w hvw hw
  refine ⟨fun hv => ?_, fun h1 => ?_⟩
  · refine cf_of_diff _ _ _ _ fun x => ?_
    have h : ∀ y ∈ ({v} : Finset V) ∪ {w}, ¬Visits D X y := by
      intro y hy
      rcases Finset.mem_union.1 hy with hy | hy <;> rw [Finset.mem_singleton.1 hy] <;> assumption
    have hwv : w ∉ ({v} : Finset V) := by simpa using hvw.symm
    rw [TreeNoHitPiece_holds V s p r D {v} {v} {w} X w hwv h,
      TreeNoHitPiece_holds V s p r D {v} {v} {w} X w hwv h]
    simp
  · refine cf_of_diff _ _ _ _ fun x => ?_
    rw [held_val s p r D hD X v w hvw hw h1, held_val s p r D hD X v w hvw hw h1]
    simp

end Release
end StageB
end ArwLongrange
