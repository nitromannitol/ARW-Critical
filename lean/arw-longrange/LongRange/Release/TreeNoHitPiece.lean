import LongRange.Release.TreeReadsPiece

/-!
**A truncated release which visits nothing of the flags and centred bits** (line 213): only the
first bit of the released site acts, and it has mean `s - r`.
-/

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release
namespace TreeRows

variable {V : Type} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- A run which does not visit the sites `g` reads returns `g` of the state. -/
lemma treeRun_untouched (s p r : ℝ) (H : Finset V) (X : ℕ → V) (U : Finset V) (g : TrSt V → ℝ)
    (hg : Reads U g) (n : ℕ) : ∀ (k : ℕ) (σ : TrSt V),
    (∀ l ∈ Finset.Ico k (k + n), X l ∉ U) → treeRun s p r H X g n k σ = g σ := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    intro k σ hX
    have hk : X k ∉ U := hX k (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    have hX' : ∀ l ∈ Finset.Ico (k + 1) (k + 1 + n), X l ∉ U := fun l hl =>
      hX l (by rw [Finset.mem_Ico] at hl ⊢; omega)
    rw [treeRun]
    split_ifs
    · have h1 : ∀ b z r₁ r₂ : Bool,
          treeRun s p r H X g n (k + 1) (trNext H (X k) k b z r₁ r₂ σ) = g σ := by
        intro b z r₁ r₂
        rw [ih (k + 1) _ hX']
        have hne : ∀ u ∈ U, u ≠ X k := fun u hu h => hk (h ▸ hu)
        refine hg _ _ (fun u hu => ?_) (fun u hu => ?_)
        · simp only [trNext]
          split_ifs
          · rfl
          · exact Function.update_of_ne (hne u hu) _ _
        · exact Function.update_of_ne (hne u hu) _ _
      unfold trStep
      simp only [h1, ← Finset.sum_mul, ← Finset.mul_sum, sum_bw, mul_one, one_mul]
    · exact ih (k + 1) σ hX'

/-- The end product after the first bit. -/
lemma endProd_startAt (r : ℝ) (F C : Finset V) (j : V) (x : V → Bool) (b r₁ : Bool)
    (hjF : j ∉ F) : endProd r F C (startAt j x b r₁) =
      (∏ i ∈ F, if x i then (1 : ℝ) else 0) *
        ((if j ∈ C then (if b then (1 : ℝ) else 0) - r else 1) *
          ∏ c ∈ C.erase j, ((if x c then (1 : ℝ) else 0) - r)) := by
  have e : endProd r F C (startAt j x b r₁) =
      (∏ i ∈ F, if Function.update x j true i then (1 : ℝ) else 0) *
        ∏ c ∈ C, ((if Function.update x j b c then (1 : ℝ) else 0) - r) := rfl
  rw [e]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (fun h : i = j => hjF (h ▸ hi))]
  · have he : ∏ c ∈ C.erase j, ((if Function.update x j b c then (1 : ℝ) else 0) - r) =
        ∏ c ∈ C.erase j, ((if x c then (1 : ℝ) else 0) - r) :=
      Finset.prod_congr rfl fun c hc => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
    rw [← he]
    by_cases hj : j ∈ C
    · rw [ite_eq_left hj, ← Finset.mul_prod_erase C _ hj, Function.update_self]
    · rw [ite_eq_right hj, Finset.erase_eq_of_notMem hj, one_mul]

/-- The fresh bit has mean `s - r`. -/
lemma sum_centred (s p r A B : ℝ) (q : Prop) [Decidable q] :
    ∑ b : Bool, ∑ r₁ : Bool, bw s b * bw p r₁ *
        (A * ((if q then (if b then (1 : ℝ) else 0) - r else 1) * B))
      = A * ((if q then s - r else 1) * B) := by
  simp only [Fintype.sum_bool, bw, ite_true, Bool.false_eq_true, ite_false]
  split_ifs <;> ring

end TreeRows

open TreeRows in
theorem TreeNoHitPiece_holds : TreeNoHitPiece := by
  intro V _ _ s p r D H F C X j hjF hX x
  have hrun : ∀ σ : TrSt V,
      treeRun s p r H X (endProd r F C) (2 ^ D - 1) 1 σ = endProd r F C σ := by
    intro σ
    refine treeRun_untouched s p r H X (F ∪ C) _ (endProd_reads r F C (F ∪ C)
      Finset.subset_union_left Finset.subset_union_right) _ _ σ fun l hl h => ?_
    have := Nat.one_le_two_pow (n := D)
    exact hX _ h ⟨l, by rw [Finset.mem_Ico] at hl ⊢; omega, rfl⟩
  unfold treeVal
  rw [trStart_eq]
  simp only [hrun, endProd_startAt r F C j x _ _ hjF]
  exact sum_centred s p r _ _ (j ∈ C)

end Release
end StageB
end ArwLongrange
