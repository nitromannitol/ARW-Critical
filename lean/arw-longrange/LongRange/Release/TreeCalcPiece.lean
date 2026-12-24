/-
The facts on the mean over the release tree: a constant is its own mean, the mean is linear and
monotone, a run over `a + b` addresses is two runs, and a site to which no address delivers is
neither read nor changed.
-/
import LongRange.StageBReleaseCalc

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type}

section Step

variable [DecidableEq V] (s p r : ℝ) (H : Finset V) (y : V) (k : ℕ) (σ : TrSt V)

/-- The mean over one delivery of a constant. -/
lemma trStep_const (c : ℝ) : trStep s p r H y k (fun _ => c) σ = c := by
  simp only [trStep, Fintype.sum_bool, bw, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- The mean over one delivery is linear. -/
lemma trStep_lin (a b : ℝ) (f g : TrSt V → ℝ) :
    trStep s p r H y k (fun τ => a * f τ + b * g τ) σ =
      a * trStep s p r H y k f σ + b * trStep s p r H y k g σ := by
  simp only [trStep, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  ring

/-- A factor which is the same after every outcome of the delivery comes out. -/
lemma trStep_factor (c : ℝ) (f g : TrSt V → ℝ)
    (h : ∀ b z r₁ r₂, f (trNext H y k b z r₁ r₂ σ) = c * g (trNext H y k b z r₁ r₂ σ)) :
    trStep s p r H y k f σ = c * trStep s p r H y k g σ := by
  simp only [trStep, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  rw [h]
  ring

/-- The weight of a coin is nonnegative. -/
lemma bw_nonneg' {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (b : Bool) : 0 ≤ bw t b := by
  cases b
  · simpa [bw] using ht.2
  · simpa [bw] using ht.1

/-- The mean over one delivery is monotone. -/
lemma trStep_mono (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {f g : TrSt V → ℝ} (h : ∀ τ, f τ ≤ g τ) :
    trStep s p r H y k f σ ≤ trStep s p r H y k g σ := by
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun z _ =>
    Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ => ?_
  refine mul_le_mul_of_nonneg_left (h _) ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (bw_nonneg' hs b) (bw_nonneg' hr z))
    (bw_nonneg' hp r₁)) (bw_nonneg' hp r₂)

end Step

theorem treeConst : TreeConst := by
  intro V _ _ s p r H X c n
  induction n with
  | zero => intro k σ; rfl
  | succ n ih =>
    intro k σ
    have h : treeRun s p r H X (fun _ => c) n (k + 1) = fun _ => c := funext (ih (k + 1))
    simp only [treeRun, h, trStep_const, ite_self]

theorem treeLin : TreeLin := by
  intro V _ _ s p r H X a b g h n
  induction n with
  | zero => intro k σ; rfl
  | succ n ih =>
    intro k σ
    have e : treeRun s p r H X (fun τ => a * g τ + b * h τ) n (k + 1) = fun τ =>
        a * treeRun s p r H X g n (k + 1) τ + b * treeRun s p r H X h n (k + 1) τ :=
      funext (ih (k + 1))
    simp only [treeRun]
    split_ifs
    · rw [e, trStep_lin]
    · exact ih (k + 1) σ

theorem treeMono : TreeMono := by
  intro V _ _ s p r H X hs hp hr g h hgh n
  induction n with
  | zero => intro k σ; exact hgh σ
  | succ n ih =>
    intro k σ
    simp only [treeRun]
    split_ifs
    · exact trStep_mono s p r H _ k σ hs hp hr (ih (k + 1))
    · exact ih (k + 1) σ

theorem treeComp : TreeComp := by
  intro V _ _ s p r H X g a b
  induction a with
  | zero => intro k σ; simp [treeRun]
  | succ a ih =>
    intro k σ
    have e : treeRun s p r H X g (a + b) (k + 1) =
        treeRun s p r H X (fun τ => treeRun s p r H X g b (k + (a + 1)) τ) a (k + 1) := by
      funext τ
      rw [ih (k + 1) τ, show k + 1 + a = k + (a + 1) by omega]
    rw [Nat.succ_add]
    simp only [treeRun, e]

/-- A site other than the target keeps its bit and its flag in a delivery. -/
lemma trNext_off [DecidableEq V] (H : Finset V) {y z : V} (hz : y ≠ z) (k : ℕ) (b c r₁ r₂ : Bool) (σ : TrSt V) :
    (trNext H y k b c r₁ r₂ σ).bit z = σ.bit z ∧
      (trNext H y k b c r₁ r₂ σ).flag z = σ.flag z := by
  constructor
  · simp only [trNext]
    split_ifs
    · rfl
    · exact Function.update_of_ne hz.symm _ _
  · exact Function.update_of_ne hz.symm _ _

/-- The addresses after the first of a block avoid what the whole block avoids. -/
lemma avoid_tail {X : ℕ → V} {z : V} {n k : ℕ} (h : ∀ l ∈ Finset.Ico k (k + (n + 1)), X l ≠ z) :
    X k ≠ z ∧ ∀ l ∈ Finset.Ico (k + 1) (k + 1 + n), X l ≠ z := by
  refine ⟨h k (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩), fun l hl => h l ?_⟩
  rw [Finset.mem_Ico] at hl ⊢
  omega

theorem treeFactor : TreeFactor := by
  intro V _ _ s p r H X z φ g n
  induction n with
  | zero => intro k σ _; rfl
  | succ n ih =>
    intro k σ h
    obtain ⟨h0, h1⟩ := avoid_tail h
    simp only [treeRun]
    split_ifs
    · refine trStep_factor s p r H _ k σ _ _ _ fun b c r₁ r₂ => ?_
      rw [ih (k + 1) _ h1, (trNext_off H h0 k b c r₁ r₂ σ).1, (trNext_off H h0 k b c r₁ r₂ σ).2]
    · exact ih (k + 1) σ h1

/-- A delivery to another site keeps two states equal off `z`. -/
lemma trNext_agree [DecidableEq V] (H : Finset V) {y z : V} (hz : y ≠ z) (k : ℕ) (b c r₁ r₂ : Bool)
    {σ τ : TrSt V} (h : AgreeOff z σ τ) :
    AgreeOff z (trNext H y k b c r₁ r₂ σ) (trNext H y k b c r₁ r₂ τ) := by
  obtain ⟨hb, hf, ho⟩ := h
  have he : trEmit H y b c σ = trEmit H y b c τ := by
    simp only [trEmit, hb y hz, hf y hz]
  refine ⟨fun u hu => ?_, fun u hu => ?_, ?_⟩
  · simp only [trNext]
    split_ifs
    · exact hb u hu
    · simp only [Function.update_apply, hb u hu]
  · simp only [trNext, Function.update_apply, hf u hu]
  · simp only [trNext, he, ho]

theorem treeAgree : TreeAgree := by
  intro V _ _ s p r H X z g hg n
  induction n with
  | zero => intro k σ σ' _ h; exact hg σ σ' h
  | succ n ih =>
    intro k σ σ' hX h
    obtain ⟨h0, h1⟩ := avoid_tail hX
    simp only [treeRun, ← h.2.2]
    split_ifs
    · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
      rw [ih (k + 1) _ _ h1 (trNext_agree H h0 k b c r₁ r₂ h)]
    · exact ih (k + 1) σ σ' h1 h

theorem TreeCalcPiece_holds : TreeCalcPiece :=
  ⟨treeConst, treeLin, treeMono, treeComp, treeFactor, treeAgree⟩

end Release
end StageB
end ArwLongrange
