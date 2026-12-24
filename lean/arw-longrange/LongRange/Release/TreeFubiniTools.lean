/-
Facts on the release one delivery at a time, for `TreeFubiniPiece` and `TreeQueuePiece`: a coin or a
step may be drawn when it is first read, the occupied addresses stay low, and the two runs read only
the targets and sources which they can still use.
-/
import LongRange.StageBReleaseQueue
import LongRange.Forest.MarkovTree

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

/-- A coin or a step may be drawn when it is first read. -/
theorem drawLater_holds : DrawLater := by
  intro ι α _ _ _ μ hμ y g hg
  have h := Forest.avg_resample (ι := ι) (P := μ) hμ y (fun z => g (z y) z)
  unfold Forest.avg at h
  rw [h]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  dsimp only
  rw [Function.update_self, hg]

section Occ

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- A delivery from `k` can only add the two children of `k`. -/
theorem mem_occ_trNext {H : Finset V} {y : V} {k a : ℕ} {b z r₁ r₂ : Bool} {σ : TrSt V}
    (h : a ∈ (trNext H y k b z r₁ r₂ σ).occ) : a ∈ σ.occ ∨ a = 2 * k ∨ a = 2 * k + 1 := by
  simp only [trNext, Finset.mem_union] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · split_ifs at h
    · exact Or.inr (Or.inl (Finset.mem_singleton.1 h))
    · simp at h
  · split_ifs at h
    · exact Or.inr (Or.inr (Finset.mem_singleton.1 h))
    · simp at h

/-- The occupied addresses stay below `2 * k`. -/
theorem occNext_holds : OccNext := by
  intro V _ _ H k σ y b z r₁ r₂ hk h a ha
  rcases mem_occ_trNext ha with ha | rfl | rfl
  · have := h a ha
    omega
  · omega
  · omega

omit [Fintype V] in
/-- The tree reads the targets from `k` on only. -/
lemma treeRun_targets_congr (s p r : ℝ) (H : Finset V) (X X' : ℕ → V) (g : TrSt V → ℝ)
    (n k : ℕ) (σ : TrSt V) (h : ∀ a, k ≤ a → X a = X' a) :
    treeRun s p r H X g n k σ = treeRun s p r H X' g n k σ := by
  induction n generalizing k σ with
  | zero => rfl
  | succ n ih =>
    have e : treeRun s p r H X g n (k + 1) = treeRun s p r H X' g n (k + 1) :=
      funext fun τ => ih (k + 1) τ fun a ha => h a (by omega)
    simp only [treeRun, h k le_rfl, e]

/-- `seqRun` reads the sources of occupied addresses only. -/
lemma seqRun_sources_congr (P : V → V → ℝ) (s p r : ℝ) (H : Finset V) (g : TrSt V → ℝ)
    (n k : ℕ) (src src' : ℕ → V) (σ : TrSt V) (h : ∀ a ∈ σ.occ, k ≤ a → src a = src' a) :
    seqRun P s p r H g n k src σ = seqRun P s p r H g n k src' σ := by
  induction n generalizing k src src' σ with
  | zero => rfl
  | succ n ih =>
    simp only [seqRun]
    split_ifs with hk
    · rw [h k hk le_rfl]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      unfold trStep
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ =>
        Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
      congr 1
      refine ih _ _ _ _ fun a ha hka => ?_
      by_cases h1 : a = 2 * k + 1
      · subst h1
        simp
      by_cases h2 : a = 2 * k
      · subst h2
        simp
      rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h1,
        Function.update_of_ne h2]
      rcases mem_occ_trNext ha with ha | ha | ha
      · exact h a ha (by omega)
      · exact absurd ha h2
      · exact absurd ha h1
    · exact ih _ _ _ _ fun a ha hka => h a ha (by omega)

omit [Fintype V] in
/-- A sum of functions passes through one delivery. -/
lemma trStep_sum {ι : Type} [Fintype ι] (s p r : ℝ) (H : Finset V) (y : V) (k : ℕ)
    (c : ι → ℝ) (f : ι → TrSt V → ℝ) (σ : TrSt V) :
    trStep s p r H y k (fun τ => ∑ i, c i * f i τ) σ = ∑ i, c i * trStep s p r H y k (f i) σ := by
  simp only [trStep, Fintype.sum_bool, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end Occ

end Release
end StageB
end ArwLongrange
