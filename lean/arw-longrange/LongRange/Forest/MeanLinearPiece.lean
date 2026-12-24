/-
`MeanLinearPiece` (lines 114-123): on a finite group `meanOp` and `nu` are linear, and `nu` does not
increase the largest absolute value.
-/
import LongRange.StageBForest
import LongRange.Tree.OperatorPiece
import LongRange.Tree.OrderPiece
import LongRange.Tree.Visits

namespace ArwLongrange.Forest

open StageB StageB.OrderAux TreeVisits

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {s p r δ : ℝ}

instance : Finite (TCell G) :=
  Finite.of_injective (fun c : TCell G => (c.step, c.bit, c.new, c.kids))
    (by rintro ⟨⟩ ⟨⟩ h; simp_all)

/-- A function of the state is bounded. -/
lemma bdd_of_finite {H : ℕ} (f : TState G H → ℝ) : ∃ B, ∀ t, ‖f t‖ ≤ B := by
  obtain ⟨B, hB⟩ := Finite.exists_le fun t => ‖f t‖
  exact ⟨B, hB⟩

lemma emitSum_abs_le (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (a : Bool)
    {g : Bool → Fin 3 → ℝ} (hg : ∀ b k, |g b k| ≤ δ) : |emitSum s p a g| ≤ δ := by
  have h1 := emitSum_nonneg hs hp a (g := fun b k => δ - g b k)
    fun b k => sub_nonneg.2 (abs_le.1 (hg b k)).2
  have h2 := emitSum_nonneg hs hp a (g := fun b k => g b k - -δ)
    fun b k => sub_nonneg.2 (abs_le.1 (hg b k)).1
  rw [emitSum_sub, TreeVisits.emitSum_const] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma oldSum_abs_le (hr : r ∈ Set.Icc (0 : ℝ) 1) (o : Option Bool) {g : Bool → Bool → ℝ}
    (hg : ∀ a n, |g a n| ≤ δ) : |oldSum r o g| ≤ δ := by
  have h1 := oldSum_nonneg hr o (g := fun a n => δ - g a n)
    fun a n => sub_nonneg.2 (abs_le.1 (hg a n)).2
  have h2 := oldSum_nonneg hr o (g := fun a n => g a n - -δ)
    fun a n => sub_nonneg.2 (abs_le.1 (hg a n)).1
  rw [oldSum_sub, TreeVisits.oldSum_const] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **`meanOp` and `nu` are linear, and `nu` is a mean.** -/
theorem MeanLinearPiece_holds : MeanLinearPiece := by
  intro G _ _ _ P ε Cw s r p hstep hpr H hH
  obtain ⟨hP0, _, _, hsum, hle, _⟩ := hstep
  obtain ⟨hs, hr, hp⟩ := hpr
  have hP : IsStepLaw P (2 * ε) := ⟨hP0, hsum ▸ hasSum_fintype P, hle⟩
  have two : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → ‖x‖ ≤ 2 := fun x hx => by
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2.trans one_le_two
  refine ⟨fun f g u t => ?_, fun f g u => ?_, fun f δ hf => ?_⟩
  · obtain ⟨Bf, hBf⟩ := bdd_of_finite f
    obtain ⟨Bg, hBg⟩ := bdd_of_finite g
    set B := max (max Bf Bg) 0 with hB
    have kids : ∀ v : TState G H → ℝ, (∀ t, ‖v t‖ ≤ B) → ∀ T : ℕ → TCell G,
        ‖∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then v (childState H T j) else 0‖
          ≤ 2 * B := by
      intro v hv T
      refine (norm_sum_le _ _).trans ?_
      have term : ∀ j : Fin 2,
          ‖(if (j : ℕ) < ((T 1).kids : ℕ) then v (childState H T j) else 0)‖ ≤ B := by
        intro j
        split_ifs
        · exact hv _
        · simp [hB]
      exact (Finset.sum_le_sum fun j _ => term j).trans (by simp [two_mul])
    have hf' : ∀ t, ‖f t‖ ≤ B := fun t =>
      (hBf t).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hg' : ∀ t, ‖g t‖ ≤ B := fun t =>
      (hBg t).trans ((le_max_right _ _).trans (le_max_left _ _))
    rw [add_comm (meanOp P s r p f t)]
    unfold meanOp
    rw [← visits_lin (𝕜 := ℝ) hP hs (two r hr) (two p hp) _ (kids g hg') (kids f hf') u t.tree]
    congr 1
    funext T
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  · obtain ⟨Bf, hBf⟩ := bdd_of_finite f
    obtain ⟨Bg, hBg⟩ := bdd_of_finite g
    have h := rootMean_lin (𝕜 := ℝ) (h := H) (B := max Bf Bg) hP hs (two r hr) (two p hp) none
      (f := g) (g := f) (fun t => (hBg t).trans (le_max_right _ _))
      (fun t => (hBf t).trans (le_max_left _ _)) u
    rw [add_comm (nu P s r p f)]
    unfold nu
    rw [← h]
    congr 1
    funext t
    ring
  · have hδ : 0 ≤ δ := (abs_nonneg _).trans (hf fun _ => blank)
    have bound : ∀ l (g : (ℕ → TCell G) → ℝ), (∀ T, |g T| ≤ δ) → ∀ t,
        |visits P s r p l g t| ≤ δ := by
      intro l g hg t
      have c : ∀ x : ℝ, visits P s r p l (fun _ => x) t = x := fun x => by
        rw [visits_eq, visitsW_const hP.2.1]
      have hn : ∀ x : ℝ, |x| = δ → ∀ _T : ℕ → TCell G, ‖x‖ ≤ δ := fun x hx _ => hx.le
      refine abs_le.2 ⟨?_, ?_⟩
      · refine (c (-δ)).symm.le.trans (visits_mono hP hs hr hp l (B := δ)
          (hn _ (by rw [abs_neg, abs_of_nonneg hδ])) hg (fun T => (abs_le.1 (hg T)).1) t)
      · exact (visits_mono hP hs hr hp l (B := δ) hg (hn _ (abs_of_nonneg hδ))
          (fun T => (abs_le.1 (hg T)).2) t).trans (c δ).le
    unfold nu rootMean
    refine oldSum_abs_le hr none fun a _ => emitSum_abs_le hs hp a fun b k => ?_
    exact bound (List.range' 2 (2 ^ H - 2)) (fun T => f fun i => T i) (fun T => hf _) _

end ArwLongrange.Forest
