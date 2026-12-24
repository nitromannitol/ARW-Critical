/-
The real operators `M` and `ν` are continuous under bounded pointwise convergence, so they are given
by countably many weights. This is the countable additivity used for the row of line 132.
-/
import LongRange.StageBTree

open Filter
open scoped Topology

namespace ArwLongrange
namespace StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {ι : Type*} {F : Filter ι}

private lemma emitSum_tendsto (s p : ℝ) (a : Bool) {g : ι → Bool → Fin 3 → ℝ}
    {g' : Bool → Fin 3 → ℝ} (hg : ∀ b k, Tendsto (fun i => g i b k) F (𝓝 (g' b k))) :
    Tendsto (fun i => emitSum s p a (g i)) F (𝓝 (emitSum s p a g')) :=
  tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun k _ => (hg b k).const_mul _

private lemma oldSum_tendsto (r : ℝ) (o : Option Bool) {g : ι → Bool → Bool → ℝ}
    {g' : Bool → Bool → ℝ} (hg : ∀ a n, Tendsto (fun i => g i a n) F (𝓝 (g' a n))) :
    Tendsto (fun i => oldSum r o (g i)) F (𝓝 (oldSum r o g')) := by
  cases o with
  | some a => exact hg a false
  | none => exact ((hg true true).const_mul r).add ((hg false true).const_mul (1 - r))

private noncomputable def emitBound (s p : ℝ) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, ∑ k : Fin 3, |bern s b * binw p (1 + a.toNat - b.toNat) k|

private lemma emitSum_abs_le (s p : ℝ) (a : Bool) {g : Bool → Fin 3 → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hg : ∀ b k, |g b k| ≤ B) : |emitSum s p a g| ≤ emitBound s p * B := by
  have h1 : |emitSum s p a g|
      ≤ (∑ b : Bool, ∑ k : Fin 3, |bern s b * binw p (1 + a.toNat - b.toNat) k|) * B := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg b k) (abs_nonneg _)
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hB)
  exact Finset.single_le_sum (f := fun a : Bool => ∑ b : Bool, ∑ k : Fin 3,
      |bern s b * binw p (1 + a.toNat - b.toNat) k|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.mem_univ a)

private lemma oldSum_abs_le (r : ℝ) (o : Option Bool) {g : Bool → Bool → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hg : ∀ a n, |g a n| ≤ B) : |oldSum r o g| ≤ (1 + |r| + |1 - r|) * B := by
  have h0 : 0 ≤ |r| * B := mul_nonneg (abs_nonneg _) hB
  have h1 : 0 ≤ |1 - r| * B := mul_nonneg (abs_nonneg _) hB
  cases o with
  | some a => exact (hg a false).trans (by linarith)
  | none =>
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 := mul_le_mul_of_nonneg_left (hg true true) (abs_nonneg r)
    have a2 := mul_le_mul_of_nonneg_left (hg false true) (abs_nonneg (1 - r))
    linarith

variable {P : G → ℝ} {δ : ℝ}

private lemma visits_tendsto (hP : IsStepLaw P δ) (s r p : ℝ) (l : List ℕ)
    (g : ι → (ℕ → TCell G) → ℝ) (g' : (ℕ → TCell G) → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ i t, |g i t| ≤ B) (hlim : ∀ t, Tendsto (fun i => g i t) F (𝓝 (g' t))) :
    (∃ B', 0 ≤ B' ∧ ∀ i t, |visits P s r p l (g i) t| ≤ B') ∧
      ∀ t, Tendsto (fun i => visits P s r p l (g i) t) F (𝓝 (visits P s r p l g' t)) := by
  induction l with
  | nil => exact ⟨⟨B, hB, hg⟩, hlim⟩
  | cons m l ih =>
    obtain ⟨⟨B₁, hB₁, hb⟩, hl⟩ := ih
    have hE : 0 ≤ emitBound s p * B₁ := by
      refine mul_nonneg ?_ hB₁
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _
    set C : ℝ := (1 + |r| + |1 - r|) * (emitBound s p * B₁) with hC
    have hC0 : 0 ≤ C := mul_nonneg (by positivity) hE
    have term : ∀ i t (x : G),
        ‖P x * oldSum r (lastBit t m (posOf t (m / 2) + x)) (fun a n => emitSum s p a fun b k =>
            visits P s r p l (g i) (Function.update t m ⟨x, b, n, k⟩))‖ ≤ P x * C := by
      intro i t x
      rw [norm_mul, Real.norm_of_nonneg (hP.1 x), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (oldSum_abs_le r _ hE fun a n => emitSum_abs_le s p a hB₁ fun b k => hb _ _) (hP.1 x)
    have hsum : Summable fun x => P x * C := hP.2.1.summable.mul_right C
    have hv : ∀ (u : (ℕ → TCell G) → ℝ) t, visits P s r p (m :: l) u t
        = if Present t m then ∑' x : G, P x * oldSum r (lastBit t m (posOf t (m / 2) + x))
            (fun a n => emitSum s p a fun b k =>
              visits P s r p l u (Function.update t m ⟨x, b, n, k⟩))
          else visits P s r p l u t := fun u t => rfl
    refine ⟨⟨C + B₁, by positivity, fun i t => ?_⟩, fun t => ?_⟩
    · rw [hv]
      split_ifs
      · have h1 : HasSum (fun x => P x * C) C := by
          simpa using hP.2.1.mul_right C
        exact (tsum_of_norm_bounded h1 (term i t)).trans (by linarith)
      · exact (hb i t).trans (by linarith)
    · simp only [hv]
      split_ifs
      · refine tendsto_tsum_of_dominated_convergence hsum (fun x => Tendsto.const_mul _ ?_)
          (Eventually.of_forall fun i x => term i t x)
        exact oldSum_tendsto r _ fun a n => emitSum_tendsto s p a fun b k => hl _
      · exact hl t

lemma meanOp_tendsto (hP : IsStepLaw P δ) (s r p : ℝ) (g : ι → TState G h → ℝ)
    (g' : TState G h → ℝ) (B : ℝ) (hB : 0 ≤ B) (hg : ∀ i t, |g i t| ≤ B)
    (hlim : ∀ t, Tendsto (fun i => g i t) F (𝓝 (g' t))) (t : TState G h) :
    Tendsto (fun i => meanOp P s r p (g i) t) F (𝓝 (meanOp P s r p g' t)) := by
  unfold meanOp
  refine (visits_tendsto hP s r p _ _ _ (2 * B) (by positivity) (fun i T => ?_) (fun T => ?_)).2 _
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have term : ∀ j : Fin 2,
        |if (j : ℕ) < ((T 1).kids : ℕ) then g i (childState h T j) else 0| ≤ B := by
      intro j
      split_ifs
      · exact hg _ _
      · simpa using hB
    refine (Finset.sum_le_sum fun j _ => term j).trans (le_of_eq ?_)
    simp
  · refine tendsto_finsetSum _ fun j _ => ?_
    split_ifs
    · exact hlim _
    · exact tendsto_const_nhds

lemma nu_tendsto (hP : IsStepLaw P δ) (s r p : ℝ) (g : ι → TState G h → ℝ)
    (g' : TState G h → ℝ) (B : ℝ) (hB : 0 ≤ B) (hg : ∀ i t, |g i t| ≤ B)
    (hlim : ∀ t, Tendsto (fun i => g i t) F (𝓝 (g' t))) :
    Tendsto (fun i => nu P s r p (g i)) F (𝓝 (nu P s r p g')) := by
  unfold nu rootMean
  refine oldSum_tendsto r _ fun a _ => emitSum_tendsto s p a fun b k => ?_
  exact (visits_tendsto hP s r p _ (fun i (T : ℕ → TCell G) => g i fun j => T j)
    (fun T => g' fun j => T j) B hB (fun i T => hg _ _) (fun T => hlim _)).2 _

end StageB
end ArwLongrange
