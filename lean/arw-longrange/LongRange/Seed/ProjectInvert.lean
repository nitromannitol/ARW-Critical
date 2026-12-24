import LongRange.Seed.ProjectTools

/-!
# The inversion of `1 - M` off the leading row (lines 150-153)
-/

open MeasureTheory ArwMonotonicity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB
namespace ProjectAsm

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {P : G → ℝ} {δ s r p : ℝ}

/-- From `IsSpec.rest`: the part of a bounded function which `l` does not see solves
`w - M w = g` with `|w| ≤ 2 C₀ sup |g'|`, where `g` and `g'` differ by a multiple of `V`. -/
lemma invert {lam C₀ γ : ℝ} {V l : TState G h → ℝ} (hP : IsStepLaw P δ)
    (hs : sOf lam ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (H : IsSpec lam P r p C₀ δ γ V l) {w g : TState G h → ℝ} {A c D : ℝ} (hw : Bdd A w)
    (hlw : rowSum l w = 0) (hg : Bdd D g)
    (heq : ∀ t, w t - meanOp P (sOf lam) r p w t = g t + c * V t)
    (hlg : rowSum l g + c = 0) (t : TState G h) : |w t| ≤ 2 * C₀ * D := by
  set M : (TState G h → ℝ) → TState G h → ℝ := meanOp P (sOf lam) r p with hM
  set K : ℝ := 125 ^ (2 ^ h) * 2 with hK
  have Mb : ∀ (f : TState G h → ℝ) (B : ℝ), Bdd B f → Bdd (K * B) (M f) := fun f B hf => by
    have := meanOp_bdd hP hs hr hp hf
    rwa [show K * B = 125 ^ (2 ^ h) * (2 * B) by rw [hK]; ring]
  have iter : ∀ (n : ℕ) (f : TState G h → ℝ) (B : ℝ), Bdd B f → Bdd (K ^ n * B) (M^[n] f) := by
    intro n
    induction n with
    | zero => intro f B hf; simpa using hf
    | succ n ih =>
      intro f B hf
      rw [Function.iterate_succ_apply']
      have := Mb _ _ (ih f B hf)
      rwa [pow_succ', mul_assoc]
  have lin : ∀ (n : ℕ) (f f' : TState G h → ℝ) (B B' a : ℝ), Bdd B f → Bdd B' f' →
      ∀ x, M^[n] (fun y => a * f y + f' y) x = a * M^[n] f x + M^[n] f' x := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro f f' B B' a hf hf' x
      simp only [Function.iterate_succ_apply']
      rw [funext (ih f f' B B' a hf hf')]
      exact meanOp_lin hP hs hr hp
        (B := max (K ^ n * B) (K ^ n * B'))
        (fun y => (iter n f B hf y).trans (le_max_left _ _))
        (fun y => (iter n f' B' hf' y).trans (le_max_right _ _)) a x
  have Vb : Bdd (2 ^ h * 2 + C₀ * δ) V := fun x => by
    have h1 := abs_le.1 (H.V_near x)
    have h2 : (Wfun x : ℝ) ≤ 2 ^ h * 2 := by
      unfold Wfun
      exact_mod_cast frontier_le_two_pow x
    rw [Real.norm_of_nonneg (H.V_nonneg x)]
    linarith [h1.2]
  have Vpow : ∀ (n : ℕ) x, M^[n] V x = γ ^ n * V x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply]
      have e : M V = fun y => γ * V y + (fun _ => (0 : ℝ)) y := by
        funext y
        rw [hM, H.right y, add_zero]
      have z : Bdd (0 : ℝ) (fun _ : TState G h => (0 : ℝ)) := fun _ => by simp
      rw [e, lin n V _ _ _ γ Vb z x, ih]
      have z0 : M^[n] (fun _ : TState G h => (0 : ℝ)) x = 0 := by
        have := iter n _ _ z x
        simpa using this
      rw [z0, pow_succ]
      ring
  set g' : TState G h → ℝ := fun x => c * V x + g x with hg'
  have g'b : Bdd (‖c‖ * (2 ^ h * 2 + C₀ * δ) + D) g' := fun x =>
    (norm_add_le _ _).trans (add_le_add
      (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (Vb x) (norm_nonneg _)) (hg x))
  -- the terms of the series do not see `V`
  have term : ∀ n, |M^[n] g' t| ≤ C₀ * (1 / 2) ^ n * D := by
    intro n
    have e : M^[n] g' t = M^[n] g t - γ ^ n * V t * rowSum l g := by
      rw [hg', lin n V g _ _ c Vb hg t, Vpow, show c = -rowSum l g by linarith]
      ring
    rw [e]
    exact H.rest g D hg n t
  have wb : ∀ x, w x = M w x + g' x := fun x => by
    have := heq x
    simp only [hg', hM]
    linarith
  have expand : ∀ N x, w x = M^[N] w x + ∑ n ∈ Finset.range N, M^[n] g' x := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      intro x
      have e : M^[N] w x = M^[N + 1] w x + M^[N] g' x := by
        have ew : w = fun y => 1 * M w y + g' y := by
          funext y
          rw [one_mul]
          exact wb y
        conv_lhs => rw [ew]
        rw [lin N (M w) g' _ _ 1 (Mb w A hw) g'b x, one_mul, ← Function.iterate_succ_apply]
      rw [Finset.sum_range_succ, ih x, e]
      ring
  have bound : ∀ N, |w t| ≤ C₀ * (1 / 2) ^ N * A + 2 * C₀ * D := by
    intro N
    have h1 := H.rest w A hw N t
    rw [hlw, mul_zero, sub_zero] at h1
    have hD : 0 ≤ D := (norm_nonneg _).trans (hg fun _ => blank)
    have hC : 0 ≤ C₀ * D := by
      have := (abs_nonneg _).trans (H.rest g D hg 0 t)
      simpa using this
    have h2 : |∑ n ∈ Finset.range N, M^[n] g' t| ≤ 2 * C₀ * D := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun n _ => term n).trans ?_)
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have := mul_le_mul_of_nonneg_right (sum_geometric_two_le N) hC
      linear_combination this
    rw [expand N t]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have lim : Tendsto (fun N : ℕ => C₀ * (1 / 2) ^ N * A + 2 * C₀ * D) atTop
      (𝓝 (C₀ * 0 * A + 2 * C₀ * D)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C₀).mul_const
      A).add_const _
  have := ge_of_tendsto' lim bound
  simpa using this

end ProjectAsm
end StageB
end ArwLongrange
