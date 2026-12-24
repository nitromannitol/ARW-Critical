/-
Functionals on bounded functions which are given by a summable row. They form a closed subspace of
the dual, which is preserved by composition with an operator that is continuous under truncation.
The row `ℓ_*` of line 132 is found in this subspace.
-/
import Mathlib

open Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

/-- Bounded real functions. -/
abbrev Linf (α : Type) := lp (fun _ : α => ℝ) ∞

variable {α : Type} [DecidableEq α]

/-- The indicator of a point. -/
noncomputable def unitAt (t : α) : Linf α := lp.single ∞ t 1

/-- `f` restricted to a finite set. -/
noncomputable def truncTo (f : Linf α) (F : Finset α) : Linf α := ∑ t ∈ F, f t • unitAt t

lemma truncTo_apply (f : Linf α) (F : Finset α) (u : α) :
    truncTo f F u = if u ∈ F then f u else 0 := by
  have e : ∀ t, (f t • unitAt t : Linf α) u = if u = t then f t else 0 := by
    intro t
    change f t * (unitAt t : Linf α) u = _
    rw [unitAt, lp.coeFn_single, Pi.single_apply]
    split_ifs <;> simp
  rw [truncTo, lp.coeFn_sum, Finset.sum_apply]
  simp only [e, Finset.sum_ite_eq]

lemma norm_truncTo_le (f : Linf α) (F : Finset α) : ‖truncTo f F‖ ≤ ‖f‖ := by
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun u => ?_
  rw [truncTo_apply]
  split_ifs
  · exact lp.norm_apply_le_norm ENNReal.top_ne_zero f u
  · simp

lemma map_truncTo (l : Linf α →L[ℝ] ℝ) (f : Linf α) (F : Finset α) :
    l (truncTo f F) = ∑ t ∈ F, f t * l (unitAt t) := by
  rw [truncTo, map_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [map_smul, smul_eq_mul]

/-- The functionals given by their values at the points. -/
def rowSpace (α : Type) [DecidableEq α] : Submodule ℝ (Linf α →L[ℝ] ℝ) where
  carrier := {l | ∀ f : Linf α, HasSum (fun t => f t * l (unitAt t)) (l f)}
  zero_mem' := fun f => by
    simp only [zero_apply, mul_zero]
    exact hasSum_zero
  add_mem' := fun ha hb f => by
    simp only [add_apply, mul_add]
    exact (ha f).add (hb f)
  smul_mem' := fun c l hl f => by
    simp only [smul_apply, smul_eq_mul, mul_left_comm _ c]
    exact (hl f).mul_left c

lemma mem_rowSpace_of_tendsto (l : Linf α →L[ℝ] ℝ)
    (hl : ∀ f : Linf α, Tendsto (fun F => l (truncTo f F)) atTop (𝓝 (l f))) : l ∈ rowSpace α :=
  fun f => by
    have := hl f
    simp only [map_truncTo] at this
    exact this

lemma sum_abs_unit_le (l : Linf α →L[ℝ] ℝ) (F : Finset α) : ∑ t ∈ F, |l (unitAt t)| ≤ ‖l‖ := by
  set v : α → ℝ := fun t => if 0 ≤ l (unitAt t) then 1 else -1 with hv
  have hv1 : ∀ t, ‖v t‖ ≤ 1 := by
    intro t
    rw [hv]
    dsimp only
    split_ifs <;> simp
  have hmem : Memℓp v ∞ := by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hv1 t
  set g : Linf α := ⟨v, hmem⟩ with hg
  have hgn : ‖g‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one hv1
  have e : ∑ t ∈ F, |l (unitAt t)| = l (truncTo g F) := by
    rw [map_truncTo]
    refine Finset.sum_congr rfl fun t _ => ?_
    change _ = v t * _
    rw [hv]
    dsimp only
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.1 h)]
  rw [e]
  refine (le_abs_self _).trans ((l.le_opNorm _).trans ?_)
  exact mul_le_of_le_one_right (norm_nonneg _) ((norm_truncTo_le _ _).trans hgn)

lemma summable_abs_unit (l : Linf α →L[ℝ] ℝ) : Summable (fun t => |l (unitAt t)|) :=
  summable_of_sum_le (fun _ => abs_nonneg _) (sum_abs_unit_le l)

lemma norm_term_le (f : Linf α) (l : Linf α →L[ℝ] ℝ) (t : α) :
    ‖f t * l (unitAt t)‖ ≤ ‖f‖ * |l (unitAt t)| := by
  rw [norm_mul, Real.norm_eq_abs (l _)]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero f t) (abs_nonneg _)

/-- A summable row is continuous under bounded pointwise convergence. -/
lemma rowSpace_tendsto {l : Linf α →L[ℝ] ℝ} (hl : l ∈ rowSpace α) {ι : Type*} {F : Filter ι}
    {g : ι → Linf α} {g' : Linf α} {B : ℝ} (hB : ∀ i, ‖g i‖ ≤ B)
    (hlim : ∀ t, Tendsto (fun i => g i t) F (𝓝 (g' t))) :
    Tendsto (fun i => l (g i)) F (𝓝 (l g')) := by
  have e : ∀ f : Linf α, l f = ∑' t, f t * l (unitAt t) := fun f => (hl f).tsum_eq.symm
  rw [e g', funext fun i => e (g i)]
  refine tendsto_tsum_of_dominated_convergence ((summable_abs_unit l).mul_left B)
    (fun t => (hlim t).mul_const _) (Eventually.of_forall fun i t => ?_)
  exact (norm_term_le _ _ _).trans (mul_le_mul_of_nonneg_right (hB i) (abs_nonneg _))

lemma isClosed_rowSpace : IsClosed (rowSpace α : Set (Linf α →L[ℝ] ℝ)) := by
  refine isClosed_of_closure_subset fun l hl f => ?_
  have hs : Summable (fun t => f t * l (unitAt t)) :=
    Summable.of_norm_bounded ((summable_abs_unit l).mul_left ‖f‖) (norm_term_le f l)
  suffices ∑' t, f t * l (unitAt t) = l f from this ▸ hs.hasSum
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨l', hl', hd⟩ := Metric.mem_closure_iff.1 hl (ε / (2 * (‖f‖ + 1))) (by positivity)
  have hs' : Summable (fun t => f t * l' (unitAt t)) := (hl' f).summable
  have h1 : ‖∑' t, f t * (l - l') (unitAt t)‖ ≤ ‖f‖ * ‖l - l'‖ := by
    refine (tsum_of_norm_bounded ((summable_abs_unit (l - l')).mul_left ‖f‖).hasSum
      (norm_term_le f (l - l'))).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left
      ((summable_abs_unit (l - l')).tsum_le_of_sum_le (sum_abs_unit_le _)) (norm_nonneg _)
  have h2 : ‖(l' - l) f‖ ≤ ‖f‖ * ‖l - l'‖ := by
    rw [mul_comm, ← norm_neg (l - l'), neg_sub]
    exact (l' - l).le_opNorm f
  have e : (∑' t, f t * l (unitAt t)) - l f
      = (∑' t, f t * (l - l') (unitAt t)) + (l' - l) f := by
    have : (fun t => f t * (l - l') (unitAt t))
        = fun t => f t * l (unitAt t) - f t * l' (unitAt t) := by
      funext t
      rw [sub_apply, mul_sub]
    rw [this, hs.tsum_sub hs', (hl' f).tsum_eq, sub_apply]
    ring
  have h3 : ‖f‖ * ‖l - l'‖ ≤ ε / 2 := by
    rw [dist_eq_norm] at hd
    refine (mul_le_mul (by linarith : ‖f‖ ≤ ‖f‖ + 1) hd.le (norm_nonneg _)
      (by positivity)).trans (le_of_eq ?_)
    field_simp
  rw [dist_eq_norm, e]
  exact (norm_add_le _ _).trans (by linarith)

lemma comp_mem_rowSpace {l : Linf α →L[ℝ] ℝ} (hl : l ∈ rowSpace α) (M : Linf α →L[ℝ] Linf α)
    (hM : ∀ (f : Linf α) t, Tendsto (fun F => M (truncTo f F) t) atTop (𝓝 (M f t))) :
    l.comp M ∈ rowSpace α :=
  mem_rowSpace_of_tendsto _ fun f =>
    rowSpace_tendsto hl (B := ‖M‖ * ‖f‖)
      (fun F => (M.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_truncTo_le f F) (norm_nonneg _))) (hM f)

end StageB
end ArwLongrange
