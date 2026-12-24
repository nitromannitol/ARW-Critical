/-
The iterates of the map of `eq:q` from `1` and from `0` and the values of `ν₀` on their limits.
-/
import LongRange.StageBSeedLink
import LongRange.Tree.MeanCont
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter
open scoped Topology

open private visits_tendsto from LongRange.Tree.MeanCont

namespace ArwLongrange
namespace StageB
namespace LinkLimit

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {P : G → ℝ} {δ s r p z : ℝ}

/-- `ν₀` is continuous under bounded pointwise convergence. -/
lemma nuZero_tendsto (hP : IsStepLaw P δ) (s r p : ℝ) (g : ℕ → TState G h → ℝ)
    (g' : TState G h → ℝ) (B : ℝ) (hB : 0 ≤ B) (hg : ∀ i t, |g i t| ≤ B)
    (hlim : ∀ t, Tendsto (fun i => g i t) atTop (𝓝 (g' t))) :
    Tendsto (fun i => nuZero P s r p (g i)) atTop (𝓝 (nuZero P s r p g')) := by
  unfold nuZero rootMean oldSum emitSum
  refine tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun k _ => Tendsto.const_mul _ ?_
  exact (visits_tendsto hP s r p _ (fun i (T : ℕ → TCell G) => g i fun j => T j)
    (fun T => g' fun j => T j) B hB (fun i T => hg _ _) (fun T => hlim _)).2 _

/-! ## The iterates -/

/-- The map of `eq:q` is monotone from `[0, 1]` to `[0, 1]`. -/
lemma stepZ_mono (hO : OrderPiece) (hh : 1 ≤ h) (hP : IsStepLaw P δ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hz : 0 ≤ z) (f g : TState G h → ℝ) (h0 : ∀ t, 0 ≤ f t) (hfg : ∀ t, f t ≤ g t)
    (h1 : ∀ t, g t ≤ 1) (t : TState G h) :
    0 ≤ stepZ P s r p z f t ∧ stepZ P s r p z f t ≤ stepZ P s r p z g t ∧
      stepZ P s r p z g t ≤ 1 := by
  obtain ⟨a, b, c⟩ := (hO h hh G P δ hP s hs r hr p hp f g h0 hfg h1).1 t
  have e0 := Real.exp_pos (-(z * frontier t))
  have e1 : Real.exp (-(z * frontier t)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hz (Nat.cast_nonneg _)))
  unfold stepZ
  refine ⟨?_, ?_, ?_⟩
  · have := mul_nonneg e0.le a
    linarith
  · have := mul_le_mul_of_nonneg_left b e0.le
    linarith
  · have := mul_le_mul_of_nonneg_left c e0.le
    linarith

/-- The iterates from `1` decrease to `q_0`. -/
lemma tendsto_from_one (hO : OrderPiece) (hh : 1 ≤ h) (hP : IsStepLaw P δ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => nuZero P s r p ((stepZ (h := h) P s r p 0)^[n] fun _ => 1)) atTop
      (𝓝 (nuZero (h := h) P s r p (qz P s r p 0))) := by
  set u : ℕ → TState G h → ℝ := fun n => (stepZ P s r p 0)^[n] fun _ => 1 with hu
  have us : ∀ n, u (n + 1) = stepZ P s r p 0 (u n) := fun n =>
    Function.iterate_succ_apply' _ _ _
  have dec : ∀ n, (∀ t, 0 ≤ u (n + 1) t) ∧ (∀ t, u (n + 1) t ≤ u n t) ∧ ∀ t, u n t ≤ 1 := by
    intro n
    induction n with
    | zero =>
      have H := stepZ_mono hO hh hP hs hr hp le_rfl (u 0) (u 0) (fun _ => zero_le_one)
        (fun _ => le_rfl) (fun _ => le_rfl)
      simp only [us]
      exact ⟨fun t => (H t).1, fun t => (H t).2.2, fun _ => le_rfl⟩
    | succ n ih =>
      have H := stepZ_mono hO hh hP hs hr hp le_rfl (u (n + 1)) (u n) ih.1 ih.2.1 ih.2.2
      simp only [us (n + 1)]
      refine ⟨fun t => (H t).1, fun t => ?_, fun t => (ih.2.1 t).trans (ih.2.2 t)⟩
      exact (H t).2.1.trans_eq (congrFun (us n).symm t)
  have pos : ∀ n t, 0 ≤ u n t := by
    intro n t
    cases n with
    | zero => exact zero_le_one
    | succ n => exact (dec n).1 t
  refine nuZero_tendsto hP s r p u _ 1 zero_le_one (fun n t => ?_) (fun t => ?_)
  · rw [abs_of_nonneg (pos n t)]
    exact (dec n).2.2 t
  · rw [qz, ite_eq_left rfl]
    refine tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => (dec n).2.1 t) ⟨0, ?_⟩
    rintro x ⟨n, rfl⟩
    exact pos n t

/-- The iterates from `0` increase to `q_z`. -/
lemma tendsto_from_zero (hO : OrderPiece) (hh : 1 ≤ h) (hP : IsStepLaw P δ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hz : 0 < z) :
    Tendsto (fun n => nuZero P s r p ((stepZ (h := h) P s r p z)^[n] fun _ => 0)) atTop
      (𝓝 (nuZero (h := h) P s r p (qz P s r p z))) := by
  set v : ℕ → TState G h → ℝ := fun n => (stepZ P s r p z)^[n] fun _ => 0 with hv
  have vs : ∀ n, v (n + 1) = stepZ P s r p z (v n) := fun n =>
    Function.iterate_succ_apply' _ _ _
  have inc : ∀ n, (∀ t, 0 ≤ v n t) ∧ (∀ t, v n t ≤ v (n + 1) t) ∧ ∀ t, v (n + 1) t ≤ 1 := by
    intro n
    induction n with
    | zero =>
      have H := stepZ_mono hO hh hP hs hr hp hz.le (v 0) (v 0) (fun _ => le_rfl)
        (fun _ => le_rfl) (fun _ => zero_le_one)
      simp only [vs]
      exact ⟨fun _ => le_rfl, fun t => (H t).1, fun t => (H t).2.2⟩
    | succ n ih =>
      have pos : ∀ t, 0 ≤ v (n + 1) t := fun t => (ih.1 t).trans (ih.2.1 t)
      have H := stepZ_mono hO hh hP hs hr hp hz.le (v n) (v (n + 1)) ih.1 ih.2.1 ih.2.2
      simp only [vs (n + 1)]
      refine ⟨pos, fun t => ?_, fun t => (H t).2.2⟩
      exact (congrFun (vs n) t).trans_le (H t).2.1
  have le1 : ∀ n t, v n t ≤ 1 := fun n t => ((inc n).2.1 t).trans ((inc n).2.2 t)
  refine nuZero_tendsto hP s r p v _ 1 zero_le_one (fun n t => ?_) (fun t => ?_)
  · rw [abs_of_nonneg ((inc n).1 t)]
    exact le1 n t
  · rw [qz, ite_eq_right hz.ne']
    refine tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => (inc n).2.1 t) ⟨1, ?_⟩
    rintro x ⟨n, rfl⟩
    exact le1 n t

lemma exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]
    exact this hb ha (le_of_not_ge hab)
  have split : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
    rw [← Real.exp_add]
    ring_nf
  have l1 := Real.add_one_le_exp (-(b - a))
  have l2 : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have l3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have l4 := (Real.exp_pos (-a)).le
  rw [abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 hab), split,
    abs_of_nonneg (by nlinarith)]
  nlinarith

end LinkLimit
end StageB
end ArwLongrange
