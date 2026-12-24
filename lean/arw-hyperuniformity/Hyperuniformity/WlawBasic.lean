/-
The weighted probability of ending in a given stable pattern: it is at most one, it is the indicator
of the pattern at a stable state, and it solves the one-step equation of the weighted chain.
-/
import Hyperuniformity.LabelledSteps

open MeasureTheory
open scoped ENNReal Classical
open ArwMonotonicity ArwStacks

namespace ArwLower

namespace Sys

variable (S : Sys) (r : ∀ i, S.A i → ℝ≥0∞)

/-- The weighted mean of `f` after one jump from `i`. -/
noncomputable def jumpSum (f : Conf S.V → ℝ≥0∞) (η : Conf S.V) (i : S.V) : ℝ≥0∞ :=
  ∑ a, S.net.p i a * r i a * f (Chain.moveTo η i (S.net.head i a))

lemma wstep_of_active (f : Conf S.V → ℝ≥0∞) (η : Conf S.V) (h : ∃ i, 0 < actives (η i)) :
    S.wstep r f η = ENNReal.ofReal (S.s h.choose) * f (attempt η h.choose)
      + ENNReal.ofReal (1 - S.s h.choose) * S.jumpSum r f η h.choose := by
  unfold wstep jumpSum
  rw [dite_eq_left h]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun a _ => ?_))
  cases S.net.head h.choose a <;> rfl

lemma wstep_of_stable (f : Conf S.V → ℝ≥0∞) (η : Conf S.V) (h : Stable η) :
    S.wstep r f η = f η :=
  dite_eq_right fun ⟨i, hi⟩ => by
    rw [h i] at hi
    exact lt_irrefl 0 hi

private lemma exists_active {η : Conf S.V} (h : ¬ Stable η) : ∃ i, 0 < actives (η i) := by
  obtain ⟨i, hi⟩ := not_forall.1 h
  exact ⟨i, Nat.pos_of_ne_zero hi⟩

lemma wstep_mono : Monotone (S.wstep r) := by
  intro f g hfg η
  by_cases h : Stable η
  · rw [S.wstep_of_stable r f η h, S.wstep_of_stable r g η h]
    exact hfg η
  rw [S.wstep_of_active r f η (S.exists_active h), S.wstep_of_active r g η (S.exists_active h)]
  unfold jumpSum
  gcongr
  · exact hfg _
  · exact hfg _

lemma iterate_wstep_of_stable (f : Conf S.V → ℝ≥0∞) (η : Conf S.V) (h : Stable η) (n : ℕ) :
    (S.wstep r)^[n] f η = f η := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', S.wstep_of_stable r _ η h, ih]

private lemma sum_p (i : S.V) : ∑ a, S.net.p i a = 1 := by
  rw [← tsum_fintype (L := .unconditional _)]
  exact (S.net.p i).tsum_coe

private lemma ofReal_s_add (i : S.V) :
    ENNReal.ofReal (S.s i) + ENNReal.ofReal (1 - S.s i) = 1 := by
  rw [← ENNReal.ofReal_add (S.s_pos i).le (sub_nonneg.2 (S.s_lt i).le), add_sub_cancel,
    ENNReal.ofReal_one]

private lemma wstep_le_one (hr : ∀ i a, r i a ≤ 1) (f : Conf S.V → ℝ≥0∞) (hf : ∀ ζ, f ζ ≤ 1)
    (η : Conf S.V) : S.wstep r f η ≤ 1 := by
  by_cases h : Stable η
  · rw [S.wstep_of_stable r f η h]
    exact hf η
  rw [S.wstep_of_active r f η (S.exists_active h)]
  set i := (S.exists_active h).choose
  have hJ : S.jumpSum r f η i ≤ 1 := by
    refine (Finset.sum_le_sum fun a _ => ?_).trans (S.sum_p i).le
    calc S.net.p i a * r i a * f (Chain.moveTo η i (S.net.head i a))
        ≤ S.net.p i a * 1 * 1 := by
          gcongr
          · exact hr i a
          · exact hf _
      _ = S.net.p i a := by rw [mul_one, mul_one]
  calc ENNReal.ofReal (S.s i) * f (attempt η i)
        + ENNReal.ofReal (1 - S.s i) * S.jumpSum r f η i
      ≤ ENNReal.ofReal (S.s i) * 1 + ENNReal.ofReal (1 - S.s i) * 1 := by
        gcongr
        exact hf _
    _ = 1 := by rw [mul_one, mul_one, S.ofReal_s_add]

private lemma wstep_iSup (f : ℕ → Conf S.V → ℝ≥0∞) (hf : Monotone f) (η : Conf S.V) :
    S.wstep r (fun ζ => ⨆ n, f n ζ) η = ⨆ n, S.wstep r (f n) η := by
  by_cases h : Stable η
  · simp only [S.wstep_of_stable r _ η h]
  simp only [S.wstep_of_active r _ η (S.exists_active h), jumpSum]
  set i := (S.exists_active h).choose
  have hm : ∀ (c : ℝ≥0∞) (ζ : Conf S.V), Monotone fun n => c * f n ζ := fun c ζ a b hab =>
    mul_le_mul_right (hf hab ζ) c
  simp only [ENNReal.mul_iSup]
  rw [ENNReal.finsetSum_iSup_of_monotone fun a => hm _ _, ENNReal.mul_iSup]
  refine ENNReal.iSup_add_iSup_of_monotone (hm _ _) fun a b hab => ?_
  exact mul_le_mul_right (Finset.sum_le_sum fun c _ => hm _ _ hab) _

end Sys

open Sys

theorem pieceL1_holds : PieceL1 := by
  intro S r hr η y
  set g : Conf S.V → ℝ≥0∞ := fun ζ => if Stable ζ ∧ pattern ζ = y then 1 else 0 with hg
  have hw : ∀ ζ, S.wlaw r ζ y = ⨆ n, (S.wstep r)^[n] g ζ := fun _ => rfl
  have hstart : g ≤ S.wstep r g := by
    intro ζ
    by_cases h : Stable ζ
    · rw [S.wstep_of_stable r g ζ h]
    have : g ζ = 0 := ite_eq_right fun hc => h hc.1
    rw [this]
    exact zero_le
  have hmono : Monotone fun n => (S.wstep r)^[n] g :=
    Monotone.monotone_iterate_of_le_map (S.wstep_mono r) hstart
  have hle : ∀ n ζ, (S.wstep r)^[n] g ζ ≤ 1 := by
    intro n
    induction n with
    | zero =>
      intro ζ
      change g ζ ≤ 1
      simp only [hg]
      split_ifs <;> simp
    | succ n ih =>
      intro ζ
      rw [Function.iterate_succ_apply']
      exact S.wstep_le_one r hr _ ih ζ
  have hone : ∀ ζ, S.wlaw r ζ y ≤ 1 := fun ζ => iSup_le fun n => hle n ζ
  have hfix : ∀ ζ, S.wlaw r ζ y = S.wstep r (fun ξ => S.wlaw r ξ y) ζ := by
    intro ζ
    have h1 : S.wstep r (fun ξ => S.wlaw r ξ y) ζ = ⨆ n, (S.wstep r)^[n + 1] g ζ := by
      simp only [Function.iterate_succ_apply', hw]
      exact S.wstep_iSup r _ hmono ζ
    rw [h1, hw]
    exact (Monotone.iSup_nat_add (f := fun n => (S.wstep r)^[n] g ζ)
      (fun a b hab => hmono hab ζ) 1).symm
  refine ⟨hone η, fun h => ?_, fun h => ?_⟩
  · simp only [hw, S.iterate_wstep_of_stable r g η h, iSup_const]
    simp [hg, h]
  have key := hfix η
  rw [S.wstep_of_active r _ η h] at key
  change S.wlaw r η y = if actives (η h.choose) = 1 then
    ENNReal.ofReal (S.s h.choose) * S.wlaw r (attempt η h.choose) y
      + ENNReal.ofReal (1 - S.s h.choose) *
        S.jumpSum r (fun ξ => S.wlaw r ξ y) η h.choose
    else S.jumpSum r (fun ξ => S.wlaw r ξ y) η h.choose
  split_ifs with h1
  · exact key
  have hi := h.choose_spec
  generalize h.choose = i at key hi h1 ⊢
  have hs : attempt η i = η := by
    obtain ⟨k, hk⟩ : ∃ k, η i = some k := by
      cases hc : η i with
      | none => simp [hc, actives] at hi
      | some k => exact ⟨k, rfl⟩
    have : sleepTry (some k) = some k := by
      match k, (show k ≠ 1 by simpa [hk, actives] using h1) with
      | 0, _ => rfl
      | n + 2, _ => rfl
    rw [attempt, hk, this, ← hk, Function.update_eq_self]
  rw [hs] at key
  set x := S.wlaw r η y with hx
  set J := S.jumpSum r (fun ξ => S.wlaw r ξ y) η i
  have hxtop : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hone η)
  have hsplit : x = ENNReal.ofReal (S.s i) * x + ENNReal.ofReal (1 - S.s i) * x := by
    rw [← add_mul, S.ofReal_s_add, one_mul]
  have h2 : ENNReal.ofReal (1 - S.s i) * x = ENNReal.ofReal (1 - S.s i) * J :=
    (ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hxtop)).1
      (hsplit.symm.trans key)
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 (sub_pos.2 (S.s_lt i))).ne'
    ENNReal.ofReal_ne_top).1 h2

end ArwLower
