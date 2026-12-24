/-
The entries of the matrix of mean offspring are nonnegative, and a state with empty frontier has
only children with empty frontier.
-/
import HighDimSeeded.TailPieces

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

lemma sOf_mem_Icc {lam : ℝ} (hlam : 0 < lam) : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
  unfold sOf
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith

lemma ev_bitWeight_nonneg (x : MvPolynomial (Fin 3) ℝ) (b : Bool) (r p τ : ℝ)
    (h0 : 0 ≤ ev x r p τ) (h1 : ev x r p τ ≤ 1) : 0 ≤ ev (bitWeight x b) r p τ := by
  unfold bitWeight ev
  unfold ev at h0 h1
  split_ifs
  · exact h0
  · rw [map_sub, map_one]
    exact sub_nonneg.2 h1

lemma ev_stepWeight_nonneg {h d : ℕ} (hd : 2 ^ (h + 1) ≤ d) (l : ℕ) (e : Step h) (r p : ℝ) :
    0 ≤ ev (stepWeight l e) r p (tauOf d) := by
  have hd0 : 0 < d := lt_of_lt_of_le (Nat.two_pow_pos _) hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hτ : 0 ≤ tauOf d := by unfold tauOf; positivity
  unfold stepWeight ev
  split_ifs with h1 h2
  · simpa using hτ
  · have hl : l ≤ d := by
      have := e.1.isLt
      omega
    have hl' : (l : ℝ) ≤ d := by exact_mod_cast hl
    have h3 : (2 * (l : ℝ)) * tauOf d ≤ 1 := by
      unfold tauOf
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    simpa using h3
  · simp

lemma ev_drawWeight_nonneg {h d : ℕ} (hd : 2 ^ (h + 1) ≤ d) {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (l : ℕ) (c : Draw h) :
    0 ≤ ev (drawWeight lam l c) r 1 (tauOf d) := by
  have hs := sOf_mem_Icc hlam
  have h1 := ev_stepWeight_nonneg hd l c.1 r 1
  have h2 := ev_bitWeight_nonneg (MvPolynomial.C (sOf lam)) c.2.1 r 1 (tauOf d)
    (by simpa [ev] using hs.1) (by simpa [ev] using hs.2)
  have h3 := ev_bitWeight_nonneg (MvPolynomial.X 0) c.2.2.1 r 1 (tauOf d)
    (by simpa [ev] using hr.1) (by simpa [ev] using hr.2)
  have h4 := fun b => ev_bitWeight_nonneg (MvPolynomial.X 1) b r 1 (tauOf d)
    (by simp [ev]) (by simp [ev])
  have h5 := h4 c.2.2.2.1
  have h6 := h4 c.2.2.2.2
  unfold drawWeight
  unfold ev at h1 h2 h3 h5 h6 ⊢
  simp only [map_mul]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h5) h6

lemma ev_explore_nonneg {h : ℕ} {lam r p τ : ℝ}
    (hw : ∀ (l : ℕ) (c : Draw h), 0 ≤ ev (drawWeight lam l c) r p τ)
    (Φ : Forest h → MvPolynomial (Fin 3) ℝ) (hΦ : ∀ F, 0 ≤ ev (Φ F) r p τ) :
    ∀ (ks : List ℕ) (F : Forest h), 0 ≤ ev (explore lam Φ ks F) r p τ := by
  intro ks
  induction ks with
  | nil => intro F; simpa only [explore] using hΦ F
  | cons k ks ih =>
    intro F
    rw [explore]
    split_ifs
    · unfold ev
      rw [map_sum]
      refine Finset.sum_nonneg fun c _ => ?_
      rw [map_mul]
      exact mul_nonneg (hw _ c) (ih _)
    · exact ih F

lemma explore_of_not_pending {h : ℕ} (lam : ℝ) (Φ : Forest h → MvPolynomial (Fin 3) ℝ)
    (F : Forest h) :
    ∀ ks : List ℕ, (∀ k ∈ ks, pending F k = false) → explore lam Φ ks F = Φ F := by
  intro ks
  induction ks with
  | nil => intro _; rw [explore]
  | cons k ks ih =>
    intro hk
    rw [explore, ite_eq_right (by rw [hk k List.mem_cons_self]; exact Bool.false_ne_true)]
    exact ih fun j hj => hk j (List.mem_cons_of_mem _ hj)

lemma gen_eq_iff_two_pow (k n : ℕ) : gen k = n ↔ 2 ^ n ≤ k + 1 ∧ k + 1 < 2 ^ (n + 1) := by
  unfold gen
  exact Nat.log2_eq_iff (Nat.succ_ne_zero k)

lemma kid_false_of_width_eq_zero {h : ℕ} {t : State h} (ht : stateWidth t = 0)
    (k : Fin (2 ^ h - 1)) (hk : gen k.val = h - 1) (n : Node h) (hn : t.1 k = some n) (c : ℕ) :
    n.kid c = false := by
  have h0 : ∀ j ∈ (Finset.univ : Finset (Fin (2 ^ h - 1))),
      0 ≤ (if gen j.val = h - 1 then
        (t.1 j).elim 0 (fun n => ((n.kid 0).toNat : ℝ) + (n.kid 1).toNat) else 0) := by
    intro j _
    split_ifs
    · cases t.1 j with
      | none => simp
      | some m => simp only [Option.elim_some]; positivity
    · exact le_rfl
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg h0).1 ht k (Finset.mem_univ _)
  rw [ite_eq_left hk, hn, Option.elim_some] at h1
  have key : n.kid 0 = false ∧ n.kid 1 = false := by
    revert h1
    cases n.kid 0 <;> cases n.kid 1 <;> norm_num
  have hkid : n.kid c = n.kid (if c = 0 then 0 else 1) := by
    unfold Node.kid
    by_cases hc : c = 0 <;> simp [hc]
  rw [hkid]
  split_ifs
  exacts [key.1, key.2]

/-- With no vertex left to branch in the last generation, no frontier vertex is pending. -/
lemma pending_frontier_false {h : ℕ} (hh : 0 < h) {t : State h} (ht : stateWidth t = 0) :
    ∀ k ∈ List.range' (2 ^ h - 1) (2 ^ h), pending (ofState t.1) k = false := by
  have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpos : 0 < 2 ^ (h - 1) := Nat.two_pow_pos _
  intro k hk
  rw [List.mem_range'_1] at hk
  have h1 : parent k < 2 ^ h - 1 := by unfold parent; omega
  have h2 : gen (parent k) = h - 1 := by
    rw [gen_eq_iff_two_pow, show h - 1 + 1 = h by omega]
    unfold parent
    omega
  unfold pending ofState
  rw [dite_eq_left h1]
  cases hn : t.1 ⟨parent k, h1⟩ with
  | none => rfl
  | some n =>
    rw [Option.elim_some]
    exact kid_false_of_width_eq_zero ht ⟨parent k, h1⟩ h2 n hn _

theorem PerronZeroStmt_holds : PerronZeroStmt := by
  intro lam hlam h hh
  have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpos : 0 < 2 ^ (h - 1) := Nat.two_pow_pos _
  refine ⟨fun d hd r hr t t' => ?_, fun r τ t t' ht ht' => ?_⟩
  · refine ev_explore_nonneg (fun l c => ev_drawWeight_nonneg hd hlam hr l c) _ (fun F => ?_) _ _
    unfold ev
    rw [map_sum]
    refine Finset.sum_nonneg fun w _ => ?_
    split_ifs <;> simp
  · have hpend := pending_frontier_false (by omega) ht
    have hΦ : ∀ w : Fin 2, canon (ofState t.1) (subIx w.val) ≠ t'.1 := by
      intro w hw
      refine ht' ?_
      unfold stateWidth
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with hk
      · have h1 : ¬ subIx w.val k.val < 2 ^ h - 1 := by
          have h2 := (gen_eq_iff_two_pow _ _).1 hk
          have h3 : 1 * 2 ^ (h - 1) ≤ (w.val + 1) * 2 ^ (h - 1) :=
            Nat.mul_le_mul_right _ (Nat.succ_pos _)
          unfold subIx
          rw [hk]
          omega
        have h4 : t'.1 k = none := by
          rw [← hw]
          unfold canon ofState
          rw [dite_eq_right h1, Option.map_none]
        rw [h4, Option.elim_none]
      · rfl
    show ev (stateMat lam h t t') r 1 τ = 0
    unfold stateMat
    rw [explore_of_not_pending lam _ _ _ hpend]
    unfold ev
    rw [map_sum]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [ite_eq_right (fun c => hΦ w c.2), map_zero]

lemma stateWidth_nonneg {h : ℕ} (t : State h) : 0 ≤ stateWidth t := by
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · cases t.1 k with
    | none => simp
    | some n => simp only [Option.elim_some]; positivity
  · exact le_rfl

/-- A nonzero width is at least one. -/
lemma one_le_stateWidth {h : ℕ} (t : State h) (ht : stateWidth t ≠ 0) : 1 ≤ stateWidth t := by
  obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => ?_) hk)
  · revert hne
    split_ifs
    · cases t.1 k with
      | none => simp
      | some n =>
        simp only [Option.elim_some]
        cases n.kid 0 <;> cases n.kid 1 <;> norm_num
    · simp
  · split_ifs
    · cases t.1 j with
      | none => simp
      | some n => simp only [Option.elim_some]; positivity
    · exact le_rfl

/-- The weights of the initial states are nonnegative. -/
lemma initAt_seed_nonneg {lam r : ℝ} {h d : ℕ} (hlam : 0 < lam) (hd : 2 ^ (h + 1) ≤ d)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (seed : Bool) (t : State h) :
    0 ≤ initAt lam h seed r 1 (tauOf d) t := by
  have hs := sOf_mem_Icc hlam
  have h2 := fun b => ev_bitWeight_nonneg (MvPolynomial.C (sOf lam)) b r 1 (tauOf d)
    (by simpa [ev] using hs.1) (by simpa [ev] using hs.2)
  have h3 := fun b => ev_bitWeight_nonneg (MvPolynomial.X 0) b r 1 (tauOf d)
    (by simpa [ev] using hr.1) (by simpa [ev] using hr.2)
  have h4 := fun b => ev_bitWeight_nonneg (MvPolynomial.X 1) b r 1 (tauOf d)
    (by simp [ev]) (by simp [ev])
  unfold initAt stateInit ev
  rw [map_sum]
  refine Finset.sum_nonneg fun c _ => ?_
  simp only [map_mul]
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h2 _) (h3 _)) (h4 _)) (h4 _)) ?_
  refine ev_explore_nonneg (fun l c => ev_drawWeight_nonneg hd hlam hr l c) _ (fun F => ?_) _ _
  unfold ev
  split_ifs <;> simp

end ArwHighDim.Seeded
