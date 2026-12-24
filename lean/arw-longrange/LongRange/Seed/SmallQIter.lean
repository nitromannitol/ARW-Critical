/-
The iteration behind `SmallQStep`: after `n` steps `q` is at most `1 - (1 - y_n) ^ W(t)` up to the
errors of the steps, and at `r = s`, `p = 1` the numbers `y_n` follow the critical recursion
`y - s u y ^ 2`.

Text: line 150.
-/
import LongRange.Seed.SmallQFresh
import LongRange.Tree.RankExact

open Filter
open scoped Topology

namespace ArwLongrange
namespace StageB
namespace SmallQ

open TorusLimit OrderAux

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {P : G → ℝ} {δ s r p : ℝ}

/-- A state with no pending visit has `q = 0`: its value passes to the children. -/
lemma smallQ_of_empty (hh : 1 ≤ h) (hP : IsStepLaw P δ) (H : Small s r p) {q : TState G h → ℝ}
    (hq : ∀ t, q t ∈ Set.Icc (0 : ℝ) 1)
    (eq : ∀ t : TState G h, frontier t = 0 → q t
      ≤ visits P s r p (List.range' (2 ^ h) (2 ^ h)) (fun T => kidSum q T - pairKid q T) t.tree)
    (t : TState G h) (ht : frontier t = 0) : q t ≤ 0 := by
  have absent : ∀ t : TState G h, frontier t = 0 →
      ∀ m ∈ List.range' (2 ^ h) (2 ^ h), ¬ Present t.tree m := fun t ht m hm hpm => by
    have h0 : (∑ m ∈ Finset.Ico (2 ^ h) (2 ^ (h + 1)), if Present t.tree m then 1 else 0) = 0 :=
      (RankMean.count_level t.tree h hh).trans ht
    rw [List.mem_range'_1, ← mul_two, ← pow_succ] at hm
    have := Finset.sum_eq_zero_iff.1 h0 m (Finset.mem_Ico.2 hm)
    rw [ite_eq_left hpm] at this
    exact one_ne_zero this
  have child : ∀ t : TState G h, frontier t = 0 → ∀ j : Fin 2,
      (j : ℕ) < ((t.tree 1).kids : ℕ) → frontier (childState h t.tree j) = 0 := fun t ht j hj => by
    have h0 : (∑ j : Fin 2, if (j : ℕ) < ((t.tree 1).kids : ℕ)
        then frontier (childState h t.tree j) else 0) = 0 := by
      rw [← RankMean.level_children t.tree h hh]
      refine Finset.sum_eq_zero fun m hm => ite_eq_right (absent t ht m ?_)
      rw [Finset.mem_Ico, pow_succ] at hm
      rw [List.mem_range'_1]
      omega
    have := Finset.sum_eq_zero_iff.1 h0 j (Finset.mem_univ _)
    rwa [ite_eq_left hj] at this
  have it : ∀ k, ∀ t : TState G h, frontier t = 0 →
      q t ≤ (RankExact.freshOp P s r p)^[k] (fun _ => (1 : ℝ)) t := by
    intro k
    induction k with
    | zero => exact fun t _ => (hq t).2
    | succ k ih =>
      intro t ht
      refine (eq t ht).trans ?_
      rw [Function.iterate_succ_apply', (visits_absent _ _ _ (absent t ht)).1]
      unfold RankExact.freshOp
      rw [(visits_absent _ _ _ (absent t ht)).2]
      refine le_trans (sub_le_self _ ?_) (Finset.sum_le_sum fun j _ => ?_)
      · unfold pairKid
        split_ifs
        · exact mul_nonneg (hq _).1 (hq _).1
        · exact le_rfl
      · split_ifs with hj
        · exact ih _ (child t ht j hj)
        · exact le_rfl
  have := it h t ht
  rw [RankExact.freshOp_pow hP H hh (fun _ => (1 : ℝ)) 1 (by simp)] at this
  simpa [Wfun, ht] using this

/-- The bound after `n` steps. -/
lemma smallq_bound (hh : 1 ≤ h) (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) {q : TState G h → ℝ}
    (hq : ∀ t, q t ∈ Set.Icc (0 : ℝ) 1) {a : ℝ} (ha : 0 ≤ a)
    (step : ∀ t : TState G h, q t ≤ a
      + visits P s r p (List.range' (2 ^ h) (2 ^ h)) (fun T => kidSum q T - pairKid q T) t.tree)
    (eq0 : ∀ t : TState G h, frontier t = 0 → q t
      ≤ visits P s r p (List.range' (2 ^ h) (2 ^ h)) (fun T => kidSum q T - pairKid q T) t.tree)
    (n : ℕ) : (yStep s r p)^[n] 1 ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ t : TState G h,
      q t ≤ surv ((yStep s r p)^[n] 1) t
        + (2 ^ n - 1) * (a + 2 ^ h * 2 ^ (h + 1) * δ * (2 * 4320 ^ (2 ^ h))) := by
  have H : Small s r p := by
    refine ⟨hs, ?_, ?_⟩ <;> rw [Real.norm_eq_abs, abs_le]
    · exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hδ : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
  set E : ℝ := 2 ^ h * 2 ^ (h + 1) * δ * (2 * 4320 ^ (2 ^ h)) with hE
  have hE0 : 0 ≤ E := by positivity
  induction n with
  | zero =>
    refine ⟨⟨zero_le_one, le_rfl⟩, fun t => ?_⟩
    simp only [Function.iterate_zero_apply, pow_zero, sub_self, zero_mul, add_zero, surv]
    by_cases ht : frontier t = 0
    · rw [ht, pow_zero, sub_self]
      exact smallQ_of_empty hh hP H hq eq0 t ht
    · rw [zero_pow ht, sub_zero]
      exact (hq t).2
  | succ n ih =>
    obtain ⟨hy, ih⟩ := ih
    set y := (yStep s r p)^[n] 1 with hyd
    set e : ℝ := (2 ^ n - 1) * (a + E) with he
    have he0 : 0 ≤ e :=
      mul_nonneg (sub_nonneg.2 (one_le_pow₀ one_le_two)) (add_nonneg ha hE0)
    rw [Function.iterate_succ_apply', ← hyd]
    refine ⟨yStep_mem hs hr hp hy, fun t => ?_⟩
    set g : TState G h → ℝ := surv y with hg
    have gm : ∀ t, g t ∈ Set.Icc (0 : ℝ) 1 := surv_mem hy
    have bounds : ∀ f : TState G h → ℝ, (∀ t, f t ∈ Set.Icc (0 : ℝ) 1) → ∀ T : ℕ → TCell G,
        ‖kidSum f T - pairKid f T‖ ≤ 1 := fun f hf T => by
      have K := kids_order (fun t => (hf t).1) (fun t => le_rfl) (fun t => (hf t).2) T
      rw [Real.norm_of_nonneg K.2.2.1]
      exact K.2.2.2.2
    have point : ∀ T : ℕ → TCell G, kidSum q T - pairKid q T
        ≤ kidSum g T - pairKid g T + 2 * e := fun T => by
      have c : ∀ u, q u ≤ g u + e := ih
      have two : ∀ u v, q u + q v - q u * q v ≤ g u + g v - g u * g v + 2 * e := fun u v => by
        have h1 : (1 - g v) * (q u - g u) ≤ e := by
          refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 (c u))
            (sub_nonneg.2 (gm v).2)).trans ?_
          exact mul_le_of_le_one_left he0 (by linarith [(gm v).1])
        have h2 : (1 - q u) * (q v - g v) ≤ e := by
          refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 (c v))
            (sub_nonneg.2 (hq u).2)).trans ?_
          exact mul_le_of_le_one_left he0 (by linarith [(hq u).1])
        linear_combination h1 + h2
      have c0 := c (childState h T 0)
      have t2 := two (childState h T 0) (childState h T 1)
      unfold kidSum pairKid
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
      generalize (T 1).kids = k
      fin_cases k <;> norm_num
      · exact he0
      · linarith
      · linarith
    have mono := visits_mono hP hs hr hp (List.range' (2 ^ h) (2 ^ h))
      (g := fun T => kidSum q T - pairKid q T)
      (g' := fun T => (kidSum g T - pairKid g T) - -(2 * e)) (B := 1 + 2 * e)
      (fun T => (bounds q hq T).trans (by linarith))
      (fun T => by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg, Real.norm_of_nonneg (by linarith : 0 ≤ 2 * e)]
        exact add_le_add (bounds g gm T) le_rfl)
      (fun T => by rw [sub_neg_eq_add]; exact point T) t.tree
    rw [visits_sub hP hs hr hp _ (B := 1 + 2 * e)
      (fun T => (bounds g gm T).trans (by linarith))
      (fun _ => by rw [norm_neg, Real.norm_of_nonneg (by linarith : 0 ≤ 2 * e)]; linarith),
      visits_const hP] at mono
    have near := visits_sub_fresh hP H (2 ^ (h + 1)) (List.range' (2 ^ h) (2 ^ h))
      (fun m hm => by rw [List.mem_range'_1] at hm; rw [pow_succ]; omega)
      (bounds g gm) t.tree
    rw [List.length_range', mul_one, hg, surv_step hP H hh hy, ← hg] at near
    push_cast at near
    have near' := (abs_sub_le_iff.1 near).1
    have := step t
    have e2 : ((2 : ℝ) ^ (n + 1) - 1) * (a + E) = 2 * e + (a + E) := by rw [he, pow_succ]; ring
    rw [e2]
    linarith

/-- The critical recursion is at most `1 / (1 + s u n)`. -/
lemma crit_le (hs : s ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (yStep s s 1)^[n] 1 ≤ 1 / (1 + s * (1 - s) * n) := by
  set c := s * (1 - s) with hc
  have hc0 : 0 ≤ c := mul_nonneg hs.1 (sub_nonneg.2 hs.2)
  have hc2 : c ≤ 1 / 4 := by rw [hc]; nlinarith [sq_nonneg (s - 1 / 2)]
  have f : ∀ y, yStep s s 1 y = y - c * y ^ 2 := fun y => by rw [yStep, hc]; ring
  have mem : ∀ n, (yStep s s 1)^[n] (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun n => by
    induction n with
    | zero => exact ⟨zero_le_one, le_rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact yStep_mem hs hs ⟨zero_le_one, le_rfl⟩ ih
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : 0 < 1 + c * n := by positivity
    set v := 1 / (1 + c * n) with hv
    have hv0 : 0 ≤ v := by positivity
    have hv1 : v ≤ 1 := (div_le_one hd).2 (le_add_of_nonneg_right (by positivity))
    have e : 1 / (1 + c * ((n + 1 : ℕ) : ℝ)) = v / (1 + c * v) := by
      rw [hv]
      push_cast
      field_simp
      ring
    rw [Function.iterate_succ_apply', f, e, le_div_iff₀ (by positivity)]
    set y := (yStep s s 1)^[n] (1 : ℝ)
    have hy := mem n
    have mono : y - c * y ^ 2 ≤ v - c * v ^ 2 := by
      have h1 : c * (v + y) ≤ 1 := by
        refine (mul_le_mul hc2 (add_le_add hv1 hy.2) (add_nonneg hv0 hy.1)
          (by norm_num)).trans (by norm_num)
      nlinarith [mul_nonneg (sub_nonneg.2 ih) (sub_nonneg.2 h1)]
    refine (mul_le_mul_of_nonneg_right mono (by positivity)).trans ?_
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg c) hv0) (sq_nonneg v)]

end SmallQ
end StageB
end ArwLongrange
