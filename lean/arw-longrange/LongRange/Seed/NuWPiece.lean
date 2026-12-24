/-
`ν₀ W → u`: the visits of the next levels are compared with visits which do not look back. For
these the root, which reads `0`, has `u p` children in the mean, and each of them `p (u + r)`
descendants at every further level.

Text: line 156.
-/
import LongRange.StageBSeedParts
import LongRange.Tree.RankMeanPiece

open Filter
open scoped Topology

namespace ArwLongrange
namespace StageB

open RankMean

variable {G : Type} [AddCommGroup G] [DecidableEq G] {P : G → ℝ} {δ s r p : ℝ}

/-- The mean number of pending visits below a root with `k` children, without looking back. -/
private lemma fresh_kids (hP : IsStepLaw P δ) (H : Small s r p) (n : ℕ) (b : Bool) (k : Fin 3) :
    freshVisits P s r p (List.range' 2 (2 ^ (n + 1) - 2))
        (fun T => Wfun (𝕜 := ℝ) (h := n + 1) fun i => T i) (rootState (G := G) b k)
      = ((k : ℕ) : ℝ) * (p * (1 - s + r)) ^ n := by
  have _ := ‹DecidableEq G›
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : frontier (h := 1) (fun i => rootState (G := G) b k i) = k := by
      rw [frontier, show Finset.Ico (2 ^ (1 - 1)) (2 ^ 1) = {1} from rfl, Finset.sum_singleton,
        ite_eq_left (present_one _)]
      simp [TState.tree, rootState]
    rw [pow_zero, mul_one]
    exact congrArg (Nat.cast : ℕ → ℝ) h1
  set a : Fin 2 → (ℕ → TCell G) → ℝ := fun j T => if (j : ℕ) < ((T 1).kids : ℕ) then 1 else 0
  have e : (fun T : ℕ → TCell G => Wfun (𝕜 := ℝ) (h := n + 1) fun i => T i)
      = fun T => ∑ j : Fin 2, a j T * Wfun (childState n T j) := by
    funext T
    have h1 : frontier (h := n + 1) (fun i => T i)
        = ∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then frontier (childState n T j) else 0 := by
      rw [← level_children T n hn, frontier, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := (Finset.mem_Ico.1 hm).2
      have htree : ∀ i ≤ m, TState.tree (h := n + 1) (fun i => T i) i = T i := fun i hi => by
        rw [TState.tree, dite_eq_left (hi.trans_lt hm')]
      have := present_congr (t := TState.tree (h := n + 1) fun i => T i) (t' := T) (n := m)
        fun i hi => htree i hi.le
      simp only [this, htree m le_rfl]
    simp only [a, Wfun, h1, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, ite_mul, one_mul, zero_mul]
  have hB : ∀ (j : Fin 2) (T : ℕ → TCell G),
      ‖a j T * Wfun (𝕜 := ℝ) (childState n T j)‖ ≤ (2 : ℝ) ^ (n + 1) := by
    intro j T
    simp only [a, ite_mul, one_mul, zero_mul]
    split_ifs
    · exact norm_Wfun _
    · simp
  have h1 : ∀ j : Fin 2, freshVisits P s r p (List.range' 2 (2 ^ (n + 1) - 2))
      (fun T => a j T * Wfun (childState n T j)) (rootState b k)
        = if (j : ℕ) < (k : ℕ) then (p * (1 - s + r)) ^ n else 0 := by
    intro j
    rw [freshVisits_mul]
    · have : a j (rootState b k) = if (j : ℕ) < (k : ℕ) then 1 else 0 := by simp [a, rootState]
      simp only [this, ite_mul, one_mul, zero_mul]
      split_ifs with hj
      · rw [fresh_child hP hn Wfun j b k hj, fresh_frontier hP H hn]
        rfl
      · rfl
    · intro m hm t c
      have : (1 : ℕ) ≠ m := by have := (List.mem_range'_1.1 hm).1; omega
      simp only [a, Function.update_of_ne this]
  rw [e, freshVisits_sum hP H _ _ hB]
  simp only [h1, Fin.sum_univ_two]
  fin_cases k <;> simp [two_mul]

/-- `ν₀ W` differs from its value without looking back by at most a multiple of `δ`. -/
private lemma nuZero_near (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ s r p : ℝ), IsStepLaw P δ →
      Small s r p →
      |nuZero (h := n + 1) P s r p (Wfun (G := G) (h := n + 1))
        - (p * (1 - s + r)) ^ n * (p * (1 - s))| ≤ C * δ := by
  set l := List.range' 2 (2 ^ (n + 1) - 2) with hl
  set N : ℕ := 2 ^ (n + 1) with hN
  set B : ℝ := 2 ^ (n + 1 + 1) with hB
  refine ⟨864 * (l.length * N * (2 * (4320 ^ l.length * B))), by positivity,
    fun G _ _ P δ s r p hP H => ?_⟩
  set V : Bool → Fin 3 → ℝ := fun b k => visits P s r p l
    (fun T => Wfun (𝕜 := ℝ) (h := n + 1) fun i => T i) (rootState (G := G) b k) with hV
  set F : Bool → Fin 3 → ℝ := fun _ k => ((k : ℕ) : ℝ) * (p * (1 - s + r)) ^ n with hF
  have hVF : ∀ b k, ‖V b k - F b k‖ ≤ l.length * N * δ * (2 * (4320 ^ l.length * B)) := by
    intro b k
    have h1 := visits_sub_fresh hP H N l (fun m hm => by
        rw [hl, List.mem_range'_1] at hm
        omega) (g := fun T => Wfun (𝕜 := ℝ) (h := n + 1) fun i => T i) (B := B)
      (fun _ => norm_Wfun _) (rootState (G := G) b k)
    rwa [hl, fresh_kids hP H n b k, ← hl] at h1
  have hmean : emitSum s p false F = (p * (1 - s + r)) ^ n * (p * (1 - s)) := by
    have h0 := rootAvg_kids (𝕜 := ℝ) s 0 p
    simp only [rootAvg, oldSum, zero_mul, zero_add, sub_zero, one_mul, add_zero,
      RCLike.ofReal_real_eq_id, id_eq] at h0
    rw [← h0]
    simp only [emitSum, hF, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
  have hsub : nuZero (h := n + 1) P s r p (Wfun (G := G) (h := n + 1))
      - (p * (1 - s + r)) ^ n * (p * (1 - s)) = emitSum s p false (fun b k => V b k - F b k) := by
    rw [← hmean]
    simp only [emitSum, mul_sub, Finset.sum_sub_distrib]
    rfl
  rw [hsub, ← Real.norm_eq_abs]
  refine (norm_emitSum H.1 H.2.2 false hVF).trans_eq ?_
  ring

theorem NuWPiece_holds : NuWPiece := by
  intro _ _ h hh lam hlam η hη
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  obtain ⟨C, hC, hnear⟩ := nuZero_near n
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by unfold sOf; positivity, by
      unfold sOf
      exact (div_le_one (by positivity)).2 (by linarith)⟩
  -- the value without looking back is continuous and equals `u` at `(s, 1)`
  set f : ℝ × ℝ → ℝ := fun x => (x.2 * (1 - sOf lam + x.1)) ^ n * (x.2 * (1 - sOf lam)) with hf
  have hf1 : f (sOf lam, 1) = uOf lam := by
    simp only [hf, uOf, one_mul, sub_add_cancel, one_pow]
  obtain ⟨ρ, hρ, hcont⟩ := Metric.continuousAt_iff.1
    (by rw [hf]; fun_prop : ContinuousAt f (sOf lam, 1)) (η / 2) (half_pos hη)
  refine ⟨η / 2 / (C + 1), min (ρ / 2) 1, by positivity, lt_min (half_pos hρ) one_pos,
    fun G _ _ P δ hP hδ r p hr hp => ?_⟩
  have hρ1 : min (ρ / 2) 1 ≤ 1 := min_le_right _ _
  have hρ2 : min (ρ / 2) 1 ≤ ρ / 2 := min_le_left _ _
  have h0 : (0 : ℝ) ≤ min (ρ / 2) 1 := le_min (half_pos hρ).le zero_le_one
  have hp1 : |p - 1| ≤ min (ρ / 2) 1 :=
    abs_sub_le_iff.2 ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have H : Small (sOf lam) r p := by
    refine ⟨hs, ?_, ?_⟩
    · have := abs_le.1 (hr.trans hρ1)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hfar : |f (r, p) - uOf lam| < η / 2 := by
    rw [← hf1, ← Real.dist_eq]
    refine hcont ?_
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨by linarith, by linarith⟩
  have hδ' : C * δ ≤ η / 2 := by
    have hδ0 : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
    rw [le_div_iff₀ (by positivity)] at hδ
    linarith
  have h1 := hnear G P δ (sOf lam) r p hP H
  have h2 := abs_sub_le (nuZero (h := n + 1) P (sOf lam) r p (Wfun (G := G) (h := n + 1)))
    (f (r, p)) (uOf lam)
  simp only [hf] at h2 hfar
  linarith

end StageB
end ArwLongrange
