-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
The average of a function along the killed walk (l. 947-961 of the text).
-/
import DirectedSandpile.Defs
import DirectedSandpile.NotBothDefs

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

theorem killed_average_le_nonneg (x : Site d) (ρ : ℝ) (k : ℕ) (y : Site d) :
    0 ≤ killed d x ρ k y := by
  induction k generalizing y with
  | zero => simp only [killed]; split_ifs <;> norm_num
  | succ k ih =>
    simp only [killed]
    split_ifs
    · exact div_nonneg (add_nonneg (ih y)
        (Finset.sum_nonneg fun i _ => add_nonneg (ih _) (ih _))) (by positivity)
    · exact le_rfl

theorem killed_average_le_finite (x : Site d) (ρ : ℝ) (k : ℕ) :
    (Function.support (killed d x ρ k)).Finite := by
  induction k with
  | zero =>
    refine (Set.finite_singleton x).subset fun y hy => ?_
    by_contra h
    have h' : y ≠ x := h
    exact hy (by simp [killed, h'])
  | succ k ih =>
    refine (ih.union (Set.finite_iUnion fun i : Fin d =>
      (ih.preimage (f := fun y => y + unit i) (add_left_injective _).injOn).union
        (ih.preimage (f := fun y => y - unit i) sub_left_injective.injOn))).subset fun y hy => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_preimage, Function.mem_support, not_or,
      not_exists, not_not] at h
    apply hy
    have h1 : ∀ i : Fin d, killed d x ρ k (y + unit i) = 0 := fun i => (h.2 i).1
    have h2 : ∀ i : Fin d, killed d x ρ k (y - unit i) = 0 := fun i => (h.2 i).2
    simp [killed, nbr, h.1, h1, h2]

theorem killed_average_le_ball (x : Site d) (ρ : ℝ) (hρ : 0 ≤ ρ) (k : ℕ) (y : Site d)
    (h : killed d x ρ k y ≠ 0) : ‖toRd (y - x)‖ ≤ ρ := by
  cases k with
  | zero =>
    simp only [killed] at h
    split_ifs at h with hyx
    · have h0 : toRd (y - x) = 0 := by
        subst hyx; ext i; simp [toRd]
      rw [h0, norm_zero]; exact hρ
    · exact absurd rfl h
  | succ k =>
    simp only [killed] at h
    split_ifs at h with hb
    · exact hb
    · exact absurd rfl h

/-- Summability of a product with a shift of a finitely supported function. -/
theorem killed_average_le_summable_shift (f : Site d → ℝ) (hf : (Function.support f).Finite)
    (e : Site d) (g : Site d → ℝ) : Summable fun y => f (y + e) * g y := by
  refine summable_of_hasFiniteSupport ?_
  refine (hf.preimage (f := fun y => y + e) (add_left_injective _).injOn).subset fun y hy => ?_
  exact left_ne_zero_of_mul hy

theorem killed_average_le_summable (f : Site d → ℝ) (hf : (Function.support f).Finite)
    (g : Site d → ℝ) : Summable fun y => f y * g y := by
  simpa using killed_average_le_summable_shift f hf 0 g

/-- `f + nbr f` moves to the other factor. -/
theorem killed_average_le_adjoint (f : Site d → ℝ) (hf : (Function.support f).Finite)
    (g : Site d → ℝ) :
    Summable (fun y => (f y + nbr f y) * g y) ∧
      ∑' y, (f y + nbr f y) * g y = ∑' w, f w * (g w + nbr g w) := by
  have h0 := killed_average_le_summable f hf g
  have hp : ∀ i : Fin d, Summable fun y => f (y + unit i) * g y := fun i =>
    killed_average_le_summable_shift f hf (unit i) g
  have hm : ∀ i : Fin d, Summable fun y => f (y - unit i) * g y := fun i => by
    simpa only [sub_eq_add_neg] using killed_average_le_summable_shift f hf (-unit i) g
  have hpm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Summable fun y => f (y + unit i) * g y + f (y - unit i) * g y :=
    fun i _ => (hp i).add (hm i)
  have e : (fun y => (f y + nbr f y) * g y) =
      fun y => f y * g y + ∑ i : Fin d, (f (y + unit i) * g y + f (y - unit i) * g y) := by
    funext y
    simp only [nbr, add_mul, Finset.sum_mul]
  have e' : (fun w => f w * (g w + nbr g w)) =
      fun w => f w * g w + ∑ i : Fin d, (f w * g (w - unit i) + f w * g (w + unit i)) := by
    funext w
    simp only [nbr, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => add_comm _ _
  have q1 : ∀ i : Fin d, Summable fun w => f w * g (w - unit i) := fun i =>
    killed_average_le_summable f hf _
  have q2 : ∀ i : Fin d, Summable fun w => f w * g (w + unit i) := fun i =>
    killed_average_le_summable f hf _
  have r1 : ∀ i : Fin d, ∑' y, f (y + unit i) * g y = ∑' w, f w * g (w - unit i) := by
    intro i
    rw [← (Equiv.subRight (unit i : Site d)).tsum_eq (fun y => f (y + unit i) * g y)]
    exact tsum_congr fun w => by simp
  have r2 : ∀ i : Fin d, ∑' y, f (y - unit i) * g y = ∑' w, f w * g (w + unit i) := by
    intro i
    rw [← (Equiv.addRight (unit i : Site d)).tsum_eq (fun y => f (y - unit i) * g y)]
    exact tsum_congr fun w => by simp
  refine ⟨?_, ?_⟩
  · rw [e]; exact h0.add (summable_sum hpm)
  · rw [e, e', h0.tsum_add (summable_sum hpm),
      h0.tsum_add (summable_sum fun i _ => (q1 i).add (q2 i)),
      Summable.tsum_finsetSum hpm, Summable.tsum_finsetSum fun i _ => (q1 i).add (q2 i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hp i).tsum_add (hm i), (q1 i).tsum_add (q2 i), r1 i, r2 i]

theorem killed_average_le_nbr_one (w : Site d) : nbr (fun _ : Site d => (1 : ℝ)) w = 2 * d := by
  simp [nbr, mul_comm, one_add_one_eq_two]

theorem killed_average_le_mass (x : Site d) (ρ : ℝ) (k : ℕ) :
    ∑' y, killed d x ρ k y ≤ 1 := by
  induction k with
  | zero =>
    rw [tsum_eq_single x]
    · simp [killed]
    · intro y hy; simp [killed, hy]
  | succ k ih =>
    have hf := killed_average_le_finite x ρ k
    have had := killed_average_le_adjoint _ hf (fun _ => (1 : ℝ))
    have hD : (0 : ℝ) < 2 * d + 1 := by positivity
    have hle : ∀ y, killed d x ρ (k + 1) y ≤
        (killed d x ρ k y + nbr (killed d x ρ k) y) * 1 / (2 * d + 1) := by
      intro y
      rw [mul_one]
      simp only [killed]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (add_nonneg (killed_average_le_nonneg x ρ k y)
          (Finset.sum_nonneg fun i _ => add_nonneg (killed_average_le_nonneg x ρ k _)
            (killed_average_le_nonneg x ρ k _))) hD.le
    have hs : Summable (killed d x ρ (k + 1)) :=
      summable_of_hasFiniteSupport (killed_average_le_finite x ρ (k + 1))
    refine (hs.tsum_le_tsum hle (had.1.div_const _)).trans ?_
    rw [tsum_div_const, had.2, div_le_one hD]
    have e : ∀ w, killed d x ρ k w * ((1 : ℝ) + nbr (fun _ : Site d => (1 : ℝ)) w) =
        killed d x ρ k w * (2 * d + 1) := fun w => by
      rw [killed_average_le_nbr_one, add_comm]
    rw [tsum_congr e, tsum_mul_right]
    exact mul_le_of_le_one_left hD.le ih

theorem killed_average_le (U : Pt d → ℝ) (A : Finset (Pt d)) (C : ℝ) (hC : 0 ≤ C) (t : ℤ)
    (x : Site d) (ρ : ℝ) (hρ : 0 ≤ ρ) (k : ℕ)
    (hin : ∀ j : ℕ, j < k → ∀ y : Site d, ‖toRd (y - x)‖ ≤ ρ → (t - (j : ℤ), y) ∈ A)
    (hT : ∀ z ∈ A, T U z ≤ C) (hpos : ∀ z ∈ clos A, z.1 < t → 0 ≤ U z) :
    ∑' y : Site d, killed d x ρ k y * U (t - (k : ℤ), y) ≤ U (t, x) + C * k := by
  induction k with
  | zero =>
    have h0 : ∑' y, killed d x ρ 0 y * U (t - ((0 : ℕ) : ℤ), y) = U (t, x) := by
      rw [tsum_eq_single x]
      · simp [killed]
      · intro y hy; simp [killed, hy]
    rw [h0]; simp
  | succ k ih =>
    specialize ih fun j hj => hin j (hj.trans (Nat.lt_succ_self k))
    have hf := killed_average_le_finite x ρ k
    have hf0 := killed_average_le_nonneg x ρ k
    have hD : (0 : ℝ) < 2 * d + 1 := by positivity
    have hA : ∀ w, killed d x ρ k w ≠ 0 → (t - (k : ℤ), w) ∈ A := fun w hw =>
      hin k (Nat.lt_succ_self k) w (killed_average_le_ball x ρ hρ k w hw)
    set g : Site d → ℝ := fun y => U (t - ((k + 1 : ℕ) : ℤ), y) with hg
    have htime : t - ((k + 1 : ℕ) : ℤ) = t - (k : ℤ) - 1 := by push_cast; ring
    have hg0 : ∀ y, killed d x ρ k y + nbr (killed d x ρ k) y ≠ 0 → 0 ≤ g y := by
      intro y hy
      have hw : ∃ w, killed d x ρ k w ≠ 0 ∧
          (t - (k : ℤ) - 1, y) ∈ parents (t - (k : ℤ), w) := by
        by_cases h1 : killed d x ρ k y = 0
        · rw [h1, zero_add] at hy
          obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
          by_cases h2 : killed d x ρ k (y + unit i) = 0
          · rw [h2, zero_add] at hi
            refine ⟨_, hi, ?_⟩
            refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩)
            simp
          · refine ⟨_, h2, ?_⟩
            refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩)
            simp
        · exact ⟨y, h1, Finset.mem_insert_self _ _⟩
      obtain ⟨w, hw, hpar⟩ := hw
      have hcl : (t - (k : ℤ) - 1, y) ∈ clos A :=
        Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, hA w hw, hpar⟩)
      simp only [hg, htime]
      exact hpos _ hcl (by dsimp only; omega)
    have had := killed_average_le_adjoint _ hf g
    have hle : ∀ y, killed d x ρ (k + 1) y * g y ≤
        (killed d x ρ k y + nbr (killed d x ρ k) y) * g y / (2 * d + 1) := by
      intro y
      simp only [killed]
      split_ifs
      · exact le_of_eq (by ring)
      · rw [zero_mul]
        by_cases h : killed d x ρ k y + nbr (killed d x ρ k) y = 0
        · rw [h]; simp
        · have h' : 0 ≤ killed d x ρ k y + nbr (killed d x ρ k) y :=
            add_nonneg (hf0 y) (Finset.sum_nonneg fun i _ => add_nonneg (hf0 _) (hf0 _))
          exact div_nonneg (mul_nonneg h' (hg0 y h)) hD.le
    have hs : Summable fun y => killed d x ρ (k + 1) y * g y :=
      killed_average_le_summable _ (killed_average_le_finite x ρ (k + 1)) g
    have hstep : ∀ w, killed d x ρ k w * (g w + nbr g w) ≤
        killed d x ρ k w * U (t - (k : ℤ), w) * (2 * d + 1) + killed d x ρ k w * C := by
      intro w
      by_cases hw : killed d x ρ k w = 0
      · simp [hw]
      · have h1 := hT _ (hA w hw)
        have h2 : g w + nbr g w ≤ U (t - (k : ℤ), w) * (2 * d + 1) + C := by
          have e : (fun y => U (t - (k : ℤ) - 1, y)) = g := by
            funext y; simp only [hg, htime]
          have e1 : U (t - (k : ℤ) - 1, w) = g w := congrFun e w
          simp only [T] at h1
          rw [e, e1] at h1
          linarith
        have := mul_le_mul_of_nonneg_left h2 (hf0 w)
        linarith
    have s1 : Summable fun w => killed d x ρ k w * U (t - (k : ℤ), w) * (2 * d + 1) :=
      (killed_average_le_summable _ hf _).mul_right _
    have s2 : Summable fun w => killed d x ρ k w * C := killed_average_le_summable _ hf _
    have s0 : Summable fun w => killed d x ρ k w * (g w + nbr g w) :=
      killed_average_le_summable _ hf _
    have hmass : ∑' w, killed d x ρ k w * C ≤ C := by
      rw [tsum_mul_right]
      exact mul_le_of_le_one_left hC (killed_average_le_mass x ρ k)
    have htot : ∑' w, killed d x ρ k w * (g w + nbr g w) ≤
        (∑' w, killed d x ρ k w * U (t - (k : ℤ), w)) * (2 * d + 1) + C := by
      refine (s0.tsum_le_tsum hstep (s1.add s2)).trans ?_
      rw [s1.tsum_add s2, tsum_mul_right]
      exact add_le_add le_rfl hmass
    have hfin : ∑' y, killed d x ρ (k + 1) y * g y ≤
        (∑' w, killed d x ρ k w * U (t - (k : ℤ), w)) + C := by
      refine (hs.tsum_le_tsum hle (had.1.div_const _)).trans ?_
      rw [tsum_div_const, had.2, div_le_iff₀ hD]
      have hC' : C ≤ C * (2 * d + 1) :=
        le_mul_of_one_le_right hC (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
      nlinarith [htot]
    calc ∑' y, killed d x ρ (k + 1) y * g y
        ≤ (∑' w, killed d x ρ k w * U (t - (k : ℤ), w)) + C := hfin
      _ ≤ U (t, x) + C * k + C := add_le_add ih le_rfl
      _ = U (t, x) + C * ((k + 1 : ℕ) : ℝ) := by push_cast; ring

end DirectedSandpile
