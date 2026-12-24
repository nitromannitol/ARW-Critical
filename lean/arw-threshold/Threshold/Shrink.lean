import Threshold.Pieces

/-!
A function on a set of at most `A d²` sites which the walk killed outside the set shrinks: the sum
of `a ^ (-j)` times the probability to stay for `j` steps, over `j < 6`, with `a = d ^ (-1/8)`.
-/

open Filter ArwMonotonicity ArwDensity
open scoped Nat

namespace ArwThreshold

variable {d : ℕ}

/-- The walk killed outside `S`, applied to `g`. -/
private noncomputable def killed (S : Finset (Site d)) (g : Site d → ℝ) (x : Site d) : ℝ :=
  open Classical in
  (∑ p : Fin d × Bool, if nbr x p ∈ S then g (nbr x p) else 0) / (2 * d)

/-- The number of words of `j` steps which lead from `x` into `S`. -/
private noncomputable def endCount (S : Finset (Site d)) (j : ℕ) (x : Site d) : ℕ :=
  open Classical in
  (Finset.univ.filter fun w : Fin j → Fin d × Bool => (List.ofFn w).foldl nbr x ∈ S).card

private lemma killed_mem_Icc (S : Finset (Site d)) {g : Site d → ℝ} (hg : ∀ y, g y ∈ Set.Icc 0 1)
    (x : Site d) : killed S g x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine ⟨div_nonneg (Finset.sum_nonneg fun p _ => ?_) (by positivity),
    div_le_of_le_mul₀ (by positivity) zero_le_one ?_⟩
  · split_ifs
    exacts [(hg _).1, le_rfl]
  · refine (Finset.sum_le_card_nsmul _ _ (1 : ℝ) fun p _ => ?_).trans (le_of_eq ?_)
    · split_ifs
      exacts [(hg _).2, zero_le_one]
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      ring

private lemma iterate_mem_Icc (S : Finset (Site d)) (j : ℕ) (x : Site d) :
    (killed S)^[j] 1 x ∈ Set.Icc (0 : ℝ) 1 := by
  induction j generalizing x with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact killed_mem_Icc S ih x

private lemma endCount_succ (S : Finset (Site d)) (j : ℕ) (x : Site d) :
    endCount S (j + 1) x = ∑ p, endCount S j (nbr x p) := by
  classical
  unfold endCount
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv fun _ : Fin (j + 1) => Fin d × Bool).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv]

/-- Staying in `S` for `j` steps is at most being there after `j` steps. -/
private lemma iterate_le_endCount (S : Finset (Site d)) (j : ℕ) :
    ∀ x ∈ S, (killed S)^[j] 1 x ≤ (endCount S j x : ℝ) / (2 * d) ^ j := by
  classical
  induction j with
  | zero =>
    intro x hx
    simp [endCount, hx]
  | succ j ih =>
    intro x _
    rw [Function.iterate_succ_apply', endCount_succ, pow_succ, ← div_div, Nat.cast_sum,
      Finset.sum_div]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => ?_) (by positivity)
    split_ifs with h
    exacts [ih _ h, by positivity]

private lemma foldl_nbr (l : List (Fin d × Bool)) (x : Site d) :
    l.foldl nbr x = x + l.foldl nbr 0 := by
  have step : ∀ (y : Site d) (p : Fin d × Bool), nbr y p = y + nbr 0 p := by
    intro y p
    funext i
    rcases eq_or_ne i p.1 with rfl | hi
    · simp [nbr]
    · simp [nbr, Function.update_of_ne hi]
  induction l generalizing x with
  | nil => simp
  | cons p l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ih (nbr 0 p), step x p, add_assoc]

/-- Six steps end at a given site with probability at most `15 / (2d)³`. -/
private lemma endCount_six (hheat : HeatPiece) (hd : 1 ≤ d) (S : Finset (Site d)) (x : Site d) :
    endCount S 6 x ≤ S.card * (15 * (2 * d) ^ 3) := by
  classical
  have hpos : ∀ w : Fin 6 → Fin d × Bool, pos w 6 = (List.ofFn w).foldl nbr 0 := fun w => by
    rw [pos, List.take_of_length_le (List.length_ofFn).le]
  have hsub : (Finset.univ.filter fun w : Fin 6 → Fin d × Bool => (List.ofFn w).foldl nbr x ∈ S)
      ⊆ S.biUnion fun y => Finset.univ.filter fun w => pos w 6 = y - x := by
    intro w hw
    rw [Finset.mem_filter] at hw
    refine Finset.mem_biUnion.2 ⟨_, hw.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    rw [hpos, foldl_nbr _ x, add_sub_cancel_left]
  refine (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ _ fun y _ => ?_))
  refine Nat.le_of_mul_le_mul_right (c := (2 * d) ^ 3) ?_ (pow_pos (by omega) 3)
  refine (hheat d hd 3 6 (y - x) le_rfl).trans (le_of_eq ?_)
  rw [show (2 * 3 - 1)‼ = 15 from rfl]
  ring

theorem ShrinkPiece_holds : ShrinkPiece := by
  intro hheat A hA
  have hlim : ∀ e : ℝ, 0 < e → ∀ c : ℝ, ∀ᶠ d : ℕ in atTop, c ≤ (d : ℝ) ^ e := fun e he c =>
    ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  obtain ⟨d₀, h₀⟩ := eventually_atTop.1 (((eventually_ge_atTop 1).and
    (hlim (1 / 4) (by norm_num) (15 * A / 8))).and (hlim (3 / 8) (by norm_num) 6))
  refine ⟨d₀, fun d hd S hS => ?_⟩
  obtain ⟨⟨hd1, hbig⟩, hsix⟩ := h₀ d hd
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hd0 : (0 : ℝ) < d := by linarith
  set a : ℝ := (d : ℝ) ^ (-(1 / 8) : ℝ) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hd0 _
  have hainv : 1 ≤ a⁻¹ :=
    (one_le_inv₀ ha0).2 (Real.rpow_le_one_of_one_le_of_nonpos hdR (by norm_num))
  set v : ℕ → Site d → ℝ := fun j => (killed S)^[j] 1 with hv
  set f : Site d → ℝ := fun x => ∑ j ∈ Finset.range 6, a⁻¹ ^ j * v j x with hf
  have hv01 : ∀ j x, v j x ∈ Set.Icc (0 : ℝ) 1 := fun j x => iterate_mem_Icc S j x
  have hterm : ∀ j x, 0 ≤ a⁻¹ ^ j * v j x := fun j x =>
    mul_nonneg (pow_nonneg (by positivity) _) (hv01 j x).1
  refine ⟨f, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun j _ => hterm j x)
      (Finset.mem_range.2 (by norm_num : 0 < 6)))
    simp [hv]
  · have h5 : a⁻¹ ^ 5 = (d : ℝ) ^ (5 / 8 : ℝ) := by
      rw [ha, ← Real.rpow_neg hd0.le, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
      norm_num
    calc f x ≤ (Finset.range 6).card • a⁻¹ ^ 5 := by
          refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
          refine (mul_le_of_le_one_right (pow_nonneg (by positivity) _) (hv01 j x).2).trans ?_
          exact pow_le_pow_right₀ hainv (by rw [Finset.mem_range] at hj; omega)
      _ = 6 * (d : ℝ) ^ (5 / 8 : ℝ) := by rw [Finset.card_range, h5, nsmul_eq_mul]; norm_num
      _ ≤ (d : ℝ) ^ (3 / 8 : ℝ) * (d : ℝ) ^ (5 / 8 : ℝ) := by gcongr
      _ = d := by rw [← Real.rpow_add hd0]; norm_num
  · have hv6 : v 6 x ≤ a ^ 6 := by
      have h34 : a ^ 6 = (d : ℝ) ^ (1 / 4 : ℝ) / d := by
        rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
        nth_rewrite 3 [← Real.rpow_one (d : ℝ)]
        rw [← Real.rpow_sub hd0]
        norm_num
      have hcount : (endCount S 6 x : ℝ) ≤ S.card * (15 * (2 * d) ^ 3) := by
        exact_mod_cast endCount_six hheat hd1 S x
      refine (iterate_le_endCount S 6 x hx).trans ?_
      calc (endCount S 6 x : ℝ) / (2 * d) ^ 6
          ≤ A * (d : ℝ) ^ 2 * (15 * (2 * d) ^ 3) / (2 * d) ^ 6 := by
            gcongr
            exact hcount.trans (by gcongr)
        _ = 15 * A / 8 / d := by field_simp; ring
        _ ≤ a ^ 6 := by rw [h34]; gcongr
    have hQf : killed S f x = ∑ j ∈ Finset.range 6, a⁻¹ ^ j * v (j + 1) x := by
      classical
      have hsucc : ∀ j, v (j + 1) x = killed S (v j) x := fun j => by
        simp only [hv, Function.iterate_succ_apply']
      simp only [hsucc, killed, hf, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum, mul_ite,
        mul_zero]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs
      exacts [rfl, Finset.sum_const_zero.symm]
    have hshift : ∑ j ∈ Finset.range 6, a⁻¹ ^ j * v (j + 1) x
        = a * (f x - 1 + a⁻¹ ^ 6 * v 6 x) := by
      have h1 : f x = ∑ j ∈ Finset.range 5, a⁻¹ ^ (j + 1) * v (j + 1) x + 1 := by
        simp only [hf]
        rw [Finset.sum_range_succ']
        simp [hv]
      have h2 : f x - 1 + a⁻¹ ^ 6 * v 6 x
          = ∑ j ∈ Finset.range 6, a⁻¹ ^ (j + 1) * v (j + 1) x := by
        rw [Finset.sum_range_succ _ 5, h1, add_sub_cancel_right]
      rw [h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
      field_simp
    have hlast : a⁻¹ ^ 6 * v 6 x ≤ 1 := by
      rw [inv_pow, inv_mul_le_one₀ (pow_pos ha0 6)]
      exact hv6
    change killed S f x ≤ a * f x
    rw [hQf, hshift]
    exact mul_le_mul_of_nonneg_left (by linarith) ha0.le

end ArwThreshold
