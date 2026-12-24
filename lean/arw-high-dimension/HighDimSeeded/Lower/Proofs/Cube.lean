/-
Multilinear interpolation on a finite cube of biased bits: Möbius inversion over the subsets of the
held set and the expansion in the centred bits outside it.
-/
import HighDimSeeded.Lower.Cuts.Interp

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

section
variable {V : Type} [DecidableEq V]

/-- Möbius inversion over the subsets of a finite set. -/
private lemma cube_moebius (g : Finset V → ℝ) (E : Finset V) :
    ∑ F ∈ E.powerset, ∑ E' ∈ F.powerset, (-1 : ℝ) ^ (F.card - E'.card) * g E' = g E := by
  induction E using Finset.induction_on generalizing g with
  | empty => simp
  | insert x E hx ih =>
    rw [Finset.sum_powerset_insert hx, ih g]
    have h : ∀ F ∈ E.powerset,
        ∑ E' ∈ (insert x F).powerset, (-1 : ℝ) ^ ((insert x F).card - E'.card) * g E'
          = (∑ E' ∈ F.powerset, (-1 : ℝ) ^ (F.card - E'.card) * g (insert x E'))
            - ∑ E' ∈ F.powerset, (-1 : ℝ) ^ (F.card - E'.card) * g E' := by
      intro F hF
      have hxF : x ∉ F := fun h => hx (Finset.mem_powerset.1 hF h)
      rw [Finset.sum_powerset_insert hxF, sub_eq_neg_add, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun E' hE' => ?_
        have h1 := Finset.card_le_card (Finset.mem_powerset.1 hE')
        rw [Finset.card_insert_of_notMem hxF, Nat.sub_add_comm h1, pow_succ]
        ring
      · refine Finset.sum_congr rfl fun E' hE' => ?_
        have hxE' : x ∉ E' := fun h => hxF (Finset.mem_powerset.1 hE' h)
        rw [Finset.card_insert_of_notMem hxF, Finset.card_insert_of_notMem hxE',
          Nat.add_sub_add_right]
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ih (fun E' => g (insert x E')), ih g]
    ring

/-- The expansion of a function of the bits of `T` in the centred bits of `T`. -/
private lemma cube_fourier [Fintype V] (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (T : Finset V)
    (h : (V → Bool) → ℝ) (hh : ∀ a b, (∀ x ∈ T, a x = b x) → h a = h b) (a : V → Bool) :
    ∑ C ∈ T.powerset, (∫ b, h b * ∏ x ∈ C, ((if b x then (1 : ℝ) else 0) - r)
          ∂Measure.pi (fun _ : V => coin01 r)) / (r * (1 - r)) ^ C.card
        * ∏ x ∈ C, ((if a x then (1 : ℝ) else 0) - r) = h a := by
  have hr0 : (0 : ℝ) < r := hr.1
  have hr1 : (0 : ℝ) < 1 - r := by linarith [hr.2]
  set w : Bool → ℝ := fun c => if c then r else 1 - r with hw
  set χ : Bool → ℝ := fun c => (if c then (1 : ℝ) else 0) - r with hχ
  have hw0 : ∀ c, 0 < w c := fun c => by cases c <;> simp [hw, hr0, hr1]
  have hint : ∀ f : (V → Bool) → ℝ,
      ∫ b, f b ∂Measure.pi (fun _ : V => coin01 r) = ∑ b, (∏ x, w (b x)) * f b := by
    intro f
    have h1 : ∀ c, (coin01 r).real {c} = w c := by
      intro c
      have h2 : max 0 (min r 1) = r := by
        rw [min_eq_left hr.2.le, max_eq_right hr0.le]
      unfold Measure.real coin01 coin
      rw [h2]
      cases c <;> simp [hw, hr0.le, hr1.le]
    rw [integral_fintype .of_finite]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_eq_mul]
    congr 1
    unfold Measure.real
    rw [Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun x _ => h1 (b x)
  set K : (V → Bool) → ℝ := fun b => ∏ x ∈ T, (1 + χ (b x) * χ (a x) / (r * (1 - r))) with hK
  have hsum : ∑ C ∈ T.powerset, (∫ b, h b * ∏ x ∈ C, χ (b x)
          ∂Measure.pi (fun _ : V => coin01 r)) / (r * (1 - r)) ^ C.card * ∏ x ∈ C, χ (a x)
      = ∑ b, (∏ x, w (b x)) * h b * K b := by
    have h1 : ∀ b, K b
        = ∑ C ∈ T.powerset, (∏ x ∈ C, χ (b x)) * (∏ x ∈ C, χ (a x)) / (r * (1 - r)) ^ C.card := by
      intro b
      rw [hK]
      dsimp only
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const]
    simp only [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [hint, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  refine hsum.trans ?_
  set g : V → Bool → ℝ := fun x c => if x ∈ T then (if c = a x then 1 else 0) else w c with hg
  have hker : ∀ c c' : Bool,
      w c * (1 + χ c * χ c' / (r * (1 - r))) = if c = c' then 1 else 0 := by
    have h0 : r * (1 - r) ≠ 0 := mul_ne_zero hr0.ne' hr1.ne'
    have key : ∀ x y k : ℝ, y = k * (r * (1 - r)) → x + y / (r * (1 - r)) = x + k :=
      fun x y k h => by rw [h, mul_div_cancel_right₀ _ h0]
    have w1 : w true = r := rfl
    have w0 : w false = 1 - r := rfl
    have c1 : χ true = 1 - r := by simp [hχ]
    have c0 : χ false = -r := by simp [hχ]
    intro c c'
    rw [mul_add, mul_one, ← mul_div_assoc]
    cases c <;> cases c'
    · rw [w0, c0, key _ _ r (by ring)]
      simp
    · rw [w0, c0, c1, key _ _ (-(1 - r)) (by ring)]
      simp
    · rw [w1, c0, c1, key _ _ (-r) (by ring)]
      simp
    · rw [w1, c1, key _ _ (1 - r) (by ring)]
      simp
  have hprod : ∀ b : V → Bool, (∏ x, w (b x)) * K b = ∏ x, g x (b x) := by
    intro b
    have h1 : K b
        = ∏ x, if x ∈ T then 1 + χ (b x) * χ (a x) / (r * (1 - r)) else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    rw [h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp only [hg]
    split
    · exact hker _ _
    · rw [mul_one]
  have hterm : ∀ b : V → Bool, (∏ x, w (b x)) * h b * K b = (∏ x, g x (b x)) * h a := by
    intro b
    rw [mul_right_comm, hprod b]
    by_cases h0 : ∏ x, g x (b x) = 0
    · rw [h0, zero_mul, zero_mul]
    · congr 1
      refine hh b a fun x hx => ?_
      by_contra hne
      exact h0 (Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hg, hx, hne]))
  have hone : ∀ x, ∑ c, g x c = 1 := by
    intro x
    simp only [hg]
    split
    · simp
    · simp [hw]
  rw [Finset.sum_congr rfl fun b _ => hterm b, ← Finset.sum_mul, ← Fintype.prod_sum,
    Finset.prod_congr rfl fun x _ => hone x, Finset.prod_const_one, one_mul]

end

theorem CubeStmt_holds : CubeStmt := by
  intro V _ _ r hr S H hH E hE a
  set c : Finset V → Finset V → ℝ := fun C E' =>
    (∫ b, H E' b * ∏ x ∈ C, ((if b x then 1 else 0) - r)
      ∂Measure.pi (fun _ : V => coin01 r)) / (r * (1 - r)) ^ C.card with hc
  set χ : Finset V → ℝ := fun C => ∏ x ∈ C, ((if a x then (1 : ℝ) else 0) - r) with hχ
  have hF : ∀ E', ∑ C ∈ Sᶜ.powerset, c C E' * χ C = H E' a := fun E' =>
    cube_fourier r hr Sᶜ (H E') (fun a b h => hH E' a b fun x hx => h x (by simpa using hx)) a
  have h1 : ∀ F, (∑ C ∈ Sᶜ.powerset, (∑ E' ∈ F.powerset, (-1 : ℝ) ^ (F.card - E'.card) *
          ∫ b, H E' b * ∏ x ∈ C, ((if b x then 1 else 0) - r)
            ∂Measure.pi (fun _ : V => coin01 r)) / (r * (1 - r)) ^ C.card *
        ((if F ⊆ E then 1 else 0) * χ C))
      = if F ⊆ E then ∑ E' ∈ F.powerset, (-1 : ℝ) ^ (F.card - E'.card) * H E' a else 0 := by
    intro F
    split_ifs
    · simp only [one_mul, ← hF, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun E' _ => ?_
      simp only [hc]
      ring
    · simp
  have h2 : S.powerset.filter (fun F => F ⊆ E) = E.powerset := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans hE, h⟩⟩
  rw [Finset.sum_congr rfl fun F _ => h1 F, ← Finset.sum_filter, h2]
  exact (cube_moebius (fun E' => H E' a) E).symm

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.CubeStmt_holds
