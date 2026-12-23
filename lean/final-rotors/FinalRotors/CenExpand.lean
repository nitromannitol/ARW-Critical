/-
`cen_expand`: the expansion identity summed over a square. The summand differs from its value for
the constant field by a shift difference of `Φ`, which costs a boundary strip, and by the shifted `E⁰`
against a gradient, which is summed by parts.
-/
import FinalRotors.H3

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace CenExpand

/-- The lattice square with lower corner `a` and `l` points on a side. -/
noncomputable def sq (a : Z2) (l : ℕ) : Finset Z2 := Fintype.piFinset fun i => Finset.Ico (a i) (a i + l)

theorem mem_sq {a : Z2} {l : ℕ} {x : Z2} : x ∈ sq a l ↔ ∀ i, a i ≤ x i ∧ x i < a i + l := by
  simp [sq, Fintype.mem_piFinset]

/-- The corner of the square of side `l` centred at `c`. -/
def corner (c : Z2) (l : ℕ) : Z2 := fun i => c i - ((l / 2 : ℕ) : ℤ)

theorem boxAt_eq (c : Z2) (l : ℕ) : boxAt (toC c) l = ↑(sq (corner c l) l) := by
  have key : ∀ (m n : ℤ), ((m : ℝ) - (l : ℝ) / 2 ≤ n ∧ (n : ℝ) < m + (l : ℝ) / 2)
      ↔ (m - ((l / 2 : ℕ) : ℤ) ≤ n ∧ n < m - ((l / 2 : ℕ) : ℤ) + l) := by
    intro m n
    have h1 : ((m : ℝ) - (l : ℝ) / 2 ≤ n) ↔ 2 * m - (l : ℤ) ≤ 2 * n := by
      rw [← Int.cast_le (R := ℝ)]
      push_cast
      constructor <;> intro h <;> linarith
    have h2 : ((n : ℝ) < m + (l : ℝ) / 2) ↔ 2 * n < 2 * m + (l : ℤ) := by
      rw [← Int.cast_lt (R := ℝ)]
      push_cast
      constructor <;> intro h <;> linarith
    rw [h1, h2]
    omega
  ext x
  have r0 : (toC c).re = (c 0 : ℝ) := by simp [toC]
  have r1 : (toC c).im = (c 1 : ℝ) := by simp [toC]
  rw [Finset.mem_coe, mem_sq, Fin.forall_fin_two]
  unfold corner
  rw [← key, ← key]
  simp only [boxAt, Set.mem_setOf_eq, r0, r1, and_assoc]

theorem card_Ico_shift (a m : ℤ) (l : ℕ) :
    (Finset.Ico (a + m) (a + m + l) \ Finset.Ico a (a + l)).card ≤ m.natAbs := by
  rcases le_total 0 m with hm | hm
  · have h : Finset.Ico (a + m) (a + m + l) \ Finset.Ico a (a + l) ⊆ Finset.Ico (a + l) (a + l + m) := by
      intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_Ico] at hz ⊢
      omega
    refine (Finset.card_le_card h).trans ?_
    rw [Int.card_Ico]
    omega
  · have h : Finset.Ico (a + m) (a + m + l) \ Finset.Ico a (a + l) ⊆ Finset.Ico (a + m) a := by
      intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_Ico] at hz ⊢
      omega
    refine (Finset.card_le_card h).trans ?_
    rw [Int.card_Ico]
    omega

/-- The part of a shifted square outside the square. -/
theorem card_sq_shift (a y : Z2) (l : ℕ) :
    (sq (a + y) l \ sq a l).card ≤ ((y 0).natAbs + (y 1).natAbs) * l := by
  set I : Fin 2 → Finset ℤ := fun i => Finset.Ico (a i + y i) (a i + y i + l) with hI
  set J : Fin 2 → Finset ℤ := fun i => I i \ Finset.Ico (a i) (a i + l) with hJ
  have hsub : sq (a + y) l \ sq a l
      ⊆ Fintype.piFinset (Function.update I 0 (J 0)) ∪ Fintype.piFinset (Function.update I 1 (J 1)) := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    obtain ⟨h1, h2⟩ := hx
    have h1' : ∀ i, x i ∈ I i := by
      intro i
      have := (mem_sq.1 h1) i
      simpa only [hI, Finset.mem_Ico, Pi.add_apply] using this
    rw [mem_sq, Fin.forall_fin_two, not_and_or] at h2
    have h3 : x 0 ∈ J 0 ∨ x 1 ∈ J 1 := by
      rcases h2 with h | h
      · exact Or.inl (Finset.mem_sdiff.2 ⟨h1' 0, by rwa [Finset.mem_Ico]⟩)
      · exact Or.inr (Finset.mem_sdiff.2 ⟨h1' 1, by rwa [Finset.mem_Ico]⟩)
    rw [Finset.mem_union, Fintype.mem_piFinset, Fintype.mem_piFinset]
    rcases h3 with h | h
    · left
      rw [Fin.forall_fin_two]
      exact ⟨by rwa [Function.update_self], by
        rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; exact h1' 1⟩
    · right
      rw [Fin.forall_fin_two]
      exact ⟨by rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; exact h1' 0,
        by rwa [Function.update_self]⟩
  have hI' : ∀ i, (I i).card = l := by
    intro i
    simp only [hI, Int.card_Ico]
    omega
  have hJ' : ∀ i, (J i).card ≤ (y i).natAbs := fun i => card_Ico_shift (a i) (y i) l
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Fintype.card_piFinset, Fintype.card_piFinset, Fin.prod_univ_two, Fin.prod_univ_two,
    Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self, hI', hI', add_mul]
  exact add_le_add (Nat.mul_le_mul_right _ (hJ' 0))
    ((Nat.mul_le_mul_left _ (hJ' 1)).trans_eq (mul_comm _ _))

/-- The difference of the sums over a square and a shifted square is paid by the two strips. -/
theorem abs_sum_shift_le (a y : Z2) (l : ℕ) (f : Z2 → ℝ) (P : ℝ) (hP : 0 ≤ P)
    (h1 : ∀ x ∈ sq (a + y) l, |f x| ≤ P) (h2 : ∀ x ∈ sq a l, |f x| ≤ P) :
    |(∑ x ∈ sq (a + y) l, f x) - ∑ x ∈ sq a l, f x|
      ≤ 2 * (((y 0).natAbs : ℝ) + (y 1).natAbs) * l * P := by
  set N : ℕ := ((y 0).natAbs + (y 1).natAbs) * l with hN
  have c1 : (sq (a + y) l \ sq a l).card ≤ N := card_sq_shift a y l
  have c2 : (sq a l \ sq (a + y) l).card ≤ N := by
    have := card_sq_shift (a + y) (-y) l
    rw [add_neg_cancel_right] at this
    simpa only [Pi.neg_apply, Int.natAbs_neg] using this
  have part : ∀ s : Finset Z2, s.card ≤ N → (∀ x ∈ s, |f x| ≤ P) → |∑ x ∈ s, f x| ≤ N * P := by
    intro s hs hf
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ P hf).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hs) hP
  rw [← Finset.sum_sdiff_sub_sum_sdiff]
  refine (abs_sub _ _).trans ?_
  have t1 := part _ c1 fun x hx => h1 x (Finset.mem_sdiff.1 hx).1
  have t2 := part _ c2 fun x hx => h2 x (Finset.mem_sdiff.1 hx).1
  have e : 2 * (((y 0).natAbs : ℝ) + (y 1).natAbs) * l * P = N * P + N * P := by
    rw [hN]
    push_cast
    ring
  rw [e]
  exact add_le_add t1 t2

theorem sum_shift (a y : Z2) (l : ℕ) (f : Z2 → ℝ) :
    ∑ x ∈ sq a l, f (x + y) = ∑ x ∈ sq (a + y) l, f x := by
  refine Finset.sum_nbij' (fun x => x + y) (fun x => x - y) (fun x hx => ?_) (fun x hx => ?_)
    (fun x _ => add_sub_cancel_right x y) (fun x _ => sub_add_cancel x y) (fun x _ => rfl)
  · rw [mem_sq] at hx ⊢
    intro i
    have := hx i
    simp only [Pi.add_apply]
    omega
  · rw [mem_sq] at hx ⊢
    intro i
    have := hx i
    simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
    omega

/-- A function with unit increments at most `D` along direction `i`, over `n` steps. -/
theorem walk_nat (g : Z2 → ℝ) (i : Fin 2) (z : Z2) (D : ℝ) (n : ℕ)
    (h : ∀ k : ℕ, k < n → |g (z + Pi.single i (k : ℤ) + unitStep i) - g (z + Pi.single i (k : ℤ))| ≤ D) :
    |g (z + Pi.single i (n : ℤ)) - g z| ≤ D * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : z + Pi.single i ((n + 1 : ℕ) : ℤ) = z + Pi.single i (n : ℤ) + unitStep i := by
      unfold unitStep
      rw [add_assoc, ← Pi.single_add]
      push_cast
      rfl
    have t := abs_sub_le (g (z + Pi.single i (n : ℤ) + unitStep i)) (g (z + Pi.single i (n : ℤ))) (g z)
    have h1 := h n (Nat.lt_succ_self n)
    have h2 := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    rw [e]
    push_cast
    linarith

/-- The points within `R` of `c` in both coordinates. -/
def Near (c : Z2) (R : ℝ) (w : Z2) : Prop := ∀ j, |(w j : ℝ) - c j| ≤ R

/-- The same for a signed number of steps, with the increments known near `c`. -/
theorem walk (g : Z2 → ℝ) (c : Z2) (R D : ℝ) (i : Fin 2)
    (h : ∀ w, Near c R w → |g (w + unitStep i) - g w| ≤ D) (z : Z2) (m : ℤ)
    (h0 : Near c R z) (h1 : Near c R (z + Pi.single i m)) :
    |g (z + Pi.single i m) - g z| ≤ D * |(m : ℝ)| := by
  -- every point between the two ends is near
  have between : ∀ t : ℤ, (0 ≤ t ∧ t ≤ m) ∨ (m ≤ t ∧ t ≤ 0) → Near c R (z + Pi.single i t) := by
    intro t ht j
    by_cases hj : j = i
    swap
    · have := h0 j
      simpa only [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero] using this
    subst hj
    have a := abs_le.1 (h0 j)
    have b := abs_le.1 (h1 j)
    simp only [Pi.add_apply, Pi.single_eq_same, Int.cast_add] at b ⊢
    rw [abs_le]
    rcases ht with ⟨t0, tm⟩ | ⟨mt, t0⟩
    · have u : (0 : ℝ) ≤ t := by exact_mod_cast t0
      have v : (t : ℝ) ≤ m := by exact_mod_cast tm
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    · have u : (t : ℝ) ≤ 0 := by exact_mod_cast t0
      have v : (m : ℝ) ≤ t := by exact_mod_cast mt
      constructor <;> linarith [a.1, a.2, b.1, b.2]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · have := walk_nat g i z D n fun k hk => h _ (between k (Or.inl ⟨by omega, by omega⟩))
    simpa using this
  · have e : z + Pi.single i (-(n : ℤ)) + Pi.single i (n : ℤ) = z := by
      rw [add_assoc, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero]
    have := walk_nat g i (z + Pi.single i (-(n : ℤ))) D n fun k hk => by
      refine h _ ?_
      rw [add_assoc, ← Pi.single_add]
      exact between _ (Or.inr ⟨by omega, by omega⟩)
    rw [e, abs_sub_comm] at this
    simpa using this

theorem unit_natAbs : ∀ i : Fin 2, (unitStep i 0).natAbs + (unitStep i 1).natAbs = 1 := by
  unfold unitStep
  decide

end CenExpand

open CenExpand in
theorem cen_expand_holds : cen_expand := by
  refine ⟨6, fun E0 ξ g y t c l M D hdiv hM hD hξ => ?_⟩
  intro F
  set a : Z2 := corner c l with ha
  rw [boxAt_eq, finsum_mem_coe_finset, finsum_mem_coe_finset, ← ha]
  set Y : ℝ := ‖toC y‖ with hY
  have hY0 : 0 ≤ Y := norm_nonneg _
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hyi : ∀ i, |(y i : ℝ)| ≤ Y := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have := Complex.abs_re_le_norm (toC y)
      rw [hY]
      simpa [toC] using this
    · have := Complex.abs_im_le_norm (toC y)
      rw [hY]
      simpa [toC] using this
  -- the points of the large square
  have big : ∀ w, Near c ((l : ℝ) / 2 + Y + 2) w → w ∈ boxAt (toC c) (l + 2 * Y + 6) := by
    intro w hw
    have h0 := abs_le.1 (hw 0)
    have h1 := abs_le.1 (hw 1)
    have r0 : (toC c).re = (c 0 : ℝ) := by simp [toC]
    have r1 : (toC c).im = (c 1 : ℝ) := by simp [toC]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [r0] at * <;> rw [r1] at * <;> linarith [h0.1, h0.2, h1.1, h1.2]
  have mono : ∀ {R R' : ℝ} {w : Z2}, R ≤ R' → Near c R w → Near c R' w :=
    fun h hw j => (hw j).trans h
  -- the square and its unit neighbours, and their shifts
  have nsq : ∀ x ∈ sq a l, Near c ((l : ℝ) / 2) x := by
    intro x hx
    have : x ∈ boxAt (toC c) l := by
      rw [boxAt_eq]
      exact hx
    obtain ⟨b1, b2, b3, b4⟩ := this
    have r0 : (toC c).re = (c 0 : ℝ) := by simp [toC]
    have r1 : (toC c).im = (c 1 : ℝ) := by simp [toC]
    rw [r0] at b1 b2
    rw [r1] at b3 b4
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith
  have nstep : ∀ (x : Z2) (i : Fin 2) (R : ℝ), Near c R x → Near c (R + 1) (x + unitStep i)
      ∧ Near c (R + 1) (x - unitStep i) := by
    intro x i R hx
    have u : ∀ j, |((unitStep i j : ℤ) : ℝ)| ≤ 1 := by
      intro j
      unfold unitStep
      rcases eq_or_ne j i with rfl | h
      · rw [Pi.single_eq_same]
        simp
      · rw [Pi.single_eq_of_ne h]
        simp
    constructor <;> intro j
    · have e : (((x + unitStep i) j : ℤ) : ℝ) - c j = ((x j : ℝ) - c j) + (unitStep i j : ℤ) := by
        rw [Pi.add_apply]
        push_cast
        ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add (hx j) (u j))
    · have e : (((x - unitStep i) j : ℤ) : ℝ) - c j = ((x j : ℝ) - c j) - (unitStep i j : ℤ) := by
        rw [Pi.sub_apply]
        push_cast
        ring
      rw [e]
      exact (abs_sub _ _).trans (add_le_add (hx j) (u j))
  have nshift : ∀ (x : Z2) (R : ℝ), Near c R x → Near c (R + Y) (x + y) := by
    intro x R hx j
    have e : (((x + y) j : ℤ) : ℝ) - c j = ((x j : ℝ) - c j) + (y j : ℝ) := by
      rw [Pi.add_apply]
      push_cast
      ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (hx j) (hyi j))
  have hc : c ∈ boxAt (toC c) (l + 2 * Y + 6) := by
    refine big c fun j => ?_
    rw [sub_self, abs_zero]
    linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 c hc)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 c hc)
  set Q : ℝ := M + D + ‖t‖ with hQ
  set τ : Fin 2 → ℝ := fun i => if i = 0 then t.re else t.im with hτ
  have hτt : ∀ i, |τ i| ≤ ‖t‖ := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simpa [hτ] using Complex.abs_re_le_norm t
    · simpa [hτ] using Complex.abs_im_le_norm t
  set G : Fin 2 → Z2 → ℝ := fun i x => g (x + unitStep i) - g x with hG
  set Φ : Z2 → ℝ := fun x => ∑ i, (E0 i x ^ 2 / 2 + E0 i x * (G i x + τ i)) with hΦ
  set h : Z2 → ℝ := fun x => g x - g (x + y) with hh
  -- the identity at one vertex
  have point : ∀ x ∈ sq a l,
      (∑ i, (ξ i x * F i x + F i x ^ 2 / 2)) - (∑ i, (constField t i x * ξ i x + constField t i x ^ 2 / 2))
        = (Φ (x + y) - Φ x) + ∑ i, E0 i (x + y) * (h (x + unitStep i) - h x) := by
    intro x hx
    have hxb : x ∈ boxAt (toC c) (l + 2 * Y + 6) := big x (mono (by linarith) (nsq x hx))
    rw [← Finset.sum_sub_distrib]
    simp only [hΦ]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : x + unitStep i + y = x + y + unitStep i := add_right_comm _ _ _
    simp only [F, constField, hξ i x hxb, hG, hh, hτ, e]
    ring
  have hΦb : ∀ x, Near c ((l : ℝ) / 2 + Y) x → |Φ x| ≤ Q ^ 2 := by
    intro x hx
    have hxb : x ∈ boxAt (toC c) (l + 2 * Y + 6) := big x (mono (by linarith) hx)
    have one : ∀ i, |E0 i x ^ 2 / 2 + E0 i x * (G i x + τ i)| ≤ M ^ 2 / 2 + M * (D + ‖t‖) := by
      intro i
      have h1 := hM i x hxb
      have h2 : |G i x + τ i| ≤ D + ‖t‖ := (abs_add_le _ _).trans (add_le_add (hD i x hxb) (hτt i))
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_two, abs_pow]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h1 2) zero_le_two
      · rw [abs_mul]
        exact mul_le_mul h1 h2 (abs_nonneg _) hM0
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_two]
    refine (add_le_add (one 0) (one 1)).trans ?_
    have h1 := mul_nonneg hD0 (norm_nonneg t)
    have h2 := sq_nonneg D
    have h3 := sq_nonneg ‖t‖
    rw [hQ]
    nlinarith
  set s : ℝ := ((y 0).natAbs : ℝ) + (y 1).natAbs with hs
  have hs0 : 0 ≤ s := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsY : s ≤ 2 * Y := by
    have e : ∀ i, ((y i).natAbs : ℝ) = |(y i : ℝ)| := fun i => by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [hs, e, e, two_mul]
    exact add_le_add (hyi 0) (hyi 1)
  -- the strip
  have strip : |∑ x ∈ sq a l, (Φ (x + y) - Φ x)| ≤ 2 * s * l * Q ^ 2 := by
    rw [Finset.sum_sub_distrib, sum_shift]
    refine abs_sum_shift_le a y l Φ (Q ^ 2) (sq_nonneg _) (fun x hx => ?_)
      (fun x hx => hΦb x (mono (by linarith) (nsq x hx)))
    have hx' : x - y ∈ sq a l := by
      rw [mem_sq] at hx ⊢
      intro i
      have := hx i
      simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
      omega
    have := nshift _ _ (nsq _ hx')
    rw [sub_add_cancel] at this
    exact hΦb x this
  -- the potential difference
  have hhb : ∀ x, Near c ((l : ℝ) / 2 + 1) x → |h x| ≤ D * s := by
    intro x hx
    set R : ℝ := (l : ℝ) / 2 + 1 + Y with hR
    have inc : ∀ i w, Near c R w → |g (w + unitStep i) - g w| ≤ D :=
      fun i w hw => hD i w (big w (mono (by linarith) hw))
    have dec : x + y = x + Pi.single 0 (y 0) + Pi.single 1 (y 1) := by
      funext j
      revert j
      exact Fin.forall_fin_two.2 ⟨by simp, by simp⟩
    have n0 : Near c R x := mono (by linarith) hx
    have n1 : Near c R (x + Pi.single 0 (y 0)) := by
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · have e : (((x + Pi.single (M := fun _ : Fin 2 => ℤ) 0 (y 0)) 0 : ℤ) : ℝ) - c 0
            = ((x 0 : ℝ) - c 0) + (y 0 : ℝ) := by
          rw [Pi.add_apply, Pi.single_eq_same]
          push_cast
          ring
        rw [e]
        exact (abs_add_le _ _).trans (add_le_add (hx 0) (hyi 0))
      · have e : (x + Pi.single (M := fun _ : Fin 2 => ℤ) 0 (y 0)) 1 = x 1 := by simp
        rw [e]
        exact (n0 1)
    have n2 : Near c R (x + Pi.single 0 (y 0) + Pi.single 1 (y 1)) := by
      rw [← dec]
      exact nshift _ _ hx
    have w0 := walk g c R D 0 (inc 0) x (y 0) n0 n1
    have w1 := walk g c R D 1 (inc 1) _ (y 1) n1 n2
    have e : ∀ i, ((y i).natAbs : ℝ) = |(y i : ℝ)| := fun i => by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have t := abs_sub_le (g (x + Pi.single 0 (y 0) + Pi.single 1 (y 1))) (g (x + Pi.single 0 (y 0))) (g x)
    simp only [hh]
    rw [abs_sub_comm, dec, hs, e, e, mul_add]
    linarith
  -- summation by parts
  have parts : |∑ x ∈ sq a l, ∑ i, E0 i (x + y) * (h (x + unitStep i) - h x)| ≤ 4 * l * (M * (D * s)) := by
    set P : ℝ := M * (D * s) with hP
    have hP0 : 0 ≤ P := mul_nonneg hM0 (mul_nonneg hD0 hs0)
    set w : Fin 2 → Z2 → ℝ := fun i x => E0 i (x - unitStep i + y) * h x with hw
    have solen : ∑ x ∈ sq a l, ∑ i, (E0 i (x + y) - E0 i (x - unitStep i + y)) * h x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hb : x + y ∈ boxAt (toC c) (l + 2 * Y + 6) :=
        big _ (mono (by linarith) (nshift _ _ (nsq x hx)))
      have e : ∀ i, x - unitStep i + y = x + y - unitStep i := fun i => by abel
      rw [← Finset.sum_mul]
      have := hdiv _ hb
      unfold divg at this
      simp only [e]
      rw [this, zero_mul]
    have eq : ∑ x ∈ sq a l, ∑ i, E0 i (x + y) * (h (x + unitStep i) - h x)
        = ∑ i, ((∑ x ∈ sq (a + unitStep i) l, w i x) - ∑ x ∈ sq a l, w i x) := by
      have move : ∀ i, ∑ x ∈ sq (a + unitStep i) l, w i x
          = ∑ x ∈ sq a l, E0 i (x + y) * h (x + unitStep i) := by
        intro i
        rw [← sum_shift]
        exact Finset.sum_congr rfl fun x _ => by simp only [hw, add_sub_cancel_right]
      rw [Finset.sum_comm] at solen
      rw [Finset.sum_comm, ← add_zero (∑ i : Fin 2, ∑ x ∈ sq a l, _), ← solen, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [move, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by simp only [hw]; ring
    have each : ∀ i : Fin 2, |(∑ x ∈ sq (a + unitStep i) l, w i x) - ∑ x ∈ sq a l, w i x| ≤ 2 * l * P := by
      intro i
      have bound : ∀ x, Near c ((l : ℝ) / 2 + 1) x → x - unitStep i + y ∈ boxAt (toC c) (l + 2 * Y + 6) →
          |w i x| ≤ P := by
        intro x hx hb
        simp only [hw, hP]
        rw [abs_mul]
        exact mul_le_mul (hM i _ hb) (hhb x hx) (abs_nonneg _) hM0
      have r := abs_sum_shift_le a (unitStep i) l (w i) P hP0 (fun x hx => ?_) (fun x hx => ?_)
      · have one : ((unitStep i 0).natAbs : ℝ) + (unitStep i 1).natAbs = 1 := by
          exact_mod_cast unit_natAbs i
        rwa [one, mul_one] at r
      · have hx' : x - unitStep i ∈ sq a l := by
          rw [mem_sq] at hx ⊢
          intro j
          have := hx j
          simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
          omega
        have n := (nstep _ i _ (nsq _ hx')).1
        rw [sub_add_cancel] at n
        exact bound x n (big _ (mono (by linarith) (nshift _ _ (nsq _ hx'))))
      · exact bound x (mono (by linarith) (nsq x hx))
          (big _ (mono (by linarith) (nshift _ _ (nstep _ i _ (nsq x hx)).2)))
    rw [eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_two]
    refine (add_le_add (each 0) (each 1)).trans (le_of_eq ?_)
    ring
  -- together
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl point, Finset.sum_add_distrib]
  refine (abs_add_le _ _).trans ((add_le_add strip parts).trans ?_)
  have hMD : 4 * (M * D) ≤ Q ^ 2 := by
    have h1 := sq_nonneg (M - D)
    have h2 := mul_nonneg (add_nonneg hM0 hD0) (norm_nonneg t)
    have h3 := sq_nonneg ‖t‖
    rw [hQ]
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hMD (mul_nonneg hl0 hs0)
  have h2 : s * (l * Q ^ 2) ≤ (2 * Y) * (l * Q ^ 2) :=
    mul_le_mul_of_nonneg_right hsY (mul_nonneg hl0 (sq_nonneg _))
  have h3 := mul_nonneg hl0 (sq_nonneg Q)
  have h4 := mul_nonneg h3 hY0
  nlinarith

#print axioms FinalRotors.cen_expand_holds

end FinalRotors
