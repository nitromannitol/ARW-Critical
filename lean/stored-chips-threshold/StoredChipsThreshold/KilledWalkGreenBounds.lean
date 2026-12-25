import StoredChipsThreshold.Claims
import ArwStacks.GreenBasic
import ArwStacks.Restriction

/-!
Bounds for the Green function of the walk killed outside a finite set, its symmetry, and the mean
lifetime from the centre of a cube. The lifetime is compared with `a - |y - x|^2`, whose
mean over the neighbours of a site is smaller by exactly `1`.
-/

open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (centred)

namespace HeightStacks.Threshold

variable {d : ℕ}

/-- The cube `Q_L(x)` is a translate of the cube of side `2L - 1`. -/
lemma centred_eq_shift (x : Site d) {L : ℕ} (hL : 1 ≤ L) :
    centred x L = shift d (fun i => x i - ((L : ℤ) - 1)) (cube d (2 * L - 1)) := by
  ext y
  simp only [centred, ArwDensity.shift, cube, Finset.mem_map_equiv, Fintype.mem_piFinset,
    Finset.mem_Ioo, Finset.mem_Ico, Equiv.addRight_symm, Equiv.coe_addRight, Pi.add_apply,
    Pi.neg_apply]
  refine forall_congr' fun i => ?_
  omega

lemma gpot_eq_sum (V : Finset (Site d)) (f : Site d → ℝ) {x : Site d} (hx : x ∈ V) :
    gpot V f x = ∑ y ∈ V, greenAt d V x y * f y := by
  rw [gpot, ext0, dite_eq_left hx, ← Finset.sum_coe_sort V fun y => greenAt d V x y * f y]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : greenAt d V x i = greenMat d V ⟨x, hx⟩ i := dite_eq_left ⟨hx, i.2⟩
  rw [h]

open scoped Matrix in
/-- The killed Green function is symmetric. -/
lemma greenAt_symm (V : Finset (Site d)) (x y : Site d) : greenAt d V x y = greenAt d V y x := by
  have hadj : ∀ i j : Site d, Adj j i ↔ Adj i j := fun i j => by
    unfold Adj
    rw [Finset.sum_congr rfl fun k _ => show (j k - i k).natAbs = (i k - j k).natAbs by omega]
  have hwalk : (walk d V)ᵀ = walk d V := by
    ext i j
    simp only [Matrix.transpose_apply, walk, Matrix.of_apply, hadj (i : Site d) j]
  have hsym : (greenMat d V)ᵀ = greenMat d V := by
    rw [greenMat, Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_one, hwalk]
  by_cases h : x ∈ V ∧ y ∈ V
  · have h1 : greenAt d V x y = greenMat d V ⟨x, h.1⟩ ⟨y, h.2⟩ := dite_eq_left h
    have h2 : greenAt d V y x = greenMat d V ⟨y, h.2⟩ ⟨x, h.1⟩ := dite_eq_left h.symm
    rw [h1, h2]
    exact (congrFun (congrFun hsym ⟨x, h.1⟩) ⟨y, h.2⟩).symm
  · have h1 : greenAt d V x y = 0 := dite_eq_right h
    have h2 : greenAt d V y x = 0 := dite_eq_right fun h' => h h'.symm
    rw [h1, h2]

/-! ### The lifetime from the centre of a cube -/

private lemma normSq_nbr (x y : Site d) (p : Fin d × Bool) :
    normSq (nbr y p - x)
      = normSq (y - x) + (2 * (if p.2 then 1 else -1) * ((y p.1 : ℝ) - x p.1) + 1) := by
  unfold normSq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1),
    ← Finset.add_sum_erase _ (fun i => (((y - x) i : ℤ) : ℝ) ^ 2) (Finset.mem_univ p.1),
    Finset.sum_congr rfl fun i hi => show (((nbr y p - x) i : ℤ) : ℝ) ^ 2
      = (((y - x) i : ℤ) : ℝ) ^ 2 by
        simp only [nbr, Pi.sub_apply, Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
  simp only [nbr, Pi.sub_apply, Function.update_self]
  split_ifs <;> push_cast <;> ring

/-- The mean of `a - |· - x|^2` over the neighbours of a site is its value there minus `1`. -/
private lemma nbrAvg_quad [NeZero d] (a : ℝ) (x y : Site d) :
    nbrAvg (fun w => a - normSq (w - x)) y = a - normSq (y - x) - 1 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  unfold nbrAvg
  simp only [normSq_nbr, Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true,
    ite_false]
  rw [Finset.sum_congr rfl fun i _ => show _ = 2 * (a - normSq (y - x) - 1) by ring,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private lemma mem_centred {x y : Site d} {L : ℕ} : y ∈ centred x L ↔ ∀ i, |y i - x i| < L := by
  simp only [centred, Fintype.mem_piFinset, Finset.mem_Ioo, abs_lt]
  exact forall_congr' fun i => by omega

private lemma normSq_nbr_le {x y : Site d} {L : ℕ} (hy : y ∈ centred x L) (p : Fin d × Bool) :
    normSq (nbr y p - x) ≤ d * (L : ℝ) ^ 2 := by
  unfold normSq
  refine (Finset.sum_le_card_nsmul _ _ ((L : ℝ) ^ 2) fun i _ => ?_).trans (by simp)
  have h1 := mem_centred.1 hy i
  have h2 : |(nbr y p - x) i| ≤ (L : ℤ) := by
    rw [abs_lt] at h1
    rw [abs_le, Pi.sub_apply]
    by_cases hi : i = p.1
    · subst hi
      simp only [nbr, Function.update_self]
      split_ifs <;> omega
    · simp only [nbr, Function.update_of_ne hi]
      omega
  exact sq_le_sq' (by exact_mod_cast (abs_le.1 h2).1) (by exact_mod_cast (abs_le.1 h2).2)

private lemma le_normSq {x y : Site d} {L : ℕ} (hy : y ∉ centred x L) :
    (L : ℝ) ^ 2 ≤ normSq (y - x) := by
  rw [mem_centred, not_forall] at hy
  obtain ⟨i, hi⟩ := hy
  have h : (L : ℝ) ≤ |(((y - x) i : ℤ) : ℝ)| := by exact_mod_cast not_lt.1 hi
  calc (L : ℝ) ^ 2 ≤ |(((y - x) i : ℤ) : ℝ)| ^ 2 := by gcongr
    _ = (((y - x) i : ℤ) : ℝ) ^ 2 := sq_abs _
    _ ≤ normSq (y - x) :=
      Finset.single_le_sum (f := fun i => (((y - x) i : ℤ) : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)

open scoped Matrix in
/-- A function `u` on `V`, cut to `0` outside, whose mean over the neighbours is at most `u - 1`
bounds the lifetime from above; with the reverse inequality it bounds it from below. -/
private lemma lifetime_compare [NeZero d] (V : Finset (Site d)) (u : Site d → ℝ)
    (hu : ∀ y ∉ V, u y = 0) {x : Site d} (hx : x ∈ V) :
    ((∀ y ∈ V, nbrAvg u y ≤ u y - 1) → gpot V 1 x ≤ u x) ∧
      ((∀ y ∈ V, u y - 1 ≤ nbrAvg u y) → u x ≤ gpot V 1 x) := by
  have hg : gpot V 1 x = pot d V (fun _ => 1) ⟨x, hx⟩ := dite_eq_left hx
  have hτ : ∀ i : V, (walk d V *ᵥ pot d V fun _ => 1) i = pot d V (fun _ => 1) i - 1 := fun i => by
    linarith [Restrict.pot_eq V (fun _ => 1) i]
  rw [hg]
  constructor <;> intro h
  · have := Restrict.nonneg_of_super V ((fun j : V => u j) - pot d V fun _ => 1) (fun i => by
      rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply, Restrict.walk_mulVec V u hu, hτ]
      linarith [h i i.2]) ⟨x, hx⟩
    rw [Pi.sub_apply] at this
    linarith
  · have := Restrict.nonneg_of_super V ((pot d V fun _ => 1) - fun j : V => u j) (fun i => by
      rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply, Restrict.walk_mulVec V u hu, hτ]
      linarith [h i i.2]) ⟨x, hx⟩
    rw [Pi.sub_apply] at this
    linarith

private lemma lifetime_centre [NeZero d] (x : Site d) {L : ℕ} (hL : 1 ≤ L) :
    (L : ℝ) ^ 2 ≤ gpot (centred x L) 1 x ∧ gpot (centred x L) 1 x ≤ d * (L : ℝ) ^ 2 := by
  have hx : x ∈ centred x L := mem_centred.2 fun i => by
    rw [sub_self, abs_zero]
    exact_mod_cast hL
  have h0 : normSq (x - x) = 0 := by simp [normSq]
  have hd : (0 : ℝ) < 2 * d := by
    have : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
    positivity
  set u : ℝ → Site d → ℝ := fun a y => if y ∈ centred x L then a - normSq (y - x) else 0 with hu
  have huin : ∀ a, ∀ y ∈ centred x L, u a y = a - normSq (y - x) := fun a y hy => ite_eq_left hy
  have huout : ∀ a, ∀ y ∉ centred x L, u a y = 0 := fun a y hy => ite_eq_right hy
  constructor
  · have h := (lifetime_compare (centred x L) (u ((L : ℝ) ^ 2)) (huout _) hx).2 fun y hy => by
      rw [huin _ y hy, ← nbrAvg_quad]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => ?_) hd.le
      by_cases hp : nbr y p ∈ centred x L
      · rw [huin _ _ hp]
      · rw [huout _ _ hp]
        linarith [le_normSq hp]
    rwa [huin _ x hx, h0, sub_zero] at h
  · have h := (lifetime_compare (centred x L) (u (d * (L : ℝ) ^ 2)) (huout _) hx).1 fun y hy => by
      rw [huin _ y hy, ← nbrAvg_quad]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => ?_) hd.le
      by_cases hp : nbr y p ∈ centred x L
      · rw [huin _ _ hp]
      · rw [huout _ _ hp]
        linarith [normSq_nbr_le hy p]
    rwa [huin _ x hx, h0, sub_zero] at h

/-- `KilledWalkGreenBounds`. -/
theorem killedWalkGreenBounds_holds : KilledWalkGreenBounds := by
  intro d _
  have hd : 1 ≤ d := NeZero.one_le
  obtain ⟨C, hC, h⟩ := GreenBasicAll_holds d hd
  refine ⟨⟨C, hC, fun m hm z V hV => ?_⟩, greenAt_symm, fun x L hL => lifetime_centre x hL⟩
  have hG : ∀ x y, 0 ≤ greenAt d V x y ∧ greenAt d V x y ≤ C * gBound d m := fun x y => by
    by_cases hxy : x ∈ V ∧ y ∈ V
    · have e : greenAt d V x y = greenMat d V ⟨x, hxy.1⟩ ⟨y, hxy.2⟩ := dite_eq_left hxy
      have h2 := (h m hm z V hV).2 ⟨x, hxy.1⟩ ⟨y, hxy.2⟩
      rw [e]
      exact ⟨h2.1, h2.2.1.trans h2.2.2⟩
    · have e : greenAt d V x y = 0 := dite_eq_right hxy
      rw [e]
      exact ⟨le_rfl, mul_nonneg hC.le (gBound_nonneg d hm)⟩
  refine ⟨fun x => ?_, hG⟩
  by_cases hx : x ∈ V
  · refine ⟨?_, ?_⟩
    · rw [gpot_eq_sum V 1 hx]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (hG x y).1 zero_le_one
    · have e : gpot V 1 x = pot d V (fun _ => 1) ⟨x, hx⟩ := dite_eq_left hx
      rw [e]
      exact (h m hm z V hV).1 ⟨x, hx⟩
  · have e : gpot V 1 x = 0 := dite_eq_right hx
    rw [e]
    exact ⟨le_rfl, by positivity⟩

end HeightStacks.Threshold
