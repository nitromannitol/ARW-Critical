/-
The dual problem. The map `a ↦ -(J a)` carries the periodic gradients of mean zero at a label onto a class
of solenoidal fields of the problem with `im` in place of `m`, and keeps the energy.
-/
import FinalRotors.C

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace G1d0

/-! ### One period -/

/-- `|q|²` as an integer. -/
def NI (q : Z2) : ℤ := q 0 * q 0 + q 1 * q 1

/-- The real part of `x q̄`. -/
def reQ (q x : Z2) : ℤ := x 0 * q 0 + x 1 * q 1

/-- The imaginary part of `x q̄`. -/
def imQ (q x : Z2) : ℤ := x 1 * q 0 - x 0 * q 1

theorem NI_pos {q : Z2} (hq : q ≠ 0) : 0 < NI q := by
  have h : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact hq (funext fun i => by fin_cases i <;> simp [h.1, h.2])
  unfold NI
  rcases h with h | h
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (q 1)]
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (q 0)]

theorem cast_NI (q : Z2) : NN q = (NI q : ℝ) := by
  simp [NN, toC, NI, Complex.normSq_apply]

theorem mem_fund (q x : Z2) :
    x ∈ fund q ↔ 0 ≤ reQ q x ∧ reQ q x < NI q ∧ 0 ≤ imQ q x ∧ imQ q x < NI q := by
  have h1 : (toC x * (starRingEnd ℂ) (toC q)).re = (reQ q x : ℝ) := by
    simp [toC, reQ, Complex.mul_re]
  have h2 : (toC x * (starRingEnd ℂ) (toC q)).im = (imQ q x : ℝ) := by
    simp [toC, imQ, Complex.mul_im]; ring
  unfold fund
  rw [Set.mem_setOf_eq, h1, h2, cast_NI]
  norm_cast

theorem mulG_add (q z w : Z2) : mulG q (z + w) = mulG q z + mulG q w := by
  funext i; fin_cases i <;> simp [mulG] <;> ring

/-- Multiplication by `q`. -/
def mulHom (q : Z2) : Z2 →+ Z2 := AddMonoidHom.mk' (mulG q) (mulG_add q)

theorem reQ_add (q x z : Z2) : reQ q (x + mulG q z) = reQ q x + NI q * z 0 := by
  simp [reQ, NI, mulG]; ring

theorem imQ_add (q x z : Z2) : imQ q (x + mulG q z) = imQ q x + NI q * z 1 := by
  simp [imQ, NI, mulG]; ring

theorem mulG_inj {q : Z2} (hq : q ≠ 0) {z w : Z2} (h : mulG q z = mulG q w) : z = w := by
  have hN := (NI_pos hq).ne'
  have h0 := reQ_add q 0 z
  have h0' := reQ_add q 0 w
  have h1 := imQ_add q 0 z
  have h1' := imQ_add q 0 w
  rw [h] at h0 h1
  funext i
  fin_cases i
  · exact mul_left_cancel₀ hN (add_left_cancel (h0.symm.trans h0'))
  · exact mul_left_cancel₀ hN (add_left_cancel (h1.symm.trans h1'))

/-- The period that holds `y`. -/
def wind (q y : Z2) : Z2 := ![reQ q y / NI q, imQ q y / NI q]

/-- The representative of `y` in `fund q`. -/
def red (q y : Z2) : Z2 := y - mulG q (wind q y)

theorem red_add_wind (q y : Z2) : red q y + mulG q (wind q y) = y := sub_add_cancel _ _

theorem red_mem {q : Z2} (hq : q ≠ 0) (y : Z2) : red q y ∈ fund q := by
  have hN := NI_pos hq
  have h0 := reQ_add q (red q y) (wind q y)
  have h1 := imQ_add q (red q y) (wind q y)
  rw [red_add_wind] at h0 h1
  have e0 : reQ q (red q y) = reQ q y % NI q := by
    rw [Int.emod_def]
    have : wind q y 0 = reQ q y / NI q := rfl
    rw [this] at h0
    omega
  have e1 : imQ q (red q y) = imQ q y % NI q := by
    rw [Int.emod_def]
    have : wind q y 1 = imQ q y / NI q := rfl
    rw [this] at h1
    omega
  rw [mem_fund, e0, e1]
  exact ⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN, Int.emod_nonneg _ hN.ne',
    Int.emod_lt_of_pos _ hN⟩

theorem red_of_mem {q x : Z2} (hx : x ∈ fund q) : red q x = x := by
  rw [mem_fund] at hx
  have e : wind q x = 0 := by
    funext i
    fin_cases i
    · exact Int.ediv_eq_zero_of_lt hx.1 hx.2.1
    · exact Int.ediv_eq_zero_of_lt hx.2.2.1 hx.2.2.2
  have h0 : mulG q 0 = 0 := map_zero (mulHom q)
  rw [red, e, h0, sub_zero]

theorem red_add {q : Z2} (hq : q ≠ 0) (y z : Z2) : red q (y + mulG q z) = red q y := by
  have hN := (NI_pos hq).ne'
  have e : wind q (y + mulG q z) = wind q y + z := by
    funext i
    fin_cases i
    · show reQ q (y + mulG q z) / NI q = reQ q y / NI q + z 0
      rw [reQ_add, Int.add_mul_ediv_left _ _ hN]
    · show imQ q (y + mulG q z) / NI q = imQ q y / NI q + z 1
      rw [imQ_add, Int.add_mul_ediv_left _ _ hN]
  rw [red, red, e, mulG_add]
  abel

theorem fund_finite {q : Z2} (hq : q ≠ 0) : (fund q).Finite := by
  have hN := NI_pos hq
  set R : ℤ := |q 0| + |q 1| with hR
  refine Set.Finite.subset (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-R) R).finite_toSet
    fun x hx => ?_
  rw [mem_fund] at hx
  obtain ⟨a0, a1, b0, b1⟩ := hx
  have key : ∀ c u v s s' : ℤ, NI q * c = u * s + v * s' → |u| ≤ NI q → |v| ≤ NI q → |s| + |s'| ≤ R →
      |c| ≤ R := fun c u v s s' h hu hv hs => by
    have : NI q * |c| ≤ NI q * R := by
      calc NI q * |c| = |NI q * c| := by rw [abs_mul, abs_of_pos hN]
        _ ≤ |u| * |s| + |v| * |s'| := by rw [h, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ NI q * |s| + NI q * |s'| :=
          add_le_add (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hv (abs_nonneg _))
        _ = NI q * (|s| + |s'|) := by ring
        _ ≤ NI q * R := mul_le_mul_of_nonneg_left hs hN.le
    exact le_of_mul_le_mul_left this hN
  have hu : |reQ q x| ≤ NI q := by rw [abs_of_nonneg a0]; exact a1.le
  have hv : |imQ q x| ≤ NI q := by rw [abs_of_nonneg b0]; exact b1.le
  have h0 : |x 0| ≤ R := key (x 0) (reQ q x) (imQ q x) (q 0) (-q 1)
    (by simp only [NI, reQ, imQ]; ring) hu hv (by rw [abs_neg])
  have h1 : |x 1| ≤ R := key (x 1) (reQ q x) (imQ q x) (q 1) (q 0)
    (by simp only [NI, reQ, imQ]; ring) hu hv (by linarith)
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc, ← abs_le]
  fin_cases i
  · exact h0
  · exact h1

/-- `fund q` as a finite set. -/
noncomputable def box (q : Z2) (hq : q ≠ 0) : Finset Z2 := (fund_finite hq).toFinset

theorem mem_box {q : Z2} (hq : q ≠ 0) (x : Z2) : x ∈ box q hq ↔ x ∈ fund q := Set.Finite.mem_toFinset _

theorem finsum_fund {β : Type*} [AddCommMonoid β] {q : Z2} (hq : q ≠ 0) (f : Z2 → β) :
    ∑ᶠ x ∈ fund q, f x = ∑ x ∈ box q hq, f x :=
  finsum_mem_eq_finite_toFinset_sum _ (fund_finite hq)

theorem sum_red {β : Type*} [AddCommMonoid β] {q : Z2} (hq : q ≠ 0) (g : Z2 → β) (w : Z2) :
    ∑ x ∈ box q hq, g (red q (x + w)) = ∑ x ∈ box q hq, g x := by
  refine Finset.sum_nbij' (fun x => red q (x + w)) (fun y => red q (y - w))
    (fun a _ => (mem_box hq _).2 (red_mem hq _)) (fun a _ => (mem_box hq _).2 (red_mem hq _))
    (fun a ha => ?_) (fun a ha => ?_) (fun _ _ => rfl)
  · have e : red q (a + w) - w = a + mulG q (-wind q (a + w)) := by
      have h : mulG q (-wind q (a + w)) = -mulG q (wind q (a + w)) := map_neg (mulHom q) _
      rw [h, red]; abel
    show red q (red q (a + w) - w) = a
    rw [e, red_add hq, red_of_mem ((mem_box hq _).1 ha)]
  · have e : red q (a - w) + w = a + mulG q (-wind q (a - w)) := by
      have h : mulG q (-wind q (a - w)) = -mulG q (wind q (a - w)) := map_neg (mulHom q) _
      rw [h, red]; abel
    show red q (red q (a - w) + w) = a
    rw [e, red_add hq, red_of_mem ((mem_box hq _).1 ha)]

theorem sum_translate {β : Type*} [AddCommMonoid β] {q : Z2} (hq : q ≠ 0) (f : Z2 → β)
    (hf : ∀ x z, f (x + mulG q z) = f x) (w : Z2) :
    ∑ x ∈ box q hq, f (x + w) = ∑ x ∈ box q hq, f x := by
  rw [← sum_red hq f w]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := hf (red q (x + w)) (wind q (x + w))
  rwa [red_add_wind] at h

theorem mean_eq_zero_iff {q : Z2} (hq : q ≠ 0) (F : Fin 2 → Z2 → ℝ) :
    mean q F = 0 ↔ (∑ x ∈ box q hq, F 0 x) = 0 ∧ (∑ x ∈ box q hq, F 1 x) = 0 := by
  have hN : (NN q : ℂ) ≠ 0 := by
    rw [cast_NI]
    exact_mod_cast (NI_pos hq).ne'
  unfold mean
  rw [finsum_fund hq, div_eq_zero_iff, or_iff_left hN, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Complex.ofReal_sum, ← Complex.ofReal_sum, Complex.ext_iff]
  simp

/-! ### A periodic curl-free field of mean zero is a periodic gradient -/

/-- The signed sum of `f` from `0` to `n`. -/
noncomputable def ssum (f : ℤ → ℝ) (n : ℤ) : ℝ := ∑ k ∈ Finset.Ico 0 n, f k - ∑ k ∈ Finset.Ico n 0, f k

theorem ssum_zero (f : ℤ → ℝ) : ssum f 0 = 0 := by simp [ssum]

theorem ssum_succ (f : ℤ → ℝ) (n : ℤ) : ssum f (n + 1) = ssum f n + f n := by
  unfold ssum
  rcases le_or_gt 0 n with h | h
  · have e : Finset.Ico (0 : ℤ) (n + 1) = insert n (Finset.Ico 0 n) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    rw [e, Finset.sum_insert (by simp), Finset.Ico_eq_empty (show ¬n + 1 < 0 by omega),
      Finset.Ico_eq_empty (show ¬n < 0 by omega)]
    simp only [Finset.sum_empty]
    ring
  · have e : Finset.Ico n (0 : ℤ) = insert n (Finset.Ico (n + 1) 0) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    rw [e, Finset.sum_insert (by simp), Finset.Ico_eq_empty (show ¬(0 : ℤ) < n + 1 by omega),
      Finset.Ico_eq_empty (show ¬(0 : ℤ) < n by omega)]
    simp only [Finset.sum_empty]
    ring

theorem zero_of_succ (d : ℤ → ℝ) (h0 : d 0 = 0) (hs : ∀ n, d (n + 1) = d n) (n : ℤ) : d n = 0 := by
  induction n using Int.induction_on with
  | zero => exact h0
  | succ k ih => rw [hs]; exact ih
  | pred k ih =>
    have h := hs (-(k : ℤ) - 1)
    rw [sub_add_cancel] at h
    rw [← h]; exact ih

theorem vec_add_zero (m n : ℤ) : (![m, n] : Z2) + unitStep 0 = ![m + 1, n] := by
  funext i; fin_cases i <;> simp [unitStep]

theorem vec_add_one (m n : ℤ) : (![m, n] : Z2) + unitStep 1 = ![m, n + 1] := by
  funext i; fin_cases i <;> simp [unitStep]

theorem eq_vec (x : Z2) : x = ![x 0, x 1] := by
  funext i; fin_cases i <;> rfl

theorem const_of_steps (f : Z2 → ℝ) (h : ∀ i x, f (x + unitStep i) = f x) (x : Z2) : f x = f 0 := by
  have a : f ![x 0, x 1] - f ![x 0, 0] = 0 := zero_of_succ (fun n => f ![x 0, n] - f ![x 0, 0])
    (sub_self _) (fun n => by simp only [← vec_add_one, h]) (x 1)
  have b : f ![x 0, 0] - f ![0, 0] = 0 := zero_of_succ (fun m => f ![m, 0] - f ![0, 0])
    (sub_self _) (fun m => by simp only [← vec_add_zero, h]) (x 0)
  have e : (![0, 0] : Z2) = 0 := by
    funext i; fin_cases i <;> rfl
  rw [← eq_vec x] at a
  rw [e] at b
  linarith

/-- Sums along the first axis and then along a column. -/
noncomputable def pot (a : Fin 2 → Z2 → ℝ) (x : Z2) : ℝ :=
  ssum (fun k => a 0 ![k, 0]) (x 0) + ssum (fun k => a 1 ![x 0, k]) (x 1)

theorem gradF_pot (a : Fin 2 → Z2 → ℝ)
    (hc : ∀ x, a 1 (x + unitStep 0) - a 1 x - a 0 (x + unitStep 1) + a 0 x = 0) : gradF (pot a) = a := by
  funext i x
  have e00 : (x + unitStep 0) 0 = x 0 + 1 := by simp [unitStep]
  have e01 : (x + unitStep 0) 1 = x 1 := by simp [unitStep]
  have e10 : (x + unitStep 1) 0 = x 0 := by simp [unitStep]
  have e11 : (x + unitStep 1) 1 = x 1 + 1 := by simp [unitStep]
  fin_cases i
  · show pot a (x + unitStep 0) - pot a x = a 0 x
    have d : a 0 ![x 0, 0] + ssum (fun k => a 1 ![x 0 + 1, k]) (x 1)
        - ssum (fun k => a 1 ![x 0, k]) (x 1) - a 0 ![x 0, x 1] = 0 :=
      zero_of_succ (fun n => a 0 ![x 0, 0] + ssum (fun k => a 1 ![x 0 + 1, k]) n
        - ssum (fun k => a 1 ![x 0, k]) n - a 0 ![x 0, n])
      (by simp only [ssum_zero]; ring) (fun n => by
        have h := hc ![x 0, n]
        rw [vec_add_zero, vec_add_one] at h
        simp only [ssum_succ]
        linarith) (x 1)
    rw [← eq_vec x] at d
    unfold pot
    rw [e00, e01, ssum_succ]
    linarith
  · show pot a (x + unitStep 1) - pot a x = a 1 x
    unfold pot
    rw [e10, e11, ssum_succ, ← eq_vec x]
    ring

theorem exists_potential {q : Z2} (hq : q ≠ 0) (a : Fin 2 → Z2 → ℝ) (hper : Periodic q a)
    (hc : ∀ x, a 1 (x + unitStep 0) - a 1 x - a 0 (x + unitStep 1) + a 0 x = 0)
    (h0 : ∀ i, ∑ x ∈ box q hq, a i x = 0) :
    ∃ P : Z2 → ℝ, (∀ x z, P (x + mulG q z) = P x) ∧ a = gradF P := by
  have hgrad := gradF_pot a hc
  set P := pot a with hPdef
  have hstep : ∀ i x, P (x + unitStep i) - P x = a i x := fun i x => congrFun (congrFun hgrad i) x
  refine ⟨P, ?_, hgrad.symm⟩
  -- the increment over a period does not depend on the point
  set lam : Z2 → ℝ := fun z => P (mulG q z) - P 0 with hlam
  have hD : ∀ z x, P (x + mulG q z) - P x = lam z := fun z x => by
    have h := const_of_steps (fun x => P (x + mulG q z) - P x) (fun i x => by
      have h1 := hstep i (x + mulG q z)
      have h2 := hstep i x
      rw [hper] at h1
      simp only [add_right_comm x (unitStep i) (mulG q z)]
      linarith) x
    simpa only [zero_add, hlam] using h
  have ladd : ∀ z w, lam (z + w) = lam z + lam w := fun z w => by
    have h := hD z (mulG q w)
    have e : mulG q (z + w) = mulG q w + mulG q z := by rw [mulG_add, add_comm]
    simp only [hlam] at h ⊢
    rw [e]
    linarith
  set L : Z2 →+ ℝ := AddMonoidHom.mk' lam ladd with hL
  have hsum : ∀ i, ∃ Z : Z2, mulG q Z = (box q hq).card • unitStep i ∧ L Z = 0 := by
    intro i
    refine ⟨∑ x ∈ box q hq, wind q (x + unitStep i), ?_, ?_⟩
    · have h1 : ∑ x ∈ box q hq, (x + unitStep i)
          = ∑ x ∈ box q hq, (red q (x + unitStep i) + mulG q (wind q (x + unitStep i))) :=
        Finset.sum_congr rfl fun x _ => (red_add_wind _ _).symm
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
        sum_red hq (fun x => x)] at h1
      have h2 : mulG q (∑ x ∈ box q hq, wind q (x + unitStep i))
          = ∑ x ∈ box q hq, mulG q (wind q (x + unitStep i)) := map_sum (mulHom q) _ _
      rw [h2]
      exact (add_left_cancel h1).symm
    · have h1 : ∀ x ∈ box q hq, a i x
          = (P (red q (x + unitStep i)) - P x) + L (wind q (x + unitStep i)) := fun x _ => by
        have h := hD (wind q (x + unitStep i)) (red q (x + unitStep i))
        rw [red_add_wind] at h
        have h' := hstep i x
        show a i x = _ + lam _
        linarith
      have h2 := Finset.sum_congr rfl h1
      rw [h0 i, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_red hq P, sub_self, zero_add,
        ← map_sum L] at h2
      exact h2.symm
  obtain ⟨Z0, hZ0, l0⟩ := hsum 0
  obtain ⟨Z1, hZ1, l1⟩ := hsum 1
  have hcard : (box q hq).card ≠ 0 :=
    Finset.card_ne_zero.2 ⟨_, (mem_box hq _).2 (red_mem hq 0)⟩
  have hzero : ∀ z, lam z = 0 := fun z => by
    set y := mulG q z with hy
    have e : (box q hq).card • z = y 0 • Z0 + y 1 • Z1 := by
      refine mulG_inj hq ?_
      have h1 : mulG q ((box q hq).card • z) = (box q hq).card • y := map_nsmul (mulHom q) _ _
      have h2 : mulG q (y 0 • Z0 + y 1 • Z1) = y 0 • mulG q Z0 + y 1 • mulG q Z1 := by
        show mulHom q (y 0 • Z0 + y 1 • Z1) = y 0 • mulHom q Z0 + y 1 • mulHom q Z1
        rw [map_add, map_zsmul, map_zsmul]
      rw [h1, h2, hZ0, hZ1]
      funext k
      fin_cases k <;> simp [unitStep, mul_comm]
    have h := congrArg L e
    rw [map_nsmul, map_add, map_zsmul, map_zsmul, l0, l1, smul_zero, smul_zero, add_zero] at h
    exact (smul_eq_zero.1 h).resolve_left hcard
  intro x z
  have h := hD z x
  rw [hzero] at h
  linarith

/-! ### The two classes at a site -/

/-- The class of `α_ℓ` at `y`. -/
noncomputable def clsA (q m : Z2) (c : ℂ) (ℓ y : Z2) : ℂ :=
  hhalf - L0 q m y + (c - toC ℓ - hhalf) / (starRingEnd ℂ) (toC q)

/-- The class of the dual `E` at the label `iℓ`, at `x`. -/
noncomputable def clsE (q m : Z2) (c : ℂ) (ℓ x : Z2) : ℂ :=
  L0 q (dualM m) x + (toC (mulG ![0, 1] ℓ) - dualC q m c) / (starRingEnd ℂ) (toC q)

theorem cls_match {q : Z2} (hQ : (starRingEnd ℂ) (toC q) ≠ 0) (m : Z2) (c : ℂ) (ℓ x : Z2) :
    (clsE q m c ℓ x).re = (clsA q m c ℓ (x + unitStep 0)).im ∧
      (clsE q m c ℓ x).im = -(clsA q m c ℓ (x + unitStep 1)).re := by
  set r : ℂ := toC m / (starRingEnd ℂ) (toC q) with hr
  set W : ℂ := r * (starRingEnd ℂ) (toC x) + (toC ℓ - c + hhalf) / (starRingEnd ℂ) (toC q) with hW
  have hI : ∀ z : Z2, toC (mulG ![0, 1] z) = I * toC z := fun z => by
    apply Complex.ext <;> simp [toC, mulG]
  have e0 : toC (x + unitStep 0) = toC x + 1 := by
    apply Complex.ext <;> simp [toC, unitStep]
  have e1 : toC (x + unitStep 1) = toC x + I := by
    apply Complex.ext <;> simp [toC, unitStep]
  have hψ : clsE q m c ℓ x = I * W + (1 - I) * (((1 : ℝ) / 2 - r.im : ℝ) : ℂ) := by
    simp only [clsE, hW, L0, dualM, dualC, hI, ← hr]
    rw [show I * toC m * (starRingEnd ℂ) (toC x) / (starRingEnd ℂ) (toC q)
        = I * (r * (starRingEnd ℂ) (toC x)) by rw [hr]; ring]
    field_simp
    ring
  have hφ0 : clsA q m c ℓ (x + unitStep 0) = hhalf - W - r := by
    simp only [clsA, hW, L0, e0, map_add, map_one]
    rw [hr]; ring
  have hφ1 : clsA q m c ℓ (x + unitStep 1) = hhalf - W + I * r := by
    simp only [clsA, hW, L0, e1, map_add, Complex.conj_I]
    rw [hr]; ring
  have hre : hhalf.re = 1 / 2 := by simp [hhalf]
  have him : hhalf.im = 1 / 2 := by simp [hhalf]
  rw [hψ, hφ0, hφ1]
  constructor
  · simp only [Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, him]
    ring
  · simp only [Complex.add_im, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im, hre]
    ring

end G1d0

open G1d0

/-- `dualSwap`: the dual problem is the primal one with `im` for `m`. -/
theorem dualSwap_holds : dualSwap := by
  intro q m c hq
  have hQ : (starRingEnd ℂ) (toC q) ≠ 0 := by
    intro h
    have h' : toC q = 0 := by simpa using h
    refine hq (funext fun i => ?_)
    have h0 := congrArg Complex.re h'
    have h1 := congrArg Complex.im h'
    simp [toC] at h0 h1
    fin_cases i
    · simpa using h0
    · simpa using h1
  have F0 : ∀ a : Fin 2 → Z2 → ℝ, ∀ x, swapF a 0 x = a 1 (x + unitStep 0) := fun a x => by
    simp [swapF, dualRot]
  have F1 : ∀ a : Fin 2 → Z2 → ℝ, ∀ x, swapF a 1 x = -a 0 (x + unitStep 1) := fun a x => by
    simp [swapF, dualRot]
  have A0 : ∀ a : Fin 2 → Z2 → ℝ, ∀ x, a 0 x = -swapF a 1 (x - unitStep 1) := fun a x => by
    rw [F1, sub_add_cancel, neg_neg]
  have A1 : ∀ a : Fin 2 → Z2 → ℝ, ∀ x, a 1 x = swapF a 0 (x - unitStep 0) := fun a x => by
    rw [F0, sub_add_cancel]
  have hdiv : ∀ a : Fin 2 → Z2 → ℝ, ∀ x, divg (swapF a) x
      = a 1 (x + unitStep 0) - a 1 x - a 0 (x + unitStep 1) + a 0 x := fun a x => by
    simp only [divg, Fin.sum_univ_two, F0, F1, sub_add_cancel]
    ring
  have hmean : ∀ a : Fin 2 → Z2 → ℝ, Periodic q a → (mean q (swapF a) = 0 ↔ mean q a = 0) := by
    intro a ha
    have s0 : ∑ x ∈ box q hq, swapF a 0 x = ∑ x ∈ box q hq, a 1 x := by
      simp only [F0]
      exact sum_translate hq (a 1) (ha 1) _
    have s1 : ∑ x ∈ box q hq, swapF a 1 x = -∑ x ∈ box q hq, a 0 x := by
      simp only [F1, Finset.sum_neg_distrib]
      rw [sum_translate hq (a 0) (ha 0)]
    rw [mean_eq_zero_iff hq, mean_eq_zero_iff hq, s0, s1, neg_eq_zero, and_comm]
  refine ⟨fun ℓ a => ⟨fun h => ?_, fun h => ?_⟩, fun a ha => ?_⟩
  · obtain ⟨P, hP, haP⟩ := h.grad
    have ha : Periodic q a := fun i x z => by
      subst haP
      simp only [gradF]
      rw [add_right_comm, hP, hP]
    refine ⟨fun i x z => ?_, (hmean a ha).2 h.mean_zero, fun x => ?_, fun x => ?_⟩
    · fin_cases i
      · show swapF a 0 (x + mulG q z) = swapF a 0 x
        rw [F0, F0, add_right_comm, ha]
      · show swapF a 1 (x + mulG q z) = swapF a 1 x
        rw [F1, F1, add_right_comm, ha]
    · rw [hdiv]
      subst haP
      simp only [gradF]
      rw [add_right_comm x (unitStep 1) (unitStep 0)]
      ring
    · obtain ⟨hr, hi⟩ := cls_match hQ m c ℓ x
      obtain ⟨n1, h1⟩ := (h.cls (x + unitStep 0)).2
      obtain ⟨n0, h0⟩ := (h.cls (x + unitStep 1)).1
      have h1' : a 1 (x + unitStep 0) - (clsA q m c ℓ (x + unitStep 0)).im = n1 := h1
      have h0' : a 0 (x + unitStep 1) - (clsA q m c ℓ (x + unitStep 1)).re = n0 := h0
      refine ⟨⟨n1, show swapF a 0 x - (clsE q m c ℓ x).re = (n1 : ℝ) from ?_⟩,
        ⟨-n0, show swapF a 1 x - (clsE q m c ℓ x).im = ((-n0 : ℤ) : ℝ) from ?_⟩⟩
      · rw [F0, hr]; exact h1'
      · rw [F1, hi, Int.cast_neg]; linarith
  · have ha : Periodic q a := fun i x z => by
      fin_cases i
      · show a 0 (x + mulG q z) = a 0 x
        rw [A0 a, A0 a x, add_sub_right_comm, h.per]
      · show a 1 (x + mulG q z) = a 1 x
        rw [A1 a, A1 a x, add_sub_right_comm, h.per]
    have hm := (hmean a ha).1 h.mean_zero
    have hm' := (mean_eq_zero_iff hq a).1 hm
    refine ⟨exists_potential hq a ha (fun x => by rw [← hdiv a]; exact h.sol x)
      (fun i => by fin_cases i; exacts [hm'.1, hm'.2]), hm, fun x => ⟨?_, ?_⟩⟩
    · obtain ⟨-, hi⟩ := cls_match hQ m c ℓ (x - unitStep 1)
      rw [sub_add_cancel] at hi
      obtain ⟨n, hn⟩ := (h.cls (x - unitStep 1)).2
      have hn' : swapF a 1 (x - unitStep 1) - (clsE q m c ℓ (x - unitStep 1)).im = n := hn
      refine ⟨-n, show a 0 x - (clsA q m c ℓ x).re = ((-n : ℤ) : ℝ) from ?_⟩
      rw [A0 a x, Int.cast_neg]; linarith
    · obtain ⟨hr, -⟩ := cls_match hQ m c ℓ (x - unitStep 0)
      rw [sub_add_cancel] at hr
      obtain ⟨n, hn⟩ := (h.cls (x - unitStep 0)).1
      have hn' : swapF a 0 (x - unitStep 0) - (clsE q m c ℓ (x - unitStep 0)).re = n := hn
      refine ⟨n, show a 1 x - (clsA q m c ℓ x).im = (n : ℝ) from ?_⟩
      rw [A1 a x]; linarith
  · unfold energy
    rw [finsum_fund hq, finsum_fund hq, Finset.sum_add_distrib, Finset.sum_add_distrib, add_comm]
    simp only [F0, F1, neg_sq]
    congr 1
    · exact sum_translate hq (fun x => a 0 x ^ 2) (fun x z => by simp only [ha 0 x z]) _
    · exact sum_translate hq (fun x => a 1 x ^ 2) (fun x z => by simp only [ha 1 x z]) _

end FinalRotors

#print axioms FinalRotors.dualSwap_holds
