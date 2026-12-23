import FinalRotors.G5b

/-!
The first estimate of the heat kernel lemma (`shiftAverage`), from the facts on the heat kernel
and the `ℓ¹` bound for its first differences.
-/

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex

namespace G5bShift

variable {s : ℝ}

lemma along (F : Z2 → ℝ) (v : Z2) (K : ℝ) (h : ∀ x, |F (x + v) - F x| ≤ K) (n : ℤ) (x : Z2) :
    |F (x + n • v) - F x| ≤ |(n : ℝ)| * K := by
  have nat : ∀ (m : ℕ) (x : Z2), |F (x + (m : ℤ) • v) - F x| ≤ (m : ℝ) * K := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      have e : x + ((m + 1 : ℕ) : ℤ) • v = (x + (m : ℤ) • v) + v := by
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
      rw [e, Nat.cast_add, Nat.cast_one]
      have := abs_sub_le (F (x + (m : ℤ) • v + v)) (F (x + (m : ℤ) • v)) (F x)
      linarith [h (x + (m : ℤ) • v), ih x]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [Int.cast_natCast, Nat.abs_cast]
    exact nat m x
  · have := nat m (x + (-(m : ℤ)) • v)
    have e : x + (-(m : ℤ)) • v + (m : ℤ) • v = x := by rw [neg_smul]; abel
    rw [e, abs_sub_comm] at this
    rw [Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast]
    exact this

lemma anyStep (F : Z2 → ℝ) (K : ℝ) (h : ∀ i x, |F (x + unitStep i) - F x| ≤ K) (x y : Z2) :
    |F (x + y) - F x| ≤ (|(y 0 : ℝ)| + |(y 1 : ℝ)|) * K := by
  have e : x + y = x + y 0 • unitStep 0 + y 1 • unitStep 1 := by
    funext i; fin_cases i <;> simp [unitStep]
  rw [e, add_mul]
  refine (abs_sub_le _ (F (x + y 0 • unitStep 0)) _).trans ?_
  rw [add_comm (|(y 0 : ℝ)| * K)]
  exact add_le_add (along F _ K (h 1) _ _) (along F _ K (h 0) _ _)

lemma bsum {g u : Z2 → ℝ} {M : ℝ} (hg : Summable fun w => |g w|) (hu : ∀ w, |u w| ≤ M) :
    Summable (fun w => g w * u w) ∧ |∑' w, g w * u w| ≤ (∑' w, |g w|) * M := by
  have hle : ∀ w, ‖g w * u w‖ ≤ |g w| * M := fun w => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hu w) (abs_nonneg _)
  have hn : Summable fun w => ‖g w * u w‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (hg.mul_right M)
  refine ⟨hn.of_norm, ?_⟩
  rw [← Real.norm_eq_abs, ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hn).trans (Summable.tsum_le_tsum hle hn (hg.mul_right M))

lemma habs (hk : heatKernelFacts) (hs : 0 ≤ s) : Summable fun w => |heat s w| := by
  obtain ⟨h0, h1⟩ := hk.2.2.1 s hs
  exact h1.summable.congr fun w => (abs_of_nonneg (h0 w)).symm

lemma habs' (hk : heatKernelFacts) (hs : 0 ≤ s) (e : Z2) : Summable fun w => |heat s (w + e)| :=
  (Equiv.addRight e).summable_iff.2 (habs hk hs)

lemma summ (hk : heatKernelFacts) (hs : 0 ≤ s) {f : Z2 → ℝ} {M : ℝ} (hf : ∀ z, |f z| ≤ M) (x : Z2) :
    Summable fun z => heat s z * f (x - z) :=
  (bsum (habs hk hs) fun z => hf (x - z)).1

/-- The average moved by one step. -/
lemma conv_step (hk : heatKernelFacts) (hs : 0 ≤ s) {K M : ℝ} (i : Fin 2)
    (hD : Summable (fun x : Z2 => |heat s (x + unitStep i) - heat s x|) ∧
      ∑' x : Z2, |heat s (x + unitStep i) - heat s x| ≤ K)
    {f : Z2 → ℝ} (hf : ∀ z, |f z| ≤ M) (x : Z2) :
    |hconv s f (x + unitStep i) - hconv s f x| ≤ M * K := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf 0)
  have h1 : hconv s f (x + unitStep i) = ∑' w, heat s (w + unitStep i) * f (x - w) := by
    unfold hconv
    rw [← (Equiv.addRight (unitStep i)).tsum_eq]
    refine tsum_congr fun w => ?_
    rw [Equiv.coe_addRight, add_sub_add_right_eq_sub]
  have a := (bsum (habs' hk hs (unitStep i)) fun w => hf (x - w)).1
  have b := summ hk hs hf x
  rw [h1]
  unfold hconv
  rw [← a.tsum_sub b]
  simp only [← sub_mul]
  refine (bsum hD.1 fun w => hf (x - w)).2.trans ?_
  rw [mul_comm M]
  exact mul_le_mul_of_nonneg_right hD.2 hM

lemma conv_shift (hk : heatKernelFacts) (hs : 0 ≤ s) {K M : ℝ}
    (hD : ∀ i : Fin 2, Summable (fun x : Z2 => |heat s (x + unitStep i) - heat s x|) ∧
      ∑' x : Z2, |heat s (x + unitStep i) - heat s x| ≤ K)
    {f : Z2 → ℝ} (hf : ∀ z, |f z| ≤ M) (x y : Z2) :
    |hconv s f (x + y) - hconv s f x| ≤ (|(y 0 : ℝ)| + |(y 1 : ℝ)|) * (M * K) :=
  anyStep _ _ (fun i x => conv_step hk hs i (hD i) hf x) x y

/-- Summation by parts against a field without divergence. -/
lemma parts (hk : heatKernelFacts) (hs : 0 ≤ s) {K U M : ℝ}
    (hD : ∀ i : Fin 2, Summable (fun x : Z2 => |heat s (x + unitStep i) - heat s x|) ∧
      ∑' x : Z2, |heat s (x + unitStep i) - heat s x| ≤ K)
    (D : Fin 2 → Z2 → ℝ) (hdiv : ∀ z, divg D z = 0) (u : Z2 → ℝ) (hu : ∀ z, |u z| ≤ U)
    (hDb : ∀ i z, |D i z| ≤ M) (x : Z2) :
    |∑ i, hconv s (fun z => (u (z + unitStep i) - u z) * D i z) x| ≤ 2 * (K * (U * M)) := by
  have hU : 0 ≤ U := (abs_nonneg _).trans (hu 0)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hDb 0 0)
  have prod : ∀ z z' : Z2, ∀ i, |u z * D i z'| ≤ U * M := fun z z' i => by
    rw [abs_mul]
    exact mul_le_mul (hu z) (hDb i z') (abs_nonneg _) hU
  have p2 : ∀ (i : Fin 2) (w : Z2),
      |u (x - w) * (D i (x - w - unitStep i) - D i (x - w))| ≤ U * (M + M) := fun i w => by
    rw [abs_mul]
    refine mul_le_mul (hu _) ((abs_sub _ _).trans (add_le_add (hDb _ _) (hDb _ _))) (abs_nonneg _) hU
  have d := fun i => (bsum (habs hk hs) (p2 i)).1
  have c := fun i => bsum (hD i).1 fun w => prod (x - w) (x - w - unitStep i) i
  have key : ∀ i, hconv s (fun z => (u (z + unitStep i) - u z) * D i z) x
      = (∑' w, (heat s (w + unitStep i) - heat s w) * (u (x - w) * D i (x - w - unitStep i)))
        + ∑' w, heat s w * (u (x - w) * (D i (x - w - unitStep i) - D i (x - w))) := by
    intro i
    have a := (bsum (habs' hk hs (unitStep i)) fun w => prod (x - w) (x - w - unitStep i) i).1
    have b := (bsum (habs hk hs) fun w => prod (x - w) (x - w) i).1
    have A := (bsum (habs hk hs) fun w => prod (x - w + unitStep i) (x - w) i).1
    have e1 : (∑' z, heat s z * (u (x - z + unitStep i) * D i (x - z)))
        = ∑' w, heat s (w + unitStep i) * (u (x - w) * D i (x - w - unitStep i)) := by
      rw [← (Equiv.addRight (unitStep i)).tsum_eq]
      refine tsum_congr fun w => ?_
      rw [Equiv.coe_addRight, show x - (w + unitStep i) + unitStep i = x - w by abel,
        show x - (w + unitStep i) = x - w - unitStep i by abel]
    have h1 : hconv s (fun z => (u (z + unitStep i) - u z) * D i z) x
        = (∑' w, heat s (w + unitStep i) * (u (x - w) * D i (x - w - unitStep i)))
          - ∑' w, heat s w * (u (x - w) * D i (x - w)) := by
      rw [← e1, ← A.tsum_sub b]
      unfold hconv
      refine tsum_congr fun z => ?_
      show heat s z * ((u (x - z + unitStep i) - u (x - z)) * D i (x - z)) = _
      ring
    rw [h1, ← (c i).1.tsum_add (d i), ← a.tsum_sub b]
    refine tsum_congr fun w => ?_
    ring
  have zero : ∑ i, ∑' w, heat s w * (u (x - w) * (D i (x - w - unitStep i) - D i (x - w))) = 0 := by
    rw [← Summable.tsum_finsetSum fun i _ => d i]
    refine (tsum_congr fun w => ?_).trans tsum_zero
    have : ∑ i, (D i (x - w - unitStep i) - D i (x - w)) = 0 := by
      have h := hdiv (x - w)
      unfold divg at h
      rw [Finset.sum_sub_distrib] at h ⊢
      linarith
    rw [← Finset.mul_sum, ← Finset.mul_sum, this, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, zero, add_zero, Fin.sum_univ_two]
  have b : ∀ i : Fin 2,
      |∑' w, (heat s (w + unitStep i) - heat s w) * (u (x - w) * D i (x - w - unitStep i))| ≤ K * (U * M) :=
    fun i => (c i).2.trans (mul_le_mul_of_nonneg_right (hD i).2 (mul_nonneg hU hM))
  refine (abs_add_le _ _).trans ?_
  linarith [b 0, b 1]

lemma pointwise (ξ : ℝ) (m : ℤ) (h : |ξ| ≤ 1 / 2) : 0 ≤ ξ * m + (m : ℝ) ^ 2 / 2 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have h2 : |ξ * m| ≤ 1 / 2 * |(m : ℝ)| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have h3 : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith
  linarith [neg_abs_le (ξ * m)]

lemma toC_add' (a b : Z2) : toC (a + b) = toC a + toC b := by
  apply Complex.ext <;> simp [toC]

/-- The expansion identity averaged, for one choice of the shift. -/
lemma half (hk : heatKernelFacts) (hs : 0 ≤ s) {K : ℝ}
    (hD : ∀ i : Fin 2, Summable (fun x : Z2 => |heat s (x + unitStep i) - heat s x|) ∧
      ∑' x : Z2, |heat s (x + unitStep i) - heat s x| ≤ K)
    {p : Z2} {γ θ : ℂ} {c0 : ℝ} {A : Fin 2 → Z2 → ℝ} {g : Z2 → ℝ} (d : HeatData p γ θ c0 A g)
    {B : ℝ} (hB : SupB A g B) (x y n : Z2) (t : ℂ) (ht : t = toC n - γ * (starRingEnd ℂ) (toC y))
    (h1 : ‖t‖ ≤ 1) :
    -(‖t‖ ^ 2 / 2) - 7 * B ^ 2 * ((|(y 0 : ℝ)| + |(y 1 : ℝ)|) * K)
      ≤ t.re * hconv s (xiF A g 0) x + t.im * hconv s (xiF A g 1) x := by
  obtain ⟨h0, hsum⟩ := hk.2.2.1 s hs
  have hK : 0 ≤ K := (tsum_nonneg fun _ => abs_nonneg _).trans (hD 0).2
  have hB1 : 1 ≤ B := by
    linarith [hB 0 0 0 0, abs_nonneg (A 0 0), abs_nonneg (gradF g 0 0)]
  have hA : ∀ i z, |A i z| ≤ B := fun i z => by
    linarith [hB i 0 z 0, abs_nonneg (gradF g 0 0)]
  have hG : ∀ i z, |gradF g i z| ≤ B := fun i z => by
    linarith [hB 0 i 0 z, abs_nonneg (A 0 0)]
  set Y := |(y 0 : ℝ)| + |(y 1 : ℝ)| with hY
  have hY0 : 0 ≤ Y := add_nonneg (abs_nonneg _) (abs_nonneg _)
  set τ : Fin 2 → ℝ := ![t.re, t.im] with hτ
  have hτ1 : ∀ i, |τ i| ≤ 1 := fun i => by
    fin_cases i
    · exact (Complex.abs_re_le_norm t).trans h1
    · exact (Complex.abs_im_le_norm t).trans h1
  have int : ∀ (i : Fin 2) (z : Z2), ∃ m : ℤ, A i (z + y) - A i z + τ i = m := by
    intro i z
    have e : θ + γ * (starRingEnd ℂ) (toC (z + y))
        = (θ + γ * (starRingEnd ℂ) (toC z)) + γ * (starRingEnd ℂ) (toC y) := by
      rw [toC_add', map_add]
      ring
    have en : t + γ * (starRingEnd ℂ) (toC y) = toC n := by rw [ht]; ring
    fin_cases i
    · obtain ⟨a, ha⟩ := (d.frac (z + y)).1
      obtain ⟨b, hb⟩ := (d.frac z).1
      refine ⟨a - b + n 0, ?_⟩
      have er := congrArg Complex.re en
      rw [Complex.add_re, show (toC n).re = (n 0 : ℝ) by simp [toC]] at er
      simp only [e, Complex.add_re] at ha
      simp only [Complex.add_re] at hb
      push_cast
      show A 0 (z + y) - A 0 z + t.re = _
      linarith
    · obtain ⟨a, ha⟩ := (d.frac (z + y)).2
      obtain ⟨b, hb⟩ := (d.frac z).2
      refine ⟨a - b + n 1, ?_⟩
      have er := congrArg Complex.im en
      rw [Complex.add_im, show (toC n).im = (n 1 : ℝ) by simp [toC]] at er
      simp only [e, Complex.add_im] at ha
      simp only [Complex.add_im] at hb
      push_cast
      show A 1 (z + y) - A 1 z + t.im = _
      linarith
  let Q : Fin 2 → Z2 → ℝ := fun i z => A i z ^ 2 / 2
  let P : Fin 2 → Z2 → ℝ := fun i z => gradF g i z * A i z
  let u : Z2 → ℝ := fun z => g z - g (z + y)
  let D : Fin 2 → Z2 → ℝ := fun i z => A i (z + y)
  have hQ : ∀ i z, |Q i z| ≤ B ^ 2 / 2 := fun i z => by
    have := pow_le_pow_left₀ (abs_nonneg _) (hA i z) 2
    rw [sq_abs] at this
    rw [abs_of_nonneg (by positivity : 0 ≤ Q i z)]
    exact div_le_div_of_nonneg_right this (by norm_num)
  have hP : ∀ i z, |P i z| ≤ B ^ 2 := fun i z => by
    rw [abs_mul, sq]
    exact mul_le_mul (hG i z) (hA i z) (abs_nonneg _) (by linarith)
  have hu : ∀ z, |u z| ≤ Y * B := fun z => by
    rw [abs_sub_comm]
    exact anyStep g B (fun i w => hG i w) z y
  have hDiv : ∀ z, divg D z = 0 := fun z => by
    rw [← d.sol (z + y)]
    unfold divg
    refine Finset.sum_congr rfl fun i _ => ?_
    show A i (z + y) - A i (z - unitStep i + y) = _
    rw [show z - unitStep i + y = z + y - unitStep i by abel]
  have hxi : ∀ i z, |xiF A g i z| ≤ 1 / 2 := d.small
  set H : Fin 2 → ℝ := fun i => hconv s (fun z => (u (z + unitStep i) - u z) * D i z) x with hH
  have moved : ∀ (f : Z2 → ℝ) (M : ℝ), (∀ z, |f z| ≤ M) →
      HasSum (fun z => heat s z * f (x - z + y)) (hconv s f (x + y)) := fun f M hf => by
    refine (summ hk hs hf (x + y)).hasSum.congr_fun fun z => ?_
    rw [sub_add_eq_add_sub]
  have still : ∀ (f : Z2 → ℝ) (M : ℝ), (∀ z, |f z| ≤ M) →
      HasSum (fun z => heat s z * f (x - z)) (hconv s f x) := fun f M hf => (summ hk hs hf x).hasSum
  have HT : ∀ i, HasSum (fun z => heat s z * (xiF A g i (x - z) * (A i (x - z + y) - A i (x - z) + τ i)
        + (A i (x - z + y) - A i (x - z) + τ i) ^ 2 / 2))
      ((hconv s (Q i) (x + y) - hconv s (Q i) x) + (hconv s (P i) (x + y) - hconv s (P i) x) + H i
        + τ i * (hconv s (A i) (x + y) - hconv s (A i) x) + τ i * hconv s (xiF A g i) x
        + τ i ^ 2 / 2) := by
    intro i
    have hbd : ∀ z, |(u (z + unitStep i) - u z) * D i z| ≤ (Y * B + Y * B) * B := fun z => by
      rw [abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hu _) (hu _))) (hA _ _) (abs_nonneg _)
        (add_nonneg (mul_nonneg hY0 (by linarith)) (mul_nonneg hY0 (by linarith)))
    have hc : HasSum (fun z => heat s z * (τ i ^ 2 / 2)) (τ i ^ 2 / 2) := by
      simpa only [one_mul] using hsum.mul_right (τ i ^ 2 / 2)
    have all := ((((((moved _ _ (hQ i)).sub (still _ _ (hQ i))).add
      ((moved _ _ (hP i)).sub (still _ _ (hP i)))).add (still _ _ hbd)).add
      (((moved _ _ (hA i)).sub (still _ _ (hA i))).mul_left (τ i))).add
      ((still _ _ (hxi i)).mul_left (τ i))).add hc
    refine all.congr_fun fun z => ?_
    simp only [Q, P, u, D, xiF, gradF]
    rw [add_right_comm (x - z) (unitStep i) y]
    ring
  have nonneg := hasSum_le (fun z => ?_) hasSum_zero (hasSum_sum (s := Finset.univ) fun i _ => HT i)
  swap
  · rw [← Finset.mul_sum]
    refine mul_nonneg (h0 z) (Finset.sum_nonneg fun i _ => ?_)
    obtain ⟨m, hm⟩ := int i (x - z)
    rw [hm]
    exact pointwise _ m (hxi _ _)
  rw [Fin.sum_univ_two] at nonneg
  have eQ : ∀ i, hconv s (Q i) (x + y) - hconv s (Q i) x ≤ Y * (B ^ 2 / 2 * K) := fun i =>
    (le_abs_self _).trans (conv_shift hk hs hD (hQ i) x y)
  have eP : ∀ i, hconv s (P i) (x + y) - hconv s (P i) x ≤ Y * (B ^ 2 * K) := fun i =>
    (le_abs_self _).trans (conv_shift hk hs hD (hP i) x y)
  have eA : ∀ i, τ i * (hconv s (A i) (x + y) - hconv s (A i) x) ≤ Y * (B ^ 2 * K) := fun i => by
    have a := conv_shift hk hs hD (hA i) x y
    have b : |τ i * (hconv s (A i) (x + y) - hconv s (A i) x)| ≤ 1 * (Y * (B * K)) := by
      rw [abs_mul]
      exact mul_le_mul (hτ1 i) a (abs_nonneg _) zero_le_one
    have c : B * K ≤ B ^ 2 * K := mul_le_mul_of_nonneg_right (by nlinarith) hK
    rw [one_mul] at b
    exact (le_abs_self _).trans (b.trans (mul_le_mul_of_nonneg_left c hY0))
  have eH : H 0 + H 1 ≤ 2 * (K * (Y * B * B)) := by
    have a := parts hk hs hD D hDiv u hu (fun i z => hA i (z + y)) x
    rw [Fin.sum_univ_two] at a
    exact (le_abs_self _).trans a
  have hsq : τ 0 ^ 2 + τ 1 ^ 2 = ‖t‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    rfl
  show _ ≤ τ 0 * hconv s (xiF A g 0) x + τ 1 * hconv s (xiF A g 1) x
  linarith [eQ 0, eQ 1, eP 0, eP 1, eA 0, eA 1]

end G5bShift

open G5bShift in
theorem shiftAverage_of (hk : heatKernelFacts) (hd : heatDiff) : shiftAverage := by
  obtain ⟨K, hK⟩ := hd
  have hK0 : 0 ≤ K := by
    have h := ((hK 1 one_pos 0).1).2
    rw [Real.sqrt_one, div_one] at h
    exact (tsum_nonneg fun _ => abs_nonneg _).trans h
  refine ⟨max 1 (28 * K), fun p γ θ c0 A g d B hB s hs y n hne h1 i x => ?_⟩
  have hs0 : 0 < s := by linarith
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have hD := fun j => (hK s hs0 j).1
  set t := toC n - γ * (starRingEnd ℂ) (toC y) with ht
  have ht0 : 0 < ‖t‖ := norm_pos_iff.2 hne
  have q1 := half hk hs0.le hD d hB x y n t ht h1
  have q2 := half hk hs0.le hD d hB x (-y) (-n) (-t) (by
    have e : ∀ w : Z2, toC (-w) = -toC w := fun w => by apply Complex.ext <;> simp [toC]
    rw [e, e, map_neg, ht]
    ring) (by rwa [norm_neg])
  have q3 := half hk hs0.le hD d hB x ![y 1, -y 0] ![-n 1, n 0] (I * t) (by
    have e1 : toC ![-n 1, n 0] = I * toC n := by apply Complex.ext <;> simp [toC]
    have e2 : (starRingEnd ℂ) (toC ![y 1, -y 0]) = I * (starRingEnd ℂ) (toC y) := by
      apply Complex.ext <;> simp [toC]
    rw [e1, e2, ht]
    ring) (by rwa [norm_mul, Complex.norm_I, one_mul])
  have q4 := half hk hs0.le hD d hB x ![-y 1, y 0] ![n 1, -n 0] (-(I * t)) (by
    have e1 : toC ![n 1, -n 0] = -(I * toC n) := by apply Complex.ext <;> simp [toC]
    have e2 : (starRingEnd ℂ) (toC ![-y 1, y 0]) = -(I * (starRingEnd ℂ) (toC y)) := by
      apply Complex.ext <;> simp [toC]
    rw [e1, e2, ht]
    ring) (by rwa [norm_neg, norm_mul, Complex.norm_I, one_mul])
  set Y := |(y 0 : ℝ)| + |(y 1 : ℝ)| with hY
  have y2 : |((-y) 0 : ℝ)| + |((-y) 1 : ℝ)| = Y := by simp [hY]
  have y3 : |((![y 1, -y 0] : Z2) 0 : ℝ)| + |((![y 1, -y 0] : Z2) 1 : ℝ)| = Y := by simp [hY, add_comm]
  have y4 : |((![-y 1, y 0] : Z2) 0 : ℝ)| + |((![-y 1, y 0] : Z2) 1 : ℝ)| = Y := by simp [hY, add_comm]
  rw [y2, norm_neg] at q2
  rw [y3, norm_mul, Complex.norm_I, one_mul] at q3
  rw [y4, norm_neg, norm_mul, Complex.norm_I, one_mul] at q4
  simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add, neg_neg] at q2 q3 q4
  have hYn : Y ≤ 2 * ‖toC y‖ := by
    have a := Complex.abs_re_le_norm (toC y)
    have b := Complex.abs_im_le_norm (toC y)
    rw [show (toC y).re = (y 0 : ℝ) by simp [toC]] at a
    rw [show (toC y).im = (y 1 : ℝ) by simp [toC]] at b
    linarith
  set E := 14 * K * B ^ 2 * ‖toC y‖ / Real.sqrt s with hE
  have hE0 : 0 ≤ E := by positivity
  have hEb : 7 * B ^ 2 * (Y * (K / Real.sqrt s)) ≤ E := by
    have : 7 * B ^ 2 * (Y * (K / Real.sqrt s)) ≤ 7 * B ^ 2 * (2 * ‖toC y‖ * (K / Real.sqrt s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hYn (div_nonneg hK0 hr.le)) (by positivity)
    refine this.trans (le_of_eq ?_)
    rw [hE]
    ring
  set v0 := hconv s (xiF A g 0) x
  set v1 := hconv s (xiF A g 1) x
  have P : |t.re * v0 + t.im * v1| ≤ ‖t‖ ^ 2 / 2 + E := abs_le.2 ⟨by linarith, by linarith⟩
  have R : |-t.im * v0 + t.re * v1| ≤ ‖t‖ ^ 2 / 2 + E := abs_le.2 ⟨by linarith, by linarith⟩
  have hsq : ‖t‖ ^ 2 = t.re * t.re + t.im * t.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have fin : ∀ v a b : ℝ, |a| ≤ ‖t‖ → |b| ≤ ‖t‖ → ∀ P' R' : ℝ, |P'| ≤ ‖t‖ ^ 2 / 2 + E →
      |R'| ≤ ‖t‖ ^ 2 / 2 + E → v * ‖t‖ ^ 2 = a * P' + b * R' → |v| ≤ ‖t‖ + 2 * E / ‖t‖ := by
    intro v a b ha hb P' R' hP' hR' e
    have h2 : |v| * ‖t‖ ^ 2 ≤ ‖t‖ * (‖t‖ ^ 2 / 2 + E) + ‖t‖ * (‖t‖ ^ 2 / 2 + E) := by
      rw [← abs_of_nonneg (sq_nonneg ‖t‖), ← abs_mul, e, abs_of_nonneg (sq_nonneg ‖t‖)]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul ha hP' (abs_nonneg _) ht0.le
      · rw [abs_mul]; exact mul_le_mul hb hR' (abs_nonneg _) ht0.le
    refine le_of_mul_le_mul_right (h2.trans (le_of_eq ?_)) (pow_pos ht0 2)
    field_simp
    ring
  have hre := Complex.abs_re_le_norm t
  have him := Complex.abs_im_le_norm t
  have bound : |hconv s (xiF A g i) x| ≤ ‖t‖ + 2 * E / ‖t‖ := by
    fin_cases i
    · refine fin v0 t.re (-t.im) hre (by rwa [abs_neg]) _ _ P R ?_
      rw [hsq]; ring
    · refine fin v1 t.im t.re him hre _ _ P R ?_
      rw [hsq]; ring
  refine bound.trans ?_
  have e : 2 * E / ‖t‖ = 28 * K * (B ^ 2 * ‖toC y‖ / (Real.sqrt s * ‖t‖)) := by
    rw [hE]
    field_simp
    ring
  rw [e, mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)

end FinalRotors

#print axioms FinalRotors.shiftAverage_of
