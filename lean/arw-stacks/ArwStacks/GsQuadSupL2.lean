/-
`QuadSupL2` of `GoodScaleCut.lean`: on a cube the square of a quadratic polynomial at any point is
at most a constant times its mean square (l.564-567).

The polynomial is expanded in products of the three orthogonal polynomials of degree at most two
of a discrete interval, so that no constant depends on the side of the cube.
-/
import ArwStacks.GoodScaleCut

open ArwMonotonicity ArwDensity
open scoped Classical

namespace ArwStacks

open GoodScaleCut

/-- The orthogonal polynomials of `{0, ..., m-1}`, in the centred variable. -/
private noncomputable def op (m : ℕ) (j : Fin 3) (s : ℝ) : ℝ :=
  ![1, s, s ^ 2 - ((m : ℝ) ^ 2 - 1) / 12] j

/-- The point `t`, centred. -/
private noncomputable def cen (m t : ℕ) : ℝ := (t : ℝ) - ((m : ℝ) - 1) / 2

private lemma sum_quartic (a0 a1 a2 a3 a4 : ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range n, (a0 + a1 * t + a2 * (t : ℝ) ^ 2 + a3 * (t : ℝ) ^ 3 + a4 * (t : ℝ) ^ 4)
      = a0 * n + a1 * (n * (n - 1) / 2) + a2 * ((n - 1) * n * (2 * n - 1) / 6)
        + a3 * (n * (n - 1) / 2) ^ 2
        + a4 * (n * (n - 1) * (2 * n - 1) * (3 * n ^ 2 - 3 * n - 1) / 30) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_of_quartic (m : ℕ) (f : ℕ → ℝ) (a0 a1 a2 a3 a4 r : ℝ)
    (hf : ∀ t : ℕ, f t
      = a0 + a1 * t + a2 * (t : ℝ) ^ 2 + a3 * (t : ℝ) ^ 3 + a4 * (t : ℝ) ^ 4)
    (hr : a0 * m + a1 * (m * (m - 1) / 2) + a2 * ((m - 1) * m * (2 * m - 1) / 6)
        + a3 * (m * (m - 1) / 2) ^ 2
        + a4 * (m * (m - 1) * (2 * m - 1) * (3 * m ^ 2 - 3 * m - 1) / 30) = r) :
    ∑ t ∈ Finset.range m, f t = r := by
  rw [Finset.sum_congr rfl fun t _ => hf t, sum_quartic, hr]

private lemma op_orth (m : ℕ) (j l : Fin 3) (h : j ≠ l) :
    ∑ t ∈ Finset.range m, op m j (cen m t) * op m l (cen m t) = 0 := by
  set c : ℝ := ((m : ℝ) - 1) / 2 with hc
  set v : ℝ := ((m : ℝ) ^ 2 - 1) / 12 with hv
  have h01 : ∑ t ∈ Finset.range m, op m 0 (cen m t) * op m 1 (cen m t) = 0 :=
    sum_of_quartic m _ (-c) 1 0 0 0 0 (fun t => by simp [op, cen, hc]; ring) (by rw [hc]; ring)
  have h02 : ∑ t ∈ Finset.range m, op m 0 (cen m t) * op m 2 (cen m t) = 0 :=
    sum_of_quartic m _ (c ^ 2 - v) (-2 * c) 1 0 0 0 (fun t => by simp [op, cen, hc, hv]; ring)
      (by rw [hc, hv]; ring)
  have h12 : ∑ t ∈ Finset.range m, op m 1 (cen m t) * op m 2 (cen m t) = 0 :=
    sum_of_quartic m _ (v * c - c ^ 3) (3 * c ^ 2 - v) (-3 * c) 1 0 0
      (fun t => by simp [op, cen, hc, hv]; ring) (by rw [hc, hv]; ring)
  have comm : ∀ a b : Fin 3, ∑ t ∈ Finset.range m, op m a (cen m t) * op m b (cen m t)
      = ∑ t ∈ Finset.range m, op m b (cen m t) * op m a (cen m t) := fun a b =>
    Finset.sum_congr rfl fun t _ => mul_comm _ _
  fin_cases j <;> fin_cases l
  exacts [absurd rfl h, h01, h02, (comm _ _).trans h01, absurd rfl h, h12,
    (comm _ _).trans h02, (comm _ _).trans h12, absurd rfl h]

/-- A value of one of the polynomials against its square sum, uniformly in `m`. -/
private lemma op_sup (m t : ℕ) (ht : t < m) (j : Fin 3) :
    (m : ℝ) * op m j (cen m t) ^ 2 ≤ 8 * ∑ s ∈ Finset.range m, op m j (cen m s) ^ 2 := by
  set c : ℝ := ((m : ℝ) - 1) / 2 with hc
  set v : ℝ := ((m : ℝ) ^ 2 - 1) / 12 with hv
  have h1 : ∑ s ∈ Finset.range m, op m 1 (cen m s) ^ 2 = m * ((m : ℝ) ^ 2 - 1) / 12 :=
    sum_of_quartic m _ (c ^ 2) (-2 * c) 1 0 0 _ (fun t => by simp [op, cen, hc]; ring)
      (by rw [hc]; ring)
  have h2 : ∑ s ∈ Finset.range m, op m 2 (cen m s) ^ 2
      = m * ((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 - 4) / 180 :=
    sum_of_quartic m _ (c ^ 4 - 2 * v * c ^ 2 + v ^ 2) (4 * v * c - 4 * c ^ 3)
      (6 * c ^ 2 - 2 * v) (-4 * c) 1 _ (fun t => by simp [op, cen, hc, hv]; ring)
      (by rw [hc, hv]; ring)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have htm : (t : ℝ) ≤ m - 1 := by
    have : (t : ℝ) + 1 ≤ m := by exact_mod_cast ht
    linarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hsq : cen m t ^ 2 ≤ c ^ 2 := by
    unfold cen
    rw [hc]
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 htm)]
  fin_cases j
  · simp [op]
    linarith
  · change (m : ℝ) * cen m t ^ 2 ≤ 8 * ∑ s ∈ Finset.range m, op m 1 (cen m s) ^ 2
    rw [h1]
    refine (mul_le_mul_of_nonneg_left hsq (by linarith)).trans ?_
    rw [hc]
    nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans hm1) (sub_nonneg.2 hm1))
      (show (0 : ℝ) ≤ 5 * m + 11 by linarith)]
  · change (m : ℝ) * (cen m t ^ 2 - v) ^ 2 ≤ 8 * ∑ s ∈ Finset.range m, op m 2 (cen m s) ^ 2
    rw [h2]
    rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | h3
    · obtain rfl : t = 0 := by omega
      norm_num [cen, hv]
    · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> norm_num [cen, hv]
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast h3
    have hv0 : 0 ≤ v := by rw [hv]; nlinarith
    have habs : (cen m t ^ 2 - v) ^ 2 ≤ (2 * v) ^ 2 := by
      have hcv : c ^ 2 ≤ 3 * v := by rw [hc, hv]; nlinarith
      exact sq_le_sq' (by nlinarith [sq_nonneg (cen m t)]) (by linarith)
    refine (mul_le_mul_of_nonneg_left habs (by linarith)).trans ?_
    have h9 : 0 ≤ (m : ℝ) * ((m : ℝ) ^ 2 - 1) := by
      exact mul_nonneg (by linarith) (by nlinarith)
    have h10 : 0 ≤ (m : ℝ) ^ 2 - 9 := by nlinarith
    rw [hv]
    nlinarith [mul_nonneg h9 h10]

/-- The coefficients of `(c + s) ^ n` in the three polynomials. -/
private noncomputable def bco (m : ℕ) (c : ℝ) (n : ℕ) : Fin 3 → ℝ :=
  if n = 0 then ![1, 0, 0] else if n = 1 then ![c, 1, 0]
  else ![c ^ 2 + ((m : ℝ) ^ 2 - 1) / 12, 2 * c, 1]

private lemma pow_expand (m : ℕ) (c s : ℝ) (n : ℕ) (hn : n ≤ 2) :
    (c + s) ^ n = ∑ j, bco m c n j * op m j s := by
  interval_cases n <;> simp [bco, op, Fin.sum_univ_three]; ring

/-- The product basis on the cube with corner `x0`. -/
private noncomputable def Phi {d : ℕ} (m : ℕ) (x0 : Site d) (a : Fin d → Fin 3) (x : Site d) :
    ℝ :=
  ∏ k, op m (a k) ((x k : ℝ) - x0 k - ((m : ℝ) - 1) / 2)

private lemma expand {d : ℕ} (m : ℕ) (x0 : Site d) (p : MvPolynomial (Fin d) ℝ)
    (hp : p.totalDegree ≤ 2) :
    ∃ a : (Fin d → Fin 3) → ℝ, ∀ x, peval p x = ∑ α, a α * Phi m x0 α x := by
  refine ⟨fun α => ∑ n ∈ p.support,
    p.coeff n * ∏ k, bco m ((x0 k : ℝ) + ((m : ℝ) - 1) / 2) (n k) (α k), fun x => ?_⟩
  unfold peval
  rw [MvPolynomial.eval_eq']
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hdeg : ∑ k, n k ≤ 2 := by
    have := (MvPolynomial.le_totalDegree hn).trans hp
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
  have h1 : ∀ k, (x k : ℝ) ^ n k
      = ∑ j, bco m ((x0 k : ℝ) + ((m : ℝ) - 1) / 2) (n k) j
          * op m j ((x k : ℝ) - x0 k - ((m : ℝ) - 1) / 2) := by
    intro k
    rw [← pow_expand m _ _ _ ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)).trans hdeg)]
    congr 1
    ring
  rw [Finset.prod_congr rfl fun k _ => h1 k, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.prod_mul_distrib, Phi, mul_assoc]

private lemma sum_cube {d : ℕ} (m : ℕ) (x0 : Site d) (α β : Fin d → Fin 3) :
    ∑ x ∈ ArwDensity.shift d x0 (cube d m), Phi m x0 α x * Phi m x0 β x
      = ∏ k, ∑ t ∈ Finset.range m, op m (α k) (cen m t) * op m (β k) (cen m t) := by
  have h2 : Finset.Ico (0 : ℤ) m = (Finset.range m).map Nat.castEmbedding := by
    ext t
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
    exact ⟨fun h => ⟨t.toNat, by omega, by omega⟩, by rintro ⟨n, hn, rfl⟩; omega⟩
  have h3 : ∀ k, ∑ t ∈ Finset.range m, op m (α k) (cen m t) * op m (β k) (cen m t)
      = ∑ t ∈ Finset.Ico (0 : ℤ) m, op m (α k) ((t : ℝ) - ((m : ℝ) - 1) / 2)
          * op m (β k) ((t : ℝ) - ((m : ℝ) - 1) / 2) := by
    intro k
    rw [h2, Finset.sum_map]
    simp [cen]
  rw [Finset.prod_congr rfl fun k _ => h3 k]
  unfold ArwDensity.shift cube
  rw [Finset.sum_map, ← Finset.sum_prod_piFinset (Finset.Ico (0 : ℤ) m) fun k (t : ℤ) =>
    op m (α k) ((t : ℝ) - ((m : ℝ) - 1) / 2) * op m (β k) ((t : ℝ) - ((m : ℝ) - 1) / 2)]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold Phi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp

theorem QuadSupL2_of : QuadSupL2 := by
  intro d _
  refine ⟨24 ^ d, by positivity, fun m _ x0 p hp y hy => ?_⟩
  obtain ⟨a, ha⟩ := expand m x0 p hp
  set N : (Fin d → Fin 3) → ℝ := fun α =>
    ∑ x ∈ ArwDensity.shift d x0 (cube d m), Phi m x0 α x * Phi m x0 α x with hN
  have hsq : ∑ x ∈ ArwDensity.shift d x0 (cube d m), peval p x ^ 2 = ∑ α, a α ^ 2 * N α := by
    have h1 : ∀ x, peval p x ^ 2
        = ∑ α, ∑ β, a α * a β * (Phi m x0 α x * Phi m x0 β x) := by
      intro x
      rw [ha, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single α]
    · rw [← Finset.mul_sum, sq]
    · intro β _ hβ
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hβ
      rw [← Finset.mul_sum, sum_cube, Finset.prod_eq_zero (Finset.mem_univ k)
        (op_orth m _ _ hk.symm), mul_zero]
    · simp
  have hsup : ∀ α, (m : ℝ) ^ d * Phi m x0 α y ^ 2 ≤ 8 ^ d * N α := by
    intro α
    have h1 : (m : ℝ) ^ d * Phi m x0 α y ^ 2
        = ∏ k, (m : ℝ) * op m (α k) ((y k : ℝ) - x0 k - ((m : ℝ) - 1) / 2) ^ 2 := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Phi,
        Finset.prod_pow]
    have h2 : (8 : ℝ) ^ d * N α
        = ∏ k, 8 * ∑ t ∈ Finset.range m, op m (α k) (cen m t) ^ 2 := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp only [hN, sum_cube, sq]
    rw [h1, h2]
    refine Finset.prod_le_prod₀ (fun k _ => mul_nonneg (Nat.cast_nonneg m) (sq_nonneg _))
      fun k _ => ?_
    have hyk := (mem_shift_cube x0 m y).1 hy k
    obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = y k - x0 k := ⟨(y k - x0 k).toNat, by omega⟩
    have hcen : (y k : ℝ) - x0 k - ((m : ℝ) - 1) / 2 = cen m t := by
      have h3 : (t : ℝ) = (y k : ℝ) - x0 k := by exact_mod_cast ht
      rw [cen, h3]
    rw [hcen]
    exact op_sup m t (by omega) (α k)
  rw [hsq, ha]
  have hcard : (Finset.univ : Finset (Fin d → Fin 3)).card = 3 ^ d := by simp
  calc (m : ℝ) ^ d * (∑ α, a α * Phi m x0 α y) ^ 2
      ≤ (m : ℝ) ^ d * (3 ^ d * ∑ α, (a α * Phi m x0 α y) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun α => a α * Phi m x0 α y)
        rwa [hcard, Nat.cast_pow, Nat.cast_ofNat] at h
    _ = 3 ^ d * ∑ α, a α ^ 2 * ((m : ℝ) ^ d * Phi m x0 α y ^ 2) := by
        rw [mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
    _ ≤ 3 ^ d * ∑ α, a α ^ 2 * (8 ^ d * N α) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hsup α) (sq_nonneg _)
    _ = 24 ^ d * ∑ α, a α ^ 2 * N α := by
        rw [show (24 : ℝ) = 3 * 8 by norm_num, mul_pow, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring

end ArwStacks
