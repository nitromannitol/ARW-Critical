/-
The formula for the remainder `R_i` and for the increments of the slopes `D_k`, derived from the
mass balance for each sample. The proof is algebra: the discrete Laplacian of the Green kernel
`G` is a Dirac mass, that of the kernel `a` is a difference of two Dirac masses, and a function
on `0, ..., n + 1` which vanishes at both ends and has zero second differences is zero.
-/
import ArwInterface.ConsPieces

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwInterface

open Process

/-- Below the diagonal the Green kernel is linear in the first index. -/
private lemma G_lo (n k j : ℕ) (h : k ≤ j) :
    G n k j = 2 * k * ((n : ℝ) + 1 - j) / ((n : ℝ) + 1) := by
  have h' : (k : ℝ) ≤ j := Nat.cast_le.2 h
  rw [G, min_eq_left h', max_eq_right h']

/-- Above the diagonal the Green kernel is linear in the first index. -/
private lemma G_hi (n k j : ℕ) (h : j ≤ k) :
    G n k j = 2 * j * ((n : ℝ) + 1 - k) / ((n : ℝ) + 1) := by
  have h' : (j : ℝ) ≤ k := Nat.cast_le.2 h
  rw [G, min_eq_right h', max_eq_left h']

/-- The second difference of the Green kernel in the first index is `-2` on the diagonal and
zero elsewhere. -/
private lemma lapG (n k j : ℕ) :
    G n (k + 1 + 1) j + G n k j - 2 * G n (k + 1) j = if j = k + 1 then -2 else 0 := by
  have hL : (n : ℝ) + 1 ≠ 0 := by positivity
  rcases lt_trichotomy j (k + 1) with h | rfl | h
  · rw [G_hi n (k + 1 + 1) j (by omega), G_hi n k j (by omega), G_hi n (k + 1) j (by omega),
      ite_eq_right (by omega : ¬ j = k + 1)]
    push_cast
    ring
  · rw [G_hi n (k + 1 + 1) (k + 1) (by omega), G_lo n k (k + 1) (by omega),
      G_lo n (k + 1) (k + 1) le_rfl, ite_eq_left rfl]
    push_cast
    have e : (2 : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) + 1) = 2 := by
      rw [mul_div_assoc, div_self hL, mul_one]
    linear_combination -e
  · rw [G_lo n (k + 1 + 1) j (by omega), G_lo n k j (by omega), G_lo n (k + 1) j (by omega),
      ite_eq_right (by omega : ¬ j = k + 1)]
    push_cast
    ring

/-- The second difference of the kernel `a` in the first index. -/
private lemma lapA (n k j : ℕ) :
    a n (k + 1 + 1) j + a n k j - 2 * a n (k + 1) j
      = (if j = k + 1 + 1 then 1 else 0) - (if j = k then 1 else 0) := by
  have hl : 2 * ((k + 1 + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) + 2 * (k : ℝ) / ((n : ℝ) + 1)
      - 2 * (2 * ((k + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) = 0 := by
    push_cast
    ring
  simp only [a]
  split_ifs <;> first | omega | linarith

/-- The second difference of `m` is `-2`. -/
private lemma lapM (n k : ℕ) : m n (k + 1 + 1) + m n k - 2 * m n (k + 1) = -2 := by
  simp only [m]
  push_cast
  ring

/-- Second differences commute with summation against a kernel. -/
private lemma lap_sum (K : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (s : Finset ℕ) (k : ℕ) :
    ∑ j ∈ s, K (k + 1 + 1) j * x j + ∑ j ∈ s, K k j * x j - 2 * ∑ j ∈ s, K (k + 1) j * x j
      = ∑ j ∈ s, (K (k + 1 + 1) j + K k j - 2 * K (k + 1) j) * x j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma sumG (n : ℕ) (x : ℕ → ℝ) {k : ℕ} (hk : k + 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (G n (k + 1 + 1) j + G n k j - 2 * G n (k + 1) j) * x j
      = -2 * x (k + 1) := by
  simp only [lapG, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.2 ⟨by omega, hk⟩)]

private lemma sumA (n : ℕ) (x : ℕ → ℝ) (h0 : x 0 = 0) (hL : x (n + 1) = 0) {k : ℕ}
    (hk : k + 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (a n (k + 1 + 1) j + a n k j - 2 * a n (k + 1) j) * x j
      = x (k + 1 + 1) - x k := by
  simp only [lapA, sub_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  congr 1
  · by_cases h : k + 1 + 1 ∈ Finset.Icc 1 n
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, show k + 1 + 1 = n + 1 by rw [Finset.mem_Icc] at h; omega, hL]
  · by_cases h : k ∈ Finset.Icc 1 n
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, show k = 0 by rw [Finset.mem_Icc] at h; omega, h0]

/-- A function on `0, ..., n + 1` which vanishes at both ends and has zero second differences
vanishes everywhere. -/
private lemma uniq (n : ℕ) (f : ℕ → ℝ) (h0 : f 0 = 0) (hL : f (n + 1) = 0)
    (hd : ∀ k, k + 1 ≤ n → f (k + 1 + 1) + f k - 2 * f (k + 1) = 0) :
    ∀ i ≤ n + 1, f i = 0 := by
  have lin : ∀ k ≤ n, f k = k * f 1 ∧ f (k + 1) = ((k : ℝ) + 1) * f 1 := by
    intro k
    induction k with
    | zero => intro _; simp [h0]
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨by rw [h2, Nat.cast_add_one], ?_⟩
      rw [Nat.cast_add_one]
      linear_combination hd k (by omega) - h1 + 2 * h2
  have h1 : f 1 = 0 := by
    have : ((n : ℝ) + 1) * f 1 = 0 := by rw [← (lin n le_rfl).2, hL]
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  intro i hi
  rcases Nat.lt_or_ge i (n + 1) with h | h
  · rw [(lin i (by omega)).1, h1, mul_zero]
  · rw [show i = n + 1 by omega, hL]

/-- The formula for the remainder, for real sequences: if `u` and `M` vanish at the two ends
and the balance equation holds at the inner sites, then the remainder built from `u`, `H` and
`M` is the Green kernel applied to `e`. -/
private lemma key (n : ℕ) (u H M e : ℕ → ℝ) (hu0 : u 0 = 0) (huL : u (n + 1) = 0)
    (hM0 : M 0 = 0) (hML : M (n + 1) = 0)
    (hbal : ∀ i ∈ Finset.Icc 1 n, -(1 / 2 : ℝ) * (u (i + 1) + u (i - 1) - 2 * u i)
      = H i + e i + (1 / 2) * (M (i - 1) - M (i + 1))) :
    ∀ i ≤ n + 1, u i - m n i - ∑ j ∈ Finset.Icc 1 n, G n i j * (H j - 1)
      - ∑ j ∈ Finset.Icc 1 n, a n i j * M j = ∑ j ∈ Finset.Icc 1 n, G n i j * e j := by
  have hL : (n : ℝ) + 1 ≠ 0 := by positivity
  have z0 : ∀ x : ℕ → ℝ, ∑ j ∈ Finset.Icc 1 n, G n 0 j * x j = 0 := fun x =>
    Finset.sum_eq_zero fun j _ => by rw [G_lo n 0 j j.zero_le]; simp
  have zL : ∀ x : ℕ → ℝ, ∑ j ∈ Finset.Icc 1 n, G n (n + 1) j * x j = 0 := fun x =>
    Finset.sum_eq_zero fun j hj => by
      have := (Finset.mem_Icc.1 hj).2
      rw [G_hi n (n + 1) j (by omega), Nat.cast_add_one]
      ring
  have a0 : ∑ j ∈ Finset.Icc 1 n, a n 0 j * M j = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have := (Finset.mem_Icc.1 hj).1
      rw [a, ite_eq_right (by omega : ¬ j < 0), ite_eq_right (by omega : ¬ j = 0), Nat.cast_zero]
      ring
  have aL : ∑ j ∈ Finset.Icc 1 n, a n (n + 1) j * M j = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have := (Finset.mem_Icc.1 hj).2
      rw [a, ite_eq_left (by omega : j < n + 1), ite_eq_right (by omega : ¬ j = n + 1), Nat.cast_add_one,
        mul_div_assoc, div_self hL]
      ring
  refine fun i hi => sub_eq_zero.1 (uniq n (fun i => u i - m n i
    - ∑ j ∈ Finset.Icc 1 n, G n i j * (H j - 1) - ∑ j ∈ Finset.Icc 1 n, a n i j * M j
    - ∑ j ∈ Finset.Icc 1 n, G n i j * e j) ?_ ?_ ?_ i hi)
  · rw [hu0, z0, z0, a0]
    simp [m]
  · rw [huL, zL, zL, aL]
    simp [m]
  · intro k hk
    have hb := hbal (k + 1) (Finset.mem_Icc.2 ⟨by omega, hk⟩)
    rw [Nat.add_sub_cancel] at hb
    have gH := lap_sum (G n) (fun j => H j - 1) (Finset.Icc 1 n) k
    have gA := lap_sum (a n) M (Finset.Icc 1 n) k
    have gE := lap_sum (G n) e (Finset.Icc 1 n) k
    rw [sumG n (fun j => H j - 1) hk] at gH
    rw [sumG n e hk] at gE
    rw [sumA n M hM0 hML hk] at gA
    linear_combination (-2) * hb - lapM n k - gH - gA - gE

/-- The increments of the slopes, for real sequences: if `R` is the Green kernel applied to `e`,
then the change of the slope between `k` and `l` is `-2` times the sum of `e` over `(k, l]`. -/
private lemma slopes (n : ℕ) (R e : ℕ → ℝ)
    (hR : ∀ i ≤ n + 1, R i = ∑ j ∈ Finset.Icc 1 n, G n i j * e j) (k l : ℕ) (hkl : k ≤ l)
    (hln : l ≤ n) :
    (R (l + 1) - R l) - (R (k + 1) - R k) = -2 * ∑ j ∈ Finset.Ioc k l, e j := by
  have step : ∀ i, i + 1 ≤ n → (R (i + 1 + 1) - R (i + 1)) - (R (i + 1) - R i)
      = -2 * e (i + 1) := by
    intro i hi
    have g := lap_sum (G n) e (Finset.Icc 1 n) i
    rw [sumG n e hi, ← hR (i + 1 + 1) (by omega), ← hR i (by omega),
      ← hR (i + 1) (by omega)] at g
    linear_combination g
  revert hln
  induction l, hkl using Nat.le_induction with
  | base => intro _; simp
  | succ l hkl ih =>
    intro hln
    rw [Finset.sum_Ioc_succ_top hkl]
    linear_combination ih (by omega) + step l (by omega)

/-- For each sample of the almost sure event of the basic facts and the balance equation, the
remainder `R_i` is the Green kernel applied to `ξ - η`, and the slopes increase by `-2` times
the sum of `ξ - η`. -/
theorem BalancePiece_holds : BalancePiece := by
  intro Φ hB hB1 n
  filter_upwards [(hB n).2.2.2, hB1 n] with ω hω hbal
  have hs : ∀ i, i ∉ Finset.Icc 1 n → Φ.u n i ω = 0 := fun i hi => (hω.1 i hi).1
  have h0 : 0 ∉ Finset.Icc 1 n := by rw [Finset.mem_Icc]; omega
  have hL : n + 1 ∉ Finset.Icc 1 n := by rw [Finset.mem_Icc]; omega
  have hM : ∀ i, i ∉ Finset.Icc 1 n → (Φ.M n i ω : ℝ) = 0 := fun i hi => by
    simp only [Process.M, hs i hi, Finset.range_zero, Finset.sum_empty, Int.cast_zero]
  have hR : ∀ i ≤ n + 1, Φ.R n i ω
      = ∑ j ∈ Finset.Icc 1 n, G n i j * ((Φ.xi n j ω : ℝ) - Φ.eta n j ω) :=
    key n (fun i => (Φ.u n i ω : ℝ)) (fun j => (Φ.H n j ω : ℝ)) (fun j => (Φ.M n j ω : ℝ))
      (fun j => (Φ.xi n j ω : ℝ) - Φ.eta n j ω) (by simp [hs 0 h0]) (by simp [hs _ hL])
      (hM 0 h0) (hM _ hL) fun i hi => by rw [hbal i hi]; ring
  refine ⟨hbal, hR, fun k l hkl hln => ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact slopes n (fun i => Φ.R n i ω) (fun j => (Φ.xi n j ω : ℝ) - Φ.eta n j ω) hR k l
    hkl.le hln

end ArwInterface
