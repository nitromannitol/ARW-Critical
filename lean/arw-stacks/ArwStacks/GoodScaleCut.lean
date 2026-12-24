import ArwStacks.Statements

/-!
# Quadratic approximation of the potential on many cubes of one scale

The statement `GoodScale` is reduced to seven statements.  The potential of a configuration on the
cube of side `N = 2^n` is extended to a periodic function by odd reflections; its discrete
Laplacian stays bounded by one.  A Fourier splitting into low and high frequencies, combined with
a Poincaré inequality for third differences, bounds a sum over the dyadic scales of the mean
square distance of the potential to quadratic polynomials on the cubes of each scale.  Hence on
one of the first `J` scales most cubes carry a small mean square error, and on those cubes a
local quadratic approximation at a much smaller scale upgrades the mean square bound to a bound
at every point of the inner half of the cube.
-/

open ArwMonotonicity ArwDensity
open scoped Classical

namespace ArwStacks

namespace GoodScaleCut

variable {d : ℕ}

/-- The discrete Laplacian `F - (average of F over the neighbours)`. -/
noncomputable def lap (F : Site d → ℝ) (x : Site d) : ℝ := F x - nbrAvg F x

/-- The value of a real polynomial in `d` variables at a lattice point. -/
noncomputable def peval (p : MvPolynomial (Fin d) ℝ) (x : Site d) : ℝ :=
  MvPolynomial.eval (fun i => (x i : ℝ)) p

/-- The function `F` is periodic with period `L` in every coordinate direction. -/
def TorusPeriodic (L : ℕ) (F : Site d → ℝ) : Prop :=
  ∀ (x : Site d) (k : Fin d), F (x + Pi.single k (L : ℤ)) = F x

/-- The reflection of an integer into `{-1, ..., N}` by the reflections about `-1` and `N`. -/
def foldCoord (N : ℕ) (t : ℤ) : ℤ :=
  if (t + 1) % (2 * ((N : ℤ) + 1)) ≤ N + 1 then (t + 1) % (2 * ((N : ℤ) + 1)) - 1
  else 2 * N + 1 - (t + 1) % (2 * ((N : ℤ) + 1))

/-- The sign of the reflection `foldCoord`: `1` for an even number of reflections, else `-1`. -/
noncomputable def foldSign (N : ℕ) (t : ℤ) : ℝ :=
  if (t + 1) % (2 * ((N : ℤ) + 1)) ≤ N + 1 then 1 else -1

/-- The odd extension of a function on `{-1, ..., N}^d` vanishing on the boundary. -/
noncomputable def oddExt (N : ℕ) (f : Site d → ℝ) (x : Site d) : ℝ :=
  (∏ k, foldSign N (x k)) * f (fun k => foldCoord N (x k))

/-- The odd periodic extension of the potential of `v` on the cube `{0, ..., N-1}^d`. -/
noncomputable def oddPot (N : ℕ) (v : cube d N → ℝ) : Site d → ℝ :=
  oddExt N (ext0 (cube d N) (pot d (cube d N) v))

/-- The far corner `x + e` of the stencil of the difference along the list `l`, where `e k` is the
number of occurrences of `k` in `l`. -/
def stencilTop (l : List (Fin d)) : Site d := fun k => (l.count k : ℤ)

/-- The sum of the squares of all third differences of `g` whose stencil lies in `U`. -/
noncomputable def thirdEnergy (U : Finset (Site d)) (g : Site d → ℝ) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
    ∑ x ∈ U.filter (fun x => x + stencilTop [a, b, c] ∈ U), fdiff [a, b, c] g x ^ 2

/-- The sum of the squares of all third differences of `g` based at the points of the cube of
side `L`. -/
noncomputable def thirdEnergyT (L : ℕ) (g : Site d → ℝ) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ x ∈ cube d L, fdiff [a, b, c] g x ^ 2

/-- The character `x ↦ exp(2πi m·x / L)` of the torus of side `L`. -/
noncomputable def wave (L : ℕ) (m x : Site d) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((∑ k, m k * x k : ℤ) : ℂ) / (L : ℂ))

/-- The cube of side `2^(n-j)` with index `k` in the subdivision of the cube of side `2^n`. -/
def subcube (n j : ℕ) (k : Site d) : Finset (Site d) :=
  ArwDensity.shift d (fun i => ((2 ^ (n - j) : ℕ) : ℤ) * k i) (cube d (2 ^ (n - j)))

end GoodScaleCut

open GoodScaleCut

/-! ## The steps -/

/-- The odd periodic extension of the potential of a configuration bounded by one on the cube of
side `N` agrees with the potential on the cube, has period `2(N+1)`, has Laplacian bounded by one
everywhere and is bounded by `C N^2`; the bound uses `GreenBasic`. -/
def OddExtPotential : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ v : cube d N → ℝ, (∀ x, |v x| ≤ 1) →
    (∀ x ∈ cube d N, oddPot N v x = ext0 (cube d N) (pot d (cube d N) v) x) ∧
    TorusPeriodic (2 * (N + 1)) (oddPot N v) ∧ (∀ x, |lap (oddPot N v) x| ≤ 1) ∧
    ∀ x, |oddPot N v x| ≤ C * (N : ℝ) ^ 2

/-- Poincaré inequality for third differences: on a cube of side `M` every function is within
mean square `C M^6` times its third difference energy of some quadratic polynomial. -/
def ThirdDiffPoincare : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ (x0 : Site d) (g : Site d → ℝ),
    ∃ q : MvPolynomial (Fin d) ℝ, q.totalDegree ≤ 2 ∧
      ∑ x ∈ ArwDensity.shift d x0 (cube d M), (g x - peval q x) ^ 2 ≤
        C * (M : ℝ) ^ 6 * thirdEnergy (ArwDensity.shift d x0 (cube d M)) g

/-- Fourier series on the discrete torus of side `L`: every periodic function is a combination of
the characters `wave L m`, and these characters satisfy the Parseval identity. -/
def TorusFourier : Prop :=
  ∀ d L : ℕ, 1 ≤ L →
    (∀ F : Site d → ℝ, TorusPeriodic L F →
      ∃ c : Site d → ℂ, ∀ x, (F x : ℂ) = ∑ m ∈ cube d L, c m * wave L m x) ∧
    ∀ a : Site d → ℂ, ∑ x ∈ cube d L, ‖∑ m ∈ cube d L, a m * wave L m x‖ ^ 2 =
      (L : ℝ) ^ d * ∑ m ∈ cube d L, ‖a m‖ ^ 2

/-- Splitting a periodic function at the frequency `2^(-i)` into a low part and a high part, the
high parts weighted by `2^(-4i)` and the third difference energies of the low parts weighted by
`2^(2i)` sum over `i` to at most `C` times the square sum of the Laplacian; this uses
`TorusFourier`. -/
def LowHighSplit : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ F : Site d → ℝ, TorusPeriodic L F →
    ∃ lo hi : ℕ → Site d → ℝ, (∀ i, lo i + hi i = F) ∧ ∀ I : ℕ,
      ∑ i ∈ Finset.range I, ((∑ x ∈ cube d L, hi i x ^ 2) / ((2 : ℝ) ^ i) ^ 4 +
        ((2 : ℝ) ^ i) ^ 2 * thirdEnergyT L (lo i)) ≤ C * ∑ x ∈ cube d L, lap F x ^ 2

/-- For a function of period `2(2^n+1)` with Laplacian bounded by one, the mean square distances
to quadratic polynomials on the subcubes of side `2^(n-j)`, divided by `2^(4(n-j))`, sum over the
scales `j < n-2` to at most `C 2^(nd)`; this uses `ThirdDiffPoincare` and `LowHighSplit`. -/
def MultiscaleSquare : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (F : Site d → ℝ),
    TorusPeriodic (2 * (2 ^ n + 1)) F → (∀ x, |lap F x| ≤ 1) →
    ∃ p : ℕ → Site d → MvPolynomial (Fin d) ℝ, (∀ j k, (p j k).totalDegree ≤ 2) ∧
      ∑ j ∈ Finset.range (n - 2),
        (∑ k ∈ cube d (2 ^ j), ∑ x ∈ subcube n j k, (F x - peval (p j k) x) ^ 2) /
          ((2 ^ (n - j) : ℕ) : ℝ) ^ 4 ≤ C * ((2 ^ n : ℕ) : ℝ) ^ d

/-- On a cube of side `m` the square of a quadratic polynomial at any point is at most `C` times
its mean square over the cube. -/
def QuadSupL2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
    ∀ (x0 : Site d) (p : MvPolynomial (Fin d) ℝ), p.totalDegree ≤ 2 →
    ∀ y ∈ ArwDensity.shift d x0 (cube d m),
      (m : ℝ) ^ d * peval p y ^ 2 ≤ C * ∑ x ∈ ArwDensity.shift d x0 (cube d m), peval p x ^ 2

/-- If a function with Laplacian bounded by one and bounded by `A R^2` is within mean square
`κ M^4` of a quadratic polynomial on a cube of side `M ≤ R`, with `κ` small and `M` large, then it
is within `τ M^2` of the polynomial on the inner half of the cube; this uses `QuadSupL2` and
the statements `NetThird` and `NetTaylor` for the net of potentials. -/
def L2ToSup : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ τ : ℝ, 0 < τ → ∀ A : ℝ, 0 ≤ A → ∃ κ : ℝ, 0 < κ ∧ ∃ M0 : ℕ, 1 ≤ M0 ∧
    ∀ R M : ℕ, M0 ≤ M → M ≤ R → ∀ F : Site d → ℝ, (∀ x, |lap F x| ≤ 1) →
    (∀ x, |F x| ≤ A * (R : ℝ) ^ 2) →
    ∀ (x0 : Site d) (q : MvPolynomial (Fin d) ℝ), q.totalDegree ≤ 2 →
    ∑ x ∈ ArwDensity.shift d x0 (cube d M), (F x - peval q x) ^ 2 ≤ κ * (M : ℝ) ^ (d + 4) →
    ∀ x ∈ innerCube x0 M 1, |F x - peval q x| ≤ τ * (M : ℝ) ^ 2

namespace GoodScaleCut

variable {d : ℕ}

/-- Membership in a translated cube, coordinate by coordinate. -/
theorem mem_shift_cube (x0 : Site d) (s : ℕ) (y : Site d) :
    y ∈ ArwDensity.shift d x0 (cube d s) ↔ ∀ k, x0 k ≤ y k ∧ y k < x0 k + s := by
  unfold ArwDensity.shift cube
  rw [Finset.mem_map_equiv, Fintype.mem_piFinset]
  refine forall_congr' fun k => ?_
  change y k + -x0 k ∈ Finset.Ico (0 : ℤ) s ↔ _
  rw [Finset.mem_Ico]
  omega

/-- The cube of side `w` has `w^d` points. -/
theorem card_cube (d w : ℕ) : (cube d w).card = w ^ d := by
  unfold cube
  rw [Fintype.card_piFinset]
  simp [Int.card_Ico]

/-- The subcubes of the subdivision of the cube of side `2^n` lie in that cube. -/
theorem mem_cube_of_mem_subcube {n j : ℕ} (hjn : j ≤ n) {k x : Site d}
    (hk : k ∈ cube d (2 ^ j))
    (hx : x ∈ ArwDensity.shift d (fun i => ((2 ^ (n - j) : ℕ) : ℤ) * k i) (cube d (2 ^ (n - j)))) :
    x ∈ cube d (2 ^ n) := by
  rw [mem_shift_cube] at hx
  unfold cube at hk ⊢
  rw [Fintype.mem_piFinset] at hk ⊢
  intro i
  have hki := Finset.mem_Ico.mp (hk i)
  have h1 : ((2 ^ (n - j) : ℕ) : ℤ) * k i ≤ x i := (hx i).1
  have h2 : x i < ((2 ^ (n - j) : ℕ) : ℤ) * k i + ((2 ^ (n - j) : ℕ) : ℤ) := (hx i).2
  have hsplit : ((2 ^ n : ℕ) : ℤ) = ((2 ^ (n - j) : ℕ) : ℤ) * ((2 ^ j : ℕ) : ℤ) := by
    rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hjn]
  have hM : (0 : ℤ) ≤ ((2 ^ (n - j) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hk1 : k i + 1 ≤ ((2 ^ j : ℕ) : ℤ) := Int.lt_iff_add_one_le.mp hki.2
  have h3 := mul_le_mul_of_nonneg_left hk1 hM
  have h4 := mul_nonneg hM hki.1
  rw [mul_add, mul_one] at h3
  rw [Finset.mem_Ico, hsplit]
  constructor <;> linarith

/-- Counting the scales: if the normalized error sums over the scales `j < n - 2` are at most
`C 2^(nd)` and `J > 2C/κ`, then at some scale `j < J` at least half of the subcubes have error at
most `κ 2^((n-j)(d+4))`. -/
theorem exists_good_scale {J n : ℕ} {κ C : ℝ} (hκ : 0 < κ) (hJ : 2 * C / κ < J)
    (hJn : J ≤ n - 2) (E : ℕ → Site d → ℝ) (hE : ∀ j k, 0 ≤ E j k)
    (hsum : ∑ j ∈ Finset.range (n - 2),
        (∑ k ∈ cube d (2 ^ j), E j k) / ((2 ^ (n - j) : ℕ) : ℝ) ^ 4 ≤ C * ((2 ^ n : ℕ) : ℝ) ^ d) :
    ∃ j < J, ∃ K ⊆ cube d (2 ^ j), (2 ^ j) ^ d ≤ 2 * K.card ∧
      ∀ k ∈ K, E j k ≤ κ * ((2 ^ (n - j) : ℕ) : ℝ) ^ (d + 4) := by
  by_contra hcon
  have hterm : ∀ j < J, κ / 2 * ((2 ^ n : ℕ) : ℝ) ^ d ≤
      (∑ k ∈ cube d (2 ^ j), E j k) / ((2 ^ (n - j) : ℕ) : ℝ) ^ 4 := by
    intro j hj
    have hjn : j ≤ n := by omega
    obtain ⟨G, hG⟩ : ∃ G : Finset (Site d),
        G = (cube d (2 ^ j)).filter fun k => E j k ≤ κ * ((2 ^ (n - j) : ℕ) : ℝ) ^ (d + 4) :=
      ⟨_, rfl⟩
    have hGsub : G ⊆ cube d (2 ^ j) := by rw [hG]; exact Finset.filter_subset _ _
    have hc : 2 * G.card < (2 ^ j) ^ d := by
      by_contra h
      refine hcon ⟨j, hj, G, hGsub, not_lt.mp h, fun k hk => ?_⟩
      rw [hG] at hk
      exact (Finset.mem_filter.mp hk).2
    have hcard := Finset.card_sdiff_add_card_eq_card hGsub
    rw [card_cube] at hcard
    have hbad : (2 ^ j) ^ d ≤ 2 * (cube d (2 ^ j) \ G).card := by omega
    have hMpos : (0 : ℝ) < ((2 ^ (n - j) : ℕ) : ℝ) := by positivity
    have h1 : ((cube d (2 ^ j) \ G).card : ℝ) * (κ * ((2 ^ (n - j) : ℕ) : ℝ) ^ (d + 4)) ≤
        ∑ k ∈ cube d (2 ^ j) \ G, E j k := by
      rw [← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ (fun k => E j k) _ fun k hk => ?_
      obtain ⟨hk1, hk2⟩ := Finset.mem_sdiff.mp hk
      rw [hG, Finset.mem_filter] at hk2
      exact (not_le.mp fun h => hk2 ⟨hk1, h⟩).le
    have h2 : ∑ k ∈ cube d (2 ^ j) \ G, E j k ≤ ∑ k ∈ cube d (2 ^ j), E j k :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun k _ _ => hE j k
    have hsplit : ((2 ^ n : ℕ) : ℝ) = ((2 ^ j : ℕ) : ℝ) * ((2 ^ (n - j) : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_cancel' hjn]
    have h4 : (((2 ^ j) ^ d : ℕ) : ℝ) ≤ 2 * ((cube d (2 ^ j) \ G).card : ℝ) := by
      exact_mod_cast hbad
    have hX : 0 ≤ κ * ((2 ^ (n - j) : ℕ) : ℝ) ^ (d + 4) := by positivity
    rw [le_div_iff₀ (by positivity)]
    calc κ / 2 * ((2 ^ n : ℕ) : ℝ) ^ d * ((2 ^ (n - j) : ℕ) : ℝ) ^ 4
        = (((2 ^ j) ^ d : ℕ) : ℝ) / 2 * (κ * ((2 ^ (n - j) : ℕ) : ℝ) ^ (d + 4)) := by
          rw [hsplit, mul_pow, pow_add]; push_cast; ring
      _ ≤ ((cube d (2 ^ j) \ G).card : ℝ) * (κ * ((2 ^ (n - j) : ℕ) : ℝ) ^ (d + 4)) :=
          mul_le_mul_of_nonneg_right (by linarith) hX
      _ ≤ _ := h1.trans h2
  have hsub : ∑ j ∈ Finset.range J, (∑ k ∈ cube d (2 ^ j), E j k) / ((2 ^ (n - j) : ℕ) : ℝ) ^ 4
      ≤ ∑ j ∈ Finset.range (n - 2),
          (∑ k ∈ cube d (2 ^ j), E j k) / ((2 ^ (n - j) : ℕ) : ℝ) ^ 4 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hJn)
      fun j _ _ => div_nonneg (Finset.sum_nonneg fun k _ => hE j k) (by positivity)
  have hlow : ∑ j ∈ Finset.range J, κ / 2 * ((2 ^ n : ℕ) : ℝ) ^ d
      ≤ ∑ j ∈ Finset.range J, (∑ k ∈ cube d (2 ^ j), E j k) / ((2 ^ (n - j) : ℕ) : ℝ) ^ 4 :=
    Finset.sum_le_sum fun j hj => hterm j (Finset.mem_range.mp hj)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlow
  have hNpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) ^ d := by positivity
  have hJ' : 2 * C < J * κ := by rwa [div_lt_iff₀ hκ] at hJ
  have h5 := mul_lt_mul_of_pos_right hJ' hNpos
  nlinarith [(hlow.trans hsub).trans hsum]

end GoodScaleCut

/-- `GoodScale` follows from the seven steps. -/
theorem GoodScale_of_pieces : OddExtPotential → ThirdDiffPoincare → TorusFourier →
    LowHighSplit → MultiscaleSquare → QuadSupL2 →
    L2ToSup → GoodScale := by
  intro hOdd _ _ _ hSq _ hUp d hd τ hτ
  obtain ⟨C1, hC1, hO⟩ := hOdd d hd
  obtain ⟨C5, hC5, hS⟩ := hSq d hd
  obtain ⟨κ, hκ, M0, -, hU⟩ := hUp d hd τ hτ C1 hC1.le
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * C5 / κ)
  have hJpos : 1 ≤ J := by
    have h0 : (0 : ℝ) < J := lt_of_le_of_lt (div_nonneg (by linarith) hκ.le) hJ
    have h1 : 0 < J := by exact_mod_cast h0
    omega
  refine ⟨J, 2 ^ J * (M0 + 8), hJpos, ?_⟩
  intro n hn η
  have hJn : J + 3 ≤ n := by
    by_contra h
    rw [not_le] at h
    have h1 : 2 ^ n < 2 ^ (J + 3) := pow_lt_pow_right₀ (by norm_num) h
    have h2 : 2 ^ (J + 3) ≤ 2 ^ J * (M0 + 8) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (by norm_num)
    exact absurd (h2.trans hn) (not_le.mpr h1)
  have hscale : ∀ j < J, j ≤ n ∧ M0 + 8 ≤ 2 ^ (n - j) := by
    intro j hj
    have hjn : j ≤ n := by omega
    have hsplit : 2 ^ j * 2 ^ (n - j) = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hjn]
    refine ⟨hjn, ?_⟩
    have h1 : 2 ^ j * (M0 + 8) ≤ 2 ^ j * 2 ^ (n - j) := by
      rw [hsplit]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hj.le)) hn
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hv : ∀ y : cube d (2 ^ n), |bitReal (η y)| ≤ 1 := by
    intro y
    unfold bitReal
    split_ifs <;> norm_num
  obtain ⟨hagree, hper, hlap, hbd⟩ :=
    hO (2 ^ n) Nat.one_le_two_pow (fun y => bitReal (η y)) hv
  obtain ⟨p, hpdeg, hpsum⟩ := hS n _ hper hlap
  obtain ⟨j, hj, K, hKsub, hKcard, hKE⟩ := GoodScaleCut.exists_good_scale hκ hJ (by omega)
    (fun j k => ∑ x ∈ subcube n j k,
      (oddPot (2 ^ n) (fun y => bitReal (η y)) x - peval (p j k) x) ^ 2)
    (fun j k => Finset.sum_nonneg fun x _ => sq_nonneg _) hpsum
  obtain ⟨hjn, hM0⟩ := hscale j hj
  refine ⟨j, hj, hjn, K, hKsub, hKcard, fun k hk => ⟨p j k, hpdeg j k, fun x hx => ?_⟩⟩
  have hxc : x ∈ cube d (2 ^ n) := GoodScaleCut.mem_cube_of_mem_subcube hjn (hKsub hk) hx.1
  rw [← hagree x hxc]
  exact hU (2 ^ n) (2 ^ (n - j)) (by omega) (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n j))
    _ hlap hbd _ (p j k) (hpdeg j k) (hKE k hk) x hx

end ArwStacks
