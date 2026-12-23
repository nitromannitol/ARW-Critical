import ArwStacks.Green

/-!
# The net of potentials, in steps

The potential of a configuration of bits on a cube of side `R` is extended to the whole lattice by
odd reflection. Its discrete Laplacian is then bounded by one everywhere. At every scale `s` the
extension is close, within a constant times `s ^ 2`, to a polynomial of degree at most two on a cube
of side `6 s`: one compares it with harmonic functions on dyadic cubes, bounds their third
differences, and uses the discrete Taylor polynomial. Then the values of the extension on dyadic
grids, rounded to multiples of `ℓ ^ 2`, are recorded from the coarsest grid to the finest; each
value is predicted from the coarser grid by quadratic interpolation, so few records are possible.
One configuration for each record is a net of the required size.
-/

open ArwMonotonicity ArwDensity

namespace ArwStacks

namespace PotentialNetCut

variable {d : ℕ}

/-- The discrete Laplacian: the value minus the average over the neighbours. -/
noncomputable def lap (F : Site d → ℝ) (x : Site d) : ℝ := F x - nbrAvg F x

/-- A polynomial of total degree at most two in the coordinates. -/
def IsQuad (p : Site d → ℝ) : Prop :=
  ∃ (a : ℝ) (b : Fin d → ℝ) (q : Fin d → Fin d → ℝ), ∀ y : Site d,
    p y = a + ∑ k, b k * (y k : ℝ) + ∑ k, ∑ l, q k l * ((y k : ℝ) * (y l : ℝ))

/-- The closed cube `x + {0, ..., m}^d`. -/
def closedCube (x : Site d) (m : ℕ) : Set (Site d) :=
  {y | ∀ k, x k ≤ y k ∧ y k ≤ x k + m}

/-- The points of the grid `z + t ℤ^d` within distance `8 t` of the cube `z + {0, ..., R}^d`. -/
def gridPts (z : Site d) (R t : ℕ) : Finset (Site d) :=
  (Fintype.piFinset fun k => Finset.Icc (z k - 8 * t) (z k + R + 8 * t)).filter
    fun y => ∀ k, (t : ℤ) ∣ y k - z k

/-- The corner of the cell of the grid `z + t ℤ^d` which contains `y`. -/
def corner (z : Site d) (t : ℕ) (y : Site d) : Site d :=
  fun k => z k + t * ((y k - z k) / t)

end PotentialNetCut

open PotentialNetCut

/-! ## The steps -/

/-- The odd periodic extension. The potential of a function bounded by one on a cube of side `R`
extends to the whole lattice so that the extension is at most a constant times `R ^ 2` and its
discrete Laplacian is at most one everywhere. The extension is odd across the hyperplanes just
outside the faces of the cube and periodic with period `2 (R + 1)` in every coordinate. -/
def NetExt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ A : ℕ, 1 ≤ A ∧ ∀ R : ℕ, 1 ≤ R → ∀ (z : Site d)
    (v : shift d z (cube d R) → ℝ), (∀ x, |v x| ≤ 1) →
      ∃ F : Site d → ℝ, (∀ x : shift d z (cube d R), F x = pot d (shift d z (cube d R)) v x) ∧
        (∀ x, |F x| ≤ ((A * R : ℕ) : ℝ) ^ 2) ∧ ∀ x, |lap F x| ≤ 1

/-- Harmonic comparison on one cube. If the discrete Laplacian of `F` is at most one everywhere,
then the harmonic extension of `F` from outside a cube of side `m` differs from `F` on the cube by at
most a constant times `m ^ 2`. -/
def NetCompare : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ F : Site d → ℝ, (∀ x, |lap F x| ≤ 1) →
    ∀ (z : Site d) (m : ℕ), 1 ≤ m →
      ∃ H : Site d → ℝ, IsHarmExt (shift d z (cube d m)) F H ∧
        ∀ x ∈ shift d z (cube d m), |F x - H x| ≤ C * (m : ℝ) ^ 2

/-- Third differences at one scale. If `|F| ≤ L ^ 2` and the discrete Laplacian of `F` is at most
one everywhere, then on every cube of side `6 s` the function `F` is within a constant times `s ^ 2`
of a function whose third differences there are at most a constant divided by `s`. For small `s`
this function is the harmonic extension of `F` on a cube of side comparable to `s`; its third
differences are bounded by telescoping over the harmonic extensions on the dyadic cubes up to the
scale `L`. The proof uses `NetCompare` and the bound on differences of harmonic functions. -/
def NetThird : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ (F : Site d → ℝ) (L : ℕ),
    (∀ x, |F x| ≤ (L : ℝ) ^ 2) → (∀ x, |lap F x| ≤ 1) →
    ∀ s : ℕ, 1 ≤ s → ∀ x : Site d, ∃ G : Site d → ℝ,
      (∀ y ∈ closedCube x (6 * s), |F y - G y| ≤ C * (s : ℝ) ^ 2) ∧
      ∀ ks : List (Fin d), ks.length = 3 → ∀ y ∈ closedCube x (6 * s),
        (y + fun k => (ks.count k : ℤ)) ∈ closedCube x (6 * s) → |fdiff ks G y| ≤ C / s

/-- The discrete Taylor polynomial of degree two. If every third difference of `G` whose stencil
lies in a cube of side `m ≥ 2` is at most `D`, then `G` differs on that cube from a polynomial of
degree at most two by at most a constant times `D m ^ 3`. -/
def NetTaylor : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (G : Site d → ℝ) (x : Site d) (m : ℕ) (D : ℝ), 2 ≤ m → 0 ≤ D →
    (∀ ks : List (Fin d), ks.length = 3 → ∀ y ∈ closedCube x m,
      (y + fun k => (ks.count k : ℤ)) ∈ closedCube x m → |fdiff ks G y| ≤ D) →
    ∃ p : Site d → ℝ, IsQuad p ∧ ∀ y ∈ closedCube x m, |G y - p y| ≤ C * D * (m : ℝ) ^ 3

/-- Quadratic interpolation on `3 ^ d` points. Every point `y` of the cube `c + [0, 2 t]^d` has
weights on the points `c + t e`, `e ∈ {0, 1, 2}^d`, whose absolute values have a bounded sum and
which reproduce at `y` every polynomial of degree at most two. -/
def NetInterp : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t → ∀ c y : Site d,
    (∀ k, c k ≤ y k ∧ y k ≤ c k + 2 * t) →
    ∃ w : (Fin d → Fin 3) → ℝ, ∑ e, |w e| ≤ C ∧
      ∀ p : Site d → ℝ, IsQuad p → p y = ∑ e, w e * p (c + fun k => (t : ℤ) * ((e k : ℕ) : ℤ))

/-- The grids. The grid of spacing `t` near a cube of side `R` has at most `(R / t + 17) ^ d`
points. A point within distance `4 t` of the cube lies in the cell of its grid corner, and the
`3 ^ d` interpolation points `corner + t e`, `e ∈ {0, 1, 2}^d`, belong to the grid. -/
def NetGrid : Prop :=
  ∀ (d : ℕ) (z : Site d) (R t : ℕ), 1 ≤ t →
    ((gridPts z R t).card : ℝ) ≤ ((R : ℝ) / t + 17) ^ d ∧
    ∀ y : Site d, (∀ k, z k - 4 * t ≤ y k ∧ y k ≤ z k + R + 4 * t) →
      (∀ k, corner z t y k ≤ y k ∧ y k < corner z t y k + t) ∧
      ∀ e : Fin d → Fin 3, (corner z t y + fun k => (t : ℤ) * ((e k : ℕ) : ℤ)) ∈ gridPts z R t

/-- The sum over the dyadic scales. If the coarsest scale `ℓ 2 ^ n` is at most `2 R`, then the sum
over the scales `s = ℓ 2 ^ i` of `(R / s + 17) ^ d log (2 A 4 ^ i + 1)` is at most a constant times
`(R / ℓ) ^ d`. -/
def NetSum : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ A : ℝ, 0 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ R ℓ n : ℕ, 1 ≤ ℓ → ℓ * 2 ^ n ≤ 2 * R →
    ∑ i ∈ Finset.range (n + 1),
        ((R : ℝ) / (ℓ * 2 ^ i) + 17) ^ d * Real.log (2 * A * 4 ^ i + 1)
      ≤ C * ((R : ℝ) / ℓ) ^ d

/-- The number of records and one configuration for each record. Integer values are recorded on
the finite sets `P 0, ..., P n`. The values on `P n` are at most `B n` in absolute value, and every
value on `P i` with `i < n` lies within `B i` of a prediction computed from the values on `P (i+1)`.
Then a set of at most `∏ (2 B i + 1) ^ |P i|` configurations contains, for every configuration, one
with the same record. -/
def NetRecords : Prop :=
  ∀ (X ι : Type) [Fintype X] [DecidableEq ι] (n : ℕ) (P : ℕ → Finset ι) (val : X → ℕ → ι → ℤ)
    (pred : ℕ → ι → (ι → ℤ) → ℤ) (B : ℕ → ℕ),
    (∀ η, ∀ y ∈ P n, |val η n y| ≤ B n) →
    (∀ η, ∀ i < n, ∀ y ∈ P i,
      |val η i y - pred i y (fun x => if x ∈ P (i + 1) then val η (i + 1) x else 0)| ≤ B i) →
    ∃ Xi : Finset X, Xi.card ≤ ∏ i ∈ Finset.range (n + 1), (2 * B i + 1) ^ (P i).card ∧
      ∀ η, ∃ ξ ∈ Xi, ∀ i ≤ n, ∀ y ∈ P i, val ξ i y = val η i y

/-- The multiscale records. Let a family of functions be bounded by `K R ^ 2` and be within `K s ^ 2`
of a polynomial of degree at most two on every cube of side `6 s`, for every scale `s ≥ 1`. Record
the values on the grids of spacing `ℓ, 2 ℓ, 4 ℓ, ...` up to the first spacing at least `R`, rounded
to multiples of `ℓ ^ 2`. The logarithm of the number of records is at most a constant times
`(R / ℓ) ^ d`, and two functions with the same record differ by at most a constant times `ℓ ^ 2` on
the cube of side `R`. The proof uses `NetInterp`, `NetGrid`, `NetSum` and `NetRecords`. -/
def NetMultiscale : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 < C ∧
    ∀ R ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ R → ∀ (z : Site d) (X : Type) [Fintype X] (F : X → Site d → ℝ),
      (∀ η y, |F η y| ≤ K * (R : ℝ) ^ 2) →
      (∀ η (s : ℕ), 1 ≤ s → ∀ x : Site d, ∃ p : Site d → ℝ, IsQuad p ∧
        ∀ y ∈ closedCube x (6 * s), |F η y - p y| ≤ K * (s : ℝ) ^ 2) →
      ∃ Xi : Finset X, Real.log (Xi.card : ℝ) ≤ C * ((R : ℝ) / ℓ) ^ d ∧
        ∀ η, ∃ ξ ∈ Xi, ∀ y ∈ shift d z (cube d R), |F η y - F ξ y| ≤ C * (ℓ : ℝ) ^ 2

/-! ## The root -/

/-- The net of potentials follows from the steps. The extensions of the potentials are within a
constant times `s ^ 2` of a quadratic polynomial at every scale `s`; the multiscale records at the
finest spacing `ℓ`, a small fixed fraction of `r`, give the net. -/
theorem PotentialNet_of_pieces : NetExt → NetCompare → NetThird → NetTaylor → NetInterp →
    NetGrid → NetSum → NetRecords → NetMultiscale → PotentialNet := by
  intro hExt _ hThird hTaylor _ _ _ _ hMulti d hd ε hε
  obtain ⟨A, -, hext⟩ := hExt d hd
  obtain ⟨C3, hC3, hthird⟩ := hThird d hd
  obtain ⟨C4, hC4, htaylor⟩ := hTaylor d
  have hK0 : (0 : ℝ) ≤ (A : ℝ) ^ 2 + C3 + 216 * C4 * C3 := by positivity
  obtain ⟨C5, hC5, hmulti⟩ := hMulti d hd _ hK0
  set N : ℕ := ⌈C5 / ε⌉₊ + 1 with hN
  have hN1 : 1 ≤ N := by omega
  refine ⟨C5 * (2 * (N : ℝ)) ^ d, by positivity, N, hN1, ?_⟩
  intro r R hr hrR z
  have hR1 : 1 ≤ R := by omega
  -- The extensions of the potentials of all configurations.
  have hF : ∀ η : shift d z (cube d R) → Bool, ∃ F : Site d → ℝ,
      (∀ x : shift d z (cube d R),
        F x = pot d (shift d z (cube d R)) (fun y => bitReal (η y)) x) ∧
      (∀ x, |F x| ≤ ((A * R : ℕ) : ℝ) ^ 2) ∧ ∀ x, |lap F x| ≤ 1 := fun η =>
    hext R hR1 z _ fun x => by unfold bitReal; split_ifs <;> norm_num
  choose F hFpot hFbd hFlap using hF
  -- Step 1: the local quadratic approximation at every scale.
  have hstep1 : ∀ η (s : ℕ), 1 ≤ s → ∀ x : Site d, ∃ p : Site d → ℝ, IsQuad p ∧
      ∀ y ∈ closedCube x (6 * s),
        |F η y - p y| ≤ ((A : ℝ) ^ 2 + C3 + 216 * C4 * C3) * (s : ℝ) ^ 2 := by
    intro η s hs x
    obtain ⟨G, hG1, hG2⟩ := hthird (F η) (A * R) (hFbd η) (hFlap η) s hs x
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
    obtain ⟨p, hp, hp2⟩ := htaylor G x (6 * s) (C3 / s) (by omega) (by positivity) hG2
    refine ⟨p, hp, fun y hy => ?_⟩
    have e1 := hG1 y hy
    have e2 := hp2 y hy
    have h216 : C4 * (C3 / s) * ((6 * s : ℕ) : ℝ) ^ 3 = 216 * C4 * C3 * (s : ℝ) ^ 2 := by
      push_cast
      field_simp
      ring
    rw [h216] at e2
    have e3 := abs_sub_le (F η y) (G y) (p y)
    have e4 : 0 ≤ (A : ℝ) ^ 2 * (s : ℝ) ^ 2 := by positivity
    nlinarith
  have hbig : ∀ η y, |F η y| ≤ ((A : ℝ) ^ 2 + C3 + 216 * C4 * C3) * (R : ℝ) ^ 2 := by
    intro η y
    refine (hFbd η y).trans ?_
    have e : 0 ≤ (C3 + 216 * C4 * C3) * (R : ℝ) ^ 2 := by positivity
    push_cast
    nlinarith
  -- Step 2 at the finest spacing `ℓ = r / N`.
  have hN0 : 0 < N := hN1
  have hℓ1 : 1 ≤ r / N := Nat.div_pos (by omega) hN0
  have hℓR : r / N ≤ R := (Nat.div_le_self r N).trans hrR
  obtain ⟨Xi, hcard, hcover⟩ := hmulti R (r / N) hℓ1 hℓR z _ F hbig hstep1
  set ℓ := r / N with hℓ
  have hr0 : (0 : ℝ) < r := by
    have : 0 < r := by omega
    exact_mod_cast this
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  refine ⟨Xi, ?_, fun η => ?_⟩
  · refine hcard.trans ?_
    have h1 := Nat.div_add_mod r N
    have h2 := Nat.mod_lt r hN0
    have h3 : N ≤ N * ℓ := Nat.le_mul_of_pos_right N hℓ1
    have hr2 : r ≤ 2 * N * ℓ := by nlinarith
    have hr2' : (r : ℝ) ≤ 2 * N * ℓ := by exact_mod_cast hr2
    have hRℓ : (R : ℝ) / ℓ ≤ 2 * N * ((R : ℝ) / r) := by
      rw [div_le_iff₀ hℓ0]
      calc (R : ℝ) = R / r * r := (div_mul_cancel₀ _ hr0.ne').symm
        _ ≤ R / r * (2 * N * ℓ) := mul_le_mul_of_nonneg_left hr2' (by positivity)
        _ = 2 * N * (R / r) * ℓ := by ring
    calc C5 * ((R : ℝ) / ℓ) ^ d ≤ C5 * (2 * N * ((R : ℝ) / r)) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRℓ d) hC5.le
      _ = C5 * (2 * (N : ℝ)) ^ d * ((R : ℝ) / r) ^ d := by rw [mul_pow]; ring
  · obtain ⟨ξ, hξ, hξb⟩ := hcover η
    refine ⟨ξ, hξ, fun x => ?_⟩
    have hsub : pot d (shift d z (cube d R)) (fun y => bitReal (η y) - bitReal (ξ y)) x
        = F η x - F ξ x := by
      rw [hFpot, hFpot]
      have e : (fun y => bitReal (η y) - bitReal (ξ y))
          = (fun y => bitReal (η y)) - (fun y => bitReal (ξ y)) := rfl
      unfold pot
      rw [e, Matrix.mulVec_sub]
      rfl
    rw [hsub]
    refine (hξb x x.2).trans ?_
    have hNℓ : (N : ℝ) * ℓ ≤ r := by exact_mod_cast Nat.mul_div_le r N
    have hCN : C5 ≤ ε * N := by
      have h1 : C5 / ε ≤ ⌈C5 / ε⌉₊ := Nat.le_ceil _
      have h2 : (N : ℝ) = ⌈C5 / ε⌉₊ + 1 := by rw [hN]; push_cast; ring
      rw [div_le_iff₀ hε] at h1
      nlinarith
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have e1 := mul_le_mul_of_nonneg_left hN1' (show 0 ≤ ε * N * (ℓ : ℝ) ^ 2 by positivity)
    calc C5 * (ℓ : ℝ) ^ 2 ≤ ε * N * (ℓ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hCN (by positivity)
      _ ≤ ε * ((N : ℝ) * ℓ) ^ 2 := by nlinarith
      _ ≤ ε * (r : ℝ) ^ 2 := by gcongr

end ArwStacks
