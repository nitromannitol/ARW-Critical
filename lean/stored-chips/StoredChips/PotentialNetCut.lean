import StoredChips.Network
import ArwStacks.PotentialNetCut
import StoredChips.Claims.PotentialApproximation

/-
Taken from `lean/arw-stacks/ArwStacks/PotentialNetCut.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/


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

open ArwStacks

namespace HeightStacks

variable {Ht : Type} [Alphabet Ht]

open PotentialNetCut

/-! ## The steps -/

/-! ## The root -/

/-- The net of potentials follows from the steps. The extensions of the potentials are within a
constant times `s ^ 2` of a quadratic polynomial at every scale `s`; the multiscale records at the
finest spacing `ℓ`, a small fixed fraction of `r`, give the net. -/
theorem PotentialNet_of_pieces : NetExt → NetCompare → NetThird → NetTaylor → NetInterp →
    NetGrid → NetSum → NetRecords → NetMultiscale → 1 ≤ topHgt Ht → PotentialNet Ht := by
  intro hExt _ hThird hTaylor _ _ _ _ hMulti htop d hd ε hε
  classical
  have hB : (0 : ℝ) < topHgt Ht := by exact_mod_cast htop
  obtain ⟨A, -, hext⟩ := hExt d hd
  obtain ⟨C3, hC3, hthird⟩ := hThird d hd
  obtain ⟨C4, hC4, htaylor⟩ := hTaylor d
  have hK0 : (0 : ℝ) ≤ (A : ℝ) ^ 2 + C3 + 216 * C4 * C3 := by positivity
  obtain ⟨C5, hC5, hmulti⟩ := hMulti d hd _ hK0
  set N : ℕ := ⌈C5 * topHgt Ht / ε⌉₊ + 1 with hN
  have hN1 : 1 ≤ N := by omega
  refine ⟨C5 * (2 * (N : ℝ)) ^ d, by positivity, N, hN1, ?_⟩
  intro r R hr hrR z
  have hR1 : 1 ≤ R := by omega
  -- The extensions of the potentials of all configurations.
  have : Fintype (Set.range (hgt : Ht → ℕ)) :=
    ((Set.finite_Iic (topHgt Ht)).subset
      (by rintro _ ⟨h, rfl⟩; exact hgt_le h)).fintype
  let sec : Set.range (hgt : Ht → ℕ) → Ht := fun h => h.2.choose
  have hsec : ∀ h, hgt (sec h) = (h : ℕ) := fun h => h.2.choose_spec
  have hv : ∀ h : Ht, |bitReal h / topHgt Ht| ≤ 1 := by
    intro h
    have h0 : (0 : ℝ) ≤ bitReal h := Nat.cast_nonneg _
    have h1 : bitReal h ≤ topHgt Ht := Nat.cast_le.2 (hgt_le h)
    rw [abs_of_nonneg (div_nonneg h0 hB.le), div_le_one hB]
    exact h1
  have hF : ∀ η : ArwDensity.shift d z (cube d R) → Set.range (hgt : Ht → ℕ), ∃ F : Site d → ℝ,
      (∀ x : ArwDensity.shift d z (cube d R),
        F x = pot d (ArwDensity.shift d z (cube d R)) (fun y => bitReal (sec (η y)) / topHgt Ht) x) ∧
      (∀ x, |F x| ≤ ((A * R : ℕ) : ℝ) ^ 2) ∧ ∀ x, |lap F x| ≤ 1 := fun η =>
    hext R hR1 z _ fun x => hv _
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
  refine ⟨Xi.image (fun ξ y => sec (ξ y)), ?_, fun η => ?_⟩
  · have hlog : ∀ f : (ArwDensity.shift d z (cube d R) → Set.range (hgt : Ht → ℕ)) →
        (ArwDensity.shift d z (cube d R) → Ht),
        Real.log ((Xi.image f).card : ℝ) ≤ Real.log (Xi.card : ℝ) := by
      intro f
      rcases (Xi.image f).card.eq_zero_or_pos with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]
        exact Real.log_natCast_nonneg _
      · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Finset.card_image_le)
    refine (hlog _).trans (hcard.trans ?_)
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
  · let η' : ArwDensity.shift d z (cube d R) → Set.range (hgt : Ht → ℕ) := fun y => ⟨hgt (η y), η y, rfl⟩
    obtain ⟨ξ, hξ, hξb⟩ := hcover η'
    refine ⟨fun y => sec (ξ y), Finset.mem_image_of_mem _ hξ, fun x => ?_⟩
    have hη : ∀ y, bitReal (sec (η' y)) = bitReal (η y) := fun y =>
      congrArg (Nat.cast : ℕ → ℝ) (hsec (η' y))
    have hsub : pot d (ArwDensity.shift d z (cube d R)) (fun y => bitReal (η y) - bitReal (sec (ξ y))) x
        = topHgt Ht * (F η' x - F ξ x) := by
      rw [hFpot, hFpot]
      have e : (fun y => bitReal (η y) - bitReal (sec (ξ y)))
          = (topHgt Ht : ℝ) • ((fun y => bitReal (sec (η' y)) / topHgt Ht)
              - fun y => bitReal (sec (ξ y)) / topHgt Ht) := by
        funext y
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hη]
        field_simp
      unfold pot
      rw [e, Matrix.mulVec_smul, Matrix.mulVec_sub]
      rfl
    rw [hsub, abs_mul, abs_of_pos hB]
    refine (mul_le_mul_of_nonneg_left (hξb x x.2) hB.le).trans ?_
    have hNℓ : (N : ℝ) * ℓ ≤ r := by exact_mod_cast Nat.mul_div_le r N
    have hCN : C5 * topHgt Ht ≤ ε * N := by
      have h1 : C5 * topHgt Ht / ε ≤ ⌈C5 * topHgt Ht / ε⌉₊ := Nat.le_ceil _
      have h2 : (N : ℝ) = ⌈C5 * topHgt Ht / ε⌉₊ + 1 := by rw [hN]; push_cast; ring
      rw [div_le_iff₀ hε] at h1
      nlinarith
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have e1 := mul_le_mul_of_nonneg_left hN1' (show 0 ≤ ε * N * (ℓ : ℝ) ^ 2 by positivity)
    calc (topHgt Ht : ℝ) * (C5 * (ℓ : ℝ) ^ 2) = C5 * topHgt Ht * (ℓ : ℝ) ^ 2 := by ring
      _ ≤ ε * N * (ℓ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hCN (by positivity)
      _ ≤ ε * ((N : ℝ) * ℓ) ^ 2 := by nlinarith
      _ ≤ ε * (r : ℝ) ^ 2 := by gcongr

end HeightStacks
