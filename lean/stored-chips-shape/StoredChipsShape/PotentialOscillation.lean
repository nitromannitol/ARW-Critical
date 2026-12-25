import StoredChipsShape.Claims
import ArwStacks.GreenBasic
import ArwStacks.HarmDiff
import ArwStacks.NetExt
import ArwPoint.OscInteriorSteps

/-!
The oscillation of a potential inside a cube (S l.293). On a small cube `A` in `V` the potential on
`V` is the potential on `A`, which is small, plus a function that is harmonic on `A`. The first
differences of a harmonic function are bounded on the concentric half of the cube, and a path in
this half joins any two of its points.
-/

open ArwMonotonicity ArwDensity ArwStacks
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d : ℕ}

/-- The potential of a function bounded by `M`, when the potential of `1` is at most `B`. -/
private lemma abs_gpot_le (V : Finset (Site d)) (f : Site d → ℝ) {M B : ℝ} (hM : 0 ≤ M)
    (hB : 0 ≤ B) (hf : ∀ x ∈ V, |f x| ≤ M) (h1 : ∀ i : V, pot d V (fun _ => 1) i ≤ B)
    (hG : ∀ i j : V, 0 ≤ greenMat d V i j) (x : Site d) : |gpot V f x| ≤ M * B := by
  by_cases hx : x ∈ V
  · have e : gpot V f x = pot d V (fun i => f i) ⟨x, hx⟩ := dite_eq_left hx
    rw [e]
    exact (ArwPoint.abs_pot_le V _ M (fun i => hf i i.2) hG _).trans
      (mul_le_mul_of_nonneg_left (h1 _) hM)
  · have e : gpot V f x = 0 := dite_eq_right hx
    rw [e, abs_zero]
    exact mul_nonneg hM hB

/-- The potentials on `V` and on a part `A` of `V` differ by a function harmonic on `A`. -/
private lemma harm_sub [NeZero d] {A V : Finset (Site d)} (hAV : A ⊆ V) (f : Site d → ℝ)
    {w : Site d} (hw : w ∈ A) :
    gpot V f w - gpot A f w = nbrAvg (fun u => gpot V f u - gpot A f u) w := by
  have h1 : gpot V f w - nbrAvg (gpot V f) w = f w :=
    NetExt.ext0_lap V (fun i => f i) w (hAV hw)
  have h2 : gpot A f w - nbrAvg (gpot A f) w = f w := NetExt.ext0_lap A (fun i => f i) w hw
  have h3 : nbrAvg (fun u => gpot V f u - gpot A f u) w
      = nbrAvg (gpot V f) w - nbrAvg (gpot A f) w := by
    simp only [nbrAvg, Finset.sum_sub_distrib, sub_div]
  linarith

/-- The concentric half of a cube is a box. -/
private lemma mem_inner {x0 x : Site d} {s : ℕ} (hs : 4 ≤ s) :
    x ∈ innerCube x0 s 1 ↔
      ∀ i, x0 i + ((s + 1) / 4 : ℕ) ≤ x i ∧ x i ≤ x0 i + ((3 * s - 2) / 4 : ℕ) := by
  constructor
  · rintro ⟨-, h⟩ i
    have h1 := h i
    rw [pow_one] at h1
    rcases abs_cases (2 * (x i - x0 i) - ((s : ℤ) - 1)) with h2 | h2 <;> omega
  · intro h
    refine ⟨NetExt.mem_V.2 fun i => ?_, fun i => ?_⟩
    · have := h i
      omega
    · have := h i
      rw [pow_one]
      rcases abs_cases (2 * (x i - x0 i) - ((s : ℤ) - 1)) with h2 | h2 <;> omega

/-- The oscillation of a bounded harmonic function on the concentric half of a cube. -/
private lemma harm_osc {CH : ℝ} (hCH0 : 0 ≤ CH)
    (hCH : ∀ s : ℕ, 4 * 2 ^ (1 - 1) ≤ s → ∀ (x0 : Site d) (H : ℝ), 0 ≤ H → ∀ f : Site d → ℝ,
      (∀ x ∈ shift d x0 (cube d s), f x = nbrAvg f x) →
      (∀ x ∈ shift d x0 (cube d s), |f x| ≤ H ∧ ∀ p, |f (nbr x p)| ≤ H) →
      ∀ ks : List (Fin d), ks.length = 1 → ∀ x ∈ innerCube x0 s 1,
        (x + fun k => (ks.count k : ℤ)) ∈ innerCube x0 s 1 →
          |fdiff ks f x| ≤ CH * H / (s : ℝ) ^ 1)
    {s : ℕ} (hs : 4 ≤ s) (x0 : Site d) {H : ℝ} (hH : 0 ≤ H) (h : Site d → ℝ)
    (hh : ∀ w ∈ shift d x0 (cube d s), h w = nbrAvg h w) (hb : ∀ w, |h w| ≤ H) {x y : Site d}
    (hx : x ∈ innerCube x0 s 1) (hy : y ∈ innerCube x0 s 1) :
    |h x - h y| ≤ CH * H / s * (d * (supNorm (x - y) : ℝ)) := by
  have hstep : ∀ (w : Site d) (k : Fin d),
      (∀ i, x0 i + ((s + 1) / 4 : ℕ) ≤ w i ∧ w i ≤ x0 i + ((3 * s - 2) / 4 : ℕ)) →
      w k + 1 ≤ x0 k + ((3 * s - 2) / 4 : ℕ) → |h (w + Pi.single k 1) - h w| ≤ CH * H / s := by
    intro w k hw hk
    have hcount : (w + fun j => (([k] : List (Fin d)).count j : ℤ)) = w + Pi.single k 1 := by
      funext j
      by_cases hj : j = k
      · subst hj
        simp
      · simp [hj, Ne.symm hj]
    have h1 := hCH s (by omega) x0 H hH h hh (fun u _ => ⟨hb u, fun p => hb _⟩) [k] rfl w
      ((mem_inner hs).2 hw) (by
        rw [hcount]
        refine (mem_inner hs).2 fun i => ?_
        have h2 := hw i
        by_cases hik : i = k
        · subst hik
          rw [Pi.add_apply, Pi.single_eq_same]
          omega
        · rw [Pi.add_apply, Pi.single_eq_of_ne hik]
          omega)
    rw [pow_one] at h1
    exact h1
  have h3 := ArwPoint.box_path h (fun i => x0 i + ((s + 1) / 4 : ℕ))
    (fun i => x0 i + ((3 * s - 2) / 4 : ℕ)) (CH * H / s) hstep x y
    ((mem_inner hs).1 hx) ((mem_inner hs).1 hy)
  refine h3.trans (mul_le_mul_of_nonneg_left ?_
    (div_nonneg (mul_nonneg hCH0 hH) (Nat.cast_nonneg _)))
  have h4 : ∀ i, ((x i - y i).natAbs : ℝ) ≤ (supNorm (x - y) : ℝ) := fun i =>
    Nat.cast_le.2 (Finset.le_sup (f := fun j => ((x - y) j).natAbs) (Finset.mem_univ i))
  refine (Finset.sum_le_sum fun i _ => h4 i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Proof of `PotentialOscillation`. -/
theorem potentialOscillation_holds : PotentialOscillation := by
  intro d _
  have hd : 1 ≤ d := NeZero.one_le
  obtain ⟨CG, hCG0, hCG⟩ := GreenBasicAll_holds d hd
  obtain ⟨CH, hCH0, hCH⟩ := HarmDiff_holds d hd 1 le_rfl
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨8 * CG + 4 * d * CH * CG, by positivity,
    fun M L hL z V hV f hf δ hδ x0 hA x hx y hy => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌊δ * (L : ℝ)⌋₊ := ⟨_, rfl⟩
  rw [← hs] at hA hx hy
  have hxA : x ∈ shift d x0 (cube d s) := hx.1
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf x (hA hxA))
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hδL : 0 < δ * L := mul_pos hδ hL0
  -- the side `s` of the small cube
  have hs1 : 1 ≤ s := by
    have := NetExt.mem_V.1 hxA ⟨0, hd⟩
    omega
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hs0 : (0 : ℝ) < s := by linarith
  have hsδ : (s : ℝ) ≤ δ * L := by
    rw [hs]
    exact Nat.floor_le hδL.le
  have hδs : δ * L < s + 1 := by
    rw [hs]
    exact Nat.lt_floor_add_one _
  have hsL : s ≤ L := by
    have hc : ∀ e : ℤ, 0 ≤ e → e < s → (fun i => x0 i + e : Site d) ∈ V := fun e h0 h1 =>
      hA (NetExt.mem_V.2 fun i => by
        omega)
    have h1 : 0 ≤ x0 ⟨0, hd⟩ + 0 - z ⟨0, hd⟩ ∧ x0 ⟨0, hd⟩ + 0 - z ⟨0, hd⟩ < (L : ℤ) :=
      NetExt.mem_V.1 (hV (hc 0 le_rfl (by omega))) ⟨0, hd⟩
    have h2 : 0 ≤ x0 ⟨0, hd⟩ + ((s : ℤ) - 1) - z ⟨0, hd⟩ ∧
        x0 ⟨0, hd⟩ + ((s : ℤ) - 1) - z ⟨0, hd⟩ < (L : ℤ) :=
      NetExt.mem_V.1 (hV (hc ((s : ℤ) - 1) (by omega) (by omega))) ⟨0, hd⟩
    omega
  -- the two potentials
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = M * CG * (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    positivity
  have hGV : ∀ w, |gpot V f w| ≤ D := fun w =>
    (abs_gpot_le V f hM (B := CG * (L : ℝ) ^ 2) (by positivity) hf (hCG L hL z V hV).1
      (fun i j => ((hCG L hL z V hV).2 i j).1) w).trans_eq (by rw [hD]; ring)
  have hGA : ∀ w, |gpot (shift d x0 (cube d s)) f w| ≤ M * (CG * (s : ℝ) ^ 2) :=
    abs_gpot_le _ f hM (by positivity) (fun w hw => hf w (hA hw))
      (hCG s hs1 x0 _ Finset.Subset.rfl).1
      (fun i j => ((hCG s hs1 x0 _ Finset.Subset.rfl).2 i j).1)
  have hGA1 : ∀ w, |gpot (shift d x0 (cube d s)) f w| ≤ D := fun w => by
    have h1 : (s : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 :=
      pow_le_pow_left₀ hs0.le (by exact_mod_cast hsL) 2
    refine (hGA w).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 hCG0.le) hM).trans_eq ?_)
    rw [hD]
    ring
  have hGA2 : ∀ w, |gpot (shift d x0 (cube d s)) f w| ≤ D * δ ^ 2 := fun w => by
    have h1 : (s : ℝ) ^ 2 ≤ (δ * L) ^ 2 := pow_le_pow_left₀ hs0.le hsδ 2
    refine (hGA w).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 hCG0.le) hM).trans_eq ?_)
    rw [hD]
    ring
  -- the right side
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (supNorm (x - y) : ℝ) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Nat.cast_nonneg _
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = S / (δ * L) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact div_nonneg hS0 hδL.le
  have hR : (8 * CG + 4 * d * CH * CG) * M * (L : ℝ) ^ 2
      * (δ ^ 2 + (supNorm (x - y) : ℝ) / (δ * L))
      = 8 * (D * δ ^ 2) + 8 * (D * q) + 4 * d * CH * D * δ ^ 2 + 4 * d * CH * D * q := by
    rw [← hS, ← hq, hD]
    ring
  rw [hR]
  have p1 : 0 ≤ D * δ ^ 2 := by positivity
  have p2 : 0 ≤ D * q := by positivity
  have p3 : 0 ≤ 4 * d * CH * D * δ ^ 2 := by positivity
  have p4 : 0 ≤ 4 * d * CH * D * q := by positivity
  rcases Nat.lt_or_ge s 4 with hs4 | hs4
  · -- a small cube: different points have distance at least one
    by_cases hxy : x = y
    · rw [hxy, sub_self, abs_zero]
      linarith
    have hS1 : 1 ≤ S := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
      have h1 : (x i - y i).natAbs ≤ supNorm (x - y) :=
        Finset.le_sup (f := fun j => ((x - y) j).natAbs) (Finset.mem_univ i)
      have h2 : 1 ≤ supNorm (x - y) := by omega
      rw [hS]
      exact_mod_cast h2
    have hq4 : 1 / 4 ≤ q := by
      have h1 : (s : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ hs4
      rw [hq, div_le_div_iff₀ (by norm_num) hδL]
      linarith
    have h1 := mul_le_mul_of_nonneg_left hq4 hD0
    have h2 := abs_sub (gpot V f x) (gpot V f y)
    linarith [hGV x, hGV y]
  · -- a large cube: the harmonic part varies slowly
    have h1 : |(gpot V f x - gpot (shift d x0 (cube d s)) f x)
        - (gpot V f y - gpot (shift d x0 (cube d s)) f y)| ≤ CH * (2 * D) / s * (d * S) := by
      rw [hS]
      exact harm_osc hCH0.le hCH hs4 x0 (by positivity)
        (fun w => gpot V f w - gpot (shift d x0 (cube d s)) f w)
        (fun w hw => harm_sub hA f hw)
        (fun w => (abs_sub _ _).trans (by linarith [hGV w, hGA1 w])) hx hy
    have h2 : S / s ≤ 2 * q := by
      rw [hq, ← mul_div_assoc, div_le_div_iff₀ hs0 hδL]
      have h3 := mul_le_mul_of_nonneg_left (show δ * L ≤ 2 * s by linarith) hS0
      linarith
    have h4 : CH * (2 * D) / s * (d * S) ≤ 4 * d * CH * D * q := by
      calc CH * (2 * D) / s * (d * S) = 2 * d * CH * D * (S / s) := by ring
        _ ≤ 2 * d * CH * D * (2 * q) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4 * d * CH * D * q := by ring
    have h5 := abs_sub (gpot (shift d x0 (cube d s)) f x) (gpot (shift d x0 (cube d s)) f y)
    have h6 : gpot V f x - gpot V f y
        = ((gpot V f x - gpot (shift d x0 (cube d s)) f x)
          - (gpot V f y - gpot (shift d x0 (cube d s)) f y))
          + (gpot (shift d x0 (cube d s)) f x - gpot (shift d x0 (cube d s)) f y) := by ring
    rw [h6]
    refine (abs_add_le _ _).trans ?_
    linarith [hGA2 x, hGA2 y]

end HeightStacks.Shape
