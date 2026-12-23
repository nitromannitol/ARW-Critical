/-
The geometry of the visited set in three points: their statements, and the implication to `GeometryPiece` of
`Root.lean`. None of the three points is proved here. "l." is the line of excursions.tex.

Throughout, `L = log m`, `t = tOf d m = (d-1) L - (d+4) log L`, `k = kOf d m = m^(d-1) L^(-d-1)` and the shell
is `S(m, t)`.
-/
import ArwExcursions.Root

open MeasureTheory ArwMonotonicity ArwDensity ArwPoint
open scoped Topology NNReal

namespace ArwExcursions

/-- Point (i) (l.208-221): the filled set is finite, stays within the radius `m`, and has at most `C log m`
times as many sites in the shell as `A`. No bound on the number of sites of `A` in the shell is assumed. -/
def FillStatement : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam → ∃ (C : ℝ) (m0 : ℕ), ∀ m : ℕ, m0 ≤ m → ∀ A : Set (Site d),
    A.Finite → outRad d A ≤ m →
    (filled d A).Finite ∧ (∀ x ∈ filled d A, ‖toE d x‖ ≤ m) ∧
    ((filled d A ∩ shell d lam m (tOf d m)).ncard : ℝ)
      ≤ C * Real.log m * (A ∩ shell d lam m (tOf d m)).ncard

/-- What points (ii) and (iii) use of the filled set (l.221): finite, within the radius `m`, and `O(Lk)` sites in
the shell, with the constant `C1`. -/
def FewInShell (d : ℕ) (lam C1 : ℝ) (m : ℕ) (F : Set (Site d)) : Prop :=
  F.Finite ∧ (∀ x ∈ F, ‖toE d x‖ ≤ m) ∧
    ((F ∩ shell d lam m (tOf d m)).ncard : ℝ) ≤ C1 * Real.log m * kOf d m

/-- Point (ii) (l.223-239): the volume radius. Stated for every such set, not only for filled ones. -/
def VolumeStatement : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam → ∀ C1 : ℝ, ∃ (C : ℝ) (m0 : ℕ), ∀ m : ℕ, m0 ≤ m →
    ∀ F : Set (Site d), FewInShell d lam C1 m F → volRad d F ≤ m - tOf d m * bBar d lam + C

/-- Point (iii) (l.241-247): the inner radius. Stated for every such set, not only for filled ones. -/
def InnerStatement : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam → ∀ C1 : ℝ, ∃ (C : ℝ) (m0 : ℕ), ∀ m : ℕ, m0 ≤ m →
    ∀ F : Set (Site d), FewInShell d lam C1 m F → inRad d F ≤ m - tOf d m * bStar d lam + C

/-! ### The three pieces, each from the two facts on the rate -/

def FillPiece : Prop := RateRootStatement → RateLipschitzStatement → FillStatement

def VolumePiece : Prop := RateRootStatement → RateLipschitzStatement → VolumeStatement

def InnerPiece : Prop := RateRootStatement → RateLipschitzStatement → InnerStatement

/-- The three points give the geometry (l.249, the substitution of `t`). -/
theorem geometryPiece_of_points (fill : FillPiece) (vol : VolumePiece) (inner : InnerPiece) :
    GeometryPiece := by
  intro root lip d lam hd hlam
  obtain ⟨C1, m1, h1⟩ := fill root lip d lam hd hlam
  obtain ⟨C2, m2, h2⟩ := vol root lip d lam hd hlam (max C1 0)
  obtain ⟨C3, m3, h3⟩ := inner root lip d lam hd hlam (max C1 0)
  refine ⟨(d + 4) * (|bStar d lam| + |bBar d lam|) + (|C2| + |C3|),
    max (max m1 m2) (max m3 ⌈Real.exp (Real.exp 1)⌉₊), fun m hm A hA hR hk => ?_⟩
  obtain ⟨hFfin, hFR, hFS⟩ := h1 m (by omega) A hA hR
  have hexp : Real.exp (Real.exp 1) ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (Real.exp 1)⌉₊ ≤ m by omega))
  have hm0 : (0 : ℝ) < m := (Real.exp_pos _).trans_le hexp
  have hL : Real.exp 1 ≤ Real.log m := (Real.le_log_iff_exp_le hm0).2 hexp
  have hL0 : 0 < Real.log m := (Real.exp_pos _).trans_le hL
  have hLL : 1 ≤ Real.log (Real.log m) := (Real.le_log_iff_exp_le hL0).2 hL
  have hk' : ((A ∩ shell d lam m (tOf d m)).ncard : ℝ) ≤ kOf d m := le_of_lt hk
  have few : FewInShell d lam (max C1 0) m (filled d A) := by
    refine ⟨hFfin, hFR, hFS.trans ?_⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0.le) hk' (Nat.cast_nonneg _)
      (mul_nonneg (le_max_right _ _) hL0.le)
  have hv := h2 m (by omega) _ few
  have hi := h3 m (by omega) _ few
  have key : ∀ b c : ℝ, b ≤ |bStar d lam| + |bBar d lam| → c ≤ |C2| + |C3| →
      (d + 4) * Real.log (Real.log m) * b + c
        ≤ ((d + 4) * (|bStar d lam| + |bBar d lam|) + (|C2| + |C3|)) * Real.log (Real.log m) := by
    intro b c hb hc
    have h4 : (0 : ℝ) ≤ (d + 4) * Real.log (Real.log m) :=
      mul_nonneg (by positivity) (zero_le_one.trans hLL)
    have hb' := mul_le_mul_of_nonneg_left hb h4
    have hc' : c ≤ (|C2| + |C3|) * Real.log (Real.log m) :=
      hc.trans (le_mul_of_one_le_right (by positivity) hLL)
    linarith
  unfold tOf at hv hi
  refine ⟨hFfin, ?_, ?_⟩
  · have := key (bStar d lam) C3 ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
    linarith
  · have := key (bBar d lam) C2 ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
    linarith

end ArwExcursions

#print axioms ArwExcursions.geometryPiece_of_points
