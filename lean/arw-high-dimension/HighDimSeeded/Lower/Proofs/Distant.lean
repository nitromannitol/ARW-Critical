/-
The distant pairs of the lower bound (`DistantPiece`). The number of deferred deliveries is bounded
by the block estimate. `Q_ℓ(L)` is brought down to `Q_1` by applying the propagation bound at most
`ℓ - 1` times, halving the length each time, and the common-ancestor bound takes each `Q_1(t)` back
to `Q_1(L)`. Only the inequalities of the premises and the signs of `Q_ℓ` and `T` are used.
-/
import HighDimSeeded.Lower.Pieces2
import HighDimSeeded.Lower.Proofs.Shared.WalkPow

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

variable {d n : ℕ}

private lemma ind_nonneg_distant {Ω : Type} (A : Set Ω) (ω : Ω) : 0 ≤ ind A ω :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) ω

private lemma Qfar_nonneg_distant (lam r p : ℝ) (α : Torus d n →₀ ℕ) (H ℓ t : ℕ) :
    0 ≤ Qfar lam r p α H ℓ t :=
  integral_nonneg fun _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (LowerCut.walk_nonneg x y ℓ) (ind_nonneg_distant _ _)

private lemma Tsum_nonneg_distant (lam r p : ℝ) (α : Torus d n →₀ ℕ) : 0 ≤ Tsum lam r p α :=
  Finset.sum_nonneg fun v _ => integral_nonneg fun κ => by
    simp only [Pi.zero_apply, Finset.prod_singleton, Finset.prod_empty, mul_one]
    exact ind_nonneg_distant _ _

/-- Every length used in the halving is above the range of the common-ancestor bound. -/
private lemma lt_halved (q L₀ j : ℕ) (hj : j ≤ L₀) : 2 * q + 1 < Lsize q L₀ / 2 ^ j := by
  have h : (2 * q + 2) * 2 ^ j ≤ Lsize q L₀ := by
    unfold Lsize
    rw [mul_comm (2 ^ (L₀ + 1))]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).2 h
  omega

/-- The iteration of the propagation bound along the halved lengths. -/
private lemma halving (Q : ℕ → ℕ → ℝ) (P M : ℝ) (L L₀ : ℕ) (hP : 1 ≤ P) (hM : 0 ≤ M)
    (hprop : ∀ ℓ t, 2 ≤ ℓ → 2 ≤ t → Q ℓ t ≤ P * (Q (ℓ - 1) (t / 2) + Q 1 (t / 2)))
    (hone : ∀ j ≤ L₀, Q 1 (L / 2 ^ j) ≤ M) (htwo : ∀ j ≤ L₀, 2 ≤ L / 2 ^ j)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∀ j, j + ℓ ≤ L₀ + 1 → Q ℓ (L / 2 ^ j) ≤ (2 * P) ^ (ℓ - 1) * M := by
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    intro j hj
    simpa using hone j (by omega)
  | succ ℓ hℓ ih =>
    intro j hj
    have hhalf : L / 2 ^ j / 2 = L / 2 ^ (j + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
    have h1 := hprop (ℓ + 1) (L / 2 ^ j) (by omega) (htwo j (by omega))
    rw [Nat.add_sub_cancel, hhalf] at h1
    have h2 := ih (j + 1) (by omega)
    have h3 : Q 1 (L / 2 ^ (j + 1)) ≤ (2 * P) ^ (ℓ - 1) * M :=
      (hone (j + 1) (by omega)).trans (le_mul_of_one_le_left hM (one_le_pow₀ (by linarith)))
    refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by linarith)).trans_eq ?_)
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

theorem DistantPiece_holds : DistantPiece := by
  intro hprop hanc hdef _ lam hlam q L₀ hq _ p₀ hp₀
  obtain ⟨CP, dP, hP⟩ := hprop lam hlam (Hsize q L₀) p₀ hp₀
  obtain ⟨CA, dA, hA⟩ := hanc lam hlam q L₀ hq p₀ hp₀
  obtain ⟨CD, dD, hD⟩ := hdef lam hlam q L₀ hq p₀ hp₀
  set P := max CP 1 with hPdef
  set B := max CA 1 with hBdef
  have hP1 : 1 ≤ P := le_max_right _ _
  have hB1 : 1 ≤ B := le_max_right _ _
  set C := max ((2 * P) ^ L₀ * B) (max CD 0) with hCdef
  refine ⟨C, max 1 (max dP (max dA dD)), fun d hd => ?_⟩
  obtain ⟨nP, hnP⟩ := hP d (by omega)
  obtain ⟨nA, hnA⟩ := hA d (by omega)
  obtain ⟨nD, hnD⟩ := hD d (by omega)
  refine ⟨max nP (max nA nD), fun n hn z p hz hp α => ?_⟩
  intro τ r w
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hτ0 : 0 ≤ τ := by
    change (0 : ℝ) ≤ 1 / (2 * d)
    positivity
  have hτw : τ * w = Qfar lam r p α (Hsize q L₀) 1 (Lsize q L₀) := by
    change 1 / (2 * (d : ℝ)) * (2 * d * Qfar lam r p α (Hsize q L₀) 1 (Lsize q L₀)) = _
    field_simp
  have hw : 0 ≤ τ * w := hτw ▸ Qfar_nonneg_distant _ _ _ _ _ _ _
  have hT : 0 ≤ τ ^ q * Tsum lam r p α :=
    mul_nonneg (pow_nonneg hτ0 _) (Tsum_nonneg_distant _ _ _ _)
  set E := τ * w + τ ^ q * Tsum lam r p α with hE
  have hE0 : 0 ≤ E := add_nonneg hw hT
  have hC : C * τ * w + C * τ ^ q * Tsum lam r p α = C * E := by
    rw [hE]
    ring
  refine ⟨fun ℓ h1 h2 => ?_, ?_⟩
  · have hstep : ∀ ℓ t, 2 ≤ ℓ → 2 ≤ t → Qfar lam r p α (Hsize q L₀) ℓ t
        ≤ P * (Qfar lam r p α (Hsize q L₀) (ℓ - 1) (t / 2)
          + Qfar lam r p α (Hsize q L₀) 1 (t / 2)) := fun ℓ t hℓ ht =>
      (hnP n (by omega) z p hz hp α ℓ t hℓ ht).trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (add_nonneg (Qfar_nonneg_distant _ _ _ _ _ _ _)
          (Qfar_nonneg_distant _ _ _ _ _ _ _)))
    have hone : ∀ j ≤ L₀, Qfar lam r p α (Hsize q L₀) 1 (Lsize q L₀ / 2 ^ j) ≤ B * E := by
      intro j hj
      have h : Qfar lam r p α (Hsize q L₀) 1 (Lsize q L₀ / 2 ^ j)
          - Qfar lam r p α (Hsize q L₀) 1 (Lsize q L₀) ≤ CA * τ ^ q * Tsum lam r p α :=
        hnA n (by omega) z p hz hp α _ (lt_halved q L₀ j hj) (Nat.div_le_self _ _)
      have h' : CA * τ ^ q * Tsum lam r p α ≤ B * (τ ^ q * Tsum lam r p α) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hT
      have h'' : τ * w ≤ B * (τ * w) := le_mul_of_one_le_left hw hB1
      rw [hE, mul_add]
      linarith
    have htwo : ∀ j ≤ L₀, 2 ≤ Lsize q L₀ / 2 ^ j := fun j hj => by
      have := lt_halved q L₀ j hj
      omega
    have h := halving (Qfar lam r p α (Hsize q L₀)) P (B * E) (Lsize q L₀) L₀ hP1
      (mul_nonneg (by linarith) hE0) hstep hone htwo ℓ h1 0 (by omega)
    rw [pow_zero, Nat.div_one] at h
    rw [hC]
    refine h.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hE0
    refine (mul_le_mul_of_nonneg_right ?_ (by linarith)).trans (le_max_left _ _)
    exact pow_le_pow_right₀ (by linarith) (by omega)
  · refine (hnD n (by omega) z p hz hp α).trans (ENNReal.ofReal_le_ofReal ?_)
    change CD * τ * w + CD * τ ^ q * Tsum lam r p α
      ≤ C * τ * w + C * τ ^ q * Tsum lam r p α
    have h : CD * E ≤ C * E :=
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hE0
    rw [hE, mul_add, mul_add] at h
    linarith

end ArwHighDim.Seeded.Lower
