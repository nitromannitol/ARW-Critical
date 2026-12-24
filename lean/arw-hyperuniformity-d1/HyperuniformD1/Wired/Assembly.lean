import HyperuniformD1.Wired.Statements
import ArwDensity.DensityExists
import ArwDensity.DensityConjectureFinal
import ArwMonotonicity.Main

/-!
The wired limit in every dimension and the fluctuations in dimension one: the theorems of
`Wired.Statements` from the intermediate statements there.
-/

open Filter MeasureTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology

namespace ArwHyper.Wired

/-- The density of the limit is the critical one, so the two centrings agree. -/
theorem dens_eq (hU : UniqueStmt) {lam : ℝ} (hlam : 0 < lam) {μ : Measure (Site 1 → Bool)}
    (hμ : IsWiredLimit 1 lam μ) : dens 1 μ = (rhoC 1 lam : ℝ) := by
  obtain ⟨_, _, _, ν, hν, h⟩ := density_conjecture_holds 1 lam le_rfl hlam
  rw [hU 1 lam μ ν hμ hν, h]

/-- The tail on every finite domain from the tail on the interval itself and in the limit. -/
theorem tailAt_of (hD : AllDomains) {lam β c c' C C' : ℝ} (hlam : 0 < lam) (hC : 0 < C)
    (hC' : 0 < C')
    (h : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 1 ≤ t →
      tailV lam (seg 1 n) (seg 1 n) ((rhoC 1 lam : ℝ) * n) (t * (n : ℝ) ^ β)
        ≤ C * Real.exp (-(c * t)))
    (h' : ∀ μ : Measure (Site 1 → Bool), IsWiredLimit 1 lam μ → ∀ (x : ℤ) (n : ℕ), 1 ≤ n →
      ∀ t : ℝ, 1 ≤ t → tailZ μ (seg x n) ((rhoC 1 lam : ℝ) * n) (t * (n : ℝ) ^ β)
        ≤ C' * Real.exp (-(c' * t))) :
    TailAt lam β (min c c') (C + C') := by
  have key : ∀ t : ℝ, 1 ≤ t → Real.exp (-(c * t)) ≤ Real.exp (-(min c c' * t)) ∧
      Real.exp (-(c' * t)) ≤ Real.exp (-(min c c' * t)) := fun t ht =>
    ⟨Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))),
      Real.exp_le_exp.2
        (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)))⟩
  obtain ⟨μ, hμ⟩ := exists_isWiredLimit (d := 1) le_rfl hlam
  constructor
  · intro V x n hn hV t ht
    have h1 := hD lam hlam μ hμ V x n hV ((rhoC 1 lam : ℝ) * n) (t * (n : ℝ) ^ β)
    have h2 := h n hn t ht
    have h3 := h' μ hμ x n hn t ht
    have h4 := mul_le_mul_of_nonneg_left (key t ht).1 hC.le
    have h5 := mul_le_mul_of_nonneg_left (key t ht).2 hC'.le
    rw [add_mul]
    linarith
  · intro ν hν x n hn t ht
    have h3 := h' ν hν x n hn t ht
    have h5 := mul_le_mul_of_nonneg_left (key t ht).2 hC'.le
    have h6 := mul_nonneg hC.le (Real.exp_pos (-(min c c' * t))).le
    rw [add_mul]
    linarith

/-- The first bound on every finite domain. -/
theorem firstBound_of (hD : AllDomains) (h : FirstBoundLine) : FirstBound := by
  intro lam hlam β hβ
  obtain ⟨c, C, hc, hC, h1, h2⟩ := h lam hlam β hβ
  exact ⟨min c c, C + C, lt_min hc hc, add_pos hC hC,
    tailAt_of hD hlam hC hC (fun n hn => h1 n 1 n hn subset_rfl) h2⟩

/-- The critical theorem, part 2, on every finite domain. -/
theorem critTwoAll_of (hD : AllDomains) (h : CritTwoLine) (h' : CritTwo) (hV : VarStmt) :
    CritTwoAll := by
  intro lam β β' hlam hβ hb h1 h2
  obtain ⟨c, C, hc, hC, ht⟩ := h lam β β' hlam hβ hb h1 h2
  obtain ⟨c', C', hc', hC', ht'⟩ := h' lam β β' hlam hβ hb h1 h2
  have ht2 := tailAt_of hD hlam hC hC' ht ht'
  obtain ⟨K, hK, _, hz⟩ := hV lam β' _ _ hlam (lt_min hc hc') (add_pos hC hC') ht2
  exact ⟨min c c', C + C', lt_min hc hc', add_pos hC hC', ht2, K, hK, hz⟩

/-- The statement `Fluctuations`, from an exponent below one half and the two statements above. -/
theorem fluctuations_of (hS : SmallBound) (hT : CritTwoAll) (hV : VarStmt) : Fluctuations := by
  intro lam hlam
  obtain ⟨β, hβ, hb⟩ := hS lam hlam
  have h0 : max β 0 < 1 / 2 := max_lt hβ (by norm_num)
  have h1 : max β 0 < (max β 0 + 1 / 2) / 2 := by linarith
  have h2 : (max β 0 + 1 / 2) / 2 < 1 / 2 := by linarith
  obtain ⟨c, C, hc, hC, ht, _⟩ := hT lam β _ hlam hβ hb h1 h2
  obtain ⟨K, hK, hv, hz⟩ := hV lam _ c C hlam hc hC ht
  have hle : ∀ t : ℝ, C * Real.exp (-(c * t)) ≤ max C K * Real.exp (-(c * t)) := fun t =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hle' : ∀ n : ℕ, K * (n : ℝ) ^ (2 * ((max β 0 + 1 / 2) / 2))
      ≤ max C K * (n : ℝ) ^ (2 * ((max β 0 + 1 / 2) / 2)) := fun n =>
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact ⟨(max β 0 + 1 / 2) / 2, c, max C K, lt_of_le_of_lt (le_max_right _ _) h1, h2, hc,
    lt_max_of_lt_left hC,
    ⟨fun V x n hn hx t h => (ht.1 V x n hn hx t h).trans (hle t),
      fun μ hμ x n hn t h => (ht.2 μ hμ x n hn t h).trans (hle t)⟩,
    fun V x n hn hx => (hv V x n hn hx).trans (hle' n),
    fun μ hμ x n hn => (hz μ hμ x n hn).trans (hle' n)⟩

/-- Theorem 1.1, from the form that is centred at the critical density. -/
theorem fluctTheorem_of (hU : UniqueStmt) (h : Fluctuations) : FluctTheorem := by
  intro lam hlam
  obtain ⟨β, c, C, h0, h1, hc, hC, ht, hv, hz⟩ := h lam hlam
  refine ⟨β, c, C, h0, h1, hc, hC, fun μ hμ => ?_⟩
  rw [dens_eq hU hlam hμ]
  exact ⟨fun V x n hn hx => ⟨ht.1 V x n hn hx, hv V x n hn hx⟩,
    fun x n hn => ⟨ht.2 μ hμ x n hn, hz μ hμ x n hn⟩⟩

/--
Theorems 1.1 and 1.2, and their forms in every finite domain, from ten statements. `small`, `zero`,
`ret`, `first` and `two` are also used for the statement `Hyperuniform`; the other five are about
the wired limit.
-/
theorem wired_of (small : SmallBound) (zero : ZeroCount) (ret : NeedReturn)
    (first : FirstBoundLine) (two : CritTwo)
    (pUnique : UniqueStmt) (pLimit : LimitStmt) (pLine : CritTwoLineStmt) (pDom : AllDomains)
    (pVar : VarStmt) : LimitTheorem ∧ FirstBound ∧ CritTwoAll ∧ FluctTheorem :=
  have h := critTwoAll_of pDom (pLine zero ret) two pVar
  ⟨pLimit wiredLimit, firstBound_of pDom first, h,
    fluctTheorem_of pUnique (fluctuations_of small h pVar)⟩

end ArwHyper.Wired
