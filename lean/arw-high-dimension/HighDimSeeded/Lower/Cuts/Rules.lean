/-
Cut of the row `RulesStmt` (o.319-331).
  `FreeStmt`     where the free releases `freeC` are supported, and their total size
                 (also used by the cut of `TreeStepStmt`)
  `LateStmt`     a factor differs from its truncation only after a late delivery
  `R1TruncStmt`  the first conjunct for one `j`, with the late events as the error
  `R2TruncStmt`  the increase at one released `j`, with the late events as the error
`rulesPiece_of_cut` proves `RulesPiece`.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Pieces2

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

/-- o.371-380: the free releases act inside `S`, and their total size depends on `|S|` only. -/
def FreeStmt : Prop :=
  ∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ (d n : ℕ) (S F : Finset (Torus d n)), F ⊆ S → S.card ≤ m →
    (∀ x : Rel d n, freeC S F x ≠ 0 →
      x.1 ⊆ S ∧ x.2.1 ⊆ x.1 ∧ x.2.2 ∈ x.1 ∧ x.2.2 ∉ x.2.1) ∧
    (∑ x : Rel d n, |freeC S F x|) ≤ K

/-- o.319-321: changing a factor requires a delivery after the truncation. -/
def LateStmt : Prop :=
  AbelStmt → ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
    p ∈ Set.Ico (0 : ℝ) 1 → ∀ (α : Torus d n →₀ ℕ) (b₀ : ℕ) (S : Finset (Torus d n))
      (j : Torus d n), j ∉ S → ∀ᵐ κ ∂lawT d n lam r p, κ ∈ visT α (insert j S) j →
        ∀ x, κ ∉ lateEv α b₀ S j x →
          (κ ∈ visT α S x ↔ κ ∈ visHat α b₀ S j x) ∧
          (κ ∈ occT α S x ↔ κ ∈ occHat α b₀ S j x)

/-- The truncation error of `(R1)` at `j`. -/
def R1TruncStmt : Prop :=
  AbelStmt → MeasStmt → R1ExactStmt → Interp1Stmt → LateStmt →
    ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Ioo (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
      ∀ (α : Torus d n →₀ ℕ) (b₀ : ℕ) (S F C : Finset (Torus d n)) (j : Torus d n),
        Wf (S, F, C) → j ∈ C →
          |Lf lam r p α S F C - ∑ t' : Term d n, K1 lam r p b₀ (S, F, C) j t' * Lt lam r p α t'|
            ≤ ∑ x ∈ F ∪ C, (lawT d n lam r p).real (lateEv α b₀ S j x)

/-- The truncation error of the increase in `(R2)`; `S` is what stays held. -/
def R2TruncStmt : Prop :=
  AbelStmt → MeasStmt → Interp2Stmt → LateStmt →
    ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Ioo (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
      ∀ (α : Torus d n →₀ ℕ) (b₀ : ℕ) (S F : Finset (Torus d n)) (j : Torus d n),
        j ∉ S → F ⊆ S →
          |(Lf lam r p α S F ∅ - Lf lam r p α (insert j S) F ∅) -
              ∑ t' : Term d n, K2 lam r p b₀ (insert j S, F, ∅) j t' * Lt lam r p α t'|
            ≤ ∑ x ∈ F, (lawT d n lam r p).real (lateEv α b₀ S j x)

/-- In high dimension the shifted density `s + z τ` is a probability. -/
lemma shift_mem {lam : ℝ} (hlam : 0 < lam) : ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d →
    0 < d ∧ ∀ z : ℝ, |z| ≤ 2 → sOf lam + z * tauOf d ∈ Set.Ioo (0 : ℝ) 1 := by
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by positivity)]
    linarith
  set δ := min (sOf lam) (1 - sOf lam) with hδ
  have hδ0 : 0 < δ := lt_min hs0 (by linarith)
  refine ⟨⌈1 / δ⌉₊ + 1, fun d hd => ?_⟩
  have hd1 : 0 < d := by omega
  refine ⟨hd1, fun z hz => ?_⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd1
  have hτ0 : 0 < tauOf d := by
    unfold tauOf
    positivity
  have hdδ : 1 / δ < (d : ℝ) := by
    refine lt_of_le_of_lt (Nat.le_ceil _) ?_
    exact_mod_cast Nat.lt_of_succ_le hd
  have h1 : 1 / (d : ℝ) < δ := by
    rw [div_lt_iff₀ hd']
    rw [div_lt_iff₀ hδ0] at hdδ
    linarith [mul_comm δ (d : ℝ)]
  have h2 : |z * tauOf d| < δ := by
    rw [abs_mul, abs_of_pos hτ0]
    refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_right hz hτ0.le).trans (le_of_eq ?_)) h1
    unfold tauOf
    field_simp
  have h3 := abs_lt.1 h2
  have h4 : δ ≤ sOf lam := min_le_left _ _
  have h5 : δ ≤ 1 - sOf lam := min_le_right _ _
  exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

theorem rulesPiece_of_cut (free : FreeStmt) (late : LateStmt) (r1 : R1TruncStmt)
    (r2 : R2TruncStmt) : RulesPiece := by
  intro abel _ meas sheld r1ex i1 i2 conv lam hlam b₀ m _ p₀ hp₀
  obtain ⟨Cs, ds, hs⟩ := sheld lam hlam b₀ m p₀ hp₀
  obtain ⟨Kf, kf, hf⟩ := free m
  obtain ⟨d₁, h₁⟩ := shift_mem hlam
  set A := max Cs 0 with hA
  have hA0 : 0 ≤ A := le_max_right _ _
  refine ⟨A, max ds d₁, fun d hd => ?_⟩
  obtain ⟨hd1, hr⟩ := h₁ d ((le_max_right _ _).trans hd)
  obtain ⟨ns, Hs⟩ := hs d ((le_max_left _ _).trans hd)
  refine ⟨ns, fun n hn z p hz hp α t hwf hSm _ => ?_⟩
  dsimp only
  set r := sOf lam + z * tauOf d with hrdef
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := hr z hz
  have hp' : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.le.trans hp.1, hp.2⟩
  have hZ : ∀ j x : Torus d n, 0 ≤ Zj lam r p α b₀ j x := fun j x => measureReal_nonneg
  have SH : ∀ (S : Finset (Torus d n)) (j x : Torus d n), S.card ≤ m → j ∉ S →
      (lawT d n lam r p).real (lateEv α b₀ S j x) ≤ A * Zj lam r p α b₀ j x := by
    intro S j x h1 h2
    exact (Hs n hn z p hz hp α S j x h1 h2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hZ j x))
  obtain ⟨S, F, C⟩ := t
  dsimp only at hwf hSm ⊢
  have hFS : F ⊆ S := hwf.1
  have hCS : Disjoint C S := hwf.2
  constructor
  · intro hC
    have hcard : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
    have h1 : ∑ t' : Term d n, Next lam r p b₀ (S, F, C) t' * Lt lam r p α t'
        = (∑ j ∈ C, ∑ t' : Term d n, K1 lam r p b₀ (S, F, C) j t' * Lt lam r p α t')
          / C.card := by
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun t' _ => ?_
      unfold Next
      rw [ite_eq_left hC]
      dsimp only
      rw [← Finset.sum_mul]
      ring
    have h2 : Lt lam r p α (S, F, C) = (∑ _j ∈ C, Lt lam r p α (S, F, C)) / C.card := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp
    rw [h1]
    conv_lhs => rw [h2]
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, Nat.abs_cast, Finset.mul_sum]
    refine div_le_div_of_nonneg_right ?_ hcard.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hjS : j ∉ S := Finset.disjoint_left.1 hCS hj
    refine (r1 abel meas r1ex i1 late d n lam r p hd1 hlam hr01 hp' α b₀ S F C j hwf hj).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => SH S j x hSm hjS
  · intro hC hF
    subst hC
    have hrI : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr01.1.le, hr01.2.le⟩
    have hcv := conv d n lam r p hd1 hlam hrI hp' α S F hF hFS
    have h1 : ∑ t' : Term d n, Next lam r p b₀ (S, F, ∅) t' * Lt lam r p α t'
        = ∑ x : Rel d n, freeC S F x *
            ∑ t' : Term d n, K2 lam r p b₀ (x.1, x.2.1, ∅) x.2.2 t' * Lt lam r p α t' := by
      have : ∀ t' : Term d n, Next lam r p b₀ (S, F, ∅) t' * Lt lam r p α t'
          = ∑ x : Rel d n, freeC S F x *
              (K2 lam r p b₀ (x.1, x.2.1, ∅) x.2.2 t' * Lt lam r p α t') := by
        intro t'
        unfold Next
        rw [ite_eq_right (by simp)]
        dsimp only
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [Finset.sum_congr rfl fun t' _ => this t', Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    have h2 : Lt lam r p α (S, F, ∅) - (Qf lam r p α F +
          ∑ t' : Term d n, Next lam r p b₀ (S, F, ∅) t' * Lt lam r p α t')
        = ∑ x : Rel d n, freeC S F x *
            ((Lf lam r p α (x.1.erase x.2.2) x.2.1 ∅ - Lf lam r p α x.1 x.2.1 ∅) -
              ∑ t' : Term d n, K2 lam r p b₀ (x.1, x.2.1, ∅) x.2.2 t' * Lt lam r p α t') := by
      have h3 : Lt lam r p α (S, F, ∅) = Lf lam r p α S F ∅ := rfl
      rw [h1, h3, hcv]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [h2, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    by_cases hx : freeC S F x = 0
    · rw [hx]
      simp
    obtain ⟨hx1, hx2, hx3, hx4⟩ := (hf d n S F hFS hSm).1 x hx
    obtain ⟨X, E, j⟩ := x
    dsimp only at hx1 hx2 hx3 hx4 ⊢
    have hjX : j ∉ X.erase j := Finset.notMem_erase _ _
    have hEX : E ⊆ X.erase j := fun i hi =>
      Finset.mem_erase.2 ⟨fun h => hx4 (h ▸ hi), hx2 hi⟩
    have h4 := r2 abel meas i2 late d n lam r p hd1 hlam hr01 hp' α b₀ (X.erase j) E j hjX hEX
    rw [Finset.insert_erase hx3] at h4
    have hXm : (X.erase j).card ≤ m :=
      (Finset.card_le_card ((Finset.erase_subset _ _).trans hx1)).trans hSm
    have h5 : (∑ i ∈ E, (lawT d n lam r p).real (lateEv α b₀ (X.erase j) j i))
        ≤ A * ∑ i ∈ E, Zj lam r p α b₀ j i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => SH _ j i hXm hjX
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (h4.trans h5) (abs_nonneg _)).trans (le_of_eq ?_)
    ring

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.rulesPiece_of_cut
