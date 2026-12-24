/-
`ord:eq:alllower` (o.483-488) with `A_* = A₀ + N / Δ`: the joint expansion, the split of the sets
by the distance of their first vertices, the local mean and the bounds for the distant sets.
-/
import HighDimSeeded.Lower.Pieces2

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology

namespace ArwHighDim.Seeded.Lower

private lemma Sandwich_walk_nonneg {d n : ℕ} (m : ℕ) (a b : Torus d n) :
    0 ≤ (walkT d n ^ m) a b := by
  induction m generalizing b with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> norm_num
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_nonneg fun c _ => mul_nonneg (ih c) ?_
    unfold walkT
    positivity

private lemma Sandwich_T_nonneg {d n : ℕ} (lam r p : ℝ) (α : Torus d n →₀ ℕ) :
    0 ≤ Tsum lam r p α := by
  refine Finset.sum_nonneg fun x _ => integral_nonneg fun κ => ?_
  refine mul_nonneg (Finset.prod_nonneg fun i _ => ?_) (by simp)
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

private lemma Sandwich_Q_nonneg {d n : ℕ} (lam r p : ℝ) (α : Torus d n →₀ ℕ) (H ℓ t : ℕ) :
    0 ≤ Qfar lam r p α H ℓ t :=
  integral_nonneg fun _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (Sandwich_walk_nonneg ℓ x y) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

/-- The arithmetic of the four bounds. Here `U` is the number of occupied sites, `J` the joint
expansion, `R` the sets of small diameter and `b τ³ w` the distant adjacent pairs. -/
private lemma Sandwich_combine
    {U T w Z A₀ a J R S K b c τ C₁ C₂ C₃ C₄ : ℝ} {q : ℕ} (L : ℕ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hT : 0 ≤ T) (hw : 0 ≤ w) (hZ : 0 ≤ Z)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hlo : c * Z - C₁ * τ ^ q * T ≤ U - (A₀ * T + J))
    (hhi : U - (A₀ * T + J) ≤ C₁ * Z + C₁ * τ ^ q * T)
    (hsplit : |J - R - b * τ ^ 3 * w| ≤ C₃ * τ ^ 3 * S)
    (hlocal : |R - a * T| ≤ C₄ * τ ^ 3 * K)
    (hS : S ≤ L * (C₂ * τ * w + C₂ * τ ^ q * T))
    (hK : K ≤ C₂ * τ * w + C₂ * τ ^ q * T) :
    let C := C₁ + (C₃ * L + C₄) * C₂
    (A₀ + a) * T + (b - C * τ) * τ ^ 3 * w + c * Z - C * τ ^ q * T ≤ U ∧
      U ≤ (A₀ + a) * T + (b + C * τ) * τ ^ 3 * w + C * Z + C * τ ^ q * T := by
  intro C
  set M := (C₃ * L + C₄) * C₂ with hM
  have hM0 : 0 ≤ M := by positivity
  have h3 : 0 ≤ τ ^ 3 := by positivity
  have hq : 0 ≤ τ ^ q := by positivity
  have herr : |J - R - b * τ ^ 3 * w| + |R - a * T| ≤ M * τ ^ 4 * w + M * τ ^ q * T := by
    have h1 : C₃ * τ ^ 3 * S ≤ C₃ * τ ^ 3 * (L * (C₂ * τ * w + C₂ * τ ^ q * T)) :=
      mul_le_mul_of_nonneg_left hS (mul_nonneg hC₃ h3)
    have h2 : C₄ * τ ^ 3 * K ≤ C₄ * τ ^ 3 * (C₂ * τ * w + C₂ * τ ^ q * T) :=
      mul_le_mul_of_nonneg_left hK (mul_nonneg hC₄ h3)
    have h4 : M * (τ ^ q * T) * τ ^ 3 ≤ M * (τ ^ q * T) * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hτ hτ1) (mul_nonneg hM0 (mul_nonneg hq hT))
    have e : C₃ * τ ^ 3 * (L * (C₂ * τ * w + C₂ * τ ^ q * T))
        + C₄ * τ ^ 3 * (C₂ * τ * w + C₂ * τ ^ q * T)
          = M * τ ^ 4 * w + M * (τ ^ q * T) * τ ^ 3 := by
      rw [hM]
      ring
    linarith
  have hMC : M ≤ C := le_add_of_nonneg_left hC₁
  have hC₁C : C₁ ≤ C := le_add_of_nonneg_right hM0
  have h5 : M * τ ^ 4 * w ≤ C * τ ^ 4 * w :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMC (by positivity)) hw
  have h6 : C₁ * Z ≤ C * Z := mul_le_mul_of_nonneg_right hC₁C hZ
  have e1 : C * τ ^ q * T = C₁ * τ ^ q * T + M * τ ^ q * T := by
    change (C₁ + M) * τ ^ q * T = _
    ring
  have a1 := abs_le.1 (le_refl |J - R - b * τ ^ 3 * w|)
  have a2 := abs_le.1 (le_refl |R - a * T|)
  have e2 : (b - C * τ) * τ ^ 3 * w = b * τ ^ 3 * w - C * τ ^ 4 * w := by ring
  have e3 : (b + C * τ) * τ ^ 3 * w = b * τ ^ 3 * w + C * τ ^ 4 * w := by ring
  have e4 : (A₀ + a) * T = A₀ * T + a * T := by ring
  constructor
  · linarith [a1.1, a2.1]
  · linarith [a1.2, a2.2]

theorem SandwichPiece_holds : SandwichPiece := by
  intro hjoint hdist hsplit hlocal lam hlam q hq
  obtain ⟨A₀, Ps, L₀, hJ⟩ := hjoint lam hlam q hq
  set L := max L₀ 1 with hL
  have hL1 : 1 ≤ L := le_max_right _ _
  -- the kernel bound with `1 ≤ L`
  have hker : ∀ {d n : ℕ} (C τ : ℝ), 0 ≤ C → 0 ≤ τ → ∀ v w : Torus d n,
      C * τ ^ 3 * ∑ ℓ ∈ Finset.Icc 1 L₀, (walkT d n ^ ℓ) v w
        ≤ C * τ ^ 3 * ∑ ℓ ∈ Finset.Icc 1 L, (walkT d n ^ ℓ) v w := by
    intro d n C τ hC hτ v w
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC (pow_nonneg hτ 3))
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun ℓ _ _ => Sandwich_walk_nonneg ℓ v w
  have htau : ∀ d : ℕ, 0 ≤ tauOf d := fun d => by unfold tauOf; positivity
  obtain ⟨N, Δ, hΔ, hloc⟩ := hlocal lam hlam q L hq hL1 Ps (by
    intro p₀ hp₀
    obtain ⟨C, c, hC, hc, d₀, h⟩ := hJ p₀ hp₀
    refine ⟨C, d₀, fun d hd => ?_⟩
    obtain ⟨n₀, hn⟩ := h d hd
    refine ⟨n₀, fun n hn' z p hz hp v w hvw => ?_⟩
    exact ((hn n hn' z p hz hp 0).2.2 v w hvw).trans (hker C _ hC.le (htau d) v w))
  refine ⟨L, A₀, N, Δ, hL1, hΔ, fun p₀ hp₀ => ?_⟩
  obtain ⟨C₁, c, hC₁, hc, d₁, h₁⟩ := hJ p₀ hp₀
  obtain ⟨C₂, d₂, h₂⟩ := hdist lam hlam q L hq hL1 p₀ hp₀
  obtain ⟨C₃, d₃, h₃⟩ := hsplit lam hlam q L hq hL1 Ps C₁ p₀ hp₀
  obtain ⟨C₄, d₄, h₄⟩ := hloc p₀ hp₀
  set C₂' := max C₂ 0 with hC₂'
  set C₃' := max C₃ 0 with hC₃'
  set C₄' := max C₄ 0 with hC₄'
  have h2 : 0 ≤ C₂' := le_max_right _ _
  have h3 : 0 ≤ C₃' := le_max_right _ _
  have h4 : 0 ≤ C₄' := le_max_right _ _
  have hM : 0 ≤ (C₃' * L + C₄') * C₂' := by positivity
  refine ⟨C₁ + (C₃' * L + C₄') * C₂', c, by linarith, hc,
    max 1 (max d₁ (max d₂ (max d₃ d₄))), fun d hd => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := hd
  obtain ⟨n₁, hn₁⟩ := h₁ d hd1
  obtain ⟨n₂, hn₂⟩ := h₂ d hd2
  obtain ⟨n₃, hn₃⟩ := h₃ d hd3
  obtain ⟨n₄, hn₄⟩ := h₄ d hd4
  refine ⟨max n₁ (max n₂ (max n₃ n₄)), fun n hn z p hz hp α => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨hna, hnb, hnc, hnd⟩ := hn
  have eJ := hn₁ n hna z p hz hp α
  have eD := hn₂ n hnb z p hz hp α
  have eS := hn₃ n hnc z p hz hp α
  have eL := hn₄ n hnd z p hz hp α
  dsimp only at eJ eD eS eL ⊢
  have hτ := htau d
  have hτ1 : tauOf d ≤ 1 := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    unfold tauOf
    rw [div_le_one (by positivity)]
    linarith
  replace eS := eS fun v w hvw =>
    (eJ.2.2 v w hvw).trans (hker C₁ _ hC₁.le hτ v w)
  set τ := tauOf d
  set r := sOf lam + z * τ
  set T := Tsum lam r p α with hTdef
  set w := 2 * (d : ℝ) * Qfar lam r p α (Hsize q L) 1 (Lsize q L) with hwdef
  have hT : 0 ≤ T := Sandwich_T_nonneg _ _ _ _
  have hw : 0 ≤ w := mul_nonneg (by positivity) (Sandwich_Q_nonneg _ _ _ _ _ _ _)
  have hZ : 0 ≤ Zbar lam r p α (2 * q) := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hbound : C₂ * τ * w + C₂ * τ ^ q * T ≤ C₂' * τ * w + C₂' * τ ^ q * T := by
    have hC : C₂ ≤ C₂' := le_max_left _ _
    refine add_le_add ?_ ?_
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hτ) hw
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (pow_nonneg hτ q)) hT
  have hS : ∑ ℓ ∈ Finset.Icc 1 L, Qfar lam r p α (Hsize q L) ℓ (Lsize q L)
      ≤ L * (C₂' * τ * w + C₂' * τ ^ q * T) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun ℓ hℓ => ?_).trans_eq
      (by rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])
    rw [Finset.mem_Icc] at hℓ
    exact (eD.1 ℓ hℓ.1 hℓ.2).trans hbound
  have hK : (EKdef lam r p α (Hsize q L)).toReal ≤ C₂' * τ * w + C₂' * τ ^ q * T :=
    ENNReal.toReal_le_of_le_ofReal
      (add_nonneg (mul_nonneg (mul_nonneg h2 hτ) hw)
        (mul_nonneg (mul_nonneg h2 (pow_nonneg hτ q)) hT))
      (eD.2.trans (ENNReal.ofReal_le_ofReal hbound))
  have hsp := eS.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C₃ 0) (pow_nonneg hτ 3))
    (Finset.sum_nonneg fun ℓ _ => Sandwich_Q_nonneg _ _ _ _ _ _ _))
  have hlc := eL.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C₄ 0) (pow_nonneg hτ 3)) ENNReal.toReal_nonneg)
  have hlo := eJ.1
  have hhi := eJ.2.1
  rw [add_assoc] at hlo hhi
  exact Sandwich_combine L hτ hτ1 hT hw hZ hC₁.le h2 h3 h4 hlo hhi hsp hlc hS hK

end ArwHighDim.Seeded.Lower
