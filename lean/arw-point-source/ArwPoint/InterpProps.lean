/-
Multilinear interpolation from a lattice: it is continuous, it takes the given values at the
lattice points, and its values lie in any interval which contains the values at the corners.
-/
import ArwPoint.PiecesB

open ArwMonotonicity ArwDensity ArwStacks

namespace ArwPoint

variable {d : ℕ}

/-- The interpolation as a sum over sites of products of hat functions, over any finite set which
contains the corners of the cell. -/
theorem interp_eq_sum_hat (u : Site d → ℝ) (R : ℕ) (x : E d) (S : Finset (Site d))
    (hS : ∀ σ : Fin d → Bool, (fun i => ⌊(R : ℝ) * x i⌋ + if σ i then 1 else 0) ∈ S) :
    interp u R x = ∑ z ∈ S, (∏ i, max 0 (1 - |(R : ℝ) * x i - z i|)) * u z := by
  classical
  set c : (Fin d → Bool) → Site d :=
    fun σ i => ⌊(R : ℝ) * x i⌋ + if σ i then 1 else 0 with hc
  have hinj : Function.Injective c := by
    intro σ τ h
    funext i
    have h1 := congrFun h i
    simp only [hc] at h1
    cases hσ : σ i <;> cases hτ : τ i <;> simp [hσ, hτ] at h1 ⊢
  have hzero : ∀ z ∈ S, z ∉ Finset.univ.image c →
      (∏ i, max 0 (1 - |(R : ℝ) * x i - z i|)) * u z = 0 := by
    intro z _ hz
    obtain ⟨i, hi0, hi1⟩ : ∃ i, z i ≠ ⌊(R : ℝ) * x i⌋ ∧ z i ≠ ⌊(R : ℝ) * x i⌋ + 1 := by
      by_contra h
      push Not at h
      refine hz (Finset.mem_image.2
        ⟨fun i => decide (z i = ⌊(R : ℝ) * x i⌋ + 1), Finset.mem_univ _, funext fun i => ?_⟩)
      by_cases h1 : z i = ⌊(R : ℝ) * x i⌋ + 1
      · simp [hc, h1]
      · have h0 : z i = ⌊(R : ℝ) * x i⌋ := by
          by_contra h0
          exact h1 (h i h0)
        simp [hc, h0]
    have hfar : 1 ≤ |(R : ℝ) * x i - z i| := by
      have h1 := Int.floor_le ((R : ℝ) * x i)
      have h2 := Int.lt_floor_add_one ((R : ℝ) * x i)
      rcases (show z i ≤ ⌊(R : ℝ) * x i⌋ - 1 ∨ ⌊(R : ℝ) * x i⌋ + 2 ≤ z i by omega) with h | h
      · have h3 : (z i : ℝ) ≤ (⌊(R : ℝ) * x i⌋ : ℝ) - 1 := by exact_mod_cast h
        exact le_trans (by linarith) (le_abs_self _)
      · have h3 : (⌊(R : ℝ) * x i⌋ : ℝ) + 2 ≤ z i := by exact_mod_cast h
        exact le_trans (by linarith) (neg_le_abs _)
    have hp : ∏ j, max 0 (1 - |(R : ℝ) * x j - z j|) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_left (by linarith))
    rw [hp, zero_mul]
  have hsub : Finset.univ.image c ⊆ S := fun z hz => by
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hz
    exact hS σ
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image fun σ _ τ _ h => hinj h]
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) rfl
  have h0 := Int.fract_nonneg ((R : ℝ) * x i)
  have h1 := Int.fract_lt_one ((R : ℝ) * x i)
  cases hσ : σ i
  · have e : (R : ℝ) * x i - (c σ i : ℝ) = Int.fract ((R : ℝ) * x i) := by
      simp only [hc, hσ, Bool.false_eq_true, ite_false, add_zero]
      exact Int.self_sub_floor _
    rw [e, abs_of_nonneg h0, max_eq_right (by linarith)]
    simp
  · have e : (R : ℝ) * x i - (c σ i : ℝ) = Int.fract ((R : ℝ) * x i) - 1 := by
      simp only [hc, hσ, ite_true]
      rw [← Int.self_sub_floor]
      push_cast
      ring
    rw [e, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    simp

theorem continuous_interp (u : Site d → ℝ) (R : ℕ) : Continuous (interp u R) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  set S : Finset (Site d) := Fintype.piFinset fun i =>
    Finset.Icc (⌊(R : ℝ) * x₀ i⌋ - 1) (⌊(R : ℝ) * x₀ i⌋ + 2) with hSdef
  have hcoord : ∀ i : Fin d, Continuous fun x : E d => (R : ℝ) * x i := fun i =>
    continuous_const.mul (PiLp.continuous_apply 2 _ i)
  have hnear : ∀ᶠ x in nhds x₀, ∀ i : Fin d, |(R : ℝ) * x i - (R : ℝ) * x₀ i| < 1 := by
    refine Filter.eventually_all.2 fun i => ?_
    exact (((hcoord i).sub continuous_const).abs.tendsto x₀).eventually_lt_const (by simp)
  have hsum : Continuous fun x : E d =>
      ∑ z ∈ S, (∏ i, max 0 (1 - |(R : ℝ) * x i - z i|)) * u z := by
    refine continuous_finsetSum _ fun z _ => Continuous.mul ?_ continuous_const
    exact continuous_finsetProd _ fun i _ =>
      continuous_const.max (continuous_const.sub ((hcoord i).sub continuous_const).abs)
  refine hsum.continuousAt.congr (hnear.mono fun x hx => (interp_eq_sum_hat u R x S ?_).symm)
  intro σ
  rw [hSdef, Fintype.mem_piFinset]
  intro i
  have h := abs_lt.1 (hx i)
  have h1 : ⌊(R : ℝ) * x₀ i⌋ - 1 ≤ ⌊(R : ℝ) * x i⌋ := by
    rw [← Int.floor_sub_one]
    exact Int.floor_le_floor (by linarith [h.1])
  have h2 : ⌊(R : ℝ) * x i⌋ ≤ ⌊(R : ℝ) * x₀ i⌋ + 1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_le_floor (by linarith [h.2])
  rw [Finset.mem_Icc]
  split_ifs <;> omega

theorem InterpProps_holds : InterpProps := by
  intro d u R hR
  refine ⟨continuous_interp u R, fun y => ?_, fun x c C h => ?_⟩
  · have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have e : ∀ i, (R : ℝ) * scaled R y i = (y i : ℝ) := fun i => by
      change (R : ℝ) * ((y i : ℝ) / R) = _
      field_simp
    unfold interp
    simp only [e, Int.fract_intCast, Int.floor_intCast]
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro σ _ hσ
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hσ
      rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
      have h1 : σ i = true := by simpa using hi
      simp [h1]
    · simp
  · unfold interp
    have h1 : ∑ σ : Fin d → Bool, ∏ i, (if σ i then Int.fract ((R : ℝ) * x i)
        else 1 - Int.fract ((R : ℝ) * x i)) = 1 := by
      rw [← Fintype.prod_sum fun i (b : Bool) =>
        if b then Int.fract ((R : ℝ) * x i) else 1 - Int.fract ((R : ℝ) * x i)]
      exact Finset.prod_eq_one fun i _ => by simp
    refine (convex_Icc c C).sum_mem (fun σ _ => Finset.prod_nonneg fun i _ => ?_) h1
      fun σ _ => h σ
    split_ifs
    · exact Int.fract_nonneg _
    · exact sub_nonneg.2 (Int.fract_lt_one _).le

end ArwPoint
