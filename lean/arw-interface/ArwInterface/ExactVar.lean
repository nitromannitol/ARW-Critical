/-
The mean and the second moment of `A_i + J_i`, the sum of the input term made by the additions
and of the sign term. The input term is a function of the independent uniform addition sites, so
its moments are those of the input variable; the sign term is centred with an explicit second
moment; and the cross term vanishes because the sign sums are orthogonal to every function of
the addition sites.
-/
import ArwInterface.VarModel
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ArwInterface

open Process

/-- The two ways of writing the coefficients of the sign term agree. -/
private lemma a_eq_signCoef (n i : ℕ) : a n i = signCoef n i := by
  funext j
  unfold a signCoef
  split_ifs <;> ring

/-- `A_i` is the input term of the first `n` addition sites. -/
private lemma A_eq_inputA (Φ : Process) (n i : ℕ) (ω : Φ.Ω n) :
    Φ.A n i ω = inputA n i (fun r : Fin n => Φ.X n r) ω := by
  unfold Process.A inputA Process.H
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter, Finset.sum_range]
  rfl

/-- Every count `H_j` lies between `0` and `n`, so `A_i` is bounded. -/
private lemma abs_A_le (Φ : Process) (n i : ℕ) (ω : Φ.Ω n) :
    |Φ.A n i ω| ≤ ∑ j ∈ Finset.Icc 1 n, |G n i j| * ((n : ℝ) + 1) := by
  unfold Process.A
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h0 : (0 : ℝ) ≤ Φ.H n j ω := Nat.cast_nonneg _
  have h1 : (Φ.H n j ω : ℝ) ≤ n := by
    have h := Finset.card_filter_le (Finset.range n) (fun r => Φ.X n r ω = j)
    rw [Finset.card_range] at h
    exact_mod_cast h
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)

/-- `A_i` is measurable, as a function of the finitely many addition sites. -/
private lemma measurable_A (Φ : Process) (hB : Basic Φ) (n i : ℕ) : Measurable (Φ.A n i) := by
  have e : Φ.A n i = (fun x : Fin n → ℕ => inputA n i (fun r (y : Fin n → ℕ) => y r) x) ∘
      (fun ω r => Φ.X n r ω) := funext fun ω => A_eq_inputA Φ n i ω
  rw [e]
  exact Measurable.of_discrete.comp (Measurable.of_eval fun r => ((hB n).2.1 r).2.1)

/-- `A_i + J_i` is square integrable, centred, and its second moment is
`(4 / L - 1 / n) m_i ^ 2 - m_i`. -/
theorem ExactVar_holds : ExactVar := by
  intro hVS hIV Φ hB hC hSM hI n i hi
  obtain ⟨hi1, hin⟩ := Finset.mem_Icc.1 hi
  have := (hB n).1
  -- The addition sites are independent and uniform, so the input variable applies.
  have hind : iIndepFun (fun r : Fin n => Φ.X n r) (Φ.P n) := by
    have h := ((hI n).1.precomp Sum.inl_injective).comp (fun _ (z : ℤ) => z.toNat)
      (fun _ => Measurable.of_discrete)
    convert h using 1
    funext r ω
    simp [indepVar]
  have hlaw : ∀ r : Fin n, ∀ j ∈ Finset.Icc 1 n,
      (Φ.P n).real {ω | Φ.X n r ω = j} = 1 / (n : ℝ) := by
    intro r j hj
    rw [measureReal_def, (hI n).2.1 r r.2 j hj]
    simp
  obtain ⟨-, hmA, hsqA⟩ := hIV (Φ.Ω n) (Φ.P n) n i (fun r => Φ.X n r) hi1 hin
    (fun r => ((hB n).2.1 r).2.1) hind hlaw
  have hA := A_eq_inputA Φ n i
  have hF : ∀ ω, Φ.A n i ω = inputA n i (fun r (y : Fin n → ℕ) => y r) (fun r => Φ.X n r ω) :=
    hA
  have hmeanA : ∫ ω, Φ.A n i ω ∂Φ.P n = 0 := by simp only [hA]; exact hmA
  have hsqA' : ∫ ω, Φ.A n i ω ^ 2 ∂Φ.P n
      = ∑ j ∈ Finset.Icc 1 n, greenK n i j ^ 2 - meanOdo n i ^ 2 / n := by
    simp only [hA]; exact hsqA
  -- Integrability of the two terms.
  have hAb : ∀ᵐ ω ∂Φ.P n, ‖Φ.A n i ω‖ ≤ ∑ j ∈ Finset.Icc 1 n, |G n i j| * ((n : ℝ) + 1) :=
    ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (abs_A_le Φ n i ω)
  have hAm : AEStronglyMeasurable (Φ.A n i) (Φ.P n) :=
    (measurable_A Φ hB n i).aestronglyMeasurable
  have hAL : MemLp (Φ.A n i) 2 (Φ.P n) := MemLp.of_bound hAm _ hAb
  obtain ⟨hSM2, hSMp⟩ := hSM
  obtain ⟨C, hCb⟩ := hSMp 2 le_rfl
  have hJL : MemLp (Φ.J n i) 2 (Φ.P n) := by
    have h := (hCb n (a n i)).1
    rw [ENNReal.ofReal_ofNat] at h
    exact h
  have hAi := hAL.integrable one_le_two
  have hJi := hJL.integrable one_le_two
  have hAJ : Integrable (fun ω => Φ.A n i ω * Φ.J n i ω) (Φ.P n) := hJi.bdd_mul hAm hAb
  -- The sign term is centred.
  have hmeanJ : ∫ ω, Φ.J n i ω ∂Φ.P n = 0 := by
    unfold Process.J
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun j hj => (hC n).2 (fun _ _ => a n i j) j hj
    · exact fun j hj => ((hC n).1 j hj).2.2.const_mul (a n i j)
  -- The cross term vanishes since `A_i` is a function of the addition sites.
  have hcross : ∫ ω, Φ.A n i ω * Φ.J n i ω ∂Φ.P n = 0 := by
    simp only [Process.J, Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun j hj => ?_
      rw [← (hC n).2 (fun x _ => inputA n i (fun r (y : Fin n → ℕ) => y r) x * a n i j) j hj]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only
      rw [hF ω]
      ring
    · exact fun j hj => (((hC n).1 j hj).2.2.const_mul (a n i j)).bdd_mul hAm hAb
  -- The second moment.
  have hA2 := hAL.integrable_sq
  have hJ2 := hJL.integrable_sq
  have h1 : Integrable (fun ω => Φ.A n i ω ^ 2 + 2 * (Φ.A n i ω * Φ.J n i ω)) (Φ.P n) :=
    hA2.add (hAJ.const_mul 2)
  have hJ2int : ∫ ω, Φ.J n i ω ^ 2 ∂Φ.P n = ∑ j ∈ Finset.Icc 1 n, a n i j ^ 2 * m n j :=
    (hSM2 n (a n i)).2
  obtain ⟨-, hG2, hS3⟩ := hVS n i hi1 hin
  have hS3' : ∑ j ∈ Finset.Icc 1 n, a n i j ^ 2 * m n j
      = 8 * meanOdo n i ^ 2 / (3 * ((n : ℝ) + 1))
        - 2 * meanOdo n i / (3 * ((n : ℝ) + 1)) - meanOdo n i := by
    rw [a_eq_signCoef]
    exact hS3
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨hAL.add hJL, by rw [integral_add hAi hJi, hmeanA, hmeanJ, add_zero], ?_⟩
  have e : (fun ω => (Φ.A n i ω + Φ.J n i ω) ^ 2)
      = fun ω => (Φ.A n i ω ^ 2 + 2 * (Φ.A n i ω * Φ.J n i ω)) + Φ.J n i ω ^ 2 := by
    funext ω
    ring
  rw [e, integral_add h1 hJ2, integral_add hA2 (hAJ.const_mul 2), integral_const_mul, hcross,
    hsqA', hJ2int, hS3', hG2]
  unfold varMain
  field_simp
  ring

end ArwInterface
