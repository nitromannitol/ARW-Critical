/-
Lines 843-852: the scales along record lengths exist when no exponent
below one half bounds `d_n`. The exponents are `1 / (j + 9)` and the record at level `j` has
`A >= j + 1`.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements

open Filter MeasureTheory
open scoped Topology ENNReal

namespace ArwHyper

theorem RecordsExistStmt_holds (𝓜 : Set Model) : RecordsExistStmt 𝓜 := by
  intro attain analysis crit lam hlam hno
  have hnorm0 : ∀ (n : ℕ) (θ : ℝ), 0 ≤ normExp (lawLeft lam) (fun ω => errZero lam θ ω n) :=
    fun n θ => Real.sInf_nonneg fun v hv => hv.1.le
  have hd0 : ∀ n, 0 ≤ dNorm lam n := fun n => Real.iSup_nonneg (hnorm0 n)
  have hup : ∀ β : ℝ, 1 / 2 < β → ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → dNorm lam n ≤ K * (n : ℝ) ^ β := by
    intro β hβ
    obtain ⟨K, hK, h⟩ := crit lam β hlam hβ
    refine ⟨K, fun n hn => ciSup_le fun θ => ?_⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact csInf_le ⟨0, fun v hv => hv.1.le⟩ ⟨mul_pos hK (Real.rpow_pos_of_pos hn' β), h n hn θ⟩
  have hdown : ∀ β : ℝ, β < 1 / 2 → ∀ K : ℝ, ∃ n : ℕ, 1 ≤ n ∧
      K * (n : ℝ) ^ β < dNorm lam n := by
    intro β hβ K
    by_contra hcon
    push Not at hcon
    have hK : (0 : ℝ) < max K 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine hno β hβ ⟨max K 1, hK, fun n hn θ => ?_⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hp := Real.rpow_pos_of_pos hn' β
    exact (attain lam hlam n hn).2.2 θ _ (mul_pos hK hp)
      ((hcon n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le))
  have hε : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 9) ∧ 1 / ((j : ℝ) + 9) < 1 / 8 := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact ⟨by positivity, one_div_lt_one_div_of_lt (by norm_num) (by linarith)⟩
  have hrec := fun j : ℕ => analysis (dNorm lam) hd0 hup hdown (1 / ((j : ℝ) + 9)) ((j : ℝ) + 1)
    (hε j).1 (by linarith [(hε j).2])
  choose N hN1 hNM hNlow hNd using hrec
  have hpos : ∀ j, 0 < dNorm lam (N j) := by
    intro j
    refine lt_of_le_of_ne (hd0 _) fun h0 => ?_
    have h1 := hNlow j
    rw [← h0, zero_mul] at h1
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  choose θ hθ using fun j => (attain lam hlam (N j) (hN1 j)).2.1
  refine ⟨fun j => 1 / ((j : ℝ) + 9), ⟨N, fun j m => dNorm lam (N j) * ((m : ℝ) / N j) ^
    (if m ≤ N j then 1 / 2 - 1 / ((j : ℝ) + 9) else 1 / 2 + 1 / ((j : ℝ) + 9)), θ⟩, ?_⟩
  refine
    { lam_mem := hlam
      eps_pos := fun j => (hε j).1
      eps_lt := fun j => (hε j).2
      eps_zero := tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 9 tendsto_natCast_atTop_atTop)
      n_pos := hN1
      n_top := ?_
      d_pos := hpos
      Q_eq := fun j m => rfl
      d_le := fun j m hm => hNd j m hm
      low_top := ?_
      attained := hθ }
  · refine tendsto_atTop_mono (fun j => ?_) tendsto_id
    have : j + 1 ≤ N j := by exact_mod_cast hNM j
    exact le_trans (Nat.le_succ j) this
  · refine tendsto_atTop_mono (fun j => ?_) tendsto_natCast_atTop_atTop
    show (j : ℝ) ≤ dNorm lam (N j) * (((1 : ℕ) : ℝ) / N j) ^
      (if 1 ≤ N j then 1 / 2 - 1 / ((j : ℝ) + 9) else 1 / 2 + 1 / ((j : ℝ) + 9))
    rw [ite_eq_left (hN1 j), Nat.cast_one]
    linarith [hNlow j]

end ArwHyper

#print axioms ArwHyper.RecordsExistStmt_holds
