import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements

open Filter
open scoped Topology

namespace ArwHyper

theorem RecordAnalysisStmt_holds : RecordAnalysisStmt := by
  intro d hd hup hlow e M he he4
  classical
  set a : ℕ → ℝ := fun n => d n / (n : ℝ) ^ (1 / 2 - e) with ha
  set b : ℕ → ℝ := fun n => d n / (n : ℝ) ^ (1 / 2 + e) with hb
  have hpow : ∀ (m : ℕ), 1 ≤ m → ∀ s : ℝ, (0 : ℝ) < (m : ℝ) ^ s := fun m hm s =>
    Real.rpow_pos_of_pos (by exact_mod_cast hm) s
  set T : ℝ := |M| + ∑ m ∈ Finset.range (⌈M⌉₊ + 1), |a m| with hT
  have hsum0 : 0 ≤ ∑ m ∈ Finset.range (⌈M⌉₊ + 1), |a m| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hT0 : 0 ≤ T := add_nonneg (abs_nonneg M) hsum0
  have hex : ∃ n, 1 ≤ n ∧ T < a n := by
    obtain ⟨n, hn, h⟩ := hlow (1 / 2 - e) (by linarith) T
    exact ⟨n, hn, (lt_div_iff₀ (hpow n hn _)).2 h⟩
  obtain ⟨n, ⟨hn1, hnT⟩, hmin⟩ : ∃ n, (1 ≤ n ∧ T < a n) ∧ ∀ m < n, ¬ (1 ≤ m ∧ T < a m) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hrec : ∀ m, 1 ≤ m → m < n → a m ≤ a n := fun m hm hmn =>
    le_of_lt (lt_of_le_of_lt (not_lt.1 fun h => hmin m hmn ⟨hm, h⟩) hnT)
  have hnM : M ≤ (n : ℝ) := by
    by_contra h
    have h' : (n : ℝ) < M := not_le.1 h
    have h1 : n ≤ ⌈M⌉₊ := by exact_mod_cast h'.le.trans (Nat.le_ceil M)
    have h2 : |a n| ≤ ∑ m ∈ Finset.range (⌈M⌉₊ + 1), |a m| :=
      Finset.single_le_sum (f := fun m => |a m|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le h1))
    linarith [le_abs_self (a n), abs_nonneg M]
  have hdn : 0 < d n := by
    have h0 : 0 < a n := lt_of_le_of_lt hT0 hnT
    have h1 := mul_pos h0 (hpow n hn1 (1 / 2 - e))
    have h2 : a n * (n : ℝ) ^ (1 / 2 - e) = d n :=
      div_mul_cancel₀ _ (hpow n hn1 _).ne'
    rwa [h2] at h1
  have hbn : 0 < b n := div_pos hdn (hpow n hn1 _)
  obtain ⟨K, hK⟩ := hup (1 / 2 + e / 2) (by linarith)
  have hdecay : Tendsto (fun N : ℕ => K * (N : ℝ) ^ (-(e / 2))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by linarith : 0 < e / 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using h.const_mul K
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hdecay.eventually_lt_const hbn)
  have hbK : ∀ N : ℕ, 1 ≤ N → b N ≤ K * (N : ℝ) ^ (-(e / 2)) := by
    intro N hN
    have h1 : (N : ℝ) ^ (-(e / 2)) * (N : ℝ) ^ (1 / 2 + e) = (N : ℝ) ^ (1 / 2 + e / 2) := by
      rw [← Real.rpow_add (by exact_mod_cast hN)]
      congr 1
      ring
    refine (div_le_iff₀ (hpow N hN _)).2 ?_
    rw [mul_assoc, h1]
    exact hK N hN
  obtain ⟨N, hN, hmax⟩ := Finset.exists_max_image (Finset.Icc n (max N0 n)) b
    ⟨n, Finset.mem_Icc.2 ⟨le_rfl, le_max_right _ _⟩⟩
  have hnN : n ≤ N := (Finset.mem_Icc.1 hN).1
  have hN1 : 1 ≤ N := hn1.trans hnN
  have hbnN : b n ≤ b N := hmax n (Finset.mem_Icc.2 ⟨le_rfl, le_max_right _ _⟩)
  have hbmax : ∀ m, n ≤ m → b m ≤ b N := by
    intro m hm
    by_cases h : m ≤ max N0 n
    · exact hmax m (Finset.mem_Icc.2 ⟨hm, h⟩)
    · have h0 : N0 ≤ m := (le_max_left N0 n).trans (not_le.1 h).le
      exact ((hbK m (hn1.trans hm)).trans (hN0 m h0).le).trans hbnN
  have hab : ∀ m : ℕ, 1 ≤ m → a m = b m * (m : ℝ) ^ (2 * e) := by
    intro m hm
    have h1 : (m : ℝ) ^ (1 / 2 + e) = (m : ℝ) ^ (1 / 2 - e) * (m : ℝ) ^ (2 * e) := by
      rw [← Real.rpow_add (by exact_mod_cast hm)]
      congr 1
      ring
    have h2 := (hpow m hm (1 / 2 - e)).ne'
    have h3 := (hpow m hm (2 * e)).ne'
    simp only [ha, hb, h1]
    field_simp
  have haN : a n ≤ a N := by
    rw [hab n hn1, hab N hN1]
    exact mul_le_mul hbnN
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnN) (by linarith))
      (hpow n hn1 _).le (hbn.le.trans hbnN)
  have hscale : ∀ (m : ℕ) (s : ℝ),
      d N * ((m : ℝ) / N) ^ s = d N / (N : ℝ) ^ s * (m : ℝ) ^ s := by
    intro m s
    rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring
  have hbig : ∀ m, n ≤ m → d m ≤ d N * ((m : ℝ) / N) ^ (1 / 2 + e) := by
    intro m hm
    rw [hscale]
    exact (div_le_iff₀ (hpow m (hn1.trans hm) _)).1 (hbmax m hm)
  refine ⟨N, hN1, hnM.trans (by exact_mod_cast hnN), ?_, fun m hm => ?_⟩
  · have h : d N * (1 / (N : ℝ)) ^ (1 / 2 - e) = a N := by
      have h1 := hscale 1 (1 / 2 - e)
      rw [Nat.cast_one, Real.one_rpow, mul_one] at h1
      exact h1
    rw [h]
    calc M ≤ |M| := le_abs_self M
      _ ≤ T := le_add_of_nonneg_right hsum0
      _ ≤ a N := hnT.le.trans haN
  · split_ifs with hmN
    · rcases lt_or_ge m n with h | h
      · rw [hscale]
        exact (div_le_iff₀ (hpow m hm _)).1 ((hrec m hm h).trans haN)
      · refine (hbig m h).trans (mul_le_mul_of_nonneg_left ?_ (hd N))
        refine Real.rpow_le_rpow_of_exponent_ge ?_ ?_ (by linarith)
        · exact div_pos (by exact_mod_cast hm) (by exact_mod_cast hN1)
        · exact (div_le_one (by exact_mod_cast hN1)).2 (by exact_mod_cast hmN)
    · exact hbig m (hnN.trans (not_le.1 hmN).le)

end ArwHyper

#print axioms ArwHyper.RecordAnalysisStmt_holds
