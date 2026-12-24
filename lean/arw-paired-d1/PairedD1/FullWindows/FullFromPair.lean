/-
From two sites to `g` sites: `eq:prod` (l.174) with `g / 2` blocks of two sites and, when `g` is
odd, a last block of one site. Each block of two costs `3 * (5 / 16)`.
-/
import PairedD1.FullWindows.Statements

open MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwHyper
open scoped ENNReal Classical

namespace ArwPaired

theorem FullFromPair_holds : FullFromPair := by
  intro pPair pProd pModels g
  obtain ⟨M, hM, -⟩ := pModels.2.1 0 ⟨le_rfl, zero_le_one⟩
  have hall : ∀ m : ℕ, M.all (Fin m) = parityBits := fun m => (pModels.2.2 (Fin m) M).2 hM
  set full : (m : ℕ) → Set (Fin m → Bool) := fun _ => {x | ∀ j, x j = true} with hfull
  set π : ℕ → ℝ := fun m => ((lineZ m).stat parityBits).real (full m) with hπ
  have hfin : ∀ m, IsZeroOrProbabilityMeasure ((lineZ m).stat (parityBits (V := Fin m))) := by
    intro m
    unfold Net.stat Net.lawF
    infer_instance
  have hπ0 : ∀ m, 0 ≤ π m := fun m => measureReal_nonneg
  have hπ1 : ∀ m, π m ≤ 1 := fun m => by
    have := hfin m
    exact measureReal_le_one
  have hπ2 : π 2 ≤ 5 / 16 := pPair
  change π g ≤ (15 / 16 : ℝ) ^ (g / 2)
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℕ, ∀ i, s i = min (2 * i) g := ⟨_, fun _ => rfl⟩
  obtain ⟨k, r, hr, hk, hg⟩ : ∃ k r : ℕ, r < 2 ∧ g / 2 = k ∧ g = 2 * k + r :=
    ⟨g / 2, g % 2, Nat.mod_lt _ two_pos, rfl, (Nat.div_add_mod g 2).symm⟩
  have hsh : s (k + r) = g := by rw [hs]; omega
  have key := pProd M (k + r) s (by rw [hs]; omega) (fun i _ => by rw [hs, hs]; omega)
    (fun i => full (s (i + 1) - s i))
  simp only [hall] at key
  change _ ≤ (∏ i ∈ Finset.range (k + r), (((s (i + 1) - s i : ℕ) : ℝ) + 1))
    / ((s (k + r) : ℝ) + 1) * ∏ i ∈ Finset.range (k + r), π (s (i + 1) - s i) at key
  have hmono : π (s (k + r)) ≤ ((lineZ (s (k + r))).stat parityBits).real
      {x | ∀ i < k + r, block (s i) (s (i + 1) - s i) x ∈ full (s (i + 1) - s i)} := by
    have := hfin (s (k + r))
    refine measureReal_mono (fun x hx i _ => ?_)
    intro j
    unfold block
    split_ifs with h
    · exact hx _
    · have h1 := j.2
      have h2 : s (i + 1) ≤ s (k + r) := by rw [hsh, hs]; omega
      omega
  have h2 : ∀ i ∈ Finset.range k, s (i + 1) - s i = 2 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hs, hs]; omega
  have h1 : ∀ i ∈ Finset.range r, s (k + i + 1) - s (k + i) = 1 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hs, hs]; omega
  have hA : ∏ i ∈ Finset.range (k + r), (((s (i + 1) - s i : ℕ) : ℝ) + 1) = 3 ^ k * 2 ^ r := by
    have e2 : ∏ i ∈ Finset.range k, (((s (i + 1) - s i : ℕ) : ℝ) + 1)
        = ∏ _i ∈ Finset.range k, (3 : ℝ) :=
      Finset.prod_congr rfl fun i hi => by rw [h2 i hi]; norm_num
    have e1 : ∏ i ∈ Finset.range r, (((s (k + i + 1) - s (k + i) : ℕ) : ℝ) + 1)
        = ∏ _i ∈ Finset.range r, (2 : ℝ) :=
      Finset.prod_congr rfl fun i hi => by rw [h1 i hi]; norm_num
    rw [Finset.prod_range_add, e2, e1, Finset.prod_const, Finset.prod_const,
      Finset.card_range, Finset.card_range]
  have hB : ∏ i ∈ Finset.range (k + r), π (s (i + 1) - s i) ≤ (5 / 16 : ℝ) ^ k := by
    rw [Finset.prod_range_add]
    have e2 : ∏ i ∈ Finset.range k, π (s (i + 1) - s i) = π 2 ^ k := by
      rw [Finset.prod_congr rfl fun i hi => congrArg π (h2 i hi), Finset.prod_const,
        Finset.card_range]
    have e1 : ∏ i ∈ Finset.range r, π (s (k + i + 1) - s (k + i)) ≤ 1 := by
      interval_cases r <;> simp [hπ1]
    have e3 : π 2 ^ k ≤ (5 / 16 : ℝ) ^ k := pow_le_pow_left₀ (hπ0 2) hπ2 k
    rw [e2]
    calc _ ≤ (5 / 16 : ℝ) ^ k * 1 :=
          mul_le_mul e3 e1 (Finset.prod_nonneg fun i _ => hπ0 _) (by positivity)
      _ = _ := mul_one _
  have hC : (3 ^ k * 2 ^ r : ℝ) / ((s (k + r) : ℝ) + 1) ≤ 3 ^ k := by
    have h : (2 : ℝ) ^ r ≤ (g : ℝ) + 1 := by
      have : 2 ^ r ≤ g + 1 := by
        interval_cases r
        · omega
        · omega
      exact_mod_cast this
    rw [hsh, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hfinal := hmono.trans key
  rw [hA] at hfinal
  have := hfinal.trans (mul_le_mul hC hB (Finset.prod_nonneg fun i _ => hπ0 _) (by positivity))
  rw [hsh, ← mul_pow] at this
  rw [hk]
  refine this.trans (le_of_eq ?_)
  norm_num

end ArwPaired

#print axioms ArwPaired.FullFromPair_holds
