import StoredChipsThreshold.Claims

/-!
`GrowthChain`. From a good site of value `M` one comes to a site of value at least
`(1 + κ) M` within the distance `C √M`. The distances form a geometric series, so the whole way is
bounded by a constant times the square root of the last value.
-/

open ArwMonotonicity ArwDensity ArwStacks

namespace HeightStacks.Threshold

private lemma supNorm_sub_le {d : ℕ} (x y z : Site d) :
    supNorm (x - z) ≤ supNorm (x - y) + supNorm (y - z) := by
  refine Finset.sup_le fun k _ => ?_
  have h1 : ((x - y) k).natAbs ≤ supNorm (x - y) :=
    Finset.le_sup (f := fun k => ((x - y) k).natAbs) (Finset.mem_univ k)
  have h2 : ((y - z) k).natAbs ≤ supNorm (y - z) :=
    Finset.le_sup (f := fun k => ((y - z) k).natAbs) (Finset.mem_univ k)
  have e : (x - z) k = (x - y) k + (y - z) k := by simp only [Pi.sub_apply]; ring
  rw [e]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add h1 h2)

theorem growthChain_holds : GrowthChain := by
  intro d _ κ C hκ hC
  set s := Real.sqrt (1 + κ) with hs
  have hs1 : 1 < s := by
    rw [hs, Real.lt_sqrt zero_le_one]
    linarith
  set K := C / (s - 1) with hK
  have hK0 : 0 ≤ K := div_nonneg hC (by linarith)
  have hKs : K + C = K * s := by
    have : K * (s - 1) = C := div_mul_cancel₀ C (sub_pos.2 hs1).ne'
    linarith
  refine ⟨K + C + 1, by linarith, ?_⟩
  intro u good M₀ hM ⟨n, hn⟩ hstep x₀ hx₀
  -- The induction is on the room `n - u z` that is left above the value at the present site.
  have key : ∀ (m : ℕ) (z : Site d), n - u z < m → M₀ ≤ u z →
      (supNorm (z - x₀) : ℝ) ≤ K * Real.sqrt (u z) →
      ∃ y, M₀ ≤ u y ∧ ¬ good y ∧
        (y = z ∨ ∃ x, good x ∧ M₀ ≤ u x ∧ (1 + κ) * (u x : ℝ) ≤ u y ∧
          (supNorm (x - x₀) : ℝ) ≤ (K + C + 1) * Real.sqrt (u x) ∧
          (supNorm (y - x₀) : ℝ) ≤ (K + C + 1) * Real.sqrt (u x)) := by
    intro m
    induction m with
    | zero => intro z hz; omega
    | succ m ih =>
      intro z hz hMz hd
      by_cases hg : good z
      · obtain ⟨z', hz', hu⟩ := hstep z hg hMz
        have hr := Real.sqrt_nonneg (u z : ℝ)
        have h1 : (1 : ℝ) ≤ u z := by exact_mod_cast hM.trans hMz
        have hlt : u z < u z' := by
          have : (u z : ℝ) < u z' := by nlinarith
          exact_mod_cast this
        have htri : (supNorm (z' - x₀) : ℝ) ≤ (K + C) * Real.sqrt (u z) := by
          have h2 : (supNorm (z' - x₀) : ℝ) ≤ supNorm (z' - z) + supNorm (z - x₀) := by
            exact_mod_cast supNorm_sub_le z' z x₀
          linarith
        have hinv : (supNorm (z' - x₀) : ℝ) ≤ K * Real.sqrt (u z') := by
          refine htri.trans ?_
          rw [hKs, mul_assoc, hs, ← Real.sqrt_mul (by linarith)]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) hK0
        have := hn z'
        obtain ⟨y, hy, hng, hor⟩ := ih z' (by omega) (hMz.trans hlt.le) hinv
        refine ⟨y, hy, hng, Or.inr ?_⟩
        rcases hor with rfl | hx
        · exact ⟨z, hg, hMz, hu, by nlinarith, by nlinarith⟩
        · exact hx
      · exact ⟨z, hMz, hg, Or.inl rfl⟩
  refine key (n + 1) x₀ (by omega) hx₀ ?_
  have h0 : supNorm (x₀ - x₀) = 0 := by simp [supNorm]
  rw [h0, Nat.cast_zero]
  exact mul_nonneg hK0 (Real.sqrt_nonneg _)

end HeightStacks.Threshold
