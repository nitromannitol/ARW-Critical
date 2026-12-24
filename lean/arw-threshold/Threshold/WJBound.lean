import Threshold.WJDefs

/-!
The probability of `k` jumps inside `S` along the chosen order is at most `a ^ k` times the weight,
by induction on the number of topplings.
-/

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

variable {d : ℕ}

private lemma real_sleep (lam : ℝ) (hlam : 0 < lam) :
    (instrLaw d lam).real {none} = lam / (1 + lam) := by
  have hsing : ∀ s : Set (Instr d), MeasurableSet s := fun _ => trivial
  have e : instrLaw d lam {none} = ENNReal.ofReal (lam / (1 + lam)) := by
    unfold instrLaw
    simp only [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      Measure.dirac_apply' _ (hsing _)]
    simp
  rw [measureReal_def, e, ENNReal.toReal_ofReal (by positivity)]

private lemma real_jump (lam : ℝ) (hlam : 0 < lam) (p : Fin d × Bool) :
    (instrLaw d lam).real {some p} = 1 / (1 + lam) / (2 * d) := by
  have hsing : ∀ s : Set (Instr d), MeasurableSet s := fun _ => trivial
  have e : instrLaw d lam {some p} = ENNReal.ofReal (1 / ((1 + lam) * (2 * d))) := by
    unfold instrLaw
    simp only [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      Measure.dirac_apply' _ (hsing _)]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      simp [hq]
    · simp
  rw [measureReal_def, e, div_div, ENNReal.toReal_ofReal (by positivity)]

/-- The site which is chosen lies in `S` and has an active particle. -/
private lemma pick_spec {S : Finset (Site d)} {σ : Site d → Option ℕ} {x : Site d}
    (h : pick S σ = some x) : x ∈ S ∧ 0 < actives (σ x) := by
  have := List.mem_of_mem_head? h
  rwa [Finset.mem_toList, Finset.mem_filter] at this

theorem WJBoundPiece_holds : WJBoundPiece := by
  classical
  intro hMeas hSplit hWeight hFresh d lam hd hlam S f a ha hf T
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (stacksLaw d lam) := by unfold stacksLaw; infer_instance
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hw : ∀ σ, 1 ≤ weight S f σ := fun σ =>
    (Finset.prod_const_one (s := S) (M := ℝ)).symm.le.trans
      (Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun x hx => one_le_pow₀ (hf x hx).1)
  have hw0 : ∀ σ, 0 ≤ weight S f σ := fun σ => zero_le_one.trans (hw σ)
  have htriv : ∀ (k : ℕ) σ (E : Set (Site d → ℕ → Instr d)), k = 0 →
      (stacksLaw d lam).real E ≤ a ^ k * weight S f σ := by
    rintro k σ E rfl
    rw [pow_zero, one_mul]
    exact measureReal_le_one.trans (hw σ)
  have hempty : ∀ (k : ℕ) σ (E : Set (Site d → ℕ → Instr d)), E = ∅ →
      (stacksLaw d lam).real E ≤ a ^ k * weight S f σ := by
    rintro k σ E rfl
    rw [measureReal_empty]
    exact mul_nonneg (pow_nonneg ha _) (hw0 σ)
  induction T with
  | zero =>
    intro k σ
    by_cases hk : k = 0
    · exact htriv k σ _ hk
    · exact hempty k σ _ (Set.eq_empty_of_forall_notMem fun ξ h => hk h)
  | succ T ih =>
    intro k σ
    by_cases hk : k = 0
    · exact htriv k σ _ hk
    cases hp : pick S σ with
    | none =>
      refine hempty k σ _ (Set.eq_empty_of_forall_notMem fun ξ h => ?_)
      rcases h with h | ⟨x, hx, -⟩
      · exact hk h
      · simp [hp] at hx
    | some x =>
      obtain ⟨hxS, hact⟩ := pick_spec hp
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      set s := lam / (1 + lam) with hs
      set u := 1 / (1 + lam) with hu
      have hs0 : 0 ≤ s := by positivity
      have hu0 : 0 ≤ u := by positivity
      have hsu : s + u = 1 := by
        rw [hs, hu, ← add_div, add_comm lam, div_self (by positivity)]
      set E0 := {ξ : Site d → ℕ → Instr d | Reach S T (useInstr d x none σ) ξ (m + 1)}
      set E := fun p : Fin d × Bool =>
        {ξ : Site d → ℕ → Instr d | Reach S T (useInstr d x (some p) σ) ξ m}
      set P := Finset.univ.filter fun p : Fin d × Bool => nbr x p ∈ S with hP
      have hsub : {ξ | Reach S (T + 1) σ ξ (m + 1)}
          ⊆ {ξ | ξ x 0 = none ∧ shiftAt x ξ ∈ E0}
            ∪ ⋃ p ∈ P, {ξ | ξ x 0 = some p ∧ shiftAt x ξ ∈ E p} := by
        rintro ξ (h | ⟨y, hy, h⟩)
        · exact absurd h (Nat.succ_ne_zero m)
        obtain rfl : y = x := Option.some.inj (hy.symm.trans hp)
        rcases h with ⟨h0, h⟩ | ⟨p, h0, hpS, h⟩
        · exact Or.inl ⟨h0, h⟩
        · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ p, hpS⟩) ⟨h0, h⟩)
      have hsleep : (stacksLaw d lam).real {ξ | ξ x 0 = none ∧ shiftAt x ξ ∈ E0}
          ≤ s * (a ^ (m + 1) * weight S f σ) := by
        rw [hSplit hFresh d lam hd hlam x none E0 ((hMeas d S T (m + 1)).1 _), real_sleep lam hlam]
        refine mul_le_mul_of_nonneg_left ?_ hs0
        rw [← (hWeight d S f σ x hxS hact).1]
        exact ih _ _
      have hfx : 0 < f x := zero_lt_one.trans_le (hf x hxS).1
      have hjump : ∀ p ∈ P, (stacksLaw d lam).real {ξ | ξ x 0 = some p ∧ shiftAt x ξ ∈ E p}
          ≤ u / (2 * d) * (a ^ m * (weight S f σ / f x)) * f (nbr x p) := by
        intro p hpP
        have hpS : nbr x p ∈ S := (Finset.mem_filter.1 hpP).2
        rw [hSplit hFresh d lam hd hlam x (some p) (E p) ((hMeas d S T m).1 _),
          real_jump lam hlam]
        have e : weight S f (useInstr d x (some p) σ) = weight S f σ / f x * f (nbr x p) := by
          rw [div_mul_eq_mul_div, eq_div_iff hfx.ne']
          exact (hWeight d S f σ x hxS hact).2 p hpS
        refine (mul_le_mul_of_nonneg_left (ih m _) (by positivity)).trans (le_of_eq ?_)
        rw [e]
        ring
      have hsum : ∑ p ∈ P, f (nbr x p) ≤ a * f x * (2 * d) := by
        have h := (hf x hxS).2
        rw [div_le_iff₀ (by positivity), ← Finset.sum_filter] at h
        convert h using 2
      refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
      refine (add_le_add hsleep ((measureReal_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum hjump))).trans ?_
      rw [← Finset.mul_sum]
      have hc : 0 ≤ u / (2 * d) * (a ^ m * (weight S f σ / f x)) :=
        mul_nonneg (by positivity)
          (mul_nonneg (pow_nonneg ha _) (div_nonneg (hw0 σ) hfx.le))
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hc)).trans (le_of_eq ?_)
      have e : u / (2 * d) * (a ^ m * (weight S f σ / f x)) * (a * f x * (2 * d))
          = u * (a ^ (m + 1) * weight S f σ) := by
        rw [pow_succ]
        field_simp
      rw [e, ← add_mul, hsu, one_mul]

end ArwThreshold
