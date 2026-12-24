import StoredChips.Claims.DensityLowerBound
import StoredChips.Claims.TerminalLawStationary

/-!
Adding a particle at the site `i` of a configuration with height `0`
there gives height `1` and no jump with probability `K(0,1)`, so invariance under that addition gives
`K(0,1) P(η_i = 0) ≤ P(η_i = 1)`. Hence the mean height is at least `K(0,1) / (1 + K(0,1))` on every
cube, and so is every number at which the average height concentrates.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity

namespace HeightStacks

open StoredChips (Rule State Heights receive run ends IsStationary)

section

variable {R : Rule} {d : ℕ} {V : Finset (Site d)} [NeZero d]

private lemma val_one (R : Rule) : ((1 : Fin (R.B + 1)) : ℕ) = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt]
  have := R.one_le
  omega

/-- Adding at a site of height `0`: with probability `K(0,1)` the height there becomes `1` and nothing
jumps. -/
private lemma ends_up (x : Heights R V) (i : V) (hi : x i = 0) :
    (R.K 0 1).toReal ≤ ends (x, Pi.single i 1) (Function.update x i 1) := by
  classical
  set s : State R V := (x, Pi.single i 1) with hs
  have hex : ∃ j, 1 ≤ s.2 j := ⟨i, by simp [hs]⟩
  have hch : hex.choose = i := by
    by_contra h
    have h1 := hex.choose_spec
    simp only [hs] at h1
    rw [Pi.single_eq_of_ne h] at h1
    omega
  have hrun : R.K 0 1 ≤ run 1 s (Function.update x i 1, 0) := by
    have h1 : run 1 s = StoredChips.step s := by
      change (StoredChips.step s).bind (run 0) = StoredChips.step s
      exact PMF.bind_pure (StoredChips.step s)
    have hstep : StoredChips.step s = (R.K (s.1 hex.choose)).bind fun k =>
        (PMF.uniformOfFintype (Fin ((s.1 hex.choose : ℕ) + 1 - k) → Fin d × Bool)).map fun e =>
          receive s hex.choose k e := by
      unfold StoredChips.step
      rw [dite_eq_left hex]
    have key : ∀ j : V, j = i → R.K 0 1 ≤ ((R.K (s.1 j)).bind fun k =>
        (PMF.uniformOfFintype (Fin ((s.1 j : ℕ) + 1 - k) → Fin d × Bool)).map fun e =>
          receive s j k e) (Function.update x i 1, 0) := by
      rintro j rfl
      have h0 : s.1 j = 0 := hi
      rw [PMF.bind_apply]
      refine le_trans ?_ (ENNReal.le_tsum 1)
      have hone : ((PMF.uniformOfFintype (Fin ((s.1 j : ℕ) + 1 - (1 : Fin (R.B + 1))) → Fin d × Bool)).map
          fun e => receive s j 1 e) = PMF.pure (Function.update x j 1, 0) := by
        have hz : (s.1 j : ℕ) + 1 - ((1 : Fin (R.B + 1)) : ℕ) = 0 := by
          rw [h0, val_one]
          rfl
        have hc : (fun e : Fin ((s.1 j : ℕ) + 1 - (1 : Fin (R.B + 1))) → Fin d × Bool =>
            receive s j 1 e) = Function.const _ (Function.update x j 1, 0) := by
          funext e
          have : IsEmpty (Fin ((s.1 j : ℕ) + 1 - (1 : Fin (R.B + 1)))) := by
            rw [hz]
            infer_instance
          refine Prod.ext rfl (funext fun y => ?_)
          change Function.update s.2 j (s.2 j - 1) y + _ = 0
          rw [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero]
          rcases eq_or_ne y j with rfl | hy
          · simp [hs]
          · rw [Function.update_of_ne hy]
            simp [hs, Pi.single_eq_of_ne hy]
        rw [hc, PMF.map_const]
      rw [hone, h0, PMF.pure_apply_self, mul_one]
    rw [h1, hstep]
    exact key _ hch
  have hb : BddAbove (Set.range fun t : ℕ => (run t s (Function.update x i 1, 0)).toReal) := by
    refine ⟨1, ?_⟩
    rintro r ⟨t, rfl⟩
    have := ENNReal.toReal_mono ENNReal.one_ne_top ((run t s).coe_le_one (Function.update x i 1, 0))
    simpa using this
  exact le_trans (ENNReal.toReal_mono ((run 1 s).apply_ne_top _) hrun) (le_ciSup hb 1)

private lemma ends_nonneg' (s : State R V) (y : Heights R V) : 0 ≤ ends s y :=
  Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg

/-- The mean height at a site under weights which are invariant under an addition there. -/
private lemma mean_site (p : Heights R V → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (i : V)
    (hinv : ∀ y, ∑ x, p x * ends (x, Pi.single i 1) y = p y) :
    (R.K 0 1).toReal / (1 + (R.K 0 1).toReal) ≤ ∑ x, p x * ((x i : ℕ) : ℝ) := by
  classical
  set k := (R.K 0 1).toReal with hk
  have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
  set A := Finset.univ.filter fun x : Heights R V => x i = 0 with hA
  set C := Finset.univ.filter fun x : Heights R V => x i = 1 with hC
  have h10 : (1 : Fin (R.B + 1)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    rw [val_one, Fin.val_zero] at this
    exact one_ne_zero this
  -- invariance under the addition at `i`
  have hAC : k * ∑ x ∈ A, p x ≤ ∑ y ∈ C, p y := by
    have hinj : Set.InjOn (fun x : Heights R V => Function.update x i 1) A := by
      intro x hx x' hx' h
      simp only [hA, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hx'
      funext j
      rcases eq_or_ne j i with rfl | hj
      · rw [hx, hx']
      · have := congrFun h j
        simpa [Function.update_of_ne hj] using this
    have hsub : A.image (fun x => Function.update x i 1) ⊆ C := by
      intro y hy
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
      simp [hC]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hp0 y)
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hxi : x i = 0 := (Finset.mem_filter.1 hx).2
    rw [← hinv (Function.update x i 1), mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (ends_up x i hxi) (hp0 x)) ?_
    exact Finset.single_le_sum (f := fun z => p z * ends (z, Pi.single i 1) (Function.update x i 1))
      (fun z _ => mul_nonneg (hp0 z) (ends_nonneg' _ _)) (Finset.mem_univ x)
  set q := ∑ x ∈ Finset.univ.filter (fun x : Heights R V => ¬x i = 0), p x with hq
  have hsplit : (∑ x ∈ A, p x) + q = 1 := by
    rw [hA, hq, Finset.sum_filter_add_sum_filter_not, hp1]
  have hCq : ∑ y ∈ C, p y ≤ q := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => hp0 y
    have hyi : y i = 1 := (Finset.mem_filter.1 hy).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [hyi]
    exact h10
  have hqE : q ≤ ∑ x, p x * ((x i : ℕ) : ℝ) := by
    rw [hq, Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases h : x i = 0
    · rw [ite_eq_right (not_not_intro h)]
      exact mul_nonneg (hp0 x) (Nat.cast_nonneg _)
    · rw [ite_eq_left h]
      have h1 : 1 ≤ (x i : ℕ) := by
        refine Nat.one_le_iff_ne_zero.2 fun h0 => h (Fin.ext ?_)
        rw [h0, Fin.val_zero]
      have h2 : (1 : ℝ) ≤ ((x i : ℕ) : ℝ) := by exact_mod_cast h1
      exact le_mul_of_one_le_right (hp0 x) h2
  refine le_trans ?_ hqE
  rw [div_le_iff₀ (by positivity)]
  have h1 : k * (1 - q) ≤ q := by
    have : ∑ x ∈ A, p x = 1 - q := by linarith
    rw [this] at hAC
    exact hAC.trans hCq
  nlinarith

end

/-- Proof of `SP7`. -/
theorem SP7_holds (h5 : P5b) : SP7 := by
  classical
  intro R d _ ρ hbox
  set k := (R.K 0 1).toReal with hk
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, hc, n0, hn⟩ := hbox (ε / 2) (half_pos hε)
  set M : ℝ := (R.B : ℝ) + |ρ| with hM
  have hM0 : 0 ≤ M := add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have ht : Tendsto (fun n : ℕ => M * Real.exp (-c * n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => -c * (n : ℝ)) atTop atBot :=
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hc)
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul M
    simpa using h2
  obtain ⟨n, hn1, hn2, hn3⟩ : ∃ n : ℕ, n0 ≤ n ∧ 1 ≤ n ∧ M * Real.exp (-c * n) < ε / 2 := by
    have h := (eventually_ge_atTop n0).and
      ((eventually_ge_atTop 1).and (ht.eventually_lt_const (half_pos hε)))
    exact h.exists
  have hcard : (cube d n).card = n ^ d := by simp [cube, Fintype.card_piFinset]
  have hne : (cube d n).Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact pow_pos hn2 d
  obtain ⟨hinv, hp0, hp1, -⟩ := h5 R d (cube d n) hne
  set p := statVec R (cube d n) with hp
  set μ := (gridNet d (cube d n)).stat (nuK R (cube d n)) with hμ
  have : IsZeroOrProbabilityMeasure μ := by
    rw [hμ]
    unfold HeightStacks.Net.stat HeightStacks.Net.lawF
    infer_instance
  have hμp : ∀ y, μ {y} = ENNReal.ofReal (p y) := fun y => (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  have hnd : (0 : ℝ) < (n : ℝ) ^ d := pow_pos (by exact_mod_cast hn2) d
  set avg : Heights R (cube d n) → ℝ := fun y => (∑ x, bitReal (y x)) / (n : ℝ) ^ d with havg
  have hbit : ∀ (y : Heights R (cube d n)) x, bitReal (y x) = ((y x : ℕ) : ℝ) := fun y x => rfl
  have hcardR : ((Finset.univ : Finset (cube d n)).card : ℝ) = (n : ℝ) ^ d := by
    rw [Finset.card_univ, Fintype.card_coe, hcard, Nat.cast_pow]
  have havgB : ∀ y, avg y ≤ R.B := by
    intro y
    rw [havg]
    change (∑ x, bitReal (y x)) / (n : ℝ) ^ d ≤ R.B
    rw [div_le_iff₀ hnd, ← hcardR, mul_comm, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_
    rw [hbit]
    exact_mod_cast Nat.lt_succ_iff.1 (y x).isLt
  have hmean : k / (1 + k) ≤ ∑ y, p y * avg y := by
    have h1 : ∑ y, p y * avg y = (∑ x : cube d n, ∑ y, p y * ((y x : ℕ) : ℝ)) / (n : ℝ) ^ d := by
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [havg]
      change p y * ((∑ x, bitReal (y x)) / (n : ℝ) ^ d) = _
      rw [← mul_div_assoc, Finset.mul_sum]
      rfl
    rw [h1, le_div_iff₀ hnd, ← hcardR, mul_comm, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun x _ => mean_site p hp0 hp1 x (hinv x)
  set E := Finset.univ.filter fun y => ε / 2 < |avg y - ρ| with hE
  have htail : ∑ y ∈ E, p y ≤ Real.exp (-c * (n : ℝ) ^ d) := by
    have h1 := hn n hn1
    have h2 : {η : Heights R (cube d n) | ε / 2 < |(∑ x, bitReal (η x)) / (n : ℝ) ^ d - ρ|} = (E : Set _) := by
      ext y
      simp [hE, havg]
    change μ _ ≤ _ at h1
    rw [h2, ← sum_measure_singleton] at h1
    simp only [hμp] at h1
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => hp0 y] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 h1
  have hsum : ∑ y, p y * avg y ≤ (ρ + ε / 2) + M * ∑ y ∈ E, p y := by
    have h1 : ∀ y, p y * avg y ≤ p y * (ρ + ε / 2) + M * (if y ∈ E then p y else 0) := by
      intro y
      split_ifs with hy
      · have h2 : avg y ≤ (ρ + ε / 2) + M := by
          have h3 := havgB y
          have h4 := neg_abs_le ρ
          rw [hM]
          linarith
        have := mul_le_mul_of_nonneg_left h2 (hp0 y)
        nlinarith
      · have h2 : |avg y - ρ| ≤ ε / 2 := by
          by_contra h
          exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 h⟩)
        have h3 : avg y ≤ ρ + ε / 2 := by linarith [le_abs_self (avg y - ρ)]
        rw [mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_left h3 (hp0 y)
    refine (Finset.sum_le_sum fun y _ => h1 y).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul, ← Finset.mul_sum, Finset.sum_ite_mem,
      Finset.univ_inter]
  have hexp : Real.exp (-c * (n : ℝ) ^ d) ≤ Real.exp (-c * n) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.2 hc.le))
    exact_mod_cast Nat.le_self_pow (NeZero.ne d) n
  have hfin : M * ∑ y ∈ E, p y ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left (htail.trans hexp) hM0).trans hn3.le
  linarith

end HeightStacks

#print axioms HeightStacks.SP7_holds
