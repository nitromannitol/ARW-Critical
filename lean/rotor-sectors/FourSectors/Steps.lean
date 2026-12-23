import FourSectors.Statements

/-!
One repetition step in the sectors east, north and south: a site with exactly one visit from a direction other than that
of the sector repeats at a fixed shift, and in the south sector there is no such site.
-/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

namespace StepProofs

lemma norm_toC_eq_zdNorm (y : Z2) : ‖toC y‖ = zdNorm y := by
  rw [zdNorm, ← Real.sqrt_sq (norm_nonneg (toC y)), Complex.sq_norm, Complex.normSq_apply, Fin.sum_univ_two]
  simp only [toC]; ring_nf

/-- A site within `3` of `y` is within `3 N` of `z`, and is not the origin. -/
lemma near {z y k : Z2} {N : ℕ} (hN : 10 ≤ N) (hz : 3 * (N : ℝ) + 5 < zdNorm z) (hy : zdNorm (y - z) ≤ 2 * N)
    (hk : k 0 * k 0 + k 1 * k 1 ≤ 9) : zdNorm (y + k - z) ≤ 3 * N ∧ y + k ≠ 0 := by
  have hk3 : ‖toC k‖ ≤ 3 := by
    have h : ‖toC k‖ ^ 2 ≤ 3 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have : ((k 0 * k 0 + k 1 * k 1 : ℤ) : ℝ) ≤ 9 := by exact_mod_cast hk
      push_cast at this
      simp only [toC]
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 h
  have hN' : (10 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : zdNorm (y + k - z) ≤ 3 * N := by
    have e : toC (y + k - z) = toC (y - z) + toC k := by
      apply Complex.ext <;> simp [toC] <;> ring
    rw [← norm_toC_eq_zdNorm, e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_toC_eq_zdNorm]
    linarith
  refine ⟨h1, fun h0 => ?_⟩
  rw [h0, zero_sub] at h1
  have e : zdNorm (-z) = zdNorm z := by
    have : toC (-z) = -toC z := by apply Complex.ext <;> simp [toC]
    rw [← norm_toC_eq_zdNorm, ← norm_toC_eq_zdNorm, this, norm_neg]
  linarith

lemma visits_pos_dep (G : Agg) {y : Z2} (h : 0 < G.v y) : visits G y = G.v y + 1 := by
  have hy : y ∈ G.A := Deviation.mem_of_pos G y h
  simp [visits, hy]

lemma visits_le_succ (G : Agg) (y : Z2) : visits G y ≤ G.v y + 1 := by
  unfold visits
  by_cases h : y ∈ G.A <;> simp [h]

lemma dep_le_visits (G : Agg) (y : Z2) : G.v y ≤ visits G y := Nat.le_add_right _ _

/-- A comparison of all visits gives the comparison of departures. -/
lemma v_le_of_visits_le (G : Agg) {a b : Z2} (h : visits G a ≤ visits G b) : G.v a ≤ G.v b := by
  rcases Nat.eq_zero_or_pos (G.v a) with h0 | h0
  · omega
  · have h1 := visits_pos_dep G h0
    have h2 := visits_le_succ G b
    omega

/-- The visits to a site other than the origin are its four inputs. -/
lemma visits_eq_sum (G : Agg) {x : Z2} (hx : x ≠ 0) :
    (visits G x : ℤ) = dep 0 (G.v (x - step 0)) + dep 1 (G.v (x - step 1)) + dep 2 (G.v (x - step 2))
      + dep 3 (G.v (x - step 3)) := by
  have h := AggregateInflow_holds G.n G.A G.v G.isAgg x
  simp only [inflow, if_neg hx, Fin.sum_univ_four] at h
  have hc : (visits G x : ℤ) = (G.v x : ℤ) + G.A.indicator (fun _ => (1 : ℤ)) x := by
    by_cases hA : x ∈ G.A <;> simp [visits, hA]
  omega

lemma dep_nonneg (d : Fin 4) (m : ℕ) : 0 ≤ dep d (m : ℤ) := by
  have h0 : dep d 0 = 0 := by revert d; decide
  exact h0 ▸ dep_mono d (Int.natCast_nonneg m)

lemma dep_zero (d : Fin 4) : dep d ((0 : ℕ) : ℤ) = 0 := by revert d; decide

lemma dep0 (m : ℤ) : dep 0 m = (m + 3) / 4 := rfl
lemma dep1 (m : ℤ) : dep 1 m = (m + 0) / 4 := rfl
lemma dep2 (m : ℤ) : dep 2 m = (m + 1) / 4 := rfl
lemma dep3 (m : ℤ) : dep 3 m = (m + 2) / 4 := rfl

/-- A site without departures and with an input from `d` has exactly that visit. -/
lemma single_of (G : Agg) {x : Z2} {d : Fin 4} (hx : x ≠ 0) (hv : G.v x = 0) (hd : 1 ≤ dep d (G.v (x - step d))) :
    SingleEntry G x d := by
  have hsum := visits_eq_sum G hx
  have h0 := dep_nonneg 0 (G.v (x - step 0))
  have h1 := dep_nonneg 1 (G.v (x - step 1))
  have h2 := dep_nonneg 2 (G.v (x - step 2))
  have h3 := dep_nonneg 3 (G.v (x - step 3))
  have hle : visits G x ≤ 1 := by
    have := visits_le_succ G x
    omega
  have hA : x ∈ G.A := by
    by_contra h
    have : visits G x = 0 := by simp [visits, h, hv]
    fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hd <;> omega
  refine ⟨hx, hA, hv, ?_⟩
  fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hd ⊢ <;> omega

/-- The single input is at least one and the other inputs vanish. -/
lemma single_inputs (G : Agg) {x : Z2} {d : Fin 4} (h : SingleEntry G x d) :
    visits G x = 1 ∧ ∀ e, e ≠ d → dep e (G.v (x - step e)) = 0 := by
  obtain ⟨hx, hA, hv, hd⟩ := h
  have hF : visits G x = 1 := by simp [visits, hA, hv]
  refine ⟨hF, fun e he => ?_⟩
  have hsum := visits_eq_sum G hx
  have h0 := dep_nonneg 0 (G.v (x - step 0))
  have h1 := dep_nonneg 1 (G.v (x - step 1))
  have h2 := dep_nonneg 2 (G.v (x - step 2))
  have h3 := dep_nonneg 3 (G.v (x - step 3))
  fin_cases d <;> fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq,
    not_true_eq_false] at hd he ⊢ <;> omega

/-- The comparison of the departures at `a` and at `b = a - w`, for a shift `w` of the sector and `a` near `y`. -/
lemma mono_v {G : Agg} {σ : Fin 4} {z y : Z2} {N : ℕ} (hN : 10 ≤ N) (hz : 3 * (N : ℝ) + 5 < zdNorm z)
    (hm : Mono G σ z N) (hy : zdNorm (y - z) ≤ 2 * N) (k w : Z2) (hk : k 0 * k 0 + k 1 * k 1 ≤ 9)
    (hw : w ∈ shifts σ) {a b : Z2} (ha : a = y + k) (hb : b = a - w) :
    visits G a ≤ visits G b ∧ G.v a ≤ G.v b := by
  subst hb
  have h := hm a (ha ▸ (near hN hz hy hk).1) w hw
  exact ⟨h, v_le_of_visits_le G h⟩

/-- An input from `d` at `y` is excluded if the opposite step is a shift of the sector. -/
lemma excluded {G : Agg} {σ d : Fin 4} {z y : Z2} {N : ℕ} (hN : 10 ≤ N) (hz : 3 * (N : ℝ) + 5 < zdNorm z)
    (hm : Mono G σ z N) (hy : zdNorm (y - z) ≤ 2 * N) (h : SingleEntry G y d)
    (hk : (-step d) 0 * (-step d) 0 + (-step d) 1 * (-step d) 1 ≤ 9) (hw : -step d ∈ shifts σ) : False := by
  obtain ⟨_, _, hv, hd⟩ := h
  have h1 := (mono_v hN hz hm hy (-step d) (-step d) hk hw (a := y - step d) (b := y)
    (sub_eq_add_neg _ _) (by abel)).2
  have h0 : G.v (y - step d) = 0 := by omega
  rw [h0, dep_zero] at hd
  exact zero_ne_one hd

end StepProofs

open StepProofs in
theorem stepEast_holds : Step 0 := by
  intro G d z y N hd hN hz hm hy h
  refine ⟨by decide, ?_⟩
  obtain ⟨_, h0⟩ := single_inputs G h
  obtain ⟨_, _, _, hdd⟩ := h
  have hE := h0 0 (Ne.symm hd)
  have hv : G.v (y - step 0) = 0 := by rw [dep0] at hE; omega
  have hrep : rep 0 = step 0 := by decide
  rw [hrep]
  have hstep : step 0 0 * step 0 0 + step 0 1 * step 0 1 ≤ 9 := by decide
  have hne : y - step 0 ≠ 0 := by
    have := (near hN hz hy (k := -step 0) (by decide)).2
    rwa [← sub_eq_add_neg] at this
  refine single_of G hne hv ?_
  have key : ∀ e : Fin 4, (-step e) 0 * (-step e) 0 + (-step e) 1 * (-step e) 1 ≤ 9 := by decide
  have hsmall := key d
  have hm1 := (mono_v hN hz hm hy (-step d) (step 0) hsmall (by decide) (a := y - step d)
    (b := y - step 0 - step d) (sub_eq_add_neg _ _) (by abel)).2
  exact hdd ▸ dep_mono d (by exact_mod_cast hm1)

open StepProofs in
theorem stepNorth_holds : Step 1 := by
  intro G d z y N hd hN hz hm hy h
  refine ⟨by decide, ?_⟩
  have hd2 : d = 2 := by
    have h0 : d ≠ 0 := by
      rintro rfl
      exact excluded hN hz hm hy h (by decide) (by decide)
    have h3 : d ≠ 3 := by
      rintro rfl
      exact excluded hN hz hm hy h (by decide) (by decide)
    have key : ∀ e : Fin 4, e ≠ 0 → e ≠ 1 → e ≠ 3 → e = 2 := by decide
    exact key d h0 hd h3
  subst hd2
  obtain ⟨_, h0⟩ := single_inputs G h
  obtain ⟨_, _, hvy, hW⟩ := h
  have hN0 := h0 1 (by decide)
  set p : Z2 := y - step 2 with hp
  set q : Z2 := y - step 1 with hq
  have hpk : p = y + ![1, 0] := by
    rw [hp, sub_eq_add_neg]; congr 1; decide
  have hqk : q = y + ![0, -1] := by
    rw [hq, sub_eq_add_neg]; congr 1; decide
  have hpq : q = p - ![1, 1] := by
    rw [hpk, hqk, add_sub_assoc]; congr 1; decide
  have hp0 : p ≠ 0 := hpk ▸ (near hN hz hy (by decide)).2
  have hq0 : q ≠ 0 := hqk ▸ (near hN hz hy (by decide)).2
  obtain ⟨hF, hu⟩ := mono_v hN hz hm hy ![1, 0] ![1, 1] (by decide) (by decide) hpk hpq
  have h3p : 3 ≤ G.v p := by rw [dep2] at hW; omega
  have h3q : G.v q ≤ 3 := by rw [dep1] at hN0; omega
  have hvp : G.v p = 3 := by omega
  have hvq : G.v q = 3 := by omega
  -- the inputs of `p` and `q` agree
  have hin : ∀ e : Fin 4, G.v (p - step e) ≤ G.v (q - step e) := by
    intro e
    have hk : ∀ e : Fin 4, (![1, 0] - step e : Z2) 0 * (![1, 0] - step e : Z2) 0
        + (![1, 0] - step e : Z2) 1 * (![1, 0] - step e : Z2) 1 ≤ 9 := by decide
    exact (mono_v hN hz hm hy (![1, 0] - step e) ![1, 1] (hk e) (by decide) (a := p - step e) (b := q - step e)
      (by rw [hpk, add_sub_assoc]) (by rw [hpq]; abel)).2
  have hsp := visits_eq_sum G hp0
  have hsq := visits_eq_sum G hq0
  have hFp := visits_pos_dep G (y := p) (by omega)
  have hFq := visits_pos_dep G (y := q) (by omega)
  have m : ∀ e : Fin 4, dep e (G.v (p - step e)) ≤ dep e (G.v (q - step e)) :=
    fun e => dep_mono e (Nat.cast_le.2 (hin e))
  have m0 := m 0
  have m1 := m 1
  have m2 := m 2
  have m3 := m 3
  have hpx : p - step 0 = y := by
    rw [hpk, add_sub_assoc]
    have : (![1, 0] - step 0 : Z2) = 0 := by decide
    rw [this, add_zero]
  have hE0 : dep 0 (G.v (q - step 0)) = 0 := by
    have : dep 0 (G.v (p - step 0)) = 0 := by rw [hpx, hvy, dep_zero]
    omega
  have hqW : G.v (q - step 0) = 0 := by rw [dep0] at hE0; omega
  -- the west exit of `q`
  have hrep : rep 1 = ![1, 1] := by decide
  rw [hrep]
  have hy' : y - ![1, 1] = q - step 0 := by
    rw [hqk, add_sub_assoc, sub_eq_add_neg]; congr 1; decide
  have hne : y - ![1, 1] ≠ 0 := by
    have := (near hN hz hy (k := -![1, 1]) (by decide)).2
    rwa [← sub_eq_add_neg] at this
  refine single_of G hne (by rw [hy']; exact hqW) ?_
  have : y - ![1, 1] - step 2 = q := by
    rw [hqk, sub_sub, sub_eq_add_neg]; congr 1; decide
  rw [this, hvq]; decide

open StepProofs in
theorem stepSouth_holds : Step 3 := by
  intro G d z y N hd hN hz hm hy h
  exfalso
  have hd2 : d = 2 := by
    have h0 : d ≠ 0 := by
      rintro rfl
      exact excluded hN hz hm hy h (by decide) (by decide)
    have h1 : d ≠ 1 := by
      rintro rfl
      exact excluded hN hz hm hy h (by decide) (by decide)
    have key : ∀ e : Fin 4, e ≠ 0 → e ≠ 1 → e ≠ 3 → e = 2 := by decide
    exact key d h0 h1 hd
  subst hd2
  obtain ⟨_, h0⟩ := single_inputs G h
  obtain ⟨_, _, _, hW⟩ := h
  have hS := h0 3 (by decide)
  have hu := (mono_v hN hz hm hy ![1, 0] ![1, -1] (by decide) (by decide) (a := y - step 2) (b := y - step 3)
    (by rw [sub_eq_add_neg]; congr 1; decide)
    (by rw [sub_sub, sub_right_inj]; decide)).2
  rw [dep2] at hW
  rw [dep3] at hS
  omega

end AlignedRotor.FourSectors
