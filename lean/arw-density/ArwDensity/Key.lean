import ArwDensity.LossPieces

/-
Activated random walk: the Green mass lost in a stabilization is bounded by the number of
instructions used at the source of the Green function, plus an error of order one over the
number of instructions counted.
-/

open ArwMonotonicity

namespace ArwDensity

variable {V : Type} [Fintype V] [DecidableEq V] {N : Data V} {o : V} {g : V → ℝ}

/-! ### The sum over the particles under one instruction -/

lemma psi_update (φ : V → ℝ) (η : Conf V) (k : V) (a : Option ℕ) :
    psi φ (Function.update η k a) = psi φ η + ((count a : ℝ) - count (η k)) * φ k := by
  unfold psi
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ k), Function.update_self]
  have : ∑ x ∈ Finset.univ.erase k, (count (Function.update η k a x) : ℝ) * φ x =
      ∑ x ∈ Finset.univ.erase k, (count (η x) : ℝ) * φ x :=
    Finset.sum_congr rfl fun x hx => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]
  ring

lemma psi_attempt (φ : V → ℝ) (η : Conf V) (i : V) : psi φ (attempt η i) = psi φ η := by
  unfold attempt
  rw [psi_update, count_sleepTry]
  ring

lemma psi_leave (φ : V → ℝ) {η : Conf V} {i : V} (hi : 0 < actives (η i)) :
    psi φ (leave η i) = psi φ η - φ i := by
  unfold leave
  rw [psi_update]
  cases h : η i with
  | none => simp [actives, h] at hi
  | some k =>
    rw [h] at hi
    simp only [actives, Option.getD_some] at hi ⊢
    simp only [count]
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast
    ring

lemma psi_jump (φ : V → ℝ) {η : Conf V} {i : V} (hi : 0 < actives (η i)) (j : V) :
    psi φ (jump η i j) = psi φ η - φ i + φ j := by
  unfold jump
  rw [psi_update, count_arrive', psi_leave φ hi]
  push_cast
  ring

/-- One instruction at an active site changes the mean of the sum by `q (P φ - φ)` there. -/
lemma topple_psi (φ : V → ℝ) {η : Conf V} {z : V} (hz : 0 < actives (η z)) :
    topple N z (psi φ) η =
      psi φ η + (1 - sleepProb N z) * (∑ j, N.P z j * φ j - φ z) := by
  unfold topple
  rw [psi_attempt, psi_leave φ hz]
  simp only [psi_jump φ hz]
  have : ∑ j, N.P z j * (psi φ η - φ z + φ j) =
      (∑ j, N.P z j) * (psi φ η - φ z) + ∑ j, N.P z j * φ j := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  ring

/-- The same for the square of the shifted sum. -/
lemma topple_sq (c : ℝ) (φ : V → ℝ) {η : Conf V} {z : V} (hz : 0 < actives (η z)) :
    topple N z (fun ζ => (c + psi φ ζ) ^ 2) η =
      (c + psi φ η) ^ 2 + (1 - sleepProb N z) *
        (2 * (c + psi φ η) * (∑ j, N.P z j * φ j - φ z) +
          (∑ j, N.P z j * φ j ^ 2 - 2 * φ z * ∑ j, N.P z j * φ j + φ z ^ 2)) := by
  unfold topple
  simp only [psi_attempt, psi_leave φ hz, psi_jump φ hz]
  have : ∑ j, N.P z j * (c + (psi φ η - φ z + φ j)) ^ 2 =
      (∑ j, N.P z j) * (c + psi φ η - φ z) ^ 2 +
        2 * (c + psi φ η - φ z) * (∑ j, N.P z j * φ j) + ∑ j, N.P z j * φ j ^ 2 := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  ring

/-! ### The two formulas for the quadratic function -/

/-- One instruction at an active site changes `quad` only at the source of the Green function. -/
lemma topple_quad (hg : IsGreen N o g) (j : ℕ) {η : Conf V} {z : V} (hz : 0 < actives (η z)) :
    topple N z (quad N o g j) η =
      quad N o g j η - 2 * (1 - sleepProb N z) * (if z = o then 1 else 0) *
        ((1 - sleepProb N o) * j + psi g η + ∑ y, g y - g z) := by
  have hP : ∑ y, N.P z y * g y = g z - (if z = o then 1 else 0) := by
    have := hg.2 z
    linarith
  have hPh : ∑ y, N.P z y * (g y * (2 * ∑ x, g x - g y)) =
      2 * (∑ x, g x) * (∑ y, N.P z y * g y) - ∑ y, N.P z y * g y ^ 2 := by
    generalize ∑ x, g x = T
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have e : quad N o g j = fun ζ => ((1 - sleepProb N o) * j + psi g ζ) ^ 2 +
      psi (fun y => g y * (2 * ∑ x, g x - g y)) ζ := rfl
  rw [e]
  simp only [topple_add]
  rw [topple_sq _ g hz, topple_psi _ hz, hPh, hP]
  ring

lemma quad_harmonic (hg : IsGreen N o g) (j : ℕ) :
    HarmonicOn N (Finset.univ.erase o) (quad N o g j) := by
  intro η z hz ha
  rw [topple_quad hg j ha, ite_eq_right (Finset.ne_of_mem_erase hz)]
  ring

/-- One instruction at the source, together with one step down in `j`, does not increase
`quad`. -/
lemma topple_quad_source (hN : Admissible N) (hg : IsGreen N o g) (j : ℕ) {η : Conf V}
    (ha : 0 < actives (η o)) : topple N o (quad N o g (j + 1)) η ≤ quad N o g j η := by
  have hq : 0 ≤ 1 - sleepProb N o := sub_nonneg.mpr (sleepProb_lt_one hN o).le
  have hgo : g o ≤ ∑ y, g y :=
    Finset.single_le_sum (fun y _ => hg.1 y) (Finset.mem_univ o)
  rw [topple_quad hg (j + 1) ha, ite_eq_left rfl]
  have key : quad N o g (j + 1) η - 2 * (1 - sleepProb N o) * 1 *
        ((1 - sleepProb N o) * ((j + 1 : ℕ) : ℝ) + psi g η + ∑ y, g y - g o) =
      quad N o g j η - ((1 - sleepProb N o) ^ 2 +
        2 * (1 - sleepProb N o) * (∑ y, g y - g o)) := by
    unfold quad
    push_cast
    ring
  rw [key]
  have : 0 ≤ (1 - sleepProb N o) ^ 2 + 2 * (1 - sleepProb N o) * (∑ y, g y - g o) := by
    have := mul_nonneg hq (sub_nonneg.mpr hgo)
    nlinarith [sq_nonneg (1 - sleepProb N o)]
  linarith

omit [DecidableEq V] in
lemma psi_nonneg {φ : V → ℝ} (hφ : ∀ y, 0 ≤ φ y) (η : Conf V) : 0 ≤ psi φ η :=
  Finset.sum_nonneg fun y _ => mul_nonneg (Nat.cast_nonneg _) (hφ y)

lemma psi_square_nonneg (hg : IsGreen N o g) (η : Conf V) :
    0 ≤ psi (fun y => g y * (2 * ∑ z, g z - g y)) η := by
  refine psi_nonneg (fun y => mul_nonneg (hg.1 y) ?_) η
  have h1 : g y ≤ ∑ z, g z := Finset.single_le_sum (fun z _ => hg.1 z) (Finset.mem_univ y)
  have h2 := hg.1 y
  linarith

lemma quad_nonneg (hg : IsGreen N o g) (j : ℕ) (η : Conf V) : 0 ≤ quad N o g j η :=
  add_nonneg (sq_nonneg _) (psi_square_nonneg hg η)

lemma mul_psi_le_quad (hg : IsGreen N o g) (j : ℕ) (η : Conf V) :
    4 * ((1 - sleepProb N o) * j) * psi g η ≤ quad N o g j η := by
  have h := psi_square_nonneg hg η
  unfold quad
  nlinarith [sq_nonneg ((1 - sleepProb N o) * j - psi g η)]

/-! ### The bound -/

/-- The lost Green mass is at most `q` times the expected number of instructions used at the
source, up to `M` of them, plus `quad` divided by `4 q M`. -/
theorem keyBound_holds : KeyBound := by
  intro V _ _ N hN o g hg M hM η
  set q : ℝ := 1 - sleepProb N o with hqdef
  set U : Finset V := Finset.univ.erase o with hU
  set D : Conf V → ℝ := fun ζ => psi g ζ - stab N Finset.univ (psi g) ζ with hD
  have hq : 0 < q := sub_pos.mpr (sleepProb_lt_one hN o)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hC : 0 < 4 * q * M := by positivity
  -- one instruction and the lost mass
  have topD : ∀ (ζ : Conf V) (z : V), 0 < actives (ζ z) →
      topple N z D ζ = D ζ - (1 - sleepProb N z) * (if z = o then 1 else 0) := by
    intro ζ z ha
    have hP : ∑ y, N.P z y * g y - g z = -(if z = o then (1 : ℝ) else 0) := by
      have := hg.2 z
      linarith
    have h2 : topple N z (stab N Finset.univ (psi g)) ζ = stab N Finset.univ (psi g) ζ :=
      harmonic_stab hN (psi g) ζ z (Finset.mem_univ z) ha
    simp only [hD]
    rw [topple_sub, topple_psi g ha, h2, hP]
    ring
  have harmD : HarmonicOn N U D := by
    intro ζ z hz ha
    rw [topD ζ z ha, ite_eq_right (Finset.ne_of_mem_erase hz)]
    ring
  have eqD : D = stab N U D := eq_stab_of_harmonic hN harmD fun _ _ => rfl
  have induct : ∀ K ≤ M, ∀ ζ : Conf V,
      D ζ ≤ q * ∑ k ∈ Finset.range K, reachX N o U (k + 1) ζ +
        (4 * q * M)⁻¹ * quad N o g (M - K) ζ := by
    intro K
    induction K with
    | zero =>
      intro _ ζ
      rw [Finset.sum_range_zero, mul_zero, zero_add, Nat.sub_zero, inv_mul_eq_div,
        le_div_iff₀ hC]
      have h1 : D ζ ≤ psi g ζ := by
        have : 0 ≤ stab N Finset.univ (psi g) ζ :=
          stab_nonneg hN (fun ξ _ => psi_nonneg hg.1 ξ) ζ
        simp only [hD]
        linarith
      have h2 := mul_psi_le_quad hg M ζ
      rw [← hqdef] at h2
      calc D ζ * (4 * q * M) ≤ psi g ζ * (4 * q * M) := mul_le_mul_of_nonneg_right h1 hC.le
        _ = 4 * (q * M) * psi g ζ := by ring
        _ ≤ quad N o g M ζ := h2
    | succ K ih =>
      intro hK ζ
      have ih' := ih (by omega)
      set j := M - (K + 1) with hj
      have hj1 : M - K = j + 1 := by omega
      set e : ℕ → Conf V → ℝ := fun k ξ =>
        if 0 < actives (ξ o) then topple N o (reachX N o U k) ξ else 0 with he
      have step : ∀ ξ, StableOn U ξ →
          D ξ ≤ q * ∑ k ∈ Finset.range (K + 1), e k ξ + (4 * q * M)⁻¹ * quad N o g j ξ := by
        intro ξ hξ
        by_cases ha : 0 < actives (ξ o)
        · have e0 : topple N o (reachX N o U 0) ξ = 1 := topple_const o 1 ξ
          have hsum : ∑ k ∈ Finset.range (K + 1), e k ξ =
              ∑ k ∈ Finset.range K, topple N o (reachX N o U (k + 1)) ξ + 1 := by
            simp only [he, ite_eq_left ha]
            rw [Finset.sum_range_succ', e0]
          have hD1 : D ξ = q + topple N o D ξ := by
            rw [topD ξ o ha, ite_eq_left rfl, ← hqdef]
            ring
          have hmono : topple N o D ξ ≤ topple N o (fun θ =>
              q * ∑ k ∈ Finset.range K, reachX N o U (k + 1) θ +
                (4 * q * M)⁻¹ * quad N o g (j + 1) θ) ξ :=
            topple_mono hN o (fun θ => by rw [← hj1]; exact ih' θ) ξ
          have hsplit : topple N o (fun θ =>
              q * ∑ k ∈ Finset.range K, reachX N o U (k + 1) θ +
                (4 * q * M)⁻¹ * quad N o g (j + 1) θ) ξ =
              q * ∑ k ∈ Finset.range K, topple N o (reachX N o U (k + 1)) ξ +
                (4 * q * M)⁻¹ * topple N o (quad N o g (j + 1)) ξ := by
            rw [topple_add, topple_smul, topple_smul, topple_sum]
          have hquad := mul_le_mul_of_nonneg_left (topple_quad_source hN hg j ha)
            (inv_nonneg.mpr hC.le)
          rw [hsum, hD1, mul_add, mul_one]
          linarith
        · have hst : StableOn Finset.univ ξ := by
            intro i _
            by_cases hi : i = o
            · subst hi; omega
            · exact hξ i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
          have h0 : D ξ = 0 := by
            simp only [hD]
            rw [stab_of_stable hst, sub_self]
          have hsum : ∑ k ∈ Finset.range (K + 1), e k ξ = 0 :=
            Finset.sum_eq_zero fun k _ => by simp only [he, ite_eq_right ha]
          rw [h0, hsum, mul_zero, zero_add]
          exact mul_nonneg (inv_nonneg.mpr hC.le) (quad_nonneg hg j ξ)
      have hquad : stab N U (quad N o g j) = quad N o g j :=
        (eq_stab_of_harmonic hN (quad_harmonic hg j) fun _ _ => rfl).symm
      calc D ζ = stab N U D ζ := congrFun eqD ζ
        _ ≤ stab N U (fun ξ => q * ∑ k ∈ Finset.range (K + 1), e k ξ +
              (4 * q * M)⁻¹ * quad N o g j ξ) ζ := stab_mono hN step ζ
        _ = q * ∑ k ∈ Finset.range (K + 1), reachX N o U (k + 1) ζ +
              (4 * q * M)⁻¹ * quad N o g j ζ := by
            rw [stab_add hN, stab_smul hN, stab_smul hN, stab_sum hN, hquad]
            rfl
  have h := induct M le_rfl η
  rw [Nat.sub_self, inv_mul_eq_div] at h
  exact h

end ArwDensity
