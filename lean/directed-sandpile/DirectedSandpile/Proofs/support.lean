-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Lemma support (l. 1179-1212): the barrier `G(±x_i)`, comparison with the odometer, and the
passage to the limit.
-/
import DirectedSandpile.Defs
import DirectedSandpile.FbarDefs
import DirectedSandpile.Proofs.Phi_conv
import DirectedSandpile.Proofs.FinalBounds
import DirectedSandpile.Proofs.walk_gauss
import DirectedSandpile.Proofs.wn_bound

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- The barrier in one variable. -/
private def suppG (b j : ℤ) : ℤ := (max (b - j) 0 * (max (b - j) 0 + 1)) / 2

private lemma suppG_two (b j : ℤ) : 2 * suppG b j = max (b - j) 0 * (max (b - j) 0 + 1) := by
  unfold suppG
  exact Int.mul_ediv_cancel' (Int.even_mul_succ_self _).two_dvd

private lemma suppG_nonneg (b j : ℤ) : 0 ≤ suppG b j := by
  have h := suppG_two b j
  have h0 : (0 : ℤ) ≤ max (b - j) 0 := le_max_right _ _
  have := mul_nonneg h0 (show (0 : ℤ) ≤ max (b - j) 0 + 1 by omega)
  omega

private lemma suppG_zero (b j : ℤ) (h : b ≤ j) : suppG b j = 0 := by
  unfold suppG
  rw [max_eq_right (by omega : b - j ≤ 0)]
  simp

private lemma suppG_diff (b j : ℤ) : suppG b (j + 1) + suppG b (j - 1) - 2 * suppG b j ≤ 1 := by
  have h1 := suppG_two b (j + 1)
  have h2 := suppG_two b (j - 1)
  have h3 := suppG_two b j
  rcases lt_or_ge j b with h | h
  · rw [max_eq_left (by omega : (0 : ℤ) ≤ b - (j + 1))] at h1
    rw [max_eq_left (by omega : (0 : ℤ) ≤ b - (j - 1))] at h2
    rw [max_eq_left (by omega : (0 : ℤ) ≤ b - j)] at h3
    have e : (b - (j + 1)) * (b - (j + 1) + 1) + (b - (j - 1)) * (b - (j - 1) + 1) -
        2 * ((b - j) * (b - j + 1)) = 2 := by ring
    omega
  · have z1 := suppG_zero b (j + 1) (by omega)
    have z3 := suppG_zero b j h
    rcases eq_or_lt_of_le h with h' | h'
    · have e : suppG b (j - 1) = 1 := by
        unfold suppG
        rw [show b - (j - 1) = 1 by omega]
        decide
      omega
    · have z2 := suppG_zero b (j - 1) (by omega)
      omega

private lemma supp_odo_nonneg (η : Config d) (n : ℕ) (z : Pt d) : 0 ≤ odo η n z := by
  unfold odo
  split_ifs
  · exact le_rfl
  · show 0 ≤ layer η n (z.1.toNat + 1) z.2
    unfold layer
    exact Int.ediv_nonneg (le_max_left _ _) (by positivity)

/-- `T g` for a function of one coordinate. -/
private lemma supp_T (G : ℤ → ℤ) (i : Fin d) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (z : Pt d) :
    T (fun w : Pt d => G (σ * w.2 i)) z =
      G (σ * z.2 i + 1) + G (σ * z.2 i - 1) - 2 * G (σ * z.2 i) := by
  have hnbr : nbr (fun y : Site d => G (σ * y i)) z.2 =
      (∑ _j : Fin d, 2 * G (σ * z.2 i)) +
        (G (σ * z.2 i + 1) + G (σ * z.2 i - 1) - 2 * G (σ * z.2 i)) := by
    unfold nbr
    have h : ∀ j : Fin d, G (σ * (z.2 + unit j) i) + G (σ * (z.2 - unit j) i) =
        2 * G (σ * z.2 i) + if j = i then
          G (σ * z.2 i + 1) + G (σ * z.2 i - 1) - 2 * G (σ * z.2 i) else 0 := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [LatticeProb.unit, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, ite_true]
        rcases hσ with h | h <;> subst h
        · simp only [one_mul]; ring
        · rw [show (-1 : ℤ) * (z.2 j + 1) = -1 * z.2 j - 1 by ring,
            show (-1 : ℤ) * (z.2 j - 1) = -1 * z.2 j + 1 by ring]
          ring
      · have h0 : (Pi.single j (1 : ℤ) : Fin d → ℤ) i = 0 := Pi.single_eq_of_ne (Ne.symm hj) _
        simp only [LatticeProb.unit, Pi.add_apply, Pi.sub_apply, h0, add_zero, sub_zero,
          ite_eq_right hj]
        ring
    rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib]
    simp
  unfold T
  simp only
  rw [hnbr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem support (hd : 1 ≤ d) (ηmin ηmax : ℤ) (hmax : ηmax ≤ 2 * (d : ℤ) - 1) (T0 : ℝ)
    (hT : 0 < T0) :
    ∃ r : ℝ, 0 < r ∧ ∀ η : Config d, Bdd ηmin ηmax η → ∀ w : ℝ × Rd d → ℝ, IsLimit η w →
      ∀ z ∈ Dom d, z.1 ≤ T0 → r ≤ ‖z.2‖ → w z + Phi z = 0 := by
  obtain ⟨C, hC, -, hwalk⟩ := DirectedSandpile.walk_gauss (d := d) hd
  set C0 : ℝ := Czero d ηmin with hC0def
  have hC0 : 0 ≤ C0 := by
    rw [hC0def]; unfold Czero; positivity
  set K : ℝ := C0 * (T0 + 1) + C with hKdef
  have hK : 0 < K := by
    have : 0 ≤ C0 * (T0 + 1) := mul_nonneg hC0 (by linarith)
    rw [hKdef]; linarith
  set c : ℝ := 4 + Real.sqrt (2 * K) with hcdef
  have hc : 0 < c := by rw [hcdef]; positivity
  refine ⟨d * c + 1, by positivity, fun η hη w hw z hz hzT hzr => ?_⟩
  -- a coordinate which is large
  obtain ⟨i, hi⟩ : ∃ i : Fin d, c ≤ |z.2 i| := by
    by_contra h
    push Not at h
    have h1 : ‖z.2‖ ^ 2 ≤ (d : ℝ) * c ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have h2 : ∀ i : Fin d, (z.2 i) ^ 2 ≤ c ^ 2 := fun i => by
        rw [← sq_abs (z.2 i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i).le 2
      refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
      simp
    have h3 : ((d : ℝ) * c + 1) ^ 2 ≤ ‖z.2‖ ^ 2 := pow_le_pow_left₀ (by positivity) hzr 2
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h4 : (d : ℝ) * c ^ 2 ≤ (d : ℝ) ^ 2 * c ^ 2 := by
      have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have h5 : 0 ≤ (d : ℝ) * c := by positivity
    nlinarith
  obtain ⟨σ, hσ, hσz⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ c ≤ (σ : ℝ) * z.2 i := by
    rcases le_total 0 (z.2 i) with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h] at hi; simpa using hi⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h] at hi; simpa using hi⟩
  -- the odometer vanishes at the lattice point
  have hzero : ∀ n : ℕ, 1 ≤ n → odo η n (latticePt d n z) = 0 := by
    intro n hn
    set R : ℝ := Rn d n with hRdef
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hR1 : 1 ≤ R := by
      rw [hRdef]; unfold Rn
      exact Real.one_le_rpow hn1 (by positivity)
    have hR0 : 0 < R := by linarith
    have hRn : R ^ (d + 2) = (n : ℝ) := by
      have h := Real.rpow_inv_natCast_pow (x := (n : ℝ)) (by positivity) (n := d + 2) (by omega)
      rw [hRdef]; unfold Rn
      rw [one_div]
      push_cast at h
      exact h
    set k : ℤ := ⌈R⌉ with hkdef
    set m : ℤ := ⌈Real.sqrt (2 * K) * R⌉ with hmdef
    set b : ℤ := k + m with hbdef
    have hkR : R ≤ (k : ℝ) := Int.le_ceil R
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) ≤ (k : ℝ) := hR1.trans hkR
      exact_mod_cast this
    have hsq0 : 0 ≤ Real.sqrt (2 * K) * R := by positivity
    have hmR : Real.sqrt (2 * K) * R ≤ (m : ℝ) := Int.le_ceil _
    have hm0 : 0 < m := by
      have : 0 < Real.sqrt (2 * K) * R := mul_pos (Real.sqrt_pos.2 (by linarith)) hR0
      exact Int.ceil_pos.2 this
    set A : Set (Pt d) := {p | 0 ≤ p.1 ∧ (p.1 : ℝ) ≤ R ^ 2 * T0 ∧ k < σ * p.2 i} with hA
    set g : Pt d → ℤ := fun p => suppG b (σ * p.2 i) with hg
    have hcomp : ∀ p ∈ A, odo η n p ≤ g p := by
      refine DirectedSandpile.odo_le η n A (fun p hp => hp.1) g ?_ (fun p _ => suppG_nonneg _ _) ?_
      · intro p hp
        have h1 : T g p ≤ 1 := by
          rw [hg, supp_T (suppG b) i σ hσ p]
          exact suppG_diff _ _
        have h2 : chips n p = 0 := by
          unfold chips
          rw [ite_eq_right]
          intro h0
          have h3 := hp.2.2
          rw [h0] at h3
          simp only [Prod.snd_zero, Pi.zero_apply, mul_zero] at h3
          omega
        have h4 := (hη p).2
        omega
      · intro p hp q hq hqA
        have hq1 : q.1 = p.1 - 1 ∧ (σ * p.2 i) - 1 ≤ σ * q.2 i := by
          unfold parents at hq
          rw [Finset.mem_insert, Finset.mem_biUnion] at hq
          rcases hq with h | ⟨j, -, h⟩
          · subst h; exact ⟨rfl, by simp⟩
          · rw [Finset.mem_insert, Finset.mem_singleton] at h
            have hu : 0 ≤ (unit j : Site d) i ∧ (unit j : Site d) i ≤ 1 := by
              unfold LatticeProb.unit
              rw [Pi.single_apply]
              split_ifs <;> omega
            rcases h with h | h <;> subst h <;> refine ⟨rfl, ?_⟩ <;>
              rcases hσ with s | s <;> subst s <;>
              simp only [Pi.add_apply, Pi.sub_apply] <;> omega
        by_cases hq0 : q.1 < 0
        · have : odo η n q = 0 := by unfold odo; rw [ite_eq_left hq0]
          rw [this]
          exact suppG_nonneg _ _
        push Not at hq0
        have hqT : (q.1 : ℝ) ≤ R ^ 2 * T0 := by
          have : (q.1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (by omega : q.1 ≤ p.1)
          exact this.trans hp.2.1
        have hqk : σ * q.2 i = k := by
          have h1 : ¬ k < σ * q.2 i := fun h => hqA ⟨hq0, hqT, h⟩
          have h2 := hp.2.2
          have h3 := hq1.2
          omega
        have hqne : q.2 ≠ 0 := by
          intro h
          rw [h] at hqk
          simp only [Pi.zero_apply, mul_zero] at hqk
          omega
        have hnorm : R ≤ ‖toRd q.2‖ := by
          have h1 : ‖(toRd q.2) i‖ ≤ ‖toRd q.2‖ := PiLp.norm_apply_le _ i
          have h2 : (toRd q.2) i = (q.2 i : ℝ) := rfl
          have h3 : |(q.2 i : ℝ)| = (k : ℝ) := by
            have h4 : |q.2 i| = k := by
              rcases hσ with s | s <;> subst s
              · rw [one_mul] at hqk; rw [hqk]; exact abs_of_nonneg (by omega)
              · rw [neg_one_mul] at hqk
                rw [show q.2 i = -k by omega, abs_neg]; exact abs_of_nonneg (by omega)
            exact_mod_cast h4
          rw [h2, Real.norm_eq_abs, h3] at h1
          exact hkR.trans h1
        have hw1 := DirectedSandpile.wn_bound hd η n ηmin ηmax hη (by omega) q hq0
        have hw2 := hwalk q.1.toNat q.2 hqne
        have hPhi : PhiN n q ≤ C * R ^ 2 := by
          unfold PhiN
          rw [ite_eq_right (not_lt.2 hq0)]
          have h1 : walk d q.1.toNat q.2 ≤ C / R ^ d :=
            hw2.trans (div_le_div_of_nonneg_left hC.le (pow_pos hR0 d)
              (pow_le_pow_left₀ hR0.le hnorm d))
          have h2 : (n : ℝ) / (2 * (d : ℝ) + 1) ≤ n :=
            div_le_self (by positivity) (by
              have : (0 : ℝ) ≤ d := by positivity
              linarith)
          have h3 : 0 ≤ C / R ^ d := by positivity
          calc (n : ℝ) / (2 * (d : ℝ) + 1) * walk d q.1.toNat q.2
              ≤ (n : ℝ) / (2 * (d : ℝ) + 1) * (C / R ^ d) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ ≤ n * (C / R ^ d) := mul_le_mul_of_nonneg_right h2 h3
            _ = C * R ^ 2 := by
              rw [← hRn, pow_add]
              field_simp
        have hodo : (odo η n q : ℝ) ≤ K * R ^ 2 := by
          have h1 : (odo η n q : ℝ) - PhiN n q ≤ C0 * ((q.1 : ℝ) + 1) := (le_abs_self _).trans hw1
          have h2 : C0 * ((q.1 : ℝ) + 1) ≤ C0 * ((T0 + 1) * R ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hC0
            have : (1 : ℝ) ≤ R ^ 2 := one_le_pow₀ hR1
            nlinarith
          rw [hKdef]; nlinarith
        have hgq : K * R ^ 2 ≤ (g q : ℝ) := by
          have h1 : g q = suppG b k := by simp only [hg, hqk]
          have h2 : 2 * suppG b k = m * (m + 1) := by
            rw [suppG_two, show b - k = m by omega, max_eq_left hm0.le]
          have h3 : 2 * (suppG b k : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast h2
          have h4 : (Real.sqrt (2 * K) * R) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hsq0 hmR 2
          rw [mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * K)] at h4
          have h5 : (0 : ℝ) ≤ m := by exact_mod_cast hm0.le
          rw [h1]; nlinarith
        exact_mod_cast hodo.trans hgq
    -- the lattice point is beyond the barrier
    set p : Pt d := latticePt d n z with hp
    have hp1 : p.1 = ⌊R ^ 2 * z.1⌋ := rfl
    have hp2 : p.2 i = ⌊R * z.2 i⌋ := rfl
    have hz0 : 0 ≤ z.1 := hz.1
    have hfar : b ≤ σ * p.2 i := by
      have h1 : (b : ℝ) < (R + 1) + (Real.sqrt (2 * K) * R + 1) := by
        have h2 := Int.ceil_lt_add_one R
        have h3 := Int.ceil_lt_add_one (Real.sqrt (2 * K) * R)
        rw [← hkdef] at h2
        rw [← hmdef] at h3
        rw [hbdef]; push_cast; linarith
      have h4 : c * R ≤ (σ : ℝ) * (R * z.2 i) := by
        have := mul_le_mul_of_nonneg_right hσz hR0.le
        linarith
      have h5 : (σ : ℝ) * (R * z.2 i) - 1 ≤ ((σ * p.2 i : ℤ) : ℝ) := by
        rw [hp2]
        have h6 := Int.floor_le (R * z.2 i)
        have h7 := Int.lt_floor_add_one (R * z.2 i)
        rcases hσ with s | s <;> subst s <;> push_cast <;> linarith
      have h8 : (b : ℝ) ≤ ((σ * p.2 i : ℤ) : ℝ) := by
        rw [hcdef] at h4
        nlinarith
      exact_mod_cast h8
    have hpA : p ∈ A := by
      refine ⟨?_, ?_, by omega⟩
      · rw [hp1]
        exact Int.floor_nonneg.2 (mul_nonneg (sq_nonneg _) hz0)
      · rw [hp1]
        exact (Int.floor_le _).trans (mul_le_mul_of_nonneg_left hzT (sq_nonneg _))
    have h1 := hcomp p hpA
    have h2 : g p = 0 := suppG_zero b _ hfar
    have h3 := supp_odo_nonneg η n p
    omega
  -- the limit
  obtain ⟨m, hm, hconv⟩ := hw
  have hsub : ({z} : Set (ℝ × Rd d)) ⊆ Dom d := Set.singleton_subset_iff.2 hz
  have h1 := (hconv {z} hsub isCompact_singleton).tendsto_at (Set.mem_singleton z)
  have h2 := ((DirectedSandpile.Phi_conv hd {z} hsub isCompact_singleton).tendsto_at
    (Set.mem_singleton z)).comp hm.tendsto_atTop
  have h3 := h1.add h2
  have h4 : Tendsto (fun k => wbar η (m k) z + PhiN (m k) (latticePt d (m k) z) / Rn d (m k) ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hm.tendsto_atTop.eventually_ge_atTop 1] with k hk
    unfold wbar
    rw [hzero (m k) hk]
    push_cast
    ring
  exact tendsto_nhds_unique h3 h4

end DirectedSandpile
