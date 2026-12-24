/-
The theorem from the lemmas. `notBoth` is Lemma not-both (l. 895–976). "l." are lines of `directed-limit.tex`.
-/
import DirectedSandpile.Defs
import Mathlib
import DirectedSandpile.NotBothDefs
import DirectedSandpile.FbarDefs
import DirectedSandpile.Proofs.Threshold
import DirectedSandpile.Proofs.Phi_continuousOn
import DirectedSandpile.Proofs.Fbar_props
import DirectedSandpile.Proofs.FinalBounds
import DirectedSandpile.Proofs.compactness
import DirectedSandpile.Proofs.contact
import DirectedSandpile.Proofs.critical_barrier
import DirectedSandpile.Proofs.critical_lower
import DirectedSandpile.Proofs.ergodic
import DirectedSandpile.Proofs.eta_box_means
import DirectedSandpile.Proofs.etabar_weakStar
import DirectedSandpile.Proofs.field_of_sigma
import DirectedSandpile.Proofs.good_points
import DirectedSandpile.Proofs.inSet_mono
import DirectedSandpile.Proofs.killed_average_le
import DirectedSandpile.Proofs.killed_basic
import DirectedSandpile.Proofs.lawCritical_hyp
import DirectedSandpile.Proofs.limits_obstacle
import DirectedSandpile.Proofs.mubar_zero
import DirectedSandpile.Proofs.notBoth_U1
import DirectedSandpile.Proofs.notBoth_boxes
import DirectedSandpile.Proofs.notBoth_overlap
import DirectedSandpile.Proofs.notBoth_step1
import DirectedSandpile.Proofs.one_event
import DirectedSandpile.Proofs.operator_limit
import DirectedSandpile.Proofs.sigma_of_barrier
import DirectedSandpile.Proofs.smaller_solution
import DirectedSandpile.Proofs.solves_unique
import DirectedSandpile.Proofs.support
import DirectedSandpile.Proofs.WeakStarTests

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

/-- **Lemma not-both** (l. 895–899). -/
theorem notBoth (d : ℕ) (hd : 1 ≤ d) (P : Measure (Config d)) (ηmin ηmax : ℤ)
    (hP : Hyp P ηmin ηmax) (M : SymMat d) (h s0 s1 : ℝ) (hs : s0 < s1) :
    muBar P M h s1 = 0 ∨ muStarBar P M h s0 = 0 := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hpos1, hpos0⟩ := hcon
  have E1 := ergodicAt_ae hd P ηmin ηmax hP M h s1
  have E0 := ergodicAt_ae hd P ηmin ηmax hP M h s0
  have := hP.prob
  have hae : ∀ᵐ η ∂P, Bdd ηmin ηmax η ∧ ErgodicAt P η M h s1 ∧ ErgodicAt P η M h s0 := by
    filter_upwards [hP.bounds, E1.1, E0.1] with η a b c using ⟨a, b, c⟩
  obtain ⟨η, hη, he1, he0⟩ := hae.exists
  set K : ℕ := 144 * d ^ 3 + 1 with hKdef
  set C0 : ℝ := Cnb d ηmin ηmax M h s0 s1 with hC0def
  have hΔ : 0 < s1 - s0 := sub_pos.2 hs
  have hK1 : 1 ≤ K := by omega
  have hC0 : 0 ≤ C0 := by
    rw [hC0def]; unfold Cnb; positivity
  -- eq. choice-L
  obtain ⟨L, hL0, hL2, hL3⟩ : ∃ L : ℕ, 0 < L ∧ 128 * K ≤ L ^ 2 ∧
      16 * C0 * K / (s1 - s0) < (L : ℝ) ^ 2 := by
    refine ⟨max (128 * K) (⌈16 * C0 * K / (s1 - s0)⌉₊ + 1), ?_, ?_, ?_⟩
    · exact lt_of_lt_of_le (by omega) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (Nat.le_self_pow two_ne_zero _)
    · set L := max (128 * K) (⌈16 * C0 * K / (s1 - s0)⌉₊ + 1) with hL
      have h1 : 16 * C0 * K / (s1 - s0) < (L : ℝ) := by
        have h2 : ((⌈16 * C0 * K / (s1 - s0)⌉₊ + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast le_max_right _ _
        have h3 := Nat.le_ceil (16 * C0 * K / (s1 - s0))
        push_cast at h2
        linarith
      have h4 : (L : ℝ) ≤ (L : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_self_pow two_ne_zero L
      linarith
  have hsub : Box.Sub (smallBox d L hL0) (unitBox d) := (notBoth_boxes L 1 hL0).2.2
  have hR : Tendsto (fun m : ℕ => ((L * m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m hL0) tendsto_id)
  have A := contact_exists P η ηmin ηmax hη M h s1 he1 E1.2.1 hpos1 _ _ hsub
  have B := contact_exists_star P η ηmin ηmax hη M h s0 he0 E0.2.2 hpos0 _ _ hsub
  have hΔL : 16 * C0 * K < (s1 - s0) * (L : ℝ) ^ 2 := by
    have := (div_lt_iff₀ hΔ).1 hL3
    linarith
  have hL12 : 12 ≤ L := by
    by_contra hc
    have : L ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  set gap : ℝ := (s1 - s0) * (L : ℝ) ^ 2 / 8 - 2 * C0 * K with hgapdef
  have hgap : 0 < gap := by rw [hgapdef]; linarith
  have large : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ 3 * d * L < gap * (m : ℝ) ∧
      24 * d ≤ (s1 - s0) * ((L * m : ℕ) : ℝ) := by
    have t1 : Tendsto (fun m : ℕ => gap * (m : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hgap
    have t2 : Tendsto (fun m : ℕ => (s1 - s0) * ((L * m : ℕ) : ℝ)) atTop atTop :=
      hR.const_mul_atTop hΔ
    filter_upwards [eventually_ge_atTop 1, t1.eventually_gt_atTop (3 * d * L : ℝ),
      t2.eventually_ge_atTop (24 * d : ℝ)] with m a b c using ⟨a, b, c⟩
  have key : ∀ᶠ m : ℕ in atTop,
      ((s1 - s0) * ((L * m : ℕ) : ℝ) ^ 2 / 4 - 6 * d * ((L * m : ℕ) : ℝ)) / 2 ≤
        2 * C0 * K * (m : ℝ) ^ 2 := by
    filter_upwards [hR.eventually A, hR.eventually B, large] with m hA hB hlarge
    obtain ⟨hm1, -, hbig⟩ := hlarge
    rw [(notBoth_boxes (d := d) L m hL0).1, (notBoth_boxes (d := d) L m hL0).2.1] at hA hB
    obtain ⟨f, hf, z1, hz1, ⟨q1, l1⟩, hq1⟩ := hA
    obtain ⟨g, hg, z0, hz0, ⟨q0, l0⟩, hq0⟩ := hB
    have hm2 : (1 : ℤ) ≤ (m : ℤ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm1)
    have hLm : (m : ℤ) ≤ ((L * m : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_left m hL0
    have hKL : (K : ℤ) * (m : ℤ) ^ 2 < ((L * m : ℕ) : ℤ) ^ 2 := by
      have h1 : (K : ℤ) < (L : ℤ) ^ 2 := by exact_mod_cast (by omega : K < L ^ 2)
      push_cast
      rw [mul_pow]
      exact mul_lt_mul_of_pos_right h1 (by omega)
    have mem : ∀ z ∈ cyl d m, (-((m : ℤ) ^ 2) < z.1 ∧ z.1 ≤ 0) ∧
        ∀ i, -(m : ℤ) < z.2 i ∧ z.2 i ≤ m := by
      intro z hz
      simpa only [cyl, Finset.mem_product, Finset.mem_Ioc, Fintype.mem_piFinset] using hz
    have incl : cyl d m ⊆ cyl d (L * m) := by
      unfold cyl
      refine Finset.product_subset_product (Finset.Ioc_subset_Ioc ?_ le_rfl)
        (Fintype.piFinset_subset _ _ fun _ => Finset.Ioc_subset_Ioc (by omega) hLm)
      exact neg_le_neg (pow_le_pow_left₀ (by positivity) hLm 2)
    have H1 := notBoth_U1 η f ηmin ηmax hη M h s0 s1 _ hf z1 (incl hz1) q1 l1 hq1
      (fun z => inner ℝ q1 (toRd z.2) + l1 - ((f z : ℝ) - quadQ M h z + s1 * quadP z))
      (fun _ => rfl)
    have H0 := notBoth_U0 η g ηmin ηmax hη M h s0 s1 _ hg z0 (incl hz0) q0 l0 hq0
      (fun z => ((g z : ℝ) - quadQ M h z + s0 * quadP z) + (inner ℝ q0 (toRd z.2) + l0))
      (fun _ => rfl)
    set U1 : Pt d → ℝ :=
      fun z => inner ℝ q1 (toRd z.2) + l1 - ((f z : ℝ) - quadQ M h z + s1 * quadP z) with hU1
    set U0 : Pt d → ℝ :=
      fun z => ((g z : ℝ) - quadQ M h z + s0 * quadP z) + (inner ℝ q0 (toRd z.2) + l0) with hU0
    have T1 := (mem z1 hz1).1
    have T0 := (mem z0 hz0).1
    have hKm : (m : ℤ) ^ 2 ≤ (K : ℤ) * (m : ℤ) ^ 2 :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast hK1)
    -- Step 1
    have step1 : ∀ y : Site d, ‖toRd y‖ ≤ ((L * m : ℕ) : ℝ) / 2 →
        (s1 - s0) * ((L * m : ℕ) : ℝ) ^ 2 / 4 - 6 * d * ((L * m : ℕ) : ℝ) ≤
          U0 (-((K : ℤ) * (m : ℤ) ^ 2), y) + U1 (-((K : ℤ) * (m : ℤ) ^ 2), y) := by
      intro y hy
      refine notBoth_step1 hd L m K hL0 hm1 hK1 (by omega) η f g hf hg M h s0 s1 hs
        (-(q1 + q0)) (-(l1 + l0)) (min z0.1 z1.1) (lt_min (by omega) (by omega))
        (le_trans (min_le_left _ _) T0.2) (fun z => U0 z + U1 z) (fun z => ?_) (fun z hz hzt => ?_)
        y hy
      · simp only [hU0, hU1, inner_neg_left, inner_add_left]; ring
      · exact add_nonneg (H0.2.1 z hz (lt_of_lt_of_le hzt (min_le_left _ _)))
          (H1.2.1 z hz (lt_of_lt_of_le hzt (min_le_right _ _)))
    -- Step 2
    set k0 : ℕ := (z0.1 + (K : ℤ) * (m : ℤ) ^ 2).toNat with hk0def
    set k1 : ℕ := (z1.1 + (K : ℤ) * (m : ℤ) ^ 2).toNat with hk1def
    have ek0 : (k0 : ℤ) = z0.1 + (K : ℤ) * (m : ℤ) ^ 2 := Int.toNat_of_nonneg (by omega)
    have ek1 : (k1 : ℤ) = z1.1 + (K : ℤ) * (m : ℤ) ^ 2 := Int.toNat_of_nonneg (by omega)
    have eK : (K : ℤ) * (m : ℤ) ^ 2 = 144 * (d : ℤ) ^ 3 * (m : ℤ) ^ 2 + (m : ℤ) ^ 2 := by
      rw [hKdef]; push_cast; ring
    have bk : ∀ (k : ℕ) (t : ℤ), (k : ℤ) = t + (K : ℤ) * (m : ℤ) ^ 2 → -((m : ℤ) ^ 2) < t → t ≤ 0 →
        144 * d ^ 3 * m ^ 2 < k ∧ k ≤ (144 * d ^ 3 + 1) * m ^ 2 := by
      intro k t e a b
      constructor
      · have : (144 * (d : ℤ) ^ 3 * (m : ℤ) ^ 2) < (k : ℤ) := by omega
        exact_mod_cast this
      · have : (k : ℤ) ≤ (K : ℤ) * (m : ℤ) ^ 2 := by omega
        rw [hKdef] at this
        exact_mod_cast this
    have ov := notBoth_overlap hd L m hm1 (by rw [← hKdef]; exact hL2) z0.2 z1.2 (mem z0 hz0).2
      (mem z1 hz1).2 k0 k1 (bk k0 z0.1 ek0 T0.1 T0.2) (bk k1 z1.1 ek1 T1.1 T1.2)
      ⟨by omega, by omega⟩
    set ρ : ℝ := ((L * m : ℕ) : ℝ) / 4 with hρ
    have hρ0 : 0 ≤ ρ := by positivity
    have coord : ∀ (x : Site d) (i : Fin d), |(x i : ℝ)| ≤ ‖toRd x‖ := by
      intro x i
      have := PiLp.norm_apply_le (toRd x) i
      simpa [toRd, Real.norm_eq_abs] using this
    have inbox : ∀ (t : ℤ) (y : Site d), -(((L * m : ℕ) : ℤ) ^ 2) < t → t ≤ 0 →
        (∀ i, |(y i : ℝ)| < ((L * m : ℕ) : ℝ)) → (t, y) ∈ cyl d (L * m) := by
      intro t y a b c
      simp only [cyl, Finset.mem_product, Finset.mem_Ioc, Fintype.mem_piFinset]
      refine ⟨⟨a, b⟩, fun i => ?_⟩
      have h1 := abs_lt.1 (c i)
      have h2 : -((L * m : ℕ) : ℤ) < y i := by exact_mod_cast h1.1
      have h3 : y i < ((L * m : ℕ) : ℤ) := by exact_mod_cast h1.2
      exact ⟨h2, h3.le⟩
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h12m : 12 * (m : ℝ) ≤ ((L * m : ℕ) : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL12) (by positivity)
    have avg : ∀ (U : Pt d → ℝ) (z : Pt d) (k : ℕ), z ∈ cyl d m →
        (k : ℤ) = z.1 + (K : ℤ) * (m : ℤ) ^ 2 → U z ≤ 0 →
        (∀ z' ∈ clos (cyl d (L * m)), z'.1 < z.1 → 0 ≤ U z') →
        (∀ w ∈ cyl d (L * m), T U w ≤ C0) →
        ∑' y : Site d, killed d z.2 ρ k y * U (-((K : ℤ) * (m : ℤ) ^ 2), y) ≤
          C0 * K * (m : ℝ) ^ 2 := by
      intro U z k hz ek hUz hUpos hUT
      have Tz := (mem z hz).1
      have et : z.1 - (k : ℤ) = -((K : ℤ) * (m : ℤ) ^ 2) := by omega
      have h1 := killed_average_le U (cyl d (L * m)) C0 hC0 z.1 z.2 ρ hρ0 k
        (fun j hj y hy => by
          refine inbox _ _ (by omega) (by omega) fun i => ?_
          have a1 := le_trans (coord (y - z.2) i) hy
          have a2 := (mem z hz).2 i
          have a3 : |(z.2 i : ℝ)| ≤ m := by
            rw [abs_le]
            exact ⟨by exact_mod_cast a2.1.le, by exact_mod_cast a2.2⟩
          have a4 : (y i : ℝ) = ((y - z.2) i : ℝ) + (z.2 i : ℝ) := by
            simp [Pi.sub_apply]
          rw [a4]
          refine lt_of_le_of_lt (abs_add_le _ _) ?_
          rw [hρ] at a1
          linarith)
        hUT hUpos
      rw [et] at h1
      have h2 : (k : ℝ) ≤ (K : ℝ) * (m : ℝ) ^ 2 := by
        have : (k : ℤ) ≤ (K : ℤ) * (m : ℤ) ^ 2 := by omega
        exact_mod_cast this
      have h3 := mul_le_mul_of_nonneg_left h2 hC0
      have h4 : U (z.1, z.2) = U z := rfl
      nlinarith
    have A1 := avg U1 z1 k1 hz1 ek1 H1.1 H1.2.1 H1.2.2
    have A0 := avg U0 z0 k0 hz0 ek0 H0.1 H0.2.1 H0.2.2
    -- Step 3
    set τ : ℤ := -((K : ℤ) * (m : ℤ) ^ 2) with hτ
    set ν0 : Site d → ℝ := fun y => killed d z0.2 ρ k0 y with hν0
    set ν1 : Site d → ℝ := fun y => killed d z1.2 ρ k1 y with hν1
    have kb0 := fun y => killed_basic z0.2 ρ hρ0 k0 y
    have kb1 := fun y => killed_basic z1.2 ρ hρ0 k1 y
    set S : Finset (Site d) := (kb0 0).2.2.2.toFinset ∪ (kb1 0).2.2.2.toFinset with hS
    have out0 : ∀ y ∉ S, ν0 y = 0 := by
      intro y hy
      by_contra hne
      exact hy (Finset.mem_union_left _ ((kb0 0).2.2.2.mem_toFinset.2 hne))
    have out1 : ∀ y ∉ S, ν1 y = 0 := by
      intro y hy
      by_contra hne
      exact hy (Finset.mem_union_right _ ((kb1 0).2.2.2.mem_toFinset.2 hne))
    have s0' : ∑' y, ν0 y * U0 (τ, y) = ∑ y ∈ S, ν0 y * U0 (τ, y) :=
      tsum_eq_sum fun y hy => by rw [out0 y hy, zero_mul]
    have s1' : ∑' y, ν1 y * U1 (τ, y) = ∑ y ∈ S, ν1 y * U1 (τ, y) :=
      tsum_eq_sum fun y hy => by rw [out1 y hy, zero_mul]
    have smin : ∑' y, min (ν0 y) (ν1 y) = ∑ y ∈ S, min (ν0 y) (ν1 y) :=
      tsum_eq_sum fun y hy => by rw [out0 y hy, out1 y hy, min_self]
    have half : (1 : ℝ) / 2 ≤ ∑ y ∈ S, min (ν0 y) (ν1 y) := smin ▸ ov.1
    have nonneg : ∀ (U : Pt d → ℝ) (z : Pt d), z ∈ cyl d m →
        (∀ z' ∈ clos (cyl d (L * m)), z'.1 < z.1 → 0 ≤ U z') →
        ∀ y : Site d, ‖toRd y‖ ≤ ((L * m : ℕ) : ℝ) / 2 → 0 ≤ U (τ, y) := by
      intro U z hz hUpos y hy
      have Tz := (mem z hz).1
      refine hUpos _ (Finset.mem_union_left _ (inbox τ y (by omega) (by omega) fun i => ?_))
        (show τ < z.1 by omega)
      have := le_trans (coord y i) hy
      linarith
    set Bd : ℝ := (s1 - s0) * ((L * m : ℕ) : ℝ) ^ 2 / 4 - 6 * d * ((L * m : ℕ) : ℝ) with hBd
    have hBd0 : 0 ≤ Bd := by
      have : Bd = ((L * m : ℕ) : ℝ) / 4 * ((s1 - s0) * ((L * m : ℕ) : ℝ) - 24 * d) := by
        rw [hBd]; ring
      rw [this]
      exact mul_nonneg (by positivity) (by linarith)
    have term : ∀ y ∈ S,
        min (ν0 y) (ν1 y) * Bd ≤ ν0 y * U0 (τ, y) + ν1 y * U1 (τ, y) := by
      intro y _
      have n0 : 0 ≤ ν0 y := (kb0 y).1
      have n1 : 0 ≤ ν1 y := (kb1 y).1
      have p0 : 0 ≤ ν0 y * U0 (τ, y) := by
        by_cases h0 : ν0 y = 0
        · rw [h0, zero_mul]
        · exact mul_nonneg n0 (nonneg U0 z0 hz0 H0.2.1 y (ov.2.1 y h0))
      have p1 : 0 ≤ ν1 y * U1 (τ, y) := by
        by_cases h1 : ν1 y = 0
        · rw [h1, zero_mul]
        · exact mul_nonneg n1 (nonneg U1 z1 hz1 H1.2.1 y (ov.2.2 y h1))
      by_cases hmin : min (ν0 y) (ν1 y) = 0
      · rw [hmin, zero_mul]; exact add_nonneg p0 p1
      · have h0 : ν0 y ≠ 0 := fun e => hmin (by rw [e, min_eq_left n1])
        have h1 : ν1 y ≠ 0 := fun e => hmin (by rw [e, min_eq_right n0])
        have u0 := nonneg U0 z0 hz0 H0.2.1 y (ov.2.1 y h0)
        have u1 := nonneg U1 z1 hz1 H1.2.1 y (ov.2.1 y h0)
        have st := step1 y (ov.2.1 y h0)
        calc min (ν0 y) (ν1 y) * Bd ≤ min (ν0 y) (ν1 y) * (U0 (τ, y) + U1 (τ, y)) :=
              mul_le_mul_of_nonneg_left st (le_min n0 n1)
          _ = min (ν0 y) (ν1 y) * U0 (τ, y) + min (ν0 y) (ν1 y) * U1 (τ, y) := mul_add _ _ _
          _ ≤ ν0 y * U0 (τ, y) + ν1 y * U1 (τ, y) :=
              add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) u0)
                (mul_le_mul_of_nonneg_right (min_le_right _ _) u1)
    have total := Finset.sum_le_sum term
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← s0', ← s1'] at total
    have low := mul_le_mul_of_nonneg_right half hBd0
    change ∑' y, ν0 y * U0 (τ, y) ≤ _ at A0
    change ∑' y, ν1 y * U1 (τ, y) ≤ _ at A1
    linarith
  obtain ⟨m, hk, hl⟩ := (key.and large).exists
  obtain ⟨hm1, hbig, -⟩ := hl
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have e : ((L * m : ℕ) : ℝ) = (L : ℝ) * m := by push_cast; ring
  rw [e] at hk
  have h1 := mul_lt_mul_of_pos_right hbig hm0
  rw [hgapdef] at h1
  nlinarith

/-- **Theorem 1.1** with the set `Σ̄` (l. 122–142, 1350–1413). -/
theorem mainTheoremSigma : MainTheoremSigma := by
  intro d hd P ηmin ηmax hP hmax
  have hmax2 : ηmax ≤ 2 * (d : ℤ) := by omega
  have := hP.prob
  have hnb := fun M h s0 s1 hs => notBoth d hd P ηmin ηmax hP M h s0 s1 hs
  obtain ⟨hclosed, hmono, hint⟩ := SigmaBar_props hd P ηmin ηmax hP hnb
  set a : ℝ := ∫ η, (η 0 : ℝ) ∂P with ha
  set C : ℝ := 2 * (d : ℝ) + |(ηmin : ℝ)| with hCdef
  have good : ∀ᵐ η ∂P, Bdd ηmin ηmax η ∧ OneEvent P η ∧ ∀ W : Box d,
      Tendsto (fun R : ℝ => (∑ z ∈ W.lattice R, (η z : ℝ)) / R ^ (d + 2)) atTop
        (𝓝 (a * W.vol)) := by
    filter_upwards [hP.bounds, one_event hd P ηmin ηmax hP hnb,
      eta_box_means hd P ηmin ηmax hP] with η h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨η0, hη0, hO0, hbox0⟩ := good.exists
  obtain ⟨k, w, hk, hwc, hconv, -, -⟩ :=
    compactness hd η0 ηmin ηmax hη0 hmax2 id strictMono_id
  have hw0 : IsLimit η0 w := ⟨id ∘ k, strictMono_id.comp hk, hconv⟩
  have hwD : ContinuousOn w (Dom d) := hwc.mono fun z hz => hz.1
  have hobs0 := limits_obstacle hd P ηmin ηmax η0 hη0 hmax2 hO0 hint w hw0
  have hPhi : ContinuousOn (Phi (d := d)) (Dom d) := Phi_continuousOn hd
  -- Lemma uniqueness (i)
  have le_sol : ∀ η : Config d, Bdd ηmin ηmax η → OneEvent P η → ∀ w1, IsLimit η w1 → ∀ w2,
      ContinuousOn w2 (Dom d) → Obstacle (SigmaBar P) w2 → ∀ z ∈ Dom d, w1 z ≤ w2 z := by
    intro η hη hO w1 hw1 w2 hc2 hob z hz
    by_contra hlt
    rw [not_le] at hlt
    have lp := limit_props hd η ηmin ηmax hη hmax2 w1 hw1
    have gp : GoodPoints (fun z => w1 z + Phi z) (fun z => w2 z + Phi z) := by
      refine good_points _ _ (lp.1.add hPhi) (hc2.add hPhi) (fun z hz => ?_) (fun z hz => ?_)
        (fun x hx => ?_) (fun T0 hT0 => ?_) (fun ε hε => ?_) ⟨z, hz, by simpa using hlt⟩
      · have := lp.2.2 z hz; linarith
      · have := hob.above z hz; linarith
      · have hmem : ((0 : ℝ), x) ∈ Dom d := ⟨le_rfl, fun e => hx (congrArg Prod.snd e)⟩
        have h1 := lp.2.1 _ hmem
        simp only [mul_zero, abs_nonpos_iff] at h1
        simp [h1, Phi]
      · obtain ⟨r, hr, H⟩ := support hd ηmin ηmax hmax T0 hT0
        exact ⟨r, hr, fun z hz h1 h2 => H η hη w1 hw1 z hz h1 h2⟩
      · have small : ∀ᶠ z in 𝓝[Dom d] (0 : ℝ × Rd d), Czero d ηmin * z.1 < ε / 2 := by
          have : Tendsto (fun z : ℝ × Rd d => Czero d ηmin * z.1) (𝓝 0) (𝓝 0) := by
            have hc : Continuous fun z : ℝ × Rd d => Czero d ηmin * z.1 := by fun_prop
            simpa using hc.tendsto 0
          exact (this.mono_left nhdsWithin_le_nhds).eventually_lt_const (by linarith)
        filter_upwards [hob.origin (ε / 2) (by linarith), small, self_mem_nhdsWithin]
          with z h1 h2 h3
        have h4 := (le_abs_self _).trans (lp.2.1 z h3)
        linarith
    obtain ⟨ε, hε, z1, hz1, z2, hz2, φ1, φ2, h1c, h2c, hv1, hmax1, hmin2, hpsd, hdt⟩ := gp
    have lo := limits_obstacle hd P ηmin ηmax η hη hmax2 hO hint w1 hw1
    have A1 : (symHess φ1 z1, dt φ1 z1) ∉ interior (SigmaBar P) :=
      lo.2 φ1 h1c.contDiffOn z1 ⟨hz1, hv1⟩ hmax1
    have A2 : (symHess φ2 z2, dt φ2 z2) ∈ SigmaBar P :=
      hob.inSet φ2 h2c.contDiffOn z2 hz2 hmin2
    exact A1 (interior_of_strict _ hmono _ _ _ _ ε hε A2 hpsd hdt)
  -- Lemma uniqueness (ii)
  have same : ∀ η : Config d, Bdd ηmin ηmax η → OneEvent P η → ∀ w1, IsLimit η w1 →
      ∀ z ∈ Dom d, w1 z = w z := by
    intro η hη hO w1 hw1 z hz
    have lp := limit_props hd η ηmin ηmax hη hmax2 w1 hw1
    have lo := limits_obstacle hd P ηmin ηmax η hη hmax2 hO hint w1 hw1
    exact le_antisymm (le_sol η hη hO w1 hw1 w hwD hobs0.1 z hz)
      (le_sol η0 hη0 hO0 w hw0 w1 lp.1 lo.1 z hz)
  have hall : ∀ η : Config d, Bdd ηmin ηmax η → OneEvent P η → ConvergesLocally η id w := by
    intro η hη hO
    refine subsequence_principle η w fun m hm => ?_
    obtain ⟨k', w', hk', -, hconv', -, -⟩ := compactness hd η ηmin ηmax hη hmax2 m hm
    have hl : IsLimit η w' := ⟨m ∘ k', hm.comp hk', hconv'⟩
    exact ⟨k', hk', fun K hK hKc =>
      (hconv' K hK hKc).congr_right fun z hz => same η hη hO w' hl z (hK hz)⟩
  -- Lemma final
  have hsm : ∀ (η : Config d) (n : ℕ), Measurable (sbar η n) := by
    intro η n
    have hl : Measurable (latticePt d n) := by
      refine Measurable.prodMk ?_ (measurable_pi_iff.2 fun i => ?_)
      · exact Int.measurable_floor.comp (by fun_prop)
      · exact Int.measurable_floor.comp (by fun_prop)
    exact (measurable_of_countable fun z => ((final η n z : ℤ) : ℝ)).comp hl
  have hsb : ∀ η : Config d, Bdd ηmin ηmax η → ∀ n z, |sbar η n z| ≤ C := by
    intro η hη n z
    have := abs_final_le η n ηmin ηmax hη hmax2 (latticePt d n z)
    unfold sbar
    rw [hCdef]
    exact_mod_cast this
  have limit : ∀ η : Config d, Bdd ηmin ηmax η → OneEvent P η → (∀ W : Box d,
      Tendsto (fun R : ℝ => (∑ z ∈ W.lattice R, (η z : ℝ)) / R ^ (d + 2)) atTop
        (𝓝 (a * W.vol))) →
      ∃ s' : ℝ × Rd d → ℝ, Measurable s' ∧ (∀ z, |s' z| ≤ C) ∧ WeakStar (sbar η) s' ∧
        SolvesDistribution s' w a := by
    intro η hη hO hbx
    have hwk := etabar_weakStar η ηmin ηmax hη a hbx
    have half : ∀ (g φ : ℝ × Rd d → ℝ), IsTest φ →
        ∫ z in Half d, g z * φ z = ∫ z, g z * φ z := by
      intro g φ hφ
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      rw [image_eq_zero_of_notMem_tsupport fun h => hz (hφ.supp h), mul_zero]
    have hint' : ∀ φ : ℝ × Rd d → ℝ, IsTest φ → Integrable φ := fun φ hφ =>
      hφ.smooth.continuous.integrable_of_hasCompactSupport hφ.compact
    have htest : ∀ φ, IsTest φ → Tendsto (fun n => ∫ z, sbar η n z * φ z) atTop
        (𝓝 ((∫ z, w z * adjOp φ z) + a * ∫ z, φ z)) := by
      intro φ hφ
      have h1 := operator_limit hd η ηmin ηmax hη hmax2 id strictMono_id w (hall η hη hO) φ hφ
      have h2 : Tendsto (fun n => ∫ z, etabar η n z * φ z) atTop (𝓝 (a * ∫ z, φ z)) := by
        have := hwk φ (hint' φ hφ).integrableOn
        simp only [half _ _ hφ] at this
        rwa [integral_const_mul] at this
      refine (h1.add h2).congr fun n => ?_
      have i1 : Integrable fun z => sbar η n z * φ z :=
        (hint' φ hφ).bdd_mul (hsm η n).aestronglyMeasurable
          (Eventually.of_forall fun z => (Real.norm_eq_abs _).le.trans (hsb η hη n z))
      have i2 : Integrable fun z => etabar η n z * φ z := by
        have hl : Measurable (latticePt d n) := by
          refine Measurable.prodMk ?_ (measurable_pi_iff.2 fun i => ?_)
          · exact Int.measurable_floor.comp (by fun_prop)
          · exact Int.measurable_floor.comp (by fun_prop)
        have hm : Measurable (etabar η n) :=
          (measurable_of_countable fun z => ((η z : ℤ) : ℝ)).comp hl
        refine (hint' φ hφ).bdd_mul (c := |(ηmin : ℝ)| + |(ηmax : ℝ)|) hm.aestronglyMeasurable
          (Eventually.of_forall fun z => ?_)
        have b := hη (latticePt d n z)
        have b1 : (ηmin : ℝ) ≤ η (latticePt d n z) := by exact_mod_cast b.1
        have b2 : (η (latticePt d n z) : ℝ) ≤ ηmax := by exact_mod_cast b.2
        rw [Real.norm_eq_abs, abs_le]
        unfold etabar
        have c1 := neg_abs_le (ηmin : ℝ)
        have c2 := le_abs_self (ηmax : ℝ)
        have c3 := abs_nonneg (ηmin : ℝ)
        have c4 := abs_nonneg (ηmax : ℝ)
        constructor <;> linarith
      have i3 : Integrable fun z => (sbar η n z - etabar η n z) * φ z := by
        exact (i1.sub i2).congr (Eventually.of_forall fun z => (sub_mul _ _ _).symm)
      show (∫ z, (sbar η n z - etabar η n z) * φ z) + ∫ z, etabar η n z * φ z = _
      rw [← integral_add i3 i2]
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    obtain ⟨s', hs'm, hs'b, hs'w⟩ := weakStar_of_tests (sbar η) C (hsm η) (hsb η hη)
      fun φ hφ => ⟨_, htest φ hφ⟩
    refine ⟨s', hs'm, hs'b, hs'w, fun φ h1 h2 h3 => ?_⟩
    have hφ : IsTest φ := ⟨h1, h2, h3⟩
    have := hs'w φ (hint' φ hφ).integrableOn
    simp only [half _ _ hφ] at this
    exact tendsto_nhds_unique this (htest φ hφ)
  obtain ⟨s, hsmeas, hsbd, -, hsd⟩ := limit η0 hη0 hO0 hbox0
  have hopen : IsOpen {z : ℝ × Rd d | 0 < z.1 ∧ 0 < w z + Phi z} := by
    have h1 : IsOpen (Half d) := isOpen_lt continuous_const continuous_fst
    have h2 : Half d ⊆ Dom d := fun z (hz : 0 < z.1) => ⟨hz.le, fun e => by simp [e] at hz⟩
    exact ((hwD.add hPhi).mono h2).isOpen_inter_preimage h1 isOpen_Ioi
  refine ⟨w, s, hclosed, hmono, hwD, hsmeas, ⟨C, hsbd⟩, ?_, hobs0.1,
    fun w' hc ho z hz => le_sol η0 hη0 hO0 w hw0 w' hc ho z hz,
    ⟨inSet_mono _ _ (Half d) hopen (fun z hz => hz.1) _ hobs0.1.inSet, hobs0.2⟩, ?_, hsd⟩
  · filter_upwards [good] with η h using hall η h.1 h.2.1
  · filter_upwards [good] with η h
    obtain ⟨s', hs'm, hs'b, hs'w, hs'd⟩ := limit η h.1 h.2.1 h.2.2
    intro f hf
    have := hs'w f hf
    rw [solves_unique s' s w a C hs'm hsmeas hs'b hsbd hs'd hsd f hf] at this
    exact this

/-- **Theorem 1.1**. -/
theorem mainTheorem : MainTheorem := by
  intro d hd P ηmin ηmax hP hmax
  obtain ⟨w, s, h⟩ := mainTheoremSigma d hd P ηmin ηmax hP hmax
  exact ⟨SigmaBar P, w, s, h⟩

/-- Theorem 1.1 on an arbitrary probability space. -/
theorem mainTheoremField.{u} : MainTheoremField.{u} := field_of_sigma mainTheoremSigma

/-- **Example 1.2** (l. 151–199). -/
theorem criticalExample : CriticalExample := by
  have hP := lawCritical_hyp
  have := hP.prob
  have hnb := fun M h s0 s1 hs => notBoth 1 le_rfl lawCritical 0 2 hP M h s0 s1 hs
  obtain ⟨-, hmono, hint⟩ := SigmaBar_props le_rfl lawCritical 0 2 hP hnb
  refine ⟨hP, ⟨(addId (zeroS 1) 10, 0), fun hmem => ?_⟩, ?_⟩
  · have h0 : muStarBar lawCritical (addId (zeroS 1) 10) 0 1 = 0 := by
      refine (mubar_zero lawCritical 0 2 hP (addId (zeroS 1) 10) 0 1).2 ?_
      have : Matrix.trace (addId (zeroS 1) 10).1 = 10 := by
        simp [addId, zeroS, Matrix.trace]
      rw [this]; norm_num
    have thr := Fbar_threshold le_rfl lawCritical 0 2 hP hnb (addId (zeroS 1) 10) 0
    change Fbar lawCritical (addId (zeroS 1) 10) 0 ≤ 0 at hmem
    exact (thr.2.2.2 1 (lt_of_le_of_lt hmem one_pos)).2 h0
  · obtain ⟨κ, hκ, hbar⟩ := critical_barrier
    have h22 : (2 : ℤ) ≤ 2 * ((1 : ℕ) : ℤ) := by norm_num
    filter_upwards [hP.bounds, one_event le_rfl lawCritical 0 2 hP hnb, hbar, critical_lower]
      with η hη hO hb hlow
    refine ⟨fun m hm => ?_, fun m w hm _ hconv => ?_⟩
    · obtain ⟨k, w, hk, hwc, hc, -, -⟩ := compactness le_rfl η 0 2 hη h22 m hm
      exact ⟨k, w, hk, hwc.mono fun z hz => hz.1, hc⟩
    · have hlim : IsLimit η w := ⟨m, hm, hconv⟩
      have lo := limits_obstacle le_rfl lawCritical 0 2 η hη h22 hO hint w hlim
      have lp := limit_props le_rfl η 0 2 hη h22 w hlim
      obtain ⟨p, f, hf, hK⟩ := hb
      have hmem : (zeroS 1, -κ) ∈ SigmaBar lawCritical :=
        sigma_of_barrier le_rfl lawCritical η hO _ _ p f (by simpa using hf) hK
      refine ⟨lo.1, smaller_solution _ hmono κ hκ hmem w lp.1 lo.1 (fun z hz => ?_)
        (hlow w hlim)⟩
      refine (lp.2.1 z hz).trans ?_
      have : Czero 1 0 ≤ 1 := by norm_num [Czero]
      exact mul_le_of_le_one_left hz.1 this

end DirectedSandpile
