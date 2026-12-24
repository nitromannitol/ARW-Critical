/-
The direction noise read at the odometer itself vanishes in the weak sense: paired with a test
function and divided by `R ^ d`, it tends to zero. For a test function of the dense family the
odometer is replaced by a step profile; the step profile is handled by (T3) and the difference by
(T4). A general test function is approximated in `C^1` by one of the family, and the error is
bounded with (T1).
-/
import ArwPoint.PiecesB
import ArwPoint.EtaCells

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

/-- Neighbouring lattice sites are at distance `1 / R` after scaling. -/
private lemma wd_dist_scaled_nbr (R : ℕ) (y : Site d) (e : Fin d × Bool) :
    dist (scaled R (nbr y e)) (scaled R y) = 1 / (R : ℝ) := by
  have h : scaled R (nbr y e) - scaled R y
      = EuclideanSpace.single e.1 ((if e.2 then 1 else -1) / (R : ℝ)) := by
    ext i
    by_cases hi : i = e.1
    · subst hi
      cases h2 : e.2 <;> simp [scaled, nbr, h2] <;> ring
    · simp [scaled, nbr, hi]
  rw [dist_eq_norm, h, PiLp.norm_single, Real.norm_eq_abs, abs_div, Nat.abs_cast]
  split_ifs <;> simp

/-- The open cube is open. -/
private lemma wd_isOpen_cube (d : ℕ) (A : ℝ) : IsOpen (openCube d A) := by
  have : openCube d A = ⋂ i, {x : E d | |x i| < A} := by
    ext x
    simp [openCube]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (PiLp.continuous_apply 2 _ i).abs continuous_const

/-- The discrepancy after `l` steps is at most `l` in absolute value. -/
private lemma wd_abs_disc_le [NeZero d] (a : Site d → ℕ → Fin d × Bool) (y : Site d)
    (e : Fin d × Bool) (l : ℕ) : |disc a y e l| ≤ l := by
  have hd : (1 : ℝ) ≤ 2 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
    linarith
  have h1 : (((Finset.range l).filter fun k => a y k = e).card : ℝ) ≤ l := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range l).le
  have h2 : (l : ℝ) / (2 * d) ≤ l := div_le_self (Nat.cast_nonneg _) hd
  have h3 : 0 ≤ (l : ℝ) / (2 * d) := by positivity
  have h4 : (0 : ℝ) ≤ (((Finset.range l).filter fun k => a y k = e).card : ℝ) :=
    Nat.cast_nonneg _
  rw [disc, abs_le]
  constructor <;> linarith

private lemma wd_phiDir_nonneg (a : Site d → ℕ → Fin d × Bool) (M : ℝ) (R : ℕ) (y : Site d) :
    0 ≤ phiDir a M R y :=
  div_nonneg (Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _)
    (Nat.cast_nonneg _)

private lemma wd_psiDir_nonneg (a : Site d → ℕ → Fin d × Bool) (M h : ℝ) (R m : ℕ)
    (y : Site d) : 0 ≤ psiDir a M h R m y :=
  div_nonneg (Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _)
    (Nat.cast_nonneg _)

/-- Below the cap, a discrepancy is bounded by `R Φ_y`. -/
private lemma wd_disc_le_phi (a : Site d → ℕ → Fin d × Bool) (M : ℝ) {R : ℕ} (hR : 1 ≤ R)
    (y : Site d) (e : Fin d × Bool) {l : ℕ} (hl : (l : ℝ) ≤ M * (R : ℝ) ^ 2) :
    |disc a y e l| ≤ R * phiDir a M R y := by
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hl' : l < ⌊M * (R : ℝ) ^ 2⌋₊ + 1 := Nat.lt_succ_of_le (Nat.le_floor hl)
  have key : |disc a y e l| ≤ ⨆ (e : Fin d × Bool) (l : Fin (⌊M * (R : ℝ) ^ 2⌋₊ + 1)),
      |disc a y e l| := by
    refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) e)
    exact le_ciSup (f := fun l : Fin (⌊M * (R : ℝ) ^ 2⌋₊ + 1) => |disc a y e l|)
      (Finite.bddAbove_range _) ⟨l, hl'⟩
  refine key.trans (le_of_eq ?_)
  rw [phiDir]
  field_simp

/-- Below the cap and close to `m`, a change of discrepancy is bounded by `R Ψ_{y,h}`. -/
private lemma wd_disc_sub_le_psi [NeZero d] (a : Site d → ℕ → Fin d × Bool) (M h : ℝ) {R : ℕ}
    (hR : 1 ≤ R) (y : Site d) (e : Fin d × Bool) {l m : ℕ} (hl : (l : ℝ) ≤ M * (R : ℝ) ^ 2)
    (hlm : |(l : ℝ) - m| ≤ h * (R : ℝ) ^ 2) :
    |disc a y e l - disc a y e m| ≤ R * psiDir a M h R m y := by
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hbdd : BddAbove (Set.range fun l' : {l' : ℕ // (l' : ℝ) ≤ M * (R : ℝ) ^ 2 ∧
      |(l' : ℝ) - m| ≤ h * (R : ℝ) ^ 2} => |disc a y e l' - disc a y e m|) := by
    refine ⟨M * (R : ℝ) ^ 2 + m, ?_⟩
    rintro _ ⟨l', rfl⟩
    have h1 := abs_le.1 (wd_abs_disc_le a y e l')
    have h2 := abs_le.1 (wd_abs_disc_le a y e m)
    have h4 := l'.2.1
    show |disc a y e l' - disc a y e m| ≤ _
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have key : |disc a y e l - disc a y e m| ≤ ⨆ (e : Fin d × Bool)
      (l' : {l' : ℕ // (l' : ℝ) ≤ M * (R : ℝ) ^ 2 ∧ |(l' : ℝ) - m| ≤ h * (R : ℝ) ^ 2}),
      |disc a y e l' - disc a y e m| := by
    refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) e)
    exact le_ciSup hbdd ⟨l, hl, hlm⟩
  refine key.trans (le_of_eq ?_)
  rw [psiDir]
  field_simp

private lemma wd_nbox_succ (N : ℕ) : nbox (0 : Site d) N ⊆ nbox (0 : Site d) (N + 1) := by
  intro y hy
  simp only [nbox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply, zero_sub,
    zero_add] at hy ⊢
  intro i
  have := hy i
  push_cast
  omega

/-- The sum of `stepSum` is linear in the test function. -/
private lemma wd_stepSum_fun (a : Site d → ℕ → Fin d × Bool) (N R : ℕ) (u : Site d → ℕ)
    (φ ψ : E d → ℝ) :
    stepSum a N R u φ = stepSum a N R u ψ + stepSum a N R u (fun x => φ x - ψ x) := by
  simp only [stepSum]
  rw [← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

/-- Changing the levels changes `stepSum` by the sum of the changes of the discrepancies. -/
private lemma wd_stepSum_lev (a : Site d → ℕ → Fin d × Bool) (N R : ℕ) (u v : Site d → ℕ)
    (φ : E d → ℝ) :
    stepSum a N R u φ = stepSum a N R v φ + (∑ y ∈ nbox (0 : Site d) N, ∑ e : Fin d × Bool,
      (disc a y e (u y) - disc a y e (v y)) * (φ (scaled R (nbr y e)) - φ (scaled R y))) /
        (R : ℝ) ^ d := by
  simp only [stepSum]
  rw [← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

/-- A sum over the box and the `2 d` directions, with terms bounded per site. -/
private lemma wd_sum_bound (N R : ℕ) (hR : 1 ≤ R) {F : Site d → ℝ}
    {G : Site d → Fin d × Bool → ℝ} (hG : ∀ y ∈ nbox (0 : Site d) N, ∀ e, |G y e| ≤ F y) :
    |(∑ y ∈ nbox (0 : Site d) N, ∑ e, G y e) / (R : ℝ) ^ d|
      ≤ 2 * d * (∑ y ∈ nbox (0 : Site d) N, F y) / (R : ℝ) ^ d := by
  have hR0 : (0 : ℝ) < (R : ℝ) ^ d := pow_pos (Nat.cast_pos.2 hR) d
  rw [abs_div, abs_of_pos hR0]
  refine div_le_div_of_nonneg_right ?_ hR0.le
  calc |∑ y ∈ nbox (0 : Site d) N, ∑ e, G y e|
      ≤ ∑ y ∈ nbox (0 : Site d) N, ∑ e, |G y e| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ y ∈ nbox (0 : Site d) N, ∑ _e : Fin d × Bool, F y :=
        Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun e _ => hG y hy e
    _ = 2 * d * ∑ y ∈ nbox (0 : Site d) N, F y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul]
        push_cast
        ring

/-- (T1) bounds the sum of the `Φ_y` by a multiple of `R ^ d`, since `Φ ≤ 1 + Φ ^ (2 d)`. -/
private lemma wd_sum_phi [NeZero d] (a : Site d → ℕ → Fin d × Bool) (M A C1 : ℝ) (hA : 0 < A)
    {R : ℕ} (hR : 1 ≤ R) (hT1 : T1 a ⌈A * R⌉₊ M R C1) :
    ∑ y ∈ nbox (0 : Site d) ⌈A * R⌉₊, phiDir a M R y
      ≤ ((2 * A + 5) ^ d + C1) * (R : ℝ) ^ d := by
  set N := ⌈A * (R : ℝ)⌉₊
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hT1' : ∑ y ∈ nbox (0 : Site d) (N + 1), phiDir a M R y ^ (2 * d) ≤ C1 * (R : ℝ) ^ d :=
    hT1
  have hle : ∀ y, phiDir a M R y ≤ 1 + phiDir a M R y ^ (2 * d) := by
    intro y
    have h0 := wd_phiDir_nonneg a M R y
    rcases le_total (phiDir a M R y) 1 with h | h
    · have := pow_nonneg h0 (2 * d)
      linarith
    · have h2 : phiDir a M R y ^ 1 ≤ phiDir a M R y ^ (2 * d) :=
        pow_le_pow_right₀ h (by have := Nat.pos_of_ne_zero (NeZero.ne d); omega)
      rw [pow_one] at h2
      linarith
  have hcard : ((nbox (0 : Site d) (N + 1)).card : ℝ) ≤ (2 * A + 5) ^ d * (R : ℝ) ^ d := by
    rw [card_nbox_zero, ← mul_pow]
    push_cast
    have h2 : (N : ℝ) < A * R + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (2 * ((N : ℝ) + 1) + 1) ≤ (2 * A + 5) * R := by nlinarith
    exact pow_le_pow_left₀ (by positivity) h3 d
  calc ∑ y ∈ nbox (0 : Site d) N, phiDir a M R y
      ≤ ∑ y ∈ nbox (0 : Site d) (N + 1), phiDir a M R y :=
        Finset.sum_le_sum_of_subset_of_nonneg (wd_nbox_succ N)
          fun y _ _ => wd_phiDir_nonneg a M R y
    _ ≤ ∑ y ∈ nbox (0 : Site d) (N + 1), (1 + phiDir a M R y ^ (2 * d)) :=
        Finset.sum_le_sum fun y _ => hle y
    _ = (nbox (0 : Site d) (N + 1)).card
          + ∑ y ∈ nbox (0 : Site d) (N + 1), phiDir a M R y ^ (2 * d) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (2 * A + 5) ^ d * (R : ℝ) ^ d + C1 * (R : ℝ) ^ d := add_le_add hcard hT1'
    _ = ((2 * A + 5) ^ d + C1) * (R : ℝ) ^ d := by ring

/-- The claim for a test function of the dense family: the odometer is replaced by a step profile
up to `h R ^ 2` near the support; (T3) controls the step profile and (T4) the difference. -/
private lemma wd_dense_case [NeZero d] (m : Model d) (A M p C6 : ℝ) (hA : 0 < A) (hM : 1 ≤ M)
    (s : Seq m) (hs : s.Basic A M p) (D : Set (E d → ℝ)) (hT3 : T3cond s A M D)
    (hT4 : T4cond s A M C6) (U : E d → ℝ)
    (hU : TendstoLocallyUniformlyOn s.U U atTop (openCube d A))
    (hUc : ContinuousOn U (openCube d A)) (hUb : ∀ x ∈ openCube d A, U x ∈ Set.Icc 0 M)
    (hI : InterpProps) (hSA : StepApprox) (ψ : E d → ℝ) (hψD : ψ ∈ D) (hψ : IsTest A ψ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, |stepSum (m.arrow (s.ω k)) ⌈A * s.R k⌉₊ (s.R k) (s.t k).u ψ| ≤ ε := by
  obtain ⟨L0, hL0⟩ := hψ.1.lipschitzWith_of_hasCompactSupport hψ.2.1 (by simp)
  have hLpos : (0 : ℝ) < (L0 : ℝ) + 1 := by positivity
  set L : ℝ := (L0 : ℝ) + 1
  obtain ⟨δ0, hδ0, hδsub⟩ :=
    hψ.2.1.isCompact.exists_cthickening_subset_open (wd_isOpen_cube d A) hψ.2.2
  have hKc : IsCompact (Metric.cthickening δ0 (tsupport ψ)) := hψ.2.1.isCompact.cthickening
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hcpos : (0 : ℝ) < 2 * d * L * (|C6| + 1) := by
    have : (0 : ℝ) < |C6| + 1 := by positivity
    exact mul_pos (mul_pos (by positivity) hLpos) this
  set c : ℝ := 2 * d * L * (|C6| + 1) with hc
  obtain ⟨h, hh0, hh1⟩ := exists_rat_btwn (show (0 : ℝ) < (ε / (2 * c)) ^ 2 by positivity)
  have hh0' : (0 : ℚ) < h := by exact_mod_cast hh0
  have hsq : c * Real.sqrt h ≤ ε / 2 := by
    have h1 : Real.sqrt h < ε / (2 * c) := (Real.sqrt_lt' (by positivity)).2 hh1
    have h2 := mul_lt_mul_of_pos_left h1 hcpos
    have e : c * (ε / (2 * c)) = ε / 2 := by field_simp
    linarith
  obtain ⟨n, hn, lev, hlev, hev⟩ := hSA hI d m s A M hA hM hs.1 hs.2.1 U hU hUc hUb _ hKc
    hδsub h hh0'
  have h3 := hT3 n hn lev hlev ψ hψD (ε / 2) (by positivity)
  have h4 := hT4 n hn lev hlev h hh0'
  have hRδ : ∀ᶠ k in atTop, 1 / (s.R k : ℝ) ≤ δ0 := by
    filter_upwards [hs.1.eventually (eventually_ge_atTop ⌈1 / δ0⌉₊)] with k hk
    have hk' : 1 / δ0 ≤ (s.R k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    have hR0 : (0 : ℝ) < s.R k := Nat.cast_pos.2 (hs.2.1 k)
    rw [div_le_iff₀ hR0]
    rw [div_le_iff₀ hδ0] at hk'
    linarith
  filter_upwards [hev, h3, h4, hRδ] with k hk hk3 hk4 hkδ
  have hR1 : 1 ≤ s.R k := hs.2.1 k
  have hR0 : (0 : ℝ) < s.R k := Nat.cast_pos.2 hR1
  have hRd : (0 : ℝ) < (s.R k : ℝ) ^ d := pow_pos hR0 d
  set a := m.arrow (s.ω k)
  set R := s.R k
  set u := (s.t k).u
  set N := ⌈A * (R : ℝ)⌉₊
  set mm := stepLevel n lev R
  have hcap : ∀ y ∈ nbox (0 : Site d) N, (u y : ℝ) ≤ M * (R : ℝ) ^ 2 :=
    fun y hy => (hs.2.2.1 k).cap y (wd_nbox_succ N hy)
  have hterm : ∀ y ∈ nbox (0 : Site d) N, ∀ e : Fin d × Bool,
      |(disc a y e (u y) - disc a y e (mm y)) * (ψ (scaled R (nbr y e)) - ψ (scaled R y))|
        ≤ L * psiDir a M h R (mm y) y := by
    intro y hy e
    have hpsi := wd_psiDir_nonneg a M h R (mm y) y
    by_cases hz : ψ (scaled R (nbr y e)) - ψ (scaled R y) = 0
    · rw [hz, mul_zero, abs_zero]
      exact mul_nonneg hLpos.le hpsi
    · have hyK : scaled R y ∈ Metric.cthickening δ0 (tsupport ψ) := by
        by_cases h1 : scaled R y ∈ tsupport ψ
        · exact Metric.self_subset_cthickening _ h1
        · have h2 : scaled R (nbr y e) ∈ tsupport ψ := by
            by_contra h2
            exact hz (by rw [image_eq_zero_of_notMem_tsupport h1,
              image_eq_zero_of_notMem_tsupport h2, sub_zero])
          refine Metric.mem_cthickening_of_dist_le _ _ _ _ h2 ?_
          rw [dist_comm, wd_dist_scaled_nbr]
          exact hkδ
      have hb1 := wd_disc_sub_le_psi a M h hR1 y e (hcap y hy) (hk y hyK)
      have hb2 : |ψ (scaled R (nbr y e)) - ψ (scaled R y)| ≤ L / R := by
        have h' := hL0.dist_le_mul (scaled R (nbr y e)) (scaled R y)
        rw [Real.dist_eq, wd_dist_scaled_nbr, mul_one_div] at h'
        exact h'.trans (div_le_div_of_nonneg_right (by linarith) hR0.le)
      rw [abs_mul]
      calc |disc a y e (u y) - disc a y e (mm y)| * |ψ (scaled R (nbr y e)) - ψ (scaled R y)|
          ≤ (R * psiDir a M h R (mm y) y) * (L / R) :=
            mul_le_mul hb1 hb2 (abs_nonneg _) (mul_nonneg hR0.le hpsi)
        _ = L * psiDir a M h R (mm y) y := by field_simp
  have hsum := wd_sum_bound N R hR1 hterm
  have hT4k : ∑ y ∈ nbox (0 : Site d) N, psiDir a M h R (mm y) y
      ≤ C6 * Real.sqrt h * (R : ℝ) ^ d := hk4
  have hfin : 2 * d * (∑ y ∈ nbox (0 : Site d) N, L * psiDir a M h R (mm y) y) / (R : ℝ) ^ d
      ≤ ε / 2 := by
    rw [← Finset.mul_sum, div_le_iff₀ hRd]
    have hC : C6 * Real.sqrt h ≤ (|C6| + 1) * Real.sqrt h :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C6]) (Real.sqrt_nonneg _)
    have hS : ∑ y ∈ nbox (0 : Site d) N, psiDir a M h R (mm y) y
        ≤ (|C6| + 1) * Real.sqrt h * (R : ℝ) ^ d :=
      hT4k.trans (mul_le_mul_of_nonneg_right hC hRd.le)
    have h2dL : 0 ≤ 2 * (d : ℝ) * L := by positivity
    calc 2 * (d : ℝ) * (L * ∑ y ∈ nbox (0 : Site d) N, psiDir a M h R (mm y) y)
        = 2 * d * L * ∑ y ∈ nbox (0 : Site d) N, psiDir a M h R (mm y) y := by ring
      _ ≤ 2 * d * L * ((|C6| + 1) * Real.sqrt h * (R : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left hS h2dL
      _ = c * Real.sqrt h * (R : ℝ) ^ d := by rw [hc]; ring
      _ ≤ ε / 2 * (R : ℝ) ^ d := mul_le_mul_of_nonneg_right hsq hRd.le
  rw [wd_stepSum_lev a N R u mm ψ]
  calc _ ≤ |stepSum a N R mm ψ| + |(∑ y ∈ nbox (0 : Site d) N, ∑ e : Fin d × Bool,
        (disc a y e (u y) - disc a y e (mm y)) * (ψ (scaled R (nbr y e)) - ψ (scaled R y))) /
          (R : ℝ) ^ d| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hk3 (hsum.trans hfin)
    _ = ε := add_halves ε

/-- The direction noise read at the odometer vanishes weakly, for every test function. -/
theorem WeakDir_holds : WeakDir := by
  intro hI hSA d _ _ m A M p C6 hA hM s hs D hDt hDd hT3 hT4 U hU hUc hUb φ hφ
  obtain ⟨C1, hT1⟩ := hs.2.2.2.1
  set C' : ℝ := (2 * A + 5) ^ d + C1
  have hBpos : (0 : ℝ) < |C'| + 1 := by positivity
  set B : ℝ := |C'| + 1
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hηpos : (0 : ℝ) < ε / (4 * d * B) := div_pos hε (by positivity)
  set η : ℝ := ε / (4 * d * B) with hη
  obtain ⟨K, -, -, hK⟩ := hDd φ hφ
  obtain ⟨ψ, hψD, -, -, hψ⟩ := hK η hηpos
  have hψt := hDt ψ hψD
  have hφd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hψd : Differentiable ℝ ψ := hψt.1.differentiable (by simp)
  have hbd : ∀ z, ‖fderiv ℝ (fun z => φ z - ψ z) z‖ ≤ η := by
    intro z
    have e : (fun z => φ z - ψ z) = φ - ψ := rfl
    rw [e, fderiv_sub (hφd z) (hψd z)]
    exact (hψ z).2
  have hχ : ∀ x x' : E d, |(φ x - ψ x) - (φ x' - ψ x')| ≤ η * dist x x' := by
    intro x x'
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := fun z => φ z - ψ z)
      (fun z _ => (hφd z).sub (hψd z)) (fun z _ => hbd z) (Set.mem_univ x') (Set.mem_univ x)
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    exact h
  have hev := wd_dense_case m A M p C6 hA hM s hs D hT3 hT4 U hU hUc hUb hI hSA ψ hψD hψt
    (ε / 2) (by positivity)
  filter_upwards [hev, hT1] with k hk hk1
  have hR1 := hs.2.1 k
  have hR0 : (0 : ℝ) < s.R k := Nat.cast_pos.2 hR1
  have hRd : (0 : ℝ) < (s.R k : ℝ) ^ d := pow_pos hR0 d
  set a := m.arrow (s.ω k)
  set R := s.R k
  set u := (s.t k).u
  set N := ⌈A * (R : ℝ)⌉₊
  have hcap : ∀ y ∈ nbox (0 : Site d) N, (u y : ℝ) ≤ M * (R : ℝ) ^ 2 :=
    fun y hy => (hs.2.2.1 k).cap y (wd_nbox_succ N hy)
  have hterm : ∀ y ∈ nbox (0 : Site d) N, ∀ e : Fin d × Bool,
      |disc a y e (u y) * ((φ (scaled R (nbr y e)) - ψ (scaled R (nbr y e)))
        - (φ (scaled R y) - ψ (scaled R y)))| ≤ η * phiDir a M R y := by
    intro y hy e
    rw [abs_mul]
    have h1 := wd_disc_le_phi a M hR1 y e (hcap y hy)
    have h2 := hχ (scaled R (nbr y e)) (scaled R y)
    rw [wd_dist_scaled_nbr] at h2
    calc _ ≤ ((R : ℝ) * phiDir a M R y) * (η * (1 / (R : ℝ))) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hR0.le (wd_phiDir_nonneg _ _ _ _))
      _ = η * phiDir a M R y := by field_simp
  have hsum := wd_sum_bound N R hR1 hterm
  have hphi : ∑ y ∈ nbox (0 : Site d) N, phiDir a M R y ≤ C' * (R : ℝ) ^ d :=
    wd_sum_phi a M A C1 hA hR1 hk1
  have hfin : 2 * d * (∑ y ∈ nbox (0 : Site d) N, η * phiDir a M R y) / (R : ℝ) ^ d
      < ε / 2 := by
    rw [← Finset.mul_sum, div_lt_iff₀ hRd]
    have h2 : 2 * (d : ℝ) * η * B = ε / 2 := by
      rw [hη]
      field_simp
      ring
    have hCB : C' < B := by linarith [le_abs_self C']
    calc 2 * (d : ℝ) * (η * ∑ y ∈ nbox (0 : Site d) N, phiDir a M R y)
        = 2 * d * η * ∑ y ∈ nbox (0 : Site d) N, phiDir a M R y := by ring
      _ ≤ 2 * d * η * (C' * (R : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left hphi (by positivity)
      _ < 2 * d * η * (B * (R : ℝ) ^ d) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hCB hRd) (by positivity)
      _ = ε / 2 * (R : ℝ) ^ d := by rw [← h2]; ring
  rw [Real.dist_eq, sub_zero, wd_stepSum_fun a N R u φ ψ]
  calc _ ≤ |stepSum a N R u ψ| + |stepSum a N R u (fun x => φ x - ψ x)| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hk (hsum.trans_lt hfin)
    _ = ε := add_halves ε

end ArwPoint
