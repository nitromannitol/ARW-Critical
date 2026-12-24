-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Lemma limits (i) and (ii) (l. 1110-1162).

-/
import DirectedSandpile.Defs
import DirectedSandpile.FbarDefs
import DirectedSandpile.Proofs.Shared.OdometerLimit
import DirectedSandpile.Proofs.Phi_continuousOn
import DirectedSandpile.Proofs.FinalBounds
import DirectedSandpile.Proofs.compactness

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- The point of `ℝ × ℝ^d` which corresponds to the lattice point `z` at scale `R`. -/
noncomputable def limits_viscosity_hat (R : ℝ) (z : Pt d) : ℝ × Rd d :=
  ((z.1 : ℝ) / R ^ 2, WithLp.toLp 2 fun i => (z.2 i : ℝ) / R)

/-- `P = |x|²/2 - t` on `ℝ × ℝ^d`. -/
noncomputable def limits_viscosity_P (z : ℝ × Rd d) : ℝ := (∑ i, z.2 i ^ 2) / 2 - z.1

theorem limits_viscosity_latticePt_hat (n : ℕ) (hR : Rn d n ≠ 0) (z : Pt d) :
    latticePt d n (limits_viscosity_hat (Rn d n) z) = z := by
  have h1 : Rn d n ^ 2 * ((z.1 : ℝ) / Rn d n ^ 2) = z.1 := by field_simp
  have h2 : ∀ i, Rn d n * ((z.2 i : ℝ) / Rn d n) = z.2 i := fun i => by field_simp
  refine Prod.ext ?_ (funext fun i => ?_)
  · change ⌊Rn d n ^ 2 * ((z.1 : ℝ) / Rn d n ^ 2)⌋ = z.1
    rw [h1, Int.floor_intCast]
  · change ⌊Rn d n * ((z.2 i : ℝ) / Rn d n)⌋ = z.2 i
    rw [h2, Int.floor_intCast]

theorem limits_viscosity_inner (x y : Rd d) : inner ℝ x y = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- eq. un-form (l. 1138): `R²(f/R² - ψ(ẑ) + s P(ẑ - z0))` is `f - Q + sP` plus an affine
function of the space variable. -/
theorem limits_viscosity_form (R : ℝ) (hR : R ≠ 0) (v0 : ℝ) (z0 : ℝ × Rd d) (q : Rd d)
    (M : SymMat d) (h s : ℝ) :
    ∃ (q' : Rd d) (c' : ℝ), ∀ (f : Pt d → ℤ) (z : Pt d), uf f M h s q' c' z
      = (f z : ℝ) - R ^ 2 * psi v0 z0 q M h (limits_viscosity_hat R z)
        + R ^ 2 * (s * limits_viscosity_P (limits_viscosity_hat R z - z0)) := by
  set b : Fin d → ℝ := fun i => z0.2 i with hb
  refine ⟨WithLp.toLp 2 fun i => R * ((∑ j, M.1 i j * b j) - q i - s * b i),
    -(R ^ 2 * v0) + R ^ 2 * (∑ i, q i * b i) - R ^ 2 / 2 * (∑ i, ∑ j, b i * M.1 i j * b j)
      + R ^ 2 * h * z0.1 + s * R ^ 2 * (∑ i, b i ^ 2) / 2 + s * R ^ 2 * z0.1, fun f z => ?_⟩
  set a : Fin d → ℝ := fun i => (z.2 i : ℝ) with ha
  set L : ℝ := ∑ i, ∑ j, a i * M.1 i j * b j with hL
  have hsym : ∑ i, ∑ j, b i * M.1 i j * a j = L := by
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [M.2.apply]
    ring
  have hquad : R ^ 2 * ∑ i, ∑ j, (a i / R - b i) * M.1 i j * (a j / R - b j)
      = (∑ i, ∑ j, a i * M.1 i j * a j) - 2 * R * L
        + R ^ 2 * ∑ i, ∑ j, b i * M.1 i j * b j := by
    have e : ∀ i j, R ^ 2 * ((a i / R - b i) * M.1 i j * (a j / R - b j))
        = a i * M.1 i j * a j - R * (a i * M.1 i j * b j) - R * (b i * M.1 i j * a j)
          + R ^ 2 * (b i * M.1 i j * b j) := fun i j => by
      field_simp
      ring
    simp only [Finset.mul_sum]
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum]
    rw [hsym, ← hL]
    ring
  have hlin : R ^ 2 * ∑ i, q i * (a i / R - b i)
      = R * (∑ i, q i * a i) - R ^ 2 * ∑ i, q i * b i := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have hsq : R ^ 2 * ∑ i, (a i / R - b i) ^ 2
      = (∑ i, a i ^ 2) - 2 * R * (∑ i, a i * b i) + R ^ 2 * ∑ i, b i ^ 2 := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
    ring
  have hq' : ∑ i, (R * ((∑ j, M.1 i j * b j) - q i - s * b i)) * a i
      = R * L - R * (∑ i, q i * a i) - R * s * ∑ i, a i * b i := by
    have e : L = ∑ i, (∑ j, M.1 i j * b j) * a i := by
      rw [hL]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have ht : R ^ 2 * ((z.1 : ℝ) / R ^ 2) = z.1 := by field_simp
  have hi1 : inner ℝ (WithLp.toLp 2 fun i => R * ((∑ j, M.1 i j * b j) - q i - s * b i))
      (toRd z.2) = ∑ i, (R * ((∑ j, M.1 i j * b j) - q i - s * b i)) * a i := by
    rw [limits_viscosity_inner]
    rfl
  have hi2 : inner ℝ q ((limits_viscosity_hat R z).2 - z0.2) = ∑ i, q i * (a i / R - b i) := by
    rw [limits_viscosity_inner]
    rfl
  have hQ : ∑ i, ∑ j, ((limits_viscosity_hat R z).2 - z0.2) i * M.1 i j
        * ((limits_viscosity_hat R z).2 - z0.2) j
      = ∑ i, ∑ j, (a i / R - b i) * M.1 i j * (a j / R - b j) := rfl
  have hS : limits_viscosity_P (limits_viscosity_hat R z - z0)
      = (∑ i, (a i / R - b i) ^ 2) / 2 - ((z.1 : ℝ) / R ^ 2 - z0.1) := rfl
  have h1 : (limits_viscosity_hat R z).1 = (z.1 : ℝ) / R ^ 2 := rfl
  have hqQ : quadQ M h z = (1 / 2) * (∑ i, ∑ j, a i * M.1 i j * a j) + h * (z.1 : ℝ) := rfl
  have hqP : quadP z = (1 / 2) * (∑ i, a i ^ 2) - (z.1 : ℝ) := rfl
  unfold uf psi
  rw [hi1, hi2, hQ, hS, h1, hqQ, hqP, hq']
  linear_combination (1 / 2 : ℝ) * hquad + hlin - (s / 2) * hsq + (h + s) * ht

/-- The box of Step 1 (l. 1127). -/
def limits_viscosity_box (z0 : ℝ × Rd d) (r : ℝ) (hr : 0 < r) : Box d where
  t0 := z0.1 - r ^ 2
  t1 := z0.1
  lo i := z0.2 i - r
  hi i := z0.2 i + r
  t_lt := by nlinarith
  lt i := by linarith

/-- The points of the set `K` of l. 1127 which are not after `z0`. -/
def limits_viscosity_Near (z0 : ℝ × Rd d) (r : ℝ) (z : ℝ × Rd d) : Prop :=
  z.1 ≤ z0.1 ∧ z0.1 - 2 * r ^ 2 ≤ z.1 ∧ ∀ i, |z.2 i - z0.2 i| ≤ 2 * r

theorem limits_viscosity_mem_box (z0 : ℝ × Rd d) (r : ℝ) (hr : 0 < r) (R : ℝ) (hR : 0 < R)
    (z : Pt d) : z ∈ (limits_viscosity_box z0 r hr).lattice R ↔
      (z0.1 - r ^ 2 < (limits_viscosity_hat R z).1 ∧ (limits_viscosity_hat R z).1 ≤ z0.1) ∧
        ∀ i, z0.2 i - r < (limits_viscosity_hat R z).2 i ∧
          (limits_viscosity_hat R z).2 i ≤ z0.2 i + r := by
  have hR2 : (0 : ℝ) < R ^ 2 := by positivity
  have h1 : (limits_viscosity_hat R z).1 = (z.1 : ℝ) / R ^ 2 := rfl
  have h2 : ∀ i, (limits_viscosity_hat R z).2 i = (z.2 i : ℝ) / R := fun i => rfl
  simp only [Box.lattice, limits_viscosity_box, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_Ioc, Int.floor_lt, Int.le_floor, h1, h2, lt_div_iff₀ hR2, div_le_iff₀ hR2,
    lt_div_iff₀ hR, div_le_iff₀ hR, mul_comm]

/-- A point of the closure of the lattice box lies in `K`, and a point of its parabolic boundary
has `P(ẑ - z0) ≥ r²/2` (eq. un-boundary, l. 1143). -/
theorem limits_viscosity_clos (z0 : ℝ × Rd d) (r : ℝ) (hr : 0 < r) (R : ℝ) (hR : 0 < R)
    (hRr : R⁻¹ ≤ r) (z : Pt d) (hz : z ∈ clos ((limits_viscosity_box z0 r hr).lattice R)) :
    limits_viscosity_Near z0 r (limits_viscosity_hat R z) ∧
      (z ∉ (limits_viscosity_box z0 r hr).lattice R →
        r ^ 2 / 2 ≤ limits_viscosity_P (limits_viscosity_hat R z - z0)) := by
  have h2 : ∀ (y : Pt d) i, (limits_viscosity_hat R y).2 i = (y.2 i : ℝ) / R := fun _ _ => rfl
  have h1 : ∀ y : Pt d, (limits_viscosity_hat R y).1 = (y.1 : ℝ) / R ^ 2 := fun _ => rfl
  have hRr2 : (R ^ 2)⁻¹ ≤ r ^ 2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.2 hR.le) hRr 2
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  have hRi2 : 0 < (R ^ 2)⁻¹ := by positivity
  rcases Finset.mem_union.1 hz with hz | hz
  · have h := (limits_viscosity_mem_box z0 r hr R hR z).1 hz
    refine ⟨⟨h.1.2, by nlinarith [h.1.1], fun i => ?_⟩, fun hn => absurd hz hn⟩
    rw [abs_le]
    constructor <;> linarith [(h.2 i).1, (h.2 i).2]
  · obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.1 hz
    have h := (limits_viscosity_mem_box z0 r hr R hR y).1 hy
    have hp : z.1 = y.1 - 1 ∧ ∀ i, |(z.2 i : ℝ) - y.2 i| ≤ 1 := by
      have hu : ∀ j i : Fin d, |((unit j : Site d) i : ℝ)| ≤ 1 := by
        intro j i
        unfold LatticeProb.unit
        rw [Pi.single_apply]
        split <;> simp
      simp only [parents, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hzy
      rcases hzy with rfl | ⟨j, rfl | rfl⟩
      · exact ⟨rfl, fun i => by simp⟩
      · exact ⟨rfl, fun i => by simpa using hu j i⟩
      · exact ⟨rfl, fun i => by simpa using hu j i⟩
    have ht : (limits_viscosity_hat R z).1 = (limits_viscosity_hat R y).1 - (R ^ 2)⁻¹ := by
      rw [h1, h1, hp.1]
      push_cast
      ring
    have hx : ∀ i, |(limits_viscosity_hat R z).2 i - (limits_viscosity_hat R y).2 i| ≤ R⁻¹ := by
      intro i
      rw [h2, h2, ← sub_div, abs_div, abs_of_pos hR, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (hp.2 i) hR.le
    have hlt : (limits_viscosity_hat R z).1 < z0.1 := by linarith [h.1.2]
    refine ⟨⟨hlt.le, by nlinarith [h.1.1], fun i => ?_⟩, fun hn => ?_⟩
    · have := abs_le.1 (hx i)
      rw [abs_le]
      constructor <;> linarith [(h.2 i).1, (h.2 i).2]
    · have hsum : 0 ≤ ∑ i, ((limits_viscosity_hat R z).2 i - z0.2 i) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have hP : limits_viscosity_P (limits_viscosity_hat R z - z0)
          = (∑ i, ((limits_viscosity_hat R z).2 i - z0.2 i) ^ 2) / 2
            - ((limits_viscosity_hat R z).1 - z0.1) := rfl
      rw [hP]
      rw [limits_viscosity_mem_box z0 r hr R hR] at hn
      rcases not_and_or.1 hn with hn | hn
      · rcases not_and_or.1 hn with hn | hn
        · push Not at hn
          nlinarith
        · exact absurd hlt.le hn
      · obtain ⟨i, hi⟩ := not_forall.1 hn
        have hsq : r ^ 2 ≤ ((limits_viscosity_hat R z).2 i - z0.2 i) ^ 2 := by
          rcases not_and_or.1 hi with hi | hi
          · push Not at hi
            nlinarith
          · push Not at hi
            nlinarith
        have := hsq.trans (Finset.single_le_sum
          (f := fun i => ((limits_viscosity_hat R z).2 i - z0.2 i) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ i))
        linarith

/-- The distance and `ρ` in `K`. -/
theorem limits_viscosity_near_bounds (hd : 1 ≤ d) (z0 z : ℝ × Rd d) (r : ℝ) (hr : 0 < r)
    (hr1 : r ≤ 1) (hz : limits_viscosity_Near z0 r z) :
    dist z z0 ≤ (2 * d + 2) * r ∧ rho z0 z ≤ (4 * d + 2) * r ^ 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : |z.1 - z0.1| ≤ 2 * r ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [hz.1, hz.2.1]
  have hsq : ‖z.2 - z0.2‖ ^ 2 ≤ 4 * d * r ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine (Finset.sum_le_card_nsmul Finset.univ _ (4 * r ^ 2) fun i _ => ?_).trans (le_of_eq ?_)
    · have h := abs_le.1 (hz.2.2 i)
      change (z.2 i - z0.2 i) ^ 2 ≤ 4 * r ^ 2
      nlinarith
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  have hx : ‖z.2 - z0.2‖ ≤ 2 * d * r := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (hsq.trans ?_)
    have h := mul_le_mul_of_nonneg_right hd1 (show (0 : ℝ) ≤ 4 * d * r ^ 2 by positivity)
    rw [one_mul] at h
    exact h.trans (le_of_eq (by ring))
  refine ⟨?_, ?_⟩
  · rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
    have hdr : 0 ≤ (d : ℝ) * r := by positivity
    refine max_le (ht.trans ?_) (hx.trans ?_)
    · nlinarith
    · nlinarith
  · unfold rho
    nlinarith

/-- The centre `⌊R² t0⌋, ⌊R x0⌋` lies in the box and tends to `z0` (l. 1149). -/
theorem limits_viscosity_centre (z0 : ℝ × Rd d) (r : ℝ) (hr : 0 < r) (n : ℕ) (hR : 0 < Rn d n)
    (hRr : (Rn d n)⁻¹ < r) (_hRr1 : r ≤ 1) :
    latticePt d n z0 ∈ (limits_viscosity_box z0 r hr).lattice (Rn d n) ∧
      |(limits_viscosity_hat (Rn d n) (latticePt d n z0)).1 - z0.1| ≤ (Rn d n)⁻¹ ^ 2 ∧
      ∀ i, |(limits_viscosity_hat (Rn d n) (latticePt d n z0)).2 i - z0.2 i| ≤ (Rn d n)⁻¹ := by
  set R := Rn d n with hRdef
  have key : ∀ (c a : ℝ), 0 < c → a - c⁻¹ < (⌊c * a⌋ : ℝ) / c ∧ (⌊c * a⌋ : ℝ) / c ≤ a := by
    intro c a hc
    have h1 := Int.floor_le (c * a)
    have h2 := Int.sub_one_lt_floor (c * a)
    constructor
    · rw [lt_div_iff₀ hc, sub_mul, inv_mul_cancel₀ hc.ne']
      linarith
    · rw [div_le_iff₀ hc]
      linarith
  have ht := key (R ^ 2) z0.1 (by positivity)
  have hx := fun i => key R (z0.2 i) hR
  have h1 : (limits_viscosity_hat R (latticePt d n z0)).1
      = (⌊R ^ 2 * z0.1⌋ : ℝ) / R ^ 2 := rfl
  have h2 : ∀ i, (limits_viscosity_hat R (latticePt d n z0)).2 i = (⌊R * z0.2 i⌋ : ℝ) / R :=
    fun _ => rfl
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  have hR2 : (R ^ 2)⁻¹ = R⁻¹ ^ 2 := (inv_pow _ _).symm
  have hsq : R⁻¹ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hRr hRi.le two_ne_zero
  rw [hR2] at ht
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [limits_viscosity_mem_box z0 r hr R hR]
    refine ⟨?_, fun i => ?_⟩
    · rw [h1]
      exact ⟨by linarith [ht.1], ht.2⟩
    · rw [h2]
      exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  · rw [h1, abs_le]
    constructor <;> linarith [ht.1, ht.2, sq_nonneg R⁻¹]
  · rw [h2, abs_le]
    constructor <;> linarith [(hx i).1, (hx i).2]

theorem limits_viscosity (hd : 1 ≤ d) (P : Measure (Config d)) (ηmin ηmax : ℤ) (η : Config d)
    (hη : Bdd ηmin ηmax η) (hmax : ηmax ≤ 2 * (d : ℤ)) (hO : OneEvent P η)
    (hS : interior (SigmaBar P) = {p : SymMat d × ℝ | Fbar P p.1 p.2 < 0})
    (w : ℝ × Rd d → ℝ) (hw : IsLimit η w) (z0 : ℝ × Rd d) (hz0 : z0 ∈ Half d) (q : Rd d)
    (M : SymMat d) (h : ℝ) :
    (TouchBelow (fun z => w z + Phi z) z0 q M h → (M, h) ∈ SigmaBar P) ∧
      (0 < w z0 + Phi z0 → TouchAbove (fun z => w z + Phi z) z0 q M h →
        (M, h) ∉ interior (SigmaBar P)) := by
  have hwc := (limit_props hd η ηmin ηmax hη hmax w hw).1
  have hvc : ContinuousOn (fun z => w z + Phi z) (Dom d) := hwc.add (Phi_continuousOn hd)
  obtain ⟨m, hm, hconv⟩ := hw
  set v : ℝ × Rd d → ℝ := fun z => w z + Phi z with hv
  have ht0 : 0 < z0.1 := hz0
  have hRtop : Tendsto (fun k => Rn d (m k)) atTop atTop :=
    (odometerLimit_Rn_tendsto d).comp hm.tendsto_atTop
  have hdom : z0 ∈ Dom d := ⟨ht0.le, fun hc => by rw [hc] at ht0; exact lt_irrefl _ ht0⟩
  -- the common preparation: for a small box, the estimates which hold for all large `k`
  have prep : ∀ (r : ℝ) (hr : 0 < r), r ≤ 1 → r ≤ z0.1 / 3 → ∀ (s ε : ℝ), 0 < ε →
      ∀ (q' : ℕ → Rd d) (c' : ℕ → ℝ), (∀ᶠ k in atTop, ∀ (f : Pt d → ℤ) (z : Pt d),
        uf f M h s (q' k) (c' k) z = (f z : ℝ)
          - Rn d (m k) ^ 2 * psi (v z0) z0 q M h (limits_viscosity_hat (Rn d (m k)) z)
          + Rn d (m k) ^ 2 * (s * limits_viscosity_P
              (limits_viscosity_hat (Rn d (m k)) z - z0))) →
      ∀ᶠ k in atTop, 0 < Rn d (m k) ∧ (Rn d (m k))⁻¹ < r ∧
        (∀ y : Pt d, limits_viscosity_Near z0 r (limits_viscosity_hat (Rn d (m k)) y) →
          |(odo η (m k) y : ℝ) / Rn d (m k) ^ 2 - v (limits_viscosity_hat (Rn d (m k)) y)| ≤ ε) ∧
        |uf (odo η (m k)) M h s (q' k) (c' k) (latticePt d (m k) z0) / Rn d (m k) ^ 2| < ε := by
    intro r hr hr1 hrt s ε hε q' c' hform
    have hr2 : r ^ 2 ≤ r := by nlinarith
    set K : Set (ℝ × Rd d) := Metric.closedBall z0 ((2 * d + 2) * r) ∩
      {z | z0.1 - 2 * r ^ 2 ≤ z.1} with hK
    have hKc : IsCompact K :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_fst)
    have hKD : K ⊆ Dom d := by
      intro z hz
      have h1 : 0 < z.1 := by
        have : z0.1 - 2 * r ^ 2 ≤ z.1 := hz.2
        linarith
      exact ⟨h1.le, fun hc => by rw [hc] at h1; exact lt_irrefl _ h1⟩
    have hU := Metric.tendstoUniformlyOn_iff.1
      (odometerLimit hd η m hm w hconv K hKD hKc) ε hε
    have hpt : Tendsto (fun k => (odo η (m k) (latticePt d (m k) z0) : ℝ) / Rn d (m k) ^ 2) atTop
        (𝓝 (v z0)) :=
      (odometerLimit hd η m hm w hconv {z0} (Set.singleton_subset_iff.2 hdom)
        isCompact_singleton).tendsto_at (Set.mem_singleton z0)
    have hinv : Tendsto (fun k => (Rn d (m k))⁻¹) atTop (𝓝 0) := hRtop.inv_tendsto_atTop
    have hhat : Tendsto (fun k => limits_viscosity_hat (Rn d (m k)) (latticePt d (m k) z0)) atTop
        (𝓝 z0) := by
      have hev : ∀ᶠ k in atTop, 0 < Rn d (m k) ∧ (Rn d (m k))⁻¹ < r :=
        (hRtop.eventually_gt_atTop 0).and (hinv.eventually_lt_const hr)
      have h1 : Tendsto (fun k => (limits_viscosity_hat (Rn d (m k))
          (latticePt d (m k) z0)).1) atTop (𝓝 z0.1) := by
        refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun k =>
          norm_nonneg _) (g := fun k => (Rn d (m k))⁻¹ ^ 2) ?_ (by simpa using hinv.pow 2))
        filter_upwards [hev] with k hk
        exact (limits_viscosity_centre z0 r hr (m k) hk.1 hk.2 hr1).2.1
      have h2 : ∀ i, Tendsto (fun k => (limits_viscosity_hat (Rn d (m k))
          (latticePt d (m k) z0)).2 i) atTop (𝓝 (z0.2 i)) := by
        intro i
        refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun k =>
          norm_nonneg _) (g := fun k => (Rn d (m k))⁻¹) ?_ hinv)
        filter_upwards [hev] with k hk
        exact (limits_viscosity_centre z0 r hr (m k) hk.1 hk.2 hr1).2.2 i
      refine h1.prodMk_nhds ?_
      have := ((PiLp.continuous_toLp 2 fun _ : Fin d => ℝ).tendsto _).comp
        (tendsto_pi_nhds.2 h2)
      exact this
    have hpsi : Continuous (fun z => psi (v z0) z0 q M h z) := by
      unfold psi
      fun_prop
    have hPc : Continuous (fun z : ℝ × Rd d => limits_viscosity_P (z - z0)) := by
      unfold limits_viscosity_P
      fun_prop
    have hcent : Tendsto (fun k => (odo η (m k) (latticePt d (m k) z0) : ℝ) / Rn d (m k) ^ 2
        - psi (v z0) z0 q M h (limits_viscosity_hat (Rn d (m k)) (latticePt d (m k) z0))
        + s * limits_viscosity_P
          (limits_viscosity_hat (Rn d (m k)) (latticePt d (m k) z0) - z0)) atTop (𝓝 0) := by
      have h1 := (hpsi.tendsto z0).comp hhat
      have h2 := (hPc.tendsto z0).comp hhat
      have e1 : psi (v z0) z0 q M h z0 = v z0 := by simp [psi]
      have e2 : limits_viscosity_P (z0 - z0) = 0 := by simp [limits_viscosity_P]
      rw [e1] at h1
      rw [e2] at h2
      simpa using (hpt.sub h1).add (h2.const_mul s)
    filter_upwards [hRtop.eventually_gt_atTop 0, hinv.eventually_lt_const hr,
      hm.tendsto_atTop.eventually (Eventually.of_forall fun n => trivial),
      hU, Metric.tendsto_nhds.1 hcent ε hε, hform] with k hR hRr _ hu hc hf
    refine ⟨hR, hRr, fun y hy => ?_, ?_⟩
    · have hmem : limits_viscosity_hat (Rn d (m k)) y ∈ K :=
        ⟨Metric.mem_closedBall.2 (limits_viscosity_near_bounds hd z0 _ r hr hr1 hy).1, hy.2.1⟩
      have := hu _ hmem
      rw [dist_comm, Real.dist_eq, limits_viscosity_latticePt_hat (m k) hR.ne'] at this
      exact this.le
    · rw [Real.dist_eq, sub_zero] at hc
      have e : uf (odo η (m k)) M h s (q' k) (c' k) (latticePt d (m k) z0) / Rn d (m k) ^ 2
          = (odo η (m k) (latticePt d (m k) z0) : ℝ) / Rn d (m k) ^ 2
            - psi (v z0) z0 q M h (limits_viscosity_hat (Rn d (m k)) (latticePt d (m k) z0))
            + s * limits_viscosity_P
              (limits_viscosity_hat (Rn d (m k)) (latticePt d (m k) z0) - z0) := by
        rw [hf]
        field_simp
      rwa [e]
  -- the affine parts
  have forms : ∀ s : ℝ, ∃ (q' : ℕ → Rd d) (c' : ℕ → ℝ), ∀ᶠ k in atTop,
      ∀ (f : Pt d → ℤ) (z : Pt d), uf f M h s (q' k) (c' k) z = (f z : ℝ)
        - Rn d (m k) ^ 2 * psi (v z0) z0 q M h (limits_viscosity_hat (Rn d (m k)) z)
        + Rn d (m k) ^ 2 * (s * limits_viscosity_P
            (limits_viscosity_hat (Rn d (m k)) z - z0)) := by
    intro s
    have : ∀ k, ∃ (q' : Rd d) (c' : ℝ), Rn d (m k) ≠ 0 → ∀ (f : Pt d → ℤ) (z : Pt d),
        uf f M h s q' c' z = (f z : ℝ)
          - Rn d (m k) ^ 2 * psi (v z0) z0 q M h (limits_viscosity_hat (Rn d (m k)) z)
          + Rn d (m k) ^ 2 * (s * limits_viscosity_P
              (limits_viscosity_hat (Rn d (m k)) z - z0)) := by
      intro k
      by_cases hR : Rn d (m k) = 0
      · exact ⟨0, 0, fun h' => absurd hR h'⟩
      · obtain ⟨q', c', h'⟩ := limits_viscosity_form (Rn d (m k)) hR (v z0) z0 q M h s
        exact ⟨q', c', fun _ => h'⟩
    choose q' c' hqc using this
    refine ⟨q', c', ?_⟩
    filter_upwards [hRtop.eventually_gt_atTop 0] with k hk
    exact hqc k hk.ne'
  constructor
  · -- Step 2
    intro htouch
    by_contra hnot
    have hF : 0 < Fbar P M h := not_le.1 hnot
    set s : ℝ := Fbar P M h / 2 with hs
    have hs0 : 0 < s := by positivity
    have hsF : s < Fbar P M h := by rw [hs]; linarith
    obtain ⟨δ, hδ, hδv⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (htouch (s / (8 * (4 * d + 2))) (by positivity)))
    set r : ℝ := min 1 (min (δ / (2 * d + 3)) (z0.1 / 3)) with hrdef
    have hr : 0 < r := lt_min one_pos (lt_min (by positivity) (by positivity))
    have hr1 : r ≤ 1 := min_le_left _ _
    have hrδ : r * (2 * d + 3) ≤ δ :=
      (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
    have hrt : r ≤ z0.1 / 3 := (min_le_right _ _).trans (min_le_right _ _)
    have hε : 0 < s * r ^ 2 / 8 := by positivity
    obtain ⟨q', c', hform⟩ := forms s
    have hflat := hRtop.eventually
      (hO.lower M h s hsF (limits_viscosity_box z0 r hr) (s * r ^ 2 / 8) hε)
    obtain ⟨k, ⟨hR, hRr, hu, hc⟩, hfl, hf⟩ :=
      ((prep r hr hr1 hrt s _ hε q' c' hform).and (hflat.and hform)).exists
    set R := Rn d (m k) with hRdef
    set A := (limits_viscosity_box z0 r hr).lattice R with hA
    have hsup : Supersol A η (odo η (m k)) := by
      intro y hy
      have hy0 : 0 ≤ y.1 := by
        have h1 := ((limits_viscosity_mem_box z0 r hr R hR y).1 hy).1.1
        have h2 : 0 < (limits_viscosity_hat R y).1 := by nlinarith
        have h3 : (0 : ℝ) < (y.1 : ℝ) / R ^ 2 := h2
        have h4 := (div_pos_iff_of_pos_right (show (0 : ℝ) < R ^ 2 by positivity)).1 h3
        exact_mod_cast h4.le
      have h1 := (final_bounds η (m k) y hy0).1
      have h2 : 0 ≤ chips (m k) y := by
        unfold chips
        split <;> positivity
      unfold final at h1
      omega
    have hmem := (limits_viscosity_centre z0 r hr (m k) hR hRr hr1).1
    obtain ⟨z', hz', hle⟩ := hfl _ hsup (q' k) (c' k) (latticePt d (m k) z0)
      (Finset.mem_union_left _ hmem)
    obtain ⟨hz'c, hz'n⟩ := Finset.mem_sdiff.1 hz'
    obtain ⟨hnear, hP⟩ := limits_viscosity_clos z0 r hr R hR hRr.le z' hz'c
    have hP' := hP hz'n
    have hb := limits_viscosity_near_bounds hd z0 _ r hr hr1 hnear
    have hbelow : psi (v z0) z0 q M h (limits_viscosity_hat R z')
        - s / (8 * (4 * d + 2)) * rho z0 (limits_viscosity_hat R z')
        ≤ v (limits_viscosity_hat R z') := by
      refine hδv ?_ hnear.1
      refine hb.1.trans_lt (lt_of_lt_of_le ?_ hrδ)
      nlinarith
    have hrho : s / (8 * (4 * d + 2)) * rho z0 (limits_viscosity_hat R z') ≤ s * r ^ 2 / 8 := by
      refine (mul_le_mul_of_nonneg_left hb.2 (by positivity)).trans (le_of_eq ?_)
      field_simp
    have hun := (abs_le.1 (hu z' hnear)).1
    have hR2 : 0 < R ^ 2 := by positivity
    have hlow : s * r ^ 2 / 4 ≤ uf (odo η (m k)) M h s (q' k) (c' k) z' / R ^ 2 := by
      have e : uf (odo η (m k)) M h s (q' k) (c' k) z' / R ^ 2
          = (odo η (m k) z' : ℝ) / R ^ 2 - psi (v z0) z0 q M h (limits_viscosity_hat R z')
            + s * limits_viscosity_P (limits_viscosity_hat R z' - z0) := by
        rw [hf]
        field_simp
      have h1 := mul_le_mul_of_nonneg_left hP' hs0.le
      rw [e]
      linarith
    have h1 := div_le_div_of_nonneg_right hle hR2.le
    rw [sub_div, mul_div_assoc, div_self hR2.ne', mul_one] at h1
    have h2 := (abs_lt.1 hc).2
    linarith
  · -- Step 3
    intro hpos htouch hint
    rw [hS] at hint
    have hF : Fbar P M h < 0 := hint
    set s : ℝ := Fbar P M h / 2 with hs
    have hs0 : s < 0 := by rw [hs]; linarith
    have hsF : Fbar P M h < s := by rw [hs]; linarith
    have hns : 0 < -s := by linarith
    obtain ⟨δ, hδ, hδv⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (htouch (-s / (8 * (4 * d + 2))) (by
        exact div_pos hns (by positivity))))
    have hhalf : ∀ᶠ z in 𝓝 z0, v z0 / 2 < v z := by
      have hH : Dom d ∈ 𝓝 z0 := by
        refine mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds ht0) ?_
        intro z (hz : 0 < z.1)
        exact ⟨hz.le, fun hc => by rw [hc] at hz; exact lt_irrefl _ hz⟩
      have hvp : 0 < v z0 := hpos
      exact (hvc.continuousAt hH).eventually_const_lt (by linarith)
    obtain ⟨δ', hδ', hδ'v⟩ := Metric.eventually_nhds_iff.1 hhalf
    set r : ℝ := min 1 (min (min δ δ' / (2 * d + 3)) (z0.1 / 3)) with hrdef
    have hr : 0 < r := lt_min one_pos (lt_min (div_pos (lt_min hδ hδ') (by positivity))
      (by positivity))
    have hr1 : r ≤ 1 := min_le_left _ _
    have hrδ : r * (2 * d + 3) ≤ min δ δ' :=
      (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
    have hrt : r ≤ z0.1 / 3 := (min_le_right _ _).trans (min_le_right _ _)
    set ε : ℝ := min (-s * r ^ 2 / 8) (v z0 / 4) with hεdef
    have hvp : 0 < v z0 := hpos
    have hε : 0 < ε := lt_min (by
      have := mul_pos hns (pow_pos hr 2)
      linarith) (by linarith)
    have hε1 : ε ≤ -s * r ^ 2 / 8 := min_le_left _ _
    have hε2 : ε ≤ v z0 / 4 := min_le_right _ _
    obtain ⟨q', c', hform⟩ := forms s
    have hflat := hRtop.eventually (hO.upper M h s hsF (limits_viscosity_box z0 r hr)
      (-s * r ^ 2 / 8) (by
        have := mul_pos hns (pow_pos hr 2)
        linarith))
    obtain ⟨k, ⟨hR, hRr, hu, hc⟩, hfl, hf⟩ :=
      ((prep r hr hr1 hrt s _ hε q' c' hform).and (hflat.and hform)).exists
    set R := Rn d (m k) with hRdef
    set A := (limits_viscosity_box z0 r hr).lattice R with hA
    have hdist : ∀ y : Pt d, limits_viscosity_Near z0 r (limits_viscosity_hat R y) →
        dist (limits_viscosity_hat R y) z0 < min δ δ' := by
      intro y hy
      refine (limits_viscosity_near_bounds hd z0 _ r hr hr1 hy).1.trans_lt
        (lt_of_lt_of_le ?_ hrδ)
      nlinarith
    have hsub : Subsol A η (odo η (m k)) := by
      intro y hy
      have hnear := (limits_viscosity_clos z0 r hr R hR hRr.le y (Finset.mem_union_left _ hy)).1
      have h1 := ((limits_viscosity_mem_box z0 r hr R hR y).1 hy).1.1
      have h2 : 0 < (limits_viscosity_hat R y).1 := by nlinarith
      have h3 : (0 : ℝ) < (y.1 : ℝ) / R ^ 2 := h2
      have h4 := (div_pos_iff_of_pos_right (show (0 : ℝ) < R ^ 2 by positivity)).1 h3
      have hy0 : 0 < y.1 := by exact_mod_cast h4
      have hv1 := hδ'v ((hdist y hnear).trans_le (min_le_right _ _))
      have hun := (abs_le.1 (hu y hnear)).1
      have hodo : (0 : ℝ) < (odo η (m k) y : ℝ) / R ^ 2 := by linarith
      have hodo' : 0 < odo η (m k) y := by
        exact_mod_cast (div_pos_iff_of_pos_right (show (0 : ℝ) < R ^ 2 by positivity)).1 hodo
      have h5 := (final_bounds η (m k) y hy0.le).2.1 hodo'
      have h6 : chips (m k) y = 0 := by
        unfold chips
        rw [ite_eq_right]
        intro hc0
        rw [hc0] at hy0
        exact lt_irrefl _ hy0
      unfold final at h5
      omega
    have hmem := (limits_viscosity_centre z0 r hr (m k) hR hRr hr1).1
    obtain ⟨z', hz', hle⟩ := hfl _ hsub (q' k) (c' k) (latticePt d (m k) z0)
      (Finset.mem_union_left _ hmem)
    obtain ⟨hz'c, hz'n⟩ := Finset.mem_sdiff.1 hz'
    obtain ⟨hnear, hP⟩ := limits_viscosity_clos z0 r hr R hR hRr.le z' hz'c
    have hP' := hP hz'n
    have hb := limits_viscosity_near_bounds hd z0 _ r hr hr1 hnear
    have habove : v (limits_viscosity_hat R z')
        ≤ psi (v z0) z0 q M h (limits_viscosity_hat R z')
          + -s / (8 * (4 * d + 2)) * rho z0 (limits_viscosity_hat R z') :=
      hδv ((hdist z' hnear).trans_le (min_le_left _ _)) hnear.1
    have hrho : -s / (8 * (4 * d + 2)) * rho z0 (limits_viscosity_hat R z') ≤ -s * r ^ 2 / 8 := by
      refine (mul_le_mul_of_nonneg_left hb.2 (div_nonneg hns.le (by positivity))).trans
        (le_of_eq ?_)
      field_simp
    have hun := (abs_le.1 (hu z' hnear)).2
    have hR2 : 0 < R ^ 2 := by positivity
    have hupp : uf (odo η (m k)) M h s (q' k) (c' k) z' / R ^ 2 ≤ -(-s * r ^ 2 / 4) := by
      have e : uf (odo η (m k)) M h s (q' k) (c' k) z' / R ^ 2
          = (odo η (m k) z' : ℝ) / R ^ 2 - psi (v z0) z0 q M h (limits_viscosity_hat R z')
            + s * limits_viscosity_P (limits_viscosity_hat R z' - z0) := by
        rw [hf]
        field_simp
      have h1 := mul_le_mul_of_nonpos_left hP' hs0.le
      rw [e]
      linarith
    have h1 := div_le_div_of_nonneg_right hle hR2.le
    rw [add_div, mul_div_assoc, div_self hR2.ne', mul_one] at h1
    have h2 := (abs_lt.1 hc).1
    have hpos' : 0 < -s * r ^ 2 := mul_pos hns (pow_pos hr 2)
    linarith

end DirectedSandpile
