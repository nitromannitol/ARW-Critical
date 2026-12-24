/-
eq:largeS (l.1832-1836 and 1894-1910): the value after time `j`, seen from a domain and
centred by an average over it, is small in `L²` uniformly in the initial scale `N`.
The increments of `Y_N` have the law of those of `Y_√j`; at scale `√j` one waits `k`
or `k+1` steps and averages the two kernels.
-/
import D4.Stage2.Large
import D4.Proofs.Shared.SvalRec
import Sandpile.Support.Kernel
import Sandpile.Support.Iterate

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### The value: measurability and constants -/

private lemma Q7_lattice_meas {α : Type*} [MeasurableSpace α] (H : α → Z4 → ℝ)
    (hH : ∀ x, Measurable fun a => H a x) (j : ℕ) :
    ∀ x, Measurable fun a => Sval (H a) j x := by
  induction j with
  | zero =>
      intro x
      simp only [shared_sval_zero]
      exact hH x
  | succ n ih =>
      intro x
      simp only [shared_sval_succ]
      refine (hH x).max ?_
      unfold LatticeProb.walkOp LatticeProb.nbrSum
      exact (Finset.measurable_sum _ fun i _ => (ih _).add (ih _)).div_const _

private lemma Q7_lattice_walkOp_add (u : Z4 → ℝ) (c : ℝ) (x : Z4) :
    LatticeProb.walkOp (fun y => u y + c) x = LatticeProb.walkOp u x + c := by
  unfold LatticeProb.walkOp LatticeProb.nbrSum
  simp only [Fin.sum_univ_four]
  push_cast
  ring

private lemma Q7_lattice_add (H : Z4 → ℝ) (c : ℝ) (j : ℕ) :
    ∀ x, Sval (fun y => H y + c) j x = Sval H j x + c := by
  induction j with
  | zero => intro x; simp only [shared_sval_zero]
  | succ n ih =>
      intro x
      rw [shared_sval_succ, shared_sval_succ, show Sval (fun y => H y + c) n
        = fun y => Sval H n y + c from funext ih, Q7_lattice_walkOp_add, max_add_add_right]

/-! ### `L²` norms -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma Q7_lattice_eLp {f : Ω → ℝ} (hf : MemLp f 2 P) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫ ω, f ω ^ 2 ∂P ≤ c ^ 2) : eLpNorm f 2 P ≤ ENNReal.ofReal c := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ∫ ω, ‖f ω‖ ^ (2 : ℝ≥0∞).toReal ∂P = ∫ ω, f ω ^ 2 ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [e, ENNReal.toReal_ofNat]
  refine (Real.rpow_le_rpow (integral_nonneg fun ω => sq_nonneg _) h
    (by norm_num)).trans_eq ?_
  exact_mod_cast Real.pow_rpow_inv_natCast hc two_ne_zero

private lemma Q7_lattice_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (f : ι → Ω → ℝ)
    {M : ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P)
    (h : ∀ i ∈ s, eLpNorm (f i) 2 P ≤ ENNReal.ofReal M) :
    MemLp (fun ω => ∑ i ∈ s, a i * f i ω) 2 P ∧
      eLpNorm (fun ω => ∑ i ∈ s, a i * f i ω) 2 P
        ≤ ENNReal.ofReal ((∑ i ∈ s, |a i|) * M) := by
  refine ⟨memLp_finsetSum s fun i hi => (hf i hi).const_mul (a i), ?_⟩
  have e : (fun ω => ∑ i ∈ s, a i * f i ω) = ∑ i ∈ s, a i • f i := by
    funext ω
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [e]
  refine (eLpNorm_sum_le one_le_two).trans ?_
  have e2 : ENNReal.ofReal ((∑ i ∈ s, |a i|) * M)
      = ∑ i ∈ s, ENNReal.ofReal |a i| * ENNReal.ofReal M := by
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg (a i),
      ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ => abs_nonneg (a i))]
  rw [e2]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
  gcongr
  exact h i hi

/-! ### The averaged kernel -/

private noncomputable def Q7_lattice_a (k : ℕ) (x z : Z4) : ℝ :=
  (pk k x z + pk (k + 1) x z) / 2

private lemma Q7_lattice_out {i k : ℕ} (hi : i ≤ k + 1) {x z : Z4}
    (hz : z ∉ Sandpile.boxFinset x (k + 1)) : pk i x z = 0 := by
  by_contra hne
  exact hz (Sandpile.mem_boxFinset ((Sandpile.heatKernel_support i x hne).trans hi))

private lemma Q7_lattice_mass {i k : ℕ} (hi : i ≤ k + 1) (x : Z4) {s : Finset Z4}
    (hs : Sandpile.boxFinset x (k + 1) ⊆ s) : ∑ z ∈ s, pk i x z = 1 := by
  have h : ∑' z, pk i x z = ∑ z ∈ s, pk i x z :=
    tsum_eq_sum fun z hz => Q7_lattice_out hi fun h => hz (hs h)
  rw [← h]
  exact Sandpile.tsum_heatKernel (by norm_num) i x

private lemma Q7_lattice_a_nonneg (k : ℕ) (x z : Z4) : 0 ≤ Q7_lattice_a k x z :=
  div_nonneg (add_nonneg (Sandpile.heatKernel_nonneg _ _ _) (Sandpile.heatKernel_nonneg _ _ _))
    zero_le_two

private lemma Q7_lattice_a_mass (k : ℕ) (x : Z4) {s : Finset Z4}
    (hs : Sandpile.boxFinset x (k + 1) ⊆ s) : ∑ z ∈ s, Q7_lattice_a k x z = 1 := by
  unfold Q7_lattice_a
  rw [← Finset.sum_div, Finset.sum_add_distrib, Q7_lattice_mass (Nat.le_succ k) x hs,
    Q7_lattice_mass le_rfl x hs]
  norm_num

private lemma Q7_lattice_walkPair (k : ℕ) (f : Z4 → ℝ) (x : Z4) {s : Finset Z4}
    (hs : Sandpile.boxFinset x (k + 1) ⊆ s) :
    walkPair k f x = ∑ z ∈ s, Q7_lattice_a k x z * f z := by
  have h : ∀ i ≤ k + 1, walkPow i f x = ∑ z ∈ s, pk i x z * f z := fun i hi =>
    tsum_eq_sum fun z hz => by rw [Q7_lattice_out hi fun h => hz (hs h), zero_mul]
  unfold walkPair Q7_lattice_a
  rw [h k (Nat.le_succ k), h (k + 1) le_rfl, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- The same average written with the displacement, so that two starting points use the
same weights. -/
private lemma Q7_lattice_shift (k : ℕ) (f : Z4 → ℝ) (x : Z4) :
    walkPair k f x
      = ∑ w ∈ Sandpile.boxFinset (0 : Z4) (k + 1), Q7_lattice_a k 0 w * f (x + w) := by
  have h : ∀ i ≤ k + 1, walkPow i f x
      = ∑ w ∈ Sandpile.boxFinset (0 : Z4) (k + 1), pk i 0 w * f (x + w) := by
    intro i hi
    have e : ∀ w, pk i x (x + w) = pk i 0 w := by
      intro w
      have := Sandpile.heatKernel_add_right (d := 4) i 0 w x
      rwa [zero_add, add_comm w x] at this
    calc walkPow i f x = ∑' w, pk i x (x + w) * f (x + w) :=
          ((Equiv.addLeft x).tsum_eq fun z => pk i x z * f z).symm
      _ = ∑' w, pk i 0 w * f (x + w) := by simp only [e]
      _ = _ := tsum_eq_sum fun w hw => by rw [Q7_lattice_out hi hw, zero_mul]
  unfold walkPair Q7_lattice_a
  rw [h k (Nat.le_succ k), h (k + 1) le_rfl, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun z _ => by ring

private lemma Q7_lattice_toE (x y w : Z4) : toE (x + w) - toE (y + w) = toE x - toE y := by
  ext i
  simp [toE]

/-! ### The increments at scale `√j` (l.1838-1900) -/

private lemma Q7_lattice_scale (q4s : Q4_stationary) (q4k : Q4_kernel) (q6s : Q6_sup)
    (q6a : Q6_age) (q6p : Q6_pinned) (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ (Real.sqrt j) P h Fl →
    1 ≤ j → ∀ k : ℕ, 1 ≤ k → 2 * k + 2 ≤ j → ∀ x y : Z4,
      let G : Ω → ℝ := fun ω =>
        Sval (YN χ (Real.sqrt j) h Fl ω) j x - Sval (YN χ (Real.sqrt j) h Fl ω) j y
      MemLp G 2 P ∧ eLpNorm G 2 P ≤ ENNReal.ofReal (C * (((k : ℝ) / j) ^ (1 / 3 : ℝ)
        + ‖toE x - toE y‖ / Real.sqrt k + ‖toE x - toE y‖ / Real.sqrt j)) := by
  obtain ⟨Ck, hk4⟩ := q4k
  obtain ⟨C4, h4⟩ := q6s χ hχ
  obtain ⟨Ca, ha⟩ := q6a χ hχ
  obtain ⟨Cp, hp⟩ := q6p χ hχ
  set Mb : ℝ := Real.sqrt (1 + max C4 0) with hMb
  set Mp : ℝ := Real.sqrt (max Cp 0) with hMp
  set C : ℝ := 2 * |Ca| + max Ck 0 * Mb + Mp with hC
  have hMb0 : 0 ≤ Mb := Real.sqrt_nonneg _
  have hMp0 : 0 ≤ Mp := Real.sqrt_nonneg _
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, ?_⟩
  filter_upwards [h4, ha] with j h4j haj
  intro Ω _ P _ h Fl hin hj k hk hkj x y G
  set L : ℝ := Real.sqrt j with hL
  have hL1 : 1 ≤ L := by
    rw [hL]
    exact Real.one_le_sqrt.2 (by exact_mod_cast hj)
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
  set r : ℕ := j - k - 1 with hr
  set Y : Ω → Z4 → ℝ := fun ω => YN χ L h Fl ω with hY
  have hYm : ∀ z, Measurable fun ω => Y ω z := fun z =>
    (hin.measurable_h _ z).add (hin.measurable_F z)
  set s : Finset Z4 := Sandpile.boxFinset x (k + 1) ∪ Sandpile.boxFinset y (k + 1) with hs
  have hsx : Sandpile.boxFinset x (k + 1) ⊆ s := Finset.subset_union_left
  have hsy : Sandpile.boxFinset y (k + 1) ⊆ s := Finset.subset_union_right
  set m : ℝ := mlat (Vsc χ L) with hm
  -- the value at time `r`, centred
  set B : Z4 → Ω → ℝ := fun z ω => Sval (Y ω) r z - Fl z ω - m with hB
  have hBn : ∀ z, MemLp (B z) 2 P ∧ eLpNorm (B z) 2 P ≤ ENNReal.ofReal Mb := by
    intro z
    obtain ⟨hB4, hI4⟩ := h4j Ω P h Fl hin r (by omega) (by omega)
    set B0 : Ω → ℝ := fun ω => Sval (Y ω) r 0 - m with hB0
    have hid : IdentDistrib (B z) B0 P P :=
      (q4s χ hχ L hL1 Ω P h Fl hin z r).comp (measurable_id.sub_const m)
    have hB2 : MemLp B0 2 P := MemLp.mono_exponent hB4 (by norm_num)
    have hI2 : ∫ ω, B0 ω ^ 2 ∂P ≤ 1 + max C4 0 := by
      have i4 : Integrable (fun ω => B0 ω ^ 4) P := by
        have := MemLp.integrable_norm_pow hB4 (p := 4) (by norm_num)
        refine this.congr (Eventually.of_forall fun ω => ?_)
        simp only [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]
      have i1 : Integrable (fun ω => 1 + B0 ω ^ 4) P := (integrable_const 1).add i4
      calc ∫ ω, B0 ω ^ 2 ∂P ≤ ∫ ω, (1 + B0 ω ^ 4) ∂P :=
            integral_mono hB2.integrable_sq i1 fun ω => by
              nlinarith [sq_nonneg (B0 ω ^ 2 - 1), sq_nonneg (B0 ω)]
        _ = 1 + ∫ ω, B0 ω ^ 4 ∂P := by
              rw [integral_add (integrable_const 1) i4]
              simp
        _ ≤ 1 + max C4 0 := by
              gcongr
              exact hI4.trans (le_max_left _ _)
    refine ⟨(hid.memLp_iff).2 hB2, ?_⟩
    rw [hid.eLpNorm_eq]
    refine Q7_lattice_eLp hB2 hMb0 ?_
    rw [hMb, Real.sq_sqrt (by positivity)]
    exact hI2
  -- the deficit of the two-time rule
  have hDn : ∀ z : Z4,
      let D : Ω → ℝ := fun ω => Sval (Y ω) j z - walkPair k (Sval (Y ω) r) z
      MemLp D 2 P ∧ eLpNorm D 2 P
        ≤ ENNReal.ofReal (|Ca| * ((k : ℝ) / j) ^ (1 / 3 : ℝ)) := by
    intro z D
    obtain ⟨hD, hI⟩ := haj Ω P h Fl hin k hk hkj z
    refine ⟨hD, Q7_lattice_eLp hD (by positivity) (hI.trans ?_)⟩
    rw [mul_pow, mul_pow, sq_abs]
  -- the pinned field
  have hFn : ∀ w : Z4, MemLp (fun ω => Fl (x + w) ω - Fl (y + w) ω) 2 P ∧
      eLpNorm (fun ω => Fl (x + w) ω - Fl (y + w) ω) 2 P
        ≤ ENNReal.ofReal (Mp * (‖toE x - toE y‖ / L)) := by
    intro w
    obtain ⟨hF, hI⟩ := hp L hL1 Ω P h Fl hin (x + w) (y + w)
    refine ⟨hF, Q7_lattice_eLp hF (by positivity) (hI.trans ?_)⟩
    rw [Q7_lattice_toE, mul_pow, hMp, Real.sq_sqrt (le_max_right _ _), div_pow, mul_div_assoc]
    gcongr
    exact le_max_left _ _
  -- the difference of the two averages
  set a : Z4 → ℝ := fun z => Q7_lattice_a k x z - Q7_lattice_a k y z with haz
  have hasum : ∑ z ∈ s, |a z| ≤ max Ck 0 * ‖toE x - toE y‖ / Real.sqrt k := by
    obtain ⟨hsum, hle⟩ := hk4 k hk x y
    refine (hsum.sum_le_tsum s fun z _ => abs_nonneg _).trans (hle.trans ?_)
    gcongr
    exact le_max_left _ _
  obtain ⟨hM1, hE1⟩ := Q7_lattice_sum s a B (M := Mb) (fun z _ => (hBn z).1)
    (fun z _ => (hBn z).2)
  obtain ⟨hM2, hE2⟩ := Q7_lattice_sum (Sandpile.boxFinset (0 : Z4) (k + 1))
    (Q7_lattice_a k 0) (fun w ω => Fl (x + w) ω - Fl (y + w) ω)
    (M := Mp * (‖toE x - toE y‖ / L)) (fun w _ => (hFn w).1) (fun w _ => (hFn w).2)
  set E1 : Ω → ℝ := fun ω => ∑ z ∈ s, a z * B z ω with hE1d
  set E2 : Ω → ℝ := fun ω => ∑ w ∈ Sandpile.boxFinset (0 : Z4) (k + 1),
    Q7_lattice_a k 0 w * (Fl (x + w) ω - Fl (y + w) ω) with hE2d
  have hsplit : ∀ ω, walkPair k (Sval (Y ω) r) x - walkPair k (Sval (Y ω) r) y
      = E1 ω + E2 ω := by
    intro ω
    have e2 : E2 ω = walkPair k (fun z => Fl z ω) x - walkPair k (fun z => Fl z ω) y := by
      rw [Q7_lattice_shift, Q7_lattice_shift, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => mul_sub _ _ _
    have e0 : ∑ z ∈ s, a z * m = 0 := by
      rw [← Finset.sum_mul, haz, Finset.sum_sub_distrib, Q7_lattice_a_mass k x hsx,
        Q7_lattice_a_mass k y hsy, sub_self, zero_mul]
    have e1 : E1 ω = (∑ z ∈ s, a z * Sval (Y ω) r z) - (∑ z ∈ s, a z * Fl z ω)
        - ∑ z ∈ s, a z * m := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => by simp only [hB]; ring
    rw [e2, e1, e0, Q7_lattice_walkPair k _ x hsx, Q7_lattice_walkPair k _ y hsy,
      Q7_lattice_walkPair k _ x hsx, Q7_lattice_walkPair k _ y hsy]
    simp only [haz, sub_mul, Finset.sum_sub_distrib]
    ring
  obtain ⟨hDx, hDxn⟩ := hDn x
  obtain ⟨hDy, hDyn⟩ := hDn y
  set Dx : Ω → ℝ := fun ω => Sval (Y ω) j x - walkPair k (Sval (Y ω) r) x with hDxd
  set Dy : Ω → ℝ := fun ω => Sval (Y ω) j y - walkPair k (Sval (Y ω) r) y with hDyd
  have hG : G = Dx - Dy + (E1 + E2) := by
    funext ω
    have := hsplit ω
    simp only [G, Pi.add_apply, Pi.sub_apply, hDxd, hDyd, hY] at this ⊢
    linarith
  refine ⟨hG ▸ (hDx.sub hDy).add (hM1.add hM2), ?_⟩
  rw [hG]
  have hb1 : eLpNorm E1 2 P
      ≤ ENNReal.ofReal (max Ck 0 * Mb * (‖toE x - toE y‖ / Real.sqrt k)) := by
    refine hE1.trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_right hasum hMb0).trans_eq ?_
    ring
  have hb2 : eLpNorm E2 2 P ≤ ENNReal.ofReal (Mp * (‖toE x - toE y‖ / L)) := by
    refine hE2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Finset.sum_congr rfl fun w _ => abs_of_nonneg (Q7_lattice_a_nonneg k 0 w),
      Q7_lattice_a_mass k 0 (Finset.Subset.refl _), one_mul]
  set t : ℝ := ((k : ℝ) / j) ^ (1 / 3 : ℝ) with ht
  set u : ℝ := ‖toE x - toE y‖ / Real.sqrt k with hu
  set v : ℝ := ‖toE x - toE y‖ / L with hv
  have ht0 : 0 ≤ t := by positivity
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  calc eLpNorm (Dx - Dy + (E1 + E2)) 2 P
      ≤ eLpNorm (Dx - Dy) 2 P + eLpNorm (E1 + E2) 2 P := eLpNorm_add_le one_le_two
    _ ≤ (eLpNorm Dx 2 P + eLpNorm Dy 2 P) + (eLpNorm E1 2 P + eLpNorm E2 2 P) :=
        add_le_add (eLpNorm_sub_le one_le_two) (eLpNorm_add_le one_le_two)
    _ ≤ (ENNReal.ofReal (|Ca| * t) + ENNReal.ofReal (|Ca| * t))
          + (ENNReal.ofReal (max Ck 0 * Mb * u) + ENNReal.ofReal (Mp * v)) :=
        add_le_add (add_le_add hDxn hDyn) (add_le_add hb1 hb2)
    _ = ENNReal.ofReal ((|Ca| * t + |Ca| * t) + (max Ck 0 * Mb * u + Mp * v)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (C * (t + u + v)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 0 ≤ 2 * |Ca| := by positivity
        have h2 : 0 ≤ max Ck 0 * Mb := mul_nonneg (le_max_right _ _) hMb0
        rw [hC]
        nlinarith [mul_nonneg h1 (add_nonneg hu0 hv0), mul_nonneg h2 (add_nonneg ht0 hv0),
          mul_nonneg hMp0 (add_nonneg ht0 hu0)]

/-! ### The choice of `k` (l.1896-1900) -/

private lemma Q7_lattice_choice {N : ℝ} {j : ℕ} (hN : 2 ≤ N) (hj : 64 * N ^ 2 ≤ (j : ℝ)) :
    ∃ k : ℕ, 1 ≤ k ∧ 2 * k + 2 ≤ j ∧
      ((k : ℝ) / j) ^ (1 / 3 : ℝ) ≤ (N ^ 2 / j) ^ (1 / 5 : ℝ) ∧
      N / Real.sqrt k ≤ 2 * (N ^ 2 / j) ^ (1 / 5 : ℝ) ∧
      N / Real.sqrt j ≤ (N ^ 2 / j) ^ (1 / 5 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hj0 : (0 : ℝ) < j := by nlinarith
  set q : ℝ := N ^ 2 / j with hq
  have hq0 : 0 < q := by positivity
  have hqs : q ≤ 1 / 64 := by
    rw [hq, div_le_iff₀ hj0]
    linarith
  have hq1 : q ≤ 1 := by linarith
  have hp35 : q ^ (3 / 5 : ℝ) ≤ 1 / 8 := by
    refine (Real.rpow_le_rpow_of_exponent_ge hq0 hq1
      (by norm_num : (1 / 2 : ℝ) ≤ 3 / 5)).trans ?_
    rw [← Real.sqrt_eq_rpow, show (1 : ℝ) / 8 = Real.sqrt (1 / 64) by
      rw [show (1 : ℝ) / 64 = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hqs
  set z : ℝ := j * q ^ (3 / 5 : ℝ) with hz
  have hzq : z * q ^ (2 / 5 : ℝ) = N ^ 2 := by
    rw [hz, mul_assoc, ← Real.rpow_add hq0, show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num,
      Real.rpow_one, hq]
    field_simp
  have h25 : q ^ (2 / 5 : ℝ) ≤ 1 := Real.rpow_le_one hq0.le hq1 (by norm_num)
  have hz0 : 0 ≤ z := by positivity
  have hzN : N ^ 2 ≤ z := by
    rw [← hzq]
    exact mul_le_of_le_one_right hz0 h25
  have hz2 : 2 ≤ z := by nlinarith
  have hzj : z ≤ j / 8 := by
    rw [hz]
    calc (j : ℝ) * q ^ (3 / 5 : ℝ) ≤ j * (1 / 8) := by gcongr
      _ = j / 8 := by ring
  set k : ℕ := ⌊z⌋₊ with hk
  have hkz : (k : ℝ) ≤ z := Nat.floor_le hz0
  have hzk : z < k + 1 := Nat.lt_floor_add_one z
  have hk1 : 1 ≤ k := Nat.le_floor (by push_cast; linarith)
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk2 : z / 2 ≤ k := by linarith
  have hj16 : (16 : ℝ) ≤ j := by nlinarith
  have hkj : 2 * k + 2 ≤ j := by
    have : (2 * k + 2 : ℝ) ≤ j := by linarith
    exact_mod_cast this
  have h15 : 0 ≤ q ^ (1 / 5 : ℝ) := by positivity
  refine ⟨k, hk1, hkj, ?_, ?_, ?_⟩
  · have h1 : (k : ℝ) / j ≤ q ^ (3 / 5 : ℝ) := by
      rw [div_le_iff₀ hj0, mul_comm]
      exact hkz
    refine (Real.rpow_le_rpow (by positivity) h1 (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul hq0.le]
    norm_num
  · have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 (by linarith)
    rw [div_le_iff₀ hsk]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have e : (q ^ (1 / 5 : ℝ)) ^ 2 = q ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
      norm_num
    rw [mul_pow, mul_pow, e, Real.sq_sqrt (by positivity), ← hzq]
    have h2 : 0 ≤ q ^ (2 / 5 : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show z ≤ 4 * k by linarith) h2]
  · have e : N / Real.sqrt j = q ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, hq, Real.sqrt_div (sq_nonneg N), Real.sqrt_sq hN0.le]
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by norm_num)

/-! ### eq:largeS -/

private lemma Q7_lattice_cell {N R : ℝ} (hN : 2 ≤ N) {y z : E4} (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) :
    ‖toE (cell N y) - toE (cell N z)‖ ≤ N * (2 * R + 2) := by
  have hN0 : 0 ≤ N := by linarith
  have h1 : ∀ u : E4, ‖toE (cell N u) - N • u‖ ≤ 2 := by
    intro u
    rw [EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_sqrt (y := 4) ?_).trans_eq ?_
    · refine (Finset.sum_le_sum (g := fun _ : Fin 4 => (1 : ℝ)) fun i _ => ?_).trans_eq
        (by simp)
      have e : (toE (cell N u) - N • u) i = (⌊N * u i⌋ : ℝ) - N * u i := by
        simp [toE, cell]
      rw [e, Real.norm_eq_abs, sq_abs]
      have a := Int.floor_le (N * u i)
      have b := Int.lt_floor_add_one (N * u i)
      nlinarith
    · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e : toE (cell N y) - toE (cell N z)
      = (toE (cell N y) - N • y) - (toE (cell N z) - N • z) + N • (y - z) := by
    rw [smul_sub]
    abel
  have h2 : ‖N • (y - z)‖ ≤ N * (2 * R) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hN0]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hN0
    linarith
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h3 := norm_sub_le (toE (cell N y) - N • y) (toE (cell N z) - N • z)
  nlinarith [h1 y, h1 z]

private lemma Q7_lattice_cellMeas (N : ℝ) : Measurable (cell N) := by
  refine measurable_pi_iff.2 fun i => Int.measurable_floor.comp ?_
  exact (by fun_prop : Continuous fun z : E4 => N * z i).measurable

private lemma Q7_lattice_sqNorm {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero
  simpa using this hf

theorem Q7_lattice_holds (s09 : S09_latticeInput) (q4y : Q4_scenery) (q4s : Q4_stationary)
    (q4k : Q4_kernel) (q6s : Q6_sup) (q6a : Q6_age) (q6p : Q6_pinned) : Q7_lattice := by
  intro χ hχ U hU w hw
  obtain ⟨C0, hC0, hsc⟩ := Q7_lattice_scale q4s q4k q6s q6a q6p χ hχ
  obtain ⟨j0, hj0⟩ := eventually_atTop.1 hsc
  have hUo : IsOpen U := hU.1.1
  obtain ⟨R, hR0, hR⟩ := hU.1.2.1.exists_pos_norm_le
  have hvol : volume U ≠ ⊤ := (hU.1.2.1.measure_lt_top).ne
  set C1 : ℝ := C0 * (1 + 3 * (2 * R + 2)) with hC1
  have hC10 : 0 ≤ C1 := by positivity
  refine ⟨C1 * Real.sqrt (volume U).toReal, ?_⟩
  filter_upwards [eventually_ge_atTop (max (j0 : ℝ) 2)] with N hN
  intro Ω _ P _ h Fl hin j hj d
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by linarith
  have hjj : j0 ≤ j := by
    have : (j0 : ℝ) ≤ j := by nlinarith [(le_max_left (j0 : ℝ) 2).trans hN]
    exact_mod_cast this
  have hj1 : 1 ≤ j := by
    have : (1 : ℝ) ≤ j := by nlinarith
    exact_mod_cast this
  obtain ⟨k, hk1, hkj, hka, hkb, hkc⟩ := Q7_lattice_choice hN2 hj
  set q15 : ℝ := (N ^ 2 / j) ^ (1 / 5 : ℝ) with hq15
  have hq0 : 0 ≤ q15 := by positivity
  set L : ℝ := Real.sqrt j with hL
  have hL1 : 1 ≤ L := by
    rw [hL]
    exact Real.one_le_sqrt.2 (by exact_mod_cast hj1)
  obtain ⟨Ω', _, P', _, h', Fl', hin'⟩ := s09 χ hχ L hL1
  set S : Ω → Z4 → ℝ := fun ω x => Sval (YN χ N h Fl ω) j x with hS
  have hYm : ∀ z, Measurable fun ω => YN χ N h Fl ω z := fun z =>
    (hin.measurable_h _ z).add (hin.measurable_F z)
  have hSm : ∀ x, Measurable fun ω => S ω x := Q7_lattice_meas _ hYm j
  -- the increments of the value, from scale `√j`
  have hinc : ∀ x y : Z4, ‖toE x - toE y‖ ≤ N * (2 * R + 2) →
      MemLp (fun ω => S ω x - S ω y) 2 P ∧
        eLpNorm (fun ω => S ω x - S ω y) 2 P ≤ ENNReal.ofReal (C1 * q15) := by
    intro x y hxy
    obtain ⟨hG, hGn⟩ := hj0 j hjj Ω' P' h' Fl' hin' hj1 k hk1 hkj x y
    set Φ : (Z4 → ℝ) → ℝ := fun g => Sval g j x - Sval g j y with hΦ
    have hΦm : Measurable Φ := by
      have m1 := Q7_lattice_meas (fun g : Z4 → ℝ => g) (fun z => measurable_pi_apply z) j
      exact (m1 x).sub (m1 y)
    have hΦc : ∀ (g : Z4 → ℝ), Φ (fun z => g z - g 0) = Φ g := by
      intro g
      have e : (fun z => g z - g 0) = fun z => g z + -g 0 := by
        funext z
        ring
      simp only [hΦ]
      rw [e, Q7_lattice_add, Q7_lattice_add]
      ring
    have hid := (q4y χ hχ N L hN1 hL1 Ω P h Fl hin Ω' P' h' Fl' hin').comp hΦm
    have e1 : (Φ ∘ fun ω x => YN χ N h Fl ω x - YN χ N h Fl ω 0)
        = fun ω => S ω x - S ω y := by
      funext ω
      exact hΦc (YN χ N h Fl ω)
    have e2 : (Φ ∘ fun ω x => YN χ L h' Fl' ω x - YN χ L h' Fl' ω 0)
        = fun ω => Sval (YN χ L h' Fl' ω) j x - Sval (YN χ L h' Fl' ω) j y := by
      funext ω
      exact hΦc (YN χ L h' Fl' ω)
    rw [e1, e2] at hid
    refine ⟨(hid.memLp_iff).2 hG, ?_⟩
    rw [hid.eLpNorm_eq]
    refine hGn.trans (ENNReal.ofReal_le_ofReal ?_)
    set D : ℝ := 2 * R + 2 with hD
    have hD0 : 0 ≤ D := by positivity
    have hu : ‖toE x - toE y‖ / Real.sqrt k ≤ D * (2 * q15) := by
      refine (div_le_div_of_nonneg_right hxy (Real.sqrt_nonneg _)).trans ?_
      rw [mul_comm N D, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hkb hD0
    have hv : ‖toE x - toE y‖ / L ≤ D * q15 := by
      refine (div_le_div_of_nonneg_right hxy (by positivity)).trans ?_
      rw [mul_comm N D, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hkc hD0
    rw [hC1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    nlinarith
  -- the cells which meet the domain
  classical
  set M : ℕ := ⌈N * R⌉₊ + 1 with hM
  set T : Finset Z4 := (Fintype.piFinset fun _ : Fin 4 =>
    Finset.Icc (-(M : ℤ)) M).filter (fun v => ∃ z ∈ U, cell N z = v) with hT
  have hcellT : ∀ z ∈ U, cell N z ∈ T := by
    intro z hz
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_, z, hz, rfl⟩
    have hzi : |z i| ≤ R := by
      have := PiLp.norm_apply_le z i
      rw [Real.norm_eq_abs] at this
      exact this.trans (hR z hz)
    have h1 : |N * z i| ≤ N * R := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ N)]
      exact mul_le_mul_of_nonneg_left hzi (by linarith)
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    have hc := Nat.le_ceil (N * R)
    have hMr : (M : ℝ) = (⌈N * R⌉₊ : ℝ) + 1 := by rw [hM]; push_cast; ring
    have a := Int.floor_le (N * z i)
    have b := Int.lt_floor_add_one (N * z i)
    change -(M : ℤ) ≤ ⌊N * z i⌋ ∧ ⌊N * z i⌋ ≤ (M : ℤ)
    constructor
    · have : (-(M : ℤ) : ℝ) ≤ (⌊N * z i⌋ : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : (⌊N * z i⌋ : ℝ) ≤ ((M : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  set μ : Z4 → ℝ := fun v => ∫ z in U, (cell N ⁻¹' {v}).indicator w z with hμ
  have hwi : Integrable w (volume.restrict U) :=
    (hw.1.1.continuous.integrable_of_hasCompactSupport hw.1.2.1).restrict
  have hfib : ∀ v : Z4, MeasurableSet (cell N ⁻¹' {v}) := fun v =>
    Q7_lattice_cellMeas N (measurableSet_singleton v)
  have hμ0 : ∀ v, 0 ≤ μ v := fun v =>
    integral_nonneg fun z => Set.indicator_nonneg (fun z _ => hw.2.1 z) z
  have hsum : ∀ g : Z4 → ℝ, ∫ z in U, g (cell N z) * w z = ∑ v ∈ T, g v * μ v := by
    intro g
    have e : ∫ z in U, g (cell N z) * w z
        = ∫ z in U, ∑ v ∈ T, g v * (cell N ⁻¹' {v}).indicator w z := by
      refine setIntegral_congr_fun hUo.measurableSet fun z hz => ?_
      symm
      refine (Finset.sum_eq_single (cell N z) (fun v _ hv => ?_) fun h => ?_).trans ?_
      · rw [Set.indicator_of_notMem (by simpa using Ne.symm hv), mul_zero]
      · exact absurd (hcellT z hz) h
      · rw [Set.indicator_of_mem (by simp)]
    rw [e, integral_finsetSum]
    · exact Finset.sum_congr rfl fun v _ => integral_const_mul _ _
    · exact fun v _ => (hwi.indicator (hfib v)).const_mul _
  have hμ1 : ∑ v ∈ T, μ v = 1 := by
    have := hsum fun _ => 1
    simp only [one_mul] at this
    rw [← this, hw.2.2]
  have hd : ∀ (ω : Ω) (y : E4),
      d (ω, y) = ∑ v ∈ T, μ v * (S ω (cell N y) - S ω v) := by
    intro ω y
    have e1 : d (ω, y) = S ω (cell N y) - ∫ z in U, S ω (cell N z) * w z := rfl
    rw [e1, hsum (S ω)]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hμ1, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun v _ => mul_comm _ _
  have hdm : Measurable d := by
    have e : d = fun p : Ω × E4 => S p.1 (cell N p.2) - ∑ v ∈ T, S p.1 v * μ v := by
      funext p
      have e1 : d p = S p.1 (cell N p.2) - ∫ z in U, S p.1 (cell N z) * w z := rfl
      rw [e1, hsum (S p.1)]
    rw [e]
    have h2 : Measurable fun p : Ω × Z4 => S p.1 p.2 :=
      measurable_from_prod_countable_left fun v => hSm v
    refine Measurable.sub ?_ ?_
    · exact h2.comp (measurable_fst.prodMk ((Q7_lattice_cellMeas N).comp measurable_snd))
    · exact Finset.measurable_sum _ fun v _ => ((hSm v).comp measurable_fst).mul_const _
  have hslice : ∀ y ∈ U,
      eLpNorm (fun ω => d (ω, y)) 2 P ≤ ENNReal.ofReal (C1 * q15) := by
    intro y hy
    have hpair : ∀ v ∈ T, ‖toE (cell N y) - toE v‖ ≤ N * (2 * R + 2) := by
      intro v hv
      obtain ⟨z, hz, rfl⟩ := (Finset.mem_filter.1 hv).2
      exact Q7_lattice_cell hN2 (hR y hy) (hR z hz)
    obtain ⟨_, hE⟩ := Q7_lattice_sum T μ (fun v ω => S ω (cell N y) - S ω v)
      (M := C1 * q15) (fun v hv => (hinc _ v (hpair v hv)).1)
      (fun v hv => (hinc _ v (hpair v hv)).2)
    simp only [hd]
    refine hE.trans_eq ?_
    rw [Finset.sum_congr rfl fun v _ => abs_of_nonneg (hμ0 v), hμ1, one_mul]
  set ν : Measure E4 := volume.restrict U with hν
  have hνu : ν Set.univ = volume U := by rw [hν, Measure.restrict_apply_univ]
  have : IsFiniteMeasure ν := ⟨by rw [hνu]; exact hvol.lt_top⟩
  have hbound : eLpNorm d 2 (P.prod ν)
      ≤ ENNReal.ofReal (C1 * Real.sqrt (volume U).toReal * q15) := by
    have e : ENNReal.ofReal (C1 * Real.sqrt (volume U).toReal * q15) ^ 2
        = ENNReal.ofReal (C1 * q15) ^ 2 * volume U := by
      conv_rhs => rw [← ENNReal.ofReal_toReal hvol]
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      ring
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [e, Q7_lattice_sqNorm _ _ hdm.aestronglyMeasurable,
      lintegral_prod_symm _ (hdm.enorm.pow_const 2).aemeasurable, ← hνu,
      ← lintegral_const]
    refine lintegral_mono_ae ?_
    rw [hν]
    refine (ae_restrict_iff' hUo.measurableSet).2 (Eventually.of_forall fun y hy => ?_)
    rw [← Q7_lattice_sqNorm P (fun ω => d (ω, y))
      (hdm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable]
    exact pow_le_pow_left' (hslice y hy) 2
  exact ⟨hbound.trans_lt ENNReal.ofReal_lt_top, hbound⟩

end D4

#print axioms D4.Q7_lattice_holds
