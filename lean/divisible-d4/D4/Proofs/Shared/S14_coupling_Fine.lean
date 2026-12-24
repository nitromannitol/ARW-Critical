import D4.Proofs.Shared.S14_coupling_Cov

/-!
# The pairing of the lattice field with a test function
-/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {χ : 𝓢(ℝ, ℝ)} {B C : ℝ}

/-- The weight of the site `x` in the pairing with `φ`. -/
noncomputable def S14_coupling_w (N : ℝ) (φ : E4 → ℝ) (x : Z4) : ℝ :=
  ∫ z in cell N ⁻¹' {x}, φ z

/-- The sites whose cells can meet the ball of radius `ρ`. -/
noncomputable def S14_coupling_sites (N ρ : ℝ) : Finset Z4 :=
  Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(⌈N * ρ⌉₊ + 1 : ℤ)) (⌈N * ρ⌉₊ + 1)

lemma S14_coupling_cell_eq (N : ℝ) (x : Z4) :
    cell N ⁻¹' {x} = (fun z : E4 => WithLp.ofLp z) ⁻¹'
      (Set.univ.pi fun i => (fun t : ℝ => N * t) ⁻¹' Set.Ico (x i : ℝ) (x i + 1)) := by
  ext z
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi, Set.mem_Ico]
  constructor
  · intro h i
    exact Int.floor_eq_iff.1 (congrFun h i)
  · intro h
    exact funext fun i => Int.floor_eq_iff.2 (h i)

lemma S14_coupling_measurableSet_cell (N : ℝ) (x : Z4) : MeasurableSet (cell N ⁻¹' {x}) := by
  rw [S14_coupling_cell_eq]
  refine (PiLp.continuous_ofLp 2 _).measurable ?_
  exact MeasurableSet.univ_pi fun i => measurableSet_Ico.preimage (measurable_const_mul N)

lemma S14_coupling_vol_cell {N : ℝ} (hN : 0 < N) (x : Z4) :
    volume (cell N ⁻¹' {x}) = ENNReal.ofReal (1 / N ^ 4) := by
  have mS : MeasurableSet (Set.univ.pi fun i =>
      (fun t : ℝ => N * t) ⁻¹' Set.Ico (x i : ℝ) (x i + 1)) :=
    MeasurableSet.univ_pi fun i => measurableSet_Ico.preimage (measurable_const_mul N)
  rw [S14_coupling_cell_eq, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    mS.nullMeasurableSet, volume_pi_pi]
  have : ∀ i : Fin 4, volume ((fun t : ℝ => N * t) ⁻¹' Set.Ico (x i : ℝ) (x i + 1))
      = ENNReal.ofReal (1 / N) := by
    intro i
    rw [Set.preimage_const_mul_Ico₀ _ _ hN, Real.volume_Ico]
    congr 1
    ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity), div_pow, one_pow]

lemma S14_coupling_cell_mem {N ρ : ℝ} (hN : 0 < N) {z : E4} (hz : ‖z‖ ≤ ρ) :
    cell N z ∈ S14_coupling_sites N ρ := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h1 : |z i| ≤ ρ := by
    have := PiLp.norm_apply_le z i
    rw [Real.norm_eq_abs] at this
    exact this.trans hz
  have h2 : |N * z i| ≤ (⌈N * ρ⌉₊ : ℝ) := by
    rw [abs_mul, abs_of_pos hN]
    exact (mul_le_mul_of_nonneg_left h1 hN.le).trans (Nat.le_ceil _)
  obtain ⟨a, b⟩ := abs_le.mp h2
  change -(⌈N * ρ⌉₊ + 1 : ℤ) ≤ ⌊N * z i⌋ ∧ ⌊N * z i⌋ ≤ (⌈N * ρ⌉₊ + 1 : ℤ)
  constructor
  · refine Int.le_floor.2 ?_
    push_cast
    linarith
  · have c := (Int.floor_le (N * z i)).trans b
    have : ⌊N * z i⌋ ≤ (⌈N * ρ⌉₊ : ℤ) := by exact_mod_cast c
    omega

/-- The pairing is a finite sum. -/
lemma S14_coupling_pair_sum {N ρ : ℝ} (hN : 0 < N) {φ : E4 → ℝ} (hφ : Integrable φ)
    (hsupp : ∀ z, φ z ≠ 0 → ‖z‖ ≤ ρ) (f : Z4 → ℝ) :
    latticePairing N f φ = ∑ x ∈ S14_coupling_sites N ρ, S14_coupling_w N φ x * f x := by
  have pw : ∀ z : E4, f (cell N z) * φ z
      = ∑ x ∈ S14_coupling_sites N ρ, (cell N ⁻¹' {x}).indicator (fun z => f x * φ z) z := by
    intro z
    by_cases h : φ z = 0
    · rw [h, mul_zero]
      refine (Finset.sum_eq_zero fun x _ => ?_).symm
      simp [Set.indicator, h]
    · rw [Finset.sum_eq_single (cell N z)]
      · rw [Set.indicator_of_mem (by simp)]
      · intro x _ hx
        exact Set.indicator_of_notMem (by simpa using hx.symm) _
      · exact fun hc => absurd (S14_coupling_cell_mem hN (hsupp z h)) hc
  change ∫ z : E4, f (cell N z) * φ z = _
  simp_rw [pw]
  rw [integral_finsetSum _ fun x _ =>
    (hφ.const_mul (f x)).indicator (S14_coupling_measurableSet_cell N x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_indicator (S14_coupling_measurableSet_cell N x), integral_const_mul, mul_comm]
  rfl

lemma S14_coupling_w_abs {N : ℝ} (hN : 0 < N) {φ : E4 → ℝ} {M : ℝ} (hM : ∀ z, |φ z| ≤ M)
    (x : Z4) : |S14_coupling_w N φ x| ≤ M / N ^ 4 := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cell N ⁻¹' {x}) (f := φ)
    (C := M) (by rw [S14_coupling_vol_cell hN]; exact ENNReal.ofReal_lt_top)
    (fun z _ => by rw [Real.norm_eq_abs]; exact hM z)
  rw [Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  rw [measureReal_def, S14_coupling_vol_cell hN, ENNReal.toReal_ofReal (by positivity),
    mul_one_div]

lemma S14_coupling_w_sum (N : ℝ) {φ : E4 → ℝ} (hφ : Integrable φ) (T : Finset Z4) :
    ∑ x ∈ T, |S14_coupling_w N φ x| ≤ ∫ z, |φ z| := by
  have h1 : ∀ x ∈ T, |S14_coupling_w N φ x| ≤ ∫ z in cell N ⁻¹' {x}, |φ z| := fun x _ => by
    unfold S14_coupling_w
    exact abs_integral_le_integral_abs
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← integral_biUnion_finset T (fun x _ => S14_coupling_measurableSet_cell N x)
    (fun x _ y _ hxy => Set.disjoint_left.2 fun z hx hy => hxy (hx.symm.trans hy))
    (fun x _ => hφ.abs.integrableOn)]
  exact setIntegral_le_integral hφ.abs (ae_of_all _ fun z => abs_nonneg _)

/-- The number of sites within distance `ρ` of `x`, among the sites of a finite set. -/
lemma S14_coupling_count (T : Finset Z4) (x : Z4) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((T.filter fun y => ‖toE (x - y)‖ ≤ ρ).card : ℝ) ≤ (2 * ρ + 1) ^ 4 := by
  set m : ℤ := ⌊ρ⌋ with hm
  have m0 : 0 ≤ m := Int.floor_nonneg.2 hρ
  have sub : (T.filter fun y => ‖toE (x - y)‖ ≤ ρ)
      ⊆ Fintype.piFinset fun i => Finset.Icc (x i - m) (x i + m) := by
    intro y hy
    have h := (Finset.mem_filter.1 hy).2
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h1 : |(((x - y) i : ℤ) : ℝ)| ≤ ρ := by
      have := PiLp.norm_apply_le (toE (x - y)) i
      rw [Real.norm_eq_abs] at this
      exact this.trans h
    have h2 : |(x - y) i| ≤ m := by
      refine Int.le_floor.2 ?_
      push_cast at h1 ⊢
      exact h1
    have h3 := abs_le.mp h2
    simp only [Pi.sub_apply] at h3
    omega
  have c := Finset.card_le_card sub
  rw [Fintype.card_piFinset] at c
  simp only [Int.card_Icc] at c
  have e : ∀ i : Fin 4, (x i + m + 1 - (x i - m)).toNat = (2 * m + 1).toNat := fun i => by
    congr 1; ring
  have c' : (T.filter fun y => ‖toE (x - y)‖ ≤ ρ).card ≤ (2 * m + 1).toNat ^ 4 := by
    have c0 := Finset.card_le_card sub
    rw [Fintype.card_piFinset] at c0
    refine c0.trans_eq ?_
    simp only [Int.card_Icc, e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have t : (((2 * m + 1).toNat : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
    have : (((2 * m + 1).toNat : ℕ) : ℤ) = 2 * m + 1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have fl : (m : ℝ) ≤ ρ := Int.floor_le _
  have m0' : (0 : ℝ) ≤ m := by exact_mod_cast m0
  calc ((T.filter fun y => ‖toE (x - y)‖ ≤ ρ).card : ℝ)
      ≤ (((2 * m + 1).toNat ^ 4 : ℕ) : ℝ) := by exact_mod_cast c'
    _ = (2 * (m : ℝ) + 1) ^ 4 := by rw [Nat.cast_pow, t]
    _ ≤ (2 * ρ + 1) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4

/-- The sum over `y` of the time integrals of `|K_t(x-y)|/t`, for a kernel of finite range. -/
lemma S14_coupling_rowsum (K : S14_coupling_K χ B C) {R C3 : ℝ} (hR : 1 ≤ R)
    (hrange : ∀ t : ℝ, 0 < t → ∀ x : Z4, R * t < ‖toE x‖ → Klat χ t x = 0)
    (hsmall : ∀ t ∈ Set.Ioc (0 : ℝ) 1, Klat χ t 0 ≤ C3 * t) (hC3 : 0 ≤ C3) (hB : 0 ≤ B)
    (T : Finset Z4) (x : Z4) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ y ∈ T, |∫ t in Set.Ioc 0 τ, Klat χ t (x - y) / t|
      ≤ (2 * R + 1) ^ 4 * (C3 + (C3 + B) * τ ^ 4) := by
  rcases hτ.eq_or_lt with h0 | hτ'
  · subst h0
    simp
    positivity
  have int : ∀ y, IntegrableOn (fun t => |Klat χ t (x - y) / t|) (Set.Ioc 0 τ) := fun y =>
    (S14_coupling_intK K (x - y) le_rfl hτ').abs
  refine (Finset.sum_le_sum fun y _ => abs_integral_le_integral_abs).trans ?_
  rw [← integral_finsetSum _ fun y _ => int y]
  -- the pointwise bound
  set g : ℝ → ℝ := fun t => (2 * R + 1) ^ 4 * (if t ≤ 1 then C3 else B * t ^ 3) with hg
  have pt : ∀ t ∈ Set.Ioc (0 : ℝ) τ, ∑ y ∈ T, |Klat χ t (x - y) / t| ≤ g t := by
    intro t ht
    have tpos := ht.1
    have e : ∑ y ∈ T, |Klat χ t (x - y) / t|
        = ∑ y ∈ T.filter (fun y => ‖toE (x - y)‖ ≤ R * t), |Klat χ t (x - y) / t| := by
      refine (Finset.sum_filter_of_ne fun y _ hy => ?_).symm
      by_contra hc
      exact hy (by rw [hrange t tpos _ (not_le.1 hc), zero_div, abs_zero])
    have le : ∀ y, |Klat χ t (x - y) / t| ≤ Klat χ t 0 / t := fun y => by
      rw [abs_div, abs_of_pos tpos]
      exact div_le_div_of_nonneg_right (K.le0 t tpos _) tpos.le
    have k0 : 0 ≤ Klat χ t 0 / t := div_nonneg (K.pos t tpos).le tpos.le
    rw [e]
    refine (Finset.sum_le_card_nsmul _ _ _ fun y _ => le y).trans ?_
    rw [nsmul_eq_mul]
    have cnt := S14_coupling_count T x (ρ := R * t) (by positivity)
    refine (mul_le_mul_of_nonneg_right cnt k0).trans ?_
    simp only [hg]
    split_ifs with h1
    · have a : (2 * (R * t) + 1) ^ 4 ≤ (2 * R + 1) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) 4
      have b : Klat χ t 0 / t ≤ C3 := by
        rw [div_le_iff₀ tpos]; exact hsmall t ⟨tpos, h1⟩
      exact mul_le_mul a b k0 (by positivity)
    · have t1 : 1 ≤ t := le_of_lt (not_le.1 h1)
      have a : (2 * (R * t) + 1) ^ 4 ≤ (2 * R + 1) ^ 4 * t ^ 4 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith) 4
      have b : Klat χ t 0 / t ≤ B / t := div_le_div_of_nonneg_right (K.bdd t tpos) tpos.le
      refine (mul_le_mul a b k0 (by positivity)).trans_eq ?_
      field_simp
  set G : ℝ := (2 * R + 1) ^ 4 with hG
  have G0 : 0 ≤ G := by positivity
  have gle : ∀ t ∈ Set.Ioc (0 : ℝ) τ, g t ≤ G * (C3 + B * t ^ 3) := by
    intro t ht
    have t3 : 0 ≤ B * t ^ 3 := mul_nonneg hB (pow_nonneg ht.1.le 3)
    simp only [hg]
    refine mul_le_mul_of_nonneg_left ?_ G0
    split_ifs <;> linarith
  have c2 : IntervalIntegrable (fun t : ℝ => C3 + B * t ^ 3) volume 0 τ :=
    (by fun_prop : Continuous fun t : ℝ => C3 + B * t ^ 3).intervalIntegrable _ _
  have int2 : IntegrableOn (fun t : ℝ => G * (C3 + B * t ^ 3)) (Set.Ioc 0 τ) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).1 c2).const_mul G
  refine (setIntegral_mono_on (integrable_finsetSum _ fun y _ => int y) int2 measurableSet_Ioc
    fun t ht => (pt t ht).trans (gle t ht)).trans ?_
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hτ]
  -- the primitive
  have val : ∫ t in (0 : ℝ)..τ, (C3 + B * t ^ 3) = C3 * τ + B * (τ ^ 4 / 4) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ => B * t ^ 3).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    simp
    ring
  rw [val]
  refine mul_le_mul_of_nonneg_left ?_ G0
  have t4 : τ ≤ 1 + τ ^ 4 := by
    rcases le_total τ 1 with h | h
    · linarith [pow_nonneg hτ 4]
    · have := le_self_pow₀ h (show (4 : ℕ) ≠ 0 by norm_num)
      linarith
  have h1 := mul_le_mul_of_nonneg_left t4 hC3
  have h2 : 0 ≤ B * τ ^ 4 := mul_nonneg hB (pow_nonneg hτ 4)
  nlinarith

/-- The squared `L²` distance of the pairings at the final time and at an earlier time. -/
lemma S14_coupling_tailpair (K : S14_coupling_K χ B C) (h1 : S02_range) (h2 : S03_origin)
    (hχ : Admissible χ) {φ : E4 → ℝ} (hφ : Integrable φ) {ρ M : ℝ}
    (hsupp : ∀ z, φ z ≠ 0 → ‖z‖ ≤ ρ) (hM : ∀ z, |φ z| ≤ M) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ (N : ℝ), 1 ≤ N → ∀ T : ℝ, 0 ≤ T → T ≤ Vsc χ N →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : ℝ → Z4 → Ω → ℝ)
        (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
        MemLp (fun ω => latticePairing N (fun x => h (Vsc χ N) x ω) φ
          - latticePairing N (fun x => h T x ω) φ) 2 P ∧
        ∫ ω, (latticePairing N (fun x => h (Vsc χ N) x ω) φ
          - latticePairing N (fun x => h T x ω) φ) ^ 2 ∂P
          ≤ a / N ^ 4 + b * Real.exp (-(4 * T)) := by
  obtain ⟨R, hR, hrange, -⟩ := h1 χ hχ
  obtain ⟨hK, C3, hC3⟩ := h2 χ hχ
  have C0 := K.C0
  have C30 : 0 ≤ C3 := by
    have := (hK 1 one_pos).1.le.trans (hC3 1 ⟨one_pos, le_rfl⟩)
    linarith
  have B0 : 0 ≤ B := (K.pos 1 one_pos).le.trans (K.bdd 1 one_pos)
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set I : ℝ := ∫ z, |φ z| with hI
  have I0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  set G : ℝ := (2 * R + 1) ^ 4 with hG
  have G0 : 0 ≤ G := by positivity
  set E : ℝ := Real.exp (8 * C) with hE
  refine ⟨I * M * G * (C3 + (C3 + B)), I * M * G * (C3 + B) * E, by positivity, by positivity,
    fun N hN T T0 TV Ω _ P h Fl H => ?_⟩
  have Npos : 0 < N := one_pos.trans_le hN
  set S := S14_coupling_sites N ρ with hS
  set w := S14_coupling_w N φ with hw
  set V := Vsc χ N with hV
  have V0 : 0 ≤ V := T0.trans TV
  set Δ : Z4 → Ω → ℝ := fun x ω => h V x ω - h T x ω with hΔ
  have memh : ∀ s x, MemLp (h s x) 2 P := fun s x => (S14_coupling_gh H s x).memLp_two
  have memΔ : ∀ x, MemLp (Δ x) 2 P := fun x => (memh V x).sub (memh T x)
  have eq : (fun ω => latticePairing N (fun x => h V x ω) φ
      - latticePairing N (fun x => h T x ω) φ) = fun ω => ∑ x ∈ S, w x * Δ x ω := by
    funext ω
    rw [S14_coupling_pair_sum Npos hφ hsupp, S14_coupling_pair_sum Npos hφ hsupp,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hΔ, mul_sub]
  have mem : MemLp (fun ω => ∑ x ∈ S, w x * Δ x ω) 2 P :=
    memLp_finsetSum _ fun x _ => (memΔ x).const_mul _
  refine ⟨eq ▸ mem, ?_⟩
  simp only [show ∀ ω, latticePairing N (fun x => h V x ω) φ
    - latticePairing N (fun x => h T x ω) φ = ∑ x ∈ S, w x * Δ x ω from fun ω => congrFun eq ω]
  set τ := tau χ (V - T) with hτ
  have VT : 0 ≤ V - T := by linarith
  have τ0 : 0 ≤ τ := (K.tau _ VT).1
  have τN : τ ≤ N := S14_coupling_tau_le K VT Npos.le (by rw [← hV]; linarith)
  -- covariances of the increments
  have cov : ∀ x y, ∫ ω, Δ x ω * Δ y ω ∂P = ∫ t in Set.Ioc 0 τ, Klat χ t (x - y) / t := by
    intro x y
    have mV : V ∈ Set.Icc 0 (Vsc χ N) := ⟨V0, le_rfl⟩
    have mT : T ∈ Set.Icc 0 (Vsc χ N) := ⟨T0, TV⟩
    have pr : ∀ s ∈ Set.Icc 0 (Vsc χ N), ∀ r ∈ Set.Icc 0 (Vsc χ N),
        ∫ ω, h s x ω * h r y ω ∂P = ∫ t in Set.Ioc (tau χ (V - min s r)) N,
          Klat χ t (x - y) / t := fun s hs r hr => H.cov_h s hs r hr x y
    have int : ∀ s r, Integrable (fun ω => h s x ω * h r y ω) P := fun s r =>
      (memh s x).integrable_mul (memh r y)
    have e : (fun ω => Δ x ω * Δ y ω)
        = fun ω => (h V x ω * h V y ω - h V x ω * h T y ω)
          - (h T x ω * h V y ω - h T x ω * h T y ω) := by
      funext ω
      simp only [hΔ]
      ring
    have e1 : ∫ ω, (h V x ω * h V y ω - h V x ω * h T y ω)
          - (h T x ω * h V y ω - h T x ω * h T y ω) ∂P
        = (∫ ω, h V x ω * h V y ω ∂P - ∫ ω, h V x ω * h T y ω ∂P)
          - (∫ ω, h T x ω * h V y ω ∂P - ∫ ω, h T x ω * h T y ω ∂P) := by
      have a := integral_sub ((int V V).sub (int V T)) ((int T V).sub (int T T))
      have b := integral_sub (int V V) (int V T)
      have c := integral_sub (int T V) (int T T)
      simp only [Pi.sub_apply] at a
      rw [a, b, c]
    rw [e, e1, pr V mV V mV, pr V mV T mT, pr T mT V mV, pr T mT T mT,
      min_self, min_self, min_eq_right TV, min_eq_left TV, ← hτ, sub_self]
    have t00 : tau χ 0 = 0 := by
      have := (S14_coupling_tauV K (le_refl (0 : ℝ))).2
      rwa [K.V0] at this
    rw [t00, sub_self, sub_zero]
    have hu : Set.Ioc (0 : ℝ) N = Set.Ioc 0 τ ∪ Set.Ioc τ N :=
      (Set.Ioc_union_Ioc_eq_Ioc τ0 τN).symm
    have hi := S14_coupling_intK K (x - y) (le_refl (0 : ℝ)) Npos
    rw [hu] at hi
    have u := setIntegral_union (f := fun t => Klat χ t (x - y) / t) (μ := volume)
      (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi.left_of_union hi.right_of_union
    rw [← hu] at u
    rw [u]
    ring
  -- the bound on `τ`
  have τ4 : τ ^ 4 ≤ 1 + N ^ 4 * E * Real.exp (-(4 * T)) := by
    have pos : 0 ≤ N ^ 4 * E * Real.exp (-(4 * T)) := by positivity
    rcases le_or_gt τ 1 with h1 | h1
    · have := pow_le_one₀ (n := 4) τ0 h1
      linarith
    · have hdiv : ∀ t : ℝ, 1 ≤ t → C / t ^ 2 ≤ C := fun t ht =>
        calc C / t ^ 2 ≤ C / 1 := div_le_div_of_nonneg_left C0 one_pos (by nlinarith)
          _ = C := div_one _
      have a := (abs_le.mp ((K.Vlog τ h1.le).trans (hdiv _ h1.le))).1
      have b := (abs_le.mp ((K.Vlog N hN).trans (hdiv _ hN))).2
      have e : Vsc χ τ = V - T := (K.tau _ VT).2
      have l : Real.log τ ≤ Real.log N - T + 2 * C := by rw [e] at a; rw [← hV] at b; linarith
      have l4 : Real.log (τ ^ 4) ≤ Real.log (N ^ 4 * E * Real.exp (-(4 * T))) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_pow, Real.log_pow, hE, Real.log_exp, Real.log_exp]
        push_cast
        linarith
      have τp : 0 < τ := by linarith
      have := (Real.log_le_log_iff (pow_pos τp 4) (by positivity)).1 l4
      linarith
  -- the variance
  have var : ∫ ω, (∑ x ∈ S, w x * Δ x ω) ^ 2 ∂P
      = ∑ x ∈ S, ∑ y ∈ S, w x * w y * ∫ t in Set.Ioc 0 τ, Klat χ t (x - y) / t := by
    have int : ∀ x y, Integrable (fun ω => w x * w y * (Δ x ω * Δ y ω)) P := fun x y =>
      ((memΔ x).integrable_mul (memΔ y)).const_mul _
    have e : (fun ω => (∑ x ∈ S, w x * Δ x ω) ^ 2)
        = fun ω => ∑ x ∈ S, ∑ y ∈ S, w x * w y * (Δ x ω * Δ y ω) := by
      funext ω
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [e, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => int x y]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => int x y]
    exact Finset.sum_congr rfl fun y _ => by rw [integral_const_mul, cov]
  rw [var]
  have row := fun x => S14_coupling_rowsum K hR hrange hC3 C30 B0 S x τ0
  set Q : ℝ := G * (C3 + (C3 + B) * τ ^ 4) with hQ
  have Q0 : 0 ≤ Q := by
    have := pow_nonneg τ0 4
    positivity
  have wb : ∀ y, |w y| ≤ M / N ^ 4 := fun y => S14_coupling_w_abs Npos hM y
  have MN : 0 ≤ M / N ^ 4 := by positivity
  have step : ∀ x ∈ S, ∑ y ∈ S, w x * w y * (∫ t in Set.Ioc 0 τ, Klat χ t (x - y) / t)
      ≤ |w x| * (M / N ^ 4 * Q) := by
    intro x _
    have : ∀ y ∈ S, w x * w y * (∫ t in Set.Ioc 0 τ, Klat χ t (x - y) / t)
        ≤ |w x| * (M / N ^ 4 * |∫ t in Set.Ioc 0 τ, Klat χ t (x - y) / t|) := by
      intro y _
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (wb y) (abs_nonneg _)) (abs_nonneg _)
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (row x) MN) (abs_nonneg _)
  refine (Finset.sum_le_sum step).trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (S14_coupling_w_sum N hφ S)
    (mul_nonneg MN Q0)).trans ?_
  rw [← hI]
  have Qle : Q ≤ G * (C3 + (C3 + B)) + G * (C3 + B) * E * Real.exp (-(4 * T)) * N ^ 4 := by
    have := mul_le_mul_of_nonneg_left τ4 (show 0 ≤ C3 + B by linarith)
    refine (mul_le_mul_of_nonneg_left (add_le_add_right this C3) G0).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Qle MN) I0).trans ?_
  have N4 : 1 ≤ N ^ 4 := one_le_pow₀ hN
  have N40 : N ^ 4 ≠ 0 := by positivity
  refine le_of_eq ?_
  field_simp

/-- The pairing at a fixed time is Gaussian, with moments bounded uniformly in the mesh. -/
lemma S14_coupling_pairmom (K : S14_coupling_K χ B C) {φ : E4 → ℝ} (hφ : Integrable φ) {ρ : ℝ}
    (hsupp : ∀ z, φ z ≠ 0 → ‖z‖ ≤ ρ) {N : ℝ} (hN : 1 ≤ N) {T : ℝ} (T0 : 0 ≤ T)
    (TV : T ≤ Vsc χ N) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : ℝ → Z4 → Ω → ℝ}
    {Fl : Z4 → Ω → ℝ} (H : IsLatticeInput χ N P h Fl) :
    Integrable (fun ω => |latticePairing N (fun x => h T x ω) φ| ^ 12) P ∧
      ∫ ω, |latticePairing N (fun x => h T x ω) φ| ^ 12 ∂P
        ≤ (T * (∫ z, |φ z|) ^ 2) ^ 6 * S14_coupling_m12 := by
  have Npos : 0 < N := one_pos.trans_le hN
  have := H.gaussian.isProbabilityMeasure
  set S := S14_coupling_sites N ρ with hS
  set w := S14_coupling_w N φ with hw
  have eq : (fun ω => latticePairing N (fun x => h T x ω) φ) = fun ω => ∑ x ∈ S, w x * h T x ω := by
    funext ω
    exact S14_coupling_pair_sum Npos hφ hsupp _
  have g : HasGaussianLaw (fun ω => ∑ x ∈ S, w x * h T x ω) P := by
    have := S14_coupling_gsum H.gaussian (fun x : S => Sum.inl (T, (x : Z4))) (fun x => w x)
    refine this.congr (ae_of_all _ fun ω => ?_)
    exact Finset.sum_coe_sort S fun x => w x * h T x ω
  have c0 : ∫ ω, (∑ x ∈ S, w x * h T x ω) ∂P = 0 := by
    rw [integral_finsetSum _ fun x _ =>
      (((S14_coupling_gh H T x).memLp_two).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun x _ => by rw [integral_const_mul, H.centred_h, mul_zero]
  have sq : ∫ ω, (∑ x ∈ S, w x * h T x ω) ^ 2 ∂P ≤ (∑ x ∈ S, |w x| * √T) ^ 2 := by
    refine S14_coupling_sumSq S (fun x ω => h T x ω) (fun x _ => (S14_coupling_gh H T x).memLp_two)
      w (fun _ => √T) (fun _ _ => Real.sqrt_nonneg _) fun x _ _ => ?_
    rw [Real.sq_sqrt T0]
    have e : (fun ω => h T x ω ^ 2) = fun ω => h T x ω * h T x ω := funext fun ω => pow_two _
    rw [e, H.cov_h T ⟨T0, TV⟩ T ⟨T0, TV⟩]
    unfold covH
    rw [min_self, sub_self]
    have VT : 0 ≤ Vsc χ N - T := by linarith
    have τ0 := (K.tau _ VT).1
    have τN : tau χ (Vsc χ N - T) ≤ N := S14_coupling_tau_le K VT Npos.le (by linarith)
    change ∫ t in Set.Ioc (tau χ (Vsc χ N - T)) N, Klat χ t 0 / t ≤ T
    rw [S14_coupling_int0 K τ0 τN Npos, (K.tau _ VT).2]
    linarith
  have sq' : ∫ ω, (∑ x ∈ S, w x * h T x ω) ^ 2 ∂P ≤ T * (∫ z, |φ z|) ^ 2 := by
    refine sq.trans ?_
    rw [← Finset.sum_mul, mul_pow, Real.sq_sqrt T0, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (S14_coupling_w_sum N hφ S) 2) T0
  have p := S14_coupling_pow12 g c0
  have e2 : (fun ω => |latticePairing N (fun x => h T x ω) φ| ^ 12)
      = fun ω => |∑ x ∈ S, w x * h T x ω| ^ 12 :=
    funext fun ω => by rw [congrFun eq ω]
  rw [e2]
  refine ⟨p.1, ?_⟩
  rw [p.2]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) sq' 6) S14_coupling_m12_nonneg

/-- Almost sure convergence with a uniform twelfth moment gives convergence in `L²`. -/
lemma S14_coupling_L2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {M : ℝ} (fm : ∀ n, AEStronglyMeasurable (f n) P)
    (hf : ∀ᶠ n in atTop, Integrable (fun ω => |f n ω| ^ 12) P ∧ ∫ ω, |f n ω| ^ 12 ∂P ≤ M)
    (lim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => eLpNorm (fun ω => f n ω - g ω) 2 P) atTop (𝓝 0) := by
  have gm : AEStronglyMeasurable g P := aestronglyMeasurable_of_tendsto_ae atTop fm lim
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hf
  have M0 : 0 ≤ M := (integral_nonneg fun _ => by positivity).trans (hn0 n0 le_rfl).2
  -- the limit has the same bound
  have gint : Integrable (fun ω => |g ω| ^ 12) P ∧ ∫ ω, |g ω| ^ 12 ∂P ≤ M := by
    have meas : AEStronglyMeasurable (fun ω => |g ω| ^ 12) P :=
      (continuous_abs.pow 12).comp_aestronglyMeasurable gm
    have bnd : ∫⁻ ω, ENNReal.ofReal (|g ω| ^ 12) ∂P ≤ ENNReal.ofReal M := by
      have le : ∫⁻ ω, ENNReal.ofReal (|g ω| ^ 12) ∂P
          ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (|f (n + n0) ω| ^ 12) ∂P) atTop := by
        refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (lintegral_liminf_le' fun n =>
          (((continuous_abs.pow 12).comp_aestronglyMeasurable (fm _)).aemeasurable).ennreal_ofReal)
        filter_upwards [lim] with ω hω
        refine (Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)).symm
        exact ((hω.comp (tendsto_add_atTop_nat n0)).abs).pow 12
      refine le.trans (liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall
        fun n => ?_)))
      obtain ⟨i, b⟩ := hn0 (n + n0) (by omega)
      rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _ => by positivity)]
      exact ENNReal.ofReal_le_ofReal b
    have nn : 0 ≤ᵐ[P] fun ω => |g ω| ^ 12 := ae_of_all _ fun _ => by positivity
    have int : Integrable (fun ω => |g ω| ^ 12) P :=
      (lintegral_ofReal_ne_top_iff_integrable meas nn).1
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top bnd)
    refine ⟨int, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal int nn] at bnd
    exact (ENNReal.ofReal_le_ofReal_iff M0).1 bnd
  set D : ℕ → Ω → ℝ := fun n ω => (f n ω - g ω) ^ 2 with hD
  have Dm : ∀ n, AEStronglyMeasurable (D n) P := fun n => ((fm n).sub gm).pow 2
  have six : ∀ n ω, D n ω ^ 6 ≤ 2 ^ 11 * (|f n ω| ^ 12 + |g ω| ^ 12) := by
    intro n ω
    have e : D n ω ^ 6 = |f n ω - g ω| ^ 12 := by
      rw [hD, ← pow_mul, show 2 * 6 = 12 by norm_num, Even.pow_abs (by decide)]
    rw [e]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 12).trans ?_
    exact add_pow_le (abs_nonneg _) (abs_nonneg _) 12
  have D6 : ∀ n, n0 ≤ n → Integrable (fun ω => D n ω ^ 6) P ∧ ∫ ω, D n ω ^ 6 ∂P ≤ 2 ^ 12 * M := by
    intro n hn
    obtain ⟨i, b⟩ := hn0 n hn
    have dom : Integrable (fun ω => 2 ^ 11 * (|f n ω| ^ 12 + |g ω| ^ 12)) P :=
      (i.add gint.1).const_mul _
    have int : Integrable (fun ω => D n ω ^ 6) P := by
      refine dom.mono' ((Dm n).pow 6) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact six n ω
    refine ⟨int, (integral_mono int dom (six n)).trans ?_⟩
    rw [integral_const_mul, integral_add i gint.1]
    have := gint.2
    have e : (2 : ℝ) ^ 12 * M = 2 ^ 11 * (M + M) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (add_le_add b this) (by positivity)
  have Dint : ∀ n, n0 ≤ n → Integrable (D n) P := by
    intro n hn
    refine ((D6 n hn).1.add (integrable_const 1)).mono' (Dm n) (ae_of_all _ fun ω => ?_)
    have d0 : 0 ≤ D n ω := sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg d0]
    change D n ω ≤ D n ω ^ 6 + 1
    rcases le_total (D n ω) 1 with h | h
    · linarith [pow_nonneg d0 6]
    · linarith [le_self_pow₀ h (show (6 : ℕ) ≠ 0 by norm_num)]
  have key : Tendsto (fun n => ∫ ω, D n ω ∂P) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h5 : Tendsto (fun L : ℝ => 2 ^ 12 * M / L ^ 5) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
    obtain ⟨L, hL, L0⟩ := ((h5.eventually (eventually_lt_nhds (half_pos hε))).and
      (eventually_gt_atTop 0)).exists
    have mn : ∀ n, AEStronglyMeasurable (fun ω => min (D n ω) L) P := fun n =>
      (continuous_id.min continuous_const).comp_aestronglyMeasurable (Dm n)
    have mb : ∀ n ω, ‖min (D n ω) L‖ ≤ L := fun n ω => by
      have d0 : 0 ≤ D n ω := sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min d0 L0.le)]
      exact min_le_right _ _
    have trunc : Tendsto (fun n => ∫ ω, min (D n ω) L ∂P) atTop (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => L) mn (integrable_const _)
        (fun n => ae_of_all _ (mb n)) ?_
      filter_upwards [lim] with ω hω
      have : Tendsto (fun n => D n ω) atTop (𝓝 0) := by
        have := (hω.sub_const (g ω)).pow 2
        simpa using this
      have m := this.min (tendsto_const_nhds (x := L))
      rwa [min_eq_left L0.le] at m
    rw [integral_zero] at trunc
    filter_upwards [trunc.eventually (eventually_lt_nhds (half_pos hε)), eventually_ge_atTop n0]
      with n hn nn
    have mint : Integrable (fun ω => min (D n ω) L) P :=
      (integrable_const L).mono' (mn n) (ae_of_all _ (mb n))
    have le : ∫ ω, D n ω ∂P ≤ ∫ ω, min (D n ω) L + D n ω ^ 6 / L ^ 5 ∂P := by
      refine integral_mono (Dint n nn) (mint.add ((D6 n nn).1.div_const _)) fun ω => ?_
      have d0 : 0 ≤ D n ω := sq_nonneg _
      change D n ω ≤ min (D n ω) L + D n ω ^ 6 / L ^ 5
      rcases le_total (D n ω) L with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right h]
        have : D n ω ≤ D n ω ^ 6 / L ^ 5 := by
          rw [le_div_iff₀ (pow_pos L0 5), pow_succ' (D n ω) 5]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ L0.le h 5) d0
        linarith [L0.le]
    rw [integral_add mint ((D6 n nn).1.div_const _), integral_div] at le
    have b : (∫ ω, D n ω ^ 6 ∂P) / L ^ 5 ≤ 2 ^ 12 * M / L ^ 5 :=
      div_le_div_of_nonneg_right (D6 n nn).2 (by positivity)
    have i0 : 0 ≤ ∫ ω, D n ω ∂P := integral_nonneg fun _ => sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg i0]
    linarith
  have conv : ∀ᶠ n in atTop, eLpNorm (fun ω => f n ω - g ω) 2 P
      = ENNReal.ofReal ((∫ ω, D n ω ∂P) ^ ((2 : ℝ)⁻¹)) := by
    filter_upwards [eventually_ge_atTop n0] with n hn
    have mem : MemLp (fun ω => f n ω - g ω) 2 P :=
      (memLp_two_iff_integrable_sq ((fm n).sub gm)).2 (Dint n hn)
    rw [mem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs, hD]
  have t : Tendsto (fun n => ENNReal.ofReal ((∫ ω, D n ω ∂P) ^ ((2 : ℝ)⁻¹))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (key.rpow_const (p := (2 : ℝ)⁻¹) (Or.inr (by norm_num)))
    simpa [Real.zero_rpow] using this
  exact t.congr' (conv.mono fun n hn => hn.symm)

end D4
