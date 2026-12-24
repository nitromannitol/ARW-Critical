/-
The theorem on a point source for activated random walk, from the finiteness of the stabilization,
the inner ball near the origin, the absence of long paths, the convergence of the killed odometer
and the profile.
-/
import ArwPoint.MainAsmAux
import ArwPoint.InterpProps

open Filter MeasureTheory ArwMonotonicity ArwDensity ArwStacks
open scoped ENNReal Topology

namespace ArwPoint

variable {d : ℕ} [NeZero d] {lam : ℝ}

/-- The jump odometer of the lattice, where the odometer is that of a finite set. -/
private lemma jumps_eq_of_odometer (n : ℕ) (ins : Site d → ℕ → Instr d) (Q : Finset (Site d))
    (x : Site d) (h : odometer d (source d n ins) x = odoV d Q (source d n ins) x) :
    jumps d n ins x = (arwModel d lam).jumps Q (Pi.single 0 n) ins x := by
  change _ = if odoV d Q (source d n ins) x = ⊤ then ⊤
    else (jumpsOut d (source d n ins) x (odoV d Q (source d n ins) x).toNat : ℕ∞)
  unfold jumps
  rw [h]

private lemma odometer_ne_zero_of_jumps (Q : Finset (Site d)) (n : ℕ) (ins : Site d → ℕ → Instr d)
    (x : Site d) (h : (arwModel d lam).jumps Q (Pi.single 0 n) ins x ≠ 0) :
    odometer d (source d n ins) x ≠ 0 := by
  intro h0
  have hQ : odoV d Q (source d n ins) x = 0 :=
    le_antisymm (h0 ▸ le_iSup (fun V => odoV d V (source d n ins) x) Q) zero_le
  apply h
  change (if odoV d Q (source d n ins) x = ⊤ then ⊤
    else (jumpsOut d (source d n ins) x (odoV d Q (source d n ins) x).toNat : ℕ∞)) = 0
  rw [hQ]
  simp [jumpsOut]

/-- The stabilization of a point source has finite range and a finite odometer. -/
private lemma ae_finite_source (hfin : FiniteC) (hd : 2 ≤ d) (hlam : 0 < lam) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hρ0 : 0 < ρ) (hconc : Concentrates d (arwModel d lam).nu ρ)
    (n : ℕ) : ∀ᵐ ins ∂instrMeasure d lam,
      (visited d n ins).Finite ∧ ∀ x, jumps d n ins x ≠ ⊤ := by
  filter_upwards [hfin d hd lam hlam ρ hρ hρ0 hconc n] with ins ⟨L, hL⟩
  have e : ∀ x, odometer d (source d n ins) x = odoV d (nbox 0 L) (source d n ins) x :=
    fun x => odometer_eq_odoV fun W hW => (hL W hW x).1
  refine ⟨(nbox (0 : Site d) L).finite_toSet.subset fun x hx => ?_, fun x => ?_⟩
  · by_contra h
    exact hx (by rw [e, odoV_eq_zero_of_notMem _ h])
  · have : odometer d (source d n ins) x ≠ ⊤ := by
      rw [e]
      exact (hL _ subset_rfl x).2
    unfold jumps
    rw [ite_eq_right this]
    exact ENat.natCast_ne_top _

/-- No particle leaves a large box: except on an event of exponentially small probability the
odometer of the lattice is that of the box, and it vanishes outside the radius `r2 R`. -/
private lemma noExit_tail (hcross : NoCrossC) (hne : NoExit) (hbox : BoxFiniteC) (hd : 2 ≤ d)
    (hlam : 0 < lam) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hρ0 : 0 < ρ)
    (hconc : Concentrates d (arwModel d lam).nu ρ) (r1 r2 : ℝ) (h1 : critRad d ρ < r1)
    (h12 : r1 < r2) (K : ℕ) (hK : 2 * critRad d ρ + 4 < K) (hK2 : r2 < K) :
    RootSmall d fun n => instrMeasure d lam {ins | ¬ ∀ x,
      odometer d (source d n ins) x = odoV d (nbox 0 (K * intRoot d n)) (source d n ins) x ∧
      odoV d (nbox 0 (K * intRoot d n)) (source d n ins) x ≠ ⊤ ∧
      (r2 * intRoot d n ≤ ‖toE d x‖ →
        odoV d (nbox 0 (K * intRoot d n)) (source d n ins) x = 0)} := by
  have hd0 : d ≠ 0 := NeZero.ne d
  refine RootSmall.of_expSmall hd0 (hcross d hd lam hlam ρ hρ hρ0 hconc r1 r2 h1 h12 K hK hK2) ?_
  filter_upwards [(tendsto_intRoot hd0).eventually_ge_atTop 1] with n hR
  refine measure_mono_ae ?_
  filter_upwards [hbox d (by omega) lam hlam (nbox 0 (K * intRoot d n)) (Pi.single 0 n)] with ins hins
  intro hbad
  by_contra hE
  apply hbad
  have hfinV : ∀ x, odoV d (nbox 0 (K * intRoot d n)) (Pi.single 0 n, ins) x ≠ ⊤ := hins.2
  have hno : ∀ y, r2 * intRoot d n ≤ ‖toE d y‖ → ¬ (0 < partCount d (Pi.single 0 n, ins) (fun z =>
        (odoV d (nbox (0 : Site d) (K * intRoot d n)) (Pi.single 0 n, ins) z).toNat) y
      ∨ 1 ≤ (arwModel d lam).jumps (nbox (0 : Site d) (K * intRoot d n)) (Pi.single 0 n) ins y) :=
    fun y hy h => hE ⟨n, intRoot_pow_le hd0 n, lt_intRoot_pow hd0 n, y, hy, h⟩
  have hfar : ∀ y ∉ nbox (0 : Site d) (K * intRoot d n), r2 * intRoot d n ≤ ‖toE d y‖ := by
    intro y hy
    have h := lt_norm_of_notMem_nbox hy
    push_cast at h
    have : r2 * intRoot d n ≤ K * intRoot d n :=
      mul_le_mul_of_nonneg_right hK2.le (Nat.cast_nonneg _)
    linarith
  have h0V : (0 : Site d) ∈ nbox (0 : Site d) (K * intRoot d n) := by
    simp [nbox]
    positivity
  have hz : ∀ x ∉ nbox (0 : Site d) (K * intRoot d n), (Pi.single 0 n : Site d → ℕ) x = 0 :=
    fun x hx => Pi.single_eq_of_ne (fun h : x = 0 => hx (h ▸ h0V)) _
  have hW : ∀ W, nbox (0 : Site d) (K * intRoot d n) ⊆ W → ∀ x, odoV d W (Pi.single 0 n, ins) x
      = odoV d (nbox 0 (K * intRoot d n)) (Pi.single 0 n, ins) x :=
    fun W hW => hne d _ W hW _ ins hz hfinV fun x hx => Nat.eq_zero_of_not_pos fun h => hno x (hfar x hx) (Or.inl h)
  intro x
  refine ⟨odometer_eq_odoV (B := nbox 0 (K * intRoot d n)) fun W h => hW W h x, hfinV x,
    fun hx => ?_⟩
  by_contra h
  refine hno x hx ((used_count_or_jump _ (Pi.single 0 n, ins) hfinV x h).imp_right fun h' => ?_)
  change (1 : ℕ∞) ≤ if odoV d (nbox 0 (K * intRoot d n)) (Pi.single 0 n, ins) x = ⊤ then ⊤ else _
  rw [ite_eq_right (hfinV x)]
  exact_mod_cast h'

omit [NeZero d] in
private lemma critRad_pos {ρ : ℝ} (hρ0 : 0 < ρ) : 0 < critRad d ρ :=
  Real.rpow_pos_of_pos (mul_pos (ENNReal.toReal_pos
    (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne) hρ0) _

omit [NeZero d] in
private lemma norm_scaled (R : ℕ) (y : Site d) : ‖scaled R y‖ = ‖toE d y‖ / R := by
  have : scaled R y = (R : ℝ)⁻¹ • toE d y := by
    ext i
    simp [scaled, toE, div_eq_inv_mul]
  rw [this, norm_smul, norm_inv, RCLike.norm_natCast, inv_mul_eq_div]

/-- The inner ball: a small ball around the origin is visited by the walks, the rest of the ball
by the convergence of the killed odometer to a positive profile. -/
private lemma inner_tail (hsmall : SmallBallC) (hkill : KilledC) (hprof : ProfileSolvesC)
    (hd : 2 ≤ d) (hlam : 0 < lam) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hρ0 : 0 < ρ)
    (hconc : Concentrates d (arwModel d lam).nu ρ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    RootSmall d fun n => instrMeasure d lam {ins | ¬ latticeBall d
      ((n : ℝ) ^ ((d : ℝ)⁻¹) * critRad d ρ * (1 - ε) ^ ((d : ℝ)⁻¹)) ⊆ visited d n ins} := by
  have hd0 : d ≠ 0 := NeZero.ne d
  have hrad : 0 < critRad d ρ := critRad_pos hρ0
  obtain ⟨r, hr⟩ : ∃ r, r = critRad d ρ * (1 - ε) ^ ((d : ℝ)⁻¹) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ mul_pos hrad (Real.rpow_pos_of_pos (by linarith) _)
  have hrr : r < critRad d ρ := hr ▸ mul_lt_of_lt_one_right hrad
    (Real.rpow_lt_one (by linarith) (by linarith)
      (inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd0))))
  obtain ⟨s, hrs, hsr⟩ := exists_between hrr
  obtain ⟨b, hb, hball⟩ := hsmall d hd lam hlam ρ hρ0 hρ.2
  obtain ⟨b', hb'⟩ : ∃ b', b' = min b r := ⟨_, rfl⟩
  have hb0 : 0 < b' := hb' ▸ lt_min hb hr0
  have hbr : b' ≤ r := hb' ▸ min_le_right _ _
  obtain ⟨Ks, hKsdef⟩ : ∃ Ks : Set (E d), Ks = Metric.closedBall 0 s \ Metric.ball 0 (b' / 3) :=
    ⟨_, rfl⟩
  have hKs : IsCompact Ks := hKsdef ▸ (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have h0 : (0 : E d) ∉ Ks := fun h => by
    rw [hKsdef] at h
    exact h.2 (Metric.mem_ball_self (by positivity))
  have hKne : ∀ x ∈ Ks, x ≠ 0 := fun x hx h => h0 (h ▸ hx)
  obtain ⟨-, hcont, -, hpos, -⟩ := hprof d hd ρ hρ0
  obtain ⟨δ, hδ, hmin⟩ := hKs.exists_forall_le' (f := profile d ρ) (a := 0) (hcont.mono hKne)
    fun x hx => by
      refine hpos x (hKne x hx) (lt_of_le_of_lt ?_ hsr)
      rw [hKsdef] at hx
      exact mem_closedBall_zero_iff.1 hx.1
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * critRad d ρ + 4)
  obtain ⟨c, hc, C, hkc⟩ := hkill d hd lam hlam ρ hρ hρ0 hconc K hK Ks hKs h0 (δ / 2) (half_pos hδ)
  have hP : RootSmall d fun n => instrMeasure d lam {ins | ∃ x ∈ Ks, δ / 2 <
      |interp (fun z => (((arwModel d lam).jumps (nbox 0 (K * intRoot d n)) (Pi.single 0 n) ins
        z).toNat : ℝ)) (intRoot d n) x / (intRoot d n : ℝ) ^ 2 - profile d ρ x|} :=
    ⟨c, hc, C, (eventually_ge_atTop 1).mono fun n hn => hkc n hn⟩
  have hQ : RootSmall d fun n => instrMeasure d lam {ins | ∃ m : ℕ, intRoot d n ^ d ≤ m ∧
      m < (intRoot d n + 1) ^ d ∧ ∃ x : Site d, (supNorm x : ℝ) ≤ b' * intRoot d n / 2 ∧
        (arwModel d lam).jumps (nbox (0 : Site d) ⌊b' * intRoot d n⌋₊) (Pi.single 0 m) ins x = 0} :=
    RootSmall.of_expSmall hd0 (hball b' hb0 (hb' ▸ min_le_left _ _))
      (Eventually.of_forall fun _ => le_rfl)
  refine hP.add hQ ?_
  have htend : Tendsto (fun n => (intRoot d n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_intRoot hd0)
  filter_upwards [htend.eventually_ge_atTop 1, htend.eventually_ge_atTop (r / (s - r))]
    with n hR1 hR2
  refine (measure_mono fun ins hbad => ?_).trans (measure_union_le _ _)
  by_contra h
  rw [Set.mem_union, not_or] at h
  apply hbad
  intro y hy
  have hRpos : (0 : ℝ) < intRoot d n := by linarith
  rcases le_or_gt ‖toE d y‖ (b' * intRoot d n / 2) with hy' | hy'
  · apply odometer_ne_zero_of_jumps (lam := lam) (nbox 0 ⌊b' * intRoot d n⌋₊)
    intro h0'
    exact h.2 ⟨n, intRoot_pow_le hd0 n, lt_intRoot_pow hd0 n, y,
      (supNorm_le_norm y).trans hy', h0'⟩
  · have hx := norm_scaled (intRoot d n) y
    have hxK : scaled (intRoot d n) y ∈ Ks := by
      rw [hKsdef]
      refine ⟨mem_closedBall_zero_iff.2 ?_, fun hmem => ?_⟩
      · rw [hx, div_le_iff₀ hRpos]
        have h1 : ‖toE d y‖ ≤ (n : ℝ) ^ ((d : ℝ)⁻¹) * r := by
          rw [hr, ← mul_assoc]
          exact hy
        have h2 : (n : ℝ) ^ ((d : ℝ)⁻¹) * r ≤ (intRoot d n + 1) * r :=
          mul_le_mul_of_nonneg_right (lt_intRoot_add_one d n).le hr0.le
        have h3 : r ≤ intRoot d n * (s - r) := (div_le_iff₀ (sub_pos.2 hrs)).1 hR2
        linarith
      · rw [mem_ball_zero_iff, hx, div_lt_iff₀ hRpos] at hmem
        have := mul_pos hb0 hRpos
        linarith
    have hR : 1 ≤ intRoot d n := by exact_mod_cast hR1
    have hclose := not_lt.1 fun hlt => h.1 ⟨_, hxK, hlt⟩
    rw [(InterpProps_holds d _ _ hR).2.1 y] at hclose
    apply odometer_ne_zero_of_jumps (lam := lam) (nbox 0 (K * intRoot d n))
    intro h0'
    rw [h0', ENat.toNat_zero, Nat.cast_zero, zero_div, zero_sub, abs_neg] at hclose
    have := hmin _ hxK
    rw [abs_of_nonneg (by linarith)] at hclose
    linarith

/-- The outer ball. -/
private lemma outer_tail (hcross : NoCrossC) (hne : NoExit) (hbox : BoxFiniteC) (hd : 2 ≤ d)
    (hlam : 0 < lam) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hρ0 : 0 < ρ)
    (hconc : Concentrates d (arwModel d lam).nu ρ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    RootSmall d fun n => instrMeasure d lam {ins | ¬ visited d n ins ⊆ latticeBall d
      ((n : ℝ) ^ ((d : ℝ)⁻¹) * critRad d ρ * (1 + ε) ^ ((d : ℝ)⁻¹))} := by
  have hd0 : d ≠ 0 := NeZero.ne d
  have hrad : 0 < critRad d ρ := critRad_pos hρ0
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd0
  have hgt : 1 < (1 + ε) ^ ((d : ℝ)⁻¹) := Real.one_lt_rpow (by linarith) (inv_pos.2 (by linarith))
  have hlt : (1 + ε) ^ ((d : ℝ)⁻¹) < 2 := lt_of_le_of_lt
    (Real.rpow_le_self_of_one_le (by linarith) (inv_le_one_of_one_le₀ hdR)) (by linarith)
  obtain ⟨s, hs⟩ : ∃ s, s = critRad d ρ * (1 + ε) ^ ((d : ℝ)⁻¹) := ⟨_, rfl⟩
  have hrs : critRad d ρ < s := hs ▸ lt_mul_of_one_lt_right hrad hgt
  have hs2 : s < 2 * critRad d ρ := by
    rw [hs, mul_comm 2]
    exact mul_lt_mul_of_pos_left hlt hrad
  obtain ⟨r1, h1, h1s⟩ := exists_between hrs
  obtain ⟨r2, h12, h2s⟩ := exists_between h1s
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * critRad d ρ + 4)
  obtain ⟨c, hc, C, h⟩ := noExit_tail hcross hne hbox hd hlam ρ hρ hρ0 hconc r1 r2 h1 h12 K hK
    (by linarith)
  refine ⟨c, hc, C, h.mono fun n hn => le_trans (measure_mono ?_) hn⟩
  intro ins hbad hgood
  refine hbad fun y hy => ?_
  change ‖toE d y‖ ≤ _
  by_contra hfar
  have h2 : r2 * intRoot d n ≤ ‖toE d y‖ := by
    have : r2 * intRoot d n ≤ s * (n : ℝ) ^ ((d : ℝ)⁻¹) :=
      mul_le_mul h2s.le (intRoot_le d n) (Nat.cast_nonneg _) (hrad.trans hrs).le
    have e : s * (n : ℝ) ^ ((d : ℝ)⁻¹)
        = (n : ℝ) ^ ((d : ℝ)⁻¹) * critRad d ρ * (1 + ε) ^ ((d : ℝ)⁻¹) := by
      rw [hs]
      ring
    linarith [not_le.1 hfar]
  apply hy
  rw [(hgood y).1]
  exact (hgood y).2.2 h2

/-- From the rescaling by `R` to the rescaling by `a`. -/
private lemma rescale_est {v F G a R M δ : ℝ} (h1 : |v - G| ≤ δ / 4) (h2 : |G - F| ≤ δ / 4)
    (hF : |F| ≤ M) (hR : 0 < R) (hRa : R ≤ a) (haR : a ≤ R + 1) (hM : 4 * M ≤ δ * R) : |v * R ^ 2 / a ^ 2 - F| ≤ δ := by
  have ha : 0 < a := hR.trans_le hRa
  obtain ⟨q, hq⟩ : ∃ q, q = R ^ 2 / a ^ 2 := ⟨_, rfl⟩
  have hq1 : q ≤ 1 := hq ▸ (div_le_one (by positivity)).2 (pow_le_pow_left₀ hR.le hRa 2)
  have hq0 : 0 ≤ q := hq ▸ by positivity
  have hq2 : 1 - q ≤ 2 / R := by
    have e : (1 - q) * R = (a - R) * ((a + R) * R) / a ^ 2 := by
      rw [hq]
      field_simp
      ring
    rw [le_div_iff₀ hR, e, div_le_iff₀ (by positivity)]
    have h3 : (a - R) * ((a + R) * R) ≤ 1 * (2 * a ^ 2) :=
      mul_le_mul (by linarith) (by nlinarith) (by positivity) zero_le_one
    linarith
  have e : v * R ^ 2 / a ^ 2 - F = (v - F) * q - F * (1 - q) := by
    rw [hq]
    ring
  have hvF : |v - F| ≤ δ / 2 := by
    have := abs_sub_le v G F
    linarith
  have h3 : |v - F| * q ≤ δ / 2 := (mul_le_of_le_one_right (abs_nonneg _) hq1).trans hvF
  have h4 : |F| * (1 - q) ≤ δ / 2 := by
    refine (mul_le_mul hF hq2 (sub_nonneg.2 hq1) ((abs_nonneg _).trans hF)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hR]
    linarith
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg (sub_nonneg.2 hq1)]
  linarith

omit [NeZero d] in
private lemma norm_le_card_mul (w : E d) (A : ℝ) (h : ∀ i, |w i| ≤ A) : ‖w‖ ≤ d * A := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => A) fun i _ => ?_).trans_eq
    (by simp))
  rw [norm_smul, OrthonormalBasis.norm_eq_one, mul_one, EuclideanSpace.basisFun_repr,
    Real.norm_eq_abs]
  exact h i

omit [NeZero d] in
/-- The point of the rescaled lattice next to `x`. -/
private lemma norm_scaled_latticePt_sub (n : ℕ) (x : E d) (B : ℝ) (hx : ‖x‖ ≤ B)
    (hR : (1 : ℝ) ≤ intRoot d n) :
    ‖scaled (intRoot d n) (latticePt d n x) - x‖ ≤ d * ((B + 1) / intRoot d n) := by
  have hRpos : (0 : ℝ) < intRoot d n := by linarith
  refine norm_le_card_mul _ _ fun i => ?_
  have e : (scaled (intRoot d n) (latticePt d n x) - x) i
      = ((⌊(n : ℝ) ^ ((d : ℝ)⁻¹) * x i⌋ : ℝ) - intRoot d n * x i) / intRoot d n := by
    change (⌊(n : ℝ) ^ ((d : ℝ)⁻¹) * x i⌋ : ℝ) / intRoot d n - x i = _
    field_simp
  rw [e, abs_div, abs_of_pos hRpos]
  refine div_le_div_of_nonneg_right ?_ hRpos.le
  have hxi : |x i| ≤ B := (PiLp.norm_apply_le x i).trans hx
  have h1 : |(⌊(n : ℝ) ^ ((d : ℝ)⁻¹) * x i⌋ : ℝ) - (n : ℝ) ^ ((d : ℝ)⁻¹) * x i| ≤ 1 := by
    rw [abs_sub_comm, Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  have h2 : |(n : ℝ) ^ ((d : ℝ)⁻¹) * x i - intRoot d n * x i| ≤ |x i| := by
    rw [← sub_mul, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
    · linarith [intRoot_le d n]
    · linarith [lt_intRoot_add_one d n]
  have := abs_sub_le (⌊(n : ℝ) ^ ((d : ℝ)⁻¹) * x i⌋ : ℝ) ((n : ℝ) ^ ((d : ℝ)⁻¹) * x i)
    (intRoot d n * x i)
  linarith

/-- The convergence of the odometer of the lattice on a compact set away from the origin. -/
private lemma odometer_tail (hcross : NoCrossC) (hkill : KilledC) (hprof : ProfileSolvesC)
    (hne : NoExit) (hbox : BoxFiniteC) (hd : 2 ≤ d) (hlam : 0 < lam) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hρ0 : 0 < ρ) (hconc : Concentrates d (arwModel d lam).nu ρ)
    (Ks : Set (E d)) (hKs : IsCompact Ks) (h0 : (0 : E d) ∉ Ks) (δ : ℝ) (hδ : 0 < δ) :
    RootSmall d fun n => instrMeasure d lam {ins | ∃ x ∈ Ks, δ <
      |((jumps d n ins (latticePt d n x)).toNat : ℝ) / (n : ℝ) ^ ((2 : ℝ) / d)
        - profile d ρ x|} := by
  have hd0 : d ≠ 0 := NeZero.ne d
  have hrad : 0 < critRad d ρ := critRad_pos hρ0
  obtain ⟨r, hr, hfar⟩ := hKs.exists_forall_le' (f := fun x => ‖x‖) (a := 0)
    continuous_norm.continuousOn fun x hx => norm_pos_iff.2 fun h => h0 (h ▸ hx)
  obtain ⟨E1, hE1def⟩ : ∃ E1, E1 = Metric.cthickening (r / 2) Ks := ⟨_, rfl⟩
  have hE1 : IsCompact E1 := hE1def ▸ hKs.cthickening
  have h0E : (0 : E d) ∉ E1 := by
    rw [hE1def, hKs.cthickening_eq_biUnion_closedBall (by positivity)]
    simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_zero_left, not_exists]
    intro x hx h
    linarith [hfar x hx]
  have hE1ne : ∀ x ∈ E1, x ≠ 0 := fun x hx h => h0E (h ▸ hx)
  obtain ⟨-, hcont, -⟩ := hprof d hd ρ hρ0
  have hcE := hcont.mono hE1ne
  obtain ⟨M, hM⟩ := hE1.exists_bound_of_continuousOn hcE
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
    (hE1.uniformContinuousOn_of_continuous hcE) (δ / 4) (by positivity)
  obtain ⟨B, hB⟩ := hKs.isBounded.exists_norm_le
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * critRad d ρ + 4)
  obtain ⟨c, hc, C, hkc⟩ := hkill d hd lam hlam ρ hρ hρ0 hconc K hK E1 hE1 h0E (δ / 4)
    (by positivity)
  have hP : RootSmall d fun n => instrMeasure d lam {ins | ∃ x ∈ E1, δ / 4 <
      |interp (fun z => (((arwModel d lam).jumps (nbox 0 (K * intRoot d n)) (Pi.single 0 n) ins
        z).toNat : ℝ)) (intRoot d n) x / (intRoot d n : ℝ) ^ 2 - profile d ρ x|} :=
    ⟨c, hc, C, (eventually_ge_atTop 1).mono fun n hn => hkc n hn⟩
  have hQ := noExit_tail hcross hne hbox hd hlam ρ hρ hρ0 hconc (critRad d ρ + 1)
    (critRad d ρ + 2) (by linarith) (by linarith) K hK (by linarith)
  refine hP.add hQ ?_
  have htend : Tendsto (fun n => (intRoot d n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_intRoot hd0)
  obtain ⟨m, hm⟩ : ∃ m, m = min (η / 2) (r / 2) := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ lt_min (by positivity) (by positivity)
  filter_upwards [htend.eventually_ge_atTop 1, htend.eventually_ge_atTop (d * (B + 1) / m),
    htend.eventually_ge_atTop (4 * M / δ)] with n hR1 hR2 hR3
  refine (measure_mono fun ins hbad => ?_).trans (measure_union_le _ _)
  by_contra h
  rw [Set.mem_union, not_or] at h
  have hgood := not_not.1 h.2
  obtain ⟨x, hx, hlt⟩ := hbad
  refine absurd hlt (not_lt.2 ?_)
  have hRpos : (0 : ℝ) < intRoot d n := by linarith
  have hR : 1 ≤ intRoot d n := by exact_mod_cast hR1
  have hzx : ‖scaled (intRoot d n) (latticePt d n x) - x‖ ≤ m := by
    refine (norm_scaled_latticePt_sub n x B (hB x hx) hR1).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hRpos, mul_comm m]
    exact (div_le_iff₀ hm0).1 hR2
  have hxE : x ∈ E1 := hE1def ▸ Metric.self_subset_cthickening _ hx
  have hzE : scaled (intRoot d n) (latticePt d n x) ∈ E1 :=
    hE1def ▸ Metric.mem_cthickening_of_dist_le _ x _ _ hx
      (by rw [dist_eq_norm]; exact hzx.trans (hm ▸ min_le_right _ _))
  have h2 : |profile d ρ (scaled (intRoot d n) (latticePt d n x)) - profile d ρ x| ≤ δ / 4 := by
    rw [← Real.dist_eq]
    refine (huc _ hzE x hxE ?_).le
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hzx.trans (hm ▸ min_le_left _ _)) (by linarith)
  have h1 := not_lt.1 fun hlt => h.1 ⟨_, hzE, hlt⟩
  rw [(InterpProps_holds d _ _ hR).2.1] at h1
  rw [jumps_eq_of_odometer (lam := lam) n ins _ _ (hgood (latticePt d n x)).1, rpow_two_div]
  have h3 := rescale_est h1 h2 (M := M) (by rw [← Real.norm_eq_abs]; exact hM x hxE) hRpos
    (intRoot_le d n) (lt_intRoot_add_one d n).le
    (by rw [mul_comm δ]; exact (div_le_iff₀ hδ).1 hR3)
  rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hRpos.ne')] at h3

/-- **The theorem on a point source for activated random walk**, from the pieces. -/
theorem MainAsm_holds : MainAsm := by
  intro hfin hsmall hcross hkill hprof hne hbox d _ hd lam hlam hρ0 hρ1 hconc
  have h0ρ : (0 : ℝ) < rhoC d lam := by exact_mod_cast hρ0
  have hρ : (rhoC d lam : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨h0ρ.le, by exact_mod_cast hρ1⟩
  have : IsProbabilityMeasure (instrMeasure d lam) := by
    have := isProbabilityMeasure_instrLaw d lam (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) hlam
    unfold instrMeasure
    infer_instance
  refine ⟨fun n => ?_, fun ε hε hε1 => ?_, fun Ks hKs h0 δ hδ => ?_⟩
  · exact ae_finite_source hfin hd hlam _ hρ h0ρ hconc n
  · refine RootSmall.all ?_ fun _ => prob_le_one
    refine (inner_tail hsmall hkill hprof hd hlam _ hρ h0ρ hconc ε hε hε1).add
      (outer_tail hcross hne hbox hd hlam _ hρ h0ρ hconc ε hε hε1)
      (Eventually.of_forall fun n => ?_)
    refine (measure_mono fun ins h => ?_).trans (measure_union_le _ _)
    exact not_and_or.1 h
  · exact (odometer_tail hcross hkill hprof hne hbox hd hlam _ hρ h0ρ hconc Ks hKs h0 δ hδ).all
      fun _ => prob_le_one

end ArwPoint
