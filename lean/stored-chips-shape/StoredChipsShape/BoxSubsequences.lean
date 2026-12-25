import StoredChipsShape.BoxScales
import StoredChipsThreshold.JumpCountFacts

/-!
`BoxSubsequences` (S l.385): subsequences in the killing box. A further subsequence of the heights
has a weak limit; every weak limit has values in `[0, B]` and vanishes off the cube; almost surely
the potentials converge uniformly along every such subsequence and the rescaled counts converge to
`S - W ≥ 0`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

open BoxFields

variable {d : ℕ} {B : ℕ}

/-! ### Uniform convergence -/

private lemma unif_of_subseq {α : Type*} {g : ℕ → α → ℝ} {W : α → ℝ}
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      TendstoUniformly (fun k => g (σ (ψ k))) W atTop) : TendstoUniformly g W atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  by_contra hc
  rw [not_eventually] at hc
  obtain ⟨σ, hσ, h2⟩ := extraction_of_frequently_atTop hc
  obtain ⟨ψ, hψ, h3⟩ := h σ hσ
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformly_iff.1 h3 ε hε).exists
  exact h2 (ψ k) hk

/-- The counts are `G - P` up to an error of size `o(1) (1_K + |G|)`. -/
private lemma unif_counts {G P J : ℕ → Pt d → ℝ} {S W : Pt d → ℝ} {K C : Set (Pt d)} {M : ℝ}
    (hM : ∀ x ∈ C, |S x| ≤ M) (hG : TendstoUniformlyOn G S atTop C)
    (hP : TendstoUniformly P W atTop)
    (hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x,
      |J k x - (G k x - P k x)| ≤ ε * (K.indicator (1 : Pt d → ℝ) x + |G k x|)) :
    TendstoUniformlyOn J (fun x => S x - W x) atTop C := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hM4 : 0 < |M| + 5 := by positivity
  set δ := min (ε / (|M| + 5)) 1 with hδ
  have hδ0 : 0 < δ := lt_min (div_pos hε hM4) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ * (|M| + 5) ≤ ε := (le_div_iff₀ hM4).1 (min_le_left _ _)
  filter_upwards [hE δ hδ0, Metric.tendstoUniformlyOn_iff.1 hG δ hδ0,
    Metric.tendstoUniformly_iff.1 hP δ hδ0] with k h1 h2 h3 x hx
  have hGS := h2 x hx
  have hPW := h3 x
  show dist (S x - W x) (J k x) < ε
  rw [Real.dist_eq] at hGS hPW ⊢
  have hind : K.indicator (1 : Pt d → ℝ) x ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) x
  have hGk : |G k x| ≤ |M| + 1 := by
    have h4 := abs_sub_abs_le_abs_sub (G k x) (S x)
    rw [abs_sub_comm] at h4
    have h5 := (hM x hx).trans (le_abs_self M)
    linarith
  have hE' : |J k x - (G k x - P k x)| ≤ δ * (|M| + 2) :=
    (h1 x).trans (mul_le_mul_of_nonneg_left (by linarith) hδ0.le)
  have e1 := abs_le.1 hE'
  have e2 := abs_lt.1 hGS
  have e3 := abs_lt.1 hPW
  rw [abs_lt]
  constructor <;> nlinarith

private lemma l1_counts {G P J : ℕ → Pt d → ℝ} {S W : Pt d → ℝ} {K : Set (Pt d)}
    (hK : MeasurableSet K) (hKv : volume K ≠ ∞) (hS : Integrable S)
    (hGm : ∀ k, Measurable (G k))
    (hG : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal |G k x - S x|) atTop (𝓝 0))
    (hP : TendstoUniformly P W atTop)
    (hPK : ∀ᶠ k in atTop, ∀ x ∉ K, P k x = 0) (hWK : ∀ x ∉ K, W x = 0)
    (hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x,
      |J k x - (G k x - P k x)| ≤ ε * (K.indicator (1 : Pt d → ℝ) x + |G k x|)) :
    Tendsto (fun k => ∫⁻ x, ENNReal.ofReal |J k x - (S x - W x)|) atTop (𝓝 0) := by
  set C : ℝ≥0∞ := (∫⁻ x, ENNReal.ofReal |S x|) + 1 with hC
  have hCt : C ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨hS.abs.lintegral_lt_top.ne, ENNReal.one_ne_top⟩
  set M : ℝ≥0∞ := 2 * volume K + C with hM
  have hMt : M ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hKv, hCt⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη2 : η / 2 ≠ 0 := (ENNReal.half_pos hη.ne').ne'
  obtain ⟨n, hn, hnM⟩ := ENNReal.exists_nnreal_pos_mul_lt hMt hη2
  have hn' : (0 : ℝ) < n := hn
  have hsmall : ∀ᶠ k in atTop, ∫⁻ x, ENNReal.ofReal |G k x - S x| ≤ min (η / 2) 1 :=
    ENNReal.tendsto_nhds_zero.1 hG _ (lt_min (pos_iff_ne_zero.2 hη2) one_pos)
  filter_upwards [hE n hn', Metric.tendstoUniformly_iff.1 hP n hn', hPK, hsmall]
    with k h1 h2 h3 h4
  have hGS : AEMeasurable (fun x => ENNReal.ofReal |G k x - S x|) volume :=
    (((hGm k).aemeasurable.sub hS.aemeasurable).norm).ennreal_ofReal
  have hGk : Measurable fun x => ENNReal.ofReal |G k x| := (hGm k).norm.ennreal_ofReal
  have hind : Measurable fun x => K.indicator (fun _ => ENNReal.ofReal (2 * n)) x :=
    measurable_const.indicator hK
  have hpt : ∀ x, ENNReal.ofReal |J k x - (S x - W x)| ≤
      (K.indicator (fun _ => ENNReal.ofReal (2 * n)) x +
        ENNReal.ofReal n * ENNReal.ofReal |G k x|) + ENNReal.ofReal |G k x - S x| := by
    intro x
    have hPW : |P k x - W x| ≤ K.indicator (fun _ => (n : ℝ)) x := by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, abs_sub_comm, ← Real.dist_eq]
        exact (h2 x).le
      · rw [indicator_of_notMem hx, h3 x hx, hWK x hx, sub_zero, abs_zero]
    have hind2 : (n : ℝ) * K.indicator (1 : Pt d → ℝ) x + K.indicator (fun _ => (n : ℝ)) x =
        K.indicator (fun _ => 2 * (n : ℝ)) x := by
      by_cases hx : x ∈ K
      · simp only [indicator_of_mem hx, Pi.one_apply]
        ring
      · simp only [indicator_of_notMem hx, mul_zero, add_zero]
    have hreal : |J k x - (S x - W x)| ≤
        (K.indicator (fun _ => 2 * (n : ℝ)) x + n * |G k x|) + |G k x - S x| := by
      have e : J k x - (S x - W x) =
          (J k x - (G k x - P k x)) + (G k x - S x) - (P k x - W x) := by ring
      rw [e, ← hind2]
      refine (abs_sub _ _).trans ?_
      have h5 := abs_add_le (J k x - (G k x - P k x)) (G k x - S x)
      have h6 := h1 x
      rw [mul_add] at h6
      linarith
    have hnn : 0 ≤ K.indicator (fun _ => 2 * (n : ℝ)) x :=
      indicator_nonneg (fun _ _ => mul_nonneg zero_le_two hn'.le) x
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_add (add_nonneg hnn (mul_nonneg hn'.le (abs_nonneg _))) (abs_nonneg _),
      ENNReal.ofReal_add hnn (mul_nonneg hn'.le (abs_nonneg _)), ENNReal.ofReal_mul hn'.le]
    congr 2
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero]
  have hGint : ∫⁻ x, ENNReal.ofReal |G k x| ≤ C := by
    have h5 : ∀ x, ENNReal.ofReal |G k x| ≤
        ENNReal.ofReal |G k x - S x| + ENNReal.ofReal |S x| := by
      intro x
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := abs_sub_abs_le_abs_sub (G k x) (S x)
      linarith
    refine (lintegral_mono h5).trans ?_
    rw [lintegral_add_left' hGS, hC, add_comm]
    exact add_le_add le_rfl (h4.trans (min_le_right _ _))
  have hn2 : ENNReal.ofReal (2 * n) = 2 * (n : ℝ≥0∞) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
  refine (lintegral_mono hpt).trans ?_
  have hsum : Measurable fun x => K.indicator (fun _ => ENNReal.ofReal (2 * n)) x +
      ENNReal.ofReal n * ENNReal.ofReal |G k x| := hind.add (hGk.const_mul _)
  rw [lintegral_add_left hsum, lintegral_add_left hind,
    lintegral_indicator_const hK, lintegral_const_mul _ hGk, ENNReal.ofReal_coe_nnreal, hn2]
  calc 2 * (n : ℝ≥0∞) * volume K + n * (∫⁻ x, ENNReal.ofReal |G k x|) +
        ∫⁻ x, ENNReal.ofReal |G k x - S x|
      ≤ 2 * (n : ℝ≥0∞) * volume K + n * C + η / 2 :=
        add_le_add (add_le_add le_rfl (mul_le_mul_right hGint _)) (h4.trans (min_le_left _ _))
    _ = n * M + η / 2 := by
        rw [hM]
        ring
    _ ≤ η / 2 + η / 2 := add_le_add hnM.le le_rfl
    _ = η := ENNReal.add_halves η

/-! ### The proof -/

theorem boxSubsequences_holds : KilledGreenLimit → KilledGreenLine → PotentialEquation →
    PotentialCompactness → PotentialLimitEquation → WeakCompactness → CellsAndLaplacian →
      CompactnessAndLine → BoxSubsequences := by
  intro hb3c hb3d hb4 ht2b ht2c hSW _ _ R d _ ρ J hset
  have hρ := hset.1
  have hJr := hset.2.2
  have hJ : 1 ≤ J := by
    have hr : 0 ≤ radius d ρ := Real.rpow_nonneg (mul_nonneg ENNReal.toReal_nonneg hρ.le) _
    have h : (0 : ℝ) < J := by linarith
    exact Nat.cast_pos.1 h
  constructor
  · intro ω φ hφ
    have hη : ∀ k x, 0 ≤ boxEta J (φ k) ω x ∧ boxEta J (φ k) ω x ≤ (R.B : ℝ) :=
      fun k x => eta_bounds J (φ k) ω x
    constructor
    · obtain ⟨ψ, hψ, g, -, -, hw⟩ := hSW d (R.B : ℝ) (fun k => scale d (φ k))
        (fun k => boxEta J (φ k) ω) hη
      exact ⟨ψ, hψ, g, hw⟩
    · intro f hf
      filter_upwards [weak_values hSW hη hf, weak_off J ω hφ hf] with x h1 h2
      exact ⟨h1.1, h1.2, h2⟩
  · have hGreen : ∃ S : Pt d → ℝ, PoleGreen d J S ∧ (d = 1 → Continuous S) ∧
        ConvModes (scaledGreen d J) S := by
      rcases eq_or_ne d 1 with h | h
      · subst h
        have h1 := (hb3d J hJ).2
        exact ⟨_, h1.2.1, fun _ => h1.1, h1.2.2⟩
      · obtain ⟨S, h1, -, h3⟩ := hb3c d (by have := NeZero.ne d; omega) J hJ
        exact ⟨S, h1, fun h' => absurd h' h, h3⟩
    obtain ⟨S, hPole, hS1, hGconv⟩ := hGreen
    refine ⟨S, hPole, hS1, hGconv, ?_⟩
    obtain ⟨hScont, hSoff, hSint, -⟩ := hPole
    have hSi : Integrable S := hSint.integrable_of_forall_notMem_eq_zero hSoff
    set K : Set (Pt d) := qbox d ((J : ℝ) + 1)
    have hKc : IsCompact K := qbox_compact _
    have hcubeK : bigCube d J ⊆ K := bigCube_sub J
    filter_upwards [(hb4 R d ρ J hset).1] with ω hpot
    intro φ f hφ hf
    have hL := scale_top (d := d) hφ
    have ha : (0 : ℝ) < 2 * J := by
      have : (0 : ℝ) < J := Nat.cast_pos.2 hJ
      linarith
    -- a further subsequence of the potentials of any subsequence converges to a solution
    have hsub : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ U : Pt d → ℝ,
        CubeSolution (fun _ => -(J : ℝ)) (2 * J) f U ∧ TendstoUniformly (fun k =>
          scaledPot (scale d (φ (σ (ψ k)))) (killBox d J (φ (σ (ψ k))))
            (boxEta J (φ (σ (ψ k))) ω)) U atTop := by
      intro σ hσ
      have hφσ : StrictMono fun k => φ (σ k) := hφ.comp hσ
      have hbox : ∀ n : ℕ, killBox d J n =
          shift d (fun _ => 1 - (⌈(J : ℝ) * scale d n⌉₊ : ℤ))
            (cube d (2 * ⌈(J : ℝ) * scale d n⌉₊ - 1)) := fun n => box_eq _
      have hsc := box_scaled (d := d) hJ hφσ
      obtain ⟨ψ, hψ, U, -, -, hU⟩ := (ht2b d).2 (R.B : ℝ) _ _ _ _ _ ha hsc
        (fun k => boxEta J (φ (σ k)) ω) (fun k x _ => eta_abs _ _ _ _)
      have hsc' := box_scaled (d := d) hJ (hφσ.comp hψ)
      refine ⟨ψ, hψ, U, ?_, ?_⟩
      · refine (ht2c d).1 (R.B : ℝ) _ _ _ _ _ ha hsc' (fun k => boxEta J (φ (σ (ψ k))) ω)
          (fun k x _ => eta_abs _ _ _ _) f (fun g hg hc _ => ?_) U ?_
        · exact (weak_comp hf (hσ.comp hψ)).2 g hg hc
        · exact hU
      · simpa only [hbox] using hU
    obtain ⟨ψ₀, -, W, hW, -⟩ := hsub id strictMono_id
    have hPunif : TendstoUniformly (fun k =>
        scaledPot (scale d (φ k)) (killBox d J (φ k)) (boxEta J (φ k) ω)) W atTop := by
      refine unif_of_subseq fun σ hσ => ?_
      obtain ⟨ψ, hψ, U, hU, h⟩ := hsub σ hσ
      have e : U = W := (ht2c d).2 _ _ _ _ _ hU hW
      exact ⟨ψ, hψ, by rw [← e]; exact h⟩
    refine ⟨W, hW, hPunif, ?_⟩
    set G : ℕ → Pt d → ℝ := fun k => scaledGreen d J (φ k)
    set P : ℕ → Pt d → ℝ := fun k =>
      scaledPot (scale d (φ k)) (killBox d J (φ k)) (boxEta J (φ k) ω)
    set Jc : ℕ → Pt d → ℝ := fun k => scaledJumps J (φ k) ω
    have hG1 : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal |G k x - S x|) atTop (𝓝 0) :=
      hGconv.1.comp hφ.tendsto_atTop
    have hG2 : ∀ C : Set (Pt d), C ⊆ {0}ᶜ → IsCompact C → TendstoUniformlyOn G S atTop C := by
      intro C hC hCc u hu
      have h := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_compl_singleton).1
        hGconv.2.1 C hC hCc
      exact hφ.tendsto_atTop.eventually (h u hu)
    have hG3 : d = 1 → TendstoUniformly G S atTop := fun h u hu =>
      hφ.tendsto_atTop.eventually (hGconv.2.2 h u hu)
    -- off the box everything vanishes
    have hinK : ∀ k, 1 ≤ k → ∀ x : Pt d,
        cellOf (scale d (φ k)) x ∈ killBox d J (φ k) → x ∈ K := by
      intro k hk x hx
      suffices h : ∀ i, |x i| ≤ (J : ℝ) + 1 from h
      intro i
      have h1 : 1 ≤ φ k := hk.trans hφ.le_apply
      have hL1 : 1 ≤ scale d (φ k) :=
        Real.one_le_rpow (by exact_mod_cast h1) (inv_nonneg.2 (Nat.cast_nonneg _))
      have h2 := cell_bound (zero_le_one.trans hL1) hx i
      have h3 : scale d (φ k) * |x i| < scale d (φ k) * ((J : ℝ) + 1) := by nlinarith
      exact (lt_of_mul_lt_mul_left h3 (zero_le_one.trans hL1)).le
    have hPK : ∀ᶠ k in atTop, ∀ x ∉ K, P k x = 0 := by
      filter_upwards [eventually_ge_atTop 1] with k hk x hx
      have h : cellOf (scale d (φ k)) x ∉ killBox d J (φ k) := fun h => hx (hinK k hk x h)
      show gpot (killBox d J (φ k)) (boxEta J (φ k) ω) (cellOf (scale d (φ k)) x) /
        scale d (φ k) ^ 2 = 0
      simp only [gpot, ext0, dite_eq_right h, zero_div]
    have hWK : ∀ x ∉ K, W x = 0 := fun x hx => hW.2.1 x fun h => hx (hcubeK h)
    have hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x,
        |Jc k x - (G k x - P k x)| ≤ ε * (K.indicator (1 : Pt d → ℝ) x + |G k x|) := by
      intro ε hε
      filter_upwards [hφ.tendsto_atTop.eventually (hpot ε hε), eventually_ge_atTop 1]
        with k hk h1 x
      set y := cellOf (scale d (φ k)) x with hy
      have eJ : Jc k x = boxMade J (φ k) ω y / scale d (φ k) ^ 2 := rfl
      have eG : G k x = greenS d J (φ k) y := rfl
      have eP : P k x =
          gpot (killBox d J (φ k)) (boxEta J (φ k) ω) y / scale d (φ k) ^ 2 := rfl
      by_cases hmem : y ∈ killBox d J (φ k)
      · have hxK : x ∈ K := hinK k h1 x hmem
        rw [indicator_of_mem hxK, Pi.one_apply, eJ, eG, eP]
        refine (hk y hmem).trans (mul_le_mul_of_nonneg_left ?_ hε.le)
        exact add_le_add le_rfl (le_abs_self _)
      · have e1 : Jc k x = 0 := by
          rw [eJ]
          simp only [boxMade, madeJumps, jumps_of_notMem _ _ _ _ hmem, ENat.toNat_zero,
            Nat.cast_zero, zero_div]
        have e2 : G k x = 0 := by
          have h : ¬((0 : Site d) ∈ killBox d J (φ k) ∧ y ∈ killBox d J (φ k)) :=
            fun h => hmem h.2
          rw [eG]
          simp only [greenS, greenAt, dite_eq_right h, mul_zero]
        have e3 : P k x = 0 := by
          rw [eP]
          simp only [gpot, ext0, dite_eq_right hmem, zero_div]
        rw [e1, e2, e3]
        simp only [sub_zero, abs_zero, add_zero]
        exact mul_nonneg hε.le (indicator_nonneg (fun _ _ => zero_le_one) x)
    have hcompact : ∀ C : Set (Pt d), C ⊆ {0}ᶜ → IsCompact C →
        TendstoUniformlyOn Jc (fun x => S x - W x) atTop C := by
      intro C hC hCc
      obtain ⟨M, hM⟩ := hCc.exists_bound_of_continuousOn (hScont.mono hC)
      exact unif_counts (fun x hx => hM x hx) (hG2 C hC hCc) hPunif hE
    have hmodes : ConvModes Jc (S - W) := by
      refine ⟨?_, ?_, fun h => ?_⟩
      · exact l1_counts hKc.measurableSet hKc.measure_lt_top.ne hSi
          (fun k => of_cell _ (greenS d J (φ k))) hG1 hPunif hPK hWK hE
      · exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_compl_singleton).2 hcompact
      · have hsupp : HasCompactSupport S :=
          HasCompactSupport.intro hKc fun x hx => hSoff x fun h' => hx (hcubeK h')
        obtain ⟨M, hM⟩ := (hS1 h).bounded_above_of_compact_support hsupp
        rw [← tendstoUniformlyOn_univ]
        exact unif_counts (C := univ) (fun x _ => hM x) (hG3 h).tendstoUniformlyOn hPunif hE
    refine ⟨hmodes, fun x hx => ?_⟩
    have h := (hcompact {x} (singleton_subset_iff.2 hx) isCompact_singleton).tendsto_at
      (mem_singleton x)
    refine ge_of_tendsto' h fun k => ?_
    show 0 ≤ boxMade J (φ k) ω (cellOf (scale d (φ k)) x) / scale d (φ k) ^ 2
    exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

end HeightStacks.Shape
