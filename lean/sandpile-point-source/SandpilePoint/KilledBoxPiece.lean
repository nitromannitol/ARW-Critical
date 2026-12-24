/-
`KilledBoxPiece`: compactness and the limit equation on one box away from the source
(l.1130-1140), for the woven lists. The odometers of the point source in such a box see an empty
field, so the translated cube gives a subsequence, a limit and its density.

Copied, at commit ad3ed2e: the proof and `image_nbox` from ArwPoint/KilledBox.lean,
with `wovenModel` in place of the model of rate `lam`, and `poisson_zero_le` from
ArwPoint/KilledBoxAux.lean, proved for `wovenMeasure`.
-/
import SandpilePoint.Pieces
import ArwPoint.KilledBoxAux

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped Topology NNReal ENNReal Classical

namespace SandpilePoint

/-- The two models have the same lists, directions, jumps and occupations. -/
private lemma stabilizes_woven {d : ℕ} [NeZero d] {N R : ℕ} {M : ℝ} {ν0 : Site d → ℕ}
    {ω : Site d → ℕ → Instr d} {t : Tuple d} (h : Stabilizes (arwModel d 1) N M R ν0 ω t) :
    Stabilizes (wovenModel d) N M R ν0 ω t :=
  ⟨h.domain, h.seed, h.vanish, h.cap, h.balance, h.stab⟩

/-- At rate `0` the field is empty, so a bad set of pairs has the measure of its section at `0`,
and the shift of the instructions does not change it. -/
private lemma poisson_zero_woven {d : ℕ} [NeZero d] [IsProbabilityMeasure (wovenMeasure d)]
    (z : Site d)
    (hz : MeasurePreserving (fun ins : Site d → ℕ → Instr d => fun y => ins (y + z))
      (wovenMeasure d) (wovenMeasure d))
    (E : Set ((Site d → ℕ) × (Site d → ℕ → Instr d))) :
    wovenMeasure d ((fun ins => ((0 : Site d → ℕ), fun y => ins (y + z))) ⁻¹' E)
      ≤ poissonInput (wovenModel d) 0 E := by
  have h0 : poissonMeasure 0 = Measure.dirac 0 := by
    refine Measure.ext_of_singleton fun n => ?_
    rw [poissonMeasure_singleton]
    cases n <;> simp
  have : SFinite (wovenModel d).μ := inferInstanceAs (SFinite (wovenMeasure d))
  have hP : poissonInput (wovenModel d) 0 E
      = wovenMeasure d (Prod.mk (0 : Site d → ℕ) ⁻¹' E) := by
    have e : poissonInput (wovenModel d) 0
        = (wovenMeasure d).map (Prod.mk (0 : Site d → ℕ)) := by
      unfold poissonInput
      rw [h0, Measure.infinitePi_dirac, Measure.dirac_prod]
      rfl
    rw [e]
    exact (measurableEmbedding_prodMk_left (0 : Site d → ℕ)).map_apply (wovenMeasure d) E
  rw [hP]
  set F := Prod.mk (0 : Site d → ℕ) ⁻¹' E
  refine (measure_mono (Set.preimage_mono (subset_toMeasurable (wovenMeasure d) F))).trans_eq ?_
  rw [hz.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet, measure_toMeasurable]

/-- A box of side `2 L` seen from `z` is a cube. -/
private lemma image_nbox {d : ℕ} (L : ℕ) (z : Site d) :
    (nbox (0 : Site d) L).image (fun y => y - z)
      = ArwDensity.shift d (fun i => -(L : ℤ) - z i) (cube d (2 * L + 1)) := by
  ext w
  have h1 : w ∈ (nbox (0 : Site d) L).image (fun y => y - z) ↔ w + z ∈ nbox (0 : Site d) L := by
    refine ⟨fun h => ?_, fun h => Finset.mem_image.2 ⟨_, h, add_sub_cancel_right w z⟩⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
    simpa using hy
  rw [h1]
  simp only [nbox, ArwDensity.shift, cube, Finset.mem_map_equiv, Equiv.addRight_symm,
    Equiv.coe_addRight, Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_Icc, ← sub_eq_add_neg,
    Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
  refine forall_congr' fun i => ?_
  push_cast
  omega

theorem KilledBoxPiece_holds : KilledBoxPiece := by
  intro _ hEta hfacts hShiftW hShift hTuple hCongr hCond hComp hPde d _ hd K hK ρ hρ hρ0 hconc
    x0 A hA hfar M hM
  have := (hfacts d).1
  obtain ⟨D, hDc, hDt, -, hpde⟩ := hPde d (by omega) (wovenModel d) A M ((0 : ℝ≥0) : ℝ) ρ hA hM
    (NNReal.coe_nonneg _)
  obtain ⟨C6, T', hT', hCL⟩ := hCond d hd A M hA hM 0 ρ hρ hconc D hDc hDt
  set zR : ℕ → Site d := fun R i => ⌊(R : ℝ) * x0 i⌋ with hzR
  refine ⟨fun i R => (fun ins => ((0 : Site d → ℕ), fun y => ins (y + zR R))) ⁻¹' T' i R,
    fun i => ?_, ?_⟩
  · obtain ⟨c, hc, C, h⟩ := hT' i
    exact ⟨c, hc, C, fun R hR => (poisson_zero_woven (zR R) (hShiftW d (zR R))
      (T' i R)).trans (h R hR)⟩
  intro R n ins hR hR1 hbad hfin hdata
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 (hdata.and
    ((tendsto_natCast_atTop_atTop.comp hR).eventually_ge_atTop (3 / A)))
  -- the translated data
  set z : ℕ → Site d := fun j => zR (R j) with hz
  set W : ℕ → Finset (Site d) := fun j => nbox (0 : Site d) (K * R j) with hW
  set h : ℕ → Site d → ℕ := fun j => Pi.single 0 (n j) with hh
  set W' : ℕ → Finset (Site d) := fun j => (W j).image fun y => y - z j with hW'
  set h' : ℕ → Site d → ℕ := fun j y => h j (y + z j) with hh'
  set ins' : ℕ → Site d → ℕ → Instr d := fun j y => ins j (y + z j) with hins'
  set t : ℕ → Tuple d := fun j => ⟨↑(W' j), ∅,
    fun x => ((arwModel d 1).jumps (W' j) (h' j) (ins' j) x).toNat,
    fun x => (arwModel d 1).occ (W' j) (h' j) (ins' j) x⟩ with ht
  have hsh := fun j x => (hShift d 1 one_pos (z j)).2 (W j) (h j) (ins j) x
  have htu : ∀ j x, (t j).u x = ((arwModel d 1).jumps (W j) (h j) (ins j) (x + z j)).toNat :=
    fun j x => congrArg ENat.toNat (hsh j x).1
  have htη : ∀ j x, (t j).η x = (arwModel d 1).occ (W j) (h j) (ins j) (x + z j) :=
    fun j x => (hsh j x).2.1
  have hW'c : ∀ j, W' j = ArwDensity.shift d (fun i => -((K * R j : ℕ) : ℤ) - z j i)
      (cube d (2 * (K * R j) + 1)) := fun j => image_nbox _ _
  have hz1 : ∀ j i, |(z j i : ℝ) - R j * x0 i| ≤ 1 := fun j i => by
    have h1 := Int.floor_le ((R j : ℝ) * x0 i)
    have h2 := Int.sub_one_lt_floor ((R j : ℝ) * x0 i)
    simp only [hz, hzR]
    rw [abs_le]
    constructor <;> linarith
  have hstab : ∀ j, k0 ≤ j → Stabilizes (wovenModel d) ⌈A * R j⌉₊ M (R j) 0 (ins' j) (t j) := by
    intro j hj
    obtain ⟨hd1, hd2⟩ := hk0 j hj
    have hAR : 3 ≤ A * R j := by
      have := (div_le_iff₀ hA).1 hd2
      simpa [mul_comm] using this
    have hR0 : (0 : ℝ) < R j := by exact_mod_cast hR1 j
    have hceil : (⌈A * R j⌉₊ : ℝ) ≤ A * R j + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hmem : ∀ (L : ℕ) (x : Site d), x ∈ nbox (0 : Site d) L → ∀ i, |(x i : ℝ)| ≤ L := by
      intro L x hx i
      have h1 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hx i)
      simp only [Pi.zero_apply, zero_sub, zero_add] at h1
      exact_mod_cast abs_le.2 h1
    refine stabilizes_woven (hCongr d 1 _ M (R j) (h' j) 0 (ins' j) (t j) (fun x hx => ?_) ?_)
    · obtain ⟨i, hi⟩ := hfar
      have hne : x + z j ≠ 0 := fun e => by
        have e' : (x i : ℝ) + (z j i : ℝ) = 0 := by exact_mod_cast congrFun e i
        have h1 := hz1 j i
        have h2 := hmem _ x hx i
        have h3 : (R j : ℝ) * (2 * A) < R j * |x0 i| := mul_lt_mul_of_pos_left hi hR0
        have h4 : (R j : ℝ) * |x0 i| = |(R j : ℝ) * x0 i| := by rw [abs_mul, abs_of_pos hR0]
        have h5 : (z j i : ℝ) = -(x i : ℝ) := by linarith
        rw [h5] at h1
        have h6 := abs_sub_abs_le_abs_sub ((R j : ℝ) * x0 i) (-(x i : ℝ))
        rw [abs_neg, abs_sub_comm ((R j : ℝ) * x0 i)] at h6
        nlinarith
      simp only [hh', hh, Pi.single_eq_of_ne hne, Pi.zero_apply]
    · refine hTuple d (by omega) 1 one_pos (W' j) ⟨_, _, by omega, hW'c j⟩ (h' j) (ins' j)
        (fun x => ?_) _ _ M fun x hx => ?_
      · intro htop
        have h1 : (arwModel d 1).jumps (W' j) (h' j) (ins' j) x = ⊤ := ite_eq_left htop
        rw [(hsh j x).1] at h1
        have h2 : (arwModel d 1).jumps (W j) (h j) (ins j) (x + z j) ≠ ⊤ := by
          have h3 : odoV d (W j) (h j, ins j) (x + z j) ≠ ⊤ := hfin j _
          change (if odoV d (W j) (h j, ins j) (x + z j) = ⊤ then (⊤ : ℕ∞) else _) ≠ ⊤
          rw [ite_eq_right h3]
          exact ENat.natCast_ne_top _
        exact h2 h1
      · change (((t j).u x : ℕ) : ℝ) ≤ _
        rw [htu]
        refine hd1 (x + z j) fun i => ?_
        have h1 := hz1 j i
        have h2 := hmem _ x hx i
        push_cast at h2
        have e : ((x + z j) i : ℝ) / R j - x0 i
            = ((x i : ℝ) + ((z j i : ℝ) - R j * x0 i)) / R j := by
          rw [Pi.add_apply]
          push_cast
          field_simp
          ring
        rw [e, abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
        refine (abs_add_le _ _).trans ?_
        linarith
  -- the sequences along indices beyond `k0`
  set S : (ℕ → ℕ) → Seq (wovenModel d) := fun τ =>
    ⟨fun k => R (τ k), fun _ => 0, fun k => ins' (τ k), fun k => t (τ k)⟩ with hS
  have hS' : ∀ τ : ℕ → ℕ, Tendsto τ atTop atTop → (∀ k, k0 ≤ τ k) →
      (S τ).Basic A M ((0 : ℝ≥0) : ℝ) ∧ T3cond (S τ) A M D ∧ T4cond (S τ) A M C6 ∧
        T5cond (S τ) A ρ := fun τ hτ hτ0 =>
    hCL (S τ) (hR.comp hτ) (fun k => hR1 _) (fun k => hstab _ (hτ0 k))
      (fun i => hτ.eventually (hbad i))
  have hτ0 : Tendsto (fun k => k + k0) atTop atTop := tendsto_add_atTop_nat k0
  obtain ⟨ψ1, hψ1, U', hU1, hUc, hUm, -⟩ := hComp d (by omega) (wovenModel d) A M ((0 : ℝ≥0) : ℝ) hA hM
    (NNReal.coe_nonneg _) (S fun k => k + k0) (hS' _ hτ0 fun k => Nat.le_add_left _ _).1 id
    strictMono_id
  obtain ⟨ψ2, hψ2, ηb, hηm, hη01, hweak⟩ := hEta d A hA (fun k => R (ψ1 k + k0))
    (fun k => (t (ψ1 k + k0)).η) (hR.comp (hτ0.comp hψ1.tendsto_atTop))
  set σ : ℕ → ℕ := fun k => ψ1 (ψ2 k) + k0 with hσ
  have hσm : StrictMono σ := fun a b hab => Nat.add_lt_add_right (hψ1 (hψ2 hab)) k0
  have hσt : Tendsto σ atTop atTop := hσm.tendsto_atTop
  have hσR : Tendsto (fun k => R (σ k)) atTop atTop := hR.comp hσt
  obtain ⟨hB, h3, h4, h5⟩ := hS' σ hσt fun k => Nat.le_add_left _ _
  have hU : TendstoLocallyUniformlyOn (S σ).U U' atTop (openCube d A) := by
    intro u hu x hx
    obtain ⟨V, hV, hev⟩ := hU1 u hu x hx
    exact ⟨V, hV, hψ2.tendsto_atTop.eventually hev⟩
  have hzd : ∀ i, Tendsto (fun k => (z (σ k) i : ℝ) / R (σ k)) atTop (𝓝 (x0 i)) := fun i =>
    tendsto_floor_div hσR (fun k => hR1 _) (x0 i)
  have hc : Tendsto (fun k => scaled (R (σ k)) (z (σ k))) atTop (𝓝 x0) :=
    ((PiLp.continuous_toLp 2 fun _ : Fin d => ℝ).tendsto (WithLp.ofLp x0)).comp
      (tendsto_pi_nhds.2 hzd)
  -- the equation of the limit
  set lo : Fin d → EReal := fun i => ((-x0 i - K : ℝ) : EReal) with hlo
  set hi : Fin d → EReal := fun i => ((-x0 i + K : ℝ) : EReal) with hhi
  have hfaces : FacesTo (fun k => ((S σ).t k).V) (S σ).R lo hi := by
    refine Or.inr ⟨fun k i => -((K * R (σ k) : ℕ) : ℤ) - z (σ k) i,
      fun k => 2 * (K * R (σ k)) + 1, fun k => ⟨Nat.le_add_left 1 _,
        congrArg (fun Q : Finset (Site d) => (Q : Set (Site d))) (hW'c (σ k))⟩,
      fun i => ⟨EReal.tendsto_coe.2 ?_, EReal.tendsto_coe.2 ?_⟩⟩
    · have e : ∀ k, ((-((K * R (σ k) : ℕ) : ℤ) - z (σ k) i : ℤ) : ℝ) / R (σ k)
          = -(K : ℝ) - (z (σ k) i : ℝ) / R (σ k) := fun k => by
        have : (R (σ k) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hR1 (σ k); omega)
        push_cast
        field_simp
      change Tendsto (fun k => ((-((K * R (σ k) : ℕ) : ℤ) - z (σ k) i : ℤ) : ℝ) / R (σ k))
        atTop _
      simp only [e]
      rw [show -x0 i - (K : ℝ) = -(K : ℝ) - x0 i by ring]
      exact tendsto_const_nhds.sub (hzd i)
    · have e : ∀ k, (((-((K * R (σ k) : ℕ) : ℤ) - z (σ k) i : ℤ) : ℝ)
            + ((2 * (K * R (σ k)) + 1 : ℕ) : ℝ)) / R (σ k)
          = (K : ℝ) - (z (σ k) i : ℝ) / R (σ k) + 1 / R (σ k) := fun k => by
        have : (R (σ k) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hR1 (σ k); omega)
        push_cast
        field_simp
        ring
      change Tendsto (fun k => (((-((K * R (σ k) : ℕ) : ℤ) - z (σ k) i : ℤ) : ℝ)
        + ((2 * (K * R (σ k)) + 1 : ℕ) : ℝ)) / R (σ k)) atTop _
      simp only [e]
      rw [show -x0 i + (K : ℝ) = (K : ℝ) - x0 i + 0 by ring]
      exact (tendsto_const_nhds.sub (hzd i)).add
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hσR)
  obtain ⟨hvan, -, heq1, heq2⟩ := hpde C6 (S σ) hB h3 h4 h5 U' hU hUc lo hi hfaces 0
    (Or.inl ⟨fun _ => rfl, rfl⟩) ηb hηm hη01 hweak
  -- the limit, read at the original sites
  have hmaps : Set.MapsTo (fun x => x - x0) (boxE x0 A) (openCube d A) := fun x hx i => hx i
  have hbox : ∀ x : E d, x - x0 ∈ limitBox lo hi ↔ x ∈ openCube d K := fun x => by
    refine forall_congr' fun i => ?_
    simp only [hlo, hhi, EReal.coe_lt_coe_iff, PiLp.sub_apply, abs_lt]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  have hweak' : ∀ φ : E d → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ boxE x0 A →
      Tendsto (fun k => (∑ y ∈ W (σ k),
        (if (arwModel d 1).occ (W (σ k)) (h (σ k)) (ins (σ k)) y then (1 : ℝ) else 0)
          * φ (scaled (R (σ k)) y)) / (R (σ k) : ℝ) ^ d)
        atTop (𝓝 (∫ x, ηb (x - x0) * φ x)) :=
    weakOcc_shift (A := A) hA (fun k => hR1 (σ k)) (z := fun k => z (σ k)) hc
      (η := fun k y => (arwModel d 1).occ (W (σ k)) (h (σ k)) (ins (σ k)) y)
      (η' := fun k => (t (σ k)).η) (fun k w => htη _ w) (fun k => W (σ k))
      (fun k y hy => by
        change finalOcc d (W (σ k)) (h (σ k), ins (σ k)) y = false
        simp [finalOcc, hy]) hweak
  have hUbox : ContinuousOn (fun x => U' (x - x0)) (boxE x0 A) :=
    hUc.comp (continuous_id.sub continuous_const).continuousOn hmaps
  have hout : ∀ x ∈ boxE x0 A, x ∉ openCube d K → U' (x - x0) = 0 := fun x hx hxK =>
    hvan _ (hmaps hx) fun hmem => hxK ((hbox x).1 hmem.2)
  have hin : ∀ᵐ x : E d, x ∈ boxE x0 A → x ∈ openCube d K →
      ηb (x - x0) = if 0 < U' (x - x0) then ρ else 0 := by
    set Ω := openCube d A ∩ limitBox lo hi with hΩ
    have hΩo : IsOpen Ω := by
      refine (isOpen_openCube d A).inter ?_
      simp only [limitBox, hlo, hhi, EReal.coe_lt_coe_iff, Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)).inter
          (isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const)
    set U'' : E d → ℝ := (openCube d A).piecewise U' fun _ => 0 with hU''
    have hU''m : Measurable U'' := hUc.measurable_piecewise continuousOn_const
      (isOpen_openCube d A).measurableSet
    have hUU : ∀ x ∈ openCube d A, U'' x = U' x := fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
    have hae : ∀ᵐ y : E d, y ∈ Ω → ηb y = if 0 < U'' y then ρ else 0 := by
      refine density_of_eqs hΩo hU''m hηm hη01 ρ
        (fun φ => -(1 / (2 * d)) * ∫ x, U' x * Laplacian.laplacian φ x)
        (fun φ h1 h2 h3 => ?_) fun φ h1 h2 h3 => ?_
      · simpa using heq1 φ h1 h2 h3
      · refine (heq2 φ h1 h2 h3).trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
        by_cases hx : x ∈ Ω
        · simp [hUU x hx.1]
        · simp [image_eq_zero_of_notMem_tsupport fun hm => hx (h3 hm)]
    filter_upwards [(measurePreserving_sub_right volume x0).quasiMeasurePreserving.ae hae]
      with x hx hxA hxK
    rw [hx ⟨hmaps hxA, (hbox x).2 hxK⟩, hUU _ (hmaps hxA)]
  have hoff : ∀ᵐ x : E d, x ∈ boxE x0 A ∩ {x | ∃ i, (K : ℝ) < |x i|} → ηb (x - x0) = 0 := by
    have hO : IsOpen (boxE x0 A ∩ {x : E d | ∃ i, (K : ℝ) < |x i|}) := by
      refine (isOpen_boxE x0 A).inter ?_
      simp only [Set.ofPred_exists]
      exact isOpen_iUnion fun i => isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i).abs
    have hfl : LocallyIntegrable (fun x => ηb (x - x0)) volume :=
      (locallyIntegrable_const (1 : ℝ)).mono
        (hηm.comp (measurable_id.sub_const x0)).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (hη01 _).1, norm_one]
          exact (hη01 _).2)
    refine hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hfl.locallyIntegrableOn _)
      fun g hg hgc hgs => ?_
    have h1 := hweak' g hg.continuous hgc (hgs.trans Set.inter_subset_left)
    have h2 : ∀ k, ∑ y ∈ W (σ k),
        (if (arwModel d 1).occ (W (σ k)) (h (σ k)) (ins (σ k)) y then (1 : ℝ) else 0)
          * g (scaled (R (σ k)) y) = 0 := fun k => by
      refine Finset.sum_eq_zero fun y hy => ?_
      have h0 : g (scaled (R (σ k)) y) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hm => ?_
        obtain ⟨i, hi⟩ := (hgs hm).2
        have hR0 : (0 : ℝ) < R (σ k) := by exact_mod_cast hR1 (σ k)
        have h1 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hy i)
        simp only [Pi.zero_apply, zero_sub, zero_add] at h1
        have h2 : |(y i : ℝ)| ≤ (K : ℝ) * R (σ k) := by exact_mod_cast abs_le.2 h1
        change (K : ℝ) < |(y i : ℝ) / R (σ k)| at hi
        rw [abs_div, abs_of_pos hR0, lt_div_iff₀ hR0] at hi
        exact absurd h2 (not_le.2 hi)
      rw [h0, mul_zero]
    simp only [h2, zero_div] at h1
    have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
    simpa only [smul_eq_mul, mul_comm] using h3
  refine ⟨σ, hσm, fun x => U' (x - x0), fun x => ηb (x - x0), ?_, hUbox,
    fun x hx => (hUm _ (hmaps hx)).1, hout, hηm.comp (measurable_id.sub_const x0),
    fun x => hη01 _, hweak', ?_⟩
  · refine (tendstoLocallyUniformlyOn_shift hc hU hUc).congr fun k x _ => ?_
    have e := interp_shift (fun w => (((arwModel d 1).jumps (W (σ k)) (h (σ k)) (ins (σ k))
      w).toNat : ℝ)) (hR1 (σ k)) (z (σ k)) x
    simp only [← htu] at e
    exact congrArg (· / (R (σ k) : ℝ) ^ 2) e.symm
  · filter_upwards [hin, hoff, ae_abs_ne (d := d) K] with x h1 h2 h3 hx
    by_cases hxK : x ∈ openCube d K
    · exact h1 hx hxK
    · obtain ⟨i, hi⟩ := not_forall.1 hxK
      have hi' : (K : ℝ) < |x i| := lt_of_le_of_ne (not_lt.1 hi) (h3 i).symm
      rw [h2 ⟨hx, i, hi'⟩]
      simp [hout x hx hxK]

end SandpilePoint
