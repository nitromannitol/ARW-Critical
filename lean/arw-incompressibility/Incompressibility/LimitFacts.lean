/-
Translates of the wired probabilities, their limits and domination for events that see a finite
set, and Markov's inequality for the number of particles in a small cube.
-/
import Incompressibility.Pieces
import ArwDensity.FamilyWired

open MeasureTheory Filter Topology Matrix
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility

variable {d : ℕ} {lam : ℝ}

private lemma wiredPr_shift (hd : 1 ≤ d) (hlam : 0 < lam) (z : Site d) (V : Finset (Site d))
    (E : Set (Site d → Bool)) :
    wiredPr lam (ArwDensity.shift d z V) E = wiredPr lam V {ω | (fun i => ω (i - z)) ∈ E} := by
  have mem : ∀ i, i ∈ ArwDensity.shift d z V ↔ i - z ∈ V := fun i => by
    rw [sub_eq_add_neg]
    exact Finset.mem_map_equiv
  let e : V ≃ ArwDensity.shift d z V :=
    (Equiv.addRight z).subtypeEquiv fun a => (Finset.mem_map' _).symm
  let Φ : (V → Bool) ≃ (ArwDensity.shift d z V → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  have hΦ : ∀ x v, Φ x (e v) = x v := fun x v => by simp [Φ, Equiv.arrowCongr]
  have ext : ∀ x, zeroExt (ArwDensity.shift d z V) (Φ x) = fun i => zeroExt V x (i - z) := by
    intro x
    funext i
    unfold zeroExt
    by_cases h : i - z ∈ V
    · rw [dite_eq_left ((mem i).2 h), dite_eq_left h, ← hΦ x ⟨i - z, h⟩]
      exact congrArg _ (Subtype.ext (sub_add_cancel i z).symm)
    · rw [dite_eq_right (mt (mem i).1 h), dite_eq_right h]
  have law : ∀ x, wired d lam (ArwDensity.shift d z V) (Φ x) = wired d lam V x := fun x => by
    refine ((family_wired (d := d) (lam := lam) hd hlam).cov z V (Φ x)).trans
      (congrArg _ (funext fun v => ?_))
    exact hΦ x v
  unfold wiredPr
  rw [Finset.sum_filter, Finset.sum_filter, ← Φ.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [law, ext]
  rfl

/-- The pattern on `W` of a configuration extended by `false`. -/
private noncomputable def fill (W : Finset (Site d)) (σ : W → Bool) : Site d → Bool := zeroExt W σ

private lemma local_iff {W : Finset (Site d)} {E : Set (Site d → Bool)} (hE : LocalTo W E)
    (ω : Site d → Bool) : ω ∈ E ↔ fill W (fun w => ω w) ∈ E :=
  hE _ _ fun i hi => by simp [fill, zeroExt, hi]

private lemma wiredPr_fiber {W : Finset (Site d)} {E : Set (Site d → Bool)} (hE : LocalTo W E)
    (V : Finset (Site d)) :
    wiredPr lam V E = ∑ σ ∈ Finset.univ.filter (fun σ : W → Bool => fill W σ ∈ E),
      cylP d V W (wired d lam V) σ := by
  have h := Finset.sum_fiberwise_eq_sum_filter Finset.univ
    (Finset.univ.filter (fun σ : W → Bool => fill W σ ∈ E))
    (fun (x : V → Bool) (w : W) => zeroExt V x w) (wired d lam V)
  unfold wiredPr
  refine Eq.trans ?_ (h.symm.trans (Finset.sum_congr rfl fun σ _ => ?_))
  · refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun _ _ => rfl
    rw [local_iff hE]
    simp
  · unfold cylP
    refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun _ _ => rfl
    exact funext_iff

private lemma limit_fiber {W : Finset (Site d)} {E : Set (Site d → Bool)} (hE : LocalTo W E)
    (μ : Measure (Site d → Bool)) [IsProbabilityMeasure μ] :
    μ.real E = ∑ σ ∈ Finset.univ.filter (fun σ : W → Bool => fill W σ ∈ E),
      μ.real {ω | ∀ w : W, ω w = σ w} := by
  have meas : ∀ σ : W → Bool, MeasurableSet {ω : Site d → Bool | ∀ w : W, ω w = σ w} := by
    intro σ
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun w =>
      measurableSet_eq_fun (measurable_pi_apply (w : Site d)) measurable_const
  rw [← measureReal_biUnion_finset (fun σ _ τ _ hne => Set.disjoint_left.2 fun ω h h' =>
    hne (funext fun w => (h w).symm.trans (h' w))) fun σ _ => meas σ]
  congr 1
  ext ω
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
    exists_prop]
  constructor
  · exact fun h => ⟨fun w => ω w, (local_iff hE ω).1 h, fun _ => rfl⟩
  · rintro ⟨σ, hσ, h⟩
    rw [local_iff hE, funext h]
    exact hσ

private lemma tendsto_local {W : Finset (Site d)} {E : Set (Site d → Bool)} (hE : LocalTo W E)
    (μ : Measure (Site d → Bool)) (hμ : IsWiredLimit d lam μ) :
    Tendsto (fun V : Finset (Site d) => wiredPr lam V E) atTop (𝓝 (μ.real E)) := by
  have := hμ.1
  rw [limit_fiber hE μ]
  refine Tendsto.congr (fun V => (wiredPr_fiber hE V).symm) ?_
  exact tendsto_finsetSum _ fun σ _ => hμ.2.2 W σ

private lemma wiredPr_mono (hd : 1 ≤ d) (hlam : 0 < lam) {W : Finset (Site d)}
    {E : Set (Site d → Bool)} (hE : LocalTo W E) (hup : IsUpperSet E) {U V : Finset (Site d)}
    (hW : W ⊆ V) (hVU : V ⊆ U) : wiredPr lam V E ≤ wiredPr lam U E := by
  set ι : V → U := fun u => ⟨u, hVU u.2⟩ with hι
  set f : (V → Bool) → ℝ := fun x => if zeroExt V x ∈ E then 1 else 0 with hf
  have hmono : Monotone f := by
    intro x x' hx
    have : zeroExt V x ≤ zeroExt V x' := fun i => by
      unfold zeroExt
      split_ifs
      exacts [hx _, le_rfl]
    simp only [hf]
    split_ifs with h h'
    exacts [le_rfl, absurd (hup this h) h', zero_le_one, le_rfl]
  have key := (family_wired (d := d) (lam := lam) hd hlam).mono V U hVU f hmono
  have left : ∑ x, f x * wired d lam V x = wiredPr lam V E := by
    simp only [hf, ite_mul, one_mul, zero_mul, wiredPr, Finset.sum_filter]
  have right : ∑ x, f x * marginal ι (wired d lam U) x = wiredPr lam U E := by
    unfold marginal wiredPr
    simp only [Finset.mul_sum]
    rw [Finset.sum_filter]
    refine Eq.trans ?_ (Finset.sum_fiberwise Finset.univ (fun (y : U → Bool) => y ∘ ι)
      fun y => if zeroExt U y ∈ E then wired d lam U y else 0)
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_filter] at hy
    have same : zeroExt V x ∈ E ↔ zeroExt U y ∈ E := by
      refine hE _ _ fun i hi => ?_
      rw [← hy.2]
      simp [zeroExt, hW hi, hVU (hW hi), hι]
    simp only [hf, same, ite_mul, one_mul, zero_mul]
  rwa [left, right] at key

private lemma wiredPr_compl (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d))
    (E : Set (Site d → Bool)) : wiredPr lam V Eᶜ = 1 - wiredPr lam V E := by
  rw [eq_sub_iff_add_eq', ← (family_wired (d := d) (lam := lam) hd hlam).sum_one V]
  unfold wiredPr
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : zeroExt V x ∈ E <;> simp [h]

private lemma markov (μ : Measure (Site d → Bool)) (hμ : IsWiredLimit d lam μ)
    (δ : ℝ) (hδ : 0 < δ) (L : ℕ) (hL : 1 ≤ L) :
    μ.real (upperEv d L (dens d μ + δ)) ≤ dens d μ / (dens d μ + δ) := by
  have := hμ.1
  set ρ := dens d μ with hρ
  have hρ0 : 0 ≤ ρ := measureReal_nonneg
  have hL0 : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 hL) d
  have card : (pcube d L).card = L ^ d := by
    simp [pcube]
  have meas : ∀ i : Site d, MeasurableSet {ω : Site d → Bool | ω i = true} := fun i =>
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  have one : ∀ i : Site d, μ.real {ω | ω i = true} = ρ := by
    intro i
    have h := congrArg (fun m : Measure (Site d → Bool) => m.real {ω | ω 0 = true}) (hμ.2.1 i)
    have hm : Measurable fun (ω : Site d → Bool) y => ω (y + i) :=
      Measurable.of_eval fun y => measurable_pi_apply (y + i)
    simp only [map_measureReal_apply hm (meas 0)] at h
    simpa [hρ, dens] using h
  have count : (fun ω : Site d → Bool => (occ (pcube d L) ω : ℝ))
      = fun ω => ∑ i ∈ pcube d L, {ω : Site d → Bool | ω i = true}.indicator 1 ω := by
    funext ω
    simp [ArwIncompressibility.occ, Set.indicator_apply]
  have int : ∀ i : Site d, Integrable
      ({ω : Site d → Bool | ω i = true}.indicator (1 : (Site d → Bool) → ℝ)) μ := fun i =>
    (integrable_const (1 : ℝ)).indicator (meas i)
  have mean : ∫ ω, (occ (pcube d L) ω : ℝ) ∂μ = (L : ℝ) ^ d * ρ := by
    rw [count, integral_finsetSum _ fun i _ => int i]
    simp only [integral_indicator_one (meas _), one, Finset.sum_const, card, nsmul_eq_mul,
      Nat.cast_pow]
  have key := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun ω => (occ (pcube d L) ω : ℝ)) (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (by rw [count]; exact integrable_finsetSum _ fun i _ => int i) ((ρ + δ) * (L : ℝ) ^ d)
  rw [mean] at key
  rw [le_div_iff₀ (by linarith)]
  refine le_of_mul_le_mul_left ?_ hL0
  unfold upperEv
  linear_combination key

theorem LimitFacts_holds : LimitFacts := by
  intro d lam hd hlam
  refine ⟨fun z V E => wiredPr_shift hd hlam z V E, fun μ hμ => ⟨fun W E hE => ?_,
    fun δ hδ L hL => markov μ hμ δ hδ L hL⟩⟩
  refine ⟨tendsto_local hE μ hμ, fun hup V hW => ?_, fun hlow U V hW hVU => ?_⟩
  · exact ge_of_tendsto (tendsto_local hE μ hμ)
      ((eventually_ge_atTop V).mono fun U hU => wiredPr_mono hd hlam hE hup hW hU)
  · have hE' : LocalTo W Eᶜ := fun ω ω' h => not_congr (hE ω ω' h)
    have mono : ∀ U, V ⊆ U → wiredPr lam U E ≤ wiredPr lam V E := by
      intro U hU
      have := wiredPr_mono hd hlam hE' hlow.compl hW hU
      rwa [wiredPr_compl hd hlam, wiredPr_compl hd hlam, sub_le_sub_iff_left] at this
    exact ⟨mono U hVU,
      le_of_tendsto (tendsto_local hE μ hμ) ((eventually_ge_atTop V).mono mono)⟩

end ArwIncompressibility
