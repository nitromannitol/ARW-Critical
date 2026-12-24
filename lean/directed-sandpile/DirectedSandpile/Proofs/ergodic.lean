/-
Lemma ergodic: isoCube_L1, ergodic_subadd, ergodicAt_ae.
-/
import DirectedSandpile.Defs
import RandomSandpile.Infra.SubadditiveCubes
import DirectedSandpile.Proofs.all_boxes
import DirectedSandpile.Proofs.box_tendsto
import DirectedSandpile.Proofs.mu_subaddFn

open MeasureTheory Filter Topology
open scoped ENNReal Pointwise

namespace DirectedSandpile

open LatticeProb (Site unit latticeCube)

variable {d : ℕ}

/-- `ℤ × ℤ^d` as `ℤ^(d+1)`. -/
private def erg_e (d : ℕ) : Pt d ≃+ Site (d + 1) where
  toFun z := Fin.cons z.1 z.2
  invFun y := (y 0, Fin.tail y)
  left_inv z := by simp
  right_inv y := Fin.cons_self_tail y
  map_add' a b := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

private def erg_clamp (a b : ℤ) (η : Config d) : Config d := fun z => max a (min b (η z))

private lemma erg_biUnion {ηmin ηmax : ℤ} {C : ℝ} {m : Finset (Pt d) → Config d → ℝ}
    (hm : SubaddFn ηmin ηmax C m) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (A : ι → Finset (Pt d)) (η : Config d) :
    m (s.biUnion A) η ≤ ∑ i ∈ s, m (A i) η := by
  induction s using Finset.induction_on with
  | empty => simp [hm.empty]
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (hm.union _ _ _).trans (add_le_add le_rfl ih)

private lemma erg_card (d k : ℕ) : (isoCube d k).card = k ^ (d + 1) := by
  simp [isoCube, Finset.card_product, Fintype.card_piFinset, Int.card_Ioc]
  ring

private lemma erg_iso (d n : ℕ) :
    isoCube d n = ((latticeCube (d + 1) n).image (erg_e d).symm).image
      (· + ((1, fun _ => 1) : Pt d)) := by
  have key : ∀ z : Pt d, z ∈ isoCube d n ↔
      erg_e d (z - (1, fun _ => 1)) ∈ latticeCube (d + 1) n := by
    intro z
    have e0 : erg_e d (z - (1, fun _ => 1)) 0 = z.1 - 1 := rfl
    have es : ∀ i : Fin d, erg_e d (z - (1, fun _ => 1)) i.succ = z.2 i - 1 := fun i => by
      simp [erg_e]
    simp only [isoCube, latticeCube, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Ioc,
      Finset.mem_Icc, Pi.le_def, Fin.forall_fin_succ, e0, es, Pi.zero_apply]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨by omega, fun i => ?_⟩, ⟨by omega, fun i => ?_⟩⟩
      · have := h2 i; omega
      · have := h2 i; omega
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      refine ⟨by omega, fun i => ?_⟩
      have := h2 i; have := h4 i; omega
  ext z
  rw [key]
  simp only [Finset.mem_image]
  constructor
  · intro hz
    refine ⟨z - (1, fun _ => 1), ⟨_, hz, ?_⟩, sub_add_cancel _ _⟩
    exact (erg_e d).symm_apply_apply _
  · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
    rw [add_sub_cancel_right, AddEquiv.apply_symm_apply]
    exact hy

private lemma erg_one (n k : ℕ) (hk : 1 ≤ k) (t : ℤ) :
    (0 < t ∧ t ≤ ((n * k : ℕ) : ℤ)) ↔
      ∃ q : ℤ, (0 ≤ q ∧ q < n) ∧ 0 < t - k * q ∧ t - k * q ≤ k := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    have e := Int.mul_ediv_add_emod (t - 1) k
    have r0 := Int.emod_nonneg (t - 1) hk'.ne'
    have r1 := Int.emod_lt_of_pos (t - 1) hk'
    refine ⟨(t - 1) / k, ⟨Int.ediv_nonneg (by omega) hk'.le, ?_⟩, by omega, by omega⟩
    exact Int.ediv_lt_of_lt_mul hk' (by omega)
  · rintro ⟨q, ⟨q0, qn⟩, h1, h2⟩
    have a : 0 ≤ (k : ℤ) * q := mul_nonneg hk'.le q0
    have b : (k : ℤ) * (q + 1) ≤ k * n := mul_le_mul_of_nonneg_left (by omega) hk'.le
    rw [mul_add, mul_one] at b
    rw [mul_comm (n : ℤ)]
    omega

private def erg_Q (d n : ℕ) : Finset (Pt d) :=
  Finset.Ico (0 : ℤ) (n : ℤ) ×ˢ Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) (n : ℤ)

private lemma erg_tiles (d n k : ℕ) (hk : 1 ≤ k) :
    isoCube d (n * k) = (erg_Q d n).biUnion (tile d k) := by
  have mt : ∀ q z : Pt d, z ∈ tile d k q ↔
      (0 < z.1 - k * q.1 ∧ z.1 - k * q.1 ≤ k) ∧
        ∀ i, 0 < z.2 i - k * q.2 i ∧ z.2 i - k * q.2 i ≤ k := by
    intro q z
    have : z ∈ tile d k q ↔ z - (k : ℤ) • q ∈ isoCube d k := by
      simp only [tile, Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rwa [add_sub_cancel_right]
      · intro h
        exact ⟨_, h, sub_add_cancel _ _⟩
    rw [this]
    simp [isoCube, Finset.mem_product, Fintype.mem_piFinset]
  ext z
  simp only [Finset.mem_biUnion, mt]
  simp only [isoCube, erg_Q, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Ioc,
    Finset.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨q, hq, hq'⟩ := (erg_one n k hk z.1).1 h1
    choose p hp hp' using fun i => (erg_one n k hk (z.2 i)).1 (h2 i)
    exact ⟨(q, p), ⟨hq, hp⟩, hq', hp'⟩
  · rintro ⟨q, ⟨hq1, hq2⟩, h1, h2⟩
    exact ⟨(erg_one n k hk z.1).2 ⟨q.1, hq1, h1⟩,
      fun i => (erg_one n k hk (z.2 i)).2 ⟨q.2 i, hq2 i, h2 i⟩⟩

/-- The integral of `m A` over a translate of `A`. -/
private lemma erg_int_shift {P : Measure (Config d)} {ηmin ηmax : ℤ} (hP : Hyp P ηmin ηmax)
    {C : ℝ} {m : Finset (Pt d) → Config d → ℝ} (hm : SubaddFn ηmin ηmax C m)
    (A : Finset (Pt d)) (y : Pt d) :
    ∫ η, m (A.image (· + y)) η ∂P = ∫ η, m A η ∂P := by
  have h := integral_map (μ := P) (hP.stationary y).measurable.aemeasurable (f := m A)
    (hm.meas A).aestronglyMeasurable
  rw [(hP.stationary y).map_eq] at h
  rw [h]
  exact integral_congr_ae (Eventually.of_forall fun η => hm.cov y A η)

private lemma erg_bound {ηmin ηmax : ℤ} {C : ℝ} {m : Finset (Pt d) → Config d → ℝ}
    (hm : SubaddFn ηmin ηmax C m) (A : Finset (Pt d)) (η : Config d) (hη : Bdd ηmin ηmax η)
    (N : ℝ) (hN : (A.card : ℝ) = N) (hC : 0 ≤ C) : 0 ≤ m A η / N ∧ m A η / N ≤ C := by
  have h0 := hm.nonneg A η
  have h1 := hm.le A η hη
  rw [hN] at h1
  have hN0 : (0 : ℝ) ≤ N := by rw [← hN]; positivity
  exact ⟨div_nonneg h0 hN0, div_le_of_le_mul₀ hN0 hC h1⟩

theorem isoCube_L1 (hd : 1 ≤ d) (P : Measure (Config d)) (ηmin ηmax : ℤ) (hP : Hyp P ηmin ηmax)
    (C : ℝ) (hC : 0 ≤ C) (m : Finset (Pt d) → Config d → ℝ) (hm : SubaddFn ηmin ηmax C m) :
    ∃ γ : ℝ, 0 ≤ γ ∧
      (∀ k : ℕ, 1 ≤ k → γ * (k : ℝ) ^ (d + 1) ≤ ∫ η, m (isoCube d k) η ∂P) ∧
      Tendsto (fun k : ℕ => ∫ η, |m (isoCube d k) η / (k : ℝ) ^ (d + 1) - γ| ∂P) atTop (𝓝 0) := by
  have := hP.prob
  have hab : ηmin ≤ ηmax := by
    obtain ⟨η, hη⟩ := hP.bounds.exists
    exact (hη 0).1.trans (hη 0).2
  have hcl : ∀ η : Config d, Bdd ηmin ηmax (erg_clamp ηmin ηmax η) := fun η z =>
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hcl' : ∀ η : Config d, Bdd ηmin ηmax η → erg_clamp ηmin ηmax η = η := by
    intro η hη
    funext z
    have := hη z
    simp only [erg_clamp]
    omega
  set e := erg_e d with he
  let Φ : Config d → RandomSandpile.Config (d + 1) := fun η y => η (e.symm y)
  let Ψ : RandomSandpile.Config (d + 1) → Config d := fun ξ z => ξ (e z)
  have hΦm : Measurable Φ := measurable_pi_iff.2 fun y => measurable_pi_apply _
  have hΨm : Measurable fun ξ => erg_clamp ηmin ηmax (Ψ ξ) :=
    measurable_pi_iff.2 fun z =>
      (measurable_of_countable fun n : ℤ => max ηmin (min ηmax n)).comp
        (measurable_pi_apply (e z))
  classical
  let f : RandomSandpile.Config (d + 1) → Set (Site (d + 1)) → ℝ := fun ξ A =>
    if h : A.Finite then m (h.toFinset.image e.symm) (erg_clamp ηmin ηmax (Ψ ξ)) else 0
  have hfe : ∀ ξ (A : Set (Site (d + 1))) (h : A.Finite),
      f ξ A = m (h.toFinset.image e.symm) (erg_clamp ηmin ηmax (Ψ ξ)) := fun ξ A h => dite_eq_left h
  have hf : RandomSandpile.IsSubadditiveProcess C f := by
    constructor
    · intro ξ
      refine ⟨?_, ?_⟩
      · intro k A B hA hB _ hAB
        have hA' : A.Finite := hA
        have hB' : ∀ j, (B j).Finite := hB
        rw [hfe ξ A hA']
        simp only [fun j => hfe ξ (B j) (hB' j)]
        have : hA'.toFinset = Finset.univ.biUnion fun j => (hB' j).toFinset := by
          ext x
          simp [hAB]
        rw [this, Finset.biUnion_image]
        exact erg_biUnion hm _ _ _
      · intro A hA
        have hA' : A.Finite := hA
        rw [hfe ξ A hA']
        refine ⟨hm.nonneg _ _, (hm.le _ _ (hcl _)).trans_eq ?_⟩
        rw [Finset.card_image_of_injective _ e.symm.injective,
          Set.ncard_eq_toFinset_card A hA']
    · intro A hA
      have hA' : A.Finite := hA
      simp only [fun ξ => hfe ξ A hA']
      exact (hm.meas _).comp hΨm
    · intro y A hA ξ
      have hA' : A.Finite := hA
      have hyA : (y +ᵥ A).Finite := hA'.vadd_set
      rw [hfe (RandomSandpile.shift y ξ) A hA', hfe ξ (y +ᵥ A) hyA]
      have h1 : hyA.toFinset.image e.symm
          = (hA'.toFinset.image e.symm).image (· + e.symm y) := by
        have h2 : hyA.toFinset = hA'.toFinset.image (y + ·) := by
          ext x
          simp only [Set.Finite.mem_toFinset, Set.mem_vadd_set, vadd_eq_add, Finset.mem_image]
        rw [h2, Finset.image_image, Finset.image_image]
        refine Finset.image_congr fun x _ => ?_
        simp [add_comm]
      rw [h1, hm.cov]
      congr 1
      funext z
      simp only [erg_clamp, Ψ, DirectedSandpile.shift, RandomSandpile.shift]
      rw [map_add, AddEquiv.apply_symm_apply, add_comm]
  have hΦshift : ∀ (z : Pt d) (η : Config d),
      Φ (DirectedSandpile.shift z η) = RandomSandpile.shift (e z) (Φ η) := by
    intro z η
    funext x
    simp only [Φ, DirectedSandpile.shift, RandomSandpile.shift]
    rw [map_add, AddEquiv.symm_apply_apply, add_comm]
  have : IsProbabilityMeasure (P.map Φ) :=
    ⟨by rw [Measure.map_apply hΦm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let E : RandomSandpile.RandomEnvironment (d + 1) :=
    { P := P.map Φ
      ηmin := ηmin
      ηmax := ηmax
      bounded := fun x => by
        rw [ae_map_iff hΦm.aemeasurable]
        · filter_upwards [hP.bounds] with η hη
          exact hη _
        · exact (MeasurableSet.of_discrete :
              MeasurableSet {n : ℤ | ηmin ≤ n ∧ n ≤ ηmax}).preimage
            (measurable_pi_apply (X := fun _ : Site (d + 1) => ℤ) x)
      stationary := fun y => by
        have hsm : Measurable (RandomSandpile.shift (d := d + 1) y) :=
          measurable_pi_iff.2 fun z => measurable_pi_apply _
        refine ⟨hsm, ?_⟩
        have hcomp : RandomSandpile.shift y ∘ Φ = Φ ∘ DirectedSandpile.shift (e.symm y) := by
          funext η
          simp only [Function.comp_apply, hΦshift, AddEquiv.apply_symm_apply]
        rw [Measure.map_map hsm hΦm, hcomp,
          ← Measure.map_map hΦm (hP.stationary _).measurable, (hP.stationary _).map_eq]
      ergodic := fun S hS hinv => by
        rw [Measure.map_apply hΦm hS]
        refine hP.ergodic _ (hΦm hS) fun z => ?_
        ext η
        change Φ (DirectedSandpile.shift z η) ∈ S ↔ Φ η ∈ S
        rw [hΦshift]
        exact Set.ext_iff.1 (hinv (e z)) (Φ η) }
  obtain ⟨a, ha0, haC, hcube⟩ :=
    RandomSandpile.exists_ae_tendsto_cube_const (d := d + 1) (by omega) E hf
  set L : ℕ → Finset (Pt d) := fun n => (latticeCube (d + 1) n).image e.symm with hL
  have hQ : ∀ᵐ η ∂P, Bdd ηmin ηmax η ∧
      Tendsto (fun n : ℕ => m (L n) η / (n : ℝ) ^ (d + 1)) atTop (𝓝 a) := by
    have h1 := ae_of_ae_map (μ := P) hΦm.aemeasurable hcube
    filter_upwards [h1, hP.bounds] with η h1 h2
    refine ⟨h2, h1.congr fun n => ?_⟩
    have hfin : ((latticeCube (d + 1) n : Finset (Site (d + 1))) : Set (Site (d + 1))).Finite :=
      Finset.finite_toSet _
    rw [hfe _ _ hfin, Finset.finite_toSet_toFinset]
    have : Ψ (Φ η) = η := by
      funext z
      simp only [Ψ, Φ, AddEquiv.symm_apply_apply]
    rw [this, hcl' η h2]
  have hae : ∀ᵐ η ∂P, Bdd ηmin ηmax η ∧
      Tendsto (fun n : ℕ => m (isoCube d n) η / (n : ℝ) ^ (d + 1)) atTop (𝓝 a) := by
    have h1 := (hP.stationary (1, fun _ => 1)).quasiMeasurePreserving.ae hQ
    filter_upwards [h1, hP.bounds] with η h1 h2
    refine ⟨h2, h1.2.congr fun n => ?_⟩
    rw [erg_iso d n, hm.cov]
  have hb : ∀ᵐ η ∂P, ∀ n : ℕ, 0 ≤ m (isoCube d n) η / (n : ℝ) ^ (d + 1) ∧
      m (isoCube d n) η / (n : ℝ) ^ (d + 1) ≤ C := by
    filter_upwards [hae] with η hη n
    exact erg_bound hm _ η hη.1 _ (by rw [erg_card]; push_cast; rfl) hC
  have hgm : ∀ n : ℕ, Measurable fun η => m (isoCube d n) η / (n : ℝ) ^ (d + 1) := fun n =>
    (hm.meas _).div_const _
  have hL1 : Tendsto (fun k : ℕ => ∫ η, |m (isoCube d k) η / (k : ℝ) ^ (d + 1) - a| ∂P)
      atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => C)
      (F := fun (n : ℕ) η => |m (isoCube d n) η / (n : ℝ) ^ (d + 1) - a|) (f := fun _ => (0 : ℝ))
      (fun n => (((hgm n).sub_const a).norm).aestronglyMeasurable) (integrable_const C)
      (fun n => by
        filter_upwards [hb] with η hη
        rw [Real.norm_eq_abs, abs_abs, abs_le]
        have := hη n
        constructor <;> linarith)
      (by
        filter_upwards [hae] with η hη
        have := (hη.2.sub_const a).abs
        rwa [sub_self, abs_zero] at this)
    simpa using h
  have hlim : Tendsto (fun n : ℕ => ∫ η, m (isoCube d n) η / (n : ℝ) ^ (d + 1) ∂P)
      atTop (𝓝 a) := by
    have h := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => C)
      (F := fun (n : ℕ) η => m (isoCube d n) η / (n : ℝ) ^ (d + 1)) (f := fun _ => a)
      (fun n => (hgm n).aestronglyMeasurable) (integrable_const C)
      (fun n => by
        filter_upwards [hb] with η hη
        rw [Real.norm_eq_abs, abs_of_nonneg (hη n).1]
        exact (hη n).2)
      (by filter_upwards [hae] with η hη using hη.2)
    simpa using h
  refine ⟨a, ha0, fun k hk => ?_, hL1⟩
  have hint : ∀ A : Finset (Pt d), Integrable (m A) P := fun A => by
    refine Integrable.of_bound (hm.meas A).aestronglyMeasurable (C * A.card) ?_
    filter_upwards [hP.bounds] with η hη
    rw [Real.norm_eq_abs, abs_of_nonneg (hm.nonneg A η)]
    exact hm.le A η hη
  have hsub : ∀ n : ℕ, ∫ η, m (isoCube d (n * k)) η ∂P
      ≤ (n : ℝ) ^ (d + 1) * ∫ η, m (isoCube d k) η ∂P := by
    intro n
    have h1 : ∫ η, m (isoCube d (n * k)) η ∂P
        ≤ ∫ η, ∑ q ∈ erg_Q d n, m (tile d k q) η ∂P := by
      refine integral_mono (hint _) (integrable_finsetSum _ fun q _ => hint _) fun η => ?_
      rw [erg_tiles d n k hk]
      exact erg_biUnion hm _ _ _
    rw [integral_finsetSum _ fun q _ => hint _] at h1
    have h2 : ∀ q : Pt d, ∫ η, m (tile d k q) η ∂P = ∫ η, m (isoCube d k) η ∂P := fun q =>
      erg_int_shift hP hm _ _
    have h3 : (erg_Q d n).card = n ^ (d + 1) := by
      simp [erg_Q, Finset.card_product, Fintype.card_piFinset, Int.card_Ico]
      ring
    simp only [h2, Finset.sum_const, h3, nsmul_eq_mul] at h1
    push_cast at h1
    exact h1
  have hk' : (0 : ℝ) < (k : ℝ) ^ (d + 1) := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  have hmul : Tendsto (fun n : ℕ => n * k) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hk) tendsto_id
  have hle : a ≤ (∫ η, m (isoCube d k) η ∂P) / (k : ℝ) ^ (d + 1) := by
    refine le_of_tendsto (hlim.comp hmul) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) ^ (d + 1) := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    simp only [Function.comp_apply]
    rw [integral_div, Nat.cast_mul, mul_pow, div_le_div_iff₀ (mul_pos hn' hk') hk']
    have := mul_le_mul_of_nonneg_right (hsub n) hk'.le
    linarith
  exact (le_div_iff₀ hk').1 hle

private lemma erg_box_ext (V W : Box d) (h0 : V.t0 = W.t0) (h1 : V.t1 = W.t1)
    (hl : ∀ i, V.lo i = W.lo i) (hh : ∀ i, V.hi i = W.hi i) : V = W := by
  obtain ⟨a, b, c, e, _, _⟩ := V
  obtain ⟨a', b', c', e', _, _⟩ := W
  obtain rfl : c = c' := funext hl
  obtain rfl : e = e' := funext hh
  subst h0 h1
  rfl

theorem ergodic_subadd (hd : 1 ≤ d) (P : Measure (Config d)) (ηmin ηmax : ℤ)
    (hP : Hyp P ηmin ηmax) (C : ℝ) (hC : 0 ≤ C) (m : Finset (Pt d) → Config d → ℝ)
    (hm : SubaddFn ηmin ηmax C m) :
    ∃ γ : ℝ, 0 ≤ γ ∧
      (∀ᵐ η ∂P, ∀ W : Box d,
        Tendsto (fun R : ℝ => m (W.lattice R) η / ((W.lattice R).card : ℝ)) atTop (𝓝 γ)) ∧
      Tendsto (fun k : ℕ => (∫ η, m (cube d k) η ∂P) / (k : ℝ) ^ (d + 2)) atTop (𝓝 γ) := by
  have := hP.prob
  obtain ⟨γ, hγ, hlow, hL1⟩ := isoCube_L1 hd P ηmin ηmax hP C hC m hm
  have hγC : γ ≤ C := by
    have h1 := hlow 1 le_rfl
    have h2 : ∫ η, m (isoCube d 1) η ∂P ≤ ∫ _ : Config d, C ∂P := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun η => hm.nonneg _ _)
        (integrable_const C) ?_
      filter_upwards [hP.bounds] with η hη
      have := hm.le (isoCube d 1) η hη
      rwa [erg_card, one_pow, Nat.cast_one, mul_one] at this
    rw [integral_const] at h2
    simp at h1 h2
    linarith
  have hrat : ∀ᵐ η ∂P, ∀ p : ℚ × ℚ × (Fin d → ℚ) × (Fin d → ℚ), ∀ W : Box d,
      W.t0 = p.1 → W.t1 = p.2.1 → (∀ i, W.lo i = p.2.2.1 i) → (∀ i, W.hi i = p.2.2.2 i) →
      Tendsto (fun R : ℝ => m (W.lattice R) η / ((W.lattice R).card : ℝ)) atTop (𝓝 γ) := by
    rw [ae_all_iff]
    intro p
    by_cases h : ∃ V : Box d, V.t0 = p.1 ∧ V.t1 = p.2.1 ∧ (∀ i, V.lo i = p.2.2.1 i) ∧
        (∀ i, V.hi i = p.2.2.2 i)
    · obtain ⟨V, h0, h1, h2, h3⟩ := h
      filter_upwards [DirectedSandpile.box_tendsto hd P ηmin ηmax hP C hC m hm γ hγ hlow hL1 V]
        with η hη W g0 g1 g2 g3
      obtain rfl : W = V := erg_box_ext W V (g0.trans h0.symm) (g1.trans h1.symm)
        (fun i => (g2 i).trans (h2 i).symm) (fun i => (g3 i).trans (h3 i).symm)
      exact hη
    · exact Eventually.of_forall fun η W g0 g1 g2 g3 => absurd ⟨W, g0, g1, g2, g3⟩ h
  have hall : ∀ᵐ η ∂P, Bdd ηmin ηmax η ∧ ∀ W : Box d,
      Tendsto (fun R : ℝ => m (W.lattice R) η / ((W.lattice R).card : ℝ)) atTop (𝓝 γ) := by
    filter_upwards [hrat, hP.bounds] with η h1 h2
    refine ⟨h2, DirectedSandpile.all_boxes C γ hC hγ hγC (fun A => m A η) (fun A => hm.nonneg A η)
      (fun A => hm.le A η h2) (fun A B => hm.union A B η) fun W hW => ?_⟩
    obtain ⟨⟨q0, g0⟩, ⟨q1, g1⟩, g2, g3⟩ := hW
    choose q2 g2 using g2
    choose q3 g3 using g3
    exact h1 (q0, q1, q2, q3) W g0 g1 g2 g3
  refine ⟨γ, hγ, hall.mono fun η h => h.2, ?_⟩
  set W1 : Box d := ⟨0, 1, fun _ => 0, fun _ => 1, one_pos, fun _ => one_pos⟩ with hW1
  have hlat : ∀ k : ℕ, W1.lattice k = cube d k := by
    intro k
    have h2 : ⌊((k : ℝ)) ^ 2⌋ = (k : ℤ) ^ 2 := by
      rw [← Int.floor_intCast (R := ℝ) ((k : ℤ) ^ 2)]
      push_cast
      rfl
    simp [Box.lattice, cube, hW1, h2]
  have hcard : ∀ k : ℕ, ((cube d k).card : ℝ) = (k : ℝ) ^ (d + 2) := by
    intro k
    have : (cube d k).card = k ^ (d + 2) := by
      have h2 : ((k : ℤ) ^ 2).toNat = k ^ 2 := by
        rw [← Nat.cast_pow, Int.toNat_natCast]
      simp [cube, Finset.card_product, Fintype.card_piFinset, Int.card_Ioc, h2]
      ring
    rw [this, Nat.cast_pow]
  have h := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => C)
    (F := fun (k : ℕ) η => m (cube d k) η / (k : ℝ) ^ (d + 2)) (f := fun _ => γ)
    (fun k => ((hm.meas _).div_const _).aestronglyMeasurable) (integrable_const C)
    (fun k => by
      filter_upwards [hP.bounds] with η hη
      have := erg_bound hm (cube d k) η hη _ (hcard k) hC
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]
      exact this.2)
    (by
      filter_upwards [hall] with η hη
      refine ((hη.2 W1).comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr fun k => ?_
      simp only [Function.comp_apply, hlat, hcard])
  simpa [integral_div] using h

/-- From the real limit to `ℝ≥0∞`, for `μ` or `μ*`. -/
private lemma erg_ennreal (hd : 1 ≤ d) (P : Measure (Config d)) (ηmin ηmax : ℤ)
    (hP : Hyp P ηmin ηmax) (C : ℝ) (hC : 0 ≤ C) (g : Finset (Pt d) → Config d → ℝ≥0∞)
    (hg : ∀ A η, g A η ≠ ⊤) (hm : SubaddFn ηmin ηmax C (fun A η => (g A η).toReal)) :
    ∃ γ : ℝ, limsup (fun k : ℕ => (∫⁻ η, g (cube d k) η ∂P) / (k : ℝ≥0∞) ^ (d + 2)) atTop
        = ENNReal.ofReal γ ∧
      ∀ᵐ η ∂P, ∀ W : Box d,
        Tendsto (fun R : ℝ => g (W.lattice R) η / ((W.lattice R).card : ℝ≥0∞)) atTop
          (𝓝 (ENNReal.ofReal γ)) := by
  have := hP.prob
  obtain ⟨γ, -, hae, hint⟩ := ergodic_subadd hd P ηmin ηmax hP C hC _ hm
  refine ⟨γ, ?_, ?_⟩
  · refine Tendsto.limsup_eq ((ENNReal.tendsto_ofReal hint).congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0 : ℝ) < (k : ℝ) ^ (d + 2) := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    have hi : Integrable (fun η => (g (cube d k) η).toReal) P := by
      refine Integrable.of_bound (hm.meas _).aestronglyMeasurable (C * (cube d k).card) ?_
      filter_upwards [hP.bounds] with η hη
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact hm.le _ η hη
    rw [ENNReal.ofReal_div_of_pos hk', ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast,
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    simp only [ENNReal.ofReal_toReal (hg _ _)]
  · filter_upwards [hae] with η hη W
    have hne : ∀ᶠ R : ℝ in atTop, 0 < (W.lattice R).card := by
      have h1 : Tendsto (fun R : ℝ => R ^ 2 * (W.t1 - W.t0)) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).atTop_mul_const (sub_pos.2 W.t_lt)
      have h2 : ∀ i, ∀ᶠ R : ℝ in atTop, 1 ≤ R * (W.hi i - W.lo i) := fun i =>
        (tendsto_id.atTop_mul_const (sub_pos.2 (W.lt i))).eventually_ge_atTop 1
      have key : ∀ a b : ℝ, a + 1 ≤ b → ⌊a⌋ < ⌊b⌋ := by
        intro a b hab
        have := Int.floor_mono hab
        rw [Int.floor_add_one] at this
        omega
      filter_upwards [h1.eventually_ge_atTop 1, eventually_all.2 h2] with R hR1 hR2
      refine Finset.card_pos.2 (Finset.Nonempty.product ?_ ?_)
      · exact Finset.nonempty_Ioc.2 (key _ _ (by rw [mul_sub] at hR1; linarith))
      · exact Fintype.piFinset_nonempty.2 fun i =>
          Finset.nonempty_Ioc.2 (key _ _ (by have := hR2 i; rw [mul_sub] at this; linarith))
    refine (ENNReal.tendsto_ofReal (hη W)).congr' ?_
    filter_upwards [hne] with R hR
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hR), ENNReal.ofReal_toReal (hg _ _),
      ENNReal.ofReal_natCast]

theorem ergodicAt_ae (hd : 1 ≤ d) (P : Measure (Config d)) (ηmin ηmax : ℤ)
    (hP : Hyp P ηmin ηmax) (M : SymMat d) (h s : ℝ) :
    (∀ᵐ η ∂P, ErgodicAt P η M h s) ∧ muBar P M h s ≠ ⊤ ∧ muStarBar P M h s ≠ ⊤ := by
  obtain ⟨hfin, C, hC, hm, hm'⟩ := DirectedSandpile.mu_subaddFn ηmin ηmax M h s
  obtain ⟨γ, h1, h2⟩ := erg_ennreal hd P ηmin ηmax hP C hC (fun A η => mu A η M h s)
    (fun A η => (hfin A η).1) hm
  obtain ⟨γ', h1', h2'⟩ := erg_ennreal hd P ηmin ηmax hP C hC (fun A η => muStar A η M h s)
    (fun A η => (hfin A η).2) hm'
  have e : muBar P M h s = ENNReal.ofReal γ := h1
  have e' : muStarBar P M h s = ENNReal.ofReal γ' := h1'
  refine ⟨?_, e ▸ ENNReal.ofReal_ne_top, e' ▸ ENNReal.ofReal_ne_top⟩
  filter_upwards [h2, h2'] with η g g' W
  rw [e, e']
  exact ⟨g W, g' W⟩

end DirectedSandpile
