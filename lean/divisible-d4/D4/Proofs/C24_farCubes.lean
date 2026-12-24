-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
C24 (l.1101-1102): the increments after time `k` at far sites are independent of each other and
of the earlier fields.  The kernel has finite range, so the covariance of the increments at far
sites vanishes, and the fields are jointly Gaussian.
-/
import D4.Pieces.Charge
import D4.Pieces.Scales
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- Differences of values of a Gaussian process form a Gaussian process. -/
private lemma C24_farCubes_gauss {Ω S T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) (f g : S → T) (c : S → ℝ) :
    IsGaussianProcess (fun s ω => X (f s) ω - c s * X (g s) ω) P := by
  classical
  exact hX.of_isGaussianProcess fun s => ⟨{f s, g s},
    { toFun := fun x => x ⟨f s, by simp⟩ - c s * x ⟨g s, by simp⟩
      map_add' := fun x y => by
        simp only [Pi.add_apply]
        ring
      map_smul' := fun a x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring },
    fun ω => by simp⟩

/-- `τ` is at most `N` and nondecreasing below `V(N)`. -/
private lemma C24_farCubes_tau (χ : ℝ → ℝ) (N : ℝ) (hN : 0 ≤ N) {s s' : ℝ} (hss : s ≤ s')
    (hs' : s' ≤ Vsc χ N) : tau χ s ≤ tau χ s' := by
  refine csInf_le_csInf ⟨0, fun t ht => ht.1⟩ ⟨N, hN, hs'⟩ fun t ht => ?_
  exact ⟨ht.1, hss.trans ht.2⟩

theorem C24_farCubes_holds (h1 : S02_range) : C24_farCubes := by
  intro χ hχ
  obtain ⟨R, hR1, hR, _⟩ := h1 χ hχ
  refine ⟨R, by linarith, ?_⟩
  intro N k hN hk hkn Ω _ P _ h Fl hL Q1 Q2 hsep incr
  -- covariances of the field
  have hmem : ∀ (s : ℝ) (x : Z4), MemLp (h s x) 2 P := fun s x =>
    (hL.gaussian.hasGaussianLaw_eval (Sum.inl (s, x))).memLp_two
  have hcov : ∀ s ∈ Set.Icc 0 (Vsc χ N), ∀ s' ∈ Set.Icc 0 (Vsc χ N), ∀ x y : Z4,
      cov[h s x, h s' y; P] = covH χ N s s' x y := by
    intro s hs s' hs' x y
    rw [covariance_eq_sub (hmem s x) (hmem s' y), hL.centred_h, hL.centred_h]
    simp only [mul_zero, sub_zero]
    exact hL.cov_h s hs s' hs' x y
  have hkmem : k ∈ Set.Icc 0 (Vsc χ N) := ⟨hk, hkn⟩
  have hsub : ∀ s ∈ Set.Icc k (Vsc χ N), s ∈ Set.Icc 0 (Vsc χ N) := fun s hs =>
    ⟨hk.trans hs.1, hs.2⟩
  -- against the earlier fields
  have hpast : ∀ s ∈ Set.Icc k (Vsc χ N), ∀ q ∈ Set.Icc (0 : ℝ) k, ∀ x y : Z4,
      cov[fun ω => h s x ω - h k x ω, h q y; P] = 0 := by
    intro s hs q hq x y
    have hq' : q ∈ Set.Icc 0 (Vsc χ N) := ⟨hq.1, hq.2.trans hkn⟩
    show cov[h s x - h k x, h q y; P] = 0
    rw [covariance_sub_left (hmem s x) (hmem k x) (hmem q y), hcov s (hsub s hs) q hq',
      hcov k hkmem q hq']
    unfold covH
    rw [min_eq_right (hq.2.trans hs.1), min_eq_right hq.2, sub_self]
  -- between far sites
  have hfar : ∀ s ∈ Set.Icc k (Vsc χ N), ∀ s' ∈ Set.Icc k (Vsc χ N), ∀ x ∈ Q1, ∀ y ∈ Q2,
      cov[fun ω => h s x ω - h k x ω, fun ω => h s' y ω - h k y ω; P] = 0 := by
    intro s hs s' hs' x hx y hy
    have hm : k ≤ min s s' := le_min hs.1 hs'.1
    have hmn : min s s' ≤ Vsc χ N := (min_le_left _ _).trans hs.2
    have heq : covH χ N s s' x y = covH χ N k k x y := by
      unfold covH
      rw [min_self]
      have hτ : tau χ (Vsc χ N - min s s') ≤ tau χ (Vsc χ N - k) :=
        C24_farCubes_tau χ N hN.le (by linarith) (by linarith)
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
        (Set.Ioc_subset_Ioc_left hτ) fun t ht => ?_
      have ht0 : 0 < t :=
        lt_of_le_of_lt (Real.sInf_nonneg fun u hu => hu.1) ht.1.1
      have htk : t ≤ tau χ (Vsc χ N - k) := by
        by_contra hcon
        exact ht.2 ⟨not_le.1 hcon, ht.1.2⟩
      have htoE : toE (x - y) = toE x - toE y := by
        ext i
        simp [toE]
      have hzero : Klat χ t (x - y) = 0 := by
        refine hR t ht0 (x - y) ?_
        rw [htoE]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left htk (by linarith)) (hsep x hx y hy)
      rw [hzero, zero_div]
    show cov[h s x - h k x, h s' y - h k y; P] = 0
    rw [covariance_sub_left (hmem s x) (hmem k x) ((hmem s' y).sub (hmem k y)),
      covariance_sub_right (hmem s x) (hmem s' y) (hmem k y),
      covariance_sub_right (hmem k x) (hmem s' y) (hmem k y),
      hcov s (hsub s hs) s' (hsub s' hs'), hcov s (hsub s hs) k hkmem,
      hcov k hkmem s' (hsub s' hs'), hcov k hkmem k hkmem, heq]
    have h2 : covH χ N s k x y = covH χ N k k x y := by
      unfold covH
      rw [min_eq_right hs.1, min_self]
    have h3 : covH χ N k s' x y = covH χ N k k x y := by
      unfold covH
      rw [min_eq_left hs'.1, min_self]
    rw [h2, h3]
    ring
  -- the three families and their joint law
  let X1 : Set.Icc k (Vsc χ N) × Q1 → Ω → ℝ := fun p ω => h p.1 p.2 ω - h k p.2 ω
  let X2 : Set.Icc k (Vsc χ N) × Q2 → Ω → ℝ := fun p ω => h p.1 p.2 ω - h k p.2 ω
  let Y : Set.Icc (0 : ℝ) k × Z4 → Ω → ℝ := fun q ω => h q.1 q.2 ω
  have hZ : IsGaussianProcess (Sum.elim (Sum.elim X1 X2) Y) P := by
    have hG := C24_farCubes_gauss hL.gaussian
      (S := (Set.Icc k (Vsc χ N) × Q1 ⊕ Set.Icc k (Vsc χ N) × Q2) ⊕ Set.Icc (0 : ℝ) k × Z4)
      (Sum.elim (Sum.elim (fun a => Sum.inl ((a.1 : ℝ), (a.2 : Z4)))
        (fun b => Sum.inl ((b.1 : ℝ), (b.2 : Z4)))) (fun q => Sum.inl ((q.1 : ℝ), q.2)))
      (Sum.elim (Sum.elim (fun a => Sum.inl (k, (a.2 : Z4)))
        (fun b => Sum.inl (k, (b.2 : Z4)))) (fun q => Sum.inl ((q.1 : ℝ), q.2)))
      (Sum.elim (fun _ => 1) (fun _ => 0))
    refine hG.congr fun s => Filter.EventuallyEq.of_eq (funext fun ω => ?_)
    rcases s with (a | b) | q <;> simp [X1, X2, Y]
  have m1 : ∀ p, AEMeasurable (X1 p) P := fun p =>
    ((hL.measurable_h _ _).sub (hL.measurable_h _ _)).aemeasurable
  have m2 : ∀ p, AEMeasurable (X2 p) P := fun p =>
    ((hL.measurable_h _ _).sub (hL.measurable_h _ _)).aemeasurable
  have mY : ∀ q, AEMeasurable (Y q) P := fun q => (hL.measurable_h _ _).aemeasurable
  have m12 : ∀ s, AEMeasurable (Sum.elim X1 X2 s) P := by
    rintro (a | b)
    · exact m1 a
    · exact m2 b
  refine ⟨?_, ?_⟩
  · exact IsGaussianProcess.indepFun_of_covariance_eq_zero (X := X1) (Y := X2)
      (hZ.comp_right Sum.inl) m1 m2 fun a b =>
        hfar a.1 a.1.2 b.1 b.1.2 a.2 a.2.2 b.2 b.2.2
  · have hind := IsGaussianProcess.indepFun_of_covariance_eq_zero (X := Sum.elim X1 X2) (Y := Y)
      hZ m12 mY fun s q => by
        rcases s with a | b
        · exact hpast a.1 a.1.2 q.1 q.1.2 a.2 q.2
        · exact hpast b.1 b.1.2 q.1 q.1.2 b.2 q.2
    have msplit : Measurable fun f : (Set.Icc k (Vsc χ N) × Q1 ⊕ Set.Icc k (Vsc χ N) × Q2) → ℝ =>
        ((fun a => f (Sum.inl a)), (fun b => f (Sum.inr b))) :=
      (Measurable.of_eval fun a => measurable_pi_apply
          (X := fun _ : Set.Icc k (Vsc χ N) × Q1 ⊕ Set.Icc k (Vsc χ N) × Q2 =>
              ℝ) (Sum.inl a)).prodMk
        (Measurable.of_eval fun b => measurable_pi_apply
          (X := fun _ : Set.Icc k (Vsc χ N) × Q1 ⊕ Set.Icc k (Vsc χ N) × Q2 => ℝ) (Sum.inr b))
    exact hind.comp msplit measurable_id

end D4
