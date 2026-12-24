-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
The bound for `μ` by a sum over the points (eq. mu-bound, l. 652–658, 681–701) and the two
vanishing statements (eq. mu-zero, l. 664–669). The slopes at one point lie in a set whose
sections are intervals: `d` intervals of length `k` for the space slope and, for a given space
slope, one of length `k / (2d+1)` for the height.

-/
import DirectedSandpile.Defs
import DirectedSandpile.Proofs.Quadratics
import DirectedSandpile.Proofs.MuBasics

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

private theorem mu_le_sum_T (f : Pt d → ℤ) (g r : Pt d → ℝ) (s : ℝ) (z : Pt d) :
    T (fun w => (f w : ℝ) - g w + s * r w) z = ((T f z : ℤ) : ℝ) - T g z + s * T r z := by
  unfold T nbr
  push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem mu_le_sum_inner (p : Rd d) (x : Site d) (i : Fin d) :
    inner ℝ p (toRd (x + unit i)) = inner ℝ p (toRd x) + p i ∧
      inner ℝ p (toRd (x - unit i)) = inner ℝ p (toRd x) - p i := by
  have h1 : toRd (x + unit i) = toRd x + EuclideanSpace.single i (1 : ℝ) := by
    ext j
    by_cases h : j = i <;> simp [toRd, LatticeProb.unit, h]
  have h2 : toRd (x - unit i) = toRd x - EuclideanSpace.single i (1 : ℝ) := by
    ext j
    by_cases h : j = i <;> simp [toRd, LatticeProb.unit, h]
  rw [h1, h2, inner_add_right, inner_sub_right, EuclideanSpace.inner_single_right]
  simp

/-- The volume of a set over a box whose fibres are intervals of length `L`. -/
private theorem mu_le_sum_volume (lo hi : Fin d → ℝ) (b : Rd d → ℝ) (hb : Continuous b)
    (L : ℝ) :
    volume {q : Rd d × ℝ | q.1 ∈ (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.Icc lo hi ∧
        q.2 ∈ Set.Icc (b q.1 - L) (b q.1)}
      = ENNReal.ofReal L * ∏ i, ENNReal.ofReal (hi i - lo i) := by
  set B : Set (Rd d) := (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.Icc lo hi with hB
  have hBm : MeasurableSet B :=
    (isClosed_Icc.preimage (PiLp.continuous_ofLp 2 _)).measurableSet
  have hS : MeasurableSet {q : Rd d × ℝ | q.1 ∈ B ∧ q.2 ∈ Set.Icc (b q.1 - L) (b q.1)} := by
    refine (measurable_fst hBm).inter ?_
    have h1 : IsClosed {q : Rd d × ℝ | b q.1 - L ≤ q.2} :=
      isClosed_le ((hb.comp continuous_fst).sub continuous_const) continuous_snd
    have h2 : IsClosed {q : Rd d × ℝ | q.2 ≤ b q.1} :=
      isClosed_le continuous_snd (hb.comp continuous_fst)
    exact (h1.inter h2).measurableSet
  have hsec : ∀ p : Rd d,
      volume (Prod.mk p ⁻¹' {q : Rd d × ℝ | q.1 ∈ B ∧ q.2 ∈ Set.Icc (b q.1 - L) (b q.1)})
        = B.indicator (fun _ => ENNReal.ofReal L) p := by
    intro p
    by_cases hp : p ∈ B
    · have e : Prod.mk p ⁻¹' {q : Rd d × ℝ | q.1 ∈ B ∧ q.2 ∈ Set.Icc (b q.1 - L) (b q.1)}
          = Set.Icc (b p - L) (b p) := by
        ext t
        exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
      rw [e, Set.indicator_of_mem hp, Real.volume_Icc, sub_sub_cancel]
    · have e : Prod.mk p ⁻¹' {q : Rd d × ℝ | q.1 ∈ B ∧ q.2 ∈ Set.Icc (b q.1 - L) (b q.1)}
          = ∅ := by
        ext t
        exact ⟨fun h => hp h.1, fun h => h.elim⟩
      rw [e, Set.indicator_of_notMem hp, measure_empty]
  rw [Measure.volume_eq_prod, Measure.prod_apply hS, lintegral_congr hsec,
    lintegral_indicator_const hBm, hB,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]

/-- eq. contact-mass, for the slopes at one point. -/
private theorem mu_le_sum_point (A : Finset (Pt d)) (ζ f : Pt d → ℤ) (M : SymMat d) (h s : ℝ)
    (hf : Subsol A ζ f) (z : Pt d) (hz : z ∈ A) :
    volume (slopeAt (fun w => (f w : ℝ) - quadQ M h w + s * quadP w) z A)
      ≤ ENNReal.ofReal (1 / (2 * (d : ℝ) + 1) *
        max 0 ((ζ z : ℝ) + Matrix.trace M.1 - (2 * (d : ℝ) + 1) * h -
          (3 * (d : ℝ) + 1) * s) ^ (d + 1)) := by
  set u : Pt d → ℝ := fun w => (f w : ℝ) - quadQ M h w + s * quadP w with hu
  set k : ℝ := (ζ z : ℝ) + Matrix.trace M.1 - (2 * (d : ℝ) + 1) * h - (3 * (d : ℝ) + 1) * s
    with hk
  set c : Pt d := (z.1 - 1, z.2) with hc
  set pp : Fin d → Pt d := fun i => (z.1 - 1, z.2 + unit i) with hpp
  set pm : Fin d → Pt d := fun i => (z.1 - 1, z.2 - unit i) with hpm
  have hmem : ∀ w ∈ parents z, w ∈ clos A := fun w hw =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, hz, hw⟩)
  have hcm : c ∈ clos A := hmem _ (Finset.mem_insert_self _ _)
  have hppm : ∀ i, pp i ∈ clos A := fun i => hmem _ (Finset.mem_insert_of_mem
    (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_insert_self _ _⟩))
  have hpmm : ∀ i, pm i ∈ clos A := fun i => hmem _ (Finset.mem_insert_of_mem
    (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
  have hTu : -(T u z) ≤ k := by
    have e : T u z = ((T f z : ℤ) : ℝ) - T (quadQ M h) z + s * T (quadP (d := d)) z :=
      mu_le_sum_T f (quadQ M h) quadP s z
    rw [e, DirectedSandpile.T_quadQ, DirectedSandpile.T_quadP, hk]
    have h0 : (0 : ℝ) ≤ ((T f z : ℤ) : ℝ) + (ζ z : ℝ) := by exact_mod_cast hf z hz
    linarith
  have hTdef : T u z = -(2 * (d : ℝ) + 1) * u z + u c + ∑ i, (u (pp i) + u (pm i)) := rfl
  -- the `2d+2` numbers of the contact identity
  have key : ∀ q ∈ slopeAt u z A, 0 ≤ k ∧
      (∀ i, q.1 i ∈ Set.Icc ((u (pp i) - u (pm i) - k) / 2) ((u (pp i) - u (pm i) + k) / 2)) ∧
      q.2 ∈ Set.Icc (u z - inner ℝ q.1 (toRd z.2) - k / (2 * (d : ℝ) + 1))
        (u z - inner ℝ q.1 (toRd z.2)) := by
    rintro ⟨p, lam⟩ ⟨hbefore, hat, -⟩
    set X : ℝ := inner ℝ p (toRd z.2) with hX
    have hlt : z.1 - 1 < z.1 := by omega
    have ha0 : 0 ≤ u z - X - lam := by linarith [show X + lam ≤ u z from hat]
    have hac : 0 ≤ X + lam - u c := by
      have := hbefore c hcm hlt
      dsimp only at this
      linarith [show inner ℝ p (toRd c.2) = X from rfl]
    have hap : ∀ i, 0 ≤ X + p i + lam - u (pp i) := by
      intro i
      have := hbefore (pp i) (hppm i) hlt
      dsimp only at this
      have e : inner ℝ p (toRd (pp i).2) = X + p i := (mu_le_sum_inner p z.2 i).1
      linarith
    have ham : ∀ i, 0 ≤ X - p i + lam - u (pm i) := by
      intro i
      have := hbefore (pm i) (hpmm i) hlt
      dsimp only at this
      have e : inner ℝ p (toRd (pm i).2) = X - p i := (mu_le_sum_inner p z.2 i).2
      linarith
    set S : Fin d → ℝ := fun i =>
      (X + p i + lam - u (pp i)) + (X - p i + lam - u (pm i)) with hS
    have hS0 : ∀ i, 0 ≤ S i := fun i => add_nonneg (hap i) (ham i)
    have hsum : ∑ i, S i = (d : ℝ) * (2 * (X + lam)) - ∑ i, (u (pp i) + u (pm i)) := by
      have e : ∀ i, S i = 2 * (X + lam) - (u (pp i) + u (pm i)) := fun i => by
        rw [hS]; ring
      simp_rw [e]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hid : (2 * (d : ℝ) + 1) * (u z - X - lam) + (X + lam - u c) + ∑ i, S i = -(T u z) := by
      rw [hsum, hTdef]; ring
    have h2d : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
    have hsum0 : 0 ≤ ∑ i, S i := Finset.sum_nonneg fun i _ => hS0 i
    have h1 : 0 ≤ (2 * (d : ℝ) + 1) * (u z - X - lam) := mul_nonneg h2d.le ha0
    have hk0 : 0 ≤ k := by linarith
    refine ⟨hk0, fun i => ?_, ?_⟩
    · have hi : S i ≤ ∑ i, S i :=
        Finset.single_le_sum (fun j _ => hS0 j) (Finset.mem_univ i)
      have hSi : S i ≤ k := by linarith
      have h3 := hap i
      have h4 := ham i
      rw [hS] at hSi
      dsimp only at hSi ⊢
      constructor <;> linarith
    · have ha : u z - X - lam ≤ k / (2 * (d : ℝ) + 1) := by
        rw [le_div_iff₀ h2d, mul_comm]
        linarith
      dsimp only
      constructor <;> linarith
  by_cases hk0 : 0 ≤ k
  · have hb : Continuous fun p : Rd d => u z - inner ℝ p (toRd z.2) :=
      continuous_const.sub (continuous_id.inner continuous_const)
    have hsub : slopeAt u z A ⊆
        {q : Rd d × ℝ | q.1 ∈ (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
            Set.Icc (fun i => (u (pp i) - u (pm i) - k) / 2)
              (fun i => (u (pp i) - u (pm i) + k) / 2) ∧
          q.2 ∈ Set.Icc (u z - inner ℝ q.1 (toRd z.2) - k / (2 * (d : ℝ) + 1))
            (u z - inner ℝ q.1 (toRd z.2))} := by
      intro q hq
      obtain ⟨-, h1, h2⟩ := key q hq
      exact ⟨⟨fun i => (h1 i).1, fun i => (h1 i).2⟩, h2⟩
    refine (measure_mono hsub).trans (le_of_eq ?_)
    rw [mu_le_sum_volume _ _ (fun p : Rd d => u z - inner ℝ p (toRd z.2)) hb]
    have e : ∀ i : Fin d, (u (pp i) - u (pm i) + k) / 2 - (u (pp i) - u (pm i) - k) / 2 = k :=
      fun i => by ring
    simp_rw [e]
    have h2d : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hk0,
      ← ENNReal.ofReal_mul (div_nonneg hk0 h2d.le), max_eq_right hk0]
    congr 1
    rw [pow_succ]
    ring
  · have hempty : slopeAt u z A = ∅ :=
      Set.eq_empty_of_forall_notMem fun q hq => hk0 (key q hq).1
    rw [hempty, measure_empty]
    exact zero_le

theorem mu_le_sum (A : Finset (Pt d)) (ζ : Pt d → ℤ) (M : SymMat d) (h s : ℝ) :
    mu A ζ M h s ≤ ENNReal.ofReal (1 / (2 * (d : ℝ) + 1) *
      ∑ z ∈ A, max 0 ((ζ z : ℝ) + Matrix.trace M.1 - (2 * (d : ℝ) + 1) * h -
        (3 * (d : ℝ) + 1) * s) ^ (d + 1)) := by
  unfold mu
  refine iSup₂_le fun f hf => ?_
  unfold slopes
  refine (measure_biUnion_finset_le A _).trans ?_
  refine (Finset.sum_le_sum fun z hz => mu_le_sum_point A ζ f M h s hf z hz).trans_eq ?_
  rw [← ENNReal.ofReal_sum_of_nonneg, Finset.mul_sum]
  intro z _
  positivity

theorem mu_eq_zero (A : Finset (Pt d)) (ζ : Pt d → ℤ) (M : SymMat d) (h s : ℝ) (ζ0 ζ1 : ℤ) :
    ((∀ z ∈ A, ζ z ≤ ζ1) →
      (ζ1 : ℝ) + Matrix.trace M.1 - (2 * (d : ℝ) + 1) * h ≤ (3 * (d : ℝ) + 1) * s →
        mu A ζ M h s = 0) ∧
    ((∀ z ∈ A, ζ0 ≤ ζ z) →
      (3 * (d : ℝ) + 1) * s ≤ (ζ0 : ℝ) - 2 * d + Matrix.trace M.1 - (2 * (d : ℝ) + 1) * h →
        muStar A ζ M h s = 0) := by
  have zero : ∀ (ζ' : Pt d → ℤ) (M' : SymMat d) (h' s' : ℝ),
      (∀ z ∈ A, (ζ' z : ℝ) + Matrix.trace M'.1 - (2 * (d : ℝ) + 1) * h' -
        (3 * (d : ℝ) + 1) * s' ≤ 0) → mu A ζ' M' h' s' = 0 := by
    intro ζ' M' h' s' hk
    refine nonpos_iff_eq_zero.1 ((mu_le_sum A ζ' M' h' s').trans_eq ?_)
    rw [Finset.sum_eq_zero, mul_zero, ENNReal.ofReal_zero]
    intro z hz
    rw [max_eq_left (hk z hz), zero_pow (Nat.succ_ne_zero d)]
  constructor
  · intro hle hs
    refine zero ζ M h s fun z hz => ?_
    have : (ζ z : ℝ) ≤ (ζ1 : ℝ) := by exact_mod_cast hle z hz
    linarith
  · intro hle hs
    rw [DirectedSandpile.muStar_eq_mu]
    refine zero _ _ _ _ fun z hz => ?_
    have h1 : (ζ0 : ℝ) ≤ (ζ z : ℝ) := by exact_mod_cast hle z hz
    have h2 : Matrix.trace (negS M).1 = -Matrix.trace M.1 := Matrix.trace_neg M.1
    rw [h2]
    push_cast
    linarith

end DirectedSandpile
