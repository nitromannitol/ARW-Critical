/-
A solenoidal field against a gradient, averaged over the torus: only the two means survive, as a dot
product.  A periodic gradient has a potential that splits into a periodic part and a linear one with the mean
as slope; sum the periodic part by parts.
-/
import FinalRotors.Pairs
import FinalRotors.G1a0

namespace FinalRotors.PairsMean

open FinalRotors AlignedRotor Complex

/-- A function on the lattice that no unit step changes is constant. -/
private lemma const_of_steps (f : Z2 → ℝ) (h : ∀ (i : Fin 2) x, f (x + unitStep i) = f x) (x : Z2) :
    f x = f 0 := by
  have line : ∀ (i : Fin 2) (n : ℤ) (y : Z2), f (y + n • unitStep i) = f y := by
    intro i n y
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_smul, one_smul, ← add_assoc, h, ih]
    | pred k ih =>
      have := h i (y + (-(k : ℤ) - 1) • unitStep i)
      rw [add_assoc, sub_smul, one_smul, sub_add_cancel] at this
      rw [sub_smul, one_smul, ← this, ih]
  have e : x = 0 + x 0 • unitStep 0 + x 1 • unitStep 1 := by
    funext t; fin_cases t <;> simp [unitStep]
  rw [e, line, line]

/-- A potential of a periodic gradient is periodic up to a linear function. -/
private lemma split {q : Z2} (hq : q ≠ 0) (g : Z2 → ℝ) (hg : Periodic q (gradF g)) :
    ∃ (a b : ℝ) (P : Z2 → ℝ), (∀ x z, P (x + mulG q z) = P x) ∧
      g = fun x => P x + (a * (x 0 : ℝ) + b * (x 1 : ℝ)) := by
  have jump : ∀ z x, g (x + mulG q z) - g x = g (mulG q z) - g 0 := by
    intro z x
    have := const_of_steps (fun y => g (y + mulG q z) - g y) (fun i y => by
      have h := hg i y z
      simp only [gradF] at h
      have e : y + unitStep i + mulG q z = y + mulG q z + unitStep i := add_right_comm _ _ _
      simp only [e]
      linarith) x
    simpa only [zero_add] using this
  obtain ⟨c, hc⟩ : ∃ c : Z2 → ℝ, c = fun z => g (mulG q z) - g 0 := ⟨_, rfl⟩
  have add : ∀ z w, c (z + w) = c z + c w := by
    intro z w
    have e : mulG q (z + w) = mulG q z + mulG q w := by
      funext t; fin_cases t <;> simp [mulG] <;> ring
    have h := jump w (mulG q z)
    simp only [hc, e]
    linarith
  have lin : ∀ z : Z2, c z = (z 0 : ℝ) * c (unitStep 0) + (z 1 : ℝ) * c (unitStep 1) := by
    intro z
    let φ : Z2 →+ ℝ := AddMonoidHom.mk' c add
    have e : z = z 0 • unitStep 0 + z 1 • unitStep 1 := by
      funext t; fin_cases t <;> simp [unitStep]
    have h := congrArg φ e
    rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at h
    exact h
  have npos : (0 : ℝ) < (q 0 : ℝ) ^ 2 + (q 1 : ℝ) ^ 2 := by
    have : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hq (by funext t; fin_cases t <;> simp [h.1, h.2])
    rcases this with h | h
    · have : (q 0 : ℝ) ≠ 0 := by exact_mod_cast h
      positivity
    · have : (q 1 : ℝ) ≠ 0 := by exact_mod_cast h
      positivity
  set c1 := c (unitStep 0) with hc1
  set c2 := c (unitStep 1) with hc2
  set a : ℝ := (c1 * q 0 - c2 * q 1) / ((q 0 : ℝ) ^ 2 + (q 1 : ℝ) ^ 2) with ha
  set b : ℝ := (c1 * q 1 + c2 * q 0) / ((q 0 : ℝ) ^ 2 + (q 1 : ℝ) ^ 2) with hb
  have s1 : a * q 0 + b * q 1 = c1 := by
    rw [ha, hb]; field_simp; ring
  have s2 : -(a * q 1) + b * q 0 = c2 := by
    rw [ha, hb]; field_simp; ring
  refine ⟨a, b, fun x => g x - (a * (x 0 : ℝ) + b * (x 1 : ℝ)), fun x z => ?_, ?_⟩
  · have h := jump z x
    have h' : g (mulG q z) - g 0 = c z := by rw [hc]
    have hz := lin z
    have m0 : ((x + mulG q z) 0 : ℝ) = x 0 + ((q 0 : ℝ) * z 0 - q 1 * z 1) := by
      simp [mulG]
    have m1 : ((x + mulG q z) 1 : ℝ) = x 1 + ((q 0 : ℝ) * z 1 + q 1 * z 0) := by
      simp [mulG]
    dsimp only
    rw [m0, m1]
    linear_combination h + h' + hz - (z 0 : ℝ) * s1 - (z 1 : ℝ) * s2
  · funext x; ring

theorem holds (hB : torusBasics) : meanPairing := by
  intro q hq E G hE hG hdiv hg
  obtain ⟨g, rfl⟩ := hg
  obtain ⟨a, b, P, hP, rfl⟩ := split hq g hG
  obtain ⟨hfin, hcard, -, hshift, -⟩ := hB q hq
  have fs : ∀ f : Z2 → ℝ, ∑ᶠ x ∈ fund q, f x = ∑ x ∈ hfin.toFinset, f x :=
    fun f => finsum_mem_eq_finite_toFinset_sum f hfin
  have hsN : (hfin.toFinset.card : ℝ) = NN q := by
    rw [← hcard, Set.ncard_eq_toFinset_card _ hfin]
  have hQ : toC q ≠ 0 := by
    intro e
    apply hq
    have h0 := congrArg Complex.re e
    have h1 := congrArg Complex.im e
    simp [toC] at h0 h1
    funext t; fin_cases t <;> simp [h0, h1]
  have hN : 0 < NN q := Complex.normSq_pos.2 hQ
  have grad : ∀ (i : Fin 2) x, gradF (fun x => P x + (a * (x 0 : ℝ) + b * (x 1 : ℝ))) i x
      = gradF P i x + (if i = 0 then a else b) := by
    intro i x
    fin_cases i <;> simp [gradF, unitStep] <;> ring
  -- summation by parts
  have parts : ∑ x ∈ hfin.toFinset, (E 0 x * gradF P 0 x + E 1 x * gradF P 1 x) = 0 := by
    have shift : ∀ i : Fin 2, ∑ x ∈ hfin.toFinset, E i x * P (x + unitStep i)
        = ∑ x ∈ hfin.toFinset, E i (x - unitStep i) * P x := by
      intro i
      have h := hshift (fun x => E i (x - unitStep i) * P x) (fun x z => by
        show E i (x + mulG q z - unitStep i) * P (x + mulG q z) = E i (x - unitStep i) * P x
        rw [add_sub_right_comm, hE, hP]) (unitStep i)
      rw [fs, fs] at h
      simpa only [add_sub_cancel_right] using h
    have dv : ∑ x ∈ hfin.toFinset, P x * divg E x = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hdiv, mul_zero]
    have e : ∀ x, E 0 x * gradF P 0 x + E 1 x * gradF P 1 x
        = (E 0 x * P (x + unitStep 0) - E 0 (x - unitStep 0) * P x)
          + (E 1 x * P (x + unitStep 1) - E 1 (x - unitStep 1) * P x) - P x * divg E x := by
      intro x
      unfold gradF divg
      rw [Fin.sum_univ_two]
      ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, shift 0, shift 1, dv]
    ring
  -- the mean of `G`
  have mG : mean q (gradF (fun x => P x + (a * (x 0 : ℝ) + b * (x 1 : ℝ)))) = a + b * I := by
    have m0 := mean_grad hB hq hP
    unfold mean at m0 ⊢
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at m0 ⊢
    have hN' : (NN q : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [div_eq_zero_iff] at m0
    have z := m0.resolve_right hN'
    have each : ∀ x, ((gradF (fun x => P x + (a * (x 0 : ℝ) + b * (x 1 : ℝ))) 0 x : ℂ)
          + (gradF (fun x => P x + (a * (x 0 : ℝ) + b * (x 1 : ℝ))) 1 x : ℂ) * I)
        = ((gradF P 0 x : ℂ) + (gradF P 1 x : ℂ) * I) + (a + b * I) := by
      intro x
      rw [grad, grad, if_pos rfl, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
      push_cast; ring
    rw [Finset.sum_congr rfl fun x _ => each x, Finset.sum_add_distrib, z, zero_add, Finset.sum_const,
      nsmul_eq_mul, div_eq_iff hN']
    have : (hfin.toFinset.card : ℂ) = (NN q : ℂ) := by exact_mod_cast hsN
    rw [this, mul_comm]
  have mE : mean q E = (((∑ x ∈ hfin.toFinset, E 0 x : ℝ) : ℂ)
      + ((∑ x ∈ hfin.toFinset, E 1 x : ℝ) : ℂ) * I) / (NN q : ℂ) := by
    unfold mean
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Complex.ofReal_sum, ← Complex.ofReal_sum]
  have dot : planeDot (mean q E) (a + b * I)
      = (a * (∑ x ∈ hfin.toFinset, E 0 x) + b * ∑ x ∈ hfin.toFinset, E 1 x) / NN q := by
    rw [mE]
    unfold planeDot
    rw [Complex.div_ofReal_re, Complex.div_ofReal_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [mG, dot]
  unfold avgOn
  rw [fs, hcard]
  congr 1
  have each : ∀ x, (∑ i, E i x * gradF (fun x => P x + (a * (x 0 : ℝ) + b * (x 1 : ℝ))) i x)
      = (E 0 x * gradF P 0 x + E 1 x * gradF P 1 x) + (a * E 0 x + b * E 1 x) := by
    intro x
    rw [Fin.sum_univ_two, grad, grad, if_pos rfl, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
    ring
  rw [Finset.sum_congr rfl fun x _ => each x, Finset.sum_add_distrib, parts, zero_add,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end FinalRotors.PairsMean

namespace FinalRotors

theorem meanPairing_holds : meanPairing := PairsMean.holds torusBasics_holds

#print axioms meanPairing_holds

end FinalRotors
