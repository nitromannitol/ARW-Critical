import ArwHockey.Root
import ArwDensity.PoissonInput

/-!
Poisson input of mean `r` at each site is a Poisson number, of mean `n r`, of additions at
independent uniform sites.
-/

open Filter MeasureTheory ArwMonotonicity ArwDensity ProbabilityTheory
open scoped Topology NNReal Nat

namespace ArwHockey

variable {V : Type} [Fintype V] [DecidableEq V]

lemma sum_cnt {k : ℕ} (w : Fin k → V) : ∑ v, cnt w v = k := by
  have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
    (t := (Finset.univ : Finset V)) (f := w) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

/-- The number of words with given numbers of letters is the multinomial coefficient. -/
lemma sum_words (k : ℕ) (g : (V → ℕ) → ℝ) :
    ∑ w : Fin k → V, g (cnt w)
      = ∑ h ∈ Finset.univ.piAntidiag k, (Nat.multinomial Finset.univ h : ℝ) * g h := by
  let L : MvPolynomial V ℝ →ₗ[ℝ] ℝ :=
    (MvPolynomial.basisMonomials V ℝ).constr ℝ (fun m => g m)
  have hL : ∀ (h : V → ℕ) (c : ℝ),
      L (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm h) c) = c * g h := by
    intro h c
    have h1 : MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm h) c
        = c • MvPolynomial.basisMonomials V ℝ (Finsupp.equivFunOnFinite.symm h) := by
      rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [h1, map_smul, Module.Basis.constr_basis, smul_eq_mul]
    rfl
  have hprod : ∀ h : V → ℕ, ∏ v, (MvPolynomial.X v : MvPolynomial V ℝ) ^ h v
      = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm h) 1 := by
    intro h
    rw [MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  have hw : ∀ w : Fin k → V, ∏ j, (MvPolynomial.X (w j) : MvPolynomial V ℝ)
      = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (cnt w)) 1 := by
    intro w
    rw [← hprod, ← Fintype.prod_fiberwise' w (fun v => (MvPolynomial.X v : MvPolynomial V ℝ))]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype]
    rfl
  have key : ∑ w : Fin k → V,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (cnt w)) (1 : ℝ)
      = ∑ h ∈ Finset.univ.piAntidiag k,
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm h)
            (Nat.multinomial Finset.univ h : ℝ) := by
    have e1 := Finset.sum_pow' Finset.univ
      (fun v : V => (MvPolynomial.X v : MvPolynomial V ℝ)) k
    have e2 := Finset.sum_pow_eq_sum_piAntidiag Finset.univ
      (fun v : V => (MvPolynomial.X v : MvPolynomial V ℝ)) k
    rw [Fintype.piFinset_univ] at e1
    rw [Finset.sum_congr rfl fun w _ => (hw w).symm, ← e1, e2]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hprod, ← map_natCast (MvPolynomial.C : ℝ →+* MvPolynomial V ℝ),
      MvPolynomial.C_mul_monomial, mul_one]
  have := congrArg L key
  simpa only [map_sum, hL, one_mul] using this

omit [DecidableEq V] in
/-- The probability of the input `h`. -/
lemma input_real_singleton (r : ℝ≥0) (h : V → ℕ) :
    (input r).real {h} = Real.exp (-r) ^ Fintype.card V * (r : ℝ) ^ (∑ v, h v)
      / ∏ v, ((h v)! : ℝ) := by
  have e : (input r).real {h} = ∏ v, (poissonMeasure r).real {h v} := by
    unfold input Measure.real
    rw [Measure.pi_singleton, ENNReal.toReal_prod]
  rw [e]
  simp only [poissonMeasure_real_singleton]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Finset.prod_pow_eq_pow_sum]

omit [DecidableEq V] in
/-- The probability of the input `h` is the probability that `k = ∑ h` additions are made, times
the probability that they give `h`. -/
lemma input_eq_poisson_mul [Nonempty V] (r : ℝ≥0) (k : ℕ) (h : V → ℕ) (hk : ∑ v, h v = k) :
    (input r).real {h}
      = (poissonMeasure ((Fintype.card V : ℝ≥0) * r)).real {k}
          * ((Nat.multinomial Finset.univ h : ℝ) / (Fintype.card V : ℝ) ^ k) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hm : (∏ v, ((h v)! : ℝ)) * (Nat.multinomial Finset.univ h : ℝ) = (k ! : ℝ) := by
    have := Nat.multinomial_spec Finset.univ h
    rw [hk] at this
    exact_mod_cast this
  have hprod : (∏ v, ((h v)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => by exact_mod_cast (Nat.factorial_pos _).ne'
  have hfac : (k ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hexp : Real.exp (-(((Fintype.card V : ℝ≥0) * r : ℝ≥0) : ℝ))
      = Real.exp (-r) ^ Fintype.card V := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [input_real_singleton, poissonMeasure_real_singleton, hexp, hk]
  push_cast
  rw [mul_pow, ← hm]
  have hmul : (Nat.multinomial Finset.univ h : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hm
    exact hfac hm.symm
  field_simp

theorem mixturePiece : MixturePiece := by
  intro hW d lam hd hlam V hV r f
  have hne : Nonempty V := hV.to_subtype
  have hN := gridAdmissible d hd lam hlam V
  set G : (V → ℕ) → ℝ := fun h => ∑ y, f y * law (grid d lam V) h y with hG
  have hGle : ∀ h, |G h| ≤ ∑ y, |f y| := by
    intro h
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (law_abs_le hd hlam V h y)
  have := input_isProbability (V := V) r
  have hInt : Integrable G (input r) := integrable_input r G _ hGle
  have htot : HasSum (fun h => (input r).real {h} * G h) (∑ y, f y * mu d lam V r y) := by
    have e : ∑ y, f y * mu d lam V r y = ∫ h, G h ∂input r := by
      have hi : ∀ y : V → Bool,
          Integrable (fun h => f y * law (grid d lam V) h y) (input r) := fun y =>
        (integrable_input r (fun h => law (grid d lam V) h y) 1
          (fun h => law_abs_le hd hlam V h y)).const_mul (f y)
      rw [hG, integral_finsetSum _ (fun y _ => hi y)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [integral_const_mul]
      unfold mu muAdd
      simp only [add_zero]
    have hsum : Measure.sum (fun h : V → ℕ => (input r) {h} • Measure.dirac h) = input r :=
      Measure.sum_smul_dirac _
    have := hasSum_integral_measure (μ := fun h : V → ℕ => (input r) {h} • Measure.dirac h)
      (f := G) (by rw [hsum]; exact hInt)
    rw [hsum] at this
    rw [e]
    refine this.congr_fun fun h => ?_
    rw [integral_smul_measure, integral_dirac, smul_eq_mul]
    rfl
  have hfib : ∀ k : ℕ, HasSum (fun c : {h : V → ℕ // ∑ v, h v = k} =>
        (input r).real {(c : V → ℕ)} * G c)
      ((poissonMeasure ((V.card : ℝ≥0) * r)).real {k} * ∑ y, f y * chain d lam V k y) := by
    intro k
    have hmem : ∀ h : V → ℕ, h ∈ Finset.univ.piAntidiag k ↔ ∑ v, h v = k := fun h => by
      simp [Finset.mem_piAntidiag]
    have hval : ∑ h ∈ Finset.univ.piAntidiag k, (input r).real {h} * G h
        = (poissonMeasure ((V.card : ℝ≥0) * r)).real {k} * ∑ y, f y * chain d lam V k y := by
      have hchain : ∑ y, f y * chain d lam V k y
          = (∑ w : Fin k → V, G (cnt w)) / (V.card : ℝ) ^ k := by
        simp only [hW d lam hd hlam V hV k, hG]
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.mul_sum, mul_div_assoc]
      rw [hchain, sum_words k G, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [input_eq_poisson_mul r k h ((hmem h).mp hh), Fintype.card_coe]
      ring
    rw [← hval]
    exact (Equiv.subtypeEquivRight hmem).hasSum_iff.mp
      (Finset.hasSum (Finset.univ.piAntidiag k) (fun h => (input r).real {h} * G h))
  have htot' := (Equiv.sigmaFiberEquiv (fun h : V → ℕ => ∑ v, h v)).hasSum_iff.mpr htot
  exact HasSum.sigma htot' hfib

#print axioms mixturePiece

end ArwHockey
