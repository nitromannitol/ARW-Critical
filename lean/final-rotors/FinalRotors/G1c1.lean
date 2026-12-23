/-
Symmetry in final rotors: a potential with `|η| ≤ 1/2` whose saturated steps reach every
vertex has `η = ±1/2`.

The reduced costs `1/2 - η` agree modulo one with the differences of a function on the cover (the potential of
`L₀x + (k - c)/q̄`, which is explicit, plus the parity `(x₀ + x₁)/2`), so their sums modulo one over closed walks of
the torus are a character of the winding lattice. The change to the minimiser at an adjacent label is made of
saturated edges, so the character vanishes on both generators.
-/
import FinalRotors.G1a0
import FinalRotors.G1a3
import FinalRotors.X4a
import FinalRotors.X24a

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex X24a

namespace G1c1

private lemma toC_add₁ (a b : Z2) : toC (a + b) = toC a + toC b := by
  apply Complex.ext <;> simp [toC]

private lemma toC_neg₁ (a : Z2) : toC (-a) = -toC a := by
  apply Complex.ext <;> simp [toC]

private lemma toC_sub₁ (a b : Z2) : toC (a - b) = toC a - toC b := by
  apply Complex.ext <;> simp [toC]

private lemma toC_sum₁ {ι : Type*} (s : Finset ι) (f : ι → Z2) : toC (∑ i ∈ s, f i) = ∑ i ∈ s, toC (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => apply Complex.ext <;> simp [toC]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toC_add₁, ih]

/-- Every vertex is reached by steps from `0`. -/
private lemma all_of_step {p : Z2 → Prop} (h0 : p 0) (hs : ∀ a δ, p a ↔ p (a + step δ)) (x : Z2) : p x := by
  have line : ∀ (a : Z2) (δ : Fin 4), p a → ∀ n : ℤ, p (a + n • step δ) := by
    intro a δ ha n
    induction n using Int.induction_on with
    | zero => simpa using ha
    | succ m ih =>
      have := (hs _ δ).1 ih
      rwa [add_assoc, ← add_one_zsmul] at this
    | pred m ih =>
      refine (hs _ δ).2 ?_
      rwa [add_assoc, ← add_one_zsmul, sub_add_cancel]
  have h1 := line _ 1 (line 0 0 h0 (x 0)) (x 1)
  have e : (0 : Z2) + x 0 • step 0 + x 1 • step 1 = x := by
    ext i; fin_cases i <;> simp [step]
  rwa [e] at h1

private lemma stepVal_etaOf (q k ℓ : Z2) (F : Fin 2 → Z2 → ℝ) (P : Z2 → ℝ) (x : Z2) (d : Fin 4) :
    stepVal (etaOf q k ℓ F (gradF P)) x d = stepVal F x d + (P (x + step d) - P x)
      + (((toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q)).re * (step d 0 : ℝ)
        + ((toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q)).im * (step d 1 : ℝ)) := by
  have h2 : x + step 2 = x - unitStep 0 := by
    ext i; fin_cases i <;> simp [step, unitStep, sub_eq_add_neg, Matrix.vecHead, Matrix.vecTail]
  have h3 : x + step 3 = x - unitStep 1 := by
    ext i; fin_cases i <;> simp [step, unitStep, sub_eq_add_neg, Matrix.vecHead, Matrix.vecTail]
  have e0 : x + step 0 = x + unitStep 0 := by ext i; fin_cases i <;> simp [step, unitStep, Matrix.vecHead, Matrix.vecTail]
  have e1 : x + step 1 = x + unitStep 1 := by ext i; fin_cases i <;> simp [step, unitStep, Matrix.vecHead, Matrix.vecTail]
  have u0 : x - unitStep 0 + unitStep 0 = x := sub_add_cancel _ _
  have u1 : x - unitStep 1 + unitStep 1 = x := sub_add_cancel _ _
  fin_cases d
  · show stepVal (etaOf q k ℓ F (gradF P)) x 0 = stepVal F x 0 + (P (x + step 0) - P x) + _
    rw [e0]; simp [stepVal, etaOf, gradF, constField, step]
  · show stepVal (etaOf q k ℓ F (gradF P)) x 1 = stepVal F x 1 + (P (x + step 1) - P x) + _
    rw [e1]; simp [stepVal, etaOf, gradF, constField, step]
  · show stepVal (etaOf q k ℓ F (gradF P)) x 2 = stepVal F x 2 + (P (x + step 2) - P x) + _
    rw [h2]; simp [stepVal, etaOf, gradF, constField, step, u0]; ring
  · show stepVal (etaOf q k ℓ F (gradF P)) x 3 = stepVal F x 3 + (P (x + step 3) - P x) + _
    rw [h3]; simp [stepVal, etaOf, gradF, constField, step, u1]; ring

end G1c1

open G1c1 in
/-- A compatible potential takes only half values. -/
theorem compatHalf_of (hmin : minExists) (hflow : flowFacts) : compatHalf := by
  intro q m c hq hc k ℓ hk F hF P hP hle hreach
  have hbas : torusBasics := torusBasics_holds
  have hopt : optIneq := optIneq_of hbas hmin
  have hdec : cycleDecomp := cycleDecomp_holds
  have hqC : toC q ≠ 0 := by
    intro h0
    have h5 := hq.1
    rw [h0, norm_zero] at h5
    linarith
  have hq0 : q ≠ 0 := by
    intro h0
    apply hqC
    rw [h0]; apply Complex.ext <;> simp [toC]
  have hqc : (starRingEnd ℂ) (toC q) ≠ 0 := by simpa using hqC
  obtain ⟨hfin, hcard, -, hshift, -⟩ := hbas q hq0
  set S := hfin.toFinset with hS
  have hN : (S.card : ℝ) = NN q := by rw [← hcard, Set.ncard_eq_toFinset_card _ hfin]
  have hNpos : (0 : ℝ) < NN q := Complex.normSq_pos.2 hqC
  have hNC : (NN q : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hNq : (NN q : ℂ) = toC q * (starRingEnd ℂ) (toC q) := by rw [NN, Complex.mul_conj]
  have hsum : ∀ f : Z2 → ℝ, ∑ᶠ x ∈ fund q, f x = ∑ x ∈ S, f x := fun f =>
    finsum_mem_eq_finite_toFinset_sum _ hfin
  have hmeanS : ∀ E : Fin 2 → Z2 → ℝ, mean q E = (∑ x ∈ S, ((E 0 x : ℂ) + (E 1 x : ℂ) * I)) / (NN q : ℂ) := by
    intro E
    rw [mean, finsum_mem_eq_finite_toFinset_sum _ hfin]
  set η := etaOf q k ℓ F (gradF P) with hη
  set s : ℂ := (toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q) with hs
  -- the potential of `L₀x + (k - c)/q̄` on the cover
  set a : ℂ := toC m / (starRingEnd ℂ) (toC q) with ha
  set b : ℂ := (toC k - c) / (starRingEnd ℂ) (toC q) with hb
  set ψ : Z2 → ℝ := fun x => a.re * ((x 0 : ℝ) * ((x 0 : ℝ) - 1) / 2) + a.im * ((x 0 : ℝ) * (x 1 : ℝ))
    - a.re * ((x 1 : ℝ) * ((x 1 : ℝ) - 1) / 2) + b.re * (x 0 : ℝ) + b.im * (x 1 : ℝ) with hψ
  have hL : ∀ x : Z2, L0 q m x = a * (starRingEnd ℂ) (toC x) := by
    intro x; rw [L0, ha]; ring
  have hre : ∀ x : Z2, (L0 q m x + b).re = a.re * (x 0 : ℝ) + a.im * (x 1 : ℝ) + b.re := by
    intro x
    have h1 : (toC x).re = (x 0 : ℝ) := by simp [toC]
    have h2 : (toC x).im = (x 1 : ℝ) := by simp [toC]
    rw [hL, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, h1, h2]; ring
  have him : ∀ x : Z2, (L0 q m x + b).im = a.im * (x 0 : ℝ) - a.re * (x 1 : ℝ) + b.im := by
    intro x
    have h1 : (toC x).re = (x 0 : ℝ) := by simp [toC]
    have h2 : (toC x).im = (x 1 : ℝ) := by simp [toC]
    rw [hL, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, h1, h2]; ring
  have ψ0 : ∀ y : Z2, ψ (y + step 0) - ψ y = (L0 q m y + b).re := by
    intro y
    have c0 : (y + step 0) 0 = y 0 + 1 := by simp [step]
    have c1 : (y + step 0) 1 = y 1 := by simp [step]
    rw [hre]; simp only [hψ, c0, c1]; push_cast; ring
  have ψ1 : ∀ y : Z2, ψ (y + step 1) - ψ y = (L0 q m y + b).im := by
    intro y
    have c0 : (y + step 1) 0 = y 0 := by simp [step]
    have c1 : (y + step 1) 1 = y 1 + 1 := by simp [step]
    rw [him]; simp only [hψ, c0, c1]; push_cast; ring
  have hψF : ∀ x d, ∃ n : ℤ, ψ (x + step d) - ψ x - stepVal F x d = n := by
    have h0 : ∀ y : Z2, ∃ n : ℤ, ψ (y + step 0) - ψ y - F 0 y = n := by
      intro y
      obtain ⟨n, hn⟩ := (hF.1.cls y).1
      refine ⟨-n, ?_⟩
      have hn' : F 0 y - (L0 q m y + b).re = n := hn
      rw [ψ0, Int.cast_neg, ← hn']; ring
    have h1 : ∀ y : Z2, ∃ n : ℤ, ψ (y + step 1) - ψ y - F 1 y = n := by
      intro y
      obtain ⟨n, hn⟩ := (hF.1.cls y).2
      refine ⟨-n, ?_⟩
      have hn' : F 1 y - (L0 q m y + b).im = n := hn
      rw [ψ1, Int.cast_neg, ← hn']; ring
    intro x d
    have back0 : x - unitStep 0 + step 0 = x := by ext i; fin_cases i <;> simp [step, unitStep, Matrix.vecHead, Matrix.vecTail]
    have back1 : x - unitStep 1 + step 1 = x := by ext i; fin_cases i <;> simp [step, unitStep, Matrix.vecHead, Matrix.vecTail]
    have e2 : x + step 2 = x - unitStep 0 := by
      ext i; fin_cases i <;> simp [step, unitStep, sub_eq_add_neg, Matrix.vecHead, Matrix.vecTail]
    have e3 : x + step 3 = x - unitStep 1 := by
      ext i; fin_cases i <;> simp [step, unitStep, sub_eq_add_neg, Matrix.vecHead, Matrix.vecTail]
    fin_cases d
    · obtain ⟨n, hn⟩ := h0 x
      exact ⟨n, by simpa [stepVal] using hn⟩
    · obtain ⟨n, hn⟩ := h1 x
      exact ⟨n, by simpa [stepVal] using hn⟩
    · obtain ⟨n, hn⟩ := h0 (x - unitStep 0)
      refine ⟨-n, ?_⟩
      show ψ (x + step 2) - ψ x - stepVal F x 2 = _
      have hv : stepVal F x 2 = -F 0 (x - unitStep 0) := by simp [stepVal]
      rw [back0] at hn
      rw [e2, hv, Int.cast_neg, ← hn]; ring
    · obtain ⟨n, hn⟩ := h1 (x - unitStep 1)
      refine ⟨-n, ?_⟩
      show ψ (x + step 3) - ψ x - stepVal F x 3 = _
      have hv : stepVal F x 3 = -F 1 (x - unitStep 1) := by simp [stepVal]
      rw [back1] at hn
      rw [e3, hv, Int.cast_neg, ← hn]; ring
  -- the reduced costs modulo one
  set Φ : Z2 → ℝ := fun x => ((x 0 : ℝ) + (x 1 : ℝ)) / 2 - (ψ x + P x + (s.re * (x 0 : ℝ) + s.im * (x 1 : ℝ)))
    with hΦ
  have mod0 : ∀ r : ℝ, (∃ n : ℤ, r = n) → ((r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rintro r ⟨n, rfl⟩
    exact (AddCircle.coe_eq_zero_iff 1).2 ⟨n, by simp⟩
  have key : ∀ x d, ((1 / 2 - stepVal η x d : ℝ) : AddCircle (1 : ℝ))
      = (Φ (x + step d) : AddCircle (1 : ℝ)) - (Φ x : AddCircle (1 : ℝ)) := by
    intro x d
    rw [← AddCircle.coe_sub, ← sub_eq_zero, ← AddCircle.coe_sub]
    refine mod0 _ ?_
    obtain ⟨n, hn⟩ := hψF x d
    have par : ∃ e : ℤ, (1 - ((step d 0 : ℝ) + (step d 1 : ℝ))) / 2 = e := by
      fin_cases d
      · exact ⟨0, by simp [step]⟩
      · exact ⟨0, by simp [step]⟩
      · exact ⟨1, by simp [step] <;> norm_num⟩
      · exact ⟨1, by simp [step] <;> norm_num⟩
    obtain ⟨e, he⟩ := par
    refine ⟨e + n, ?_⟩
    have c0 : (((x + step d) 0 : ℤ) : ℝ) = (x 0 : ℝ) + (step d 0 : ℝ) := by simp
    have c1 : (((x + step d) 1 : ℤ) : ℝ) = (x 1 : ℝ) + (step d 1 : ℝ) := by simp
    rw [hη, stepVal_etaOf, ← hs, Int.cast_add, ← he, ← hn]
    simp only [hΦ, c0, c1]
    ring
  set Ψ : Z2 → AddCircle (1 : ℝ) := fun x => (Φ x : AddCircle (1 : ℝ)) with hΨ
  have ηper : ∀ x z d, stepVal η (x + mulG q z) d = stepVal η x d := by
    intro x z d
    have hFp : ∀ i j, F i (x + mulG q z - unitStep j) = F i (x - unitStep j) := by
      intro i j; rw [add_sub_right_comm]; exact hF.1.per _ _ _
    have hF' : stepVal F (x + mulG q z) d = stepVal F x d := by
      unfold stepVal
      rw [hF.1.per, hF.1.per, hFp, hFp]
    rw [hη, stepVal_etaOf, stepVal_etaOf, hF', add_right_comm x (mulG q z), hP, hP]
  -- the character of the winding lattice
  set χ : Z2 → AddCircle (1 : ℝ) := fun z => Ψ (mulG q z) - Ψ 0 with hχ
  have shift : ∀ z x, Ψ (x + mulG q z) - Ψ x = χ z := by
    intro z
    refine all_of_step (p := fun x => Ψ (x + mulG q z) - Ψ x = χ z) (by simp [hχ]) fun x d => ?_
    have h1 := key (x + mulG q z) d
    rw [ηper, key x d] at h1
    have e : Ψ (x + step d + mulG q z) - Ψ (x + step d) = Ψ (x + mulG q z) - Ψ x := by
      rw [add_right_comm x (step d)]
      change Ψ (x + step d) - Ψ x = Ψ (x + mulG q z + step d) - Ψ (x + mulG q z) at h1
      rw [sub_eq_sub_iff_sub_eq_sub] at h1
      have h2 := congrArg Neg.neg h1
      rwa [neg_sub, neg_sub] at h2
    rw [e]
  have χadd : ∀ z w, χ (z + w) = χ z + χ w := by
    intro z w
    have h1 := shift z (mulG q w)
    have h2 : χ (z + w) = Ψ (mulG q w + mulG q z) - Ψ 0 := by
      rw [add_comm (mulG q w), ← mulG_add]
    have h3 : χ w = Ψ (mulG q w) - Ψ 0 := rfl
    rw [h2, ← h1, h3]; abel
  let χh : Z2 →+ AddCircle (1 : ℝ) := AddMonoidHom.mk' χ χadd
  have cycle0 : ∀ (h : Z2) (cyc : TorusCycle q h), (∀ n, stepVal η (cyc.x n) (cyc.d n) = 1 / 2) → χ h = 0 := by
    intro h cyc hcyc
    have step0 : ∀ n, Ψ (cyc.x (n + 1)) - Ψ (cyc.x n) = 0 := by
      intro n
      have h1 := key (cyc.x n) (cyc.d n)
      rw [hcyc, sub_self, ← cyc.next] at h1
      rw [AddCircle.coe_zero] at h1
      exact h1.symm
    have tel := Finset.sum_range_sub (fun n => Ψ (cyc.x n)) cyc.len
    rw [Finset.sum_eq_zero fun n _ => step0 n] at tel
    have hw := cyc.winding 0
    rw [zero_add] at hw
    rw [hw, shift] at tel
    exact tel.symm
  -- the two generators
  have gen : ∀ j : Fin 2, χ (unitStep j) = 0 := by
    intro j
    have pick : ∃ h : Z2, Complex.normSq (toC h) = 1 ∧ s.re * (mulG q h 0 : ℝ) + s.im * (mulG q h 1 : ℝ) = -(1 / 2)
        ∧ (h = unitStep j ∨ h = -unitStep j) := by
      have dot : ∀ h : Z2, s.re * (mulG q h 0 : ℝ) + s.im * (mulG q h 1 : ℝ)
          = ((ℓ 0 - k 0 : ℤ) + 1 / 2 : ℝ) * (h 0 : ℝ) + ((ℓ 1 - k 1 : ℤ) + 1 / 2 : ℝ) * (h 1 : ℝ) := by
        intro h
        set σ : ℂ := toC ℓ + hhalf - toC k with hσ
        have r1 : (toC (mulG q h)).re = (mulG q h 0 : ℝ) := by simp [toC]
        have r2 : (toC (mulG q h)).im = (mulG q h 1 : ℝ) := by simp [toC]
        have hdot : s.re * (mulG q h 0 : ℝ) + s.im * (mulG q h 1 : ℝ)
            = (s * (starRingEnd ℂ) (toC (mulG q h))).re := by
          rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, r1, r2]; ring
        have hsq : s * (starRingEnd ℂ) (toC (mulG q h)) = σ * (starRingEnd ℂ) (toC h) := by
          rw [toC_mulG, map_mul, hs, ← mul_assoc, div_mul_cancel₀ _ hqc]
        have e1 : σ.re = ((ℓ 0 - k 0 : ℤ) : ℝ) + 1 / 2 := by simp [hσ, hhalf, toC]; ring
        have e2 : σ.im = ((ℓ 1 - k 1 : ℤ) : ℝ) + 1 / 2 := by simp [hσ, hhalf, toC]; ring
        have h1 : (toC h).re = (h 0 : ℝ) := by simp [toC]
        have h2 : (toC h).im = (h 1 : ℝ) := by simp [toC]
        rw [hdot, hsq, Complex.mul_re, Complex.conj_re, Complex.conj_im, e1, e2, h1, h2]; ring
      have n1 : Complex.normSq (toC (unitStep j)) = 1 := by
        fin_cases j <;> simp [toC, unitStep, Complex.normSq_apply]
      rcases hk j with h0 | h0
      · refine ⟨-unitStep j, by rw [toC_neg₁, Complex.normSq_neg, n1], ?_, Or.inr rfl⟩
        rw [dot]
        fin_cases j
        · change ℓ 0 - k 0 = 0 at h0
          rw [h0]; simp [unitStep]
        · change ℓ 1 - k 1 = 0 at h0
          rw [h0]; simp [unitStep]
      · refine ⟨unitStep j, n1, ?_, Or.inl rfl⟩
        rw [dot]
        fin_cases j
        · change ℓ 0 - k 0 = -1 at h0
          rw [h0]; simp [unitStep]; norm_num
        · change ℓ 1 - k 1 = -1 at h0
          rw [h0]; simp [unitStep]; norm_num
    obtain ⟨h, hn1, hdot, hh⟩ := pick
    obtain ⟨F', hF'⟩ := (hmin q m c hq hc).1 (k - h)
    set t : ℂ := toC h / (starRingEnd ℂ) (toC q) with ht
    set A : Fin 2 → Z2 → ℝ := fun i x => F' i x - F i x + constField t i x with hA
    have Aper : Periodic q A := by
      intro i x z
      simp only [hA, constField]
      rw [hF'.1.per, hF.1.per]
    have tk : (toC (k - h) - c) / (starRingEnd ℂ) (toC q) = b - t := by
      rw [toC_sub₁, hb, ht]; ring
    have Aint : ∀ i x, ∃ n : ℤ, A i x = n := by
      intro i x
      obtain ⟨⟨n1', h1⟩, ⟨n2', h2⟩⟩ := hF'.1.cls x
      obtain ⟨⟨n3, h3⟩, ⟨n4, h4⟩⟩ := hF.1.cls x
      have h1' : F' 0 x - (L0 q m x + (b - t)).re = n1' := by rw [← tk]; exact h1
      have h2' : F' 1 x - (L0 q m x + (b - t)).im = n2' := by rw [← tk]; exact h2
      have h3' : F 0 x - (L0 q m x + b).re = n3 := h3
      have h4' : F 1 x - (L0 q m x + b).im = n4 := h4
      rw [Complex.add_re, Complex.sub_re] at h1'
      rw [Complex.add_im, Complex.sub_im] at h2'
      rw [Complex.add_re] at h3'
      rw [Complex.add_im] at h4'
      fin_cases i
      · refine ⟨n1' - n3, ?_⟩
        show F' 0 x - F 0 x + t.re = _
        rw [Int.cast_sub, ← h1', ← h3']; ring
      · refine ⟨n2' - n4, ?_⟩
        show F' 1 x - F 1 x + t.im = _
        rw [Int.cast_sub, ← h2', ← h4']; ring
    have Adiv : ∀ x, divg A x = 0 := by
      intro x
      have h1 := hF'.1.sol x
      have h2 := hF.1.sol x
      simp only [divg, Fin.sum_univ_two] at h1 h2 ⊢
      simp only [hA, constField, Fin.isValue, ↓reduceIte, one_ne_zero]
      linarith
    have Amean : mean q A = t := by
      have m1 := hF'.1.mean_zero
      have m2 := hF.1.mean_zero
      rw [hmeanS, div_eq_zero_iff] at m1 m2
      have m1' := m1.resolve_right hNC
      have m2' := m2.resolve_right hNC
      have e : ∀ x, ((A 0 x : ℂ) + (A 1 x : ℂ) * I)
          = ((F' 0 x : ℂ) + (F' 1 x : ℂ) * I) - ((F 0 x : ℂ) + (F 1 x : ℂ) * I) + t := by
        intro x
        have e0 : A 0 x = F' 0 x - F 0 x + t.re := rfl
        have e1 : A 1 x = F' 1 x - F 1 x + t.im := rfl
        conv_rhs => rw [← Complex.re_add_im t]
        rw [e0, e1]; push_cast; ring
      rw [hmeanS, div_eq_iff hNC]
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, m1', m2', sub_zero, zero_add,
        Finset.sum_const, nsmul_eq_mul]
      have : (S.card : ℂ) = (NN q : ℂ) := by exact_mod_cast hN
      rw [this, mul_comm]
    have hG : (fun i x => F i x + A i x + constField (-(toC h) / (starRingEnd ℂ) (toC q)) i x) = F' := by
      funext i x
      have : constField (-(toC h) / (starRingEnd ℂ) (toC q)) i x = -constField t i x := by
        rw [neg_div, ← ht]
        simp only [constField]; split <;> simp
      rw [this]; simp only [hA]; ring
    have opt := hopt q m c hq hc k F hF A Aper Aint Adiv h Amean
    have eq0 := opt.2.2.2 (by rw [hG]; exact hF')
    rw [hn1] at eq0
    -- the sum of `η · A + |A|²/2`
    have sumA : ∑ x ∈ S, A 0 x = (mulG q h 0 : ℝ) ∧ ∑ x ∈ S, A 1 x = (mulG q h 1 : ℝ) := by
      have h1 := Amean
      rw [hmeanS, div_eq_iff hNC] at h1
      have h2 : t * (NN q : ℂ) = toC (mulG q h) := by
        rw [ht, hNq, toC_mulG, mul_comm (toC q), ← mul_assoc, div_mul_cancel₀ _ hqc, mul_comm]
      rw [h2] at h1
      have h3 := congrArg Complex.re h1
      have h4 := congrArg Complex.im h1
      simp [Complex.re_sum, toC] at h3
      simp [Complex.im_sum, toC] at h4
      exact ⟨h3, h4⟩
    have parts : ∀ (i : Fin 2), ∑ x ∈ S, gradF P i x * A i x
        = ∑ x ∈ S, P x * A i (x - unitStep i) - ∑ x ∈ S, P x * A i x := by
      intro i
      have h1 := hshift (fun x => P (x + unitStep i) * A i x) (fun x z => by
        show P (x + mulG q z + unitStep i) * A i (x + mulG q z) = P (x + unitStep i) * A i x
        rw [add_right_comm, hP, Aper]) (-unitStep i)
      rw [hsum, hsum] at h1
      have h2 : ∑ x ∈ S, P x * A i (x - unitStep i) = ∑ x ∈ S, P (x + unitStep i) * A i x := by
        rw [← h1]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← sub_eq_add_neg, sub_add_cancel]
      rw [h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by simp only [gradF]; ring
    have gradA : ∑ x ∈ S, (gradF P 0 x * A 0 x + gradF P 1 x * A 1 x) = 0 := by
      have h1 : ∑ x ∈ S, P x * (divg A x) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [Adiv, mul_zero]
      simp only [divg, Fin.sum_univ_two, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1
      rw [Finset.sum_add_distrib, parts 0, parts 1]
      linarith
    set T : Z2 → ℝ := fun x => (η 0 x * A 0 x + A 0 x ^ 2 / 2) + (η 1 x * A 1 x + A 1 x ^ 2 / 2) with hT
    have Tsum : ∑ x ∈ S, T x = 0 := by
      have e : ∀ x, T x = (F 0 x * A 0 x + F 1 x * A 1 x) + (gradF P 0 x * A 0 x + gradF P 1 x * A 1 x)
          + s.re * A 0 x + s.im * A 1 x + (A 0 x ^ 2 + A 1 x ^ 2) / 2 := by
        intro x
        have e0 : η 0 x = F 0 x + gradF P 0 x + s.re := rfl
        have e1 : η 1 x = F 1 x + gradF P 1 x + s.im := rfl
        simp only [hT, e0, e1]; ring
      have he : energy q A = ∑ x ∈ S, (A 0 x ^ 2 + A 1 x ^ 2) := hsum _
      rw [hsum, he] at eq0
      simp only [e]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        gradA, ← Finset.mul_sum, ← Finset.mul_sum, sumA.1, sumA.2, ← Finset.sum_div]
      linarith
    have term : ∀ i x, 0 ≤ η i x * A i x + A i x ^ 2 / 2 := by
      intro i x
      obtain ⟨n, hn⟩ := Aint i x
      have h1 := abs_le.1 (hle i x)
      have h2 : n ≤ n * n := (Int.le_self_sq n).trans_eq (by ring)
      have h3 : -n ≤ n * n := (Int.le_self_sq (-n)).trans_eq (by ring)
      have h2' : (n : ℝ) ≤ n * n := by exact_mod_cast h2
      have h3' : -(n : ℝ) ≤ n * n := by exact_mod_cast h3
      change -(1 / 2) ≤ η i x ∧ η i x ≤ 1 / 2 at h1
      rw [hn]
      rcases le_total 0 (n : ℝ) with h4 | h4
      · nlinarith [mul_le_mul_of_nonneg_right h1.1 h4]
      · nlinarith [mul_le_mul_of_nonpos_right h1.2 h4]
    have zeroS : ∀ x ∈ S, ∀ i, η i x * A i x + A i x ^ 2 / 2 = 0 := by
      intro x hx i
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => add_nonneg (term 0 y) (term 1 y)).1 Tsum x hx
      have a0 := term 0 x
      have a1 := term 1 x
      fin_cases i
      · show η 0 x * A 0 x + A 0 x ^ 2 / 2 = 0
        linarith
      · show η 1 x * A 1 x + A 1 x ^ 2 / 2 = 0
        linarith
    have zero : ∀ i x, η i x * A i x + A i x ^ 2 / 2 = 0 := by
      intro i x
      obtain ⟨-, -, hrep, -⟩ := hbas q hq0
      obtain ⟨y, hy, z, hxy⟩ := hrep x
      have ηp : η i (y + mulG q z) = η i y := by
        show F i (y + mulG q z) + (P (y + mulG q z + unitStep i) - P (y + mulG q z)) + _
          = F i y + (P (y + unitStep i) - P y) + _
        rw [hF.1.per, add_right_comm y (mulG q z), hP, hP]
        rfl
      rw [hxy, ηp, Aper]
      exact zeroS y (hfin.mem_toFinset.2 hy) i
    -- the change is made of saturated edges
    have big : ∀ i x, A i x < 0 → η i x = 1 / 2 := by
      intro i x hlt
      obtain ⟨n, hn⟩ := Aint i x
      have hn1' : (n : ℝ) ≤ -1 := by
        have : (n : ℝ) < 0 := hn ▸ hlt
        have : n < 0 := by exact_mod_cast this
        exact_mod_cast (by omega : n ≤ -1)
      have h0 := zero i x
      have h1 := (abs_le.1 (hle i x)).2
      change η i x ≤ 1 / 2 at h1
      have h2 : A i x * (η i x + A i x / 2) = 0 := by rw [← h0]; ring
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 hlt.ne
      · rw [hn] at h3; linarith
    have small : ∀ i x, 0 < A i x → η i x = -(1 / 2) := by
      intro i x hlt
      obtain ⟨n, hn⟩ := Aint i x
      have hn1' : (1 : ℝ) ≤ n := by
        have : (0 : ℝ) < n := hn ▸ hlt
        have : 0 < n := by exact_mod_cast this
        exact_mod_cast (by omega : 1 ≤ n)
      have h0 := zero i x
      have h1 := (abs_le.1 (hle i x)).1
      change -(1 / 2) ≤ η i x at h1
      have h2 : A i x * (η i x + A i x / 2) = 0 := by rw [← h0]; ring
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 hlt.ne'
      · rw [hn] at h3; linarith
    set B : Fin 2 → Z2 → ℝ := fun i x => -A i x with hB
    have sat : ∀ x d, 0 < stepVal B x d → stepVal η x d = 1 / 2 := by
      intro x d
      fin_cases d
      · intro h1
        have h2 : A 0 x < 0 := by simpa [stepVal, hB] using h1
        simpa [stepVal] using big 0 x h2
      · intro h1
        have h2 : A 1 x < 0 := by simpa [stepVal, hB] using h1
        simpa [stepVal] using big 1 x h2
      · intro h1
        have h2 : 0 < A 0 (x - unitStep 0) := by simpa [stepVal, hB] using h1
        have h3 := small 0 _ h2
        show stepVal η x 2 = 1 / 2
        have hv : stepVal η x 2 = -η 0 (x - unitStep 0) := by simp [stepVal]
        rw [hv, h3]; ring
      · intro h1
        have h2 : 0 < A 1 (x - unitStep 1) := by simpa [stepVal, hB] using h1
        have h3 := small 1 _ h2
        show stepVal η x 3 = 1 / 2
        have hv : stepVal η x 3 = -η 1 (x - unitStep 1) := by simp [stepVal]
        rw [hv, h3]; ring
    obtain ⟨n, hs', cyc, hsumB, hpos⟩ := hdec q hq0 B
      (fun i x z => by simp only [hB]; rw [Aper])
      (fun i x => by
        obtain ⟨z, hz⟩ := Aint i x
        exact ⟨-z, by simp only [hB, hz, Int.cast_neg]⟩)
      (fun x => by
        have h1 := Adiv x
        simp only [divg, Fin.sum_univ_two] at h1 ⊢
        simp only [hB]; linarith)
    have each : ∀ r, χ (hs' r) = 0 := fun r =>
      cycle0 _ (cyc r) fun n' => sat _ _ (hpos r n')
    have total : ∑ r, hs' r = -h := by
      have h1 : mean q B = ∑ r, toC (hs' r) / (starRingEnd ℂ) (toC q) := by
        have h2 : ∀ r, mean q (cyc r).flow = toC (hs' r) / (starRingEnd ℂ) (toC q) := fun r =>
          (hflow q (hs' r) hq0 (cyc r)).2.2.2.1
        simp only [← h2, hmeanS, ← Finset.sum_div]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hsumB, hsumB]; push_cast
        rw [Finset.sum_add_distrib, Finset.sum_mul]
      have h3 : mean q B = -t := by
        rw [← Amean, hmeanS, hmeanS, ← neg_div, ← Finset.sum_neg_distrib]
        congr 1
        exact Finset.sum_congr rfl fun x _ => by simp only [hB]; push_cast; ring
      have h4 : toC (∑ r, hs' r) = toC (-h) := by
        rw [h3, ← Finset.sum_div, ← toC_sum₁, ht, ← neg_div, ← toC_neg₁] at h1
        exact ((div_left_inj' hqc).1 h1).symm
      exact X24a.toC_injective h4
    have hneg : χ (-h) = 0 := by
      change χh (-h) = 0
      rw [← total, map_sum]
      exact Finset.sum_eq_zero fun r _ => each r
    have hh0 : χ h = 0 := by
      have h1 : χh (-h) = 0 := hneg
      rw [map_neg, neg_eq_zero] at h1
      exact h1
    rcases hh with rfl | rfl
    · exact hh0
    · have h1 : χh (-unitStep j) = 0 := hh0
      rw [map_neg, neg_eq_zero] at h1
      exact h1
  have χ0 : ∀ z, χ z = 0 := by
    intro z
    have e : z = z 0 • unitStep 0 + z 1 • unitStep 1 := by
      ext i; fin_cases i <;> simp [unitStep]
    have g0 : χh (unitStep 0) = 0 := gen 0
    have g1 : χh (unitStep 1) = 0 := gen 1
    change χh z = 0
    rw [e, map_add, map_zsmul, map_zsmul, g0, g1, smul_zero, smul_zero, add_zero]
  have const : ∀ x, Ψ x = Ψ 0 := by
    intro x
    obtain ⟨z, hz⟩ := hreach x
    have path : ∀ y, Relation.ReflTransGen
        (fun a b => ∃ d, b = a + step d ∧ stepVal η a d = 1 / 2) 0 y → Ψ y = Ψ 0 := by
      intro y hy
      induction hy with
      | refl => rfl
      | @tail u v _ huv ih =>
        obtain ⟨d, rfl, hd⟩ := huv
        have h1 := key u d
        rw [hd, sub_self, AddCircle.coe_zero] at h1
        rw [← ih]
        exact sub_eq_zero.1 h1.symm
    have h1 := shift z x
    rw [χ0, sub_eq_zero] at h1
    rw [← h1]
    exact path _ hz
  intro i x
  have cost0 : ∀ y d, ∃ n : ℤ, 1 / 2 - stepVal η y d = n := by
    intro y d
    have h1 := key y d
    change _ = Ψ (y + step d) - Ψ y at h1
    rw [const (y + step d), const y, sub_self] at h1
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 h1
    exact ⟨n, by rw [← hn]; simp⟩
  have h01 : ∃ n : ℤ, 1 / 2 - η i x = n := by
    fin_cases i
    · obtain ⟨n, hn⟩ := cost0 x 0
      exact ⟨n, by simpa [stepVal] using hn⟩
    · obtain ⟨n, hn⟩ := cost0 x 1
      exact ⟨n, by simpa [stepVal] using hn⟩
  obtain ⟨n, hn⟩ := h01
  have h1 := abs_le.1 (hle i x)
  change -(1 / 2) ≤ η i x ∧ η i x ≤ 1 / 2 at h1
  have n0 : (0 : ℝ) ≤ n := by linarith [h1.2]
  have n1 : (n : ℝ) ≤ 1 := by linarith [h1.1]
  have n0' : 0 ≤ n := by exact_mod_cast n0
  have n1' : n ≤ 1 := by exact_mod_cast n1
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl
  · left
    show η i x = 1 / 2
    norm_num at hn
    linarith
  · right
    show η i x = -(1 / 2)
    norm_num at hn
    linarith

#print axioms compatHalf_of

end FinalRotors
