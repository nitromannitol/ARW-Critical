/-
The torus proposition, `etaEnergy`: the two energies add to at least `(N - 1)/2`, with equality exactly when
`η = ±1/2`.  Each value of `η` is a half integer, and the square of `η` summed over the torus is the sum of the
two energies plus `1/2`.

`torusBasics` is a hypothesis.
-/
import FinalRotors.C

namespace FinalRotors.G1c2

open FinalRotors AlignedRotor Complex

private lemma quarter (t : ℝ) (h : ∃ n : ℤ, t - 1 / 2 = n) :
    1 / 4 ≤ t ^ 2 ∧ (t ^ 2 = 1 / 4 ↔ t = 1 / 2 ∨ t = -(1 / 2)) := by
  obtain ⟨n, hn⟩ := h
  have ht : t = n + 1 / 2 := by linarith
  have h0 : (0 : ℤ) ≤ n * (n + 1) := by
    rcases le_or_gt 0 n with a | a
    · exact mul_nonneg a (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos a.le (by omega)
  have h1 : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast h0
  refine ⟨by rw [ht]; nlinarith, fun e => ?_, ?_⟩
  · have : (t - 1 / 2) * (t + 1 / 2) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with a | a
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (a | a) <;> rw [a] <;> norm_num

theorem holds (hB : torusBasics) : etaEnergy := by
  intro q m c hPr k ℓ hkl F a hF ha
  have hq : q ≠ 0 := by
    rintro rfl
    have h5 := hPr.1
    have : toC (0 : Z2) = 0 := by
      apply Complex.ext <;> simp [toC]
    rw [this, norm_zero] at h5
    linarith
  obtain ⟨hfin, hcard, hsurj, hshift, -⟩ := hB q hq
  have hQ : toC q ≠ 0 := by
    intro e
    have h5 := hPr.1
    rw [e, norm_zero] at h5
    linarith
  have hN : 0 < NN q := Complex.normSq_pos.2 hQ
  have fs : ∀ f : Z2 → ℝ, ∑ᶠ x ∈ fund q, f x = ∑ x ∈ hfin.toFinset, f x :=
    fun f => finsum_mem_eq_finite_toFinset_sum f hfin
  have hsN : (hfin.toFinset.card : ℝ) = NN q := by
    rw [← hcard, Set.ncard_eq_toFinset_card _ hfin]
  obtain ⟨P, hPper, haP⟩ := ha.grad
  have aper : Periodic q a := by
    intro i x z
    rw [haP]
    show P (x + mulG q z + unitStep i) - P (x + mulG q z) = P (x + unitStep i) - P x
    rw [add_right_comm, hPper, hPper]
  obtain ⟨σ, hσ⟩ : ∃ σ : ℂ, σ = (toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q) := ⟨_, rfl⟩
  have eta0 : ∀ x, etaOf q k ℓ F a 0 x = F 0 x + a 0 x + σ.re := fun x => by
    rw [hσ]; simp [etaOf, constField]
  have eta1 : ∀ x, etaOf q k ℓ F a 1 x = F 1 x + a 1 x + σ.im := fun x => by
    rw [hσ]; simp [etaOf, constField]
  -- the values are half integers
  have cls : ∀ x, (∃ n : ℤ, etaOf q k ℓ F a 0 x - 1 / 2 = n) ∧ (∃ n : ℤ, etaOf q k ℓ F a 1 x - 1 / 2 = n) := by
    intro x
    have sum : (L0 q m x + (toC k - c) / (starRingEnd ℂ) (toC q))
        + (hhalf - L0 q m x + (c - toC ℓ - hhalf) / (starRingEnd ℂ) (toC q)) + σ = hhalf := by
      rw [hσ]; ring
    have hre : hhalf.re = 1 / 2 := by simp [hhalf]
    have him : hhalf.im = 1 / 2 := by simp [hhalf]
    obtain ⟨⟨n0, h0⟩, ⟨n1, h1⟩⟩ := hF.cls x
    obtain ⟨⟨p0, g0⟩, ⟨p1, g1⟩⟩ := ha.cls x
    have sre := congrArg Complex.re sum
    have sim := congrArg Complex.im sum
    rw [Complex.add_re, Complex.add_re, hre] at sre
    rw [Complex.add_im, Complex.add_im, him] at sim
    refine ⟨⟨n0 + p0, ?_⟩, ⟨n1 + p1, ?_⟩⟩
    · rw [eta0]; push_cast; linarith
    · rw [eta1]; push_cast; linarith
  -- means
  have mz : ∀ G : Fin 2 → Z2 → ℝ, mean q G = 0 →
      (∑ x ∈ hfin.toFinset, G 0 x) = 0 ∧ (∑ x ∈ hfin.toFinset, G 1 x) = 0 := by
    intro G hG
    unfold mean at hG
    rw [div_eq_zero_iff] at hG
    have hN' : (NN q : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have h := hG.resolve_right hN'
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    rw [Complex.re_sum] at hre
    rw [Complex.im_sum] at him
    simp at hre him
    exact ⟨hre, him⟩
  have mF := mz F hF.mean_zero
  have ma := mz a ha.mean_zero
  -- the two fields are orthogonal
  have orth : ∑ x ∈ hfin.toFinset, (F 0 x * a 0 x + F 1 x * a 1 x) = 0 := by
    have shift : ∀ i : Fin 2, ∑ x ∈ hfin.toFinset, F i x * P (x + unitStep i)
        = ∑ x ∈ hfin.toFinset, F i (x - unitStep i) * P x := by
      intro i
      have h := hshift (fun x => F i (x - unitStep i) * P x) (fun x z => by
        show F i (x + mulG q z - unitStep i) * P (x + mulG q z) = F i (x - unitStep i) * P x
        rw [add_sub_right_comm, hF.per, hPper]) (unitStep i)
      rw [fs, fs] at h
      simpa only [add_sub_cancel_right] using h
    have h0 := shift 0
    have h1 := shift 1
    have dv : ∑ x ∈ hfin.toFinset, P x * divg F x = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hF.sol, mul_zero]
    have e : ∀ x, F 0 x * a 0 x + F 1 x * a 1 x
        = (F 0 x * P (x + unitStep 0) - F 0 (x - unitStep 0) * P x)
          + (F 1 x * P (x + unitStep 1) - F 1 (x - unitStep 1) * P x) - P x * divg F x := by
      intro x
      rw [haP]
      unfold gradF divg
      rw [Fin.sum_univ_two]
      ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, h0, h1, dv]
    ring
  -- the constant
  have sq : NN q * (σ.re ^ 2 + σ.im ^ 2) = 1 / 2 := by
    have h1 : σ.re ^ 2 + σ.im ^ 2 = Complex.normSq σ := by rw [Complex.normSq_apply]; ring
    have h2 : Complex.normSq (toC ℓ + hhalf - toC k) = 1 / 2 := by
      have e : ∀ i, ((ℓ i : ℝ) - (k i : ℝ) + 1 / 2) * ((ℓ i : ℝ) - (k i : ℝ) + 1 / 2) = 1 / 4 := by
        intro i
        rcases hkl i with h | h
        · have : (ℓ i : ℝ) - (k i : ℝ) = 0 := by exact_mod_cast h
          rw [this]; norm_num
        · have : (ℓ i : ℝ) - (k i : ℝ) = -1 := by exact_mod_cast h
          rw [this]; norm_num
      have hre : (toC ℓ + hhalf - toC k).re = (ℓ 0 : ℝ) - (k 0 : ℝ) + 1 / 2 := by
        simp [toC, hhalf]; ring
      have him : (toC ℓ + hhalf - toC k).im = (ℓ 1 : ℝ) - (k 1 : ℝ) + 1 / 2 := by
        simp [toC, hhalf]; ring
      rw [Complex.normSq_apply, hre, him, e 0, e 1]
      norm_num
    rw [h1, hσ, map_div₀, Complex.normSq_conj, h2]
    unfold NN at hN ⊢
    field_simp
  -- the square summed
  have total : ∑ x ∈ hfin.toFinset, ((etaOf q k ℓ F a 0 x) ^ 2 + (etaOf q k ℓ F a 1 x) ^ 2)
      = energy q F + energy q a + 1 / 2 := by
    have e : ∀ x, (etaOf q k ℓ F a 0 x) ^ 2 + (etaOf q k ℓ F a 1 x) ^ 2
        = (F 0 x ^ 2 + F 1 x ^ 2) + (a 0 x ^ 2 + a 1 x ^ 2) + 2 * (F 0 x * a 0 x + F 1 x * a 1 x)
          + (2 * σ.re) * F 0 x + (2 * σ.im) * F 1 x + (2 * σ.re) * a 0 x + (2 * σ.im) * a 1 x
          + (σ.re ^ 2 + σ.im ^ 2) := by
      intro x
      rw [eta0, eta1]; ring
    rw [Finset.sum_congr rfl fun x _ => e x]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul, hsN]
    have o := orth
    rw [Finset.sum_add_distrib] at o
    unfold energy
    rw [fs, fs, Finset.sum_add_distrib, Finset.sum_add_distrib, mF.1, mF.2, ma.1, ma.2]
    linear_combination 2 * o + sq
  have half : ∑ _x ∈ hfin.toFinset, (1 / 2 : ℝ) = NN q / 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, hsN]; ring
  have low : ∀ x ∈ hfin.toFinset, (1 / 2 : ℝ) ≤ (etaOf q k ℓ F a 0 x) ^ 2 + (etaOf q k ℓ F a 1 x) ^ 2 := by
    intro x _
    have := (quarter _ (cls x).1).1
    have := (quarter _ (cls x).2).1
    linarith
  have le := Finset.sum_le_sum low
  rw [half, total] at le
  refine ⟨by linarith, fun heq => ?_, fun hH => ?_⟩
  · have eq : ∑ _x ∈ hfin.toFinset, (1 / 2 : ℝ)
        = ∑ x ∈ hfin.toFinset, ((etaOf q k ℓ F a 0 x) ^ 2 + (etaOf q k ℓ F a 1 x) ^ 2) := by
      rw [half, total]; linarith
    have each := (Finset.sum_eq_sum_iff_of_le low).1 eq
    have onf : ∀ y ∈ fund q, ∀ i, etaOf q k ℓ F a i y = 1 / 2 ∨ etaOf q k ℓ F a i y = -(1 / 2) := by
      intro y hy
      have h := each y (hfin.mem_toFinset.2 hy)
      have a0 := quarter _ (cls y).1
      have a1 := quarter _ (cls y).2
      refine Fin.forall_fin_two.2 ⟨a0.2.1 (by linarith [a0.1, a1.1]), a1.2.1 (by linarith [a0.1, a1.1])⟩
    intro i x
    obtain ⟨y, hy, z, rfl⟩ := hsurj x
    have per : etaOf q k ℓ F a i (y + mulG q z) = etaOf q k ℓ F a i y := by
      unfold etaOf
      rw [hF.per, aper]
      rfl
    rw [per]
    exact onf y hy i
  · have each : ∀ x ∈ hfin.toFinset, (etaOf q k ℓ F a 0 x) ^ 2 + (etaOf q k ℓ F a 1 x) ^ 2 = 1 / 2 := by
      intro x _
      rw [(quarter _ (cls x).1).2.2 (hH 0 x), (quarter _ (cls x).2).2.2 (hH 1 x)]
      norm_num
    rw [Finset.sum_congr rfl each, half] at total
    linarith

end FinalRotors.G1c2

namespace FinalRotors

theorem etaEnergy_of (hB : torusBasics) : etaEnergy := G1c2.holds hB

#print axioms etaEnergy_of

end FinalRotors
