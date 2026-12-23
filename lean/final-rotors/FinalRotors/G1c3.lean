/-
The torus proposition, `gridCycles`: at fixed `k` the changes of the gradient to the two other adjacent corners
give one essential dual cycle each, and every minimiser at `k` has the same values on the edges of these cycles.

For the corner changed in coordinate `j`, the difference `A` of the two orientation fields is an integer
gradient, so its quarter turn is a circulation.  One of its simple cycles has the winding of the whole, by the
cycle bound of the dual problem at the new corner.

The nine statements it uses are hypotheses.
-/
import FinalRotors.C

namespace FinalRotors.G1c3

open FinalRotors AlignedRotor Complex

private lemma grad_step (P : Z2 → ℝ) (x : Z2) (d : Fin 4) : stepVal (gradF P) x d = P (x + step d) - P x := by
  fin_cases d
  · simp [stepVal, gradF, step_unit0]
  · simp [stepVal, gradF, step_unit1]
  · simp [stepVal, gradF, step_two]
  · simp [stepVal, gradF, step_three]

/-- A gradient summed along the steps of a path. -/
private lemma sum_path (P : Z2 → ℝ) (x : ℕ → Z2) (d : ℕ → Fin 4) (next : ∀ n, x (n + 1) = x n + step (d n))
    (L : ℕ) : ∑ n ∈ Finset.range L, stepVal (gradF P) (x n) (d n) = P (x L) - P (x 0) := by
  have h : ∀ n, stepVal (gradF P) (x n) (d n) = P (x (n + 1)) - P (x n) := fun n => by
    rw [grad_step, next]
  simp only [h]
  exact Finset.sum_range_sub (fun n => P (x n)) L

/-- The quarter turn of a gradient has no divergence. -/
private lemma divg_rot_grad (R : Z2 → ℝ) (x : Z2) : divg (dualRot (gradF R)) x = 0 := by
  have a0 : x - unitStep 0 + unitStep 0 = x := sub_add_cancel _ _
  have a1 : x - unitStep 1 + unitStep 1 = x := sub_add_cancel _ _
  have c : x + unitStep 1 + unitStep 0 = x + unitStep 0 + unitStep 1 := add_right_comm _ _ _
  simp only [divg, Fin.sum_univ_two, dualRot, gradF, if_true,
    if_neg (one_ne_zero : (1 : Fin 2) ≠ 0), a0, a1, c]
  ring

private lemma dualRot_add (F G : Fin 2 → Z2 → ℝ) :
    dualRot (fun i x => F i x + G i x) = fun i x => dualRot F i x + dualRot G i x := by
  funext i x
  fin_cases i
  · simp [dualRot]; ring
  · simp [dualRot]

private lemma dualRot_const (z : ℂ) : dualRot (constField z) = constField (I * z) := by
  funext i x
  fin_cases i <;> simp [dualRot, constField]

theorem holds (hB : torusBasics) (hD : cycleDecomp) (hF : flowFacts) (hC : cycleBound) (hP : compatPotential)
    (hH : compatHalf) (hE : etaEnergy) (hS : dualSwap) (h2 : minExists) : gridCycles := by
  intro q m c hPr hc k ℓ hkl F a hFm ha hhalf0
  have hq0 := prim_ne hPr
  obtain ⟨hfin, hcard, -, hshift, hstream⟩ := hB q hq0
  have hQ : toC q ≠ 0 := by
    intro e
    have h5 := hPr.1
    rw [e, norm_zero] at h5
    linarith
  have hN : 0 < NN q := Complex.normSq_pos.2 hQ
  have hQ' : (starRingEnd ℂ) (toC q) ≠ 0 := fun e => hQ (by simpa using congrArg (starRingEnd ℂ) e)
  have fs : ∀ f : Z2 → ℝ, ∑ᶠ x ∈ fund q, f x = ∑ x ∈ hfin.toFinset, f x :=
    fun f => finsum_mem_eq_finite_toFinset_sum f hfin
  have fsC : ∀ f : Z2 → ℂ, ∑ᶠ x ∈ fund q, f x = ∑ x ∈ hfin.toFinset, f x :=
    fun f => finsum_mem_eq_finite_toFinset_sum f hfin
  have hsN : (hfin.toFinset.card : ℝ) = NN q := by
    rw [← hcard, Set.ncard_eq_toFinset_card _ hfin]
  have perA : ∀ ℓ' a', InA q m c ℓ' a' → Periodic q a' := by
    intro ℓ' a' h
    obtain ⟨P, hper, rfl⟩ := h.grad
    exact per_grad hper
  -- the dual problem has every class
  have hPr' : Prim q (dualM m) := dual_prim hPr
  have hc' : Adm q (dualM m) (dualC q m c) := by
    intro k'
    set ℓ'' := mulG ![0, -1] k' with hℓ
    have eℓ : mulG ![0, 1] ℓ'' = k' := by
      funext i; fin_cases i <;> simp [hℓ, mulG]
    have hk : Compatible ℓ'' ℓ'' := fun i => Or.inl (sub_self _)
    obtain ⟨F0, hF0⟩ := (h2 q m c hPr hc).1 ℓ''
    obtain ⟨b, hb, -⟩ := pair_of hB hP hH hPr hc hk hF0
    exact ⟨swapF b, eℓ ▸ ((hS q m c hq0).1 ℓ'' b).1 hb⟩
  obtain ⟨H, hHper, hHgrad⟩ := hstream F hFm.1.per hFm.1.sol hFm.1.mean_zero
  -- one cycle for each coordinate
  have one : ∀ j : Fin 2, ∃ (h : Z2) (cyc : TorusCycle q h),
      (j = 0 → h 0 = 0 ∧ h 1 = 2 * (ℓ 0 - k 0) + 1) ∧ (j = 1 → h 0 = -(2 * (ℓ 1 - k 1) + 1) ∧ h 1 = 0) ∧
      (∀ n, 0 < stepVal (dualRot (etaOf q k ℓ F a)) (cyc.x n) (cyc.d n)) ∧
      ∀ F', IsMinE q m c k F' → ∀ n,
        stepVal (dualRot F') (cyc.x n) (cyc.d n) = stepVal (dualRot F) (cyc.x n) (cyc.d n) := by
    intro j
    -- the other corner
    set e : Fin 2 → ℤ := fun i => 2 * (ℓ i - k i) + 1 with he
    have epm : ∀ i, e i = 1 ∨ e i = -1 := by
      intro i
      rcases hkl i with h | h
      · left; simp only [he]; omega
      · right; simp only [he]; omega
    set Δ : Z2 := Pi.single j (e j) with hΔ
    set ℓ' : Z2 := ℓ - Δ with hℓ'
    have hkl' : Compatible k ℓ' := by
      intro i
      by_cases h : i = j
      · subst h
        have : ℓ' i - k i = -(ℓ i - k i) - 1 := by
          simp only [hℓ', hΔ, Pi.sub_apply, Pi.single_eq_same, he]; omega
        rw [this]
        rcases hkl i with h | h
        · right; omega
        · left; omega
      · have : ℓ' i = ℓ i := by simp [hℓ', hΔ, h]
        rw [this]; exact hkl i
    obtain ⟨a', ha', hhalf'⟩ := pair_of hB hP hH hPr hc hkl' hFm
    -- the difference of the two orientation fields
    set A : Fin 2 → Z2 → ℝ := fun i x => etaOf q k ℓ F a i x - etaOf q k ℓ' F a' i x with hA
    set As := dualRot A with hAs
    have rot_sub : ∀ i x, As i x
        = dualRot (etaOf q k ℓ F a) i x - dualRot (etaOf q k ℓ' F a') i x := by
      intro i x
      fin_cases i
      · simp [hAs, hA, dualRot]; ring
      · simp [hAs, hA, dualRot]
    have sv_sub : ∀ x d, stepVal As x d
        = stepVal (dualRot (etaOf q k ℓ F a)) x d - stepVal (dualRot (etaOf q k ℓ' F a')) x d := by
      intro x d
      have h : (fun i x => As i x + dualRot (etaOf q k ℓ' F a') i x) = dualRot (etaOf q k ℓ F a) := by
        funext i x; rw [rot_sub]; ring
      rw [← h, stepVal_add]; ring
    -- `A` is a gradient plus a constant
    have hAform : ∀ i x, A i x = a i x - a' i x + constField (toC Δ / (starRingEnd ℂ) (toC q)) i x := by
      intro i x
      have hsplit : (toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q)
          = (toC ℓ' + hhalf - toC k) / (starRingEnd ℂ) (toC q) + toC Δ / (starRingEnd ℂ) (toC q) := by
        have : toC ℓ = toC ℓ' + toC Δ := by
          apply Complex.ext <;> simp [toC, hℓ']
        rw [this]; ring
      simp only [hA, etaOf, hsplit, constField]
      split_ifs <;> simp only [Complex.add_re, Complex.add_im] <;> ring
    have perη : Periodic q (etaOf q k ℓ F a) := by
      intro i x z
      simp only [etaOf, hFm.1.per i x z, perA ℓ a ha i x z, constField]
    have perη' : Periodic q (etaOf q k ℓ' F a') := by
      intro i x z
      simp only [etaOf, hFm.1.per i x z, perA ℓ' a' ha' i x z, constField]
    have perA' : Periodic q A := by
      intro i x z
      simp only [hA, perη i x z, perη' i x z]
    have perAs : Periodic q As := by
      intro i x z
      have sh : ∀ u : Z2, x + mulG q z + u = x + u + mulG q z := fun u => by abel
      fin_cases i <;> simp [hAs, dualRot, sh, perA' _ _ z]
    have hHalf := half_dualRot hhalf0
    have hHalf' := half_dualRot hhalf'
    have intAs : ∀ i x, ∃ n : ℤ, As i x = n := by
      intro i x
      rw [rot_sub]
      rcases hHalf i x with h | h <;> rcases hHalf' i x with h' | h' <;> rw [h, h']
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
    have divAs : ∀ x, divg As x = 0 := by
      intro x
      obtain ⟨P, hper, hPa⟩ := ha.grad
      obtain ⟨P', hper', hPa'⟩ := ha'.grad
      obtain ⟨z, hz⟩ : ∃ z : ℂ, z = toC Δ / (starRingEnd ℂ) (toC q) := ⟨_, rfl⟩
      have : A = gradF (fun x => P x - P' x + (z.re * (x 0 : ℝ) + z.im * (x 1 : ℝ))) := by
        funext i x
        have h := congrFun (congrFun (constField_grad z) i) x
        rw [hAform, ← hz, h, hPa, hPa']
        simp only [gradF]; ring
      rw [hAs, this]
      exact divg_rot_grad _ x
    obtain ⟨n, h, cyc, hsum, hpos⟩ := hD q hq0 As perAs intAs divAs
    -- the windings add up to that of `A`
    have sumA : ∀ i : Fin 2, ∑ x ∈ hfin.toFinset, A i x
        = NN q * (if i = 0 then (toC Δ / (starRingEnd ℂ) (toC q)).re
            else (toC Δ / (starRingEnd ℂ) (toC q)).im) := by
      intro i
      have m0 : ∀ b : Fin 2 → Z2 → ℝ, mean q b = 0 → ∑ x ∈ hfin.toFinset, b i x = 0 := by
        intro b hb
        unfold mean at hb
        rw [div_eq_zero_iff] at hb
        have hN' : (NN q : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
        have h := hb.resolve_right hN'
        rw [fsC] at h
        have hre := congrArg Complex.re h
        have him := congrArg Complex.im h
        rw [Complex.re_sum] at hre
        rw [Complex.im_sum] at him
        simp at hre him
        fin_cases i
        · exact hre
        · exact him
      rw [Finset.sum_congr rfl fun x _ => hAform i x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        m0 a ha.mean_zero, m0 a' ha'.mean_zero]
      simp only [constField, Finset.sum_const, nsmul_eq_mul, hsN, sub_zero, zero_add]
    have sumAs0 : ∑ x ∈ hfin.toFinset, As 0 x = -∑ x ∈ hfin.toFinset, A 1 x := by
      have h := hshift (A 1) (perA' 1) (unitStep 0)
      rw [fs, fs] at h
      rw [← h, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by simp [hAs, dualRot]
    have sumAs1 : ∑ x ∈ hfin.toFinset, As 1 x = ∑ x ∈ hfin.toFinset, A 0 x := by
      have h := hshift (A 0) (perA' 0) (unitStep 1)
      rw [fs, fs] at h
      rw [← h]
      exact Finset.sum_congr rfl fun x _ => by simp [hAs, dualRot]
    have meanAs : mean q As = I * (toC Δ / (starRingEnd ℂ) (toC q)) := by
      unfold mean
      rw [fsC, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
        sumAs0, sumAs1, sumA 0, sumA 1, if_pos rfl, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
      have hN' : (NN q : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      rw [div_eq_iff hN']
      generalize toC Δ / (starRingEnd ℂ) (toC q) = z
      apply Complex.ext <;> simp <;> ring
    have meansum : mean q As = (∑ s, toC (h s)) / (starRingEnd ℂ) (toC q) := by
      have each : ∀ s, mean q (cyc s).flow = toC (h s) / (starRingEnd ℂ) (toC q) :=
        fun s => (hF q (h s) hq0 (cyc s)).2.2.2.1
      rw [Finset.sum_div, ← Finset.sum_congr rfl fun s _ => each s]
      unfold mean
      rw [← Finset.sum_div]
      congr 1
      simp only [fsC]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hsum 0 x, hsum 1 x, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
    have windC : ∑ s, toC (h s) = I * toC Δ := by
      have h1 := meansum.symm.trans meanAs
      rw [← mul_div_assoc] at h1
      exact (div_left_inj' hQ').1 h1
    have wind0 : (∑ s, h s 0) = -Δ 1 := by
      have h1 := congrArg Complex.re windC
      rw [Complex.re_sum] at h1
      simp [toC] at h1
      exact_mod_cast h1
    have wind1 : (∑ s, h s 1) = Δ 0 := by
      have h1 := congrArg Complex.im windC
      rw [Complex.im_sum] at h1
      simp [toC] at h1
      exact_mod_cast h1
    -- every cycle runs on edges where the two fields are `1/2` and `-1/2`
    have on : ∀ s t, stepVal (dualRot (etaOf q k ℓ F a)) ((cyc s).x t) ((cyc s).d t) = 1 / 2 ∧
        stepVal (dualRot (etaOf q k ℓ' F a')) ((cyc s).x t) ((cyc s).d t) = -(1 / 2) := by
      intro s t
      have hp := hpos s t
      rw [sv_sub] at hp
      rcases half_step hHalf ((cyc s).x t) ((cyc s).d t) with h1 | h1 <;>
        rcases half_step hHalf' ((cyc s).x t) ((cyc s).d t) with h2' | h2' <;>
        rw [h1, h2'] at hp <;> first | exact ⟨h1, h2'⟩ | (norm_num at hp)
    -- the minimisers at `k`
    have halfmin : ∀ ℓ₁ b, Compatible k ℓ₁ → InA q m c ℓ₁ b → Half (etaOf q k ℓ₁ F b) →
        ∀ F', IsMinE q m c k F' → Half (etaOf q k ℓ₁ F' b) := by
      intro ℓ₁ b hk1 hb hh F' hF'
      have e1 : energy q F' = energy q F := (h2 q m c hPr hc).2.1 k k F' F hF' hFm
      refine (hE q m c hPr k ℓ₁ hk1 F' b hF'.1 hb).2.1 ?_
      rw [e1]
      exact (hE q m c hPr k ℓ₁ hk1 F b hFm.1 hb).2.2 hh
    -- `a'` minimises, so its quarter turn is a minimiser of the dual problem
    have mindual : IsMinE q (dualM m) (dualC q m c) (mulG ![0, 1] ℓ') (swapF a') := by
      refine ⟨((hS q m c hq0).1 ℓ' a').1 ha', fun G hG => ?_⟩
      have hb : InA q m c ℓ' (unswapF G) :=
        ((hS q m c hq0).1 ℓ' (unswapF G)).2 (by rw [swapF_unswapF]; exact hG)
      have e1 := (hE q m c hPr k ℓ' hkl' F a' hFm.1 ha').2.2 hhalf'
      have e2 := (hE q m c hPr k ℓ' hkl' F (unswapF G) hFm.1 hb).1
      have e3 : energy q (swapF (unswapF G)) = energy q (unswapF G) :=
        (hS q m c hq0).2 _ (perA ℓ' _ hb)
      rw [swapF_unswapF] at e3
      rw [(hS q m c hq0).2 _ (perA ℓ' _ ha'), e3]
      linarith
    -- the cycle bound at the new corner
    set z' : ℂ := (toC ℓ' + hhalf - toC k) / (starRingEnd ℂ) (toC q) with hz'
    have bound : ∀ s, ((h s 0 : ℝ) ^ 2 + (h s 1 : ℝ) ^ 2)
        ≤ (e 1 - 2 * (Δ 1 : ℝ)) * (h s 0 : ℝ) - (e 0 - 2 * (Δ 0 : ℝ)) * (h s 1 : ℝ) := by
      intro s
      have hb := hC q (dualM m) (dualC q m c) hPr' hc' (mulG ![0, 1] ℓ') (swapF a') mindual (h s) (cyc s)
      obtain ⟨R, hR⟩ : ∃ R : Z2 → ℝ, R = fun x => (I * z').re * (x 0 : ℝ) + (I * z').im * (x 1 : ℝ) :=
        ⟨_, rfl⟩
      have each : ∀ t, stepVal (swapF a') ((cyc s).x t) ((cyc s).d t)
          = 1 / 2 + stepVal (gradF H) ((cyc s).x t) ((cyc s).d t)
            + stepVal (gradF R) ((cyc s).x t) ((cyc s).d t) := by
        intro t
        have lin : dualRot (etaOf q k ℓ' F a')
            = fun i x => (dualRot F i x + dualRot a' i x) + dualRot (constField z') i x := by
          have h1 : etaOf q k ℓ' F a' = fun i x => (F i x + a' i x) + constField z' i x := rfl
          rw [h1, dualRot_add, dualRot_add]
        have h1 := (on s t).2
        rw [lin, stepVal_add, stepVal_add, dualRot_const, constField_grad (I * z'), ← hR,
          ← hHgrad] at h1
        have h3 : stepVal (swapF a') ((cyc s).x t) ((cyc s).d t)
            = -stepVal (dualRot a') ((cyc s).x t) ((cyc s).d t) := stepVal_neg _ _ _
        rw [h3]
        linarith
      rw [Finset.sum_congr rfl fun t _ => each t, Finset.sum_add_distrib, Finset.sum_add_distrib,
        sum_path H _ _ (cyc s).next, sum_path R _ _ (cyc s).next, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at hb
      have hx : (cyc s).x (cyc s).len = (cyc s).x 0 + mulG q (h s) := by
        have := (cyc s).winding 0
        rwa [zero_add] at this
      have hHx : H ((cyc s).x (cyc s).len) = H ((cyc s).x 0) := by rw [hx, hHper]
      have hRx : R ((cyc s).x (cyc s).len) - R ((cyc s).x 0)
          = (I * z' * (starRingEnd ℂ) (toC (mulG q (h s)))).re := by
        rw [hR, hx]
        simp [toC, mulG, Complex.mul_re, Complex.mul_im]
        ring
      have hmul : toC (mulG q (h s)) = toC q * toC (h s) := by
        apply Complex.ext <;> simp [toC, mulG, Complex.mul_re, Complex.mul_im]
      have hval : (I * z' * (starRingEnd ℂ) (toC (mulG q (h s)))).re
          = (I * (toC ℓ' + hhalf - toC k) * (starRingEnd ℂ) (toC (h s))).re := by
        rw [hmul, map_mul, hz']
        congr 1
        field_simp
      have hval2 : (I * (toC ℓ' + hhalf - toC k) * (starRingEnd ℂ) (toC (h s))).re
          = ((ℓ' 0 : ℝ) - k 0 + 1 / 2) * (h s 1) - ((ℓ' 1 : ℝ) - k 1 + 1 / 2) * (h s 0) := by
        simp [toC, hhalf, Complex.mul_re, Complex.mul_im]
        ring
      have hcorner : ∀ i, (ℓ' i : ℝ) - k i + 1 / 2 = ((e i : ℝ) - 2 * (Δ i : ℝ)) / 2 := by
        intro i
        have : ℓ' i = ℓ i - Δ i := rfl
        rw [this]; simp only [he]; push_cast; ring
      have hn : Complex.normSq (toC (h s)) = (h s 0 : ℝ) ^ 2 + (h s 1 : ℝ) ^ 2 := by
        rw [Complex.normSq_apply]; simp [toC]; ring
      rw [hHx, sub_self, hRx, hval, hval2, hcorner 0, hcorner 1, hn] at hb
      linarith
    -- which corner that is
    obtain ⟨T0, hT0⟩ : ∃ T : ℤ, T = e 1 - 2 * Δ 1 := ⟨_, rfl⟩
    obtain ⟨T1, hT1⟩ : ∃ T : ℤ, T = -(e 0 - 2 * Δ 0) := ⟨_, rfl⟩
    have boundZ : ∀ s, h s 0 * h s 0 + h s 1 * h s 1 ≤ T0 * h s 0 + T1 * h s 1 := by
      intro s
      have hb := bound s
      have : (h s 0 : ℝ) * h s 0 + (h s 1 : ℝ) * h s 1 ≤ (T0 : ℝ) * h s 0 + (T1 : ℝ) * h s 1 := by
        rw [hT0, hT1]; push_cast; nlinarith
      exact_mod_cast this
    have sq : ∀ t T : ℤ, (T = 1 ∨ T = -1) → T * t ≤ t * t := by
      rintro t T (rfl | rfl)
      · rcases le_or_gt t 0 with a | a
        · nlinarith
        · nlinarith [Int.add_one_le_of_lt a]
      · rcases le_or_gt 0 t with a | a
        · nlinarith
        · nlinarith [Int.add_one_le_of_lt a]
    have root : ∀ t T : ℤ, t * t = T * t → t = 0 ∨ t = T := by
      intro t T ht
      have : t * (t - T) = 0 := by rw [mul_sub, ht, mul_comm, sub_self]
      rcases mul_eq_zero.1 this with a | a
      · exact Or.inl a
      · exact Or.inr (by omega)
    have pm : (T0 = 1 ∨ T0 = -1) ∧ (T1 = 1 ∨ T1 = -1) := by
      have key : ∀ i, e i - 2 * Δ i = 1 ∨ e i - 2 * Δ i = -1 := by
        intro i
        by_cases hi : i = j
        · subst hi
          have : Δ i = e i := by rw [hΔ, Pi.single_eq_same]
          rw [this]
          rcases epm i with a | a
          · right; omega
          · left; omega
        · have : Δ i = 0 := by rw [hΔ, Pi.single_eq_of_ne hi]
          rw [this]
          rcases epm i with a | a
          · left; omega
          · right; omega
      refine ⟨hT0 ▸ key 1, ?_⟩
      rcases key 0 with a | a
      · right; omega
      · left; omega
    have coords : ∀ s, (h s 0 = 0 ∨ h s 0 = T0) ∧ (h s 1 = 0 ∨ h s 1 = T1) := by
      intro s
      have a0 := sq (h s 0) T0 pm.1
      have a1 := sq (h s 1) T1 pm.2
      have b := boundZ s
      exact ⟨root _ _ (by omega), root _ _ (by omega)⟩
    have nonneg : ∀ t T : ℤ, (T = 1 ∨ T = -1) → (t = 0 ∨ t = T) → 0 ≤ T * t ∧ (T * t = 0 → t = 0) := by
      rintro t T (rfl | rfl) (rfl | rfl) <;> norm_num
    have vanish : ∀ (i : Fin 2) (T : ℤ), (T = 1 ∨ T = -1) → (∀ s, h s i = 0 ∨ h s i = T) →
        (∑ s, h s i) = 0 → ∀ s, h s i = 0 := by
      intro i T hT hco hz s
      have h1 : ∑ s, T * h s i = 0 := by rw [← Finset.mul_sum, hz, mul_zero]
      have h2' := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => (nonneg _ _ hT (hco s)).1).1 h1
      exact (nonneg _ _ hT (hco s)).2 (h2' s (Finset.mem_univ s))
    have pick : ∃ s, (j = 0 → h s 0 = 0 ∧ h s 1 = e 0) ∧ (j = 1 → h s 0 = -e 1 ∧ h s 1 = 0) := by
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hj with hj | hj
      · have d0 : Δ 0 = e 0 := by rw [hΔ, hj, Pi.single_eq_same]
        have d1 : Δ 1 = 0 := by rw [hΔ, hj, Pi.single_eq_of_ne (by decide)]
        have ne : (∑ s, h s 1) ≠ 0 := by
          rw [wind1, d0]; rcases epm 0 with a | a <;> omega
        obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
        have z0 := vanish 0 T0 pm.1 (fun s => (coords s).1) (by rw [wind0, d1, neg_zero])
        refine ⟨s, fun _ => ⟨z0 s, ?_⟩, fun h' => absurd (hj.symm.trans h') (by decide)⟩
        rcases (coords s).2 with a | a
        · exact absurd a hs
        · rw [a, hT1, d0]; omega
      · have d0 : Δ 0 = 0 := by rw [hΔ, hj, Pi.single_eq_of_ne (by decide)]
        have d1 : Δ 1 = e 1 := by rw [hΔ, hj, Pi.single_eq_same]
        have ne : (∑ s, h s 0) ≠ 0 := by
          rw [wind0, d1]; rcases epm 1 with a | a <;> omega
        obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
        have z1 := vanish 1 T1 pm.2 (fun s => (coords s).2) (by rw [wind1, d0])
        refine ⟨s, fun h' => absurd (hj.symm.trans h') (by decide), fun _ => ⟨?_, z1 s⟩⟩
        rcases (coords s).1 with a | a
        · exact absurd a hs
        · rw [a, hT0, d1]; omega
    obtain ⟨s, hs0, hs1⟩ := pick
    refine ⟨h s, cyc s, hs0, hs1, fun t => by rw [(on s t).1]; norm_num, fun F' hF' t => ?_⟩
    have h1 := halfmin ℓ a hkl ha hhalf0 F' hF'
    have h1' := halfmin ℓ' a' hkl' ha' hhalf' F' hF'
    -- the difference of the two fields does not see the minimiser
    have diff : stepVal (dualRot (etaOf q k ℓ F' a)) ((cyc s).x t) ((cyc s).d t)
        - stepVal (dualRot (etaOf q k ℓ' F' a')) ((cyc s).x t) ((cyc s).d t)
        = stepVal (dualRot (etaOf q k ℓ F a)) ((cyc s).x t) ((cyc s).d t)
          - stepVal (dualRot (etaOf q k ℓ' F a')) ((cyc s).x t) ((cyc s).d t) := by
      have lin : ∀ (ℓ₁ : Z2) (G b : Fin 2 → Z2 → ℝ), dualRot (etaOf q k ℓ₁ G b) = fun i x => dualRot G i x +
          dualRot (fun i x => b i x + constField ((toC ℓ₁ + hhalf - toC k)
            / (starRingEnd ℂ) (toC q)) i x) i x := by
        intro ℓ₁ G b
        rw [← dualRot_add]
        congr 1
        funext i x
        simp only [etaOf]; ring
      simp only [lin ℓ F' a, lin ℓ' F' a', lin ℓ F a, lin ℓ' F a', stepVal_add]
      ring
    have low : stepVal (dualRot (etaOf q k ℓ F' a)) ((cyc s).x t) ((cyc s).d t) = 1 / 2 := by
      rw [(on s t).1, (on s t).2] at diff
      rcases half_step (half_dualRot h1) ((cyc s).x t) ((cyc s).d t) with x | x <;>
        rcases half_step (half_dualRot h1') ((cyc s).x t) ((cyc s).d t) with y | y <;>
        rw [x, y] at diff <;> first | exact x | (norm_num at diff)
    have lin : ∀ G : Fin 2 → Z2 → ℝ, dualRot (etaOf q k ℓ G a) = fun i x => dualRot G i x +
        dualRot (fun i x => a i x + constField ((toC ℓ + hhalf - toC k)
          / (starRingEnd ℂ) (toC q)) i x) i x := by
      intro G
      rw [← dualRot_add]
      congr 1
      funext i x
      simp only [etaOf]; ring
    have h3 := (on s t).1
    rw [lin F, stepVal_add] at h3
    rw [lin F', stepVal_add] at low
    linarith
  obtain ⟨g0, cyc0, w0, -, pos0, fix0⟩ := one 0
  obtain ⟨g1, cyc1, -, w1, pos1, fix1⟩ := one 1
  obtain ⟨w00, w01⟩ := w0 rfl
  obtain ⟨w10, w11⟩ := w1 rfl
  refine ⟨![g0, g1], Fin.cons cyc0 (Fin.cons cyc1 fun i => i.elim0), ⟨?_, ?_, ?_⟩⟩
  · have a0 : 2 * (ℓ 0 - k 0) + 1 ≠ 0 := by omega
    have a1 : 2 * (ℓ 1 - k 1) + 1 ≠ 0 := by omega
    change g0 0 * g1 1 - g0 1 * g1 0 ≠ 0
    rw [w00, w01, w10, w11]
    have e : (0 : ℤ) * 0 - (2 * (ℓ 0 - k 0) + 1) * -(2 * (ℓ 1 - k 1) + 1)
        = (2 * (ℓ 0 - k 0) + 1) * (2 * (ℓ 1 - k 1) + 1) := by ring
    rw [e]
    exact mul_ne_zero a0 a1
  · exact Fin.forall_fin_two.2 ⟨pos0, pos1⟩
  · intro F' hF'
    exact Fin.forall_fin_two.2 ⟨fix0 F' hF', fix1 F' hF'⟩

end FinalRotors.G1c3

namespace FinalRotors

theorem gridCycles_of (hB : torusBasics) (hD : cycleDecomp) (hF : flowFacts) (hC : cycleBound)
    (hP : compatPotential) (hH : compatHalf) (hE : etaEnergy) (hS : dualSwap) (h2 : minExists) : gridCycles :=
  G1c3.holds hB hD hF hC hP hH hE hS h2

#print axioms gridCycles_of

end FinalRotors
