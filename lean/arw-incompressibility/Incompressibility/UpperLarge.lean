/-
The upper tail of the infinite-volume law on all large cubes, from the bound for many specified
copies, the tail on a cube with its own wired law, and the limit facts.
-/
import Incompressibility.UpperLargeLemmas

open MeasureTheory Filter Topology
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility

open UpperLargeAux

variable {d : ℕ}

/-- The box that lies in every translate of the large cube. -/
private def qbox (d M : ℕ) : Finset (Site d) :=
  ArwDensity.shift d (fun _ => -((M / 4 : ℕ) : ℤ)) (cube d (2 * (M / 4)))

private lemma mem_qbox {M : ℕ} {x : Site d} :
    x ∈ qbox d M ↔ ∀ i, -((M / 4 : ℕ) : ℤ) ≤ x i ∧ x i < ((M / 4 : ℕ) : ℤ) := by
  simp only [qbox, ArwDensity.shift, cube, Finset.mem_map_equiv, Fintype.mem_piFinset,
    Finset.mem_Ico]
  refine forall_congr' fun i => ?_
  change 0 ≤ x i + -(-((M / 4 : ℕ) : ℤ)) ∧ x i + -(-((M / 4 : ℕ) : ℤ)) < _ ↔ _
  push_cast
  omega

private lemma qbox_sub (L M : ℕ) (j : Site d) (hj : j ∈ places d L M) :
    qbox d M ⊆ ArwDensity.shift d (-place L M j) (cube d M) := by
  intro x hx
  simp only [ArwDensity.shift, cube, Finset.mem_map_equiv, Fintype.mem_piFinset, Finset.mem_Ico]
  intro i
  have h1 := (mem_qbox.1 hx) i
  simp only [places, cube, Fintype.mem_piFinset, Finset.mem_Ico] at hj
  have h2 := hj i
  have h3 : ((L : ℤ) + 3) * (j i + 1) ≤ ((L : ℤ) + 3) * ((M / (2 * (L + 3)) : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have h4 : 2 * (((L : ℤ) + 3) * ((M / (2 * (L + 3)) : ℕ) : ℤ)) ≤ M := by
    have := Nat.mul_div_le M (2 * (L + 3))
    rw [mul_assoc] at this
    exact_mod_cast this
  have h5 : 0 ≤ ((L : ℤ) + 3) * j i := mul_nonneg (by positivity) h2.1
  change 0 ≤ x i + - -(place L M j i) ∧ x i + - -(place L M j i) < (M : ℤ)
  rw [neg_neg, place]
  have h6 : 4 * ((M / 4 : ℕ) : ℤ) ≤ M := by omega
  constructor
  · omega
  · rw [mul_add, mul_one] at h3
    omega

private lemma cube_sub_qbox {L M : ℕ} (h : L ≤ M / 4) : cube d L ⊆ qbox d M := by
  intro x hx
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Ico] at hx
  refine mem_qbox.2 fun i => ?_
  have := hx i
  omega

private lemma qbox_tendsto : Tendsto (qbox d) atTop atTop := by
  refine tendsto_atTop.2 fun V => ?_
  filter_upwards [eventually_ge_atTop (4 * (V.sup (fun x => Finset.univ.sup fun i =>
    (x i).natAbs) + 1))] with M hM x hx
  refine mem_qbox.2 fun i => ?_
  have h1 : (x i).natAbs ≤ V.sup (fun x => Finset.univ.sup fun i => (x i).natAbs) :=
    le_trans (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i))
      (Finset.le_sup (f := fun x : Site d => Finset.univ.sup fun i => (x i).natAbs) hx)
  omega

theorem UpperLarge_holds : ManyDense → BoxTail → LimitFacts → UpperLarge := by
  intro hmany hbox hlim d lam hd hlam μ hμ δ hδ
  have hF : Family d (wired d lam) := family_wired (by omega) hlam
  obtain ⟨K, hK, hmany⟩ := hmany d lam hd hlam
  obtain ⟨b, hb, hbox⟩ := hbox d lam hd hlam μ hμ δ hδ
  obtain ⟨hshift, hlim⟩ := hlim d lam (by omega) hlam
  have hlim := (hlim μ hμ).1
  obtain ⟨L1, hL1⟩ := eventually_atTop.1
    ((hbox.and (bracket_small hd hK hb)).and (eventually_ge_atTop 1))
  refine ⟨b / 4, by positivity, L1, fun L hL => ?_⟩
  obtain ⟨⟨htail, hbr⟩, hL0⟩ := hL1 L hL
  rw [mu_upperEv hμ.2.1]
  set E := denseEv d L (dens d μ + δ) with hE
  obtain ⟨hloc, hup⟩ := upper_local (d := d) L (dens d μ + δ)
  rw [← hE] at hloc hup
  set q : ℝ := Real.exp (-(b * (L : ℝ) ^ d / 4)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := by
    rw [hq, Real.exp_le_one_iff, neg_nonpos]; positivity
  have hgoal : Real.exp (-(b / 4 * (L : ℝ) ^ d)) = q := by rw [hq]; ring_nf
  rw [hgoal]
  -- the number of copies on one side, and in all
  set n : ℕ → ℕ := fun M => M / (2 * (L + 3)) with hn
  set k : ℕ → ℕ := fun M => ⌈q * (n M : ℝ) ^ d⌉₊ with hk
  have hbound : ∀ᶠ M in atTop, wiredPr lam (qbox d M) E
      ≤ q + 1 / (n M : ℝ) ^ d + (1 / 2) ^ k M := by
    filter_upwards [eventually_ge_atTop (4 * (L + 3))] with M hM
    have hn1 : 1 ≤ n M := (Nat.one_le_div_iff (by omega)).2 (by omega)
    have hnM : (M : ℝ) ≤ 4 * ((L : ℝ) + 3) * n M := by
      have h1 : M < 2 * (L + 3) * (n M + 1) := Nat.lt_mul_div_succ M (by omega)
      have h2 : 2 * (L + 3) * (n M + 1) ≤ 4 * (L + 3) * n M := by
        have := Nat.mul_le_mul_left (2 * (L + 3)) (show n M + 1 ≤ 2 * n M by omega)
        linarith
      exact_mod_cast (h1.le.trans h2)
    have hn0 : (0 : ℝ) < n M := by exact_mod_cast hn1
    have hm0 : (0 : ℝ) < (n M : ℝ) ^ d := pow_pos hn0 d
    have hcard : (places d L M).card = n M ^ d := by
      simp only [places, cube, Fintype.card_piFinset, Int.card_Ico, sub_zero, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, hn]
      norm_cast
    have hkq : q * (n M : ℝ) ^ d ≤ k M := Nat.le_ceil _
    have hkm : (k M : ℝ) ≤ q * (n M : ℝ) ^ d + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hk0 : 0 < k M := Nat.ceil_pos.2 (by positivity)
    have hk0' : (0 : ℝ) < k M := by exact_mod_cast hk0
    set A : Site d → (cube d M → Bool) → Prop :=
      fun j x => (fun i => zeroExt (cube d M) x (i + place L M j)) ∈ E with hA
    set w : ℝ := wiredPr lam (cube d L) E with hw
    have hw0 : 0 ≤ w := wp_nonneg hF _ _
    set β : ℝ := K * (M : ℝ) / (k M : ℝ) ^ ((1 : ℝ) / d) *
      Real.exp (K * (L : ℝ) ^ (d - 1)) * w with hβ
    have hβ0 : 0 ≤ β := by positivity
    have hmanyk : ∀ I ⊆ places d L M, I.card = k M →
        (∑ x, if ∀ j ∈ I, A j x then wired d lam (cube d M) x else 0) ≤ β ^ k M := by
      intro I hI hIk
      have h := hmany L M E hL0 hloc I hI (Finset.card_pos.1 (hIk ▸ hk0))
      rw [hIk] at h
      refine le_trans (le_of_eq ?_) h
      rw [wiredPr, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1 h2
      · exact absurd h2 h1
      · rfl
    have hroot : q ^ ((1 : ℝ) / d) * n M ≤ (k M : ℝ) ^ ((1 : ℝ) / d) := by
      have h := Real.rpow_le_rpow (by positivity) hkq (show (0 : ℝ) ≤ 1 / d by positivity)
      rwa [Real.mul_rpow hq0.le hm0.le, one_div, Real.pow_rpow_inv_natCast hn0.le (by omega),
        ← one_div] at h
    have hqroot : Real.exp (-(b * (L : ℝ) ^ d / 8)) ≤ q ^ ((1 : ℝ) / d) := by
      rw [hq, ← Real.exp_mul, Real.exp_le_exp, neg_mul, neg_le_neg_iff, mul_one_div,
        div_le_iff₀ (by positivity)]
      have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ b * (L : ℝ) ^ d / 8 by positivity)
      linarith
    have hMk : (M : ℝ) / (k M : ℝ) ^ ((1 : ℝ) / d)
        ≤ 4 * ((L : ℝ) + 3) * Real.exp (b * (L : ℝ) ^ d / 8) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hk0' _)]
      have h1 : Real.exp (-(b * (L : ℝ) ^ d / 8)) * n M ≤ (k M : ℝ) ^ ((1 : ℝ) / d) :=
        (mul_le_mul_of_nonneg_right hqroot hn0.le).trans hroot
      have h2 := mul_le_mul_of_nonneg_left h1
        (show 0 ≤ 4 * ((L : ℝ) + 3) * Real.exp (b * (L : ℝ) ^ d / 8) by positivity)
      have e : 4 * ((L : ℝ) + 3) * Real.exp (b * (L : ℝ) ^ d / 8) *
          (Real.exp (-(b * (L : ℝ) ^ d / 8)) * n M) = 4 * ((L : ℝ) + 3) * n M := by
        rw [Real.exp_neg]; field_simp
      linarith
    have hmk : (n M : ℝ) ^ d / k M ≤ Real.exp (b * (L : ℝ) ^ d / 4) := by
      rw [div_le_iff₀ hk0']
      have h := mul_le_mul_of_nonneg_left hkq (Real.exp_pos (b * (L : ℝ) ^ d / 4)).le
      rwa [hq, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h
    have hbracket : Real.exp 1 * ((places d L M).card : ℝ) / k M * β ≤ 1 / 2 := by
      rw [hcard, Nat.cast_pow]
      refine le_trans ?_ hbr
      have e : Real.exp 1 * (n M : ℝ) ^ d / k M * β
          = Real.exp 1 * ((n M : ℝ) ^ d / k M) *
            (K * ((M : ℝ) / (k M : ℝ) ^ ((1 : ℝ) / d))) *
            Real.exp (K * (L : ℝ) ^ (d - 1)) * w := by
        rw [hβ]; ring
      rw [e]
      gcongr
      exact htail
    have hZ := many_bound (wired d lam (cube d M)) (hF.nonneg _) (places d L M) A (k M) hk0 β hβ0
      hmanyk hbracket
    have hmean := mean_copies (wired d lam (cube d M)) (hF.nonneg _) (hF.sum_one _) (places d L M)
      A (k M) (wiredPr lam (qbox d M) E) (by
        intro j hj
        have hsub : cube d L ⊆ qbox d M := cube_sub_qbox (by omega)
        have hmono := ((hlim _ _ (show LocalTo (cube d L) Eᶜ from
          fun ω ω' h => not_congr (hloc ω ω' h))).2.2 hup.compl
          (ArwDensity.shift d (-place L M j) (cube d M)) (qbox d M) hsub (qbox_sub L M j hj)).1
        have h1 := wp_compl hF (qbox d M) E
        have h2 := wp_compl hF (ArwDensity.shift d (-place L M j) (cube d M)) E
        have h3 : wiredPr lam (qbox d M) E
            ≤ wiredPr lam (ArwDensity.shift d (-place L M j) (cube d M)) E := by linarith
        rw [hshift] at h3
        refine h3.trans_eq ?_
        rw [wiredPr, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => if_congr ?_ rfl rfl
        simp only [hA, Set.mem_ofPred_eq, sub_neg_eq_add])
    rw [hcard, Nat.cast_pow] at hmean
    have h5 := hmean.trans (add_le_add hkm (mul_le_mul_of_nonneg_left hZ hm0.le))
    refine le_of_mul_le_mul_left (h5.trans_eq ?_) hm0
    field_simp
  have hnt : Tendsto n atTop atTop := Nat.tendsto_div_const_atTop (by omega)
  have hmt : Tendsto (fun M => (n M : ℝ) ^ d) atTop atTop :=
    (tendsto_pow_atTop (by omega : d ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp hnt)
  have hkt : Tendsto k atTop atTop := tendsto_nat_ceil_atTop.comp (hmt.const_mul_atTop hq0)
  have hr : Tendsto (fun M => q + 1 / (n M : ℝ) ^ d + (1 / 2) ^ k M) atTop (𝓝 (q + 0 + 0)) := by
    refine (Tendsto.const_add q ?_).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hkt)
    simp only [one_div]
    exact hmt.inv_tendsto_atTop
  rw [add_zero, add_zero] at hr
  exact le_of_tendsto_of_tendsto ((hlim _ _ hloc).1.comp qbox_tendsto) hr hbound

end ArwIncompressibility
