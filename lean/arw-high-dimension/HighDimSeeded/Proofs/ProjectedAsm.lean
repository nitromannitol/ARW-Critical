/-
The projected equation (l.158-171): the Laplace transform of the size of the branching tree of
states, near the critical point, is a multiple of the eigenvector, and the multiple solves a
quadratic equation up to small errors.
-/
import HighDimSeeded.Proofs.PerronZero
import HighDimSeeded.Proofs.GWFix

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal Matrix

namespace ArwHighDim.Seeded

namespace ProjAsm

open GWTree

theorem tendsto_tauOf : Tendsto tauOf atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ => (1 / 2 : ℝ) * (1 / (d : ℝ))) atTop (𝓝 ((1 / 2) * 0)) :=
    tendsto_one_div_atTop_nhds_zero_nat.const_mul _
  rw [mul_zero] at h
  refine h.congr fun d => ?_
  rw [tauOf]
  ring

/-- Evaluation of a polynomial is continuous along sequences. -/
theorem tendsto_ev (P : MvPolynomial (Fin 3) ℝ) {r τ : ℕ → ℝ} {a b p : ℝ}
    (hr : Tendsto r atTop (𝓝 a)) (hτ : Tendsto τ atTop (𝓝 b)) :
    Tendsto (fun d => ev P (r d) p (τ d)) atTop (𝓝 (ev P a p b)) := by
  refine (MvPolynomial.continuous_eval P).continuousAt.tendsto.comp (tendsto_pi_nhds.2 fun i => ?_)
  fin_cases i
  · exact hr
  · exact tendsto_const_nhds
  · exact hτ

/-- The quadratic term. -/
noncomputable def quad {S : Type} [Fintype S] (off : S → Option S × Option S → ℝ) (ℓ x : S → ℝ) :
    ℝ :=
  ∑ t, ℓ t * ∑ c : Option S × Option S, off t c * (c.1.elim 0 x * c.2.elim 0 x)

/-- The mean offspring matrix of the weights `off`. -/
def IsMean {S : Type} [Fintype S] [DecidableEq S] (off : S → Option S × Option S → ℝ)
    (A : Matrix S S ℝ) : Prop :=
  ∀ t t', A t t' = ∑ c, off t c * ((if c.1 = some t' then 1 else 0) +
    (if c.2 = some t' then 1 else 0))

theorem mulVec_of_mean {S : Type} [Fintype S] [DecidableEq S]
    {off : S → Option S × Option S → ℝ} {A : Matrix S S ℝ} (hA : IsMean off A) (x : S → ℝ) (t : S) :
    A.mulVec x t = ∑ c : Option S × Option S, off t c * (c.1.elim 0 x + c.2.elim 0 x) := by
  have key : ∀ o : Option S, ∑ t', (if o = some t' then (1 : ℝ) else 0) * x t' = o.elim 0 x := by
    rintro (_ | s)
    · simp
    · simp
  simp only [Matrix.mulVec, dotProduct, hA t, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, key]

theorem one_sub_gwG {S : Type} [Fintype S] [DecidableEq S]
    {off : S → Option S × Option S → ℝ} (hoff : IsOff off) {A : Matrix S S ℝ} (hA : IsMean off A)
    (x : S → ℝ) (t : S) :
    1 - gwG off x t =
      A.mulVec x t - ∑ c : Option S × Option S, off t c * (c.1.elim 0 x * c.2.elim 0 x) := by
  rw [mulVec_of_mean hA, ← Finset.sum_sub_distrib]
  conv_lhs => rw [← hoff.2 t]
  unfold gwG
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem tendsto_elim {S : Type} {x : ℕ → S → ℝ} {y : S → ℝ}
    (h : ∀ t, Tendsto (fun d => x d t) atTop (𝓝 (y t))) (o : Option S) :
    Tendsto (fun d => o.elim 0 (x d)) atTop (𝓝 (o.elim 0 y)) := by
  cases o with
  | none => exact tendsto_const_nhds
  | some s => exact h s

theorem tendsto_gwG {S : Type} [Fintype S] [DecidableEq S]
    {off : ℕ → S → Option S × Option S → ℝ} {off₀ : S → Option S × Option S → ℝ}
    (hoff : ∀ t c, Tendsto (fun d => off d t c) atTop (𝓝 (off₀ t c))) {x : ℕ → S → ℝ} {y : S → ℝ}
    (h : ∀ t, Tendsto (fun d => x d t) atTop (𝓝 (y t))) (t : S) :
    Tendsto (fun d => gwG (off d) (x d) t) atTop (𝓝 (gwG off₀ y t)) := by
  unfold gwG
  refine tendsto_finsetSum _ fun c _ => (hoff t c).mul ?_
  exact ((tendsto_elim h c.1).const_sub 1).mul ((tendsto_elim h c.2).const_sub 1)

theorem tendsto_quad {S : Type} [Fintype S] [DecidableEq S]
    {off : ℕ → S → Option S × Option S → ℝ} {off₀ : S → Option S × Option S → ℝ}
    (hoff : ∀ t c, Tendsto (fun d => off d t c) atTop (𝓝 (off₀ t c)))
    {ℓ x : ℕ → S → ℝ} {m y : S → ℝ} (hℓ : ∀ t, Tendsto (fun d => ℓ d t) atTop (𝓝 (m t)))
    (h : ∀ t, Tendsto (fun d => x d t) atTop (𝓝 (y t))) :
    Tendsto (fun d => quad (off d) (ℓ d) (x d)) atTop (𝓝 (quad off₀ m y)) := by
  unfold quad
  refine tendsto_finsetSum _ fun t _ => (hℓ t).mul (tendsto_finsetSum _ fun c _ => ?_)
  exact (hoff t c).mul ((tendsto_elim h c.1).mul (tendsto_elim h c.2))

/-- At most the survival of a critical tree can remain: `q → 0`. -/
theorem tendsto_zero_of_fix {S : Type} [Fintype S] [DecidableEq S]
    {off : ℕ → S → Option S × Option S → ℝ} {off₀ : S → Option S × Option S → ℝ}
    (hoff : ∀ t c, Tendsto (fun d => off d t c) atTop (𝓝 (off₀ t c)))
    (hdies : ∀ f : S → ℝ, (∀ t, 0 ≤ f t ∧ f t ≤ 1) → (∀ t, f t = 1 - gwG off₀ f t) → ∀ t, f t = 0)
    {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 0)) {q : ℕ → S → ℝ}
    (hq : ∀ᶠ d in atTop, ∀ t, 0 ≤ q d t ∧ q d t ≤ 1 ∧
      q d t = 1 - Real.exp (-z d) * gwG (off d) (q d) t) :
    Tendsto q atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hmem : ∀ᶠ n in atTop, q (ns n) ∈ Set.pi Set.univ fun _ : S => Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hns.eventually hq] with n hn t _
    exact ⟨(hn t).1, (hn t).2.1⟩
  obtain ⟨f, hf, φ, hφ, hlim⟩ := (isCompact_univ_pi fun _ : S => isCompact_Icc).tendsto_subseq'
    hmem.frequently
  have hsub : Tendsto (fun n => ns (φ n)) atTop atTop := hns.comp hφ.tendsto_atTop
  have hlim' : ∀ t, Tendsto (fun n => q (ns (φ n)) t) atTop (𝓝 (f t)) :=
    tendsto_pi_nhds.1 hlim
  have hfix : ∀ t, f t = 1 - gwG off₀ f t := by
    intro t
    have h1 : Tendsto (fun n => 1 - Real.exp (-z (ns (φ n))) *
        gwG (off (ns (φ n))) (q (ns (φ n))) t) atTop (𝓝 (1 - Real.exp (-0) * gwG off₀ f t)) := by
      refine (Tendsto.mul ?_ ?_).const_sub 1
      · exact (Real.continuous_exp.tendsto _).comp (hz.comp hsub).neg
      · exact tendsto_gwG (off := fun n => off (ns (φ n))) (x := fun n => q (ns (φ n)))
          (fun s c => (hoff s c).comp hsub) hlim' t
    rw [neg_zero, Real.exp_zero, one_mul] at h1
    refine tendsto_nhds_unique (hlim' t) (h1.congr' ?_)
    filter_upwards [hsub.eventually hq] with n hn
    exact (hn t).2.2.symm
  have h0 : f = 0 := funext (hdies f (fun t => hf t (Set.mem_univ t)) hfix)
  exact ⟨φ, h0 ▸ hlim⟩

end ProjAsm

open GWTree ProjAsm

theorem ProjectedAsmStmt_holds : ProjectedAsmStmt := by
  intro hpz hfix hmax hleft hdies hquad hrank htree hperron lam hlam h h4 r γ V z hr hz hz0 hPD
    hVW q
  have h1h : 1 ≤ h := by omega
  set s : ℝ := sOf lam with hs
  have hs0 : 0 < s := by
    rw [hs, sOf]
    exact div_pos hlam (by linarith)
  have hs1 : s < 1 := by
    rw [hs, sOf, div_lt_one (by linarith)]
    linarith
  have hsu : uOf lam + s = 1 := by
    rw [hs, uOf]
    ring
  set off : ℕ → State h → Option (State h) × Option (State h) → ℝ :=
    fun d => offAt lam h (r d) 1 (tauOf d) with hoffd
  set off₀ : State h → Option (State h) × Option (State h) → ℝ := offAt lam h s 1 0 with hoff₀
  set A : ℕ → Matrix (State h) (State h) ℝ := fun d => matAt lam h (r d) 1 (tauOf d) with hAd
  set A₀ : Matrix (State h) (State h) ℝ := matAt lam h s 1 0 with hA₀
  set w : State h → ℝ := stateWidth with hw
  set ν : State h → ℝ := initAt lam h false s 1 0 with hν
  have hτ := tendsto_tauOf
  have hofflim : ∀ t c, Tendsto (fun d => off d t c) atTop (𝓝 (off₀ t c)) := fun t c =>
    tendsto_ev _ hr hτ
  have hAlim : Tendsto A atTop (𝓝 A₀) :=
    tendsto_pi_nhds.2 fun t => tendsto_pi_nhds.2 fun t' => tendsto_ev _ hr hτ
  have hw0 : ∀ t, 0 ≤ w t := by
    rw [hw]
    exact stateWidth_nonneg
  have hev : ∀ᶠ d in atTop, 2 ^ (h + 1) ≤ d ∧ r d ∈ Set.Icc (0 : ℝ) 1 := by
    refine (eventually_ge_atTop _).and ?_
    filter_upwards [hr.eventually (Ioo_mem_nhds hs0 hs1)] with d hd
    exact ⟨hd.1.le, hd.2.le⟩
  have hST : ∀ᶠ d in atTop, IsOff (off d) ∧ IsMean (off d) (A d) := by
    filter_upwards [hev] with d hd
    have := htree lam hlam h h1h d hd.1 (r d) hd.2 1 ⟨zero_le_one, le_rfl⟩ false
    exact ⟨this.1, this.2.1⟩
  have hoff0 : IsOff off₀ := by
    refine ⟨fun t c => ge_of_tendsto (hofflim t c) (hST.mono fun d hd => hd.1.1 t c), fun t => ?_⟩
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun c _ => hofflim t c) ?_
    exact tendsto_const_nhds.congr' (hST.mono fun d hd => (hd.1.2 t).symm)
  obtain ⟨hpow, hAw, hνw, -, -⟩ := hrank lam hlam h h1h s 1
  rw [one_mul, hsu] at hAw hνw
  rw [one_smul] at hAw
  rw [one_pow] at hνw
  -- the fixed point equation
  have hqfix : ∀ᶠ d in atTop, ∀ t, 0 ≤ q d t ∧ q d t ≤ 1 ∧
      q d t = 1 - Real.exp (-z d) * gwG (off d) (q d) t := by
    filter_upwards [hST] with d hd
    exact hfix _ (off d) hd.1 (z d) (hz0 d)
  have hq0 : Tendsto q atTop (𝓝 0) :=
    tendsto_zero_of_fix hofflim (hdies lam hlam h h4) hz hqfix
  have hqt : ∀ t, Tendsto (fun d => q d t) atTop (𝓝 0) := tendsto_pi_nhds.1 hq0
  refine ⟨hqt, ?_⟩
  -- the eigenvalue tends to one
  have hγ : Tendsto γ atTop (𝓝 1) := by
    obtain ⟨ρ, d₀, hρ, γ', V', -, huniq, hlim⟩ := hperron lam hlam h h4
    refine (hlim r hr).1.congr' ?_
    have hclose : ∀ᶠ d in atTop, |r d - sOf lam| ≤ ρ := by
      filter_upwards [hr.eventually (Metric.closedBall_mem_nhds _ hρ)] with d hd
      rw [Real.dist_eq] at hd
      exact hd
    filter_upwards [hPD, hclose, eventually_ge_atTop d₀] with d h1 h2 h3
    exact (huniq d h3 (r d) h2 (γ d) (V d) h1).symm
  have hVlim : Tendsto V atTop (𝓝 w) := tendsto_pi_nhds.2 hVW
  obtain ⟨ℓ, C, hℓlim, hℓ⟩ := hleft (State h) h (by omega) A₀ w ν hpow hAw hνw A γ V hAlim hγ
    hVlim (hPD.mono fun d hd => hd.2.1)
  have hℓt : ∀ t, Tendsto (fun d => ℓ d t) atTop (𝓝 (ν t)) := tendsto_pi_nhds.1 hℓlim
  have hA0 : ∀ᶠ d in atTop, ∀ t t', 0 ≤ A d t t' := by
    filter_upwards [hev] with d hd
    exact (hpz lam hlam h h4).1 d hd.1 (r d) hd.2
  have hℓ0 : ∀ᶠ d in atTop, ∀ t, 0 ≤ ℓ d t := by
    filter_upwards [hℓ, hA0] with d h1 h2
    exact h1.2.2.2 h2 hw0
  -- `ν` is a probability vector
  have hν0 : ∀ t, 0 ≤ ν t := fun t => ge_of_tendsto (hℓt t) (hℓ0.mono fun d hd => hd t)
  have hν1 : ∑ t, ν t = 1 := by
    have hmass : ∀ᶠ d in atTop,
        ∑ t : State h, ENNReal.ofReal (initAt lam h false s 1 (tauOf d) t) = 1 := by
      filter_upwards [eventually_ge_atTop (2 ^ (h + 1))] with d hdd
      obtain ⟨hIs, -, hlaw⟩ := htree lam hlam h h1h d hdd s ⟨hs0.le, hs1.le⟩ 1
        ⟨zero_le_one, le_rfl⟩ false
      have : ∀ t, IsProbabilityMeasure (offOne (offAt lam h s 1 (tauOf d)) t) :=
        isProb_offOne hIs
      have : IsProbabilityMeasure (gwLaw (offAt lam h s 1 (tauOf d))) := by
        have e : gwLaw (offAt lam h s 1 (tauOf d)) =
            Measure.infinitePi fun _ : ℕ => Measure.pi (offOne (offAt lam h s 1 (tauOf d))) := rfl
        rw [e]
        infer_instance
      have hm : ∀ t : State h, Measurable fun (ξ : ℕ → State h → Off (State h)) (k : ℕ) =>
          gwType t ξ k := fun t =>
        Measurable.of_eval fun k => measurable_gwType_comp t k id
      have huniv : ∀ t : State h,
          (gwLaw (offAt lam h s 1 (tauOf d))).map (fun ξ k => gwType t ξ k) Set.univ = 1 := by
        intro t
        rw [Measure.map_apply (hm t) MeasurableSet.univ, Set.preimage_univ, measure_univ]
      have htot := congrArg (fun μ : Measure (ℕ → Option (State h)) => μ Set.univ) hlaw
      simp only [Measure.finsetSum_apply, Measure.smul_apply, huniv, smul_eq_mul, mul_one] at htot
      rw [← htot]
      have : IsProbabilityMeasure (marksLaw d lam s 1) := by
        unfold marksLaw
        infer_instance
      by_cases haem : AEMeasurable (fun ω k => vstate false h ω k) (marksLaw d lam s 1)
      · rw [Measure.map_apply_of_aemeasurable haem MeasurableSet.univ, Set.preimage_univ]
        exact measure_univ
      · rw [Measure.map_of_not_aemeasurable_of_ne_zero haem (IsProbabilityMeasure.ne_zero _)]
        exact Measure.dirac_apply_of_mem (Set.mem_univ _)
    have hlim : Tendsto (fun d => ∑ t : State h,
        ENNReal.ofReal (initAt lam h false s 1 (tauOf d) t)) atTop
        (𝓝 (∑ t, ENNReal.ofReal (ν t))) :=
      tendsto_finsetSum _ fun t _ =>
        ENNReal.tendsto_ofReal (tendsto_ev _ tendsto_const_nhds hτ)
    have h1 : ∑ t, ENNReal.ofReal (ν t) = 1 :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hmass.mono fun d hd => hd.symm))
    rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => hν0 t, ENNReal.ofReal_eq_one] at h1
    exact h1
  -- the coordinate along the eigenvector
  set v : ℕ → ℝ := fun d => ℓ d ⬝ᵥ q d with hv
  have hv0 : ∀ᶠ d in atTop, 0 ≤ v d := by
    filter_upwards [hℓ0, hqfix] with d h1 h2
    exact Finset.sum_nonneg fun t _ => mul_nonneg (h1 t) (h2 t).1
  have hvlim : Tendsto v atTop (𝓝 0) := by
    have : Tendsto v atTop (𝓝 (∑ t, ν t * 0)) :=
      tendsto_finsetSum _ fun t _ => (hℓt t).mul (hqt t)
    simpa using this
  set G : ℕ → State h → ℝ := fun d t => gwG (off d) (q d) t with hG
  have hGlim : Tendsto (fun d => ℓ d ⬝ᵥ G d) atTop (𝓝 1) := by
    have h1 : ∀ t, Tendsto (fun d => G d t) atTop (𝓝 1) := by
      intro t
      have := tendsto_gwG hofflim (x := q) (y := 0) hqt t
      have e : gwG off₀ (0 : State h → ℝ) t = 1 := by
        unfold gwG
        refine (Finset.sum_congr rfl fun c _ => ?_).trans (hoff0.2 t)
        have : ∀ o : Option (State h), o.elim 0 (0 : State h → ℝ) = 0 := by
          rintro (_ | _) <;> rfl
        simp [this]
      rwa [e] at this
    have h2 : Tendsto (fun d => ℓ d ⬝ᵥ G d) atTop (𝓝 (∑ t, ν t * 1)) :=
      tendsto_finsetSum _ fun t _ => (hℓt t).mul (h1 t)
    simpa only [mul_one, hν1] using h2
  set ε : ℕ → ℝ := fun d => 1 - Real.exp (-z d) with hε
  -- the projected equation
  have hrel : ∀ᶠ d in atTop, ∀ t,
      q d t - (A d).mulVec (q d) t = ε d * G d t -
        ∑ c : Option (State h) × Option (State h), off d t c *
          (c.1.elim 0 (q d) * c.2.elim 0 (q d)) := by
    filter_upwards [hqfix, hST] with d h1 h2 t
    have h3 := one_sub_gwG h2.1 h2.2 (q d) t
    have h4' := (h1 t).2.2
    simp only [hε, hG]
    linear_combination h4' + h3
  have hstar : ∀ᶠ d in atTop, quad (off d) (ℓ d) (q d) - (γ d - 1) * v d = ε d * (ℓ d ⬝ᵥ G d) := by
    filter_upwards [hrel, hℓ] with d h1 h2
    have hA' : ℓ d ⬝ᵥ (A d).mulVec (q d) = γ d * v d := by
      rw [Matrix.dotProduct_mulVec, h2.1, smul_dotProduct, smul_eq_mul]
    have h3 : ∑ t, ℓ d t * (q d t - (A d).mulVec (q d) t) = v d - γ d * v d := by
      rw [← hA']
      simp only [mul_sub, Finset.sum_sub_distrib, hv, dotProduct]
    have h4' : ∑ t, ℓ d t * (q d t - (A d).mulVec (q d) t) =
        ε d * (ℓ d ⬝ᵥ G d) - quad (off d) (ℓ d) (q d) := by
      simp only [h1, mul_sub, Finset.sum_sub_distrib, quad, dotProduct, Finset.mul_sum (s := Finset.univ) (a := ε d)]
      congr 1
      exact Finset.sum_congr rfl fun t _ => by ring
    linear_combination h4' - h3
  have hεz : ∀ᶠ d in atTop, |ε d - z d| ≤ z d ^ 2 ∧ z d / 2 ≤ ε d := by
    filter_upwards [hz.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with d hd
    have hd' : z d < 1 / 2 := hd
    have hz1 : |-z d| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (hz0 d)]
      linarith
    have h1 := Real.abs_exp_sub_one_sub_id_le hz1
    have h2 : |ε d - z d| ≤ z d ^ 2 := by
      have e : ε d - z d = -(Real.exp (-z d) - 1 - -z d) := by
        simp only [hε]
        ring
      rw [e, abs_neg]
      simpa using h1
    refine ⟨h2, ?_⟩
    have h3 := (abs_le.1 h2).1
    nlinarith [hz0 d]
  -- `z` is small compared with `v`
  set κ : ℕ → ℝ := fun d => 4 * (‖q d‖ * γ d + |γ d - 1|) with hκ
  have hnq : Tendsto (fun d => ‖q d‖) atTop (𝓝 0) := by simpa using hq0.norm
  have hκlim : Tendsto κ atTop (𝓝 0) := by
    have h1 : Tendsto (fun d => |γ d - 1|) atTop (𝓝 0) := by
      simpa using (hγ.sub_const 1).abs
    simpa using ((hnq.mul hγ).add h1).const_mul 4
  have hzv : ∀ᶠ d in atTop, z d ≤ κ d * v d := by
    filter_upwards [hstar, hεz, hℓ0, hqfix, hℓ, hv0, hPD, hST,
      hGlim.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))]
      with d h1 h2 h3 h4' h5 h6 h7 h8 h9
    have h9' : 1 / 2 < ℓ d ⬝ᵥ G d := h9
    have hquadle : quad (off d) (ℓ d) (q d) ≤ ‖q d‖ * (γ d * v d) := by
      have hA' : ℓ d ⬝ᵥ (A d).mulVec (q d) = γ d * v d := by
        rw [Matrix.dotProduct_mulVec, h5.1, smul_dotProduct, smul_eq_mul]
      rw [← hA', dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (h3 t)
      rw [mulVec_of_mean h8.2, Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [mul_left_comm ‖q d‖]
      refine mul_le_mul_of_nonneg_left ?_ (h8.1.1 t c)
      have hb : ∀ o : Option (State h), 0 ≤ o.elim 0 (q d) ∧ o.elim 0 (q d) ≤ ‖q d‖ := by
        rintro (_ | u)
        · exact ⟨le_rfl, norm_nonneg _⟩
        · exact ⟨(h4' u).1, (Real.le_norm_self _).trans (norm_le_pi_norm (q d) u)⟩
      have := mul_le_mul_of_nonneg_right (hb c.1).2 (hb c.2).1
      have := mul_nonneg (norm_nonneg (q d)) (hb c.1).1
      linarith
    have hlhs : ε d * (ℓ d ⬝ᵥ G d) ≤ (‖q d‖ * γ d + |γ d - 1|) * v d := by
      rw [← h1, add_mul, mul_assoc, sub_eq_add_neg]
      refine add_le_add hquadle ?_
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_le_abs _) h6
    have hε0 : 0 ≤ ε d := le_trans (by linarith [hz0 d]) h2.2
    have hlow : z d / 4 ≤ ε d * (ℓ d ⬝ᵥ G d) := by
      have := mul_le_mul_of_nonneg_left h9'.le hε0
      linarith [h2.2]
    simp only [hκ]
    linarith [hlow.trans hlhs]
  -- the distance to the eigendirection is small compared with `v`
  have herr : ∀ η > 0, ∀ᶠ d in atTop, ∀ t, |q d t - v d * V d t| ≤ η * v d := by
    intro η hη
    set C' := max C 0 with hC'
    set M := ‖w‖ + 1 with hM
    have hC'0 : 0 ≤ C' := le_max_right _ _
    have hM0 : 0 ≤ M := by positivity
    set δ : ℕ → ℝ := fun d => |γ d - 1| + ‖q d‖ with hδ
    have hδlim : Tendsto δ atTop (𝓝 0) := by
      have h1 : Tendsto (fun d => |γ d - 1|) atTop (𝓝 0) := by
        simpa using (hγ.sub_const 1).abs
      simpa using h1.add hnq
    have hsmall1 : ∀ᶠ d in atTop, C' * δ d < 1 / 2 := by
      have : Tendsto (fun d => C' * δ d) atTop (𝓝 0) := by simpa using hδlim.const_mul C'
      exact this.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hsmall2 : ∀ᶠ d in atTop, 2 * C' * (κ d + δ d * M) < η := by
      have : Tendsto (fun d => 2 * C' * (κ d + δ d * M)) atTop (𝓝 0) := by
        simpa using (hκlim.add (hδlim.mul_const M)).const_mul (2 * C')
      exact this.eventually (Iio_mem_nhds hη)
    have hVM : ∀ᶠ d in atTop, ‖V d‖ ≤ M :=
      (hVlim.norm.eventually (Iio_mem_nhds (show ‖w‖ < ‖w‖ + 1 by linarith))).mono
        fun d hd => le_of_lt hd
    filter_upwards [hsmall1, hsmall2, hVM, hzv, hεz, hrel, hℓ, hv0, hqfix, hST, hPD]
      with d h1 h2 h3 h4' h5 h6 h7 h8 h9 h10 h11 t
    set x : State h → ℝ := q d - v d • V d with hx
    have hℓx : ℓ d ⬝ᵥ x = 0 := by
      rw [hx, dotProduct_sub, dotProduct_smul, h7.2.1, smul_eq_mul, mul_one]
      exact sub_self _
    have hb := h7.2.2.1 x hℓx
    have heq : ∀ u, (γ d • x - (A d).mulVec x) u =
        (γ d - 1) * q d u + ε d * G d u -
          ∑ c : Option (State h) × Option (State h), off d u c *
            (c.1.elim 0 (q d) * c.2.elim 0 (q d)) := by
      intro u
      have hAV : (A d).mulVec (V d) u = γ d * V d u := by
        rw [h11.2.1]
        rfl
      have hAx : (A d).mulVec x u = (A d).mulVec (q d) u - v d * (γ d * V d u) := by
        rw [hx, Matrix.mulVec_sub, Matrix.mulVec_smul]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hAV]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hAx]
      simp only [hx, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination h6 u
    have hε0 : 0 ≤ ε d := le_trans (by linarith [hz0 d]) h5.2
    have hεle : ε d ≤ z d := by
      have := Real.add_one_le_exp (-z d)
      simp only [hε]
      linarith
    have hqn : ∀ u, |q d u| ≤ ‖q d‖ := fun u => by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm (q d) u
    have hnorm : ‖γ d • x - (A d).mulVec x‖ ≤ δ d * ‖q d‖ + z d := by
      have hnn : 0 ≤ δ d * ‖q d‖ + z d :=
        add_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) (norm_nonneg _))
          (hz0 d)
      refine (pi_norm_le_iff_of_nonneg hnn).2 fun u => ?_
      rw [Real.norm_eq_abs, heq u]
      have hb1 : ∀ o : Option (State h), 0 ≤ o.elim 0 (q d) ∧ o.elim 0 (q d) ≤ ‖q d‖ := by
        rintro (_ | a)
        · exact ⟨le_rfl, norm_nonneg _⟩
        · exact ⟨(h9 a).1, (le_abs_self _).trans (hqn a)⟩
      have hB0 : 0 ≤ ∑ c : Option (State h) × Option (State h), off d u c *
          (c.1.elim 0 (q d) * c.2.elim 0 (q d)) :=
        Finset.sum_nonneg fun c _ => mul_nonneg (h10.1.1 u c) (mul_nonneg (hb1 c.1).1 (hb1 c.2).1)
      have hB1 : ∑ c : Option (State h) × Option (State h), off d u c *
          (c.1.elim 0 (q d) * c.2.elim 0 (q d)) ≤ ‖q d‖ * ‖q d‖ := by
        calc _ ≤ ∑ c : Option (State h) × Option (State h), off d u c * (‖q d‖ * ‖q d‖) :=
              Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
                (mul_le_mul (hb1 c.1).2 (hb1 c.2).2 (hb1 c.2).1 (norm_nonneg _)) (h10.1.1 u c)
          _ = _ := by rw [← Finset.sum_mul, h10.1.2 u, one_mul]
      have hG01 : 0 ≤ G d u ∧ G d u ≤ 1 := by
        have h01 : ∀ o : Option (State h), 0 ≤ 1 - o.elim 0 (q d) ∧ 1 - o.elim 0 (q d) ≤ 1 := by
          rintro (_ | a)
          · simp
          · exact ⟨sub_nonneg.2 (h9 a).2.1, sub_le_self _ (h9 a).1⟩
        refine ⟨Finset.sum_nonneg fun c _ => mul_nonneg (h10.1.1 u c)
          (mul_nonneg (h01 c.1).1 (h01 c.2).1), ?_⟩
        calc _ ≤ ∑ c : Option (State h) × Option (State h), off d u c * 1 :=
              Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
                ((mul_le_of_le_one_left (h01 c.2).1 (h01 c.1).2).trans (h01 c.2).2) (h10.1.1 u c)
          _ = 1 := by simp only [mul_one, h10.1.2 u]
      have hlin : |(γ d - 1) * q d u| ≤ |γ d - 1| * ‖q d‖ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hqn u) (abs_nonneg _)
      have hεG : 0 ≤ ε d * G d u ∧ ε d * G d u ≤ z d :=
        ⟨mul_nonneg hε0 hG01.1, (mul_le_of_le_one_right hε0 hG01.2).trans hεle⟩
      have hsplit : δ d * ‖q d‖ = |γ d - 1| * ‖q d‖ + ‖q d‖ * ‖q d‖ := by
        simp only [hδ]
        ring
      have := abs_le.1 hlin
      rw [abs_le]
      constructor <;> linarith [this.1, this.2, hεG.1, hεG.2]
    have hqle : ‖q d‖ ≤ ‖x‖ + v d * M := by
      have e : q d = x + v d • V d := by
        rw [hx]
        abel
      calc ‖q d‖ = ‖x + v d • V d‖ := congrArg _ e
        _ ≤ ‖x‖ + ‖v d • V d‖ := norm_add_le _ _
        _ ≤ ‖x‖ + v d * M := by
          rw [norm_smul, Real.norm_of_nonneg h8]
          have := mul_le_mul_of_nonneg_left h3 h8
          linarith
    have hδ0 : 0 ≤ δ d := add_nonneg (abs_nonneg _) (norm_nonneg _)
    have hx1 : ‖x‖ ≤ C' * (δ d * (‖x‖ + v d * M) + κ d * v d) := by
      refine hb.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hnorm.trans ?_) hC'0))
      exact add_le_add (mul_le_mul_of_nonneg_left hqle hδ0) h4'
    have hx2 : ‖x‖ ≤ 2 * C' * (κ d + δ d * M) * v d := by
      have h12 := mul_le_mul_of_nonneg_right h1.le (norm_nonneg x)
      nlinarith [hx1, h12]
    have hx3 : ‖x‖ ≤ η * v d := hx2.trans (mul_le_mul_of_nonneg_right h2.le h8)
    have := (norm_le_pi_norm x t).trans hx3
    simpa only [hx, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] using this
  refine ⟨v, hv0, hvlim, fun η hη => ?_, fun η hη => ?_, ?_⟩
  · filter_upwards [herr η hη] with d hd t
    exact (hd t).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (hz0 d)))
  · -- the quadratic equation
    set P : ℕ → State h → ℝ := fun d t => if v d = 0 then w t else q d t / v d with hP
    have hPlim : ∀ t, Tendsto (fun d => P d t) atTop (𝓝 (w t)) := by
      intro t
      rw [Metric.tendsto_nhds]
      intro e he
      filter_upwards [herr (e / 2) (by linarith), hv0,
        (Metric.tendsto_nhds.1 (hVW t)) (e / 2) (by linarith)] with d h1 h2 h3
      by_cases h0 : v d = 0
      · simp [hP, h0, he]
      have hvpos : 0 < v d := lt_of_le_of_ne h2 (Ne.symm h0)
      have h4' : dist (q d t / v d) (V d t) ≤ e / 2 := by
        rw [Real.dist_eq]
        have e1 : q d t / v d - V d t = (q d t - v d * V d t) / v d := by
          field_simp
        rw [e1, abs_div, abs_of_pos hvpos, div_le_iff₀ hvpos]
        exact h1 t
      simp only [hP, ite_eq_right h0]
      exact lt_of_le_of_lt (dist_triangle _ (V d t) _) (by
        have : dist (V d t) (w t) < e / 2 := h3
        linarith)
    have hqP : ∀ᶠ d in atTop, ∀ t, q d t = v d * P d t := by
      filter_upwards [herr 1 one_pos] with d hd t
      by_cases h0 : v d = 0
      · have := hd t
        rw [h0, zero_mul, sub_zero, mul_zero, abs_nonpos_iff] at this
        rw [this, h0, zero_mul]
      · simp only [hP, ite_eq_right h0]
        field_simp
    have hQlim : Tendsto (fun d => quad (off d) (ℓ d) (P d)) atTop (𝓝 (s * uOf lam)) := by
      have := tendsto_quad hofflim hℓt hPlim
      have e : quad off₀ ν w = s * uOf lam := hquad lam hlam h h4
      rwa [e] at this
    have hQsc : ∀ᶠ d in atTop, quad (off d) (ℓ d) (q d) = v d ^ 2 * quad (off d) (ℓ d) (P d) := by
      filter_upwards [hqP] with d hd
      have hsc : ∀ o : Option (State h), o.elim 0 (q d) = v d * o.elim 0 (P d) := by
        rintro (_ | a)
        · simp
        · exact hd a
      unfold quad
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_left_comm, Finset.mul_sum (s := Finset.univ) (a := v d ^ 2)]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hsc c.1, hsc c.2]
      ring
    filter_upwards [hstar, hQsc, hεz,
      (Metric.tendsto_nhds.1 hQlim) η hη,
      (Metric.tendsto_nhds.1 hGlim) (η / 2) (by linarith),
      hz.eventually (Iio_mem_nhds (show (0 : ℝ) < η / 2 by linarith))] with d h1 h2 h3 h4' h5 h6
    set Q := quad (off d) (ℓ d) (P d) with hQ
    set L := ℓ d ⬝ᵥ G d with hL
    rw [Real.dist_eq] at h4' h5
    have h6' : z d < η / 2 := h6
    have e1 : sOf lam * uOf lam * v d ^ 2 - z d - (γ d - 1) * v d =
        v d ^ 2 * (s * uOf lam - Q) + (ε d * L - z d) := by
      rw [← hs]
      linear_combination h1 - h2
    have e2 : |ε d * L - z d| ≤ η * z d := by
      have e3 : ε d * L - z d = ε d * (L - 1) + (ε d - z d) := by ring
      have hε0 : 0 ≤ ε d := le_trans (by linarith [hz0 d]) h3.2
      have hεle : ε d ≤ z d := by
        have := Real.add_one_le_exp (-z d)
        simp only [hε]
        linarith
      have h7 : |ε d * (L - 1)| ≤ z d * (η / 2) := by
        rw [abs_mul, abs_of_nonneg hε0]
        exact mul_le_mul hεle h5.le (abs_nonneg _) (hz0 d)
      have h8 : |ε d - z d| ≤ z d * (η / 2) := by
        refine h3.1.trans ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left h6'.le (hz0 d)
      rw [e3]
      exact (abs_add_le _ _).trans (by linarith)
    have e4 : |v d ^ 2 * (s * uOf lam - Q)| ≤ η * v d ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm η, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left h4'.le (sq_nonneg _)
    rw [e1]
    exact (abs_add_le _ _).trans (by rw [mul_add]; linarith)
  · -- positivity at `z = 0`
    filter_upwards [hℓ, hPD, hST, hqfix, hℓ0, hA0] with d h1 h2 h3 h4' h5 h6 hzd hγd
    obtain ⟨hγ0, hAV, hVW2, -⟩ := h2
    have hV0 : ∀ t, 0 ≤ V d t := fun t => le_trans (by have := hw0 t; rw [hw] at this; linarith)
      (hVW2 t).1
    set M := ‖V d‖ + 1 with hM
    have hM1 : 1 ≤ M := by
      have := norm_nonneg (V d)
      linarith
    have hVM : ∀ t, V d t ≤ M := fun t =>
      ((Real.le_norm_self _).trans (norm_le_pi_norm (V d) t)).trans (by linarith)
    set a := (γ d - 1) / (γ d * M) with ha
    have hγM : 0 < γ d * M := mul_pos hγ0 (by linarith)
    have ha0 : 0 < a := div_pos (by linarith) hγM
    have haM : a * M ≤ 1 := by
      have e : a * M = (γ d - 1) / γ d := by
        rw [ha]
        field_simp
      rw [e, div_le_one hγ0]
      linarith
    have haeq : a * (M * γ d) = γ d - 1 := by
      rw [ha]
      field_simp
    have hf01 : ∀ t, 0 ≤ (a • V d) t ∧ (a • V d) t ≤ 1 := fun t =>
      ⟨mul_nonneg ha0.le (hV0 t), (mul_le_mul_of_nonneg_left (hVM t) ha0.le).trans haM⟩
    have hsubsol : ∀ t, (a • V d) t ≤ 1 - gwG (off d) (a • V d) t := by
      intro t
      rw [one_sub_gwG h3.1 h3.2, Matrix.mulVec_smul, hAV]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hel : ∀ o : Option (State h), o.elim 0 (a • V d) = a * o.elim 0 (V d) := by
        rintro (_ | b)
        · simp
        · rfl
      have hel01 : ∀ o : Option (State h), 0 ≤ o.elim 0 (V d) ∧ o.elim 0 (V d) ≤ M := by
        rintro (_ | b)
        · exact ⟨le_rfl, le_trans zero_le_one hM1⟩
        · exact ⟨hV0 b, hVM b⟩
      have hB : ∑ c : Option (State h) × Option (State h), off d t c *
          (c.1.elim 0 (a • V d) * c.2.elim 0 (a • V d)) ≤ a ^ 2 * (M * (γ d * V d t)) := by
        have e : (γ d * V d t) = (A d).mulVec (V d) t := by
          rw [hAV]
          rfl
        rw [e, mulVec_of_mean h3.2, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ => ?_
        rw [hel, hel]
        have h7 : c.1.elim 0 (V d) * c.2.elim 0 (V d) ≤
            M * (c.1.elim 0 (V d) + c.2.elim 0 (V d)) := by
          have := mul_le_mul_of_nonneg_right (hel01 c.1).2 (hel01 c.2).1
          have := mul_nonneg (le_trans zero_le_one hM1) (hel01 c.1).1
          linarith
        have h8 := mul_le_mul_of_nonneg_left h7 (mul_nonneg (h3.1.1 t c) (sq_nonneg a))
        calc off d t c * (a * c.1.elim 0 (V d) * (a * c.2.elim 0 (V d)))
            = off d t c * a ^ 2 * (c.1.elim 0 (V d) * c.2.elim 0 (V d)) := by ring
          _ ≤ off d t c * a ^ 2 * (M * (c.1.elim 0 (V d) + c.2.elim 0 (V d))) := h8
          _ = a ^ 2 * (M * (off d t c * (c.1.elim 0 (V d) + c.2.elim 0 (V d)))) := by ring
      have h9 : a ^ 2 * (M * (γ d * V d t)) = a * ((γ d - 1) * V d t) := by
        rw [← haeq]
        ring
      linarith
    have hge := hmax _ (off d) h3.1 (a • V d) hf01 hsubsol
    have hqge : ∀ t, a * V d t ≤ q d t := by
      intro t
      have e : q d t = gwQ (off d) 0 t := by
        rw [← hzd]
        rfl
      rw [e]
      exact hge t
    calc (0 : ℝ) < a := ha0
      _ = ℓ d ⬝ᵥ (a • V d) := by rw [dotProduct_smul, h1.2.1, smul_eq_mul, mul_one]
      _ ≤ v d := Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hqge t) (h5 t)

end ArwHighDim.Seeded
