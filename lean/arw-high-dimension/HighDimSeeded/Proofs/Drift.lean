/-
The drift of `log (A + Y)` for a multitype binary tree (l.196-199), where `Y` is the generation sum
of `V` and `A = L / ε`. One step raises the mean of `log (A + Y)` by at least a constant times
`ε Y / (A + Y)`, and `Y` is bounded below while the tree lives, so the drift is of order `ε²`.
The values of `log (A + Y)` before the exit from `0 < Y_W < M` differ by `O(log M)`.
-/
import HighDimSeeded.UpperPieces

set_option autoImplicit false

namespace ArwHighDim.Seeded

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {S : Type} [Fintype S] [DecidableEq S]

private instance : Fintype (Off S) := inferInstanceAs (Fintype (Option S × Option S))

private instance : MeasurableSingletonClass (Off S) := ⟨fun _ => trivial⟩

/-! ## The law of the offspring -/

private def unOff (c : Off S) : Option S × Option S := c

private noncomputable def offM (off : S → Option S × Option S → ℝ) (t : S) : Measure (Off S) :=
  ∑ c : Off S, ENNReal.ofReal (off t (unOff c)) • Measure.dirac c

private lemma offM_prob (off : S → Option S × Option S → ℝ) (hoff : IsOff off) (t : S) :
    IsProbabilityMeasure (offM off t) := by
  constructor
  unfold offM
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_smul, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  have h : ∑ c : Off S, off t (unOff c) = 1 := hoff.2 t
  rw [← ENNReal.ofReal_sum_of_nonneg (f := fun c : Off S => off t (unOff c))
    fun c _ => hoff.1 t (unOff c), h, ENNReal.ofReal_one]

private lemma gw_eq (off : S → Option S × Option S → ℝ) :
    gwLaw off = Measure.infinitePi fun _ : ℕ => Measure.pi fun t : S => offM off t := rfl

private lemma gw_prob (off : S → Option S × Option S → ℝ) (hoff : IsOff off) :
    IsProbabilityMeasure (gwLaw off) := by
  have := offM_prob off hoff
  rw [gw_eq]
  infer_instance

private lemma gw_map (off : S → Option S × Option S → ℝ) (hoff : IsOff off) (k : ℕ) (t : S) :
    (gwLaw off).map (fun ξ => ξ k t) = offM off t := by
  have := offM_prob off hoff
  have h1 : (fun ξ : ℕ → S → Off S => ξ k t) = (fun x : S → Off S => x t) ∘ fun ξ => ξ k := rfl
  rw [h1, ← Measure.map_map (measurable_pi_apply t) (measurable_pi_apply k), gw_eq,
    Measure.infinitePi_map_eval]
  exact (measurePreserving_eval (fun t => offM off t) t).map_eq

private lemma integral_off (off : S → Option S × Option S → ℝ) (hoff : IsOff off) (k : ℕ) (t : S)
    (h : Option S × Option S → ℝ) :
    ∫ ξ, h (ξ k t) ∂gwLaw off = ∑ c, off t c * h c := by
  have h1 : ∫ ξ, h (unOff (ξ k t)) ∂gwLaw off = ∫ c : Off S, h (unOff c) ∂offM off t := by
    rw [← gw_map off hoff k t]
    exact (integral_map (μ := gwLaw off) (φ := fun ξ => ξ k t) (f := fun c => h (unOff c))
      ((measurable_pi_apply t).comp (measurable_pi_apply k)).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable).symm
  have h2 : ∫ c : Off S, h (unOff c) ∂offM off t =
      ∑ c : Off S, off t (unOff c) * h (unOff c) := by
    have := offM_prob off hoff t
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h3 : (offM off t).real {c} = off t (unOff c) := by
      have h4 : offM off t {c} = ENNReal.ofReal (off t (unOff c)) := by
        unfold offM
        rw [Measure.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single c]
        · rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton c), smul_eq_mul,
            mul_one]
        · intro d _ hd
          rw [Measure.smul_apply, Measure.dirac_apply,
            Set.indicator_of_notMem (Set.notMem_singleton_iff.2 hd), smul_zero]
        · exact fun h => absurd (Finset.mem_univ c) h
      rw [measureReal_def, h4, ENNReal.toReal_ofReal (hoff.1 t (unOff c))]
    rw [h3, smul_eq_mul]
  exact h1.trans h2

private lemma ae_support (off : S → Option S × Option S → ℝ) (hoff : IsOff off) :
    ∀ᵐ ξ ∂gwLaw off, ∀ k t, 0 < off t (ξ k t) := by
  rw [ae_all_iff]
  intro k
  rw [ae_all_iff]
  intro t
  have h1 : ∀ᵐ c ∂offM off t, 0 < off t (unOff c) := by
    rw [ae_iff]
    unfold offM
    rw [Measure.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    by_cases hc : 0 < off t (unOff c)
    · rw [Measure.dirac_apply, Set.indicator_of_notMem, mul_zero]
      exact fun h => h hc
    · rw [ENNReal.ofReal_of_nonpos (not_lt.1 hc), zero_mul]
  rw [← gw_map off hoff k t] at h1
  exact ae_of_ae_map ((measurable_pi_apply t).comp (measurable_pi_apply k)).aemeasurable h1

/-! ## Functions of finitely many vertices -/

private noncomputable def ext (Q : Finset ℕ) (q : Q → S → Off S) : ℕ → S → Off S := fun i =>
  if hi : i ∈ Q then q ⟨i, hi⟩ else fun _ => ((none, none) : Option S × Option S)

omit [Fintype S] [DecidableEq S] in
private lemma ext_res (Q : Finset ℕ) (ξ : ℕ → S → Off S) :
    ∀ i ∈ Q, ext Q (fun v => ξ v.1) i = ξ i := by
  intro i hi
  simp [ext, hi]

private lemma memLp_of_dep (off : S → Option S × Option S → ℝ) (hoff : IsOff off) (Q : Finset ℕ)
    (f : (ℕ → S → Off S) → ℝ) (hf : ∀ ξ ξ', (∀ i ∈ Q, ξ i = ξ' i) → f ξ = f ξ') (p : ℝ≥0∞) :
    MemLp f p (gwLaw off) := by
  have := gw_prob off hoff
  have hm : Measurable fun (ξ : ℕ → S → Off S) (v : Q) => ξ v.1 :=
    Measurable.of_eval fun v : Q => measurable_pi_apply v.1
  have e : f = (fun q => f (ext Q q)) ∘ fun (ξ : ℕ → S → Off S) (v : Q) => ξ v.1 := by
    funext ξ
    exact hf _ _ fun i hi => (ext_res Q ξ i hi).symm
  rw [e]
  exact MemLp.comp_of_map MemLp.of_discrete hm.aemeasurable

private lemma integrable_of_dep (off : S → Option S × Option S → ℝ) (hoff : IsOff off)
    (Q : Finset ℕ) (f : (ℕ → S → Off S) → ℝ)
    (hf : ∀ ξ ξ', (∀ i ∈ Q, ξ i = ξ' i) → f ξ = f ξ') : Integrable f (gwLaw off) := by
  have := gw_prob off hoff
  exact (memLp_of_dep off hoff Q f hf 1).integrable le_rfl

/-- A function of two disjoint blocks of vertices may be integrated block by block. -/
private lemma integral_split (off : S → Option S × Option S → ℝ) (hoff : IsOff off)
    (Q P : Finset ℕ) (hQP : Disjoint Q P) (F : (ℕ → S → Off S) → (ℕ → S → Off S) → ℝ)
    (hF : ∀ ξ ξ' η η', (∀ i ∈ Q, ξ i = ξ' i) → (∀ i ∈ P, η i = η' i) → F ξ η = F ξ' η') :
    ∫ ξ, F ξ ξ ∂gwLaw off = ∫ ξ, ∫ η, F ξ η ∂gwLaw off ∂gwLaw off := by
  have := gw_prob off hoff
  have := offM_prob off hoff
  set μ := gwLaw off with hμ
  set rQ : (ℕ → S → Off S) → (Q → S → Off S) := fun ξ v => ξ v.1 with hrQ
  set rP : (ℕ → S → Off S) → (P → S → Off S) := fun ξ v => ξ v.1 with hrP
  have hmQ : Measurable rQ := Measurable.of_eval fun v : Q => measurable_pi_apply v.1
  have hmP : Measurable rP := Measurable.of_eval fun v : P => measurable_pi_apply v.1
  have hind : IndepFun rQ rP μ := by
    have h0 : iIndepFun (fun (i : ℕ) (ξ : ℕ → S → Off S) => ξ i) μ := by
      rw [hμ, gw_eq]
      exact iIndepFun_infinitePi (P := fun _ : ℕ => Measure.pi fun t : S => offM off t)
        (X := fun _ x => x) fun _ => measurable_id
    exact h0.indepFun_finset Q P hQP fun i => measurable_pi_apply i
  set G : (Q → S → Off S) × (P → S → Off S) → ℝ := fun z => F (ext Q z.1) (ext P z.2) with hG
  have hFG : ∀ ξ η, F ξ η = G (rQ ξ, rP η) := fun ξ η =>
    hF _ _ _ _ (fun i hi => (ext_res Q ξ i hi).symm) (fun i hi => (ext_res P η i hi).symm)
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hmQ.aemeasurable hmP.aemeasurable).1 hind
  have h1 : ∫ ξ, F ξ ξ ∂μ = ∫ z, G z ∂μ.map (fun ξ => (rQ ξ, rP ξ)) := by
    rw [integral_map (hmQ.prodMk hmP).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun ξ => hFG ξ ξ)
  rw [h1, hprod, integral_prod _ Integrable.of_finite,
    integral_map hmQ.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only
  rw [integral_map hmP.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun η => (hFG ξ η).symm)

/-! ## Generations -/

omit [Fintype S] [DecidableEq S] in
private lemma gwType_congr (t₀ : S) (ξ ξ' : ℕ → S → Off S) (m : ℕ) (h : ∀ i < m, ξ i = ξ' i)
    (k : ℕ) (hk : k < 2 * m + 1) : gwType t₀ ξ k = gwType t₀ ξ' k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => rw [gwType, gwType]
    | succ k =>
      have hp : parent (k + 1) < k + 1 := by unfold parent; omega
      have hpm : parent (k + 1) < m := by unfold parent; omega
      rw [gwType, gwType, ih _ hp (by omega), h _ hpm]

omit [Fintype S] [DecidableEq S] in
private lemma genSum_congr (t₀ : S) (f : S → ℝ) (n : ℕ) (ξ ξ' : ℕ → S → Off S)
    (h : ∀ i < 2 ^ n - 1, ξ i = ξ' i) : genSum t₀ ξ f n = genSum t₀ ξ' f n := by
  unfold genSum
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 := (Finset.mem_Ico.1 hk).2
  rw [pow_succ] at h1
  have := Nat.one_le_two_pow (n := n)
  rw [gwType_congr t₀ ξ ξ' _ h k (by omega)]

private lemma sum_children (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (2 * k + 1) + f (2 * k + 2)) =
      ∑ j ∈ Finset.Ico (2 * a + 1) (2 * b + 1), f j := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih,
      show 2 * (b + 1) + 1 = 2 * b + 1 + 1 + 1 by omega,
      Finset.sum_Ico_succ_top (show 2 * a + 1 ≤ 2 * b + 1 + 1 by omega),
      Finset.sum_Ico_succ_top (show 2 * a + 1 ≤ 2 * b + 1 by omega), add_assoc]

/-- The sum of `f` over the two children. -/
private def two (f : S → ℝ) (c : Option S × Option S) : ℝ := c.1.elim 0 f + c.2.elim 0 f

omit [Fintype S] [DecidableEq S] in
private lemma genSum_succ (t₀ : S) (ξ : ℕ → S → Off S) (f : S → ℝ) (n : ℕ) :
    genSum t₀ ξ f (n + 1) =
      ∑ k ∈ genSet n, (gwType t₀ ξ k).elim 0 (fun t => two f (ξ k t)) := by
  have h1 := Nat.one_le_two_pow (n := n)
  have h2 : genSet (n + 1) = Finset.Ico (2 * (2 ^ n - 1) + 1) (2 * (2 ^ (n + 1) - 1) + 1) := by
    unfold genSet
    congr 1 <;> simp only [pow_succ] <;> omega
  unfold genSum
  rw [h2, ← sum_children _ _ _ (by rw [pow_succ]; omega)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have p1 : parent (2 * k + 1) = k := by unfold parent; omega
  have p2 : parent (2 * k + 1 + 1) = k := by unfold parent; omega
  have c1 : childNo (2 * k + 1) = 0 := by unfold childNo; omega
  have c2 : childNo (2 * k + 1 + 1) = 1 := by unfold childNo; omega
  rw [show 2 * k + 2 = 2 * k + 1 + 1 by omega, gwType.eq_2 t₀ ξ (2 * k),
    gwType.eq_2 t₀ ξ (2 * k + 1),
    p1, p2, c1, c2]
  cases gwType t₀ ξ k with
  | none => simp
  | some t => simp [two]

/-! ## One step -/

private lemma log_lower (x y A v : ℝ) (hA : 0 < A) (hx : 0 < x) (hy : 0 ≤ y)
    (hxy : x = A + y) (hv : A ≤ x * (1 + v)) :
    Real.log x + v - (2 + 4 * y / A) * v ^ 2 ≤ Real.log (x * (1 + v)) := by
  have h1v : 0 < 1 + v := pos_of_mul_pos_right (lt_of_lt_of_le hA hv) hx.le
  rw [Real.log_mul hx.ne' h1v.ne']
  have hq : 0 ≤ 4 * y / A * v ^ 2 := by positivity
  rcases le_or_gt (-(1 / 2)) v with h | h
  · have h2 := Real.one_sub_inv_le_log_of_pos h1v
    have h3 : v - 2 * v ^ 2 ≤ 1 - (1 + v)⁻¹ := by
      have e : 1 - (1 + v)⁻¹ = v / (1 + v) := by field_simp; ring
      rw [e, le_div_iff₀ h1v]
      nlinarith [mul_nonneg (sq_nonneg v) (by linarith : (0 : ℝ) ≤ 1 + 2 * v)]
    nlinarith
  · have h2 : A / x ≤ 1 + v := by rw [div_le_iff₀ hx]; linarith
    have h3 : Real.log (A / x) ≤ Real.log (1 + v) := Real.log_le_log (div_pos hA hx) h2
    have h4 := Real.one_sub_inv_le_log_of_pos (div_pos hA hx)
    have h5 : 1 - (A / x)⁻¹ = -(y / A) := by rw [inv_div, hxy]; field_simp; ring
    have h6 : y / A ≤ 4 * y / A * v ^ 2 := by
      have : (1 : ℝ) ≤ 4 * v ^ 2 := by nlinarith
      calc y / A = y / A * 1 := (mul_one _).symm
        _ ≤ y / A * (4 * v ^ 2) := mul_le_mul_of_nonneg_left this (div_nonneg hy hA.le)
        _ = 4 * y / A * v ^ 2 := by ring
    nlinarith [sq_nonneg v]

/-- The gain of one step, given the mean `γ Y` and the variance of the next generation. -/
private lemma step_arith (Y γ ε A K Γ I : ℝ) (hY : 0 ≤ Y) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hγ : 1 + ε / 2 ≤ γ) (hγΓ : γ ≤ Γ) (hK : 0 < K) (hA : A = 32 * K * Γ / ε)
    (hI : Real.log (A + γ * Y) - (2 + 4 * (γ * Y) / A) * (K * γ * Y / (A + γ * Y) ^ 2) ≤ I) :
    Real.log (A + Y) + ε / 8 * (Y / (A + Y)) ≤ I := by
  have hγ1 : 1 ≤ γ := by linarith
  have hΓ : 0 < Γ := by linarith
  have hA0 : 0 < A := by rw [hA]; positivity
  have hγY : 0 ≤ γ * Y := by have := mul_nonneg (by linarith : (0 : ℝ) ≤ γ) hY; linarith
  have hZ : 0 < A + Y := by linarith
  have hZ1 : 0 < A + γ * Y := by linarith
  have hZZ : A + Y ≤ A + γ * Y := by nlinarith
  have gain : ε / 4 * (Y / (A + Y)) ≤ Real.log (A + γ * Y) - Real.log (A + Y) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hZ1 hZ)
    rw [Real.log_div hZ1.ne' hZ.ne', inv_div] at h1
    refine le_trans ?_ h1
    have e : 1 - (A + Y) / (A + γ * Y) = (γ - 1) * Y / (A + γ * Y) := by
      field_simp
      ring
    rw [e, div_mul_div_comm, div_le_div_iff₀ (by positivity) hZ1]
    have h3 : ε * (A + γ * Y) ≤ 4 * (γ - 1) * (A + Y) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ γ - 1 - ε / 2)
          (add_nonneg (by linarith : (0 : ℝ) ≤ 4 * A)
            (mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - ε) hY)),
        mul_nonneg hε.le hA0.le,
        mul_nonneg (mul_nonneg hε.le (by linarith : (0 : ℝ) ≤ 1 - ε / 2)) hY,
        mul_nonneg (mul_nonneg hε.le hε.le) hY]
    nlinarith [mul_le_mul_of_nonneg_left h3 hY]
  have loss : (2 + 4 * (γ * Y) / A) * (K * γ * Y / (A + γ * Y) ^ 2) ≤
      ε / 8 * (Y / (A + Y)) := by
    have h1 : (2 + 4 * (γ * Y) / A) ≤ 4 * (A + γ * Y) / A := by
      rw [le_div_iff₀ hA0, add_mul, div_mul_cancel₀ _ hA0.ne']
      linarith
    have h2 : γ * Y / (A + γ * Y) ≤ Γ * (Y / (A + Y)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hZ1 hZ]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hγΓ hY) hZZ hZ.le
        (mul_nonneg hΓ.le hY)
    calc (2 + 4 * (γ * Y) / A) * (K * γ * Y / (A + γ * Y) ^ 2)
        ≤ 4 * (A + γ * Y) / A * (K * γ * Y / (A + γ * Y) ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by rw [mul_assoc]; positivity)
      _ = 4 * K / A * (γ * Y / (A + γ * Y)) := by field_simp
      _ ≤ 4 * K / A * (Γ * (Y / (A + Y))) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ε / 8 * (Y / (A + Y)) := by
          rw [hA]
          field_simp
          ring
  have e : ε / 8 * (Y / (A + Y)) =
      ε / 4 * (Y / (A + Y)) - ε / 8 * (Y / (A + Y)) := by ring
  linarith

private lemma one_step (off : S → Option S × Option S → ℝ) (hoff : IsOff off) (V : S → ℝ)
    (γ ε A K Γ : ℝ) (hV : ∀ t, 0 ≤ V t) (hmean : ∀ t, ∑ c, off t c * two V c = γ * V t)
    (hsec : ∀ t, ∑ c, off t c * two V c ^ 2 ≤ K * γ * V t)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hγ : 1 + ε / 2 ≤ γ) (hγΓ : γ ≤ Γ) (hK : 0 < K)
    (hA : A = 32 * K * Γ / ε) (s : Finset ℕ) (τ : ℕ → Option S) :
    Real.log (A + ∑ k ∈ s, (τ k).elim 0 V) +
        ε / 8 * ((∑ k ∈ s, (τ k).elim 0 V) / (A + ∑ k ∈ s, (τ k).elim 0 V)) ≤
      ∫ ξ, Real.log (A + ∑ k ∈ s, (τ k).elim 0 (fun t => two V (ξ k t))) ∂gwLaw off := by
  have := gw_prob off hoff
  have := offM_prob off hoff
  set μ := gwLaw off with hμ
  set Y := ∑ k ∈ s, (τ k).elim 0 V with hY
  set X : ℕ → (ℕ → S → Off S) → ℝ := fun k ξ => (τ k).elim 0 (fun t => two V (ξ k t)) with hX
  have hγ0 : 0 < γ := by linarith
  have hΓ : 0 < Γ := by linarith
  have hA0 : 0 < A := by rw [hA]; positivity
  have hY0 : 0 ≤ Y := by
    refine Finset.sum_nonneg fun k _ => ?_
    cases τ k with
    | none => simp
    | some t => exact hV t
  have htwo : ∀ c, 0 ≤ two V c := by
    intro c
    unfold two
    refine add_nonneg ?_ ?_
    · cases c.1 with
      | none => simp
      | some t => exact hV t
    · cases c.2 with
      | none => simp
      | some t => exact hV t
  have hX0 : ∀ k ξ, 0 ≤ X k ξ := by
    intro k ξ
    simp only [hX]
    cases τ k with
    | none => simp
    | some t => exact htwo _
  have hXm : ∀ k p, MemLp (X k) p μ := by
    intro k p
    refine memLp_of_dep off hoff {k} _ (fun ξ ξ' h => ?_) p
    simp only [hX, h k (Finset.mem_singleton_self k)]
  have hmean1 : ∀ k, ∫ ξ, X k ξ ∂μ = γ * (τ k).elim 0 V := by
    intro k
    simp only [hX]
    cases τ k with
    | none => simp
    | some t =>
      simp only [Option.elim_some]
      rw [hμ, integral_off off hoff k t (two V), hmean]
  have hsq : ∀ k, ∫ ξ, X k ξ ^ 2 ∂μ ≤ K * γ * (τ k).elim 0 V := by
    intro k
    simp only [hX]
    cases τ k with
    | none => simp
    | some t =>
      simp only [Option.elim_some]
      rw [hμ, integral_off off hoff k t (fun c => two V c ^ 2)]
      exact hsec t
  set T : (ℕ → S → Off S) → ℝ := fun ξ => ∑ k ∈ s, X k ξ with hT
  have hTm : MemLp T 2 μ := memLp_finsetSum _ fun k _ => hXm k 2
  have hTi : Integrable T μ := hTm.integrable (by norm_num)
  have hET : ∫ ξ, T ξ ∂μ = γ * Y := by
    simp only [hT]
    rw [integral_finsetSum _ fun k _ => (hXm k 1).integrable le_rfl, hY, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hmean1 k
  have hind : iIndepFun X μ := by
    rw [hμ, gw_eq]
    exact iIndepFun_infinitePi (P := fun _ : ℕ => Measure.pi fun t : S => offM off t)
      (X := fun k x => (τ k).elim 0 (fun t => two V (x t))) fun _ => Measurable.of_discrete
  have hvar : ∫ ξ, (T ξ - γ * Y) ^ 2 ∂μ ≤ K * γ * Y := by
    have h1 : variance T μ = ∫ ξ, (T ξ - γ * Y) ^ 2 ∂μ := by
      rw [variance_eq_integral hTm.aemeasurable, hET]
    have h2 : variance T μ = ∑ k ∈ s, variance (X k) μ := by
      have e : T = ∑ k ∈ s, X k := by
        funext ξ
        simp only [hT, Finset.sum_apply]
      rw [e]
      exact IndepFun.variance_sum (fun k _ => hXm k 2) fun i _ j _ hij => hind.indepFun hij
    rw [← h1, h2, hY, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    exact (variance_le_expectation_sq (hXm k 2).aestronglyMeasurable).trans (hsq k)
  set Z1 := A + γ * Y with hZ1d
  have hγY : 0 ≤ γ * Y := mul_nonneg hγ0.le hY0
  have hZ1 : 0 < Z1 := by linarith
  have hdev : Integrable (fun ξ => T ξ - γ * Y) μ := hTi.sub (integrable_const _)
  have hdev2 : Integrable (fun ξ => (T ξ - γ * Y) ^ 2) μ :=
    (hTm.sub (memLp_const _)).integrable_sq
  have hlogi : Integrable (fun ξ => Real.log (A + T ξ)) μ := by
    refine integrable_of_dep off hoff s _ fun ξ ξ' h => ?_
    simp only [hT, hX]
    congr 2
    exact Finset.sum_congr rfl fun k hk => by rw [h k hk]
  have hlow : ∀ ξ, Real.log Z1 + (T ξ - γ * Y) / Z1 -
      (2 + 4 * (γ * Y) / A) * ((T ξ - γ * Y) ^ 2 / Z1 ^ 2) ≤ Real.log (A + T ξ) := by
    intro ξ
    have hT0 : 0 ≤ T ξ := Finset.sum_nonneg fun k _ => hX0 k ξ
    have e : Z1 * (1 + (T ξ - γ * Y) / Z1) = A + T ξ := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hZ1.ne', hZ1d]
      ring
    have h := log_lower Z1 (γ * Y) A ((T ξ - γ * Y) / Z1) hA0 hZ1 hγY rfl
      (by rw [e]; linarith)
    rwa [e, div_pow] at h
  have hi1 : Integrable (fun ξ => Real.log Z1 + (T ξ - γ * Y) / Z1) μ :=
    (integrable_const _).add (hdev.div_const _)
  have hi2 : Integrable
      (fun ξ => (2 + 4 * (γ * Y) / A) * ((T ξ - γ * Y) ^ 2 / Z1 ^ 2)) μ :=
    (hdev2.div_const _).const_mul _
  have hint := integral_mono (μ := μ) (hi1.sub hi2) hlogi hlow
  simp only [Pi.sub_apply] at hint
  rw [integral_sub hi1 hi2, integral_add (integrable_const _) (hdev.div_const _),
    integral_div, integral_sub hTi (integrable_const _)] at hint
  simp only [integral_const, probReal_univ, one_smul] at hint
  rw [hET, integral_const_mul, integral_div, sub_self, zero_div, add_zero] at hint
  refine step_arith Y γ ε A K Γ _ hY0 hε hε1 hγ hγΓ hK hA (le_trans ?_ hint)
  have h0 : 0 ≤ 2 + 4 * (γ * Y) / A := by positivity
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hvar (sq_nonneg _)) h0) _

/-! ## The exit from the window -/

theorem DriftStmt_holds : DriftStmt := by
  intro c₁ c₂ B hc₁ hc₂
  set Γ : ℝ := 2 * c₂ / c₁ with hΓd
  set K : ℝ := 2 * c₂ * max B 1 with hKd
  set L : ℝ := 32 * K * Γ with hLd
  set η : ℝ := c₁ / (8 * (L + c₁)) with hηd
  set a : ℝ := 2 * c₂ / L with had
  set K1 : ℝ := Real.log (1 + a) / Real.log 2 + 1 with hK1d
  have hK : 0 < K := by
    have : (0 : ℝ) < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    positivity
  have hΓ : 0 < Γ := by positivity
  have hL : 0 < L := by positivity
  have hη : 0 < η := by positivity
  have ha : 0 < a := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hla : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
  have hK1 : 0 < K1 := by positivity
  refine ⟨K1 / η, 1, by positivity, one_pos, ?_⟩
  intro S _ _ off V W γ ε M t₀ hoff hVW hmean hfront hε hε1 hγ hM
  have := gw_prob off hoff
  set μ := gwLaw off with hμ
  set E : ℕ → Set (ℕ → S → Off S) :=
    fun n => {ξ | ∀ j ≤ n, 0 < genSum t₀ ξ W j ∧ genSum t₀ ξ W j < M} with hE
  change ∑' n, μ (E n) ≤ _
  have hW0 : ∀ t, 0 ≤ W t := by
    intro t
    obtain ⟨m, hm⟩ := (hVW t).2.2.2
    rw [hm]
    positivity
  have hV0 : ∀ t, 0 ≤ V t := fun t => le_trans (mul_nonneg hc₁.le (hW0 t)) (hVW t).1
  by_cases hall : ∀ t, W t = 0
  · have : ∀ n, E n = ∅ := by
      intro n
      refine Set.eq_empty_of_forall_notMem fun ξ hξ => ?_
      have h0 := (hξ 0 (Nat.zero_le _)).1
      have : genSum t₀ ξ W 0 = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        cases gwType t₀ ξ k with
        | none => simp
        | some t => exact hall t
      linarith
    simp [this]
  obtain ⟨t1, ht1⟩ := not_forall.1 hall
  have hW1 : ∀ t, W t ≠ 0 → 1 ≤ W t := by
    intro t ht
    obtain ⟨m, hm⟩ := (hVW t).2.2.2
    rw [hm] at ht ⊢
    have : m ≠ 0 := fun h => ht (by simp [h])
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hγ0 : 0 < γ := by linarith
  have htwoW : ∀ t c, 0 < off t c → two W c ≤ 2 * W t := hfront
  have htwoVW : ∀ c : Option S × Option S, two V c ≤ c₂ * two W c := by
    intro c
    have h : ∀ o : Option S, o.elim 0 V ≤ c₂ * o.elim 0 W := by
      intro o
      cases o with
      | none => simp
      | some t => exact (hVW t).2.1
    unfold two
    rw [mul_add]
    exact add_le_add (h _) (h _)
  have htwoV0 : ∀ c : Option S × Option S, 0 ≤ two V c := by
    intro c
    have h : ∀ o : Option S, 0 ≤ o.elim 0 V := by
      intro o
      cases o with
      | none => simp
      | some t => exact hV0 t
    exact add_nonneg (h _) (h _)
  have hsupp : ∀ t c, 0 < off t c → two V c ≤ K := by
    intro t c hc
    have h1 : two W c ≤ 2 * max B 1 :=
      (htwoW t c hc).trans (by
        have := (hVW t).2.2.1.trans (le_max_left B 1)
        linarith)
    calc two V c ≤ c₂ * two W c := htwoVW c
      _ ≤ c₂ * (2 * max B 1) := mul_le_mul_of_nonneg_left h1 hc₂.le
      _ = K := by rw [hKd]; ring
  have hmean' : ∀ t, ∑ c, off t c * two V c = γ * V t := hmean
  have hsec : ∀ t, ∑ c, off t c * two V c ^ 2 ≤ K * γ * V t := by
    intro t
    rw [mul_assoc, ← hmean', Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rcases (hoff.1 t c).lt_or_eq with h | h
    · have := mul_le_mul_of_nonneg_right (hsupp t c h) (mul_nonneg (hoff.1 t c) (htwoV0 c))
      nlinarith
    · rw [← h]
      simp
  have hγΓ : γ ≤ Γ := by
    have hw : 0 < W t1 := lt_of_lt_of_le one_pos (hW1 t1 ht1)
    have h1 : γ * V t1 ≤ c₂ * (2 * W t1) := by
      rw [← hmean']
      calc ∑ c, off t1 c * two V c ≤ ∑ c, off t1 c * (c₂ * (2 * W t1)) := by
            refine Finset.sum_le_sum fun c _ => ?_
            rcases (hoff.1 t1 c).lt_or_eq with h | h
            · exact mul_le_mul_of_nonneg_left
                ((htwoVW c).trans (mul_le_mul_of_nonneg_left (htwoW t1 c h) hc₂.le)) (hoff.1 t1 c)
            · rw [← h]
              simp
        _ = c₂ * (2 * W t1) := by rw [← Finset.sum_mul, hoff.2 t1, one_mul]
    have h2 : γ * (c₁ * W t1) ≤ c₂ * (2 * W t1) :=
      (mul_le_mul_of_nonneg_left (hVW t1).1 hγ0.le).trans h1
    rw [hΓd, le_div_iff₀ hc₁]
    exact le_of_mul_le_mul_right (by linarith : γ * c₁ * W t1 ≤ 2 * c₂ * W t1) hw
  set A : ℝ := L / ε with hAd
  have hA0 : 0 < A := by positivity
  set F : ℕ → (ℕ → S → Off S) → ℝ := fun n ξ => Real.log (A + genSum t₀ ξ V n) with hFd
  -- what the generations depend on
  have hdepS : ∀ (n : ℕ) (f : S → ℝ) (ξ ξ' : ℕ → S → Off S),
      (∀ i ∈ Finset.range (2 ^ n - 1), ξ i = ξ' i) → genSum t₀ ξ f n = genSum t₀ ξ' f n :=
    fun n f ξ ξ' h => genSum_congr t₀ f n ξ ξ' fun i hi => h i (Finset.mem_range.2 hi)
  have hmono : ∀ j n : ℕ, j ≤ n → Finset.range (2 ^ j - 1) ⊆ Finset.range (2 ^ n - 1) :=
    fun j n h => Finset.range_subset_range.2
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos h) 1)
  have hdepE : ∀ (n : ℕ) (ξ ξ' : ℕ → S → Off S),
      (∀ i ∈ Finset.range (2 ^ n - 1), ξ i = ξ' i) → (ξ ∈ E n ↔ ξ' ∈ E n) := by
    intro n ξ ξ' h
    refine forall₂_congr fun j hj => ?_
    rw [hdepS j W ξ ξ' fun i hi => h i (hmono j n hj hi)]
  set I : ℕ → (ℕ → S → Off S) → ℝ := fun n => (E n).indicator fun _ => (1 : ℝ) with hId
  have hdepI : ∀ (n : ℕ) (ξ ξ' : ℕ → S → Off S),
      (∀ i ∈ Finset.range (2 ^ n - 1), ξ i = ξ' i) → I n ξ = I n ξ' := by
    intro n ξ ξ' h
    classical
    simp only [hId, Set.indicator_apply, propext (hdepE n ξ ξ' h)]
  have hdepF : ∀ (n m : ℕ), n ≤ m → ∀ (ξ ξ' : ℕ → S → Off S),
      (∀ i ∈ Finset.range (2 ^ m - 1), ξ i = ξ' i) → F n ξ = F n ξ' := by
    intro n m hnm ξ ξ' h
    simp only [hFd]
    rw [hdepS n V ξ ξ' fun i hi => h i (hmono n m hnm hi)]
  have hIF : ∀ n m k : ℕ, n ≤ k → m ≤ k → Integrable (fun ξ => I n ξ * F m ξ) μ := by
    intro n m k hn hm
    refine integrable_of_dep off hoff (Finset.range (2 ^ k - 1)) _ fun ξ ξ' h => ?_
    rw [hdepI n ξ ξ' fun i hi => h i (hmono n k hn hi), hdepF m k hm ξ ξ' h]
  have hIi : ∀ n, Integrable (I n) μ := fun n =>
    integrable_of_dep off hoff _ _ (hdepI n)
  have hEm : ∀ n, MeasurableSet (E n) := by
    intro n
    have h1 : Measurable (I n) := by
      have e : I n = (fun q => I n (ext (Finset.range (2 ^ n - 1)) q)) ∘
          fun (ξ : ℕ → S → Off S) (v : Finset.range (2 ^ n - 1)) => ξ v.1 := by
        funext ξ
        exact hdepI n _ _ fun i hi => (ext_res _ ξ i hi).symm
      rw [e]
      exact Measurable.of_discrete.comp
        (Measurable.of_eval fun v : Finset.range (2 ^ n - 1) => measurable_pi_apply v.1)
    have h2 : E n = I n ⁻¹' {1} := by
      ext ξ
      simp only [hId, Set.mem_preimage, Set.mem_singleton_iff, Set.indicator_apply]
      split_ifs with h
      · simp [h]
      · simp [h]
    rw [h2]
    exact h1 (measurableSet_singleton _)
  have hEI : ∀ n, ∫ ξ, I n ξ ∂μ = μ.real (E n) := fun n => integral_indicator_one (hEm n)
  -- one step
  have hstep : ∀ n, η * ε ^ 2 * μ.real (E n) ≤ ∫ ξ, I n ξ * (F (n + 1) ξ - F n ξ) ∂μ := by
    intro n
    set G : (ℕ → S → Off S) → (ℕ → S → Off S) → ℝ := fun ξ ζ =>
      I n ξ * Real.log (A + ∑ k ∈ genSet n,
        (gwType t₀ ξ k).elim 0 (fun t => two V (ζ k t))) with hG
    have hQP : Disjoint (Finset.range (2 ^ n - 1)) (genSet n) := by
      refine Finset.disjoint_left.2 fun i h1 h2 => ?_
      have := (Finset.mem_Ico.1 h2).1
      have := Finset.mem_range.1 h1
      omega
    have hGdep : ∀ ξ ξ' ζ ζ', (∀ i ∈ Finset.range (2 ^ n - 1), ξ i = ξ' i) →
        (∀ i ∈ genSet n, ζ i = ζ' i) → G ξ ζ = G ξ' ζ' := by
      intro ξ ξ' ζ ζ' h1 h2
      simp only [hG]
      rw [hdepI n ξ ξ' h1]
      congr 3
      refine Finset.sum_congr rfl fun k hk => ?_
      have h3 := (Finset.mem_Ico.1 hk).2
      rw [pow_succ] at h3
      have := Nat.one_le_two_pow (n := n)
      rw [gwType_congr t₀ ξ ξ' _ (fun i hi => h1 i (Finset.mem_range.2 hi)) k (by omega), h2 k hk]
    have hsplit := integral_split off hoff _ _ hQP G hGdep
    have hdiag : ∀ ξ, G ξ ξ = I n ξ * F (n + 1) ξ := by
      intro ξ
      simp only [hG, hFd]
      rw [genSum_succ]
    have h1 : ∫ ξ, I n ξ * F (n + 1) ξ ∂μ = ∫ ξ, ∫ ζ, G ξ ζ ∂μ ∂μ := by
      rw [← hsplit]
      exact integral_congr_ae (ae_of_all _ fun ξ => (hdiag ξ).symm)
    have h2 : ∀ ξ, I n ξ * F n ξ + η * ε ^ 2 * I n ξ ≤ ∫ ζ, G ξ ζ ∂μ := by
      intro ξ
      simp only [hG]
      rw [integral_const_mul]
      by_cases h : ξ ∈ E n
      swap
      · simp [hId, h]
      have hI1 : I n ξ = 1 := by simp [hId, h]
      rw [hI1, one_mul, one_mul, mul_one]
      have hs := one_step off hoff V γ ε A K Γ hV0 hmean' hsec hε hε1 hγ hγΓ hK
        (by rw [hAd, hLd]) (genSet n) (gwType t₀ ξ)
      refine le_trans ?_ hs
      have hFn : F n ξ = Real.log (A + ∑ k ∈ genSet n, (gwType t₀ ξ k).elim 0 V) := rfl
      rw [hFn]
      refine add_le_add le_rfl ?_
      set Y := ∑ k ∈ genSet n, (gwType t₀ ξ k).elim 0 V with hY
      have hYc : c₁ ≤ Y := by
        have h3 : c₁ * genSum t₀ ξ W n ≤ Y := by
          unfold genSum
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          cases gwType t₀ ξ k with
          | none => simp
          | some t => exact (hVW t).1
        have h4 : 1 ≤ genSum t₀ ξ W n := by
          have h5 := (h n le_rfl).1
          obtain ⟨k, hk, hk0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h5.ne'
          refine le_trans ?_ (Finset.single_le_sum (fun j _ => ?_) hk)
          · cases hτ : gwType t₀ ξ k with
            | none => rw [hτ] at hk0; simp at hk0
            | some t =>
              rw [hτ] at hk0
              exact hW1 t hk0
          · cases gwType t₀ ξ j with
            | none => simp
            | some t => exact hW0 t
        exact le_trans (le_mul_of_one_le_right hc₁.le h4) h3
      have h6 : c₁ * ε / (L + c₁) ≤ Y / (A + Y) := by
        have hY0 : 0 < Y := lt_of_lt_of_le hc₁ hYc
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have e : c₁ * ε * (A + Y) = c₁ * L + c₁ * ε * Y := by
          rw [hAd]
          field_simp
        rw [e]
        nlinarith [mul_le_mul_of_nonneg_right hYc hL.le,
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε1 hc₁.le) hY0.le]
      calc η * ε ^ 2 = ε / 8 * (c₁ * ε / (L + c₁)) := by
            rw [hηd]
            field_simp
        _ ≤ ε / 8 * (Y / (A + Y)) := mul_le_mul_of_nonneg_left h6 (by positivity)
    have hGi : Integrable (fun ξ => ∫ ζ, G ξ ζ ∂μ) μ := by
      refine integrable_of_dep off hoff (Finset.range (2 ^ n - 1)) _ fun ξ ξ' h => ?_
      exact integral_congr_ae (ae_of_all _ fun ζ => hGdep ξ ξ' ζ ζ h fun _ _ => rfl)
    have h3 := integral_mono (μ := μ)
      ((hIF n n n le_rfl le_rfl).add ((hIi n).const_mul (η * ε ^ 2))) hGi h2
    simp only [Pi.add_apply] at h3
    rw [integral_add (hIF n n n le_rfl le_rfl) ((hIi n).const_mul (η * ε ^ 2)),
      integral_const_mul, hEI, ← h1] at h3
    have h4 : ∫ ξ, I n ξ * (F (n + 1) ξ - F n ξ) ∂μ =
        ∫ ξ, I n ξ * F (n + 1) ξ ∂μ - ∫ ξ, I n ξ * F n ξ ∂μ := by
      simp only [mul_sub]
      exact integral_sub (hIF n (n + 1) (n + 1) (by omega) le_rfl)
        (hIF n n n le_rfl le_rfl)
    rw [h4]
    linarith
  -- the sum of the increments before the exit
  have hsum : ∀ N, ∀ᵐ ξ ∂μ, ∑ n ∈ Finset.range N, I n ξ * (F (n + 1) ξ - F n ξ) ≤
      Real.log (1 + a * M) := by
    intro N
    rw [hμ]
    filter_upwards [ae_support off hoff] with ξ hξ
    classical
    have hex : ∃ m, ξ ∉ E m ∨ m = N := ⟨N, Or.inr rfl⟩
    obtain ⟨m, hm, hmin⟩ : ∃ m, (ξ ∉ E m ∨ m = N) ∧ ∀ j < m, ¬ (ξ ∉ E j ∨ j = N) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
    have hmN : m ≤ N := by
      by_contra h
      exact hmin N (by omega) (Or.inr rfl)
    have hin : ∀ j < m, ξ ∈ E j := by
      intro j hj
      by_contra h
      exact hmin j hj (Or.inl h)
    have hdec : ∀ j n, j ≤ n → ξ ∈ E n → ξ ∈ E j :=
      fun j n hjn h i hi => h i (hi.trans hjn)
    have h1 : ∑ n ∈ Finset.range N, I n ξ * (F (n + 1) ξ - F n ξ) =
        ∑ n ∈ Finset.range m, (F (n + 1) ξ - F n ξ) := by
      rw [← Finset.sum_subset (Finset.range_subset_range.2 hmN)]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have : I n ξ = 1 := by simp [hId, hin n (Finset.mem_range.1 hn)]
        rw [this, one_mul]
      · intro n hn hnm
        rw [Finset.mem_range] at hn hnm
        have h2 : ξ ∉ E m := hm.resolve_right (by omega)
        have : I n ξ = 0 := by
          have h3 : ξ ∉ E n := fun h => h2 (hdec m n (by omega) h)
          simp [hId, h3]
        rw [this, zero_mul]
    rw [h1, Finset.sum_range_sub (fun n => F n ξ)]
    have haM : 0 ≤ a * M := mul_nonneg ha.le (Nat.cast_nonneg _)
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, sub_self]
      exact Real.log_nonneg (by linarith)
    obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have hEj := hin j (by omega)
    have hW2 : genSum t₀ ξ W (j + 1) ≤ 2 * M := by
      have h2 : genSum t₀ ξ W (j + 1) ≤ 2 * genSum t₀ ξ W j := by
        rw [genSum_succ]
        unfold genSum
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        cases gwType t₀ ξ k with
        | none => simp
        | some t => exact htwoW t _ (hξ k t)
      have h3 := (hEj j le_rfl).2
      linarith
    have hV2 : genSum t₀ ξ V (j + 1) ≤ c₂ * (2 * M) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hW2 hc₂.le)
      unfold genSum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      cases gwType t₀ ξ k with
      | none => simp
      | some t => exact (hVW t).2.1
    have hVn : ∀ n, 0 ≤ genSum t₀ ξ V n := by
      intro n
      refine Finset.sum_nonneg fun k _ => ?_
      cases gwType t₀ ξ k with
      | none => simp
      | some t => exact hV0 t
    have h4 : F m ξ ≤ Real.log (A + c₂ * (2 * M)) := by
      rw [hj]
      exact Real.log_le_log (by have := hVn (j + 1); linarith) (by linarith)
    have h5 : Real.log A ≤ F 0 ξ := Real.log_le_log hA0 (by have := hVn 0; linarith)
    have h6 : Real.log (A + c₂ * (2 * M)) - Real.log A ≤ Real.log (1 + a * M) := by
      have h7 : 0 < A + c₂ * (2 * M) := by positivity
      rw [← Real.log_div h7.ne' hA0.ne']
      refine Real.log_le_log (div_pos h7 hA0) ?_
      have e : (A + c₂ * (2 * M)) / A = 1 + a * M * ε := by
        rw [had, hAd]
        field_simp
      rw [e]
      have := mul_le_mul_of_nonneg_left hε1 haM
      linarith
    linarith
  -- conclusion
  have hlogM : Real.log 2 ≤ Real.log M := Real.log_le_log two_pos (by exact_mod_cast hM)
  have hfin : Real.log (1 + a * M) ≤ K1 * Real.log M := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    have h1 : Real.log (1 + a * M) ≤ Real.log (1 + a) + Real.log M := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      nlinarith
    have h2 : Real.log (1 + a) ≤ Real.log (1 + a) / Real.log 2 * Real.log M := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left hlogM hla
    rw [hK1d, add_mul, one_mul]
    linarith
  have hreal : ∀ N, ∑ n ∈ Finset.range N, μ.real (E n) ≤ K1 / η * Real.log M / ε ^ 2 := by
    intro N
    have hi : ∀ n, Integrable (fun ξ => I n ξ * (F (n + 1) ξ - F n ξ)) μ := by
      intro n
      simp only [mul_sub]
      exact (hIF n (n + 1) (n + 1) (by omega) le_rfl).sub (hIF n n n le_rfl le_rfl)
    have h1 : η * ε ^ 2 * ∑ n ∈ Finset.range N, μ.real (E n) ≤ Real.log (1 + a * M) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun n _ => hstep n).trans ?_
      rw [← integral_finsetSum _ fun n _ => hi n]
      refine (integral_mono_ae (integrable_finsetSum _ fun n _ => hi n)
        (integrable_const _) (hsum N)).trans_eq ?_
      simp
    have h2 : K1 / η * Real.log M / ε ^ 2 = K1 * Real.log M / (η * ε ^ 2) := by
      field_simp
    rw [h2, le_div_iff₀ (by positivity), mul_comm]
    exact h1.trans hfin
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  have h1 : ∑ n ∈ Finset.range N, μ (E n) =
      ENNReal.ofReal (∑ n ∈ Finset.range N, μ.real (E n)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ => measureReal_nonneg]
    exact Finset.sum_congr rfl fun n _ => (ofReal_measureReal (measure_ne_top _ _)).symm
  rw [h1]
  exact ENNReal.ofReal_le_ofReal (hreal N)

end ArwHighDim.Seeded
