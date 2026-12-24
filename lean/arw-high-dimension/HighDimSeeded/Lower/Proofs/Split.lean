/-
The split of the sets by the distance of their first vertices (`SplitPiece`). Almost surely a site
is used if and only if it is visited, so `Q(A)` and the probability that `A` is near differ by the
probability that `A` is used and contains a far pair. For adjacent pairs this is exactly the event
that the pair is far, which gives the term `b τ³ w`; for the patterns a union over the far pairs of
a placement is counted by the kernel `patKer`.
-/
import HighDimSeeded.Lower.Pieces2
import HighDimSeeded.Lower.Cuts.Pat
import HighDimSeeded.Lower.Proofs.Shared.TruncErr
import HighDimSeeded.Lower.Proofs.Shared.Distg
import HighDimSeeded.Lower.Proofs.Shared.ExploInv

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

variable {d n : ℕ}

/-- For large `d` the density of sleepers is a probability. -/
private lemma large_param {lam : ℝ} (hlam : 0 < lam) : ∃ d₀ : ℕ, ∀ d, d₀ ≤ d → 0 < d ∧
    ∀ z : ℝ, |z| ≤ 2 → sOf lam + z * tauOf d ∈ Set.Icc (0 : ℝ) 1 := by
  have hs0 : 0 < sOf lam := by
    unfold sOf
    positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by positivity)]
    linarith
  have hδ0 : 0 < min (sOf lam) (1 - sOf lam) := lt_min hs0 (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / min (sOf lam) (1 - sOf lam))
  refine ⟨N, fun d hd => ?_⟩
  have hdN : 1 / min (sOf lam) (1 - sOf lam) < d := hN.trans_le (by exact_mod_cast hd)
  have hd0 : (0 : ℝ) < d := lt_trans (by positivity) hdN
  refine ⟨by exact_mod_cast hd0, fun z hz => ?_⟩
  have h1 : |z * tauOf d| ≤ min (sOf lam) (1 - sOf lam) := by
    have hτ : (0 : ℝ) ≤ 1 / (2 * d) := by positivity
    change |z * (1 / (2 * d))| ≤ _
    rw [abs_mul, abs_of_nonneg hτ]
    refine (mul_le_mul_of_nonneg_right hz hτ).trans ?_
    rw [show 2 * (1 / (2 * (d : ℝ))) = 1 / d by field_simp, div_le_iff₀ hd0]
    rw [div_lt_iff₀ hδ0] at hdN
    linarith
  have h2 := abs_le.1 h1
  have h3 := min_le_left (sOf lam) (1 - sOf lam)
  have h4 := min_le_right (sOf lam) (1 - sOf lam)
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

private lemma far_comm {E : Exp d n} {t : ℕ} {x y : Torus d n} (h : E.far t x y) :
    E.far t y x := by
  obtain ⟨hne, v, w, hv, hw, hd⟩ := h
  exact ⟨hne.symm, w, v, hw, hv, Distg.distg_comm v w ▸ hd⟩

/-- A sum over the steps from `x` is `2 d` times a mean for the walk matrix. -/
private lemma sum_steps (hd : 0 < d) (x : Torus d n) (g : Torus d n → ℝ) :
    ∑ e : Fin d × Bool, g (tstep x e) = 2 * d * ∑ y, walkT d n x y * g y := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h : ∀ y, 2 * (d : ℝ) * (walkT d n x y * g y)
      = ∑ e ∈ Finset.univ.filter (fun e => tstep x e = y), g (tstep x e) := by
    intro y
    have hc : ∑ e ∈ Finset.univ.filter (fun e => tstep x e = y), g (tstep x e)
        = ∑ _e ∈ Finset.univ.filter (fun e => tstep x e = y), g y :=
      Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.1 he).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul]
    unfold walkT
    field_simp
  rw [Finset.mul_sum]
  simp only [h]
  exact (Finset.sum_fiberwise _ (tstep x) fun e => g (tstep x e)).symm

/-- Pairs inside the sets of a family, counted pair by pair. -/
private lemma pair_count {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    (img : ι → Finset V) (f : V → V → ℝ) :
    ∑ e, ∑ x ∈ img e, ∑ y ∈ img e, f x y
      = ∑ x, ∑ y, ((Finset.univ.filter fun e => x ∈ img e ∧ y ∈ img e).card : ℝ) * f x y := by
  have h : ∀ e, ∑ x ∈ img e, ∑ y ∈ img e, f x y
      = ∑ x, ∑ y, if x ∈ img e ∧ y ∈ img e then f x y else 0 := by
    intro e
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_mem,
      Finset.univ_inter]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- The patterns: a bound `D A ≤ Σ_{x, y ∈ A} f x y` turns into the kernel `patKer`. -/
private lemma pat_bound (r p τ : ℝ) (D : Finset (Torus d n) → ℝ) (f : Torus d n → Torus d n → ℝ)
    (hD0 : ∀ A, 0 ≤ D A) (hD : ∀ A, D A ≤ ∑ x ∈ A, ∑ y ∈ A, f x y)
    (Ps : List (Pattern × MvPolynomial (Fin 3) ℝ)) :
    |(Ps.map fun P => ev P.2 r p τ * ∑ e : Place P.1 d n, D (P.1.img e)).sum|
      ≤ ∑ x, ∑ y, patKer r p τ Ps x y * f x y := by
  induction Ps with
  | nil => simp [patKer]
  | cons P Ps ih =>
    have h1 : |ev P.2 r p τ * ∑ e : Place P.1 d n, D (P.1.img e)|
        ≤ ∑ x, ∑ y, |ev P.2 r p τ| * ((Finset.univ.filter fun e : Place P.1 d n =>
          x ∈ P.1.img e ∧ y ∈ P.1.img e).card : ℝ) * f x y := by
      rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun e _ => hD0 _)]
      refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun e _ => hD _).trans_eq
        (pair_count P.1.img f)) (abs_nonneg _)).trans_eq ?_
      simp only [Finset.mul_sum, mul_assoc]
    simp only [List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans ((add_le_add h1 ih).trans_eq ?_)
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [patKer, List.map_cons, List.sum_cons, add_mul]

theorem SplitPiece_holds : SplitPiece := by
  intro hexp hmeas lam hlam q L₀ _ _ Ps C₀ p₀ hp₀
  obtain ⟨M, hM⟩ := hexp (Hsize q L₀)
  obtain ⟨d₀, hd₀⟩ := large_param hlam
  refine ⟨C₀, d₀, fun d hd => ⟨0, fun n _ z p hz hp α => ?_⟩⟩
  intro τ r hker
  obtain ⟨hd1, hr⟩ := hd₀ d hd
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := hr z hz
  have hp' : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.le.trans hp.1, hp.2⟩
  have : IsProbabilityMeasure (lawT d n lam r p) :=
    TruncErr.isProbabilityMeasure_lawT hd1 hlam hr'
  set μ := lawT d n lam r p with hμ
  set H := Hsize q L₀ with hH
  set L := Lsize q L₀ with hL
  have hused : ∀ᵐ κ ∂μ, ∀ x, (explo α H κ).used x ↔ κ ∈ visT α ∅ x :=
    (hM d n lam r p hd1 hlam hr' hp' α).mono fun κ h => h.2.1
  have hfar : ∀ t x y, MeasurableSet {κ | (explo α H κ).far t x y} := fun t x y =>
    (hmeas d n H t α x y ∅).1
  have hnear : ∀ t A, MeasurableSet {κ | (explo α H κ).near t A} := fun t A =>
    (hmeas d n H t α 0 0 A).2.1
  have hU : ∀ A : Finset (Torus d n), MeasurableSet {κ | ∀ x ∈ A, (explo α H κ).used x} := by
    intro A
    have e : {κ | ∀ x ∈ A, (explo α H κ).used x} = ⋂ x ∈ A, {κ | (explo α H κ).near 0 {x}} := by
      ext κ
      simp [Exp.near, Exp.far]
    rw [e]
    exact Finset.measurableSet_biInter A fun x _ => hnear 0 {x}
  have hQ : ∀ A, Qf lam r p α A = μ.real {κ | ∀ x ∈ A, (explo α H κ).used x} := by
    intro A
    rw [← integral_indicator_one (hU A)]
    unfold Qf Lf
    refine integral_congr_ae (hused.mono fun κ h => ?_)
    simp only [Finset.prod_empty, mul_one]
    by_cases hA : ∀ x ∈ A, (explo α H κ).used x
    · rw [Set.indicator_of_mem (s := {κ | ∀ x ∈ A, (explo α H κ).used x}) hA]
      exact Finset.prod_eq_one fun i hi => Set.indicator_of_mem ((h i).1 (hA i hi)) _
    · rw [Set.indicator_of_notMem (s := {κ | ∀ x ∈ A, (explo α H κ).used x}) hA]
      simp only [not_forall] at hA
      obtain ⟨i, hi, hni⟩ := hA
      exact Finset.prod_eq_zero hi (Set.indicator_of_notMem (fun hc => hni ((h i).2 hc)) _)
  set f : Torus d n → Torus d n → ℝ := fun x y => μ.real {κ | (explo α H κ).far L x y} with hf
  set D : Finset (Torus d n) → ℝ := fun A =>
    Qf lam r p α A - μ.real {κ | (explo α H κ).near L A} with hDdef
  have hDdiff : ∀ A, D A = μ.real ({κ | ∀ x ∈ A, (explo α H κ).used x}
      \ {κ | (explo α H κ).near L A}) := by
    intro A
    have hsub : {κ | (explo α H κ).near L A} ⊆ {κ | ∀ x ∈ A, (explo α H κ).used x} :=
      fun κ h => h.1
    rw [measureReal_sdiff hsub (hnear L A)]
    simp only [hDdef, hQ]
  have hD0 : ∀ A, 0 ≤ D A := fun A => (hDdiff A).symm ▸ measureReal_nonneg
  have hD : ∀ A, D A ≤ ∑ x ∈ A, ∑ y ∈ A, f x y := by
    intro A
    have hsub : {κ | ∀ x ∈ A, (explo α H κ).used x} \ {κ | (explo α H κ).near L A}
        ⊆ ⋃ x ∈ A, ⋃ y ∈ A, {κ | (explo α H κ).far L x y} := by
      rintro κ ⟨h1, h2⟩
      by_contra h
      refine h2 ⟨h1, fun x hx y hy hxy => h ?_⟩
      exact Set.mem_biUnion hx (Set.mem_biUnion hy hxy)
    rw [hDdiff]
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le A _).trans
        (Finset.sum_le_sum fun x _ => measureReal_biUnion_finset_le A _))
  have hDpair : ∀ v e, D {v, tstep v e} = f v (tstep v e) := by
    intro v e
    have hne : v ≠ tstep v e := (LowerCut.pat_tstep_ne v e).symm
    rw [hDdiff]
    refine congrArg μ.real (Set.ext fun κ => ⟨?_, fun h => ?_⟩)
    · rintro ⟨h1, h2⟩
      by_contra h
      refine h2 ⟨h1, fun x hx y hy hxy => h ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy.1
      · exact hxy
      · exact far_comm hxy
      · exact absurd rfl hxy.1
    · obtain ⟨-, a, b, ha, hb, -⟩ := id h
      refine ⟨fun x hx => ?_, fun hn => hn.2 v (Finset.mem_insert_self _ _) (tstep v e)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact LowerCut.used_of_first ha
      · exact LowerCut.used_of_first hb
  have hQfar : ∀ ℓ, Qfar lam r p α H ℓ L = ∑ x, ∑ y, (walkT d n ^ ℓ) x y * f x y := by
    intro ℓ
    have hi : ∀ x y, Integrable
        (fun κ => (walkT d n ^ ℓ) x y * ind {κ | (explo α H κ).far L x y} κ) μ :=
      fun x y => ((integrable_const (1 : ℝ)).indicator (hfar L x y)).const_mul _
    unfold Qfar
    rw [← hμ, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => hi x y]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_const_mul]
    exact congrArg _ (integral_indicator_one (hfar L x y))
  have hadj : Bsum lam r p α - ∑ v : Torus d n, ∑ e : Fin d × Bool,
        μ.real {κ | (explo α H κ).near L {v, tstep v e}} = 2 * d * Qfar lam r p α H 1 L := by
    have h : ∀ v : Torus d n, ∑ e : Fin d × Bool, D {v, tstep v e}
        = 2 * d * ∑ y, walkT d n v y * f v y := fun v => by
      simp only [hDpair]
      exact sum_steps hd1 v (f v)
    rw [hQfar 1, pow_one, Finset.mul_sum]
    simp only [← h, hDdef, Finset.sum_sub_distrib, Bsum]
  have hpat : patSum lam r p τ α Ps - (Ps.map fun P => ev P.2 r p τ *
        ∑ e : Place P.1 d n, μ.real {κ | (explo α H κ).near L (P.1.img e)}).sum
      = (Ps.map fun P => ev P.2 r p τ * ∑ e : Place P.1 d n, D (P.1.img e)).sum := by
    unfold patSum
    clear hker
    induction Ps with
    | nil => simp
    | cons P Ps ih =>
      have e1 : ∑ e : Place P.1 d n, D (P.1.img e) = ∑ e : Place P.1 d n, Qf lam r p α (P.1.img e)
          - ∑ e : Place P.1 d n, μ.real {κ | (explo α H κ).near L (P.1.img e)} :=
        Finset.sum_sub_distrib _ _
      simp only [List.map_cons, List.sum_cons]
      rw [e1]
      linear_combination ih
  have hsum : bCoef lam p z * τ ^ 3 * Bsum lam r p α + patSum lam r p τ α Ps
        - nearAll lam r p τ z α H L Ps
        - bCoef lam p z * τ ^ 3 * (2 * d * Qfar lam r p α H 1 L)
      = (Ps.map fun P => ev P.2 r p τ * ∑ e : Place P.1 d n, D (P.1.img e)).sum := by
    unfold nearAll
    rw [← hμ]
    linear_combination (bCoef lam p z * τ ^ 3) * hadj + hpat
  have hstep : ∀ x y, patKer r p τ Ps x y * f x y
      ≤ ∑ ℓ ∈ Finset.Icc 1 L₀, C₀ * τ ^ 3 * ((walkT d n ^ ℓ) x y * f x y) := by
    intro x y
    by_cases h : x = y
    · have h0 : f x y = 0 := by
        have e : {κ : KEnvV (Torus d n) d | (explo α H κ).far L x y} = ∅ :=
          Set.eq_empty_of_forall_notMem fun κ hk => hk.1 h
        simp only [hf, e, measureReal_empty]
      simp [h0]
    · have h' := mul_le_mul_of_nonneg_right (hker x y h)
        (show 0 ≤ f x y from measureReal_nonneg)
      rw [mul_assoc (C₀ * τ ^ 3), Finset.sum_mul, Finset.mul_sum] at h'
      exact h'
  rw [hsum]
  refine (pat_bound r p τ D f hD0 hD Ps).trans ((Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun y _ => hstep x y).trans_eq ?_)
  simp only [hQfar, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

end ArwHighDim.Seeded.Lower
