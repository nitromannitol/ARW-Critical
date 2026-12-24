/-
Helpers used by more than one file, or general enough to be: indicator matrices with a small weight,
measurability of the elementary events, the terms of `Phic` as monomials (l.327 and l.380-384), a
Taylor lemma, single bits and the tilt, tuples of families, cubes, and the matrix without arrows.
-/
import HighDim.Pieces
import ArwStacks.AllMeasurable
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Probability.ProductMeasure

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

section
variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}

/-! ### Indicator matrices -/

omit [Fintype V] in
/-- The indicator matrix with weight `y` is `y` times the one with weight one. -/
theorem ind_eq_smul (E : Finset (V × V)) (y : ℝ) : ind E y = y • ind E 1 := by
  ext i j
  by_cases h : (i, j) ∈ E <;> simp [ind, h]

/-- A small weight gives a sub-stochastic matrix. -/
theorem sub_ind (E : Finset (V × V)) (y : ℝ) (hy : 0 ≤ y)
    (hy1 : (Fintype.card V : ℝ) * y ≤ 1) : Sub (ind E y) := by
  constructor
  · intro i j
    simp only [ind, Matrix.of_apply]
    split_ifs
    exacts [hy, le_rfl]
  · intro i
    refine le_trans (Finset.sum_le_sum fun j _ => show ind E y i j ≤ y from ?_) ?_
    · simp only [ind, Matrix.of_apply]
      split_ifs
      exacts [le_rfl, hy]
    · simpa using hy1

/-! ### Probability and measurability -/

omit [Fintype V] [DecidableEq V] in
/-- The law of the bits is a probability measure. -/
theorem isProbability_bitsT (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (t : ℝ) : IsProbabilityMeasure (bitsT (V := V) β t) := by
  unfold bitsT
  infer_instance

omit [DecidableEq V] in
/-- The law of the stacks is a probability measure. -/
theorem isProbability_mu (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (x : Matrix V V ℝ) (t : ℝ) : IsProbabilityMeasure (mu β x t) := by
  unfold mu Net.law Net.dirLaw bitsT
  infer_instance

/-- An elementary event is measurable. -/
theorem measurableSet_Elem (S : Spec V ℓ) : MeasurableSet (Elem S) := by
  have h : Elem S = ⋂ a ∈ S.1,
      ((fun ω : Env fun _ : V => Letter V => ω.1 a.1 (-(a.2.1.val : ℤ))) ⁻¹'
        {(some a.2.2 : Option V)}) ∩
      ((fun ω : Env fun _ : V => Letter V => (ω.2 a.1 (-(nin S.1 a.1 : ℤ)), ω.2 a.1 0)) ⁻¹'
        {p : Bool × Bool | (a.2.1.val : ℤ) <
          (nin S.1 a.1 : ℤ) + (if p.1 then 1 else 0) - (if p.2 then 1 else 0)}) := by
    ext ω
    simp only [Elem, rr, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
    exact Iff.rfl
  rw [h]
  refine MeasurableSet.biInter S.1.countable_toSet fun a _ => MeasurableSet.inter ?_ ?_
  · refine (measurableSet_singleton (α := Letter V) _).preimage ?_
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  · refine (MeasurableSet.of_discrete).preimage (Measurable.prodMk ?_ ?_)
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)

/-! ### Events and tuples -/

/-- A specification has a vertex. -/
theorem sverts_nonempty (S : Spec V ℓ) : (sverts S.1).Nonempty := by
  obtain ⟨a, ha⟩ := S.2.nonempty
  exact ⟨a.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)⟩

/-- The slots of a family are the slots of its members. -/
theorem mem_slots (F : Finset (Spec V ℓ)) (a : Slot V ℓ) :
    a ∈ slots F ↔ ∃ S ∈ F, a ∈ S.1 := by
  simp [slots]

/-- The vertices of a family are the vertices of its members. -/
theorem mem_fverts {F : Finset (Spec V ℓ)} {v : V} : v ∈ fverts F ↔ ∃ S ∈ F, v ∈ sverts S.1 := by
  simp only [fverts, slots, sverts, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro (⟨a, ⟨S, hS, ha⟩, rfl⟩ | ⟨a, ⟨S, hS, ha⟩, rfl⟩)
    · exact ⟨S, hS, Or.inl ⟨a, ha, rfl⟩⟩
    · exact ⟨S, hS, Or.inr ⟨a, ha, rfl⟩⟩
  · rintro ⟨S, hS, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩⟩
    · exact Or.inl ⟨a, ⟨S, hS, ha⟩, rfl⟩
    · exact Or.inr ⟨a, ⟨S, hS, ha⟩, rfl⟩

/-- The union of a tuple, one entry at a time. -/
theorem tunion_cons (F : Finset (Spec V ℓ)) (τ : List (Finset (Spec V ℓ))) :
    tunion (F :: τ) = F ∪ tunion τ := rfl

/-- A tuple has at most `tslots` distinct slots. -/
theorem card_slots_tunion_le (τ : List (Finset (Spec V ℓ))) :
    (slots (tunion τ)).card ≤ tslots τ := by
  induction τ with
  | nil => simp [tunion, slots, tslots]
  | cons F τ ih =>
    have h : slots (tunion (F :: τ)) = slots F ∪ slots (tunion τ) := by
      have h0 : tunion (F :: τ) = F ∪ tunion τ := rfl
      ext a
      simp only [h0, mem_slots, Finset.mem_union, or_and_right, exists_or]
    have h2 : tslots (F :: τ) = (slots F).card + tslots τ := by simp [tslots]
    rw [h, h2]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)

/-! ### The terms of `Phic` as monomials -/

/-- The edges used by a family of specifications. -/
noncomputable def usedEdges (F : Finset (Spec V ℓ)) : Finset (V × V) :=
  (slots F).image fun a => (a.1, a.2.2)

/-- No two specifications of the family ask for different letters in one slot. -/
def Consistent (F : Finset (Spec V ℓ)) : Prop :=
  ∀ a ∈ slots F, ∀ b ∈ slots F, a.1 = b.1 → a.2.1 = b.2.1 → a.2.2 = b.2.2

/-- The weight of a family which is consistent and uses edges of `E` only. -/
noncomputable def edgeWt (β : ℝ → Measure (ℤ → Bool)) (t : ℝ) (E : Finset (V × V))
    (F : Finset (Spec V ℓ)) : ℝ :=
  if Consistent F ∧ usedEdges F ⊆ E then bitP β F t else 0

/-- With weight `y` on the edges of `E`, an intersection of elementary events is a
monomial in `y`. -/
theorem probI_ind (hFa : Factorization) (β : ℝ → Measure (ℤ → Bool))
    [∀ t, IsProbabilityMeasure (β t)] (E : Finset (V × V)) (y t : ℝ) (hsub : Sub (ind E y))
    (F : Finset (Spec V ℓ)) :
    probI β (ind E y) t F = edgeWt β t E F * y ^ (slots F).card := by
  rw [(hFa β V (ind E y) hsub t ℓ).1 F]
  unfold edgeWt
  by_cases hc : Consistent F
  · rw [ite_eq_left (show ∀ a ∈ slots F, ∀ b ∈ slots F, a.1 = b.1 → a.2.1 = b.2.1 → a.2.2 = b.2.2
      from hc)]
    by_cases hu : usedEdges F ⊆ E
    · rw [ite_eq_left ⟨hc, hu⟩, mul_comm]
      congr 1
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun a ha => ?_
      have : (a.1, a.2.2) ∈ E := hu (Finset.mem_image_of_mem (fun a => (a.1, a.2.2)) ha)
      simp [ind, this]
    · rw [ite_eq_right (fun h => hu h.2), zero_mul]
      obtain ⟨e, he, heE⟩ := Finset.not_subset.mp hu
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      rw [Finset.prod_eq_zero ha (by simp [ind, heE]), zero_mul]
  · rw [ite_eq_right (show ¬ ∀ a ∈ slots F, ∀ b ∈ slots F, a.1 = b.1 → a.2.1 = b.2.1 → a.2.2 = b.2.2
      from hc), ite_eq_right (fun h => hc h.1), zero_mul, zero_mul]

/-- Inclusion and exclusion for `Phic`. -/
theorem Phic_eq_sum (hVi : Violations) (β : ℝ → Measure (ℤ → Bool))
    [∀ t, IsProbabilityMeasure (β t)] (x : Matrix V V ℝ) (t : ℝ) :
    Phic β ℓ x t = ∑ F ∈ (Finset.univ : Finset (Spec V ℓ)).powerset,
      (-1 : ℝ) ^ F.card * probI β x t F := by
  have hbits : IsProbabilityMeasure (bitsT (V := V) β t) := by
    unfold bitsT; infer_instance
  have hdir : IsProbabilityMeasure (net x).dirLaw := by
    unfold Net.dirLaw; infer_instance
  have hprob : IsProbabilityMeasure (mu (V := V) β x t) := by
    unfold mu Net.law; infer_instance
  set μ := mu (V := V) β x t with hμ
  have hPhic : Phic β ℓ x t = μ.real (avoid (Finset.univ : Finset (Spec V ℓ))) := by
    unfold Phic
    rw [hVi V x ℓ]
    rfl
  have hcompl : avoid (Finset.univ : Finset (Spec V ℓ))
      = (⋃ S ∈ (Finset.univ : Finset (Spec V ℓ)), Elem S)ᶜ := by
    simp only [avoid, Set.compl_iUnion]
  have hU : MeasurableSet (⋃ S ∈ (Finset.univ : Finset (Spec V ℓ)), Elem S) :=
    Finset.measurableSet_biUnion _ fun S _ => measurableSet_Elem S
  have h0 : probI β x t (∅ : Finset (Spec V ℓ)) = 1 := by
    have : inter (∅ : Finset (Spec V ℓ)) = Set.univ := by simp [inter]
    unfold probI
    rw [this, ← hμ, measure_univ, ENNReal.toReal_one]
  rw [hPhic, hcompl, probReal_compl_eq_one_sub hU,
    measureReal_biUnion_eq_sum_powerset (fun S _ => measurableSet_Elem S),
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Spec V ℓ)).powerset
      (fun F => F.Nonempty) (fun F => (-1 : ℝ) ^ F.card * probI β x t F)]
  have hempty : (Finset.univ : Finset (Spec V ℓ)).powerset.filter (fun F => ¬ F.Nonempty)
      = {∅} := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.not_nonempty_iff_eq_empty, Finset.mem_singleton]
  rw [hempty, Finset.sum_singleton, h0, Finset.card_empty, pow_zero, one_mul, sub_eq_add_neg,
    add_comm, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [pow_succ, mul_neg_one, neg_mul, neg_neg]
  rfl

/-! ### A function which is small to high order -/

/-- A function which is `O(y^(n+1))` on the right of `0` has no derivative of order `n` there. -/
theorem iteratedDeriv_eq_zero_of_le_pow (H : ℝ → ℝ) (n : ℕ) (hH : ContDiffAt ℝ n H 0) (K δ : ℝ)
    (hδ : 0 < δ) (hb : ∀ y ∈ Set.Icc 0 δ, |H y| ≤ K * y ^ (n + 1)) :
    iteratedDeriv n H 0 = 0 := by
  obtain ⟨u, hu, hcu⟩ := hH.contDiffOn le_rfl (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
  set r := min δ (ε / 2) with hr
  have hr0 : 0 < r := lt_min hδ (by linarith)
  have hsub : Set.Icc (0 : ℝ) r ⊆ u := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
    exact lt_of_le_of_lt (le_trans hy.2 (min_le_right _ _)) (by linarith)
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) r := ⟨le_rfl, hr0.le⟩
  have hT := taylor_isLittleO (convex_Icc (0 : ℝ) r) h0 (hcu.mono hsub)
  set a : ℕ → ℝ := fun k => iteratedDerivWithin k H (Set.Icc 0 r) 0 / k.factorial with ha
  have hP : ∀ y, taylorWithinEval H n (Set.Icc 0 r) 0 y
      = ∑ k ∈ Finset.range (n + 1), a k * y ^ k := by
    intro y
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ha, sub_zero, smul_eq_mul]
    ring
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 r] 0 := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT hr0]
    exact nhdsWithin_mono _ Set.Ioc_subset_Icc_self
  have hId : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hHo : Tendsto (fun y => H y / y ^ n) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun y => K * y) ?_ (by simpa using hId.const_mul K)
    filter_upwards [Ioo_mem_nhdsGT hr0] with y hy
    have hy0 : 0 < y := hy.1
    have h := hb y ⟨hy0.le, le_trans hy.2.le (min_le_left _ _)⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hy0 n), div_le_iff₀ (pow_pos hy0 n)]
    calc |H y| ≤ K * y ^ (n + 1) := h
      _ = K * y * y ^ n := by ring
  have hPo : Tendsto (fun y => (∑ k ∈ Finset.range (n + 1), a k * y ^ k) / y ^ n)
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun y => (H y - taylorWithinEval H n (Set.Icc 0 r) 0 y) / y ^ n)
        (𝓝[>] 0) (𝓝 0) := by
      have := (hT.mono hle).tendsto_div_nhds_zero
      simpa only [sub_zero] using this
    have h2 := hHo.sub h1
    rw [sub_zero] at h2
    refine h2.congr fun y => ?_
    rw [hP]; ring
  have hzero : ∀ k, k ≤ n → a k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have h1 : Tendsto (fun y : ℝ => ∑ j ∈ Finset.range (n + 1), a j * y ^ (j - k))
          (𝓝[>] 0) (𝓝 (∑ j ∈ Finset.range (n + 1), a j * (0 : ℝ) ^ (j - k))) :=
        tendsto_finsetSum _ fun j _ => (hId.pow _).const_mul _
      have h2 : ∑ j ∈ Finset.range (n + 1), a j * (0 : ℝ) ^ (j - k) = a k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j hj hjk
          rcases lt_or_gt_of_ne hjk with h | h
          · rw [ih j h (by omega), zero_mul]
          · rw [zero_pow (by omega), mul_zero]
        · intro h
          exact absurd (Finset.mem_range.mpr (by omega)) h
      have h3 : Tendsto (fun y : ℝ => ∑ j ∈ Finset.range (n + 1), a j * y ^ (j - k))
          (𝓝[>] 0) (𝓝 (0 * (0 : ℝ) ^ (n - k))) := by
        refine (hPo.mul (hId.pow (n - k))).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hy0 : y ≠ 0 := ne_of_gt hy
        rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero n hy0), Finset.sum_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases lt_or_ge j k with h | h
        · rw [ih j h (by omega)]; ring
        · rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
          congr 2
          omega
      rw [h2] at h1
      rw [zero_mul] at h3
      exact tendsto_nhds_unique h1 h3
  have han := hzero n le_rfl
  have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hr0) hH h0]
  exact (div_eq_zero_iff.mp han).resolve_right hfac

/-! ### One bit and the tilt -/

/-- The mass of the value `b` of a bit with mean `x`. -/
noncomputable def bitMass (x : ℝ) (b : Bool) : ℝ := if b then x else 1 - x

/-- The law of one coin. -/
theorem coin_toReal {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (b : Bool) :
    ((coin x).toMeasure {b}).toReal = if b then x else 1 - x := by
  have hm : min (ENNReal.ofReal x) 1 = ENNReal.ofReal x :=
    min_eq_left (ENNReal.ofReal_le_one.2 h1)
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  cases b
  · show (1 - min (ENNReal.ofReal x) 1).toReal = 1 - x
    rw [hm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h0, ENNReal.toReal_ofReal (by linarith)]
  · show (min (ENNReal.ofReal x) 1).toReal = x
    rw [hm, ENNReal.toReal_ofReal h0]

/-- No tilt at `t = 0`. -/
theorem tilt_zero (s : ℝ) : tilt s 0 = s := by
  unfold tilt
  rw [Real.exp_zero, mul_one, sub_add_cancel, div_one]

/-- The tilted mean lies in `[0, 1]`. -/
theorem tilt_mem {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (t : ℝ) :
    0 ≤ tilt s t ∧ tilt s t ≤ 1 := by
  have he := Real.exp_pos t
  have hd : 0 < 1 - s + s * Real.exp t := add_pos (by linarith) (mul_pos hs he)
  exact ⟨div_nonneg (mul_pos hs he).le hd.le, (div_le_one hd).2 (by linarith)⟩

/-! ### One row of the step matrix -/

omit [DecidableEq V] in
/-- For a sub-probability row, the law of one letter gives the site `j` the weight `r j`. -/
theorem rowPMF_some {r : V → ℝ} (h0 : ∀ k, 0 ≤ r k) (h1 : ∑ k, r k ≤ 1) (j : V) :
    rowPMF r (some j) = ENNReal.ofReal (r j) := by
  simp [rowPMF, h0, h1]
  exact PMF.ofFintype_apply (α := Option V) _ (some j)

/-! ### Cubes -/

/-- Almost every site of a large cube is the base of a translate, inside the cube, of a given
bounded pattern. -/
theorem tendsto_translates {d : ℕ} {ι : Type*} (g : ι → Site d) (B : ℕ)
    (hg : ∀ i j, |g i j| ≤ (B : ℤ)) :
    Tendsto (fun w : ℕ => (((cube d w).filter fun x => ∀ i, x + g i ∈ cube d w).card : ℝ)
      / (w : ℝ) ^ d) atTop (𝓝 1) := by
  have hlow : Tendsto (fun w : ℕ => (1 - 2 * (B : ℝ) / w) ^ d) atTop (𝓝 1) := by
    have h : Tendsto (fun w : ℕ => 1 - 2 * (B : ℝ) / w) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
    simpa using h.pow d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 * B + 1)] with w hw
    have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    have hsub : (Fintype.piFinset fun _ : Fin d => Finset.Ico (B : ℤ) ((w : ℤ) - B)) ⊆
        (cube d w).filter fun x => ∀ i, x + g i ∈ cube d w := by
      intro x hx
      rw [Fintype.mem_piFinset] at hx
      simp only [cube, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico, Pi.add_apply]
      refine ⟨fun j => ?_, fun i j => ?_⟩
      · have := Finset.mem_Ico.mp (hx j); omega
      · have := Finset.mem_Ico.mp (hx j); have := abs_le.mp (hg i j); omega
    have hcard := Finset.card_le_card hsub
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Ico] at hcard
    have htoNat : ((w : ℤ) - B - B).toNat = w - 2 * B := by omega
    rw [htoNat] at hcard
    have hc : (1 - 2 * (B : ℝ) / w) = ((w - 2 * B : ℕ) : ℝ) / w := by
      rw [Nat.cast_sub (by omega)]; push_cast; field_simp
    rw [hc, div_pow]
    gcongr
    exact_mod_cast hcard
  · filter_upwards [eventually_ge_atTop 1] with w hw
    have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
    rw [div_le_one (pow_pos hw0 d)]
    have h := Finset.card_filter_le (cube d w) fun x => ∀ i, x + g i ∈ cube d w
    have hc : (cube d w).card = w ^ d := by simp [cube, Fintype.card_piFinset]
    rw [hc] at h
    exact_mod_cast h

/-! ### The matrix without arrows -/

omit [DecidableEq V] in
/-- Without arrows every letter is the sink. -/
theorem rowPMF_zero_compl : (rowPMF (0 : V → ℝ)).toMeasure {a : Letter V | a = none}ᶜ = 0 := by
  rw [PMF.toMeasure_apply_eq_zero_iff _ (MeasurableSet.of_discrete), Set.disjoint_left]
  intro a ha hn
  cases a with
  | none => exact hn rfl
  | some j =>
    refine ha ?_
    have h : (∀ j : V, (0 : ℝ) ≤ (0 : V → ℝ) j) ∧ ∑ j, (0 : V → ℝ) j ≤ 1 := by simp
    unfold rowPMF
    exact (congrArg (fun p : PMF (Letter V) => p (some j)) (dite_eq_left h)).trans
      ENNReal.ofReal_zero

omit [DecidableEq V] in
/-- Without arrows no vector can be taken back. -/
theorem phi_zero (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)] (t : ℝ) :
    Phi β (0 : Matrix V V ℝ) t = 1 := by
  have : IsProbabilityMeasure (bitsT (V := V) β t) := by unfold bitsT; infer_instance
  have hdir : ∀ᵐ e ∂(net (0 : Matrix V V ℝ)).dirLaw, ∀ i k, e i k = (none : Option V) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => ?_
    have h1 := (measurePreserving_eval_infinitePi (fun i : V => Measure.infinitePi fun _ : ℤ =>
      ((net (0 : Matrix V V ℝ)).p i).toMeasure) i)
    have h2 := (measurePreserving_eval_infinitePi
      (fun _ : ℤ => ((net (0 : Matrix V V ℝ)).p i).toMeasure) k)
    have h := (h2.comp h1).quasiMeasurePreserving
    refine h.ae (p := fun a => a = none) ?_
    exact ae_iff.mpr (rowPMF_zero_compl (V := V))
  have hG : ∀ᵐ ω ∂mu β (0 : Matrix V V ℝ) t, ω ∈ (net (0 : Matrix V V ℝ)).Gev := by
    have h := (Measure.quasiMeasurePreserving_fst (μ := (net (0 : Matrix V V ℝ)).dirLaw)
      (ν := bitsT (V := V) β t)).ae hdir
    refine h.mono fun ω hω w hw => ?_
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
    refine ⟨j, ?_⟩
    have harr : ∀ y : V → ℤ, (net (0 : Matrix V V ℝ)).arr ω.1 y j = 0 := by
      intro y
      refine Finset.sum_eq_zero fun i _ => ?_
      have hn : ∀ k, ω.1 i k ∉ {a : Letter V | (net (0 : Matrix V V ℝ)).head i a = some j} := by
        intro k hk
        have h2 : ω.1 i k = some j := hk
        exact Option.some_ne_none j (h2.symm.trans (hω i k))
      unfold ArwStacks.count
      simp only [hn, ite_false, Finset.sum_const_zero, sub_zero]
    rw [harr]
    have : w j ≠ 0 := hj
    omega
  have hprob : IsProbabilityMeasure (mu β (0 : Matrix V V ℝ) t) := by
    unfold mu Net.law Net.dirLaw; infer_instance
  have h1 : mu β (0 : Matrix V V ℝ) t (net (0 : Matrix V V ℝ)).Gev = 1 :=
    (measure_congr (Filter.eventuallyEqSet_univ.mpr hG)).trans measure_univ
  unfold Phi
  rw [h1, ENNReal.toReal_one]

/-- The mean occupation without arrows. -/
theorem meanW_zero (hT : TiltIdentity) {lam : ℝ} (hlam : 0 < lam) :
    meanW lam (0 : Matrix V V ℝ) = lam / (1 + lam) * Fintype.card V := by
  set s := lam / (1 + lam) with hs
  have hgood : Good (0 : Matrix V V ℝ) := ⟨⟨fun _ _ => le_rfl, fun i => by simp⟩, fun _ => rfl,
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun n hn => (zero_pow (by omega)).symm⟩)⟩
  set L := ArwMonotonicity.law ⟨(0 : Matrix V V ℝ), fun _ => lam⟩ (fun _ => 1) with hL
  have hid : (fun t => ∑ y : V → Bool, L y * Real.exp (t * occ y))
      = fun t => (1 - s + s * Real.exp t) ^ Fintype.card V := by
    funext t
    have h : Phi (arwSite s) (0 : Matrix V V ℝ) t * (1 - s + s * Real.exp t) ^ Fintype.card V
        = (1 - (0 : Matrix V V ℝ)).det * ∑ y : V → Bool, L y * Real.exp (t * occ y) :=
      hT V 0 hgood lam hlam t
    rw [phi_zero, one_mul, sub_zero, Matrix.det_one, one_mul] at h
    exact h.symm
  have h1 : HasDerivAt (fun t => ∑ y : V → Bool, L y * Real.exp (t * occ y))
      (∑ y, L y * (occ y : ℝ)) 0 := by
    refine HasDerivAt.fun_sum fun y _ => ?_
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (occ y : ℝ)).exp).const_mul (L y)
  have h2 : HasDerivAt (fun t => (1 - s + s * Real.exp t) ^ Fintype.card V)
      (s * Fintype.card V) 0 := by
    have := (((Real.hasDerivAt_exp 0).const_mul s).const_add (1 - s)).pow (Fintype.card V)
    exact this.congr_deriv (by simp [mul_comm])
  rw [hid] at h1
  exact h1.unique h2

/-- No coefficient of positive degree without edges. -/
theorem kappa_empty (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) : kappa lam n (∅ : Finset (V × V)) = 0 := by
  unfold kappa
  rw [Finset.powerset_empty, Finset.sum_singleton]
  have h : (fun y : ℝ => meanW lam (ind (∅ : Finset (V × V)) y))
      = fun _ => meanW lam (0 : Matrix V V ℝ) := by
    funext y
    congr 1
  rw [h]
  unfold coef
  simp [iteratedDerivWithin_const, show n ≠ 0 by omega]

end

/-- The coefficient of degree zero is the value at `0`. -/
theorem coef_zero (f : ℝ → ℝ) : coef f 0 = f 0 := by
  simp [coef]

/-- Adding a constant changes the coefficient of degree zero only. -/
theorem coef_const_add (c : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    coef (fun y => c + g y) n = (if n = 0 then c else 0) + coef g n := by
  unfold coef
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [iteratedDerivWithin_const_add hn, ite_eq_right hn.ne', zero_add]

end ArwHighDim
