import ArwDensity.Means
import ArwDensity.PoissonInput
import ArwDensity.FamilyPoisson
import ArwDensity.Counting
import ArwDensity.Invisible
/-
Activated random walk above the threshold: the laws from Poisson input have the same local limit
as the wired laws, so the limit density is at most the mean of the input.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

variable {d : ℕ} {lam : ℝ}

/-! ### Patterns read on `ℤ^d`, sites outside `V` vacant -/

/-- The pattern on `V`, extended by vacant sites. -/
def patExt (V : Finset (Site d)) (y : V → Bool) (z : Site d) : Bool :=
  if h : z ∈ V then y ⟨z, h⟩ else false

/-- The indicator that all sites of `T` are occupied. -/
noncomputable def allOcc (V T : Finset (Site d)) (y : V → Bool) : ℝ :=
  ∏ t ∈ T, if patExt V y t = true then 1 else 0

lemma allOcc_eq_ite (V T : Finset (Site d)) (y : V → Bool) :
    allOcc V T y = if ∀ t ∈ T, patExt V y t = true then 1 else 0 := by
  unfold allOcc
  rw [Finset.prod_boole]

lemma allOcc_monotone (V T : Finset (Site d)) : Monotone (allOcc V T) := by
  intro y y' h
  refine Finset.prod_le_prod₀ (fun t _ => by split <;> norm_num) fun t _ => ?_
  by_cases ht : patExt V y t = true
  · have ht' : patExt V y' t = true := by
      unfold patExt at ht ⊢
      by_cases hv : t ∈ V
      · rw [dite_eq_left hv] at ht ⊢
        exact Bool.le_iff_imp.mp (h ⟨t, hv⟩) ht
      · rw [dite_eq_right hv] at ht
        exact absurd ht Bool.false_ne_true
    rw [ite_eq_left ht, ite_eq_left ht']
  · rw [ite_eq_right ht]
    split <;> norm_num

lemma allOcc_mem (V T : Finset (Site d)) (y : V → Bool) :
    0 ≤ allOcc V T y ∧ allOcc V T y ≤ 1 := by
  rw [allOcc_eq_ite]
  split <;> norm_num

/-- The mean of `allOcc` is the probability of a cylinder. -/
lemma cylP_allTrue (V T : Finset (Site d)) (p : (V → Bool) → ℝ) :
    cylP d V T p (fun _ => true) = ∑ y, allOcc V T y * p y := by
  unfold cylP
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h : (∀ w : T, (if h : (w : Site d) ∈ V then y ⟨w, h⟩ else false) = true)
      ↔ ∀ t ∈ T, patExt V y t = true :=
    ⟨fun H t ht => H ⟨t, ht⟩, fun H w => H w w.2⟩
  rw [allOcc_eq_ite]
  by_cases c : ∀ t ∈ T, patExt V y t = true
  · rw [ite_eq_left (h.mpr c), ite_eq_left c, one_mul]
  · rw [ite_eq_right (mt h.mp c), ite_eq_right c, zero_mul]

/-- Inclusion-exclusion: every cylinder is a signed sum of events "all of `T` occupied". -/
lemma cylP_incl_excl (W : Finset (Site d)) (σ : W → Bool) :
    ∃ (A F : Finset (Site d)), ∀ (V : Finset (Site d)) (p : (V → Bool) → ℝ),
      cylP d V W p σ
        = ∑ S ∈ F.powerset, (-1) ^ S.card * ∑ y, allOcc V (A ∪ S) y * p y := by
  set A := (Finset.univ.filter fun w : W => σ w = true).map (Function.Embedding.subtype _)
    with hA
  set F := (Finset.univ.filter fun w : W => σ w = false).map (Function.Embedding.subtype _)
    with hF
  have memA : ∀ t, t ∈ A ↔ ∃ h : t ∈ W, σ ⟨t, h⟩ = true := fun t => by simp [hA]
  have memF : ∀ t, t ∈ F ↔ ∃ h : t ∈ W, σ ⟨t, h⟩ = false := fun t => by simp [hF]
  have disj : ∀ S ∈ F.powerset, Disjoint A S := by
    intro S hS
    refine Finset.disjoint_left.mpr fun t htA htS => ?_
    obtain ⟨h1, e1⟩ := (memA t).mp htA
    obtain ⟨h2, e2⟩ := (memF t).mp (Finset.mem_powerset.mp hS htS)
    rw [e1] at e2
    exact Bool.noConfusion e2
  refine ⟨A, F, fun V p => ?_⟩
  set a : (V → Bool) → Site d → ℝ := fun y t => if patExt V y t = true then 1 else 0 with ha
  have key : ∀ y : V → Bool,
      (if ∀ w : W, patExt V y w = σ w then (1 : ℝ) else 0)
        = ∑ S ∈ F.powerset, (-1) ^ S.card * allOcc V (A ∪ S) y := by
    intro y
    have h1 : (∑ S ∈ F.powerset, (-1) ^ S.card * allOcc V (A ∪ S) y)
        = (∏ t ∈ A, a y t) * ∏ t ∈ F, (1 - a y t) := by
      have h2 : ∏ t ∈ F, (1 - a y t)
          = ∑ S ∈ F.powerset, (-1) ^ S.card * ∏ t ∈ S, a y t := by
        simp only [sub_eq_add_neg]
        rw [Finset.prod_one_add]
        exact Finset.sum_congr rfl fun S _ => Finset.prod_neg _
      rw [h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have h3 : allOcc V (A ∪ S) y = (∏ t ∈ A, a y t) * ∏ t ∈ S, a y t :=
        Finset.prod_union (disj S hS)
      rw [h3]
      ring
    rw [h1]
    by_cases c : ∀ w : W, patExt V y w = σ w
    · have e1 : ∏ t ∈ A, a y t = 1 := Finset.prod_eq_one fun t ht => by
        obtain ⟨h, e⟩ := (memA t).mp ht
        have : patExt V y t = true := (c ⟨t, h⟩).trans e
        simp [ha, this]
      have e2 : ∏ t ∈ F, (1 - a y t) = 1 := Finset.prod_eq_one fun t ht => by
        obtain ⟨h, e⟩ := (memF t).mp ht
        have : patExt V y t = false := (c ⟨t, h⟩).trans e
        simp [ha, this]
      rw [ite_eq_left c, e1, e2, one_mul]
    · rw [ite_eq_right c]
      obtain ⟨w, hw⟩ := not_forall.mp c
      cases hs : σ w with
      | true =>
        have hp : patExt V y w = false := by simpa [hs] using hw
        have : ∏ t ∈ A, a y t = 0 :=
          Finset.prod_eq_zero ((memA w).mpr ⟨w.2, hs⟩) (by simp [ha, hp])
        rw [this, zero_mul]
      | false =>
        have hp : patExt V y w = true := by simpa [hs] using hw
        have : ∏ t ∈ F, (1 - a y t) = 0 :=
          Finset.prod_eq_zero ((memF w).mpr ⟨w.2, hs⟩) (by simp [ha, hp])
        rw [this, mul_zero]
  unfold cylP
  rw [Finset.sum_filter]
  have h4 : ∀ y : V → Bool,
      (if ∀ w : W, (if h : (w : Site d) ∈ V then y ⟨w, h⟩ else false) = σ w then p y else 0)
        = ∑ S ∈ F.powerset, (-1) ^ S.card * (allOcc V (A ∪ S) y * p y) := by
    intro y
    have h5 : (∑ S ∈ F.powerset, (-1) ^ S.card * (allOcc V (A ∪ S) y * p y))
        = (∑ S ∈ F.powerset, (-1) ^ S.card * allOcc V (A ∪ S) y) * p y := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun S _ => (mul_assoc _ _ _).symm
    rw [h5, ← key y, ite_mul, one_mul, zero_mul]
    rfl
  simp only [h4]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm

/-! ### The wired law on `U` is below the law on `V` from any input occupying `U` -/

lemma wired_le_law (hd : 1 ≤ d) (hlam : 0 < lam) (U V : Finset (Site d)) (hUV : U ⊆ V)
    (h : V → ℕ) (hh : ∀ v : V, (v : Site d) ∈ U → 1 ≤ h v) (f : (U → Bool) → ℝ)
    (hf : Monotone f) :
    ∑ z, f z * wired d lam U z
      ≤ ∑ y, f (fun u => y ⟨u, hUV u.2⟩) * law (grid d lam V) h y := by
  have hN : Admissible (grid d lam V) := gridAdmissible d hd lam hlam V
  set U' := Finset.univ.filter (fun v : V => (v : Site d) ∈ U) with hU'
  let e : U ≃ U' :=
    { toFun := fun u => ⟨⟨u, hUV u.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
      invFun := fun w => ⟨w.1.1, (Finset.mem_filter.mp w.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hgrid := grid_relabel_restrict (lam := lam) U V e (fun _ => rfl)
  have hN' : Admissible ((grid d lam V).restrict U') := restrictAdmissible _ _ hN U'
  have s1 : ∑ z, f z * wired d lam U z
      = ∑ x : U' → Bool, f (x ∘ e) * law ((grid d lam V).restrict U') (fun _ => 1) x := by
    symm
    refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) _ _ fun x => ?_
    have hc : (Equiv.arrowCongr e.symm (Equiv.refl Bool)) x = x ∘ e := rfl
    have hl := law_relabel ((grid d lam V).restrict U') e (fun _ => 1) x
    rw [hgrid] at hl
    rw [hc]
    exact congrArg (f (x ∘ e) * ·) hl.symm
  have s2 := inputMonotonicity U' ((grid d lam V).restrict U') hN' (fun _ => 1)
    (fun u => h u) (fun u => hh u.1 (Finset.mem_filter.mp u.2).2)
    (fun x => f (x ∘ e)) (fun x x' hx => hf fun u => hx (e u))
  have s3 := domainMonotonicity V (grid d lam V) hN h U'
    (fun x => f (x ∘ e)) (fun x x' hx => hf fun u => hx (e u))
  have s4 : ∑ x : U' → Bool, f (x ∘ e) * marginal Subtype.val (law (grid d lam V) h) x
      = ∑ y, f (fun u => y ⟨u, hUV u.2⟩) * law (grid d lam V) h y := by
    unfold marginal
    simp only [Finset.mul_sum]
    rw [← Finset.sum_fiberwise Finset.univ (fun y : V → Bool => y ∘ (Subtype.val : U' → V))
      (fun y => f (fun u => y ⟨u, hUV u.2⟩) * law (grid d lam V) h y)]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y hy => ?_
    rw [← (Finset.mem_filter.mp hy).2]
    rfl
  rw [s1]
  exact s2.trans (s3.trans s4.le)

/-- The same averaged over the Poisson input, with one particle added at every site of `U`. -/
lemma wired_le_muAdd (hd : 1 ≤ d) (hlam : 0 < lam) (r : ℝ≥0) (U V T : Finset (Site d))
    (hUV : U ⊆ V) (hTU : T ⊆ U) :
    ∑ z, allOcc U T z * wired d lam U z
      ≤ ∑ y, allOcc V T y
          * muAdd d lam V r (fun v : V => if (v : Site d) ∈ U then 1 else 0) y := by
  set a : V → ℕ := fun v => if (v : Site d) ∈ U then 1 else 0 with ha
  have hprob := input_isProbability (V := V) r
  have hint : ∀ y : V → Bool,
      Integrable (fun ξ => allOcc V T y * law (grid d lam V) (ξ + a) y) (input r) := fun y =>
    (integrable_input r (fun ξ => law (grid d lam V) (ξ + a) y) 1
      (fun ξ => law_abs_le hd hlam V _ y)).const_mul _
  have h1 : ∑ y, allOcc V T y * muAdd d lam V r a y
      = ∫ ξ, ∑ y, allOcc V T y * law (grid d lam V) (ξ + a) y ∂input r := by
    rw [integral_finsetSum _ (fun y _ => hint y)]
    exact Finset.sum_congr rfl fun y _ => (integral_const_mul _ _).symm
  have h2 : ∀ ξ : V → ℕ, ∑ z, allOcc U T z * wired d lam U z
      ≤ ∑ y, allOcc V T y * law (grid d lam V) (ξ + a) y := by
    intro ξ
    refine (wired_le_law hd hlam U V hUV (ξ + a) (fun v hv => ?_) _
      (allOcc_monotone U T)).trans (le_of_eq ?_)
    · simp [ha, hv]
    · refine Finset.sum_congr rfl fun y _ => ?_
      refine congrArg (· * law (grid d lam V) (ξ + a) y) (Finset.prod_congr rfl fun t ht => ?_)
      have e : patExt U (fun u => y ⟨u, hUV u.2⟩) t = patExt V y t := by
        unfold patExt
        rw [dite_eq_left (hTU ht), dite_eq_left (hUV (hTU ht))]
      rw [e]
  rw [h1]
  refine le_trans (le_of_eq ?_) (integral_mono (integrable_const _)
    (integrable_finsetSum _ fun y _ => hint y) h2)
  rw [integral_const, probReal_univ, one_smul]

/-! ### The limit -/

/-- The events "all of `T` occupied" have the same limit under `mu` as under `wired`. -/
lemma tendsto_allOcc_mu (hd : 1 ≤ d) (hlam : 0 < lam) (r : ℝ≥0) (hr : 0 < r)
    (hmiss : Tendsto (fun n => missBox d lam r n) atTop (𝓝 0))
    (μ : Measure (Site d → Bool)) (hμ : IsWiredLimit d lam μ) (T : Finset (Site d)) :
    Tendsto (fun V => ∑ y, allOcc V T y * mu d lam V r y) atTop
      (𝓝 (μ.real {ω | ∀ w : T, ω w = true})) := by
  set L := μ.real {ω : Site d → Bool | ∀ w : T, ω w = true} with hL
  have hw : Tendsto (fun V => ∑ y, allOcc V T y * wired d lam V y) atTop (𝓝 L) :=
    (hμ.2.2 T (fun _ => true)).congr fun V => cylP_allTrue V T _
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hw' := Metric.tendsto_nhds.mp hw (ε / 4) (by positivity)
  obtain ⟨U, hU, hTU⟩ := (hw'.and (eventually_ge_atTop T)).exists
  replace hTU : T ⊆ U := hTU
  obtain ⟨R, hR⟩ := invisible_many hd hlam r hr hmiss (fun z => if z ∈ U then 1 else 0) U
    (fun z hz => ite_eq_right hz) (ε / 4) (by positivity)
  set V0 := U ∪ U.biUnion (fun x => (box d R).image (x + ·)) with hV0
  filter_upwards [hw', eventually_ge_atTop V0] with V hV hVV
  replace hVV : V0 ⊆ V := hVV
  have hUV : U ⊆ V := Finset.subset_union_left.trans hVV
  have far : ∀ x ∈ U, x ∈ V ∧ ∀ y ∈ box d R, x + y ∈ V := fun x hx =>
    ⟨hUV hx, fun y hy => hVV (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ hy⟩))⟩
  have up : ∑ y, allOcc V T y * mu d lam V r y ≤ ∑ y, allOcc V T y * wired d lam V y :=
    mu_le_wired hd hlam V r _ (allOcc_monotone V T)
  have low := wired_le_muAdd hd hlam r U V T hUV hTU
  have inv := hR V far (allOcc V T) (allOcc_mem V T)
  simp only [mul_sub, Finset.sum_sub_distrib] at inv
  rw [Real.dist_eq, abs_lt] at hU hV ⊢
  have inv' := abs_le.mp inv
  constructor
  · linarith [inv'.2, hU.1]
  · linarith [hV.2]

lemma mu_limit_of_miss (hd : 1 ≤ d) (hlam : 0 < lam) (r : ℝ≥0) (hr : 0 < r)
    (hmiss : Tendsto (fun n => missBox d lam r n) atTop (𝓝 0))
    (μ : Measure (Site d → Bool)) (hμ : IsWiredLimit d lam μ) :
    IsLocalLimit d (fun V => mu d lam V r) μ := by
  refine ⟨hμ.1, hμ.2.1, fun W σ => ?_⟩
  obtain ⟨A, F, h⟩ := cylP_incl_excl W σ
  have h1 : Tendsto (fun V => cylP d V W (mu d lam V r) σ) atTop
      (𝓝 (∑ S ∈ F.powerset, (-1) ^ S.card
        * μ.real {ω | ∀ w : (A ∪ S : Finset (Site d)), ω w = true})) :=
    (tendsto_finsetSum _ fun S _ =>
      (tendsto_allOcc_mu hd hlam r hr hmiss μ hμ (A ∪ S)).const_mul _).congr
        fun V => (h V _).symm
  have h2 : Tendsto (fun V => cylP d V W (wired d lam V) σ) atTop
      (𝓝 (∑ S ∈ F.powerset, (-1) ^ S.card
        * μ.real {ω | ∀ w : (A ∪ S : Finset (Site d)), ω w = true})) :=
    (tendsto_finsetSum _ fun S _ =>
      (((hμ.2.2 (A ∪ S) (fun _ => true)).congr fun V => cylP_allTrue V (A ∪ S) _).const_mul
        _)).congr fun V => (h V _).symm
  rw [tendsto_nhds_unique (hμ.2.2 W σ) h2]
  exact h1

lemma dens_le_of_miss (hd : 1 ≤ d) (hlam : 0 < lam) (r : ℝ≥0) (hr : 0 < r)
    (hmiss : Tendsto (fun n => missBox d lam r n) atTop (𝓝 0))
    (μ : Measure (Site d → Bool)) (hμ : IsWiredLimit d lam μ) : dens d μ ≤ r := by
  have h := mean_box (fun V => mu d lam V r) (family_mu hd hlam r) μ
    (mu_limit_of_miss hd hlam r hr hmiss μ hμ) hd
  refine le_of_tendsto' h fun n => ?_
  have hc : (0 : ℝ) < ((box d n).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, (origin d n).2⟩
  rw [div_le_iff₀ hc]
  exact meanCount_mu_le hd hlam (box d n) r

end ArwDensity
