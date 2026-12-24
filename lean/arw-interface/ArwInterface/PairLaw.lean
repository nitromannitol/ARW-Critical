/-
Convergence in law of `(S_n, B_n)` in the square of the little Hoelder space, from the increment
bounds and the convergence of the finite dimensional distributions.

The laws are tight by the Hoelder bounds and the compactness of the Hoelder balls, and every limit
of a subsequence has the finite dimensional distributions of the limit pair.
-/
import ArwInterface.Compact
import ArwInterface.SpatialPieces
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology unitInterval

namespace ArwInterface

open Process

/-! ### The little Hoelder space inside the continuous functions -/

lemma isLittleHolder_val {γ : ℝ} (h : LittleHolder γ) : IsLittleHolder γ h.1.1 := by
  unfold IsLittleHolder
  have e : holderQuot γ h.1.1 = h.1.2 := funext fun z => (h.2 z).symm
  rw [e]
  exact h.1.2.continuous

lemma toLittleHolder_val {γ : ℝ} (h : LittleHolder γ) : toLittleHolder γ h.1.1 = h := by
  unfold toLittleHolder
  rw [dite_eq_left (isLittleHolder_val h)]
  exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun z => (h.2 z).symm))

lemma val_toLittleHolder {γ : ℝ} {f : C(I, ℝ)} (hf : IsLittleHolder γ f) :
    (toLittleHolder γ f).1.1 = f := by
  unfold toLittleHolder
  rw [dite_eq_left hf]

lemma continuous_val (γ : ℝ) : Continuous fun h : LittleHolder γ => h.1.1 :=
  continuous_fst.comp continuous_subtype_val

lemma measurableEmbedding_val (hL : LittleHolderClosed) {γ : ℝ} (hγ : 0 < γ) :
    MeasurableEmbedding fun h : LittleHolder γ => h.1.1 := by
  have : CompleteSpace (LittleHolder γ) := (hL γ hγ).completeSpace_coe
  have : PolishSpace (LittleHolder γ) := inferInstance
  refine (continuous_val γ).measurableEmbedding fun a b e => ?_
  have e' : a.1.1 = b.1.1 := e
  rw [← toLittleHolder_val a, ← toLittleHolder_val b, e']

lemma measurable_toLittleHolder (hL : LittleHolderClosed) {γ : ℝ} (hγ : 0 < γ) :
    Measurable (toLittleHolder γ) := by
  have hj := measurableEmbedding_val hL hγ
  have hr : Set.range (fun h : LittleHolder γ => h.1.1) = {f | IsLittleHolder γ f} := by
    ext f
    constructor
    · rintro ⟨h, rfl⟩
      exact isLittleHolder_val h
    · intro hf
      exact ⟨toLittleHolder γ f, val_toLittleHolder hf⟩
  intro A hA
  have e : toLittleHolder γ ⁻¹' A = (fun h : LittleHolder γ => h.1.1) '' A ∪
      ((Set.range fun h : LittleHolder γ => h.1.1)ᶜ ∩
        (fun _ : C(I, ℝ) => (0 : LittleHolder γ)) ⁻¹' A) := by
    ext f
    rw [hr]
    by_cases hf : IsLittleHolder γ f
    · constructor
      · intro h
        exact Or.inl ⟨toLittleHolder γ f, h, val_toLittleHolder hf⟩
      · rintro (⟨h, hh, rfl⟩ | ⟨h, _⟩)
        · rw [Set.mem_preimage, toLittleHolder_val]
          exact hh
        · exact absurd hf h
    · have h0 : toLittleHolder γ f = 0 := by
        unfold toLittleHolder
        rw [dite_eq_right hf]
      constructor
      · intro h
        rw [Set.mem_preimage, h0] at h
        exact Or.inr ⟨hf, h⟩
      · rintro (⟨h, _, rfl⟩ | ⟨_, h⟩)
        · exact absurd (isLittleHolder_val h) hf
        · rw [Set.mem_preimage, h0]
          exact h
  rw [e]
  exact (hj.measurableSet_image.2 hA).union
    (hj.measurableSet_range.compl.inter (measurable_const hA))

/-! ### The random functions -/

lemma measurable_interp {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (v : ℕ → Ω → ℝ)
    (hv : ∀ i, Measurable (v i)) : Measurable fun ω => interp n fun i => v i ω := by
  refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
  simp only [interp, ContinuousMap.coe_mk]
  exact Finset.measurable_sum _ fun i _ => (hv i).mul_const _

lemma interp_apply_zero (n : ℕ) (y : ℕ → ℝ) : interp n y 0 = y 0 := by
  change ∑ i ∈ Finset.range (n + 2), y i * max 0 (1 - |((n : ℝ) + 1) * ((0 : I) : ℝ) - i|) = y 0
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    have h1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
    rw [Set.Icc.coe_zero, mul_zero, zero_sub, abs_neg, abs_of_nonneg (by linarith),
      max_eq_left (by linarith), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

lemma measurable_sNode {Φ : Process} (hΦ : Basic Φ) (n i : ℕ) :
    Measurable (sNode Φ n i) := by
  unfold sNode
  refine (Finset.measurable_sum _ fun j _ => ?_).div_const _
  have hF : Measurable fun q : ℕ × Φ.Ω n => ∑ k ∈ Finset.range q.1, Φ.sig n j k q.2 :=
    measurable_from_prod_countable_right fun k =>
      Finset.measurable_sum (Finset.range k) fun l _ => (hΦ n).2.2.1 j l
  have hM : Measurable (Φ.M n j) := hF.comp (((hΦ n).2.1 j).1.prodMk measurable_id)
  exact (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp hM

lemma measurable_bNode {Φ : Process} (hΦ : Basic Φ) (n i : ℕ) :
    Measurable (bNode Φ n i) := by
  unfold bNode
  refine (Finset.measurable_sum _ fun j _ => Measurable.sub_const ?_ _).div_const _
  have hH : Measurable (Φ.H n j) := by
    have e : Φ.H n j = fun ω => ∑ r ∈ Finset.range n, if Φ.X n r ω = j then 1 else 0 := by
      funext ω
      exact Finset.card_filter _ _
    rw [e]
    exact Finset.measurable_sum _ fun r _ => Measurable.ite
      (((hΦ n).2.1 r).2.1 (measurableSet_singleton j)) measurable_const measurable_const
  exact (measurable_from_top (f := fun z : ℕ => (z : ℝ))).comp hH

/-- Node values with `L^p` increments of order `((l - k) / L) ^ (1/2)` have interpolations whose
Hoelder constants are bounded in probability, uniformly in `n`. -/
lemma holder_tight_interp (hT : HolderTight) (hInc : InterpIncrement)
    (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (v : ∀ n, ℕ → Ω n → ℝ)
    (hv : ∀ n i, Measurable (v n i)) (hv0 : ∀ i ω, v 0 i ω = 0)
    (hb : ∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ k l : ℕ, k < l → l ≤ n + 1 →
      MemLp (fun ω => v n l ω - v n k ω) (ENNReal.ofReal p) (P n) ∧
        eLpNorm (fun ω => v n l ω - v n k ω) (ENNReal.ofReal p) (P n)
          ≤ ENNReal.ofReal (C * (((l : ℝ) - k) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)))
    (p γ₁ ε : ℝ) (hp : 2 < p) (hγ₁ : 0 < γ₁) (hγp : γ₁ < 1 / 2 - 1 / p) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, P n {ω | ∃ x y : I, K * |(x : ℝ) - y| ^ γ₁ <
      |interp n (fun i => v n i ω) x - interp n (fun i => v n i ω) y|} ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, h⟩ := hb p hp.le
  have hp0 : 0 < p := by linarith
  obtain ⟨K, hK, hKb⟩ := hT p γ₁ ((3 * C) ^ p) ε hp hγ₁ hγp (Real.rpow_nonneg (by linarith) _) hε
  refine ⟨K, hK, fun n => ?_⟩
  refine hKb (Ω n) (P n) (fun x ω => interp n (fun i => v n i ω) x)
    (fun x => ContinuousMap.measurable_iff_eval.1 (measurable_interp n (v n) (hv n)) x)
    (fun ω => (interp n fun i => v n i ω).continuous) fun x y => ?_
  have key : eLpNorm (fun ω => interp n (fun i => v n i ω) x - interp n (fun i => v n i ω) y)
      (ENNReal.ofReal p) (P n) ≤ ENNReal.ofReal (3 * C * |(x : ℝ) - y| ^ (1 / 2 : ℝ)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : (fun ω => interp 0 (fun i => v 0 i ω) x - interp 0 (fun i => v 0 i ω) y) = 0 := by
        funext ω
        have e : (fun i => v 0 i ω) = fun _ => (0 : ℝ) := funext fun i => hv0 i ω
        rw [e]
        simp [interp]
      rw [h0, eLpNorm_zero]
      exact zero_le
    · exact hInc (Ω n) (P n) (v n) n p C (by linarith) hC (hv n)
        (fun k l hkl hl => (h n hn k l hkl hl).2) x y
  have hm : ∀ z : I, Measurable fun ω => interp n (fun i => v n i ω) z := fun z =>
    ContinuousMap.measurable_iff_eval.1 (measurable_interp n (v n) (hv n)) z
  have hmd : AEStronglyMeasurable
      (fun ω => interp n (fun i => v n i ω) x - interp n (fun i => v n i ω) y) (P n) :=
    ((hm x).sub (hm y)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hmd,
    ENNReal.toReal_ofReal hp0.le] at key
  have key' := ENNReal.rpow_le_rpow key hp0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at key'
  have hd : 0 ≤ |(x : ℝ) - y| := abs_nonneg _
  have e1 : ∀ a : ℝ, ENNReal.ofReal (|a| ^ p) = ‖a‖ₑ ^ p := fun a => by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  have e2 : (ENNReal.ofReal (3 * C * |(x : ℝ) - y| ^ (1 / 2 : ℝ))) ^ p
      = ENNReal.ofReal ((3 * C) ^ p * |(x : ℝ) - y| ^ (p / 2)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hd _)) hp0.le,
      Real.mul_rpow (by linarith) (Real.rpow_nonneg hd _), ← Real.rpow_mul hd,
      one_div_mul_eq_div]
  simp_rw [e1]
  exact key'.trans_eq e2

/-! ### Measures on pairs of functions -/

/-- Two finite measures on pairs of functions with the same finite dimensional distributions are
equal. -/
lemma measure_pair_ext (ν ρ : Measure (C(I, ℝ) × C(I, ℝ))) [IsFiniteMeasure ν]
    [IsFiniteMeasure ρ]
    (h : ∀ (r : ℕ) (x : Fin r → I),
      ν.map (fun f l => (f.1 (x l), f.2 (x l))) = ρ.map (fun f l => (f.1 (x l), f.2 (x l)))) :
    ν = ρ := by
  have : Nonempty I := ⟨0⟩
  set d : ℕ → I := TopologicalSpace.denseSeq I
  set E : C(I, ℝ) × C(I, ℝ) → ℕ → ℝ × ℝ := fun f k => (f.1 (d k), f.2 (d k)) with hE
  have hc : Continuous E := continuous_pi fun k =>
    ((continuous_eval_const (d k)).comp continuous_fst).prodMk
      ((continuous_eval_const (d k)).comp continuous_snd)
  have hinj : Function.Injective E := by
    intro f g e
    have h1 : ∀ k, f.1 (d k) = g.1 (d k) := fun k => congrArg Prod.fst (congrFun e k)
    have h2 : ∀ k, f.2 (d k) = g.2 (d k) := fun k => congrArg Prod.snd (congrFun e k)
    exact Prod.ext
      (DFunLike.coe_injective ((TopologicalSpace.denseRange_denseSeq I).equalizer
        f.1.continuous g.1.continuous (funext h1)))
      (DFunLike.coe_injective ((TopologicalSpace.denseRange_denseSeq I).equalizer
        f.2.continuous g.2.continuous (funext h2)))
  have hemb := hc.measurableEmbedding hinj
  have hmap : ν.map E = ρ.map E := by
    have hP : IsProjectiveLimit (ν.map E) (fun J : Finset ℕ => (ν.map E).map J.restrict) :=
      fun J => rfl
    refine hP.unique fun J => ?_
    set e := J.equivFin
    set x : Fin J.card → I := fun l => d (e.symm l) with hx
    have hr : Measurable fun (g : Fin J.card → ℝ × ℝ) (k : J) => g (e k) := by fun_prop
    have hev : Measurable fun (f : C(I, ℝ) × C(I, ℝ)) l => (f.1 (x l), f.2 (x l)) :=
      (continuous_pi fun l => ((continuous_eval_const (x l)).comp continuous_fst).prodMk
        ((continuous_eval_const (x l)).comp continuous_snd)).measurable
    have hfac : J.restrict ∘ E = (fun (g : Fin J.card → ℝ × ℝ) (k : J) => g (e k)) ∘
        (fun (f : C(I, ℝ) × C(I, ℝ)) l => (f.1 (x l), f.2 (x l))) := by
      funext f k
      simp [hx, hE, Finset.restrict]
    change (ρ.map E).map J.restrict = (ν.map E).map J.restrict
    rw [Measure.map_map J.measurable_restrict hc.measurable,
      Measure.map_map J.measurable_restrict hc.measurable, hfac, ← Measure.map_map hr hev,
      ← Measure.map_map hr hev, h _ x]
  rw [← hemb.comap_map ν, hmap, hemb.comap_map]

/-! ### The convergence -/

theorem lawFromTightAndFdd_of_pieces (hT : HolderTight) (hInc : InterpIncrement)
    (hLH : InterpLittleHolder) : LawFromTightAndFdd := by
  intro hL hHC Φ _ hΦ hS hBn hF γ hγ hγ2 D
  have : CompleteSpace (LittleHolder γ) := (hL γ hγ).completeSpace_coe
  have : PolishSpace (LittleHolder γ) := inferInstance
  have hγone : γ < 1 := by linarith
  -- the laws
  have hsm : ∀ n, Measurable (sPath Φ n) := fun n =>
    measurable_interp n _ fun i => measurable_sNode hΦ n i
  have hbm : ∀ n, Measurable (bPath Φ n) := fun n =>
    measurable_interp n _ fun i => measurable_bNode hΦ n i
  set X : ∀ n, Φ.Ω n → LittleHolder γ × LittleHolder γ :=
    fun n ω => (toLittleHolder γ (sPath Φ n ω), toLittleHolder γ (bPath Φ n ω)) with hX
  have hXm : ∀ n, Measurable (X n) := fun n =>
    ((measurable_toLittleHolder hL hγ).comp (hsm n)).prodMk
      ((measurable_toLittleHolder hL hγ).comp (hbm n))
  set μ : ℕ → ProbabilityMeasure (LittleHolder γ × LittleHolder γ) :=
    fun n => ⟨(Φ.P n).map (X n), inferInstance⟩ with hμ
  have hsv : ∀ n ω, (toLittleHolder γ (sPath Φ n ω)).1.1 = sPath Φ n ω := fun n ω =>
    val_toLittleHolder (hLH γ hγ hγone n _)
  have hbv : ∀ n ω, (toLittleHolder γ (bPath Φ n ω)).1.1 = bPath Φ n ω := fun n ω =>
    val_toLittleHolder (hLH γ hγ hγone n _)
  -- tightness
  have htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure (LittleHolder γ × LittleHolder γ)) :
        Measure (LittleHolder γ × LittleHolder γ)) | ν ∈ Set.range μ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne')
    have hr0' : (0 : ℝ) < r := by exact_mod_cast ENNReal.coe_pos.1 hr0
    set γ₁ : ℝ := (γ + 1 / 2) / 2 with hγ₁def
    have h1 : γ < γ₁ := by rw [hγ₁def]; linarith
    have h2 : γ₁ < 1 / 2 := by rw [hγ₁def]; linarith
    set p : ℝ := 4 / (1 / 2 - γ₁) with hpdef
    have hgap : 0 < 1 / 2 - γ₁ := by linarith
    have hp : 2 < p := by
      rw [hpdef, lt_div_iff₀ hgap]
      linarith
    have hγp : γ₁ < 1 / 2 - 1 / p := by
      rw [hpdef, one_div_div]
      linarith
    obtain ⟨K₁, hK₁, hb₁⟩ := holder_tight_interp hT hInc Φ.Ω Φ.P
      (fun n i => sNode Φ n i) (fun n i => measurable_sNode hΦ n i)
      (fun i ω => by simp [sNode]) hS p γ₁ r hp (hγ.trans h1) hγp hr0'
    obtain ⟨K₂, hK₂, hb₂⟩ := holder_tight_interp hT hInc Φ.Ω Φ.P
      (fun n i => bNode Φ n i) (fun n i => measurable_bNode hΦ n i)
      (fun i ω => by simp [bNode]) hBn p γ₁ r hp (hγ.trans h1) hγp hr0'
    set K := max K₁ K₂ with hKdef
    have hK : 0 ≤ K := hK₁.trans (le_max_left _ _)
    set A : Set (LittleHolder γ) := {h | h.1.1 0 = 0 ∧
      ∀ x y : I, |h.1.1 x - h.1.1 y| ≤ K * |(x : ℝ) - y| ^ γ₁} with hA
    have hAc : IsCompact A := hHC γ γ₁ K hγ h1 (by linarith) hK
    refine ⟨A ×ˢ A, hAc.prod hAc, ?_⟩
    rintro m ⟨ν, ⟨n, rfl⟩, rfl⟩
    change (Φ.P n).map (X n) (A ×ˢ A)ᶜ ≤ ε
    rw [Measure.map_apply (hXm n) (hAc.prod hAc).isClosed.measurableSet.compl]
    have hsub : X n ⁻¹' (A ×ˢ A)ᶜ ⊆
        {ω | ∃ x y : I, K₁ * |(x : ℝ) - y| ^ γ₁ < |sPath Φ n ω x - sPath Φ n ω y|} ∪
        {ω | ∃ x y : I, K₂ * |(x : ℝ) - y| ^ γ₁ < |bPath Φ n ω x - bPath Φ n ω y|} := by
      intro ω hω
      by_contra hc
      rw [Set.mem_union, not_or] at hc
      obtain ⟨c1, c2⟩ := hc
      refine hω (Set.mk_mem_prod ⟨?_, fun x y => ?_⟩ ⟨?_, fun x y => ?_⟩)
      · rw [hsv]
        exact (interp_apply_zero n _).trans (by simp [sNode])
      · rw [hsv]
        refine (not_lt.1 fun h => c1 ⟨x, y, h⟩).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _)
      · rw [hbv]
        exact (interp_apply_zero n _).trans (by simp [bNode])
      · rw [hbv]
        refine (not_lt.1 fun h => c2 ⟨x, y, h⟩).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg _) _)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add (hb₁ n) (hb₂ n)).trans ?_
    rw [ENNReal.ofReal_coe_nnreal]
    exact (add_le_add hr.le hr.le).trans_eq (ENNReal.add_halves ε)
  have hcpt := isCompact_closure_of_isTightMeasureSet htight
  -- the limit pair
  have hgm : Measurable D.gPath :=
    ContinuousMap.measurable_iff_eval.2 fun x => D.measurable₁ (clock x)
  have hbbm : Measurable D.bPath := by
    refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    change Measurable fun ω => D.W₂ (x : ℝ).toNNReal ω - (x : ℝ) * D.W₂ 1 ω
    exact (D.measurable₂ _).sub ((D.measurable₂ 1).const_mul _)
  set W : D.Ω → C(I, ℝ) × C(I, ℝ) := fun ω => (D.gPath ω, D.bPath ω) with hW
  have hWm : Measurable W := hgm.prodMk hbbm
  set Z : D.Ω → LittleHolder γ × LittleHolder γ :=
    fun ω => (toLittleHolder γ (D.gPath ω), toLittleHolder γ (D.bPath ω)) with hZ
  have hZm : Measurable Z := ((measurable_toLittleHolder hL hγ).comp hgm).prodMk
    ((measurable_toLittleHolder hL hγ).comp hbbm)
  set ι : LittleHolder γ × LittleHolder γ → C(I, ℝ) × C(I, ℝ) :=
    Prod.map (fun h => h.1.1) (fun h => h.1.1) with hι
  have hemb : MeasurableEmbedding ι :=
    (measurableEmbedding_val hL hγ).prodMap (measurableEmbedding_val hL hγ)
  have hιc : Continuous ι := (continuous_val γ).prodMap (continuous_val γ)
  -- the limit of a subsequence
  have hlaw : ∀ (ns : ℕ → ℕ) (Q : ProbabilityMeasure (LittleHolder γ × LittleHolder γ)),
      Tendsto ns atTop atTop → Tendsto (fun k => μ (ns k)) atTop (𝓝 Q) →
      (Q : Measure (LittleHolder γ × LittleHolder γ)).map ι = D.P.map W ∧
        (Q : Measure (LittleHolder γ × LittleHolder γ)) = D.P.map Z := by
    intro ns Q hns hlim
    have : IsProbabilityMeasure (D.P.map W) := inferInstance
    have h1 : (Q : Measure (LittleHolder γ × LittleHolder γ)).map ι = D.P.map W := by
      refine measure_pair_ext _ _ fun r x => ?_
      set ev : C(I, ℝ) × C(I, ℝ) → Fin r → ℝ × ℝ := fun f l => (f.1 (x l), f.2 (x l)) with hev
      have hevc : Continuous ev := continuous_pi fun l =>
        ((continuous_eval_const (x l)).comp continuous_fst).prodMk
          ((continuous_eval_const (x l)).comp continuous_snd)
      have t1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
        (hevc.comp hιc)
      have t2 := (hF D r x).tendsto.comp hns
      have e : ∀ n, (Φ.P n).map (fun ω l => (sPath Φ n ω (x l), bPath Φ n ω (x l)))
          = (μ n : Measure (LittleHolder γ × LittleHolder γ)).map (ev ∘ ι) := by
        intro n
        change _ = ((Φ.P n).map (X n)).map (ev ∘ ι)
        rw [Measure.map_map (hevc.comp hιc).measurable (hXm n)]
        congr 1
        funext ω l
        simp only [Function.comp, hev, hι, hX, Prod.map, hsv, hbv]
      have t3 : (Q.map (ev ∘ ι) : ProbabilityMeasure (Fin r → ℝ × ℝ))
          = ⟨D.P.map (fun ω l => (D.gPath ω (x l), D.bPath ω (x l))),
              inferInstance⟩ := by
        refine tendsto_nhds_unique t1 (t2.congr fun k => ?_)
        exact Subtype.ext (e (ns k))
      have t4 := congrArg (fun q : ProbabilityMeasure (Fin r → ℝ × ℝ) =>
        (q : Measure (Fin r → ℝ × ℝ))) t3
      change (Q : Measure (LittleHolder γ × LittleHolder γ)).map (ev ∘ ι)
        = D.P.map (ev ∘ W) at t4
      rw [Measure.map_map hevc.measurable hιc.measurable, Measure.map_map hevc.measurable hWm]
      exact t4
    refine ⟨h1, ?_⟩
    set T : C(I, ℝ) × C(I, ℝ) → LittleHolder γ × LittleHolder γ :=
      Prod.map (toLittleHolder γ) (toLittleHolder γ) with hTdef
    have hTm : Measurable T :=
      (measurable_toLittleHolder hL hγ).prodMap (measurable_toLittleHolder hL hγ)
    have hTι : T ∘ ι = id := by
      funext q
      exact Prod.ext (toLittleHolder_val q.1) (toLittleHolder_val q.2)
    have hZW : Z = T ∘ W := rfl
    rw [hZW, ← Measure.map_map hTm hWm, ← h1, Measure.map_map hTm hιc.measurable, hTι,
      Measure.map_id]
  have hsubseq : ∀ ns : ℕ → ℕ, ∃ Q, ∃ ms : ℕ → ℕ, Tendsto ms atTop atTop ∧
      Tendsto (fun k => μ (ns (ms k))) atTop (𝓝 Q) := by
    intro ns
    obtain ⟨Q, _, ms, hms, hlim⟩ := hcpt.tendsto_subseq (x := fun k => μ (ns k))
      fun k => subset_closure ⟨ns k, rfl⟩
    exact ⟨Q, ms, hms.tendsto_atTop, hlim⟩
  have hae : ∀ᵐ ω ∂D.P, IsLittleHolder γ (D.gPath ω) ∧ IsLittleHolder γ (D.bPath ω) := by
    obtain ⟨Q, ms, hms, hlim⟩ := hsubseq id
    have h1 := (hlaw ms Q hms hlim).1
    have h2 : ∀ᵐ f ∂D.P.map W, f ∈ Set.range ι := by
      rw [← h1]
      exact (ae_map_iff hιc.aemeasurable hemb.measurableSet_range).2
        (Eventually.of_forall fun q => Set.mem_range_self q)
    filter_upwards [ae_of_ae_map hWm.aemeasurable h2] with ω hω
    obtain ⟨q, hq⟩ := hω
    have e1 : q.1.1.1 = D.gPath ω := congrArg Prod.fst hq
    have e2 : q.2.1.1 = D.bPath ω := congrArg Prod.snd hq
    exact ⟨e1 ▸ isLittleHolder_val q.1, e2 ▸ isLittleHolder_val q.2⟩
  refine ⟨hae, ⟨fun n => (hXm n).aemeasurable, hZm.aemeasurable, ?_⟩⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨Q, ms, hms, hlim⟩ := hsubseq ns
  have h2 := (hlaw (fun k => ns (ms k)) Q (hns.comp hms) hlim).2
  refine ⟨ms, ?_⟩
  have e : Q = ⟨D.P.map Z, inferInstance⟩ := Subtype.ext h2
  rw [e] at hlim
  exact hlim

end ArwInterface
