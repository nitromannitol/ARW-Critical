import HighDimSeeded.TailPieces
import HighDimSeeded.Proofs.VStep
import HighDimSeeded.Proofs.BranchLaplace
import HighDimSeeded.Proofs.PerronZero
import HighDimSeeded.Proofs.Shared.Index

/-! The expected numbers of new visits and of emitted jumps, read through the branching tree of
states. -/

open Matrix MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace TreeChain

/-! ## Generations -/

lemma sum_genSet_succ (F : ℕ → ℝ≥0∞) (n : ℕ) :
    ∑ k ∈ genSet (n + 1), F k = ∑ p ∈ genSet n, (F (2 * p + 1) + F (2 * p + 2)) :=
  Index.sum_genSet_succ n F

lemma tsum_eq_tsum_genSet (b : ℕ → ℝ≥0∞) : ∑' k, b k = ∑' n, ∑ k ∈ genSet n, b k := by
  have h2 : ∀ N, ∑ n ∈ Finset.range N, ∑ k ∈ genSet n, b k
      = ∑ k ∈ Finset.range (2 ^ N - 1), b k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, genSet]
      refine Finset.sum_range_add_sum_Ico _ ?_
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos N.le_succ) 1
  have h3 : Filter.Tendsto (fun N : ℕ => 2 ^ N - 1) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (f := fun N => N) (fun N => ?_) Filter.tendsto_id
    have := Nat.lt_two_pow_self (n := N)
    omega
  refine tendsto_nhds_unique ?_ (ENNReal.tendsto_nat_tsum fun n => ∑ k ∈ genSet n, b k)
  simp only [h2]
  exact (ENNReal.tendsto_nat_tsum b).comp h3

/-! ## The branching tree -/

variable {m : ℕ}

/-- The value of `g` at a vertex: `0` if the vertex does not exist. -/
noncomputable def val (g : State m → ℝ≥0∞) (o : Option (State m)) : ℝ≥0∞ := o.elim 0 g

lemma gwType_agree (t : State m) (k : ℕ) (ξ ξ' : ℕ → State m → Off (State m))
    (h : ∀ j < k, ξ j = ξ' j) : gwType t ξ k = gwType t ξ' k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp only [gwType]
    | succ k =>
      have hp : parent (k + 1) < k + 1 := by unfold parent; omega
      rw [gwType, gwType, ih _ hp fun j hj => h j (hj.trans hp), h _ hp]

lemma gwType_child (t : State m) (ξ : ℕ → State m → Off (State m)) (p c : ℕ) (hc : c < 2) :
    gwType t ξ (2 * p + 1 + c) = (gwType t ξ p).bind fun s =>
      if c = 0 then (ξ p s).1 else (ξ p s).2 := by
  have h1 : parent (2 * p + 1 + c) = p := by unfold parent; omega
  have h2 : childNo (2 * p + 1 + c) = c := by unfold childNo; omega
  rw [show 2 * p + 1 + c = 2 * p + c + 1 by ring] at h1 h2 ⊢
  rw [gwType, h1, h2]

variable {off : State m → Option (State m) × Option (State m) → ℝ}

/-- The law of the offspring of one vertex, for all states. -/
noncomputable def vLaw (off : State m → Option (State m) × Option (State m) → ℝ) :
    Measure (State m → Off (State m)) :=
  Measure.pi fun t : State m => ∑ c : Option (State m) × Option (State m),
    ENNReal.ofReal (off t c) • Measure.dirac (α := Off (State m)) c

lemma gwLaw_eq : gwLaw off = Measure.infinitePi fun _ : ℕ => vLaw off := rfl

instance : Countable (Off (State m)) :=
  inferInstanceAs (Countable (Option (State m) × Option (State m)))

lemma isProbabilityMeasure_child (hoff : IsOff off) (t : State m) :
    IsProbabilityMeasure (∑ c : Option (State m) × Option (State m),
      ENNReal.ofReal (off t c) • Measure.dirac (α := Off (State m)) c) := by
  constructor
  have h2 : ∀ c : Option (State m) × Option (State m),
      (ENNReal.ofReal (off t c) • Measure.dirac (α := Off (State m)) c) Set.univ
        = ENNReal.ofReal (off t c) := fun c => by
    rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ (α := Off (State m)) c),
      smul_eq_mul, mul_one]
  rw [Measure.coe_finsetSum, Finset.sum_apply, Finset.sum_congr rfl fun c _ => h2 c,
    ← ENNReal.ofReal_sum_of_nonneg fun c _ => hoff.1 t c, hoff.2 t, ENNReal.ofReal_one]

/-- The offspring of a vertex are independent of its state. -/
lemma lintegral_split (hoff : IsOff off) (t : State m) (p : ℕ)
    (Φ : Option (State m) → (State m → Off (State m)) → ℝ≥0∞) :
    ∫⁻ ξ, Φ (gwType t ξ p) (ξ p) ∂gwLaw off
      = ∫⁻ ξ, ∫⁻ y, Φ (gwType t ξ p) y ∂vLaw off ∂gwLaw off := by
  classical
  have := isProbabilityMeasure_child hoff
  have : IsProbabilityMeasure (vLaw off) := by unfold vLaw; infer_instance
  have := BranchLaplace.isProbabilityMeasure_gwLaw hoff
  set X : (ℕ → State m → Off (State m)) → Option (State m) := fun ξ => gwType t ξ p with hX
  have hXm : Measurable X := BranchLaplace.measurable_gwType t p
  have hYm : Measurable fun ξ : ℕ → State m → Off (State m) => ξ p := measurable_pi_apply _
  have hind : IndepFun X (fun ξ => ξ p) (gwLaw off) := by
    have hI : iIndepFun (fun (i : ℕ) (ξ : ℕ → State m → Off (State m)) => ξ i) (gwLaw off) :=
      iIndepFun_infinitePi (P := fun _ : ℕ => vLaw off) (X := fun _ x => x)
        fun _ => measurable_id
    have h2 := hI.indepFun_finset (Finset.range p) {p} (by simp) fun i => measurable_pi_apply i
    let φ : (Finset.range p → State m → Off (State m)) → Option (State m) := fun v =>
      gwType t (fun j => if hj : j ∈ Finset.range p then v ⟨j, hj⟩ else fun _ => (none, none)) p
    let ψ : (({p} : Finset ℕ) → State m → Off (State m)) → (State m → Off (State m)) :=
      fun w => w ⟨p, Finset.mem_singleton_self p⟩
    have h3 := h2.comp (φ := φ) (ψ := ψ) (measurable_of_countable _)
      (measurable_of_countable ψ)
    have e : φ ∘ (fun ξ (i : Finset.range p) => ξ i) = X := by
      funext ξ
      refine gwType_agree t p _ _ fun j hj => ?_
      exact dite_eq_left (Finset.mem_range.2 hj)
    rw [e] at h3
    exact h3
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable).1 hind
  have hΦ : Measurable fun z : Option (State m) × (State m → Off (State m)) => Φ z.1 z.2 :=
    measurable_of_countable _
  have hν : (gwLaw off).map (fun ξ => ξ p) = vLaw off := by
    rw [gwLaw_eq]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => vLaw off) p).map_eq
  calc ∫⁻ ξ, Φ (gwType t ξ p) (ξ p) ∂gwLaw off
      = ∫⁻ z, Φ z.1 z.2 ∂(gwLaw off).map (fun ξ => (X ξ, ξ p)) :=
        (lintegral_map hΦ (hXm.prodMk hYm)).symm
    _ = ∫⁻ x, ∫⁻ y, Φ x y ∂vLaw off ∂(gwLaw off).map X := by
        rw [hmap, hν, lintegral_prod _ hΦ.aemeasurable]
    _ = _ := lintegral_map (measurable_of_countable _) hXm

/-- The expected value of `g` over the two children of one vertex. -/
lemma lintegral_children (hoff : IsOff off) (g : State m → ℝ≥0∞) (s : State m) :
    ∫⁻ y, (val g (y s).1 + val g (y s).2) ∂vLaw off
      = ∑ c, ENNReal.ofReal (off s c) * (val g c.1 + val g c.2) := by
  have := isProbabilityMeasure_child hoff
  have h1 := (measurePreserving_eval (fun t : State m => ∑ c : Option (State m) × Option (State m),
    ENNReal.ofReal (off t c) • Measure.dirac (α := Off (State m)) c) s).lintegral_comp
    (f := fun o : Off (State m) => val g o.1 + val g o.2) (measurable_of_countable _)
  unfold vLaw
  rw [h1, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lintegral_smul_measure, smul_eq_mul]
  congr 1
  exact lintegral_dirac' (α := Off (State m)) c (measurable_of_countable _)

/-- The expected generation sums are the powers of the mean matrix. -/
lemma lintegral_genSum (hoff : IsOff off) (M : Matrix (State m) (State m) ℝ)
    (hM : ∀ t t', M t t' = ∑ c, off t c *
      ((if c.1 = some t' then 1 else 0) + (if c.2 = some t' then 1 else 0)))
    (t : State m) (n : ℕ) (f : State m → ℝ) (hf : ∀ s, 0 ≤ f s) :
    ∫⁻ ξ, ∑ k ∈ genSet n, val (fun s => ENNReal.ofReal (f s)) (gwType t ξ k) ∂gwLaw off
      = ENNReal.ofReal ((M ^ n *ᵥ f) t) := by
  classical
  have := BranchLaplace.isProbabilityMeasure_gwLaw hoff
  have hM0 : ∀ s s', 0 ≤ M s s' := fun s s' => by
    rw [hM]
    refine Finset.sum_nonneg fun c _ => mul_nonneg (hoff.1 _ _) ?_
    split_ifs <;> norm_num
  have hmeas : ∀ (g : State m → ℝ≥0∞) (k : ℕ),
      Measurable fun ξ : ℕ → State m → Off (State m) => val g (gwType t ξ k) := fun g k =>
    (measurable_of_countable (val g)).comp (BranchLaplace.measurable_gwType t k)
  induction n generalizing f with
  | zero =>
    have h0 : genSet 0 = {0} := by decide
    simp only [h0, Finset.sum_singleton, gwType, val, Option.elim_some, lintegral_const,
      measure_univ, mul_one, pow_zero, one_mulVec]
  | succ n ih =>
    have hstep : ∀ s : State m, ∑ c, ENNReal.ofReal (off s c)
          * (val (fun s => ENNReal.ofReal (f s)) c.1 + val (fun s => ENNReal.ofReal (f s)) c.2)
        = ENNReal.ofReal ((M *ᵥ f) s) := by
      intro s
      have hv : ∀ o : Option (State m), val (fun s => ENNReal.ofReal (f s)) o
          = ENNReal.ofReal (∑ t', (if o = some t' then 1 else 0) * f t') := by
        intro o
        cases o with
        | none => simp [val]
        | some a => simp [val, ite_mul]
      have hnn : ∀ o : Option (State m), 0 ≤ ∑ t', (if o = some t' then 1 else 0) * f t' :=
        fun o => Finset.sum_nonneg fun t' _ => mul_nonneg (by split_ifs <;> norm_num) (hf _)
      have e : (M *ᵥ f) s = ∑ c, off s c * ((∑ t', (if c.1 = some t' then 1 else 0) * f t')
          + ∑ t', (if c.2 = some t' then 1 else 0) * f t') := by
        simp only [mulVec, dotProduct, hM, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t' _ => by ring
      rw [e, ENNReal.ofReal_sum_of_nonneg fun c _ =>
        mul_nonneg (hoff.1 _ _) (add_nonneg (hnn _) (hnn _))]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ENNReal.ofReal_mul (hoff.1 _ _), ENNReal.ofReal_add (hnn _) (hnn _), hv, hv]
    have h1 : ∀ p, ∫⁻ ξ, (val (fun s => ENNReal.ofReal (f s)) (gwType t ξ (2 * p + 1))
          + val (fun s => ENNReal.ofReal (f s)) (gwType t ξ (2 * p + 2))) ∂gwLaw off
        = ∫⁻ ξ, val (fun s => ENNReal.ofReal ((M *ᵥ f) s)) (gwType t ξ p) ∂gwLaw off := by
      intro p
      set g : State m → ℝ≥0∞ := fun s => ENNReal.ofReal (f s) with hg
      have hsplit := lintegral_split hoff t p fun x y =>
        x.elim 0 fun s => val g (y s).1 + val g (y s).2
      have hpt : ∀ ξ : ℕ → State m → Off (State m),
          val g (gwType t ξ (2 * p + 1)) + val g (gwType t ξ (2 * p + 2))
            = (gwType t ξ p).elim 0 fun s => val g (ξ p s).1 + val g (ξ p s).2 := by
        intro ξ
        rw [show 2 * p + 1 = 2 * p + 1 + 0 by ring, gwType_child t ξ p 0 two_pos,
          show 2 * p + 2 = 2 * p + 1 + 1 by ring, gwType_child t ξ p 1 one_lt_two]
        cases gwType t ξ p <;> simp [val]
      rw [lintegral_congr hpt, hsplit]
      refine lintegral_congr fun ξ => ?_
      cases gwType t ξ p with
      | none => simp [val]
      | some s =>
        simp only [val, Option.elim_some]
        exact (lintegral_children hoff g s).trans (hstep s)
    rw [lintegral_congr fun ξ => sum_genSet_succ _ n,
      lintegral_finsetSum (genSet n) (f := fun p ξ =>
          val (fun s => ENNReal.ofReal (f s)) (gwType t ξ (2 * p + 1))
            + val (fun s => ENNReal.ofReal (f s)) (gwType t ξ (2 * p + 2)))
        fun p _ => (hmeas _ _).add (hmeas _ _),
      Finset.sum_congr rfl fun p _ => h1 p, ← lintegral_finsetSum _ fun p _ => hmeas _ _,
      ih (M *ᵥ f) fun s => Finset.sum_nonneg fun s' _ => mul_nonneg (hM0 _ _) (hf _),
      pow_succ, ← mulVec_mulVec]

/-! ## The model -/

lemma initAt_nonneg {lam r p : ℝ} {h d : ℕ} (hlam : 0 < lam) (hd : 2 ^ (h + 1) ≤ d)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (seed : Bool) (t : State h) :
    0 ≤ initAt lam h seed r p (tauOf d) t := by
  have hs := sOf_mem_Icc hlam
  have h2 := fun b => ev_bitWeight_nonneg (MvPolynomial.C (sOf lam)) b r p (tauOf d)
    (by simpa [ev] using hs.1) (by simpa [ev] using hs.2)
  have h3 := fun b => ev_bitWeight_nonneg (MvPolynomial.X 0) b r p (tauOf d)
    (by simpa [ev] using hr.1) (by simpa [ev] using hr.2)
  have h4 := fun b => ev_bitWeight_nonneg (MvPolynomial.X 1) b r p (tauOf d)
    (by simpa [ev] using hp.1) (by simpa [ev] using hp.2)
  have hw : ∀ (l : ℕ) (c : Draw h), 0 ≤ ev (drawWeight lam l c) r p (tauOf d) := by
    intro l c
    have h1 := ev_stepWeight_nonneg hd l c.1 r p
    have a := h2 c.2.1
    have b := h3 c.2.2.1
    have e := h4 c.2.2.2.1
    have g := h4 c.2.2.2.2
    unfold drawWeight
    unfold ev at h1 a b e g ⊢
    simp only [map_mul]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 a) b) e) g
  unfold initAt stateInit ev
  rw [map_sum]
  refine Finset.sum_nonneg fun c _ => ?_
  simp only [map_mul]
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h2 _) (h3 _)) (h4 _)) (h4 _)) ?_
  refine ev_explore_nonneg hw _ (fun F => ?_) _ _
  unfold ev
  split_ifs <;> simp

lemma stateFirst_nonneg {h : ℕ} (t : State h) : 0 ≤ stateFirst t := by
  unfold stateFirst
  split_ifs <;> norm_num

lemma stateEmit_nonneg {h : ℕ} (t : State h) : 0 ≤ stateEmit t := by
  unfold stateEmit
  cases stateRoot t with
  | none => simp
  | some n =>
    have h1 : (n.fresh.toNat : ℝ) ≤ 1 := by exact_mod_cast Bool.toNat_le n.fresh
    have h2 : (0 : ℝ) ≤ n.old.toNat := Nat.cast_nonneg _
    simp only [Option.elim_some]
    linarith

/-- The expectation of a sum over the vertices of a function of their states. -/
lemma lintegral_vstate (hT : StateTreeStmt) {lam : ℝ} (hlam : 0 < lam) {h : ℕ} (hh : 1 ≤ h)
    {d : ℕ} (hd : 2 ^ (h + 1) ≤ d) {r p : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (seed : Bool) (f : State h → ℝ) (hf : ∀ s, 0 ≤ f s) :
    ∫⁻ ω, ∑' k, val (fun s => ENNReal.ofReal (f s)) (vstate seed h ω k) ∂marksLaw d lam r p
      = ∑' n : ℕ, ENNReal.ofReal (initAt lam h seed r p (tauOf d) ⬝ᵥ
          (matAt lam h r p (tauOf d) ^ n).mulVec f) := by
  classical
  obtain ⟨hoff, hM, hmap⟩ := hT lam hlam h hh d hd r hr p hp seed
  set off := offAt lam h r p (tauOf d) with hoffdef
  set M := matAt lam h r p (tauOf d) with hMdef
  set ν := initAt lam h seed r p (tauOf d) with hνdef
  set g : State h → ℝ≥0∞ := fun s => ENNReal.ofReal (f s) with hg
  have := BranchLaplace.isProbabilityMeasure_gwLaw hoff
  have hν : ∀ t, 0 ≤ ν t := fun t => initAt_nonneg hlam hd hr hp seed t
  have hM0 : ∀ s s', 0 ≤ M s s' := fun s s' => by
    rw [hM]
    refine Finset.sum_nonneg fun c _ => mul_nonneg (hoff.1 _ _) ?_
    split_ifs <;> norm_num
  have hpow : ∀ n s, 0 ≤ (M ^ n *ᵥ f) s := by
    intro n
    induction n with
    | zero => simpa only [pow_zero, one_mulVec] using hf
    | succ n ih =>
      intro s
      rw [pow_succ', ← mulVec_mulVec]
      exact Finset.sum_nonneg fun s' _ => mul_nonneg (hM0 _ _) (ih _)
  set Φ : (ℕ → Option (State h)) → ℝ≥0∞ := fun x => ∑' k, val g (x k) with hΦ
  have hΦm : Measurable Φ := Measurable.tsum fun k =>
    (measurable_of_countable (val g)).comp (measurable_pi_apply k)
  have hVm : Measurable fun (ω : Marks d) (k : ℕ) => vstate seed h ω k :=
    Measurable.of_eval fun k => BranchLaplace.measurable_vstate seed h d k
  have hGm : ∀ t : State h, Measurable fun (ξ : ℕ → State h → Off (State h)) (k : ℕ) =>
      gwType t ξ k := fun t => Measurable.of_eval fun k => BranchLaplace.measurable_gwType t k
  have htree : ∀ t : State h, ∫⁻ ξ, Φ (fun k => gwType t ξ k) ∂gwLaw off
      = ∑' n : ℕ, ENNReal.ofReal ((M ^ n *ᵥ f) t) := by
    intro t
    have h1 : ∀ ξ : ℕ → State h → Off (State h), Φ (fun k => gwType t ξ k)
        = ∑' n, ∑ k ∈ genSet n, val g (gwType t ξ k) := fun ξ => tsum_eq_tsum_genSet _
    rw [lintegral_congr h1, lintegral_tsum fun n => ?_]
    · exact tsum_congr fun n => lintegral_genSum hoff M hM t n f hf
    · exact (Finset.measurable_sum _ fun k _ =>
        (measurable_of_countable (val g)).comp (BranchLaplace.measurable_gwType t k)).aemeasurable
  calc ∫⁻ ω, Φ (fun k => vstate seed h ω k) ∂marksLaw d lam r p
      = ∫⁻ x, Φ x ∂(marksLaw d lam r p).map (fun ω k => vstate seed h ω k) :=
        (lintegral_map hΦm hVm).symm
    _ = ∑ t : State h, ENNReal.ofReal (ν t) * ∑' n : ℕ, ENNReal.ofReal ((M ^ n *ᵥ f) t) := by
        rw [hmap, lintegral_finsetSum_measure]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [lintegral_smul_measure, lintegral_map hΦm (hGm t), htree, smul_eq_mul]
    _ = ∑' n : ℕ, ∑ t : State h, ENNReal.ofReal (ν t) * ENNReal.ofReal ((M ^ n *ᵥ f) t) := by
        rw [Summable.tsum_finsetSum fun t _ => ENNReal.summable]
        exact Finset.sum_congr rfl fun t _ => ENNReal.tsum_mul_left.symm
    _ = _ := by
        refine tsum_congr fun n => ?_
        rw [dotProduct, ENNReal.ofReal_sum_of_nonneg fun t _ => mul_nonneg (hν t) (hpow n t)]
        exact Finset.sum_congr rfl fun t _ => (ENNReal.ofReal_mul (hν t)).symm

/-- The state of an existing vertex records whether its visit is new and how many jumps it
emits. -/
lemma vstate_values {h d : ℕ} (hh : 1 ≤ h) (hd : 2 ^ (h + 1) ≤ d) (seed : Bool) (ω : Marks d)
    (k : ℕ) (ha : Alive seed h ω k) : ∃ t : State h, vstate seed h ω k = some t ∧
      (stateFirst t = open scoped Classical in if IsNew seed h ω k then 1 else 0) ∧
      stateEmit t = emitted seed h ω k := by
  classical
  have h1 := (VStepStmt_holds d seed h ω k hh hd).1.2 ha
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h1
  have hval : t.1 = fun j : Fin (2 ^ h - 1) => vraw h seed h ω k j.val := by
    unfold vstate at ht
    dsimp only at ht
    rw [ite_eq_left ha] at ht
    split_ifs at ht
    exact (congrArg Subtype.val (Option.some.inj ht)).symm
  have hm : 0 < 2 ^ h - 1 := by
    have := Nat.one_lt_two_pow (Nat.one_le_iff_ne_zero.1 hh)
    omega
  refine ⟨t, ht, ?_⟩
  have hroot : stateRoot t = vraw h seed h ω k 0 := by
    unfold stateRoot ofState
    rw [dite_eq_left hm, hval]
  unfold stateFirst stateEmit
  rw [hroot, VStep.vraw_root seed h ω h k hm ha]
  simp only [VStep.bits, Option.elim_some, Node.first, Node.old, Node.fresh, decide_eq_true_eq,
    true_and]
  unfold emitted
  have := Bool.toNat_le (ω k).2.1
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

end TreeChain

open TreeChain in
theorem TreeChainPieceStmt_holds : TreeChainPieceStmt := by
  classical
  intro hT lam hlam h hh d hd r hr p hp seed
  have hnone : ∀ (ω : Marks d) (k : ℕ), ¬ Alive seed h ω k → vstate seed h ω k = none := by
    intro ω k ha
    unfold vstate
    exact ite_eq_right ha
  constructor
  · rw [← lintegral_vstate hT hlam hh hd hr hp seed _ stateFirst_nonneg]
    refine lintegral_congr fun ω => tsum_congr fun k => ?_
    by_cases ha : Alive seed h ω k
    · obtain ⟨t, ht, h1, -⟩ := vstate_values hh hd seed ω k ha
      rw [ht]
      simp only [val, Option.elim_some, h1, ha, true_and]
      split_ifs <;> simp
    · rw [hnone ω k ha]
      simp [val, ha]
  · rw [← lintegral_vstate hT hlam hh hd hr hp seed _ stateEmit_nonneg]
    refine lintegral_congr fun ω => tsum_congr fun k => ?_
    by_cases ha : Alive seed h ω k
    · obtain ⟨t, ht, -, h2⟩ := vstate_values hh hd seed ω k ha
      rw [ht, ite_eq_left ha]
      simp only [val, Option.elim_some, h2, ENNReal.ofReal_natCast]
    · rw [hnone ω k ha, ite_eq_right ha]
      rfl

end ArwHighDim.Seeded
