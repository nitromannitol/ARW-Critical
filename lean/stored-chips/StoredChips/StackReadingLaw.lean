import StoredChips.LetterSplitting
import StoredChips.MarkovProperty
import StoredChips.Shared

/-!
The state after `t` steps of stabilization, read from fresh letters and from
the forward chains of the rule, has the law of `StoredChips.run`.

One step splits the chain at the chosen site into its next height and the chain from that height,
and the letters at the site into the letters which are used and the remaining ones.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
open ArwMonotonicity ArwDensity
open StoredChips (Rule State Heights run step receive)

namespace HeightStacks

variable {V : Type*} [DecidableEq V] [Fintype V]

/-! ### The chains after one step -/

variable (R : Rule)

instance (h : Fin (R.B + 1)) : IsProbabilityMeasure (chainLaw R h) := by
  unfold chainLaw; infer_instance

/-- The chain from `h` is `h` followed by the chain from the next height. -/
lemma chainLaw_cons (h : Fin (R.B + 1)) :
    chainLaw R h = ∑ k, R.K h k • (chainLaw R k).map (consSeq h) := by
  have hm : Measurable (consSeq h : (ℕ → Fin (R.B + 1)) → ℕ → Fin (R.B + 1)) :=
    measurable_consSeq.comp (measurable_const.prodMk measurable_id)
  have hsum : ∑ k, R.K h k = 1 := by rw [← tsum_fintype (L := .unconditional _), PMF.tsum_coe]
  have hcyl : ∀ (n : ℕ) (v : ℕ → Fin (R.B + 1)), MeasurableSet (initialCylinder n v) := by
    intro n v
    simp only [initialCylinder, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurableSet_singleton (v j)).preimage (measurable_pi_apply j)
  refine ext_of_initialCylinder (fun n v => ?_) ?_
  swap
  · simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hm .univ, Set.preimage_univ, measure_univ, mul_one, hsum]
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply hm (hcyl n v), chainLaw_initialCylinder]
  cases n with
  | zero =>
    have e : consSeq h ⁻¹' initialCylinder 0 v
        = if v 0 = h then Set.univ else (∅ : Set (ℕ → Fin (R.B + 1))) := by
      ext x
      split_ifs with h0 <;> simp [initialCylinder, consSeq, h0, eq_comm]
    rw [e]
    split_ifs <;> simp [hsum]
  | succ n =>
    have e : consSeq h ⁻¹' initialCylinder (n + 1) v
        = if v 0 = h then initialCylinder n (fun j => v (j + 1))
          else (∅ : Set (ℕ → Fin (R.B + 1))) := by
      ext x
      split_ifs with h0
      · refine ⟨fun hx j hj => hx (j + 1) (by omega), fun hx j hj => ?_⟩
        cases j with
        | zero => exact h0.symm
        | succ j => exact hx j (by omega)
      · exact iff_of_false (fun hx => h0 (hx 0 (by omega)).symm) (Set.notMem_empty _)
    rw [e]
    split_ifs with h0
    · simp only [chainLaw_initialCylinder, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.prod_range_succ', h0, mul_comm]
    · simp

/-- The same for the chains at all sites, one of which makes the step. -/
lemma heightStack_cons (x : V → Fin (R.B + 1)) (i : V) :
    heightStack R x = ∑ k, R.K (x i) k
      • (heightStack R (Function.update x i k)).map (consAt i (x i)) := by
  unfold heightStack
  rw [Measure.infinitePi_eq_pi]
  refine Measure.pi_eq fun B hB => ?_
  have hm : Measurable (consSeq (x i) : (ℕ → Fin (R.B + 1)) → ℕ → Fin (R.B + 1)) :=
    measurable_consSeq.comp (measurable_const.prodMk measurable_id)
  have hbox := MeasurableSet.univ_pi hB
  have hpre : consAt i (x i) ⁻¹' Set.pi Set.univ B
      = Set.pi Set.univ (Function.update B i (consSeq (x i) ⁻¹' B i)) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    refine forall_congr' fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp [consAt]
    · simp [consAt, hj]
  rw [Measure.finsetSum_apply,
    ← Finset.mul_prod_erase _ (fun l => chainLaw R (x l) (B l)) (Finset.mem_univ i)]
  conv_rhs => rw [chainLaw_cons R (x i)]
  rw [Measure.finsetSum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply (measurable_consAt i (x i)) hbox, Measure.map_apply hm (hB i), hpre,
    Measure.infinitePi_eq_pi, Measure.pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, Function.update_self,
    mul_assoc]
  refine congrArg _ (congrArg _ (Finset.prod_congr rfl fun j hj => ?_))
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
    Function.update_of_ne (Finset.ne_of_mem_erase hj)]

omit [DecidableEq V] [Fintype V] in
/-- The chain at `i` starts at the height of `i`. -/
lemma ae_start (x : V → Fin (R.B + 1)) (i : V) : ∀ᵐ b ∂heightStack R x, b i 0 = x i := by
  have h1 : ∀ᵐ c ∂chainLaw R (x i), c 0 = x i := by
    have e : {c : ℕ → Fin (R.B + 1) | c 0 = x i} = initialCylinder 0 fun _ => x i := by
      ext c
      simp [initialCylinder]
    have hm : MeasurableSet {c : ℕ → Fin (R.B + 1) | c 0 = x i} :=
      (measurableSet_singleton (x i)).preimage (measurable_pi_apply 0)
    exact (mem_ae_iff_prob_eq_one hm).2 (by rw [e, chainLaw_initialCylinder]; simp)
  exact (measurePreserving_eval_infinitePi (fun l => chainLaw R (x l)) i).quasiMeasurePreserving.ae
    h1

/-! ### The forward reading -/

variable {R} {d : ℕ} {W : Finset (Site d)}

lemma fwd_succ (t : ℕ) (s : State R W) (e : W → ℕ → Fin d × Bool) (b : W → ℕ → Fin (R.B + 1))
    (h : ∃ i, 1 ≤ s.2 i) :
    fwd (t + 1) s e b = fwd t
      (receive s h.choose (b h.choose 1)
        fun n : Fin ((s.1 h.choose : ℕ) + 1 - b h.choose 1) => e h.choose n)
      (dropAt h.choose ((s.1 h.choose : ℕ) + 1 - b h.choose 1) e) (dropAt h.choose 1 b) :=
  dite_eq_left (c := ∃ i, 1 ≤ s.2 i) h

lemma measurableSet_fwd (t : ℕ) (s y : State R W) :
    MeasurableSet {p : (W → ℕ → Fin d × Bool) × (W → ℕ → Fin (R.B + 1)) |
      fwd t s p.1 p.2 = y} := by
  induction t generalizing s with
  | zero => exact MeasurableSet.const (s = y)
  | succ t ih =>
    by_cases h : ∃ i, 1 ≤ s.2 i
    swap
    · simp only [fwd_stuck _ _ _ _ h]
      exact MeasurableSet.const (s = y)
    set i := h.choose with hi
    have e1 : {p : (W → ℕ → Fin d × Bool) × (W → ℕ → Fin (R.B + 1)) |
          fwd (t + 1) s p.1 p.2 = y}
        = ⋃ (k : Fin (R.B + 1)) (a : Fin ((s.1 i : ℕ) + 1 - k) → Fin d × Bool),
          ({p : (W → ℕ → Fin d × Bool) × (W → ℕ → Fin (R.B + 1)) | p.2 i 1 = k}
            ∩ {p | ∀ n : Fin ((s.1 i : ℕ) + 1 - k), p.1 i n = a n})
          ∩ Prod.map (dropAt i ((s.1 i : ℕ) + 1 - k)) (dropAt i 1) ⁻¹'
            {p | fwd t (receive s i k a) p.1 p.2 = y} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Prod.map_fst, Prod.map_snd, fwd_succ _ _ _ _ h, ← hi]
      constructor
      · exact fun hp => ⟨p.2 i 1, fun n => p.1 i n, ⟨rfl, fun _ => rfl⟩, hp⟩
      · rintro ⟨k, a, ⟨rfl, ha⟩, hp⟩
        obtain rfl := funext ha
        exact hp
    rw [e1]
    refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun a => ?_
    refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_)
      (((measurable_dropAt _ _).prodMap (measurable_dropAt _ _)) (ih _))
    · exact (measurableSet_singleton k).preimage
        ((measurable_pi_apply 1).comp ((measurable_pi_apply i).comp measurable_snd))
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun n => (measurableSet_singleton (a n)).preimage
        ((measurable_pi_apply (n : ℕ)).comp ((measurable_pi_apply i).comp measurable_fst))

lemma fwd_law [NeZero d] (t : ℕ) (s y : State R W) :
    ((dirStack (gridNet d W)).prod (heightStack R s.1)) {p | fwd t s p.1 p.2 = y}
      = run t s y := by
  set q : Measure (Fin d × Bool) := (PMF.uniformOfFintype (Fin d × Bool)).toMeasure with hq
  have hdir : dirStack (gridNet d W)
      = Measure.infinitePi fun _ : W => Measure.infinitePi fun _ : ℕ => q := rfl
  have : IsProbabilityMeasure (dirStack (gridNet d W)) := by rw [hdir]; infer_instance
  have hH : ∀ x : W → Fin (R.B + 1), IsProbabilityMeasure (heightStack R x) := by
    intro x
    unfold heightStack
    infer_instance
  induction t generalizing s with
  | zero =>
    have := hH s.1
    rw [run, PMF.pure_apply]
    by_cases h : y = s
    · subst h
      simp [fwd]
    · simp [fwd, h, Ne.symm h]
  | succ t ih =>
    by_cases h : ∃ i, 1 ≤ s.2 i
    swap
    · have := hH s.1
      have hrun : ∀ n, run n s = PMF.pure s := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn => simp [run, StoredChips.step, h, ihn]
      rw [hrun, PMF.pure_apply]
      simp only [fwd_stuck _ _ _ _ h]
      by_cases hy : y = s
      · subst hy
        simp
      · simp [hy, Ne.symm hy]
    set i := h.choose with hi
    have hS := measurableSet_fwd (t + 1) s y
    rw [Measure.prod_apply_symm hS]
    have hFm := measurable_measure_prodMk_right (μ := dirStack (gridNet d W)) hS
    rw [heightStack_cons R s.1 i, lintegral_finsetSum_measure]
    have key : ∀ k : Fin (R.B + 1),
        ∫⁻ b, dirStack (gridNet d W)
            ((fun e => (e, b)) ⁻¹' {p | fwd (t + 1) s p.1 p.2 = y})
          ∂(R.K (s.1 i) k • (heightStack R (Function.update s.1 i k)).map (consAt i (s.1 i)))
        = R.K (s.1 i) k * ∑ a : Fin ((s.1 i : ℕ) + 1 - k) → Fin d × Bool,
          PMF.uniformOfFintype (Fin ((s.1 i : ℕ) + 1 - k) → Fin d × Bool) a
            * run t (receive s i k a) y := by
      intro k
      rw [lintegral_smul_measure, lintegral_map hFm (measurable_consAt _ _), smul_eq_mul]
      refine congrArg _ ?_
      have hm := fun a : Fin ((s.1 i : ℕ) + 1 - k) → Fin d × Bool =>
        measurable_measure_prodMk_right (μ := dirStack (gridNet d W))
          (measurableSet_fwd t (receive s i k a) y)
      have hae : ∀ᵐ b ∂heightStack R (Function.update s.1 i k),
          dirStack (gridNet d W)
              ((fun e => (e, consAt i (s.1 i) b)) ⁻¹' {p | fwd (t + 1) s p.1 p.2 = y})
            = ∑ a : Fin ((s.1 i : ℕ) + 1 - k) → Fin d × Bool,
              PMF.uniformOfFintype (Fin ((s.1 i : ℕ) + 1 - k) → Fin d × Bool) a
                * dirStack (gridNet d W)
                  ((fun e => (e, b)) ⁻¹' {p | fwd t (receive s i k a) p.1 p.2 = y}) := by
        filter_upwards [ae_start R (Function.update s.1 i k) i] with b hb
        rw [Function.update_self] at hb
        have hset : (fun e => (e, consAt i (s.1 i) b)) ⁻¹' {p | fwd (t + 1) s p.1 p.2 = y}
            = {e | dropAt i ((s.1 i : ℕ) + 1 - k) e
                ∈ (fun a : Fin ((s.1 i : ℕ) + 1 - k) → Fin d × Bool =>
                  {e' | fwd t (receive s i k a) e' b = y}) fun n => e i n} := by
          ext e
          have h1 : consAt i (s.1 i) b i 1 = k := by simp [consAt, consSeq, hb]
          have h2 : dropAt i 1 (consAt i (s.1 i) b) = b := by
            rw [dropAt_consAt i 0, dropAt_zero]
          simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          rw [fwd_succ t s e _ h, ← hi, h2, h1]
        have hmP : ∀ a : Fin ((s.1 i : ℕ) + 1 - k) → Fin d × Bool,
            MeasurableSet {e' | fwd t (receive s i k a) e' b = y} := fun a =>
          measurable_prodMk_right (measurableSet_fwd t (receive s i k a) y)
        rw [hset, hdir, infinitePi_split q i _ _ hmP]
        refine Finset.sum_congr rfl fun a _ => congrArg₂ _ ?_ rfl
        simp only [hq, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]
      rw [lintegral_congr_ae hae, lintegral_finsetSum _ fun a _ => (hm a).const_mul _]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [lintegral_const_mul _ (hm a)]
      refine congrArg _ ?_
      rw [← Measure.prod_apply_symm (measurableSet_fwd t (receive s i k a) y)]
      exact ih (receive s i k a)
    rw [Finset.sum_congr rfl fun k _ => key k, run, StoredChips.step, dite_eq_left h, PMF.bind_bind,
      PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
    rw [PMF.bind_map, PMF.bind_apply, tsum_fintype]
    rfl

/-- The first statement of `P5a`. -/
theorem P5aRun_holds : P5aRun := fun _ _ _ _ t s y => fwd_law t s y

end HeightStacks
