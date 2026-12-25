import StoredChips.SourceShift
import StoredChipsThreshold.HeldParticleVisits
import StoredChipsThreshold.StationaryStacksHeights

/-!
`StationaryFromStored`. The run from `B` particles at every site that keeps
independent heights of the law `mu` has at its end the law of the terminal heights for the source
`B`, which is `π_V`, as the law of the terminal heights is the same for all sources.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule Heights)

namespace HeightStacks.Threshold.Sampler

/-! ### The run in `V` reads its stacks on `V` only -/

section Congr

variable {d B : ℕ} {V : Finset (Site d)} {t t' : Site d → ℕ} {e e' : DirSt d}
  {b b' : Site d → ℕ → Fin (B + 1)}

theorem deliver_congr (he : ∀ y ∈ V, e y = e' y) {u u' : Site d → ℕ} (hu : ∀ y ∈ V, u y = u' y)
    (x : Site d) : deliver V e u x = deliver V e' u' x :=
  Finset.sum_congr rfl fun y hy => by
    unfold sentTo
    rw [he y hy, hu y hy]

theorem terminal_congr (ht : ∀ y ∈ V, t y = t' y) (he : ∀ y ∈ V, e y = e' y)
    (hb : ∀ y ∈ V, b y = b' y) {x : Site d} (hx : x ∈ V) :
    terminal V t (e, b) x = terminal V t' (e', b') x := by
  have hr : required V t e b = required V t' e' b' := by
    funext u y
    unfold required
    refine ite_congr rfl (fun hy => ?_) fun _ => rfl
    rw [ht y hy, hb y hy]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun z hz => ?_))
    have h : sentTo e z y = sentTo e' z y := by
      funext n
      unfold sentTo
      rw [he z hz]
    rw [h]
  have hj : madeJumps V t (e, b) = madeJumps V t' (e', b') := by
    funext y
    change (sInf {u | required V t e b u ≤ u} y).toNat
      = (sInf {u | required V t' e' b' u ≤ u} y).toNat
    rw [hr]
  have ha : arrived V t (e, b) x = arrived V t' (e', b') x := by
    unfold arrived
    rw [ite_eq_left hx, ite_eq_left hx, ht x hx, hj]
    exact congrArg _ (deliver_congr he (fun _ _ => rfl) x)
  change b x (arrived V t (e, b) x) = b' x (arrived V t' (e', b') x)
  rw [ha, hb x hx]

theorem restart_congr (he : ∀ y ∈ V, e y = e' y) (hb : ∀ y ∈ V, b y = b' y) {x : Site d}
    (hx : x ∈ V) : restartHeights V (e, b) x = restartHeights V (e', b') x := by
  have hE : ∀ y ∈ V, excess V b y = excess V b' y := fun y hy => by
    unfold excess
    rw [hb y hy]
  refine terminal_congr (fun y _ => deliver_congr he hE y) (fun y hy => ?_) hb hx
  funext k
  change e y (excess V b y + k) = e' y (excess V b' y + k)
  rw [he y hy, hE y hy]

end Congr

/-! ### Measurability -/

/-- A measurable sequence read at a measurable place. -/
theorem measurable_read_at {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {N : α → ℕ}
    {f : α → ℕ → β} (hN : Measurable N) (hf : Measurable f) : Measurable fun a => f a (N a) :=
  (measurable_from_prod_countable_right (f := fun q : ℕ × (ℕ → β) => q.2 q.1)
    fun n => measurable_pi_apply n).comp (hN.prodMk hf)

theorem measurable_restart {d B : ℕ} (V : Finset (Site d)) (x : Site d) :
    Measurable fun ω : DirSt d × (Site d → ℕ → Fin (B + 1)) => restartHeights V ω x := by
  have he : ∀ y, Measurable fun ω : DirSt d × (Site d → ℕ → Fin (B + 1)) => ω.1 y := fun y =>
    (measurable_pi_apply y).comp measurable_fst
  have hb : ∀ y, Measurable fun ω : DirSt d × (Site d → ℕ → Fin (B + 1)) => ω.2 y := fun y =>
    (measurable_pi_apply y).comp measurable_snd
  have hE : ∀ y, Measurable fun ω : DirSt d × (Site d → ℕ → Fin (B + 1)) => excess V ω.2 y := by
    intro y
    unfold excess
    split_ifs
    · have h := (measurable_of_countable fun h : Fin (B + 1) => B - (h : ℕ)).comp
        ((measurable_pi_apply 0).comp (hb y))
      exact h
    · exact measurable_const
  have ht : Measurable fun ω : DirSt d × (Site d → ℕ → Fin (B + 1)) =>
      deliver V ω.1 (excess V ω.2) := by
    refine Measurable.of_eval fun y => ?_
    have h := (Held.measurable_deliver V y).comp ((Measurable.of_eval hE).prodMk measurable_fst)
    exact h
  have ha : Measurable fun ω : DirSt d × (Site d → ℕ → Fin (B + 1)) =>
      after ω.1 (excess V ω.2) := by
    refine Measurable.of_eval fun y => Measurable.of_eval fun k => ?_
    have h := measurable_read_at ((hE y).add_const k) (he y)
    exact h
  have hj : Measurable fun ω : DirSt d × (Site d → ℕ → Fin (B + 1)) =>
      madeJumps V (deliver V ω.1 (excess V ω.2)) (after ω.1 (excess V ω.2), ω.2) := by
    refine Measurable.of_eval fun y => ?_
    have h := (measurable_of_countable ENat.toNat).comp
      ((measurable_jumps V y).comp (ht.prodMk (ha.prodMk measurable_snd)))
    exact h
  have hA : Measurable fun ω : DirSt d × (Site d → ℕ → Fin (B + 1)) =>
      arrived V (deliver V ω.1 (excess V ω.2)) (after ω.1 (excess V ω.2), ω.2) x := by
    unfold arrived
    split_ifs
    · have h1 := (measurable_pi_apply x).comp ht
      have h2 := (Held.measurable_deliver V x).comp (hj.prodMk ha)
      exact h1.add h2
    · exact measurable_const
  have h := measurable_read_at hA (hb x)
  exact h

theorem measurable_extend {d : ℕ} {V : Finset (Site d)} {α : Type} [MeasurableSpace α] (a : α) :
    Measurable fun f : V → α => extend f a := by
  refine Measurable.of_eval fun x => ?_
  unfold extend
  split_ifs
  exacts [measurable_pi_apply _, measurable_const]

/-! ### The laws on `V` -/

variable {R : Rule} {d : ℕ} [NeZero d] {V : Finset (Site d)}

/-- The terminal heights of the run, read from stacks on `V`. -/
noncomputable def endHeights (R : Rule) (V : Finset (Site d))
    (p : (V → ℕ → Fin d × Bool) × (V → ℕ → Fin (R.B + 1))) : Heights R V :=
  fun i => restartHeights V (extend p.1 fun _ => ((0 : Fin d), true), extend p.2 fun _ => 0) i

theorem measurable_endHeights : Measurable (endHeights R V) := by
  have h1 : Measurable fun p : (V → ℕ → Fin d × Bool) × (V → ℕ → Fin (R.B + 1)) =>
      extend p.1 fun _ => ((0 : Fin d), true) := (measurable_extend _).comp measurable_fst
  have h2 : Measurable fun p : (V → ℕ → Fin d × Bool) × (V → ℕ → Fin (R.B + 1)) =>
      extend p.2 fun _ => 0 := (measurable_extend _).comp measurable_snd
  refine Measurable.of_eval fun i => ?_
  have h := (measurable_restart V (i : Site d)).comp (h1.prodMk h2)
  exact h

/-- The run from the kept heights `x`, on stacks on `V`. -/
theorem stackLaw_end (x y : Heights R V) :
    stackLaw R d (extend x 0) {ω | ∀ i : V, restartHeights V ω i = y i}
      = ((dirStack (gridNet d V)).prod (heightStack R x)) (endHeights R V ⁻¹' {y}) := by
  have hchain : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by
    unfold chainLaw
    infer_instance
  have h1 : Measure.map (fun (e : DirSt d) (i : V) => e i) (dirLaw d) = dirStack (gridNet d V) :=
    ArwStacks.infinitePi_comp_inj
      (Measure.infinitePi fun _ : ℕ => (PMF.uniformOfFintype (Fin d × Bool)).toMeasure)
      (Subtype.val : V → Site d) Subtype.val_injective
  have h2 : Measure.map (fun (b : HtSt R d) (i : V) => b i) (heightLaw R d (extend x 0))
      = heightStack R x := by
    have h : Measure.map (fun (b : HtSt R d) (i : V) => b i) (heightLaw R d (extend x 0))
        = Measure.infinitePi fun i : V => chainLaw R (extend x 0 (i : Site d)) :=
      Measure.infinitePi_map_restrict' (μ := fun z => chainLaw R (extend x 0 z))
        (I := (V : Set (Site d)))
    rw [h]
    unfold heightStack
    simp only [extend_coe]
  have hm1 : Measurable fun (e : DirSt d) (i : V) => e i :=
    Measurable.of_eval fun i => measurable_pi_apply (i : Site d)
  have hm2 : Measurable fun (b : HtSt R d) (i : V) => b i :=
    Measurable.of_eval fun i => measurable_pi_apply (i : Site d)
  have hd : IsProbabilityMeasure (dirLaw d) := by
    unfold dirLaw
    infer_instance
  have hh : IsProbabilityMeasure (heightLaw R d (extend x 0)) := by
    unfold heightLaw
    infer_instance
  rw [← h1, ← h2, Measure.map_prod_map _ _ hm1 hm2, Measure.map_apply (hm1.prodMap hm2)
    (measurable_endHeights (measurableSet_singleton y))]
  refine congrArg _ (Set.ext fun ω => ?_)
  have h : ∀ i : V, restartHeights V ω i
      = endHeights R V (fun i => ω.1 i, fun i => ω.2 i) i := fun i =>
    restart_congr (fun z hz => (extend_coe (fun i : V => ω.1 i) _ ⟨z, hz⟩).symm)
      (fun z hz => (extend_coe (fun i : V => ω.2 i) _ ⟨z, hz⟩).symm) i.2
  change (∀ i : V, restartHeights V ω i = y i)
    ↔ endHeights R V (fun i => ω.1 i, fun i => ω.2 i) = y
  simp only [h, funext_iff]

omit [NeZero d] in
theorem measurable_env : Measurable fun ω : Env (Fin (R.B + 1)) fun _ : V => Fin d × Bool =>
    (posDirs ω, laterHeights ω) :=
  (Measurable.of_eval fun i => Measurable.of_eval fun _ =>
    (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
  (Measurable.of_eval fun i => Measurable.of_eval fun _ =>
    (measurable_seq_at _).comp ((measurable_pi_apply i).comp measurable_snd))

/-- The first claim of `StationaryStacksHeights` for all measurable sets of directions and heights
together. -/
theorem lawF_joint (h8 : StationaryStacksHeights) {mu : PMF (Fin (R.B + 1))}
    (hmu : IsSiteLaw R mu (siteLaw R))
    (x : Heights R V) {T : Set ((V → ℕ → Fin d × Bool) × (V → ℕ → Fin (R.B + 1)))}
    (hT : MeasurableSet T) :
    (gridNet d V).lawF (nuK R V)
        {ω | (posDirs ω, laterHeights ω) ∈ T ∧ (fun i => laterHeights ω i 0) = x}
      = (∏ i, mu (x i)) * ((dirStack (gridNet d V)).prod (heightStack R x)) T := by
  have hchain : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by
    unfold chainLaw
    infer_instance
  have hs : IsProbabilityMeasure (heightStack R x) := by
    unfold heightStack
    infer_instance
  have hd : IsProbabilityMeasure (dirStack (gridNet d V)) := by
    unfold dirStack
    infer_instance
  have hG : Measurable fun ω : Env (Fin (R.B + 1)) fun _ : V => Fin d × Bool =>
      (posDirs ω, laterHeights ω) := measurable_env
  have hfin := (dirStack (gridNet d V)).smul_finite
    (c := ∏ i, mu (x i)) (ENNReal.prod_ne_top fun i _ => mu.apply_ne_top _)
  have h := Measure.prod_eq (μ := (∏ i, mu (x i)) • dirStack (gridNet d V)) (ν := heightStack R x)
    (μν := (((gridNet d V).lawF (nuK R V)).restrict
      {ω | (fun i => laterHeights ω i 0) = x}).map fun ω => (posDirs ω, laterHeights ω))
    fun D H hD hH => by
      rw [Measure.map_apply hG (hD.prod hH), Measure.restrict_apply (hG (hD.prod hH)),
        Measure.smul_apply, smul_eq_mul, mul_assoc, ← (h8 R mu hmu d V).1 x D H hD hH]
      refine congrArg _ (Set.ext fun ω => ?_)
      exact and_comm.trans (and_congr_left' funext_iff)
  have h' := congrArg (fun m => m T) h
  simp only [Measure.prod_smul_left, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply hG hT, Measure.restrict_apply (hG hT)] at h'
  exact h'.symm

end HeightStacks.Threshold.Sampler

namespace HeightStacks.Threshold

open Sampler

theorem stationaryFromStored_holds : StationaryStacksHeights → StationaryFromStored := by
  intro h8 R mu hmu d _ V y
  have hst : Stationary (nuK R V) := P3a1_holds.2 (Fin (R.B + 1)) (siteLaw R) (P3a1_holds.1 R).2 V
  have hfin : IsFiniteMeasure ((gridNet d V).lawF (nuK R V)) := by
    unfold Net.lawF
    infer_instance
  have hend : Measurable fun ω : Env (Fin (R.B + 1)) fun _ : V => Fin d × Bool =>
      endHeights R V (posDirs ω, laterHeights ω) := by
    have h := (measurable_endHeights (R := R) (V := V)).comp measurable_env
    exact h
  have hzero : Measurable fun ω : Env (Fin (R.B + 1)) fun _ : V => Fin d × Bool =>
      (fun i => laterHeights ω i 0 : Heights R V) :=
    Measurable.of_eval fun i =>
      (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_env.snd)
  -- the terminal law is that of the source `B`, which is the end of the run
  have hstat : (gridNet d V).stat (nuK R V)
      = ((gridNet d V).lawF (nuK R V)).map fun ω => endHeights R V (posDirs ω, laterHeights ω) := by
    rw [← (P4a_holds (Fin (R.B + 1)) V _ (gridNet d V) (nuK R V)).2.2.2 hst
      (ArwStacks.GridTransient_holds d V) fun _ => (R.B : ℤ)]
    exact Measure.map_congr ((h8 R mu hmu d V).2.mono fun ω h => funext h)
  have hS : MeasurableSet {ω : Env (Fin (R.B + 1)) fun _ : V => Fin d × Bool |
      endHeights R V (posDirs ω, laterHeights ω) = y} := hend (measurableSet_singleton y)
  unfold statVec
  rw [hstat, ENNReal.ofReal_toReal (measure_ne_top _ _), Measure.map_apply hend
    (measurableSet_singleton y)]
  calc _ = ∑ x : Heights R V, ((gridNet d V).lawF (nuK R V)).restrict
          {ω | endHeights R V (posDirs ω, laterHeights ω) = y}
          ((fun ω => fun i => laterHeights ω i 0) ⁻¹' {x}) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [stackLaw_end, ← lawF_joint h8 hmu x (measurable_endHeights (measurableSet_singleton y)),
          Measure.restrict_apply (hzero (measurableSet_singleton x))]
        exact congrArg _ (Set.ext fun ω => and_comm)
    _ = _ := by
        rw [sum_measure_preimage_singleton _ fun x _ => hzero (measurableSet_singleton x),
          Finset.coe_univ, Set.preimage_univ, Measure.restrict_apply_univ]
        rfl

end HeightStacks.Threshold
