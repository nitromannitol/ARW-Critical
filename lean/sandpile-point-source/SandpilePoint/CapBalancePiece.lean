/-
The mass balance of the truncated stabilization, `e:cap_bal` (l.981-983), for the woven lists:
`CapBalancePiece`. The law of the entry number `j` depends on `j`; for every `j` the chance of an
arrow is `2 d` times the chance of one given arrow.

Copied, at commit ad3ed2e, from ArwPoint/CapBalance.lean, with the law of the woven
lists in place of `instrLaw`; `arrowLaw_singleton` is from ArwPoint/ArrowPush.lean.
-/
import SandpilePoint.Pieces
import ArwPoint.CapIndep
import ArwStacks.S1c1

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped ENNReal

namespace SandpilePoint

variable {d : ℕ}

private lemma arrowLaw_singleton (p : Fin d × Bool) :
    arrowLaw d {p} = ENNReal.ofReal (1 / (2 * d)) := by
  unfold arrowLaw
  rw [Measure.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

/-- At every index "some arrow" has `2 d` times the chance of one given arrow. -/
private lemma stepLaw_arrows (j : ℕ) (p : Fin d × Bool) :
    stepLaw d j (⋃ q ∈ (Finset.univ : Finset (Fin d × Bool)), {some q})
      = (2 * d : ℕ) * stepLaw d j {some p} := by
  have hsome : ∀ q : Fin d × Bool, stepLaw d j {some q}
      = stepLaw d j {some p} := by
    intro q
    unfold stepLaw
    split_ifs with h
    · simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := ({some q} : Set (Instr d)))),
        Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := ({some p} : Set (Instr d))))]
    · have hpre : ∀ r : Fin d × Bool, (some : Fin d × Bool → Instr d) ⁻¹' {some r} = {r} :=
        fun r => by
          ext
          simp
      rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
        Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete, hpre, hpre,
        arrowLaw_singleton, arrowLaw_singleton]
  rw [measure_biUnion_finset (fun a _ b _ hab => by simpa using hab) fun _ _ => .of_discrete]
  simp only [hsome, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, mul_comm d 2]

private lemma cast_card_eq_tsum (u : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (((Finset.range u).filter p).card : ℝ≥0∞) = ∑' j, if j < u ∧ p j then 1 else 0 := by
  rw [tsum_eq_sum (s := Finset.range u) fun j hj => by
    rw [ite_eq_right fun h => hj (Finset.mem_range.2 h.1)], Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [Finset.mem_range.1 hj]

/-- The mean number of the first `capCount y` instructions of `y` which lie in `S`. -/
private lemma lintegral_card_used [NeZero d] (hind : EntryIndepW)
    (hinf : ∀ᵐ ins ∂wovenMeasure d, ∀ y : Site d, {j | ins y j ≠ none}.Infinite)
    (V : Finset (Site d))
    (K : ℕ) (h : Site d → ℕ) (y : Site d) (S : Set (Instr d)) [DecidablePred (· ∈ S)] :
    ∫⁻ ins, (((Finset.range (capCount d V K (h, ins) y).toNat).filter
          fun j => ins y j ∈ S).card : ℝ≥0∞) ∂wovenMeasure d
      = ∑' j, wovenMeasure d {ins | j < (capCount d V K (h, ins) y).toNat}
          * stepLaw d j S := by
  have hu : Measurable fun ins : Site d → ℕ → Instr d => (capCount d V K (h, ins) y).toNat :=
    (measurable_of_countable ENat.toNat).comp (measurable_capCount V K h y)
  have hA : ∀ j : ℕ, MeasurableSet {ins : Site d → ℕ → Instr d |
      j < (capCount d V K (h, ins) y).toNat} := fun j => hu (measurableSet_Ioi (a := j))
  have hS : ∀ j : ℕ, MeasurableSet {ins : Site d → ℕ → Instr d | ins y j ∈ S} := fun j =>
    (measurable_pi_apply j).comp (measurable_pi_apply y) (MeasurableSet.of_discrete (s := S))
  have hfin : ∀ᵐ ins ∂wovenMeasure d, capCount d V K (h, ins) y ≠ ⊤ := by
    filter_upwards [hinf] with ins hins
    obtain ⟨l, -, hc⟩ := exists_capCount (V := V) (K := K) (h := h) hins
    rw [hc y]
    exact ENat.natCast_ne_top _
  -- the events `j < count` do not depend on instruction `j`
  have hsplit : ∀ j : ℕ, wovenMeasure d
      ({ins | j < (capCount d V K (h, ins) y).toNat} ∩ {ins | ins y j ∈ S})
        = wovenMeasure d {ins | j < (capCount d V K (h, ins) y).toNat} * stepLaw d j S := by
    intro j
    have hB : MeasurableSet {ins : Site d → ℕ → Instr d |
        (j : ℕ∞) < capCount d V K (h, ins) y} :=
      measurable_capCount V K h y (MeasurableSet.of_discrete (s := Set.Ioi (j : ℕ∞)))
    have hae : {ins : Site d → ℕ → Instr d | j < (capCount d V K (h, ins) y).toNat}
        =ᵐ[wovenMeasure d] {ins | (j : ℕ∞) < capCount d V K (h, ins) y} := by
      filter_upwards [hfin] with ins hins
      refine propext ?_
      lift capCount d V K (h, ins) y to ℕ using hins with n
      simp
    rw [measure_congr (hae.inter (Filter.EventuallyEq.refl _ _)), measure_congr hae]
    exact hind d y j _ hB (fun _ _ hag hm => lt_capCount_congr hag hm) S
  have hm : ∀ j : ℕ, Measurable fun ins : Site d → ℕ → Instr d =>
      if j < (capCount d V K (h, ins) y).toNat ∧ ins y j ∈ S then (1 : ℝ≥0∞) else 0 := fun j =>
    Measurable.ite ((hA j).inter (hS j)) measurable_const measurable_const
  simp only [cast_card_eq_tsum]
  rw [lintegral_tsum fun j => (hm j).aemeasurable]
  refine tsum_congr fun j => ?_
  rw [← hsplit j, ← lintegral_indicator_one ((hA j).inter (hS j))]
  refine lintegral_congr fun ins => ?_
  simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.one_apply]

/-- The mean number of jumps from `y` to a neighbour is `1 / (2d)` of the mean of its jumps. -/
private lemma integral_jumpsTo [NeZero d] (hind : EntryIndepW)
    (hinf : ∀ᵐ ins ∂wovenMeasure d, ∀ y : Site d, {j | ins y j ≠ none}.Infinite)
    (V : Finset (Site d))
    (K : ℕ) (h : Site d → ℕ) (y : Site d) (p : Fin d × Bool) :
    ∫ ins, (jumpsTo d (h, ins) y (nbr y p) (capCount d V K (h, ins) y).toNat : ℝ)
        ∂wovenMeasure d
      = capMW d V K h y / (2 * d) := by
  classical
  set u : (Site d → ℕ → Instr d) → ℕ := fun ins => (capCount d V K (h, ins) y).toNat with hu
  have hum : Measurable u :=
    (measurable_of_countable ENat.toNat).comp (measurable_capCount V K h y)
  have hcast : ∀ f : (Site d → ℕ → Instr d) → ℕ, Measurable f →
      ∫ ins, (f ins : ℝ) ∂wovenMeasure d
        = (∫⁻ ins, (f ins : ℝ≥0∞) ∂wovenMeasure d).toReal := by
    intro f hf
    have hf' : Measurable fun ins => (f ins : ℝ≥0∞) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp hf
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => Nat.cast_nonneg _)
      (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hf).aestronglyMeasurable)]
    simp only [ENNReal.ofReal_natCast]
  have hJ : Measurable fun ins => capJumps d V K (h, ins) y := measurable_capJumps V K h y
  have hT : Measurable fun ins => jumpsTo d (h, ins) y (nbr y p) (u ins) := by
    have h2 : Measurable fun q : ℕ × (Site d → ℕ → Instr d) =>
        jumpsTo d (h, q.2) y (nbr y p) q.1 :=
      measurable_from_prod_countable_right fun n => measurable_jumpsTo h y (nbr y p) n
    exact h2.comp (hum.prodMk measurable_id)
  have hone : ∫⁻ ins, (jumpsTo d (h, ins) y (nbr y p) (u ins) : ℝ≥0∞) ∂wovenMeasure d
      = ∑' j, wovenMeasure d {ins | j < u ins} * stepLaw d j {some p} := by
    rw [← lintegral_card_used hind hinf V K h y {some p}]
    refine lintegral_congr fun ins => ?_
    unfold jumpsTo
    refine congrArg (fun s : Finset ℕ => (s.card : ℝ≥0∞)) (Finset.filter_congr fun j _ => ?_)
    change (∃ q, ins y j = some q ∧ nbr y q = nbr y p) ↔ ins y j = some p
    exact ⟨fun ⟨q, hq, e⟩ => by rw [hq, ArwStacks.Trap.nbr_inj y e], fun e => ⟨p, e, rfl⟩⟩
  have hall : ∫⁻ ins, (capJumps d V K (h, ins) y : ℝ≥0∞) ∂wovenMeasure d
      = ∑' j, wovenMeasure d {ins | j < u ins}
          * stepLaw d j (⋃ q ∈ (Finset.univ : Finset (Fin d × Bool)), {some q}) := by
    rw [← lintegral_card_used hind hinf V K h y]
    refine lintegral_congr fun ins => ?_
    unfold capJumps jumpsOut
    refine congrArg (fun s : Finset ℕ => (s.card : ℝ≥0∞)) (Finset.filter_congr fun j _ => ?_)
    change ins y j ≠ none ↔ ins y j ∈ ⋃ q ∈ (Finset.univ : Finset (Fin d × Bool)), {some q}
    cases ins y j <;> simp
  have htot : (∑' j, wovenMeasure d {ins | j < u ins}
          * stepLaw d j (⋃ q ∈ (Finset.univ : Finset (Fin d × Bool)), {some q}))
      = (2 * d : ℕ) * ∑' j, wovenMeasure d {ins | j < u ins} * stepLaw d j {some p} := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [stepLaw_arrows j p, mul_left_comm]
  unfold capMW
  rw [hcast _ hT, hcast _ hJ, hone, hall, htot,
    ENNReal.toReal_mul (a := ((2 * d : ℕ) : ℝ≥0∞)), ENNReal.toReal_natCast]
  have h2d : ((2 * d : ℕ) : ℝ) = 2 * d := by push_cast; ring
  have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [h2d]
  field_simp

/-! ### The statement -/

theorem CapBalancePiece_holds : CapBalancePiece := by
  intro hstab hind hfacts d _ _ V K h _ x _
  obtain ⟨hprob, hae⟩ := hfacts d
  have hinf : ∀ᵐ ins ∂wovenMeasure d, ∀ y : Site d, {j | ins y j ≠ none}.Infinite := by
    filter_upwards [hae] with ins hi
    exact hi.2
  set u : (Site d → ℕ → Instr d) → Site d → ℕ := fun ins y => (capCount d V K (h, ins) y).toNat
    with hu
  have hum : ∀ y, Measurable fun ins => u ins y := fun y =>
    (measurable_of_countable ENat.toNat).comp (measurable_capCount V K h y)
  have hTm : ∀ y, Measurable fun ins => jumpsTo d (h, ins) y x (u ins y) := fun y => by
    have h2 : Measurable fun q : ℕ × (Site d → ℕ → Instr d) => jumpsTo d (h, q.2) y x q.1 :=
      measurable_from_prod_countable_right fun n => measurable_jumpsTo h y x n
    exact h2.comp ((hum y).prodMk measurable_id)
  have hbdd : ∀ f : (Site d → ℕ → Instr d) → ℕ, Measurable f →
      (∀ᵐ ins ∂wovenMeasure d, f ins ≤ K) →
      Integrable (fun ins => (f ins : ℝ)) (wovenMeasure d) := by
    intro f hf hle
    refine Integrable.of_bound
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hf).aestronglyMeasurable (K : ℝ) ?_
    filter_upwards [hle] with ins hins
    simpa using hins
  have hjK : ∀ y, ∀ᵐ ins ∂wovenMeasure d, capJumps d V K (h, ins) y ≤ K := fun y => by
    filter_upwards [hinf] with ins hins
    exact ((hstab d V K h ins hins).1 y).2
  have hTint : ∀ e : Fin d × Bool,
      Integrable (fun ins => (jumpsTo d (h, ins) (nbr x e) x (u ins (nbr x e)) : ℝ))
        (wovenMeasure d) := by
    intro e
    refine hbdd _ (hTm _) ?_
    filter_upwards [hjK (nbr x e)] with ins hins
    refine le_trans (Finset.card_le_card fun j hj => ?_)
      (show jumpsOut d (h, ins) (nbr x e) (u ins (nbr x e)) ≤ K from hins)
    rw [Finset.mem_filter] at hj ⊢
    obtain ⟨p, hp, -⟩ := hj.2
    exact ⟨hj.1, by rw [hp]; exact Option.some_ne_none p⟩
  have hJint := hbdd _ (measurable_capJumps V K h x) (hjK x)
  have hid : ∀ᵐ ins ∂wovenMeasure d, (capRet d V K (h, ins) x : ℝ)
      = h x + (∑ e : Fin d × Bool,
          (jumpsTo d (h, ins) (nbr x e) x (u ins (nbr x e)) : ℝ))
        - capJumps d V K (h, ins) x := by
    filter_upwards [hinf] with ins hins
    obtain ⟨l, hl, hc⟩ := exists_capCount (V := V) (K := K) (h := h) hins
    have hul : ∀ y, u ins y = l.count y := fun y => by
      change (capCount d V K (h, ins) y).toNat = _
      rw [hc y, ENat.toNat_natCast]
    have hbal := count_add_jumpsOut V (h, ins) l hl.1 x
    rw [Finset.sum_image fun a _ b _ e => ArwStacks.Trap.nbr_inj x e] at hbal
    have e : capRet d V K (h, ins) x + capJumps d V K (h, ins) x
        = h x + ∑ e : Fin d × Bool, jumpsTo d (h, ins) (nbr x e) x (u ins (nbr x e)) := by
      change partCount d (h, ins) (u ins) x + jumpsOut d (h, ins) x (u ins x) = _
      unfold partCount
      simp only [hul]
      rw [Finset.sum_image fun a _ b _ e => ArwStacks.Trap.nbr_inj x e]
      have : (h, ins).1 x = h x := rfl
      omega
    have := congrArg (Nat.cast : ℕ → ℝ) e
    push_cast at this
    linarith
  unfold capRW
  have hsum : Integrable (fun ins => ∑ e : Fin d × Bool,
      (jumpsTo d (h, ins) (nbr x e) x (u ins (nbr x e)) : ℝ)) (wovenMeasure d) :=
    integrable_finsetSum _ fun e _ => hTint e
  have h1 : Integrable (fun ins => (h x : ℝ) + ∑ e : Fin d × Bool,
      (jumpsTo d (h, ins) (nbr x e) x (u ins (nbr x e)) : ℝ)) (wovenMeasure d) :=
    (integrable_const _).add hsum
  rw [integral_congr_ae hid, integral_sub h1 hJint,
    integral_add (integrable_const _) hsum, integral_finsetSum _ fun e _ => hTint e,
    integral_const, probReal_univ, one_smul, Finset.sum_div]
  congr 2
  refine Finset.sum_congr rfl fun e _ => ?_
  have := integral_jumpsTo hind hinf V K h (nbr x e) (e.1, !e.2)
  rwa [nbr_back] at this

end SandpilePoint
