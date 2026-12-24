/-
`ReadMartingale`: the sums of predictable weights times a centred function of the letters read
form a martingale for the filtration of the letters read.
-/
import ArwInterface.ReadMart

open MeasureTheory ProbabilityTheory LatticeProb
open scoped ENNReal

namespace ArwInterface

namespace Reading

variable {ι α : Type} [Countable ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {idx : ℕ → (ι → α) → ι} {h : α → ℝ} {w : ℕ → (ι → α) → ℝ}

/-- The first `t` letters read. -/
def letters (idx : ℕ → (ι → α) → ι) (t : ℕ) (ω : ι → α) : Fin t → α :=
  fun k => ω (idx k ω)

omit [Countable α] [MeasurableSingletonClass α] in
/-- The letter read at the step `t` is measurable. -/
theorem measurable_letter (hidx : IsExploration (X := fun _ => α) idx) (t : ℕ) :
    Measurable fun ω : ι → α => ω (idx t ω) :=
  measurable_revealed (X := fun _ => α) (g := fun _ => id) hidx.meas (fun _ => measurable_id) t

omit [Countable α] [MeasurableSingletonClass α] in
theorem measurable_letters (hidx : IsExploration (X := fun _ => α) idx) (t : ℕ) :
    Measurable (letters idx t) :=
  Measurable.of_eval fun k => measurable_letter hidx k

/-- The filtration of the letters read. -/
def readFiltration (idx : ℕ → (ι → α) → ι) (hidx : IsExploration (X := fun _ => α) idx) :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ι → α)) where
  seq t := MeasurableSpace.comap (letters idx t) inferInstance
  mono' s t hst := by
    have e : letters idx s
        = (fun (v : Fin t → α) (k : Fin s) => v (Fin.castLE hst k)) ∘ letters idx t := rfl
    change MeasurableSpace.comap (letters idx s) inferInstance
      ≤ MeasurableSpace.comap (letters idx t) inferInstance
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Measurable.of_eval fun k => measurable_pi_apply (Fin.castLE hst k)).comap_le
  le' t := (measurable_letters hidx t).comap_le

omit [Countable ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- A predictable weight is decided by the letters read before. -/
theorem weight_eq (hro : ReadsOnlyRevealed (X := fun _ => α) idx) (hpred : Predictable idx w)
    {t : ℕ} {ω ω' : ι → α} (heq : letters idx t ω = letters idx t ω') : w t ω = w t ω' := by
  have hval : ∀ k < t, ω (idx k ω) = ω' (idx k ω') := fun k hk => congrFun heq ⟨k, hk⟩
  have hsame : ∀ s, s < t → idx s ω = idx s ω' := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro hs
      refine hro s ω ω' fun k hk => ?_
      have hk' := ih k hk (hk.trans hs)
      refine ⟨hk', ?_⟩
      have := hval k (hk.trans hs)
      rwa [← hk'] at this
  refine hpred t ω ω' fun s hs => ⟨hsame s hs, ?_⟩
  have := hval s hs
  rwa [← hsame s hs] at this

theorem measurable_weight (hidx : IsExploration (X := fun _ => α) idx)
    (hro : ReadsOnlyRevealed (X := fun _ => α) idx) (hpred : Predictable idx w) (t : ℕ) :
    Measurable[readFiltration idx hidx t] (w t) := by
  intro B _
  refine ⟨letters idx t '' (w t ⁻¹' B), (Set.to_countable _).measurableSet, ?_⟩
  refine Set.Subset.antisymm ?_ fun ω hω => ⟨ω, hω, rfl⟩
  rintro ω ⟨ω', hω', heq⟩
  change w t ω ∈ B
  rw [weight_eq hro hpred heq.symm]
  exact hω'

theorem measurable_value (hidx : IsExploration (X := fun _ => α) idx) (t : ℕ) :
    Measurable[readFiltration idx hidx (t + 1)] fun ω => h (ω (idx t ω)) := by
  have e : (fun ω : ι → α => h (ω (idx t ω)))
      = (fun v : Fin (t + 1) → α => h (v (Fin.last t))) ∘ letters idx (t + 1) := rfl
  rw [e]
  exact (measurable_of_countable _).comp (comap_measurable _)

theorem measurable_value_pi (hidx : IsExploration (X := fun _ => α) idx) (t : ℕ) :
    Measurable fun ω : ι → α => h (ω (idx t ω)) :=
  (measurable_of_countable h).comp (measurable_letter hidx t)

theorem measurable_readSum (hidx : IsExploration (X := fun _ => α) idx)
    (hro : ReadsOnlyRevealed (X := fun _ => α) idx) (hpred : Predictable idx w) (N : ℕ) :
    Measurable[readFiltration idx hidx N] (readSum idx h w N) := by
  refine Finset.measurable_sum (Finset.range N) fun t ht => ?_
  have htN : t < N := Finset.mem_range.mp ht
  exact ((measurable_weight hidx hro hpred t).mono ((readFiltration idx hidx).mono htN.le)
      le_rfl).mul
    ((measurable_value hidx t).mono ((readFiltration idx hidx).mono htN) le_rfl)

variable {ν : Measure α} [IsProbabilityMeasure ν]

omit [Countable ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable α]
  [MeasurableSingletonClass α] in
theorem integrable_bdd {f : (ι → α) → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f (Measure.infinitePi fun _ : ι => ν) :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hC ω)

theorem integrable_value (hidx : IsExploration (X := fun _ => α) idx) (hb : ∀ a, |h a| ≤ 1)
    (t : ℕ) : Integrable (fun ω => h (ω (idx t ω))) (Measure.infinitePi fun _ : ι => ν) :=
  integrable_bdd (measurable_value_pi hidx t) fun _ => hb _

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem abs_term_le (hb : ∀ a, |h a| ≤ 1) {x B : ℝ} (hx : |x| ≤ B) (a : α) : |x * h a| ≤ B := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg x) (hb a)).trans hx

/-- Given what was read before, the value read at the step `t` has mean `0`. -/
theorem condExp_value (hidx : IsExploration (X := fun _ => α) idx)
    (hb : ∀ a, |h a| ≤ 1) (h0 : ∫ a, h a ∂ν = 0) (t : ℕ) :
    (Measure.infinitePi fun _ : ι => ν)[fun ω => h (ω (idx t ω)) | readFiltration idx hidx t]
      =ᵐ[Measure.infinitePi fun _ : ι => ν] fun _ => 0 := by
  have hint : Integrable h ν :=
    Integrable.of_bound (measurable_of_countable h).aestronglyMeasurable 1
      (ae_of_all _ fun a => by simpa [Real.norm_eq_abs] using hb a)
  have := condExp_revealed (X := fun _ : ι => α) (g := fun _ => id) (fun _ => ν) (ν := ν) hidx
    (fun _ => measurable_id) (fun _ => Measure.map_id) t hint
  rw [h0] at this
  exact this

theorem martingale_readSum (hidx : IsExploration (X := fun _ => α) idx)
    (hro : ReadsOnlyRevealed (X := fun _ => α) idx) (hb : ∀ a, |h a| ≤ 1)
    (h0 : ∫ a, h a ∂ν = 0) (hwm : ∀ t, Measurable (w t)) {B : ℝ} (hB : ∀ t ω, |w t ω| ≤ B)
    (hpred : Predictable idx w) :
    Martingale (readSum idx h w) (readFiltration idx hidx)
      (Measure.infinitePi fun _ : ι => ν) := by
  have hterm : ∀ t, Integrable (fun ω => w t ω * h (ω (idx t ω)))
      (Measure.infinitePi fun _ : ι => ν) := fun t =>
    integrable_bdd ((hwm t).mul (measurable_value_pi hidx t))
      fun ω => abs_term_le hb (hB t ω) _
  refine martingale_of_condExp_sub_eq_zero_nat
    (fun N => (measurable_readSum hidx hro hpred N).stronglyMeasurable)
    (fun N => integrable_finsetSum _ fun t _ => hterm t) fun N => ?_
  have e : readSum idx h w (N + 1) - readSum idx h w N
      = w N * fun ω => h (ω (idx N ω)) := by
    funext ω
    simp [readSum, Finset.sum_range_succ]
  rw [e]
  have h1 := condExp_mul_of_stronglyMeasurable_left (m := readFiltration idx hidx N)
    (μ := Measure.infinitePi fun _ : ι => ν) (f := w N) (g := fun ω => h (ω (idx N ω)))
    (measurable_weight hidx hro hpred N).stronglyMeasurable (hterm N)
    (integrable_value hidx hb N)
  filter_upwards [h1, condExp_value (ν := ν) hidx hb h0 N] with ω a1 a2
  rw [a1, Pi.mul_apply, a2, mul_zero, Pi.zero_apply]

end Reading

theorem ReadMartingale_holds : ReadMartingale := by
  intro ι α _ _ _ _ _ _ _ ν _ h hb h0 idx hidx hro w hwm hwb hpred
  obtain ⟨B, hB⟩ := hwb
  exact ⟨Reading.readFiltration idx hidx,
    Reading.martingale_readSum hidx hro hb h0 hwm hB hpred⟩

end ArwInterface
