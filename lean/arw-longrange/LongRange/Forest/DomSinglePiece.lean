/-
One particle, l.253 and l.261: the environment is coupled with the proposal tree by giving the tree
the marks of the jumps which are read; then all arrivals are addresses of the tree.
-/
import LongRange.Forest.DomPosPiece
import LongRange.MarkLaws

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB

namespace DomSingle

variable {d N : ℕ} [NeZero N]

lemma readsAt_mono (H : ℕ) (s : MStacks (Torus d N)) (a : Torus d N → Bool) :
    Monotone fun n => (readsAt H s a n).toFinset :=
  monotone_nat_of_le_succ fun n q hq => by
    rw [List.mem_toFinset] at hq ⊢
    rw [readsAt, labRun_succ]
    exact reads_prefix H s _ _ hq

/-- A read has its place determined by its address. -/
lemma read_unique (reads : DomReadsBound) {H : ℕ} (hH : 1 ≤ H) (s : MStacks (Torus d N))
    (a : Torus d N → Bool) {q q' : List (Fin 2) × Torus d N × ℕ}
    (hq : ∃ n, q ∈ readsAt H s a n) (hq' : ∃ n, q' ∈ readsAt H s a n) (h : q.1 = q'.1) :
    q = q' := by
  obtain ⟨n, hn⟩ := hq
  obtain ⟨n', hn'⟩ := hq'
  have hr := reads (Torus d N) H s a (max n n') hH
  dsimp only at hr
  have up : ∀ k ≤ max n n', ∀ u ∈ readsAt H s a k, u ∈ readsAt H s a (max n n') := fun k hk u hu =>
    List.mem_toFinset.1 (readsAt_mono H s a hk (List.mem_toFinset.2 hu))
  exact List.inj_on_of_nodup_map hr.2.2.2.2.2.2.1 (up n (le_max_left _ _) q hn)
    (up n' (le_max_right _ _) q' hn') h

/-- The marks so made agree with the jumps read, and take the steps of these jumps. -/
lemma domMarks_read (reads : DomReadsBound) {H : ℕ} (hH : 1 ≤ H) (ω : TorusEnv d N)
    (ξ : PropMarks (Torus d N)) {q : List (Fin 2) × Torus d N × ℕ}
    (hq : ∃ n, q ∈ readsAt H (torusMoves ω) ω.1 n) (t : Option (Torus d N))
    (ht : torusMoves ω q.2.1 q.2.2 = some t) :
    (domMarks H ω ξ q.1).1 = t.isSome ∧ ∀ z ∈ t, (domMarks H ω ξ q.1).2 = z - q.2.1 := by
  have h : ∃ q' : List (Fin 2) × Torus d N × ℕ,
      (∃ n, q' ∈ readsAt H (torusMoves ω) ω.1 n) ∧ q'.1 = q.1 := ⟨q, hq, rfl⟩
  have hc : h.choose = q := read_unique reads hH _ _ h.choose_spec.1 hq h.choose_spec.2
  have hm : domMarks H ω ξ q.1
      = (ω.2.2 q.2.1 q.2.2, (ω.2.1 q.2.1 q.2.2).getD 0) := by
    unfold domMarks
    rw [dite_eq_left h, hc]
  rw [hm]
  unfold torusMoves thin ofSteps at ht
  cases hi : ω.2.1 q.2.1 q.2.2 with
  | none => cases hk : ω.2.2 q.2.1 q.2.2 <;> simp [hi, hk] at ht
  | some x =>
    cases hk : ω.2.2 q.2.1 q.2.2 <;> simp [hi, hk] at ht <;> subst ht <;> simp

/-- Making the marks twice changes nothing. -/
lemma domMarks_idem (H : ℕ) (ω : TorusEnv d N) (ξ : PropMarks (Torus d N)) :
    domMarks H ω (domMarks H ω ξ) = domMarks H ω ξ := by
  funext w
  unfold domMarks
  split_ifs <;> rfl

end DomSingle

open DomSingle in
/-- **All arrivals of one particle are addresses of the proposal tree.** -/
theorem DomSinglePiece_holds : DomSinglePiece := by
  intro reads path dlaw law d N _ lam α r p hok H hH
  obtain ⟨hd, hN, hlam, hα, hr, hp⟩ := id hok
  obtain ⟨hν, hT⟩ := law d N lam α r p hd hN hlam hα hr ⟨hp.1, hp.2.le⟩
  have : IsProbabilityMeasure (coin p) := Short.MarkLaws.coin_prob hp.1 hp.2.le
  have : IsProbabilityMeasure (propLaw d N α p) := by
    unfold propLaw
    infer_instance
  obtain ⟨hmeas, hmap⟩ := dlaw d N lam α r p hok H hH
  set f : TorusEnv d N × PropMarks (Torus d N) → TorusEnv d N × PropMarks (Torus d N) :=
    fun z => (z.1, domMarks H z.1 z.2) with hf
  have hfm : Measurable f := measurable_fst.prodMk hmeas
  set ρ := (torusLaw d N lam α r p).prod (propLaw d N α p) with hρ
  refine ⟨ρ.map f, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hfm]
    exact measurePreserving_fst.map_eq
  · rw [Measure.map_map measurable_snd hfm]
    exact hmap
  have hrange : MeasurableSet {x : TorusEnv d N × PropMarks (Torus d N) |
      domMarks H x.1 x.2 = x.2} := by
    simp only [funext_iff, Set.ofPred_forall]
    exact MeasurableSet.iInter fun w => measurableSet_eq_fun
      ((measurable_pi_apply w).comp hmeas) ((measurable_pi_apply w).comp measurable_snd)
  have hae : ∀ᵐ x ∂ρ.map f, domMarks H x.1 x.2 = x.2 :=
    (ae_map_iff hfm.aemeasurable hrange).2 (ae_of_all _ fun z => domMarks_idem H z.1 z.2)
  filter_upwards [hae] with x hx
  obtain ⟨A, R, hR, h⟩ := path (Torus d N) H (torusMoves x.1) x.1.1 hH
  refine ⟨A, h x.2 fun q hq t ht => ?_⟩
  rw [← hx]
  exact domMarks_read reads hH x.1 x.2 (hR q hq) t ht

end Forest
end ArwLongrange
