/-
The bridge between the stacks and the finite network: almost surely the stacks stabilize a
finite set, and the state left on it has the law `muP` of the network.
-/
import Localization.StackLaw
import ArwPoint.StackPattern
import ArwPoint.EventMeas

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwLocalization

variable {d : ℕ} {lam : ℝ}

/-- A pattern to which the instructions of `V` lead is the occupation left by the stacks. -/
private lemma finalOcc_of_ex (V : Finset (Site d)) (ω : Stacks d) (x : V → Bool)
    (h : Ex (boxMoves V ω) (fun v : V => some (ω.1 v)) x) (v : V) : finalOcc d V ω v = x v := by
  obtain ⟨l, hl, hs, hx⟩ := h
  have hr := (runList_restrict V ω l).1
  have hleg : Legal d V ω (l.map Subtype.val) := (legal_map_val V ω l).2 hl
  rw [finalOcc_eq_of_stable V ω (l.map Subtype.val) hleg
    (fun y hy => by rw [hr ⟨y, hy⟩]; exact hs ⟨y, hy⟩) v v.2, hr v]
  exact congrFun hx v

private lemma finalConf_of_ex (V : Finset (Site d)) (ω : Stacks d) (x : V → Bool)
    (h : Ex (boxMoves V ω) (fun v : V => some (ω.1 v)) x) : finalConf d V ω = ofPattern x := by
  funext v
  unfold finalConf ofPattern
  rw [finalOcc_of_ex V ω x h v]

private lemma legal_of_ex (V : Finset (Site d)) (ω : Stacks d) (x : V → Bool)
    (h : Ex (boxMoves V ω) (fun v : V => some (ω.1 v)) x) :
    ∃ l, Legal d V ω l ∧ ∀ y ∈ V, actives ((runList d ω l).1 y) = 0 := by
  obtain ⟨l, hl, hs, -⟩ := h
  refine ⟨l.map Subtype.val, (legal_map_val V ω l).2 hl, fun y hy => ?_⟩
  rw [(runList_restrict V ω l).1 ⟨y, hy⟩]
  exact hs ⟨y, hy⟩

/-- Almost all instructions stabilize every number of particles on `V`. -/
private lemma ae_ex [NeZero d] (hlam : 0 < lam) (V : Finset (Site d)) :
    ∀ᵐ ins ∂instrMeasure d lam, ∀ h : V → ℕ,
      ∃ x : V → Bool, Ex (boxMoves V (fun _ => 1, ins)) (fun v => some (h v)) x := by
  have hN : Admissible (grid d lam V) :=
    gridAdmissible d (Nat.pos_of_ne_zero (NeZero.ne d)) lam hlam V
  obtain ⟨hg, hmap⟩ := boxMoves_map lam hlam V
  refine ae_all_iff.2 fun h => ?_
  refine ae_of_ae_map (p := fun s => ∃ x : V → Bool, Ex s (fun v => some (h v)) x)
    hg.aemeasurable ?_
  rw [hmap]
  exact ex_ae hN h

/-- For fixed numbers of particles, the mean over the instructions is the network's. -/
private lemma integral_instr [NeZero d] (hlam : 0 < lam) (V : Finset (Site d))
    (H : Site d → ℕ) (g : Conf V → ℝ) :
    ∫ ins, g (finalConf d V (H, ins)) ∂instrMeasure d lam
      = stab (grid d lam V) Finset.univ g (fun v => some (H v)) := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (instrMeasure d lam) := by
    unfold instrMeasure
    infer_instance
  have hN : Admissible (grid d lam V) := gridAdmissible d hd lam hlam V
  obtain ⟨hg, hmap⟩ := boxMoves_map lam hlam V
  set E := fun x : V → Bool =>
    (fun ins => boxMoves V (fun _ => 1, ins)) ⁻¹' {s | Ex s (fun v : V => some (H v)) x} with hE
  have hEm : ∀ x, MeasurableSet (E x) := fun x => hg (ex_measurable _ _)
  have hae : (fun ins => g (finalConf d V (H, ins)))
      =ᵐ[instrMeasure d lam] fun ins => ∑ x, (E x).indicator (fun _ => g (ofPattern x)) ins := by
    filter_upwards [ae_ex hlam V] with ins h
    obtain ⟨y, hy⟩ := h fun v => H v
    rw [finalConf_of_ex V (H, ins) y hy, Finset.sum_eq_single y]
    · exact (Set.indicator_of_mem (s := E y) hy fun _ => g (ofPattern y)).symm
    · intro x _ hxy
      exact Set.indicator_of_notMem (s := E x) (a := ins)
        (fun hx => hxy (ex_unique _ _ x y hx hy)) fun _ => g (ofPattern x)
    · exact fun h => absurd (Finset.mem_univ y) h
  rw [integral_congr_ae hae,
    integral_finsetSum _ fun x _ => (integrable_const _).indicator (hEm x),
    ← sum_lawFrom_mul hN g]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_indicator_const _ (hEm x), ← ex_law hN, ← hmap,
    map_measureReal_apply hg (ex_measurable _ _), smul_eq_mul]

theorem StackLaw_holds : StackLaw := by
  intro d lam hd hlam V q
  have : NeZero d := ⟨by omega⟩
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (instrMeasure d lam) := by
    unfold instrMeasure
    infer_instance
  have hstack : stackP d lam q
      = (Measure.infinitePi fun x : Site d => poissonMeasure (q x)).prod (instrMeasure d lam) :=
    rfl
  have hae : ∀ᵐ ω ∂stackP d lam q,
      ∃ x : V → Bool, Ex (boxMoves V ω) (fun v : V => some (ω.1 v)) x := by
    rw [hstack]
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_ex hlam V)] with ω h
    exact h fun v => ω.1 v
  refine ⟨hae.mono fun ω ⟨x, hx⟩ => legal_of_ex V ω x hx, fun g => ?_⟩
  -- the state is a function of the finitely many occupation variables
  have hocc : Measurable fun (ω : Stacks d) (v : V) => finalOcc d V ω v := by
    refine Measurable.of_eval fun v => measurable_to_bool ?_
    have e : (fun ω : Stacks d => finalOcc d V ω v) ⁻¹' {true}
        = {ω | true = (arwModel d lam).occ V ω.1 ω.2 v} := Set.ext fun ω => eq_comm
    rw [e]
    exact measurableSet_occ V (v : Site d) true
  have : IsProbabilityMeasure (stackP d lam q) := by
    rw [hstack]
    infer_instance
  have hint : Integrable (fun ω => g (finalConf d V ω)) (stackP d lam q) := by
    have h : Integrable (fun b : V → Bool => g (ofPattern b))
        ((stackP d lam q).map fun ω (v : V) => finalOcc d V ω v) := by
      exact Integrable.of_finite
    exact h.comp_measurable hocc
  refine ⟨hint, ?_⟩
  set F := fun h : V → ℕ => stab (grid d lam V) Finset.univ g (fun v => some (h v)) with hF
  have hinner : ∫ ω, g (finalConf d V ω) ∂stackP d lam q
      = ∫ H, F (V.restrict H) ∂Measure.infinitePi fun x : Site d => poissonMeasure (q x) := by
    rw [hstack] at hint ⊢
    rw [integral_prod _ hint]
    exact integral_congr_ae (Eventually.of_forall fun H => integral_instr hlam V H g)
  rw [hinner, ← integral_map (φ := V.restrict) (Finset.measurable_restrict V).aemeasurable
    (Measurable.of_discrete (f := F)).aestronglyMeasurable,
    Measure.infinitePi_map_restrict]
  rfl

end ArwLocalization
