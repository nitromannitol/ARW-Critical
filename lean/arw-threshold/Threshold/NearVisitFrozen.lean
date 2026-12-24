/-
The frozen run used for the visits next to `v`: a set `N` of sites is never toppled. The events on
which `w` is the first active site of `N` at the end of the run read only the instructions below
the counts, and one more toppling of `w` can send its particle to a chosen neighbour.
-/
import Threshold.WeakRunMeas
import Threshold.Measure

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

open Weak

namespace NearVisit

variable {d : ℕ}

/-- The sites of `N` are frozen: a legal list of `K \ N` does not topple them. -/
lemma count_frozen {K N : Finset (Site d)} {ω : Env d} {l : List (Site d)}
    (hl : LegalFor (thr (K \ N) ∅) ω l) {x : Site d} (hx : x ∈ N) : l.count x = 0 := by
  refine List.count_eq_zero.2 fun h => ?_
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  exact (Finset.mem_sdiff.1 (mem_of_legal_thr (hl k hk))).2 hx

lemma thr_le_frozen (K N : Finset (Site d)) (x : Site d) :
    thr K ∅ x ≤ thr (K \ N) ∅ x := by
  unfold thr
  by_cases h : x ∈ K \ N
  · rw [ite_eq_left h, ite_eq_left (Finset.mem_sdiff.1 h).1]
  · rw [ite_eq_right h]
    exact le_top

/-- The frozen run is the same when sleeps inside `N` are deleted, so a visit to a site of `N`
after deleting them needs an active site of `N` at its end. -/
lemma exists_active (hLA : LeastActionPiece) {K N W : Finset (Site d)} (hWN : W ⊆ N)
    {ω : Env d} {l : List (Site d)} (hl : LegalFor (thr (K \ N) ∅) ω l)
    (hs : StableFor (thr (K \ N) ∅) ω l) {v : Site d} (hvN : v ∈ N)
    (hv : v ∈ visK K (noSleep W ω)) : ∃ w ∈ N, 0 < actives ((runList ω l).1 w) := by
  classical
  by_contra hno
  simp only [not_exists, not_and, not_lt, nonpos_iff_eq_zero] at hno
  have hread : ∀ x j, j < l.count x → ω.2 x j = (noSleep W ω).2 x j := by
    intro x j hj
    have hx : x ∉ W := fun h => by
      rw [count_frozen hl (hWN h)] at hj
      exact Nat.not_lt_zero _ hj
    simp [noSleep, hx]
  have h8 := WeakRunPiece_holds.2.2.2.2.2.2.2.1 d ω (noSleep W ω) l rfl hread
  have hl' : LegalFor (thr K ∅) (noSleep W ω) l :=
    legalFor_mono (thr_le_frozen K N) (h8.2 _ hl)
  have hs' : StableFor (thr K ∅) (noSleep W ω) l := by
    intro x
    rw [h8.1]
    by_cases hxK : x ∈ K
    · have e : thr K ∅ x = 1 := by simp [thr, hxK]
      rw [e]
      by_cases hxN : x ∈ N
      · rw [hno x hxN]
        simp
      · have e' : thr (K \ N) ∅ x = 1 := by simp [thr, hxK, hxN]
        exact e' ▸ hs x
    · have e : thr K ∅ x = ⊤ := by simp [thr, hxK]
      rw [e]
      exact ENat.natCast_lt_top _
  obtain ⟨-, m, hm, hpos⟩ := Finset.mem_filter.1 hv
  have hm' : LegalFor (thr K ∅) (noSleep W ω) (m ++ [v]) := by
    refine (legalFor_append_one _ _ _ _).2 ⟨hm, ?_⟩
    have hvK : v ∈ K := (Finset.mem_filter.1 hv).1
    have e : thr K ∅ v = 1 := by simp [thr, hvK]
    rw [e]
    exact_mod_cast hpos
  have := (hLA d _ _ (one_le_thr K ∅) _ l hm' hl' hs').1 v
  rw [count_frozen hl hvN] at this
  simp at this

/-- `w` is the first active site of `N` after `l`. -/
def First (N : Finset (Site d)) (e : Site d → ℕ) (w : Site d) (l : List (Site d))
    (ω : Env d) : Prop :=
  0 < actives ((runList ω l).1 w) ∧
    ∀ w' ∈ N, e w' < e w → actives ((runList ω l).1 w') = 0

/-- The frozen run topples each site `c.count` times and `w` is the first active site. -/
def Chosen (K N : Finset (Site d)) (e : Site d → ℕ) (c : Multiset (Site d))
    (w : Site d) : Set (Env d) :=
  {ω | ∃ l : List (Site d), (l : Multiset (Site d)) = c ∧ LegalFor (thr (K \ N) ∅) ω l ∧
    StableFor (thr (K \ N) ∅) ω l ∧ First N e w l ω}

lemma measurableSet_chosen (hM : MeasurePiece) (hd : 1 ≤ d) (K N : Finset (Site d))
    (e : Site d → ℕ) (c : Multiset (Site d)) (w : Site d) :
    MeasurableSet (Chosen K N e c w) := by
  have h : Chosen K N e c w = ⋃ l : List (Site d), {_ω | (l : Multiset (Site d)) = c} ∩
      ({ω | LegalFor (thr (K \ N) ∅) ω l} ∩ ({ω | StableFor (thr (K \ N) ∅) ω l} ∩
        ({ω | 0 < actives ((runList ω l).1 w)} ∩
          ⋂ w' ∈ N, ⋂ (_ : e w' < e w), {ω | actives ((runList ω l).1 w') = 0}))) := by
    ext ω
    simp only [Chosen, First, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter]
  rw [h]
  refine MeasurableSet.iUnion fun l => (MeasurableSet.const _).inter
    ((meas_legal hM hd _ l).inter ((meas_stable hM hd _ l).inter
      ((meas_run hM hd l w fun o => 0 < actives o).inter ?_)))
  exact MeasurableSet.biInter (Set.to_countable _) fun w' _ =>
    MeasurableSet.iInter fun _ => meas_run hM hd l w' fun o => actives o = 0

/-- The event reads only the instructions below the counts. -/
lemma chosen_congr {K N : Finset (Site d)} {e : Site d → ℕ} {c : Multiset (Site d)}
    {w : Site d} {ω ω' : Env d} (h1 : ω.1 = ω'.1)
    (h2 : ∀ x j, j < c.count x → ω.2 x j = ω'.2 x j) (h : ω ∈ Chosen K N e c w) :
    ω' ∈ Chosen K N e c w := by
  obtain ⟨l, rfl, hl, hs, hf⟩ := h
  have h8 := WeakRunPiece_holds.2.2.2.2.2.2.2.1 d ω ω' l h1 fun x j hj =>
    h2 x j (by simpa using hj)
  refine ⟨l, rfl, h8.2 _ hl, fun x => ?_, ?_⟩
  · rw [h8.1]
    exact hs x
  · unfold First
    rw [h8.1]
    exact hf

lemma chosen_unique (hLA : LeastActionPiece) {K N : Finset (Site d)} {e : Site d → ℕ}
    (he : Function.Injective e) {c c' : Multiset (Site d)} {w w' : Site d} (hw : w ∈ N)
    (hw' : w' ∈ N) {ω : Env d} (h : ω ∈ Chosen K N e c w) (h' : ω ∈ Chosen K N e c' w') :
    c = c' ∧ w = w' := by
  obtain ⟨l, rfl, hl, hs, hf⟩ := h
  obtain ⟨l', rfl, hl', hs', hf'⟩ := h'
  have a := final_eq hLA (one_le_thr (K \ N) ∅) hl hs
  have b := final_eq hLA (one_le_thr (K \ N) ∅) hl' hs'
  have hst : (runList ω l).1 = (runList ω l').1 := a.1.symm.trans b.1
  refine ⟨Multiset.ext.2 fun x => ?_, he ?_⟩
  · simpa using (a.2 x).symm.trans (b.2 x)
  · rcases lt_trichotomy (e w) (e w') with hlt | heq | hlt
    · have := hf'.2 w hw hlt
      rw [← hst] at this
      exact absurd hf.1 (by omega)
    · exact heq
    · have := hf.2 w' hw' hlt
      rw [hst] at this
      exact absurd hf'.1 (by omega)

/-- One more toppling of the frozen site `w`, with a jump to `v`, visits `v`. -/
lemma then_visited {K N : Finset (Site d)} {ω : Env d} {l : List (Site d)}
    (hl : LegalFor (thr (K \ N) ∅) ω l) {w : Site d} (hw : w ∈ K)
    (hpos : 0 < actives ((runList ω l).1 w)) {p : Fin d × Bool} (hp : ω.2 w (l.count w) = some p)
    (hv : nbr w p ∈ K) : nbr w p ∈ visK K ω := by
  classical
  have hlw : LegalFor (thr K ∅) ω (l ++ [w]) := by
    refine (legalFor_append_one _ _ _ _).2 ⟨legalFor_mono (thr_le_frozen K N) hl, ?_⟩
    have e : thr K ∅ w = 1 := by simp [thr, hw]
    rw [e]
    exact_mod_cast hpos
  refine Finset.mem_filter.2 ⟨hv, l ++ [w], hlw, ?_⟩
  rw [state_append_one, hp]
  simp only [useInstr, Function.update_self]
  generalize Function.update (runList ω l).1 w
    (some (actives ((runList ω l).1 w) - 1)) (nbr w p) = o
  cases o <;> simp [arrive, actives]

/-- The next instruction at `w` is a jump in the direction `p` with probability `u / 2d`. -/
lemma stacks_jump {lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam) (w : Site d)
    (p : Fin d × Bool) :
    stacksLaw d lam {σ | σ w 0 = some p} = ENNReal.ofReal (uOf lam / (2 * d)) := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have h₁ := measurePreserving_eval_infinitePi
    (fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam) w
  have h₂ := measurePreserving_eval_infinitePi (fun _ : ℕ => instrLaw d lam) 0
  have hs : MeasurableSet ({some p} : Set (Instr d)) := MeasurableSet.singleton _
  have e : {σ : Site d → ℕ → Instr d | σ w 0 = some p}
      = Function.eval w ⁻¹' (Function.eval 0 ⁻¹' {some p}) := rfl
  rw [e, stacksLaw, h₁.measure_preimage (h₂.measurable hs).nullMeasurableSet,
    h₂.measure_preimage hs.nullMeasurableSet]
  have hu : uOf lam / (2 * d) = 1 / ((1 + lam) * (2 * d)) := by
    have : (1 : ℝ) + lam ≠ 0 := by positivity
    unfold uOf sOf
    field_simp
    ring
  rw [hu, instrLaw, Measure.add_apply, Measure.smul_apply, Measure.finsetSum_apply,
    Measure.dirac_apply' _ hs, Set.indicator_of_notMem (by simp), smul_zero, zero_add,
    Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

end NearVisit

end ArwThreshold
