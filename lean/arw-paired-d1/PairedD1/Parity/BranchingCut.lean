/-
`WalkBranching`, lines 1818-1824 of `paired.tex`, cut into three pieces.

* `CrossStep`: the law of the crossing numbers of one walk, by its first step and its first return.
* `CrossProduct`: the law of the sums over several walks is `pathWeight`, from `CrossStep`.
* `CrossDepartures`: the departures from a site are the two crossing numbers next to it.

`walkBranching_of` proves `WalkBranching` from the three.
-/
import PairedD1.Parity.Departures

open MeasureTheory
open scoped ENNReal NNReal

namespace ArwPaired.Parity

/-- The numbers of crossings to the left before time `T`: at index `0` the number `1` of exits on
the right, at index `j ≥ 1` the number of jumps from `-j` to `-(j+1)`. -/
def crossings (r : ℕ) (ω : ℕ → Bool) (T : ℕ) (j : Fin (r + 1)) : ℕ :=
  if (j : ℕ) = 0 then 1
  else ((Finset.range T).filter fun n => walkPos ω n = -((j : ℕ) : ℤ) ∧ ω n = false).card

/-- The walk leaves the interval of `r` sites on the right, with crossing numbers `x`. -/
def CrossEvent (r : ℕ) (x : Fin (r + 1) → ℕ) : Set (ℕ → Bool) :=
  {ω | ∃ T, ExitsRightAt r ω T ∧ crossings r ω T = x}

/-- The probability of the crossing numbers `x` for one walk. -/
noncomputable def crossLaw (r : ℕ) (x : Fin (r + 1) → ℕ) : ℝ≥0∞ := stepLaw (CrossEvent r x)

/-- The law of the sum of the crossing numbers of `t` independent walks. -/
noncomputable def crossSum (r t : ℕ) (X : Fin (r + 1) → ℕ) : ℝ≥0∞ :=
  ∑' x : Fin t → Fin (r + 1) → ℕ, if ∑ w, x w = X then ∏ w, crossLaw r (x w) else 0

/-! ### The steps -/

/-- One walk on `r + 1` sites: it jumps right at once, or it jumps left, makes a walk on `r` sites
until it is back, and starts afresh. -/
def CrossStep : Prop :=
  ∀ (r : ℕ) (x : Fin (r + 2) → ℕ), crossLaw (r + 1) x =
    if x 0 = 1 then
      2⁻¹ * (if Fin.tail x = 0 then 1 else 0) +
      2⁻¹ * ∑' y : Fin (r + 1) → ℕ,
        if y ≤ Fin.tail x then crossLaw r y * crossLaw (r + 1) (Fin.cons 1 (Fin.tail x - y)) else 0
    else 0

/-- l.1819-1823: the crossing numbers of `t` walks are a path of the branching process from `t`. -/
def CrossProduct : Prop :=
  CrossStep → ∀ (r t : ℕ) (X : Fin (r + 1) → ℕ),
    crossSum r t X = if X 0 = t ∧ X (Fin.last r) = 0 then (pathWeight r X : ℝ≥0∞) else 0

/-- l.1823: the walk does not leave on the left, and the departures from a site are the two
crossing numbers next to it. -/
def CrossDepartures : Prop :=
  ∀ (r : ℕ) (ω : ℕ → Bool) (T : ℕ), ExitsRightAt r ω T →
    crossings r ω T (Fin.last r) = 0 ∧
    ∀ i : Fin r, departures ω T i = crossings r ω T i.castSucc + crossings r ω T i.succ

/-! ### What the steps share -/

lemma walkPos_congr {ω ω' : ℕ → Bool} {n : ℕ} (h : ∀ m < n, ω m = ω' m) :
    walkPos ω n = walkPos ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [walkPos]
    rw [ih fun m hm => h m (by omega), h n (by omega)]

lemma exitsRightAt_congr {r T : ℕ} {ω ω' : ℕ → Bool} (h : ∀ n < T, ω n = ω' n)
    (he : ExitsRightAt r ω T) : ExitsRightAt r ω' T := by
  have hw : ∀ n ≤ T, walkPos ω' n = walkPos ω n := fun n hn =>
    (walkPos_congr fun m hm => h m (by omega)).symm
  refine ⟨(hw T le_rfl).trans he.1, fun n hn => ?_⟩
  rw [hw n hn.le]
  exact he.2 n hn

lemma crossings_congr {r T : ℕ} {ω ω' : ℕ → Bool} (h : ∀ n < T, ω n = ω' n) :
    crossings r ω T = crossings r ω' T := by
  funext j
  unfold crossings
  congr 2
  refine Finset.filter_congr fun n hn => ?_
  have hn' := Finset.mem_range.1 hn
  rw [walkPos_congr (ω := ω) (ω' := ω') fun m hm => h m (by omega), h n hn']

/-- The time of the exit on the right is determined by the walk. -/
lemma exitsRightAt_unique {r r' T T' : ℕ} {ω : ℕ → Bool} (h : ExitsRightAt r ω T)
    (h' : ExitsRightAt r' ω T') : T = T' := by
  rcases lt_trichotomy T T' with hlt | heq | hlt
  · have := (h'.2 T hlt).2
    rw [h.1] at this
    omega
  · exact heq
  · have := (h.2 T' hlt).2
    rw [h'.1] at this
    omega

/-- A set of walks that depends on finitely many directions is measurable. -/
lemma measurableSet_of_dep {A : Set (ℕ → Bool)} (k : ℕ)
    (h : ∀ ω ω', (∀ n < k, ω n = ω' n) → ω ∈ A → ω' ∈ A) : MeasurableSet A := by
  have hres : Measurable fun (ω : ℕ → Bool) (i : Fin k) => ω i :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hA : A = (fun (ω : ℕ → Bool) (i : Fin k) => ω i) ⁻¹'
      ((fun (ω : ℕ → Bool) (i : Fin k) => ω i) '' A) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro ω ⟨ω', hω', he⟩
    exact h ω' ω (fun n hn => congrFun he ⟨n, hn⟩) hω'
  rw [hA]
  exact hres (Set.toFinite _).measurableSet

lemma measurableSet_crossEvent (r : ℕ) (x : Fin (r + 1) → ℕ) : MeasurableSet (CrossEvent r x) := by
  have h : CrossEvent r x = ⋃ T, {ω | ExitsRightAt r ω T ∧ crossings r ω T = x} := by
    ext ω
    simp [CrossEvent]
  rw [h]
  refine MeasurableSet.iUnion fun T => measurableSet_of_dep T fun ω ω' he hω => ?_
  exact ⟨exitsRightAt_congr he hω.1, (crossings_congr he).symm.trans hω.2⟩

lemma crossEvent_disjoint (r : ℕ) {x x' : Fin (r + 1) → ℕ} (h : x ≠ x') :
    Disjoint (CrossEvent r x) (CrossEvent r x') := by
  rw [Set.disjoint_left]
  rintro ω ⟨T, hT, hx⟩ ⟨T', hT', hx'⟩
  obtain rfl := exitsRightAt_unique hT hT'
  exact h (hx.symm.trans hx')

/-! ### The statement of the lemma from the steps -/

theorem walkBranching_of (hs : CrossStep) (hp : CrossProduct) (hd : CrossDepartures) :
    WalkBranching := by
  classical
  intro r t _ _ e
  have : IsProbabilityMeasure stepLaw := by unfold stepLaw fairCoin; infer_instance
  let Good : (Fin (r + 1) → ℕ) → Prop := fun X =>
    ∀ j : Fin r, ((X j.castSucc + X j.succ : ℕ) : ZMod 2) = e j
  let A : (Fin t → Fin (r + 1) → ℕ) → Set (Fin t → ℕ → Bool) := fun x =>
    if Good (∑ w, x w) then Set.univ.pi fun w => CrossEvent r (x w) else ∅
  have hdep : ∀ (ω : Fin t → ℕ → Bool) (T : Fin t → ℕ), (∀ w, ExitsRightAt r (ω w) (T w)) →
      ∀ i : Fin r, ∑ w, departures (ω w) (T w) i
        = (∑ w, crossings r (ω w) (T w)) i.castSucc + (∑ w, crossings r (ω w) (T w)) i.succ := by
    intro ω T hT i
    rw [Finset.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => (hd r (ω w) (T w) (hT w)).2 i
  have hset : {ω : Fin t → ℕ → Bool | ∃ T : Fin t → ℕ, (∀ w, ExitsRightAt r (ω w) (T w)) ∧
      ∀ i : Fin r, ((∑ w, departures (ω w) (T w) i : ℕ) : ZMod 2) = e i} = ⋃ x, A x := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨T, hT, he⟩
      refine ⟨fun w => crossings r (ω w) (T w), ?_⟩
      have hg : Good (∑ w, crossings r (ω w) (T w)) := fun i => by
        rw [← hdep ω T hT i]; exact he i
      simp only [A, ite_eq_left hg]
      exact fun w _ => ⟨T w, hT w, rfl⟩
    · rintro ⟨x, hx⟩
      by_cases hg : Good (∑ w, x w)
      · simp only [A, ite_eq_left hg] at hx
        choose T hT hc using fun w => hx w (Set.mem_univ w)
        refine ⟨T, hT, fun i => ?_⟩
        have hc' : (fun w => crossings r (ω w) (T w)) = x := funext hc
        rw [hdep ω T hT i, hc']
        exact hg i
      · simp [A, ite_eq_right hg] at hx
  have hmeas : ∀ x, MeasurableSet (A x) := fun x => by
    simp only [A]
    split_ifs
    · exact MeasurableSet.univ_pi fun w => measurableSet_crossEvent r (x w)
    · exact MeasurableSet.empty
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro x x' hne
    obtain ⟨w, hw⟩ := Function.ne_iff.1 hne
    simp only [Function.onFun, A]
    split_ifs
    · rw [Set.disjoint_left]
      intro ω h h'
      exact Set.disjoint_left.1 (crossEvent_disjoint r hw) (h w (Set.mem_univ w))
        (h' w (Set.mem_univ w))
    all_goals simp
  have hA : ∀ x, Measure.pi (fun _ : Fin t => stepLaw) (A x)
      = if Good (∑ w, x w) then ∏ w, crossLaw r (x w) else 0 := fun x => by
    simp only [A]
    split_ifs
    · rw [Measure.pi_pi]; rfl
    · exact measure_empty
  have hsum : (∑' x : Fin t → Fin (r + 1) → ℕ,
        if Good (∑ w, x w) then ∏ w, crossLaw r (x w) else 0)
      = ∑' X : Fin (r + 1) → ℕ, if Good X then crossSum r t X else 0 := by
    have h1 : ∀ X : Fin (r + 1) → ℕ, (if Good X then crossSum r t X else 0)
        = ∑' x : Fin t → Fin (r + 1) → ℕ,
          if Good X ∧ ∑ w, x w = X then ∏ w, crossLaw r (x w) else 0 := by
      intro X
      by_cases hX : Good X
      · rw [ite_eq_left hX]; simp only [hX, true_and, crossSum]
      · simp [hX]
    simp_rw [h1]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun x => ?_
    rw [tsum_eq_single (∑ w, x w)]
    · simp
    · intro X hX
      rw [ite_eq_right]
      exact fun h => hX h.2.symm
  unfold parityLaw
  rw [hset, measure_iUnion hdisj hmeas, tsum_congr hA, hsum]
  refine tsum_congr fun X => ?_
  rw [hp hs r t X]
  by_cases hX : Good X
  · rw [ite_eq_left hX]
    refine if_congr ?_ rfl rfl
    exact ⟨fun h => ⟨h.1, h.2, hX⟩, fun h => ⟨h.1, h.2.1⟩⟩
  · rw [ite_eq_right hX, ite_eq_right]
    exact fun h => hX h.2.2

end ArwPaired.Parity

#print axioms ArwPaired.Parity.walkBranching_of
