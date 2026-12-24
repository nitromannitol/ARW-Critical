import PairedD1Audit.Vocabulary
import PairedD1.Avalanche.Statements
import PairedD1.Avalanche.AvalancheBasics
import PairedD1.Avalanche.ArriveFresh
import PairedD1.Chain.StatLine
import PairedD1.Chain.All
import PairedD1.Avalanche.All
import PairedD1.MainTheorems
import ArwStacks.ChainLaw

/-!
# The seven theorems of the challenge

The definitions of `Vocabulary` are compared with those of the library: the order of topplings, the
driven chain, the critical density, the arrivals and the observables. The theorems then follow from
those of the library.
-/

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwPoint ArwStacks
open scoped NNReal ENNReal

namespace PairedD1Audit

open ArwPaired ArwPaired.Av ArwPaired.LineProof

/-! ### The order of topplings -/

/-- A choice of the site which topples: a function of the state which gives an unstable site. -/
abbrev Pick (n : ℕ) :=
  ∀ s : State n, (unstable s.1).Nonempty → {i : Fin n // i ∈ unstable s.1}

/-- The choice made in `Vocabulary.step`. -/
def leftmost (n : ℕ) : Pick n :=
  fun s h => ⟨(unstable s.1).min' h, Finset.min'_mem _ _⟩

noncomputable def stepBy {n : ℕ} (σ : Pick n) (s : State n) : PMF (State n) :=
  if h : (unstable s.1).Nonempty then
    (PMF.uniformOfFintype (Bool × Bool)).map fun d => topple (σ s h).1 d.1 d.2 s
  else PMF.pure s

noncomputable def runBy {n : ℕ} (σ : Pick n) : ℕ → State n → PMF (State n)
  | 0, s => PMF.pure s
  | k + 1, s => (stepBy σ s).bind (runBy σ k)

noncomputable def chanceBy {n : ℕ} (σ : Pick n) (s : State n) (A : Set (State n)) : ℝ :=
  ⨆ k : ℕ, ((runBy σ k s).toOuterMeasure A).toReal

/-- The states with no site to topple. -/
def stableSet (n : ℕ) : Set (State n) := {s | ¬ (unstable s.1).Nonempty}

/-- At every site a sequence of directions. -/
abbrev Stacks (n : ℕ) := Fin n → ℕ → Bool

noncomputable def stackLaw (n : ℕ) : Measure (Stacks n) :=
  Measure.infinitePi fun _ => Measure.infinitePi fun _ : ℕ =>
    (PMF.uniformOfFintype Bool).toMeasure

instance (n : ℕ) : IsProbabilityMeasure (stackLaw n) := by
  unfold stackLaw
  infer_instance

/-- The directions after the first two at the site `i` have been used. -/
def dropTwo {n : ℕ} (i : Fin n) (e : Stacks n) : Stacks n :=
  Function.update e i fun k => e i (k + 2)

/-- The state after `k` topplings with the directions `e`; a stable state stays. -/
noncomputable def fwdBy {n : ℕ} (σ : Pick n) : ℕ → State n → Stacks n → State n
  | 0, s, _ => s
  | k + 1, s, e =>
    if h : (unstable s.1).Nonempty then
      fwdBy σ k (topple (σ s h).1 (e (σ s h).1 0) (e (σ s h).1 1) s) (dropTwo (σ s h).1 e)
    else s

/-- The run has the law of the toppling with independent directions. -/
def RunStackStmt : Prop :=
  ∀ (n : ℕ) (σ : Pick n) (k : ℕ) (s : State n) (A : Set (State n)),
    (runBy σ k s).toOuterMeasure A = stackLaw n {e | fwdBy σ k s e ∈ A}

/-- With the same directions, a stable state reached with one choice is reached with every
choice (least action). -/
def LeastActionStmt : Prop :=
  ∀ (n : ℕ) (σ τ : Pick n) (s : State n) (e : Stacks n) (k : ℕ),
    fwdBy σ k s e ∈ stableSet n → ∃ l : ℕ, fwdBy τ l s e = fwdBy σ k s e

/-- The terminal law of the configuration and of the visited set does not depend on the choice. -/
def OrderStmt : Prop :=
  ∀ (n : ℕ) (σ τ : Pick n) (s : State n) (B : Set (State n)),
    chanceBy σ s (B ∩ stableSet n) = chanceBy τ s (B ∩ stableSet n)

def OrderPiece : Prop := RunStackStmt → LeastActionStmt → OrderStmt

/-! ### The driven chain -/

/-- Weights on `Fin n → Bool` as weights on the configurations of the sites `1, ..., n`. -/
def lift (n : ℕ) (p : (Fin n → Bool) → ℝ) : (ArwHyper.seg 1 n → Bool) → ℝ :=
  fun y => p fun i => y (ArwHyper.segSite n i)

def ChainStmt : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ p : (Fin n → Bool) → ℝ,
    PairedD1Audit.IsStationary p ↔ ArwThermodynamic.Sandpile.IsStationary (lift n p)

def ChainPiece : Prop := OrderStmt → ChainStmt

/-! ### The critical density -/

/-- The stacks on `ℤ` as stacks on `Fin 1 → ℤ`. -/
def toSite (ω : (ℤ → ℕ) × (ℤ → ℕ → Bool)) : SStacks 1 :=
  (fun x => ω.1 (x 0), fun x k => (0, ω.2 (x 0) k))

/-- The odometer at the origin is finite when the number of topplings there is bounded. -/
def OdoStmt : Prop :=
  ∀ ω : (ℤ → ℕ) × (ℤ → ℕ → Bool),
    sOdometer 1 (toSite ω) 0 ≠ ⊤ ↔ ∃ K : ℕ, ∀ l : List ℤ, Legal ω l → l.count 0 ≤ K

/-- The law is the same. -/
def LawStmt : Prop :=
  MeasurableEmbedding toSite ∧ ∀ r : ℝ≥0,
    Measure.map toSite (lineLaw r)
      = (Measure.infinitePi fun _ : Site 1 => poissonMeasure r).prod (arrowMeasure 1)

/-! ### The arrivals -/

/-- The library's lists at the sites `1, ..., n`. -/
def toStacks (n : ℕ) (l : Lists) : Stacks n := fun i k => l ((i : ℤ) + 1) k

/-- The stable configuration `η` with one more particle at the site `1`. -/
def start {n : ℕ} (hn : 1 ≤ n) (η : Fin n → Bool) : State n :=
  (conf η + Pi.single ⟨0, hn⟩ 1, ∅)

/-- A particle jumps to the site `j + 1` in the toppling exactly if it arrives there in the
sense of the least departures. -/
def ArrivalStmt : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (η : Fin n → Bool) (l : Lists),
    Stab n η l (av n η l) → (∀ u, Stab n η l u → av n η l ≤ u) →
    ∀ j : Fin n, 1 ≤ (j : ℕ) →
      ((∃ k, j ∈ (fwdBy (leftmost n) k (start hn η) (toStacks n l)).2)
        ↔ Arr n η l ((j : ℤ) + 1))

def StacksStmt : Prop := ∀ n : ℕ, MeasurePreserving (toStacks n) fair (stackLaw n)

def ReachStmt : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (η : Fin n → Bool) (j : Fin n), 1 ≤ (j : ℕ) →
    chance (start hn η).1 {s | j ∈ s.2} = fair.real {l | Arr n η l ((j : ℤ) + 1)} ∧
    MeasurableSet {l : Lists | Arr n η l ((j : ℤ) + 1)}

def ReachPiece : Prop :=
  RunStackStmt → ArrivalStmt → StacksStmt → AvalancheBasics → ReachStmt

/-! ### The observables -/

def ObsStmt : Prop :=
  ∀ (n : ℕ) (p : (Fin n → Bool) → ℝ),
    (∀ a m : ℕ, a + m ≤ n →
      (∀ c t : ℝ, prob p {y | t < |count a m y - c|}
        = tailP n (lift n p) (ArwHyper.seg ((a : ℤ) + 1) m) c t) ∧
      var p (count a m) = varP n (lift n p) (ArwHyper.seg ((a : ℤ) + 1) m)) ∧
    ∀ (a m : ℕ) (h : a + m ≤ n) (E : Set (Fin m → Bool)),
      prob p {y | window a h y ∈ E} = probP n (lift n p) ((a : ℤ) + 1) m E

/-! ### The run and the toppling with independent directions

The argument of `ArwThermodynamic.Sandpile.run_apply`, for any choice of the site. -/

namespace RunStack

variable {n : ℕ}

lemma measurable_dropTwo (i : Fin n) : Measurable (dropTwo i) := by
  refine Measurable.of_eval fun j => Measurable.of_eval fun k => ?_
  rcases eq_or_ne j i with rfl | hj
  · simp only [dropTwo, Function.update_self]
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  · simp only [dropTwo, Function.update_of_ne hj]
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)

lemma measurable_letter (i : Fin n) (k : ℕ) : Measurable fun e : Stacks n => e i k :=
  (measurable_pi_apply k).comp (measurable_pi_apply i)

lemma measurable_eq (σ : Pick n) (k : ℕ) (s r : State n) :
    MeasurableSet {e : Stacks n | fwdBy σ k s e = r} := by
  induction k generalizing s with
  | zero => exact MeasurableSet.const (s = r)
  | succ k ih =>
    by_cases h : (unstable s.1).Nonempty
    swap
    · simp only [fwdBy, dite_eq_right h]
      exact MeasurableSet.const (s = r)
    set i := (σ s h).1 with hi
    have he : {e : Stacks n | fwdBy σ (k + 1) s e = r}
        = ⋃ a, ⋃ b, (((fun e : Stacks n => e i 0) ⁻¹' {a}) ∩ ((fun e : Stacks n => e i 1) ⁻¹' {b}))
            ∩ dropTwo i ⁻¹' {e | fwdBy σ k (topple i a b s) e = r} := by
      ext e
      simp only [fwdBy, dite_eq_left h, ← hi, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · exact fun hr => ⟨_, _, ⟨rfl, rfl⟩, hr⟩
      · rintro ⟨a, b, ⟨rfl, rfl⟩, hr⟩
        exact hr
    rw [he]
    refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_
    exact ((measurable_letter i 0 (measurableSet_singleton a)).inter
      (measurable_letter i 1 (measurableSet_singleton b))).inter (measurable_dropTwo i (ih _))

lemma measurable_mem (σ : Pick n) (k : ℕ) (s : State n) (A : Set (State n)) :
    MeasurableSet {e : Stacks n | fwdBy σ k s e ∈ A} := by
  have he : {e : Stacks n | fwdBy σ k s e ∈ A} = ⋃ r ∈ A, {e | fwdBy σ k s e = r} := by
    ext e
    simp
  rw [he]
  exact MeasurableSet.biUnion A.to_countable fun r _ => measurable_eq σ k s r

/-- One more letter in front at the site `i` keeps the law. -/
lemma cons_stack (i : Fin n) :
    MeasurePreserving
      (fun q : Bool × Stacks n => Function.update q.2 i (Chain.cons q.1 (q.2 i)))
      ((PMF.uniformOfFintype Bool).toMeasure.prod (stackLaw n)) (stackLaw n) :=
  Chain.site_preserving
    (fun _ : Fin n => Measure.infinitePi fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)
    _ i _ (Chain.cons_preserving _)

lemma runBy_stable (σ : Pick n) (s : State n) (h : ¬ (unstable s.1).Nonempty) (k : ℕ) :
    runBy σ k s = PMF.pure s := by
  induction k with
  | zero => rfl
  | succ k ih => simp [runBy, stepBy, h, ih]

lemma pure_apply_eq (s : State n) (A : Set (State n)) :
    (PMF.pure s).toOuterMeasure A = stackLaw n {_e | s ∈ A} := by
  classical
  by_cases h : s ∈ A
  · simp [PMF.toOuterMeasure_pure_apply, h]
  · simp [PMF.toOuterMeasure_pure_apply, h]

end RunStack

open RunStack in
theorem RunStackStmt_holds : RunStackStmt := by
  intro n σ k s A
  induction k generalizing s with
  | zero => exact pure_apply_eq s A
  | succ k ih =>
    by_cases h : (unstable s.1).Nonempty
    swap
    · rw [runBy_stable σ s h]
      simp only [fwdBy, dite_eq_right h]
      exact pure_apply_eq s A
    set i := (σ s h).1 with hi
    set p := (PMF.uniformOfFintype Bool).toMeasure with hp
    set Ψ := fun q : Bool × Bool × Stacks n =>
      Function.update (Function.update q.2.2 i (Chain.cons q.2.1 (q.2.2 i))) i
        (Chain.cons q.1 (Function.update q.2.2 i (Chain.cons q.2.1 (q.2.2 i)) i)) with hΨ
    have hpres : MeasurePreserving Ψ (p.prod (p.prod (stackLaw n))) (stackLaw n) :=
      (cons_stack i).comp ((MeasurePreserving.id p).prod (cons_stack i))
    have hS : MeasurableSet {e : Stacks n | fwdBy σ (k + 1) s e ∈ A} := measurable_mem σ (k + 1) s A
    have hpre : Ψ ⁻¹' {e | fwdBy σ (k + 1) s e ∈ A}
        = {q | fwdBy σ k (topple i q.1 q.2.1 s) q.2.2 ∈ A} := by
      ext q
      have h0 : Ψ q i 0 = q.1 := by simp [hΨ, Chain.cons]
      have h1 : Ψ q i 1 = q.2.1 := by simp [hΨ, Chain.cons]
      have h2 : dropTwo i (Ψ q) = q.2.2 := by
        funext j m
        rcases eq_or_ne j i with rfl | hj
        · simp [dropTwo, hΨ, Chain.cons]
        · simp [dropTwo, hΨ, Function.update_of_ne hj]
      have hf : fwdBy σ (k + 1) s (Ψ q)
          = fwdBy σ k (topple i (Ψ q i 0) (Ψ q i 1) s) (dropTwo i (Ψ q)) := by
        simp only [fwdBy, dite_eq_left h, ← hi]
      rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hf, h0, h1, h2]
    have hT : MeasurableSet {q : Bool × Bool × Stacks n |
        fwdBy σ k (topple i q.1 q.2.1 s) q.2.2 ∈ A} := hpre ▸ hpres.measurable hS
    have hL : stackLaw n {e | fwdBy σ (k + 1) s e ∈ A}
        = ∑ a, ∑ b, (runBy σ k (topple i a b s)).toOuterMeasure A * p {b} * p {a} := by
      rw [← hpres.measure_preimage hS.nullMeasurableSet, hpre, Measure.prod_apply hT,
        lintegral_fintype]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Measure.prod_apply (measurable_prodMk_left hT), lintegral_fintype,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by
        rw [ih]
        rfl
    have hstep : stepBy σ s = (PMF.uniformOfFintype (Bool × Bool)).map
        fun d => topple i d.1 d.2 s := by
      simp only [stepBy, dite_eq_left h, ← hi]
    rw [hL, runBy, hstep, PMF.bind_map, PMF.toOuterMeasure_bind_apply, tsum_fintype]
    conv_lhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hp, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
      Fintype.card_prod Bool, Nat.cast_mul,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
      Function.comp_apply]
    ring

/-! ### Least action -/

namespace LeastAction

variable {n : ℕ}

/-- One if the direction `d` leads from the site `i` to the site `j`. -/
def hit (i : Fin n) (d : Bool) (j : Fin n) : ℕ := if (j : ℤ) = neighbour i d then 1 else 0

/-- The particles arriving at `j` when each site `i` has toppled `c i` times. -/
def arr (e : Stacks n) (c : Fin n → ℕ) (j : Fin n) : ℕ :=
  ∑ i, ∑ t ∈ Finset.range (c i), (hit i (e i (2 * t)) j + hit i (e i (2 * t + 1)) j)

/-- The state `r` is the state `s` after `c` topplings at each site. -/
def After (s : State n) (e : Stacks n) (c : Fin n → ℕ) (r : State n) : Prop :=
  (∀ j, r.1 j + 2 * c j = s.1 j + arr e c j) ∧
    r.2 = s.2 ∪ Finset.univ.filter fun j => 0 < arr e c j

/-- The number of topplings at each site during `fwdBy`. -/
noncomputable def cnt (σ : Pick n) : ℕ → State n → Stacks n → Fin n → ℕ
  | 0, _, _ => 0
  | k + 1, s, e =>
    if h : (unstable s.1).Nonempty then
      cnt σ k (topple (σ s h).1 (e (σ s h).1 0) (e (σ s h).1 1) s) (dropTwo (σ s h).1 e)
        + Pi.single (σ s h).1 1
    else 0

lemma arr_zero (e : Stacks n) (j : Fin n) : arr e 0 j = 0 := by
  simp [arr]

lemma arr_peel (i : Fin n) (e : Stacks n) (c : Fin n → ℕ) (j : Fin n) :
    arr e (c + Pi.single i 1) j
      = hit i (e i 0) j + hit i (e i 1) j + arr (dropTwo i e) c j := by
  unfold arr
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← add_assoc]
  congr 1
  · rw [Pi.add_apply, Pi.single_eq_same, Finset.sum_range_succ', add_comm]
    refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
    have h1 : dropTwo i e i (2 * t) = e i (2 * (t + 1)) := by
      simp [dropTwo, Nat.mul_add]
    have h2 : dropTwo i e i (2 * t + 1) = e i (2 * (t + 1) + 1) := by
      simp [dropTwo, Nat.mul_add, Nat.add_right_comm]
    rw [h1, h2]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.ne_of_mem_erase hl
    simp [dropTwo, Function.update_of_ne hl', Pi.single_eq_of_ne hl']

lemma topple_count (i : Fin n) (a b : Bool) (s : State n) (hi : 2 ≤ s.1 i) (j : Fin n) :
    (topple i a b s).1 j + 2 * (Pi.single i 1 : Fin n → ℕ) j = s.1 j + hit i a j + hit i b j := by
  change Function.update s.1 i (s.1 i - 2) j + hit i a j + hit i b j + _ = _
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self, Pi.single_eq_same]
    omega
  · rw [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    omega

lemma topple_visited (i : Fin n) (a b : Bool) (s : State n) (e : Stacks n) (c : Fin n → ℕ) :
    (topple i a b s).2 ∪ (Finset.univ.filter fun j => 0 < arr e c j)
      = s.2 ∪ Finset.univ.filter fun j => 0 < hit i a j + hit i b j + arr e c j := by
  ext j
  have h : ∀ d, 0 < hit i d j ↔ (j : ℤ) = neighbour i d := by
    intro d
    unfold hit
    split <;> simp_all
  have h' : 0 < hit i a j + hit i b j + arr e c j
      ↔ (0 < hit i a j ∨ 0 < hit i b j) ∨ 0 < arr e c j := by omega
  simp only [topple, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, h', h,
    or_assoc]

/-- The first toppling can be taken off. -/
lemma after_peel (i : Fin n) (s : State n) (e : Stacks n) (hi : 2 ≤ s.1 i) (c : Fin n → ℕ)
    (r : State n) :
    After s e (c + Pi.single i 1) r
      ↔ After (topple i (e i 0) (e i 1) s) (dropTwo i e) c r := by
  unfold After
  refine and_congr (forall_congr' fun j => ?_) ?_
  · have h1 := topple_count i (e i 0) (e i 1) s hi j
    rw [arr_peel, Pi.add_apply]
    omega
  · rw [topple_visited]
    simp only [arr_peel]

lemma two_le {i : Fin n} {m : Fin n → ℕ} (h : i ∈ unstable m) : 2 ≤ m i :=
  (Finset.mem_filter.1 h).2

lemma le_one_of_stable {r : State n} (h : r ∈ stableSet n) (j : Fin n) : r.1 j ≤ 1 := by
  refine Nat.le_of_lt_succ (Nat.lt_of_not_le fun hj => h ⟨j, ?_⟩)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩

lemma after_fwdBy (σ : Pick n) (k : ℕ) (s : State n) (e : Stacks n) :
    After s e (cnt σ k s e) (fwdBy σ k s e) := by
  have h0 : ∀ (s : State n) (e : Stacks n), After s e 0 s := by
    intro s e
    refine ⟨fun j => by simp [arr_zero], ?_⟩
    simp [arr_zero]
  induction k generalizing s e with
  | zero => exact h0 s e
  | succ k ih =>
    by_cases h : (unstable s.1).Nonempty
    · simp only [fwdBy, cnt, dite_eq_left h]
      exact (after_peel _ s e (two_le (σ s h).2) _ _).2 (ih _ _)
    · simp only [fwdBy, cnt, dite_eq_right h]
      exact h0 s e

/-- Least action. The last alternative says that every one of the `k` steps toppled a site. -/
lemma cnt_le (σ : Pick n) (k : ℕ) (s : State n) (e : Stacks n) (b : Fin n → ℕ) (r : State n)
    (hb : After s e b r) (hr : r ∈ stableSet n) :
    cnt σ k s e ≤ b ∧ (fwdBy σ k s e ∈ stableSet n ∨ k ≤ ∑ j, cnt σ k s e j) := by
  induction k generalizing s e b with
  | zero => exact ⟨fun _ => Nat.zero_le _, Or.inr (Nat.zero_le _)⟩
  | succ k ih =>
    by_cases h : (unstable s.1).Nonempty
    swap
    · simp only [fwdBy, cnt, dite_eq_right h]
      exact ⟨fun _ => Nat.zero_le _, Or.inl h⟩
    simp only [fwdBy, cnt, dite_eq_left h]
    set i := (σ s h).1 with hi
    have hm : 2 ≤ s.1 i := two_le (σ s h).2
    have hbi : 1 ≤ b i := by
      have h1 := hb.1 i
      have h2 := le_one_of_stable hr i
      omega
    have hbb : b - Pi.single i 1 + Pi.single i 1 = b := by
      funext j
      rcases eq_or_ne j i with hj | hj
      · subst hj
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [Pi.single_eq_of_ne hj]
    have hb' := (after_peel i s e hm (b - Pi.single i 1) r).1 (by rw [hbb]; exact hb)
    obtain ⟨hle, halt⟩ := ih _ _ _ hb'
    refine ⟨?_, halt.imp id fun h2 => ?_⟩
    · exact (add_le_add hle le_rfl).trans_eq hbb
    · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ite_true]
      omega

lemma after_unique {s : State n} {e : Stacks n} {c : Fin n → ℕ} {r r' : State n}
    (h : After s e c r) (h' : After s e c r') : r = r' := by
  refine Prod.ext (funext fun j => ?_) (h.2.trans h'.2.symm)
  have h1 := h.1 j
  have h2 := h'.1 j
  omega

end LeastAction

open LeastAction in
theorem LeastActionStmt_holds : LeastActionStmt := by
  intro n σ τ s e k hk
  set c := cnt σ k s e with hc
  refine ⟨∑ j, c j + 1, ?_⟩
  have hσ := after_fwdBy σ k s e
  have hτ := after_fwdBy τ (∑ j, c j + 1) s e
  obtain ⟨hle, halt⟩ := cnt_le τ (∑ j, c j + 1) s e c _ hσ hk
  have hstab : fwdBy τ (∑ j, c j + 1) s e ∈ stableSet n := by
    refine halt.resolve_right fun h => ?_
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hle j
    omega
  have hge := (cnt_le σ k s e _ _ hτ hstab).1
  rw [le_antisymm hle hge] at hτ
  exact after_unique hτ hσ

/-! ### The choice of the site does not change the terminal law -/

namespace ToppleOrder

variable {n : ℕ}

/-- One more step does not change a stable state. -/
lemma fwdBy_succ (σ : Pick n) (k : ℕ) (s : State n) (e : Stacks n)
    (h : fwdBy σ k s e ∈ stableSet n) : fwdBy σ (k + 1) s e = fwdBy σ k s e := by
  induction k generalizing s e with
  | zero =>
    have h' : ¬ (unstable s.1).Nonempty := h
    simp only [fwdBy, dite_eq_right h']
  | succ k ih =>
    by_cases hs : (unstable s.1).Nonempty
    · rw [fwdBy, dite_eq_left hs] at h
      conv_lhs => rw [fwdBy, dite_eq_left hs]
      conv_rhs => rw [fwdBy, dite_eq_left hs]
      exact ih _ _ h
    · simp only [fwdBy, dite_eq_right hs]

lemma fwdBy_le (σ : Pick n) {k k' : ℕ} (hk : k ≤ k') (s : State n) (e : Stacks n)
    (h : fwdBy σ k s e ∈ stableSet n) : fwdBy σ k' s e = fwdBy σ k s e := by
  induction k', hk using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [fwdBy_succ σ m s e (by rw [ih]; exact h), ih]

lemma monotone_stopped (σ : Pick n) (s : State n) (B : Set (State n)) :
    Monotone fun k => {e : Stacks n | fwdBy σ k s e ∈ B ∩ stableSet n} := by
  intro k k' hk e he
  have he' : fwdBy σ k s e ∈ B ∩ stableSet n := he
  change fwdBy σ k' s e ∈ B ∩ stableSet n
  rwa [fwdBy_le σ hk s e he'.2]

lemma chanceBy_eq (hRun : RunStackStmt) (σ : Pick n) (s : State n) (B : Set (State n)) :
    chanceBy σ s (B ∩ stableSet n)
      = (stackLaw n (⋃ k, {e | fwdBy σ k s e ∈ B ∩ stableSet n})).toReal := by
  rw [(monotone_stopped σ s B).measure_iUnion,
    ENNReal.toReal_iSup fun _ => measure_ne_top _ _]
  exact iSup_congr fun k => congrArg ENNReal.toReal (hRun n σ k s _)

lemma iUnion_subset (hLeast : LeastActionStmt) (σ τ : Pick n) (s : State n) (B : Set (State n)) :
    (⋃ k, {e : Stacks n | fwdBy σ k s e ∈ B ∩ stableSet n})
      ⊆ ⋃ k, {e | fwdBy τ k s e ∈ B ∩ stableSet n} := by
  refine Set.iUnion_subset fun k e he => ?_
  have he' : fwdBy σ k s e ∈ B ∩ stableSet n := he
  obtain ⟨l, hl⟩ := hLeast n σ τ s e k he'.2
  refine Set.mem_iUnion.2 ⟨l, ?_⟩
  change fwdBy τ l s e ∈ B ∩ stableSet n
  rwa [hl]

end ToppleOrder

open ToppleOrder in
theorem OrderPiece_holds : OrderPiece := by
  intro hRun hLeast n σ τ s B
  rw [chanceBy_eq hRun σ s B, chanceBy_eq hRun τ s B,
    (iUnion_subset hLeast σ τ s B).antisymm (iUnion_subset hLeast τ σ s B)]

/-! ### The driven chain -/

section

open ArwDensity ArwThermodynamic.Sandpile
open scoped Classical

namespace ChainProof

/-- A configuration on the sites `1, ..., n` numbered from `0`. -/
def proj (n : ℕ) (m : ArwHyper.seg 1 n → ℕ) (i : Fin n) : ℕ := m (ArwHyper.segSite n i)

lemma num_segSite (n : ℕ) (i : Fin n) : num n (ArwHyper.segSite n i) = i :=
  (Equiv.ofBijective _ (segSite_bijective n)).symm_apply_apply i

lemma proj_num (n : ℕ) (s : Fin n → ℕ) : proj n (fun v => s (num n v)) = s := by
  funext i
  simp only [proj, num_segSite]

lemma exists_lib {n : ℕ} {s : State n} (h : (unstable s.1).Nonempty) :
    ∃ v : ArwHyper.seg 1 n, 2 ≤ s.1 (num n v) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨ArwHyper.segSite n i, ?_⟩
  rw [num_segSite]
  exact (Finset.mem_filter.1 hi).2

/-- The choice made in the library, as a choice on the states of the vocabulary. -/
noncomputable def libPick (n : ℕ) : Pick n := fun _ h =>
  ⟨num n (exists_lib h).choose,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (exists_lib h).choose_spec⟩⟩

lemma nbr_iff {n : ℕ} (v w : ArwHyper.seg 1 n) (a : Fin 1 × Bool) :
    ((w : Site 1) = nbr (v : Site 1) a) ↔
      ((num n w : ℕ) : ℤ) = neighbour (num n v : ℕ) a.2 := by
  have hw := val_eq n w
  have hv := val_eq n v
  have hn := nbr_one (v : Site 1) a
  unfold neighbour
  constructor
  · intro h
    have h0 := congrFun h 0
    omega
  · intro h
    funext k
    rw [Subsingleton.elim k 0]
    omega

lemma proj_send {n : ℕ} (v : ArwHyper.seg 1 n) (a : Fin 1 × Bool)
    (m : ArwHyper.seg 1 n → ℕ) :
    proj n (send v a m) = put (neighbour (num n v : ℕ) a.2) (proj n m) := by
  funext j
  have h := nbr_iff v (ArwHyper.segSite n j) a
  rw [num_segSite] at h
  simp only [proj, send, put, h]

lemma proj_update {n : ℕ} (v : ArwHyper.seg 1 n) (c : ℕ) (m : ArwHyper.seg 1 n → ℕ) :
    proj n (Function.update m v c) = Function.update (proj n m) (num n v) c := by
  funext j
  by_cases h : j = num n v
  · subst h
    simp only [proj, segSite_num, Function.update_self]
  · have h' : ArwHyper.segSite n j ≠ v := fun hv => h (by rw [← hv, num_segSite])
    simp only [proj, Function.update_of_ne h', Function.update_of_ne h]

lemma proj_topple {n : ℕ} (v : ArwHyper.seg 1 n) (d e : Bool) (s : State n)
    (m : ArwHyper.seg 1 n → ℕ) (hm : proj n m = s.1) :
    proj n (ArwThermodynamic.Sandpile.topple v (0, d) (0, e) m)
      = (PairedD1Audit.topple (num n v) d e s).1 := by
  have hv : m v = s.1 (num n v) := by
    rw [← hm]
    simp only [proj, segSite_num]
  simp only [ArwThermodynamic.Sandpile.topple, PairedD1Audit.topple, proj_send, proj_update,
    hm, hv]

/-- Two fair directions, written with the single axis of the line. -/
def dirs : Bool × Bool ≃ (Fin 1 × Bool) × (Fin 1 × Bool) :=
  (Equiv.uniqueProd Bool (Fin 1)).symm.prodCongr (Equiv.uniqueProd Bool (Fin 1)).symm

lemma map_uniform_equiv {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α ≃ β) : (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β := by
  ext b
  obtain ⟨a, rfl⟩ := f.surjective b
  rw [PMF.map_apply, tsum_eq_single a]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_congr f]
  · intro a' ha'
    rw [ite_eq_right fun h => ha' (f.injective h).symm]

lemma map_step {n : ℕ} (s : State n) :
    (stepBy (libPick n) s).map (fun t v => t.1 (num n v))
      = ArwThermodynamic.Sandpile.step (fun v => s.1 (num n v)) := by
  unfold stepBy ArwThermodynamic.Sandpile.step
  by_cases h : (unstable s.1).Nonempty
  · rw [dite_eq_left h, dite_eq_left (exists_lib h), PMF.map_comp,
      ← map_uniform_equiv dirs, PMF.map_comp]
    congr 1
    funext d
    funext v
    have hp := proj_topple (exists_lib h).choose d.1 d.2 s (fun v => s.1 (num n v)) (proj_num n s.1)
    have := congrFun hp (num n v)
    simp only [proj, segSite_num] at this
    exact this.symm
  · have h' : ¬ ∃ v : ArwHyper.seg 1 n, 2 ≤ s.1 (num n v) := fun ⟨v, hv⟩ =>
      h ⟨num n v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩
    rw [dite_eq_right h, dite_eq_right h', PMF.pure_map]

lemma map_run {n : ℕ} (k : ℕ) (s : State n) :
    (runBy (libPick n) k s).map (fun t v => t.1 (num n v))
      = ArwThermodynamic.Sandpile.run k (fun v => s.1 (num n v)) := by
  induction k generalizing s with
  | zero => simp only [runBy, ArwThermodynamic.Sandpile.run, PMF.pure_map]
  | succ k ih =>
    simp only [runBy, ArwThermodynamic.Sandpile.run]
    rw [PMF.map_bind, ← map_step, PMF.bind_map]
    congr 1
    funext t
    exact ih t

lemma run_eq {n : ℕ} (k : ℕ) (s : State n) :
    PairedD1Audit.run k s = runBy (leftmost n) k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have h : PairedD1Audit.step s = stepBy (leftmost n) s := rfl
    rw [PairedD1Audit.run, runBy, h]
    exact congrArg _ (funext ih)

/-- A state with the occupation numbers of a pattern is stable. -/
lemma conf_stable {n : ℕ} (y : Fin n → Bool) :
    {s : State n | s.1 = PairedD1Audit.conf y} ⊆ stableSet n := by
  intro s hs ⟨i, hi⟩
  have h2 := (Finset.mem_filter.1 hi).2
  rw [hs] at h2
  unfold PairedD1Audit.conf at h2
  split at h2 <;> omega

lemma ends_eq_chance (hO : OrderStmt) {n : ℕ} (m : Fin n → ℕ) (y : Fin n → Bool) :
    ends (fun v => m (num n v)) (fun v => y (num n v))
      = chance m {s | s.1 = PairedD1Audit.conf y} := by
  have hs : {s : State n | s.1 = PairedD1Audit.conf y} ∩ stableSet n
      = {s | s.1 = PairedD1Audit.conf y} := Set.inter_eq_left.2 (conf_stable y)
  have h := hO n (leftmost n) (libPick n) (m, ∅) {s | s.1 = PairedD1Audit.conf y}
  rw [hs] at h
  have hc : chance m {s | s.1 = PairedD1Audit.conf y}
      = chanceBy (leftmost n) (m, ∅) {s | s.1 = PairedD1Audit.conf y} := by
    unfold chance chanceBy
    simp only [run_eq]
  rw [hc, h]
  unfold ends chanceBy
  refine iSup_congr fun k => ?_
  have hmap := map_run k ((m, ∅) : State n)
  rw [← PMF.toOuterMeasure_apply_singleton, ← hmap, PMF.toOuterMeasure_map_apply]
  congr 2
  ext t
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · intro ht
    funext i
    have := congrFun ht (ArwHyper.segSite n i)
    simpa only [ArwThermodynamic.Sandpile.conf, PairedD1Audit.conf, num_segSite] using this
  · intro ht
    funext v
    rw [ht]
    rfl

/-- Patterns on the sites and patterns on the indices. -/
noncomputable def pat (n : ℕ) : (Fin n → Bool) ≃ (ArwHyper.seg 1 n → Bool) :=
  Equiv.arrowCongr (num n).symm (Equiv.refl Bool)

lemma pat_apply (n : ℕ) (x : Fin n → Bool) : pat n x = fun v => x (num n v) := rfl

lemma lift_pat (n : ℕ) (p : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : lift n p (pat n x) = p x := by
  unfold lift
  simp only [pat_apply, num_segSite]

lemma driven_lift (hO : OrderStmt) (n : ℕ) (p : (Fin n → Bool) → ℝ) :
    ArwThermodynamic.Sandpile.driven (lift n p) = lift n (PairedD1Audit.driven p) := by
  funext y'
  obtain ⟨y, rfl⟩ := (pat n).surjective y'
  have hcard : (ArwHyper.seg 1 n).card = n := by
    rw [← Fintype.card_coe, Fintype.card_congr (num n), Fintype.card_fin]
  rw [lift_pat]
  unfold ArwThermodynamic.Sandpile.driven PairedD1Audit.driven
  rw [hcard, ← Equiv.sum_comp (num n).symm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (pat n)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [lift_pat]
  have hm : ArwThermodynamic.Sandpile.conf (pat n x) + Pi.single ((num n).symm i) 1
      = fun v => (PairedD1Audit.conf x + Pi.single i 1 : Fin n → ℕ) (num n v) := by
    funext v
    have hv : (v = (num n).symm i) = (num n v = i) :=
      propext ⟨fun h => by rw [h, Equiv.apply_symm_apply],
        fun h => by rw [← h, Equiv.symm_apply_apply]⟩
    simp only [Pi.add_apply, Pi.single_apply, hv]
    rfl
  rw [hm, pat_apply n y, ends_eq_chance hO]

end ChainProof

open ChainProof

theorem ChainPiece_holds : ChainPiece := by
  intro hO n _ p
  have hsum : ∑ x, lift n p x = ∑ x, p x := by
    rw [← Equiv.sum_comp (pat n)]
    exact Finset.sum_congr rfl fun x _ => lift_pat n p x
  have hnn : (∀ x, 0 ≤ p x) ↔ ∀ x, 0 ≤ lift n p x := by
    constructor
    · intro h x
      exact h _
    · intro h x
      rw [← lift_pat n p x]
      exact h _
  have hfix : PairedD1Audit.driven p = p
      ↔ ArwThermodynamic.Sandpile.driven (lift n p) = lift n p := by
    rw [driven_lift hO]
    constructor
    · intro h
      rw [h]
    · intro h
      funext x
      rw [← lift_pat n (PairedD1Audit.driven p) x, h, lift_pat]
  unfold PairedD1Audit.IsStationary ArwThermodynamic.Sandpile.IsStationary
  rw [hsum, ← hnn, hfix]

end

/-! ### The odometer on the line -/

/-- The point of the lattice of dimension one with the coordinate `z`. -/
private def up (z : ℤ) : Site 1 := fun _ => z

private lemma up_injective : Function.Injective up := fun _ _ h => congrFun h 0

private lemma up_apply_zero (x : Site 1) : up (x 0) = x := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

/-- A state of the line, read on the lattice. -/
private def onSite (s : (ℤ → ℕ) × (ℤ → ℕ)) : (Site 1 → ℕ) × (Site 1 → ℕ) :=
  (fun x => s.1 (x 0), fun x => s.2 (x 0))

private lemma update_onSite (f : ℤ → ℕ) (z : ℤ) (v : ℕ) :
    Function.update (fun x : Site 1 => f (x 0)) (up z) v
      = fun x : Site 1 => Function.update f z v (x 0) := by
  funext x
  by_cases h : x 0 = z
  · have hx : x = up z := by rw [← h, up_apply_zero]
    subst hx
    rw [Function.update_self, h, Function.update_self]
  · have hx : x ≠ up z := fun hx => h (by rw [hx]; rfl)
    rw [Function.update_of_ne hx, Function.update_of_ne h]

private lemma nbr_up (z : ℤ) (b : Bool) : nbr (up z) (0, b) = up (neighbour z b) := by
  funext i
  rw [Subsingleton.elim i 0]
  simp [nbr, up, neighbour]

private lemma sTopple_onSite (ω : (ℤ → ℕ) × (ℤ → ℕ → Bool)) (s : (ℤ → ℕ) × (ℤ → ℕ)) (z : ℤ) :
    sTopple 1 (toSite ω).2 (onSite s) (up z) = onSite (lineTopple ω.2 s z) := by
  have h1 : ∀ k, (toSite ω).2 (up z) k = (0, ω.2 z k) := fun _ => rfl
  have h2 : (onSite s).1 (up z) = s.1 z := rfl
  have h3 : (onSite s).2 (up z) = s.2 z := rfl
  unfold sTopple lineTopple
  simp only [h1, h2, h3, nbr_up]
  simp only [onSite, update_onSite]
  rfl

private lemma sRun_onSite (ω : (ℤ → ℕ) × (ℤ → ℕ → Bool)) (l : List ℤ) :
    sRun 1 (toSite ω) (l.map up) = onSite (lineRun ω l) := by
  have h : ∀ (l : List ℤ) (s : (ℤ → ℕ) × (ℤ → ℕ)),
      (l.map up).foldl (sTopple 1 (toSite ω).2) (onSite s)
        = onSite (l.foldl (lineTopple ω.2) s) := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons z l ih =>
      intro s
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, sTopple_onSite, ih]
  exact h l (ω.1, fun _ => 0)

private lemma sLegal_map (ω : (ℤ → ℕ) × (ℤ → ℕ → Bool)) (V : Finset (Site 1)) (l : List ℤ) :
    SLegal 1 V (toSite ω) (l.map up) ↔ Legal ω l ∧ ∀ z ∈ l, up z ∈ V := by
  have key : ∀ (k : ℕ) (h : k < l.length),
      (sRun 1 (toSite ω) ((l.map up).take k)).1 (up l[k]) = (lineRun ω (l.take k)).1 l[k] := by
    intro k _
    rw [← List.map_take, sRun_onSite]
    rfl
  constructor
  · intro h
    have h' : ∀ (k : ℕ) (hk : k < l.length), up l[k] ∈ V ∧ 2 ≤ (lineRun ω (l.take k)).1 l[k] := by
      intro k hk
      have := h k (by simpa using hk)
      rw [List.getElem_map, key k hk] at this
      exact this
    refine ⟨fun k hk => (h' k hk).2, fun z hz => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    exact (h' k hk).1
  · rintro ⟨hl, hV⟩ k hk
    have hk' : k < l.length := by simpa using hk
    rw [List.getElem_map, key k hk']
    exact ⟨hV _ (List.getElem_mem hk'), hl k hk'⟩

theorem OdoStmt_holds : OdoStmt := by
  intro ω
  have h0 : (0 : Site 1) = up 0 := rfl
  have hc : ∀ l : List ℤ, (l.map up).count (0 : Site 1) = l.count 0 := fun l => by
    rw [h0, List.count_map_of_injective l up up_injective]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h
    refine ⟨m, fun l hl => ?_⟩
    have hV : SLegal 1 (l.map up).toFinset (toSite ω) (l.map up) :=
      (sLegal_map ω _ l).2 ⟨hl, fun z hz => List.mem_toFinset.2 (List.mem_map_of_mem hz)⟩
    have h1 : 2 * ((l.map up).count 0 : ℕ∞) ≤ sOdometer 1 (toSite ω) 0 := by
      refine le_iSup_of_le (l.map up).toFinset ?_
      exact le_iSup₂ (f := fun (l' : List (Site 1))
          (_ : SLegal 1 (l.map up).toFinset (toSite ω) l') =>
        2 * (l'.count 0 : ℕ∞)) (l.map up) hV
    rw [← hm, hc] at h1
    have h2 : 2 * l.count 0 ≤ m := by exact_mod_cast h1
    omega
  · rintro ⟨K, hK⟩
    have h1 : sOdometer 1 (toSite ω) 0 ≤ ((2 * K : ℕ) : ℕ∞) := by
      refine iSup_le fun V => iSup₂_le fun l' hl' => ?_
      have e : (l'.map fun x : Site 1 => x 0).map up = l' := by
        rw [List.map_map]
        exact (List.map_congr_left fun x _ => up_apply_zero x).trans (List.map_id _)
      rw [← e] at hl' ⊢
      rw [hc]
      have := hK _ ((sLegal_map ω V _).1 hl').1
      exact_mod_cast Nat.mul_le_mul_left 2 this
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1

/-! ### The law of the stacks on the line -/

/-- The line and the lattice of dimension one. -/
private def lineSite : ℤ ≃ Site 1 := ⟨up, fun x => x 0, fun _ => rfl, up_apply_zero⟩

/-- A direction of the line as a direction of the lattice. -/
private def dirEquiv : Bool ≃ᵐ Fin 1 × Bool where
  toEquiv := (Equiv.uniqueProd Bool (Fin 1)).symm
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

private def numbersEquiv : (ℤ → ℕ) ≃ᵐ (Site 1 → ℕ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Site 1 => ℕ) lineSite

private def stacksEquiv : (ℤ → ℕ → Bool) ≃ᵐ (Site 1 → ℕ → Fin 1 × Bool) :=
  (MeasurableEquiv.piCongrRight fun _ : ℤ =>
      MeasurableEquiv.piCongrRight fun _ : ℕ => dirEquiv).trans
    (MeasurableEquiv.piCongrLeft (fun _ : Site 1 => ℕ → Fin 1 × Bool) lineSite)

private lemma numbersEquiv_apply (η : ℤ → ℕ) : numbersEquiv η = fun x : Site 1 => η (x 0) := by
  funext x
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site 1 => ℕ) lineSite η (x 0)
  have e : lineSite (x 0) = x := up_apply_zero x
  rw [e] at h
  exact h

private lemma stacksEquiv_apply (ι : ℤ → ℕ → Bool) :
    stacksEquiv ι = fun (x : Site 1) k => ((0 : Fin 1), ι (x 0) k) := by
  funext x
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site 1 => ℕ → Fin 1 × Bool)
    lineSite (fun z k => dirEquiv (ι z k)) (x 0)
  have e : lineSite (x 0) = x := up_apply_zero x
  rw [e] at h
  exact h

private lemma toSite_eq : toSite = numbersEquiv.prodCongr stacksEquiv := by
  funext ω
  refine Prod.ext ?_ ?_
  · exact (numbersEquiv_apply ω.1).symm
  · exact (stacksEquiv_apply ω.2).symm

private lemma map_dir :
    Measure.map dirEquiv (PMF.uniformOfFintype Bool).toMeasure = arrowLaw 1 := by
  refine Measure.ext_of_singleton fun p => ?_
  obtain ⟨i, b⟩ := p
  obtain rfl : i = 0 := Subsingleton.elim i 0
  have h : dirEquiv ⁻¹' {((0 : Fin 1), b)} = {b} := by
    ext c
    simp [dirEquiv, Equiv.uniqueProd, Prod.ext_iff]
  rw [dirEquiv.map_apply, h, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  unfold ArwPoint.arrowLaw
  rw [Measure.finsetSum_apply, Finset.sum_eq_single ((0 : Fin 1), b)]
  · rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _), smul_eq_mul,
      mul_one, Fintype.card_bool, Nat.cast_one, mul_one, one_div,
      ENNReal.ofReal_inv_of_pos two_pos]
    norm_num
  · intro q _ hq
    rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (by simpa using hq), smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem LawStmt_holds : LawStmt := by
  refine ⟨by rw [toSite_eq]; exact (numbersEquiv.prodCongr stacksEquiv).measurableEmbedding,
    fun r => ?_⟩
  have h1 : Measure.map numbersEquiv (Measure.infinitePi fun _ : ℤ => poissonMeasure r)
      = Measure.infinitePi fun _ : Site 1 => poissonMeasure r :=
    Measure.infinitePi_map_piCongrLeft (fun _ : Site 1 => poissonMeasure r) lineSite
  have h2 : Measure.map stacksEquiv (Measure.infinitePi fun _ : ℤ =>
        Measure.infinitePi fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)
      = arrowMeasure 1 := by
    unfold stacksEquiv arrowMeasure
    rw [MeasurableEquiv.coe_trans, ← Measure.map_map (MeasurableEquiv.measurable _)
      (MeasurableEquiv.measurable _)]
    have hrow : Measure.map (fun (s : ℕ → Bool) k => dirEquiv (s k))
        (Measure.infinitePi fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)
        = Measure.infinitePi fun _ : ℕ => arrowLaw 1 := by
      rw [Measure.infinitePi_map_pi (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)
        (fun _ => dirEquiv.measurable), map_dir]
    have hall : Measure.map
        (MeasurableEquiv.piCongrRight fun _ : ℤ =>
          MeasurableEquiv.piCongrRight fun _ : ℕ => dirEquiv)
        (Measure.infinitePi fun _ : ℤ =>
          Measure.infinitePi fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)
        = Measure.infinitePi fun _ : ℤ => Measure.infinitePi fun _ : ℕ => arrowLaw 1 := by
      refine (Measure.infinitePi_map_pi (fun _ : ℤ =>
        Measure.infinitePi fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)
        (f := fun _ (s : ℕ → Bool) k => dirEquiv (s k))
        (fun _ => Measurable.of_eval fun k => dirEquiv.measurable.comp (measurable_pi_apply k))
        ).trans ?_
      rw [hrow]
    rw [hall]
    have : IsProbabilityMeasure (arrowLaw 1) := by
      rw [← map_dir]
      infer_instance
    exact Measure.infinitePi_map_piCongrLeft
      (fun _ : Site 1 => Measure.infinitePi fun _ : ℕ => arrowLaw 1) lineSite
  unfold lineLaw
  rw [toSite_eq, ← h1, ← h2]
  exact (Measure.map_prod_map _ _ numbersEquiv.measurable stacksEquiv.measurable).symm

/-! ### Arrivals and least departures -/

section

/-- What the state and the remaining directions are after the departures `w`. -/
private structure Made {n : ℕ} (η : Fin n → Bool) (l : Lists) (w : ℤ → ℕ) (s : State n) :
    Prop where
  zero : ∀ x, ¬ (1 ≤ x ∧ x ≤ (n : ℤ)) → w x = 0
  even : ∀ x, Even (w x)
  le : w ≤ av n η l
  conf : ∀ i : Fin n, (s.1 i : ℤ) = final n η l w ((i : ℤ) + 1)
  visited : ∀ j : Fin n, j ∈ s.2 ↔ 1 ≤ inflow n l w ((j : ℤ) + 1)

private lemma rights_add_two (l : Lists) (w : ℤ → ℕ) (x : ℤ) :
    rights l (Function.update w x (w x + 2)) x
      = rights l w x + (if l x (w x) = true then 1 else 0)
        + (if l x (w x + 1) = true then 1 else 0) := by
  unfold rights
  rw [Function.update_self, Finset.card_filter, Finset.card_filter,
    Finset.sum_range_succ, Finset.sum_range_succ]

private lemma lefts_add_two (l : Lists) (w : ℤ → ℕ) (x : ℤ) :
    lefts l (Function.update w x (w x + 2)) x
      = lefts l w x + (if l x (w x) = false then 1 else 0)
        + (if l x (w x + 1) = false then 1 else 0) := by
  unfold lefts
  rw [Function.update_self, Finset.card_filter, Finset.card_filter,
    Finset.sum_range_succ, Finset.sum_range_succ]

/-- One jump from `x` in the direction `d` delivers a particle to `y`. -/
private def hit (x y : ℤ) (d : Bool) : ℕ := if y = neighbour x d then 1 else 0

/-- Two more departures from a site `x` of `1, ..., N` deliver two particles. -/
private lemma inflow_add_two {N : ℤ} (l : Lists) (w : ℤ → ℕ) {x : ℤ} (hx : 1 ≤ x ∧ x ≤ N)
    (y : ℤ) :
    inflow N l (Function.update w x (w x + 2)) y
      = inflow N l w y + hit x y (l x (w x)) + hit x y (l x (w x + 1)) := by
  have hr : ∀ z, z ≠ x → rights l (Function.update w x (w x + 2)) z = rights l w z := by
    intro z hz
    simp only [rights, Function.update_of_ne hz]
  have hl : ∀ z, z ≠ x → lefts l (Function.update w x (w x + 2)) z = lefts l w z := by
    intro z hz
    simp only [lefts, Function.update_of_ne hz]
  unfold inflow hit neighbour
  by_cases h1 : y - 1 = x
  · have h2 : y + 1 ≠ x := by omega
    have e1 : y = x + 1 := by omega
    have e2 : y ≠ x + -1 := by omega
    rw [h1, ite_eq_left hx, ite_eq_left hx, rights_add_two, hl _ h2]
    cases l x (w x) <;> cases l x (w x + 1) <;> simp [e1] <;> omega
  by_cases h2 : y + 1 = x
  · have e1 : y ≠ x + 1 := by omega
    have e2 : y = x + -1 := by omega
    rw [h2, ite_eq_left hx, ite_eq_left hx, lefts_add_two, hr _ h1]
    cases l x (w x) <;> cases l x (w x + 1) <;> simp [e2] <;> omega
  · have e1 : y ≠ x + 1 := by omega
    have e2 : y ≠ x + -1 := by omega
    rw [hr _ h1, hl _ h2]
    cases l x (w x) <;> cases l x (w x + 1) <;> simp [e1, e2]

/-- A toppling of an unstable site adds two departures and keeps the description of the state. -/
private lemma made_topple {n : ℕ} {η : Fin n → Bool} {l : Lists}
    (hav : Stab n η l (av n η l)) {w : ℤ → ℕ} {s : State n} (h : Made η l w s) (i : Fin n)
    (hi : 2 ≤ s.1 i) :
    Made η l (Function.update w ((i : ℤ) + 1) (w ((i : ℤ) + 1) + 2))
      (topple i (l ((i : ℤ) + 1) (w ((i : ℤ) + 1)))
        (l ((i : ℤ) + 1) (w ((i : ℤ) + 1) + 1)) s) := by
  set x : ℤ := (i : ℤ) + 1 with hxdef
  have hx : 1 ≤ x ∧ x ≤ (n : ℤ) := by
    have := i.2
    omega
  -- the site `x` has not yet made all its departures
  have hlt : w x + 2 ≤ av n η l x := by
    have hne : w x ≠ av n η l x := by
      intro e
      have h1 := hav.2.2 x hx.1 hx.2
      have h2 := h.conf i
      have h3 := ArwPaired.AvBasics.inflow_mono (n : ℤ) l (x := x) (h.le (x - 1)) (h.le (x + 1))
      rw [← hxdef] at h2
      unfold final at h1 h2
      omega
    have hle : w x ≤ av n η l x := h.le x
    obtain ⟨a, ha⟩ := h.even x
    obtain ⟨b, hb⟩ := hav.2.1 x
    omega
  have hin : ∀ j : Fin n, inflow n l (Function.update w x (w x + 2)) ((j : ℤ) + 1)
      = inflow n l w ((j : ℤ) + 1)
        + (if (j : ℤ) = neighbour (i : ℤ) (l x (w x)) then 1 else 0)
        + (if (j : ℤ) = neighbour (i : ℤ) (l x (w x + 1)) then 1 else 0) := by
    intro j
    have key : ∀ d : Bool, hit x ((j : ℤ) + 1) d
        = if (j : ℤ) = neighbour (i : ℤ) d then 1 else 0 := by
      intro d
      have : ((j : ℤ) + 1 = neighbour x d) ↔ ((j : ℤ) = neighbour (i : ℤ) d) := by
        unfold neighbour
        omega
      simp only [hit, this]
    rw [inflow_add_two l w hx, key, key]
  refine ⟨fun y hy => ?_, fun y => ?_, fun y => ?_, fun j => ?_, fun j => ?_⟩
  · have : y ≠ x := fun e => hy (e ▸ hx)
    rw [Function.update_of_ne this]
    exact h.zero y hy
  · rw [Function.update_apply]
    split_ifs
    exacts [(h.even x).add even_two, h.even y]
  · rw [Function.update_apply]
    split_ifs with e
    exacts [e ▸ hlt, h.le y]
  · have hc := h.conf j
    have hj : ((j : ℤ) + 1 = x) ↔ j = i := by
      rw [Fin.ext_iff]
      omega
    have hw : Function.update w x (w x + 2) ((j : ℤ) + 1)
        = w ((j : ℤ) + 1) + if j = i then 2 else 0 := by
      rw [Function.update_apply]
      by_cases e : j = i
      · rw [ite_eq_left (hj.2 e), ite_eq_left e, hj.2 e]
      · rw [ite_eq_right (mt hj.1 e), ite_eq_right e, add_zero]
    have hm : ((Function.update s.1 i (s.1 i - 2) j : ℕ) : ℤ)
        = (s.1 j : ℤ) - if j = i then 2 else 0 := by
      rw [Function.update_apply]
      by_cases e : j = i
      · rw [ite_eq_left e, ite_eq_left e, e]
        omega
      · rw [ite_eq_right e, ite_eq_right e, sub_zero]
    unfold final at hc ⊢
    rw [hin j, hw]
    simp only [topple, put]
    push_cast
    rw [hm]
    split_ifs <;> omega
  · have hv := h.visited j
    rw [hin j]
    simp only [topple, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hv]
    split_ifs <;> omega

/-- After `k` steps the state is described by departures below `av`; while a site is unstable their
number is `2 k` more than at the start. -/
private lemma made_fwd {n : ℕ} {η : Fin n → Bool} {l : Lists} (hav : Stab n η l (av n η l)) :
    ∀ (k : ℕ) (s : State n) (e : Stacks n) (w : ℤ → ℕ), Made η l w s →
      (∀ (i : Fin n) (m : ℕ), e i m = l ((i : ℤ) + 1) (w ((i : ℤ) + 1) + m)) →
      ∃ w' : ℤ → ℕ, Made η l w' (fwdBy (leftmost n) k s e) ∧
        ((unstable (fwdBy (leftmost n) k s e).1).Nonempty →
          ∑ x ∈ Finset.Icc 1 (n : ℤ), w' x = ∑ x ∈ Finset.Icc 1 (n : ℤ), w x + 2 * k) := by
  intro k
  induction k with
  | zero => exact fun s e w h _ => ⟨w, h, fun _ => by simp⟩
  | succ k ih =>
    intro s e w h he
    by_cases hu : (unstable s.1).Nonempty
    · set i := (leftmost n s hu).1 with hidef
      have hi : 2 ≤ s.1 i := (Finset.mem_filter.1 (leftmost n s hu).2).2
      have hfwd : fwdBy (leftmost n) (k + 1) s e
          = fwdBy (leftmost n) k (topple i (e i 0) (e i 1) s) (dropTwo i e) := by
        simp only [fwdBy, dite_eq_left hu, ← hidef]
      have h' := made_topple hav h i hi
      rw [← add_zero (w ((i : ℤ) + 1)), ← he i 0, add_zero, ← he i 1] at h'
      obtain ⟨w', hw', hsum⟩ := ih (topple i (e i 0) (e i 1) s) (dropTwo i e) _ h' (by
        intro j m
        by_cases hj : j = i
        · subst hj
          rw [dropTwo, Function.update_self, Function.update_self, he]
          congr 1
          omega
        · have : (j : ℤ) + 1 ≠ (i : ℤ) + 1 := fun c => hj (Fin.ext (by omega))
          rw [dropTwo, Function.update_of_ne hj, Function.update_of_ne this, he])
      refine ⟨w', hfwd ▸ hw', fun hne => ?_⟩
      rw [hfwd] at hne
      have hx : (i : ℤ) + 1 ∈ Finset.Icc 1 (n : ℤ) := by
        have := i.2
        rw [Finset.mem_Icc]
        omega
      have hadd : ∑ x ∈ Finset.Icc 1 (n : ℤ),
          Function.update w ((i : ℤ) + 1) (w ((i : ℤ) + 1) + 2) x
            = ∑ x ∈ Finset.Icc 1 (n : ℤ), w x + 2 := by
        rw [Finset.sum_update_of_mem hx,
          ← Finset.add_sum_erase _ w hx, Finset.sdiff_singleton_eq_erase]
        omega
      rw [hsum hne, hadd]
      omega
    · have hfwd : fwdBy (leftmost n) (k + 1) s e = s := by simp only [fwdBy, dite_eq_right hu]
      rw [hfwd]
      exact ⟨w, h, fun c => absurd c hu⟩

/-- A particle jumps to the site `j + 1` in the toppling exactly if it arrives there in the sense of
the least departures. -/
theorem ArrivalStmt_holds : ArrivalStmt := by
  intro n hn η l hav hmin j hj
  have h0 : Made η l 0 (start hn η) := by
    refine ⟨fun _ _ => rfl, fun _ => Even.zero, fun _ => Nat.zero_le _, fun i => ?_, fun i => ?_⟩
    · have h1 : ((i : ℤ) + 1 = 1) ↔ i = ⟨0, hn⟩ := by
        rw [Fin.ext_iff]
        simp
      have h2 : occ η ((i : ℤ) + 1) = if η i = true then 1 else 0 := by
        have h3 : 1 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (n : ℤ) := by
          have := i.2
          omega
        have h4 : (⟨((i : ℤ) + 1 - 1).toNat, by omega⟩ : Fin n) = i := Fin.ext (by simp)
        rw [occ, dite_eq_left h3, h4]
        cases η i <;> rfl
      have h5 : inflow n l 0 ((i : ℤ) + 1) = 0 := ArwPaired.AvBasics.inflow_zero _ _ rfl rfl
      unfold final
      rw [h2, h5]
      simp only [start, PairedD1Audit.conf, Pi.add_apply, Pi.single_apply, ← h1,
        Pi.zero_apply]
      push_cast
      split_ifs <;> omega
    · have h5 : inflow n l 0 ((i : ℤ) + 1) = 0 := ArwPaired.AvBasics.inflow_zero _ _ rfl rfl
      simp [start, h5]
  have he : ∀ (i : Fin n) (m : ℕ), toStacks n l i m
      = l ((i : ℤ) + 1) ((0 : ℤ → ℕ) ((i : ℤ) + 1) + m) := fun i m => by simp [toStacks]
  have hrun := fun k => made_fwd hav k (start hn η) (toStacks n l) 0 h0 he
  have hArr : Arr n η l ((j : ℤ) + 1) ↔ 1 ≤ inflow n l (av n η l) ((j : ℤ) + 1) := by
    have : (j : ℤ) + 1 ≠ 1 := by omega
    rw [Arr, ite_eq_right this, zero_add]
  rw [hArr]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨w, hw, -⟩ := hrun k
    exact ((hw.visited j).1 hk).trans
      (ArwPaired.AvBasics.inflow_mono _ _ (hw.le _) (hw.le _))
  · intro ha
    -- the run has stopped after more steps than there are departures in `av`
    set K := ∑ x ∈ Finset.Icc 1 (n : ℤ), av n η l x + 1 with hK
    obtain ⟨w, hw, hsum⟩ := hrun K
    have hstable : ¬ (unstable (fwdBy (leftmost n) K (start hn η) (toStacks n l)).1).Nonempty := by
      intro c
      have h1 := hsum c
      have h2 : ∑ x ∈ Finset.Icc 1 (n : ℤ), w x ≤ ∑ x ∈ Finset.Icc 1 (n : ℤ), av n η l x :=
        Finset.sum_le_sum fun x _ => hw.le x
      simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add] at h1
      omega
    have hStab : Stab n η l w := by
      refine ⟨hw.zero, hw.even, fun x hx1 hx2 => ?_⟩
      set i : Fin n := ⟨(x - 1).toNat, by omega⟩ with hi
      have hix : (i : ℤ) + 1 = x := by
        simp only [hi]
        omega
      have h1 : (fwdBy (leftmost n) K (start hn η) (toStacks n l)).1 i ≤ 1 := by
        by_contra c
        exact hstable ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩⟩
      have h2 := hw.conf i
      rw [hix] at h2
      omega
    have hwav : w = av n η l := le_antisymm hw.le (hmin w hStab)
    exact ⟨K, (hw.visited j).2 (hwav ▸ ha)⟩

end

/-! ### The law of the lists -/

section

open ArwPaired.AvBasics

private lemma coin_half : coin (1 / 2) = PMF.uniformOfFintype Bool := by
  have h : min (ENNReal.ofReal (1 / 2)) 1 = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    exact min_eq_left (ENNReal.inv_le_one.2 one_le_two)
  ext b
  rw [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  cases b
  · change 1 - min (ENNReal.ofReal (1 / 2)) 1 = 2⁻¹
    rw [h, ENNReal.one_sub_inv_two]
  · exact h

/-- The library's lists at the sites `1, ..., n` have the law of the directions. -/
theorem StacksStmt_holds : StacksStmt := by
  intro n
  have h : toStacks n = restr n := rfl
  rw [h]
  refine ⟨ArriveAux.measurable_restr n, ?_⟩
  rw [ArriveAux.map_restr n, stackLaw, Measure.infinitePi_eq_pi]
  unfold coins
  rw [coin_half]

end

/-! ### The arrival probability -/

section

open ArwPaired.AvBasics

open ChainProof

/-- The visited set only grows along the run. -/
private lemma visited_succ {n : ℕ} (σ : Pick n) :
    ∀ (k : ℕ) (s : State n) (e : Stacks n), (fwdBy σ k s e).2 ⊆ (fwdBy σ (k + 1) s e).2 := by
  intro k
  induction k with
  | zero =>
    intro s e
    by_cases h : (unstable s.1).Nonempty
    · simp only [fwdBy, dite_eq_left h]
      exact Finset.subset_union_left
    · simp only [fwdBy, dite_eq_right h]
      exact Finset.Subset.refl _
  | succ k ih =>
    intro s e
    by_cases h : (unstable s.1).Nonempty
    · rw [fwdBy, fwdBy, dite_eq_left h, dite_eq_left h]
      exact ih _ _
    · rw [fwdBy, fwdBy, dite_eq_right h, dite_eq_right h]

/-- The probability of a jump to the site `j + 1` is that of an arrival there. -/
theorem ReachPiece_holds : ReachPiece := by
  intro hRun hArr hStacks hAv n hn η j hj
  have hmeas : MeasurableSet {l : Lists | Arr n η l ((j : ℤ) + 1)} := by
    have e : {l : Lists | Arr n η l ((j : ℤ) + 1)}
        = (fun l => (η, restr n l)) ⁻¹' {p | Arr n p.1 (ext p.2) ((j : ℤ) + 1)} := by
      ext l
      exact ArriveAux.Arr_restr η l _
    rw [e]
    exact (measurable_const.prodMk (ArriveAux.measurable_restr n)) (ArriveAux.meas_Arr _)
  refine ⟨?_, hmeas⟩
  set E : ℕ → Set (Stacks n) :=
    fun k => {e | fwdBy (leftmost n) k (start hn η) e ∈ {s : State n | j ∈ s.2}} with hE
  have hmono : Monotone E :=
    monotone_nat_of_le_succ fun k e he => visited_succ (leftmost n) k (start hn η) e he
  have hEm : ∀ k, MeasurableSet (E k) := fun k => RunStack.measurable_mem _ k _ _
  have h1 : chance (start hn η).1 {s | j ∈ s.2} = (stackLaw n (⋃ k, E k)).toReal := by
    have h2 : ∀ k, (PairedD1Audit.run k ((start hn η).1, ∅)).toOuterMeasure {s | j ∈ s.2}
        = stackLaw n (E k) := fun k => by
      have h3 : (((start hn η).1, ∅) : State n) = start hn η := rfl
      rw [h3, run_eq]
      exact hRun n (leftmost n) k (start hn η) _
    unfold chance
    simp only [h2]
    rw [hmono.measure_iUnion, ENNReal.toReal_iSup fun k => measure_ne_top _ _]
  have hU : MeasurableSet (⋃ k, E k) := .iUnion hEm
  rw [h1, measureReal_def, ← (hStacks n).measure_preimage hU.nullMeasurableSet]
  congr 1
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [(hAv n hn).2.1 η] with l hl
  rw [Set.mem_preimage, Set.mem_iUnion]
  exact hArr n hn η l hl.1 hl.2 j hj

end

/-! ### The observables -/

section

open ArwDensity ChainProof
open scoped Classical

namespace ObsProof

lemma mem_interval (x : ℤ) (m : ℕ) (z : Site 1) :
    z ∈ ArwHyper.seg x m ↔ x ≤ z 0 ∧ z 0 < x + (m : ℤ) := by
  unfold ArwHyper.seg
  rw [Finset.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact Finset.mem_Ico.1 hw
  · intro h
    refine ⟨z 0, Finset.mem_Ico.2 h, funext fun k => ?_⟩
    rw [Subsingleton.elim k 0]
    rfl

/-- The number of particles in an interval. -/
lemma countIn_pat (n a m : ℕ) (x : Fin n → Bool) :
    (ArwHyper.countIn (ArwHyper.seg 1 n) (ArwHyper.seg ((a : ℤ) + 1) m) (pat n x) : ℝ)
      = PairedD1Audit.count a m x := by
  unfold ArwHyper.countIn PairedD1Audit.count
  congr 1
  refine Finset.card_equiv (num n) fun v => ?_
  have hv := val_eq n v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_interval, pat_apply]
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨by omega, by omega, hx⟩
  · rintro ⟨h1, h2, hx⟩
    exact ⟨⟨by omega, by omega⟩, hx⟩

/-- The pattern in a window. -/
lemma window_pat (n a m : ℕ) (h : a + m ≤ n) (x : Fin n → Bool) :
    ArwPaired.window n ((a : ℤ) + 1) m (pat n x) = PairedD1Audit.window a h x := by
  funext i
  have hi := i.2
  have hj : a + i.1 < n := by omega
  have hs : (fun _ => (a : ℤ) + 1 + (i.1 : ℤ) : Site 1)
      = (ArwHyper.segSite n ⟨a + i.1, hj⟩ : Site 1) := by
    funext k
    simp only [ArwHyper.segSite]
    push_cast
    ring
  have hmem : (fun _ => (a : ℤ) + 1 + (i.1 : ℤ) : Site 1) ∈ ArwHyper.seg 1 n := by
    rw [hs]
    exact (ArwHyper.segSite n ⟨a + i.1, hj⟩).2
  unfold ArwPaired.window PairedD1Audit.window
  rw [dite_eq_left hmem]
  have he : (⟨_, hmem⟩ : ArwHyper.seg 1 n) = ArwHyper.segSite n ⟨a + i.1, hj⟩ := Subtype.ext hs
  rw [he, pat_apply]
  simp only [num_segSite]

lemma prob_eq {n : ℕ} (p : (Fin n → Bool) → ℝ) (E : Set (Fin n → Bool)) :
    PairedD1Audit.prob p E = ∑ y, if y ∈ E then p y else 0 := by
  unfold PairedD1Audit.prob
  exact Finset.sum_congr rfl fun y _ => by rw [Set.indicator_apply]

end ObsProof

open ObsProof

theorem ObsStmt_holds : ObsStmt := by
  intro n p
  refine ⟨fun a m _ => ⟨fun c t => ?_, ?_⟩, fun a m h E => ?_⟩
  · rw [prob_eq]
    unfold ArwPaired.tailP
    rw [Finset.sum_filter, ← Equiv.sum_comp (pat n)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [countIn_pat, lift_pat]
    rfl
  · have hmean : ArwPaired.meanP n (lift n p) (ArwHyper.seg ((a : ℤ) + 1) m)
        = PairedD1Audit.mean p (PairedD1Audit.count a m) := by
      unfold ArwPaired.meanP PairedD1Audit.mean
      rw [← Equiv.sum_comp (pat n)]
      exact Finset.sum_congr rfl fun x _ => by rw [countIn_pat, lift_pat]
    unfold ArwPaired.varP PairedD1Audit.var
    rw [hmean, ← Equiv.sum_comp (pat n)]
    exact Finset.sum_congr rfl fun x _ => by rw [countIn_pat, lift_pat]
  · rw [prob_eq]
    unfold ArwPaired.probP
    rw [Finset.sum_filter, ← Equiv.sum_comp (pat n)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [window_pat n a m h, lift_pat]
    rfl

end

/-! ### The pieces put together, and the library -/

lemma chainStmt : ChainStmt :=
  ChainPiece_holds (OrderPiece_holds RunStackStmt_holds LeastActionStmt_holds)

lemma reachStmt : ReachStmt :=
  ReachPiece_holds RunStackStmt_holds ArrivalStmt_holds StacksStmt_holds AvalancheBasics_holds

lemma headline : PileChain ∧ DensTheorem ∧ FullTheorem ∧ PolyTheorem :=
  tails_closed

lemma pileLaw : PileLaw := partA_closed.2.2.2.2.1

open ChainProof

/-- The inverse of `lift`. -/
noncomputable def unlift (n : ℕ) (p : (ArwHyper.seg 1 n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x => p fun v => x (num n v)

lemma lift_unlift (n : ℕ) (p : (ArwHyper.seg 1 n → Bool) → ℝ) : lift n (unlift n p) = p := by
  funext y
  simp only [lift, unlift, segSite_num]

lemma unlift_lift (n : ℕ) (p : (Fin n → Bool) → ℝ) : unlift n (lift n p) = p := by
  funext x
  simp only [lift, unlift, num_segSite]

lemma rho_eq : rho = rhoCS 1 := by
  unfold rho rhoCS
  congr 1
  ext r
  change Fixates r ↔ SFixates 1 r
  unfold Fixates SFixates
  rw [← LawStmt_holds.2 r, LawStmt_holds.1.ae_map_iff]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun ω => (OdoStmt_holds ω).symm)

lemma pile_eq (n : ℕ) (hn : 1 ≤ n)
    (p : (Fin n → Bool) → ℝ) (hp : PairedD1Audit.IsStationary p) (x : Fin n → Bool) :
    (pile n).real {x} = p x := by
  have h := pileLaw n hn (lift n p) ((chainStmt n hn p).1 hp) {x}
  unfold pile
  rw [← h, Finset.sum_filter, Finset.sum_eq_single (fun v => x (num n v))]
  · have e : (fun i => x (num n (ArwHyper.segSite n i))) = x := by
      funext i
      rw [num_segSite]
    rw [ite_eq_left (by rw [e]; exact Set.mem_singleton x)]
    simp only [lift, num_segSite]
  · intro y _ hne
    refine ite_eq_right fun hy => hne ?_
    rw [Set.mem_singleton_iff] at hy
    funext v
    rw [← hy]
    change y v = y (ArwHyper.segSite n (num n v))
    rw [segSite_num]
  · exact fun hx => absurd (Finset.mem_univ _) hx

/-- `reach` from the site `1` is the arrival probability of the library. -/
lemma reach_eq (n : ℕ) (hn : 1 ≤ n) (j : Fin n)
    (hj : 1 ≤ (j : ℕ)) (p : (Fin n → Bool) → ℝ) (hp : PairedD1Audit.IsStationary p) :
    reach p ⟨0, hn⟩ j = arrive n ((j : ℕ) + 1) := by
  have h1 : IsProbabilityMeasure (pile n) := (AvalancheBasics_holds n hn).1
  have h2 : IsProbabilityMeasure fair := by
    unfold fair
    infer_instance
  have e : {a : (Fin n → Bool) × Lists | Arr n a.1 a.2 (((j : ℕ) + 1 : ℕ) : ℤ)}
      = ⋃ x, ({x} : Set (Fin n → Bool)) ×ˢ {l | Arr n x l ((j : ℤ) + 1)} := by
    ext ⟨x, l⟩
    simp
  rw [ArriveFresh_holds n ((j : ℕ) + 1) (by omega) (by have := j.isLt; omega)]
  unfold reach q
  rw [e, measureReal_iUnion_fintype]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [measureReal_prod_prod, pile_eq n hn p hp x,
      ← (reachStmt n hn x j hj).1]
    rfl
  · intro x x' hxx
    exact Set.disjoint_left.2 fun a ha ha' => hxx (ha.1.symm.trans ha'.1)
  · exact fun x => (measurableSet_singleton x).prod (reachStmt n hn x j hj).2

/-! ### The seven theorems -/

/-- On every interval the driven chain has exactly one stationary law. -/
theorem exists_unique_stationary :
    ∀ n : ℕ, 1 ≤ n → ∃! p : (Fin n → Bool) → ℝ, IsStationary p := by
  have h : PileChain := headline.1
  intro n hn
  obtain ⟨p', hp', hu⟩ := h n hn
  refine ⟨unlift n p', (chainStmt n hn _).2 (by rw [lift_unlift]; exact hp'), fun r hr => ?_⟩
  rw [← hu _ ((chainStmt n hn r).1 hr), unlift_lift]

/-- The number of particles on the whole interval is within `t * n ^ β` of `rho * n`, up to an
exponentially small probability in `t`, for some `β < 1 / 2`. -/
theorem full_interval :
    ∃ β c C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ p : (Fin n → Bool) → ℝ, IsStationary p → ∀ t : ℝ, 1 ≤ t →
        prob p {y | t * (n : ℝ) ^ β < |count 0 n y - rho * n|} ≤ C * Real.exp (-(c * t)) := by
  have h : FullTheorem := headline.2.2.1
  obtain ⟨β, c, C, h1, h2, h3, h4, h⟩ := h
  refine ⟨β, c, C, h1, h2, h3, h4, fun n hn p hp t ht => ?_⟩
  rw [rho_eq, ((ObsStmt_holds n p).1 0 n (by omega)).1]
  simpa using h n hn (lift n p) ((chainStmt n hn p).1 hp) t ht

/-- The density of particles is close to `rho`, up to a probability exponentially small in `n`. -/
theorem density :
    ∀ δ : ℝ, 0 < δ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ p : (Fin n → Bool) → ℝ, IsStationary p →
        prob p {y | δ < |count 0 n y / n - rho|} ≤ C * Real.exp (-(c * n)) := by
  have h : DensTheorem := headline.2.1
  intro δ hδ
  obtain ⟨c, C, hc, hC, h'⟩ := h δ hδ
  refine ⟨c, C, hc, hC, fun n hn p hp => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : {y : Fin n → Bool | δ < |count 0 n y / n - rho|}
      = {y | δ * n < |count 0 n y - rho * n|} := by
    ext y
    change δ < |count 0 n y / n - rho| ↔ δ * n < |count 0 n y - rho * n|
    rw [div_sub' hn'.ne', abs_div, abs_of_pos hn', lt_div_iff₀ hn', mul_comm (n : ℝ)]
  rw [e, rho_eq, ((ObsStmt_holds n p).1 0 n (by omega)).1]
  simpa using h' n hn (lift n p) ((chainStmt n hn p).1 hp)

/-- The same fluctuation bound for an interval of length `m` whose distance from the nearer
endpoint is at most `m ^ K`. -/
theorem near_endpoint :
    ∀ K : ℝ, ∃ β c C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
      ∀ n m a : ℕ, 1 ≤ m → a + m ≤ n → ((min a (n - (a + m)) : ℕ) : ℝ) ≤ (m : ℝ) ^ K →
        ∀ p : (Fin n → Bool) → ℝ, IsStationary p → ∀ t : ℝ, 1 ≤ t →
          prob p {y | t * (m : ℝ) ^ β < |count a m y - rho * m|} ≤ C * Real.exp (-(c * t)) := by
  have h : PolyTheorem := headline.2.2.2
  intro K
  obtain ⟨β, c, C, h1, h2, h3, h4, h'⟩ := h K
  refine ⟨β, c, C, h1, h2, h3, h4, fun n m a hm ham hK p hp t ht => ?_⟩
  have hn : 1 ≤ n := by omega
  rw [rho_eq, ((ObsStmt_holds n p).1 a m ham).1]
  refine h' n m ((a : ℤ) + 1) hm (by omega) (by omega) ?_ (lift n p) ((chainStmt n hn p).1 hp) t ht
  have e : (((a : ℤ) + 1 : ℤ) : ℝ) - 1 = (a : ℝ) := by
    push_cast
    ring
  have e' : (n : ℝ) + 1 - ((((a : ℤ) + 1 : ℤ) : ℝ) + m) = ((n - (a + m) : ℕ) : ℝ) := by
    rw [Nat.cast_sub ham]
    push_cast
    ring
  rw [e, e', ← Nat.cast_min]
  exact hK

/-- A particle added at the site `1` reaches the site `j + 1` with probability at most a constant
times a negative power of `j + 1`, uniformly in the length of the interval. -/
theorem avalanche_reach :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧
      ∀ (n : ℕ) (j : Fin n), 1 ≤ (j : ℕ) → ∀ p : (Fin n → Bool) → ℝ, IsStationary p →
        reach p ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j ≤ C * ((j : ℝ) + 1) ^ (-γ) := by
  have h : ThQ := thQ_closed
  obtain ⟨γ, hγ, C, hC, h⟩ := h
  refine ⟨γ, C, hγ, hC, fun n j hj p hp => ?_⟩
  have hn : 1 ≤ n := Nat.zero_lt_of_lt j.isLt
  rw [reach_eq n hn j hj p hp]
  simpa using h n ((j : ℕ) + 1) (by omega) (by have := j.isLt; omega)

/-- The probability of an event on an interval of length `m` inside a longer one is controlled by
its probability for the interval of length `m` alone. -/
theorem window_le :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ (n m a : ℕ), 1 ≤ m → ∀ h : a + m ≤ n,
        ∀ (p : (Fin n → Bool) → ℝ) (q : (Fin m → Bool) → ℝ), IsStationary p → IsStationary q →
          ∀ E : Set (Fin m → Bool), prob p {y | window a h y ∈ E} ≤ C * m * prob q E ^ α := by
  have h : UnifTheorem := unif_closed.1
  obtain ⟨α, C, hα, hC, h⟩ := h
  refine ⟨α, C, hα, hC, fun n m a hm ham p r hp hr E => ?_⟩
  have hn : 1 ≤ n := by omega
  have h0 : 0 + m ≤ m := by omega
  have e : {y : Fin m → Bool | window 0 h0 y ∈ E} = E := by
    ext y
    have : window 0 h0 y = y := by
      funext i
      exact congrArg y (Fin.ext (Nat.zero_add _))
    change window 0 h0 y ∈ E ↔ y ∈ E
    rw [this]
  have e2 := (ObsStmt_holds m r).2 0 m h0 E
  rw [e] at e2
  rw [(ObsStmt_holds n p).2 a m ham E, e2]
  simpa using h n m ((a : ℤ) + 1) hm (by omega) (by omega) (lift n p) (lift m r)
    ((chainStmt n hn p).1 hp) ((chainStmt m hm r).1 hr) E

/-- Every interval of length `m`, wherever it lies, has fluctuations of order at most `m ^ β` with
exponential tails, and variance at most of order `m ^ (2 * β)`, for some `β < 1 / 2`. -/
theorem every_interval :
    ∃ β c C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
      ∀ n m a : ℕ, 1 ≤ m → a + m ≤ n → ∀ p : (Fin n → Bool) → ℝ, IsStationary p →
        (∀ t : ℝ, 1 ≤ t →
          prob p {y | t * (m : ℝ) ^ β < |count a m y - rho * m|} ≤ C * Real.exp (-(c * t))) ∧
        var p (count a m) ≤ C * (m : ℝ) ^ (2 * β) := by
  have h : EveryInterval := unif_closed.2
  obtain ⟨β, c, C, h1, h2, h3, h4, h⟩ := h
  refine ⟨β, c, C, h1, h2, h3, h4, fun n m a hm ham p hp => ?_⟩
  have hn : 1 ≤ n := by omega
  have h' := h n m ((a : ℤ) + 1) hm (by omega) (by omega) (lift n p) ((chainStmt n hn p).1 hp)
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [rho_eq, ((ObsStmt_holds n p).1 a m ham).1]
    exact h'.1 t ht
  · rw [((ObsStmt_holds n p).1 a m ham).2]
    exact h'.2

end PairedD1Audit
