import ArwDensity.LossPieces
import ArwDensity.Miss

/-
The steps towards `MissAbove`. Every step is a `Prop`, proved in the file of its name. The last
theorem of this file, `missAbove_of_parts`, shows that `MissAbove` follows from the steps and
`LossOfFixates`.

Each step has a comment with the idea of the proof and the extreme cases, and then the type. The
steps are: (1) an active site may be used first; (2) the number of
instructions used has the law given by `reachX`; (3) some odometer is infinite with probability
zero or one; (4) an infinite odometer passes to the neighbours; (5) `missBox` tends to zero.

Extreme cases of the composition. `rhoC d lam < r` makes `r` positive. `LossOfFixates` gives
that every fixating mean is at most `1`, so the fixating set is bounded; without that, the
supremum of an unbounded set would be `0` and nothing would follow from `rhoC < r`. It contains
`0`, so it is not empty. `d = 1` needs nothing special. `n = 0` is the box with one site. `d = 0`
is excluded by `1 ≤ d`.

Library files are those of `Activated-Random-Walk-Monotonicity` at 3e9e292e1ab8.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal ENNReal

namespace ArwDensity

/-! ### Instructions on a finite network -/

instance instMeasurableSpaceMove (V : Type) : MeasurableSpace (Move V) := ⊤

/-- The unused instructions of every site. -/
abbrev MStacks (V : Type) := V → ℕ → Move V

/-- Sleep, jump to the sink, or jump to a site. -/
noncomputable def moveLaw {V : Type} [Fintype V] (N : Data V) (i : V) : Measure (Move V) :=
  ENNReal.ofReal (sleepProb N i) • Measure.dirac (none : Move V)
    + ENNReal.ofReal ((1 - sleepProb N i) * (1 - ∑ j, N.P i j))
        • Measure.dirac (some none : Move V)
    + ∑ j, ENNReal.ofReal ((1 - sleepProb N i) * N.P i j) • Measure.dirac (some (some j) : Move V)

/-- Independent instructions. -/
noncomputable def moveMeasure {V : Type} [Fintype V] (N : Data V) : Measure (MStacks V) :=
  Measure.infinitePi fun i : V => Measure.infinitePi fun _ : ℕ => moveLaw N i

/-- Discard the next instruction of `z`. -/
def shiftAt {V : Type} [DecidableEq V] (z : V) (s : MStacks V) : MStacks V :=
  Function.update s z fun k => s z (k + 1)

/-- Use the sites of `l` in order, starting from `η`; the second component counts the uses. -/
def mrun {V : Type} [DecidableEq V] (s : MStacks V) (η : Conf V) (l : List V) :
    Conf V × (V → ℕ) :=
  l.foldl (fun t i => (move i (s i (t.2 i)) t.1, Function.update t.2 i (t.2 i + 1)))
    (η, fun _ => 0)

/-- Every site of `l` has an active particle when its turn comes. -/
def MLegal {V : Type} [DecidableEq V] (s : MStacks V) (η : Conf V) (l : List V) : Prop :=
  ∀ (k : ℕ) (h : k < l.length), 0 < actives ((mrun s η (l.take k)).1 l[k])

/-- Number of instructions used at `x` when the network is stabilized from `η`. -/
noncomputable def modo {V : Type} [DecidableEq V] (s : MStacks V) (η : Conf V) (x : V) : ℕ∞ :=
  ⨆ (l : List V) (_ : MLegal s η l), (l.count x : ℕ∞)

/-- An instruction of `ℤ^d` at `v`, read on the set `V`: a jump out of `V` goes to the sink. -/
def moveOf {d : ℕ} (V : Finset (Site d)) (v : V) : Instr d → Move V
  | none => none
  | some p => if h : nbr (v : Site d) p ∈ V then some (some ⟨nbr (v : Site d) p, h⟩) else some none

/-- The instructions of the sites of `V`. -/
def boxMoves {d : ℕ} (V : Finset (Site d)) (ω : Stacks d) : MStacks V :=
  fun v k => moveOf V v (ω.2 v k)

/-- Translate the numbers of particles and the instructions. -/
def shiftStacks {d : ℕ} (z : Site d) (ω : Stacks d) : Stacks d :=
  (fun y => ω.1 (y + z), fun y => ω.2 (y + z))

/-! ### Step 1: an active site may be used first -/

/--
Step `OdoExchange`. Deterministic.
`≥`: a legal list from the new state, with `z` put in front, is legal from `η`.
`≤`: let `l` be legal from `η`. If `z ∈ l`, move its first occurrence to the front: uses at
other sites never take the activity of `z` away, and two uses at distinct active sites commute.
If `z ∉ l`, then `z :: l` is legal.
Library: `move_comm`, `move_eq`, `actives_arrive_pos`, `move_apply_of_ne`.
Extreme cases: `η` stable: the hypothesis is empty. One site, one active particle, and `s z 0`
removes it: the legal lists are `[]` and `[z]`, so both sides are `1` for `x = z`. An instruction
of `s` may be a jump from `z` to itself; if all are, both sides are infinite, so the proof may not
assume that legal lists are short (`move_comm` only asks for two distinct sites).
-/
def OdoExchange : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s : MStacks V) (η : Conf V) (z x : V),
    0 < actives (η z) →
      modo s η x = modo (shiftAt z s) (move z (s z 0) η) x + (if x = z then 1 else 0)

/-! ### Step 2: the law of the number of instructions used -/

/--
Step `OdoMeas`. A countable supremum; `MLegal s η l` depends on finitely many
coordinates of `s`.
-/
def OdoMeas : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V) (η : Conf V),
    Measurable fun s : MStacks V => modo s η x

/--
Step `MoveLawSpec`. The law of one instruction is a probability, and `topple` is
the mean over it.
Library: `topple`, `sleepProb_pos`, `sleepProb_lt_one`, `sink_nonneg`; `Fintype.sum_option`.
Extreme case: `P = 0`: sleep or sink.
-/
def MoveLawSpec : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (N : Data V), Admissible N → ∀ i : V,
    IsProbabilityMeasure (moveLaw N i) ∧
      ∀ (f : Conf V → ℝ) (η : Conf V),
        topple N i f η = ∑ m : Move V, (moveLaw N i).real {m} * f (move i m η)

/--
Step `FirstStep`. The next instruction of `z` is independent of what remains, and
what remains has the same law.
Library: `Measure.eq_infinitePi`, `Measure.infinitePi_pi`, `Measure.infinitePi_map_eval` (Mathlib); or `iIndepFun` for the coordinates.
Extreme case: `F` constant: both sides are the measure of that set.
-/
def FirstStep : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (z : V) (F : Move V → Set (MStacks V)), (∀ m, MeasurableSet (F m)) →
      (moveMeasure N).real {s | shiftAt z s ∈ F (s z 0)} =
        ∑ m : Move V, (moveLaw N z).real {m} * (moveMeasure N).real (F m)

/-- At least `K` instructions are used at `x` with probability `reachX`. -/
def ReachStack : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (x : V) (K : ℕ) (η : Conf V),
      (moveMeasure N).real {s | (K : ℕ∞) ≤ modo s η x} = reachX N x (Finset.univ.erase x) K η

/--
Step `ReachStep`. Induction on `K`; `K = 0` is the total mass. For `K + 1` the left
side, as a function of `η`, is harmonic on all sites but `x` (`OdoExchange` at `z ≠ x`, then
`FirstStep` and `MoveLawSpec`). On a state stable there, it is `0` if `x` is not active (no legal
list but `[]`) and `topple x` of the case `K` if `x` is active (`OdoExchange` at `x`). Conclude
with `eq_stab_of_harmonic`; `reachX` is in the library.
Extreme case: one site, `P = 0`, one active particle: `1` for `K = 1` and `0` for `K = 2`, on
both sides.
-/
def ReachStep : Prop := OdoExchange → OdoMeas → MoveLawSpec → FirstStep → ReachStack

/-! ### The box inside `ℤ^d` -/

/--
Step `BoxOdo`. Deterministic. Legal lists of `ℤ^d` inside `V` are the legal lists
of the finite set, and the two runs agree on the sites of `V`.
Library: `nbr`; `useInstr`, `runList`, `Legal` of `Defs.lean`; `jump`, `leave`,
`attempt` (Statements.lean).
Extreme case: `V` empty: there is no `x`.
-/
def BoxOdo : Prop :=
  ∀ (d : ℕ) (V : Finset (Site d)) (ω : Stacks d) (x : V),
    odoV d V ω x = modo (boxMoves V ω) (fun v : V => some (ω.1 v)) x

/--
Step `BoxPush`. The numbers and the instructions on `V` are the Poisson input and
the instructions of the finite network `grid`: `instrLaw` pushed by `moveOf` is `moveLaw`.
Library: `Measure.infinitePi_map_pi`, `Measure.infinitePi_map_restrict`,
`Measure.infinitePi_eq_pi` (Mathlib); `gridAdmissible`, `exists_nbr_of_adj`.
Extreme case: at a boundary site the mass of the sink is the number of neighbours outside `V`
times `1 / (2 d (1 + lam))`.
-/
def BoxPush : Prop :=
  ∀ (d : ℕ) (lam : ℝ) (r : ℝ≥0), 1 ≤ d → 0 < lam → ∀ V : Finset (Site d),
    Measurable (fun ω : Stacks d => ((fun v : V => ω.1 v), boxMoves V ω)) ∧
      (stackMeasure d lam r).map (fun ω => ((fun v : V => ω.1 v), boxMoves V ω)) =
        (input r).prod (moveMeasure (grid d lam V))

/--
Step `StackProb`. `instrLaw` has mass one for `1 ≤ d` and `0 < lam`.
-/
def StackProb : Prop :=
  ∀ (d : ℕ) (lam : ℝ) (r : ℝ≥0), 1 ≤ d → 0 < lam →
    IsProbabilityMeasure (stackMeasure d lam r)

/--
Step `MissReach`. No instructions on `ℤ^d` are needed. Stabilizing the other sites,
the origin is never a sleeper, so it has no particle exactly when it is not active.
Library: `stab_congr_on`, `stab_add`, `stab_const`;
`move_apply_of_ne`; the proof of `stab_missInd_le`.
Extreme cases: `r = 0`: `missBox = 1`, `reachProb = 0`. `n = 0`: no other site.
-/
def MissReach : Prop :=
  ∀ (d : ℕ) (lam : ℝ) (r : ℝ≥0) (n : ℕ), 1 ≤ d → 0 < lam →
    missBox d lam r n + reachProb d lam r n 1 = 1

/-! ### Step 3: zero or one -/

/--
Step `OdoVMeas`. As `OdoMeas`; it may also be read off `BoxOdo` and `OdoMeas`.
-/
def OdoVMeas : Prop :=
  ∀ (d : ℕ) (V : Finset (Site d)) (x : Site d), Measurable fun ω : Stacks d => odoV d V ω x

/--
Step `OdoShift`. Deterministic: translating a legal list translates the run.
Extreme case: `z = 0`.
-/
def OdoShift : Prop :=
  ∀ (d : ℕ) (z : Site d) (ω : Stacks d) (x : Site d),
    odometer d (shiftStacks z ω) x = odometer d ω (x + z)

/--
Step `ZeroOne`. Write the pair of fields as one i.i.d. field of pairs, then use
`measure_zero_or_one_of_translationInvariant` of the library Lattice-Probability.
Extreme case: `d = 0` is excluded and must be: there is no translation, and the event that the
origin has no particle has probability `exp (-r)`.
-/
def ZeroOne : Prop :=
  ∀ (d : ℕ) (lam : ℝ) (r : ℝ≥0), 1 ≤ d → 0 < lam → ∀ A : Set (Stacks d), MeasurableSet A →
    (∀ z : Site d, shiftStacks z ⁻¹' A = A) →
      stackMeasure d lam r A = 0 ∨ stackMeasure d lam r A = 1

/-! ### Step 4: from a site to its neighbours -/

/--
Step `JumpsOften`. Almost surely every site has infinitely many jumps to each
neighbour in its stack.
Library: `ProbabilityTheory.measure_limsup_eq_one`
with `iIndepFun_infinitePi`, or `(1 - c) ^ m → 0` with `Measure.infinitePi_pi`;
`ae_all_iff` for the countably many `x`, `p`.
Extreme case: `M = 0`: take `k = 0`.
-/
def JumpsOften : Prop :=
  ∀ (d : ℕ) (lam : ℝ) (r : ℝ≥0), 1 ≤ d → 0 < lam →
    ∀ᵐ ω ∂stackMeasure d lam r, ∀ (x : Site d) (p : Fin d × Bool) (M : ℕ),
      ∃ k, M ≤ jumpsTo d ω x (nbr x p) k

/--
Step `Conservation`. Deterministic, induction on `l` from the end: a use at `x`
which jumps to `y` adds a particle to `y`, a use at `y` removes at most one.
Library: `count_arrive'`, `count_sleepTry`.
Extreme case: `l = []`: both sides are `ω.1 y`.
-/
def Conservation : Prop :=
  ∀ (d : ℕ) (V : Finset (Site d)) (ω : Stacks d) (l : List (Site d)), Legal d V ω l →
    ∀ x y : Site d, x ≠ y →
      ω.1 y + jumpsTo d ω x y (l.count x) ≤ count ((runList d ω l).1 y) + l.count y

/-- An infinite odometer passes to the neighbours. -/
def Propagation : Prop :=
  ∀ (d : ℕ) (ω : Stacks d) (x : Site d) (p : Fin d × Bool),
    (∀ M : ℕ, ∃ k, M ≤ jumpsTo d ω x (nbr x p) k) →
      odometer d ω x = ⊤ → odometer d ω (nbr x p) = ⊤

/--
Step `PropagateStep`. Let `y = nbr x p` and `M` be given. Take a legal list with so
many uses of `x` that at least `M + 1` of them jump to `y`. It is legal in `insert y V`. Then use
`y` as long as it is active. If this stops, at most one particle is left at `y`, so by
`Conservation` it was used at least `M` times; if not, it is used arbitrarily often.
Extreme case: `d = 1`: `y` has two neighbours, one of them `x`.
-/
def PropagateStep : Prop := Conservation → Propagation

/--
Step `NbrGen`. `ℤ^d` is connected: a nonempty set closed under neighbours is
everything.
Extreme case: `d = 0`: one point.
-/
def NbrGen : Prop :=
  ∀ (d : ℕ) (S : Set (Site d)), S.Nonempty → (∀ x ∈ S, ∀ p : Fin d × Bool, nbr x p ∈ S) →
    S = Set.univ

/-! ### The composition (step 5) -/

theorem missAbove_of_parts (hL : LossOfFixates) (hEx : OdoExchange) (hOM : OdoMeas)
    (hML : MoveLawSpec) (hFS : FirstStep) (hRS : ReachStep) (hBO : BoxOdo) (hBP : BoxPush)
    (hSP : StackProb) (hMR : MissReach) (hVM : OdoVMeas) (hSh : OdoShift) (hZO : ZeroOne)
    (hJ : JumpsOften) (hC : Conservation) (hPS : PropagateStep) (hG : NbrGen) :
    ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → MissAbove d lam := by
  intro d lam hd hlam r hr
  have hR : ReachStack := hRS hEx hOM hML hFS
  have hPr : Propagation := hPS hC
  have hbdd : BddAbove {r | Fixates d lam r} := ⟨1, fun r' hr' => (hL d lam hd hlam r' hr').1⟩
  have hnot : ¬ Fixates d lam r := fun h => absurd (le_csSup hbdd h) (not_le.mpr hr)
  obtain ⟨ε, hε, hbad⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ K, ∃ n, ε ≤ reachProb d lam r n K := by
    unfold Fixates at hnot
    push Not at hnot
    exact hnot
  have := hSP d lam r hd hlam
  have bridge : ∀ n K : ℕ, reachProb d lam r n K =
      (stackMeasure d lam r).real {ω | (K : ℕ∞) ≤ odoV d (box d n) ω 0} := by
    intro n K
    have hN : Admissible (grid d lam (box d n)) := gridAdmissible d hd lam hlam _
    have : ∀ i, IsProbabilityMeasure (moveLaw (grid d lam (box d n)) i) :=
      fun i => (hML _ _ hN i).1
    have : IsProbabilityMeasure (moveMeasure (grid d lam (box d n))) := by
      unfold moveMeasure
      infer_instance
    have : IsProbabilityMeasure (input (V := box d n) r) := by
      unfold input
      infer_instance
    set S : Set ((box d n → ℕ) × MStacks (box d n)) :=
      {p | (K : ℕ∞) ≤ modo p.2 (fun v => some (p.1 v)) (origin d n)} with hSdef
    have hS : MeasurableSet S := by
      have hf : Measurable fun p : (box d n → ℕ) × MStacks (box d n) =>
          modo p.2 (fun v => some (p.1 v)) (origin d n) :=
        measurable_from_prod_countable_right fun h => hOM _ (origin d n) fun v => some (h v)
      exact hf (MeasurableSet.of_discrete (s := Set.Ici (K : ℕ∞)))
    obtain ⟨hg, hmap⟩ := hBP d lam r hd hlam (box d n)
    calc reachProb d lam r n K
        = ∫ h, (moveMeasure (grid d lam (box d n))).real (Prod.mk h ⁻¹' S) ∂input r :=
          integral_congr_ae (ae_of_all _ fun h => (hR _ _ hN (origin d n) K _).symm)
      _ = ((input r).prod (moveMeasure (grid d lam (box d n)))).real S := by
          rw [measureReal_def, Measure.prod_apply hS, ← integral_toReal
            (measurable_measure_prodMk_left hS).aemeasurable
            (ae_of_all _ fun h => measure_lt_top _ _)]
          rfl
      _ = (stackMeasure d lam r).real {ω | (K : ℕ∞) ≤ odoV d (box d n) ω 0} := by
          rw [← hmap, map_measureReal_apply hg hS]
          congr 1
          ext ω
          have e := hBO d (box d n) ω (origin d n)
          change (K : ℕ∞) ≤ modo (boxMoves (box d n) ω) (fun v => some (ω.1 v)) (origin d n) ↔
            (K : ℕ∞) ≤ odoV d (box d n) ω (origin d n : Site d)
          rw [e]
  have hodo : ∀ x : Site d, Measurable fun ω : Stacks d => odometer d ω x := by
    intro x
    have hle : ∀ a : ℕ∞, MeasurableSet {ω : Stacks d | odometer d ω x ≤ a} := by
      intro a
      simp only [odometer, iSup_le_iff, Set.ofPred_forall]
      exact MeasurableSet.iInter fun V => hVM d V x (MeasurableSet.of_discrete (s := Set.Iic a))
    refine measurable_to_countable' fun c => ?_
    have e : (fun ω : Stacks d => odometer d ω x) ⁻¹' {c} =
        {ω | odometer d ω x ≤ c} \ ⋃ (b : ℕ∞) (_ : b < c), {ω | odometer d ω x ≤ b} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
        Set.mem_iUnion, not_exists, not_le]
      exact ⟨fun h => ⟨h.le, fun b hb => h ▸ hb⟩,
        fun h => le_antisymm h.1 (not_lt.1 fun hc => lt_irrefl _ (h.2 _ hc))⟩
    rw [e]
    exact (hle c).diff (MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ => hle b)
  set μ := stackMeasure d lam r with hμ
  set E : ℕ → Set (Stacks d) := fun K => {ω | (K : ℕ∞) ≤ odometer d ω 0} with hE
  have hEm : ∀ K, MeasurableSet (E K) := fun K =>
    hodo 0 (MeasurableSet.of_discrete (s := Set.Ici (K : ℕ∞)))
  have hEge : ∀ K, ε ≤ μ.real (E K) := by
    intro K
    obtain ⟨n, hn⟩ := hbad K
    rw [bridge n K] at hn
    exact hn.trans (measureReal_mono fun ω h =>
      le_trans h (le_iSup (fun V => odoV d V ω 0) (box d n)))
  have hInter : ⋂ K, E K = {ω | odometer d ω 0 = ⊤} := by
    ext ω
    simp only [hE, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => ENat.eq_top_iff_forall_ge.2 h, fun h K => h ▸ le_top⟩
  have htop : ε ≤ μ.real {ω | odometer d ω 0 = ⊤} := by
    rw [← hInter]
    have hanti : Antitone E := fun a b hab ω (h : (b : ℕ∞) ≤ odometer d ω 0) =>
      show (a : ℕ∞) ≤ odometer d ω 0 from le_trans (by exact_mod_cast hab) h
    have ht := tendsto_measure_iInter_atTop (μ := μ)
      (fun K => (hEm K).nullMeasurableSet) hanti
      ⟨0, measure_ne_top μ _⟩
    exact ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht) hEge
  set A : Set (Stacks d) := {ω | ∃ x, odometer d ω x = ⊤} with hA
  have hAm : MeasurableSet A := by
    rw [hA, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun x => hodo x (measurableSet_singleton ⊤)
  have hAinv : ∀ z : Site d, shiftStacks z ⁻¹' A = A := by
    intro z
    ext ω
    simp only [hA, Set.mem_preimage, Set.mem_ofPred_eq, hSh d z ω]
    exact ⟨fun ⟨x, h⟩ => ⟨x + z, h⟩, fun ⟨x, h⟩ => ⟨x - z, by rwa [sub_add_cancel]⟩⟩
  have hA1 : μ A = 1 := by
    rcases hZO d lam r hd hlam A hAm hAinv with h | h
    · have : ε ≤ μ.real A := htop.trans (measureReal_mono fun ω h => ⟨0, h⟩)
      rw [← hμ] at h
      rw [measureReal_def, h] at this
      simp only [ENNReal.toReal_zero] at this
      linarith
    · exact h
  have hae : ∀ᵐ ω ∂μ, odometer d ω 0 = ⊤ := by
    have hmem : ∀ᵐ ω ∂μ, ω ∈ A := (mem_ae_iff_prob_eq_one hAm).2 hA1
    filter_upwards [hmem, hJ d lam r hd hlam] with ω hω hj
    have huniv : {y : Site d | odometer d ω y = ⊤} = Set.univ :=
      hG d _ hω fun y hy p => hPr d ω y p (hj y p) hy
    have h0 : (0 : Site d) ∈ {y : Site d | odometer d ω y = ⊤} := huniv ▸ Set.mem_univ _
    exact h0
  set F : ℕ → Set (Stacks d) := fun n => {ω | ((1 : ℕ) : ℕ∞) ≤ odoV d (box d n) ω 0} with hF
  have hgrow : ∀ (V W : Finset (Site d)), V ⊆ W → ∀ ω x, odoV d V ω x ≤ odoV d W ω x := by
    intro V W hVW ω x
    refine iSup₂_le fun l hl => ?_
    exact le_iSup₂_of_le (f := fun l (_ : Legal d W ω l) => (l.count x : ℕ∞)) l
      (fun k hk => ⟨hVW (hl k hk).1, (hl k hk).2⟩) le_rfl
  have hmono : Monotone F := by
    intro a b hab ω h
    refine le_trans h (hgrow _ _ ?_ ω 0)
    exact Fintype.piFinset_subset _ _ fun _ => Finset.Icc_subset_Icc (by omega) (by omega)
  have hsub : {ω | odometer d ω 0 = ⊤} ⊆ ⋃ n, F n := by
    intro ω (h : odometer d ω 0 = ⊤)
    have h0 : (0 : ℕ∞) < ⨆ V : Finset (Site d), odoV d V ω 0 := by
      change (0 : ℕ∞) < odometer d ω 0
      rw [h]
      exact ENat.top_pos
    obtain ⟨V, hV⟩ := lt_iSup_iff.1 h0
    obtain ⟨n, hn⟩ := exists_subset_box V
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    change ((1 : ℕ) : ℕ∞) ≤ odoV d (box d n) ω 0
    rw [Nat.cast_one]
    exact (Order.one_le_iff_pos.2 hV).trans (hgrow _ _ hn ω 0)
  have hU : μ (⋃ n, F n) = 1 := by
    refine le_antisymm prob_le_one ?_
    have h1 : μ {ω | odometer d ω 0 = ⊤} = 1 :=
      (mem_ae_iff_prob_eq_one (hodo 0 (measurableSet_singleton ⊤))).1 hae
    exact h1 ▸ measure_mono hsub
  have hlim : Tendsto (fun n => μ.real (F n)) atTop (𝓝 1) := by
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hU] at ht
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  have hmiss : (fun k => missBox d lam r k) = fun k => 1 - μ.real (F k) := by
    funext k
    have h1 := hMR d lam r k hd hlam
    rw [bridge k 1] at h1
    change missBox d lam r k + μ.real (F k) = 1 at h1
    linarith
  rw [hmiss]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim

end ArwDensity
