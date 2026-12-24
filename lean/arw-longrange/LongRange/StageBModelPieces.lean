/-
The statements on the model which the expansion adds: the law of the gap representation and the
number of jumps it gives (line 93 of the text), measurability and the passage from an infinite number
of jumps to an infinite range (line 93), and the model on the torus with its comparison with the
lattice (lines 95 and 305). A statement of the form `A → B` is the step which proves `B` from the
earlier statement `A`.
-/
import LongRange.StageBModel
import LongRange.ModelPieces

open MeasureTheory Filter ArwMonotonicity ArwDensity
open scoped ENNReal Topology

namespace ArwLongrange

/-! ## The gap representation -/

/-- A stack of independent instructions has infinitely many jumps, and the directions of its jumps,
the bits "the next instruction is a sleep" and the retention marks read by the jumps are three
independent i.i.d. sequences with laws `P`, Bernoulli(`s`) and Bernoulli(`p`); the same for
independent stacks at countably many sites. It holds for every step law `P`, hence on the lattice
and on the torus.

Route: the probability of a cylinder set of the first `n` triples, by induction on `n` with the
Markov property of an i.i.d. sequence at the position of the first jump. -/
def GapLawPiece : Prop :=
  ∀ (G : Type) [Zero G] [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace (Option G)] [MeasurableSingletonClass (Option G)]
    (P : Measure G) [IsProbabilityMeasure P] (lam p : ℝ), 0 < lam → p ∈ Set.Icc (0 : ℝ) 1 →
    let one : Measure ((ℕ → Option G) × (ℕ → Bool)) :=
      (Measure.infinitePi fun _ : ℕ => sleepLaw P lam).prod
        (Measure.infinitePi fun _ : ℕ => coin p)
    let read : (ℕ → Option G) × (ℕ → Bool) → (ℕ → G) × (ℕ → Bool) × (ℕ → Bool) :=
      fun q => (gapDir q.1, gapBit q.1, gapKeep q.1 q.2)
    let target : Measure ((ℕ → G) × (ℕ → Bool) × (ℕ → Bool)) :=
      (Measure.infinitePi fun _ : ℕ => P).prod
        ((Measure.infinitePi fun _ : ℕ => coin (sOf lam)).prod
          (Measure.infinitePi fun _ : ℕ => coin p))
    (∀ᵐ q ∂one, {j : ℕ | q.1 j ≠ none}.Infinite) ∧ one.map read = target ∧
      ∀ (V : Type) [Countable V],
        (Measure.infinitePi fun _ : V => one).map (fun F v => read (F v))
          = Measure.infinitePi fun _ : V => target

/-- The number of jumps of a site after a legal list which leaves it stable, in terms of the number
of arrivals; at a site which holds a particle (weak stabilization) the last bit is replaced by `1`.
The count is nondecreasing in the number of arrivals and in the stored bit. Retention and killing
are choices of the moves `s` and of the list.

Route: the balance of `RunPiece`; the site ends with no active particle, or with one if it holds,
so it has made one jump for each particle but possibly the last, and the last particle meets the
instruction after the jumps before it. -/
def GapCountPiece : Prop :=
  RunPiece →
  (∀ (b : ℕ → Bool) (a : Bool) (n : ℕ),
    gapCount b a n ≤ gapCount b a (n + 1) ∧ gapCount b false n ≤ gapCount b true n) ∧
  ∀ (V : Type) [DecidableEq V] (s : MStacks V) (β : V → ℕ) (a : V → Bool) (S : Set V)
    (l : List V) (x : V), TLegal (held S) s (initConf β a) l →
    (actives ((mrun s (initConf β a) l).1 x) : ℕ∞) < held S x →
    open Classical in
    departures s x (l.count x)
      = gapCount (if x ∈ S then fun _ => true else gapBit (s x)) (a x) (β x + arrivals s l x)

/-! ## Measurability, and an infinite number of jumps -/

/-- The odometer, the visited sites and their number are measurable, for any countable set of sites
and any moves and configuration which depend measurably on the sample; so are the number of jumps
and the range on the lattice.

Route: countable suprema over lists; `mrun` along a fixed list takes countably many values. -/
def MeasurablePiece : Prop :=
  (∀ (V : Type) [DecidableEq V] [Countable V] (Ω : Type) [MeasurableSpace Ω]
    (s : Ω → MStacks V) (η : Ω → Conf V),
    (∀ x j m, MeasurableSet {ω | s ω x j = m}) → (∀ x o, MeasurableSet {ω | η ω x = o}) →
    ∀ (θ : V → ℕ∞),
      (∀ x, Measurable (fun ω => odometer θ (s ω) (η ω) x) ∧
        MeasurableSet {ω | x ∈ visitedSites θ (s ω) (η ω)}) ∧
      ∀ A : Set V, Measurable fun ω => (visitedSites θ (s ω) (η ω) ∩ A).encard) ∧
  (∀ (d : ℕ) (β : Site d →₀ ℕ),
    Measurable (fun ω : Env d => jumps (addInit β ω.1) ω.2) ∧
    Measurable (fun ω : Env d => range (addInit β ω.1) ω.2)) ∧
  ∀ d : ℕ, Measurable (J (d := d)) ∧ Measurable (R (d := d))

/-- Every site of a finite set makes infinitely many jumps which leave the set.

Route: `P` gives positive mass to every nonzero step, `u > 0`, and the Borel-Cantelli lemma for
independent instructions. -/
def LeaveOftenPiece : Prop :=
  WalkMassPiece →
  ∀ (d : ℕ) (lam α r : ℝ), 1 ≤ d → 0 < lam → α ∈ Set.Ioc (0 : ℝ) (1 / 4) →
    r ∈ Set.Icc (0 : ℝ) 1 →
    ∀ᵐ ω ∂law d lam α r, ∀ (W : Finset (Site d)), ∀ x ∈ W,
      {j : ℕ | ∃ y, ω.2 x j = some y ∧ x + y ∉ W}.Infinite

/-- A finite range forces a finite number of jumps, almost surely and for all added particles and
sleepers at once; and the range is at most the number of sites which receive a particle at the start
plus the number of jumps.

Route: a finite range lies in a finite set `W`, so every legal list is legal with killing outside
`W`; `BoxPiece` with `LeaveOftenPiece` bounds its counts. For the second part merge the legal lists
of finitely many visited sites with `ExtendPiece`. -/
def FiniteRangePiece : Prop :=
  RunPiece → ComparisonPiece → ExtendPiece → LeastActionPiece → BoxPiece → BridgePiece →
  WalkMassPiece → LeaveOftenPiece →
  (∀ (d : ℕ) (ins : Site d → ℕ → Step d) (a : Site d → Bool) (β : Site d →₀ ℕ),
    range (addInit β a) ins ≤ (β.support.card : ℕ∞) + jumps (addInit β a) ins) ∧
  ∀ (d : ℕ) (lam α r : ℝ), 1 ≤ d → 0 < lam → α ∈ Set.Ioc (0 : ℝ) (1 / 4) →
    r ∈ Set.Icc (0 : ℝ) 1 →
    ∀ᵐ ω ∂law d lam α r, ∀ (a : Site d → Bool) (β : Site d →₀ ℕ),
      range (addInit β a) ω.2 ≠ ⊤ → jumps (addInit β a) ω.2 ≠ ⊤

/-! ## The torus -/

/-- The torus model is a probability space.

Route: there is a point other than `0`, so the sum of the weights is positive. -/
def TorusLawPiece : Prop :=
  ∀ (d N : ℕ) [NeZero N] (lam α r p : ℝ), 1 ≤ d → 1 < N → 0 < lam → 0 < α →
    r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Icc (0 : ℝ) 1 →
    IsProbabilityMeasure (torusStepLaw d N α) ∧ IsProbabilityMeasure (torusLaw d N lam α r p)

/-- On a large odd torus the number of visited sites dominates that of the lattice with killing
outside a fixed finite set which contains the added particles, with the same retention.

Route: for large `N` the set embeds, the shortest displacement between two of its points is their
difference, and the normalizing constant on the torus is at least `ε` since its sum of weights is a
part of the lattice sum. So each step probability between two points of the set is at least as large
as on the lattice. Couple by discarding the excess of each jump, then `MonotonePiece`.
Not in the libraries: monotonicity in an entrywise larger step law. -/
def TorusDominatePiece : Prop :=
  RunPiece → ComparisonPiece → ExtendPiece → MonotonePiece → MeasurablePiece → WalkMassPiece →
  TorusLawPiece →
  ∀ (d : ℕ) (lam α r p : ℝ), 1 ≤ d → 0 < lam → α ∈ Set.Ioc (0 : ℝ) (1 / 4) →
    r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Icc (0 : ℝ) 1 →
    ∀ (Λ : Finset (Site d)) (β : Site d →₀ ℕ), β.support ⊆ Λ →
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N → ∀ k : ℕ,
      keptLaw d lam α r p {ω | (k : ℕ∞) ≤ (boxVisited Λ β ω).encard}
        ≤ torusLaw d N lam α r p {ω | (k : ℕ∞) ≤ (torusVisited β ω).encard}

/-- On a fixed torus the probability that a site is visited is continuous as the retention
probability increases to `1`.

Route: at most the value at `1` by monotonicity in the marks; at least it in the limit, since the
event is the increasing union over finitely many instructions, and finitely many marks are all kept
with probability tending to `1`. -/
def KeepLimitPiece : Prop :=
  RunPiece → ComparisonPiece → ExtendPiece → MonotonePiece → MeasurablePiece → TorusLawPiece →
  ∀ (d N : ℕ) [NeZero N] (lam α r : ℝ), 1 ≤ d → 1 < N → 0 < lam → 0 < α →
    r ∈ Set.Icc (0 : ℝ) 1 → ∀ (β : Site d →₀ ℕ) (v : Torus d N),
    Tendsto (fun p => torusLaw d N lam α r p {ω | v ∈ torusVisited β ω}) (𝓝[<] 1)
      (𝓝 (torusLaw d N lam α r 1 {ω | v ∈ torusVisited β ω}))

/-- The mean range is the supremum over finite sets of the mean number of visited sites with killing
outside the set.

Route: `BridgePiece`; a legal list uses finitely many sites, so the visited sets increase to the
visited set, and monotone convergence over the countable directed family of finite sets. With
retention `1` all marks are kept almost surely. -/
def ExhaustPiece : Prop :=
  RunPiece → ComparisonPiece → ExtendPiece → MonotonePiece → MeasurablePiece → BridgePiece →
  WalkMassPiece →
  ∀ (d : ℕ) (lam α r : ℝ), 1 ≤ d → 0 < lam → α ∈ Set.Ioc (0 : ℝ) (1 / 4) →
    r ∈ Set.Icc (0 : ℝ) 1 → ∀ (β : Site d →₀ ℕ),
    ∫⁻ ω, (range (addInit β ω.1) ω.2 : ℝ≥0∞) ∂law d lam α r
      = ⨆ Λ : Finset (Site d), ∫⁻ ω, ((boxVisited Λ β ω).encard : ℝ≥0∞) ∂keptLaw d lam α r 1

end ArwLongrange
