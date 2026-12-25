import StoredChipsThreshold.Defs

/-!
The statements of the facts that several claims of the threshold theorem start from. Statements
only: nothing is proved here. Heights are sequences in `Fin (B + 1)` with `B` free, also `B = 0`, so
that the statements hold for the chains of a rule, for ordinary walks (`store 0`) and for the first
stage (`store B`).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred poissonInput)

namespace HeightStacks.Threshold

/-! ### The jump count -/

/-- The value of a function at a possibly infinite argument is monotone in the
argument, is the function at a finite argument if the function is monotone, and commutes with
suprema of sequences; the number of required jumps and the number of particles sent are monotone.
No condition on the heights is needed. -/
def MonotoneJumpValues : Prop :=
  (∀ f : ℕ → ℕ, Monotone (upto f)) ∧
  (∀ f : ℕ → ℕ, Monotone f → ∀ n : ℕ, upto f n = f n) ∧
  (∀ (f : ℕ → ℕ) (m : ℕ → ℕ∞), upto f (⨆ k, m k) = ⨆ k, upto f (m k)) ∧
  (∀ (B : ℕ) (s : ℕ → Fin (B + 1)), Monotone (needed s)) ∧
  ∀ (d : ℕ) (e : DirSt d) (y x : Site d), Monotone (sentTo e y x)

/-- The required numbers of jumps are monotone in the
numbers of jumps; the jump counts are a fixed point, they are below every `u` that has at least the
jumps which it requires, and they are `0` outside `V`. -/
def JumpCountFixedPoint : Prop :=
  ∀ (d B : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)),
    Monotone (required V t e b) ∧
    required V t e b (jumps V t e b) = jumps V t e b ∧
    (∀ u, required V t e b u ≤ u → jumps V t e b ≤ u) ∧
    ∀ x ∉ V, jumps V t e b x = 0

/-- The jump counts are the supremum of the iterates from `0`, so they are measurable
in the input, the directions and the heights together. The values may be infinite. -/
def JumpCountMeasurable : Prop :=
  ∀ (d B : ℕ) (V : Finset (Site d)),
    (∀ (t : Site d → ℕ) (e : DirSt d) (b : Site d → ℕ → Fin (B + 1)),
      jumps V t e b = ⨆ n : ℕ, (required V t e b)^[n] ⊥) ∧
    ∀ x : Site d, Measurable fun ω : (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1)) =>
      jumps V ω.1 ω.2.1 ω.2.2 x

/-! ### What has not been read is fresh -/

/-- The Markov property of one chain at a fixed time `n`: on the event that the first
`n` steps are those of `v`, the chain from the time `n` on is the chain from `v n`. -/
def ChainMarkovProperty : Prop :=
  ∀ (R : Rule) (h : Fin (R.B + 1)) (n : ℕ) (v : ℕ → Fin (R.B + 1)),
    ((chainLaw R h).restrict {b | ∀ j ≤ n, b j = v j}).map (fun b k => b (n + k))
      = chainLaw R h {b | ∀ j ≤ n, b j = v j} • chainLaw R (v n)

/-- A product over sites with a cut at finitely many of them. If at every site the part `f i` above
the cut, on the event `S i` below the cut, has the law `Q i`, then the same holds for the product:
on the event at the sites of `V` the parts above are independent with the laws `Q i`. With the
Markov property of one chain this is the cut of the chains; off `V` one takes `S i` everything. -/
def ProductCut : Prop :=
  ∀ (ι : Type) (E F : ι → Type) [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSpace (F i)]
    (P : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (P i)]
    (Q : ∀ i, Measure (F i)) [∀ i, IsProbabilityMeasure (Q i)]
    (S : ∀ i, Set (E i)) (f : ∀ i, E i → F i),
    (∀ i, MeasurableSet (S i)) → (∀ i, Measurable (f i)) →
    (∀ i, ((P i).restrict (S i)).map (f i) = P i (S i) • Q i) →
    ∀ V : Finset ι, (∀ i ∉ V, S i = Set.univ) →
      ((Measure.infinitePi P).restrict (Set.pi (V : Set ι) S)).map (fun ω i => f i (ω i))
        = Measure.infinitePi P (Set.pi (V : Set ι) S) • Measure.infinitePi Q

/-- Cut the directions at fixed numbers `u x` at the sites: the used ones and the others are
independent, and the others again have the law of the directions. No finiteness is needed. -/
def DirectionsCut : Prop :=
  ∀ (d : ℕ) [NeZero d] (u : Site d → ℕ),
    (dirLaw d).map (fun e => (usedDirs e u, after e u))
      = ((dirLaw d).map fun e => usedDirs e u).prod (dirLaw d)

/-- A finite stabilization reads only the used directions and the heights up to the
numbers of arrivals: if these are unchanged, so are the jump counts and all that is read. The
heights must agree also at time `0` outside `V`, where the number of arrivals is `0`, because
`readPart` records them. -/
def ReadsOnlyUsed : Prop :=
  ∀ (d : ℕ) [NeZero d] (B : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (e e' : DirSt d)
    (b b' : Site d → ℕ → Fin (B + 1)),
    (∀ x, jumps V t e b x ≠ ⊤) →
    (∀ x k, k < madeJumps V t (e, b) x → e' x k = e x k) →
    (∀ x n, n ≤ arrived V t (e, b) x → b' x n = b x n) →
      jumps V t e' b' = jumps V t e b ∧ readPart V t (e', b') = readPart V t (e, b)

end HeightStacks.Threshold
