/-
The coarse comparison of `StageBSeed.CoarsePiece` (lines 165-167 of the text), cut into claims:
the split of the step law, one box, the boxes in breadth first order, the legal list.
Definitions and statements only.
-/
import LongRange.StageBSeed
import LongRange.StageBModelPieces

open MeasureTheory ArwMonotonicity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

variable {d : ℕ}

/-- The parameters of the coarse comparison: a constant `c` of the long-jump component, and then
every small `α`. This is the order of quantifiers of `CoarseBound`. -/
def ForSmall (X : ℕ → ℝ → ℕ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Set.Ioc (0 : ℝ) c₀,
    ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 2 ≤ k → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      ∀ r ∈ Set.Icc (0 : ℝ) 1, X d lam k α r c

/-! ## The split of the step law -/

/-- The central sites of the box around `0`: `8 |b|_∞ ≤ M`. -/
def central (d M : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun _ => Finset.Icc (-((M / 8 : ℕ) : ℤ)) ((M / 8 : ℕ) : ℤ)

/-- The long jump from offset `a` of a box: a box index `j` with law `P`, a uniform central offset
`b`, and the step `M j + b - a`. -/
noncomputable def longLaw (d : ℕ) (α : ℝ) (M : ℕ) (a : Site d) : Measure (Site d) :=
  ((stepLaw d α).prod
      (((central d M).card : ℝ≥0∞)⁻¹ • Measure.count.restrict (↑(central d M) : Set (Site d)))).map
    fun p => (M : ℤ) • p.1 + p.2 - a

/-- **From every site of a box, the step law contains the short kept steps and, disjoint from them,
the long-jump component of mass `c M ^ (-α)`.** The rest is dropped.

Text: line 165. -/
def SplitBound : Prop :=
  ForSmall fun d _ k α _ c => ∀ a : Site d, (∀ i, 2 * |a i| ≤ (boxSide d k α : ℤ)) →
    (stepLaw d α).real (shortSteps d k α) + c * (boxSide d k α : ℝ) ^ (-α) ≤ 1 ∧
      (stepLaw d α).restrict (shortSteps d k α)
          + ENNReal.ofReal (c * (boxSide d k α : ℝ) ^ (-α)) • longLaw d α (boxSide d k α) a
        ≤ stepLaw d α

/-- (a) -/
def SplitStepPiece : Prop :=
  ComponentPiece → SplitBound

/-! ## One box, read by its trial -/

/-- The sleepers and instructions of the model, a uniform number for every instruction, which splits
the long jumps from the dropped ones, and for every box a spare list of coarse steps. -/
abbrev Source (d : ℕ) := Env d × (Site d → ℕ → ℝ) × (Site d → ℕ → Site d)

/-- All independent. -/
noncomputable def sourceLaw (d : ℕ) (lam α r : ℝ) : Measure (Source d) :=
  (law d lam α r).prod
    ((Measure.infinitePi fun _ : Site d =>
        Measure.infinitePi fun _ : ℕ => volume.restrict (Set.Icc (0 : ℝ) 1)).prod
      (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => stepLaw d α))

/-- The box index of `z`; the offset `z - M j` has `2 |z - M j|_∞ ≤ M` for odd `M`. -/
def boxIndex (M : ℕ) (z : Site d) : Site d := fun i => (z i + ((M / 2 : ℕ) : ℤ)) / (M : ℤ)

/-- The kind of the step `y` from offset `o`, with the uniform number `u`: `0` short, `1` long-jump
component, `2` dropped; and the box index and central offset of its destination. -/
noncomputable def stepKind (d k : ℕ) (α c : ℝ) (o y : Site d) (u : ℝ) : Fin 3 × Site d × Site d :=
  open Classical in
  let M := boxSide d k α
  let j := boxIndex M (o + y)
  let b := o + y - (M : ℤ) • j
  (if y ∈ shortSteps d k α then 0
    else if j ≠ 0 ∧ b ∈ central d M ∧
        u * stepP α y ≤ c * (M : ℝ) ^ (-α) * stepP α j / ((central d M).card : ℝ) then 1
    else 2, j, b)

/-- One processed vertex of the trial of box `i` entered at offset `e`, read from the stacks: the
`n`-th later visit of a site reads the bits and jumps of its stack as in the gap representation, and
the sleeper at the entrance is deleted. The list holds the destinations of the long jumps in the
order of emission. -/
noncomputable def trialStep (d k : ℕ) (α c : ℝ) (i e : Site d) (ζ : Source d) :
    Exploration d × List (Site d × Site d) → Exploration d × List (Site d × Site d)
  | ((done, []), l) => ((done, []), l)
  | ((done, (w, x) :: rest), l) =>
    let centre : Site d := (boxSide d k α : ℤ) • i
    let n := (done.filter fun v => decide (v.pos = x)).length
    let a : Bool := if x = centre + e then false else ζ.1.1 x
    let bits := gapBit (ζ.1.2 x)
    let old : Bool := if n = 0 then a else bits (n - 1 + a.toNat)
    let new : Bool := bits (n + a.toNat)
    let first := gapCount bits a n
    let out := (List.range (1 + old.toNat - new.toNat)).map fun t =>
      let y := gapDir (ζ.1.2 x) (first + t)
      (w ++ [Fin.ofNat 2 t], y, stepKind d k α c (x - centre) y (ζ.2.1 x (first + t)))
    ((⟨w, x, new⟩ :: done,
        rest ++ (out.filter fun p => decide (p.2.2.1 = 0)).map fun p => (p.1, x + p.2.1)),
      l ++ (out.filter fun p => decide (p.2.2.1 = 1)).map fun p => p.2.2.2)

/-- The trial of box `i` entered at offset `e`, through `L` processed vertices. -/
noncomputable def trial (d k : ℕ) (α c : ℝ) (i e : Site d) (ζ : Source d) :
    Exploration d × List (Site d × Site d) :=
  (trialStep d k α c i e ζ)^[seedL d k α]
    (([], [([], (boxSide d k α : ℤ) • i + e)]), [])

/-- `L` vertices are processed and at least `m_*` long jumps are emitted. -/
def trialOpen (d k : ℕ) (α c : ℝ) (i e : Site d) (ζ : Source d) : Prop :=
  seedL d k α ≤ (trial d k α c i e ζ).1.1.length ∧ seedEmit d k α ≤ (trial d k α c i e ζ).2.length

/-- The coarse steps of the box: the box indices of the first `m_*` long jumps of an open trial,
and the spare list elsewhere. -/
noncomputable def trialSteps (d k : ℕ) (α c : ℝ) (i e : Site d) (ζ : Source d) (n : ℕ) : Site d :=
  open Classical in
  if trialOpen d k α c i e ζ ∧ n < seedEmit d k α then ((trial d k α c i e ζ).2.getD n (0, 0)).1
  else ζ.2.2 i n

/-- **From every central entrance, the box is open with probability `a_*`, and its coarse steps are
independent with law `P`, independent of being open.**

Text: lines 163-167. -/
def BoxReadBound : Prop :=
  ForSmall fun d lam k α r c => ∀ i e : Site d, e ∈ central d (boxSide d k α) →
    (sourceLaw d lam α r).map
        (fun ζ => (open Classical in decide (trialOpen d k α c i e ζ), trialSteps d k α c i e ζ))
      = (coin (openProb d k lam α r c)).prod (Measure.infinitePi fun _ : ℕ => stepLaw d α)

/-- (b) -/
def BoxReadPiece : Prop :=
  GapLawPiece → SplitBound → BoxReadBound

/-! ## The boxes in breadth first order -/

/-- The central offset at which each box was first entered, and the queue of boxes. -/
abbrev BoxQueue (d : ℕ) := (Site d → Option (Site d)) × List (Site d)

/-- Process the first box: if its trial is open, its `m_*` long jumps enter the boxes which were not
entered before; later arrivals are deferred. -/
noncomputable def queueStep (d k : ℕ) (α c : ℝ) (ζ : Source d) : BoxQueue d → BoxQueue d
  | (ent, []) => (ent, [])
  | (ent, i :: q) =>
    open Classical in
    let e := (ent i).getD 0
    if trialOpen d k α c i e ζ then
      (List.range (seedEmit d k α)).foldl
        (fun s n =>
          let jb := (trial d k α c i e ζ).2.getD n (0, 0)
          if s.1 (i + jb.1) = none then
            (Function.update s.1 (i + jb.1) (some jb.2), s.2 ++ [i + jb.1])
          else s)
        (ent, q)
    else (ent, q)

/-- The queue after `n` boxes, from box `0` entered at the seed. -/
noncomputable def boxQueue (d k : ℕ) (α c : ℝ) (ζ : Source d) (n : ℕ) : BoxQueue d :=
  (queueStep d k α c ζ)^[n] (Function.update (fun _ => none) 0 (some 0), [0])

/-- The offset at which box `i` is entered, `0` if it never is. -/
noncomputable def boxEntrance (d k : ℕ) (α c : ℝ) (ζ : Source d) (i : Site d) : Site d :=
  open Classical in
  if h : ∃ n, (boxQueue d k α c ζ n).1 i ≠ none then
    ((boxQueue d k α c ζ (Nat.find h)).1 i).getD 0
  else 0

/-- The open boxes and coarse steps which the breadth first search reads. -/
noncomputable def coarseOut (d k : ℕ) (α c : ℝ) (ζ : Source d) : Coarse d :=
  (fun i => open Classical in decide (trialOpen d k α c i (boxEntrance d k α c ζ i) ζ),
    fun i => trialSteps d k α c i (boxEntrance d k α c ζ i) ζ)

/-- **The open boxes and coarse steps are independent, with the laws of `coarseLaw`.** The entrance
of a box depends only on the trials of other boxes, and a trial reads only the sites of its box.

Text: line 167. -/
def BoxOrderBound : Prop :=
  ForSmall fun d lam k α r c =>
    (sourceLaw d lam α r).map (coarseOut d k α c) = coarseLaw d α (openProb d k lam α r c)

/-- (c), the law. -/
def BoxOrderPiece : Prop :=
  BoxReadBound → BoxOrderBound

/-- **The trials in breadth first order are a legal comparison: infinitely many boxes reached
through open boxes give `R = ∞`.**

Text: line 167. -/
def BoxLegalBound : Prop :=
  ForSmall fun d lam k α r c => ∀ᵐ ζ ∂sourceLaw d lam α r,
    coarseOut d k α c ζ ∈ coarseReach (seedEmit d k α) → R ζ.1 = ⊤

/-- (c), the legal list. -/
def BoxLegalPiece : Prop :=
  BoxLegalBound

/-- The coarse comparison from the two claims. -/
def CoarseAsmPiece : Prop :=
  BoxOrderBound → BoxLegalBound → CoarseBound

end StageB
end ArwLongrange
