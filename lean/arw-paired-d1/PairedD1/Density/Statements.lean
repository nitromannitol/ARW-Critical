/-
The stochastic sandpile in dimension one, the density: the objects of l.268, the walk and parity
lemmas, the proposition on large odometers and the two inequalities between the density and the
Poisson threshold. Line numbers "l." are those of `paired.tex`.

Differences from the text:
* One stack of directions per site and no continuous time: `ArwPoint.SStacks 1`, whose threshold is
  `ArwPoint.rhoCS 1`. A departure is one particle jumping; a toppling is two.
* `ρ_stat` is any `ρ` with `ArwPoint.Concentrates 1 (fun _ => parityBits) ρ`.
* `π_U` is `(gridNet 1 U).stat parityBits`; `StatLine` and `PileLaw` join it to the chain.
* The independent walks of `l:walk` are the sleepless stacks, `ArwPoint.walkOdo`.
* Lemma `l:grow` is used in the form `LocalGrowth`, and the compactness of l.358 in the form
  `NoSpike`; both are proved in `Density/LimitStatements.lean` and after it.
* The last sentence of `l:walk` (l.282, Poisson starting counts) is not stated. Its only use is the
  upper bound of l.358, `MaxAbove`, which follows from the fixed-start form `Walk1` and the count of
  the particles, `CountTail`.

Facts of the finite odometer `sOdoV` are not stated again: the statements here take
`ArwSOdo.SOdoFacts 1` (`Identification/Statements.lean`) as a premise. What is stated here is
about infinite sets, about the walk, or is not among those facts.
-/
import ArwPoint.PiecesA
import PairedD1.Identification.Statements

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

/-! ### Laws (l.268) -/

/-- Independent Poisson(`r`) numbers and independent directions. `ArwPoint.SFixates 1 r` is a
statement about this measure. -/
noncomputable def pileLaw (r : ℝ≥0) : Measure (SStacks 1) :=
  (Measure.infinitePi fun _ : Site 1 => poissonMeasure r).prod (arrowMeasure 1)

/-- Independent fair phases on the sites of `V` (l.142). -/
noncomputable def fairBits (V : Finset (Site 1)) : Measure (V → Bool) :=
  Measure.pi fun _ : V => (coin (1 / 2)).toMeasure

/-! ### The odometer of the sandpile (l.268, l.311-316) -/

/-- The two neighbours of `x`. -/
def nbrs (x : Site 1) : Finset (Site 1) := Finset.univ.image (nbr x)

/-- Particles at `x` after `u y` departures from every `y`, started from `ν`. -/
def endConf (ν : Site 1 → ℕ) (a : Site 1 → ℕ → Fin 1 × Bool) (u : Site 1 → ℕ) (x : Site 1) : ℕ :=
  ν x + arrivals a u (nbrs x) x - u x

/-- `u_V` for any set `V`, the whole line included: the monotone limit over finite subsets
(l.268). For a finite set it is `ArwPoint.sOdoV`, for `Set.univ` it is `ArwPoint.sOdometer`. -/
noncomputable def odoOn (V : Set (Site 1)) (ω : SStacks 1) (x : Site 1) : ℕ∞ :=
  ⨆ (W : Finset (Site 1)) (_ : (↑W : Set (Site 1)) ⊆ V), sOdoV 1 W ω x

/-- The configuration after `V` is stabilized (l.311, `η`). -/
noncomputable def etaOn (V : Set (Site 1)) (ω : SStacks 1) (x : Site 1) : ℕ :=
  endConf ω.1 ω.2 (fun y => (odoOn V ω y).toNat) x

/-- The pattern of occupied sites of a finite set after it is stabilized. -/
noncomputable def etaC (V : Finset (Site 1)) (ω : SStacks 1) : V → Bool :=
  fun x => decide (etaOn ↑V ω x = 1)

/-- The added source `q = 2 1_S` (l.311). -/
def addTwo (S : Finset (Site 1)) (ω : SStacks 1) : SStacks 1 :=
  (fun x => ω.1 x + if x ∈ S then 2 else 0, ω.2)

/-- Particles and directions read from the site `z`. -/
def pileShift (z : Site 1) (ω : SStacks 1) : SStacks 1 :=
  (ArwSOdo.shiftCfg z ω.1, ArwSOdo.shiftCfg z ω.2)

/-- The directions which are left after `u y` of them are used at every `y`. -/
def shiftArr (u : Site 1 → ℕ) (a : Site 1 → ℕ → Fin 1 × Bool) : Site 1 → ℕ → Fin 1 × Bool :=
  fun y k => a y (u y + k)

/-! ### Single departures with phases (l.139-142) -/

/-- One particle leaves `x` along its next direction. -/
def mStep (a : Site 1 → ℕ → Fin 1 × Bool) (s : (Site 1 → ℕ) × (Site 1 → ℕ)) (x : Site 1) :
    (Site 1 → ℕ) × (Site 1 → ℕ) :=
  let y := nbr x (a x (s.2 x))
  let η := Function.update s.1 x (s.1 x - 1)
  (Function.update η y (η y + 1), Function.update s.2 x (s.2 x + 1))

/-- The single departures of the sites of `l`, in order. -/
def mRun (ω : SStacks 1) (l : List (Site 1)) : (Site 1 → ℕ) × (Site 1 → ℕ) :=
  l.foldl (mStep ω.2) (ω.1, fun _ => 0)

/-- A site of phase `0` may send one particle if it holds two, a site of phase `1` if it holds
one. The phase of `x` is `h x` plus the number of its departures, modulo two (l.139). -/
def PLegal (V : Finset (Site 1)) (h : Site 1 → Bool) (ω : SStacks 1) (l : List (Site 1)) : Prop :=
  ∀ (k : ℕ) (hk : k < l.length), l[k] ∈ V ∧
    (2 ≤ (mRun ω (l.take k)).1 l[k] ∨
      (1 ≤ (mRun ω (l.take k)).1 l[k] ∧
        ((h l[k]).toNat + (mRun ω (l.take k)).2 l[k]) % 2 = 1))

/-- Departures from `x` when `V` is stabilized with initial phases `h`. -/
noncomputable def pOdo (V : Finset (Site 1)) (h : Site 1 → Bool) (ω : SStacks 1) (x : Site 1) : ℕ∞ :=
  ⨆ (l : List (Site 1)) (_ : PLegal V h ω l), (l.count x : ℕ∞)

/-- The configuration after that. -/
noncomputable def pEta (V : Finset (Site 1)) (h : Site 1 → Bool) (ω : SStacks 1) (x : Site 1) : ℕ :=
  endConf ω.1 ω.2 (fun y => (pOdo V h ω y).toNat) x

/-- Phases on `V`, extended by `0`. -/
def extBits (V : Finset (Site 1)) (β : V → Bool) : Site 1 → Bool :=
  fun x => if hx : x ∈ V then β ⟨x, hx⟩ else false

/-! ### Filling (l.308): departures only from sites with two particles -/

/-- `ArwPoint.fillOdo` for stacks without sleep instructions. -/
noncomputable def fOdo (V : Finset (Site 1)) (ω : SStacks 1) (x : Site 1) : ℕ∞ :=
  fillOdo 1 V (ω.1, fun y k => some (ω.2 y k)) x

/-- The filling leaves one particle at every site of `V`. -/
def Filled (V : Finset (Site 1)) (ω : SStacks 1) : Prop :=
  ∀ x ∈ V, endConf ω.1 ω.2 (fun y => (fOdo V ω y).toNat) x = 1

/-- The first half `h' = ⌊h/2⌋` of the particles (l.308). -/
def half (ω : SStacks 1) : SStacks 1 := (fun x => ω.1 x / 2, ω.2)

/-- The phases after the filling. -/
noncomputable def parOf (V : Finset (Site 1)) (ω : SStacks 1) : V → Bool :=
  fun x => decide ((fOdo V ω x).toNat % 2 = 1)

/-- The directions not used by the filling. -/
noncomputable def restArr (V : Finset (Site 1)) (ω : SStacks 1) : Site 1 → ℕ → Fin 1 × Bool :=
  shiftArr (fun y => (fOdo V ω y).toNat) ω.2

/-- `Q` is an interval of `m` sites. -/
def IsSeg (m : ℕ) (Q : Finset (Site 1)) : Prop := ∃ z : Site 1, Q = ArwDensity.shift 1 z (cube 1 m)

/-! ### The odometer: facts (l.268, l.139-142, l.339, l.358) -/

/-- Monotonicity in the set and in the particles, and the two ends of `odoOn` (l.268). For finite
sets the monotonicity is in `SOdoFacts`. -/
def OdoBasic : Prop :=
  (∀ V V' : Set (Site 1), V ⊆ V' → ∀ (ν ν' : Site 1 → ℕ) (a : Site 1 → ℕ → Fin 1 × Bool),
    (∀ x, ν x ≤ ν' x) → ∀ x, odoOn V (ν, a) x ≤ odoOn V' (ν', a) x) ∧
  (∀ (V : Finset (Site 1)) (ω : SStacks 1) x, odoOn ↑V ω x = sOdoV 1 V ω x) ∧
  (∀ (ω : SStacks 1) x, odoOn Set.univ ω x = sOdometer 1 ω x) ∧
  (∀ (V : Set (Site 1)) (ω : SStacks 1) x, x ∉ V → odoOn V ω x = 0)

/-- Walks leave every finite set (l.268, finiteness). -/
def OdoFinite : Prop :=
  ∀ᵐ a ∂arrowMeasure 1, ∀ (V : Finset (Site 1)) (ν : Site 1 → ℕ) (x : Site 1),
    walkOdo 1 V ν a x ≠ ⊤

/-- Actual departures, of the stabilization and of the filling, are at most those of the walks
of all particles to the outside (l.307). -/
def WalkDom : Prop :=
  ∀ (V : Finset (Site 1)) (ω : SStacks 1) (x : Site 1),
    sOdoV 1 V ω x ≤ walkOdo 1 V ω.1 ω.2 x ∧ fOdo V ω x ≤ walkOdo 1 V ω.1 ω.2 x

/-- The result is stable on `V` and the particles are counted exactly (l.313). For finite `V` this
comes from `SOdoFacts.balance` and `SOdoFacts.outside`. -/
def OdoStable : Prop :=
  ∀ (V : Set (Site 1)) (ω : SStacks 1), (∀ x, odoOn V ω x ≠ ⊤) →
    (∀ x ∈ V, etaOn V ω x ≤ 1) ∧
    ∀ x, etaOn V ω x + (odoOn V ω x).toNat
      = ω.1 x + arrivals ω.2 (fun y => (odoOn V ω y).toNat) (nbrs x) x

/-- Translation (used at l.339 and l.353). For finite sets it is `SOdoFacts.translate`. -/
def OdoShift : Prop :=
  (∀ (z : Site 1) (V : Set (Site 1)) (ω : SStacks 1) (y : Site 1),
    odoOn ((fun w => w - z) '' V) (pileShift z ω) y = odoOn V ω (y + z)) ∧
  ∀ (r : ℝ≥0) (z : Site 1), MeasurePreserving (pileShift z) (pileLaw r) (pileLaw r)

/-- A sub-interval, with the particles which jump in from outside added at the start, stabilizes
as inside the large set (l.339). For finite `V` the odometer part is `SOdoFacts.restrict`. -/
def OdoRestrict : Prop :=
  ∀ (V : Set (Site 1)) (W : Finset (Site 1)) (ω : SStacks 1), (↑W : Set (Site 1)) ⊆ V →
    (∀ x, odoOn V ω x ≠ ⊤) →
    let h' : Site 1 → ℕ := fun z => ω.1 z
      + arrivals ω.2 (fun y => (odoOn V ω y).toNat) ((nbrs z).filter fun y => y ∉ W) z
    ∀ x ∈ W, sOdoV 1 W (h', ω.2) x = odoOn V ω x ∧ etaOn ↑W (h', ω.2) x = etaOn V ω x

/-- Two particles at every site of `B_s` force `s` departures somewhere in `B_s` (l.358). -/
def SourceOut : Prop :=
  ∀ (s : ℕ) (ω : SStacks 1), (∀ x, sOdoV 1 (box 1 s) (addTwo (box 1 s) ω) x ≠ ⊤) →
    ∃ x ∈ box 1 s, (s : ℕ∞) ≤ sOdoV 1 (box 1 s) (addTwo (box 1 s) ω) x

/-! ### Green function of the interval (l.130-132) -/

/-- `GreenBasic` for `d = 1`: `G 1 ≤ m²` and the entries are at most `2 m`. From `LineGreenSub` by naming the sites. -/
def Green1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ (Q V : Finset (Site 1)), IsSeg m Q → V ⊆ Q →
    (∀ i : V, pot 1 V (fun _ => 1) i ≤ (m : ℝ) ^ 2) ∧
    ∀ i j : V, 0 ≤ greenMat 1 V i j ∧ greenMat 1 V i j ≤ greenMat 1 V j j ∧
      greenMat 1 V j j ≤ 2 * (m : ℝ)

/-! ### Lemma l:walk (l.276-286) -/

/-- `ArwPoint.WalkMgf` for `d = 1`. -/
def WalkMgf1 : Prop :=
  ∀ (V : Finset (Site 1)) (h : Site 1 → ℕ) (j : V) (θ : ℝ),
    (greenAt 1 V j j - 1) * (Real.exp θ - 1) < 1 →
      (∀ᵐ a ∂arrowMeasure 1, walkOdo 1 V h a j ≠ ⊤) ∧
      ∫⁻ a, ENNReal.ofReal (Real.exp (θ * ((walkOdo 1 V h a j).toNat : ℝ))) ∂arrowMeasure 1
        ≤ ENNReal.ofReal (Real.exp
            ((Real.exp θ - 1) / (1 - (greenAt 1 V j j - 1) * (Real.exp θ - 1))
              * meanVisits 1 V h j))

/-- Lemma l:walk, deterministic starts. The value `⊤` counts as a deviation. -/
def Walk1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ Q : Finset (Site 1), IsSeg m Q →
    ∀ (h : Site 1 → ℕ) (j : Q) (t : ℝ), 0 < t →
      let w := meanVisits 1 Q h j
      arrowMeasure 1 {a | ∀ n : ℕ, walkOdo 1 Q h a j = n → t ≤ |(n : ℝ) - w|}
        ≤ ENNReal.ofReal (2 * Real.exp (-c * t ^ 2 / (2 * (m : ℝ) * (w + t))))

/-! ### Lemma l:parU (l.288-298) -/

/-- `a_i = P(v²) - (P v)²`, with `v = 1` outside `Q` (l.292). -/
noncomputable def parVar (Q : Finset (Site 1)) (v : Q → ℝ) (i : Q) : ℝ :=
  ((walk 1 Q).mulVec (fun j => v j ^ 2) i + (1 - ∑ j, walk 1 Q i j))
    - ((walk 1 Q).mulVec v i + (1 - ∑ j, walk 1 Q i j)) ^ 2

/-- The equation `v_i = σ_i (P v)_i` on `Q`, `v = 1` outside (l.292). -/
def ParEq (Q : Finset (Site 1)) (σ v : Q → ℝ) : Prop :=
  ∀ i, v i = σ i * ((walk 1 Q).mulVec v i + (1 - ∑ j, walk 1 Q i j))

/-- The expected product of signs over all departures (l.290-292). -/
def ParSign : Prop :=
  ∀ (Q : Finset (Site 1)) (σ : Q → ℝ), (∀ i, σ i = 1 ∨ σ i = -1) →
    ∃ v : Q → ℝ, (∀ i, |v i| ≤ 1) ∧ ParEq Q σ v ∧
      ∀ h : Site 1 → ℕ,
        ∫ a, ∏ i : Q, σ i ^ (walkOdo 1 Q h a i).toNat ∂arrowMeasure 1 = ∏ i : Q, v i ^ h i

/-- The three cases: apart from at most two sign vectors the variances add up to `c / m`
(l.294-297). -/
def ParCases : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ Q : Finset (Site 1), IsSeg m Q →
    ∃ T : Finset (Q → ℝ), T.card ≤ 2 ∧ ∀ σ v : Q → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) →
      (∀ i, |v i| ≤ 1) → ParEq Q σ v → σ ∉ T → c / (m : ℝ) ≤ ∑ i, parVar Q v i

/-- Lemma l:parU. -/
def Parity1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ Q : Finset (Site 1), IsSeg m Q →
    ∀ (h : Site 1 → ℕ) (b : ℝ), 0 < b → (∀ j : Q, b ≤ meanVisits 1 Q h j) → ∀ β : Q → Bool,
      arrowMeasure 1 {a | ∀ j : Q, (walkOdo 1 Q h a j).toNat % 2 = (β j).toNat}
        ≤ ENNReal.ofReal ((1 / 2) ^ Q.card *
            (2 + 2 ^ Q.card * Real.exp (-c * b / (2 * (m : ℝ)))))

/-! ### Proposition p:high (l.300-309) -/

/-- The first stage, `h' = ⌊h/2⌋` particles, fills every site (l.308). -/
def FillBound : Prop :=
  ∃ C1 C c : ℝ, 0 < C1 ∧ 0 < C ∧ 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ (h : Site 1 → ℕ) (k : ℕ),
    C1 * (m : ℝ) ^ 2 ≤ k → (∀ j : cube 1 m, (k : ℝ) / 2 ≤ meanVisits 1 (cube 1 m) h j) →
      arrowMeasure 1 {a | ¬ Filled (cube 1 m) (half (h, a))}
        ≤ ENNReal.ofReal (C * m * Real.exp (-(c * k / m)))

/-- On that event, the phases after the filling of all particles have density at most `3` with
respect to fair ones, and the directions which are left are fresh (l.308). No measurability is
asked: for a set which is not measurable it follows with a measurable hull. -/
def FillPhase : Prop :=
  ∃ C1 : ℝ, 0 < C1 ∧ ∀ m : ℕ, 1 ≤ m → ∀ (h : Site 1 → ℕ) (k : ℕ),
    C1 * (m : ℝ) ^ 2 ≤ k → (∀ j : cube 1 m, (k : ℝ) / 2 ≤ meanVisits 1 (cube 1 m) h j) →
      ∀ F : Set ((cube 1 m → Bool) × (Site 1 → ℕ → Fin 1 × Bool)),
        arrowMeasure 1 {a | Filled (cube 1 m) (half (h, a)) ∧
            (parOf (cube 1 m) (h, a), restArr (cube 1 m) (h, a)) ∈ F}
          ≤ 3 * ((fairBits (cube 1 m)).prod (arrowMeasure 1)) F

/-- Filling and then stabilizing the configuration `1_V` with the phases is the stabilization
(l.139, l.308). Both odometers are asked to be finite: on stacks where sites topple for ever
`toNat` reads `0` and the equality of the configurations fails. -/
def FillSplit : Prop :=
  ∀ (V : Finset (Site 1)) (ω : SStacks 1), (∀ x, fOdo V ω x ≠ ⊤) → (∀ x, sOdoV 1 V ω x ≠ ⊤) →
    Filled V (half ω) → ∀ x ∈ V,
      sOdoV 1 V ω x = fOdo V ω x
          + pOdo V (extBits V (parOf V ω)) (fun _ => 1, restArr V ω) x ∧
      etaOn ↑V ω x = pEta V (extBits V (parOf V ω)) (fun _ => 1, restArr V ω) x

/-- One particle per site and independent fair phases sample `π_U` (l.142): the law of the pattern
is stationary for the driven chain, which has one stationary law. -/
def PhaseSampling : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ E : Set (cube 1 m → Bool),
    ((fairBits (cube 1 m)).prod (arrowMeasure 1))
        {q | (fun x : cube 1 m =>
          decide (pEta (cube 1 m) (extBits (cube 1 m) q.1) (fun _ => 1, q.2) x = 1)) ∈ E}
      = (gridNet 1 (cube 1 m)).stat parityBits E

/-- Proposition p:high, on the interval `{0, ..., m-1}`; other intervals by `OdoShift`. -/
def HighOdometer : Prop :=
  ∃ C1 C c : ℝ, 0 < C1 ∧ 0 < C ∧ 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ (h : Site 1 → ℕ)
    (E : Set (cube 1 m → Bool)) (k : ℕ), C1 * (m : ℝ) ^ 2 ≤ k →
      arrowMeasure 1 {a | (∀ x ∈ cube 1 m, (k : ℕ∞) ≤ sOdoV 1 (cube 1 m) (h, a) x) ∧
          etaC (cube 1 m) (h, a) ∈ E}
        ≤ 3 * (gridNet 1 (cube 1 m)).stat parityBits E
          + ENNReal.ofReal (C * m * Real.exp (-(c * k / m)))

/-! ### Lemma l:grow in the form in which it is used (l.311-321) -/

/-- An interval of the line, finite or not. -/
def IsInterval (V : Set (Site 1)) : Prop :=
  ∀ x ∈ V, ∀ z ∈ V, ∀ y : Site 1, x 0 ≤ y 0 → y 0 ≤ z 0 → y ∈ V

/-- `u(0) ≥ R²` and `u ≤ M R²` on `B_{AR}`. -/
def Tall (u : Site 1 → ℕ∞) (A M R : ℕ) : Prop :=
  ((R ^ 2 : ℕ) : ℕ∞) ≤ u 0 ∧ ∀ x ∈ box 1 (A * R), u x ≤ ((M * R ^ 2 : ℕ) : ℕ∞)

/-- Case (1): there is such a piece without source, in any interval. -/
def growLow (A M R : ℕ) : Set (SStacks 1) :=
  {ω | ∃ V : Set (Site 1), IsInterval V ∧ Tall (odoOn V ω) A M R}

/-- Case (2): there is such a piece with `B_{AR} ⊆ V` and a source `2 1_S`, `S` an interval,
possibly empty. -/
def growHigh (A M R : ℕ) : Set (SStacks 1) :=
  {ω | ∃ V : Set (Site 1), IsInterval V ∧ (↑(box 1 (A * R) : Finset (Site 1)) : Set (Site 1)) ⊆ V ∧
    ∃ S : Finset (Site 1), IsInterval ↑S ∧ Tall (odoOn V (addTwo S ω)) A M R}

/-- Lemma l:grow for the density `ρ`. The local event of the text is the set of pieces; its
translates are the pieces around other points, by `OdoShift`. -/
def LocalGrowth (ρ : ℝ) : Prop :=
  ∀ (r : ℝ≥0) (M : ℕ), 1 ≤ M →
    ((r : ℝ) < ρ → ∃ A : ℕ, 1 ≤ A ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
      pileLaw r (growLow A M R) ≤ ENNReal.ofReal (C * Real.exp (-(c * R)))) ∧
    (ρ < r → ∃ A : ℕ, 1 ≤ A ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
      pileLaw r (growHigh A M R) ≤ ENNReal.ofReal (C * Real.exp (-(c * R))))

/-- The part of l.313-348 which this file uses: proved in `Density/LimitStatements.lean` and after it, from
`HighOdometer` and the concentration. -/
def GrowFromStat : Prop :=
  ∀ ρ ∈ Set.Icc (0 : ℝ) 1, Concentrates 1 (fun _ => parityBits) ρ → LocalGrowth ρ

/-! ### The two inequalities (l.351-364) -/

/-- The odometer of `B_n`, as a real number. -/
noncomputable def uB (n : ℕ) (ω : SStacks 1) (x : Site 1) : ℝ := ((sOdoV 1 (box 1 n) ω x).toNat : ℝ)

/-- The truncated average over `B_n` (l.358). -/
noncomputable def avgB (n : ℕ) (ω : SStacks 1) : ℝ :=
  (∑ x ∈ box 1 n, min 1 (uB n ω x / (n : ℝ) ^ 2)) / (2 * n + 1)

/-- Below `ρ` the sandpile fixates (l.351-356). -/
def FixBelow : Prop :=
  ∀ ρ : ℝ, LocalGrowth ρ → ∀ r : ℝ≥0, (r : ℝ) < ρ → SFixates 1 r

/-- Above `ρ`, with a fixed source, the odometer of `B_n` reaches `c n²` (l.358, first half). -/
def GrowAbove : Prop :=
  ∀ ρ : ℝ, 0 ≤ ρ → LocalGrowth ρ → ∀ r : ℝ≥0, ρ < r → ∃ s : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop,
      pileLaw r {ω | ¬ ∃ x ∈ box 1 n, c * (n : ℝ) ^ 2 ≤ uB n (addTwo (box 1 s) ω) x}
        ≤ ENNReal.ofReal (1 / 4)

/-- The number of particles of `B_n` is at most `(r + 1) (2n + 1)` except with probability
`r / (2n + 1)` (Chebyshev). Then `(G h)_j` is of order `n²`. -/
def CountTail : Prop :=
  ∀ (r : ℝ≥0) (n : ℕ),
    pileLaw r {ω | ((r : ℝ) + 1) * (2 * n + 1) < ∑ x ∈ box 1 n, (ω.1 x : ℝ)}
      ≤ ENNReal.ofReal ((r : ℝ) / (2 * n + 1))

/-- It is at most `M n²` (l.358): `CountTail`, then `Walk1` with `t` of order `n²` at every site. -/
def MaxAbove : Prop :=
  ∀ r : ℝ≥0, ∃ M : ℕ, Tendsto
    (fun n : ℕ => pileLaw r {ω | ∃ x ∈ box 1 n, (M : ℝ) * (n : ℝ) ^ 2 < uB n ω x}) atTop (𝓝 0)

/-- Under fixation the truncated average tends to zero (l.358). -/
def AvgSmall : Prop :=
  ∀ r : ℝ≥0, SFixates 1 r → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ => pileLaw r {ω | ε < avgB n ω}) atTop (𝓝 0)

/-- What the compactness of l.358 gives: an odometer which is at most `M n²` and reaches `c n²`
has a truncated average bounded below. -/
def NoSpike : Prop :=
  ∀ (r : ℝ≥0) (M : ℕ) (c : ℝ), 0 < c → ∃ ε : ℝ, 0 < ε ∧ Tendsto
    (fun n : ℕ => pileLaw r {ω | (∃ x ∈ box 1 n, c * (n : ℝ) ^ 2 ≤ uB n ω x) ∧
      (∀ x ∈ box 1 n, uB n ω x ≤ (M : ℝ) * (n : ℝ) ^ 2) ∧ avgB n ω ≤ ε}) atTop (𝓝 0)

/-- Absolute continuity: adding the fixed source keeps small probabilities small (l.358). -/
def AbsCont : Prop :=
  ∀ r : ℝ≥0, 0 < r → ∀ (s : ℕ) (A : ℕ → Set (SStacks 1)),
    Tendsto (fun n => pileLaw r (A n)) atTop (𝓝 0) →
      Tendsto (fun n => pileLaw r (addTwo (box 1 s) ⁻¹' A n)) atTop (𝓝 0)

/-- The end of the argument (l.270, l.362-364). -/
def IdentSSM1 : Prop :=
  ∀ ρ ∈ Set.Icc (0 : ℝ) 1, Concentrates 1 (fun _ => parityBits) ρ → ρ = rhoCS 1

/-! ### Assembly -/

instance : IsProbabilityMeasure (arrowLaw 1) := by
  constructor
  have h2 : (ENNReal.ofReal (1 / (2 * ((1 : ℕ) : ℝ)))) = 2⁻¹ := by
    rw [Nat.cast_one, mul_one, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  simp only [arrowLaw, h2, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, one_mul, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

instance : IsProbabilityMeasure (arrowMeasure 1) := by
  unfold arrowMeasure; infer_instance

instance (r : ℝ≥0) : IsProbabilityMeasure (pileLaw r) := by
  unfold pileLaw; infer_instance

lemma isSeg_cube (m : ℕ) : IsSeg m (cube 1 m) := by
  refine ⟨0, ?_⟩
  ext x
  simp [ArwDensity.shift]
  exact Iff.rfl

/-- Proposition p:high from the walk lemma, the two statements on the filling and the two facts
of l.139-142. -/
theorem highOdometer_of (hW : Walk1) (hD : WalkDom) (hFin : OdoFinite) (hB : FillBound)
    (hP : FillPhase) (hS : FillSplit) (hU : PhaseSampling) : HighOdometer := by
  obtain ⟨cW, hcW, hW⟩ := hW
  obtain ⟨Ca, C, c, hCa, hC, hc, hB⟩ := hB
  obtain ⟨Cb, hCb, hP⟩ := hP
  refine ⟨max Ca Cb, max C 2, min c (cW / 8), lt_max_of_lt_left hCa,
    lt_max_of_lt_left hC, lt_min hc (by positivity), ?_⟩
  intro m hm h E k hk
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hkA : Ca * (m : ℝ) ^ 2 ≤ k := le_trans (by gcongr; exact le_max_left _ _) hk
  have hkB : Cb * (m : ℝ) ^ 2 ≤ k := le_trans (by gcongr; exact le_max_right _ _) hk
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hkA
  by_cases hall : ∀ j : cube 1 m, (k : ℝ) / 2 ≤ meanVisits 1 (cube 1 m) h j
  · set N : Set (Site 1 → ℕ → Fin 1 × Bool) :=
      {a | ¬ ∀ (V : Finset (Site 1)) (ν : Site 1 → ℕ) (x : Site 1), walkOdo 1 V ν a x ≠ ⊤}
    have hN : arrowMeasure 1 N = 0 := ae_iff.1 hFin
    set F : Set ((cube 1 m → Bool) × (Site 1 → ℕ → Fin 1 × Bool)) :=
      {q | (fun x : cube 1 m =>
        decide (pEta (cube 1 m) (extBits (cube 1 m) q.1) (fun _ => 1, q.2) x = 1)) ∈ E}
    have cover : {a | (∀ x ∈ cube 1 m, (k : ℕ∞) ≤ sOdoV 1 (cube 1 m) (h, a) x) ∧
          etaC (cube 1 m) (h, a) ∈ E}
        ⊆ {a | ¬ Filled (cube 1 m) (half (h, a))}
          ∪ {a | Filled (cube 1 m) (half (h, a)) ∧
              (parOf (cube 1 m) (h, a), restArr (cube 1 m) (h, a)) ∈ F} ∪ N := by
      intro a ha
      by_cases haN : a ∈ N
      · exact Or.inr haN
      refine Or.inl ?_
      by_cases hf : Filled (cube 1 m) (half (h, a))
      · refine Or.inr ⟨hf, ?_⟩
        have haN' : ∀ (V : Finset (Site 1)) (ν : Site 1 → ℕ) (x : Site 1),
            walkOdo 1 V ν a x ≠ ⊤ := not_not.1 haN
        have hfin : ∀ x, fOdo (cube 1 m) (h, a) x ≠ ⊤ := fun x =>
          ne_top_of_le_ne_top (haN' _ _ _) (hD (cube 1 m) (h, a) x).2
        have hfinS : ∀ x, sOdoV 1 (cube 1 m) (h, a) x ≠ ⊤ := fun x =>
          ne_top_of_le_ne_top (haN' _ _ _) (hD (cube 1 m) (h, a) x).1
        have split := hS (cube 1 m) (h, a) hfin hfinS hf
        have e : (fun x : cube 1 m => decide (pEta (cube 1 m)
              (extBits (cube 1 m) (parOf (cube 1 m) (h, a)))
              (fun _ => 1, restArr (cube 1 m) (h, a)) x = 1)) = etaC (cube 1 m) (h, a) := by
          funext x
          unfold etaC
          rw [(split x x.2).2]
        show (fun x : cube 1 m => decide (pEta (cube 1 m)
            (extBits (cube 1 m) (parOf (cube 1 m) (h, a)))
            (fun _ => 1, restArr (cube 1 m) (h, a)) x = 1)) ∈ E
        rw [e]; exact ha.2
      · exact Or.inl hf
    have hF : ((fairBits (cube 1 m)).prod (arrowMeasure 1)) F
        = (gridNet 1 (cube 1 m)).stat parityBits E := hU m hm E
    have mono : C * m * Real.exp (-(c * k / m))
        ≤ max C 2 * m * Real.exp (-(min c (cW / 8) * k / m)) := by
      gcongr
      · exact le_max_left _ _
      · exact min_le_left _ _
    refine (measure_mono cover).trans ((measure_union_le _ _).trans ?_)
    rw [hN, add_zero]
    refine (measure_union_le _ _).trans ?_
    rw [add_comm]
    refine add_le_add ?_ ((hB m hm h k hkA hall).trans (ENNReal.ofReal_le_ofReal mono))
    rw [← hF]
    exact hP m hm h k hkB hall F
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    set w := meanVisits 1 (cube 1 m) h j with hw
    have ht : 0 < (k : ℝ) - w := by linarith
    have cover : {a | (∀ x ∈ cube 1 m, (k : ℕ∞) ≤ sOdoV 1 (cube 1 m) (h, a) x) ∧
          etaC (cube 1 m) (h, a) ∈ E}
        ⊆ {a | ∀ n : ℕ, walkOdo 1 (cube 1 m) h a j = n → (k : ℝ) - w ≤ |(n : ℝ) - w|} := by
      intro a ha n hn
      have h1 : (k : ℕ∞) ≤ n := hn ▸ (ha.1 j j.2).trans (hD (cube 1 m) (h, a) j).1
      have h2 : (k : ℝ) ≤ n := by exact_mod_cast h1
      exact le_trans (by linarith) (le_abs_self _)
    have key := hW m hm (cube 1 m) (isSeg_cube m) h j ((k : ℝ) - w) ht
    simp only [← hw] at key
    have expo : -cW * ((k : ℝ) - w) ^ 2 / (2 * m * (w + ((k : ℝ) - w)))
        ≤ -(min c (cW / 8) * k / m) := by
      rw [add_sub_cancel, neg_mul, neg_div, neg_le_neg_iff]
      have hsq : (k : ℝ) ^ 2 / 4 ≤ ((k : ℝ) - w) ^ 2 := by
        have : (k : ℝ) / 2 ≤ (k : ℝ) - w := by linarith
        nlinarith
      calc min c (cW / 8) * k / m ≤ cW / 8 * k / m := by
            gcongr; exact min_le_right _ _
        _ = cW * ((k : ℝ) ^ 2 / 4) / (2 * m * k) := by field_simp; ring
        _ ≤ cW * ((k : ℝ) - w) ^ 2 / (2 * m * k) := by gcongr
    have last : 2 * Real.exp (-cW * ((k : ℝ) - w) ^ 2 / (2 * m * (w + ((k : ℝ) - w))))
        ≤ max C 2 * m * Real.exp (-(min c (cW / 8) * k / m)) := by
      have h2m : (2 : ℝ) ≤ max C 2 * m := by
        calc (2 : ℝ) = 2 * 1 := (mul_one _).symm
          _ ≤ max C 2 * m := mul_le_mul (le_max_right _ _) hm1 zero_le_one
              (le_trans zero_le_two (le_max_right _ _))
      exact mul_le_mul h2m (Real.exp_le_exp.2 expo) (Real.exp_nonneg _) (by positivity)
    exact (measure_mono cover).trans
      ((key.trans (ENNReal.ofReal_le_ofReal last)).trans le_add_self)

/-- `ρ_stat = ρ` (l.270, l.351-364) from the local growth lemma and the pieces of l.351-362. -/
theorem identSSM1_of (hG : GrowFromStat) (hN : NoSpike) (hF : FixBelow) (hU : GrowAbove)
    (hM : MaxAbove) (hA : AvgSmall) (hC : AbsCont) : IdentSSM1 := by
  intro ρ hρ hc
  have hL := hG ρ hρ hc
  have below := hF ρ hL
  have above : ∀ r : ℝ≥0, ρ < r → ¬ SFixates 1 r := by
    intro r hr hfix
    have hr0 : 0 < r := by exact_mod_cast lt_of_le_of_lt hρ.1 hr
    obtain ⟨s, c, hc0, hg⟩ := hU ρ hρ.1 hL r hr
    obtain ⟨M, hmax⟩ := hM r
    obtain ⟨ε, hε, hsp⟩ := hN r M c hc0
    have t := ((hC r hr0 s _ hmax).add (hC r hr0 s _ (hA r hfix ε hε))).add (hC r hr0 s _ hsp)
    simp only [add_zero] at t
    have hsmall := t.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4) from
      ENNReal.ofReal_pos.2 (by norm_num)))
    obtain ⟨n, h1, h2⟩ := (hg.and hsmall).exists
    set q := addTwo (box 1 s) with hq
    set NG := {ω | ¬ ∃ x ∈ box 1 n, c * (n : ℝ) ^ 2 ≤ uB n (q ω) x} with hNG
    set B1 := {ω | ∃ x ∈ box 1 n, (M : ℝ) * (n : ℝ) ^ 2 < uB n ω x} with hB1
    set B2 := {ω | ε < avgB n ω} with hB2
    set B3 := {ω | (∃ x ∈ box 1 n, c * (n : ℝ) ^ 2 ≤ uB n ω x) ∧
      (∀ x ∈ box 1 n, uB n ω x ≤ (M : ℝ) * (n : ℝ) ^ 2) ∧ avgB n ω ≤ ε} with hB3
    have cover : (Set.univ : Set (SStacks 1)) ⊆ NG ∪ (q ⁻¹' B1 ∪ q ⁻¹' B2 ∪ q ⁻¹' B3) := by
      intro ω _
      by_cases g : ∃ x ∈ box 1 n, c * (n : ℝ) ^ 2 ≤ uB n (q ω) x
      · refine Or.inr ?_
        by_cases m1 : q ω ∈ B1
        · exact Or.inl (Or.inl m1)
        by_cases m2 : q ω ∈ B2
        · exact Or.inl (Or.inr m2)
        exact Or.inr ⟨g, fun x hx => not_lt.1 fun h => m1 ⟨x, hx, h⟩, not_lt.1 m2⟩
      · exact Or.inl g
    have le1 : (1 : ℝ≥0∞) ≤ pileLaw r NG
        + (pileLaw r (q ⁻¹' B1) + pileLaw r (q ⁻¹' B2) + pileLaw r (q ⁻¹' B3)) := by
      rw [← measure_univ (μ := pileLaw r)]
      refine (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
      exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    have le2 := le1.trans (add_le_add h1 h2.le)
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (by norm_num)] at le2
    norm_num at le2
  have bounded : ∀ r : ℝ≥0, SFixates 1 r → (r : ℝ) ≤ ρ := fun r hr =>
    not_lt.1 fun h => above r h hr
  let ρ' : ℝ≥0 := ⟨ρ, hρ.1⟩
  have hbdd : BddAbove {r : ℝ≥0 | SFixates 1 r} :=
    ⟨ρ', fun r hr => by exact_mod_cast bounded r hr⟩
  have h1 : rhoCS 1 ≤ ρ' := csSup_le' fun r hr => by exact_mod_cast bounded r hr
  have h2 : ρ' ≤ rhoCS 1 := le_of_forall_lt_imp_le_of_dense fun r hr =>
    le_csSup hbdd (below r (by exact_mod_cast hr))
  exact congrArg NNReal.toReal (le_antisymm h2 h1)

end ArwPaired
