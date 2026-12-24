/-
The steps of the shape theorem for the point source of the stochastic sandpile. Every statement with
the suffix `W` is the statement of ArwPoint/PiecesB.lean for activated random walk with the law
`wovenMeasure d` in place of `instrMeasure d lam`; what does not depend on the law is used as it is,
with sleep rate `1`.

Definitions of propositions only. A statement with the suffix `Piece` has the form `A → B → X`: it
says that `X` follows from `A` and `B`. Each is proved in the file of its name.
Line numbers "l." are those of results/06-point-source-shape/source.tex at commit 3a349ca743da.
-/
import SandpilePoint.Defs

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped Topology NNReal ENNReal Classical

namespace SandpilePoint

/-! ## The law of the woven lists -/

/-- The law of the woven lists is the image of independent uniform directions. -/
def WovenMapW : Prop :=
  ∀ (d : ℕ) [NeZero d], Measurable (woven (d := d)) ∧
    (arrowMeasure d).map woven = wovenMeasure d

/-- The statement `WovenMapW`, from `WeavePiece`, which has the measurability of the weaving. -/
def WovenMapPiece : Prop := WeavePiece → WovenMapW

/-- A probability; almost every list is woven from its own directions, and every site has infinitely
many of them. -/
def WovenFactsW : Prop :=
  ∀ (d : ℕ) [NeZero d], IsProbabilityMeasure (wovenMeasure d) ∧
    ∀ᵐ ins ∂wovenMeasure d, woven ((arwModel d 1).arrow ins) = ins ∧
      ∀ y, {j | ins y j ≠ none}.Infinite

/-- The directions in the woven lists are independent and uniform: `ArrowPush`. -/
def ArrowPushW : Prop :=
  ∀ (d : ℕ) [NeZero d],
    Measurable ((arwModel d 1).arrow) ∧ (wovenMeasure d).map (arwModel d 1).arrow = arrowMeasure d

/-- The law of the woven lists is the same after a translation: `ShiftInv`, first part. -/
def ShiftInvW : Prop :=
  ∀ (d : ℕ) [NeZero d] (z : Site d),
    MeasurePreserving (fun ins : Site d → ℕ → Instr d => fun y => ins (y + z))
      (wovenMeasure d) (wovenMeasure d)

/-- The law of the woven lists is a probability, its directions are independent and uniform, and it
does not change under a translation. -/
def WovenLawPiece : Prop :=
  WeavePiece → ArrowPush → WovenMapW → WovenFactsW ∧ ArrowPushW ∧ ShiftInvW

/-- The directions left after the filling are independent and uniform (l.686-688). The lists left
after the filling are not woven from the beginning, so the statement is on the directions. -/
def FillFreshW : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (h : Site d → ℕ),
    (∀ᵐ ins ∂wovenMeasure d, ∀ x, odoV d V (h, ins) x ≠ ⊤) →
    MeasurePreserving
      (fun ins => (arwModel d 1).arrow
        (shiftIns d (fun y => (fillOdo d V (h, ins) y).toNat) ins))
      (wovenMeasure d) (arrowMeasure d)

/-- `ShiftFresh` for the directions, cut at the number of directions used by the filling. -/
def FillFreshPiece : Prop :=
  ShiftFresh → WeavePiece → ArrowPush → WovenMapW → WovenFactsW → FillAbelian → FillFreshW

/-- An entry is independent of the events which do not depend on it. -/
def EntryIndepW : Prop :=
  ∀ (d : ℕ) [NeZero d] (y : Site d) (j : ℕ) (A : Set (Site d → ℕ → Instr d)), MeasurableSet A →
    (∀ i i' : Site d → ℕ → Instr d, (∀ x k, ¬ (x = y ∧ k = j) → i x k = i' x k) →
      i ∈ A → i' ∈ A) →
    ∀ S : Set (Instr d),
      wovenMeasure d (A ∩ {i | i y j ∈ S}) = wovenMeasure d A * stepLaw d j S

/-- The independence of one entry, `EntryIndepW`, as `ArwPoint.instr_indep`
(ArwPoint/CapIndep.lean). -/
def EntryIndepPiece : Prop := EntryIndepW

/-- Azuma inequality along a reading, with the number of jumps read as the clock
(l.1106-1113). -/
def ReadAzumaW : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ next : (Site d → ℕ → Instr d) → ℕ → Site d × ℕ,
    IsReading next → ∀ (V : Finset (Site d)) (g : Site d → Instr d → ℝ), (∀ x, g x none = 0) →
    (∀ x, ∑ e : Fin d × Bool, g x (some e) = 0) → ∀ b : ℝ, 0 < b → (∀ x v, |g x v| ≤ b) →
    (∀ x ∉ V, ∀ v, g x v = 0) → ∀ (n N : ℕ) (t : ℝ), 0 < t → 1 ≤ N →
    wovenMeasure d {ω |
        t ≤ |∑ i ∈ Finset.range n, g (next ω i).1 (ω (next ω i).1 (next ω i).2)| ∧
        ((Finset.range n).filter fun i =>
          (next ω i).1 ∈ V ∧ ω (next ω i).1 (next ω i).2 ≠ none).card ≤ N}
      ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * b ^ 2 * N)))

/-- The inequality `ReadAzumaW`, as in ArwPoint/ReadAzuma.lean: an entry read for the first time is
a sleep attempt or uniform. -/
def ReadAzumaPiece : Prop := ReadAzumaW

/-! ## The bound on the occupied sites and `p:grow` for the woven lists -/

/-- `ModelFacts` for the woven lists. -/
def ModelFactsW : Prop := ∀ (d : ℕ) [NeZero d], 1 ≤ d → ModelFacts (wovenModel d)

/-- The facts about the woven model, `ModelFactsW`. Measurability is in ArwPoint/EventMeas.lean. -/
def ModelFactsPiece : Prop := WovenFactsW → ArrowPushW → ModelFactsW

/-- Proposition `high` (l.667-676) for the woven lists. -/
def HighW : Prop := ∀ (d : ℕ) [NeZero d], 1 ≤ d → HighFor (wovenModel d)

/-- `HighW`, carried over from the sandpile along the weaving. -/
def HighWPiece : Prop := WeavePiece → SOdoBasics → WovenMapW → HighSSM → HighW

/-- The hypotheses of `Pde` hold outside countably many exponentially small sets (l.786-822). -/
def CondListW : Prop := ∀ (d : ℕ) [NeZero d], 2 ≤ d → CondListFor (wovenModel d)

/-- Proposition `grow` for the woven lists. -/
def GrowW : Prop := ∀ (d : ℕ) [NeZero d], 2 ≤ d → Grow (wovenModel d)

/-! ## The killed odometer, `p:killed_conv` (l.1070-1172) -/

/-- Stabilizations of finite sets are finite almost surely. -/
def BoxFiniteW : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ (V : Finset (Site d)) (h : Site d → ℕ),
    ∀ᵐ ins ∂wovenMeasure d,
      (∀ y, {j | ins y j ≠ none}.Infinite) ∧ ∀ x, odoV d V (h, ins) x ≠ ⊤

/-- Stabilizations of finite sets are almost surely finite: `BoxFiniteW`. -/
def BoxFinitePiece : Prop := WalkConc → JumpsLeWalk → ArrowPushW → WovenFactsW → BoxFiniteW

/-- The global upper bound, `l:global_bound` (l.1078-1104). -/
def GlobalBoundW : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ K : ℕ, 1 ≤ K →
    ExpSmall (wovenMeasure d) fun R => {ins | ∃ n : ℕ, n < (R + 1) ^ d ∧
      ∃ x ∈ nbox (0 : Site d) (K * R),
        ¬ (arwModel d 1).jumps (nbox (0 : Site d) (K * R)) (Pi.single 0 n) ins x
          ≤ (⌊2 * (n : ℝ) * greenAt d (nbox (0 : Site d) (K * R)) 0 x + (R : ℝ) ^ 2⌋₊ : ℕ∞)}

/-- The global upper bound `GlobalBoundW`. -/
def GlobalBoundPiece : Prop :=
  GreenBasic → WalkConc → JumpsLeWalk → ArrowPushW → WovenFactsW → GlobalBoundW

/-- The direction noise of the point source vanishes (l.1106-1113). -/
def GlobalNoiseW : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ K : ℕ, 1 ≤ K →
    ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ C0 ε : ℝ, 0 < ε →
      ExpSmall (wovenMeasure d) fun R => {ins | ∃ n : ℕ, n < (R + 1) ^ d ∧
        let u := fun x =>
          ((arwModel d 1).jumps (nbox (0 : Site d) (K * R)) (Pi.single 0 n) ins x).toNat
        (∑ x ∈ nbox (0 : Site d) (K * R), (u x : ℝ)) ≤ C0 * (R : ℝ) ^ (d + 2) ∧
          ε < |stepSum ((arwModel d 1).arrow ins) (K * R) R u φ|}

/-- The direction noise of the point source vanishes: `GlobalNoiseW`. -/
def GlobalNoisePiece : Prop := ReadAzumaW → ReadStab → BoxFiniteW → GlobalNoiseW

/-- Compactness and the limit equation on one box away from the source (l.1130-1140). -/
def KilledBoxW : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ K : ℕ, 1 ≤ K →
    ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 < ρ → Concentrates d (wovenModel d).nu ρ →
    ∀ (x0 : E d) (A : ℝ), 0 < A → (∃ i, 2 * A < |x0 i|) → ∀ M : ℝ, 1 ≤ M →
    ∃ T : ℕ → ℕ → Set (Site d → ℕ → Instr d), (∀ i, ExpSmall (wovenMeasure d) (T i)) ∧
    ∀ (R n : ℕ → ℕ) (ins : ℕ → Site d → ℕ → Instr d), Tendsto R atTop atTop → (∀ k, 1 ≤ R k) →
      (∀ i, ∀ᶠ k in atTop, ins k ∉ T i (R k)) →
      (∀ k x, odoV d (nbox (0 : Site d) (K * R k)) (Pi.single 0 (n k), ins k) x ≠ ⊤) →
      (∀ᶠ k in atTop, ∀ y : Site d, (∀ i, |(y i : ℝ) / R k - x0 i| ≤ 2 * A) →
        ((((arwModel d 1).jumps (nbox (0 : Site d) (K * R k)) (Pi.single 0 (n k)) (ins k) y).toNat
          : ℕ) : ℝ) ≤ M * (R k : ℝ) ^ 2) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ U ηb : E d → ℝ,
        TendstoLocallyUniformlyOn (fun k x => interp (fun z =>
            (((arwModel d 1).jumps (nbox (0 : Site d) (K * R (ψ k))) (Pi.single 0 (n (ψ k)))
              (ins (ψ k)) z).toNat : ℝ)) (R (ψ k)) x / (R (ψ k) : ℝ) ^ 2) U atTop (boxE x0 A) ∧
        ContinuousOn U (boxE x0 A) ∧ (∀ x ∈ boxE x0 A, 0 ≤ U x) ∧
        (∀ x ∈ boxE x0 A, x ∉ openCube d K → U x = 0) ∧
        Measurable ηb ∧ (∀ x, ηb x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ φ : E d → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ boxE x0 A →
          Tendsto (fun k => (∑ y ∈ nbox (0 : Site d) (K * R (ψ k)),
              (if (arwModel d 1).occ (nbox (0 : Site d) (K * R (ψ k))) (Pi.single 0 (n (ψ k)))
                (ins (ψ k)) y then (1 : ℝ) else 0) * φ (scaled (R (ψ k)) y))
                / (R (ψ k) : ℝ) ^ d) atTop (𝓝 (∫ x, ηb x * φ x))) ∧
        ∀ᵐ x : E d, x ∈ boxE x0 A → ηb x = if 0 < U x then ρ else 0

/-- Compactness on one box, `KilledBoxW`. The part of `ShiftInv` on the odometers is used with sleep
rate `1`. -/
def KilledBoxPiece : Prop :=
  InterpProps → EtaLimit → WovenFactsW → ShiftInvW → ShiftInv → KilledTupleC → StabCongr →
    CondListW → CompactC → PdeC → KilledBoxW

/-- Diagonal extraction over countably many boxes. -/
def KilledCompactW : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ K : ℕ, 1 ≤ K →
    ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 < ρ → Concentrates d (wovenModel d).nu ρ →
    ∃ T : ℕ → ℕ → Set (Site d → ℕ → Instr d), (∀ i, ExpSmall (wovenMeasure d) (T i)) ∧
    ∀ (R n : ℕ → ℕ) (ins : ℕ → Site d → ℕ → Instr d), Tendsto R atTop atTop → (∀ k, 1 ≤ R k) →
      (∀ k, n k < (R k + 1) ^ d) → (∀ i, ∀ᶠ k in atTop, ins k ∉ T i (R k)) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ U ηb : E d → ℝ,
        KilledLim d 1 K ρ (fun k => R (ψ k)) (fun k => n (ψ k)) (fun k => ins (ψ k)) U ηb

/-- The passage from one box to countably many: `KilledCompactW`. -/
def KilledCompactPiece : Prop :=
  KilledBoxW → GlobalBoundW → GreenSumsC → BoxFiniteW → KilledCompactW

/-- Proposition `killed_conv` for the woven lists. -/
def KilledW : Prop := ∀ (d : ℕ) [NeZero d], 2 ≤ d → KilledConv (wovenModel d)

/-- `KilledW`, from the convergence of the killed odometer on boxes and the uniqueness of its limit.
-/
def KilledPiece : Prop :=
  WovenFactsW → GlobalBoundW → GreenSumsC → GlobalNoiseW → BoxFiniteW → TestC2 → DiagExtract →
    KilledCompactW → KilledEqC → SingularUniqueC → KilledW

/-! ## Pairs, barrier and empty paths (l.975-1062) -/

/-- Expected mass balance, `e:cap_bal` (l.982). -/
def CapBalanceW : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ (V : Finset (Site d)) (K : ℕ)
    (h : Site d → ℕ), (∀ x ∉ V, h x = 0) → ∀ x ∈ V,
    capRW d V K h x
      = h x + (∑ e : Fin d × Bool, capMW d V K h (nbr x e)) / (2 * d) - capMW d V K h x

/-- The mass balance `CapBalanceW`: every entry has probability `0` or the same probability for each
direction. -/
def CapBalancePiece : Prop := CapStabC → EntryIndepW → WovenFactsW → CapBalanceW

/-- Lemma `pair` (l.985-996) for the sandpile. The text takes an even truncation `K`; here `K` is
any positive number. -/
def CapPairW : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ (V : Finset (Site d)) (K : ℕ), 1 ≤ K →
    ∀ (h : Site d → ℕ) (x : Site d) (e : Fin d × Bool), x ∈ V → nbr x e ∈ V →
      1 / (2 * d) / K * capMW d V K h x
        ≤ capRW d V K h x + capRW d V K h (nbr x e)

/-- The lemma on a pair of sites, `CapPairW`, from the stabilization lemmas and the independence of
the entries. -/
def CapPairPiece : Prop := CapStabC → EntryIndepW → WovenFactsW → CapPairW

/-- `e:DK_prob` (l.1018). -/
def DKProbW : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∃ C : ℝ, ∃ c1 : ℝ, 0 < c1 ∧
    ∀ K : ℕ, 2 ≤ K → ∀ x : Site d,
      wovenMeasure d (DKEvent d K x)
        ≤ ENNReal.ofReal (C * K * Real.exp (-c1 * (K : ℝ) ^ ((3 : ℝ) / 2)))

/-- The probability bound `DKProbW`, from the mass balance, the lemma on pairs and the barrier. -/
def DKProbPiece : Prop :=
  CapStabC → WovenFactsW → CapBalanceW → CapPairW → CapBarrier → DKProbW

/-- Step 1 of `p:empty_path` (l.1038-1050): a long empty path is covered by local events at dyadic
scales. `K s z` is the event at scale `2^s R0` about `z`, of radius `b s`. -/
def CoverW : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → Grow (wovenModel d) →
    ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 < ρ → Concentrates d (wovenModel d).nu ρ →
    ∃ A : ℕ, 2 ≤ A ∧ ∃ c8 : ℝ, 0 < c8 ∧ ∃ C8 : ℝ, ∃ R0min : ℕ, ∀ R0 : ℕ, R0min ≤ R0 →
      let b : ℕ → ℕ := fun j => 4 * (R0 ^ 4 + 2 + A * (2 ^ j * R0))
      ∃ Kev : ℕ → Site d → Set (Site d → ℕ → Instr d),
        (∀ j z, DependsOn (nbox z (b j)) (Kev j z)) ∧
        (∀ j z, wovenMeasure d (Kev j z)
          ≤ ENNReal.ofReal (C8 * Real.exp (-c8 * (2 ^ j * R0 : ℕ)))) ∧
        ∀ (H l : ℕ) (x0 : Site d), 4 * (R0 ^ 4 + 2) ≤ H →
          ∀ᵐ ins ∂wovenMeasure d,
            LongEmptyPath (wovenModel d) (1 / (16 * (A : ℝ) ^ 2)) H l x0 ins →
            ∃ Γ : List (Site d), Γ.IsChain Adj ∧ Γ.head? = some x0 ∧
              (∃ xe, Γ.getLast? = some xe ∧ ∃ i, (l : ℤ) ≤ |xe i - x0 i|) ∧
              ∀ x ∈ Γ, ∃ (j : ℕ) (z : Site d), x ∈ nbox z (b j) ∧ ins ∈ Kev j z

/-- A long empty path is covered by local events at dyadic scales: `CoverW`. -/
def CoverPiece : Prop :=
  WovenFactsW → DKProbW → DKDetC → BoxFiniteW → SubStab → ShiftInvW → ShiftInv →
    KilledTupleC → StabCongr → CoverW

/-- The sum over chains of independent events (l.1056-1062). -/
def PeierlsW : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ A : ℕ, 2 ≤ A → ∀ c8 : ℝ, 0 < c8 →
    ∀ C8 : ℝ, ∀ R0min : ℕ, ∃ R0 : ℕ, R0min ≤ R0 ∧ 2 ≤ R0 ∧
    let b : ℕ → ℕ := fun j => 4 * (R0 ^ 4 + 2 + A * (2 ^ j * R0))
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ Kev : ℕ → Site d → Set (Site d → ℕ → Instr d),
      (∀ j z, DependsOn (nbox z (b j)) (Kev j z)) →
      (∀ j z, wovenMeasure d (Kev j z)
        ≤ ENNReal.ofReal (C8 * Real.exp (-c8 * (2 ^ j * R0 : ℕ)))) →
      ∀ (l : ℕ) (x0 : Site d), 1 ≤ l →
        wovenMeasure d {ins | ∃ ch : List (Site d × ℕ), ch ≠ [] ∧
            (∀ q ∈ ch, ins ∈ Kev q.2 q.1) ∧
            ch.Pairwise (fun q q' => Disjoint (nbox q.1 (b q.2)) (nbox q'.1 (b q'.2))) ∧
            (∀ q ∈ ch.head?, x0 ∈ nbox q.1 (3 * b q.2)) ∧
            ch.IsChain (fun q q' => supNorm (q.1 - q'.1) ≤ 3 * b q.2 + 3 * b q'.2 + 1) ∧
            l ≤ 7 * (ch.map fun q => b q.2).sum}
          ≤ ENNReal.ofReal (C * Real.exp (-c * l))

/-- The sum over chains of independent events, `PeierlsW`, for the law of the woven lists. -/
def PeierlsPiece : Prop := WovenFactsW → PeierlsW

/-- Proposition `empty_path` for the woven lists. -/
def EmptyPathW : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → EmptyPath (wovenModel d)

/-- Proposition `empty_path` for the woven lists, from the covering, a disjoint chain and the sum
over chains. -/
def EmptyPathPiece : Prop := CoverW → VitaliChainC → PeierlsW →
    ∀ (d : ℕ) [NeZero d], 1 ≤ d → Grow (wovenModel d) → EmptyPath (wovenModel d)

/-! ## Finiteness and the main theorem (l.1070-1213) -/

/-- The point-source stabilization on `ℤ^d` is finite almost surely and confined to a box
(l.1072-1076). `K` is the box, so that stabilizations of larger boxes agree. -/
def FiniteW : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d →
    ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 < ρ → Concentrates d (wovenModel d).nu ρ →
    ∀ n : ℕ, ∀ᵐ ins ∂wovenMeasure d,
    ∃ L : ℕ, ∀ W : Finset (Site d), nbox (0 : Site d) L ⊆ W →
      ∀ x, odoV d W (Pi.single 0 n, ins) x = odoV d (nbox (0 : Site d) L) (Pi.single 0 n, ins) x ∧
        odoV d (nbox (0 : Site d) L) (Pi.single 0 n, ins) x ≠ ⊤

/-- The point-source stabilization of the whole lattice is almost surely finite: `FiniteW`. -/
def FinitePiece : Prop :=
  EmptyPathW → WalkConc → GreenBasic → JumpsLeWalk → ArrowPushW → BoxFiniteW → PathOut → NoExit →
    FiniteW

/-- The inner ball near the origin (l.1181-1189). -/
def SmallBallW : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
    ∃ b : ℝ, 0 < b ∧ ∀ b' : ℝ, 0 < b' → b' ≤ b → ExpSmall (wovenMeasure d) fun R =>
      {ins | ∃ n : ℕ, R ^ d ≤ n ∧ n < (R + 1) ^ d ∧
        ∃ x : Site d, (supNorm x : ℝ) ≤ b' * R / 2 ∧
          (arwModel d 1).jumps (nbox (0 : Site d) ⌊b' * R⌋₊) (Pi.single 0 n) ins x = 0}

/-- The sites of a small box about the origin all see a jump: `SmallBallW`. -/
def SmallBallPiece : Prop :=
  WovenFactsW → WalkConc → GreenBasic → GreenPointwise → FillAbelian → FillFreshW → ArrowPushW →
    WalkMono → BoxFiniteW → SmallBallW

/-- A long path of jumps through an empty annulus where the killed odometer is small has
exponentially small probability (l.1195-1205). -/
def NoCrossW : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 < ρ →
    Concentrates d (wovenModel d).nu ρ → ∀ r1 r2 : ℝ, critRad d ρ < r1 → r1 < r2 →
    ∀ K : ℕ, 2 * critRad d ρ + 4 < K → r2 < K →
    ExpSmall (wovenMeasure d) fun R => {ins | ∃ n : ℕ, R ^ d ≤ n ∧ n < (R + 1) ^ d ∧
      ∃ y : Site d, r2 * R ≤ ‖toE d y‖ ∧
        (0 < partCount d (Pi.single 0 n, ins) (fun z =>
              (odoV d (nbox (0 : Site d) (K * R)) (Pi.single 0 n, ins) z).toNat) y
          ∨ 1 ≤ (arwModel d 1).jumps (nbox (0 : Site d) (K * R)) (Pi.single 0 n) ins y)}

/-- No particle crosses an annulus outside the critical radius: `NoCrossW`. -/
def NoCrossPiece : Prop :=
  WovenFactsW → EmptyPathW → KilledW → ProfileSolvesC → PathOut → BoxFiniteW → NoCrossW

/-- Theorem `main` for the woven lists (l.1178-1213). -/
def MainW : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 < ρ →
    Concentrates d (wovenModel d).nu ρ → MainFor d (wovenMeasure d) (visited d) (jumps d) ρ

/-- The theorem for the woven lists, from the statements above. -/
def MainPiece : Prop :=
  WovenFactsW → FiniteW → SmallBallW → NoCrossW → KilledW → ProfileSolvesC → NoExit → BoxFiniteW →
    MainW

/-! ## Back to the sandpile -/

/-- The point source of the sandpile and of the walk on the woven lists have the same odometer of
jumps, and for `n ≥ 1` the same visited sites. -/
def ReadBackW : Prop :=
  ∀ (d : ℕ) [NeZero d] (n : ℕ) (a : Site d → ℕ → Fin d × Bool),
    (∀ x, jumps d n (woven a) x = sOdometer d (sSource d n a) x) ∧
    (1 ≤ n → visited d n (woven a) = sVisited d n a) ∧ (sVisited d 0 a).Finite

/-- `ReadBackW`, from `WeavePiece`. There is no premise of finiteness: the values `⊤` agree. -/
def ReadBackPiece : Prop := WeavePiece → ReadBackW

/-- The theorem for the woven lists gives the theorem for the sandpile. -/
def MainBackPiece : Prop :=
  WovenMapW → ReadBackW → ∀ (d : ℕ) [NeZero d] (ρ : ℝ),
    MainFor d (wovenMeasure d) (visited d) (jumps d) ρ →
      MainFor d (arrowMeasure d) (sVisited d) (fun n ins => sOdometer d (sSource d n ins)) ρ

end SandpilePoint
