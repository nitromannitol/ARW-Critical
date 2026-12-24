/-
The statements which give the facts F0 to F5 and F8 about the model, each with its premises.
The two theorems at the end put them together and contain no mathematics: they show that these statements
give `ModelFacts` and `LpBoundsOfFacts`. F6 and F7 are proved in other files
and enter as hypotheses.
-/
import ArwInterface.Facts
import ArwInterface.Fresh
import Mathlib.Probability.Distributions.Uniform

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwInterface

open Process

/-! ### The walk out: every particle jumps until it leaves; sleep instructions are ignored -/

/-- The starting sites of all particles: the sleepers of the first state, then the additions. -/
def startList {n : ℕ} (ξ : dom n → Bool) (X : Fin n → dom n) : List ℕ :=
  (((List.range n).map (· + 1)).filter fun j =>
      if h : pt j ∈ dom n then ξ ⟨pt j, h⟩ else false)
    ++ List.ofFn fun r => ((X r : Site 1) 0).toNat

/-- The direction stacks made from instruction stacks. `modelSig n j k ω` is
`sigOf ω.2.2 j k`. -/
noncomputable def sigOf (ins : Site 1 → ℕ → Instr 1) (j k : ℕ) : ℤ :=
  signOf (ins (pt j) (Nat.nth (fun t => ins (pt j) t ≠ none) k))

/-- One jump of a particle. The state is its position and the number of signs used at each site;
a particle outside `{1, ..., n}` does not move. -/
def walkStep (n : ℕ) (σ : ℕ → ℕ → ℤ) (q : ℕ × (ℕ → ℕ)) : ℕ × (ℕ → ℕ) :=
  if q.1 ∈ Finset.Icc 1 n then
    (((q.1 : ℤ) + σ q.1 (q.2 q.1)).toNat, Function.update q.2 q.1 (q.2 q.1 + 1))
  else q

/-- The walk of a particle started at `x`, when `c` signs have been used. -/
def walkPath (n : ℕ) (σ : ℕ → ℕ → ℤ) (x : ℕ) (c : ℕ → ℕ) (t : ℕ) : ℕ × (ℕ → ℕ) :=
  (walkStep n σ)^[t] (x, c)

/-- The particle leaves. -/
def WalkEnds (n : ℕ) (σ : ℕ → ℕ → ℤ) (x : ℕ) (c : ℕ → ℕ) : Prop :=
  ∃ t, (walkPath n σ x c t).1 ∉ Finset.Icc 1 n

open Classical in
/-- The numbers of signs used after the walk; `c` if the walk does not end. -/
noncomputable def walkAfter (n : ℕ) (σ : ℕ → ℕ → ℤ) (x : ℕ) (c : ℕ → ℕ) : ℕ → ℕ :=
  if h : WalkEnds n σ x c then (walkPath n σ x c (Nat.find h)).2 else c

/-- The numbers of signs used after the particles of `l` have walked one after the other. Each
visit uses one sign, so this is also the number of visits to each site. -/
noncomputable def usedAfter (n : ℕ) (σ : ℕ → ℕ → ℤ) (l : List ℕ) : ℕ → ℕ :=
  l.foldl (fun c x => walkAfter n σ x c) fun _ => 0

/-- All these walks end. -/
def AllWalksEnd (n : ℕ) (σ : ℕ → ℕ → ℤ) (l : List ℕ) : Prop :=
  ∀ (r : ℕ) (h : r < l.length), WalkEnds n σ l[r] (usedAfter n σ (l.take r))

/-- The number of visits to `j` of the particle number `r` of `l`. -/
noncomputable def visits (n : ℕ) (σ : ℕ → ℕ → ℤ) (l : List ℕ) (r j : ℕ) : ℕ :=
  usedAfter n σ (l.take (r + 1)) j - usedAfter n σ (l.take r) j

/-- Direction stacks made of independent fair coins. -/
def coinSig (c : ℕ × ℕ → Bool) (j k : ℕ) : ℤ := if c (j, k) then 1 else -1

/-- The law of the coins. -/
noncomputable def coinLaw : Measure (ℕ × ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ × ℕ => (PMF.uniformOfFintype Bool).toMeasure

/-! ### Statements which are facts of their own -/

/-- Almost surely every list of instructions has infinitely many jumps. -/
def InfiniteJumps : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ᵐ ins ∂insLaw lam, ∀ x : Site 1, {t | ins x t ≠ none}.Infinite

/-- `M_j` is the sum of the signs of all instructions used at `j`; a sleep instruction has sign
`0`. For every sample. -/
def UsedSigns : Prop :=
  ∀ (n j : ℕ) (ω : Sample n),
    ∑ k ∈ Finset.range (modelU n j ω), modelSig n j k ω
      = ∑ c ∈ Finset.range ((final n ω).2.1 (pt j)), signOf (ω.2.2 (pt j) c)

/-- Least action: if the walk out of all particles ends, the run ends and `u_j` is at most the
number of visits to `j` in the walk out. For every sample with infinitely many jumps in each
list. -/
def WalkDom : Prop :=
  ∀ (n : ℕ) (ω : Sample n), (∀ x : Site 1, {t | ω.2.2 x t ≠ none}.Infinite) →
    AllWalksEnd n (sigOf ω.2.2) (startList ω.1 ω.2.1) →
    (∃ t, Done n (run n ω t)) ∧
      ∀ j ∈ Finset.Icc 1 n,
        modelU n j ω ≤ usedAfter n (sigOf ω.2.2) (startList ω.1 ω.2.1) j

/-- On the instruction stacks, walked one after the other, all walks end and the visits of each
particle have the law of the visits of one walk on fresh coins. -/
def WalkLaw : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ (n : ℕ) (ξ : dom n → Bool) (X : Fin n → dom n),
    (∀ᵐ ins ∂insLaw lam, AllWalksEnd n (sigOf ins) (startList ξ X)) ∧
    ∀ (r : ℕ) (h : r < (startList ξ X).length) (j k : ℕ),
      insLaw lam {ins | visits n (sigOf ins) (startList ξ X) r j = k}
        = coinLaw {c | visits n (coinSig c) [(startList ξ X)[r]] 0 j = k}

/-- The simple walk killed outside `{1, ..., n}` ends, and the number of its visits to `j` has
`L^p` norm at most a constant times `G_jj`. -/
def VisitMoments : Prop :=
  ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, ∀ n : ℕ, ∀ x ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n,
    (∀ᵐ c ∂coinLaw, WalkEnds n (coinSig c) x fun _ => 0) ∧
    MemLp (fun c => (visits n (coinSig c) [x] 0 j : ℝ)) (ENNReal.ofReal p) coinLaw ∧
    eLpNorm (fun c => (visits n (coinSig c) [x] 0 j : ℝ)) (ENNReal.ofReal p) coinLaw
      ≤ ENNReal.ofReal (C * G n j j)

/-- `eq:hu` under `π_n`, for the intervals `(k, l]` of `{1, ..., n}`, from the tail bound
contained in `Exponent`. No model. -/
def HuTail : Prop :=
  ∀ lam β : ℝ, 0 < lam → Exponent lam β → ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, ∀ n k l : ℕ,
    k < l → l ≤ n →
    eLpNorm (fun y : dom n → Bool =>
        (ArwHyper.countIn (dom n) (ArwHyper.seg ((k : ℤ) + 1) (l - k)) y : ℝ)
          - ∫ z, (ArwHyper.countIn (dom n) (ArwHyper.seg ((k : ℤ) + 1) (l - k)) z : ℝ)
              ∂firstLaw lam n)
        (ENNReal.ofReal p) (firstLaw lam n)
      ≤ ENNReal.ofReal (C * ((l : ℝ) - k) ^ β)

/-! ### The facts from these statements -/

/-- The run ends almost surely. -/
def TerminatesPiece : Prop := InfiniteJumps → WalkDom → WalkLaw → Terminates

/-- F0. -/
def BasicPiece : Prop :=
  InfiniteJumps → Terminates → ∀ lam : ℝ, 0 < lam → Basic (modelProcess lam)

/-- `eq:balance` alone. -/
def Balance1 (Φ : Process) : Prop :=
  ∀ n : ℕ, ∀ᵐ ω ∂Φ.P n, ∀ i ∈ Finset.Icc 1 n,
    -(1 / 2 : ℝ) * ((Φ.u n (i + 1) ω : ℝ) + Φ.u n (i - 1) ω - 2 * Φ.u n i ω)
      = (Φ.H n i ω : ℝ) + Φ.xi n i ω - Φ.eta n i ω
        + (1 / 2) * ((Φ.M n (i - 1) ω : ℝ) - Φ.M n (i + 1) ω)

/-- F1, first part: conservation of particles at each site. -/
def Balance1Piece : Prop :=
  InfiniteJumps → Terminates → UsedSigns →
    ∀ lam : ℝ, 0 < lam → Balance1 (modelProcess lam)

/-- F1, second part: the formula for `R_i` and for the slopes. Algebra only. -/
def BalancePiece : Prop := ∀ Φ : Process, Basic Φ → Balance1 Φ → Balance Φ

/-- F2. -/
def LawStatesPiece : Prop :=
  InfiniteJumps → Terminates → UncurryLaw → ReadOrder →
    ∀ lam : ℝ, 0 < lam → LawStates lam (modelProcess lam)

/-- F3. -/
def MomentsUPiece : Prop :=
  InfiniteJumps → WalkDom → WalkLaw → VisitMoments →
    ∀ lam : ℝ, 0 < lam → Basic (modelProcess lam) → MomentsU (modelProcess lam)

/-- F4. -/
def CenteredPiece : Prop :=
  FreshSigns → UncurryLaw → SignMean → ReadOrder → InfiniteJumps → UsedSigns →
    ∀ lam : ℝ, 0 < lam → Basic (modelProcess lam) → MomentsU (modelProcess lam) →
      Balance (modelProcess lam) → LawStates lam (modelProcess lam) →
      Centered (modelProcess lam)

/-- F5. -/
def SignMomentsPiece : Prop :=
  FreshSigns → FreshMoments → UncurryLaw → SignMean → ReadOrder → InfiniteJumps → UsedSigns →
    ∀ lam : ℝ, 0 < lam → Basic (modelProcess lam) → MomentsU (modelProcess lam) →
      Centered (modelProcess lam) → SignMoments (modelProcess lam)

/-- F8. -/
def LpPiece : Prop := HuTail → LpBoundsOfFacts

/-! ### These statements are enough -/

theorem modelFacts_of_pieces
    (hJ : InfiniteJumps) (hU : UsedSigns) (hD : WalkDom) (hL : WalkLaw) (hV : VisitMoments)
    (hF : FreshSigns) (hM : FreshMoments) (hC : UncurryLaw) (hS : SignMean) (hR : ReadOrder)
    (pT : TerminatesPiece) (p0 : BasicPiece) (p1a : Balance1Piece) (p1b : BalancePiece)
    (p2 : LawStatesPiece) (p3 : MomentsUPiece) (p4 : CenteredPiece) (p5 : SignMomentsPiece)
    (h6 : ∀ lam : ℝ, 0 < lam → Independence (modelProcess lam))
    (h7 : ∀ lam : ℝ, 0 < lam → Replacement (modelProcess lam)) : ModelFacts := by
  have hT : Terminates := pT hJ hD hL
  refine ⟨hT, fun lam hlam => ?_⟩
  have f0 := p0 hJ hT lam hlam
  have f1 := p1b _ f0 (p1a hJ hT hU lam hlam)
  have f2 := p2 hJ hT hC hR lam hlam
  have f3 := p3 hJ hD hL hV lam hlam f0
  have f4 := p4 hF hC hS hR hJ hU lam hlam f0 f3 f1 f2
  have f5 := p5 hF hM hC hS hR hJ hU lam hlam f0 f3 f4
  exact ⟨f0, f1, f2, f3, f4, f5, h6 lam hlam, h7 lam hlam⟩

theorem lpBounds_of_pieces (hH : HuTail) (p8 : LpPiece) : LpBoundsOfFacts := p8 hH

end ArwInterface
