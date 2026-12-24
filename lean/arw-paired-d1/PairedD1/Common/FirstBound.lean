/-
Signed sampling on the line and the first bound for the number fluctuations.

The signed system with a source, the shift of the two stacks and the tree law `lawTree` are in
`Common/Source.lean`. Every statement that is deterministic is stated on the set `SolEnv` of
environments, which `SolAE` says has full measure.
-/

import PairedD1.Common.LimitSteps
import PairedD1.Common.Source
import PairedD1.Common.Main

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-! ### The signed system with a source (lines 296-318, 393-408) -/

/-- Every system on every interval has a least solution. No condition on the arrows at index
zero, so it also has full measure under `P^tree`. -/
def SolEnv (ω : LineEnv) : Prop :=
  ∀ (u : ℤ) (m : ℕ) (t : Fin m → ℤ), ∃ z, IsLeast {z | (lineZ m).Super (restr u m ω) t z} z

/-- Under `P^L` the arrows at index zero point left and every signed number of left jumps is
reached; with `SolAE` this is `GoodAE`. -/
def PinnedAE (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ᵐ ω ∂lawLeft lam, (∀ s : ℤ, ω.1 s 0 = false) ∧
    ∀ s δ : ℤ, ∃ q : ℤ, ω.1 s q = false ∧ count (ω.1 s) {false} q = δ

/-- `sam:least` (lines 308-318) under `P^L` and under `P^tree`. The input `LeastOnLine` is proved
in the shared part. -/
def SolAE (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → (∀ᵐ ω ∂lawLeft lam, SolEnv ω) ∧ ∀ n : ℕ, ∀ᵐ ω ∂lawTree lam n, SolEnv ω

def OutMeas : Prop :=
  ∀ (h : ℤ → ℤ) (u : ℤ) (m : ℕ) (a c : ℤ),
    (Measurable fun ω => outS h ω u m a c) ∧ (Measurable fun ω => zsolS h ω u m a c) ∧
      Measurable fun ω => respS h ω u m a c

/-- `respS` is inputs minus outputs, the empty interval included. -/
def RespOut : Prop :=
  ∀ (h : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ),
    respS h ω u m a c
      = (((a - (outS h ω u m a c).1 : ℤ) : ℝ), ((c - (outS h ω u m a c).2 : ℤ) : ℝ))

/-- Lines 405-406: nondecreasing in both inputs. -/
def MonoSol : Prop :=
  ∀ ω, SolEnv ω → ∀ (h : ℤ → ℤ) (u : ℤ) (m : ℕ) (a a' c c' : ℤ), a ≤ a' → c ≤ c' →
    ∀ k ≤ m, cutR h ω u m a c k ≤ cutR h ω u m a' c' k ∧
      cutL h ω u m a c k ≤ cutL h ω u m a' c' k

/-- Lines 405-408: the restriction to an interval is its least solution at its actual inputs. -/
def RestrictionSol : Prop :=
  ∀ ω, SolEnv ω → ∀ (h : ℤ → ℤ) (u : ℤ) (m : ℕ) (a c : ℤ) (k k' : ℕ), k ≤ k' → k' ≤ m →
    outS h ω (u + k) (k' - k) (cutR h ω u m a c k) (cutL h ω u m a c k')
      = (cutL h ω u m a c k, cutR h ω u m a c k')

/-- Minimality among supersolutions (line 405) for two adjacent blocks: if each block is solved
at inputs not below what the other sends, the outputs of the whole are not larger. -/
def GlueSol : Prop :=
  ∀ ω, SolEnv ω → ∀ (h : ℤ → ℤ) (u : ℤ) (k l : ℕ) (a c x z : ℤ),
    (outS h ω u k a z).2 ≤ x → (outS h ω (u + k) l x c).1 ≤ z →
    (outS h ω u (k + l) a c).1 ≤ (outS h ω u k a z).1 ∧
      (outS h ω u (k + l) a c).2 ≤ (outS h ω (u + k) l x c).2

/-! ### Zero source: means and errors (lines 404-416) -/

/-- `scale:eq:zero` (line 410) and conservation (lines 406-407). No condition on the arrows. -/
def ZeroSol : Prop :=
  ∀ ω, SolEnv ω → ∀ (u : ℤ) (n : ℕ),
    0 ≤ (respS 0 ω u n 0 0).1 ∧ 0 ≤ (respS 0 ω u n 0 0).2 ∧
    (respS 0 ω u n 0 0).1 + (respS 0 ω u n 0 0).2 ≤ n ∧
    (u = 0 → (respS 0 ω 0 n 0 0).1 + (respS 0 ω 0 n 0 0).2 = (cnt (termBits ω n) : ℝ))

/-! ### The tree law and the sampler (lines 320-356) -/

/-- The tree law is a probability, and `P^L` is at most `n + 1` times it (line 455). -/
def TreeProb (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ n : ℕ, IsProbabilityMeasure (lawTree lam n) ∧
    ∀ E : Set LineEnv, lawLeft lam E ≤ ((n : ℝ≥0∞) + 1) * lawTree lam n E

/-- The site `1 + i` of `seg 1 n`. -/
def segSite (n : ℕ) (i : Fin n) : seg 1 n :=
  ⟨fun _ => 1 + (i.1 : ℤ), Finset.mem_map.2 ⟨1 + (i.1 : ℤ), Finset.mem_Ico.2
    ⟨by omega, by have := i.2; omega⟩, rfl⟩⟩

/-- The finite law on the sites `1, ..., n`: the law of the terminal pattern of the line under the
bits of the model (the wired law of the walk, the stationary law of the sandpile chain). -/
noncomputable def lineStat (lam : Model) (n : ℕ) (y : seg 1 n → Bool) : ℝ :=
  ((lineZ n).stat (lam.all (Fin n))).real {x : Fin n → Bool | x = fun i => y (segSite n i)}

/-- The probability under `lineStat` that the count in `I` differs from `m` by more than `a`. -/
noncomputable def tailS (lam : Model) (n : ℕ) (I : Finset (Site 1)) (m a : ℝ) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : seg 1 n → Bool => a < |(countIn (seg 1 n) I y : ℝ) - m|),
    lineStat lam n y

/-- `π_n` of a set of patterns, read on `Fin n`. -/
noncomputable def piFin (lam : Model) (n : ℕ) (A : Set (Fin n → Bool)) : ℝ :=
  open Classical in
  ∑ y ∈ Finset.univ.filter (fun y : seg 1 n → Bool => (fun i => y (segSite n i)) ∈ A),
    lineStat lam n y

/-- `sam:map` (lines 328-347) at zero source on the line: the terminal bits under the tree law
have the law `π_n`. -/
def SamplerPi (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ (n : ℕ) (A : Set (Fin n → Bool)),
    (lawTree lam n).real {ω | termBits ω n ∈ A} = piFin lam n A

/-- Lines 320-326: on the sites `1, ..., n` the tree law is the law of the two stacks conditioned on
the event that the arrows at index zero have no directed cycle. `n = 0`: both are the one point. -/
def TreeSelected (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ n : ℕ,
    Measure.map (restr 0 n) (lawTree lam n) = (lineZ n).lawF (lam.all _)

/-- Lines 349-352 at zero input (used at lines 764-766): the terminal bits have the law `π_n`, and
given them each sleeper at the site `i` leaves through the left end with probability
`1 - i / (n + 1)` and through the right end otherwise, independently. -/
def ZeroJoint (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ n : ℕ, 1 ≤ n → ∀ x : Fin n → Bool, ∀ θ₁ θ₂ : ℝ,
    ∫ ω in {ω | termBits ω n = x},
        Real.exp (θ₁ * (respS 0 ω 0 n 0 0).1 + θ₂ * (respS 0 ω 0 n 0 0).2) ∂lawTree lam n
      = piFin lam n {x} * ∏ i : Fin n, if x i = true then
          (1 - ((i.1 : ℝ) + 1) / (n + 1)) * Real.exp θ₁ + ((i.1 : ℝ) + 1) / (n + 1) * Real.exp θ₂
        else 1

/-! ### Ordinary walks and the change of source (lines 349-354, 458, 764) -/

/-- Departure counts of the ordinary walks on `1, ..., n` with the source `v`, which may have
both signs. -/
noncomputable def walkQ (n : ℕ) (v : ℤ → ℤ) (ω : LineEnv) : Fin n → ℤ :=
  (lineZ n).qsol (restr 0 n ω).1 fun i => v (1 + i.1)

/-- The same as a function of the site, zero outside `1, ..., n`. -/
noncomputable def walkAt (n : ℕ) (v : ℤ → ℤ) (ω : LineEnv) (x : ℤ) : ℤ :=
  if h : 1 ≤ x ∧ x ≤ (n : ℤ) then walkQ n v ω ⟨(x - 1).toNat, by omega⟩ else 0

/-- `R_v` of line 353: shift both stacks at every site by its departure count. -/
noncomputable def walkR (n : ℕ) (v : ℤ → ℤ) (ω : LineEnv) : LineEnv :=
  (fun x k => ω.1 x (walkAt n v ω x + k), fun x k => ω.2 x (walkAt n v ω x + k))

/-- The signed exit counts to the left and to the right. -/
noncomputable def exitsW (n : ℕ) (v : ℤ → ℤ) (ω : LineEnv) : ℤ × ℤ :=
  (count (ω.1 1) {false} (walkAt n v ω 1), count (ω.1 n) {true} (walkAt n v ω n))

/-- Line 353: `R_v` preserves the tree law. -/
def WalkPreserve (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ (n : ℕ) (v : ℤ → ℤ),
    MeasurePreserving (walkR n v) (lawTree lam n) (lawTree lam n) ∧
      (Measurable (walkQ n v)) ∧ Measurable (exitsW n v)

/-- Line 353: `R_v R_w = R_{v+w}` with additive counts, and walks from a nonnegative source have
nonnegative exits. -/
def WalkAdd (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂lawTree lam n, ∀ v w : ℤ → ℤ,
    walkR n (v + w) ω = walkR n w (walkR n v ω) ∧
    exitsW n (v + w) ω = exitsW n v ω + exitsW n w (walkR n v ω) ∧
    ((∀ x, 0 ≤ v x) → 0 ≤ (exitsW n v ω).1 ∧ 0 ≤ (exitsW n v ω).2)

/-- Line 353: the walks with source `v` are removed from the source and inputs, and each signed
exit count changes by that of the walks. -/
def WalkChange (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂lawTree lam n,
    ∀ (h h' v : ℤ → ℤ) (a c a' c' : ℤ),
      (∀ i : Fin n, srcAt h 0 n a c i = v (1 + i.1) + srcAt h' 0 n a' c' i) →
      respS h ω 0 n a c = respS h' (walkR n v ω) 0 n a' c' + ((a : ℝ) - a', (c : ℝ) - c')
        - (((exitsW n v ω).1 : ℝ), ((exitsW n v ω).2 : ℝ))

/-- The walks from a nonnegative source leave independently; from the site `i` to the left with
probability `1 - i / (n + 1)` (line 766). -/
def WalkMGF (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ n : ℕ, 1 ≤ n → ∀ v : ℤ → ℤ, (∀ x, 0 ≤ v x) → ∀ θ₁ θ₂ : ℝ,
    ∫ ω, Real.exp (θ₁ * (exitsW n v ω).1 + θ₂ * (exitsW n v ω).2) ∂lawTree lam n
      = ∏ i ∈ Finset.Icc 1 n, ((1 - (i : ℝ) / (n + 1)) * Real.exp θ₁
          + (i : ℝ) / (n + 1) * Real.exp θ₂) ^ (v i).toNat

/-- Hoeffding's inequality for the exit counts, line 766. -/
def WalkHoeffding (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ n : ℕ, 1 ≤ n → ∀ v : ℤ → ℤ, (∀ x, 0 ≤ v x) → ∀ M : ℝ,
    (∑ i ∈ Finset.Icc 1 n, (v i : ℝ)) ≤ M → ∀ s : ℝ, 0 ≤ s →
      lawTree lam n {ω | s < |((exitsW n v ω).1 : ℝ)
          - ∑ i ∈ Finset.Icc 1 n, (v i : ℝ) * (1 - (i : ℝ) / (n + 1))|}
        ≤ ENNReal.ofReal (2 * Real.exp (-(2 * s ^ 2 / M))) ∧
      lawTree lam n {ω | s < |((exitsW n v ω).2 : ℝ)
          - ∑ i ∈ Finset.Icc 1 n, (v i : ℝ) * ((i : ℝ) / (n + 1))|}
        ≤ ENNReal.ofReal (2 * Real.exp (-(2 * s ^ 2 / M)))

/-- `a` walkers at the first site and `c` at the last one; they add if `n = 1`. -/
def endSrc (n : ℕ) (a c : ℤ) : ℤ → ℤ := fun x =>
  (if x = 1 then a else 0) + (if x = (n : ℤ) then c else 0)

/-- Bernstein's inequality for walks from the two ends, line 458. -/
def WalkBernstein (𝓜 : Set Model) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ lam : Model, lam ∈ 𝓜 → ∀ n : ℕ, 1 ≤ n → ∀ (a c : ℕ) (t : ℝ), 1 ≤ t →
    lawTree lam n {ω | C * (Real.sqrt (t * (a + c) / (n + 1)) + t)
        < |((exitsW n (endSrc n a c) ω).1 : ℝ) - (a * n + c) / (n + 1)|}
      ≤ ENNReal.ofReal (2 * Real.exp (-t)) ∧
    lawTree lam n {ω | C * (Real.sqrt (t * (a + c) / (n + 1)) + t)
        < |((exitsW n (endSrc n a c) ω).2 : ℝ) - (a + c * n) / (n + 1)|}
      ≤ ENNReal.ofReal (2 * Real.exp (-t))

/-! ### The crude bound (lines 449-464) -/

/-- `scale:le:coarse` under the tree law, with a source with values `0`, `1`. -/
def CoarseTree (𝓜 : Set Model) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ lam : Model, lam ∈ 𝓜 → ∀ n : ℕ, 1 ≤ n → ∀ h : ℤ → ℤ,
    (∀ i, 0 ≤ h i ∧ h i ≤ 1) → ∀ (a c : ℤ) (t : ℝ), 1 ≤ t →
      lawTree lam n {ω | (n : ℝ)
          + C * (Real.sqrt (t * (|(a : ℝ)| + |(c : ℝ)|) / (n + 1)) + t)
            < bigger (residS h ω 0 n a c)}
        ≤ ENNReal.ofReal (C * Real.exp (-t))

/-- The same under `P^L`. -/
def CoarseLeft (𝓜 : Set Model) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ lam : Model, lam ∈ 𝓜 → ∀ n : ℕ, 1 ≤ n → ∀ h : ℤ → ℤ,
    (∀ i, 0 ≤ h i ∧ h i ≤ 1) → ∀ (a c : ℤ) (t : ℝ), 1 ≤ t →
      lawLeft lam {ω | (n : ℝ)
          + C * (Real.sqrt (t * (|(a : ℝ)| + |(c : ℝ)|) / (n + 1)) + t)
            < bigger (residS h ω 0 n a c)}
        ≤ ENNReal.ofReal (C * (n + 1) * Real.exp (-t))

/-! ### What the change of origins uses (lines 353, 410, 449, 458, 764-768) -/

/-- `scale:eq:zero` (line 410) under the tree law. -/
def NeedZeroBound (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂lawTree lam n,
    0 ≤ (respS 0 ω 0 n 0 0).1 ∧ 0 ≤ (respS 0 ω 0 n 0 0).2 ∧
      (respS 0 ω 0 n 0 0).1 + (respS 0 ω 0 n 0 0).2 ≤ n

/-- The change of source by ordinary walks (lines 353, 458 and 764-768): a source `h` with
values `0`, `1` is removed by a map that preserves the tree law, and the two exit counts `W` of
the walks are near their means. -/
def NeedSourceChange (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ n : ℕ, 1 ≤ n → ∀ h : ℤ → ℤ, (∀ i, 0 ≤ h i ∧ h i ≤ 1) →
    ∃ (R : LineEnv → LineEnv) (W : LineEnv → ℤ × ℤ),
      MeasurePreserving R (lawTree lam n) (lawTree lam n) ∧ Measurable W ∧
      (∀ᵐ ω ∂lawTree lam n, ∀ a c : ℤ,
        respS h ω 0 n a c = respS 0 (R ω) 0 n a c - (((W ω).1 : ℝ), ((W ω).2 : ℝ))) ∧
      (∀ᵐ ω ∂lawTree lam n, 0 ≤ (W ω).1 ∧ 0 ≤ (W ω).2 ∧ (W ω).1 + (W ω).2 ≤ n) ∧
      ∀ s : ℝ, 0 ≤ s →
        lawTree lam n {ω | s < |((W ω).1 : ℝ)
            - ∑ i ∈ Finset.Icc 1 n, (h i : ℝ) * (1 - (i : ℝ) / (n + 1))|}
          ≤ ENNReal.ofReal (2 * Real.exp (-(2 * s ^ 2 / n))) ∧
        lawTree lam n {ω | s < |((W ω).2 : ℝ)
            - ∑ i ∈ Finset.Icc 1 n, (h i : ℝ) * ((i : ℝ) / (n + 1))|}
          ≤ ENNReal.ofReal (2 * Real.exp (-(2 * s ^ 2 / n)))

/-- `scale:le:coarse` (line 449) under `P^L`, with a source with values `0`, `1`. A weak form:
it is used at bounded lengths only. -/
def NeedCoarse (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ h : ℤ → ℤ,
    (∀ i, 0 ≤ h i ∧ h i ≤ 1) → ∀ (a c : ℤ) (t : ℝ), 1 ≤ t →
      lawLeft lam {ω | C * (n + Real.sqrt (t * (|(a : ℝ)| + |(c : ℝ)|)) + t)
          < bigger (respS h ω 0 n a c
              - (((a : ℝ) - c) / (n + 1), ((c : ℝ) - a) / (n + 1)))}
        ≤ ENNReal.ofReal (C * (n + 1) ^ 2 * Real.exp (-t))

/-! ### Boxes of inputs (lines 466-530) -/

/-- `Q_m = A m ^ β`. -/
noncomputable def Qs (β A : ℝ) (m : ℕ) : ℝ := A * (m : ℝ) ^ β

/-- The exponential moment of the error at zero input at the scale `v`. -/
noncomputable def momS (lam : Model) (n : ℕ) (v : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (Real.exp (errS lam ω 0 n 0 0 / v)) ∂lawLeft lam

/-- `scale:eq:ind`, line 467. -/
def IndHyp (lam : Model) (β A : ℝ) (N : ℕ) : Prop := ∀ m, 1 ≤ m → m ≤ N → momS lam m (Qs β A m) ≤ 2

/-- Some integer input pair of the box of radius `r` about `p` has error above `thr`. -/
def boxBad (lam : Model) (u : ℤ) (m : ℕ) (p : ℝ × ℝ) (r thr : ℝ) : Set LineEnv :=
  {ω | ∃ a c : ℤ, |(a : ℝ) - p.1| ≤ r ∧ |(c : ℝ) - p.2| ≤ r ∧ thr < errS lam ω u m a c}

/-- The estimate about the origin at one length, lines 486. -/
def OriginPow (lam : Model) (β A C0 : ℝ) (n : ℕ) : Prop :=
  ∀ t : ℝ, 1 ≤ t → lawLeft lam (boxBad lam 0 n 0 (t * bigD (Qs β A) n) (C0 * t * Qs β A n))
    ≤ ENNReal.ofReal (Real.exp (-t))

/-- Step 3, lines 488-501: an estimate about the origin moves to other boxes. -/
def MoveBox (𝓜 : Set Model) : Prop :=
  ∃ Cm : ℝ, 0 < Cm ∧ ∀ lam : Model, lam ∈ 𝓜 → ∀ β : ℝ, 1 / 2 < β → β < 1 →
    ∀ C0 : ℝ, 1 ≤ C0 → ∀ B : ℝ, 1 ≤ B → ∃ A1 : ℝ, 1 ≤ A1 ∧ ∀ A : ℝ, A1 ≤ A → ∀ n : ℕ, 1 ≤ n →
      OriginPow lam β A C0 n → ∀ (t : ℝ) (p : ℝ × ℝ), 1 ≤ t →
        |p.1| ≤ B * ((n : ℝ) ^ 2 + t * bigD (Qs β A) n) → |p.2| ≤ B * ((n : ℝ) ^ 2 + t * bigD (Qs β A) n) →
        lawLeft lam (boxBad lam 0 n p (B * t * bigD (Qs β A) n)
            (Cm * C0 * (t + Real.log (2 + B)) * Qs β A n))
          ≤ ENNReal.ofReal (Real.exp (-t))

/-- Step 7, lines 517: the bounded lengths. -/
def SmallLengths (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ β : ℝ, 1 / 2 < β → β < 1 → ∀ C0 θ : ℝ, 1 ≤ C0 → 0 < θ → θ < 1 →
    ∃ A1 : ℝ, 1 ≤ A1 ∧ ∀ A : ℝ, A1 ≤ A → ∀ n : ℕ, 1 ≤ n → (n : ℝ) < 2 / θ → OriginPow lam β A C0 n

/-- Steps 1 and 7, lines 503-528: the induction step about the origin. -/
def OriginStep (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ β : ℝ, 1 / 2 < β → β < 1 → ∃ θ C0 A1 : ℝ,
    0 < θ ∧ θ < 1 ∧ 1 ≤ C0 ∧ 1 ≤ A1 ∧ ∀ A : ℝ, A1 ≤ A → ∀ N n : ℕ, IndHyp lam β A N →
      2 / θ ≤ (n : ℝ) → n ≤ N → (∀ r, 1 ≤ r → r < n → OriginPow lam β A C0 r) →
      OriginPow lam β A C0 n

/-- `scale:le:uniform`, lines 472-481. -/
def Uniform (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ β : ℝ, 1 / 2 < β → β < 1 → ∃ C1 : ℝ, 0 < C1 ∧ ∀ B : ℝ, 1 ≤ B →
    ∃ A1 : ℝ, 1 ≤ A1 ∧ ∀ A : ℝ, A1 ≤ A → ∀ N : ℕ, IndHyp lam β A N → ∀ n : ℕ, 1 ≤ n → n ≤ N →
      ∀ (t : ℝ) (p : ℝ × ℝ), 1 ≤ t →
        |p.1| ≤ B * ((n : ℝ) ^ 2 + t * bigD (Qs β A) n) → |p.2| ≤ B * ((n : ℝ) ^ 2 + t * bigD (Qs β A) n) →
        lawLeft lam (boxBad lam 0 n p (B * t * bigD (Qs β A) n)
            (C1 * (t + Real.log (2 + B)) * Qs β A n))
          ≤ ENNReal.ofReal (Real.exp (-t))

/-- The "one-sided comparison" `scale:eq:oneside`, lines 503-512, for both responses. -/
def OneSide : Prop :=
  ∀ ω, SolEnv ω → ∀ (h : ℤ → ℤ) (u : ℤ) (n r : ℕ) (a a' c c' : ℤ), r ≤ n → a ≤ a' → c ≤ c' →
    (∀ v ∈ [cutL h ω u n a c r, cutL h ω u n a' c' r],
      (respS h ω u n a' c').1 - (respS h ω u n a c).1
        ≤ (respS h ω u r a' v).1 - (respS h ω u r a v).1) ∧
    (∀ v ∈ [cutR h ω u n a c (n - r), cutR h ω u n a' c' (n - r)],
      (respS h ω u n a' c').2 - (respS h ω u n a c).2
        ≤ (respS h ω (u + (n - r : ℕ)) r v c').2 - (respS h ω (u + (n - r : ℕ)) r v c).2)

/-! ### Cuts, gluing and the stronger moment (lines 533-600) -/

/-- The cut `s_i` of `1, ..., N` into `K` intervals. -/
def cutAt (N K i : ℕ) : ℕ := i * N / K

/-- The deterministic pair `p_{i+1}` of lines 549-553 for the interval `(s_i, s_{i+1}]`. -/
noncomputable def centre (lam : Model) (N K i : ℕ) : ℝ × ℝ :=
  (((N - cutAt N K i : ℕ) + 1) * (gmean lam (N - cutAt N K i) - gmean lam N),
    ((cutAt N K (i + 1) : ℝ) + 1) * (fmean lam (cutAt N K (i + 1)) - fmean lam N))

/-- The maximizing lengths: the induction hypothesis together with `Q_N ≤ 2 N`, which holds at
every record (line 544). -/
def Record (lam : Model) (β A : ℝ) (N : ℕ) : Prop := IndHyp lam β A N ∧ Qs β A N ≤ 2 * N

/-- `scale:le:boxes`, lines 557-572. The power `b` is `3`. The second clause is allowed for
`t ≤ 100 log (2 + K)` without the bound by `N / Q_N` (line 612). -/
def Boxes (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ β : ℝ, 1 / 2 < β → β < 1 → ∃ C : ℝ, 0 < C ∧
    (∀ K : ℕ, 2 ≤ K → ∃ (A1 : ℝ) (N0 : ℕ), ∀ A : ℝ, A1 ≤ A → ∀ N : ℕ, N0 ≤ N →
      Record lam β A N → ∀ t : ℝ, 1 ≤ t →
        lawLeft lam {ω | ∃ a c : ℤ, |(a : ℝ)| ≤ bigD (Qs β A) N ∧ |(c : ℝ)| ≤ bigD (Qs β A) N ∧ ∃ i < K,
            C * (K : ℝ) ^ 3 * t * bigD (Qs β A) N
              < bigger (((cutR 0 ω 0 N a c (cutAt N K i) : ℝ),
                  (cutL 0 ω 0 N a c (cutAt N K (i + 1)) : ℝ)) - centre lam N K i)}
          ≤ ENNReal.ofReal (Real.exp (-t))) ∧
    (∀ H : ℝ, 1 ≤ H → ∃ C2 : ℝ, 0 < C2 ∧ ∀ K : ℕ, 2 ≤ K →
      ∃ (A1 : ℝ) (N0 : ℕ), ∀ A : ℝ, A1 ≤ A → ∀ N : ℕ, N0 ≤ N → Record lam β A N →
        ∀ i < K, ∀ t v : ℝ, 1 ≤ t → (t ≤ H * N / Qs β A N ∨ t ≤ 100 * Real.log (2 + K)) → 1 ≤ v →
          lawLeft lam (boxBad lam (cutAt N K i) (cutAt N K (i + 1) - cutAt N K i)
              (centre lam N K i) (C * (K : ℝ) ^ 3 * t * bigD (Qs β A) N + bigD (Qs β A) N)
              (C2 * Qs β A (cutAt N K (i + 1) - cutAt N K i)
                * (v + Real.log (2 + K) + Real.log (2 + t))))
            ≤ ENNReal.ofReal (Real.exp (-v)))

/-- `scale:eq:linear`, lines 574-585, as algebra: the block `i` has the inputs `R i`, `L (i+1)`
and the outputs `L i`, `R (i+1)`. It serves every source (line 869). -/
def GlueLinear : Prop :=
  ∀ (K : ℕ) (s : ℕ → ℕ), s 0 = 0 → (∀ i < K, s i ≤ s (i + 1)) → ∀ R L : ℕ → ℝ,
    let N : ℝ := s K
    let P : ℕ → ℝ := fun x => 1 - x / (N + 1)
    let m : ℕ → ℝ := fun i => (s (i + 1) - s i : ℕ)
    let u : ℕ → ℝ := fun i => R i - L i - (R i - L (i + 1)) / (m i + 1)
    let v : ℕ → ℝ := fun i => L (i + 1) - R (i + 1) - (L (i + 1) - R i) / (m i + 1)
    R 0 - L 0 - (R 0 - L K) / (N + 1) = ∑ i ∈ Finset.range K, (P (s i) * u i + P (s (i + 1) + 1) * v i) ∧
    L K - R K - (L K - R 0) / (N + 1)
      = ∑ i ∈ Finset.range K, ((1 - P (s i)) * u i + (1 - P (s (i + 1) + 1)) * v i)

/-- `scale:le:UI`, lines 587-592. -/
def StrongMoment (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ β : ℝ, 1 / 2 < β → β < 1 → ∃ (M A1 : ℝ) (N0 : ℕ),
    ∀ A : ℝ, A1 ≤ A → ∀ N : ℕ, N0 ≤ N → Record lam β A N → momS lam N (Qs β A N / 2) ≤ ENNReal.ofReal M

/-! ### Averaging (lines 604-624) -/

/-- The average of the responses over the integer inputs of `[0, W] ^ 2`. -/
noncomputable def avgS (h : ℤ → ℤ) (ω : LineEnv) (n W : ℕ) : ℝ × ℝ :=
  ((∑ a ∈ Finset.range (W + 1), ∑ c ∈ Finset.range (W + 1), (respS h ω 0 n a c).1) / (W + 1) ^ 2,
    (∑ a ∈ Finset.range (W + 1), ∑ c ∈ Finset.range (W + 1), (respS h ω 0 n a c).2) / (W + 1) ^ 2)

/-- `scale:le:average`, lines 606-612. -/
def AverageClose (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ β : ℝ, 1 / 2 < β → β < 1 → ∀ ε : ℝ, 0 < ε → ∃ δ0 : ℝ, 0 < δ0 ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ0 → ∃ (A1 : ℝ) (N0 : ℕ), ∀ A : ℝ, A1 ≤ A → ∀ N : ℕ, N0 ≤ N →
      Record lam β A N →
        (∫ ω, ((avgS 0 ω N ⌊δ * bigD (Qs β A) N⌋₊).1 - (respS 0 ω 0 N 0 0).1) ^ 2 ∂lawLeft lam
          ≤ (ε * Qs β A N) ^ 2) ∧
        ∫ ω, ((avgS 0 ω N ⌊δ * bigD (Qs β A) N⌋₊).2 - (respS 0 ω 0 N 0 0).2) ^ 2 ∂lawLeft lam
          ≤ (ε * Qs β A N) ^ 2

/-! ### Revealing the intervals (lines 626-690; run again at lines 1256-1262) -/

/-- The product space: coordinates before `i` from `x`, the coordinate `i` from `y`, those after
`i` from `z`. -/
def splice {K : ℕ} {S : Fin K → Type*} (i : Fin K) (x y z : ∀ j, S j) : ∀ j, S j :=
  fun j => if j < i then x j else if j = i then y j else z j

/-- The two-copy variance bound of Step 6 (lines 682-689): independent coordinates revealed in
order, with for each step a measure-preserving change `τ i` of the coordinates still hidden. -/
def RevealVar : Prop :=
  ∀ (K : ℕ) (S : Fin K → Type) [∀ i, MeasurableSpace (S i)] (μ : ∀ i, Measure (S i))
    [∀ i, IsProbabilityMeasure (μ i)] (f : (∀ i, S i) → ℝ), Measurable f →
    (∃ M : ℝ, ∀ x, |f x| ≤ M) → ∀ τ : Fin K → (∀ i, S i) → ∀ i, S i,
    (∀ i, MeasurePreserving (τ i) (Measure.pi μ) (Measure.pi μ)) →
    (∀ i x x', (∀ j, i < j → x j = x' j) → ∀ j, i < j → τ i x j = τ i x' j) →
    ∫ x, (f x - ∫ y, f y ∂Measure.pi μ) ^ 2 ∂Measure.pi μ
      ≤ ∑ i, ∫ w, (max 0 (f (splice i w.1 w.1 (τ i w.2.2)) - f (splice i w.1 w.2.1 w.2.2))) ^ 2
          ∂(Measure.pi μ).prod ((Measure.pi μ).prod (Measure.pi μ))

/-- Step 5, lines 657-665: the right response when the future lies to the right. `σ` is the old
sample and `σ'` the new one; they have the same past, and the old future is the translate of the
new one. -/
def StepRight : Prop :=
  ∀ (h : ℤ → ℤ) (σ σ' W : LineEnv), SolEnv σ → SolEnv σ' → SolEnv W →
    ∀ (s m l : ℕ), 1 ≤ m → ∀ (E : ℤ), 1 ≤ E → ∀ (e : ℝ × ℝ) (a c Δ : ℤ),
    let n := s + m + l
    let d : ℤ := -(4 * (m + 1) * E)
    let j : ℤ := -(10 * E)
    (∀ x y : ℤ, respS h σ' (s + m : ℕ) l (x + d - j) (y + Δ)
      = respS h W (s + m : ℕ) l x y + (-(j : ℝ), (j : ℝ))) →
    let ai := cutR h σ 0 n a c s
    let ci := cutL h σ 0 n a c (s + m)
    (∀ x : ℤ, 0 < x → x ≤ (s : ℤ) → σ.1 x = σ'.1 x ∧ σ.2 x = σ'.2 x) →
    (∀ x : ℤ, (s + m : ℕ) < x → x ≤ (n : ℤ) → σ.1 x = W.1 x ∧ σ.2 x = W.2 x) →
    bigger (residS h σ s m ai ci - e) ≤ E → bigger (residS h σ' s m ai (ci + d) - e) ≤ E →
    (respS h σ 0 n a c).2 - 10 * E ≤ (respS h σ' 0 n a (c + Δ)).2

/-- Step 4, lines 668-676: the left response when the future lies to the left. -/
def StepLeft : Prop :=
  ∀ (h : ℤ → ℤ) (σ σ' W : LineEnv), SolEnv σ → SolEnv σ' → SolEnv W →
    ∀ (s m l : ℕ), 1 ≤ m → ∀ (E : ℤ), 1 ≤ E → ∀ (e : ℝ × ℝ) (a c Δ : ℤ),
    let n := s + m + l
    let j : ℤ := 10 * E
    let d : ℤ := -(4 * (m + 1) * E) - ((s : ℤ) - 1) * j
    (∀ x y : ℤ, respS h σ' 0 s (x + d - j) (y + Δ)
      = respS h W 0 s x y + (-(j : ℝ), (j : ℝ))) →
    let ai := cutR h σ 0 n a c s
    let ci := cutL h σ 0 n a c (s + m)
    |Δ - d - s * j| ≤ (m + 1) * E →
    (∀ x : ℤ, 0 < x → x ≤ (s : ℤ) → σ.1 x = W.1 x ∧ σ.2 x = W.2 x) →
    (∀ x : ℤ, (s + m : ℕ) < x → x ≤ (n : ℤ) → σ.1 x = σ'.1 x ∧ σ.2 x = σ'.2 x) →
    bigger (residS h σ s m ai ci - e) ≤ E →
    bigger (residS h σ' s m (ai + (Δ - j)) ci - e) ≤ E →
    (respS h σ 0 n a c).1 - 10 * E ≤ (respS h σ' 0 n (a + (d - j)) c).1

/-- The good event of lines 643-647 for one sample and the block `(s, s+m]`: the actual inputs of
the block lie within `r` of `p` for all exterior inputs of `[0, W] ^ 2`, and the errors of the
block about `e` are at most `E` on the enlarged box. -/
def GoodBlock (h : ℤ → ℤ) (σ : LineEnv) (n s m : ℕ) (E : ℤ) (p : ℝ × ℝ) (r : ℝ) (e : ℝ × ℝ)
    (W : ℕ) : Prop :=
  (∀ a ∈ Finset.Icc (0 : ℤ) W, ∀ c ∈ Finset.Icc (0 : ℤ) W,
    bigger (((cutR h σ 0 n a c s : ℝ), (cutL h σ 0 n a c (s + m) : ℝ)) - p) ≤ r) ∧
  ∀ a c : ℤ, |(a : ℝ) - p.1| ≤ r + 6 * (m + 1) * E → |(c : ℝ) - p.2| ≤ r + 6 * (m + 1) * E →
    bigger (residS h σ s m a c - e) ≤ E

/-- The largest deviation of the responses from `h0` over the integer inputs of `[-D, D] ^ 2`. -/
noncomputable def supDev (h : ℤ → ℤ) (σ : LineEnv) (n D : ℕ) (h0 : ℝ × ℝ) : ℝ :=
  ⨆ x : Finset.Icc (-(D : ℤ)) D × Finset.Icc (-(D : ℤ)) D,
    bigger (respS h σ 0 n x.1.1 x.2.1 - h0)

/-- The conditional variance estimate of `scale:le:variance` with all its terms, for any source.
The constant `4000` is a safe one and `Cs` is numerical. -/
def VarBound (𝓜 : Set Model) : Prop :=
  ∃ Cs : ℝ, 0 < Cs ∧ ∀ lam : Model, lam ∈ 𝓜 → ∀ (h : ℤ → ℤ) (n K : ℕ) (s : ℕ → ℕ), s 0 = 0 → s K = n →
    (∀ i < K, s i < s (i + 1)) → ∀ (E : ℕ → ℤ), (∀ i < K, 1 ≤ E i) → ∀ (W D : ℕ) (t : ℝ), 1 ≤ t →
    ∀ (p : ℕ → ℝ × ℝ) (r : ℝ) (e : ℕ → ℝ × ℝ) (h0 : ℝ × ℝ) (q M : ℝ), 0 ≤ q → 0 ≤ M →
    (∀ i < K, Cs * ((n + 1) * Real.sqrt (30 * t * E i) + n * t)
      ≤ ((s (i + 1) - s i : ℕ) + 1) * E i) →
    (∀ i < K, (W : ℤ) + 30 * (n + 1) * E i ≤ D) →
    (∀ i < K, lawLeft lam {σ | ¬ GoodBlock h σ n (s i) (s (i + 1) - s i) (E i) (p i) r (e i) W}
      ≤ ENNReal.ofReal q) →
    ∫⁻ σ, ENNReal.ofReal (supDev h σ n D h0 ^ 4) ∂lawLeft lam ≤ ENNReal.ofReal (M ^ 4) →
    ∫ σ, ((avgS h σ n W).1 - ∫ τ, (avgS h τ n W).1 ∂lawLeft lam) ^ 2 ∂lawLeft lam
      + ∫ σ, ((avgS h σ n W).2 - ∫ τ, (avgS h τ n W).2 ∂lawLeft lam) ^ 2 ∂lawLeft lam
      ≤ ∑ i ∈ Finset.range K, 4000 * ((E i : ℝ) ^ 2
          + ((n + 1) * E i / (W + 1)) ^ 2 * M ^ 2 + Real.sqrt (q + Real.exp (-t)) * M ^ 2)

/-- `scale:le:variance`, lines 626-631. -/
def VarSmall (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ β : ℝ, 1 / 2 < β → β < 1 → ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ ε : ℝ, 0 < ε →
    ∃ (A1 : ℝ) (N0 : ℕ), ∀ A : ℝ, A1 ≤ A → ∀ N : ℕ, N0 ≤ N → Record lam β A N →
      ∫ ω, ((avgS 0 ω N ⌊δ * bigD (Qs β A) N⌋₊).1
            - ∫ ω', (avgS 0 ω' N ⌊δ * bigD (Qs β A) N⌋₊).1 ∂lawLeft lam) ^ 2 ∂lawLeft lam
        + ∫ ω, ((avgS 0 ω N ⌊δ * bigD (Qs β A) N⌋₊).2
            - ∫ ω', (avgS 0 ω' N ⌊δ * bigD (Qs β A) N⌋₊).2 ∂lawLeft lam) ^ 2 ∂lawLeft lam
        ≤ ε * Qs β A N ^ 2

/-! ### The norm along all lengths (lines 533-546, 692-695) -/

/-- Lines 692-694: no record at a large constant. -/
def NoRecord (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ β : ℝ, 1 / 2 < β → β < 1 → ∃ A1 : ℝ, ∀ A : ℝ, A1 ≤ A → ∀ N : ℕ, 1 ≤ N →
    Record lam β A N → momS lam N (Qs β A N) < 2

/-- Lines 540-546: if no constant works, there are records with arbitrarily large constants. -/
def Records (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ β : ℝ, 1 / 2 < β → β < 1 →
    (¬ ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n → momS lam n (Qs β A n) ≤ 2) →
    ∀ A0 : ℝ, ∃ A : ℝ, A0 ≤ A ∧ ∃ N : ℕ, 1 ≤ N ∧ Record lam β A N ∧ momS lam N (Qs β A N) = 2

/-- `scale:eq:finalnorm`, line 695. -/
def FinalNorm (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ β : ℝ, 1 / 2 < β → β < 1 →
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n → momS lam n (Qs β A n) ≤ 2

/-! ### The return to the stationary law (lines 697-721) -/

/-- Lines 699-706: on patterns with a sleeper in the right half, all arrows at index zero point
left with probability at least `1 / (2 (n + 1))`. The site of `i` is `i + 1`. -/
def BackArrow (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ (n : ℕ) (A : Set (Fin n → Bool)),
    (∀ x ∈ A, ∃ i : Fin n, x i = true ∧ n ≤ 2 * (i.1 + 1)) →
    (lawTree lam n).real {ω | termBits ω n ∈ A} ≤ 2 * (lawLeft lam).real {ω | termBits ω n ∈ A}

/-- Line 706: no sleeper in the right half is rare. -/
def EmptyHalf (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ n : ℕ,
    piFin lam n {x | ∀ i : Fin n, n ≤ 2 * (i.1 + 1) → x i = false} ≤ (lam.bits.real {s | s 0 = false}) ^ (n / 2)

/-- Line 711, the reverse comparison (used again at line 839). -/
def ReturnIneq (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ (n : ℕ), 1 ≤ n → ∀ A : Set (Fin n → Bool),
    piFin lam n A ≤ 2 * (lawLeft lam).real {ω | termBits ω n ∈ A} + (lam.bits.real {s | s 0 = false}) ^ (n / 2)

/-- `scale:eq:count`, lines 713-717. -/
def CountBound (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ β : ℝ, 1 / 2 < β → β < 1 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : ℕ → ℝ,
    (∀ n, 0 ≤ k n ∧ k n ≤ n) ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 1 ≤ t →
      piFin lam n {x | t * (n : ℝ) ^ β < |(cnt x : ℝ) - k n|} ≤ C * Real.exp (-(c * t))

/-! ### Restriction (lines 358-376) -/

/-- The bits of the block that starts after `s` sites. -/
def block {n : ℕ} (s m : ℕ) (x : Fin n → Bool) : Fin m → Bool :=
  fun k => if h : s + k.1 < n then x ⟨s + k.1, h⟩ else false

/-- The inequality of measures of line 362, on events. Empty pieces are allowed. -/
def BlockProduct (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ (h : ℕ) (s : ℕ → ℕ), s 0 = 0 → (∀ i < h, s i ≤ s (i + 1)) →
    ∀ E : (i : ℕ) → Set (Fin (s (i + 1) - s i) → Bool),
      piFin lam (s h) {x | ∀ i < h, block (s i) (s (i + 1) - s i) x ∈ E i}
        ≤ (∏ i ∈ Finset.range h, (((s (i + 1) - s i : ℕ) : ℝ) + 1)) / (s h + 1)
          * ∏ i ∈ Finset.range h, piFin lam (s (i + 1) - s i) (E i)

/-! ### The first bound (lines 382-388, 719-721) -/

end ArwHyper
