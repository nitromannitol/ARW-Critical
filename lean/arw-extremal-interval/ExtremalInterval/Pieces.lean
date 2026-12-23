/-
`AnswerNoAtRateHalf` in steps: definitions and statements only, no proofs.

A name ending in `Claim` is a statement. A name `p...` is a step: a claim together with the claims
which its proof takes. Line numbers are those of
`supplementary/stationary-state/extremal-interval.tex`. The sites `1, ..., n` of the text are the
coordinates `0, ..., n - 1`.
-/
import ExtremalInterval.Statements

open MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace ArwExtremal

open ArwDensity ArwMonotonicity

/-! ## Deterministic facts on runs (l.56-65, l.129-145) -/

/-- The stacks seen from the site `m`. -/
def shiftI (m : ℤ) (I : Instrs) : Instrs := fun x i => I (fun k => x k + m) i

/-- A site of `V` is visited if and only if an instruction is used there in some legal run (l.133-135). -/
def VisitsOdoClaim : Prop :=
  ∀ (V : Finset (Site 1)) (I : Instrs) (z : Site 1 → ℕ), ∀ x ∈ V,
    Visits V I z x ↔ odoV 1 V (z, I) x ≠ 0

/-- More particles and a larger domain visit more (l.135-139). -/
def MonoClaim : Prop :=
  ∀ (V W : Finset (Site 1)) (I : Instrs) (z z' : Site 1 → ℕ), V ⊆ W → (∀ x, z x ≤ z' x) →
    ∀ x, Visits V I z x → Visits W I z' x

/-- Translation of an interval, of its input and of the stacks. -/
def TranslateClaim : Prop :=
  ∀ (n : ℕ) (m : ℤ) (I : Instrs) (z : Site 1 → ℕ) (x : Site 1),
    Visits (cube 1 n) (shiftI m I) z x ↔
      Visits (shift 1 (site m) (cube 1 n)) I (fun y => z (y - site m)) (x + site m)

/-- `X_n ≤ n` (l.151) and the first gluing inequality (2.1), for all stacks. -/
def XGlueClaim : Prop :=
  (∀ (n : ℕ) (I : Instrs), Xn n I ≤ n) ∧
  ∀ (m n : ℕ) (I : Instrs), Xn (m + n) I ≤ Xn m I + Xn n (shiftI m I)

/-! ## The law of the stacks (l.44-52, l.129-132, l.150-156) -/

def MeasurableClaim : Prop := ∀ n : ℕ, Measurable (Xn n) ∧ Measurable (Yn n)

/-- The law is a probability, every translation preserves it, and the unit translation is ergodic. -/
def LawClaim : Prop :=
  ∀ lam : ℝ, 0 < lam → IsProbabilityMeasure (instrMeasure lam) ∧
    (∀ m : ℤ, MeasurePreserving (shiftI m) (instrMeasure lam) (instrMeasure lam)) ∧
    Ergodic (shiftI 1) (instrMeasure lam)

/-- Stabilization on a finite interval terminates, for all inputs at once (l.129-132). -/
def StabilizeClaim : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ n : ℕ, ∀ᵐ I ∂instrMeasure lam, ∀ z : Site 1 → ℕ, Supported (cube 1 n) z →
    ∃ l, Legal 1 (cube 1 n) (z, I) l ∧ ∀ x ∈ cube 1 n, actives ((runList 1 (z, I) l).1 x) = 0

/-! ## Jump counts and least action (l.171-190), in numbers of instructions

`h x` is a number of instructions of the stack at `x`. The jumps among them are the jump count `u_x`
of the text, and `asleep` is the text's `ε_x`: the last of the `h x` instructions is a sleep. -/

/-- Particles sent to `x` by the first `h y` instructions of its neighbours `y`. -/
def arrivals (I : Instrs) (h : Site 1 → ℕ) (x : Site 1) : ℕ :=
  ∑ y ∈ Finset.univ.image (nbr x), jumpsTo 1 (0, I) y x (h y)

/-- `1` if the last of the first `h x` instructions at `x` is a sleep. -/
def asleep (I : Instrs) (h : Site 1 → ℕ) (x : Site 1) : ℕ :=
  if 0 < h x ∧ I x (h x - 1) = none then 1 else 0

/-- Exact balance of particles after a legal run. -/
def BalanceClaim : Prop :=
  ∀ (V : Finset (Site 1)) (I : Instrs) (z : Site 1 → ℕ) (l : List (Site 1)), Legal 1 V (z, I) l →
    ∀ x, count ((runList 1 (z, I) l).1 x) + jumpsOut 1 (z, I) x (l.count x)
      = z x + arrivals I (fun y => l.count y) x

/-- After a stabilizing run a site holds a particle exactly if its last instruction was a sleep. -/
def StableQuotaClaim : Prop :=
  ∀ (V : Finset (Site 1)) (I : Instrs) (z : Site 1 → ℕ) (l : List (Site 1)), Legal 1 V (z, I) l →
    (∀ x ∈ V, actives ((runList 1 (z, I) l).1 x) = 0) →
    ∀ x ∈ V, count ((runList 1 (z, I) l).1 x) = asleep I (fun y => l.count y) x

/-- Least action (2.4): quotas which satisfy the inequality bound every legal run. -/
def QuotaClaim : Prop :=
  ∀ (V : Finset (Site 1)) (I : Instrs) (z h : Site 1 → ℕ),
    (∀ x ∈ V, z x + arrivals I h x ≤ jumpsOut 1 (z, I) x (h x) + asleep I h x) →
    ∀ l, Legal 1 V (z, I) l → ∀ x, l.count x ≤ h x

/-! ## Limits (l.140-168) -/

/-- `Y_n ≤ n` (l.151 has `n - 2`), and every admissible input counts in `Y_n`. -/
def YBoundClaim : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ᵐ I ∂instrMeasure lam, ∀ n : ℕ,
    Yn n I ≤ n ∧ ∀ z, Supported (cube 1 n) z → Avoids n I z → mass (cube 1 n) z ≤ Yn n I

/-- The second gluing inequality (2.1). -/
def YGlueClaim : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ᵐ I ∂instrMeasure lam, ∀ m n : ℕ,
    Yn m I + Yn n (shiftI m I) ≤ Yn (m + n) I

def XLimExistsClaim : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ᵐ I ∂instrMeasure lam,
    ∃ L : ℝ, Tendsto (fun n : ℕ => (Xn n I : ℝ) / n) atTop (𝓝 L)

def YLimExistsClaim : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ᵐ I ∂instrMeasure lam,
    ∃ L : ℝ, Tendsto (fun n : ℕ => (Yn n I : ℝ) / n) atTop (𝓝 L)

/-- The two-site step. NOT in the text. -/
def TwoSiteClaim : Prop :=
  ∀ lam : ℝ, 0 < lam → ∫ I, (Xn 2 I : ℝ) ∂instrMeasure lam ≤ 2 - 1 / (2 * (1 + lam))

/-- The first limit is a constant below one. The bound is NOT that of the text. -/
def XValueClaim : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ x : ℝ,
    (∀ᵐ I ∂instrMeasure lam, Tendsto (fun n : ℕ => (Xn n I : ℝ) / n) atTop (𝓝 x)) ∧
    x ≤ 1 - 1 / (4 * (1 + lam))

/-! ## The two sweeps (l.474-545): one site

`σ` is the stack of one site. A level `l` is good if a sleep occurs after `l` left jumps and before
the next one. -/

def lefts (σ : ℕ → Instr 1) (k : ℕ) : ℕ := ((Finset.range k).filter fun j => σ j = some (0, false)).card

def rights (σ : ℕ → Instr 1) (k : ℕ) : ℕ := ((Finset.range k).filter fun j => σ j = some (0, true)).card

def Good (σ : ℕ → Instr 1) (l : ℕ) : Prop := ∃ k, σ k = none ∧ lefts σ k = l

/-- Every number of left jumps and of right jumps is reached. -/
def Rich (σ : ℕ → Instr 1) : Prop := (∀ m, ∃ k, lefts σ k = m) ∧ ∀ m, ∃ k, rights σ k = m

/-- `asleep` for one stack. -/
def sl (σ : ℕ → Instr 1) (h : ℕ) : ℕ := if 0 < h ∧ σ (h - 1) = none then 1 else 0

open Classical in
/-- The number of instructions taken at a site with `r` particles arriving from the last site and
allowance `w`: up to the sleep at the highest good level in `[r, r + w]`, else up to the `(r + w)`-th
left jump (l.501-505). -/
noncomputable def pickH (σ : ℕ → Instr 1) (r w : ℕ) : ℕ :=
  if ∃ l, r ≤ l ∧ l ≤ r + w ∧ Good σ l then
    sInf {k | σ k = none ∧ lefts σ k = sSup {l | r ≤ l ∧ l ≤ r + w ∧ Good σ l}} + 1
  else sInf {k | lefts σ k = r + w}

/-- `(R, W)` before the `j`-th site of the sweep; `τ j` is its stack (l.491-508). -/
noncomputable def sweep (τ : ℕ → ℕ → Instr 1) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | j + 1 =>
    let s := sweep τ j
    let h := pickH (τ j) s.1 s.2
    (rights (τ j) h, lefts (τ j) h + sl (τ j) h - s.1)

/-- What one step of the sweep does. -/
def SweepSpecClaim : Prop :=
  ∀ τ : ℕ → ℕ → Instr 1, (∀ j, Rich (τ j)) → ∀ j : ℕ,
    let R := (sweep τ j).1
    let W := (sweep τ j).2
    let h := pickH (τ j) R W
    R ≤ lefts (τ j) h ∧ lefts (τ j) h ≤ R + W ∧
    (sweep τ (j + 1)).2 + R = lefts (τ j) h + sl (τ j) h ∧
    (∀ d ≤ W, Good (τ j) (R + W - d) → (∀ e < d, ¬ Good (τ j) (R + W - e)) →
      (sweep τ (j + 1)).2 = W + 1 - d ∧ sl (τ j) h = 1) ∧
    ((∀ d ≤ W, ¬ Good (τ j) (R + W - d)) → (sweep τ (j + 1)).2 = W ∧ sl (τ j) h = 0)

/-! ## The two sweeps: the interval -/

/-- The stacks of the inner sites `1, 2, ...`. -/
def innerStacks (I : Instrs) : ℕ → ℕ → Instr 1 := fun j => I (site (j + 1))

/-- The quota of the left-to-right sweep at the site `j + 1`. -/
noncomputable def quotaL (I : Instrs) (j : ℕ) : ℕ :=
  pickH (innerStacks I j) (sweep (innerStacks I) j).1 (sweep (innerStacks I) j).2

/-- The sweep leaves no particle at the site `j + 1`. -/
def Lost (I : Instrs) (j : ℕ) : Prop := sl (innerStacks I j) (quotaL I j) = 0

noncomputable instance (I : Instrs) : DecidablePred (Lost I) := fun j => by unfold Lost; infer_instance

def flipI : Instr 1 → Instr 1 := Option.map fun p => (p.1, !p.2)

/-- The stacks reflected in the middle of `[0, n - 1]`: the sweep from the right (l.536-545). -/
def reflI (n : ℕ) (I : Instrs) : Instrs := fun x i => flipI (I (site ((n : ℤ) - 1 - x 0)) i)

/-- An admissible input which loses at most the sites lost by the two sweeps (l.476-545). -/
def DesignClaim : Prop :=
  ∀ (n : ℕ) (I : Instrs), (∀ x, Rich (I x)) → ∃ z, Supported (cube 1 n) z ∧ Avoids n I z ∧
    n ≤ mass (cube 1 n) z + 2 + ((Finset.range (n - 2)).filter (Lost I)).card
      + ((Finset.range (n - 2)).filter (Lost (reflI n I))).card

def ReflectClaim : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ n : ℕ, MeasurePreserving (reflI n) (instrMeasure lam) (instrMeasure lam)

/-! ## The law of a sweep (l.492-515) -/

noncomputable def siteLaw (lam : ℝ) : Measure (ℕ → Instr 1) := Measure.infinitePi fun _ : ℕ => instrLaw 1 lam

/-- The probability that a level is good. -/
noncomputable def pG (lam : ℝ) : ℝ := 2 * lam / (1 + 2 * lam)

/-- The levels are independent and good with probability `pG`. -/
def BlockLawClaim : Prop :=
  ∀ lam : ℝ, 0 < lam → (∀ᵐ σ ∂siteLaw lam, Rich σ) ∧
    ∀ S : Finset ℕ, (siteLaw lam).real {σ | ∀ l ∈ S, ¬ Good σ l} = (1 - pG lam) ^ S.card

/-- `P(G = n) = p (1 - p)^n`. -/
noncomputable def geoLaw (p : ℝ) : Measure ℕ :=
  Measure.sum fun n => ENNReal.ofReal (p * (1 - p) ^ n) • Measure.dirac n

noncomputable def geoSeq (p : ℝ) : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => geoLaw p

/-- The allowance after one site when `g` levels are bad from the top (l.520-523). -/
def step (w g : ℕ) : ℕ := if g ≤ w then w + 1 - g else w

/-- The allowance driven by the numbers `g`. -/
def chain (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => step (chain g k) (g k)

/-- The probability that the `j`-th site is lost is `E (1 - p)^(W_j + 1)` (l.532-533). -/
def LostLawClaim : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ j : ℕ, MeasurableSet {I : Instrs | Lost I j} ∧
    (instrMeasure lam).real {I | Lost I j}
      = ∫ g, (1 - pG lam) ^ (chain g j + 1) ∂geoSeq (pG lam)

/-! ## The reflected walk (l.524-533) -/

/-- The walk with increments `1 - g` reflected at zero (natural subtraction). -/
def refw (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => refw g k + 1 - g k

def walk (g : ℕ → ℕ) (k : ℕ) : ℤ := ∑ i ∈ Finset.range k, (1 - (g i : ℤ))

/-- The maximum of the walk through step `k`. It is at least `walk g 0 = 0`. -/
def maxw (g : ℕ → ℕ) (k : ℕ) : ℕ := (Finset.range (k + 1)).sup fun j => (walk g j).toNat

/-- Time reversal. -/
def ReverseClaim : Prop :=
  ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ (k : ℕ) (f : ℕ → ℝ),
    ∫ g, f (refw g k) ∂geoSeq p = ∫ g, f (maxw g k) ∂geoSeq p

/-- The maximum tends to infinity when the drift is not negative. At `p = 1/2` the drift is zero. -/
def UnboundedClaim : Prop :=
  ∀ p : ℝ, 1 / 2 ≤ p → p < 1 → ∀ L : ℕ,
    Tendsto (fun k => (geoSeq p).real {g | maxw g k < L}) atTop (𝓝 0)

def ChainClaim : Prop :=
  ∀ lam : ℝ, 1 / 2 ≤ lam →
    Tendsto (fun j => ∫ g, (1 - pG lam) ^ (chain g j + 1) ∂geoSeq (pG lam)) atTop (𝓝 0)

/-- `E Y_n / n → 1` (l.533-545). -/
def YMeanClaim : Prop :=
  ∀ lam : ℝ, 1 / 2 ≤ lam →
    Tendsto (fun n : ℕ => (∫ I, (Yn n I : ℝ) ∂instrMeasure lam) / n) atTop (𝓝 1)

/-! ## The steps -/

def pVisitsOdo : Prop := VisitsOdoClaim
def pMono : Prop := MonoClaim
def pTranslate : Prop := TranslateClaim
def pXGlue : Prop := MonoClaim → TranslateClaim → XGlueClaim
def pMeasurable : Prop := VisitsOdoClaim → MeasurableClaim
def pLaw : Prop := LawClaim
def pStabilize : Prop := StabilizeClaim
def pBalance : Prop := BalanceClaim
def pStableQuota : Prop := BalanceClaim → StableQuotaClaim
def pQuota : Prop := BalanceClaim → QuotaClaim
def pYBound : Prop := StabilizeClaim → BalanceClaim → StableQuotaClaim → LawClaim → YBoundClaim
def pYGlue : Prop :=
  TranslateClaim → BalanceClaim → StableQuotaClaim → QuotaClaim → StabilizeClaim → YBoundClaim →
    LawClaim → YGlueClaim
def pXLimExists : Prop := XGlueClaim → MeasurableClaim → LawClaim → XLimExistsClaim
def pYLimExists : Prop := YGlueClaim → YBoundClaim → MeasurableClaim → LawClaim → YLimExistsClaim
def pTwoSite : Prop := MeasurableClaim → XGlueClaim → LawClaim → TwoSiteClaim
def pXValue : Prop :=
  XGlueClaim → MeasurableClaim → LawClaim → XLimExistsClaim → TwoSiteClaim → XValueClaim
def pSweepSpec : Prop := SweepSpecClaim
def pDesign : Prop := QuotaClaim → SweepSpecClaim → DesignClaim
def pReflect : Prop := ReflectClaim
def pBlockLaw : Prop := BlockLawClaim
def pLostLaw : Prop := BlockLawClaim → SweepSpecClaim → LostLawClaim
def pReverse : Prop := ReverseClaim
def pUnbounded : Prop := UnboundedClaim
def pChain : Prop := ReverseClaim → UnboundedClaim → ChainClaim
def pYMean : Prop :=
  DesignClaim → BlockLawClaim → LostLawClaim → ReflectClaim → ChainClaim → YBoundClaim →
    MeasurableClaim → LawClaim → YMeanClaim

end ArwExtremal
