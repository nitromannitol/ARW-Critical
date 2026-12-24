import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory
open scoped ENNReal NNReal

namespace ArwPaired.Parity

/-! ### Simple walks on an interval and their departure parities -/

/-- The fair coin, the uniform law on `Bool`. -/
noncomputable def fairCoin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

/-- The law of a sequence of independent fair coins; the coin of index `n` is the direction of
the step of a walk at time `n`, where `true` is a jump to the right. -/
noncomputable def stepLaw : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => fairCoin

/-- The position at time `n` of the simple walk on the integers driven by the directions `ω`.
Coordinates are translated so that the right end `v` is `0`; the walk starts at `-1`. -/
def walkPos (ω : ℕ → Bool) : ℕ → ℤ
  | 0 => -1
  | n + 1 => walkPos ω n + if ω n then 1 else -1

/-- The walk driven by `ω` stays in the interval of sites `[-r, -1]` at all times before `T`
and is at `0` at time `T`; so, stopped on leaving the interval, it leaves on the right at time `T`. -/
def ExitsRightAt (r : ℕ) (ω : ℕ → Bool) (T : ℕ) : Prop :=
  walkPos ω T = 0 ∧ ∀ n < T, -(r : ℤ) ≤ walkPos ω n ∧ walkPos ω n ≤ -1

/-- The number of departures of the walk driven by `ω` from the site `-(i+1)` at times before `T`. -/
def departures (ω : ℕ → Bool) (T : ℕ) (i : ℕ) : ℕ :=
  ((Finset.range T).filter fun n => walkPos ω n = -((i : ℤ) + 1)).card

/-- The subprobability `Λ_t(e)`: for `t` independent simple walks started next to the right end of
an interval of `r` sites and stopped on leaving it, the probability that all leave on the right and
the total departures from the site `-(i+1)` have parity `e i` for every `i`. -/
noncomputable def parityLaw (r t : ℕ) (e : Fin r → ZMod 2) : ℝ≥0∞ :=
  Measure.pi (fun _ : Fin t => stepLaw)
    {ω | ∃ T : Fin t → ℕ, (∀ w, ExitsRightAt r (ω w) (T w)) ∧
      ∀ i : Fin r, ((∑ w, departures (ω w) (T w) i : ℕ) : ZMod 2) = e i}

/-! ### The branching process of crossing numbers -/

/-- The transition numbers `p(x,y) = binom(x+y-1, y) 2^(-x-y)` for `x ≥ 1`, with `0` absorbing. -/
noncomputable def offspring (x y : ℕ) : ℝ≥0 :=
  if x = 0 then (if y = 0 then 1 else 0) else (Nat.choose (x + y - 1) y : ℝ≥0) / 2 ^ (x + y)

/-- The state `0` is absorbing for the transition numbers. -/
lemma offspring_zero (y : ℕ) : offspring 0 y = if y = 0 then 1 else 0 := by
  simp [offspring]

/-- The `l`-step transition numbers `p^l(x,y)` of the branching process. -/
noncomputable def offspringIter : ℕ → ℕ → ℕ → ℝ≥0∞
  | 0, x, y => if x = y then 1 else 0
  | l + 1, x, y => ∑' z, offspringIter l x z * offspring z y

/-- The numbers `a_l = l/(l+1)`. -/
noncomputable def aSeq (l : ℕ) : ℝ := l / (l + 1)

/-- The probability of the path `X 0, X 1, ..., X s` given its start, the product of the
transition numbers along it. -/
noncomputable def pathWeight (s : ℕ) (X : Fin (s + 1) → ℕ) : ℝ≥0 :=
  ∏ j : Fin s, offspring (X j.castSucc) (X j.succ)

/-- The path `X 0, ..., X s` starts at `k` and first reaches `0` at time `s`. -/
def ExtinctAt (k s : ℕ) (X : Fin (s + 1) → ℕ) : Prop :=
  X 0 = k ∧ ∀ j : Fin (s + 1), X j = 0 ↔ j = Fin.last s

/-- The probability `P_k(τ = s)` that the branching process from `k` dies out exactly at time `s`. -/
noncomputable def extinctionProb (k s : ℕ) : ℝ≥0∞ := by
  classical
  exact ∑' X : Fin (s + 1) → ℕ, if ExtinctAt k s X then (pathWeight s X : ℝ≥0∞) else 0

/-- The path has the parity `f j` at every time `j` with `0 < j < s`. -/
def HasParities (s : ℕ) (f : ℕ → ZMod 2) (X : Fin (s + 1) → ℕ) : Prop :=
  ∀ j : Fin (s + 1), 0 < (j : ℕ) → (j : ℕ) < s → (X j : ZMod 2) = f j

/-- The probability under `P_k` that `τ = s` and `X_j` has parity `f j` for `1 ≤ j < s`. -/
noncomputable def prescribedMass (k s : ℕ) (f : ℕ → ZMod 2) : ℝ≥0∞ := by
  classical
  exact ∑' X : Fin (s + 1) → ℕ,
    if ExtinctAt k s X ∧ HasParities s f X then (pathWeight s X : ℝ≥0∞) else 0

/-- The rounding of a path: at each time `0 < j < s` the state is raised by one if its parity
differs from `f j`, and kept otherwise. -/
def roundUp (s : ℕ) (f : ℕ → ZMod 2) (X : Fin (s + 1) → ℕ) : Fin (s + 1) → ℕ := by
  classical
  exact fun j => if 0 < (j : ℕ) ∧ (j : ℕ) < s ∧ (X j : ZMod 2) ≠ f j then X j + 1 else X j

/-- The unnormalized integrand of `E_k[log W ; τ = s]`: the probability of the path times the
logarithm of the ratio `W` of the probabilities of the rounded and the original path. -/
noncomputable def logTerm (k s : ℕ) (f : ℕ → ZMod 2) (X : Fin (s + 1) → ℕ) : ℝ := by
  classical
  exact if ExtinctAt k s X then
      (pathWeight s X : ℝ) * Real.log ((pathWeight s (roundUp s f X) : ℝ) / pathWeight s X)
    else 0

/-- The weight `p(x,y) a_{h-1}^y` of the law `p(x, ·)` tilted by `a_{h-1}^y`, before normalization. -/
noncomputable def tiltWeight (x h y : ℕ) : ℝ := (offspring x y : ℝ) * (((h : ℝ) - 1) / h) ^ y

/-- The unnormalized integrand of `E_k[1/X_j ; τ = s]`: the probability of the path divided by
its state at time `j`, on paths from `k` that die out exactly at time `s`. -/
noncomputable def inverseTerm (k s : ℕ) (j : Fin (s + 1)) (X : Fin (s + 1) → ℕ) : ℝ≥0∞ := by
  classical
  exact if ExtinctAt k s X then (pathWeight s X : ℝ≥0∞) / (X j : ℝ≥0∞) else 0

/-! ### Statements -/

/-- Lemma on parities: there is one constant `C` such that for every interval of `r ≥ 1` sites,
every number `t ≥ 1` of walks and every parity vector, `Λ_t ≤ C r^C Λ_k` with `k = 1` for odd `t`
and `k = 2` for even `t`. -/
def ParityDomination : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r t : ℕ, 1 ≤ r → 1 ≤ t → ∀ e : Fin r → ZMod 2,
    parityLaw r t e ≤ ENNReal.ofReal (C * (r : ℝ) ^ C) * parityLaw r (if Even t then 2 else 1) e

/-- `Λ_t(e)` is the probability under the branching process from `t` of the paths with `X_r = 0`
for which `X_j + X_{j+1}` has parity `e j` for every `j < r`. -/
def WalkBranching : Prop :=
  ∀ r t : ℕ, 1 ≤ r → 1 ≤ t → ∀ e : Fin r → ZMod 2,
    parityLaw r t e = ∑' X : Fin (r + 1) → ℕ,
      if X 0 = t ∧ X (Fin.last r) = 0 ∧
          ∀ j : Fin r, ((X j.castSucc + X j.succ : ℕ) : ZMod 2) = e j
        then (pathWeight r X : ℝ≥0∞) else 0

/-- From every start `t ≥ 1`, extinction at time `s ≥ 1` together with any prescribed parities of
`X_1, ..., X_{s-1}` has probability at most `2^(1-s)`. -/
def ParityUpper : Prop :=
  ∀ t s : ℕ, 1 ≤ t → 1 ≤ s → ∀ f : ℕ → ZMod 2,
    prescribedMass t s f ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 - (s : ℤ)))

/-- For `l ≥ 1` the `l`-th iterate of `z ↦ 1/(2-z)` is the generating function of `p^l(1, ·)`,
`p^l(1,0) = a_l`, `p^l(1,x+1) = a_l^x/(l+1)^2`, and `p^l(y,1)`, `p^l(y,2)` are `a_l^y` times
`y/(a_l (l+1)^2)` and `y/(l+1)^2 + binom(y,2)/(a_l^2 (l+1)^4)`. -/
def IterateOne : Prop :=
  ∀ l : ℕ, 1 ≤ l →
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      ∑' y, offspringIter l 1 y * ENNReal.ofReal (z ^ y) =
        ENNReal.ofReal ((fun w : ℝ => 1 / (2 - w))^[l] z)) ∧
    offspringIter l 1 0 = ENNReal.ofReal (aSeq l) ∧
    (∀ x : ℕ, offspringIter l 1 (x + 1) = ENNReal.ofReal (aSeq l ^ x / ((l : ℝ) + 1) ^ 2)) ∧
    (∀ y : ℕ, offspringIter l y 1 =
      ENNReal.ofReal (aSeq l ^ y * ((y : ℝ) / (aSeq l * ((l : ℝ) + 1) ^ 2)))) ∧
    (∀ y : ℕ, offspringIter l y 2 =
      ENNReal.ofReal (aSeq l ^ y * ((y : ℝ) / ((l : ℝ) + 1) ^ 2 +
        ((Nat.choose y 2 : ℕ) : ℝ) / (aSeq l ^ 2 * ((l : ℝ) + 1) ^ 4))))

/-- For `k ∈ {1,2}` and `s ≥ 1`, `P_k(τ = s) = a_s^k - a_{s-1}^k`, and this is at least `c/s^2`
for one constant `c > 0`. -/
def ExtinctionTime : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, (k = 1 ∨ k = 2) → ∀ s : ℕ, 1 ≤ s →
    extinctionProb k s = ENNReal.ofReal (aSeq s ^ k - (((s : ℝ) - 1) / s) ^ k) ∧
    ENNReal.ofReal (c / (s : ℝ) ^ 2) ≤ extinctionProb k s

/-- Rounding and Jensen's inequality: for `k ∈ {1,2}`, `s ≥ 2` and parities `f`, if `log W` has a
finite mean on `τ = s`, the prescribed probability is at least
`2^(1-s) P_k(τ = s) exp(E_k[log W | τ = s])`. -/
def RoundedPath : Prop :=
  ∀ k : ℕ, (k = 1 ∨ k = 2) → ∀ s : ℕ, 2 ≤ s → ∀ f : ℕ → ZMod 2,
    Summable (logTerm k s f) →
      ENNReal.ofReal ((2 : ℝ) ^ (1 - (s : ℤ)) * (extinctionProb k s).toReal *
          Real.exp ((∑' X, logTerm k s f X) / (extinctionProb k s).toReal)) ≤
        prescribedMass k s f

/-- For `x, h ≥ 1` the law `p(x, ·)` tilted by `a_{h-1}^y` has mean `x(h-1)/(h+1)` and variance at
most `2x`, and the mean of `log((x+Y)/(2x))` under it is at least `-C(1/h + 1/x)` with one
constant `C`; all means are written with the unnormalized weights. -/
def TiltMean : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x h : ℕ, 1 ≤ x → 1 ≤ h →
    Summable (tiltWeight x h) ∧
    Summable (fun y : ℕ => (y : ℝ) * tiltWeight x h y) ∧
    ∑' y : ℕ, (y : ℝ) * tiltWeight x h y =
      (x : ℝ) * ((h : ℝ) - 1) / ((h : ℝ) + 1) * ∑' y, tiltWeight x h y ∧
    Summable (fun y : ℕ => ((y : ℝ) - (x : ℝ) * ((h : ℝ) - 1) / ((h : ℝ) + 1)) ^ 2 *
      tiltWeight x h y) ∧
    ∑' y : ℕ, ((y : ℝ) - (x : ℝ) * ((h : ℝ) - 1) / ((h : ℝ) + 1)) ^ 2 * tiltWeight x h y ≤
      2 * x * ∑' y, tiltWeight x h y ∧
    Summable (fun y : ℕ => tiltWeight x h y * Real.log (((x : ℝ) + y) / (2 * x))) ∧
    -C * (1 / (h : ℝ) + 1 / (x : ℝ)) * ∑' y, tiltWeight x h y ≤
      ∑' y : ℕ, tiltWeight x h y * Real.log (((x : ℝ) + y) / (2 * x))

/-- For `k ∈ {1,2}` and `1 ≤ j < s`, `E_k[1/X_j ; τ = s] ≤ C(1/j + 1/(s-j)) P_k(τ = s)` with one
constant `C`. -/
def InverseMean : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, (k = 1 ∨ k = 2) → ∀ s : ℕ, ∀ j : Fin (s + 1),
    1 ≤ (j : ℕ) → (j : ℕ) < s →
      (∑' X : Fin (s + 1) → ℕ, inverseTerm k s j X) ≤
        ENNReal.ofReal (C * (1 / (j : ℝ) + 1 / ((s : ℝ) - j))) * extinctionProb k s

/-- For `k ∈ {1,2}`, `s ≥ 2` and parities `f`, `log W` has a finite mean on `τ = s` and
`E_k[log W ; τ = s] ≥ -C log(2s) P_k(τ = s)` with one constant `C`. -/
def LogCost : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, (k = 1 ∨ k = 2) → ∀ s : ℕ, 2 ≤ s → ∀ f : ℕ → ZMod 2,
    Summable (logTerm k s f) ∧
    -C * Real.log (2 * s) * (extinctionProb k s).toReal ≤ ∑' X, logTerm k s f X

/-- From `k ∈ {1,2}`, extinction at time `s ≥ 1` together with any prescribed parities of
`X_1, ..., X_{s-1}` has probability at least `c s^(-C) 2^(1-s)` with constants `c, C > 0`. -/
def ParityLower : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, (k = 1 ∨ k = 2) → ∀ s : ℕ, 1 ≤ s → ∀ f : ℕ → ZMod 2,
    ENNReal.ofReal (c * (s : ℝ) ^ (-C) * (2 : ℝ) ^ (1 - (s : ℤ))) ≤ prescribedMass k s f

end ArwPaired.Parity
