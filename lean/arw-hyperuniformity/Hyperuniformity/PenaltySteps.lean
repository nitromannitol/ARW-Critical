/-
The intermediate statements I5, P1, P2, C1, C2, C3, M1, M2, M3, N1, N2, N3, N4, T1, T2, R1, R2 (and
the implication of I4). Each is a `def pNAME : Prop` with what it takes from the others as hypotheses;
for each of these statements of Inner.lean one theorem shows that they give it. Their proofs are in
other files; here only those implications and the small facts needed to write `gridSys` are proved.

Line numbers are lines of lower.tex.
-/
import Hyperuniformity.Weight
import ArwStacks.BNet

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal NNReal Classical

open ArwMonotonicity ArwDensity ArwStacks

namespace ArwLower

namespace Sys

variable (S : Sys)

/-! ## The reverse procedure along a list (l.474-497) -/

/-- The reverse steps of `le:undo` at the entries of the list, the head first, one coin for each:
the environment at the end and the marked exits counted. -/
noncomputable def revRun (mark : ∀ i, Finset (S.A i)) :
    List S.V → List Bool → Env S.A → Env S.A × ℤ
  | i :: l, b :: bs, ω =>
      let x := revRun mark l bs (S.net.undo i (ω, b))
      (x.1, S.net.undoCount mark i (ω, b) + x.2)
  | _, _, ω => (ω, 0)

/-- The marked exits of the reverse addition of `h` (l.482). -/
noncomputable def backExits (mark : ∀ i, Finset (S.A i)) (h : S.V → ℕ) (ω : Env S.A) : ℤ :=
  -(Net.marked mark ω (S.net.zL ω (-(S.int h))))

/-- One coin for each entry of the list; `true` is "do nothing" (l.449). -/
noncomputable def coins (γ : List S.V) : Measure (Fin γ.length → Bool) :=
  Measure.pi fun k => (coin (1 - S.s (γ.get k))).toMeasure

/-- All marked exits: the reverse steps at the sites of `γ`, from the last to the first, then the
reverse addition of `h` (l.481-482). -/
noncomputable def revTotal (mark : ∀ i, Finset (S.A i)) (h : S.V → ℕ) (γ : List S.V)
    (c : Fin γ.length → Bool) (ω : Env S.A) : ℕ :=
  let x := S.revRun mark γ.reverse (List.ofFn c).reverse ω
  (x.2 + S.backExits mark h x.1).toNat

/-- The marked letters among the `r k` letters at `k` which are read backwards. -/
noncomputable def revMarks (mark : ∀ i, Finset (S.A i)) (ω : Env S.A) (r : S.V → ℕ) : ℤ :=
  ∑ k, ∑ a ∈ mark k, -(ArwStacks.count (ω.1 k) {a} (-(r k : ℤ)))

/-! ## The sleep trials (l.501-527) -/

/-- The bit at `i` with index `m` set to `c`. -/
noncomputable def setBit (i : S.V) (m : ℕ) (c : Bool) (ω : Env S.A) : Env S.A :=
  (ω.1, Function.update ω.2 i (Function.update (ω.2 i) (m : ℤ) c))

/-- `Z_B` of l.504. -/
noncomputable def zsum (h : S.V → ℕ) (B : Finset S.V) (ω : Env S.A) : ℝ :=
  ∑ i ∈ B, ∑ k ∈ Finset.range (S.arrivals h ω i).toNat, (num (ω.2 i ((k : ℤ) + 1)) - S.s i)

/-! ## The penalty (l.560-611) -/

/-- The terminal column of one active particle at every site, from the empty state, weighted by
the total `w`-reward (l.577). It is read on the stationary stacks at the empty state. -/
noncomputable def satCol (w : ∀ k, S.A k → ℝ≥0) (y : S.V → Bool) : ℝ :=
  (∫⁻ ω in {ω | bits0 ω = (fun _ => false) ∧ S.finalBits 1 ω = y},
      S.reward w ω (S.arrivals 1 ω) ∂S.law).toReal
    / (S.law {ω | bits0 ω = fun _ => false}).toReal

/-- `e^{-tJ}`. -/
noncomputable def damp (w : ∀ k, S.A k → ℝ≥0) (h : S.V → ℕ) (t : ℝ≥0) (ω : Env S.A) : ℝ :=
  Real.exp (-(t : ℝ) * (S.reward w ω (S.arrivals h ω)).toReal)

/-- `D_x` of l.601. -/
noncomputable def penD (w v : ∀ k, S.A k → ℝ≥0) (h : S.V → ℕ) (t : ℝ≥0) (x : S.V) : ℝ :=
  S.walkReward v x * ∫ ω, S.damp w h t ω ∂S.law
    - ∫ ω, S.damp w h t ω * (S.addReward v x (S.after h ω)).toReal ∂S.law

end Sys

open Sys

/-! ## The walk on a finite set as a network of Section 2 -/

/-- The walk on `U` with sleep probability `λ / (1 + λ)`. Its law is `gridLaw d U lam`. -/
noncomputable def gridSys (d : ℕ) [NeZero d] (U : Finset (Site d)) (lam : ℝ) (hlam : 0 < lam) :
    Sys where
  V := U
  fin := inferInstance
  dec := inferInstance
  A := fun _ => Fin d × Bool
  finA := fun _ => inferInstance
  msA := fun _ => inferInstance
  mscA := fun _ => inferInstance
  net := gridNet d U
  s := fun _ => sleep lam
  transient := GridTransient_holds d U
  zeroDiag := fun i => by
    have h : ¬ Adj (i : Site d) (i : Site d) := by simp [Adj]
    rw [GridNetWalk_holds]
    simp [walk, h]
  s_pos := fun _ => div_pos hlam (by linarith)
  s_lt := fun _ => (div_lt_one (by linarith)).2 (by linarith)

/-- The letters which lead from `j` to `i0`. -/
def marksInto (d : ℕ) (U : Finset (Site d)) (i0 : Site d) (j : U) : Finset (Fin d × Bool) :=
  Finset.univ.filter fun a => nbr (j : Site d) a = i0

/-! ## The statements K1-K5 of Weight.lean together -/

def WeightFacts : Prop :=
  AugAdmissible ∧ CemeteryLaw ∧ ColumnDual ∧ AddKeepsCone ∧ PiInCone ∧ ConeAtOne ∧
    ProjTwiceW ∧ KeepKeepsCone ∧ GainW ∧ AMW ∧ FillW

theorem weightFacts_of_cuts (k1 : PieceCemetery) (k2 : PieceDual) (k3 : PieceConePi)
    (k4 : PieceTwice) (k5 : PieceGain) : WeightFacts := by
  obtain ⟨adm, law⟩ := k1
  obtain ⟨dual, keep⟩ := k2 adm
  obtain ⟨pi, one⟩ := k3 adm dual
  obtain ⟨twice, kk⟩ := k4 adm dual
  obtain ⟨gain, am, fill⟩ := k5 adm dual
  exact ⟨adm, law, dual, keep, pi, one, twice, kk, gain, am, fill⟩

/-! ## `EqIter`, `MassBound` (l.397-433) -/

/-- I4, l.397-425: the columns of Inner.lean are those of Weight.lean. -/
def pI4 : Prop :=
  SharedUsed → RestUsed → TimeZeroLaw → LabelledRealizes → AugAdmissible → CemeteryLaw →
    ColumnIsMop

/-- I5, l.415-429: take the mass in `eq:AM`, iterate along the walk, bound the remainder by the
survival of the walk. -/
def pI5 : Prop :=
  SharedUsed → TimeZeroLaw → ColumnIsMop → WeightFacts → EqIter ∧ MassBound

theorem iter_of_cuts (k1 : PieceCemetery) (k2 : PieceDual) (k3 : PieceConePi)
    (k4 : PieceTwice) (k5 : PieceGain) (i4 : pI4) (i5 : pI5) : PieceIter := fun sh re tz lr =>
  have wf := weightFacts_of_cuts k1 k2 k3 k4 k5
  i5 sh tz (i4 sh re tz lr wf.1 wf.2.1) wf

/-! ## `LePath` (l.471-497) -/

/-- The first half of P1, l.481-484: the mass of `M_γ A_h π_V` is the mean of `z` to the number
of marked exits of the reverse procedure. -/
def RevMass : Prop :=
  ∀ (S : Sys) (mark : ∀ i, Finset (S.A i)), S.SinkMarks mark →
  ∀ z : ℝ≥0∞, 0 < z → z ≤ 1 → ∀ (h : S.V → ℕ) (γ : List S.V),
    S.mass (S.Mpath mark z γ (S.vec mark z h))
      = ∫⁻ x, z ^ S.revTotal mark h γ x.2 x.1 ∂(S.law.prod (S.coins γ))

/-- The second half of P1, l.486-491: `r = a + ξ - η` and `a = h +` deliveries, for every value
of the coins. `r` counts the directions read backwards, `a` the moves of the bit origin. -/
def Telescope : Prop :=
  ∀ (S : Sys) (mark : ∀ i, Finset (S.A i)), S.SinkMarks mark →
  ∀ (h : S.V → ℕ) (γ : List S.V), ∀ᵐ ω ∂S.law, ∀ c : Fin γ.length → Bool,
    let x := S.revRun mark γ.reverse (List.ofFn c).reverse ω
    let y := S.net.zL x.1 (-(S.int h))
    ∃ r a : S.V → ℕ,
      (∀ j, (a j : ℤ) = h j - S.net.arr ω.1 (fun k => -(r k : ℤ)) j) ∧
      (∀ j, (r j : ℤ) + (if ω.2 j 0 then 1 else 0)
          = a j + (if x.1.2 j (y j) then 1 else 0)) ∧
      (∀ j, j ∉ γ → x.1.2 j (y j) = ω.2 j (-(a j : ℤ))) ∧
      (S.revTotal mark h γ c ω : ℤ) = S.revMarks mark ω r

/-- P1, l.480-491: the reverse procedure along a list. -/
def pP1 : Prop := SharedUsed → RestUsed → TimeZeroLaw → UndoAll → RevMass ∧ Telescope

/-- P2, l.492-497: the greatest reverse response to `h + 2 1_{D(γ)}` reads every direction which
the reverse procedure has read, and its exits have the forward law. -/
def pP2 : Prop := SharedUsed → RestUsed → TimeZeroLaw → RevMass → Telescope → LePath

theorem path_of_cuts (p1 : pP1) (p2 : pP2) : PiecePath := fun sh re tz un =>
  have h := p1 sh re tz un
  p2 sh re tz h.1 h.2

/-! ## `LeCov` (l.508-527) -/

/-- C1, `eq:var` (l.510-519): the centred trials are martingale differences. -/
def CovMoments : Prop :=
  ∀ (S : Sys) (h : S.V → ℕ) (B : Finset S.V),
    MemLp (S.zsum h B) 2 S.law ∧
    ∫ ω, S.zsum h B ω ∂S.law = 0 ∧
    ∫ ω, S.zsum h B ω ^ 2 ∂S.law
      = ∑ i ∈ B, S.s i * (1 - S.s i) * ∑ x, (h x : ℝ) * S.net.green x i

/-- C2, l.520-525: the two choices of the bit which the `m`-th arrival at `i` reads. -/
def TwoChoices : Prop :=
  ∀ (S : Sys) (h : S.V → ℕ), ∀ᵐ ω ∂S.law, ∀ (i : S.V) (m : ℕ), 1 ≤ m →
    let hi := S.setBit i m true ω
    let lo := S.setBit i m false ω
    ((m : ℤ) ≤ S.arrivals h hi i ↔ (m : ℤ) ≤ S.arrivals h lo i) ∧
    (S.arrivals h hi i ≠ m → S.finalBits h lo = S.finalBits h hi) ∧
    (S.arrivals h hi i = m → S.finalBits h lo = S.forcedBits i (S.after h hi))

def pC1 : Prop := SharedUsed → RestUsed → CovMoments

def pC2 : Prop := SharedUsed → RestUsed → TwoChoices

/-- C3, l.526-527: condition on everything but one bit and sum (`eq:score`). -/
def pC3 : Prop := SharedUsed → RestUsed → CovMoments → TwoChoices → LeCov

theorem cov_of_cuts (c1 : pC1) (c2 : pC2) (c3 : pC3) : PieceCov := fun sh re =>
  c3 sh re (c1 sh re) (c2 sh re)

/-! ## `LeMean` (l.529-556) -/

/-- M1: the upper bound of `eq:W` (l.542-543) and `eq:mean` by conservation. -/
def MeanUpper : Prop :=
  ∀ S : Sys,
    (∀ i j, Integrable (fun ω => (S.W i j ω : ℝ)) S.law ∧
      ∫ ω, (S.W i j ω : ℝ) ∂S.law ≤ S.net.green i j) ∧
    ∀ (i : S.V) (v : S.V → ℝ),
      ∫ ω, (∑ j, v j * num (bits0 ω j)) - (∑ j, v j * num (S.forcedBits i ω j)) ∂S.law
        = ∑ j, (∫ ω, (S.W i j ω : ℝ) ∂S.law) * (v j - ∑ k, S.net.P j k * v k)

/-- M2: `eq:first` (l.544-550). The column `π_U` is that of the network restricted to the other
sites. -/
def FirstIneq : Prop :=
  ∀ (S : Sys) (i : S.V) (g : (↥(Finset.univ.erase i) → Bool) → ℝ),
    Monotone g → (∀ η, 0 ≤ g η) →
    S.s i * ∫ η, g η ∂(S.net.restrict (Finset.univ.erase i)).stat (iidBits fun k => S.s k.1)
      ≤ ∫ ω, num (bits0 ω i) * g (fun k => bits0 ω k.1) ∂S.law

/-- M3: the lower bound of `eq:W` (l.551-555). -/
def MeanLower : Prop :=
  ∀ (S : Sys) (i j : S.V),
    S.s i / S.net.green i i * S.net.green i j ≤ ∫ ω, (S.W i j ω : ℝ) ∂S.law

def pM1 : Prop := SharedUsed → RestUsed → TimeZeroLaw → MeanUpper

def pM2 : Prop := SharedUsed → RestUsed → TimeZeroLaw → FirstIneq

def pM3 : Prop := SharedUsed → RestUsed → TimeZeroLaw → MeanUpper → FirstIneq → MeanLower

theorem mean_of_cuts (m1 : pM1) (m2 : pM2) (m3 : pM3) : PieceMean := fun sh re tz =>
  have up := m1 sh re tz
  have lo := m3 sh re tz up (m2 sh re tz)
  fun S => ⟨fun i j => ⟨((up S).1 i j).1, lo S i j, ((up S).1 i j).2⟩, (up S).2⟩

/-! ## `PrPenalty` (l.566-611) -/

/-- N1, l.575-582: the weighted saturated column lies in the cone at weight one. -/
def RewardCone : Prop :=
  ∀ (S : Sys) (w : ∀ k, S.A k → ℝ≥0), S.Kz (fun _ _ => 1) (S.satCol w)

/-- N2, `eq:penneg` (l.583-588). -/
def PenaltyNeg : Prop :=
  ∀ (S : Sys) (w : ∀ k, S.A k → ℝ≥0) (h : S.V → ℕ) (f : (S.V → Bool) → ℝ), Monotone f →
    let J : Env S.A → ℝ := fun ω => (S.reward w ω (S.arrivals h ω)).toReal
    Integrable J S.law ∧
    ∫ ω, J ω * f (S.finalBits h ω) ∂S.law
      ≤ (∫ ω, J ω ∂S.law) * ∫ ω, f (S.finalBits h ω) ∂S.law

/-- N3, l.589-610: `eq:penproj`, `eq:twopay`, and the two bounds on `D`. -/
def PenaltyProj : Prop :=
  ∀ (S : Sys) (w v : ∀ k, S.A k → ℝ≥0) (h : S.V → ℕ) (t : ℝ≥0) (x : S.V),
    Integrable (fun ω => S.damp w h t ω * (S.addReward v x (S.after h ω)).toReal) S.law ∧
    -(S.walkReward v x) ≤ S.penD w v h t x ∧
    -((t : ℝ) * (1 - S.s x) * S.walkReward w x * S.walkReward v x)
      ≤ S.penD w v h t x - ∑ y, S.net.P x y * S.penD w v h t y

def pN1 : Prop :=
  SharedUsed → RestUsed → TimeZeroLaw → LabelledRealizes → WeightFacts → RewardCone

def pN2 : Prop :=
  SharedUsed → RestUsed → TimeZeroLaw → LabelledRealizes → WeightFacts → RewardCone → PenaltyNeg

def pN3 : Prop :=
  SharedUsed → RestUsed → TimeZeroLaw → LabelledRealizes → WeightFacts → PenaltyNeg → PenaltyProj

/-- N4, l.611: the killed Green operator on `A` and the conclusion. -/
def pN4 : Prop :=
  SharedUsed → RestUsed → TimeZeroLaw → LabelledRealizes → PenaltyProj → PrPenalty

theorem penalty_of_cuts (k1 : PieceCemetery) (k2 : PieceDual) (k3 : PieceConePi)
    (k4 : PieceTwice) (k5 : PieceGain) (n1 : pN1) (n2 : pN2) (n3 : pN3) (n4 : pN4) :
    PiecePenalty := fun sh re tz lr =>
  have wf := weightFacts_of_cuts k1 k2 k3 k4 k5
  n4 sh re tz lr (n3 sh re tz lr wf (n2 sh re tz lr wf (n1 sh re tz lr wf)))

/-! ## `TransformBound` (l.646-672) -/

/-- T1, l.656-662: hold `i` as a sink and hold back the jumps which leave `[-ML, ML]^d`; the
restricted experiment started from its stationary column bounds the Laplace transform. -/
def RestrictedBound : Prop :=
  ∀ (d : ℕ) [NeZero d], 3 ≤ d → ∀ (lam : ℝ) (hlam : 0 < lam), ∀ M : ℕ, 4 ≤ M →
  ∀ L : ℕ, 2 ≤ L → ∀ V : Finset (Site d), box d (M * L) ⊆ V →
  ∀ i : V, (i : Site d) ∈ cube d L → ∀ (k : ℕ) (t : ℝ), 0 < t →
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-t * ((gridNet d V).zL ω (drive d L V k) i : ℝ)))
        ∂gridLaw d V lam
      ≤ (gridSys d ((box d (M * L)).erase (i : Site d)) lam hlam).gen
          (marksInto d ((box d (M * L)).erase (i : Site d)) i) (ENNReal.ofReal (Real.exp (-t)))
          (fun j => if (j.1 : Site d) = far d L then k else 0)

def pT1 : Prop := SharedUsed → RestUsed → TimeZeroLaw → RestrictedBound

/-- T2, l.663-672: the bound on `H_x` and the iteration of `eq:step`. -/
def pT2 : Prop :=
  SharedUsed → RestUsed → TimeZeroLaw → GreenFree → LatticeSums → ExitStep → RestrictedBound →
    TransformBound

theorem transform_of_cuts (t1 : pT1) (t2 : pT2) : PieceTransform :=
  fun sh re tz gf ls ex => t2 sh re tz gf ls ex (t1 sh re tz)

/-! ## `Response` (l.684-708) -/

/-- R1, `eq:cubes` and the lines after it (l.688-697): the bounds of `φ`, and the discrete
Laplacian of one translate, computed on `V` with zero exterior values. -/
def ShiftedTest : Prop :=
  ∀ (d : ℕ) [NeZero d], 3 ≤ d → ∀ K : ℕ, 10 ≤ K →
    (∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ x : Site d, 0 ≤ phi d K L x ∧ phi d K L x ≤ C) ∧
    ∀ L : ℕ, 2 ≤ L → ∀ y ∈ cube d L, ∀ V : Finset (Site d), box d ((K + 3) * L) ⊆ V →
      let v : V → ℝ := fun j => phi d K L ((j : Site d) - y)
      (∀ j : V, (j : Site d) - y ∈ box d (K * L) →
        v j - (walk d V).mulVec v j
          = if (j : Site d) - y ∈ cube d L then ((L : ℝ) ^ 2)⁻¹ else 0) ∧
      (∀ j : V, (j : Site d) - y ∉ box d (K * L) → v j = 0) ∧
      ∑ j ∈ Finset.univ.filter (fun j : V => (j : Site d) - y ∉ box d (K * L)),
          (walk d V).mulVec v j
        = (L : ℝ) ^ ((d : ℤ) - 2)

def pR1 : Prop := SharedUsed → GreenBasic → GreenFree → ShiftedTest

/-- R2, `eq:response` (l.698-708). -/
def pR2 : Prop :=
  SharedUsed → RestUsed → GreenBasic → GreenFree → LeMean → ShiftedTest → Response

theorem response_of_cuts (r1 : pR1) (r2 : pR2) : PieceResponse := fun sh re gb gf me =>
  r2 sh re gb gf me (r1 sh gb gf)

end ArwLower
