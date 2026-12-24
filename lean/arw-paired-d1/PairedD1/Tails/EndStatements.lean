/-
What the last section of the text adds to the common part of the two models: the coupling step of
the strip estimate when the coupling of the stacks has an error, the end of `th:full`, and
`co:poly`. Definitions, statements and the assemblies. Line numbers "l." are those of `paired.tex`.
-/
import PairedD1.Headline
import PairedD1.Common.Model
import PairedD1.Pile.Statements
import PairedD1.Gaps.Statements
import PairedD1.Balanced.Statements
import PairedD1.Variance.Steps

open MeasureTheory ArwStacks ArwDensity ArwHyper ArwHyper.Variance

namespace ArwPaired

/-! ### The coupling step of the strip estimate (l.1574-1577) -/

/-- l.1574-1577 and 1587-1589. The step is `StripCouplePiece 𝓜` of `Gaps/Statements.lean`: `Variance.StripCouplePiece`
with the premise `Paths.GapCoupling`, which has error zero and is that of activated random walk, replaced by
`GapCoupling`. The other three parts of the strip estimate are those of the common part. -/
theorem strip_of (𝓜 : Set Model) (corner : StripCornerPiece 𝓜) (square : StripSquarePiece 𝓜)
    (couple : ArwPaired.StripCouplePiece 𝓜) (limit : StripLimitPiece 𝓜) :
    ArwPaired.StripPiece 𝓜 := by
  intro hEv hData hRefl hId hGood hRes hLocal hGap hLimit hSL hST hScale hRate hFam
  have hc := corner hId hGood hRes hLocal hSL hST hScale hRate
  have hd := couple (square hc hGood hScale) hId hGood hSL hST hScale hRate hGap
  exact limit hd hEv hData hRefl hLimit hScale hFam

/-! ### The end of `th:full` (l.1789) -/

/-- l.1789: the failure that is supposed at l.1542 is impossible, so the odometer error of the line
has a bound with an exponent below `1 / 2`. The assembly gets it from the contradiction. -/
def NoFailure (𝓜 : Set Model) : Prop := ∀ M ∈ 𝓜, ∃ β : ℝ, β < 1 / 2 ∧ HasBound M β

/-- l.1789: part 2 of the critical theorem (`CritTwoRow`, l.736-741) then gives `th:full`. The law
`p` of the headline is the finite law of the line (`PileLaw`). -/
theorem full_of (models : ModelsExist) (density : (ArwPoint.rhoCS 1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (law : PileLaw) (bound : NoFailure (pileModels (ArwPoint.rhoCS 1 : ℝ)))
    (crit : CritTwoRow (pileModels (ArwPoint.rhoCS 1 : ℝ))) : FullTheorem := by
  obtain ⟨M, hM⟩ := models.2.1 _ density
  obtain ⟨β, hβ, hB⟩ := bound M hM
  have h0 : max β 0 < 1 / 2 := max_lt hβ (by norm_num)
  have h1 : max β 0 < (max β 0 + 1 / 2) / 2 := by linarith
  have h2 : (max β 0 + 1 / 2) / 2 < 1 / 2 := by linarith
  have h3 : 0 < (max β 0 + 1 / 2) / 2 := by have := le_max_right β 0; linarith
  obtain ⟨c, C, hc, hC, h⟩ := crit M β _ hM hβ hB h1 h2
  refine ⟨_, c, C, h3, h2, hc, hC, fun n hn p hp t ht => ?_⟩
  have hbits : M.all (Fin n) = parityBits := (models.2.2 (Fin n) M).2 hM.1
  have hseg : Function.Surjective (segSite n) := by
    rintro ⟨v, hv⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hv
    rw [Finset.mem_Ico] at hz
    refine ⟨⟨(z - 1).toNat, by omega⟩, Subtype.ext (funext fun _ => ?_)⟩
    show 1 + (((z - 1).toNat : ℕ) : ℤ) = z
    omega
  have hlaw : ∀ y, p y = lineStat M n y := by
    intro y
    rw [lineStat, hbits, ← law n hn p hp]
    symm
    refine Finset.sum_eq_single_of_mem y (by simp) fun z hz hzy => ?_
    refine absurd (funext fun v => ?_) hzy
    obtain ⟨i, rfl⟩ := hseg v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz
    exact congrFun hz i
  have e : ∀ a b : ℝ, tailP n p (seg 1 n) a b
      = tailS M n (seg 1 n) a b := fun a b =>
    Finset.sum_congr rfl fun y _ => hlaw y
  rw [e, show (ArwPoint.rhoCS 1 : ℝ) = M.rho from hM.2.symm]
  exact h n hn t ht

/-! ### `co:poly` (l.1791-1799) -/

/-- l.1797-1799: cut `{1, ..., n}` into the interval and its two complements (`WindowProduct`),
apply `th:full` on a chain of length `m`, and pay the factor `(m + 1) (m ^ K + 1)` with a larger
exponent. `PileChain` gives the law `q` on `{1, ..., m}`. -/
def PolyPiece : Prop := PileChain → WindowProduct → FullTheorem → PolyTheorem

/-- `th:full` and `co:poly` from the single statements. -/
theorem partH_of (models : ModelsExist) (density : (ArwPoint.rhoCS 1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (chain : PileChain) (law : PileLaw) (window : WindowProduct)
    (bound : NoFailure (pileModels (ArwPoint.rhoCS 1 : ℝ)))
    (crit : CritTwoRow (pileModels (ArwPoint.rhoCS 1 : ℝ))) (poly : PolyPiece) :
    FullTheorem ∧ PolyTheorem :=
  have full := full_of models density law bound crit
  ⟨full, poly chain window full⟩

end ArwPaired
