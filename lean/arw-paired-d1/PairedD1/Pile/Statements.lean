/-
The driven stochastic sandpile on an interval: the Green function of the interval, the driven chain
read on the line, the fair bits below the terminal pattern, the product bound over blocks, and the
existence of the two families of models. `partA_of` takes these results from the single statements.
Line numbers "l." are those of `paired.tex`.
-/
import PairedD1.Headline
import PairedD1.Common.Model
import PairedD1.Common.FirstBound
import Thermodynamic.Sandpile.Root

open MeasureTheory ArwStacks ArwDensity ArwHyper ArwThermodynamic.Sandpile

namespace ArwPaired

/-! ### The Green function of the interval (l.128-132) -/

/-- l.131-132: the explicit formulas on `1, ..., n` (here `i` stands for the site `i + 1`), and
the bounds that follow from them. -/
def LineGreen : Prop :=
  ∀ n : ℕ,
    (∀ i j : Fin n, (lineZ n).green i j
      = 2 * (((min i.1 j.1 : ℕ) : ℝ) + 1) * ((n : ℝ) - ((max i.1 j.1 : ℕ) : ℝ)) / ((n : ℝ) + 1)) ∧
    (∀ i : Fin n, ∑ j, (lineZ n).green i j = ((i.1 : ℝ) + 1) * ((n : ℝ) - (i.1 : ℝ))) ∧
    ∀ i j : Fin n, 0 ≤ (lineZ n).green i j ∧ (lineZ n).green i j ≤ (lineZ n).green j j ∧
      (lineZ n).green j j ≤ (n : ℝ)

/-- l.128-132: the bounds for every set `V` inside an interval of length `n`. -/
def LineGreenSub : Prop :=
  ∀ (n : ℕ) (S : Finset (Fin n)) (i j : S),
    0 ≤ ((lineZ n).restrict S).green i j ∧
      ((lineZ n).restrict S).green i j ≤ ((lineZ n).restrict S).green j j ∧
      ((lineZ n).restrict S).green j j ≤ (n : ℝ) ∧
      ∑ k, ((lineZ n).restrict S).green i k ≤ (n : ℝ) ^ 2

/-! ### The driven chain read on the line (l.73, 139-142) -/

/-- The network of the walk on `seg 1 n` and the line network have the same terminal law. -/
def StatLine : Prop :=
  ∀ n : ℕ, Measure.map (fun (y : seg 1 n → Bool) (i : Fin n) => y (segSite n i))
      ((gridNet 1 (seg 1 n)).stat parityBits)
    = (lineZ n).stat parityBits

/-- l.73, 142: the stationary law of the driven chain on `1, ..., n` is the terminal law of the
line. This is the form in which the other parts meet `p` of the headline statements. -/
def PileLaw : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ p : (seg 1 n → Bool) → ℝ, IsStationary p → ∀ A : Set (Fin n → Bool),
    open Classical in
    ∑ y ∈ Finset.univ.filter (fun y : seg 1 n → Bool => (fun i => y (segSite n i)) ∈ A), p y
      = ((lineZ n).stat parityBits).real A

/-! ### The fair bits below the terminal pattern (l.173) -/

/-- The minimality event increases with the phases, on every net. l.173 uses it. -/
def RisingGo : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A : V → Type) (net : Net V A) (e : Dirs A)
    (h h' : V → Bool), (∀ i, h i = true → h' i = true) →
      (e, fun i (k : ℤ) => xor (h i) (decide (Odd k))) ∈ net.Gev →
        (e, fun i (k : ℤ) => xor (h' i) (decide (Odd k))) ∈ net.Gev

/-- l.173: the terminal pattern dominates independent fair bits. -/
def FairBelow : Prop :=
  ∀ (n : ℕ) (A : Set (Fin n → Bool)), IsLowerSet A →
    ((lineZ n).stat parityBits).real A
      ≤ (Measure.infinitePi fun _ : Fin n => (coin (1 / 2)).toMeasure).real A

/-- Harris's inequality for the fair phases, direction by direction. -/
def FairFromRising : Prop := RisingGo → FairBelow

/-- The sandpile form of `EmptyHalf` (the walk has `1 / (1 + λ)` for `1 / 2`): no particle in the
right half is rare. The site of `i` is `i + 1`. -/
def EmptyHalfPile : Prop :=
  ∀ n : ℕ, ((lineZ n).stat parityBits).real
      {x | ∀ i : Fin n, n ≤ 2 * (i.1 + 1) → x i = false} ≤ (1 / 2 : ℝ) ^ (n / 2)

def HalfFromFair : Prop := FairBelow → EmptyHalfPile

/-- The same as the premise `EmptyHalf` of the common part, for the sandpile: here the bit `false`
has probability `1 / 2`. -/
def HalfForPile : Prop := ModelsExist → EmptyHalfPile → ∀ ρ : ℝ, EmptyHalf (pileModels ρ)

/-! ### The product bound over blocks (l.174-175), for both models -/

/-- Independent sites with a stationary one-site law give a stationary law of the bits. -/
def AllStationary : Prop :=
  ∀ (M : Model) (V : Type) [Fintype V] [DecidableEq V], Stationary (M.all V)

/-- `eq:prod`, l.174: the block `i` has the sites `s i + 1, ..., s (i + 1)`. Empty blocks are
allowed. -/
def BlockProduct : Prop :=
  ∀ (M : Model) (h : ℕ) (s : ℕ → ℕ), s 0 = 0 → (∀ i < h, s i ≤ s (i + 1)) →
    ∀ E : (i : ℕ) → Set (Fin (s (i + 1) - s i) → Bool),
      ((lineZ (s h)).stat (M.all _)).real
          {x | ∀ i < h, block (s i) (s (i + 1) - s i) x ∈ E i}
        ≤ (∏ i ∈ Finset.range h, (((s (i + 1) - s i : ℕ) : ℝ) + 1)) / ((s h : ℝ) + 1)
          * ∏ i ∈ Finset.range h, ((lineZ (s (i + 1) - s i)).stat (M.all _)).real (E i)

/-- `eq:prod` for one window of the sandpile (l.174, used at l.702, 1798, 2040). The two
complements of the window have `x - 1` and `n - x - m + 1` sites. -/
def WindowProduct : Prop :=
  ∀ (n m : ℕ) (x : ℤ), 1 ≤ m → 1 ≤ x → x + m ≤ n + 1 →
    ∀ p : (seg 1 n → Bool) → ℝ, IsStationary p →
    ∀ q : (seg 1 m → Bool) → ℝ, IsStationary q → ∀ E : Set (Fin m → Bool),
      probP n p x m E
        ≤ ((m : ℝ) + 1) * (x : ℝ) * ((n : ℝ) - (x : ℝ) - (m : ℝ) + 2) / ((n : ℝ) + 1)
          * probP m q 1 m E

/-- Three blocks, two of them with the sure event. -/
def WindowFromBlock : Prop := ModelsExist → BlockProduct → PileLaw → WindowProduct

/-! ### The part -/

/-- What this file gives to the rest. -/
def PartA : Prop :=
  ModelsExist ∧ LineGreen ∧ LineGreenSub ∧ PileChain ∧ PileLaw ∧ FairBelow ∧ EmptyHalfPile ∧
    (∀ ρ : ℝ, EmptyHalf (pileModels ρ)) ∧ BlockProduct ∧ WindowProduct

theorem partA_of (pModels : ModelsExist) (pGreen : LineGreen) (pSub : LineGreen → LineGreenSub) (pLine : StatLine)
    (pInv : StatInvariant) (pUniq : StationaryUnique) (pRising : RisingGo)
    (pFair : FairFromRising) (pHalf : HalfFromFair) (pHalfPile : HalfForPile) (pStat : AllStationary)
    (pProd : AllStationary → BlockProduct) (pWindow : WindowFromBlock) : PartA := by
  have hne : ∀ n : ℕ, 1 ≤ n → (seg 1 n).Nonempty := fun n hn =>
    ⟨(segSite n ⟨0, hn⟩).1, (segSite n ⟨0, hn⟩).2⟩
  have hchain : PileChain := fun n hn =>
    ⟨statVec 1 (seg 1 n), (pInv 1 _ (hne n hn)).2,
      fun q hq => pUniq 1 _ q _ hq (pInv 1 _ (hne n hn)).2⟩
  have hlaw : PileLaw := by
    intro n hn p hp A
    have hp' : p = statVec 1 (seg 1 n) := pUniq 1 _ p _ hp (pInv 1 _ (hne n hn)).2
    have := (pInv 1 _ (hne n hn)).1
    have hm : Measurable (fun (y : seg 1 n → Bool) (i : Fin n) => y (segSite n i)) :=
      measurable_of_finite _
    rw [← pLine n, measureReal_def, Measure.map_apply hm (Set.toFinite A).measurableSet, hp']
    unfold statVec
    rw [← ENNReal.toReal_sum (fun x _ => measure_ne_top _ _), sum_measure_singleton]
    congr 2
    ext y
    simp
  have hfair : FairBelow := pFair pRising
  have hprod : BlockProduct := pProd pStat
  exact ⟨pModels, pGreen, pSub pGreen, hchain, hlaw, hfair, pHalf hfair,
    pHalfPile pModels (pHalf hfair), hprod, pWindow pModels hprod hlaw⟩

end ArwPaired
