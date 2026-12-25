import StoredChipsGroups.Statements
import StoredChips.StackReadingLeastAction

/-!
The claims from which the two theorems on groups of `q` chips are proved, one statement for each
main step. The claim `LeastAction` is proved in `LeastAction.lean`, and so on. `EndLaws` and
`ProductStationary` follow from the claims before them: `EndLawsFromLists`, `ProductStationaryStep`
and `DensityStep` are such last steps and are stated as implications.
-/

open MeasureTheory
open scoped ENNReal

namespace StoredChips.Groups

/-! ### The run read from given directions -/

/-- `t` steps of stabilization read from lists of directions: the toppling of `i` uses the next `a`
directions of `i`. The site is that of `step`. -/
noncomputable def gfwd {d : ℕ} (q a : ℕ) {V : Finset (Site d)} :
    ℕ → (V → ℕ) → (V → ℕ → Fin d × Bool) → (V → ℕ)
  | 0, η, _ => η
  | t + 1, η, e =>
    open Classical in
    if h : ∃ i, q * a ≤ η i then
      gfwd q a t (topple q a η h.choose fun k => e h.choose (k : ℕ))
        (Function.update e h.choose fun n => e h.choose (n + a))
    else η

/-- The heights of the cyclic rule along its lists: from `h`, the height after `n` chips is
`h + n` in `Fin a`. -/
def cycSeq {d a : ℕ} {V : Finset (Site d)} (h : V → Fin (a - 1 + 1)) : V → ℕ → Fin (a - 1 + 1) :=
  fun i n => h i + Fin.ofNat _ n

/-! ### The cyclic rule -/

/-- **CyclicRuleRows.** The cyclic rule of `a` has the largest height `a - 1`, and the row of `h` is
the point `h + 1`. (That it is a `Rule`, with an irreducible matrix, is proved where `cyc` is
defined.) -/
def CyclicRuleRows : Prop :=
  ∀ (a : ℕ) (ha : 2 ≤ a), (cyc a ha).B = a - 1 ∧ ∀ h, (cyc a ha).K h = PMF.pure (h + 1)

/-! ### The bridge to the cyclic rule -/

/-- **RunFromLists.** A run of the groups has the law of the run read from independent lists of
uniform directions. -/
def RunFromLists : Prop :=
  ∀ (q a d : ℕ) [NeZero d] (V : Finset (Site d)) (t : ℕ) (m y : V → ℕ),
    HeightStacks.dirStack (HeightStacks.gridNet d V) {e | gfwd q a t m e = y} = run q a t m y

/-- **LeastAction.** The run ends at the stable configuration `y` exactly if there is a least
vector `N` of numbers of topplings that leaves every site stable, and `y` is the configuration it
leaves. So the order of the topplings does not matter. -/
def LeastAction : Prop :=
  ∀ (q a d : ℕ), 1 ≤ q → 1 ≤ a → ∀ (V : Finset (Site d)) (e : V → ℕ → Fin d × Bool)
    (m y : V → ℕ), (∀ i, y i < q * a) →
    ((∃ t, gfwd q a t m e = y) ↔
      ∃ N : V → ℕ,
        IsLeast {N : V → ℕ | ∀ i, m i + q * HeightStacks.arrN e (fun j => a * N j) i
          < q * a * (N i + 1)} N ∧
        ∀ i, y i + q * a * N i = m i + q * HeightStacks.arrN e (fun j => a * N j) i)

/-- **QuotientsFollow.** Along the same lists the quotients follow the cyclic rule and the
remainders stay. The groups that start with `q (h + w) + r` chips, `r < q`, end at `q η + ξ` exactly
if `ξ = r` and the cyclic rule from the heights `h` with `w` waiting chips ends at `η` with no chip
waiting. -/
def QuotientsFollow : Prop :=
  ∀ (q a : ℕ) (ha : 2 ≤ a) (d : ℕ), 1 ≤ q → ∀ (V : Finset (Site d))
    (e : V → ℕ → Fin d × Bool) (s : State (cyc a ha) V) (r : V → Fin q)
    (η : Heights (cyc a ha) V) (ξ : V → Fin q),
    (∃ t, gfwd q a t (fun i => q * ((s.1 i : ℕ) + s.2 i) + (r i : ℕ)) e = val (join ha η ξ)) ↔
      ξ = r ∧ ∃ t, HeightStacks.fwd t s e (cycSeq s.1) = (η, 0)

/-- **EndLaws**, the equality of the end laws: from `q (h + w) + r` chips the groups end at
`q η + ξ` with the probability that the cyclic rule from `(h, w)` ends at `η`, if `ξ = r`, and `0`
if not. -/
def EndLaws : Prop :=
  ∀ (q a : ℕ) (ha : 2 ≤ a) (d : ℕ) [NeZero d], 1 ≤ q → ∀ (V : Finset (Site d))
    (s : State (cyc a ha) V) (r : V → Fin q) (η : Heights (cyc a ha) V) (ξ : V → Fin q),
    ends q a (fun i => q * ((s.1 i : ℕ) + s.2 i) + (r i : ℕ)) (val (join ha η ξ))
      = if ξ = r then StoredChips.ends s η else 0

/-- **EndLawsFromLists**, the last step: the run from lists and the correspondence along the lists
give `EndLaws`. -/
def EndLawsFromLists : Prop := RunFromLists → QuotientsFollow → EndLaws

/-! ### The product law is stationary -/

/-- **OneChipAdded.** One chip at `i` raises the remainder at `i` by one modulo `q`; the quotient
gets a chip exactly when the remainder wraps. -/
def OneChipAdded : Prop :=
  ∀ (q a : ℕ) (ha : 2 ≤ a) (d : ℕ) [NeZero d] (hq : 1 ≤ q) (V : Finset (Site d)) (i : V)
    (η η' : Heights (cyc a ha) V) (ξ ξ' : V → Fin q),
    ends q a (val (join ha η ξ) + Pi.single i 1) (val (join ha η' ξ'))
      = if ξ' = Function.update ξ i ⟨((ξ i : ℕ) + 1) % q, Nat.mod_lt _ hq⟩ then
          (if (ξ i : ℕ) + 1 = q then StoredChips.ends (η, Pi.single i 1) η'
           else if η' = η then 1 else 0)
        else 0

/-- **HeightsAndRemainders.** The stable configurations are the pairs of heights and remainders, one
to one. -/
def HeightsAndRemainders : Prop :=
  ∀ (q a : ℕ) (ha : 2 ≤ a) (d : ℕ), 1 ≤ q → ∀ V : Finset (Site d),
    Function.Bijective fun x : Heights (cyc a ha) V × (V → Fin q) => join ha x.1 x.2

/-- **ProductInvariant.** The product law is unchanged by an addition at every single site. -/
def ProductInvariant : Prop :=
  ∀ (q a : ℕ) (ha : 2 ≤ a) (d : ℕ) [NeZero d], 1 ≤ q → ∀ V : Finset (Site d), V.Nonempty →
    ∀ (p0 : Heights (cyc a ha) V → ℝ) (p : Stable q a V → ℝ),
      StoredChips.IsStationary p0 → IsProduct ha p0 p →
      ∀ (i : V) (y : Stable q a V), ∑ x, p x * ends q a (val x + Pi.single i 1) (val y) = p y

/-- **ProductStationary.** The product of the stationary law of the cyclic rule with uniform
remainders is a stationary law of the groups. -/
def ProductStationary : Prop :=
  ∀ (q a : ℕ) (ha : 2 ≤ a) (d : ℕ) [NeZero d], 1 ≤ q → ∀ V : Finset (Site d), V.Nonempty →
    ∀ (p0 : Heights (cyc a ha) V → ℝ) (p : Stable q a V → ℝ),
      StoredChips.IsStationary p0 → IsProduct ha p0 p → IsStationary p

/-- **ProductStationaryStep**, the last step: from invariance at every site to stationarity for the
driven chain. -/
def ProductStationaryStep : Prop := HeightsAndRemainders → ProductInvariant → ProductStationary

/-! ### Uniqueness -/

/-- **AtMostOneStationary.** On a nonempty set the driven chain of the groups has at most one
stationary law. -/
def AtMostOneStationary : Prop :=
  ∀ (q a : ℕ), 2 ≤ a → ∀ (d : ℕ) [NeZero d], 1 ≤ q → ∀ V : Finset (Site d), V.Nonempty →
    ∀ p p' : Stable q a V → ℝ, IsStationary p → IsStationary p' → p = p'

/-! ### The mean -/

/-- **MeanOfProduct.** Concentration of the cyclic rule gives the limit of its mean average height;
and the mean under the product law is `q` times the mean under `p0`, plus `(q - 1) / 2`. -/
def MeanOfProduct : Prop :=
  (∀ (a : ℕ) (ha : 2 ≤ a) (d : ℕ) [NeZero d] (ρ : ℝ), Concentration (cyc a ha) d ρ →
    ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ (z : Site d) (m : ℕ), M ≤ m →
      ∀ p0 : Heights (cyc a ha) (cube z m) → ℝ, StoredChips.IsStationary p0 →
        |mean p0 StoredChips.average - ρ| ≤ δ) ∧
  ∀ (q a : ℕ) (ha : 2 ≤ a) (d : ℕ), 1 ≤ q → ∀ V : Finset (Site d), V.Nonempty →
    ∀ (p0 : Heights (cyc a ha) V → ℝ) (p : Stable q a V → ℝ),
      ∑ x, p0 x = 1 → IsProduct ha p0 p →
      mean p density = (q : ℝ) * mean p0 StoredChips.average + ((q : ℝ) - 1) / 2

/-! ### The variance -/

/-- **VarianceOfProduct.** The variance formula under the product law. -/
def VarianceOfProduct : Prop :=
  ∀ (q a : ℕ) (ha : 2 ≤ a) (d : ℕ), 1 ≤ q → ∀ (V : Finset (Site d))
    (p0 : Heights (cyc a ha) V → ℝ) (p : Stable q a V → ℝ),
    ∑ x, p0 x = 1 → IsProduct ha p0 p → ∀ I : Finset V,
      var p (chips I) = (q : ℝ) ^ 2 * var p0 (chips I) + ((q : ℝ) ^ 2 - 1) / 12 * (I.card : ℝ)

/-! ### The assembly of Theorem 1 -/

/-- **DensityStep**, the last step for Theorem 1: the density theorem gives `ρ`. -/
def DensityStep : Prop :=
  StoredChips.DensityTheorem → ProductStationary → HeightsAndRemainders → AtMostOneStationary →
    MeanOfProduct → VarianceOfProduct → Theorem1

/-! ### The line -/

/-- **PairLineBound.** An interval of `m` sites has `m` sites; and the cyclic rule of `2`, the
sandpile with two chips, has a power saving in the variance on every interval. -/
def PairLineBound : Prop :=
  (∀ (n m : ℕ) (s : ℤ), 1 ≤ s → s + (m : ℤ) ≤ (n : ℤ) + 1 → (interval n s m).card = m) ∧
  ∃ β C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < C ∧ CyclicLineBound 2 le_rfl β C

end StoredChips.Groups
