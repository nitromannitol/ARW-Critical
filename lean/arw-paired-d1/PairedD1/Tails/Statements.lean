/-
The centring at `ρ n` (l.695-702), from the density theorem, the count bound about some `k n`, and
the product bound for prefixes and suffixes. Definitions, statements and the assembly
`partE_of`. Line numbers "l." are those of `paired.tex`.
-/
import PairedD1.Headline
import PairedD1.Common.Model
import PairedD1.Pile.Statements
import PairedD1.Balanced.Statements

open Filter ArwMonotonicity ArwDensity ArwHyper ArwPoint ArwThermodynamic.Sandpile
open scoped Topology Classical

namespace ArwPaired

/-! ### The statements passed between the steps -/

/-- `scale:eq:count` (l.689-693) at the exponent `b`, for every stationary law of the chain: the
number of particles on `[1, n]` is within `t n ^ b` of `k n`. -/
def CountAt (b c C : ℝ) (k : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ p : (seg 1 n → Bool) → ℝ, IsStationary p → ∀ t : ℝ, 1 ≤ t →
    tailP n p (seg 1 n) (k n) (t * (n : ℝ) ^ b) ≤ C * Real.exp (-(c * t))

/-- l.689-693: for every `b` between `1/2` and `1` there are such numbers `k n`. -/
def CountStat : Prop :=
  ∀ b : ℝ, 1 / 2 < b → b < 1 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : ℕ → ℝ, CountAt b c C k

/-- l.695-700: the same numbers `k n` are within `n ^ b log (2 n)` of `ρ n`. -/
def Centred : Prop :=
  ∀ b : ℝ, 1 / 2 < b → b < 1 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : ℕ → ℝ, CountAt b c C k ∧
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      |k n - (rhoCS 1 : ℝ) * n| ≤ K * (n : ℝ) ^ b * Real.log (2 * n)

/-- `scale:th:main`, l.366-371: under `π_n`, all prefixes `[1, j]` and all suffixes
`[n - j + 1, n]` at once, at the scale `n ^ β` of the whole interval. The empty prefix is left
out; its count and its centre are both zero. -/
def EndsTheorem : Prop :=
  ∀ β : ℝ, 1 / 2 < β → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ p : (seg 1 n → Bool) → ℝ, IsStationary p → ∀ t : ℝ, 1 ≤ t →
      ∑ y ∈ Finset.univ.filter (fun y : seg 1 n → Bool => ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧
          (t * (n : ℝ) ^ β < |(countIn (seg 1 n) (seg 1 j) y : ℝ) - (rhoCS 1 : ℝ) * j| ∨
            t * (n : ℝ) ^ β
              < |(countIn (seg 1 n) (seg ((n : ℤ) - j + 1) j) y : ℝ) - (rhoCS 1 : ℝ) * j|)), p y
        ≤ C * Real.exp (-(c * t))

/-! ### E1: the three forms of one probability -/

/-- The tail of the common part is the tail of the headline statements, for every model with the
bits of the sandpile. -/
def TailLine : Prop :=
  ∀ lam : Model, lam.bits = parityRow → ∀ n : ℕ, 1 ≤ n → ∀ p : (seg 1 n → Bool) → ℝ,
    IsStationary p → ∀ (I : Finset (Site 1)) (m a : ℝ), tailS lam n I m a = tailP n p I m a

/-- `PileLaw` read for `lineStat`. -/
def LineBridge : Prop := ModelsExist → PileLaw → TailLine

/-- The tail on the interval `{x, ..., x + m - 1}` is the probability of an event on its
pattern. This is the form in which `WindowProduct` applies. -/
def TailWindow : Prop :=
  ∀ (n m : ℕ) (x : ℤ), 1 ≤ x → x + m ≤ n + 1 → ∀ (p : (seg 1 n → Bool) → ℝ) (μ a : ℝ),
    tailP n p (seg x m) μ a = probP n p x m {w | a < |(cnt w : ℝ) - μ|}

/-- `CountBound` of the common part (l.689-693) in the form `CountStat`. The numbers `k n` of
`CountBound` do not depend on the model beyond its bits. -/
def CountFromBound : Prop :=
  ∀ lam : Model, lam.bits = parityRow → ∀ 𝓜 : Set Model, lam ∈ 𝓜 → CountBound 𝓜 → TailLine →
    CountStat

/-! ### E2: the limit of `k n / n` (l.695) -/

/-- l.695, from `t:dens` and `scale:eq:count`: both concentrate the number of particles. -/
def CentreLimit : Prop :=
  PileChain → DensTheorem → ∀ (b c C : ℝ) (k : ℕ → ℝ), b < 1 → 0 < c → 0 < C → CountAt b c C k →
    Tendsto (fun n : ℕ => k n / n) atTop (𝓝 (rhoCS 1 : ℝ))

/-! ### E3: doubling (l.696-700) -/

/-- l.696-700: `eq:prod` for the two halves of `[1, 2 n]`, one a prefix and one a suffix, and
`scale:eq:count` on `[1, 2 n]`; the two events meet. -/
def Doubling : Prop :=
  PileChain → WindowProduct → TailWindow → ∀ (b c C : ℝ) (k : ℕ → ℝ), 0 < c → 0 < C →
    CountAt b c C k → ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      |k (2 * n) - 2 * k n| ≤ K * (n : ℝ) ^ b * Real.log (2 * n)

/-! ### E4: the sum over dyadic scales (l.700) -/

/-- l.700: real numbers only. -/
def DyadicSum : Prop :=
  ∀ (ρ b K : ℝ) (k : ℕ → ℝ), b < 1 → 0 < K → Tendsto (fun n : ℕ => k n / n) atTop (𝓝 ρ) →
    (∀ n : ℕ, 1 ≤ n → |k (2 * n) - 2 * k n| ≤ K * (n : ℝ) ^ b * Real.log (2 * n)) →
      ∃ K' : ℝ, 0 < K' ∧ ∀ n : ℕ, 1 ≤ n → |k n - ρ * n| ≤ K' * (n : ℝ) ^ b * Real.log (2 * n)

/-! ### E5: prefixes and suffixes (l.702) -/

/-- l.702: `eq:prod` costs at most the factor `j + 1` on a prefix or suffix of length `j`; then
`scale:eq:count` and the centring at the length `j`, and the union over the `2 n` intervals. The
powers of `n` are absorbed by `β > b`. -/
def EndsFromCentred : Prop :=
  PileChain → WindowProduct → TailWindow → Centred → EndsTheorem

/-! ### The assembly -/

/-- What this file gives: `scale:th:main`, and the count premise of the common part for the
sandpile. -/
def PartE : Prop := EndsTheorem ∧ NeedCount (pileModels (rhoCS 1 : ℝ))

theorem partE_of (models : ModelsExist) (law : PileLaw) (chain : PileChain)
    (window : WindowProduct) (dens : DensTheorem)
    (count : CountBound (pileModels (rhoCS 1 : ℝ)))
    (hρ : (rhoCS 1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (pBridge : LineBridge) (pTail : TailWindow) (pCount : CountFromBound)
    (pLimit : CentreLimit) (pDouble : Doubling) (pDyadic : DyadicSum)
    (pEnds : EndsFromCentred) : PartE := by
  have hline : TailLine := pBridge models law
  obtain ⟨lam0, hlam0⟩ := models.2.1 _ hρ
  have hstat : CountStat := pCount lam0 hlam0.1 _ hlam0 count hline
  have hcentred : Centred := by
    intro b hb hb1
    obtain ⟨c, C, hc, hC, k, hk⟩ := hstat b hb hb1
    have hlim := pLimit chain dens b c C k hb1 hc hC hk
    obtain ⟨K, hK, hd⟩ := pDouble chain window pTail b c C k hc hC hk
    exact ⟨c, C, hc, hC, k, hk, pDyadic _ b K k hb1 hK hlim hd⟩
  have hends : EndsTheorem := pEnds chain window pTail hcentred
  refine ⟨hends, ?_⟩
  intro lam β hlam hβ
  obtain ⟨c, C, hc, hC, h⟩ := hends β hβ
  refine ⟨c, C, hc, hC, fun n k hk hkn t ht => ?_⟩
  have hn : 1 ≤ n := hk.trans hkn
  obtain ⟨p, hp, -⟩ := chain n hn
  rw [hline lam hlam.1 n hn p hp, hlam.2]
  refine le_trans ?_ (h n hn p hp t ht)
  unfold tailP
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun y _ _ => hp.1 y)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact ⟨k, hk, hkn, Or.inl hy⟩

end ArwPaired

#print axioms ArwPaired.partE_of
