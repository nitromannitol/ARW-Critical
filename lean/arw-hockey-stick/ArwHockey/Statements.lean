/-
Activated random walk: the hockey stick on wired boxes.

STATEMENTS ONLY: definitions and `def ... : Prop`. Nothing here is proved.

Text: supplementary/stationary-state/hockey.tex, SHA256
1098b474cff50d3beec56de3b48fe5d54d936c96f7cdb3201d4effa6fbeb3318. Line numbers are lines of that file.

Model: symmetric nearest-neighbour walk on `ℤ^d`, `d ≥ 1`, sleep rate `lam` with `0 < lam` (finite).
The finite network `grid`, the terminal law `law`, the addition operator `addAt` and `StochLE` are
those of the library `ArwMonotonicity`; the chain `driven`, the Poisson laws `mu` and the threshold
`rhoC` are those of the library `ArwDensity`.

THE THRESHOLD. `zeta_c` in the text (lines 49-56) is the threshold of Rolla, Sidoravicius and Zindy
for fixation of the continuous-time system. In every statement here it is `ArwDensity.rhoC`: the
supremum of the Poisson means at which the number of instructions used at the origin of the boxes
`{-n, ..., n}^d`, in the representation by stacks of instructions, is tight. That the two numbers
are equal is read off the literature (L. T. Rolla, Activated random walks on `ℤ^d`,
arXiv:1906.05037, Theorem 2.7 with Corollary 2.8, and Theorem 2.13) and is not formalized.

Not formalized: continuous time, the odometer of the chain, rates of convergence.
-/
import ArwDensity.Defs

open Filter MeasureTheory ArwMonotonicity ArwDensity ProbabilityTheory
open scoped Topology NNReal

namespace ArwHockey

/-- Line 58: `V_L = {1, ..., L}^d`. It has `L ^ d` sites. -/
def vbox (d L : ℕ) : Finset (Site d) :=
  Finset.Icc (fun _ => (1 : ℤ)) (fun _ => (L : ℤ))

/-- Lines 58-60, on any finite set: the law of the stable configuration after `k` additions at
independent uniform sites, starting from the empty set. A pattern is `true` at a sleeper.
On the empty set and `k ≥ 1` this is the zero function; no statement uses that case. -/
noncomputable def chain (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (k : ℕ) : (V → Bool) → ℝ :=
  (driven d lam V)^[k] (Pi.single (fun _ => false) 1)

/-- Line 60 and lines 76-78: the law of the whole trajectory `w_0, ..., w_K`. The factor
`driven d lam V (Pi.single x 1) y` is the probability of going from `x` to `y` in one step. -/
noncomputable def pathLaw (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (K : ℕ)
    (γ : Fin (K + 1) → (V → Bool)) : ℝ :=
  (if γ 0 = fun _ => false then 1 else 0) *
    ∏ j : Fin K, driven d lam V (Pi.single (γ j.castSucc) 1) (γ j.succ)

/-- Line 59 and line 61: `|w| / n` with `n = L ^ d`. -/
noncomputable def frac {d L : ℕ} (y : vbox d L → Bool) : ℝ :=
  (occ y : ℝ) / (L : ℝ) ^ d

/-- The limiting curve `min {t, zeta_c}` (lines 67-70 and 74), with `rhoC` for `zeta_c`. -/
noncomputable def curve (d : ℕ) (lam t : ℝ) : ℝ :=
  min t (rhoC d lam : ℝ)

/-- The laws used below are probability laws, and the path law has the laws of `chain` as its
marginals. This says that the sums in the statements are probabilities and expectations. -/
def ChainProb : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ V : Finset (Site d), V.Nonempty →
    (∀ k : ℕ, (∀ y, 0 ≤ chain d lam V k y) ∧ ∑ y, chain d lam V k y = 1) ∧
    ∀ K : ℕ, (∀ γ, 0 ≤ pathLaw d lam V K γ) ∧ (∑ γ, pathLaw d lam V K γ = 1) ∧
      ∀ (k : Fin (K + 1)) (y : V → Bool),
        (∑ γ ∈ Finset.univ.filter (fun γ : Fin (K + 1) → (V → Bool) => γ k = y),
          pathLaw d lam V K γ) = chain d lam V k y

/-- Proposition `prop:bound` (lines 153-158): for every finite set, every site of it and every
number of active particles at each site, the probability that the site is occupied after
stabilization is at most the threshold. -/
def OneSiteBound : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ (U : Finset (Site d)) (z : U) (h : U → ℕ),
    (∑ y ∈ Finset.univ.filter (fun y : U → Bool => y z = true), law (grid d lam U) h y)
      ≤ (rhoC d lam : ℝ)

/-- Theorem `th:main`, equation `eq:uniform` (lines 73-75):
`sup_k E |Y_k / n - min (k / n, zeta_c)| → 0`. Written with `ε`, so that no supremum of a real
family enters. -/
def HockeyMean : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, ∀ k : ℕ,
    ∑ y, chain d lam (vbox d L) k y * |frac y - curve d lam ((k : ℝ) / (L : ℝ) ^ d)| ≤ ε

/-- Theorem `th:main`, equation `eq:hockey` (lines 63-71): for every `t ≥ 0`,
`Y_{⌊t n⌋} / n → min (t, zeta_c)` in probability. -/
def HockeyProb : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun L : ℕ =>
      ∑ y ∈ Finset.univ.filter (fun y : vbox d L → Bool => ε < |frac y - curve d lam t|),
        chain d lam (vbox d L) ⌊t * (L : ℝ) ^ d⌋₊ y) atTop (𝓝 0)

open Classical in
/-- Theorem `th:main`, last assertion (lines 76-78): the convergence holds in probability in the
uniform norm on every bounded time interval `[0, T]`. The index `⌊t n⌋` of a time `t ≤ T` is at
most `⌊T n⌋`, so a trajectory of that length contains it. -/
def HockeyPath : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun L : ℕ =>
      ∑ γ ∈ Finset.univ.filter
          (fun γ : Fin (⌊T * (L : ℝ) ^ d⌋₊ + 1) → (vbox d L → Bool) =>
            ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ ∃ j : Fin (⌊T * (L : ℝ) ^ d⌋₊ + 1),
              (j : ℕ) = ⌊t * (L : ℝ) ^ d⌋₊ ∧ ε < |frac (γ j) - curve d lam t|),
        pathLaw d lam (vbox d L) ⌊T * (L : ℝ) ^ d⌋₊ γ) atTop (𝓝 0)

/-- Lines 215-218, the Poisson formulation: stabilizing independent Poisson(`t`) numbers of active
particles on `V_L`, the retained density converges to `min (t, zeta_c)` in mean. -/
def HockeyPoisson : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ t : ℝ≥0,
    Tendsto (fun L : ℕ => ∑ y, mu d lam (vbox d L) t y * |frac y - curve d lam t|) atTop (𝓝 0)

/-
Not restated, because the library proves it in this form: Proposition `prop:order`
(lines 145-151) is `ArwMonotonicity.inputMonotonicity` and `ArwMonotonicity.domainMonotonicity`.

Not stated, because the proof here does not use them: Lemma `lem:poisson` (lines 467-476)
and Lemma `lem:delete` (lines 310-319).
-/

end ArwHockey
