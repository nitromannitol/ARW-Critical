/-
An avalanche from an endpoint, l.1869-1956, and `th:q`. Line numbers "l." are those of `paired.tex`.

* Sites are integers; the interval is `1, ..., n`. `pile n` is `π_n`, the terminal law of the walk
  on the line with alternating bits. That it is the stationary law of the driven chain is
  `Chain/All.lean`.
* The avalanche lives on the product of `η ~ π_n` with fresh direction lists, as in l.1871-1876:
  `lists x k` is the `k`-th unused direction at `x`, `true` for a step to the right. `η` and the
  lists are independent by construction.
* The data `F_a` of l.1884 are `η` and the lists strictly left of `a`. A conditional probability
  given `F_a` is an integral over the other lists, `splice a L r`.
* `th:q` is stated through `arrive`, the arrival probability of the avalanche of the line network
  (`zL` counts arrivals, the added particle included); `ArriveFresh` identifies it with `q`, the same
  probability on fresh lists, in which the statements here work.
* Used from elsewhere: `BlockProduct` (eq:prod), `FairBelow`, and `FullExp` (a window is rarely
  full), in place of the density below one that l.1945 cites.
-/
import PairedD1.Pile.Statements
import PairedD1.FullWindows.Statements

open MeasureTheory ArwStacks ArwPoint
open scoped Topology ENNReal Classical

namespace ArwPaired.Av

/-- Direction lists: at the site `x`, the directions not yet used. -/
abbrev Lists : Type := ℤ → ℕ → Bool

/-- Independent fair directions. -/
noncomputable def fair : Measure Lists :=
  Measure.infinitePi fun _ : ℤ => Measure.infinitePi fun _ : ℕ => (coin (1 / 2)).toMeasure

/-- `π_n`, line 1871. -/
noncomputable def pile (n : ℕ) : Measure (Fin n → Bool) := (ArwHyper.lineZ n).stat parityBits

/-- The number of particles of `η` at the site `x`, zero outside `1, ..., n`. -/
def occ {n : ℕ} (η : Fin n → Bool) (x : ℤ) : ℤ :=
  if h : 1 ≤ x ∧ x ≤ (n : ℤ) then cond (η ⟨(x - 1).toNat, by omega⟩) 1 0 else 0

/-- Jumps to the right from `y` among the first `u y` directions, and to the left. -/
def rights (l : Lists) (u : ℤ → ℕ) (y : ℤ) : ℕ := ((Finset.range (u y)).filter fun k => l y k = true).card
def lefts (l : Lists) (u : ℤ → ℕ) (y : ℤ) : ℕ := ((Finset.range (u y)).filter fun k => l y k = false).card

/-- Particles delivered to `x` by the sites of `1, ..., N`. -/
def inflow (N : ℤ) (l : Lists) (u : ℤ → ℕ) (x : ℤ) : ℕ :=
  (if 1 ≤ x - 1 ∧ x - 1 ≤ N then rights l u (x - 1) else 0)
    + (if 1 ≤ x + 1 ∧ x + 1 ≤ N then lefts l u (x + 1) else 0)

/-- The number of particles left at `x` after the departures `u`, one particle being added at `1`
(lines 1871-1876). It may be negative. -/
def final {n : ℕ} (N : ℤ) (η : Fin n → Bool) (l : Lists) (u : ℤ → ℕ) (x : ℤ) : ℤ :=
  occ η x + (if x = 1 then 1 else 0) + inflow N l u x - u x

/-- Even departures that leave at most one particle at every site. -/
def Stab (n : ℕ) (η : Fin n → Bool) (l : Lists) (u : ℤ → ℕ) : Prop :=
  (∀ x, ¬ (1 ≤ x ∧ x ≤ (n : ℤ)) → u x = 0) ∧ (∀ x, Even (u x)) ∧
    ∀ x, 1 ≤ x → x ≤ (n : ℤ) → final n η l u x ≤ 1

/-- The departures of the avalanche: at each site the least among the vectors of `Stab`. -/
noncomputable def av (n : ℕ) (η : Fin n → Bool) (l : Lists) (x : ℤ) : ℕ :=
  sInf {k | ∃ u, Stab n η l u ∧ u x = k}

/-- An arrival at `x`, the initial addition counted. -/
def Arr (n : ℕ) (η : Fin n → Bool) (l : Lists) (x : ℤ) : Prop :=
  1 ≤ (if x = 1 then 1 else 0) + inflow n l (av n η l) x

/-- `q_x`, line 1872. -/
noncomputable def q (n : ℕ) (x : ℤ) : ℝ := ((pile n).prod fair).real {p | Arr n p.1 p.2 x}

/-! ### Walks on the lists, one after another -/

/-- One jump of a walker inside `(lo, hi)`: position and number of directions used at each site. -/
def jump (lo hi : ℤ) (l : Lists) (s : ℤ × (ℤ → ℕ)) : ℤ × (ℤ → ℕ) :=
  if lo < s.1 ∧ s.1 < hi then
    (s.1 + cond (l s.1 (s.2 s.1)) 1 (-1), Function.update s.2 s.1 (s.2 s.1 + 1))
  else s

/-- The times at which the walker is outside `(lo, hi)`. -/
def outTimes (lo hi : ℤ) (l : Lists) (s : ℤ × (ℤ → ℕ)) : Set ℕ :=
  {t | ¬ (lo < ((jump lo hi l)^[t] s).1 ∧ ((jump lo hi l)^[t] s).1 < hi)}

/-- The state when the walker leaves `(lo, hi)`. -/
noncomputable def walk (lo hi : ℤ) (l : Lists) (s : ℤ × (ℤ → ℕ)) : ℤ × (ℤ → ℕ) :=
  (jump lo hi l)^[sInf (outTimes lo hi l s)] s

/-- Walkers `(start, hi)` run one after another. The first component lists, for each walker, its
exit point and its own departures; the second is the total number of directions used. -/
noncomputable def walks (lo : ℤ) (l : Lists) :
    List (ℤ × ℤ) → (ℤ → ℕ) → List (ℤ × (ℤ → ℕ)) × (ℤ → ℕ)
  | [], c => ([], c)
  | w :: ws, c =>
    let e := walk lo w.2 l (w.1, c)
    let r := walks lo l ws e.2
    ((e.1, fun y => e.2 y - c y) :: r.1, r.2)

/-- The directions not yet used. -/
def unused (l : Lists) (c : ℤ → ℕ) : Lists := fun y k => l y (c y + k)

/-- Lists left of `a` from `L`, the others from `r`. -/
def splice (a : ℤ) (L r : Lists) : Lists := fun y => if y < a then L y else r y

/-! ### The block and the artificial procedure -/

/-- `g = ⌈C₀ log 2m⌉`, line 1880. -/
noncomputable def gap (C0 : ℝ) (m : ℕ) : ℕ := ⌈C0 * Real.log (2 * m)⌉₊

/-- The starting sites of the artificial walkers: the particles with `m/2 ≤ x - a ≤ 3m/4`, in
decreasing order (lines 1880, 1886). -/
noncomputable def middle {n : ℕ} (m : ℕ) (a : ℤ) (η : Fin n → Bool) : List ℤ :=
  (((Finset.Icc a (a + m)).filter fun x =>
    (m : ℤ) ≤ 2 * (x - a) ∧ 4 * (x - a) ≤ 3 * m ∧ occ η x = 1).sort (· ≤ ·)).reverse

/-- A good block, line 1880: enough particles in the middle range, and a vacancy in every run of
`g` sites. The block is `a, ..., a + m - 1`. -/
def Good {n : ℕ} (m : ℕ) (a : ℤ) (g : ℕ) (η : Fin n → Bool) : Prop :=
  m ≤ 20 * (middle m a η).length ∧
    ∀ y : ℤ, a ≤ y → y + g ≤ a + m → ∃ z : ℤ, y ≤ z ∧ z < y + g ∧ occ η z = 0

/-- The artificial procedure, one move: the walkers still to be moved (the first is the current
one), its position, and the departures so far. It stops for good at `a - 1`. -/
def artStep (a : ℤ) (l : Lists) (s : List ℤ × ℤ × (ℤ → ℕ)) : List ℤ × ℤ × (ℤ → ℕ) :=
  match s.1 with
  | [] => s
  | x :: rest =>
    if a ≤ s.2.1 ∧ s.2.1 ≤ x then
      (x :: rest, s.2.1 + cond (l s.2.1 (s.2.2 s.2.1)) 1 (-1),
        Function.update s.2.2 s.2.1 (s.2.2 s.2.1 + 1))
    else if s.2.1 = x + 1 then (rest, rest.head?.getD (x + 1), s.2.2)
    else s

/-- The state of the artificial procedure after `k` moves. -/
def art (a : ℤ) (l : Lists) (starts : List ℤ) (k : ℕ) : List ℤ × ℤ × (ℤ → ℕ) :=
  (artStep a l)^[k] (starts, starts.head?.getD 0, fun _ => 0)

/-! ### Excursions and their parities -/

/-- `Λ_t(σ)`: `t` walks from `v - 1` all reach `v`, and the departures in `[a, v-1]` have the
parities `σ` (lines 1807-1810). -/
noncomputable def Lam (a v : ℤ) (t : ℕ) (σ : Fin (v - a).toNat → Bool) : ℝ :=
  fair.real {l |
    let r := walks (a - 1) l (List.replicate t (v - 1, v)) fun _ => 0
    (∀ e ∈ r.1, e.1 = v) ∧ ∀ i : Fin (v - a).toNat, decide (Odd (r.2 (a + i.1))) = σ i}

/-- `E(σ)`, lines 1893-1896: departures on `1, ..., v-1` with the parities `σ` on `[a, v-1]` (even
left of `a`) that send nothing to `v` and leave at most one particle per site of the prefix. -/
def EventE {n : ℕ} (a v : ℤ) (η : Fin n → Bool) (l : Lists) (σ : Fin (v - a).toNat → Bool) : Prop :=
  ∃ w : ℤ → ℕ, (∀ y, ¬ (1 ≤ y ∧ y < v) → w y = 0) ∧ (∀ y, 1 ≤ y → y < a → Even (w y)) ∧
    (∀ i : Fin (v - a).toNat, decide (Odd (w (a + i.1))) = σ i) ∧ rights l w (v - 1) = 0 ∧
    ∀ x, 1 ≤ x → x < v → final (v - 1) η l w x ≤ 1

/-- `e(σ)`, line 1900, with `F_a` fixed. -/
noncomputable def eProb {n : ℕ} (a v : ℤ) (η : Fin n → Bool) (L : Lists)
    (σ : Fin (v - a).toNat → Bool) : ℝ :=
  fair.real {r | EventE a v η (splice a L r) σ}

/-- The exception at `v` with `t ≥ 1` excursions, line 1892: the excursions are part of the true
departures, and there are at most `t` true jumps from `v - 1` to `v`. -/
def Exc (n : ℕ) (a v : ℤ) (t : ℕ) (η : Fin n → Bool) (l : Lists) : Prop :=
  let r := walks (a - 1) l (List.replicate t (v - 1, v)) fun _ => 0
  (∀ e ∈ r.1, e.1 = v) ∧ (∀ y, r.2 y ≤ av n η l y) ∧ t ≤ lefts l (av n η l) v ∧
    rights l (av n η l) (v - 1) ≤ t

/-- `p = P(arrival at b | F_a)`, line 1878, `b = a + m - 1`. -/
noncomputable def pb (n m : ℕ) (a : ℤ) (η : Fin n → Bool) (L : Lists) : ℝ :=
  fair.real {r | Arr n η (splice a L r) (a + m - 1)}

end ArwPaired.Av

namespace ArwPaired

open Av

/-! ### The result, in the terms the other parts use -/

/-- The bits of `y` at the indices `a, ..., a + m - 1`; an index outside is read as empty. -/
def part {N : ℕ} (a m : ℕ) (y : Fin N → Bool) : Fin m → Bool :=
  fun j => if h : a + j.1 < N then y ⟨a + j.1, h⟩ else false

/-- `π_N` of an event on the pattern at the indices `a, ..., a + m - 1`. -/
noncomputable def pat (N a m : ℕ) (E : Set (Fin m → Bool)) : ℝ :=
  ((ArwHyper.lineZ N).stat parityBits).real {y | part a m y ∈ E}

/-- The environment on `1, ..., n` conditioned on `G`, l.1970. -/
noncomputable def pileEnv (n : ℕ) : Measure (Env fun _ : Fin n => Bool) :=
  (ArwHyper.lineZ n).lawG parityBits

/-- The input vector with `k` at the site `1` (index `0`) and nothing elsewhere. -/
def src (n : ℕ) (k : ℤ) : Fin n → ℤ := fun i => if i.1 = 0 then k else 0

/-- The probability that one more particle added at `1` to a sample from `π_n` arrives at the site
`x`, l.1871. -/
noncomputable def arrive (n x : ℕ) : ℝ :=
  (pileEnv n).real
    {ω | ∃ i : Fin n, i.1 + 1 = x ∧ 1 ≤ (ArwHyper.lineZ n).zL ω (src n 1) i}

/-- `th:q` with a given exponent, l.1877-1878. -/
def AvalancheAt (γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n R : ℕ, 2 ≤ R → R ≤ n → arrive n R ≤ C * (R : ℝ) ^ (-γ)

/-- `th:q`, l.1877-1878. -/
def ThQ : Prop := ∃ γ : ℝ, 0 < γ ∧ AvalancheAt γ

/-- The same for the avalanche on fresh lists. -/
def ThQFresh : Prop :=
  ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ n R : ℕ, 2 ≤ R → R ≤ n → q n R ≤ C * (R : ℝ) ^ (-γ)

/-- Lines 1871-1876: forward directions are independent of the current state, and the current state
fixes the later bits. -/
def ArriveFresh : Prop := ∀ n x : ℕ, 1 ≤ x → x ≤ n → arrive n x = q n x

/-! ### The avalanche (lines 1871-1876, 1884, 1886, 1899) -/

def AvalancheBasics : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    IsProbabilityMeasure (pile n) ∧
    (∀ η : Fin n → Bool, ∀ᵐ l ∂fair,
      Stab n η l (av n η l) ∧ ∀ u, Stab n η l u → av n η l ≤ u) ∧
    (∀ η : Fin n → Bool, ∀ᵐ l ∂fair, ∀ x : ℤ, 1 ≤ x → x < n → Arr n η l (x + 1) → Arr n η l x) ∧
    (∀ (η : Fin n → Bool) (a : ℤ), 2 ≤ a → a ≤ n → ∀ᵐ L ∂fair, ∀ᵐ r ∂fair, ∀ᵐ r' ∂fair,
      (Arr n η (splice a L r) a ↔ Arr n η (splice a L r') a)) ∧
    ∀ x : ℤ, 1 ≤ x → x ≤ n →
      Integrable (fun p => (av n p.1 p.2 x : ℝ)) ((pile n).prod fair) ∧
      ∫ p, (av n p.1 p.2 x : ℝ) ∂(pile n).prod fair = 2 * ((n : ℝ) + 1 - x) / (n + 1)

/-! ### Walkers one after another (used at lines 1886, 1892, 1901, 1905) -/

def WalkFresh : Prop :=
  (∀ lo x hi : ℤ, lo < x → x < hi →
    (∀ᵐ l ∂fair, (outTimes lo hi l (x, fun _ => 0)).Nonempty) ∧
    fair.real {l | (walk lo hi l (x, fun _ => 0)).1 = hi} = ((x : ℝ) - lo) / ((hi : ℝ) - lo)) ∧
  ∀ (lo : ℤ) (ws : List (ℤ × ℤ)), (∀ w ∈ ws, lo < w.1 ∧ w.1 < w.2) →
    Measure.map (fun l =>
        (fun i : Fin ws.length => (walks lo l ws fun _ => 0).1[i.1]?.getD (0, fun _ => 0),
          unused l (walks lo l ws fun _ => 0).2)) fair
      = (Measure.pi fun i : Fin ws.length =>
          Measure.map (fun l => walk lo ws[i].2 l (ws[i].1, fun _ => 0)) fair).prod fair

/-! ### The artificial procedure, deterministic (lines 1886-1890) -/

/-- At a move from `v` with departures below the true ones: (a) one more true jump from `v - 1`
than artificial ones keeps the order; (b) left of `v` the motion so far is `t` excursions; (c) if no
walker leaves to the left, the procedure makes all the walks. -/
def ArtificialStep : Prop :=
  ∀ (n m : ℕ) (a : ℤ) (η : Fin n → Bool) (l : Lists), 2 ≤ a → a + m ≤ n + 1 →
    (∀ (k : ℕ) (x : ℤ) (rest : List ℤ), let s := art a l (middle m a η) k
      s.1 = x :: rest → a ≤ s.2.1 → s.2.1 ≤ x →
        (∀ u : ℤ → ℕ, (∀ y, 1 ≤ y → y ≤ (n : ℤ) → final n η l u y ≤ 1) → s.2.2 ≤ u →
          rights l s.2.2 (s.2.1 - 1) + 1 ≤ rights l u (s.2.1 - 1) → s.2.2 s.2.1 + 1 ≤ u s.2.1) ∧
        (let t := rights l s.2.2 (s.2.1 - 1)
         let r := walks (a - 1) l (List.replicate t (s.2.1 - 1, s.2.1)) fun _ => 0
         (∀ e ∈ r.1, e.1 = s.2.1) ∧ (∀ y < s.2.1, r.2 y = s.2.2 y) ∧ (∀ y, s.2.1 ≤ y → r.2 y = 0) ∧
           t ≤ lefts l s.2.2 s.2.1)) ∧
    (let ws := (middle m a η).map fun x => (x, x + 1)
     (walks (a - 1) l ws fun _ => 0).1.map Prod.fst = ws.map Prod.snd →
     ∃ K : ℕ, ∀ k, K ≤ k → (art a l (middle m a η) k).1 = [] ∧
       (art a l (middle m a η) k).2.2 = (walks (a - 1) l ws fun _ => 0).2)

/-! ### `le:parity` lines 1811-1815, in the form used here -/

def ParityComparison : Prop :=
  ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (a v : ℤ) (t : ℕ) (σ : Fin (v - a).toNat → Bool), a < v → 1 ≤ t →
    Lam a v t σ ≤ C * ((v : ℝ) - a) ^ K * Lam a v (if Odd t then 1 else 2) σ

/-! ### The exception at `v`, `t` (lines 1890-1896) -/

def ExceptionBound : Prop :=
  ∀ (n m : ℕ) (a v : ℤ) (t : ℕ) (η : Fin n → Bool), 2 ≤ a → a + m ≤ n + 1 → a < v →
    4 * (v - a) ≤ 3 * m → 1 ≤ t → ∀ᵐ L ∂fair,
      fair.real {r | Exc n a v t η (splice a L r)} ≤ ∑ σ, Lam a v t σ * eProb a v η L σ

/-! ### Prepending one or two excursions (lines 1884, 1892, 1897-1903) -/

def BackBound : Prop :=
  ∀ (n m g : ℕ) (a : ℤ) (η : Fin n → Bool), 2 ≤ a → a + m ≤ n + 1 → Good m a g η → 1 ≤ g →
    8 * g < m → ∀ᵐ L ∂fair, ∀ v : ℤ, a ≤ v → 4 * (v - a) ≤ 3 * m →
      fair.real {r | rights (splice a L r) (av n η (splice a L r)) (v - 1) = 0} ≤ 1 - pb n m a η L ∧
      (a < v → ∀ k : ℕ, k = 1 ∨ k = 2 →
        ∑ σ, Lam a v k σ * eProb a v η L σ ≤ 2 ^ (g + 2) * (1 - pb n m a η L))

/-! ### The artificial walkers are long (lines 1905-1909) -/

def ManyLong : Prop :=
  ∃ c c' : ℝ, ∃ m0 : ℕ, 0 < c ∧ 0 < c' ∧ c' < 1 ∧ ∀ (m : ℕ) (a : ℤ) (xs : List ℤ), m0 ≤ m →
    (∀ x ∈ xs, (m : ℤ) ≤ 2 * (x - a) ∧ 4 * (x - a) ≤ 3 * m) → m ≤ 20 * xs.length → xs.length ≤ m →
    c ≤ fair.real {l |
      let r := walks (a - 1) l (xs.map fun x => (x, x + 1)) fun _ => 0
      r.1.map Prod.fst = (xs.map fun x => x + 1) ∧ c' * (m : ℝ) ^ 2 ≤ ∑ y ∈ Finset.Icc a (a + m), (r.2 y : ℝ)}

/-! ### `le:early` (lines 1882-1885) -/

def EarlyLemma : Prop :=
  ∀ C0 : ℝ, 0 < C0 → ∃ c A : ℝ, ∃ m0 : ℕ, 0 < c ∧ 0 < A ∧
    ∀ (n m : ℕ) (a : ℤ) (η : Fin n → Bool), m0 ≤ m → 2 ≤ a → a + m ≤ n + 1 →
      Good m a (gap C0 m) η → ∀ᵐ L ∂fair, 1 - (m : ℝ) ^ (-A) ≤ pb n m a η L →
        ENNReal.ofReal (c * (m : ℝ) ^ 2)
          ≤ ∫⁻ r, ∑ y ∈ Finset.Ico a (a + m), (av n η (splice a L r) y : ℝ≥0∞) ∂fair

/-! ### `le:frequency` (lines 1913-1918 and 1930-1934) -/

/-- `T` consecutive disjoint windows of length `m`, the first at the index `a`, all inside the first
`R` sites. -/
def BlockFrequency : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n m T a R : ℕ, 1 ≤ m → 1 ≤ T → a + T * m ≤ R → R ≤ n →
    ∀ E : Set (Fin m → Bool),
      (∑ j ∈ Finset.range T, pat n (a + j * m) m E) / T
        ≤ C * m * Real.sqrt (pat m 0 m E) + C * Real.log (2 * R) / T

/-! ### Bad blocks are rare (lines 1934-1935) -/

def BadRare : Prop :=
  ∃ C0 C : ℝ, 0 < C0 ∧ 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
    (pile m).real {x | ¬ Good m 1 (gap C0 m) x} ≤ C * (m : ℝ) ^ (-6 : ℝ)

/-! ### The steps that are implications -/

def ExceptionPiece : Prop := AvalancheBasics → WalkFresh → ExceptionBound
def BackPiece : Prop := AvalancheBasics → WalkFresh → BackBound
def ManyPiece : Prop := WalkFresh → ManyLong
def EarlyPiece : Prop :=
  AvalancheBasics → WalkFresh → ArtificialStep → ExceptionBound → BackBound → ManyLong →
    ParityComparison → EarlyLemma
def FrequencyPiece : Prop := BlockProduct → BlockFrequency
def BadPiece : Prop := FairBelow → BlockProduct → FullExp → BadRare
/-- Lines 1926-1956. -/
def EndPiece : Prop := AvalancheBasics → EarlyLemma → BlockFrequency → BadRare → ThQFresh

end ArwPaired
