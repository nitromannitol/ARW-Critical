import LongRange.StageBBridge

/-!
The objects of the release expansion on a finite network: weak holding of a set of sites, the flags
and bits of the held state, `D(S, F, C)`, the release truncated at a fixed depth, and `Z_{jx}`.

Everything is built on `StepOne.stabAt`, `StepOne.val` and `StepOne.zHeld`.

* Weak holding of `S` is stabilization with the thresholds `StepOne.two S`: a site of `S` keeps one
  active particle.
* The flag of `i ∈ S` in a stable state `ζ` is `actives (ζ i) = 1`: the site has received a particle.
  Initial particles count.
* The bit of `x ∉ S` in a stable state `ζ` is `1` if `ζ x = none` (a sleeper), else `0`.
* On the torus the network is `StageB.torusChain d N α p lam`.
-/

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The mean over the initial pattern of the mean of `f` after `W` is stabilized with thresholds
`θ`. -/
def pmean (N : Data V) (r : ℝ) (β : V → ℕ) (θ : V → ℕ) (W : Finset V) (f : Conf V → ℝ) : ℝ :=
  ∑ a : V → Bool, patWeight r a * StepOne.stabAt N θ W f (initConf β a)

/-- The flags of `F` (sites of the held set) and the centred bits of `C` (sites outside it). -/
def obs (r : ℝ) (F C : Finset V) (ζ : Conf V) : ℝ :=
  (∏ i ∈ F, if actives (ζ i) = 1 then (1 : ℝ) else 0) *
    ∏ x ∈ C, ((if ζ x = none then (1 : ℝ) else 0) - r)

/-- `D(S, F, C)`: the mean, with the sites of `S` held weakly, of the product of the flags of `F`
and of the centred bits of `C`. The text takes `F ⊆ S` and `C` disjoint from `S`. -/
def bigD (N : Data V) (r : ℝ) (β : V → ℕ) (S F C : Finset V) : ℝ :=
  pmean N r β (StepOne.two S) Finset.univ (obs r F C)

/-- `Q(E)`, the probability that every site of `E` is reached, written by inclusion-exclusion over
the probabilities that no site of a subset of `E` is reached. -/
def reach (N : Data V) (r : ℝ) (β : V → ℕ) (E : Finset V) : ℝ :=
  ∑ E' ∈ E.powerset,
    (-1 : ℝ) ^ E'.card * pmean N r β (fun _ => 1) (Finset.univ \ E') (noneActive E')

/-- Weights which force the bit one on the held set `H` and remove any delivery to `E`. -/
def wKill (s : ℝ) (H E : Finset V) : V → Bool → ℝ :=
  fun y b => if y ∈ E then 0 else StepOne.wHeld s H y b

/-- The release of the particle held at `j`, truncated at depth `D`: `j` draws a bit, a jump is
kept with probability `p`, the sites of `H` stay held, no delivery goes to `E`; `g` is read on the
stored bits at the end (`true` = a sleeper). -/
def relTrunc (P : V → V → ℝ) (s p : ℝ) (D : ℕ) (H E : Finset V) (j : V) (g : (V → Bool) → ℝ)
    (a : V → Bool) : ℝ :=
  s * g (Function.update a j true) + (1 - s) * (1 - p) * g (Function.update a j false)
    + (1 - s) * p * StepOne.val P s p D (wKill s H E) (fun b _ => g b) (2 ^ D - 1)
        (Function.update a j false) [(j, 1)]

/-- `Z_{jx}` with the sites of `S` held: the mean over the initial pattern of `StepOne.zHeld`. -/
def bigZ (P : V → V → ℝ) (p lam : ℝ) (D : ℕ) (r : ℝ) (β : V → ℕ) (j : V) (S : Finset V)
    (x : V) : ℝ :=
  ∑ a : V → Bool, patWeight r a * StepOne.zHeld P p lam D j S x (initConf β a)

/-- `Z`, the sum over `j` of `Z_{jj}` with no other site held. -/
def bigZsum (P : V → V → ℝ) (p lam : ℝ) (D : ℕ) (r : ℝ) (β : V → ℕ) : ℝ :=
  ∑ j, bigZ P p lam D r β j ∅ j

/-! ## The rows of R1: the mass identity `eq:mass` and `Q(A)` in the objects above

Each row is a `def ... : Prop`. The theorem `releaseModelEnd_of_pieces` gives the end from them. -/

/-- The chain of the release on the torus is a finite network in the sense of the monotonicity
theorems: the step law vanishes at `0`, and a jump is kept with probability `p < 1`.
Line 179. -/
def ChainPiece : Prop :=
  ∀ (d N : ℕ) [NeZero N] (lam α p : ℝ), 0 < lam → 0 ≤ p → p < 1 →
    (∑ x : Torus d N, torusStep α x) = 1 → Admissible (torusChain d N α p lam)

/-- At one site, with nothing held, `D(∅, ∅, {v})` is the mean change of the probability of a
sleeper at `v`. Lines 182 and 213. -/
def SubPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (r : ℝ) (β : V → ℕ) (v : V),
      bigD N r β ∅ ∅ {v} = ∑ a : V → Bool, patWeight r a *
        (StepOne.stabAt N (fun _ => 1) Finset.univ (asleepAt v) (initConf β a) - r)

/-- `reach` is `Q(E)`, the probability on the stacks that every site of `E` is reached.
Line 179. -/
def ReachPiece : Prop :=
  BridgeEnd → ∀ (d N : ℕ) [NeZero N] (lam α r p : ℝ), 0 < lam → 0 ≤ r → r ≤ 1 → 0 ≤ p →
    p < 1 → (∑ x : Torus d N, torusStep α x) = 1 →
    ∀ (β : Torus d N → ℕ) (E : Finset (Torus d N)),
      reach (torusChain d N α p lam) r β E = reachProb d N lam α r p β E

/-- The end of R1: `eq:mass`, `U = ∑ v, D(∅, ∅, {v})`, and `reach = Q`. -/
def ReleaseModelEnd : Prop :=
  BridgeEnd → ∀ (d N : ℕ) [NeZero N] (lam α r p : ℝ), 0 < lam → 0 ≤ r → r ≤ 1 → 0 ≤ p →
    p < 1 → (∑ x : Torus d N, torusStep α x) = 1 →
    ∀ β : Torus d N → ℕ,
      excess d N lam α r p β = ∑ v, bigD (torusChain d N α p lam) r β ∅ ∅ {v} ∧
      ∀ E : Finset (Torus d N),
        reach (torusChain d N α p lam) r β E = reachProb d N lam α r p β E

theorem releaseModelEnd_of_pieces (hC : ChainPiece) (hS : SubPiece) (hR : ReachPiece) :
    ReleaseModelEnd := by
  intro hB d N _ lam α r p hlam hr0 hr1 hp0 hp1 hsum β
  refine ⟨?_, fun E => hR hB d N lam α r p hlam hr0 hr1 hp0 hp1 hsum β E⟩
  rw [((hB d N lam α r p hlam hr0 hr1 hp0 hp1 hsum) β).2]
  exact Finset.sum_congr rfl fun v _ =>
    (hS _ _ (hC d N lam α p hlam hp0 hp1 hsum) r β v).symm

end

end Release
end StageB
end ArwLongrange
