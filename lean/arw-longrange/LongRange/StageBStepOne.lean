/-
Long-range activated random walk, Step 1 of the proposition on the exploration: the pieces R2a to R2k.

STATEMENTS ONLY: definitions and `def ... : Prop`. Nothing here is proved.
-/
import ArwMonotonicity.Abelian

open Filter ArwMonotonicity
open scoped Topology

namespace ArwLongrange.StepOne

universe u

section Defs

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## R2a. The release, one delivery at a time -/

/-- `a` are the stored bits (`true` = a sleeper), `q` the pending jumps, each with the site it
leaves and the depth of its delivery. The first pending jump of depth at most `D` is delivered;
`w` is a weight of the new bit and `g` the value when nothing is left to deliver. -/
noncomputable def val (P : V → V → ℝ) (s p : ℝ) (D : ℕ) (w : V → Bool → ℝ)
    (g : (V → Bool) → List (V × ℕ) → ℝ) : ℕ → (V → Bool) → List (V × ℕ) → ℝ
  | 0, a, q => g a q
  | n + 1, a, q =>
    match q.find? (fun e => decide (e.2 ≤ D)) with
    | none => g a q
    | some (x, m) => ∑ y, ∑ b : Bool, ∑ i ∈ Finset.range 3,
        P x y * (if b then s else 1 - s) * w y b *
        (((1 + (a y).toNat - b.toNat).choose i : ℕ) : ℝ) * p ^ i *
          (1 - p) ^ (1 + (a y).toNat - b.toNat - i) *
        val P s p D w g n (Function.update a y b)
          (q.eraseP (fun e => decide (e.2 ≤ D)) ++ List.replicate i (y, m + 1))

def fuel (D : ℕ) (q : List (V × ℕ)) : ℕ := (q.map fun e => 2 ^ (D + 1 - e.2) - 1).sum

def wAll : V → Bool → ℝ := fun _ _ => 1

def wOne (j : V) : V → Bool → ℝ := fun y b => if y = j then (if b then 1 else 0) else 1

def wZero (j : V) : V → Bool → ℝ := fun y b => if y = j then (if b then 0 else 1) else 1

/-- The end value on the event that the bit at `j` is one. -/
def end1 (j : V) (g : (V → Bool) → List (V × ℕ) → ℝ) : (V → Bool) → List (V × ℕ) → ℝ :=
  fun a q => if a j then g a q else 0

/-- The end value on the event that the bit at `j` is zero. -/
def end0 (j : V) (g : (V → Bool) → List (V × ℕ) → ℝ) : (V → Bool) → List (V × ℕ) → ℝ :=
  fun a q => if a j then 0 else g a q

/-- `κ = max 1 (s / u)`. -/
noncomputable def kappa (s : ℝ) : ℝ := max 1 (s / (1 - s))

/-- `μ = min s u`. -/
noncomputable def muOf (s : ℝ) : ℝ := min s (1 - s)

/-- The constant of one term: `s κ^N (p μ)^{-D}` with `N = 2^D - 1`. -/
noncomputable def cOne (s p : ℝ) (D : ℕ) : ℝ :=
  s * kappa s ^ (2 ^ D - 1) * (p * muOf s)⁻¹ ^ D

/-- What the inequality (a) uses of the step law, the parameters and the end value. -/
structure Hyp (P : V → V → ℝ) (s p : ℝ) (j : V) (g : (V → Bool) → List (V × ℕ) → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ P x y
  sum_one : ∀ x, ∑ y, P x y = 1
  s_pos : 0 < s
  s_lt : s < 1
  p_pos : 0 < p
  p_le : p ≤ 1
  g_nonneg : ∀ a q, 0 ≤ g a q
  g_bit : ∀ a b q, g (Function.update a j b) q = g a q
  g_more : ∀ a q₁ e q₂, g a (q₁ ++ q₂) ≤ g a (q₁ ++ e :: q₂)

/-! ## R2e. Stabilization with a threshold -/

/-- No site of `W` has `θ` or more active particles. -/
def StableAt (θ : V → ℕ) (W : Finset V) (η : Conf V) : Prop := ∀ i ∈ W, actives (η i) < θ i

instance (θ : V → ℕ) (W : Finset V) (η : Conf V) : Decidable (StableAt θ W η) := by
  unfold StableAt; infer_instance

def HarmonicAt (N : Data V) (θ : V → ℕ) (W : Finset V) (H : Conf V → ℝ) : Prop :=
  ∀ η, ∀ i ∈ W, θ i ≤ actives (η i) → topple N i H η = H η

noncomputable def ostepAt (N : Data V) (θ : V → ℕ) (W : Finset V) (f : Conf V → ℝ)
    (η : Conf V) : ℝ :=
  open Classical in
  if h : ∃ i, i ∈ W ∧ θ i ≤ actives (η i) then topple N h.choose f η else f η

noncomputable def onStableAt (θ : V → ℕ) (W : Finset V) (f : Conf V → ℝ) (η : Conf V) : ℝ :=
  if StableAt θ W η then f η else 0

/-- Mean of `f` over the final state when the sites of `W` are toppled down to below `θ`. -/
noncomputable def stabAt (N : Data V) (θ : V → ℕ) (W : Finset V) (f : Conf V → ℝ)
    (η : Conf V) : ℝ :=
  limUnder atTop fun n => (ostepAt N θ W)^[n] (onStableAt θ W f) η

/-- Threshold two on `S`, one elsewhere. -/
def two (S : Finset V) : V → ℕ := fun i => if i ∈ S then 2 else 1

/-! ## The chain, the visits and the pending jumps -/

/-- A jump goes by `P` and is kept with probability `p`; else the particle goes to the sink. -/
def chain (P : V → V → ℝ) (p lam : ℝ) : Data V :=
  ⟨Matrix.of fun x y => p * P x y, fun _ => lam⟩

/-- The probability that `x` is ever reached, with `x` held and threshold `θ` elsewhere. -/
noncomputable def visAt (N : Data V) (θ : V → ℕ) (x : V) (η : Conf V) : ℝ :=
  stabAt N θ (Finset.univ.erase x) (fun ζ => if 0 < actives (ζ x) then 1 else 0) η

/-- The mean of `H` after the pending jumps have landed. -/
noncomputable def landing (P : V → V → ℝ) (H : Conf V → ℝ) : List (V × ℕ) → Conf V → ℝ
  | [], η => H η
  | e :: q, η => ∑ y, P e.1 y * landing P H q (addParticle η y)

/-- The probability that the pending jumps `q` over the bits `a` reach `x`. -/
noncomputable def gAt (N : Data V) (θ : V → ℕ) (P : V → V → ℝ) (x : V) :
    (V → Bool) → List (V × ℕ) → ℝ :=
  fun a q => landing P (visAt N θ x) q (ofPattern a)

/-- The probability that `j` ends asleep. -/
noncomputable def asleep (N : Data V) (j : V) : Conf V → ℝ :=
  stabAt N (fun _ => 1) Finset.univ (fun ζ => if (ζ j).isNone then 1 else 0)

/-- Hold one particle at `j`, stabilize; then, if the particle is there, ask whether `j` ends
asleep. -/
noncomputable def heldAsleep (N : Data V) (j : V) : Conf V → ℝ :=
  stabAt N (two {j}) Finset.univ (fun ζ => if actives (ζ j) = 1 then asleep N j ζ else 0)

/-- Weights which force the bit one, at weight one, on `S`. -/
noncomputable def wHeld (s : ℝ) (S : Finset V) : V → Bool → ℝ :=
  fun y b => if y ∈ S then (if b then s⁻¹ else 0) else 1

/-- The bits read off a state with held particles on `S`. -/
def bitsHeld (S : Finset V) (ζ : Conf V) : V → Bool :=
  fun i => (ζ i).isNone || (decide (i ∈ S) && decide (actives (ζ i) = 1))

/-- The quantity `Z_jx` with the sites of `S` held. -/
noncomputable def zHeld (P : V → V → ℝ) (p lam : ℝ) (D : ℕ) (j : V) (S : Finset V) (x : V)
    (η : Conf V) : ℝ :=
  let s := lam / (1 + lam)
  let N := chain P p lam
  stabAt N (two (insert j S)) Finset.univ
    (fun ζ => if actives (ζ j) = 1 then
      (1 - s) * p * val P s p D (wHeld s S) (gAt N (two S) P x) (2 ^ D - 1)
        (Function.update (bitsHeld S ζ) j false) [(j, 1)]
      else 0) η

end Defs

/-! ## R2a: fuel, monotonicity, end values -/

def ValStable : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (s p : ℝ) (D : ℕ)
    (w : V → Bool → ℝ) (g : (V → Bool) → List (V × ℕ) → ℝ) (n : ℕ) (a : V → Bool)
    (q : List (V × ℕ)), fuel D q ≤ n →
    val P s p D w g n a q = val P s p D w g (fuel D q) a q

def ValMono : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (s p : ℝ) (D : ℕ),
    (∀ x y, 0 ≤ P x y) → 0 ≤ s → s ≤ 1 → 0 ≤ p → p ≤ 1 →
    ∀ (w w' : V → Bool → ℝ) (g g' : (V → Bool) → List (V × ℕ) → ℝ),
    (∀ y b, 0 ≤ w y b ∧ w y b ≤ w' y b) → (∀ a q, 0 ≤ g a q ∧ g a q ≤ g' a q) →
    ∀ (n : ℕ) (a : V → Bool) (q : List (V × ℕ)),
    0 ≤ val P s p D w g n a q ∧ val P s p D w g n a q ≤ val P s p D w' g' n a q

def ValZeroEnd : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (s p : ℝ) (D : ℕ) (j : V)
    (g : (V → Bool) → List (V × ℕ) → ℝ) (n : ℕ) (a : V → Bool) (q : List (V × ℕ)),
    a j = false → val P s p D (wZero j) g n a q = val P s p D (wZero j) (end0 j g) n a q

/-! ## R2b, R2c, R2d: the inequality (a) -/

def ValFlip : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (s p : ℝ) (D : ℕ) (j : V)
    (g : (V → Bool) → List (V × ℕ) → ℝ), Hyp P s p j g →
    ∀ (n : ℕ) (a : V → Bool) (q : List (V × ℕ)),
    val P s p D (wOne j) g n (Function.update a j true) q ≤
      kappa s ^ n * val P s p D (wZero j) g n (Function.update a j false) q

def ValMore : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (s p : ℝ) (D : ℕ) (j : V)
    (g : (V → Bool) → List (V × ℕ) → ℝ), Hyp P s p j g →
    ∀ (a : V → Bool), a j = false → ∀ (q₁ q₂ : List (V × ℕ)) (x : V) (m : ℕ), m ≤ D + 1 →
    ∀ (n : ℕ), fuel D (q₁ ++ (x, m) :: q₂) ≤ n →
    (p * muOf s) ^ (D + 1 - m) * val P s p D (wZero j) g n a (q₁ ++ q₂) ≤
      val P s p D (wZero j) g n a (q₁ ++ (x, m) :: q₂)

def ValEnds : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (s p δ : ℝ) (D : ℕ) (j : V)
    (g : (V → Bool) → List (V × ℕ) → ℝ), Hyp P s p j g → (∀ x y, P x y ≤ δ) →
    ∀ (n : ℕ), n ≤ 2 ^ D - 1 → ∀ (a : V → Bool) (q : List (V × ℕ)), fuel D q ≤ n →
    (∀ e ∈ q, 1 ≤ e.2) →
    (a j = false → val P s p D wAll (end1 j g) n a q ≤
      n * cOne s p D * δ * val P s p D wAll (end0 j g) n a q) ∧
    (a j = true → val P s p D wAll (end1 j g) n a q ≤
      val P s p D (wOne j) g n a q + n * cOne s p D * δ * val P s p D wAll (end0 j g) n a q)

def Reroute : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (s p δ : ℝ) (D : ℕ) (j : V)
    (g : (V → Bool) → List (V × ℕ) → ℝ), Hyp P s p j g → (∀ x y, P x y ≤ δ) →
    ∀ (a : V → Bool), a j = false →
    val P s p D wAll (end1 j g) (2 ^ D - 1) a [(j, 1)] ≤
      ((2 ^ D - 1 : ℕ) : ℝ) * cOne s p D * δ *
        val P s p D wAll (end0 j g) (2 ^ D - 1) a [(j, 1)]

/-! ## R2e: stabilization with a threshold -/

def StabSpecAt : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (θ : V → ℕ), (∀ i, 1 ≤ θ i) → ∀ (W : Finset V) (f : Conf V → ℝ),
    HarmonicAt N θ W (stabAt N θ W f) ∧ ∀ η, StableAt θ W η → stabAt N θ W f η = f η

def StabUniqueAt : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (θ : V → ℕ), (∀ i, 1 ≤ θ i) → ∀ (W : Finset V) (H f : Conf V → ℝ),
    HarmonicAt N θ W H → (∀ η, StableAt θ W η → H η = f η) → H = stabAt N θ W f

def StabMassAt : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (θ : V → ℕ), (∀ i, 1 ≤ θ i) → ∀ (W : Finset V) (η : Conf V),
    stabAt N θ W (fun _ => 1) η = 1

def StabMonoAt : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (θ : V → ℕ), (∀ i, 1 ≤ θ i) → ∀ (W : Finset V) (f f' : Conf V → ℝ), (∀ ζ, f ζ ≤ f' ζ) →
    ∀ η, stabAt N θ W f η ≤ stabAt N θ W f' η

def StabAddAt : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (θ : V → ℕ), (∀ i, 1 ≤ θ i) → ∀ (W : Finset V) (i : V) (f : Conf V → ℝ) (η : Conf V),
    stabAt N θ W f (addParticle η i) =
      stabAt N θ W (fun ζ => stabAt N θ W f (addParticle ζ i)) η

def StabNest : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (W W' : Finset V) (θ θ' : V → ℕ), W' ⊆ W → (∀ i, 1 ≤ θ i) → (∀ i, θ i ≤ θ' i) →
    ∀ (f : Conf V → ℝ), stabAt N θ W f = stabAt N θ' W' (stabAt N θ W f)

/-! ## R2f: the end value of the visits -/

def VisHyp : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p lam : ℝ) (j : V),
    (∀ x y, 0 ≤ P x y) → (∀ x, ∑ y, P x y = 1) → 0 < p → p < 1 → 0 < lam →
    Admissible (chain P p lam) →
    Hyp P (lam / (1 + lam)) p j (gAt (chain P p lam) (fun _ => 1) P j)

/-! ## R2g: one delivery leaves a harmonic mean unchanged -/

def Link : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p lam : ℝ),
    (∀ x y, 0 ≤ P x y) → (∀ x, ∑ y, P x y = 1) → 0 < p → p < 1 → 0 < lam →
    Admissible (chain P p lam) →
    ∀ (H : Conf V → ℝ), HarmonicAt (chain P p lam) (fun _ => 1) Finset.univ H →
    ∀ (a : V → Bool) (q₁ q₂ : List (V × ℕ)) (x : V) (m : ℕ),
    landing P H (q₁ ++ (x, m) :: q₂) (ofPattern a) =
      ∑ y, ∑ b : Bool, ∑ i ∈ Finset.range 3,
        P x y * (if b then lam / (1 + lam) else 1 - lam / (1 + lam)) *
        (((1 + (a y).toNat - b.toNat).choose i : ℕ) : ℝ) * p ^ i *
          (1 - p) ^ (1 + (a y).toNat - b.toNat - i) *
        landing P H (q₁ ++ q₂ ++ List.replicate i (y, m + 1))
          (ofPattern (Function.update a y b))

/-! ## R2h: (b) -/

def Half : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p lam : ℝ) (j : V),
    (∀ x y, 0 ≤ P x y) → (∀ x, ∑ y, P x y = 1) → 0 < p → p < 1 → 0 < lam →
    Admissible (chain P p lam) →
    ∀ (a : V → Bool) (q : List (V × ℕ)),
    let g := gAt (chain P p lam) (fun _ => 1) P j
    let h := landing P (heldAsleep (chain P p lam) j) q (ofPattern a)
    lam / (1 + lam) * g a q ≤ h ∧ h ≤ g a q

def HalfReroute : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p lam δ : ℝ) (D : ℕ) (j : V),
    (∀ x y, 0 ≤ P x y) → (∀ x, ∑ y, P x y = 1) → 0 < p → p < 1 → 0 < lam →
    Admissible (chain P p lam) → (∀ x y, P x y ≤ δ) →
    ∀ (a : V → Bool), a j = false →
    let s := lam / (1 + lam)
    let g := gAt (chain P p lam) (fun _ => 1) P j
    (s - ((2 ^ D - 1 : ℕ) : ℝ) * cOne s p D * δ) * val P s p D wAll g (2 ^ D - 1) a [(j, 1)] ≤
      val P s p D wAll
        (fun a q => landing P (heldAsleep (chain P p lam) j) q (ofPattern a) - end1 j g a q)
        (2 ^ D - 1) a [(j, 1)]

/-! ## R2i: (d) -/

def Nearby : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p lam : ℝ) (j : V),
    (∀ x y, 0 ≤ P x y) → (∀ x, ∑ y, P x y = 1) → (∀ x y, P x y = P y x) →
    0 < p → p < 1 → 0 < lam → Admissible (chain P p lam) →
    ∀ (η : Conf V),
    ∑ x ∈ Finset.univ.erase j, P j x * visAt (chain P p lam) (fun _ => 1) x η ≤
      (1 + 1 / ((1 - lam / (1 + lam)) * p)) * visAt (chain P p lam) (fun _ => 1) j η

/-! ## R2j: (c) -/

def HeldLe : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p lam : ℝ) (D : ℕ) (j : V),
    (∀ x y, 0 ≤ P x y) → (∀ x, ∑ y, P x y = 1) → 0 < p → p < 1 → 0 < lam →
    Admissible (chain P p lam) →
    ∀ (S : Finset V), j ∉ S → ∀ (x : V) (η : Conf V),
    zHeld P p lam D j S x η ≤
      (lam / (1 + lam))⁻¹ ^ (S.card + (2 ^ D - 1)) * zHeld P p lam D j ∅ x η

/-! ## R2k: (e) -/

def LateLe : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p lam : ℝ) (D : ℕ) (j : V),
    (∀ x y, 0 ≤ P x y) → (∀ x, ∑ y, P x y = 1) → 0 < p → p ≤ 1 / 8 → 0 < lam →
    Admissible (chain P p lam) →
    ∀ (n : ℕ) (a : V → Bool) (q : List (V × ℕ)), fuel D q ≤ n → (∀ e ∈ q, 1 ≤ e.2) →
    val P (lam / (1 + lam)) p D wAll (gAt (chain P p lam) (fun _ => 1) P j) n a q ≤
      (q.map fun e => ∑' k : ℕ,
        if max 1 (D + 2 - e.2) ≤ k then (2 * p) ^ (k - 1) * (Matrix.of P ^ k) e.1 j
        else 0).sum

end ArwLongrange.StepOne
