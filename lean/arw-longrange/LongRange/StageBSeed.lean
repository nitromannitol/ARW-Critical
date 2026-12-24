/-
Single seed at the critical density of the branching process: the coupling of the walk with the
tree, the equation for the Laplace transforms, survival by boxes and long jumps, and the tails.
Definitions and statements only.

Line numbers are those of the text. `r_h` is `rCrit d lam α h`.
-/
import LongRange.StageBTreeEnds

open MeasureTheory ArwMonotonicity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

variable {d : ℕ}

/-! ## The exploration with omitted steps -/

/-- `explore`, in which a child is kept only if its step is in `K`. With `K = univ` it is
`explore`. -/
noncomputable def exploreKeep (K : Set (Site d)) (h : ℕ) (ω : List (Fin 2) → Mark d) :
    Exploration d → Exploration d
  | (done, []) => (done, [])
  | (done, (w, x) :: rest) =>
    open Classical in
    let old : Bool :=
      match done.find? fun v => decide (v.pos = x ∧ w.take (w.length - h) <+: v.addr) with
      | some v => v.bit
      | none => (ω w).1
    let new : Bool := (ω w).2.1
    let children := ((List.range (1 + old.toNat - new.toNat)).map fun i =>
      (w ++ [Fin.ofNat 2 i], x + (ω (w ++ [Fin.ofNat 2 i])).2.2)).filter
        fun c => decide ((ω c.1).2.2 ∈ K)
    (⟨w, x, new⟩ :: done, rest ++ children)

/-- The exploration after `n` steps from the root at `0`. With a lookback `h ≥ n` every earlier
visit is read: this is the particle system processed one arrival at a time (line 93). -/
noncomputable def after (K : Set (Site d)) (h n : ℕ) (ω : List (Fin 2) → Mark d) : Exploration d :=
  (exploreKeep K h ω)^[n] ([], [([], 0)])

/-- The marks with the old bit `0` at the root (the seed). -/
def rootZero (ω : List (Fin 2) → Mark d) : List (Fin 2) → Mark d :=
  Function.update ω [] (false, (ω []).2)

/-- The number of vertices, processed or pending, after `n` steps. -/
noncomputable def sizeAfter (K : Set (Site d)) (h n : ℕ) (ω : List (Fin 2) → Mark d) : ℕ :=
  (after K h n ω).1.length + (after K h n ω).2.length

/-- The number of distinct sites of the vertices after `n` steps. -/
noncomputable def sitesAfter (K : Set (Site d)) (h n : ℕ) (ω : List (Fin 2) → Mark d) : ℕ :=
  ((after K h n ω).1.map Visit.pos ++ (after K h n ω).2.map Prod.snd).toFinset.card

/-- The number of jumps of the tree: the vertices other than the root. -/
noncomputable def treeJ (K : Set (Site d)) (h : ℕ) (ω : List (Fin 2) → Mark d) : ℕ∞ :=
  ⨆ n : ℕ, ((sizeAfter K h n ω - 1 : ℕ) : ℕ∞)

/-- `e ^ (-z x)`, and `0` at `x = ∞`. -/
noncomputable def lapl (z : ℝ) (x : ℝ≥0∞) : ℝ := if x = ⊤ then 0 else Real.exp (-(z * x.toReal))

/-- The step law conditioned on `K`. -/
noncomputable def condStep (α : ℝ) (K : Set (Site d)) (x : Site d) : ℝ :=
  open Classical in if x ∈ K then stepP α x / (stepLaw d α).real K else 0

/-! ## S1: coupling -/

/-- **S1. Through `L` processed vertices the tree with lookback `h` is the particle system**, outside
probability `ε ^ (2 k + 1)`, also with omitted steps of retention at least `1 / 2`.

Text: lines 142-144. -/
def CouplePiece : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 2 ≤ k → 10 * (seedB d k + k + 1) < h →
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ∀ K : Set (Site d), 1 / 2 ≤ (stepLaw d α).real K →
        (markLaw d lam α r).real
            {ω | after K h (seedL d k α) ω ≠ after K (seedL d k α) (seedL d k α) ω}
          ≤ eps d α ^ (2 * k + 1) ∧
        (markLaw d lam α r).real
            {ω | after K h (seedL d k α) (rootZero ω)
              ≠ after K (seedL d k α) (seedL d k α) (rootZero ω)}
          ≤ eps d α ^ (2 * k + 1)

/-- **S1. The joint law of `J` and `R` of the particle system is that of the exploration which reads
every earlier visit.**

Text: line 93 (gap representation and order independence). -/
def ActualPiece : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4),
    ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ n n' : ℕ,
      (law d lam α r).real {η | (n : ℕ∞) ≤ J η ∧ (n' : ℕ∞) ≤ R η}
        = (markLaw d lam α r).real {ω |
            (∃ m, n + 1 ≤ sizeAfter Set.univ m m (rootZero ω)) ∧
            ∃ m, n' ≤ sitesAfter Set.univ m m (rootZero ω)}

/-! ## S2: the equation for the Laplace transforms -/

section State

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ}

/-- The right side of `eq:q`. -/
noncomputable def stepZ (P : G → ℝ) (s r p z : ℝ) (q : TState G h → ℝ) : TState G h → ℝ :=
  fun t => 1 - Real.exp (-(z * frontier t))
    + Real.exp (-(z * frontier t)) * (meanOp P s r p q t - pairOp P s r p q q t)

/-- `q_z` of line 146: for `z > 0` the limit of the iteration from `0`, for `z = 0` the survival
probability, the limit of the iteration from `1`. -/
noncomputable def qz (P : G → ℝ) (s r p z : ℝ) (t : TState G h) : ℝ :=
  if z = 0 then ⨅ n : ℕ, (stepZ P s r p 0)^[n] (fun _ => (1 : ℝ)) t
  else ⨆ n : ℕ, (stepZ P s r p z)^[n] (fun _ => (0 : ℝ)) t

end State

/-- **S2. `q_z` takes values in `[0, 1]`, solves `eq:q`, and tends to `q_0` as `z → 0`.**

Text: line 146. -/
def EquationPiece : Prop :=
  OrderPiece →
  ∀ h : ℕ, 1 ≤ h → ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ),
    IsStepLaw P δ → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Set.Icc (0 : ℝ) 1,
      ∀ t : TState G h,
        (∀ z : ℝ, 0 ≤ z → 0 ≤ qz P s r p z t ∧ qz P s r p z t ≤ 1 ∧
          qz P s r p z t = stepZ P s r p z (qz P s r p z) t ∧
          qz P s r p 0 t ≤ qz P s r p z t) ∧
        Tendsto (fun z => qz P s r p z t) (𝓝[>] 0) (𝓝 (qz P s r p 0 t))

/-- **S2. The seed and the tree: `ν₀ q_0` is the survival probability, and `ν₀ q_z` is
`E (1 - e^(-z J))` up to `C z`**, for the tree with omitted steps.

Text: lines 146 and 159 (the first `h` levels). -/
def LinkPiece : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 1 ≤ h → ∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ K : Set (Site d),
      1 / 2 ≤ (stepLaw d α).real K →
        nuZero (h := h) (condStep α K) (sOf lam) r ((stepLaw d α).real K)
            (qz (condStep α K) (sOf lam) r ((stepLaw d α).real K) 0)
          = (markLaw d lam α r).real {ω | ∀ n, (after K h n (rootZero ω)).2 ≠ []} ∧
        ∀ z ∈ Set.Ioc (0 : ℝ) 1,
          |nuZero (h := h) (condStep α K) (sOf lam) r ((stepLaw d α).real K)
              (qz (condStep α K) (sOf lam) r ((stepLaw d α).real K) z)
            - ∫ ω, (1 - lapl z (treeJ K h (rootZero ω))) ∂markLaw d lam α r| ≤ C * z

/-- **S2. `‖q_z‖ → 0` as `r → s`, `p → 1`, `z → 0` and the masses of the step law tend to `0`.**

Text: line 150. The `W ≤ 2 ^ h` pending visits are coupled with critical binary branching. -/
def SmallQPiece : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∀ η : ℝ, 0 < η →
    ∃ δ₀ ρ z₀ : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ 0 < z₀ ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r p : ℝ, |r - sOf lam| ≤ ρ → p ∈ Set.Icc (1 - ρ) 1 → ∀ z ∈ Set.Icc (0 : ℝ) z₀,
        ∀ t : TState G h, qz P (sOf lam) r p z t ≤ η

/-- **S2. The projection of `eq:q` against `ℓ_*`: with `v = ℓ_* q_z`,
`q_z = v V_* + O(z + v ^ 2)` and `s u v ^ 2 = z + (γ - 1) v + o(z + v ^ 2)`.**

Text: lines 150-153. -/
def ProjectPiece : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∀ C₀ η : ℝ, 0 < C₀ → 0 < η →
    ∃ δ₀ ρ z₀ C : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ 0 < z₀ ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r p : ℝ, |r - sOf lam| ≤ ρ → p ∈ Set.Icc (1 - ρ) 1 →
        ∀ (γ : ℝ) (V l : TState G h → ℝ), IsSpec lam P r p C₀ δ γ V l →
          ∀ z ∈ Set.Icc (0 : ℝ) z₀,
            0 ≤ rowSum l (qz P (sOf lam) r p z) ∧
            (∀ t : TState G h, |qz P (sOf lam) r p z t - rowSum l (qz P (sOf lam) r p z) * V t|
              ≤ C * (z + rowSum l (qz P (sOf lam) r p z) ^ 2)) ∧
            (∀ t : TState G h, qz P (sOf lam) r p z t ≤ C * (rowSum l (qz P (sOf lam) r p z) + z)) ∧
            |sOf lam * uOf lam * rowSum l (qz P (sOf lam) r p z) ^ 2 - z
                - (γ - 1) * rowSum l (qz P (sOf lam) r p z)|
              ≤ η * (z + rowSum l (qz P (sOf lam) r p z) ^ 2)

/-- **S2. `eq:seed`: when `γ - 1 > 0` is small, `ν₀ q_0 ~ (γ - 1) / s`.**

Text: lines 154-157. The monotone map puts a small multiple of `(γ - 1) V_*` below `q_0`. -/
def SeedPiece : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∀ C₀ η : ℝ, 0 < C₀ → 0 < η →
    ∃ δ₀ ρ g₀ : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ 0 < g₀ ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r p : ℝ, |r - sOf lam| ≤ ρ → p ∈ Set.Icc (1 - ρ) 1 →
        ∀ (γ : ℝ) (V l : TState G h → ℝ), IsSpec lam P r p C₀ δ γ V l → 0 < γ - 1 → γ - 1 ≤ g₀ →
          |nuZero (h := h) P (sOf lam) r p (qz P (sOf lam) r p 0) - (γ - 1) / sOf lam|
            ≤ η * (γ - 1)

/-! ## S3: the local box trial -/

/-- `M`, the odd side of a box, near `ε ^ (-b₀ / α)` with `b₀ = 4 k + 10`. -/
noncomputable def boxSide (d k : ℕ) (α : ℝ) : ℕ :=
  2 * ⌊eps d α ^ (-(((4 * k + 10 : ℕ) : ℝ) / α)) / 2⌋₊ + 1

/-- The steps of length at most `M / (100 L)`. -/
noncomputable def shortSteps (d k : ℕ) (α : ℝ) : Set (Site d) :=
  {y | euclNorm y ≤ (boxSide d k α : ℝ) / (100 * (seedL d k α : ℝ))}

/-- The local trial succeeds: with the long steps omitted, `L` vertices are processed. Every earlier
visit is read. -/
def localSuccess (d k : ℕ) (α : ℝ) : Set (List (Fin 2) → Mark d) :=
  {ω | seedL d k α
    ≤ (after (shortSteps d k α) (seedL d k α) (seedL d k α) (rootZero ω)).1.length}

/-- **S3. The local trial succeeds with probability at least `(1 - o(1)) δ / s`** at `r = r_h + δ`.

Text: line 163. -/
def LocalPiece : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 2 ≤ k → 10 * (seedB d k + k + 1) < h →
    ∀ η : ℝ, 0 < η → ∃ α₀ δ₁ : ℝ, 0 < α₀ ∧ 0 < δ₁ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      ∀ δ ∈ Set.Icc (eps d α ^ k) δ₁,
        (1 - η) * δ / sOf lam
          ≤ (markLaw d lam α (rCrit d lam α h + δ)).real (localSuccess d k α)

/-! ## S4: long-jump component, open boxes, coarse comparison

A step is short and kept, or of the long-jump component, which has mass `w` and whose destination is
not read, or dropped. -/

/-- The marks at one address: old bit, new bit, kind of the step (`0` short, `1` long-jump
component, `2` dropped), and the step, `0` unless short. -/
abbrev BoxMark (d : ℕ) := Bool × Bool × Fin 3 × Site d

/-- The kind and the step of one jump. -/
noncomputable def kindLaw (d : ℕ) (α : ℝ) (K : Set (Site d)) (w : ℝ) : Measure (Fin 3 × Site d) :=
  open Classical in
  (Measure.sum fun y : Site d =>
      ENNReal.ofReal (if y ∈ K then stepP α y else 0) • Measure.dirac (0, y))
    + ENNReal.ofReal w • Measure.dirac (1, 0)
    + ENNReal.ofReal (1 - (stepLaw d α).real K - w) • Measure.dirac (2, 0)

/-- The law of the marks of one box. -/
noncomputable def boxLaw (d : ℕ) (lam α r : ℝ) (K : Set (Site d)) (w : ℝ) :
    Measure (List (Fin 2) → BoxMark d) :=
  Measure.infinitePi fun _ => (coin r).prod ((coin (sOf lam)).prod (kindLaw d α K w))

/-- One processed vertex, keeping short steps and counting the jumps of the long-jump component.
Every earlier visit is read. -/
def boxStep (ω : List (Fin 2) → BoxMark d) : Exploration d × ℕ → Exploration d × ℕ
  | ((done, []), c) => ((done, []), c)
  | ((done, (w, x) :: rest), c) =>
    let old : Bool :=
      match done.find? fun v => decide (v.pos = x) with
      | some v => v.bit
      | none => if w = [] then false else (ω w).1
    let new : Bool := (ω w).2.1
    let children := (List.range (1 + old.toNat - new.toNat)).map fun i => w ++ [Fin.ofNat 2 i]
    ((⟨w, x, new⟩ :: done,
        rest ++ (children.filter fun a => decide ((ω a).2.2.1 = 0)).map
          fun a => (a, x + (ω a).2.2.2)),
      c + (children.filter fun a => decide ((ω a).2.2.1 = 1)).length)

/-- The box is open: `L` vertices are processed and at least `m_*` jumps of the long-jump component
are emitted. -/
def boxOpen (d k : ℕ) (α : ℝ) : Set (List (Fin 2) → BoxMark d) :=
  {ω | seedL d k α ≤ ((boxStep ω)^[seedL d k α] (([], [([], 0)]), 0)).1.1.length ∧
    seedEmit d k α ≤ ((boxStep ω)^[seedL d k α] (([], [([], 0)]), 0)).2}

/-- The probability `a_*` that a box is open, the long-jump component having mass `c M ^ (-α)`. -/
noncomputable def openProb (d k : ℕ) (lam α r c : ℝ) : ℝ :=
  (boxLaw d lam α r (shortSteps d k α) (c * (boxSide d k α : ℝ) ^ (-α))).real (boxOpen d k α)

/-- **S4. A box is open with probability at least `(1 - o(1)) δ / s`.**

Text: line 165. The binomial number of long jumps among the first `L - 1` emitted ones is below
`m_*` with probability `o(δ)`. -/
def OpenBound : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Set.Ioc (0 : ℝ) c₀,
    ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 2 ≤ k → 10 * (seedB d k + k + 1) < h →
      ∀ η : ℝ, 0 < η → ∃ α₀ δ₁ : ℝ, 0 < α₀ ∧ 0 < δ₁ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
        ∀ δ ∈ Set.Icc (eps d α ^ k) δ₁,
          (1 - η) * δ / sOf lam ≤ openProb d k lam α (rCrit d lam α h + δ) c

/-- The piece for `OpenBound`. -/
def OpenPiece : Prop :=
  LocalPiece → OpenBound

/-- **S4. The jump from a site of box `i` to a central site of box `i + j` has probability
at least `c M ^ (-α) P j` divided by the number of central sites.**

Text: line 165. The box is `2 |a|_∞ ≤ M` around `M i`, which holds the whole local trial; central is
`|b|_∞ ≤ M / 8`. -/
def ComponentPiece : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ c α₀ : ℝ, 0 < c ∧ 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
    ∀ M : ℕ, Odd M → 8 ≤ M → ∀ j : Site d, j ≠ 0 → ∀ a b : Site d,
      (∀ i, 2 * |a i| ≤ (M : ℤ)) → (∀ i, 8 * |b i| ≤ (M : ℤ)) →
        c * (M : ℝ) ^ (-α) * stepP α j / ((2 * (M / 8) + 1 : ℕ) : ℝ) ^ d
          ≤ stepP α ((M : ℤ) • j + b - a)

/-- Open boxes on the lattice of indices, and for every box its list of coarse steps. -/
abbrev Coarse (d : ℕ) := (Site d → Bool) × (Site d → ℕ → Site d)

/-- Independent open boxes of density `a` and independent coarse steps of law `P`. -/
noncomputable def coarseLaw (d : ℕ) (α a : ℝ) : Measure (Coarse d) :=
  (Measure.infinitePi fun _ : Site d => coin a).prod
    (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => stepLaw d α)

/-- An open box leads to an open box with one of its first `m` coarse steps. -/
def coarseEdge (m : ℕ) (ω : Coarse d) (i j : Site d) : Prop :=
  ω.1 i = true ∧ ω.1 j = true ∧ ∃ n < m, i + ω.2 i n = j

/-- Box `0` is open and reaches infinitely many boxes. -/
def coarseReach (m : ℕ) : Set (Coarse d) :=
  {ω | ω.1 0 = true ∧ {i | Relation.ReflTransGen (coarseEdge m ω) 0 i}.Infinite}

/-- **S4. The coarse comparison: survival is at least as probable as an infinite cluster of the
coarse graph** with box density `a_*`.

Text: lines 165-167. -/
def CoarseBound : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Set.Ioc (0 : ℝ) c₀,
    ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 2 ≤ k → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      ∀ r ∈ Set.Icc (0 : ℝ) 1,
        (coarseLaw d α (openProb d k lam α r c)).real (coarseReach (seedEmit d k α))
          ≤ theta d lam α r

/-- The piece for `CoarseBound`. -/
def CoarsePiece : Prop :=
  ComponentPiece → CoarseBound

/-! ## S5: nested cubes -/

/-- `m = ⌈ε ^ (-(k + 3))⌉`, the side of a cube of level `0`. -/
noncomputable def cubeSide (d k : ℕ) (α : ℝ) : ℕ := ⌈(eps d α)⁻¹ ^ (k + 3)⌉₊

/-- The cube with corner `z` and side `n`. -/
noncomputable def cube (z : Site d) (n : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun i => Finset.Ico (z i) (z i + n)

/-- Independent fair coins for every level and box. -/
noncomputable def coinsLaw (d : ℕ) : Measure (ℕ → Site d → Bool) :=
  Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : Site d => coin (1 / 2)

/-- The selected and the available vertices of a successful cube of level `n` with corner `z`;
`none` if it is not successful. `m` is the side at level `0`, `T` the number of coarse steps of a
box, `A` the number of open vertices asked for at level `0`. -/
noncomputable def cubeData (m T : ℕ) (A : ℝ) (ω : Coarse d) (b : ℕ → Site d → Bool) :
    ℕ → Site d → Option (Finset (Site d) × Finset (Site d))
  | 0, z =>
    open Classical in
    let O := (cube z m).filter fun v => ω.1 v = true
    if A ≤ (O.card : ℝ) ∧ ∀ v ∈ O, ∀ w ∈ O, w ≠ v → ∃ j < T / 2, v + ω.2 v j = w then some (O, O)
    else none
  | n + 1, z =>
    open Classical in
    let child (κ : Fin d → Fin 8) :=
      cubeData m T A ω b n (z + ((8 ^ n * m : ℕ) : ℤ) • fun i => ((κ i : ℕ) : ℤ))
    let good := Finset.univ.filter fun κ => (child κ).isSome
    let sel κ := ((child κ).map Prod.fst).getD ∅
    let av κ := ((child κ).map Prod.snd).getD ∅
    let first κ := (av κ).filter fun v => b n v = true
    let second κ := (av κ).filter fun v => b n v = false
    if 8 ^ d - 1 ≤ good.card ∧ ∀ κ ∈ good,
        (av κ).card ≤ 3 * (first κ).card ∧ (av κ).card ≤ 3 * (second κ).card ∧
        ∀ κ' ∈ good, κ' ≠ κ → ∃ v ∈ first κ, ∃ j, T / 2 ≤ j ∧ j < T ∧ v + ω.2 v j ∈ sel κ'
    then some (good.biUnion sel, good.biUnion second)
    else none

/-- The probability `b'_n` that the cube of level `n` at `0` is not successful, with `A = a m^d / 2`. -/
noncomputable def failProb (d k : ℕ) (α a : ℝ) (n : ℕ) : ℝ :=
  ((coarseLaw d α a).prod (coinsLaw d)).real
    {x | cubeData (cubeSide d k α) (seedEmit d k α) (a * (cubeSide d k α : ℝ) ^ d / 2) x.1 x.2 n 0
      = none}

/-- **S5. A successful cube has a strongly connected set of open vertices** of at least `A (D - 1)^n`
vertices, with at least `A ((D - 1) / 3)^n` available ones, `D = 8 ^ d`.

Text: line 173. -/
def ConnectPiece : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (m T : ℕ) (A : ℝ), 0 ≤ A → ∀ (ω : Coarse d) (b : ℕ → Site d → Bool) (n : ℕ)
    (z : Site d) (S W : Finset (Site d)), cubeData m T A ω b n z = some (S, W) →
      W ⊆ S ∧ S ⊆ cube z (8 ^ n * m) ∧ (∀ v ∈ S, ω.1 v = true) ∧
      A * ((8 : ℝ) ^ d - 1) ^ n ≤ (S.card : ℝ) ∧
      A * (((8 : ℝ) ^ d - 1) / 3) ^ n ≤ (W.card : ℝ) ∧
      ∀ v ∈ S, ∀ w ∈ S, Relation.ReflTransGen (coarseEdge T ω) v w

/-- **S5. Cubes of level `0` fail with probability smaller than every power of `ε`.**

Text: line 171. -/
def BaseCubePiece : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ k : ℕ, 2 ≤ k → ∀ R : ℕ, ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
    ∀ a ∈ Set.Icc (eps d α ^ (k + 1)) 1, failProb d k α a 0 ≤ eps d α ^ R

/-- **S5. The recursion for the failure probabilities.**

Text: line 175. -/
def CubeStep : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ k : ℕ, 2 ≤ k → ∃ c C α₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < α₀ ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∀ a ∈ Set.Icc (eps d α ^ (k + 1)) 1, ∀ n : ℕ,
      failProb d k α a (n + 1) ≤ ((8 : ℝ) ^ d) ^ 2 * failProb d k α a n ^ 2
        + C * Real.exp (-(c * (a * (cubeSide d k α : ℝ) ^ d / 2) * (((8 : ℝ) ^ d - 1) / 3) ^ n))
        + C * Real.exp (-(c * (seedEmit d k α : ℝ) * eps d α
            * (a * (cubeSide d k α : ℝ) ^ d / 2) ^ 2 * ((((8 : ℝ) ^ d - 1) ^ 2) / 3) ^ n
            / ((8 : ℝ) ^ (n + 1) * (cubeSide d k α : ℝ)) ^ ((d : ℝ) + α)))

/-- The piece for `CubeStep`. -/
def CubeStepPiece : Prop :=
  ConnectPiece → CubeStep

/-- **S5. The coarse graph percolates with probability at least `a - o(ε^k)`.**

Text: lines 169-175. All nested cubes `[0, 8^n m)^d` are successful. -/
def Percolation : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ k : ℕ, 2 ≤ k → ∀ η : ℝ, 0 < η → ∃ α₀ : ℝ, 0 < α₀ ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∀ a ∈ Set.Icc (eps d α ^ (k + 1)) 1,
      a - η * eps d α ^ k ≤ (coarseLaw d α a).real (coarseReach (seedEmit d k α))

/-- The piece for `Percolation`. -/
def PercolatePiece : Prop :=
  ConnectPiece → BaseCubePiece → CubeStep → Percolation

/-- **Survival at `r_h + δ` is at least `(1 - o(1)) δ / s`**, `δ ≥ ε^k`.

Text: line 175. -/
def SurvivalLowerPiece : Prop :=
  OpenBound → CoarseBound → Percolation → SurvivalLower

/-! ## S6: tails of `J` and `R` -/

/-- **S6. `√n E (1 - e^(-t J / n)) → (a + √(a^2 + 4 s u t)) / (2 s)`.**

Text: line 159. -/
def LaplaceLimit : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 2 ≤ k → 10 * (seedB d k + k + 1) < h →
    ∀ (a : ℝ) (α : ℕ → ℝ) (n : ℕ → ℕ) (r : ℕ → ℝ), Window d lam k h a α n r →
      ∀ t : ℝ, 0 < t →
        Tendsto (fun m => Real.sqrt (n m) *
            ∫ η, (1 - lapl (t / n m) (J η)) ∂law d lam (α m) (r m))
          atTop (𝓝 ((a + Real.sqrt (a ^ 2 + 4 * sOf lam * uOf lam * t)) / (2 * sOf lam)))

/-- The piece for `LaplaceLimit`. -/
def LaplacePiece : Prop :=
  CouplePiece → ActualPiece → LinkPiece → SmallQPiece → ProjectPiece → SpectrumPiece → GammaRootPiece → PerturbPiece → CritPiece → LaplaceLimit

/-- **S6. From the Laplace transforms to the tails**, for any laws on `[0, ∞]`.

Text: line 159. -/
def ContinuityPiece : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ (a : ℝ) (μ : ℕ → Measure ℝ≥0∞), (∀ m, IsProbabilityMeasure (μ m)) →
    ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
      (∀ t : ℝ, 0 < t →
        Tendsto (fun m => Real.sqrt (n m) * ∫ x, (1 - lapl (t / n m) x) ∂μ m)
          atTop (𝓝 ((a + Real.sqrt (a ^ 2 + 4 * sOf lam * uOf lam * t)) / (2 * sOf lam)))) →
      ∀ x : ℝ, 0 < x →
        Tendsto (fun m => Real.sqrt (n m) * (μ m).real {y | ENNReal.ofReal (x * n m) ≤ y})
          atTop (𝓝 (tailLimit lam a x))

/-- **S6. `R ≤ 1 + J`, and `R` is rarely much below `J`.**

Text: line 159. -/
def RangeBound : Prop :=
  ∀ d : ℕ, 1 ≤ d → (∀ ω : Env d, (R ω : ℝ≥0∞) ≤ J ω + 1) ∧
    ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 2 ≤ k → 10 * (seedB d k + k + 1) < h →
      ∀ (a : ℝ) (α : ℕ → ℝ) (n : ℕ → ℕ) (r : ℕ → ℝ), Window d lam k h a α n r →
        ∀ x η : ℝ, 0 < x → 0 < η →
          Tendsto (fun m => Real.sqrt (n m) * (law d lam (α m) (r m)).real
              {ω | ENNReal.ofReal ((x + η) * n m) ≤ (J ω : ℝ≥0∞) ∧
                (R ω : ℝ≥0∞) < ENNReal.ofReal (x * n m)})
            atTop (𝓝 0)

/-- The piece for `RangeBound`. -/
def RangePiece : Prop :=
  CouplePiece → ActualPiece → RangeBound

/-- **S6. `eq:tail` at `r_h`**, for `J` and `R`.

Text: line 159. -/
def TailAtRootPiece : Prop :=
  LaplaceLimit → ContinuityPiece → RangeBound → TailAtRoot

/-- **S6. Survival at `r_h + δ` is at most `(1 + o(1)) δ / s`**, `δ ≥ ε^k`.

Text: line 159, last sentence. `n = δ^(-2)` and `x → ∞`. -/
def SurvivalUpperPiece : Prop :=
  TailAtRoot → SurvivalUpper

end StageB
end ArwLongrange
