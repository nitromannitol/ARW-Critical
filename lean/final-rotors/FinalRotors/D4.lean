/-
The reference fields at a period with their rotors (the midpoint construction, the uniform bounds), the weights,
the losses, and the trial potential of the trial potential lemma. Only definitions; nothing is proved here.

A half-edge field is `(Fin 2 → ℤ) → Fin 4 → ℝ`: value at `(x, d)` on the half-edge from `x` to
`x + d/2`. A direction `d : Fin 4` is 0 east, 1 north, 2 west, 3 south, as in the library.
-/
import FinalRotors.D2

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

/-! ### Rotors and half-edge gradients -/

/-- `p_d(t)`: minus a quarter of the number of clockwise quarter-turns from `d` to `t`. -/
noncomputable def pdir (d t : Fin 4) : ℝ := -(((d - t : Fin 4).val : ℝ)) / 4

/-- `E_k · d/2 + (ℓ - k)/q̄ · d/2` taken from the rotor term: the periodic part of the step from
`x` to the midpoint. The parameter `ζ` cancels. -/
noncomputable def halfStep {q m : Z2} (T : TorusFields q m) (t : Fin 4) (k ℓ x : Z2) (d : Fin 4) : ℝ :=
  pdir d t - stepVal (T.E0 k) x d / 2
    - ((toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC (step d))).re / 2

/-- The conclusion of the midpoint construction: a periodic rotor field `T_a` without a directed cycle on the
cover, whose `rf_a = p(T_a) - E_k/2` is a gradient on the subdivided lattice with mean
`(ℓ - ζ)/q̄`; `V k ℓ` is the periodic part of its potential on the vertices. -/
structure RotorFields {q m : Z2} (T : TorusFields q m) where
  Ta : Z2 → Z2 → Z2 → Fin 4
  V : Z2 → Z2 → Z2 → ℝ
  Ta_per : ∀ k ℓ x z, Ta k ℓ (x + mulG q z) = Ta k ℓ x
  V_per : ∀ k ℓ x z, V k ℓ (x + mulG q z) = V k ℓ x
  V_mean : ∀ k ℓ, ∑ᶠ x ∈ fund q, V k ℓ x = 0
  acyclic : ∀ k ℓ, Compatible k ℓ → ∀ x, ¬ Relation.TransGen (fun a b => b = a + step (Ta k ℓ a)) x x
  grad : ∀ k ℓ, Compatible k ℓ → ∀ x d,
    V k ℓ x + halfStep T (Ta k ℓ x) k ℓ x d
      = V k ℓ (x + step d) + halfStep T (Ta k ℓ (x + step d)) k ℓ (x + step d) (d + 2)

/-! ### The uniform bounds -/

/-- `P` is the potential of `α_ℓ` with mean zero (`P_ℓ`). -/
def IsPot (q : Z2) (F : Fin 2 → Z2 → ℝ) (P : Z2 → ℝ) : Prop :=
  (∀ x z, P (x + mulG q z) = P x) ∧ (∀ i x, F i x = P (x + unitStep i) - P x) ∧ ∑ᶠ x ∈ fund q, P x = 0

/-- `H` is the stream of the solenoidal field `F` with mean zero (`H_k`), on the dual lattice. -/
def IsStream (q : Z2) (F : Fin 2 → Z2 → ℝ) (H : Z2 → ℝ) : Prop :=
  (∀ f z, H (f + mulG q z) = H f) ∧ (∀ i f, H (f + unitStep i) - H f = dualRot F i f) ∧
    ∑ᶠ f ∈ fund q, H f = 0

/-- In a unit cycle, a segment not longer than one period has diameter `≤ C |q|`. -/
def ShortCycle (C : ℝ) {q h : Z2} (c : TorusCycle q h) : Prop :=
  ∀ n l, l ≤ c.len → ‖toC (c.x (n + l)) - toC (c.x n)‖ ≤ C * ‖toC q‖

/-- The bounds of the uniform bounds and the last sentence of the midpoint construction. -/
structure UniformRefs (C : ℝ) {q m : Z2} (T : TorusFields q m) (R : RotorFields T) : Prop where
  stream : ∀ k j H H', IsStream q (T.E0 k) H → IsStream q (T.E0 (k + unitStep j)) H' → ∀ f, |H' f - H f| ≤ C
  pot : ∀ ℓ j P P', IsPot q (T.al0 ℓ) P → IsPot q (T.al0 (ℓ + unitStep j)) P' → ∀ x, |P' x - P x| ≤ C
  rot_k : ∀ k ℓ j, Compatible k ℓ → Compatible (k + unitStep j) ℓ → ∀ x, |R.V (k + unitStep j) ℓ x - R.V k ℓ x| ≤ C
  rot_l : ∀ k ℓ j, Compatible k ℓ → Compatible k (ℓ + unitStep j) → ∀ x, |R.V k (ℓ + unitStep j) x - R.V k ℓ x| ≤ C
  cycle_E : ∀ (k : Z2) (j : Fin 2) (c : TorusCycle q (-unitStep j)),
    (∀ i x, T.E0 (k + unitStep j) i x + constField (-(toC (unitStep j)) / (starRingEnd ℂ) (toC q)) i x
      - T.E0 k i x = c.flow i x) → ShortCycle C c
  cycle_al : ∀ (ℓ : Z2) (j : Fin 2) (c : TorusCycle q (mulG ![0, 1] (unitStep j))),
    (∀ i x, dualRot (fun i x => T.al0 (ℓ + unitStep j) i x
      + constField (toC (unitStep j) / (starRingEnd ℂ) (toC q)) i x - T.al0 ℓ i x) i x = c.flow i x) → ShortCycle C c

/-! ### Covariance, and the relaxed conditions -/

/-- **The structure is only for the transfer step, and is not constructed here.** The uniform bounds need shift_E,
shift_al, per_E, per_al: the torus proposition is asked for them as `FieldsCovariant` (Interfaces.lean). The other
fields serve only the transfer step. Translation by `y` moves both labels by `m ȳ`, and labels that differ by an
element of `q̄ℤ[i]` give the same fields. Needed for the change of period. -/
structure Covariant {q m : Z2} (T : TorusFields q m) (R : RotorFields T) : Prop where
  shift_E : ∀ k y i x, T.E0 k i (x + y) = T.E0 (k + mulG m ![y 0, -y 1]) i x
  shift_al : ∀ ℓ y i x, T.al0 ℓ i (x + y) = T.al0 (ℓ + mulG m ![y 0, -y 1]) i x
  shift_Ta : ∀ k ℓ y x, Compatible k ℓ →
    R.Ta k ℓ (x + y) = R.Ta (k + mulG m ![y 0, -y 1]) (ℓ + mulG m ![y 0, -y 1]) x
  shift_V : ∀ k ℓ y x, Compatible k ℓ →
    R.V k ℓ (x + y) = R.V (k + mulG m ![y 0, -y 1]) (ℓ + mulG m ![y 0, -y 1]) x
  per_E : ∀ k b, T.E0 (k + mulG ![q 0, -q 1] b) = T.E0 k
  per_al : ∀ ℓ b, T.al0 (ℓ + mulG ![q 0, -q 1] b) = T.al0 ℓ
  per_Ta : ∀ k ℓ b, Compatible k ℓ → R.Ta (k + mulG ![q 0, -q 1] b) (ℓ + mulG ![q 0, -q 1] b) = R.Ta k ℓ
  per_V : ∀ k ℓ b, Compatible k ℓ → R.V (k + mulG ![q 0, -q 1] b) (ℓ + mulG ![q 0, -q 1] b) = R.V k ℓ

/-- Only for the transfer step, not used here. The relaxed conditions: `σ³/2 ≤ ε ≤ 3σ³` and off-diagonal part at
most `2σ²ε`. -/
def ApproxRel (one : Bool) (σ c0 : ℝ) (lam : ℂ) (q m : Z2) : Prop :=
  5 ≤ ‖toC q‖ ∧ IsCoprime (gi m) (star (gi q)) ∧ σ ^ 3 / 2 ≤ epsOf lam q m ∧ epsOf lam q m ≤ 3 * σ ^ 3 ∧
    (if one then |(mu lam q m).re| else |(mu lam q m).im|) ≤ 2 * σ ^ 2 * epsOf lam q m ∧ Dioph c0 q m

/-- The torus proposition, the midpoint construction and the uniform bounds at a good approximation with a large
period. -/
def RefsExist (c0 Cu : ℝ) : Prop :=
  ∃ σ₀ Q₀ : ℝ, 0 < σ₀ ∧ ∀ (one : Bool) (σ : ℝ), 0 < σ → σ ≤ σ₀ → ∀ (lam : ℂ) (q m : Z2),
    Approx one σ c0 lam q m → Q₀ ≤ ‖toC q‖ →
    ∃ T : TorusFields q m, ∃ R : RotorFields T, UniformRefs Cu T R

/-! ### Weights -/

/-- The unsmoothed rule: case I (`one`) takes `k` nearest to `y`, case II takes `ℓ` nearest. -/
noncomputable def w0 (one : Bool) (y : ℂ) (k ℓ : Z2) : ℝ :=
  let y' : Fin 2 → ℝ := ![y.re, y.im]
  if one then
    if ∀ i, k i = round (y' i) then
      ∏ i, (if ℓ i = k i then y' i - k i + 1 / 2 else if ℓ i = k i - 1 then 1 / 2 - (y' i - k i) else 0)
    else 0
  else
    if ∀ i, ℓ i = ⌊y' i⌋ then
      ∏ i, (if k i = ℓ i + 1 then y' i - ℓ i else if k i = ℓ i then 1 - (y' i - ℓ i) else 0)
    else 0

/-- One factor of `K_s⁰`. -/
noncomputable def kern1 (s t : ℝ) : ℝ :=
  Real.exp (-Real.sqrt (1 + (t / s) ^ 2)) / ∫ t' : ℝ, Real.exp (-Real.sqrt (1 + (t' / s) ^ 2))

/-- `K_s⁰`. -/
noncomputable def kern0 (s : ℝ) (u : ℂ) : ℝ := kern1 s u.re * kern1 s u.im

/-- The three smoothing scales: `s = σ`, `1`, `32`. -/
inductive Scale | sharp | one | thirtytwo

/-- `K_σ`, `K_1`, `K_32`; `Cst` is the constant `C_*` of the text. -/
noncomputable def kern (Cst σ : ℝ) : Scale → ℂ → ℝ
  | .sharp, u => (1 - Cst * σ ^ 2) * kern0 σ u + Cst * σ ^ 2 * kern0 1 u
  | .one, u => kern0 1 u
  | .thirtytwo, u => kern0 32 u

/-- `w_a(ζ)` at scale `s`; `one` is the case of the period. -/
noncomputable def wt_a (Cst σ : ℝ) (s : Scale) (one : Bool) (ζ : ℂ) (k ℓ : Z2) : ℝ :=
  ∫ u : ℂ, w0 one (ζ - u) k ℓ * kern Cst σ s u

/-- `W_a^γ`, for the index `t` of the text (`k`, or `ℓ + (1+i)/2`). -/
noncomputable def Wtail (γ : ℝ) (ζ t : ℂ) : ℝ := Real.exp (-γ * (|t.re - ζ.re| + |t.im - ζ.im|))

/-! ### The true systems -/

/-- The Taylor polynomial of order two of `radial r` at `r z`. -/
noncomputable def P0 (r : ℝ) (z : ℂ) (x : Z2) : ℝ :=
  radial r (r * z) + ((starRingEnd ℂ) (r * (z - z / (‖z‖ ^ 2 : ℝ)) / 2) * (toC x - r * z)).re
    + ‖toC x - r * z‖ ^ 2 / 4 + ((toC x - r * z) ^ 2 / z ^ 2).re / 4

/-- `λ = (z̄⁻² - 1)/2`. -/
noncomputable def lamOf (z : ℂ) : ℂ := (((starRingEnd ℂ) z)⁻¹ ^ 2 - 1) / 2

/-- `θ₀`, the fractional class of `E⁰` at the origin. -/
noncomputable def theta0 (r : ℝ) (z : ℂ) : ℂ :=
  ((P0 r z (step 0) - P0 r z 0 - 1 / 2 : ℝ) : ℂ) + ((P0 r z (step 1) - P0 r z 0 + 1 / 2 : ℝ) : ℂ) * I

/-- `E = j(u) + ∇P₀ - c - m₀`. -/
noncomputable def Efld (u : Z2 → ℤ) (r : ℝ) (z m0 : ℂ) : Fin 2 → Z2 → ℝ :=
  fun i x => (cur u i x : ℝ) + (P0 r z (x + unitStep i) - P0 r z x) - constField (1 / 2 - I / 2) i x
    - constField m0 i x

/-- The faces of the dual vertices all of whose corners are in `B`. -/
def facesIn (B : Set Z2) : Set Z2 :=
  {f | f ∈ B ∧ f + unitStep 0 ∈ B ∧ f + unitStep 1 ∈ B ∧ f + unitStep 0 + unitStep 1 ∈ B}

/-- The planar observation on the square `B` for the counts `u`: `η = ±1/2`, `b - η` is a
gradient, and the two circuit exclusions for circuits in `B`. -/
def IsEta (u : Z2 → ℤ) (B : Set Z2) (η : Fin 2 → Z2 → ℝ) : Prop :=
  (∀ i x, x ∈ B → x + unitStep i ∈ B → η i x = 1 / 2 ∨ η i x = -(1 / 2)) ∧
  (∃ g : Z2 → ℝ, ∀ i x, x ∈ B → x + unitStep i ∈ B → errField u i x = η i x + (g (x + unitStep i) - g x)) ∧
  (¬ ∃ (n : ℕ) (l : Loop n), (∀ k, l.x k ∈ B) ∧ ∀ k, 0 < stepVal η (l.x k) (l.d k)) ∧
  (¬ ∃ (n : ℕ) (l : Loop n), (∀ k, l.x k ∈ facesIn B) ∧ ∀ k, stepVal (dualRot η) (l.x k) (l.d k) < 0)

/-! ### Comparison with the references -/

/-- `ζ_x = c_q + q̄ θ + M(x/q)`. -/
noncomputable def zetaAt {q m : Z2} (T : TorusFields q m) (lam θ : ℂ) (x : Z2) : ℂ :=
  T.c + (starRingEnd ℂ) (toC q) * θ + Mmap lam q m (toC x / toC q)

/-- The correction of the phase correction at a negative direction: `(W d) · d`. -/
noncomputable def corr (lam : ℂ) (q m : Z2) (d : Fin 4) : ℝ :=
  if d = 2 ∨ d = 3 then
    ((lam - toC m / (starRingEnd ℂ) (toC q)) * (starRingEnd ℂ) (toC (step d)) * (starRingEnd ℂ) (toC (step d))).re
  else 0

/-- What is compared: the current, the orientation and the arrows of a true system. -/
structure Sys where
  E : Fin 2 → Z2 → ℝ
  η : Fin 2 → Z2 → ℝ
  arrow : Z2 → Fin 4

/-- The system of the counts `u` with centering `m0` and orientation `η`. -/
noncomputable def trueSys (u : Z2 → ℤ) (r : ℝ) (z m0 : ℂ) (η : Fin 2 → Z2 → ℝ) : Sys :=
  ⟨Efld u r z m0, η, fun x => topDir (u x)⟩

section Losses

variable {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (X : Sys) (lam ζ : ℂ) (x k ℓ : Z2)

/-- `E_k°(x, d)`. -/
noncomputable def Eref (d : Fin 4) : ℝ := stepVal (T.E ζ k) x d + corr lam q m d

/-- The ordinary loss at `x` against `a = (k, ℓ)`: half the loss summed over the four edges. -/
noncomputable def lossF : ℝ :=
  -∑ d : Fin 4, (stepVal X.E x d - Eref T lam ζ x k d) *
    (((stepVal X.η x d - stepVal X.E x d) - (stepVal (T.al ζ ℓ) x d - corr lam q m d)) / 2)

/-- The stack loss at `x` against `a = (k, ℓ)`. -/
noncomputable def lossS : ℝ :=
  -∑ d : Fin 4, (stepVal X.E x d - Eref T lam ζ x k d) *
    ((pdir d (X.arrow x) - stepVal X.E x d / 2) - (pdir d (R.Ta k ℓ x) - Eref T lam ζ x k d / 2))

end Losses

/-- `D_s^i(Ω)` for one `i`, given the loss at a vertex. All losses are nonnegative (the vertex lemma),
so nothing is cut off by `ofReal`; an infinite sum stays infinite. -/
noncomputable def DsumOf {q m : Z2} (T : TorusFields q m) (Cst σ : ℝ) (s : Scale) (one : Bool) (lam θ : ℂ)
    (loss : ℂ → Z2 → Z2 → Z2 → ℝ) (Ω : Set Z2) : ℝ≥0∞ :=
  ∑' x : Ω, ∑' a : Z2 × Z2, ENNReal.ofReal
    (wt_a Cst σ s one (zetaAt T lam θ x.1) a.1 a.2 * loss (zetaAt T lam θ x.1) x.1 a.1 a.2)

/-- `𝒜 = D_σ^f + D_σ^s`. -/
noncomputable def Asum {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (X : Sys) (Cst σ : ℝ) (one : Bool)
    (lam θ : ℂ) (Ω : Set Z2) : ℝ≥0∞ :=
  DsumOf T Cst σ .sharp one lam θ (fun ζ x k ℓ => lossF T X lam ζ x k ℓ) Ω
    + DsumOf T Cst σ .sharp one lam θ (fun ζ x k ℓ => lossS T R X lam ζ x k ℓ) Ω

/-- `𝒟 = D_32^f + D_1^s`. -/
noncomputable def Dbroad {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (X : Sys) (Cst σ : ℝ) (one : Bool)
    (lam θ : ℂ) (Ω : Set Z2) : ℝ≥0∞ :=
  DsumOf T Cst σ .thirtytwo one lam θ (fun ζ x k ℓ => lossF T X lam ζ x k ℓ) Ω
    + DsumOf T Cst σ .one one lam θ (fun ζ x k ℓ => lossS T R X lam ζ x k ℓ) Ω

/-! ### Single edges, reference pairs and the sums C, T -/

/-- The conditions on a system `X` on the square `B`: `E` solenoidal with the affine
fractional class `θ + λ x̄`, `α = η - E` and `rf = p(T) - E/2` gradients, `η` in half units, and the two
circuit exclusions. -/
structure IsSystem (B : Set Z2) (lam θ : ℂ) (X : Sys) : Prop where
  solenoidal : ∀ x, x ∈ B → (∀ d, x + step d ∈ B) → divg X.E x = 0
  frac : ∀ x, x ∈ B →
    (∃ n : ℤ, X.E 0 x - (θ + lam * (starRingEnd ℂ) (toC x)).re = n) ∧
    (∃ n : ℤ, X.E 1 x - (θ + lam * (starRingEnd ℂ) (toC x)).im = n)
  half : ∀ i x, x ∈ B → x + unitStep i ∈ B → X.η i x = 1 / 2 ∨ X.η i x = -(1 / 2)
  al_grad : ∃ g : Z2 → ℝ, ∀ i x, x ∈ B → x + unitStep i ∈ B → X.η i x - X.E i x = g (x + unitStep i) - g x
  rf_grad : ∃ V : Z2 → ℝ, ∀ x d, x ∈ B → x + step d ∈ B →
    V x + (pdir d (X.arrow x) - stepVal X.E x d / 2)
      = V (x + step d) + (pdir (d + 2) (X.arrow (x + step d)) - stepVal X.E (x + step d) (d + 2) / 2)
  ccw : ¬ ∃ (n : ℕ) (l : Loop n), (∀ k, l.x k ∈ B) ∧ ∀ k, 0 < stepVal X.η (l.x k) (l.d k)
  cw : ¬ ∃ (n : ℕ) (l : Loop n), (∀ k, l.x k ∈ facesIn B) ∧ ∀ k, stepVal (dualRot X.η) (l.x k) (l.d k) < 0

section Pairs

variable {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (X : Sys) (lam ζ : ℂ) (x k ℓ k' ℓ' : Z2)

/-- The single edge loss `d_a(e)` on the edge from `x` in direction `d`, without the factor `1/2`
. -/
noncomputable def edgeLoss (d : Fin 4) : ℝ :=
  -((stepVal X.E x d - Eref T lam ζ x k d) *
    ((stepVal X.η x d - stepVal X.E x d) - (stepVal (T.al ζ ℓ) x d - corr lam q m d)))

/-- `d_{ab}` at `x`, ordinary, for two references; the corrections cancel. -/
noncomputable def pairF : ℝ :=
  -∑ d : Fin 4, (stepVal (T.E ζ k) x d - stepVal (T.E ζ k') x d) *
    ((stepVal (T.al ζ ℓ) x d - stepVal (T.al ζ ℓ') x d) / 2)

/-- `d_{ab}` at `x`, stack test, for two references: `D_s(a,b)`. -/
noncomputable def pairS : ℝ :=
  -∑ d : Fin 4, (stepVal (T.E ζ k) x d - stepVal (T.E ζ k') x d) *
    ((pdir d (R.Ta k ℓ x) - stepVal (T.E ζ k) x d / 2) - (pdir d (R.Ta k' ℓ' x) - stepVal (T.E ζ k') x d / 2))

end Pairs

/-- `C_s^i(Ω)` for one `i`, given the loss of a pair of references at a vertex. -/
noncomputable def CsumOf {q m : Z2} (T : TorusFields q m) (Cst σ : ℝ) (s : Scale) (one : Bool) (lam θ : ℂ)
    (loss : ℂ → Z2 → Z2 × Z2 → Z2 × Z2 → ℝ) (Ω : Set Z2) : ℝ≥0∞ :=
  ∑' x : Ω, ∑' ab : (Z2 × Z2) × (Z2 × Z2), ENNReal.ofReal
    (wt_a Cst σ s one (zetaAt T lam θ x.1) ab.1.1 ab.1.2 * wt_a Cst σ s one (zetaAt T lam θ x.1) ab.2.1 ab.2.2
      * loss (zetaAt T lam θ x.1) x.1 ab.1 ab.2 / 2)

/-! ### The trial potential lemma -/

/-- The exponents allowed by the weight tail bounds at a scale: `1/32` always, `1` if `s ≤ 1`. -/
def Allowed (s : Scale) (γ : ℝ) : Prop := γ = 1 / 32 ∨ (γ = 1 ∧ s ≠ .thirtytwo)

/-- The trial estimate for one row at the vertex `xc`: positions `p` with points `pt p`, indices `a` with column `U a`,
ramp index `t a`, index `tw a` for the tail, weight `w a`; `h p p'` is the normalised displacement. -/
def TrialEst {Pos A : Type} (σ C err : ℝ) (s : Scale) (pt : Pos → ℂ) (xc : ℂ) (h : Pos → Pos → ℂ)
    (F : Pos → ℝ) (U : A → Pos → ℝ) (t tw : A → ℂ) (w : A → ℝ) (ζ : ℂ) : Prop :=
  ∀ p p', ‖pt p - xc‖ ≤ 2 → ‖pt p' - xc‖ ≤ 2 → ∀ z0 γ : ℝ, Allowed s γ →
    |F p' - F p - ∑' a, w a * (U a p' - U a p + ((t a - ζ) * (starRingEnd ℂ) (h p p')).re)|
      ≤ C * (σ ^ 2 * ∑' a, Wtail γ ζ (tw a) * |U a p' - U a p + ((t a - ζ) * (starRingEnd ℂ) (h p p')).re - z0| + err)

/-- The vertices and edge midpoints of the subdivided lattice, in doubled coordinates. The centres of
faces (both coordinates odd) are not positions. -/
def MidPos : Type := {p : Z2 // p 0 % 2 = 0 ∨ p 1 % 2 = 0}

/-- The vertex `x` as a position. -/
def vpos (x : Z2) : MidPos := ⟨2 • x, Or.inl (by simp)⟩

/-- The midpoint `x + d/2` as a position. -/
def mpos (x : Z2) (d : Fin 4) : MidPos :=
  ⟨2 • x + step d, by fin_cases d <;> simp [step, Int.add_emod]⟩

/-- `U` is the periodic part of the potential of `rf_a` on vertices and midpoints. -/
def IsMid {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (k ℓ : Z2) (U : MidPos → ℝ) : Prop :=
  (∀ x, U (vpos x) = R.V k ℓ x) ∧ ∀ x d, U (mpos x d) = R.V k ℓ x + halfStep T (R.Ta k ℓ x) k ℓ x d

/-- The conclusion of the trial potential lemma. One potential in each row, the same for every vertex `x`;
the phase at `x` is `ζ_x`. Positions of the first row: the dual vertices `f + (1+i)/2`. -/
structure TrialFields {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (Cst σ C : ℝ) (s : Scale)
    (one : Bool) (lam θ : ℂ) where
  Fs : Z2 → ℝ
  Fp : Z2 → ℝ
  Fm : MidPos → ℝ
  Fs_bound : ∀ p, |Fs p| ≤ C * ‖toC q‖ ^ 2
  Fp_bound : ∀ p, |Fp p| ≤ C * ‖toC q‖ ^ 2
  Fm_bound : ∀ p, |Fm p| ≤ C * ‖toC q‖ ^ 2
  est_s : ∀ H : Z2 → Z2 → ℝ, (∀ k, IsStream q (T.E0 k) (H k)) → ∀ x : Z2,
    TrialEst σ C (epsOf lam q m / NN q) s (fun p => toC p + hhalf) (toC x)
      (fun p p' => I * (toC p' - toC p) / toC q) Fs H toC toC
      (fun k => ∑' ℓ, wt_a Cst σ s one (zetaAt T lam θ x) k ℓ) (zetaAt T lam θ x)
  est_p : ∀ P : Z2 → Z2 → ℝ, (∀ ℓ, IsPot q (T.al0 ℓ) (P ℓ)) → ∀ x : Z2,
    TrialEst σ C (epsOf lam q m / NN q) s toC (toC x)
      (fun p p' => (toC p' - toC p) / toC q) Fp P (fun ℓ => toC ℓ + hhalf) (fun ℓ => toC ℓ + hhalf)
      (fun ℓ => ∑' k, wt_a Cst σ s one (zetaAt T lam θ x) k ℓ) (zetaAt T lam θ x)
  est_m : ∀ U : {a : Z2 × Z2 // Compatible a.1 a.2} → MidPos → ℝ, (∀ a, IsMid T R a.1.1 a.1.2 (U a)) →
    ∀ x : Z2,
    TrialEst σ C (epsOf lam q m / NN q) s (fun p => toC p.1 / 2) (toC x)
      (fun p p' => (toC p'.1 - toC p.1) / (2 * toC q)) Fm U (fun a => toC a.1.2 + hhalf) (fun a => toC a.1.1)
      (fun a => wt_a Cst σ s one (zetaAt T lam θ x) a.1.1 a.1.2) (zetaAt T lam θ x)

/-- The trial potential lemma. `C` does not depend on `C_*`; `Q₀` may depend on `σ`, since `1/ε = o(Q)` is used. -/
def TrialExists (c0 Cu : ℝ) : Prop :=
  ∃ C : ℝ, ∀ Cst : ℝ, 0 ≤ Cst → ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∃ Q₀ : ℝ,
    ∀ (one : Bool) (lam : ℂ) (q m : Z2), Approx one σ c0 lam q m → Q₀ ≤ ‖toC q‖ →
    ∀ (T : TorusFields q m) (R : RotorFields T), UniformRefs Cu T R → ∀ (s : Scale) (θ : ℂ),
      Nonempty (TrialFields T R Cst σ C s one lam θ)

/-! ### The trial fields and T -/

namespace TrialFields

variable {q m : Z2} {T : TorusFields q m} {R : RotorFields T} {Cst σ C : ℝ} {s : Scale} {one : Bool}
  {lam θ : ℂ} (F : TrialFields T R Cst σ C s one lam θ)

/-- `E^t`, the solenoidal field of the trial stream: on each edge, the difference of the
values at its two faces. -/
noncomputable def Et : Fin 2 → Z2 → ℝ :=
  fun i x => if i = 0 then F.Fs x - F.Fs (x - unitStep 1) else F.Fs (x - unitStep 0) - F.Fs x

/-- `α^t`. -/
noncomputable def alt : Fin 2 → Z2 → ℝ := fun i x => F.Fp (x + unitStep i) - F.Fp x

/-- `rf^t` on the half-edge `(x, d)`. -/
noncomputable def rft (x : Z2) (d : Fin 4) : ℝ := F.Fm (mpos x d) - F.Fm (vpos x)

/-- `T_s^f(Ω)`. -/
noncomputable def TsumF (X : Sys) (Ω : Finset Z2) : ℝ :=
  -∑ x ∈ Ω, ∑ d : Fin 4, (stepVal X.E x d - stepVal F.Et x d) *
    (((stepVal X.η x d - stepVal X.E x d) - stepVal F.alt x d) / 2)

/-- `T_s^s(Ω)`. -/
noncomputable def TsumS (X : Sys) (Ω : Finset Z2) : ℝ :=
  -∑ x ∈ Ω, ∑ d : Fin 4, (stepVal X.E x d - stepVal F.Et x d) *
    ((pdir d (X.arrow x) - stepVal X.E x d / 2) - F.rft x d)

end TrialFields

/-! ### Marks

`C d` and `A d` are the outgoing values at one vertex, `d` = 0 east, 1 north, 2 west, 3 south; clockwise is
`d, d - 1, d - 2, d - 3`. `C` is the unit flow of a cycle, so it is visited where `C ≠ 0`. -/

/-- (i): `A` is not zero on both edges of `C`, and it is not equal to `C` on both. -/
def MarkI (C A : Fin 4 → ℝ) : Prop := (∃ d, C d ≠ 0 ∧ A d ≠ 0) ∧ ∃ d, C d ≠ 0 ∧ A d ≠ C d

/-- (ii): `C` passes straight through, and `A` does not vanish on the two remaining edges. -/
def MarkII (C A : Fin 4 → ℝ) : Prop := ∃ d, C d ≠ 0 ∧ C (d + 2) ≠ 0 ∧ A (d + 1) ≠ 0 ∧ A (d + 3) ≠ 0

/-- (iii): `C` turns right and `A` is `(-1,-1,1,1)` clockwise from the direction `d` back along the
incoming edge; the outgoing edge of `C` is then `d + 1`. -/
def MarkIII (C A : Fin 4 → ℝ) : Prop :=
  ∃ d, C d = -1 ∧ C (d + 1) = 1 ∧ A d = -1 ∧ A (d + 3) = -1 ∧ A (d + 2) = 1 ∧ A (d + 1) = 1

/-- The vertex is marked. -/
def Marked (C A : Fin 4 → ℝ) : Prop := (∃ d, C d ≠ 0) ∧ (MarkI C A ∨ MarkII C A ∨ MarkIII C A)

/-! ### The event B_R -/

/-- `k_*`, a nearest integer label to `ζ`. -/
noncomputable def kstar (ζ : ℂ) : Z2 := ![round ζ.re, round ζ.im]

/-- `|k - k_*|₁ ≤ R`. -/
def InBall (R : ℕ) (kc k : Z2) : Prop := |k 0 - kc 0| + |k 1 - kc 1| ≤ (R : ℤ)

/-- A unit change of the current index. -/
def Nbr (k k' : Z2) : Prop := ∃ j : Fin 2, k' = k + unitStep j ∨ k = k' + unitStep j

/-- A mark at `x` for the unit change from `k0` to `k1` within the ball, against the true current or
another reference current of the ball. `C = E_{k1} - E_{k0}`, `A = E - E_{k0}`, with the correction of
the phase correction for the true current; both orders of `k0, k1` are allowed. -/
def MarkedAt {q m : Z2} (T : TorusFields q m) (X : Sys) (lam ζ : ℂ) (x : Z2) (R : ℕ) : Prop :=
  ∃ k0 k1 : Z2, InBall R (kstar ζ) k0 ∧ InBall R (kstar ζ) k1 ∧ Nbr k0 k1 ∧
    (Marked (fun d => stepVal (T.E ζ k1) x d - stepVal (T.E ζ k0) x d)
        (fun d => stepVal X.E x d - Eref T lam ζ x k0 d) ∨
     ∃ k2, InBall R (kstar ζ) k2 ∧
       Marked (fun d => stepVal (T.E ζ k1) x d - stepVal (T.E ζ k0) x d)
        (fun d => stepVal (T.E ζ k2) x d - stepVal (T.E ζ k0) x d))

/-- Two references of the ball, with compatible partners, have positive stack loss at `x`. -/
def StackedAt {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (ζ : ℂ) (x : Z2) (n : ℕ) : Prop :=
  ∃ k ℓ k' ℓ' : Z2, InBall n (kstar ζ) k ∧ InBall n (kstar ζ) k' ∧ Compatible k ℓ ∧ Compatible k' ℓ' ∧
    0 < pairS T R ζ x k ℓ k' ℓ'

/-- `B_R` occurs at `x`, where `ζ` is `ζ_x`. -/
def Bad {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (X : Sys) (lam ζ : ℂ) (x : Z2) (n : ℕ) : Prop :=
  MarkedAt T X lam ζ x n ∨ StackedAt T R ζ x n

end FinalRotors
