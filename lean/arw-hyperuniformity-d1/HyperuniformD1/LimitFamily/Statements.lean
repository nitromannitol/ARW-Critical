import ArwDensity.Defs
import ArwStacks.Sampler

/-!
The limiting family of response maps, for abstract scales: definitions and statements.

The form with abstract scales has two instances. The second needs three conclusions that come out of
the proof of the first, `anyPhase`, `inputCont` with `endSite`, and `normConv`. The part on paths
also uses two facts about the discrete systems from the same proof: `discRise` and `cutConv`.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-! ### The line with sources -/

/-- The interval of `m` sites: letter `true` steps right, `false` left, both ends go to sinks. -/
noncomputable def lineZ (m : ℕ) : Net (Fin m) (fun _ => Bool) where
  p _ := coin (1 / 2)
  head i a :=
    cond a (if h : i.1 + 1 < m then some ⟨i.1 + 1, h⟩ else none)
      (if i.1 = 0 then none else some ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩)

/-- Directions and bits at every site of `ℤ` and every index. -/
abbrev LineEnv : Type := (ℤ → ℤ → Bool) × (ℤ → ℤ → Bool)

/-- Fair directions, except that the arrow at index zero points left. -/
noncomputable def arrowPMF (k : ℤ) : PMF Bool := if k = 0 then PMF.pure false else coin (1 / 2)

/-- The law `P^L`: independent arrows as above and Bernoulli `λ/(1+λ)` bits. -/
noncomputable def lawLeft (lam : ℝ) : Measure LineEnv :=
  (Measure.infinitePi fun _ : ℤ => Measure.infinitePi fun k : ℤ => (arrowPMF k).toMeasure).prod
    (Measure.infinitePi fun _ : ℤ => Measure.infinitePi fun _ : ℤ =>
      (coin (lam / (1 + lam))).toMeasure)

/-- The balanced source of density `ρ` and phase `θ`. -/
noncomputable def balanced (ρ θ : ℝ) (i : ℤ) : ℤ := ⌊(i : ℝ) * ρ + θ⌋ - ⌊((i : ℝ) - 1) * ρ + θ⌋

/-- The stacks of the sites `u+1, ..., u+m`. -/
def restr (u : ℤ) (m : ℕ) (ω : LineEnv) : Env (fun _ : Fin m => Bool) :=
  (fun i k => ω.1 (u + 1 + i.1) k, fun i k => ω.2 (u + 1 + i.1) k)

/-- The signed departure counts of the least solution on the sites `u+1, ..., u+m`, with integer
inputs `a` at the left and `c` at the right and the balanced source of density `rhoC`. -/
noncomputable def sol (lam θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) : Fin m → ℤ :=
  (lineZ m).ysol (restr u m ω) fun i => balanced (rhoC 1 lam) θ (u + 1 + i.1)
    + (if i.1 = 0 then a else 0) + (if i.1 + 1 = m then c else 0)

/-- The two responses `(F, G)` of the sites `u+1, ..., u+m` to the integer inputs `a` at the left
and `c` at the right, with the balanced source of density `rhoC`. The empty interval passes the
inputs through. -/
noncomputable def resp (lam θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) : ℝ × ℝ :=
  if h : 0 < m then
    let y := sol lam θ ω u m a c
    ((a - count (ω.1 (u + 1)) {false} (y ⟨0, h⟩) : ℤ),
      (c - count (ω.1 (u + m)) {true} (y ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩) : ℤ))
  else ((a - c : ℤ), (c - a : ℤ))

/-- The larger absolute value of a pair of responses. -/
def bigger (p : ℝ × ℝ) : ℝ := max |p.1| |p.2|

/-- The residual at zero input of the sites `1, ..., m`. -/
noncomputable def errZero (lam θ : ℝ) (ω : LineEnv) (m : ℕ) : ℝ := bigger (resp lam θ ω 0 m 0 0)

/--
The norm `d(X) = inf {v > 0: E exp (X / v) <= 2}`, with a lower integral, so that no integrability
is presupposed. It is used only where the set is not empty.
-/
noncomputable def normExp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) : ℝ :=
  sInf {v : ℝ | 0 < v ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / v)) ∂μ ≤ 2}

/-! ### Scales -/

/-- Levels `j`, each with a spatial unit `n j`, response scales `Q j m` and a phase `θ j`. -/
structure Scales where
  n : ℕ → ℕ
  Q : ℕ → ℕ → ℝ
  θ : ℕ → ℝ

/-- The response unit at level `j`. -/
noncomputable def Scales.unit (S : Scales) (j : ℕ) : ℝ := S.Q j (S.n j)

/-- The input unit at level `j`. -/
noncomputable def Scales.inUnit (S : Scales) (j : ℕ) : ℝ := S.n j * S.unit j

/-- The hypotheses. `moment` says `d_m <= Q_m` without using the infimum. `norm` is weaker than
"the phase `θ j` attains `d_{n_j}`". -/
structure ScaleHyp (lam b B κ : ℝ) (q : ℝ → ℝ) (S : Scales) : Prop where
  lam_pos : 0 < lam
  b_pos : 0 < b
  b_le : b ≤ B
  B_lt : B < 1
  pos : ∀ j m, 1 ≤ m → 0 < S.Q j m
  ratio : ∀ j k m : ℕ, 1 ≤ k → k ≤ m →
    ((k : ℝ) / m) ^ B ≤ S.Q j k / S.Q j m ∧ S.Q j k / S.Q j m ≤ ((k : ℝ) / m) ^ b
  moment : ∀ j m, 1 ≤ m → ∀ θ : ℝ,
    ∫⁻ ω, ENNReal.ofReal (Real.exp (errZero lam θ ω m / S.Q j m)) ∂lawLeft lam ≤ 2
  n_top : Tendsto S.n atTop atTop
  low_top : Tendsto (fun j => S.Q j 1) atTop atTop
  conv : ∀ (m : ℕ → ℕ) (l : ℝ), 0 < l → Tendsto (fun j => (m j : ℝ) / S.n j) atTop (𝓝 l) →
    Tendsto (fun j => S.Q j (m j) / S.unit j) atTop (𝓝 (q l))
  norm : Tendsto (fun j => normExp (lawLeft lam) (fun ω => errZero lam (S.θ j) ω (S.n j))
    / S.unit j) atTop (𝓝 κ)

/-! ### The normalized discrete maps (the spatial interval `(x, y]`) -/

/-- An evaluation: a rational interval `(x, y]` and a real input pair `(a, c)`. -/
structure Eval where
  x : ℚ
  y : ℚ
  hxy : x < y
  a : ℝ
  c : ℝ

/-- Normalized responses at level `j`, phase `θ`, at the integer inputs `a`, `c`. -/
noncomputable def discAt (lam θ : ℝ) (S : Scales) (j : ℕ) (x y : ℚ) (a c : ℤ) (ω : LineEnv) :
    ℝ × ℝ :=
  let u : ℤ := ⌊(S.n j : ℚ) * x⌋
  let r := resp lam θ ω u (⌊(S.n j : ℚ) * y⌋ - u).toNat a c
  (r.1 / S.unit j, r.2 / S.unit j)

/-- Normalized responses at an evaluation. -/
noncomputable def disc (lam θ : ℝ) (S : Scales) (j : ℕ) (e : Eval) (ω : LineEnv) : ℝ × ℝ :=
  discAt lam θ S j e.x e.y ⌊S.inUnit j * e.a⌋ ⌊S.inUnit j * e.c⌋ ω

/-- A cut of the rational interval `(x, y]` at `w`, with a real input pair `(a, c)`. -/
structure CutAt where
  x : ℚ
  w : ℚ
  y : ℚ
  hxw : x < w
  hwy : w < y
  a : ℝ
  c : ℝ

/-- At level `j`: the cut input, that is the number of jumps arriving at the left portion from the
right, in input units, and the cut flux, that is the right response of the left portion, in response
units. The value `(0, 0)` is used only when one portion has no site. -/
noncomputable def discCut (lam θ : ℝ) (S : Scales) (j : ℕ) (g : CutAt) (ω : LineEnv) : ℝ × ℝ :=
  let u : ℤ := ⌊(S.n j : ℚ) * g.x⌋
  let k : ℕ := (⌊(S.n j : ℚ) * g.w⌋ - u).toNat
  let m : ℕ := (⌊(S.n j : ℚ) * g.y⌋ - u).toNat
  if h : 0 < k ∧ k < m then
    let y := sol lam θ ω u m ⌊S.inUnit j * g.a⌋ ⌊S.inUnit j * g.c⌋
    let s : ℤ := count (ω.1 (u + k + 1)) {false} (y ⟨k, h.2⟩)
    let r : ℤ := count (ω.1 (u + k)) {true} (y ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) h.2⟩)
    ((s : ℝ) / S.inUnit j, ((s - r : ℤ) : ℝ) / S.unit j)
  else (0, 0)

/-! ### The limit -/

section Limit

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ)
  (R : ℚ → ℚ → ℚ → ℝ → ℝ → Ω → ℝ)

/-- Both limiting responses at an evaluation. -/
def val (e : Eval) (ω : Ω) : ℝ × ℝ := (F e.x e.y e.a e.c ω, G e.x e.y e.a e.c ω)

/-- The residual pair `(U, V)` on `(x, y]`. -/
noncomputable def resid (x y : ℚ) (a c : ℝ) (ω : Ω) : ℝ × ℝ :=
  (F x y a c ω - (a - c) / (y - x), G x y a c ω - (c - a) / (y - x))

/--
The properties of the limiting family, together with its relation to the discrete maps along the
subsequence `φ`. `R x w y a c` is the limiting cut input.
-/
structure IsLimitFamily (lam κ : ℝ) (q : ℝ → ℝ) (S : Scales) (φ : ℕ → ℕ) : Prop where
  measF : ∀ x y, x < y → Measurable fun z : (ℝ × ℝ) × Ω => F x y z.1.1 z.1.2 z.2
  measG : ∀ x y, x < y → Measurable fun z : (ℝ × ℝ) × Ω => G x y z.1.1 z.1.2 z.2
  /-- Convergence in finite-dimensional law, to the same limit for every choice of phases. -/
  anyPhase : ∀ θ : ℕ → ℝ, ∀ (k : ℕ) (e : Fin k → Eval)
    (f : BoundedContinuousFunction (Fin k → ℝ × ℝ) ℝ),
    Tendsto (fun j => ∫ ω, f (fun i => disc lam (θ (φ j)) S (φ j) (e i) ω) ∂lawLeft lam) atTop
      (𝓝 (∫ ω, f (fun i => val F G (e i) ω) ∂P))
  /-- Inputs that tend to `(α, γ)` in input units may be replaced by `(α, γ)`. -/
  inputCont : ∀ (x y : ℚ), x < y → ∀ (α γ : ℝ) (a c : ℕ → ℤ),
    Tendsto (fun j => (a j : ℝ) / S.inUnit j) atTop (𝓝 α) →
    Tendsto (fun j => (c j : ℝ) / S.inUnit j) atTop (𝓝 γ) → ∀ (θ : ℕ → ℝ) (ε : ℝ), 0 < ε →
    Tendsto (fun j => lawLeft lam {ω | ε < bigger
      (discAt lam (θ (φ j)) S (φ j) x y (a (φ j)) (c (φ j)) ω
        - discAt lam (θ (φ j)) S (φ j) x y ⌊S.inUnit (φ j) * α⌋ ⌊S.inUnit (φ j) * γ⌋ ω)})
      atTop (𝓝 0)
  /-- One more site at either end changes the normalized responses by `o_P(1)`. -/
  endSite : ∀ (u : ℕ → ℤ) (m : ℕ → ℕ) (l : ℝ), 0 < l →
    Tendsto (fun j => (m j : ℝ) / S.n j) atTop (𝓝 l) → ∀ (α γ : ℝ) (θ : ℕ → ℝ) (ε : ℝ), 0 < ε →
    ∀ d ∈ [(0 : ℤ), 1],
    Tendsto (fun j => lawLeft lam {ω | ε < bigger
      (resp lam (θ (φ j)) ω (u (φ j) - d) (m (φ j) + 1)
          ⌊S.inUnit (φ j) * α⌋ ⌊S.inUnit (φ j) * γ⌋
        - resp lam (θ (φ j)) ω (u (φ j)) (m (φ j))
          ⌊S.inUnit (φ j) * α⌋ ⌊S.inUnit (φ j) * γ⌋) / S.unit (φ j)}) atTop (𝓝 0)
  /-- The largest norm at length `m j` converges to the norm of the limit at length `l`. -/
  normConv : ∀ (l : ℚ), 0 < l → ∀ (m : ℕ → ℕ),
    Tendsto (fun j => (m j : ℝ) / S.n j) atTop (𝓝 (l : ℝ)) →
    Tendsto (fun j => (⨆ θ : ℝ, normExp (lawLeft lam) (fun ω => errZero lam θ ω (m (φ j))))
      / S.unit (φ j)) atTop (𝓝 (normExp P fun ω => bigger (F 0 l 0 0 ω, G 0 l 0 0 ω)))
  /-- Invariance under rational spatial translation. -/
  shift : ∀ (r : ℚ) (k : ℕ) (e : Fin k → Eval),
    P.map (fun ω i => val F G ⟨(e i).x + r, (e i).y + r, add_lt_add_left (e i).hxy r,
      (e i).a, (e i).c⟩ ω) = P.map (fun ω i => val F G (e i) ω)
  /-- Disjoint spatial regions, each with all its rational subintervals, are independent. -/
  indep : ∀ (k : ℕ) (p : Fin (k + 1) → ℚ), StrictMono p →
    iIndepFun (fun (i : Fin k) (ω : Ω)
      (s : {s : ℚ × ℚ // p i.castSucc ≤ s.1 ∧ s.1 < s.2 ∧ s.2 ≤ p i.succ}) (a c : ℝ) =>
      (F s.1.1 s.1.2 a c ω, G s.1.1 s.1.2 a c ω)) P
  /-- The residual field is invariant under all real translations of the inputs. -/
  inputShift : ∀ (x y : ℚ), x < y → ∀ α γ : ℝ,
    P.map (fun ω (p : ℝ × ℝ) => resid F G x y (p.1 + α) (p.2 + γ) ω)
      = P.map (fun ω (p : ℝ × ℝ) => resid F G x y p.1 p.2 ω)
  moment : ∀ (x y : ℚ), x < y → ∀ a c : ℝ,
    ∫⁻ ω, ENNReal.ofReal (Real.exp (bigger (resid F G x y a c ω) / q (y - x))) ∂P ≤ 2
  allMoments : ∀ M : ℝ, ∃ C : ℝ≥0, ∀ (x y : ℚ), x < y → ∀ a c : ℝ,
    ∫⁻ ω, ENNReal.ofReal (Real.exp (M * bigger (resid F G x y a c ω) / q (y - x))) ∂P ≤ C
  boxTail : ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℚ), x < y → ∀ a₀ c₀ t : ℝ, 1 ≤ t →
    P {ω | ∃ a c : ℝ, |a - a₀| ≤ (y - x) * q (y - x) ∧ |c - c₀| ≤ (y - x) * q (y - x) ∧
      C * t * q (y - x) < bigger (resid F G x y a c ω)} ≤ ENNReal.ofReal (Real.exp (-t))
  /-- Upper semicontinuity. -/
  usc : ∀ (x y : ℚ), x < y → ∀ᵐ ω ∂P,
    UpperSemicontinuous (fun p : ℝ × ℝ => F x y p.1 p.2 ω) ∧
    UpperSemicontinuous (fun p : ℝ × ℝ => G x y p.1 p.2 ω)
  /-- Values are limits from strictly below in both inputs. -/
  fromBelow : ∀ (x y : ℚ), x < y → ∀ᵐ ω ∂P, ∀ a c : ℝ,
    Tendsto (fun p : ℝ × ℝ => (F x y p.1 p.2 ω, G x y p.1 p.2 ω)) (𝓝[Set.Iio a ×ˢ Set.Iio c] (a, c))
      (𝓝 (F x y a c ω, G x y a c ω))
  opposite : ∀ (x y : ℚ), x < y → ∀ᵐ ω ∂P,
    (∀ a, Antitone fun c => F x y a c ω) ∧ (∀ c, Antitone fun a => G x y a c ω)
  /-- Positive increases are uniformly small on compact sets. -/
  smallRise : ∀ (x y : ℚ), x < y → ∀ᵐ ω ∂P, ∀ M ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ p p' : ℝ × ℝ, |p.1| ≤ M → |p.2| ≤ M → |p'.1| ≤ M → |p'.2| ≤ M → p ≤ p' →
      p'.1 - p.1 ≤ δ → p'.2 - p.2 ≤ δ →
      F x y p'.1 p'.2 ω - F x y p.1 p.2 ω ≤ ε ∧ G x y p'.1 p'.2 ω - G x y p.1 p.2 ω ≤ ε
  contAt : ∀ (x y : ℚ), x < y → ∀ a c : ℝ, ∀ᵐ ω ∂P,
    ContinuousAt (fun p : ℝ × ℝ => (F x y p.1 p.2 ω, G x y p.1 p.2 ω)) (a, c)
  /-- On a line with one deterministic input, limits from below in the other input. -/
  lineLeft : ∀ (x y : ℚ), x < y → ∀ a : ℝ, ∀ᵐ ω ∂P, ∀ c : ℝ,
    Tendsto (fun c' => (F x y a c' ω, G x y a c' ω)) (𝓝[<] c) (𝓝 (F x y a c ω, G x y a c ω))
  lineRight : ∀ (x y : ℚ), x < y → ∀ c : ℝ, ∀ᵐ ω ∂P, ∀ a : ℝ,
    Tendsto (fun a' => (F x y a' c ω, G x y a' c ω)) (𝓝[<] a) (𝓝 (F x y a c ω, G x y a c ω))
  measR : ∀ (x w y : ℚ), x < w → w < y → ∀ a c : ℝ, Measurable (R x w y a c)
  /-- The cut identity: `R` is the first crossing of `H + J`. -/
  cut : ∀ (x w y : ℚ), x < w → w < y → ∀ a c : ℝ, ∀ᵐ ω ∂P,
    IsGLB {s : ℝ | 0 ≤ G x w a s ω + F w y s c ω} (R x w y a c ω) ∧
    G x w a (R x w y a c ω) ω + F w y (R x w y a c ω) c ω = 0 ∧
    F x y a c ω = F x w a (R x w y a c ω) ω ∧ G x y a c ω = G w y (R x w y a c ω) c ω ∧
    ContinuousAt (fun s => F x w a s ω) (R x w y a c ω) ∧
    ContinuousAt (fun s => G w y s c ω) (R x w y a c ω)
  /--
The discrete cut inputs and cut fluxes converge in law, jointly with the maps, to the first crossing
and to the right response of the left portion there.
-/
  cutConv : ∀ (k k' : ℕ) (e : Fin k → Eval) (g : Fin k' → CutAt)
    (f : BoundedContinuousFunction ((Fin k → ℝ × ℝ) × (Fin k' → ℝ × ℝ)) ℝ),
    Tendsto (fun j => ∫ ω, f (fun i => disc lam (S.θ (φ j)) S (φ j) (e i) ω,
        fun i => discCut lam (S.θ (φ j)) S (φ j) (g i) ω) ∂lawLeft lam) atTop
      (𝓝 (∫ ω, f (fun i => val F G (e i) ω, fun i =>
        (R (g i).x (g i).w (g i).y (g i).a (g i).c ω,
          G (g i).x (g i).w (g i).a (R (g i).x (g i).w (g i).y (g i).a (g i).c ω) ω)) ∂P))
  /--
Uniformly small positive increases of the discrete maps: over all ordered integer inputs in a
compact box at once.
-/
  discRise : ∀ (x y : ℚ), x < y → ∀ (θ : ℕ → ℝ) (M ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ j in atTop, lawLeft lam {ω | ∃ a c a' c' : ℤ,
      |(a : ℝ)| ≤ M * S.inUnit (φ j) ∧ |(c : ℝ)| ≤ M * S.inUnit (φ j) ∧
      |(a' : ℝ)| ≤ M * S.inUnit (φ j) ∧ |(c' : ℝ)| ≤ M * S.inUnit (φ j) ∧
      a ≤ a' ∧ c ≤ c' ∧ (a' : ℝ) - a ≤ δ * S.inUnit (φ j) ∧
      (c' : ℝ) - c ≤ δ * S.inUnit (φ j) ∧
      (ε < (discAt lam (θ (φ j)) S (φ j) x y a' c' ω).1
          - (discAt lam (θ (φ j)) S (φ j) x y a c ω).1 ∨
        ε < (discAt lam (θ (φ j)) S (φ j) x y a' c' ω).2
          - (discAt lam (θ (φ j)) S (φ j) x y a c ω).2)} ≤ ENNReal.ofReal ε
  lengthOne : normExp P (fun ω => bigger (F 0 1 0 0 ω, G 0 1 0 0 ω)) = κ
  random : 0 < κ → ∃ e : Eval, ¬ ∃ v : ℝ × ℝ, ∀ᵐ ω ∂P, val F G e ω = v

end Limit

/-- The limiting-family proposition for abstract scales. -/
def LimitFamily : Prop :=
  ∀ (lam b B κ : ℝ) (q : ℝ → ℝ) (S : Scales), ScaleHyp lam b B κ q S →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
        ∃ (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (R : ℚ → ℚ → ℚ → ℝ → ℝ → Ω → ℝ),
          IsLimitFamily P F G R lam κ q S φ

end ArwHyper
