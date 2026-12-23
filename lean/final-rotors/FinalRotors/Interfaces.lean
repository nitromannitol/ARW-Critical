/-
Symmetry in final rotors, o(n): the statements that join the stages of the proof, the parts of the junction
step, the basic facts of a disk and the lemmas inside the pairing. Only definitions and `def ... : Prop`; the
one theorem, `refsExist_of`, puts four of these statements together.

The statements:
  `torusCovariant`                    the torus proposition
  `midpointExists`                    the midpoint construction
  `uniformBounds`, `midpointBounds`   the uniform bounds; with the midpoint construction they give `RefsExist`
  `lemCenter`                         the centre lemma
  `costAverage`                       the cost average lemma
  `cost1`, `cost2`                    the two cost estimates
  `corBad`                            the bad-site bound
  `halfError`                         the half error lemma
  `wOf`, `wPassage`, `PassAgree`      the passage between windows
-/
import FinalRotors.R0
import FinalRotors.J2

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

/-! ### The torus proposition, with the covariance of the current fields -/

/-- For the current fields: translation by `y` moves a label by `m ȳ`, and labels that differ by an
element of `q̄ℤ[i]` give the same field. The uniform bounds use this. No covariance of the rotor fields
is asked: that serves the transfer step only. -/
structure FieldsCovariant {q m : Z2} (T : TorusFields q m) : Prop where
  shift_E : ∀ k y i x, T.E0 k i (x + y) = T.E0 (k + mulG m ![y 0, -y 1]) i x
  shift_al : ∀ ℓ y i x, T.al0 ℓ i (x + y) = T.al0 (ℓ + mulG m ![y 0, -y 1]) i x
  per_E : ∀ k b, T.E0 (k + mulG ![q 0, -q 1] b) = T.E0 k
  per_al : ∀ ℓ b, T.al0 (ℓ + mulG ![q 0, -q 1] b) = T.al0 ℓ

/-- The torus proposition. -/
def torusCovariant : Prop :=
  ∀ q m : Z2, 5 ≤ ‖toC q‖ → IsCoprime (gi m) (star (gi q)) → ∃ T : TorusFields q m, FieldsCovariant T

/-! ### The midpoint construction -/

/-- A tight arc of the medial lattice for the rotor field `t`: around `x`, from the midpoint in direction `d`
to the next one clockwise, unless the arrow of `x` is `d` (that arc has slack one). -/
def TightArc (t : Z2 → Fin 4) (a b : MidPos) : Prop :=
  ∃ x d, t x ≠ d ∧ a = mpos x d ∧ b = mpos x (d - 1)

/-- For the pairs `(k0, ℓ)` and `(k0 + e_j, ℓ)`, from every midpoint a tight
path reaches the cycle that carries the unit change. -/
def TightToChange {q m : Z2} (T : TorusFields q m) (R : RotorFields T) : Prop :=
  ∀ (k0 ℓ k : Z2) (j : Fin 2), (k = k0 ∨ k = k0 + unitStep j) → Compatible k0 ℓ → Compatible (k0 + unitStep j) ℓ →
    ∀ cyc : TorusCycle q (-unitStep j),
      (∀ i x, T.E0 (k0 + unitStep j) i x + constField (-(toC (unitStep j)) / (starRingEnd ℂ) (toC q)) i x
        - T.E0 k0 i x = cyc.flow i x) →
      ∀ x d, ∃ y, Relation.ReflTransGen (TightArc (R.Ta k ℓ)) (mpos x d) y ∧
        ∃ (n : ℕ) (z : Z2), y.1 = (mpos (cyc.x n) (cyc.d n)).1 + 2 • mulG q z

/-- The midpoint construction exists. -/
def midpointExists : Prop :=
  ∀ q m : Z2, 5 ≤ ‖toC q‖ → IsCoprime (gi m) (star (gi q)) → ∀ T : TorusFields q m,
    ∃ R : RotorFields T, TightToChange T R

/-! ### The uniform bounds and the increments of the rotor potentials -/

/-- The part of `UniformRefs` that speaks of the current fields: the uniform bounds. -/
structure FieldBounds (C : ℝ) {q m : Z2} (T : TorusFields q m) : Prop where
  stream : ∀ k j H H', IsStream q (T.E0 k) H → IsStream q (T.E0 (k + unitStep j)) H' → ∀ f, |H' f - H f| ≤ C
  pot : ∀ ℓ j P P', IsPot q (T.al0 ℓ) P → IsPot q (T.al0 (ℓ + unitStep j)) P' → ∀ x, |P' x - P x| ≤ C
  cycle_E : ∀ (k : Z2) (j : Fin 2) (c : TorusCycle q (-unitStep j)),
    (∀ i x, T.E0 (k + unitStep j) i x + constField (-(toC (unitStep j)) / (starRingEnd ℂ) (toC q)) i x
      - T.E0 k i x = c.flow i x) → ShortCycle C c
  cycle_al : ∀ (ℓ : Z2) (j : Fin 2) (c : TorusCycle q (mulG ![0, 1] (unitStep j))),
    (∀ i x, dualRot (fun i x => T.al0 (ℓ + unitStep j) i x
      + constField (toC (unitStep j) / (starRingEnd ℂ) (toC q)) i x - T.al0 ℓ i x) i x = c.flow i x) → ShortCycle C c

/-- The uniform bounds. -/
def uniformBounds : Prop :=
  ∀ c0 : ℝ, 0 < c0 → ∃ Cf : ℝ, ∀ q m : Z2, 5 ≤ ‖toC q‖ → IsCoprime (gi m) (star (gi q)) → Dioph c0 q m →
    ∀ T : TorusFields q m, FieldsCovariant T → FieldBounds Cf T

/-- The last sentence of the midpoint construction. -/
def midpointBounds : Prop :=
  ∀ c0 Cf : ℝ, 0 < c0 → ∃ Cv : ℝ, ∀ q m : Z2, 5 ≤ ‖toC q‖ → IsCoprime (gi m) (star (gi q)) → Dioph c0 q m →
    ∀ (T : TorusFields q m) (R : RotorFields T), FieldBounds Cf T → TightToChange T R →
      (∀ k ℓ j, Compatible k ℓ → Compatible (k + unitStep j) ℓ → ∀ x, |R.V (k + unitStep j) ℓ x - R.V k ℓ x| ≤ Cv) ∧
      (∀ k ℓ j, Compatible k ℓ → Compatible k (ℓ + unitStep j) → ∀ x, |R.V k (ℓ + unitStep j) x - R.V k ℓ x| ≤ Cv)

theorem refsExist_of (h1 : torusCovariant) (h2 : midpointExists) (h3 : uniformBounds) (h4 : midpointBounds) :
    ∀ c0 : ℝ, 0 < c0 → ∃ Cu : ℝ, RefsExist c0 Cu := by
  intro c0 hc0
  obtain ⟨Cf, hCf⟩ := h3 c0 hc0
  obtain ⟨Cv, hCv⟩ := h4 c0 Cf hc0
  refine ⟨max Cf Cv, 1, 0, one_pos, fun one σ _ _ lam q m hA _ => ?_⟩
  obtain ⟨h5, hco, -, -, -, hD⟩ := hA
  obtain ⟨T, hT⟩ := h1 q m h5 hco
  obtain ⟨R, hR⟩ := h2 q m h5 hco T
  have hF := hCf q m h5 hco hD T hT
  obtain ⟨hk, hl⟩ := hCv q m h5 hco hD T R hF hR
  have short : ∀ {h : Z2} (c : TorusCycle q h), ShortCycle Cf c → ShortCycle (max Cf Cv) c :=
    fun c hc n l hl => (hc n l hl).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  exact ⟨T, R,
    { stream := fun k j H H' a b f => (hF.stream k j H H' a b f).trans (le_max_left _ _)
      pot := fun ℓ j P P' a b x => (hF.pot ℓ j P P' a b x).trans (le_max_left _ _)
      rot_k := fun k ℓ j a b x => (hk k ℓ j a b x).trans (le_max_right _ _)
      rot_l := fun k ℓ j a b x => (hl k ℓ j a b x).trans (le_max_right _ _)
      cycle_E := fun k j c hc => short c (hF.cycle_E k j c hc)
      cycle_al := fun ℓ j c hc => short c (hF.cycle_al ℓ j c hc) }⟩

/-! ### The centre lemma -/

/-- The uniform average over the sites of a finite set. -/
noncomputable def avgOn (Ω : Set Z2) (f : Z2 → ℝ) : ℝ := (∑ᶠ x ∈ Ω, f x) / Ω.ncard

/-- `E · α` at `x`: the two positive components, with `α = η - E`. -/
noncomputable def pairingDot (X : Sys) (x : Z2) : ℝ := ∑ i, X.E i x * (X.η i x - X.E i x)

/-- `E ⋄ rf` at `x`, with `rf = p(T) - E/2`. -/
noncomputable def pairingStack (X : Sys) (x : Z2) : ℝ :=
  ∑ d : Fin 4, stepVal X.E x d * (pdir d (X.arrow x) - stepVal X.E x d / 2)

def lemCenter : Prop :=
  ∀ Cs : ℝ, ∃ C r₀ : ℝ, ∀ (n : ℕ) (A : Set (Fin 2 → ℤ)) (u : (Fin 2 → ℤ) → ℕ),
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u → ∀ r : ℝ, r = Real.sqrt (n / Real.pi) → r₀ ≤ r →
    ∀ z : ℂ, Ann r z → Region A u (boxAt (r * z) (20 * S0 r ^ 2)) → Shift Cs (S0 r) (lamOf z) →
    ∀ η η' : Fin 2 → AlignedRotor.Z2 → ℝ,
      IsEta (fun x => (u x : ℤ)) (boxAt (r * z) (20 * S0 r ^ 2)) η →
      IsEta (fun x => (rotCount A u x : ℤ)) (boxAt (r * z) (20 * S0 r ^ 2)) η' →
    ∃ m0 : ℂ, ‖m0‖ ≤ (r ^ ((1 : ℝ) / 10 ^ 6)) ^ 3 ∧ ∀ j ∈ ({1, 2, 4, 8} : Finset ℕ),
      (|avgOn (boxAt (r * z) (j * S0 r)) (pairingDot (trueSys (fun x => (u x : ℤ)) r z m0 η))|
        + |avgOn (boxAt (r * z) (j * S0 r)) (pairingStack (trueSys (fun x => (u x : ℤ)) r z m0 η))|
          ≤ C * S0 r ^ (-((1 : ℝ) / 8))) ∧
      (|avgOn (boxAt (r * z) (j * S0 r)) (pairingDot (trueSys (fun x => (rotCount A u x : ℤ)) r z m0 η'))|
        + |avgOn (boxAt (r * z) (j * S0 r)) (pairingStack (trueSys (fun x => (rotCount A u x : ℤ)) r z m0 η'))|
          ≤ C * S0 r ^ (-((1 : ℝ) / 8)))

/-! ### Sections 6-8: the common premises -/

/-- For small `σ` and a large period, at a good approximation with reference fields that satisfy the bounds.
Constants named outside this do not depend on `σ` or on the period. -/
def ForLargePeriods (c0 Cu : ℝ)
    (P : ∀ (_σ : ℝ) (_one : Bool) (_lam : ℂ) (q m : Z2) (T : TorusFields q m), RotorFields T → Prop) : Prop :=
  ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∃ Q₀ : ℝ, ∀ (one : Bool) (lam : ℂ) (q m : Z2),
    Approx one σ c0 lam q m → Q₀ ≤ ‖toC q‖ →
    ∀ (T : TorusFields q m) (R : RotorFields T), UniformRefs Cu T R → P σ one lam q m T R

/-! ### The cost average lemma -/

/-- The compatible pairs, the references. -/
abbrev Ref : Type := {a : Z2 × Z2 // Compatible a.1 a.2}

/-- `m_s`, the second moment of `K_s`. -/
noncomputable def msec (Cst σ : ℝ) (s : Scale) : ℝ := ∫ u : ℂ, ‖u‖ ^ 2 * kern Cst σ s u

/-- Within `2σ` of where the nearest index of `k` or of `ℓ` changes. -/
def NearWall (σ : ℝ) (ζ : ℂ) : Prop := ∃ n : ℤ, |ζ.re - n / 2| ≤ 2 * σ ∨ |ζ.im - n / 2| ≤ 2 * σ

def costAverage : Prop :=
  ∀ c0 Cu Cst : ℝ, 0 < c0 → 0 ≤ Cst → ∃ K : ℝ, ForLargePeriods c0 Cu fun σ one lam q _ T R =>
    ∀ (θ c : ℂ) (L : ℝ), ‖toC q‖ ≤ L →
      (σ ^ (-(6 : ℝ)) * ‖toC q‖ ≤ L → ∀ s : Scale,
        |(CsumOf T Cst σ s one lam θ (fun ζ x a b => pairF T ζ x a.1 a.2 b.1 b.2) (boxAt c L)).toReal
            / (boxAt c L).ncard - msec Cst σ s / NN q| ≤ K * σ ^ 2 / NN q ∧
        |(CsumOf T Cst σ s one lam θ (fun ζ x a b => pairS T R ζ x a.1 a.2 b.1 b.2) (boxAt c L)).toReal
            / (boxAt c L).ncard - msec Cst σ s / NN q| ≤ K * σ ^ 2 / NN q) ∧
      (∑' x : boxAt c L, ∑' ab : Ref × Ref, ENNReal.ofReal
          (Wtail (1 / 32) (zetaAt T lam θ x.1) (toC ab.1.1.1) * Wtail (1 / 32) (zetaAt T lam θ x.1) (toC ab.2.1.1)
            * pairF T (zetaAt T lam θ x.1) x.1 ab.1.1.1 ab.1.1.2 ab.2.1.1 ab.2.1.2)
        ≤ ENNReal.ofReal (K * (boxAt c L).ncard / NN q)) ∧
      (∑' x : boxAt c L, ∑' ab : Ref × Ref, ENNReal.ofReal
          (Wtail (1 / 32) (zetaAt T lam θ x.1) (toC ab.1.1.1) * Wtail (1 / 32) (zetaAt T lam θ x.1) (toC ab.2.1.1)
            * pairS T R (zetaAt T lam θ x.1) x.1 ab.1.1.1 ab.1.1.2 ab.2.1.1 ab.2.1.2)
        ≤ ENNReal.ofReal (K * (boxAt c L).ncard / NN q)) ∧
      (σ ^ (-(6 : ℝ)) * ‖toC q‖ ≤ L →
        (({x | x ∈ boxAt c L ∧ NearWall σ (zetaAt T lam θ x)}.ncard : ℝ) ≤ K * σ * (boxAt c L).ncard))

/-! ### The first cost estimate -/

/-- `C` is the constant of the trial potential lemma, which does not depend on `C_*`. -/
def cost1 : Prop :=
  ∀ c0 Cu C : ℝ, 0 < c0 → ∃ Cst₀ : ℝ, ∀ Cst : ℝ, Cst₀ ≤ Cst → 0 ≤ Cst → ∃ K : ℝ,
    ForLargePeriods c0 Cu fun σ one lam q _ T R =>
      ∀ (θ c : ℂ) (L : ℝ), ‖toC q‖ ≤ L → ∀ X : Sys, IsSystem (boxAt c (L + 2)) lam θ X →
      ∀ Ω : Finset Z2, (Ω : Set Z2) ⊆ boxAt c L → ∀ s : Scale, (s = .sharp ∨ s = .thirtytwo) →
      ∀ F : TrialFields T R Cst σ C s one lam θ,
        |(DsumOf T Cst σ s one lam θ (fun ζ x k ℓ => lossF T X lam ζ x k ℓ) Ω).toReal
          - (CsumOf T Cst σ s one lam θ (fun ζ x a b => pairF T ζ x a.1 a.2 b.1 b.2) Ω).toReal
          - F.TsumF X Ω|
        ≤ K * σ ^ 2 * ((DsumOf T Cst σ .thirtytwo one lam θ (fun ζ x k ℓ => lossF T X lam ζ x k ℓ) Ω).toReal
            + (boxAt c L).ncard / NN q)

/-! ### The bad-site bound -/

/-- `B⁺` is the square of side `L + 2 C₁ |q|`; the system lives one step further out. -/
def corBad : Prop :=
  ∀ c0 Cu : ℝ, 0 < c0 → ∃ (K C1 : ℝ) (p : ℕ), 0 ≤ C1 ∧ ForLargePeriods c0 Cu fun σ one lam q _ T R =>
    ∀ (Cst : ℝ) (θ c : ℂ) (L : ℝ), ‖toC q‖ ≤ L → ∀ X : Sys, IsSystem (boxAt c (L + 2 * C1 * ‖toC q‖ + 2)) lam θ X →
    ∀ n : ℕ,
      (({x | x ∈ boxAt c L ∧ Bad T R X lam (zetaAt T lam θ x) x n}.ncard : ℝ))
      ≤ K * (1 + n) ^ p * Real.exp (n / 32)
        * ((DsumOf T Cst σ .thirtytwo one lam θ (fun ζ x k ℓ => lossF T X lam ζ x k ℓ)
              (boxAt c (L + 2 * C1 * ‖toC q‖))).toReal + (boxAt c L).ncard / NN q)

/-! ### The half error lemma, and the second cost estimate -/

/-- `Ẽ`: the weighted mean of the unshifted reference currents at `x`. -/
noncomputable def Etil {q m : Z2} (T : TorusFields q m) (Cst σ : ℝ) (s : Scale) (one : Bool) (ζ : ℂ) (x : Z2)
    (d : Fin 4) : ℝ :=
  ∑' a : Z2 × Z2, wt_a Cst σ s one ζ a.1 a.2 * stepVal (T.E ζ a.1) x d

/-- `rf̃`. -/
noncomputable def rftil {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (Cst σ : ℝ) (s : Scale) (one : Bool)
    (ζ : ℂ) (x : Z2) (d : Fin 4) : ℝ :=
  ∑' a : Z2 × Z2, wt_a Cst σ s one ζ a.1 a.2 * (pdir d (R.Ta a.1 a.2 x) - stepVal (T.E ζ a.1) x d / 2)

def halfError : Prop :=
  ∀ c0 Cu C : ℝ, 0 < c0 → ∃ Cst₀ : ℝ, ∀ Cst : ℝ, Cst₀ ≤ Cst → 0 ≤ Cst → ∃ K C1 : ℝ, 0 ≤ C1 ∧
    ForLargePeriods c0 Cu fun σ one lam q _ T R =>
      ∀ (θ c : ℂ) (L : ℝ), ‖toC q‖ ≤ L → ∀ X : Sys, IsSystem (boxAt c (L + 2 * C1 * ‖toC q‖ + 2)) lam θ X →
      ∀ Ω : Finset Z2, (Ω : Set Z2) ⊆ boxAt c L → ∀ s : Scale, (s = .sharp ∨ s = .one) →
      ∀ F : TrialFields T R Cst σ C s one lam θ,
        (∑ x ∈ Ω,
          (|∑ d : Fin 4, (stepVal X.E x d - Etil T Cst σ s one (zetaAt T lam θ x) x d)
                * (F.rft x d - rftil T R Cst σ s one (zetaAt T lam θ x) x d)|
            + |∑ d : Fin 4, (stepVal F.Et x d - Etil T Cst σ s one (zetaAt T lam θ x) x d)
                * ((pdir d (X.arrow x) - stepVal X.E x d / 2) - rftil T R Cst σ s one (zetaAt T lam θ x) x d)|
            + |∑ d : Fin 4, (stepVal F.Et x d - Etil T Cst σ s one (zetaAt T lam θ x) x d)
                * (F.rft x d - rftil T R Cst σ s one (zetaAt T lam θ x) x d)|))
        ≤ K * σ ^ 2 * ((DsumOf T Cst σ .one one lam θ (fun ζ x k ℓ => lossS T R X lam ζ x k ℓ) Ω).toReal
            + (DsumOf T Cst σ .thirtytwo one lam θ (fun ζ x k ℓ => lossF T X lam ζ x k ℓ)
                (boxAt c (L + 2 * C1 * ‖toC q‖))).toReal
            + (boxAt c L).ncard / NN q)

def cost2 : Prop :=
  ∀ c0 Cu C : ℝ, 0 < c0 → ∃ Cst₀ : ℝ, ∀ Cst : ℝ, Cst₀ ≤ Cst → 0 ≤ Cst → ∃ K C1 : ℝ, 0 ≤ C1 ∧
    ForLargePeriods c0 Cu fun σ one lam q _ T R =>
      ∀ (θ c : ℂ) (L : ℝ), ‖toC q‖ ≤ L → ∀ X : Sys, IsSystem (boxAt c (L + 2 * C1 * ‖toC q‖ + 2)) lam θ X →
      ∀ Ω : Finset Z2, (Ω : Set Z2) ⊆ boxAt c L → ∀ s : Scale, (s = .sharp ∨ s = .one) →
      ∀ F : TrialFields T R Cst σ C s one lam θ,
        |(DsumOf T Cst σ s one lam θ (fun ζ x k ℓ => lossS T R X lam ζ x k ℓ) Ω).toReal
          - (CsumOf T Cst σ s one lam θ (fun ζ x a b => pairS T R ζ x a.1 a.2 b.1 b.2) Ω).toReal
          - F.TsumS X Ω|
        ≤ K * σ ^ 2 * ((DsumOf T Cst σ .one one lam θ (fun ζ x k ℓ => lossS T R X lam ζ x k ℓ) Ω).toReal
            + (DsumOf T Cst σ .thirtytwo one lam θ (fun ζ x k ℓ => lossF T X lam ζ x k ℓ)
                (boxAt c (L + 2 * C1 * ‖toC q‖))).toReal
            + (boxAt c L).ncard / NN q)

/-! ### The function `w` -/

/-- `w(y + d/2) = k_d(y)` for the counts `u` and `v`. -/
def wOf (u v : Z2 → ℤ) (y : Z2) (d : Fin 4) : ℤ := dep d (v y) - dep d (u y)

/-- Where the two systems have the same current and no stack loss against two references, `w` is orthogonal to
the difference of the two reference currents. On a passage of a unit change this says that `w` takes the same
value at the two midpoints. -/
def wPassage : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m) (R : RotorFields T) (u v : Z2 → ℤ) (E η η' : Fin 2 → Z2 → ℝ) (lam ζ : ℂ)
    (y k ℓ k' ℓ' : Z2), divg E y = 0 →
    lossS T R ⟨E, η, fun x => topDir (u x)⟩ lam ζ y k ℓ = 0 →
    lossS T R ⟨E, η', fun x => topDir (v x)⟩ lam ζ y k ℓ = 0 →
    lossS T R ⟨E, η, fun x => topDir (u x)⟩ lam ζ y k' ℓ' = 0 →
    lossS T R ⟨E, η', fun x => topDir (v x)⟩ lam ζ y k' ℓ' = 0 →
    ∑ d : Fin 4, (stepVal (T.E ζ k') y d - stepVal (T.E ζ k) y d) * (wOf u v y d : ℝ) = 0

/-!
### The lines

What is done with them, up to the finite set of faces that `eq_of_faces` (X1.lean) takes, is stated with
the statements on the level lines. -/

/-- `w` takes the same value on the two edges of every passage of a lift of `c` through a site of `W`; this is
what `wPassage` gives when `c` carries a unit change. -/
def PassAgree {q h : Z2} (W : Set Z2) (w : Z2 → Fin 4 → ℤ) (c : TorusCycle q h) : Prop :=
  ∀ (n : ℕ) (z : Z2), c.x (n + 1) + mulG q z ∈ W →
    w (c.x (n + 1) + mulG q z) (c.d n + 2) = w (c.x (n + 1) + mulG q z) (c.d (n + 1))

/-!
### The data of the disk lemma from the fields

The third system is the true one or a third reference. `A` is it minus the reference of `k0`, `Ct` the unit
change from `k0` to `k1`, `η0`, `η1` the orientations of `(k0, ℓ)`, `(k1, ℓ)`. -/

/-- `η` of a reference; the parameter cancels. -/
noncomputable def etaRef {q m : Z2} (T : TorusFields q m) (k ℓ : Z2) : Fin 2 → Z2 → ℝ := fun i x =>
  T.E0 k i x + T.al0 ℓ i x + constField ((toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q)) i x

/-- `C = E_{k1} - E_{k0}`; the parameter cancels. -/
noncomputable def CtOf {q m : Z2} (T : TorusFields q m) (k0 k1 : Z2) : Fin 2 → Z2 → ℤ :=
  fun i x => round (T.E 0 k1 i x - T.E 0 k0 i x)

/-- `A` against the true current: the reference is read at the phase of the tail of the edge. -/
noncomputable def ATrue {q m : Z2} (T : TorusFields q m) (X : Sys) (lam θ : ℂ) (k : Z2) : Fin 2 → Z2 → ℤ :=
  fun i x => round (X.E i x - T.E (zetaAt T lam θ x) k i x)

/-- `A` against a third reference `k2`. -/
noncomputable def ARef {q m : Z2} (T : TorusFields q m) (k k2 : Z2) : Fin 2 → Z2 → ℤ :=
  fun i x => round (T.E 0 k2 i x - T.E 0 k i x)

/-- The ordinary test of one edge, for the third orientation `η3` against the reference with orientation `η`. -/
noncomputable def dOf (A : Fin 2 → Z2 → ℤ) (η3 η : Fin 2 → Z2 → ℝ) : Z2 × Fin 2 → ℕ := fun e =>
  (round ((A e.2 e.1 : ℝ) * ((A e.2 e.1 : ℝ) - (η3 e.2 e.1 - η e.2 e.1)))).toNat

/-- Two neighbouring labels, in either order, have a common compatible gradient. -/
def j1_common : Prop := ∀ k0 k1 : Z2, Nbr k0 k1 → ∃ ℓ, Compatible k0 ℓ ∧ Compatible k1 ℓ

/-- The unit change and the two orientations. -/
def j1_unit : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m), 0 < ‖toC q‖ → ∀ k0 k1 ℓ : Z2, Nbr k0 k1 → Compatible k0 ℓ → Compatible k1 ℓ →
    (∀ (ζ : ℂ) i x, (CtOf T k0 k1 i x : ℝ) = T.E ζ k1 i x - T.E ζ k0 i x) ∧
    (∀ i x, |CtOf T k0 k1 i x| ≤ 1) ∧
    (∀ v, ∑ d : Fin 4, flowZ (CtOf T k0 k1) v d = 0) ∧
    (∀ i x, etaRef T k1 ℓ i x = etaRef T k0 ℓ i x + CtOf T k0 k1 i x) ∧
    (∀ i x, etaRef T k0 ℓ i x = 1 / 2 ∨ etaRef T k0 ℓ i x = -(1 / 2)) ∧
    ¬ HasCcwIn Set.univ (etaRef T k0 ℓ)

/-- Against the true current: `A` is an integer, it is what `MarkedAt` reads at a vertex, it is solenoidal
and it has no directed circuit, on a box whose neighbours lie in the square of the system. -/
def j1_true : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m), 0 < ‖toC q‖ → ∀ (lam θ : ℂ) (B : Set Z2) (X : Sys), IsSystem B lam θ X →
    ∀ (p p' : Z2), (∀ v ∈ Set.Icc p p', v ∈ B ∧ ∀ d, v + step d ∈ B) → ∀ k : Z2,
      (∀ i x, x ∈ B → x + unitStep i ∈ B → (ATrue T X lam θ k i x : ℝ) = X.E i x - T.E (zetaAt T lam θ x) k i x) ∧
      (∀ v ∈ Set.Icc p p', ∀ d, (flowZ (ATrue T X lam θ k) v d : ℝ)
          = stepVal X.E v d - Eref T lam (zetaAt T lam θ v) v k d) ∧
      (∀ v ∈ Set.Icc p p', ∑ d : Fin 4, flowZ (ATrue T X lam θ k) v d = 0) ∧
      ¬ HasDirIn (Set.Icc p p') (ATrue T X lam θ k)

/-- The same against a third reference. -/
def j1_ref : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m), 0 < ‖toC q‖ → ∀ k k2 : Z2,
    (∀ (ζ : ℂ) i x, (ARef T k k2 i x : ℝ) = T.E ζ k2 i x - T.E ζ k i x) ∧
    (∀ v, ∑ d : Fin 4, flowZ (ARef T k k2) v d = 0) ∧
    ¬ HasDirIn Set.univ (ARef T k k2)

/-- One edge: the tests are these integers, and `off` and `charge` of `DiskData.Good` (the charge
condition). `a` is `A` on the edge, `c` is `C`, `h` the third orientation. -/
def j1_edge : Prop :=
  ∀ (a c : ℤ) (h h0 h1 : ℝ), (c = 0 ∨ c = 1 ∨ c = -1) → (h = 1 / 2 ∨ h = -(1 / 2)) → (h0 = 1 / 2 ∨ h0 = -(1 / 2)) →
    (h1 = 1 / 2 ∨ h1 = -(1 / 2)) → h1 = h0 + c →
    ∃ d0 d1 : ℕ, (d0 : ℝ) = a * (a - (h - h0)) ∧ (d1 : ℝ) = (a - c) * ((a - c) - (h - h1)) ∧
      (c = 0 → 0 < (a : ℝ) * h0 → |a| ≤ d0) ∧
      (c ≠ 0 → max (-(a * c)) 0 + max (a * c - 1) 0 ≤ (d0 : ℤ) + d1)

/-- The marks of the pairs of references at an interior site of the arc are the marks of the disk lemma. -/
def j1_marks : Prop :=
  ∀ X : DiskData, X.Good → ∀ j, 0 < j → j < X.n →
    (X.Mark j ↔ Marked (fun d => (flowZ X.C (X.c j) d : ℝ)) (fun d => (flowZ X.A (X.c j) d : ℝ)))

/-! ### Basic facts of a disk -/

/-- A simple counterclockwise circuit winds once or not at all. -/
def disk_wind : Prop := ∀ (m : ℕ) [NeZero m] (l : Loop m) (f : Z2), l.wind f = 0 ∨ l.wind f = 1

def disk_inside : Prop :=
  ∀ X : DiskData, X.Good → X.inside ⊆ Set.Icc (X.p + unitStep 0 + unitStep 1) (X.q - unitStep 0 - unitStep 1)

/-- The edges crossed by the boundary are those with exactly one end inside. -/
def disk_crossed : Prop :=
  ∀ (X : DiskData) (e : Z2 × Fin 2), e ∈ X.crossed ↔ ¬ (e.1 ∈ X.inside ↔ e.1 + unitStep e.2 ∈ X.inside)

/-- A step of the boundary goes between the two faces of the edge that it crosses, and both are in the closed
disk. -/
def disk_boundary : Prop :=
  ∀ (X : DiskData) (k : ZMod X.m), X.Γ.x k ∈ X.closedFaces ∧
    ((leftFace (crossedBy (X.Γ.x k) (X.Γ.d k)) = X.Γ.x k ∧ rightFace (crossedBy (X.Γ.x k) (X.Γ.d k)) = X.Γ.x (k + 1)) ∨
     (rightFace (crossedBy (X.Γ.x k) (X.Γ.d k)) = X.Γ.x k ∧ leftFace (crossedBy (X.Γ.x k) (X.Γ.d k)) = X.Γ.x (k + 1)))

/-- `C` is the unit flow of the arc; only its two end edges cross the boundary. -/
def disk_arc : Prop :=
  ∀ X : DiskData, X.Good →
    (∀ j < X.n, flowZ X.C (X.c j) (X.d j) = 1) ∧
    (∀ i x, X.C i x ≠ 0 ↔ ∃ j < X.n, edgeOf (X.c j) (X.d j) = (x, i)) ∧
    (∀ v, ∑ k : Fin 4, flowZ X.C v k = (if v = X.c 0 then 1 else 0) - (if v = X.c X.n then 1 else 0)) ∧
    (∀ j < X.n, (edgeOf (X.c j) (X.d j) ∈ X.crossed ↔ j = 0 ∨ j = X.n - 1))

/-! ### The lemmas inside `pairing` -/

/-- The edge leaving `x` in direction `d` is an edge of the arc. -/
def OnArc (X : DiskData) (x : Z2) (d : Fin 4) : Prop := ∃ j < X.n, edgeOf (X.c j) (X.d j) = edgeOf x d

/-- As many selected edges leave a vertex as enter it. -/
def pair_balance : Prop :=
  ∀ (H : Z2 → ℤ) (t : ℤ) (x : Z2),
    {d : Fin 4 | Sel H t x d}.ncard = {d : Fin 4 | Sel H t (x + step d) (d + 2)}.ncard

/-- Selected edges follow `A`. -/
def pair_alongA : Prop :=
  ∀ X : DiskData, X.Good → ∀ H, IsStreamZ X H → ∀ t x d, Sel H t x d → X.meets (edgeOf x d) → 0 < flowZ X.A x d

/-- No closed walk of selected edges inside. -/
def pair_noCycle : Prop :=
  ∀ X : DiskData, X.Good → ∀ H, IsStreamZ X H → ∀ t, ¬ ∃ γ : Walk, 0 < γ.len ∧ γ.w γ.len = γ.w 0 ∧
    ∀ i < γ.len, γ.w (i + 1) = γ.w i + step (γ.e i) ∧ Sel H t (γ.w i) (γ.e i) ∧ γ.w i ∈ X.inside

/-- Four directions: entrances `I` can be paired with exits `O` without crossing. -/
def pair_local : Prop :=
  ∀ I O : Finset (Fin 4), Disjoint I O → I.card = O.card →
    ∃ f : Fin 4 → Fin 4, Set.InjOn f I ∧ (∀ a ∈ I, f a ∈ O) ∧
      ¬ ∃ a ∈ I, ∃ b ∈ I, ({a, f a} : Finset (Fin 4)) = {0, 2} ∧ ({b, f b} : Finset (Fin 4)) = {1, 3}

/-- A non-crossing choice of the way out at every inside vertex off the arc: entering from the side `a`, leave
in direction `next x a`. -/
structure PairRule (X : DiskData) (H : Z2 → ℤ) (t : ℤ) where
  next : Z2 → Fin 4 → Fin 4
  sel : ∀ x ∈ X.inside, (∀ j ≤ X.n, x ≠ X.c j) → ∀ a, Sel H t (x + step a) (a + 2) → Sel H t x (next x a)
  inj : ∀ x ∈ X.inside, (∀ j ≤ X.n, x ≠ X.c j) → Set.InjOn (next x) {a | Sel H t (x + step a) (a + 2)}
  noncross : ∀ x ∈ X.inside, (∀ j ≤ X.n, x ≠ X.c j) →
    ¬ ∃ a b, Sel H t (x + step a) (a + 2) ∧ Sel H t (x + step b) (b + 2) ∧
      ({a, next x a} : Finset (Fin 4)) = {0, 2} ∧ ({b, next x b} : Finset (Fin 4)) = {1, 3}

/-- From `pair_balance` and `pair_local`. -/
def pair_rule : Prop := ∀ (X : DiskData) (H : Z2 → ℤ) (t : ℤ), Nonempty (PairRule X H t)

/-- Where a path stops: on the arc or outside the disk. -/
def Stop (X : DiskData) (v : Z2) : Prop := (∃ j ≤ X.n, v = X.c j) ∨ v ∉ X.inside

/-- A maximal path of selected edges off the arc that follows the rule. -/
structure Trace {X : DiskData} {H : Z2 → ℤ} {t : ℤ} (ν : PairRule X H t) (γ : Walk) : Prop where
  pos : 0 < γ.len
  step : ∀ i < γ.len, γ.w (i + 1) = γ.w i + AlignedRotor.step (γ.e i) ∧ Sel H t (γ.w i) (γ.e i) ∧
    X.meets (edgeOf (γ.w i) (γ.e i)) ∧ ¬ OnArc X (γ.w i) (γ.e i)
  simple : Set.InjOn γ.w (Set.Iic γ.len)
  through : ∀ i, 0 < i → i < γ.len → γ.w i ∈ X.inside ∧ (∀ j ≤ X.n, γ.w i ≠ X.c j) ∧
    γ.e i = ν.next (γ.w i) (γ.e (i - 1) + 2)
  first : Stop X (γ.w 0)
  last : Stop X (γ.w γ.len)

/-- Every selected edge off the arc is on a path. -/
def pair_traceExists : Prop :=
  ∀ X : DiskData, X.Good → ∀ H, IsStreamZ X H → ∀ t, ∀ ν : PairRule X H t,
    ∀ x d, Sel H t x d → X.meets (edgeOf x d) → ¬ OnArc X x d →
      ∃ γ : Walk, Trace ν γ ∧ ∃ i < γ.len, γ.w i = x ∧ γ.e i = d

/-- Two paths with a common edge are the same. -/
def pair_traceUnique : Prop :=
  ∀ X : DiskData, X.Good → ∀ H, IsStreamZ X H → ∀ t, ∀ ν : PairRule X H t, ∀ γ γ' : Walk, Trace ν γ → Trace ν γ' →
    (∃ i < γ.len, ∃ i' < γ'.len, γ.w i = γ'.w i' ∧ γ.e i = γ'.e i') →
    γ.len = γ'.len ∧ (∀ i ≤ γ.len, γ.w i = γ'.w i) ∧ ∀ i < γ.len, γ.e i = γ'.e i

/-- The switches are the selected edges off the arc at the interior sites of the arc, each once; a departure
leaves the site, an arrival enters it. -/
def pair_switch : Prop :=
  ∀ X : DiskData, X.Good → ∀ H, IsStreamZ X H → ∀ t,
    (∀ s a, a < (switches X H t s).length →
      0 < (sw X H t s a).1 ∧ (sw X H t s a).1 < X.n ∧ ¬ OnArc X (X.c (sw X H t s a).1) (sw X H t s a).2 ∧
      (departs X H t s a = true → Sel H t (X.c (sw X H t s a).1) (sw X H t s a).2) ∧
      (departs X H t s a = false →
        Sel H t (X.c (sw X H t s a).1 + step (sw X H t s a).2) ((sw X H t s a).2 + 2))) ∧
    (∀ j k, 0 < j → j < X.n → ¬ OnArc X (X.c j) k →
      (Sel H t (X.c j) k ∨ Sel H t (X.c j + step k) (k + 2)) →
      ∃! sa : Bool × ℕ, sa.2 < (switches X H t sa.1).length ∧ sw X H t sa.1 sa.2 = (j, k))

/-- A path from an interior site of the arc to an interior site of the arc leaves and returns on the same
side. -/
def pair_side : Prop :=
  ∀ X : DiskData, X.Good → ∀ H, IsStreamZ X H → ∀ t, ∀ ν : PairRule X H t, ∀ γ : Walk, Trace ν γ →
    ∀ s a b, a < (switches X H t s).length → ∀ s', b < (switches X H t s').length →
      γ.w 0 = X.c (sw X H t s a).1 → γ.e 0 = (sw X H t s a).2 →
      γ.w γ.len = X.c (sw X H t s' b).1 → γ.e (γ.len - 1) = (sw X H t s' b).2 + 2 → s = s'

/-- Two paths on one side do not have interlaced ends. -/
def pair_noncross : Prop :=
  ∀ X : DiskData, X.Good → ∀ H, IsStreamZ X H → ∀ t, ∀ ν : PairRule X H t, ∀ γ γ' : Walk, Trace ν γ → Trace ν γ' →
    ∀ s a b c e, a < b → b < c → c < e → e < (switches X H t s).length →
      let Joins := fun (g : Walk) (i j : ℕ) =>
        g.w 0 = X.c (sw X H t s i).1 ∧ g.e 0 = (sw X H t s i).2 ∧
        g.w g.len = X.c (sw X H t s j).1 ∧ g.e (g.len - 1) = (sw X H t s j).2 + 2
      (Joins γ a c ∨ Joins γ c a) → (Joins γ' b e ∨ Joins γ' e b) → False

end FinalRotors
