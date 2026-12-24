/-
The mean operator of the truncated-history process on bounded functions of states, the linear
system `(I - M) V + a F = f`, `ν V = c`, its solution `A_h = -a` for `f = 0` and `c = 1`, and the
eigenvalue of `M` near `1`. Definitions and statements only.

Line numbers are those of the text. In the statements `δ` is a bound for the masses of the step
law; on the lattice and on the tori it is at most `2 ε`. All constants depend on the depth `h` and
the sleep rate only: not on the group, the step law, the parameters or the functions.
-/
import LongRange.TreePieces

open MeasureTheory ArwMonotonicity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

/-- The supremum norm of `f` is at most `B`. -/
def Bdd {α 𝕜 : Type*} [Norm 𝕜] (B : ℝ) (f : α → 𝕜) : Prop := ∀ t, ‖f t‖ ≤ B

/-- `r` is near `s` and `p` is near the interval `[1/16, 1]` (line 110, "a small fixed complex
neighborhood of the real parameters"). -/
def NearPar (lam ρ : ℝ) (r p : ℂ) : Prop :=
  ‖r - (sOf lam : ℂ)‖ ≤ ρ ∧ ∃ x ∈ Set.Icc (1 / 16 : ℝ) 1, ‖p - (x : ℂ)‖ ≤ ρ

/-- The mean number `b = p (u + r)` of retained children of a fresh visit (line 110). -/
noncomputable def bOf {𝕜 : Type*} [RCLike 𝕜] (lam : ℝ) (r p : 𝕜) : 𝕜 := p * ((uOf lam : 𝕜) + r)

section Defs

variable {G : Type} [AddCommGroup G] [DecidableEq G] {𝕜 : Type} [RCLike 𝕜] {h : ℕ}

/-- `(V, a)` is a bounded solution of `(I - M) V + a F = f`, `ν V = c` (`eq:aug`, line 115). -/
def IsSol (P : G → ℝ) (s : ℝ) (r p : 𝕜) (f : TState G h → 𝕜) (c : 𝕜) (V : TState G h → 𝕜)
    (a : 𝕜) : Prop :=
  (∃ B : ℝ, Bdd B V) ∧ (∀ t, V t - meanOp P s r p V t + a * Ffun t = f t) ∧ nu P s r p V = c

/-- `A_h = -a`, where `(V, a)` solves `eq:aug` with `f = 0` and `c = 1` (line 125); `0` when there
is no solution. -/
noncomputable def branchA (P : G → ℝ) (s : ℝ) (r p : 𝕜) (h : ℕ) : 𝕜 :=
  open Classical in
  if H : ∃ Va : (TState G h → 𝕜) × 𝕜, IsSol P s r p (fun _ => 0) 1 Va.1 Va.2 then -H.choose.2
  else 0

/-- `ℓ f` for a row `ℓ` on states. -/
noncomputable def rowSum (l f : TState G h → ℝ) : ℝ := ∑' t, l t * f t

/-- `γ`, `V_*`, `ℓ_*` of line 132, with the constant `C` in the errors: `γ` is near `b`, the column
`V` and the row `l` are nonnegative, near `W` and near `ν / ν W`, normalized by `l V = 1`, they are
eigenvectors with eigenvalue `γ`, and the rest of `M ^ n` is at most `C 2^(-n)`. -/
structure IsSpec (lam : ℝ) (P : G → ℝ) (r p C δ γ : ℝ) (V l : TState G h → ℝ) : Prop where
  near : |γ - bOf lam r p| ≤ C * δ
  V_nonneg : ∀ t, 0 ≤ V t
  V_zero : ∀ t : TState G h, frontier t = 0 → V t = 0
  V_near : ∀ t, |V t - Wfun t| ≤ C * δ
  l_nonneg : ∀ t, 0 ≤ l t
  l_summable : Summable l
  l_near : ∀ (f : TState G h → ℝ) (B : ℝ), Bdd B f →
    |rowSum l f - nu P (sOf lam) r p f / nu P (sOf lam) r p (Wfun (G := G) (h := h))| ≤ C * δ * B
  unit : rowSum l V = 1
  right : ∀ t, meanOp P (sOf lam) r p V t = γ * V t
  left : ∀ (f : TState G h → ℝ) (B : ℝ), Bdd B f →
    rowSum l (meanOp P (sOf lam) r p f) = γ * rowSum l f
  rest : ∀ (f : TState G h → ℝ) (B : ℝ), Bdd B f → ∀ (n : ℕ) t,
    |(meanOp P (sOf lam) r p)^[n] f t - γ ^ n * V t * rowSum l f| ≤ C * (1 / 2) ^ n * B

end Defs

/-! ## The operator -/

/-- **`M`, `ν`, `ν₀` and the pair operator are bounded and linear, and `ν F = 1`.**

Text: lines 105, 110, 111 (`ν F = 1`). The weights of one visit sum to `1` for every `r` and `p`,
and a visit has at most two children. -/
def OperatorPiece : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∃ C : ℝ, 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ r p : ℂ, ‖r‖ ≤ 2 → ‖p‖ ≤ 2 →
        nu P s r p (Ffun (G := G) (h := h)) = 1 ∧ nuZero P s r p (Ffun (G := G) (h := h)) = 1 ∧
        ∀ (f g : TState G h → ℂ) (B : ℝ), Bdd B f → Bdd B g →
          (∀ t, ‖meanOp P s r p f t‖ ≤ C * B) ∧ ‖nu P s r p f‖ ≤ C * B ∧
          ‖nuZero P s r p f‖ ≤ C * B ∧ (∀ t, ‖pairOp P s r p f g t‖ ≤ C * B ^ 2) ∧
          ∀ c : ℂ,
            (∀ t, meanOp P s r p (fun x => c * f x + g x) t
              = c * meanOp P s r p f t + meanOp P s r p g t) ∧
            nu P s r p (fun x => c * f x + g x) = c * nu P s r p f + nu P s r p g ∧
            nuZero P s r p (fun x => c * f x + g x)
              = c * nuZero P s r p f + nuZero P s r p g

/-- **Order: at real parameters in `[0, 1]` the operators are positive, and
`q ↦ M q - B(q, q)` is monotone from `[0, 1]` to `[0, 1]`.**

Text: line 146 ("the monotone map"). `1 - (1 - q₁) (1 - q₂) = q₁ + q₂ - q₁ q₂`. -/
def OrderPiece : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ),
    IsStepLaw P δ → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Set.Icc (0 : ℝ) 1,
      ∀ f g : TState G h → ℝ, (∀ t, 0 ≤ f t) → (∀ t, f t ≤ g t) → (∀ t, g t ≤ 1) →
        (∀ t, 0 ≤ meanOp P s r p f t - pairOp P s r p f f t ∧
          meanOp P s r p f t - pairOp P s r p f f t
            ≤ meanOp P s r p g t - pairOp P s r p g g t ∧
          meanOp P s r p g t - pairOp P s r p g g t ≤ 1) ∧
        (∀ t, 0 ≤ meanOp P s r p f t ∧ meanOp P s r p f t ≤ meanOp P s r p g t) ∧
        0 ≤ nu P s r p f ∧ nu P s r p f ≤ nu P s r p g ∧
        0 ≤ nuZero P s r p f ∧ nuZero P s r p f ≤ nuZero P s r p g

/-- **`M f`, `ν f` and `ν₀ f` are polynomials in `r` and `p` of bounded degrees** (line 110),
with coefficients bounded by a multiple of the norm of `f`. -/
def PolynomialPiece : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∃ (D : ℕ) (C : ℝ), 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ (f : TState G h → ℂ) (B : ℝ), Bdd B f →
        (∀ t, ∃ c : ℕ → ℕ → ℂ, (∀ i j, ‖c i j‖ ≤ C * B) ∧ ∀ r p : ℂ,
          meanOp P s r p f t
            = ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1), c i j * r ^ i * p ^ j) ∧
        (∃ c : ℕ → ℕ → ℂ, (∀ i j, ‖c i j‖ ≤ C * B) ∧ ∀ r p : ℂ,
          nu P s r p f
            = ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1), c i j * r ^ i * p ^ j) ∧
        ∃ c : ℕ → ℕ → ℂ, (∀ i j, ‖c i j‖ ≤ C * B) ∧ ∀ r p : ℂ,
          nuZero P s r p f
            = ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1), c i j * r ^ i * p ^ j

/-- The mean number of vertices of depth `m` which are new visits, in the tree with lookback `h`;
`depthMean` with this count. -/
noncomputable def newDepthMean {G : Type} [AddCommGroup G] [DecidableEq G] {𝕜 : Type} [RCLike 𝕜]
    (P : G → ℝ) (s : ℝ) (r p : 𝕜) (h m : ℕ) : 𝕜 :=
  oldSum r none fun a _ => emitSum s p a fun b k =>
    visitsBack P s r p h (List.range' 2 (2 ^ (m + 1) - 2))
      (fun T => (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
        fun i => Present T i ∧ (T i).new = true).card : 𝕜))
      (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩)

/-- **The expected number of new visits at depth `j` is `ν M ^ j F`** (line 125: `𝒯_h` is the
expected total number of visits marked new). Companion of `TreeStatePiece`. -/
def TreeNewPiece : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ →
    ∀ (𝕜 : Type) [RCLike 𝕜] (s : ℝ) (r p : 𝕜) (h : ℕ), 1 ≤ h → ∀ j : ℕ,
      nu (h := h) P s r p ((meanOp P s r p)^[j] Ffun) = newDepthMean P s r p h j

/-! ## The rank identities -/

/-- **`eq:rank`: `M ^ h = W ν`, `M W = b W`, `ν M = b ν` and `ν W = b ^ h`, up to `O(δ)`**, on
the complex neighbourhood of the parameters.

Text: lines 107-112. A visit of one of the next `h` levels finds an earlier position with
probability at most a multiple of `δ`; else it is fresh. `ν F = 1` is in `OperatorPiece`. The
derivative in `r` follows from these bounds on a complex disc. -/
def RankPiece : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∃ δ₀ ρ C : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r p : ℂ, NearPar lam ρ r p →
        (∀ (f : TState G h → ℂ) (B : ℝ), Bdd B f →
          (∀ t, ‖(meanOp P (sOf lam) r p)^[h] f t - Wfun t * nu P (sOf lam) r p f‖
              ≤ C * δ * B) ∧
          ‖nu P (sOf lam) r p (meanOp P (sOf lam) r p f) - bOf lam r p * nu P (sOf lam) r p f‖
              ≤ C * δ * B) ∧
        (∀ t : TState G h, ‖meanOp P (sOf lam) r p Wfun t - bOf lam r p * Wfun t‖ ≤ C * δ) ∧
        ‖nu P (sOf lam) r p (Wfun (G := G) (h := h)) - bOf lam r p ^ h‖ ≤ C * δ

/-- **`M ^ h = W ν + O(δ)`**: in the next `h` levels the pending visits start fresh trees.

Text: lines 107-112, first identity. -/
def RankPowerPiece : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∃ δ₀ ρ C : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r p : ℂ, NearPar lam ρ r p →
        ∀ (f : TState G h → ℂ) (B : ℝ), Bdd B f → ∀ t,
          ‖(meanOp P (sOf lam) r p)^[h] f t - Wfun t * nu P (sOf lam) r p f‖ ≤ C * δ * B

/-- **`ν M = b ν`, `M W = b W` and `ν W = b ^ h`, up to `O(δ)`**: a level of fresh visits has
mean `b`.

Text: lines 107-112, the other identities. -/
def RankMeanPiece : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∃ δ₀ ρ C : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r p : ℂ, NearPar lam ρ r p →
        (∀ (f : TState G h → ℂ) (B : ℝ), Bdd B f →
          ‖nu P (sOf lam) r p (meanOp P (sOf lam) r p f) - bOf lam r p * nu P (sOf lam) r p f‖
              ≤ C * δ * B) ∧
        (∀ t : TState G h, ‖meanOp P (sOf lam) r p Wfun t - bOf lam r p * Wfun t‖ ≤ C * δ) ∧
        ‖nu P (sOf lam) r p (Wfun (G := G) (h := h)) - bOf lam r p ^ h‖ ≤ C * δ

/-- The piece for `RankPiece`. -/
def RankAsmPiece : Prop :=
  RankPowerPiece → RankMeanPiece → RankPiece

/-! ## The linear system -/

/-- **`l:linear`, first part: `eq:aug` has a unique bounded solution**, of norm at most
`C (‖f‖ + |c|)`.

Text: lines 114-123. -/
def SystemPiece : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∃ δ₀ ρ C : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r p : ℂ, NearPar lam ρ r p → ∀ (f : TState G h → ℂ) (c : ℂ) (B : ℝ), Bdd B f →
        ∃ (V : TState G h → ℂ) (a : ℂ), IsSol P (sOf lam) r p f c V a ∧
          Bdd (C * (B + ‖c‖)) V ∧ ‖a‖ ≤ C * (B + ‖c‖) ∧
          ∀ V' a', IsSol P (sOf lam) r p f c V' a' → V' = V ∧ a' = a

/-- **`l:linear`, second part: for data which are polynomials in `p` of degree at most `D`, the
solution is within `(C δ) ^ j` of Laurent polynomials in `p` of bounded degrees.** `C` does not depend
on `j`; the degrees depend on `h`, `D` and `j` only; the coefficients on everything but `p`. The
limit along the tori (`TorusLimitPiece`) uses this.

Text: lines 117-123. -/
def LaurentPiece : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∀ D : ℕ,
    ∃ δ₀ ρ C : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ 0 < C ∧ ∀ j : ℕ, 1 ≤ j → ∃ N : ℕ,
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r : ℂ, ‖r - (sOf lam : ℂ)‖ ≤ ρ →
        ∀ (f : ℕ → TState G h → ℂ) (c : ℕ → ℂ) (B : ℝ),
          (∀ i, Bdd B (f i)) → (∀ i, ‖c i‖ ≤ B) →
          ∃ (Vk : ℤ → TState G h → ℂ) (ak : ℤ → ℂ), ∀ p : ℂ, NearPar lam ρ r p →
            ∀ V a, IsSol P (sOf lam) r p (fun t => ∑ i ∈ Finset.range (D + 1), f i t * p ^ i)
                (∑ i ∈ Finset.range (D + 1), c i * p ^ i) V a →
              (∀ t, ‖V t - ∑ k ∈ Finset.Icc (-(N : ℤ)) N, Vk k t * p ^ k‖ ≤ (C * δ) ^ j * B) ∧
              ‖a - ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ak k * p ^ k‖ ≤ (C * δ) ^ j * B

/-! ## The expansion of `A_h`, the root, the torus limit -/

/-- **`eq:A`: `A_h = 1 - b + O(δ)` and `V = W / ν W + O(δ + |1 - b|)`.**

Text: line 126. -/
def ExpansionPiece : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∃ δ₀ ρ C : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r p : ℂ, NearPar lam ρ r p →
        ‖branchA P (sOf lam) r p h - (1 - bOf lam r p)‖ ≤ C * δ ∧
        ∀ (V : TState G h → ℂ) (a : ℂ), IsSol P (sOf lam) r p (fun _ => 0) 1 V a →
          ∀ t, ‖V t - Wfun t / nu P (sOf lam) r p (Wfun (G := G) (h := h))‖
            ≤ C * (δ + ‖1 - bOf lam r p‖)

/-- **`eq:A`: `∂_r A_h = -p + O(δ)`**, at real parameters.

Text: line 126. From `ExpansionPiece` on a complex disc, on which `A_h` is analytic in `r`, and
the equality of the real and the complex solution at real parameters. -/
def DerivativePiece : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∃ δ₀ ρ C : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r p : ℝ, |r - sOf lam| ≤ ρ → p ∈ Set.Icc (1 / 16 : ℝ) 1 →
        branchA P (sOf lam) (r : ℂ) (p : ℂ) h = (branchA P (sOf lam) r p h : ℂ) ∧
        ∃ D : ℝ, HasDerivAt (fun x : ℝ => branchA P (sOf lam) x p h) D r ∧ |D + p| ≤ C * δ

/-- **At strong killing the tree is finite in the mean, and `ν (I - M)⁻¹` applied to `eq:aug`
gives `c = Σ_j ν M ^ j f - a 𝒯_h`.** With `f = 0`, `c = 1` this is `A_h = 1 / 𝒯_h`; with `c = 0`
and `f` the emission count it is `a_J = L_h / 𝒯_h`.

Text: lines 125 and 295. -/
def StrongKillingPiece : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∃ δ₀ ρ : ℝ, 0 < δ₀ ∧ 0 < ρ ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r p : ℝ, |r - sOf lam| ≤ ρ → p ∈ Set.Icc (1 / 16 : ℝ) (1 / 8) →
        Summable (fun j => nu P (sOf lam) r p
          ((meanOp P (sOf lam) r p)^[j] (Ffun (G := G) (h := h)))) ∧
        1 ≤ ∑' j, nu P (sOf lam) r p
          ((meanOp P (sOf lam) r p)^[j] (Ffun (G := G) (h := h))) ∧
        ∀ (f : TState G h → ℝ) (c : ℝ) (V : TState G h → ℝ) (a : ℝ),
          (∃ B, Bdd B f) → IsSol P (sOf lam) r p f c V a →
            Summable (fun j => nu P (sOf lam) r p ((meanOp P (sOf lam) r p)^[j] f)) ∧
            c = (∑' j, nu P (sOf lam) r p ((meanOp P (sOf lam) r p)^[j] f))
              - a * ∑' j, nu P (sOf lam) r p
                ((meanOp P (sOf lam) r p)^[j] (Ffun (G := G) (h := h)))

/-- **The root `r_h`: at `p = 1`, `A_h` has exactly one zero near `s`, and it is within `C δ`
of `s`.**

Text: line 130. -/
def RootPiece : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∃ δ₀ ρ C : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∃ r₀ : ℝ, |r₀ - sOf lam| ≤ ρ ∧ |r₀ - sOf lam| ≤ C * δ ∧ branchA P (sOf lam) r₀ 1 h = 0 ∧
        ∀ r : ℝ, |r - sOf lam| ≤ ρ → branchA P (sOf lam) r 1 h = 0 → r = r₀

/-- **The values of `A_h` on the tori converge to the value on the lattice.** Stated for any
homomorphisms `π N` from `G` which separate points eventually and step laws `Q N` which converge to
`P` along them.

Text: line 130. -/
def TorusLimitPiece : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∃ δ₀ ρ : ℝ, 0 < δ₀ ∧ 0 < ρ ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ (H : ℕ → Type) [∀ N, AddCommGroup (H N)] [∀ N, DecidableEq (H N)]
        (π : ∀ N, G →+ H N) (Q : ∀ N, H N → ℝ), (∀ N, IsStepLaw (Q N) δ) →
        (∀ x, Tendsto (fun N => Q N (π N x)) atTop (𝓝 (P x))) →
        (∀ x, x ≠ 0 → ∀ᶠ N in atTop, π N x ≠ 0) →
        ∀ r p : ℝ, |r - sOf lam| ≤ ρ → p ∈ Set.Icc (1 / 16 : ℝ) 1 →
          Tendsto (fun N => branchA (Q N) (sOf lam) r p h) atTop
            (𝓝 (branchA P (sOf lam) r p h))

/-! ## The eigenvalue near `1` -/

/-- **Near `p = 1` and `r = s` there are `γ`, `V_*`, `ℓ_*` as in `IsSpec`.**

Text: line 132. -/
def SpectrumPiece : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∃ δ₀ ρ C : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r p : ℝ, |r - sOf lam| ≤ ρ → p ∈ Set.Icc (1 - ρ) 1 →
        ∃ (γ : ℝ) (V l : TState G h → ℝ), IsSpec lam P r p C δ γ V l

/-- `γ` and the column `V_*`, with the constant `C`. -/
def IsColumn (lam : ℝ) {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} (P : G → ℝ)
    (r p C δ γ : ℝ) (V : TState G h → ℝ) : Prop :=
  |γ - bOf lam r p| ≤ C * δ ∧ (∀ t, 0 ≤ V t) ∧ (∀ t : TState G h, frontier t = 0 → V t = 0) ∧
    (∀ t, |V t - Wfun t| ≤ C * δ) ∧ ∀ t, meanOp P (sOf lam) r p V t = γ * V t

/-- The row `ℓ_*` for `γ` and `V_*`, with the constant `C`. -/
def IsRow (lam : ℝ) {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} (P : G → ℝ)
    (r p C δ γ : ℝ) (V l : TState G h → ℝ) : Prop :=
  (∀ t, 0 ≤ l t) ∧ Summable l ∧
    (∀ (f : TState G h → ℝ) (B : ℝ), Bdd B f →
      |rowSum l f - nu P (sOf lam) r p f / nu P (sOf lam) r p (Wfun (G := G) (h := h))|
        ≤ C * δ * B) ∧
    rowSum l V = 1 ∧
    ∀ (f : TState G h → ℝ) (B : ℝ), Bdd B f →
      rowSum l (meanOp P (sOf lam) r p f) = γ * rowSum l f

/-- **The eigenvalue near `1` and its nonnegative eigenvector near `W`.**

Text: line 132. -/
def ColumnPiece : Prop :=
  RankPiece →
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∃ δ₀ ρ C : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r p : ℝ, |r - sOf lam| ≤ ρ → p ∈ Set.Icc (1 - ρ) 1 →
        ∃ (γ : ℝ) (V : TState G h → ℝ), IsColumn lam P r p C δ γ V

/-- **The nonnegative summable left eigenvector.**

Text: line 132. -/
def RowPiece : Prop :=
  RankPiece →
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∀ C₀ : ℝ, 0 < C₀ →
    ∃ δ₀ ρ C : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r p : ℝ, |r - sOf lam| ≤ ρ → p ∈ Set.Icc (1 - ρ) 1 →
        ∀ (γ : ℝ) (V : TState G h → ℝ), IsColumn lam P r p C₀ δ γ V →
          ∃ l : TState G h → ℝ, IsRow lam P r p C δ γ V l

/-- **The rest of `M ^ n` is at most `C 2 ^ (-n)`.**

Text: line 132. -/
def RestPiece : Prop :=
  RankPiece →
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∀ C₀ : ℝ, 0 < C₀ →
    ∃ δ₀ ρ C : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r p : ℝ, |r - sOf lam| ≤ ρ → p ∈ Set.Icc (1 - ρ) 1 →
        ∀ (γ : ℝ) (V l : TState G h → ℝ), IsColumn lam P r p C₀ δ γ V →
          IsRow lam P r p C₀ δ γ V l →
            ∀ (f : TState G h → ℝ) (B : ℝ), Bdd B f → ∀ (n : ℕ) t,
              |(meanOp P (sOf lam) r p)^[n] f t - γ ^ n * V t * rowSum l f|
                ≤ C * (1 / 2) ^ n * B

/-- The piece for `SpectrumPiece`. -/
def SpectrumAsmPiece : Prop :=
  ColumnPiece → RowPiece → RestPiece → RankPiece → SpectrumPiece

/-- **At `p = 1`, `γ - 1 = (1 + O(δ)) (r - r_h)`**, and so `γ = 1` at `r_h`.

Text: line 132. From `(1 - γ) ℓ_* V = A_h ℓ_* F` and the derivative. -/
def GammaRootPiece : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∀ C₀ : ℝ, 0 < C₀ →
    ∃ δ₀ ρ C : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r r₀ γ : ℝ, |r - sOf lam| ≤ ρ → |r₀ - sOf lam| ≤ ρ → branchA P (sOf lam) r₀ 1 h = 0 →
        ∀ V l : TState G h → ℝ, IsSpec lam P r 1 C₀ δ γ V l →
          |γ - 1 - (r - r₀)| ≤ C * δ * |r - r₀|

/-- **Perturbing the step law by `e` in total variation and `p` by `|p - p'|` moves `M` and `γ`
by `O(e + |p - p'|)`.**

Text: line 132, last sentence; used at line 163. -/
def PerturbPiece : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∀ C₀ : ℝ, 0 < C₀ →
    ∃ δ₀ ρ C : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P P' : G → ℝ) (δ e : ℝ),
      IsStepLaw P δ → IsStepLaw P' δ → δ ≤ δ₀ → ∑' x, |P x - P' x| ≤ e →
      ∀ r p p' : ℝ, |r - sOf lam| ≤ ρ → p ∈ Set.Icc (1 - ρ) 1 → p' ∈ Set.Icc (1 - ρ) 1 →
        (∀ (f : TState G h → ℝ) (B : ℝ), Bdd B f → ∀ t,
          |meanOp P (sOf lam) r p f t - meanOp P' (sOf lam) r p' f t|
            ≤ C * (e + |p - p'|) * B) ∧
        ∀ (γ γ' : ℝ) (V l V' l' : TState G h → ℝ),
          IsSpec lam P r p C₀ δ γ V l → IsSpec lam P' r p' C₀ δ γ' V' l' →
            |γ - γ'| ≤ C * (e + |p - p'|)

/-! ## The critical density -/

/-- **For small `α` the critical density `rCrit`, the least density at which the mean size of
the tree is infinite, is the zero of `A_h` near `s`.**

Text: lines 130-132, where `r_h` is defined as the zero. Below `s - ρ` every visit has less than
one child in the mean, since a visit finds an earlier position in its ancestor's subtree with
probability at most a multiple of `ε`; near `s` the sign of `γ - 1` decides. -/
def CritPiece : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 1 ≤ h → ∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rCrit d lam α h - sOf lam| ≤ C * eps d α ∧
      branchA (fun x : Site d => stepP α x) (sOf lam) (rCrit d lam α h) 1 h = 0

end StageB
end ArwLongrange
