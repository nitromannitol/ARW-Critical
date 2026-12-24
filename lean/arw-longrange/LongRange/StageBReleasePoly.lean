/-
The errors of one release step (`ErrPiece`, lines 213-215 of the text) and the coefficients as
polynomials (`PolyPiece`, lines 184-186), cut into rows. Each row takes the facts of the other rows
which it uses as premises, so the rows can be proved independently.

STATEMENTS ONLY: definitions and `def ... : Prop`. No row is proved here. The two theorems at the end
only apply the rows to each other.
-/
import LongRange.StageBReleaseCalc

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

noncomputable section

/-! ## The errors of one release step -/

/-- The mean of `Z_{jx}` with no other site held is nonnegative. -/
def BigZNonneg : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p lam r : ℝ), Net P p lam →
    p ∈ Set.Icc (0 : ℝ) 1 → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
    ∀ (D : ℕ) (β : V → ℕ) (j x : V), 0 ≤ bigZ P p lam D r β j ∅ x

/-- The held sites can be dropped at the price of a constant. -/
def BigZDrop : Prop :=
  StepOne.HeldLe.{0} → ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p r : ℝ) (β : V → ℕ),
    Net P p lam → p ∈ Set.Ico (1 / 16 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
    ∀ (S : Finset V) (j x : V), j ∉ S → S.card < q →
      bigZ P p lam (2 * q) r β j S x ≤ c * bigZ P p lam (2 * q) r β j ∅ x

/-- A sum over pairs of sites of the term is at most the sum over all such pairs. -/
def SiteSum : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (g : V → V → ℝ), (∀ j x, 0 ≤ g j x) →
    ∀ (τ : Term V) (J X : Finset V), (∀ j ∈ J, Has τ j) → (∀ x ∈ X, Has τ x) →
      ∑ j ∈ J, ∑ x ∈ X, g j x ≤ ∑ j, ∑ x, if Has τ j ∧ Has τ x then g j x else 0

/-- The bound of `ErrBound` for a term with a centred bit. -/
def ErrCentred : Prop :=
  InterpPiece → RelOnePiece → StepOne.HeldLe.{0} → ∀ lam : ℝ, 0 < lam → ∀ q : ℕ,
    ∃ K : ℝ, 0 < K ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p r : ℝ) (β : V → ℕ),
    Net P p lam → p ∈ Set.Ico (1 / 16 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
    ∀ S F C : Finset V, F ⊆ S → Disjoint S C → S.card < q → C.card ≤ 1 + q * 2 ^ (2 * q) →
      C.Nonempty →
      |err P p lam r (2 * q) β (S, F, C)| ≤
        K * ∑ j, ∑ x,
          if Has (S, F, C) j ∧ Has (S, F, C) x then bigZ P p lam (2 * q) r β j ∅ x else 0

/-- The bound of `ErrBound` for a term without centred bits. -/
def ErrHeld : Prop :=
  InterpPiece → RelGainPiece → RuleThreePiece → StepOne.HeldLe.{0} →
    ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, ∃ K : ℝ, 0 < K ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p r : ℝ) (β : V → ℕ),
    Net P p lam → p ∈ Set.Ico (1 / 16 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
    ∀ S F : Finset V, F ⊆ S → S.card < q →
      |err P p lam r (2 * q) β (S, F, ∅)| ≤
        K * ∑ j, ∑ x,
          if Has (S, F, ∅) j ∧ Has (S, F, ∅) x then bigZ P p lam (2 * q) r β j ∅ x else 0

/-- The centred bit (rule (1)) and the facts on `Z` which both halves use.

-/
def ErrCentredPiece : Prop := BigZNonneg ∧ BigZDrop ∧ SiteSum ∧ ErrCentred

/-- No centred bit (rules (2) and (3)).

-/
def ErrHeldPiece : Prop := BigZNonneg → BigZDrop → SiteSum → ErrHeld

/-! ## Translation invariance -/

section Shift

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V]

/-- The term translated by `z`. -/
def shiftT (z : V) (τ : Term V) : Term V :=
  (τ.1.image (· + z), τ.2.1.image (· + z), τ.2.2.image (· + z))

end Shift

/-- One release step commutes with translations. -/
def StepShift : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (s p r : ℝ) (D : ℕ)
    (z : V), (∀ x y u, P (x + u) (y + u) = P x y) →
    ∀ τ τ' : Term V, step P s p r D (shiftT z τ) (shiftT z τ') = step P s p r D τ τ'

/-- The coefficients are translation invariant. -/
def CoefShift : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (s p r : ℝ) (q D : ℕ)
    (z : V), (∀ x y u, P (x + u) (y + u) = P x y) →
    ∀ A : Finset V, coef q P s p r D (A.image (· + z)) = coef q P s p r D A

def PolyShiftPiece : Prop := StepShift ∧ CoefShift

/-! ## The bound per site -/

/-- The sum of the coefficients of the sets through one site is bounded uniformly in the graph. -/
def PolyBound : Prop :=
  SupportPiece → StepBound → ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 1 ≤ q → ∃ B₀ : ℝ, 0 ≤ B₀ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (p r : ℝ),
    (∀ x y, 0 ≤ P x y) → (∀ x, ∑ y, P x y = 1) → (∀ x y z, P (x + z) (y + z) = P x y) →
    p ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
    ∀ v : V, ∑ A ∈ Finset.univ.filter (fun A => v ∈ A),
      |coef q P (sOf lam) p r (2 * q) A| ≤ B₀

/-- The coefficient of a set of `q` or more sites vanishes. Cut the sum to sets of fewer than `q`
sites (and the measure to the terms which occur) before the measure is split by roots: the part from
a single root need not have a bounded number of flags.

-/
def PolyBoundPiece : Prop := PolyShiftPiece → PolyBound

/-! ## The release tree as a polynomial in `p` and `r` -/

/-- `f` is a polynomial of degree at most `d`. -/
def IsPoly (d : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ Q : Polynomial ℝ, Q.natDegree ≤ d ∧ ∀ t, f t = Q.eval t

/-- Constants, the variable, weakening, sums, differences and products. -/
def PolyClosure : Prop :=
  (∀ c : ℝ, IsPoly 0 fun _ => c) ∧ IsPoly 1 (fun t => t) ∧
  (∀ d e f, IsPoly d f → d ≤ e → IsPoly e f) ∧
  (∀ d f g, IsPoly d f → IsPoly d g → IsPoly d fun t => f t + g t) ∧
  (∀ d f g, IsPoly d f → IsPoly d g → IsPoly d fun t => f t - g t) ∧
  (∀ d e f g, IsPoly d f → IsPoly e g → IsPoly (d + e) fun t => f t * g t) ∧
  (∀ (ι : Type) (S : Finset ι) (d : ℕ) (f : ι → ℝ → ℝ), (∀ i ∈ S, IsPoly d (f i)) →
    IsPoly d fun t => ∑ i ∈ S, f i t) ∧
  (∀ (ι : Type) (S : Finset ι) (d : ι → ℕ) (f : ι → ℝ → ℝ), (∀ i ∈ S, IsPoly (d i) (f i)) →
    IsPoly (∑ i ∈ S, d i) fun t => ∏ i ∈ S, f i t)

/-- The tree mean has degree at most one per address in `r`, on top of the degree of the end value. -/
def RunDegR : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s p : ℝ) (H : Finset V) (X : ℕ → V)
    (g : ℝ → TrSt V → ℝ) (d : ℕ), (∀ σ, IsPoly d fun r => g r σ) → ∀ (n k : ℕ) (σ : TrSt V),
      IsPoly (n + d) fun r => treeRun s p r H X (g r) n k σ

/-- The tree mean has degree at most two per address in `p`. -/
def RunDegP : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s r : ℝ) (H : Finset V) (X : ℕ → V)
    (g : TrSt V → ℝ) (n k : ℕ) (σ : TrSt V),
    IsPoly (2 * n) fun p => treeRun s p r H X g n k σ

/-- The degrees of one release along given positions. -/
def ValDeg : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s p r : ℝ) (D : ℕ) (H F C : Finset V) (X : ℕ → V)
    (j : V) (x : V → Bool),
    (IsPoly (2 ^ D + C.card) fun r => treeVal s p r D H X j x (endProd r F C)) ∧
      IsPoly (2 ^ (D + 1)) fun p => treeVal s p r D H X j x (endProd r F C)

/-- The release reads only `F`, `C` and the visited sites, for all real parameters. -/
def ValReads : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s p r : ℝ) (D : ℕ) (H F C : Finset V) (X : ℕ → V)
    (j : V) (x x' : V → Bool), (∀ i ∈ F ∪ C ∪ (Finset.Ico 1 (2 ^ D)).image X, x i = x' i) →
    treeVal s p r D H X j x (endProd r F C) = treeVal s p r D H X j x' (endProd r F C)

def PolyTreePiece : Prop := PolyClosure ∧ RunDegR ∧ RunDegP ∧ ValDeg ∧ ValReads

/-! ## The degree of the coefficients -/

/-- The coefficients are polynomials in `p` and in `r` of a degree which depends on `q` and `D`
only. -/
def PolyDegree : Prop :=
  TreeQueuePiece → TreeFubiniPiece → TreeCalcPiece → SupportPiece → ∀ q D : ℕ, ∃ deg : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (s : ℝ),
      s ≠ 0 → (∀ a b z, P (a + z) (b + z) = P a b) → (∀ a, ∑ b, P a b = 1) →
      ∀ A : Finset V,
        (∀ r : ℝ, IsPoly deg fun p => coef q P s p r D A) ∧
          ∀ p : ℝ, IsPoly deg fun r => coef q P s p r D A

def PolyDegreePiece : Prop := PolyTreePiece → PolyDegree

/-! ## Assembly -/

/-- Interpolation at fixed points of `[0, 1]`. The row includes the interpolation in two variables: a
function which is a polynomial of degree at most `deg` in `p` and in `r` is recovered from its values
at `deg + 1` fixed points of `[0, 1]` in each variable.

-/
def PolyAsmPiece : Prop :=
  PolyShiftPiece → PolyBound → PolyDegree →
    TreeQueuePiece → TreeFubiniPiece → TreeCalcPiece → PolyPiece

theorem err_of_rows (h1 : ErrCentredPiece) (h2 : ErrHeldPiece) : ErrPiece := by
  intro hI hO hG h3 hH lam hlam q
  obtain ⟨hn, hd, hs, hc⟩ := h1
  obtain ⟨K₁, hK₁, b1⟩ := hc hI hO hH lam hlam q
  obtain ⟨K₂, -, b2⟩ := h2 hn hd hs hI hG h3 hH lam hlam q
  refine ⟨max K₁ K₂, lt_max_of_lt_left hK₁, ?_⟩
  intro V _ _ P p r β hnet hp hr S F C hFS hSC hS hC
  have hp' : p ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) hp.1, hp.2.le⟩
  have hW : 0 ≤ ∑ j, ∑ x,
      if Has (S, F, C) j ∧ Has (S, F, C) x then bigZ P p lam (2 * q) r β j ∅ x else 0 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun x _ => by
      split
      exacts [hn V P p lam r hnet hp' hlam hr _ β j x, le_rfl]
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact (b2 V P p r β hnet hp hr S F hFS hS).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hW)
  · exact (b1 V P p r β hnet hp hr S F C hFS hSC hS hC hne).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hW)

theorem poly_of_rows (hShift : PolyShiftPiece) (hBound : PolyBoundPiece)
    (hTree : PolyTreePiece) (hDegree : PolyDegreePiece) (hAsm : PolyAsmPiece)
    (hQ : TreeQueuePiece) (hF : TreeFubiniPiece) (hC : TreeCalcPiece) : PolyPiece :=
  hAsm hShift (hBound hShift) (hDegree hTree) hQ hF hC

end

end Release
end StageB
end ArwLongrange
