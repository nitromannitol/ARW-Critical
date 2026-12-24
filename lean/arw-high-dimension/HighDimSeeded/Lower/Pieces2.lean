/-
Lower half of the seeded theorem, every order: the pieces. `def ... : Prop` only; the proofs are
in other files. A `...Stmt` is a statement; a `...Piece` with hypotheses is the step which proves a
statement from earlier ones. `Root.lean` composes them.

Module `HighDimSeeded.Lower.Pieces2`. "o." is orders.tex (SHA256 173b5ae64274).
-/
import HighDimSeeded.Lower.Defs2
import HighDimSeeded.Lower.Pieces

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology

namespace ArwHighDim.Seeded.Lower

/-- Uniform in the torus: constants before `d`, the torus side after `d`. -/
def Large (d₀ : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ d, d₀ ≤ d → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → P d n

/-- `|α|`. -/
def sizeT {d n : ℕ} (α : Torus d n →₀ ℕ) : ℕ := α.sum fun _ k => k

/-! ## A. Weak stabilization on the torus (o.100-123, o.278-288) -/

/-- o.116-122 (i), (ii): least action and order independence with held sites and killing, and a
stabilizing list exists almost surely. -/
def LeastStmt : Prop :=
  ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (α : Torus d n →₀ ℕ) (S : Finset (Torus d n)), ∀ᵐ κ ∂lawT d n lam r p,
      ∃ l : List (Torus d n), LegalW tstep Set.univ ↑S α κ l ∧ StableW tstep Set.univ ↑S α κ l ∧
        holdT α S κ = runListK tstep α κ l ∧
        (∀ l', LegalW tstep Set.univ ↑S α κ l' → ∀ x, l'.count x ≤ l.count x) ∧
        (∀ l', LegalW tstep Set.univ ↑S α κ l' → StableW tstep Set.univ ↑S α κ l' →
          runListK tstep α κ l' = holdT α S κ) ∧
        ∀ x, κ ∈ visT α S x ↔ ∃ k ≤ l.length, 0 < actives ((runListK tstep α κ (l.take k)).1 x)

/-- o.284-290: the objects of the weak stabilization and of the release are measurable. Every
integral of the other pieces needs this; it and `LeastStmt` come first. -/
def MeasStmt : Prop :=
  ∀ (d n : ℕ) (α : Torus d n →₀ ℕ) (b₀ : ℕ) (S : Finset (Torus d n)) (j x : Torus d n),
    MeasurableSet (visT α S x : Set (KEnvV (Torus d n) d)) ∧
    MeasurableSet (occT α S x : Set (KEnvV (Torus d n) d)) ∧
    MeasurableSet (occHat α b₀ S j x : Set (KEnvV (Torus d n) d)) ∧
    MeasurableSet (visHat α b₀ S j x : Set (KEnvV (Torus d n) d)) ∧
    MeasurableSet (lateEv α b₀ S j x : Set (KEnvV (Torus d n) d)) ∧
    ∀ (c : Conf (Torus d n)) (m : Torus d n → ℕ),
      MeasurableSet {κ : KEnvV (Torus d n) d | holdT α S κ = (c, m)}

/-- o.116-122 (iii): releasing `j` after holding `S` and `j` gives the `S`-held outcome. -/
def AbelStmt : Prop :=
  ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (α : Torus d n →₀ ℕ) (S : Finset (Torus d n)) (j : Torus d n), j ∉ S →
      ∀ᵐ κ ∂lawT d n lam r p,
        (κ ∉ visT α (insert j S) j → holdT α (insert j S) κ = holdT α S κ ∧
          ∀ x, κ ∈ visT α S x ↔ κ ∈ visT α (insert j S) x) ∧
        (κ ∈ visT α (insert j S) j →
          (∃ K, ∀ k, K ≤ k → (relT α S j κ k).2 = [] ∧ (relT α S j κ k).1 = holdT α S κ) ∧
          ∀ x, κ ∈ visT α S x ↔ κ ∈ visT α (insert j S) x ∨ ∃ k, x ∈ (relT α S j κ k).2)

def LeastPiece : Prop := LeastWStmt → StabExistsStmt → LeastStmt
def MeasPiece : Prop := MeasWStmt → LeastWStmt → LeastStmt → MeasStmt

/-- The instructions and retention coins of an environment. -/
abbrev Ins (d n : ℕ) :=
  (Torus d n → ℕ → Instr d) × (Torus d n → ℕ → Bool)

/-- The unused instructions after `m x` of them have been used at `x`. -/
def shiftK {d n : ℕ} (κ : KEnvV (Torus d n) d) (m : Torus d n → ℕ) : Ins d n :=
  (fun x i => κ.1.2 x (m x + i), fun x i => κ.2 x (m x + i))

/-- o.318 and o.333: after the weak stabilization the unused instructions and coins are fresh. The
sleeper bits are not: they are read by the stabilization. -/
def FreshStmt : Prop :=
  ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (α : Torus d n →₀ ℕ) (S : Finset (Torus d n))
      (f : Conf (Torus d n) → (Torus d n → Bool) → Ins d n → ℝ≥0∞),
      (∀ c v, Measurable fun i => f c v i) →
      ∀ vis : KEnvV (Torus d n) d → Torus d n → Bool,
        (∀ κ x, vis κ x = true ↔ κ ∈ visT α S x) →
        ∫⁻ κ, f (holdT α S κ).1 (vis κ) (shiftK κ (holdT α S κ).2) ∂lawT d n lam r p
          = ∫⁻ κ, ∫⁻ κ', f (holdT α S κ).1 (vis κ) (κ'.1.2, κ'.2)
              ∂lawT d n lam r p ∂lawT d n lam r p

/-! ## B. The signed first release (o.292-303) -/

/-- Off a late delivery the stored bit at `j` does not change. -/
def StayStmt : Prop :=
  ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (α : Torus d n →₀ ℕ) (b₀ : ℕ) (j : Torus d n), ∀ᵐ κ ∂lawT d n lam r p,
      κ ∈ visT α {j} j → κ ∉ lateEv α b₀ ∅ j j →
        (κ ∈ occT α ∅ j ↔ κ ∈ occHat α b₀ ∅ j j)

/-- After a late delivery the site ends occupied with probability at least `s`. -/
def HoldLateStmt : Prop :=
  ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (α : Torus d n →₀ ℕ) (b₀ : ℕ) (j : Torus d n),
      sOf lam * Zj lam r p α b₀ j j
        ≤ (lawT d n lam r p).real (lateEv α b₀ ∅ j j ∩ occT α ∅ j)

/-- `rel:eq:redirect` for the walk. -/
def RedirectStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ b₀ : ℕ, 2 ≤ b₀ → ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, ∃ d₀ : ℕ, Large d₀ fun d n =>
    ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ (α : Torus d n →₀ ℕ) (j : Torus d n),
      let r := sOf lam + z * tauOf d
      (lawT d n lam r p).real (lateEv α b₀ ∅ j j ∩ occHat α b₀ ∅ j j)
        ≤ C * tauOf d * (lawT d n lam r p).real (lateEv α b₀ ∅ j j \ occHat α b₀ ∅ j j)

/-- The release on unused instructions, nothing held, has the law of the release tree. -/
def TreeReadStmt : Prop :=
  ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (st : Conf (Torus d n)) (j : Torus d n), st j = some 1 →
        (∀ x, x ≠ j → st x = some 0 ∨ st x = none) →
      ∀ (k : ℕ) (f : Conf (Torus d n) → List (Torus d n) → ℝ≥0∞),
        ∫⁻ κ, f (levelW tstep κ ∅ j (st, fun _ => 0) k).1.1
            (levelW tstep κ ∅ j (st, fun _ => 0) k).2 ∂lawT d n lam r p
          = ∫⁻ t, f (treeLevels t st j k).1 ((treeLevels t st j k).2.map Prod.fst)
              ∂treeLaw d lam p

/-- What the surgery needs of the continuation: the bit stored at `j` does not matter for a later
delivery to `j`, and one more pending delivery does not make it less likely. -/
def HitMonoStmt : Prop :=
  ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (st : Conf (Torus d n)) (j : Torus d n) (pend pend' : List (Torus d n)),
      (∀ x, st x = some 0 ∨ st x = none) → List.Subperm pend pend' →
        hitProb lam r p j st pend ≤ hitProb lam r p j st pend' ∧
        hitProb lam r p j (Function.update st j none) pend
          = hitProb lam r p j (Function.update st j (some 0)) pend

/-- o.299-303: the surgery, on the tree, weighted with the probability of a later delivery. -/
def RedirectTreeStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ b₀ : ℕ, 2 ≤ b₀ → ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, ∃ d₀ : ℕ, Large d₀ fun d n =>
    ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ (st : Conf (Torus d n)) (j : Torus d n),
      st j = some 1 → (∀ x, x ≠ j → st x = some 0 ∨ st x = none) →
      let r := sOf lam + z * tauOf d
      let h := fun t => hitProb lam r p j (treeLevels t st j b₀).1
        ((treeLevels t st j b₀).2.map Prod.fst)
      ∫ t in {t | (treeLevels t st j b₀).1 j = none}, h t ∂treeLaw d lam p
        ≤ C * tauOf d * ∫ t in {t | (treeLevels t st j b₀).1 j = some 0}, h t ∂treeLaw d lam p

def RedirectTreePiece : Prop := HitMonoStmt → RedirectTreeStmt
def RedirectPiece : Prop :=
  RedirectTreeStmt → TreeReadStmt → LeastStmt → AbelStmt → FreshStmt → MeasStmt → RedirectStmt
def SignFromPiece : Prop := StayStmt → HoldLateStmt → RedirectStmt → MeasStmt → SignPiece

/-! ## B. Late deliveries (o.307-318) -/

/-- First claim of `rel:lem:late`: a held set costs a constant. -/
def SHeldStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ b₀ m : ℕ, ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, ∃ d₀ : ℕ, Large d₀ fun d n =>
    ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ (α : Torus d n →₀ ℕ) (S : Finset (Torus d n))
      (j x : Torus d n), S.card ≤ m → j ∉ S →
      let r := sOf lam + z * tauOf d
      (lawT d n lam r p).real (lateEv α b₀ S j x) ≤ C * Zj lam r p α b₀ j x

/-- `rel:eq:shell`. -/
def ShellStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ b₀ ℓ : ℕ, 1 ≤ ℓ → ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, ∃ d₀ : ℕ, Large d₀ fun d n =>
    ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ (α : Torus d n →₀ ℕ) (j : Torus d n),
      let r := sOf lam + z * tauOf d
      (∑ x ∈ Finset.univ.filter (fun x => tdist j x = ℓ), Zj lam r p α b₀ j x)
        ≤ C * (2 * d : ℝ) ^ ℓ * Zj lam r p α b₀ j j

/-- Third claim: with strong killing late deliveries are rare. -/
def ZbarStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q b₀ : ℕ, 1 ≤ q → 2 * q ≤ b₀ → ∀ p : ℝ, 0 < p → p < 1 / 8 →
    ∃ C : ℝ, ∃ d₀ : ℕ, Large d₀ fun d n => ∀ z : ℝ, |z| ≤ 2 → ∀ α : Torus d n →₀ ℕ,
      let r := sOf lam + z * tauOf d
      Zbar lam r p α b₀ ≤ C * tauOf d ^ q * Tsum lam r p α

/-! ## B. The two rules (o.319-336) -/

/-- (R1): the bit at an unvisited `j ∈ C` is unread, so its centred value averages to `0`. -/
def R1ExactStmt : Prop :=
  ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (α : Torus d n →₀ ℕ) (S F C : Finset (Torus d n)) (j : Torus d n),
      Wf (S, F, C) → j ∈ C →
        Lf lam r p α S F C = ∫ κ, ind (visT α (insert j S) j) κ *
          (∏ i ∈ F, ind (visT α S i) κ) * ∏ x ∈ C, (ind (occT α S x) κ - r) ∂lawT d n lam r p

/-- Interpolation for (R1): the truncated expectation is the combination with `K1`. -/
def Interp1Stmt : Prop :=
  ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Ioo (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (α : Torus d n →₀ ℕ) (b₀ : ℕ) (S F C : Finset (Torus d n)) (j : Torus d n),
      Wf (S, F, C) → j ∈ C →
        ∑ t' : Term d n, K1 lam r p b₀ (S, F, C) j t' * Lt lam r p α t'
          = ∫ κ, ind (visT α (insert j S) j) κ * (∏ i ∈ F, ind (visHat α b₀ S j i) κ) *
              ∏ x ∈ C, (ind (occHat α b₀ S j x) κ - r) ∂lawT d n lam r p

/-- Interpolation for (R2). -/
def Interp2Stmt : Prop :=
  ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Ioo (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (α : Torus d n →₀ ℕ) (b₀ : ℕ) (S F : Finset (Torus d n)) (j : Torus d n),
      F ⊆ S → j ∈ S → j ∉ F →
        ∑ t' : Term d n, K2 lam r p b₀ (S, F, ∅) j t' * Lt lam r p α t'
          = ∫ κ, ind (visT α S j) κ * ((∏ i ∈ F, ind (visHat α b₀ (S.erase j) j i) κ) -
              ∏ i ∈ F, ind (visT α S i) κ) ∂lawT d n lam r p

/-- The free deletions and the conversion by inclusion-exclusion (o.329, o.371-380). -/
def ConvStmt : Prop :=
  ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (α : Torus d n →₀ ℕ) (S F : Finset (Torus d n)), F.Nonempty → F ⊆ S →
      Lf lam r p α S F ∅ = Qf lam r p α F + ∑ x : Rel d n,
        freeC S F x * (Lf lam r p α (x.1.erase x.2.2) x.2.1 ∅ - Lf lam r p α x.1 x.2.1 ∅)

/-- One release step with its truncation error, for both kinds of terms. -/
def RulesStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ b₀ m : ℕ, 2 ≤ b₀ → ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, ∃ d₀ : ℕ,
      Large d₀ fun d n =>
    ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ (α : Torus d n →₀ ℕ) (t : Term d n),
      Wf t → t.1.card ≤ m → t.2.2.card ≤ m →
      let r := sOf lam + z * tauOf d
      (t.2.2.Nonempty →
        |Lt lam r p α t - ∑ t' : Term d n, Next lam r p b₀ t t' * Lt lam r p α t'|
          ≤ C * (∑ j ∈ t.2.2, ∑ x ∈ t.2.1 ∪ t.2.2, Zj lam r p α b₀ j x) / t.2.2.card) ∧
      (t.2.2 = ∅ → t.2.1.Nonempty →
        |Lt lam r p α t - (Qf lam r p α t.2.1 +
            ∑ t' : Term d n, Next lam r p b₀ t t' * Lt lam r p α t')|
          ≤ C * ∑ y : Rel d n, |freeC t.1 t.2.1 y| * ∑ x ∈ y.2.1, Zj lam r p α b₀ y.2.2 x)

def RulesPiece : Prop :=
  AbelStmt → FreshStmt → MeasStmt → SHeldStmt → R1ExactStmt → Interp1Stmt → Interp2Stmt →
    ConvStmt → RulesStmt

/-! ## B, C. Tree domination and the expansion (o.337-343, o.381-389) -/

/-- `rel:lem:tree`, the step: one more release costs `τ`. The constant and the trees are chosen
before `p₀`, as `KernStmt` needs them there. -/
def TreeStepStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ (b₀ : ℕ) (C : ℝ) (Ts : List Shape),
    ∃ (C' : ℝ) (Ts' : List Shape), ∀ p₀ : ℝ, 0 < p₀ → ∃ d₀ : ℕ, Large d₀ fun d n =>
      ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ (v : Torus d n) (Φ : Term d n → ℝ),
        (∀ t, Φ t ≠ 0 → Wf t) → Dom C Ts v Φ →
        let r := sOf lam + z * tauOf d
        (∀ t' : Term d n, (∑ t : Term d n, Φ t * Next lam r p b₀ t t') ≠ 0 → Wf t') ∧
        Dom (C' * tauOf d) Ts' v (fun t' => ∑ t : Term d n, Φ t * Next lam r p b₀ t t')

/-- `ord:eq:exp` with the coefficients `c_A`. -/
def ExpandStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 4 ≤ q → ∀ p₀ : ℝ, 0 < p₀ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ d₀ : ℕ,
    Large d₀ fun d n => ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ α : Torus d n →₀ ℕ,
      let τ := tauOf d
      let r := sOf lam + z * τ
      let E := Usum lam r p α - ∑ A : Finset (Torus d n), cT lam r p q A * Qf lam r p α A
      c * Zbar lam r p α (2 * q) - C * τ ^ q * Tsum lam r p α ≤ E ∧
      E ≤ C * Zbar lam r p α (2 * q) + C * τ ^ q * Tsum lam r p α

def ExpandPiece : Prop :=
  AbelStmt → MeasStmt → RulesStmt → SignPiece → R1ExactStmt → Interp1Stmt → TreeStepStmt →
      SHeldStmt → ShellStmt →
    ExpandStmt

/-! ## C. The coefficients (o.381-397) -/

/-- Invariance under the automorphisms of the torus. -/
def SymInvStmt : Prop :=
  ∀ (d n q : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Ioo (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (w : Torus d n) (A : Finset (Torus d n)),
      cT lam r p q (A.image (autT σ ε w)) = cT lam r p q A

/-- The aggregated coefficient of a fixed relative position is a polynomial which does not depend
on `p₀`. The empty set has coefficient `0`. -/
def PolyStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 4 ≤ q →
    (∀ (d n : ℕ) (r p : ℝ), 0 < d → r ∈ Set.Ioo (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
      cT lam r p q (∅ : Finset (Torus d n)) = 0) ∧
    (∃ A₀ : MvPolynomial (Fin 3) ℝ, ∀ p₀ : ℝ, 0 < p₀ → ∃ d₀ : ℕ, Large d₀ fun d n =>
      ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ v : Torus d n,
        cT lam (sOf lam + z * tauOf d) p q {v} = ev A₀ (sOf lam + z * tauOf d) p (tauOf d)) ∧
    ∀ P : Pattern, ∃ c : MvPolynomial (Fin 3) ℝ, ∀ p₀ : ℝ, 0 < p₀ → ∃ d₀ : ℕ, Large d₀ fun d n =>
      ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ e : Place P d n,
        cT lam (sOf lam + z * tauOf d) p q (P.img e) = ev c (sOf lam + z * tauOf d) p (tauOf d)

/-- Finitely many patterns carry all coefficients. (`r` must be a density: outside `[0, 1]` the
centred bits do not have mean `0`.) -/
def PatFinStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 4 ≤ q → ∃ Pl : List Pattern, ∃ d₀ : ℕ, Large d₀ fun d n =>
    ∀ r p : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 → ∀ A : Finset (Torus d n),
      2 ≤ A.card → cT lam r p q A ≠ 0 → ∃ P ∈ Pl, ∃ e : Place P d n, P.img e = A

/-- Stand-alone: patterns up to the automorphisms, each set counted a fixed number of times. -/
def PatCountStmt : Prop :=
  ∀ Pl : List Pattern, ∃ (Ql : List (Pattern × ℕ)) (d₀ : ℕ), Large d₀ fun d n =>
    (∀ x ∈ Ql, 1 ≤ x.2) ∧
    (∀ A : Finset (Torus d n), (∃ P ∈ Pl, ∃ e : Place P d n, P.img e = A) →
      (Ql.map fun x => (Finset.univ.filter fun e : Place x.1 d n => x.1.img e = A).card
        / (x.2 : ℚ)).sum = 1) ∧
    (∀ A : Finset (Torus d n), (¬ ∃ P ∈ Pl, ∃ e : Place P d n, P.img e = A) →
      ∀ x ∈ Ql, ∀ e : Place x.1 d n, x.1.img e ≠ A)

/-- `rel:lem:adj` and o.394-396: the adjacent coefficient after two releases. -/
def AdjStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ b₀ : ℕ, 8 ≤ b₀ → ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, ∃ d₀ : ℕ, Large d₀ fun d n =>
    ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ (v : Torus d n) (e : Fin d × Bool),
      |aC lam (sOf lam + z * tauOf d) p b₀ v 2 {v, tstep v e} - bCoef lam p z * tauOf d ^ 3|
        ≤ C * tauOf d ^ 4

/-- `ord:eq:path`: two releases, sites which are not adjacent. -/
def PathStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ b₀ : ℕ, 8 ≤ b₀ → ∃ L₁ : ℕ, ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, ∃ d₀ : ℕ,
    Large d₀ fun d n => ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ v w : Torus d n, 2 ≤ tdist v w →
      |aC lam (sOf lam + z * tauOf d) p b₀ v 2 {v, w}|
        ≤ C * tauOf d * ∑ ℓ ∈ Finset.Icc 1 L₁, ∑ m ∈ Finset.Icc 1 L₁,
            (walkT d n ^ ℓ) v w * (walkT d n ^ m) w v

/-- `ord:eq:kern`. -/
def KernStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 4 ≤ q → ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, ∃ d₀ : ℕ,
    Large d₀ fun d n => ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ v w : Torus d n, v ≠ w →
      (∑ A ∈ Finset.univ.filter (fun A : Finset (Torus d n) => v ∈ A ∧ w ∈ A),
          |cT lam (sOf lam + z * tauOf d) p q A - bCoef lam p z * tauOf d ^ 3 * adjN A|)
        ≤ C * tauOf d ^ 3 * ∑ ℓ ∈ Finset.Icc 1 L₀, (walkT d n ^ ℓ) v w

def KernPiece : Prop := AdjStmt → PathStmt → TreeStepStmt → SymInvStmt → KernStmt

/-- The sum over the sets rewritten with the patterns, and the kernel bound for them. -/
def PatStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 4 ≤ q →
    ∃ (A₀ : MvPolynomial (Fin 3) ℝ) (Ps : List (Pattern × MvPolynomial (Fin 3) ℝ)) (L₀ : ℕ),
      ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, Large d₀ fun d n =>
        ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 →
          let τ := tauOf d
          let r := sOf lam + z * τ
          (∀ α : Torus d n →₀ ℕ,
            ∑ A : Finset (Torus d n), cT lam r p q A * Qf lam r p α A
              = ev A₀ r p τ * Tsum lam r p α + bCoef lam p z * τ ^ 3 * Bsum lam r p α
                + patSum lam r p τ α Ps) ∧
          ∀ v w : Torus d n, v ≠ w →
            patKer r p τ Ps v w ≤ C * τ ^ 3 * ∑ ℓ ∈ Finset.Icc 1 L₀, (walkT d n ^ ℓ) v w

def PatPiece : Prop := SymInvStmt → PolyStmt → PatFinStmt → PatCountStmt → KernStmt → PatStmt

/-! ## D. Deferred arrivals, distant pairs, local mean (o.400-472) -/

/-- The exploration stops, visits what the walk visits, and a site has boundedly many vertices. -/
def ExploStmt : Prop :=
  ∀ H : ℕ, ∃ M : ℕ, ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
    p ∈ Set.Ico (0 : ℝ) 1 → ∀ α : Torus d n →₀ ℕ, ∀ᵐ κ ∂lawT d n lam r p,
      (∃ N, ((Exp.step κ H)^[N] (Exp.start α κ.1.1)).done) ∧
      (∀ x, (explo α H κ).used x ↔ κ ∈ visT α ∅ x) ∧
      (∀ x v w, (explo α H κ).first x = some v → (x, w) ∈ (explo α H κ).acc →
        distg v w ≤ (2 * H : ℕ)) ∧
      ∀ x, ((explo α H κ).acc.filter fun q => decide (q.1 = x)).length ≤ M

/-- The events and the number of deferred deliveries of the exploration are measurable. -/
def ExploMeasStmt : Prop :=
  ∀ (d n H t : ℕ) (α : Torus d n →₀ ℕ) (x y : Torus d n) (A : Finset (Torus d n)),
    MeasurableSet {κ : KEnvV (Torus d n) d | (explo α H κ).far t x y} ∧
    MeasurableSet {κ : KEnvV (Torus d n) d | (explo α H κ).near t A} ∧
    Measurable fun κ : KEnvV (Torus d n) d => (explo α H κ).defer

/-- `ord:eq:prop`. -/
def PropagStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ H : ℕ, ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, ∃ d₀ : ℕ, Large d₀ fun d n =>
    ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ (α : Torus d n →₀ ℕ) (ℓ t : ℕ), 2 ≤ ℓ → 2 ≤ t →
      let r := sOf lam + z * tauOf d
      Qfar lam r p α H ℓ t
        ≤ C * (Qfar lam r p α H (ℓ - 1) (t / 2) + Qfar lam r p α H 1 (t / 2))

/-- The common-ancestor bound. -/
def AncestorStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q L₀ : ℕ, 4 ≤ q → ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, ∃ d₀ : ℕ, Large d₀ fun d n =>
    ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ (α : Torus d n →₀ ℕ) (t : ℕ),
      2 * q + 1 < t → t ≤ Lsize q L₀ →
      let r := sOf lam + z * tauOf d
      Qfar lam r p α (Hsize q L₀) 1 t - Qfar lam r p α (Hsize q L₀) 1 (Lsize q L₀)
        ≤ C * tauOf d ^ q * Tsum lam r p α

/-- `ord:eq:block`. -/
def DeferStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q L₀ : ℕ, 4 ≤ q → ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, ∃ d₀ : ℕ, Large d₀ fun d n =>
    ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ α : Torus d n →₀ ℕ,
      let τ := tauOf d
      let r := sOf lam + z * τ
      EKdef lam r p α (Hsize q L₀) ≤ ENNReal.ofReal
        (C * τ * (2 * d * Qfar lam r p α (Hsize q L₀) 1 (Lsize q L₀)) + C * τ ^ q * Tsum lam r p α)

/-- o.444-448: from one arrival with strong killing there are almost no distant pairs. -/
def SingleFarStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q L₀ : ℕ, 4 ≤ q → ∀ p : ℝ, 0 < p → p < 1 / 8 → ∃ C : ℝ, ∃ d₀ : ℕ,
    Large d₀ fun d n => ∀ z : ℝ, |z| ≤ 2 → ∀ v : Torus d n,
      let r := sOf lam + z * tauOf d
      let α := Finsupp.single v 1
      2 * d * Qfar lam r p α (Hsize q L₀) 1 (Lsize q L₀)
        ≤ C * tauOf d ^ q * Tsum lam r p α

/-- `ord:lem:distant`. -/
def DistantStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q L₀ : ℕ, 4 ≤ q → 1 ≤ L₀ → ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, ∃ d₀ : ℕ,
    Large d₀ fun d n => ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ α : Torus d n →₀ ℕ,
      let τ := tauOf d
      let r := sOf lam + z * τ
      let w := 2 * d * Qfar lam r p α (Hsize q L₀) 1 (Lsize q L₀)
      (∀ ℓ, 1 ≤ ℓ → ℓ ≤ L₀ →
        Qfar lam r p α (Hsize q L₀) ℓ (Lsize q L₀) ≤ C * τ * w + C * τ ^ q * Tsum lam r p α) ∧
      EKdef lam r p α (Hsize q L₀) ≤ ENNReal.ofReal (C * τ * w + C * τ ^ q * Tsum lam r p α)

def DistantPiece : Prop := PropagStmt → AncestorStmt → DeferStmt → ExploMeasStmt → DistantStmt

/-- o.445-452: the split of the sets by the distance of their first vertices. -/
def SplitStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q L₀ : ℕ, 4 ≤ q → 1 ≤ L₀ →
    ∀ (Ps : List (Pattern × MvPolynomial (Fin 3) ℝ)) (C₀ p₀ : ℝ), 0 < p₀ → ∃ C : ℝ, ∃ d₀ : ℕ,
      Large d₀ fun d n => ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ α : Torus d n →₀ ℕ,
        let τ := tauOf d
        let r := sOf lam + z * τ
        (∀ v w : Torus d n, v ≠ w →
          patKer r p τ Ps v w ≤ C₀ * τ ^ 3 * ∑ ℓ ∈ Finset.Icc 1 L₀, (walkT d n ^ ℓ) v w) →
        |bCoef lam p z * τ ^ 3 * Bsum lam r p α + patSum lam r p τ α Ps
            - nearAll lam r p τ z α (Hsize q L₀) (Lsize q L₀) Ps
            - bCoef lam p z * τ ^ 3 * (2 * d * Qfar lam r p α (Hsize q L₀) 1 (Lsize q L₀))|
          ≤ C * τ ^ 3 * ∑ ℓ ∈ Finset.Icc 1 L₀, Qfar lam r p α (Hsize q L₀) ℓ (Lsize q L₀)

def SplitPiece : Prop := ExploStmt → ExploMeasStmt → SplitStmt

/-- Stand-alone: `ord:eq:poisson` has a solution which is rational and regular at `τ = 0`. -/
def PoissonStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 1 ≤ h → ∀ f : State h → MvPolynomial (Fin 3) ℝ,
    ∃ (Na Δ : MvPolynomial (Fin 3) ℝ) (NV : State h → MvPolynomial (Fin 3) ℝ),
      (∀ p ∈ Set.Icc (0 : ℝ) 1, ev Δ (sOf lam) p 0 ≠ 0) ∧
      ∀ r p τ : ℝ, ev Δ r p τ ≠ 0 →
        let a := ev Na r p τ / ev Δ r p τ
        let V := fun t => ev (NV t) r p τ / ev Δ r p τ
        (∀ t, V t - (matAt lam h r p τ).mulVec V t + a * stateFirst t = ev (f t) r p τ) ∧
        initAt lam h false r p τ ⬝ᵥ V = 0

def PoissonPiece : Prop := StateRankStmt → PoissonStmt

/-- `ord:lem:localmean`, for the reward made of the adjacent term and the patterns. -/
def LocalStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q L₀ : ℕ, 4 ≤ q → 1 ≤ L₀ →
    ∀ Ps : List (Pattern × MvPolynomial (Fin 3) ℝ),
    (∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, ∃ d₀ : ℕ, Large d₀ fun d n =>
      ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ v w : Torus d n, v ≠ w →
        patKer (sOf lam + z * tauOf d) p (tauOf d) Ps v w
          ≤ C * tauOf d ^ 3 * ∑ ℓ ∈ Finset.Icc 1 L₀, (walkT d n ^ ℓ) v w) →
    ∃ N Δ : MvPolynomial (Fin 3) ℝ,
      (∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Icc (0 : ℝ) 1 → ev Δ z p 0 ≠ 0) ∧
      ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, ∃ d₀ : ℕ, Large d₀ fun d n =>
        ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ α : Torus d n →₀ ℕ,
          let τ := tauOf d
          let r := sOf lam + z * τ
          |nearAll lam r p τ z α (Hsize q L₀) (Lsize q L₀) Ps
              - ev N z p τ / ev Δ z p τ * Tsum lam r p α|
            ≤ C * τ ^ 3 * (EKdef lam r p α (Hsize q L₀)).toReal

def LocalPiece : Prop :=
  ExploStmt → ExploMeasStmt → StateRankStmt → PoissonStmt → LocalStmt

/-! ## E. The two-sided bound, the calibration, the passage to `ℤ^d` (o.474-502) -/

/-- `rel:eq:mass`. -/
def ConserveStmt : Prop :=
  ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ α : Torus d n →₀ ℕ,
      (∫⁻ κ, jumpsW κ (holdT α ∅ κ).2 ∂lawT d n lam r p) ≠ ⊤ ∧
      Usum lam r p α + (1 - p) * (∫⁻ κ, jumpsW κ (holdT α ∅ κ).2 ∂lawT d n lam r p).toReal
        = sizeT α

/-- The two sides of `ord:eq:alllower` with `A_* = A₀ + N/Δ`. -/
def IsSandwich (lam : ℝ) (q L₀ : ℕ) (A₀ N Δ : MvPolynomial (Fin 3) ℝ) : Prop :=
  (∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Icc (0 : ℝ) 1 → ev Δ z p 0 ≠ 0) ∧
  ∀ p₀ : ℝ, 0 < p₀ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ d₀ : ℕ, Large d₀ fun d n =>
    ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ α : Torus d n →₀ ℕ,
      let τ := tauOf d
      let r := sOf lam + z * τ
      let A := ev A₀ r p τ + ev N z p τ / ev Δ z p τ
      let w := 2 * d * Qfar lam r p α (Hsize q L₀) 1 (Lsize q L₀)
      A * Tsum lam r p α + (bCoef lam p z - C * τ) * τ ^ 3 * w + c * Zbar lam r p α (2 * q)
          - C * τ ^ q * Tsum lam r p α ≤ Usum lam r p α ∧
      Usum lam r p α ≤ A * Tsum lam r p α + (bCoef lam p z + C * τ) * τ ^ 3 * w
          + C * Zbar lam r p α (2 * q) + C * τ ^ q * Tsum lam r p α

/-- `w` is between `0` and `D T`. -/
def WBoundStmt : Prop :=
  ∀ (d n H t : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
    p ∈ Set.Ico (0 : ℝ) 1 → ∀ α : Torus d n →₀ ℕ,
      0 ≤ Qfar lam r p α H 1 t ∧ Qfar lam r p α H 1 t ≤ Tsum lam r p α

def SandwichStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 4 ≤ q → ∃ (L₀ : ℕ) (A₀ N Δ : MvPolynomial (Fin 3) ℝ),
    1 ≤ L₀ ∧ IsSandwich lam q L₀ A₀ N Δ

def SandwichPiece : Prop := JointPiece → DistantStmt → SplitStmt → LocalStmt → SandwichStmt

/-- From the torus to the tree with full history, one arrival and strong killing. -/
def LimitStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ p : ℝ, 0 < p → p < 1 / 8 → ∃ δ : ℝ, 0 < δ ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ r ∈ Set.Icc (sOf lam - δ) (sOf lam + δ),
      Tendsto (fun n => Tsum lam r p (Finsupp.single (0 : Torus d n) 1)) atTop
        (𝓝 (newMean d lam ⊤ r p).toReal) ∧
      Tendsto (fun n => (∫⁻ κ, jumpsW κ (holdT (Finsupp.single (0 : Torus d n) 1) ∅ κ).2
          ∂lawT d n lam r p).toReal) atTop (𝓝 (jumpMean d lam ⊤ r p).toReal)

def LimitPiece : Prop := WalkReadingStmt → LimitStmt

/-- Stand-alone: two regular rational functions which agree to order `q` for `p < 1/8` agree to
order `q` at `p = 1`. -/
def ExtrapStmt : Prop :=
  ∀ (q : ℕ) (N Δ N' Δ' : MvPolynomial (Fin 3) ℝ),
    (∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Icc (0 : ℝ) 1 → ev Δ z p 0 ≠ 0 ∧ ev Δ' z p 0 ≠ 0) →
    (∀ z p : ℝ, |z| ≤ 2 → 0 < p → p < 1 / 8 → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      |ev N z p (tauOf d) / ev Δ z p (tauOf d) - ev N' z p (tauOf d) / ev Δ' z p (tauOf d)|
        ≤ C * tauOf d ^ q) →
    ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ z : ℝ, |z| ≤ 2 →
      |ev N z 1 (tauOf d) / ev Δ z 1 (tauOf d) - ev N' z 1 (tauOf d) / ev Δ' z 1 (tauOf d)|
        ≤ C * tauOf d ^ q

/-- `ord:eq:ident`: `A_*(τ, 1, z) = 1/T_h (s + z τ, 1, τ) + O(τ^q)`, with `T_h = NT/ΔT` of
`ModelRationalStatement`. -/
def CalibStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q h L₀ : ℕ, 4 ≤ q → 2 * q ≤ h → 1 ≤ L₀ →
    ∀ A₀ N Δ : MvPolynomial (Fin 3) ℝ, IsSandwich lam q L₀ A₀ N Δ →
    ∀ ΔT NT : MvPolynomial (Fin 3) ℝ,
      (∀ r p : ℝ, ev ΔT r p 0 = 1 - p * (uOf lam + r)) → (∀ r p : ℝ, ev NT r p 0 = 1) →
      (∃ δ : ℝ, 0 < δ ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ r ∈ Set.Icc (sOf lam - δ) (sOf lam + δ),
        ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 < ev ΔT r p (tauOf d) →
          newMean d lam h r p = ENNReal.ofReal (ev NT r p (tauOf d) / ev ΔT r p (tauOf d))) →
      ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ z : ℝ, |z| ≤ 2 →
        let τ := tauOf d
        let r := sOf lam + z * τ
        |ev A₀ r 1 τ + ev N z 1 τ / ev Δ z 1 τ - ev ΔT r 1 τ / ev NT r 1 τ| ≤ C * τ ^ q

def CalibPiece : Prop :=
  ConserveStmt → LimitStmt → ZbarStmt → SingleFarStmt → ExtrapStmt → ModelRationalStatement →
    FullHistoryStatement → CalibStmt

/-- `ord:prop:lower` on a large torus, with `p` close to `1`. -/
def TorusSusStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q h : ℕ, 4 ≤ q → 2 * q ≤ h → ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ r : ℝ, |r - sOf lam| ≤ 2 * tauOf d → r < rh d lam h - C * tauOf d ^ q → ∀ ε : ℝ, 0 < ε →
      ∃ p₁ : ℝ, p₁ < 1 ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ p ∈ Set.Ico p₁ 1, ∀ α : Torus d n →₀ ℕ,
        (rh d lam h - C * tauOf d ^ q - r - ε) * Tsum lam r p α ≤ (1 + C * tauOf d) * sizeT α

def TorusSusPiece : Prop :=
  SandwichStmt → CalibStmt → ConserveStmt → WBoundStmt → ModelRationalStatement →
    RhExpansionStatement → TorusSusStmt

/-- A finite box with killing is below a large torus. -/
def BoxStmt : Prop :=
  ∀ (d : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (α : Site d →₀ ℕ) (Λ : Finset (Site d)), α.support ⊆ Λ → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      boxVis lam r p α Λ ≤ ENNReal.ofReal (Tsum lam r p (α.mapDomain (toT n)))

/-- `p ↑ 1` and then exhaustion by boxes. -/
def ExhaustStmt : Prop :=
  ∀ (d : ℕ) (lam r : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → ∀ (α : Site d →₀ ℕ) (B : ℝ≥0∞),
    (∀ Λ : Finset (Site d), α.support ⊆ Λ →
      liminf (fun p => boxVis lam r p α Λ) (𝓝[<] (1 : ℝ)) ≤ B) →
    ∫⁻ ω, (RA α ω : ℝ≥0∞) ∂law d lam r ≤ B

/-- The number of visited sites is measurable. -/
def MeasRAStmt : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ α : Site d →₀ ℕ, Measurable (RA α : Env d → ℕ∞)

def SusPiece : Prop :=
  TorusSusStmt → BoxStmt → ExhaustStmt → MeasRAStmt → SusceptibilityStatement

/-! ## F. Consequences (o.480, o.504-508) -/

/-- The single seed is below one arrival at the origin of the i.i.d. environment. -/
def SeedStmt : Prop := ∀ (d : ℕ) (ω : Env d), R ω ≤ RA (Finsupp.single 0 1) ω

/-- Survival is monotone in the density of sleepers. -/
def ThetaMonoStmt : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 0 < d → 0 < lam → ∀ ρ ρ' : ℝ, ρ ∈ Set.Icc (0 : ℝ) 1 →
      ρ' ∈ Set.Icc (0 : ℝ) 1 →
    ρ ≤ ρ' → theta d lam ρ ≤ theta d lam ρ'

/-- `ρ_⋆` is an infimum, so this needs survival at some density: `SurvivalStatement`. -/
def LowerBoundPiece : Prop :=
  SusceptibilityStatement → SeedStmt → ThetaMonoStmt → RhExpansionStatement → SurvivalStatement →
    LowerBoundStatement

def ExpansionPiece : Prop :=
  LowerBoundStatement → UpperBoundStatement → RhExpansionStatement →
    LocalizationStatement ∧ ExpansionStatement ∧ SeedSecondOrderStatement

def GapPiece : Prop := SeedSecondOrderStatement → ArwSecondOrderStatement → GapStatement

def NearPiece : Prop :=
  LocalizationStatement → SurvivalStatement → TailStatement → ThetaMonoStmt →
    NearSurvivalStatement ∧ NearTailStatement ∧ AtThresholdStatement ∧ CorCriticalStatement

end ArwHighDim.Seeded.Lower
