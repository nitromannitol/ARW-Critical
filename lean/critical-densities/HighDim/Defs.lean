/-
Definitions for the pieces. Line numbers "l." are those of driven.tex (SHA256 802fbba52fdb).

A step matrix `x` on a finite set of sites: from `i` a particle jumps to `j` with probability
`x i j`, and to the sink with the rest. The bits are independent over the sites, the bits of one
site having the law `β t`, where `t` is the tilt of l.260. Both `x` and `β` are free, so that the
sandpile and the edge variables of l.327 use the same definitions.
-/
import HighDim.Statements
import ArwDensity.Defs

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

/-! ### The finite chain -/

section Chain
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Mean number of sleeping particles at the end, one particle at every site at the start. -/
noncomputable def meanW (lam : ℝ) (x : Matrix V V ℝ) : ℝ :=
  meanCount (ArwMonotonicity.law ⟨x, fun _ => lam⟩ fun _ => 1)

/-- Taylor coefficient of order `n` at `0`, from the right. -/
noncomputable def coef (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  iteratedDerivWithin n f (Set.Ici 0) 0 / n.factorial

/-- Weight `y` on the oriented edges of `E`, nothing elsewhere. -/
noncomputable def ind (E : Finset (V × V)) (y : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => if (i, j) ∈ E then y else 0

/-- The part of the coefficient of degree `n` which uses every edge of `E` (l.327). -/
noncomputable def kappa (lam : ℝ) (n : ℕ) (E : Finset (V × V)) : ℝ :=
  ∑ E' ∈ E.powerset, (-1 : ℝ) ^ (E.card - E'.card) * coef (fun y => meanW lam (ind E' y)) n

def OffDiag (E : Finset (V × V)) : Prop := ∀ e ∈ E, e.1 ≠ e.2

def verts (E : Finset (V × V)) : Finset V := E.image Prod.fst ∪ E.image Prod.snd

/-- The digraph `E` is strongly connected on the sites it touches. -/
def StrongE (E : Finset (V × V)) : Prop :=
  ∀ a ∈ verts E, ∀ b ∈ verts E, Relation.ReflTransGen (fun u v => (u, v) ∈ E) a b

/-- Nonnegative, row sums at most one. -/
def Sub (x : Matrix V V ℝ) : Prop := (∀ i j, 0 ≤ x i j) ∧ ∀ i, ∑ j, x i j ≤ 1

/-- `Sub`, no loops, and every particle leaves in the end. -/
def Good (x : Matrix V V ℝ) : Prop :=
  Sub x ∧ (∀ i, x i i = 0) ∧ Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 0)

end Chain

/-! ### The walk on a finite subset of `ℤ^d` -/

noncomputable def walkM (d : ℕ) (V : Finset (Site d)) : Matrix V V ℝ := (grid d 1 V).P

/-- The coefficient of `p^n` of the mean count at retention `p` (l.327). -/
noncomputable def mcoef (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (n : ℕ) : ℝ :=
  coef (fun p => meanW lam (p • walkM d V)) n

/-! ### Stacks over a step matrix -/

/-- A destination: a site, or `none` for the sink. -/
def Letter (V : Type) := Option V

instance (V : Type) [Fintype V] : Fintype (Letter V) := inferInstanceAs (Fintype (Option V))
instance (V : Type) : MeasurableSpace (Letter V) := ⊤
instance (V : Type) : MeasurableSingletonClass (Letter V) := ⟨fun _ => trivial⟩

section Stacks
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The law of one destination; all in the sink if the row is not a sub-probability. -/
noncomputable def rowPMF (x : V → ℝ) : PMF (Letter V) :=
  if h : (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1 then
    PMF.ofFintype (α := Option V)
      (fun a => a.elim (ENNReal.ofReal (1 - ∑ j, x j)) fun j => ENNReal.ofReal (x j)) (by
        rw [Fintype.sum_option]
        simp only [Option.elim_none, Option.elim_some]
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => h.1 j,
          ← ENNReal.ofReal_add (by linarith [h.2]) (Finset.sum_nonneg fun j _ => h.1 j)]
        simp)
  else PMF.pure (α := Option V) none

noncomputable def net (x : Matrix V V ℝ) : Net V (fun _ => Letter V) :=
  ⟨fun i => rowPMF (x i), fun _ a => a⟩

noncomputable def bitsT (β : ℝ → Measure (ℤ → Bool)) (t : ℝ) : Measure (Bits V) :=
  Measure.infinitePi fun _ : V => β t

/-- The tilted product law of stacks (l.260). -/
noncomputable def mu (β : ℝ → Measure (ℤ → Bool)) (x : Matrix V V ℝ) (t : ℝ) :
    Measure (Env fun _ : V => Letter V) :=
  (net x).law (bitsT β t)

/-- `r_i(m)` of l.152. -/
def rr (b : Bits V) (i : V) (m : ℕ) : ℤ :=
  m + (if b i (-(m : ℤ)) then 1 else 0) - (if b i 0 then 1 else 0)

/-- `w` can be taken back: the negation of the condition in `Gev` (l.154). -/
def Viol (x : Matrix V V ℝ) (ω : Env fun _ : V => Letter V) (w : V → ℕ) : Prop :=
  ∀ j, (w j : ℤ) ≤ -(net x).arr ω.1 (dep ω.2 (fun i => -(w i : ℤ)) - dep ω.2 0) j

/-- `G_ℓ` of l.262. -/
def Gcut (x : Matrix V V ℝ) (ℓ : ℕ) : Set (Env fun _ : V => Letter V) :=
  {ω | ∀ w : V → ℕ, w ≠ 0 → ∑ i, w i ≤ ℓ → ¬ Viol x ω w}

noncomputable def Phi (β : ℝ → Measure (ℤ → Bool)) (x : Matrix V V ℝ) (t : ℝ) : ℝ :=
  (mu β x t (net x).Gev).toReal

noncomputable def Phic (β : ℝ → Measure (ℤ → Bool)) (ℓ : ℕ) (x : Matrix V V ℝ) (t : ℝ) : ℝ :=
  (mu β x t (Gcut x ℓ)).toReal

/-! ### Elementary events (l.262-266) -/

/-- Origin, index of the slot (read at `-index`), target. -/
abbrev Slot (V : Type) (ℓ : ℕ) := V × Fin (ℓ + 1) × V

variable {ℓ : ℕ}

/-- The number of chosen arrows into `j`: the vector `w` of a specification. -/
def nin (S : Finset (Slot V ℓ)) (j : V) : ℕ := (S.filter fun a => a.2.2 = j).card

def sverts (S : Finset (Slot V ℓ)) : Finset V := S.image (fun a => a.1) ∪ S.image fun a => a.2.2

structure IsSpec (S : Finset (Slot V ℓ)) : Prop where
  nonempty : S.Nonempty
  card_le : S.card ≤ ℓ
  slot_inj : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a.2.1 = b.2.1 → a = b
  strong : ∀ u ∈ sverts S, ∀ v ∈ sverts S,
    Relation.ReflTransGen (fun p q => ∃ a ∈ S, a.1 = p ∧ a.2.2 = q) u v

abbrev Spec (V : Type) [Fintype V] [DecidableEq V] (ℓ : ℕ) := {S : Finset (Slot V ℓ) // IsSpec S}

noncomputable instance : Fintype (Spec V ℓ) := Fintype.ofFinite _

def Elem (S : Spec V ℓ) : Set (Env fun _ : V => Letter V) :=
  {ω | ∀ a ∈ S.1, ω.1 a.1 (-(a.2.1.val : ℤ)) = (some a.2.2 : Option V) ∧
    (a.2.1.val : ℤ) < rr ω.2 a.1 (nin S.1 a.1)}

def inter (F : Finset (Spec V ℓ)) : Set (Env fun _ : V => Letter V) := ⋂ S ∈ F, Elem S

def avoid (G : Finset (Spec V ℓ)) : Set (Env fun _ : V => Letter V) := ⋂ S ∈ G, (Elem S)ᶜ

/-- The distinct slots of a family. -/
noncomputable def slots (F : Finset (Spec V ℓ)) : Finset (Slot V ℓ) := F.biUnion fun S => S.1

noncomputable def fverts (F : Finset (Spec V ℓ)) : Finset V := sverts (slots F)

noncomputable def probI (β : ℝ → Measure (ℤ → Bool)) (x : Matrix V V ℝ) (t : ℝ)
    (F : Finset (Spec V ℓ)) : ℝ :=
  (mu β x t (inter F)).toReal

noncomputable def condP (β : ℝ → Measure (ℤ → Bool)) (x : Matrix V V ℝ) (t : ℝ)
    (G F : Finset (Spec V ℓ)) : ℝ :=
  (mu β x t (inter F ∩ avoid G)).toReal / (mu β x t (avoid G)).toReal

/-- The bit part of the probability of an intersection, `c(t)` of l.272. -/
noncomputable def bitP (β : ℝ → Measure (ℤ → Bool)) (F : Finset (Spec V ℓ)) (t : ℝ) : ℝ :=
  (bitsT β t {b : Bits V |
    ∀ S ∈ F, ∀ a ∈ S.1, (a.2.1.val : ℤ) < rr b a.1 (nin S.1 a.1)}).toReal

/-! ### Terms of the expansion: tuples of families -/

noncomputable def tval (β : ℝ → Measure (ℤ → Bool)) (x : Matrix V V ℝ) (t : ℝ)
    (τ : List (Finset (Spec V ℓ))) : ℝ :=
  (τ.map fun F => probI β x t F).prod

noncomputable def tslots (τ : List (Finset (Spec V ℓ))) : ℕ := (τ.map fun F => (slots F).card).sum

noncomputable def tunion (τ : List (Finset (Spec V ℓ))) : Finset (Spec V ℓ) := τ.foldr (· ∪ ·) ∅

/-- A family of sets of sites which cannot be split into two parts which do not meet. -/
def Conn (U : Finset (Finset V)) : Prop :=
  ∀ T ⊂ U, T.Nonempty → ∃ A ∈ T, ∃ B ∈ U \ T, ¬ Disjoint A B

noncomputable def TConn (τ : List (Finset (Spec V ℓ))) : Prop :=
  Conn ((tunion τ).image fun S => sverts S.1)

/-- A term of bounded size: `M` factors of at most `M` elementary events, connected. -/
def Bounded (M : ℕ) (τ : List (Finset (Spec V ℓ))) : Prop :=
  τ.length ≤ M ∧ (∀ F ∈ τ, F.card ≤ M) ∧ TConn τ

/-- The two facts which make the recursion of l.283-301 converge. -/
def Small (β : ℝ → Measure (ℤ → Bool)) (ℓ B : ℕ) (x : Matrix V V ℝ) (t : ℝ) : Prop :=
  (∀ G F : Finset (Spec V ℓ), F.card ≤ B →
    0 < (mu β x t (avoid G)).toReal ∧ condP β x t G F ≤ 2 * probI β x t F) ∧
  ∀ v : V, ∑ S ∈ Finset.univ.filter (fun S : Spec V ℓ => v ∈ sverts S.1),
    probI β x t {S} ≤ 1 / (4 * (ℓ + 1) * (B + 1))

/-! ### Expansions: finitely many terms and remainders

The terms are tuples of families, so they depend neither on the bit law, the matrix nor the tilt. -/

structure Exp (V : Type) [Fintype V] [DecidableEq V] (ℓ : ℕ) where
  T : Finset (List (Finset (Spec V ℓ)))
  R : Finset (List (Finset (Spec V ℓ)))
  c : List (Finset (Spec V ℓ)) → ℝ
  r : List (Finset (Spec V ℓ)) → ℝ

def Exp.Approx (E : Exp V ℓ) (β : ℝ → Measure (ℤ → Bool)) (x : Matrix V V ℝ) (t a : ℝ) : Prop :=
  |a - ∑ τ ∈ E.T, E.c τ * tval β x t τ| ≤ ∑ τ ∈ E.R, E.r τ * tval β x t τ

/-- The number of events of a tuple, counted factor by factor. It adds under concatenation,
and `tevents τ < 2 ^ tslots τ`, since the events of one factor are distinct nonempty sets of its
slots. -/
def tevents (τ : List (Finset (Spec V ℓ))) : ℕ := (τ.map fun F => F.card).sum

/-- Bounded coefficients, and every remainder has at least `m` events (l.303). -/
def Exp.Coeffs (E : Exp V ℓ) (C : ℝ) (m : ℕ) : Prop :=
  (∀ τ, |E.c τ| ≤ C ∧ 0 ≤ E.r τ ∧ E.r τ ≤ C) ∧ ∀ τ ∈ E.R, m ≤ tevents τ

/-- `τ`, with the set `W` added to its supports, is connected. -/
noncomputable def ConnTo (W : Finset V) (τ : List (Finset (Spec V ℓ))) : Prop :=
  Conn (insert W ((tunion τ).image fun S => sverts S.1))

/-- Every term contains the family `F` and is connected to its support. -/
def Exp.Fits (E : Exp V ℓ) (M : ℕ) (C : ℝ) (m : ℕ) (F : Finset (Spec V ℓ)) : Prop :=
  (∀ τ ∈ E.T ∪ E.R, τ.length ≤ M ∧ (∀ G ∈ τ, G.card ≤ M) ∧ F ⊆ tunion τ ∧ ConnTo (fverts F) τ)
  ∧ E.Coeffs C m

/-- Every term is connected to a family of events each of which meets `W`: the denominators
of `eq:rec`, which are connected only after multiplication by the numerator. -/
def Exp.Hangs (E : Exp V ℓ) (M : ℕ) (C : ℝ) (m : ℕ) (W : Finset V) : Prop :=
  (∀ τ ∈ E.T ∪ E.R, τ.length ≤ M ∧ (∀ G ∈ τ, G.card ≤ M) ∧
    ∃ I ⊆ tunion τ, (∀ S ∈ I, ¬ Disjoint (sverts S.1) W) ∧ ConnTo (fverts I) τ)
  ∧ E.Coeffs C m

end Stacks

/-- `c(t)` has two bounded derivatives, uniformly in the sites. -/
def SmoothBits (β : ℝ → Measure (ℤ → Bool)) : Prop :=
  ∀ ℓ M : ℕ, ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Spec V ℓ)),
    F.card ≤ M → ContDiff ℝ 2 (bitP β F) ∧
      ∀ k ≤ 2, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv k (bitP β F) t| ≤ C

/-- The mean of a bit at `0` after the tilt (l.260). -/
noncomputable def tilt (b t : ℝ) : ℝ := b * Real.exp t / (1 - b + b * Real.exp t)

/-- Bits of one site for activated random walk: the bit at `0` is tilted. -/
noncomputable def arwSite (s t : ℝ) : Measure (ℤ → Bool) :=
  Measure.infinitePi fun k : ℤ => (coin (if k = 0 then tilt s t else s)).toMeasure

instance (s t : ℝ) : IsProbabilityMeasure (arwSite s t) := by
  unfold arwSite; infer_instance

/-- The coefficient of `p^n` of `log P_t(G_ℓ)` at retention `p`. -/
noncomputable def pcoef (β : ℝ → Measure (ℤ → Bool)) (ℓ d : ℕ) (V : Finset (Site d)) (n : ℕ)
    (t : ℝ) : ℝ :=
  coef (fun p => Real.log (Phic β ℓ (p • walkM d V) t)) n

/-! ### The last sentence of `t:main` (l.70)

Stated here, beside `MainARWExpansion`; `Statements.lean` is unchanged. -/

/-- The coefficient of `(2d)^-m` read off the polynomials `P n` of the degrees `m ≤ n ≤ 2m`. -/
noncomputable def coeffOf (P : ℕ → Polynomial ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (2 * m + 1), if m ≤ n then (P n).coeff (n - m) / 2 ^ (n - m) else 0

/-- `t:main` for activated random walk, with the coefficient of order `(2d)^-m` determined by the
Taylor coefficients through degree `2m` of the driven particle count on finite cubes. -/
def MainARWCoeffs : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ P : ℕ → Polynomial ℝ,
    (∀ n : ℕ, 2 * (P n).natDegree ≤ n ∧ ∀ d : ℕ, 1 ≤ d →
      Tendsto (fun w => mcoef d lam (cube d w) n / (w : ℝ) ^ d) atTop
        (𝓝 ((P n).eval (d : ℝ) / (2 * (d : ℝ)) ^ n))) ∧
    CoeffARW lam (coeffOf P) ∧ HasExpansion (fun d => (rhoC d lam : ℝ)) (coeffOf P)

end ArwHighDim
