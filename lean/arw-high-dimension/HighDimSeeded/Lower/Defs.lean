/-
Lower half of the seeded theorem, every order: the objects on the torus. DEFINITIONS ONLY.

Module `HighDimSeeded.Lower.Defs`. "o." is orders.tex (SHA256 173b5ae64274).
-/
import HighDimSeeded.Lower.Statements
import HighDimSeeded.Shared

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

/-! ## The release of a held particle, by generations (o.284-303) -/

section Release

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- Use one instruction at `y`; a retained jump is not delivered but appended to the list. -/
def emitW (nxt : V → Fin d × Bool → V) (κ : KEnvV V d) (y : V)
    (q : (Conf V × (V → ℕ)) × List V) : (Conf V × (V → ℕ)) × List V :=
  let i := q.1.2 y
  let c := Function.update q.1.2 y (i + 1)
  match κ.1.2 y i with
  | none => ((attempt q.1.1 y, c), q.2)
  | some e => ((leave q.1.1 y, c), if κ.2 y i then q.2 ++ [nxt y e] else q.2)

open scoped Classical in
/-- Topple `y` until it has no more than it may keep; the list of its retained jumps. -/
noncomputable def localW (nxt : V → Fin d × Bool → V) (κ : KEnvV V d) (H : Set V) (y : V)
    (s : Conf V × (V → ℕ)) : (Conf V × (V → ℕ)) × List V :=
  if h : ∃ m : ℕ, actives (((emitW nxt κ y)^[m] (s, [])).1.1 y) ≤ keepsW H y then
    (emitW nxt κ y)^[Nat.find h] (s, [])
  else (s, [])

/-- Deliver one particle to `y` and topple `y`. -/
noncomputable def deliverW (nxt : V → Fin d × Bool → V) (κ : KEnvV V d) (H : Set V)
    (q : (Conf V × (V → ℕ)) × List V) (y : V) : (Conf V × (V → ℕ)) × List V :=
  let t := localW nxt κ H y (Function.update q.1.1 y (arrive (q.1.1 y)), q.1.2)
  (t.1, q.2 ++ t.2)

/-- The release of `j` from the state `s`, the sites of `H` still held: the state after the
deliveries of the depths `≤ k` (the release itself has depth `0`) and the pending deliveries, which
have depth `k + 1`. -/
noncomputable def levelW (nxt : V → Fin d × Bool → V) (κ : KEnvV V d) (H : Set V) (j : V)
    (s : Conf V × (V → ℕ)) : ℕ → (Conf V × (V → ℕ)) × List V
  | 0 => localW nxt κ H j s
  | k + 1 =>
    let q := levelW nxt κ H j s k
    q.2.foldl (deliverW nxt κ H) (q.1, [])

end Release

/-! ## On the torus -/

/-- The torus of even side `2 n + 2`. -/
abbrev Torus (d n : ℕ) := Fin d → ZMod (2 * n + 2)

/-- A step on the torus. -/
def tstep {d n : ℕ} (x : Torus d n) (e : Fin d × Bool) : Torus d n :=
  Function.update x e.1 (x e.1 + if e.2 then 1 else -1)

variable {d n : ℕ}

/-- The law on the torus. -/
noncomputable abbrev lawT (d n : ℕ) (lam r p : ℝ) : Measure (KEnvV (Torus d n) d) :=
  lawKV (Torus d n) d lam r p

/-- Weak stabilization of the torus with `S` held. -/
noncomputable def holdT (α : Torus d n →₀ ℕ) (S : Finset (Torus d n)) (κ : KEnvV (Torus d n) d) :=
  holdK tstep Set.univ ↑S α κ

/-- `I^S_x`. -/
def visT (α : Torus d n →₀ ℕ) (S : Finset (Torus d n)) (x : Torus d n) :
    Set (KEnvV (Torus d n) d) :=
  {κ | x ∈ VisitedW tstep Set.univ ↑S α κ}

/-- `η^S_x`. -/
def occT (α : Torus d n →₀ ℕ) (S : Finset (Torus d n)) (x : Torus d n) :
    Set (KEnvV (Torus d n) d) :=
  {κ | occW (holdT α S κ).1 x = true}

/-- The release of `j` after the weak stabilization with `S` and `j` held. -/
noncomputable def relT (α : Torus d n →₀ ℕ) (S : Finset (Torus d n)) (j : Torus d n)
    (κ : KEnvV (Torus d n) d) (k : ℕ) :=
  levelW tstep κ ↑S j (holdT α (insert j S) κ) k

/-- `η̂_x`: occupied at the truncation depth `b₀`. -/
def occHat (α : Torus d n →₀ ℕ) (b₀ : ℕ) (S : Finset (Torus d n)) (j x : Torus d n) :
    Set (KEnvV (Torus d n) d) :=
  {κ | occW (relT α S j κ b₀).1.1 x = true}

/-- `x` is visited by the truncation depth. -/
def visHat (α : Torus d n →₀ ℕ) (b₀ : ℕ) (S : Finset (Torus d n)) (j x : Torus d n) :
    Set (KEnvV (Torus d n) d) :=
  visT α (insert j S) x ∪ {κ | ∃ k < b₀, x ∈ (relT α S j κ k).2}

/-- `I_j = 1` and `x` receives a delivery after the truncation (depth `> b₀`). -/
def lateEv (α : Torus d n →₀ ℕ) (b₀ : ℕ) (S : Finset (Torus d n)) (j x : Torus d n) :
    Set (KEnvV (Torus d n) d) :=
  visT α (insert j S) j ∩ {κ | ∃ k, b₀ ≤ k ∧ x ∈ (relT α S j κ k).2}

/-- The indicator. -/
noncomputable def ind {Ω : Type} (A : Set Ω) (ω : Ω) : ℝ := A.indicator (fun _ => (1 : ℝ)) ω

/-- `Z_{jx}`. -/
noncomputable def Zj (lam r p : ℝ) (α : Torus d n →₀ ℕ) (b₀ : ℕ) (j x : Torus d n) : ℝ :=
  (lawT d n lam r p).real (lateEv α b₀ ∅ j x)

/-- `𝒵`. -/
noncomputable def Zbar (lam r p : ℝ) (α : Torus d n →₀ ℕ) (b₀ : ℕ) : ℝ :=
  ∑ j : Torus d n, Zj lam r p α b₀ j j

/-- `L(S, F, C)` (o.310). -/
noncomputable def Lf (lam r p : ℝ) (α : Torus d n →₀ ℕ) (S F C : Finset (Torus d n)) : ℝ :=
  ∫ κ, (∏ i ∈ F, ind (visT α S i) κ) * ∏ x ∈ C, (ind (occT α S x) κ - r) ∂lawT d n lam r p

/-- `Q(A)`. -/
noncomputable def Qf (lam r p : ℝ) (α : Torus d n →₀ ℕ) (A : Finset (Torus d n)) : ℝ :=
  Lf lam r p α ∅ A ∅

/-- `T`. -/
noncomputable def Tsum (lam r p : ℝ) (α : Torus d n →₀ ℕ) : ℝ :=
  ∑ v : Torus d n, Qf lam r p α {v}

/-- `U`. -/
noncomputable def Usum (lam r p : ℝ) (α : Torus d n →₀ ℕ) : ℝ :=
  ∑ v : Torus d n, Lf lam r p α ∅ ∅ {v}

/-- `B`: ordered adjacent pairs. -/
noncomputable def Bsum (lam r p : ℝ) (α : Torus d n →₀ ℕ) : ℝ :=
  ∑ v : Torus d n, ∑ e : Fin d × Bool, Qf lam r p α {v, tstep v e}

/-- The matrix of the simple random walk. -/
noncomputable def walkT (d n : ℕ) : Matrix (Torus d n) (Torus d n) ℝ := fun v w =>
  ((Finset.univ.filter fun e : Fin d × Bool => tstep v e = w).card : ℝ) / (2 * d)

/-! ## Relative-position patterns (o.381-384) -/

/-- A finite set of at least two points of `ℤ^m` which uses every axis. -/
structure Pattern where
  m : ℕ
  pts : Finset (Fin m → ℤ)
  two : 2 ≤ pts.card
  full : ∀ k, ∃ v ∈ pts, v k ≠ 0

/-- A placement of a pattern: axes, signs and a translation. -/
abbrev Place (P : Pattern) (d n : ℕ) := (Fin P.m ↪ Fin d) × (Fin P.m → Bool) × Torus d n

/-- The set of sites of a placement. -/
def Pattern.img (P : Pattern) (e : Place P d n) : Finset (Torus d n) :=
  P.pts.image fun v i =>
    e.2.2 i + ∑ k, if e.1 k = i then (((if e.2.1 k then v k else -v k) : ℤ) : ZMod (2 * n + 2))
      else 0

/-- `Σ_{|A|≥2} c_A Q(A)` for coefficients given pattern by pattern. -/
noncomputable def patSum (lam r p τ : ℝ) (α : Torus d n →₀ ℕ)
    (Ps : List (Pattern × MvPolynomial (Fin 3) ℝ)) : ℝ :=
  (Ps.map fun P => ev P.2 r p τ * ∑ e : Place P.1 d n, Qf lam r p α (P.1.img e)).sum

/-- A bound for `Σ_{A ⊇ {v,w}} |c_A|`. -/
noncomputable def patKer (r p τ : ℝ) (Ps : List (Pattern × MvPolynomial (Fin 3) ℝ))
    (v w : Torus d n) : ℝ :=
  (Ps.map fun P => |ev P.2 r p τ| *
    ((Finset.univ.filter fun e : Place P.1 d n => v ∈ P.1.img e ∧ w ∈ P.1.img e).card : ℝ)).sum

/-- `b(p, z)` (o.384). -/
noncomputable def bCoef (lam p z : ℝ) : ℝ :=
  sOf lam * uOf lam * p ^ 2 * (-z + sOf lam * uOf lam * p + sOf lam * uOf lam * p ^ 2)

end ArwHighDim.Seeded.Lower
