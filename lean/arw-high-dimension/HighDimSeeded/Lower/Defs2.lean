/-
Lower half of the seeded theorem, every order: the objects behind the pieces. DEFINITIONS ONLY.

Module `HighDimSeeded.Lower.Defs2`. "o." is orders.tex (SHA256 173b5ae64274).
-/
import HighDimSeeded.Lower.Defs

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

variable {d n : ℕ}

/-- Graph distance on the torus. -/
def tdist (x y : Torus d n) : ℕ := ∑ i, ((x i - y i).valMinAbs).natAbs

/-! ## Terms `L(S, F, C)` and the two reduction rules (o.309-330) -/

/-- `(S, F, C)`. -/
abbrev Term (d n : ℕ) := Finset (Torus d n) × Finset (Torus d n) × Finset (Torus d n)

/-- `F ⊆ S` and `C` is disjoint from `S`. -/
def Wf (t : Term d n) : Prop := t.2.1 ⊆ t.1 ∧ Disjoint t.2.2 t.1

/-- The value of a term. -/
noncomputable def Lt (lam r p : ℝ) (α : Torus d n →₀ ℕ) (t : Term d n) : ℝ :=
  Lf lam r p α t.1 t.2.1 t.2.2

/-- One held particle at the sites of `E`, the initial sleepers elsewhere. -/
def hitState (E : Finset (Torus d n)) (a : Torus d n → Bool) : Conf (Torus d n) :=
  fun x => if x ∈ E then some 1 else if a x then none else some 0

/-- The release of `j` from `hitState E` on unused instructions. -/
noncomputable def relE (κ : KEnvV (Torus d n) d) (S : Finset (Torus d n)) (j : Torus d n)
    (E : Finset (Torus d n)) (k : ℕ) :=
  levelW tstep κ ↑S j (hitState E κ.1.1, fun _ => 0) k

/-- `x` receives a delivery of depth `1, …, b₀`. -/
def dlv (κ : KEnvV (Torus d n) d) (S : Finset (Torus d n)) (j : Torus d n)
    (E : Finset (Torus d n)) (b₀ : ℕ) (x : Torus d n) : Prop :=
  ∃ k < b₀, x ∈ (relE κ S j E k).2

open scoped Classical in
/-- The truncated product of (R1) when the hit sites of `S ∪ {j}` are `E`. -/
noncomputable def G1 (r : ℝ) (b₀ : ℕ) (S F C : Finset (Torus d n)) (j : Torus d n)
    (E : Finset (Torus d n)) (κ : KEnvV (Torus d n) d) : ℝ :=
  if j ∈ E then
    (∏ i ∈ F, if i ∈ E ∨ dlv κ S j E b₀ i then 1 else 0) *
      ∏ x ∈ C, ((if occW (relE κ S j E b₀).1.1 x then 1 else 0) - r)
  else 0

open scoped Classical in
/-- The truncated increase of `Π_{i ∈ F} I_i` of (R2); `S` is the set which stays held. -/
noncomputable def G2 (b₀ : ℕ) (S F : Finset (Torus d n)) (j : Torus d n)
    (E : Finset (Torus d n)) (κ : KEnvV (Torus d n) d) : ℝ :=
  if j ∈ E then
    (∏ i ∈ F, if i ∈ E ∨ dlv κ S j E b₀ i then (1 : ℝ) else 0) -
      ∏ i ∈ F, if i ∈ E then (1 : ℝ) else 0
  else 0

/-- The coefficient of `Π_{F'} I Π_{C'} (η - r)` in the multilinear interpolation of `G`. -/
noncomputable def coefM (lam r p : ℝ)
    (G : Finset (Torus d n) → KEnvV (Torus d n) d → ℝ) (F' C' : Finset (Torus d n)) : ℝ :=
  (∑ E ∈ F'.powerset, (-1 : ℝ) ^ (F'.card - E.card) *
      ∫ κ, G E κ * ∏ x ∈ C', ((if κ.1.1 x then 1 else 0) - r) ∂lawT d n lam r p) /
    (r * (1 - r)) ^ C'.card

/-- The coefficients of (R1) at `j`. -/
noncomputable def K1 (lam r p : ℝ) (b₀ : ℕ) (t : Term d n) (j : Torus d n) (t' : Term d n) : ℝ :=
  if t'.1 = insert j t.1 ∧ t'.2.1 ⊆ t'.1 ∧ Disjoint t'.2.2 t'.1 then
    coefM lam r p (G1 r b₀ t.1 t.2.1 t.2.2 j) t'.2.1 t'.2.2
  else 0

/-- The coefficients of the increase in (R2) at `j ∈ S`. -/
noncomputable def K2 (lam r p : ℝ) (b₀ : ℕ) (t : Term d n) (j : Torus d n) (t' : Term d n) : ℝ :=
  if t'.1 = t.1 ∧ t'.2.1 ⊆ t'.1 ∧ Disjoint t'.2.2 t'.1 then
    coefM lam r p (G2 b₀ (t.1.erase j) t.2.1 j) t'.2.1 t'.2.2
  else 0

/-! ## Free deletions and conversions, and the reduction (o.323-332, o.371-381) -/

/-- `(S, E, j)`: the increase of `Π_E I` when `j` is released from the `S`-held configuration. -/
abbrev Rel (d n : ℕ) := Finset (Torus d n) × Finset (Torus d n) × Torus d n

/-- The releases used to delete `S \ E` from the held set, averaged over the orders. -/
noncomputable def pathC (S E : Finset (Torus d n)) (x : Rel d n) : ℝ :=
  (∑ j ∈ (S \ E).attach,
      ((if x = (S, E, j.val) then (1 : ℝ) else 0) + pathC (S.erase j.val) E x)) / (S \ E).card
  termination_by S.card
  decreasing_by exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mp j.2).1

/-- The releases in `L(F, F, ∅) - Q(F)`, by inclusion-exclusion (o.373-380). -/
noncomputable def convC (F : Finset (Torus d n)) (x : Rel d n) : ℝ :=
  -∑ E ∈ (F.ssubsets.filter fun E => E.Nonempty).attach,
      (-1 : ℝ) ^ (F.card - E.val.card) * (convC E.val x - pathC F E.val x)
  termination_by F.card
  decreasing_by
    exact Finset.card_lt_card (Finset.mem_ssubsets.mp (Finset.mem_filter.mp E.2).1)

/-- The releases in `L(S, F, ∅) - Q(F)`. -/
noncomputable def freeC (S F : Finset (Torus d n)) (x : Rel d n) : ℝ := convC F x - pathC S F x

/-- One release step: (R1) averaged over `j ∈ C`; for `C = ∅` the free operations first and then
(R2). -/
noncomputable def Next (lam r p : ℝ) (b₀ : ℕ) (t t' : Term d n) : ℝ :=
  if t.2.2.Nonempty then (∑ j ∈ t.2.2, K1 lam r p b₀ t j t') / t.2.2.card
  else ∑ x : Rel d n, freeC t.1 t.2.1 x * K2 lam r p b₀ (x.1, x.2.1, ∅) x.2.2 t'

/-- The coefficients of the terms after `k` release steps from the root `v`. -/
noncomputable def Phi (lam r p : ℝ) (b₀ : ℕ) (v : Torus d n) : ℕ → Term d n → ℝ
  | 0 => fun t => if t = (∅, ∅, {v}) then 1 else 0
  | k + 1 => fun t' => ∑ t : Term d n, Phi lam r p b₀ v k t * Next lam r p b₀ t t'

/-- The coefficient of `Q(A)` which appears after `k` release steps. -/
noncomputable def aC (lam r p : ℝ) (b₀ : ℕ) (v : Torus d n) (k : ℕ) (A : Finset (Torus d n)) : ℝ :=
  ∑ t : Term d n, if t.2.2 = ∅ ∧ t.2.1 = A then Phi lam r p b₀ v k t else 0

/-- `c_A`: all roots, fewer than `q` release steps, `b₀ = 2 q`. -/
noncomputable def cT (lam r p : ℝ) (q : ℕ) (A : Finset (Torus d n)) : ℝ :=
  ∑ v : Torus d n, ∑ k ∈ Finset.range q, aC lam r p (2 * q) v k A

/-- The number of ordered adjacent pairs `(x, x + e)` whose set is `A`. -/
def adjN (A : Finset (Torus d n)) : ℕ :=
  (Finset.univ.filter fun y : Torus d n × (Fin d × Bool) => {y.1, tstep y.1 y.2} = A).card

/-! ## Tree domination (o.332-343) -/

/-- A rooted tree with `k` vertices besides the root, each attached to an earlier one, and the
labels of the three slots. -/
structure Shape where
  k : ℕ
  par : Fin k → Fin (k + 1)
  earlier : ∀ i, (par i).val ≤ i.val
  S : Finset (Fin (k + 1))
  F : Finset (Fin (k + 1))
  C : Finset (Fin (k + 1))

/-- The position of a vertex for the root `v` and the steps `e`. -/
def Shape.pos (T : Shape) (v : Torus d n) (e : Fin T.k → Fin d × Bool) : ℕ → Torus d n
  | 0 => v
  | m + 1 =>
    if h : m < T.k then
      tstep (Shape.pos T v e (min (T.par ⟨m, h⟩).val m)) (e ⟨m, h⟩)
    else v
  termination_by m => m
  decreasing_by omega

/-- The term labelled by the tree. -/
def Shape.term (T : Shape) (v : Torus d n) (e : Fin T.k → Fin d × Bool) : Term d n :=
  (T.S.image fun i => T.pos v e i.val, T.F.image fun i => T.pos v e i.val,
    T.C.image fun i => T.pos v e i.val)

/-- `|Φ|` is at most `C` times the sum of the laws of the labelled trees `Ts` rooted at `v`. -/
def Dom (C : ℝ) (Ts : List Shape) (v : Torus d n) (Φ : Term d n → ℝ) : Prop :=
  ∀ t, |Φ t| ≤ C * (Ts.map fun T =>
    ((Finset.univ.filter fun e : Fin T.k → Fin d × Bool => T.term v e = t).card : ℝ) /
      (2 * d : ℝ) ^ T.k).sum

/-! ## Symmetries of the torus -/

/-- A permutation of the axes, signs and a translation. -/
def autT (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (w x : Torus d n) : Torus d n :=
  fun i => w i + if ε i then x (σ i) else -x (σ i)

/-- The image of a term. -/
def autTerm (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (w : Torus d n) (t : Term d n) : Term d n :=
  (t.1.image (autT σ ε w), t.2.1.image (autT σ ε w), t.2.2.image (autT σ ε w))

/-! ## The release as a tree (used for the sign, o.292-303) -/

/-- The data at an address of the release tree: the new bit and for both possible children the
direction and the retention. -/
abbrev TreeDatum (d : ℕ) := Bool × (Fin 2 → (Fin d × Bool) × Bool)

/-- Independent data: new bit `true` with probability `s`, uniform directions, retention `p`. -/
noncomputable def treeLaw (d : ℕ) (lam p : ℝ) : Measure (List (Fin 2) → TreeDatum d) :=
  Measure.infinitePi fun _ =>
    (coin (sOf lam)).prod (Measure.pi fun _ : Fin 2 =>
      (((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e).prod (coin01 p))

/-- The pending children, out of the first `m`, of the vertex `w` at the site `y`. -/
def treeKids (y : Torus d n) (w : List (Fin 2)) (D : TreeDatum d) (m : ℕ) :
    List (Torus d n × List (Fin 2)) :=
  ((List.finRange 2).filter fun i => decide (i.val < m) && (D.2 i).2).map
    fun i => (tstep y (D.2 i).1, w ++ [i])

/-- One delivery: `1 + a - b` jumps, and the stored bit becomes `b`. -/
def treeDeliver (t : List (Fin 2) → TreeDatum d)
    (q : Conf (Torus d n) × List (Torus d n × List (Fin 2))) (v : Torus d n × List (Fin 2)) :
    Conf (Torus d n) × List (Torus d n × List (Fin 2)) :=
  let b := (t v.2).1
  let m := 1 + (if q.1 v.1 = none then 1 else 0) - (if b then 1 else 0)
  (Function.update q.1 v.1 (if b then none else some 0), q.2 ++ treeKids v.1 v.2 (t v.2) m)

/-- The release of the held particle at `j`, by generations, nothing else held. -/
def treeLevels (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n)) (j : Torus d n) :
    ℕ → Conf (Torus d n) × List (Torus d n × List (Fin 2))
  | 0 => (Function.update st j (if (t []).1 then none else some 0),
      treeKids j [] (t []) (if (t []).1 then 0 else 1))
  | k + 1 =>
    let q := treeLevels t st j k
    q.2.foldl (treeDeliver t) (q.1, [])

/-- Continue from a state with pending deliveries, on unused instructions, nothing held. -/
noncomputable def contW (κ : KEnvV (Torus d n) d) (st : Conf (Torus d n))
    (pend : List (Torus d n)) : ℕ → (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n)
  | 0 => ((st, fun _ => 0), pend)
  | k + 1 =>
    let q := contW κ st pend k
    q.2.foldl (deliverW tstep κ ∅) (q.1, [])

/-- The probability that `j` receives a delivery in the continuation. -/
noncomputable def hitProb (lam r p : ℝ) (j : Torus d n) (st : Conf (Torus d n))
    (pend : List (Torus d n)) : ℝ :=
  (lawT d n lam r p).real {κ | ∃ k, j ∈ (contW κ st pend k).2}

/-! ## The deferred-arrival exploration (o.408-420) -/

/-- A vertex: the number of its tree and its address. -/
abbrev Vtx := ℕ × List ℕ

/-- The state of the exploration. -/
structure Exp (d n : ℕ) where
  conf : Conf (Torus d n)
  cnt : Torus d n → ℕ
  /-- `true`: the forest of the epoch; `false`: the deferred deliveries. -/
  forest : Bool
  queue : List (Torus d n × Vtx)
  dfr : List (Torus d n)
  bdry : List (Torus d n)
  acc : List (Torus d n × Vtx)
  defer : ℕ
  trees : ℕ

/-- The sites with an accepted vertex. -/
def Exp.used (E : Exp d n) (x : Torus d n) : Prop := ∃ w, (x, w) ∈ E.acc

open scoped Classical in
/-- A delivery to `y` which would have the address `w`: accepted at an unused site, and at a used
one if every accepted vertex there lies below the ancestor of `w` at depth `(|w| - H)₊`. -/
def Exp.accepts (H : ℕ) (E : Exp d n) (y : Torus d n) (w : Vtx) : Prop :=
  ∀ w', (y, w') ∈ E.acc → w'.1 = w.1 ∧ w.2.take (w.2.length - H) <+: w'.2

open scoped Classical in
/-- One move of the exploration. -/
noncomputable def Exp.step (κ : KEnvV (Torus d n) d) (H : ℕ) (E : Exp d n) : Exp d n :=
  match E.queue with
  | (y, w) :: rest =>
    let t := localW tstep κ ∅ y (Function.update E.conf y (arrive (E.conf y)), E.cnt)
    if E.forest then
      if E.accepts H y w then
        { E with
          conf := t.1.1, cnt := t.1.2
          queue := rest ++ t.2.mapIdx fun i z => (z, (w.1, w.2 ++ [i]))
          acc := E.acc ++ [(y, w)] }
      else { E with queue := rest, dfr := E.dfr ++ [y], defer := E.defer + 1 }
    else
      { E with
        conf := t.1.1, cnt := t.1.2
        queue := rest ++ (t.2.filter fun z => decide (E.used z)).map fun z => (z, w)
        bdry := E.bdry ++ t.2.filter fun z => !decide (E.used z) }
  | [] =>
    if E.forest then
      { E with forest := false, queue := E.dfr.map fun y => (y, (0, [])), dfr := [] }
    else if E.bdry = [] then E
    else
      { E with
        forest := true
        queue := E.bdry.dedup.mapIdx fun i y => (y, (E.trees + i, []))
        dfr := E.bdry.diff E.bdry.dedup
        bdry := []
        trees := E.trees + E.bdry.dedup.length }

/-- The start: the arrivals are the input of the first epoch. -/
noncomputable def Exp.start (α : Torus d n →₀ ℕ) (a : Torus d n → Bool) : Exp d n where
  conf := fun x => if a x then none else some 0
  cnt := fun _ => 0
  forest := false
  queue := []
  dfr := []
  bdry := (Finsupp.toMultiset α).toList
  acc := []
  defer := 0
  trees := 0

/-- Nothing is left to do. -/
def Exp.done (E : Exp d n) : Prop := E.queue = [] ∧ E.forest = false ∧ E.bdry = []

open scoped Classical in
/-- The finished exploration (the start if it does not finish). -/
noncomputable def explo (α : Torus d n →₀ ℕ) (H : ℕ) (κ : KEnvV (Torus d n) d) : Exp d n :=
  if h : ∃ N, ((Exp.step κ H)^[N] (Exp.start α κ.1.1)).done then
    (Exp.step κ H)^[Nat.find h] (Exp.start α κ.1.1)
  else Exp.start α κ.1.1

/-- The first vertex of a site. -/
def Exp.first (E : Exp d n) (x : Torus d n) : Option Vtx :=
  (E.acc.find? fun q => decide (q.1 = x)).map Prod.snd

/-- The distance of two vertices in the forest. -/
noncomputable def distg (a b : Vtx) : ℕ∞ :=
  if a.1 = b.1 then
    let c := ((List.range (a.2.length + 1)).filter fun k => decide (a.2.take k <+: b.2)).length - 1
    (((a.2.length - c) + (b.2.length - c) : ℕ) : ℕ∞)
  else ⊤

/-- Both sites are used and their first vertices are further apart than `t`. -/
def Exp.far (E : Exp d n) (t : ℕ) (x y : Torus d n) : Prop :=
  x ≠ y ∧ ∃ v w, E.first x = some v ∧ E.first y = some w ∧ (t : ℕ∞) < distg v w

/-- All sites of `A` are used and their first vertices are within `t` of each other. -/
def Exp.near (E : Exp d n) (t : ℕ) (A : Finset (Torus d n)) : Prop :=
  (∀ x ∈ A, E.used x) ∧ ∀ x ∈ A, ∀ y ∈ A, ¬ E.far t x y

/-- `Q_ℓ(t)`. -/
noncomputable def Qfar (lam r p : ℝ) (α : Torus d n →₀ ℕ) (H ℓ t : ℕ) : ℝ :=
  ∫ κ, (∑ x : Torus d n, ∑ y : Torus d n,
    (walkT d n ^ ℓ) x y * ind {κ | (explo α H κ).far t x y} κ) ∂lawT d n lam r p

/-- The mean number `E K` of deferred tree deliveries. -/
noncomputable def EKdef (lam r p : ℝ) (α : Torus d n →₀ ℕ) (H : ℕ) : ℝ≥0∞ :=
  ∫⁻ κ, ((explo α H κ).defer : ℝ≥0∞) ∂lawT d n lam r p

/-- The `L` of o.409. -/
def Lsize (q L₀ : ℕ) : ℕ := 2 ^ (L₀ + 1) * (4 * q + 5)

/-- The lookback depth `H > 2 L + 2`. -/
def Hsize (q L₀ : ℕ) : ℕ := 2 * Lsize q L₀ + 3

/-- The sets whose first vertices are within `L`: the adjacent term and the patterns. -/
noncomputable def nearAll (lam r p τ z : ℝ) (α : Torus d n →₀ ℕ) (H L : ℕ)
    (Ps : List (Pattern × MvPolynomial (Fin 3) ℝ)) : ℝ :=
  bCoef lam p z * τ ^ 3 * (∑ v : Torus d n, ∑ e : Fin d × Bool,
      (lawT d n lam r p).real {κ | (explo α H κ).near L {v, tstep v e}}) +
    (Ps.map fun P => ev P.2 r p τ *
      ∑ e : Place P.1 d n, (lawT d n lam r p).real {κ | (explo α H κ).near L (P.1.img e)}).sum

/-! ## Finite boxes of `ℤ^d` (o.501) -/

/-- The mean number of visited sites of the box `Λ` with killing outside it. -/
noncomputable def boxVis (lam r p : ℝ) (α : Site d →₀ ℕ) (Λ : Finset (Site d)) : ℝ≥0∞ :=
  ∫⁻ κ, ((VisitedW (V := Site d) nbr ↑Λ ∅ α κ).encard : ℝ≥0∞) ∂lawK d lam r p

/-- The class of a lattice site on the torus. -/
def toT (n : ℕ) (x : Site d) : Torus d n := fun i => (x i : ZMod (2 * n + 2))

end ArwHighDim.Seeded.Lower
