/-
The truncated-history branching process as a process on a countable state space: a state records the
processed descendants of a vertex through relative depth `h - 1`, with the number of pending children
of the vertices of depth `h - 1`. Definitions, and the statement that the expected numbers of
vertices of the tree are read off this process.

The vertices of the binary tree are numbered as in a heap: the root is `1`, the children of `i` are
`2 i` and `2 i + 1`, the depth of `i` is `Nat.log2 i`. Breadth-first order is the order of the
numbers. The sites are in any commutative group `G`, so that the lattice and the tori need no second
definition. The parameters `r` (density of old bits) and `p` (retention of a jump) are real or
complex.
-/
import LongRange.Statements

open MeasureTheory ArwMonotonicity
open scoped ENNReal

namespace ArwLongrange

variable {G : Type} [AddCommGroup G] [DecidableEq G] {𝕜 : Type} [RCLike 𝕜] {h : ℕ}

/-- A step law with all masses at most `δ`. -/
def IsStepLaw (P : G → ℝ) (δ : ℝ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ HasSum P 1 ∧ ∀ x, P x ≤ δ

/-! ## Trees -/

/-- What is recorded at a vertex: the step from its parent, the bit which it stored, whether the
visit was new, and the number of its retained children. -/
structure TCell (G : Type) where
  step : G
  bit : Bool
  new : Bool
  kids : Fin 3
  deriving DecidableEq

/-- The record of a vertex which is not there. -/
def blank : TCell G := ⟨0, false, false, 0⟩

/-- Vertex `i` is there: every vertex on the way from the root has enough children. -/
def Present (t : ℕ → TCell G) (i : ℕ) : Prop :=
  1 ≤ i ∧ ∀ k < Nat.log2 i, i / 2 ^ k % 2 < ((t (i / 2 ^ (k + 1))).kids : ℕ)

instance (t : ℕ → TCell G) (i : ℕ) : Decidable (Present t i) := by
  unfold Present
  infer_instance

/-- The site of vertex `i` relative to the root: the sum of the steps on the way from the root. -/
def posOf (t : ℕ → TCell G) (i : ℕ) : G :=
  ∑ k ∈ Finset.range (Nat.log2 i), (t (i / 2 ^ k)).step

/-- The bit of the last vertex before `m`, in breadth-first order, which is at the site `x`. -/
def lastBit (t : ℕ → TCell G) (m : ℕ) (x : G) : Option Bool :=
  ((List.range m).reverse.find? fun j => decide (Present t j ∧ posOf t j = x)).map
    fun j => (t j).bit

/-! ## One visit -/

/-- The probability that a Bernoulli(`q`) bit is `b`. -/
def bern (q : 𝕜) (b : Bool) : 𝕜 := if b then q else 1 - q

/-- The probability that `k` of `n` jumps are retained, each with probability `p`. -/
def binw (p : 𝕜) (n k : ℕ) : 𝕜 := (n.choose k : 𝕜) * p ^ k * (1 - p) ^ (n - k)

/-- The average over the new bit `b` and the number `k` of retained children of a visit which reads
the bit `a`. -/
def emitSum (s : ℝ) (p : 𝕜) (a : Bool) (g : Bool → Fin 3 → 𝕜) : 𝕜 :=
  ∑ b : Bool, ∑ k : Fin 3, bern (s : 𝕜) b * binw p (1 + a.toNat - b.toNat) k * g b k

/-- The average over the old bit: the bit `o` of an earlier visit, or else a new Bernoulli(`r`) bit.
The second argument of `g` says whether the visit is new. -/
def oldSum (r : 𝕜) (o : Option Bool) (g : Bool → Bool → 𝕜) : 𝕜 :=
  match o with
  | some a => g a false
  | none => r * g true true + (1 - r) * g false true

/-- The average of `g` over the visit to vertex `m`, if it is there. -/
noncomputable def visit (P : G → ℝ) (s : ℝ) (r p : 𝕜) (m : ℕ) (g : (ℕ → TCell G) → 𝕜)
    (t : ℕ → TCell G) : 𝕜 :=
  if Present t m then
    ∑' x : G, (P x : 𝕜) * oldSum r (lastBit t m (posOf t (m / 2) + x)) fun a n =>
      emitSum s p a fun b k => g (Function.update t m ⟨x, b, n, k⟩)
  else g t

/-- The average of `g` after the vertices of `l` have been visited in this order. -/
noncomputable def visits (P : G → ℝ) (s : ℝ) (r p : 𝕜) :
    List ℕ → ((ℕ → TCell G) → 𝕜) → (ℕ → TCell G) → 𝕜
  | [], g => g
  | m :: l, g => visit P s r p m (visits P s r p l g)

/-! ## The state space -/

/-- A state: the vertices of depth at most `h - 1` (entry `0` is not used). -/
abbrev TState (G : Type) (h : ℕ) := Fin (2 ^ h) → TCell G

/-- A state as a tree. -/
def TState.tree (t : TState G h) : ℕ → TCell G :=
  fun i => if hi : i < 2 ^ h then t ⟨i, hi⟩ else blank

/-- The state of the child `j` of the root: its subtree, with the step to its root erased. -/
def childState (h : ℕ) (t : ℕ → TCell G) (j : Fin 2) : TState G h := fun i =>
  let c := t ((i : ℕ) + (1 + (j : ℕ)) * 2 ^ Nat.log2 i)
  if (i : ℕ) = 0 then blank else if (i : ℕ) = 1 then { c with step := 0 } else c

/-- The number `W` of pending visits at depth `h`. -/
def frontier (t : TState G h) : ℕ :=
  ∑ i ∈ Finset.Ico (2 ^ (h - 1)) (2 ^ h),
    if Present t.tree i then ((t.tree i).kids : ℕ) else 0

/-- `W` as a function on states. -/
def Wfun (t : TState G h) : 𝕜 := (frontier t : 𝕜)

/-- The flag `F`: the root was a new visit. -/
def Ffun (t : TState G h) : 𝕜 := if (t.tree 1).new then 1 else 0

/-- The mean operator `M`: the vertices of depth `h` are visited, and `f` is summed over the states
of the children of the root. -/
noncomputable def meanOp (P : G → ℝ) (s : ℝ) (r p : 𝕜) (f : TState G h → 𝕜) (t : TState G h) : 𝕜 :=
  visits P s r p (List.range' (2 ^ h) (2 ^ h))
    (fun T => ∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then f (childState h T j) else 0) t.tree

/-- The mean product of `f` on the first child state and `g` on the second; `0` if the root has
fewer than two children. -/
noncomputable def pairOp (P : G → ℝ) (s : ℝ) (r p : 𝕜) (f g : TState G h → 𝕜) (t : TState G h) :
    𝕜 :=
  visits P s r p (List.range' (2 ^ h) (2 ^ h))
    (fun T => if ((T 1).kids : ℕ) = 2 then f (childState h T 0) * g (childState h T 1) else 0)
    t.tree

/-- The average of `f` over the state of a root. The root reads the bit `a` if `o = some a`, and a
Bernoulli(`r`) bit if `o = none`; in both cases its visit is new. -/
noncomputable def rootMean (P : G → ℝ) (s : ℝ) (r p : 𝕜) (o : Option Bool)
    (f : TState G h → 𝕜) : 𝕜 :=
  oldSum r o fun a _ => emitSum s p a fun b k =>
    visits P s r p (List.range' 2 (2 ^ h - 2)) (fun T => f fun i => T i)
      (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩)

/-- The law `ν` of the state of an i.i.d. root, as a mean. -/
noncomputable def nu (P : G → ℝ) (s : ℝ) (r p : 𝕜) (f : TState G h → 𝕜) : 𝕜 :=
  rootMean P s r p none f

/-- The law `ν₀` of the state of a root which reads the bit `0`, as a mean. -/
noncomputable def nuZero (P : G → ℝ) (s : ℝ) (r p : 𝕜) (f : TState G h → 𝕜) : 𝕜 :=
  rootMean P s r p (some false) f

/-! ## The whole tree -/

/-- `j` is `a` or a descendant of `a`. -/
def Under (a j : ℕ) : Prop := j / 2 ^ (Nat.log2 j - Nat.log2 a) = a

instance (a j : ℕ) : Decidable (Under a j) := by
  unfold Under
  infer_instance

/-- `lastBit` with lookback `h`: only the visits under the ancestor of `m` which is `h` generations
up are read, and all visits if `m` is less than `h` generations deep. -/
def lastBitBack (h : ℕ) (t : ℕ → TCell G) (m : ℕ) (x : G) : Option Bool :=
  ((List.range m).reverse.find? fun j =>
    decide (Present t j ∧ posOf t j = x ∧ Under (max 1 (m / 2 ^ h)) j)).map fun j => (t j).bit

/-- The average of `g` over the visit to vertex `m` of the whole tree, with lookback `h`. -/
noncomputable def visitBack (P : G → ℝ) (s : ℝ) (r p : 𝕜) (h m : ℕ) (g : (ℕ → TCell G) → 𝕜)
    (t : ℕ → TCell G) : 𝕜 :=
  if Present t m then
    ∑' x : G, (P x : 𝕜) * oldSum r (lastBitBack h t m (posOf t (m / 2) + x)) fun a n =>
      emitSum s p a fun b k => g (Function.update t m ⟨x, b, n, k⟩)
  else g t

/-- The visits of `l` in this order, with lookback `h`. -/
noncomputable def visitsBack (P : G → ℝ) (s : ℝ) (r p : 𝕜) (h : ℕ) :
    List ℕ → ((ℕ → TCell G) → 𝕜) → (ℕ → TCell G) → 𝕜
  | [], g => g
  | m :: l, g => visitBack P s r p h m (visitsBack P s r p h l g)

/-- The mean number of vertices of depth `m` in the tree with lookback `h`: the root is new with an
old bit of density `r`, and the vertices `2, …, 2 ^ (m + 1) - 1` are visited in this order. -/
noncomputable def depthMean (P : G → ℝ) (s : ℝ) (r p : 𝕜) (h m : ℕ) : 𝕜 :=
  oldSum r none fun a _ => emitSum s p a fun b k =>
    visitsBack P s r p h (List.range' 2 (2 ^ (m + 1) - 2))
      (fun T => (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (Present T)).card : 𝕜))
      (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩)

/-! ## The tree and the process on states -/

/-- The vertex with address `w` is processed at some time. -/
def Visited {d : ℕ} (h : ℕ) (ω : List (Fin 2) → Mark d) (w : List (Fin 2)) : Prop :=
  ∃ n : ℕ, ∃ v ∈ ((explore h ω)^[n] ([], [([], 0)])).1, v.addr = w

/-- **Lines 103 and 105: the tree of `explore` is the tree visited in the order of the heap
numbers**, at retention `p = 1`, where a visit has `1 + a - b` children.

Route: the queue of `explore` holds the present vertices in the order of the heap numbers, the
list of processed vertices has the most recent first, and the condition on the address is `Under`.
So for fixed marks the two processes agree. The marks at different addresses are independent
(`markLaw` is a product), and each is used at one visit, so the mean is taken one visit after
another. -/
def TreeMarkPiece : Prop :=
  ∀ (d h : ℕ), 1 ≤ h → ∀ lam α r δ : ℝ, 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
    IsStepLaw (fun x : Site d => stepP α x) δ → ∀ m : ℕ,
      depthMean (fun x : Site d => stepP α x) (sOf lam) r 1 h m
        = ∑ w : Fin m → Fin 2, (markLaw d lam α r).real {ω | Visited h ω (List.ofFn w)}

/-- **Line 105: the expected number of vertices of the tree at depth `m` is read off the state of
the root when `m < h`, and is `ν M^j W` when `m = h + j`.**

Route: a visit which is not read sums to `1`, so the visits deeper than the counted depth drop out.
A vertex of depth `j + h` or more reads only visits under its ancestor of depth `j`. So visits under
different vertices of depth `j` commute, and by linearity the mean number of vertices below one of
them is that of its state, moved on by `meanOp`. The states of two siblings are not independent;
only their single laws are used. Induction on `j`. -/
def TreeStatePiece : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ →
    ∀ (𝕜 : Type) [RCLike 𝕜] (s : ℝ) (r p : 𝕜) (h : ℕ), 1 ≤ h →
      (∀ m < h,
        nu (h := h) P s r p
            (fun t => (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (Present t.tree)).card : 𝕜))
          = depthMean P s r p h m) ∧
      ∀ j : ℕ, nu (h := h) P s r p ((meanOp P s r p)^[j] Wfun) = depthMean P s r p h (h + j)

end ArwLongrange
