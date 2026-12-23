/-
The definitions that the statement about the ball uses, restated under their library names. This file imports only
Mathlib, the same modules as the library does, and nothing from the library of the proof. The code is that of the
definitions in `Sphere/`, and the comparator rejects the solution if a definition used by the statement differs.

The graph lives on `Fin 4 → ℤ` (the cells) times a finite set of vertex types: one hub and eight groups, each with 24
detectors and 192 transmitters. Every edge at a vertex has its own port, so the degree of a vertex is its number of
ports.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.HausdorffDistance

set_option autoImplicit false
noncomputable section
open Finset

namespace Sphere

/-! ## Cells and directions -/

abbrev X := Fin 4 → ℤ
abbrev I := Fin 4 × Bool

def idx (i : I) : ℕ := 2*i.1.val + (if i.2 then 1 else 0)

theorem idx_lt (i : I) : idx i < 8 := by unfold idx; split <;> omega

def opp (i : I) : I := (i.1, !i.2)

def dir (i : I) : X := fun j => if j = i.1 then (if i.2 then -1 else 1) else 0

/-! ## The graph -/

abbrev Label := Bool × Fin 12

abbrev Others (a : Label) := {b : Label // b ≠ a}

inductive Kind
  | H
  | A (i : I) (a : Label)
  | B (i : I) (a : Label) (j : I)
  deriving DecidableEq, Fintype

abbrev V := X × Kind
open Kind

def shift (z : X) (v : V) : V := (v.1+z,v.2)

def fan (i : I) (a : Label) (s : Fin (idx i)) : Label :=
  let c := s.castLE (by have := idx_lt i; omega : idx i ≤ 12)
  (!a.1, if a.1 then a.2 - c else a.2 + c)

def Port : Kind → Type
  | H => (I × Label) ⊕ (I × Label × I)
  | A i _ => Unit ⊕ (Label × I) ⊕ Fin (idx i) ⊕ I
  | B _ a _ => Unit ⊕ Label ⊕ (Others a × I) ⊕ I

instance instPort (k : Kind) : Fintype (Port k) := by
  cases k <;> unfold Port <;> infer_instance

def peer (i : I) (a : Label) (j s : I) : Kind :=
  if s = i then A j a else B (opp i) a j

def endpt : (k : Kind) → Port k → V
  | H, .inl (i,a) => (0,A i a)
  | H, .inr (i,a,j) => (0,B i a j)
  | A _ _, .inl _ => (0,H)
  | A i _, .inr (.inl (b,j)) => (0,B i b j)
  | A i a, .inr (.inr (.inl s)) => (0,A i (fan i a s))
  | A i a, .inr (.inr (.inr s)) => (-dir s,B s a i)
  | B _ _ _, .inl _ => (0,H)
  | B i _ _, .inr (.inl b) => (0,A i b)
  | B i _ _, .inr (.inr (.inl (b,l))) => (0,B i b.val l)
  | B i a j, .inr (.inr (.inr s)) => (dir s,peer i a j s)

def nbr (v : V) (p : Port v.2) : V := shift v.1 (endpt v.2 p)
def Adj (v w : V) := ∃ p : Port v.2, nbr v p = w
def degree (v : V) : ℤ := Fintype.card (Port v.2)
def traceSum (u : V → ℤ) (v : V) : ℤ := ∑ p : Port v.2, u (nbr v p)
def graphLap (u : V → ℤ) (v : V) := traceSum u v - degree v * u v
abbrev Walk := Relation.ReflTransGen Adj

structure GraphFacts : Prop where
  simple : ∀ v, ¬Adj v v
  distinct : ∀ v, Function.Injective (nbr v)
  undirected : ∀ v w, Adj v w → Adj w v
  localFinite : ∀ v, {w | Adj v w}.Finite
  paths : ∀ v w, Walk v w
  units : ∀ v, shift 0 v = v
  compose : ∀ x y v, shift x (shift y v) = shift (x+y) v
  equivariant : ∀ v w z, Adj (shift z v) (shift z w) ↔ Adj v w
  freeAction : ∀ z v, shift z v = v → z = 0
  fundamental : ∃ s : Finset V, ∀ v, ∃ w ∈ s, ∃ z, shift z w = v
  types : Fintype.card Kind = 1729

/-! ## The sandpile with `N` chips at the hub of the cell zero -/

abbrev Field := V → ℤ
def origin : V := (0,H)
def initial (N : ℕ) (v : V) : ℤ := if v = origin then N else 0
def chips (N : ℕ) (u : Field) (v : V) := initial N v + graphLap u v
def boost (u : Field) (s : Finset V) : Field :=
  fun v => u v + if v ∈ s then 1 else 0

/-- `u` counts the topplings of a sequence of legal single topplings. -/
inductive Legal (N : ℕ) : Field → Prop
  | zero : Legal N 0
  | fire {u} (l : Legal N u) (v : V) (ready : degree v ≤ chips N u v) :
      Legal N (boost u {v})

/-- `u` is the odometer: reached by legal topplings, and stable. -/
structure Pile (N : ℕ) (u : Field) : Prop where
  legal : Legal N u
  stable : ∀ v, chips N u v < degree v

/-! ## Scaling and the ball -/

def sq (x : X) : ℝ := ∑ i, (x i : ℝ)^2
def rad (x : X) : ℝ := √(sq x)
def root (n : ℕ) : ℝ := √(√(n:ℝ))

def Sandwich (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ u, Pile N u →
    ∀ x k, (rad x < (c-ε)*root N → 0 < u (x,k)) ∧
      (0 < u (x,k) → rad x < (c+ε)*root N)

abbrev Space := EuclideanSpace ℝ (Fin 4)

def point (x : X) : Space := WithLp.toLp 2 (fun i => (x i : ℝ))
def place (o : Kind → Space) (N : ℕ) (v : V) : Space :=
  (root N)⁻¹ • (point v.1 + o v.2)

def normSq (x : Space) := ‖x‖^2

end Sphere
