import LongRange.StageBBox
import LongRange.StageBFarCut

/-!
The definitions behind `BoxReadPiece`: the marks read for one box trial, the trial and the box
exploration written on these marks, and the order in which the marks are read.
-/

open MeasureTheory ArwMonotonicity
open scoped ENNReal

namespace ArwLongrange.StageB.BoxRead

open ArwLongrange.Forest (readOut)

variable {d : ℕ}

/-- The mark of one jump: kind and short step, and the long jump. -/
abbrev TrialMark (d : ℕ) := (Fin 3 × Site d) × Site d

/-- One value read: a start bit, a new bit, a mark. A place uses one of the three. -/
abbrev ReadVal (d : ℕ) := Bool × Bool × TrialMark d

/-- A site, an index, and which of the three. -/
abbrev Place (d : ℕ) := Site d × ℕ × Fin 3

/-- An address of the tree and which of the three. -/
abbrev Spot := List (Fin 2) × Fin 3

/-- The long jump is kept only for a mark of the long kind. -/
def tidy (q : TrialMark d) : TrialMark d := (q.1, if q.1.1 = 1 then q.2 else 0)

/-- The mark of one jump from offset `o`, step `y` and uniform `u`. -/
noncomputable def oneMark (d k : ℕ) (α c : ℝ) (o y : Site d) (u : ℝ) : TrialMark d :=
  let t := stepKind d k α c o y u
  ((t.1, if t.1 = 0 then y else 0), if t.1 = 1 then t.2.1 else 0)

/-- The law of a mark. -/
noncomputable def markLaw (d k : ℕ) (α c : ℝ) : Measure (TrialMark d) :=
  ((kindLaw d α (shortSteps d k α) (c * (boxSide d k α : ℝ) ^ (-α))).prod (stepLaw d α)).map tidy

/-- The law of one value read, with the long jump not yet tidied. -/
noncomputable def readLaw (d k : ℕ) (lam α r c : ℝ) : Measure (ReadVal d) :=
  (coin r).prod ((coin (sOf lam)).prod
    ((kindLaw d α (shortSteps d k α) (c * (boxSide d k α : ℝ) ^ (-α))).prod (stepLaw d α)))

/-- The offset from the centre of box `i`, set to `0` outside the box. -/
noncomputable def offset (d k : ℕ) (α : ℝ) (i x : Site d) : Site d :=
  open Classical in
  if ∀ t, 2 * |x t - (boxSide d k α : ℤ) * i t| ≤ (boxSide d k α : ℤ)
  then x - (boxSide d k α : ℤ) • i else 0

/-- The start bits, new bits and marks by site, and the spare steps of box `i`. -/
noncomputable def srcFields (d k : ℕ) (α c : ℝ) (i : Site d) (ζ : Source d) :
    ((Site d → Bool) × (Site d → ℕ → Bool) × (Site d → ℕ → TrialMark d)) × (ℕ → Site d) :=
  ((ζ.1.1, fun x => gapBit (ζ.1.2 x),
    fun x j => oneMark d k α c (offset d k α i x) (gapDir (ζ.1.2 x) j) (ζ.2.1 x j)), ζ.2.2 i)

/-- The fields by site taken from one family over places. -/
def fieldsOf (ξ : Place d → ReadVal d) :
    (Site d → Bool) × (Site d → ℕ → Bool) × (Site d → ℕ → TrialMark d) :=
  (fun x => (ξ (x, 0, 0)).1, fun x n => (ξ (x, n, 1)).2.1, fun x n => (ξ (x, n, 2)).2.2)

/-- The box marks taken from one family over addresses. -/
def boxMarksOf (η : Spot → ReadVal d) : List (Fin 2) → BoxMark d :=
  fun w => ((η (w, 0)).1, (η (w, 1)).2.1, (η (w, 2)).2.2.1)

/-- The long jumps taken from one family over addresses. -/
def jumpsOf (η : Spot → ReadVal d) : List (Fin 2) → Site d := fun w => (η (w, 2)).2.2.2

/-- `trialStep` on the fields; the list holds the long jumps. -/
def fieldStep (x₀ : Site d) (A : Site d → Bool) (B : Site d → ℕ → Bool)
    (K : Site d → ℕ → TrialMark d) :
    Exploration d × List (Site d) → Exploration d × List (Site d)
  | ((done, []), l) => ((done, []), l)
  | ((done, (w, x) :: rest), l) =>
    let n := (done.filter fun v => decide (v.pos = x)).length
    let a : Bool := if x = x₀ then false else A x
    let old : Bool := if n = 0 then a else B x (n - 1 + a.toNat)
    let new : Bool := B x (n + a.toNat)
    let first := gapCount (B x) a n
    let out := (List.range (1 + old.toNat - new.toNat)).map fun t =>
      (w ++ [Fin.ofNat 2 t], K x (first + t))
    ((⟨w, x, new⟩ :: done,
        rest ++ (out.filter fun p => decide (p.2.1.1 = 0)).map fun p => (p.1, x + p.2.1.2)),
      l ++ (out.filter fun p => decide (p.2.1.1 = 1)).map fun p => p.2.2)

/-- `boxStep` keeping the addresses of the long jumps instead of their number. -/
def boxStepL (ω : List (Fin 2) → BoxMark d) :
    Exploration d × List (List (Fin 2)) → Exploration d × List (List (Fin 2))
  | ((done, []), l) => ((done, []), l)
  | ((done, (w, x) :: rest), l) =>
    let old : Bool :=
      match done.find? fun v => decide (v.pos = x) with
      | some v => v.bit
      | none => if w = [] then false else (ω w).1
    let new : Bool := (ω w).2.1
    let children := (List.range (1 + old.toNat - new.toNat)).map fun i => w ++ [Fin.ofNat 2 i]
    ((⟨w, x, new⟩ :: done,
        rest ++ (children.filter fun a => decide ((ω a).2.2.1 = 0)).map
          fun a => (a, x + (ω a).2.2.2)),
      l ++ children.filter fun a => decide ((ω a).2.2.1 = 1))

/-- The state of the reading: the exploration and the start bits of the visited sites. -/
abbrev SchedState (d : ℕ) := Exploration d × List (Site d × Bool)

/-- The start bit of the head site: `false` at the root site, the first value of the step at a new
site, the stored bit at an old one. -/
def startBit (x₀ x : Site d) (σ : SchedState d) (r : Fin 4 → ReadVal d) : Bool :=
  if x = x₀ then false
  else match σ.2.find? fun p => decide (p.1 = x) with
    | some p => p.2
    | none => (r 0).1

/-- The bit of the last visit at the head site, or its start bit. -/
def oldBit (x₀ x : Site d) (σ : SchedState d) (r : Fin 4 → ReadVal d) : Bool :=
  match σ.1.1.find? fun v => decide (v.pos = x) with
  | some v => v.bit
  | none => startBit x₀ x σ r

/-- One step of the exploration from the four values read for it. -/
def schedStep (x₀ : Site d) (r : Fin 4 → ReadVal d) (σ : SchedState d) : SchedState d :=
  match σ.1.2 with
  | [] => σ
  | (w, x) :: rest =>
    let new : Bool := (r 1).2.1
    let out := (List.range (1 + (oldBit x₀ x σ r).toNat - new.toNat)).map fun t =>
      (w ++ [Fin.ofNat 2 t], (r (Fin.ofNat 4 (2 + t))).2.2)
    ((⟨w, x, new⟩ :: σ.1.1,
        rest ++ (out.filter fun p => decide (p.2.1.1 = 0)).map fun p => (p.1, x + p.2.1.2)),
      if σ.2.any (fun p => decide (p.1 = x)) then σ.2 else (x, startBit x₀ x σ r) :: σ.2)

/-- Read `t` of a step: the start bit, the new bit, the marks of the two children. -/
def schedRead (x₀ : Site d) (σ : SchedState d) (r : Fin 4 → ReadVal d) (t : ℕ) :
    Option (Place d × Spot) :=
  match σ.1.2 with
  | [] => none
  | (w, x) :: _ =>
    let n := (σ.1.1.filter fun v => decide (v.pos = x)).length
    let a := startBit x₀ x σ r
    let old := oldBit x₀ x σ r
    let new : Bool := (r 1).2.1
    let first := if n = 0 then 0 else n + a.toNat - old.toNat
    if t = 0 then
      if n = 0 ∧ x ≠ x₀ then some ((x, 0, 0), (w, 0)) else none
    else if t = 1 then some ((x, n + a.toNat, 1), (w, 1))
    else if t - 2 < 1 + old.toNat - new.toNat then
      some ((x, first + (t - 2), 2), (w ++ [Fin.ofNat 2 (t - 2)], 2))
    else none

/-- The reading order: read `n` is read `n % 4` of step `n / 4`. -/
def boxSched (x₀ : Site d) (n : ℕ) (u : Fin n → ReadVal d) : Option (Place d × Spot) :=
  let v : ℕ → ReadVal d := fun j => if h : j < n then u ⟨j, h⟩ else default
  let σ := (List.range (n / 4)).foldl (fun σ s => schedStep x₀ (fun t => v (4 * s + t.val)) σ)
    (([], [([], x₀)]), [])
  schedRead x₀ σ (fun t => v (4 * (n / 4) + t.val)) (n % 4)

end ArwLongrange.StageB.BoxRead
