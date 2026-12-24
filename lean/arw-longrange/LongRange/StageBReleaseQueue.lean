/-
The release one delivery at a time is the tree of addresses (`TreeQueuePiece`, lines 183, 213 and
215 of the text), cut into three rows. The queue of `val` is the list of the occupied addresses from
`k` on, each with its site and its depth `log2 k + 1`; both children of an address have the same
site and depth.

STATEMENTS ONLY: definitions and `def ... : Prop`. No row is proved here.
The theorem at the end only applies the rows to each other.
-/
import LongRange.StageBReleaseBasic

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

noncomputable section

section Queue

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The queue of `val` read off a state of the tree: the occupied addresses from `k` on. -/
def queueOf (k : ℕ) (σ : TrSt V) (src : ℕ → V) : List (V × ℕ) :=
  ((List.range' k k).filter fun a => decide (a ∈ σ.occ)).map fun a => (src a, Nat.log2 a + 1)

/-- The queue of the addresses after `k`. -/
def queueTail (k : ℕ) (σ : TrSt V) (src : ℕ → V) : List (V × ℕ) :=
  ((List.range' (k + 1) (k - 1)).filter fun a => decide (a ∈ σ.occ)).map
    fun a => (src a, Nat.log2 a + 1)

/-- Both children of `k` start from `y`. -/
def setSrc (src : ℕ → V) (k : ℕ) (y : V) : ℕ → V :=
  Function.update (Function.update src (2 * k) y) (2 * k + 1) y

/-- The number of kept children of a delivery with `m` jumps. -/
def keptCount (m : ℕ) (r₁ r₂ : Bool) : ℕ :=
  (if 1 ≤ m ∧ r₁ then 1 else 0) + (if 2 ≤ m ∧ r₂ then 1 else 0)

/-- Every occupied address is below `2 * k`. -/
def OccBelow (k : ℕ) (σ : TrSt V) : Prop := ∀ a ∈ σ.occ, a < 2 * k

/-- The bits of `val` read off a state of the tree and the held bits `z`. -/
def heldState (H : Finset V) (z : V → Bool) (σ : TrSt V) : V → Bool :=
  fun i => if i ∈ H then σ.flag i || z i else σ.bit i

/-- The sign and the indicator of the term `E` of inclusion and exclusion. -/
def exSign (f : V → Bool) (E : Finset V) : ℝ :=
  (-1 : ℝ) ^ E.card * ∏ i ∈ E, if f i then (0 : ℝ) else 1

/-- `val` of a queue, averaged over the held bits and summed over the terms `E`. -/
def valExcl (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (H F : Finset V) (g : (V → Bool) → ℝ) (n : ℕ)
    (q : List (V × ℕ)) (σ : TrSt V) : ℝ :=
  ∑ z : V → Bool, patWeight r z * ∑ E ∈ F.powerset,
    exSign σ.flag E * StepOne.val P s p D (wKill s H E) (fun b _ => g b) n (heldState H z σ) q

/-- The two sums over the kept marks and the sum over `i` of `val`, at one delivery. -/
def delivSum (P : V → V → ℝ) (s p : ℝ) (D : ℕ) (H E : Finset V) (g : (V → Bool) → ℝ) (n : ℕ)
    (a : V → Bool) (y : V) (q : List (V × ℕ)) (m : ℕ) : ℝ :=
  ∑ b : Bool, ∑ i ∈ Finset.range 3, bw s b * wKill s H E y b *
    (((1 + (a y).toNat - b.toNat).choose i : ℕ) : ℝ) * p ^ i *
    (1 - p) ^ (1 + (a y).toNat - b.toNat - i) *
    StepOne.val P s p D (wKill s H E) (fun b _ => g b) n (Function.update a y b)
      (q ++ List.replicate i (y, m))

/-! ## The first row: tools -/

/-- A coin or a step may be drawn when it is first read (lines 213 and 215). -/
def DrawLater : Prop :=
  ∀ (ι α : Type) [Fintype ι] [DecidableEq ι] [Fintype α] (μ : α → ℝ), ∑ c, μ c = 1 →
    ∀ (y : ι) (g : α → (ι → α) → ℝ), (∀ c z c', g c (Function.update z y c') = g c z) →
    ∑ z : ι → α, (∏ i, μ (z i)) * g (z y) z = ∑ c, μ c * ∑ z : ι → α, (∏ i, μ (z i)) * g c z

/-- Two marks give the binomial weight of the kept jumps (line 183). -/
def MarksBinom : Prop :=
  ∀ (p : ℝ) (m : ℕ), m ≤ 2 → ∀ f : ℕ → ℝ,
    ∑ i ∈ Finset.range 3, ((m.choose i : ℕ) : ℝ) * p ^ i * (1 - p) ^ (m - i) * f i
      = ∑ r₁ : Bool, ∑ r₂ : Bool, bw p r₁ * bw p r₂ * f (keptCount m r₁ r₂)

/-- An occupied address `k` is the head of the queue (line 215). -/
def QueueHead : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) (σ : TrSt V) (src : ℕ → V),
    1 ≤ k → k ∈ σ.occ → queueOf k σ src = (src k, Nat.log2 k + 1) :: queueTail k σ src

/-- An empty address `k` leaves the queue unchanged (line 215). -/
def QueueSkip : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) (σ : TrSt V) (src : ℕ → V),
    1 ≤ k → k ∉ σ.occ → OccBelow k σ → queueOf (k + 1) σ src = queueOf k σ src

/-- The kept children go to the end of the queue (line 215). -/
def QueueGrow : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset V) (k : ℕ) (σ : TrSt V) (src : ℕ → V)
    (y : V) (b z r₁ r₂ : Bool), 1 ≤ k → OccBelow k σ →
    queueOf (k + 1) (trNext H y k b z r₁ r₂ σ) (setSrc src k y)
      = queueTail k σ src ++ List.replicate (keptCount (trEmit H y b z σ) r₁ r₂) (y, Nat.log2 k + 2)

/-- The occupied addresses stay below `2 * k` (line 215). -/
def OccNext : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset V) (k : ℕ) (σ : TrSt V)
    (y : V) (b z r₁ r₂ : Bool), 1 ≤ k → OccBelow k σ → OccBelow (k + 1) (trNext H y k b z r₁ r₂ σ)

/-- The subtrees of the addresses `k, ..., 2k - 1` hold `2^D - k` addresses (line 183). -/
def FrontierSum : Prop :=
  ∀ (D k : ℕ), 1 ≤ k → k ≤ 2 ^ D →
    ((List.range' k k).map fun a => 2 ^ (D + 1 - (Nat.log2 a + 1)) - 1).sum = 2 ^ D - k

/-- The fuel of the queue is at most the number of addresses left (line 183). -/
def QueueFuel : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D k : ℕ) (σ : TrSt V) (src : ℕ → V),
    1 ≤ k → k ≤ 2 ^ D → StepOne.fuel D (queueOf k σ src) ≤ 2 ^ D - k

/-- Inclusion and exclusion gives the product of the flags (line 213). -/
def SignSum : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset V) (f : V → Bool),
    ∑ E ∈ F.powerset, exSign f E = ∏ i ∈ F, if f i then (1 : ℝ) else 0

/-- **The tools** (lines 183, 213 and 215).

-/
def QueueToolsPiece : Prop :=
  DrawLater ∧ MarksBinom ∧ QueueHead ∧ QueueSkip ∧ QueueGrow ∧ OccNext ∧ FrontierSum ∧ QueueFuel ∧
    SignSum

/-! ## The second row: one delivery -/

/-- One address of `seqRun` is one delivery of `val`, after the mean over the held bits and the
inclusion and exclusion over the sites with no delivery (lines 183, 213 and 215). -/
def QueueStep : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (H F : Finset V)
    (g : (V → Bool) → ℝ) (n k : ℕ) (σ : TrSt V) (src : ℕ → V) (y : V),
    s ≠ 0 → F ⊆ H → 1 ≤ k → OccBelow k σ →
    ∑ z : V → Bool, patWeight r z * ∑ E ∈ F.powerset, exSign σ.flag E *
        delivSum P s p D H E g n (heldState H z σ) y (queueTail k σ src) (Nat.log2 k + 2)
      = trStep s p r H y k
          (fun σ' => valExcl P s p r D H F g n (queueOf (k + 1) σ' (setSrc src k y)) σ') σ

/-- **One delivery** (lines 183, 213 and 215), from the tools.

-/
def QueueStepPiece : Prop := QueueToolsPiece → QueueStep

/-! ## The third row: the assembly -/

/-- **`TreeQueuePiece` from the tools and one delivery** (lines 183, 213 and 215): the induction
along the addresses, and `relTrunc` as the first coin and the first mark.

-/
def TreeQueueAsmPiece : Prop := QueueToolsPiece → QueueStep → TreeQueuePiece

theorem treeQueue_of_rows (hA : TreeQueueAsmPiece) (ht : QueueToolsPiece) (hs : QueueStepPiece) :
    TreeQueuePiece :=
  hA ht (hs ht)

end Queue

end

end Release
end StageB
end ArwLongrange
