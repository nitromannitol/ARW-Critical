/-
The forest with deferred deliveries, one tree among the sites used before it: definitions, the
statements of the pieces, and the estimate for one tree which they give. Nothing here is proved
except that the pieces give the estimate.

The vertices of a tree are numbered as in a heap, as in `LongRange/Tree.lean`. A jump to a blocked
site is deleted: the number of children of the parent drops by one and the same heap number is tried
again with a new step. So all states of the model stay in `TState`.

`G` is a finite commutative group (the torus), `E` the set of sites used before the tree, relative
to its root. `H` is the lookback depth and `L` the radius in tree distance.
-/
import LongRange.Tree
import LongRange.Walk

open scoped ENNReal

namespace ArwLongrange.Forest

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-! ## Heap-numbered trees -/

/-- The state at vertex `i`: its descendants through relative depth `H - 1`.
`childState H T j` is `stateAt H T (2 + j)`. -/
def stateAt (H : ℕ) (T : ℕ → TCell G) (i : ℕ) : TState G H := fun j =>
  if (j : ℕ) = 0 then blank else if (j : ℕ) = 1 then { T i with step := 0 }
  else T ((j : ℕ) + (i - 1) * 2 ^ Nat.log2 j)

/-- The depth of the last common ancestor. -/
def meet (i j : ℕ) : ℕ :=
  Nat.findGreatest (fun k => i / 2 ^ (Nat.log2 i - k) = j / 2 ^ (Nat.log2 j - k))
    (min (Nat.log2 i) (Nat.log2 j))

/-- The distance in the tree. -/
def vdist (i j : ℕ) : ℕ := Nat.log2 i + Nat.log2 j - 2 * meet i j

/-- Both `i` and `j` are below the same child of vertex `v`. -/
def SameChild (v i j : ℕ) : Prop := ∃ c < 2, Under (2 * v + c) i ∧ Under (2 * v + c) j

instance (v i j : ℕ) : Decidable (SameChild v i j) := by
  unfold SameChild
  infer_instance

/-- The vertices below `n` which are there and whose visit was new. -/
def newV (n : ℕ) (T : ℕ → TCell G) : Finset ℕ :=
  (Finset.range n).filter fun i => Present T i ∧ (T i).new = true

/-- The sum of `κ` over the unordered pairs of new vertices below `n` which are related by `R`. -/
noncomputable def pot (κ : G → ℝ) (R : ℕ → ℕ → Prop) [DecidableRel R] (n : ℕ)
    (T : ℕ → TCell G) : ℝ :=
  ∑ i ∈ newV n T, ∑ j ∈ newV i T, if R i j then κ (posOf T i - posOf T j) else 0

/-- The reward of a state: the sum of `c` over the sets of at least two new vertices with diameter
at most `L`, with last common ancestor the root, and at pairwise different sites. -/
noncomputable def reward {H : ℕ} (c : Finset G → ℝ) (L : ℕ) (t : TState G H) : ℝ :=
  ∑ B ∈ (newV (2 ^ H) t.tree).powerset,
    if 2 ≤ B.card ∧ (∀ i ∈ B, ∀ j ∈ B, vdist i j ≤ L) ∧
      ¬ (∃ a ∈ ({2, 3} : Finset ℕ), ∀ i ∈ B, Under a i) ∧
      (∀ i ∈ B, ∀ j ∈ B, posOf t.tree i = posOf t.tree j → i = j)
    then c (B.image (posOf t.tree)) else 0

/-- The pair potential with kernel `2 b P^3` on a state. -/
noncomputable def statePot {H : ℕ} (b : ℝ) (P : G → ℝ) (L : ℕ) (t : TState G H) : ℝ :=
  pot (fun x => 2 * b * P x ^ 3) (fun i j => vdist i j ≤ L) (2 ^ H) t.tree

/-! ## One tree among obstacles -/

/-- The jump to vertex `m` is deferred if it lands at `z`: the site was used before the tree, or
an earlier vertex at `z` is not below the ancestor of `m` which is `H` generations up. -/
def Blocked (H : ℕ) (E : Finset G) (T : ℕ → TCell G) (m : ℕ) (z : G) : Prop :=
  z ∈ E ∨ ∃ j < m, Present T j ∧ posOf T j = z ∧ ¬ Under (max 1 (m / 2 ^ H)) j

/-- The parent of `m` loses one child. -/
def dropKid (T : ℕ → TCell G) (m : ℕ) : ℕ → TCell G :=
  Function.update T (m / 2) { T (m / 2) with kids := (T (m / 2)).kids - 1 }

/-- The mean of `g` after vertex `m` is accepted with step `x`. -/
noncomputable def acc (s r p : ℝ) (H : ℕ) (g : (ℕ → TCell G) → ℝ) (T : ℕ → TCell G) (m : ℕ)
    (x : G) : ℝ :=
  oldSum r (lastBitBack H T m (posOf T (m / 2) + x)) fun a new =>
    emitSum s p a fun b k => g (Function.update T m ⟨x, b, new, k⟩)

open Classical in
/-- Number `m` of the forest, with `k` tries: the mean of `g` afterwards, plus `pay T x` for each
blocked jump, where `T` is the tree before the jump and `x` its step. -/
noncomputable def deliver (P : G → ℝ) (s r p : ℝ) (H : ℕ) (E : Finset G)
    (pay : (ℕ → TCell G) → G → ℝ) (m : ℕ) (g : (ℕ → TCell G) → ℝ) :
    ℕ → (ℕ → TCell G) → ℝ
  | 0, T => g T
  | k + 1, T =>
    if Present T m then
      ∑ x : G, P x * (if Blocked H E T m (posOf T (m / 2) + x)
        then pay T x + deliver P s r p H E pay m g k (dropKid T m) else acc s r p H g T m x)
    else g T

/-- The numbers of `l` in this order, each with two tries. -/
noncomputable def forest (P : G → ℝ) (s r p : ℝ) (H : ℕ) (E : Finset G)
    (pay : ℕ → (ℕ → TCell G) → G → ℝ) :
    List ℕ → ((ℕ → TCell G) → ℝ) → (ℕ → TCell G) → ℝ
  | [], g => g
  | m :: l, g => deliver P s r p H E (pay m) m (forest P s r p H E pay l g) 2

/-- Every accepted vertex of a tree on the group has a number below this. -/
def numBound (H card : ℕ) : ℕ := 2 ^ ((H + 1) * card + 2)

/-- The mean over one tree of `g` at the end, plus the payments. -/
noncomputable def treeMean (P : G → ℝ) (s r p : ℝ) (H : ℕ) (E : Finset G)
    (pay : ℕ → (ℕ → TCell G) → G → ℝ) (g : (ℕ → TCell G) → ℝ) : ℝ :=
  oldSum r none fun a _ => emitSum s p a fun b k =>
    forest P s r p H E pay (List.range' 2 (numBound H (Fintype.card G) - 2)) g
      (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩)

/-- What the forest keeps true before number `m`: nothing is written at `m` or later; the vertices
other than the root are not at sites of `E`; a visit is new exactly at the first vertex of a site;
and an earlier vertex at the same site is below the ancestor `H` generations up. -/
def Good (H : ℕ) (E : Finset G) (m : ℕ) (T : ℕ → TCell G) : Prop :=
  (∀ i, m ≤ i → T i = blank) ∧
    (∀ i < m, Present T i → posOf T i ∉ E) ∧
    (∀ i < m, Present T i → ((T i).new = true ↔ ∀ j < i, Present T j → posOf T j ≠ posOf T i)) ∧
    ∀ i < m, Present T i → ∀ j < i, Present T j → posOf T j = posOf T i →
      Under (max 1 (i / 2 ^ H)) j

/-! ## The quantities of one tree -/

/-- The mean number of new sites. -/
noncomputable def sizeT (P : G → ℝ) (s r p : ℝ) (H : ℕ) (E : Finset G) : ℝ :=
  treeMean P s r p H E (fun _ _ _ => 0) fun T => ((newV (numBound H (Fintype.card G)) T).card : ℝ)

/-- The mean number of deferred jumps. -/
noncomputable def deferK (P : G → ℝ) (s r p : ℝ) (H : ℕ) (E : Finset G) : ℝ :=
  treeMean P s r p H E (fun _ _ _ => 1) fun _ => 0

/-- The share of the tree in `B(K)`: the mean sum of `K` over the ordered pairs of a site of the
tree and a site of `E`, and over the ordered pairs of sites of the tree at tree distance more than
`L`. -/
noncomputable def farSum (P : G → ℝ) (s r p : ℝ) (H : ℕ) (E : Finset G) (K : G → ℝ) (L : ℕ) : ℝ :=
  treeMean P s r p H E (fun _ _ _ => 0) fun T =>
    let N := numBound H (Fintype.card G)
    ∑ z ∈ newV N T, (2 * ∑ x ∈ E, K (x - posOf T z)
      + ∑ x ∈ (newV N T).filter (fun x => L < vdist x z), K (posOf T x - posOf T z))

/-- The mean sum of `c` over the sets of at least two sites of the tree with diameter at most
`L`. -/
noncomputable def pairSum (P : G → ℝ) (s r p : ℝ) (H : ℕ) (E : Finset G) (c : Finset G → ℝ)
    (L : ℕ) : ℝ :=
  treeMean P s r p H E (fun _ _ _ => 0) fun T =>
    ∑ B ∈ (newV (numBound H (Fintype.card G)) T).powerset,
      if 2 ≤ B.card ∧ ∀ i ∈ B, ∀ j ∈ B, vdist i j ≤ L then c (B.image (posOf T)) else 0

/-! ## Hypotheses -/

/-- The step law on the torus: symmetric, no mass at `0`, masses at most `2 ε`, and the convolution
powers up to `D` at most `Cw ε ^ l`. -/
def StepOK (P : G → ℝ) (ε Cw : ℝ) (D : ℕ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ P 0 = 0 ∧ (∀ x, P (-x) = P x) ∧ ∑ x, P x = 1 ∧ (∀ x, P x ≤ 2 * ε) ∧
    ε ≤ 1 ∧ ∀ l, 1 ≤ l → l ≤ D → ∀ x, convPow P l x ≤ Cw * ε ^ l

/-- The coefficients of the sets: invariant under translation, a pair has `2 b P^3` up to
`cs ε ^ 4`, and a larger set at most `cs ε ^ 4`. -/
def CoeffOK (c : Finset G → ℝ) (P : G → ℝ) (b ε cs : ℝ) : Prop :=
  (∀ (A : Finset G) (z : G), c (A.image (· + z)) = c A) ∧
    (∀ x y : G, x ≠ y → |c {x, y} - 2 * b * P (x - y) ^ 3| ≤ cs * ε ^ 4) ∧
    ∀ A : Finset G, 3 ≤ A.card → |c A| ≤ cs * ε ^ 4

/-- The bound `K` for the augmented linear system at depth `H`. -/
def LinearOK (P : G → ℝ) (s r p : ℝ) (H : ℕ) (K : ℝ) : Prop :=
  ∀ (V : TState G H → ℝ) (a δ : ℝ),
    (∀ t, |V t - meanOp P s r p V t + a * Ffun t| ≤ δ) → |nu P s r p V| ≤ δ →
      (∀ t, |V t| ≤ K * δ) ∧ |a| ≤ K * δ

/-- `(V, a)` solves the augmented system with the reward of `c` and value `0` under `ν`. -/
def Solves (P : G → ℝ) (s r p : ℝ) (H : ℕ) (c : Finset G → ℝ) (L : ℕ) (V : TState G H → ℝ)
    (a : ℝ) : Prop :=
  (∀ t, V t - meanOp P s r p V t + a * Ffun t = reward c L t) ∧ nu P s r p V = 0

/-- The parameters are probabilities. -/
def Probs (s r p : ℝ) : Prop := s ∈ Set.Icc (0 : ℝ) 1 ∧ r ∈ Set.Icc (0 : ℝ) 1 ∧
  p ∈ Set.Icc (0 : ℝ) 1

/-! ## The pieces -/

/-- The weight of a pair whose later step is unread.

Uses `P ≤ 2 ε`, symmetry and the bound of the second convolution power. -/
def LastPiece : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (P : G → ℝ) (ε Cw : ℝ),
    StepOK P ε Cw 2 → ∀ z : G, ∑ y, P y * P (z + y) ^ 3 ≤ 4 * Cw * ε ^ 4

/-- On a finite group `meanOp` and `nu` are linear, and `nu` of a function bounded by `δ` is
bounded by `δ`.

Route: induction on the list of visits; the sum over the step is finite and the weights of one visit
are nonnegative and sum to `1`. -/
def MeanLinearPiece : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (P : G → ℝ) (ε Cw s r p : ℝ),
    StepOK P ε Cw 0 → Probs s r p → ∀ H : ℕ, 1 ≤ H →
      (∀ (f g : TState G H → ℝ) (u : ℝ) t,
        meanOp P s r p (fun τ => f τ + u * g τ) t
          = meanOp P s r p f t + u * meanOp P s r p g t) ∧
      (∀ (f g : TState G H → ℝ) (u : ℝ),
        nu P s r p (fun τ => f τ + u * g τ) = nu P s r p f + u * nu P s r p g) ∧
      ∀ (f : TState G H → ℝ) (δ : ℝ), (∀ t, |f t| ≤ δ) → |nu P s r p f| ≤ δ

/-- One visit of the model raises a pair potential by at most `B` for each earlier partner of the
new vertex.

The cells from `m` on are blank, so they are not counted before the visit. `B` bounds the mean of
`κ` over the step of the new vertex. Route: `newV i` for `i < m` and the positions below `m` do not
change. -/
def VisitPotPiece : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (P : G → ℝ) (ε Cw s r p : ℝ),
    StepOK P ε Cw 0 → Probs s r p → ∀ (H m n : ℕ) (κ : G → ℝ) (R : ℕ → ℕ → Prop)
      [DecidableRel R] (B : ℝ) (T : ℕ → TCell G),
      (∀ x, 0 ≤ κ x) → (∀ z, ∑ y, P y * κ (z + y) ≤ B) → (∀ i, m ≤ i → T i = blank) →
        2 ≤ m → m < n →
          pot κ R n T ≤ visitBack P s r p H m (pot κ R n) T ∧
            visitBack P s r p H m (pot κ R n) T
              ≤ pot κ R n T + (((newV m T).filter (R m)).card : ℝ) * B

/-- The mean operator adds to the pair potential of the subtrees of the two children only pairs
with a vertex of the new generation; and the pair potential of a root has small mean.

Route: `meanOp` visits the numbers of depth `H` on the state, where the lookback is everything;
`VisitPotPiece` with `R` = distance at most `L` and same child, over `2 ^ H` numbers with at most
`2 ^ (H + 1)` partners each, and `LastPiece`. -/
def ChildPotPiece : Prop :=
  LastPiece → VisitPotPiece →
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (P : G → ℝ) (ε Cw s r p b : ℝ),
    StepOK P ε Cw 2 → Probs s r p → b ∈ Set.Icc (0 : ℝ) 1 → ∀ H L : ℕ, 1 ≤ H → L < H →
      (∀ t : TState G H,
        let childSum := pot (fun x => 2 * b * P x ^ 3)
          (fun i j => vdist i j ≤ L ∧ SameChild 1 i j) (2 ^ H) t.tree
        childSum ≤ meanOp P s r p (statePot b P L) t ∧
          meanOp P s r p (statePot b P L) t ≤ childSum + 2 ^ (2 * H + 4) * Cw * ε ^ 4) ∧
      0 ≤ nu (h := H) P s r p (statePot b P L) ∧
        nu (h := H) P s r p (statePot b P L) ≤ 2 ^ (2 * H + 4) * Cw * ε ^ 4

/-- The solution of the augmented system is the pair potential up to `O(ε ^ 4)`, and `a = O(ε ^ 4)`.

Route: the reward minus `statePot - meanOp statePot` is the sum of the errors of the coefficients
over at most `2 ^ (2 ^ (L + 1))` sets, and the term of `ChildPotPiece`; apply `LinearOK` to
`V - statePot`. -/
def StateBoundPiece : Prop :=
  MeanLinearPiece → ChildPotPiece → LastPiece → VisitPotPiece →
  ∀ (H L : ℕ) (K cs Cw : ℝ), 1 ≤ H → L < H → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (P : G → ℝ) (ε s r p b : ℝ)
      (c : Finset G → ℝ) (V : TState G H → ℝ) (a : ℝ),
      StepOK P ε Cw 2 → Probs s r p → b ∈ Set.Icc (0 : ℝ) 1 → CoeffOK c P b ε cs →
        LinearOK P s r p H K → Solves P s r p H c L V a →
          (∀ t, |V t - statePot b P L t| ≤ C * ε ^ 4) ∧ |a| ≤ C * ε ^ 4

/-- A sum over the vertices of a finite tree, split into the root and the children of the vertices. -/
def SumPresentPiece : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (n : ℕ) (T : ℕ → TCell G)
    (W : ℕ → ℝ), (∀ i, Present T i → i < n) →
      ∑ i ∈ (Finset.range n).filter (Present T), W i
        = W 1 + ∑ i ∈ (Finset.range n).filter (Present T), ∑ j : Fin 2,
            if (j : ℕ) < ((T i).kids : ℕ) then W (2 * i + j) else 0

/-- The rewards of all states add up to the sum over the sets of new vertices with diameter at most
`L`.

Route: a set with diameter at most `L < H` lies in the state of its last common ancestor, and in no
other state has it that vertex as root; the coefficient does not change under translation. -/
def SumRewardPiece : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H L n : ℕ) (T : ℕ → TCell G)
    (c : Finset G → ℝ), (∀ (A : Finset G) (z : G), c (A.image (· + z)) = c A) → L < H →
      (∀ i, Present T i → i < n) → Set.InjOn (posOf T) (newV n T) →
        ∑ i ∈ (Finset.range n).filter (Present T), reward c L (stateAt H T i)
          = ∑ B ∈ (newV n T).powerset,
              if 2 ≤ B.card ∧ ∀ i ∈ B, ∀ j ∈ B, vdist i j ≤ L then c (B.image (posOf T)) else 0

/-- The visits to the numbers of depth `H` below vertex `i`, in the whole tree with lookback `H`,
are the step of the mean operator on the state at `i`.

No condition on `P`: both sides are built from the same sums. Route: the numbers `i 2 ^ H + k` in
the tree are the numbers `2 ^ H + k` of the state; presence, relative positions and the order are
kept, and the lookback of these numbers is the subtree of `i`. -/
def GroupMeanPiece : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (P : G → ℝ) (s r p : ℝ) (H i : ℕ)
    (T : ℕ → TCell G) (V : TState G H → ℝ), 1 ≤ H → Present T i → (∀ j, i * 2 ^ H ≤ j → T j = blank) →
      visitsBack P s r p H (List.range' (i * 2 ^ H) (2 ^ H))
          (fun T' => ∑ j : Fin 2,
            if (j : ℕ) < ((T' i).kids : ℕ) then V (stateAt H T' (2 * i + j)) else 0) T
        = meanOp P s r p V (stateAt H T i)

/-- A forest with payments minus the difference made by deferring has the mean of the model. This
is exact.

Route: induction on the number of tries; `kids` is at most `2`, so two tries are enough. -/
def DeliverModelPiece : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (P : G → ℝ) (s r p : ℝ) (H : ℕ)
    (E : Finset G) (m k : ℕ) (g : (ℕ → TCell G) → ℝ) (T : ℕ → TCell G),
    2 ≤ m → ((T (m / 2)).kids : ℕ) ≤ k + m % 2 →
      deliver P s r p H E
          (fun T' x => acc s r p H g T' m x - visitBack P s r p H m g (dropKid T' m)) m g k T
        = visitBack P s r p H m g T

/-- The forest is linear in the payments and the final value together, and monotone for payments
and values compared on the states which it reaches. A blocked jump pays only there.

Route: induction on the list; `Good H E m` is kept by an accepted and by a deferred jump. -/
def ForestBasicPiece : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (P : G → ℝ) (ε Cw s r p : ℝ),
    StepOK P ε Cw 0 → Probs s r p → ∀ (H : ℕ) (E : Finset G), 1 ≤ H → (0 : G) ∉ E →
      (∀ (pay pay' : ℕ → (ℕ → TCell G) → G → ℝ) (g g' : (ℕ → TCell G) → ℝ) (u : ℝ),
        treeMean P s r p H E (fun m T x => pay m T x + u * pay' m T x) (fun T => g T + u * g' T)
          = treeMean P s r p H E pay g + u * treeMean P s r p H E pay' g') ∧
      ∀ (pay pay' : ℕ → (ℕ → TCell G) → G → ℝ) (g g' : (ℕ → TCell G) → ℝ),
        (∀ (m : ℕ) (T : ℕ → TCell G) (x : G), 2 ≤ m → Good H E m T → Present T m →
          Blocked H E T m (posOf T (m / 2) + x) → pay m T x ≤ pay' m T x) →
        (∀ T, Good H E (numBound H (Fintype.card G)) T → g T ≤ g' T) →
          treeMean P s r p H E pay g ≤ treeMean P s r p H E pay' g'

/-- The states of the forest are finite trees: all vertices at one site are within distance `2 H`
of the first of them, there are boundedly many of them, and no number reaches `numBound`.

Route: a later vertex at a used site has the first one below its ancestor `H` generations up. So a
new vertex is at most `H + 1` generations deeper than the previous new one. -/
def GoodFactsPiece : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) (E : Finset G) (m : ℕ)
    (T : ℕ → TCell G), 1 ≤ H → (0 : G) ∉ E → Good H E m T →
      (∀ i j, i < m → j < m → Present T i → Present T j → (T i).new = true →
        posOf T j = posOf T i → vdist i j ≤ 2 * H) ∧
      (∀ x : G,
        ((Finset.range m).filter fun i => Present T i ∧ posOf T i = x).card ≤ 2 ^ (2 * H + 1)) ∧
      (∀ i < m, Present T i → Nat.log2 i ≤ (H + 1) * Fintype.card G) ∧
      (m = numBound H (Fintype.card G) → ∀ i, Present T i → i < m)

/-- The value of the group of vertex `v`, the sum over the states of its children; `v = 0` is the
initial group of the root, whose value is at the state of the root. -/
noncomputable def groupVal {H : ℕ} (V : TState G H → ℝ) (v : ℕ) (T : ℕ → TCell G) : ℝ :=
  if v = 0 then V (stateAt H T 1)
  else ∑ j : Fin 2, if (j : ℕ) < ((T v).kids : ℕ) then V (stateAt H T (2 * v + j)) else 0

/-- The mean of the value of the group of `m` when the rest of the group, after `m`, is visited by
the rule of the model. -/
noncomputable def contin (P : G → ℝ) (s r p : ℝ) {H : ℕ} (V : TState G H → ℝ) (m : ℕ)
    (T : ℕ → TCell G) : ℝ :=
  visitsBack P s r p H (List.range' (m + 1) ((m / 2 ^ H + 1) * 2 ^ H - (m + 1)))
    (groupVal V (m / 2 ^ H)) T

/-- The change of the value when the jump to `m` with step `x` is deferred. -/
noncomputable def delta (P : G → ℝ) (s r p : ℝ) {H : ℕ} (V : TState G H → ℝ) (m : ℕ)
    (T : ℕ → TCell G) (x : G) : ℝ :=
  visitBack P s r p H m (contin P s r p V m) (dropKid T m) - acc s r p H (contin P s r p V m) T m x

/-- **The identity for one tree**: the mean of the rewards minus `a` times the number of sites is
the mean of the sum of the changes `delta` over the deferred jumps.

Route: `f - a F = V - M V` at the state which each vertex has before its group is delivered. A
deferred jump of the group changes only the number of retained jumps of a vertex of generation
`H - 1` in this state, so `f` and `F` are the same as at the end, and `SumRewardPiece` applies to the
final tree; `SumPresentPiece` gives the telescoping. The forest is cut into the groups, `ν V = 0`
for the initial one, `GroupMeanPiece` for the others, and `DeliverModelPiece` for one number. -/
def StarPiece : Prop :=
  SumPresentPiece → SumRewardPiece → GroupMeanPiece → DeliverModelPiece → ForestBasicPiece →
    GoodFactsPiece →
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (P : G → ℝ) (ε Cw s r p : ℝ)
    (H L : ℕ) (E : Finset G) (c : Finset G → ℝ) (V : TState G H → ℝ) (a : ℝ),
    StepOK P ε Cw 0 → Probs s r p → 1 ≤ H → L < H → (0 : G) ∉ E →
      (∀ (A : Finset G) (z : G), c (A.image (· + z)) = c A) → Solves P s r p H c L V a →
        pairSum P s r p H E c L - a * sizeT P s r p H E
          = treeMean P s r p H E (delta P s r p V) fun _ => 0

/-- The term of order `ε ^ 3` which a deferred jump loses: the pairs of the new vertex with the
earlier sites within distance `L`, if the visit would have been new. -/
noncomputable def lostPairs (b : ℝ) (P : G → ℝ) (H L m : ℕ) (T : ℕ → TCell G) (x : G) : ℝ :=
  if lastBitBack H T m (posOf T (m / 2) + x) = none then
    ∑ z ∈ (newV m T).filter (fun z => vdist m z ≤ L),
      2 * b * P (posOf T (m / 2) + x - posOf T z) ^ 3
  else 0

/-- The change of the value at a deferred jump is minus the lost pairs, up to `O(ε ^ 4)`.

Route: `V = statePot + O(ε ^ 4)`; for `L < H` the partners of `m` within distance `L` lie below the
same child of the group vertex; each later visit of the group adds at most boundedly many partners
times `8 Cw ε ^ 4`, by `VisitPotPiece` and `LastPiece`. -/
def DeltaPiece : Prop :=
  LastPiece → VisitPotPiece →
  ∀ (H L : ℕ) (K Cw : ℝ), 1 ≤ H → L < H → 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (P : G → ℝ) (ε s r p b : ℝ)
      (V : TState G H → ℝ) (m : ℕ) (T : ℕ → TCell G) (x : G),
      StepOK P ε Cw 2 → Probs s r p → b ∈ Set.Icc (0 : ℝ) 1 →
        (∀ t, |V t - statePot b P L t| ≤ K * ε ^ 4) → 2 ≤ m → (∀ i, m ≤ i → T i = blank) →
          Present T m → |delta P s r p V m T x + lostPairs b P H L m T x| ≤ C * ε ^ 4

/-- The site `y` is far from the new vertex `z`: used before the tree, or first visited by the tree
at tree distance more than `L` from `z`. -/
def Far (E : Finset G) (L m : ℕ) (T : ℕ → TCell G) (y : G) (z : ℕ) : Prop :=
  y ∈ E ∨ ∃ u ∈ newV m T, posOf T u = y ∧ L < vdist u z

instance (E : Finset G) (L m : ℕ) (T : ℕ → TCell G) (y : G) (z : ℕ) :
    Decidable (Far E L m T y z) := by
  unfold Far
  infer_instance

/-- The part of the lost pairs with a far partner. -/
noncomputable def farPay (b : ℝ) (P : G → ℝ) (E : Finset G) (L m : ℕ) (T : ℕ → TCell G) (x : G) :
    ℝ :=
  ∑ z ∈ (newV m T).filter (fun z => vdist m z ≤ L),
    if Far E L m T (posOf T (m / 2) + x) z
    then 2 * b * P (posOf T (m / 2) + x - posOf T z) ^ 3 else 0

/-- When `2 L < H` all lost pairs of a deferred jump are far.

If the visit would be new and the site was used by the tree, its first vertex is not below the
ancestor `H` generations up, so it is more than `H` from `m`; if it were within `L` of a partner
`z` of `m`, it would be within `2 L` of `m`. -/
def SplitPiece : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H L : ℕ) (E : Finset G) (m : ℕ)
    (T : ℕ → TCell G) (x : G) (b : ℝ) (P : G → ℝ), 1 ≤ H → 2 * L < H → (0 : G) ∉ E →
      0 ≤ b → (∀ y, 0 ≤ P y) → 2 ≤ m → Good H E m T → Present T m →
        Blocked H E T m (posOf T (m / 2) + x) → lostPairs b P H L m T x ≤ farPay b P E L m T x

/-- The two trees agree on everything written before number `m`, the numbers of children apart:
those only drop, and only for vertices from `m` on. -/
def SameBelow (m : ℕ) (T T' : ℕ → TCell G) : Prop :=
  ∀ j < m, (Present T j ↔ Present T' j) ∧ (T j).step = (T' j).step ∧ (T j).bit = (T' j).bit ∧
    (T j).new = (T' j).new

open Classical in
/-- **The count of tries**, used by `ChargePiece` and `ThirdBoundPiece`: payments at deferred jumps
are paid by the parents, each of which has two tries in total. If `h i` bounds the mean payment of
one try of the parent `i`, and does not decrease when the tree grows, then the mean of all payments
is at most twice the mean sum of `h` over the vertices of the final tree. -/
def TryCountPiece : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (P : G → ℝ) (ε Cw s r p : ℝ) (H : ℕ)
    (E : Finset G), StepOK P ε Cw 0 → Probs s r p → 1 ≤ H → (0 : G) ∉ E →
      ∀ (pay : ℕ → (ℕ → TCell G) → G → ℝ) (h : ℕ → (ℕ → TCell G) → ℝ),
        (∀ m T x, 0 ≤ pay m T x) → (∀ i T, 0 ≤ h i T) →
        (∀ i m (T T' : ℕ → TCell G), i < m → Good H E m T → SameBelow m T T' → h i T ≤ h i T') →
        (∀ m (T : ℕ → TCell G), 2 ≤ m → Good H E m T → Present T m →
          ∑ x : G, P x * (if Blocked H E T m (posOf T (m / 2) + x) then pay m T x else 0)
            ≤ h (m / 2) T) →
        treeMean P s r p H E pay (fun _ => 0)
          ≤ treeMean P s r p H E (fun _ _ _ => 0) fun T =>
              2 * ∑ i ∈ (Finset.range (numBound H (Fintype.card G))).filter (Present T), h i T

/-- The far lost pairs cost at most `12 · 2 ^ L · ε` times the share of the tree in `B(P^3)`.

Route: before the step is read, the partner `z` and the far site `y` are known, and the step hits
`y` with probability at most `2 ε`; at most `3 · 2 ^ L` jumps are within distance `L` of `z`.
`TryCountPiece` counts the tries by the parent; the constant needs two tries for each parent, not
for each number. -/
def ChargePiece : Prop :=
  GoodFactsPiece → ForestBasicPiece → TryCountPiece →
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (P : G → ℝ) (ε Cw s r p b : ℝ)
    (H L : ℕ) (E : Finset G), StepOK P ε Cw 0 → Probs s r p → b ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ H →
      (0 : G) ∉ E →
        treeMean P s r p H E (fun m T x => farPay b P E L m T x) (fun _ => 0)
          ≤ 12 * 2 ^ L * ε * farSum P s r p H E (fun y => P y ^ 3) L

/-- **The estimate for one tree among obstacles**: the reward identity up to the far pairs and the
deferred jumps. -/
def OneTreePiece : Prop :=
  ∀ (H L : ℕ) (K cs Cw : ℝ), 1 ≤ H → 2 * L < H → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (P : G → ℝ) (ε s r p b : ℝ)
      (E : Finset G) (c : Finset G → ℝ) (V : TState G H → ℝ) (a : ℝ),
      StepOK P ε Cw 2 → Probs s r p → b ∈ Set.Icc (0 : ℝ) 1 → (0 : G) ∉ E → CoeffOK c P b ε cs →
        LinearOK P s r p H K → Solves P s r p H c L V a →
          |pairSum P s r p H E c L - a * sizeT P s r p H E|
            ≤ 12 * 2 ^ L * ε * farSum P s r p H E (fun y => P y ^ 3) L
              + C * ε ^ 4 * deferK P s r p H E

/-! ## The distant deliveries: the third bound -/

/-- The jump lands at a site which has a vertex at tree distance in `(H, D]` from `m`. -/
noncomputable def coinPay (H D m : ℕ) (T : ℕ → TCell G) (x : G) : ℝ :=
  open Classical in
  if ∃ u < m, Present T u ∧ posOf T u = posOf T (m / 2) + x ∧ H < vdist m u ∧ vdist m u ≤ D
  then 1 else 0

/-- Coincidences at tree distance in `(H, D]` are rare.

Route: for an earlier vertex `u` and the jump to `m`, the steps below their last common ancestor
are unread when it is accepted, and they add to a sum of at least `H + 1` and at most `D` steps,
which vanishes with probability at most `Cw ε ^ l`; there are boundedly many paths from each
accepted vertex, and boundedly many accepted vertices at each site. A number has at most two tries,
so a step costs `2 P` in place of `P`. -/
def CoinPiece : Prop :=
  GoodFactsPiece → ForestBasicPiece →
  ∀ (H D : ℕ) (Cw : ℝ), 1 ≤ H → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (P : G → ℝ) (ε s r p : ℝ)
      (E : Finset G), StepOK P ε Cw D → Probs s r p → (0 : G) ∉ E →
        treeMean P s r p H E (coinPay H D) (fun _ => 0) ≤ C * ε ^ (H + 1) * sizeT P s r p H E

/-- **The third bound of (eq:far), for one tree**: the deferred jumps are bounded by the share of
the tree in `B(P)` and by rare coincidences.

Route: a jump from `y` deferred at `x`. If `x` is in `E`, or its first vertex is at distance more
than `L` from that of `y`, charge `P (x - y)` to the pair; there are boundedly many vertices at
`y`. Otherwise a blocking vertex is at distance in `(H, 4 H + L + 1]` from `m`: `CoinPiece`.
`TryCountPiece` counts the jumps. -/
def ThirdBoundPiece : Prop :=
  GoodFactsPiece → ForestBasicPiece → TryCountPiece → CoinPiece →
  ∀ (H L : ℕ) (Cw : ℝ), 1 ≤ H → L < H → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (P : G → ℝ) (ε s r p : ℝ)
      (E : Finset G), StepOK P ε Cw (4 * H + L + 1) → Probs s r p → (0 : G) ∉ E →
        deferK P s r p H E
          ≤ C * (farSum P s r p H E P L + ε ^ (H + 1) * sizeT P s r p H E)

/-! ## The pieces give the estimate for one tree -/

theorem oneTree_of_pieces (last : LastPiece) (lin : MeanLinearPiece) (vpot : VisitPotPiece)
    (child : ChildPotPiece) (state : StateBoundPiece) (sump : SumPresentPiece)
    (sumr : SumRewardPiece) (group : GroupMeanPiece) (model : DeliverModelPiece)
    (basic : ForestBasicPiece) (facts : GoodFactsPiece) (star : StarPiece) (dlt : DeltaPiece)
    (split : SplitPiece) (tries : TryCountPiece) (charge : ChargePiece) : OneTreePiece := by
  intro H L K cs Cw hH hL
  have hLH : L < H := by omega
  obtain ⟨C₁, hC₁, hstate⟩ := state lin child last vpot H L K cs Cw hH hLH
  obtain ⟨C₂, hC₂, hdelta⟩ := dlt last vpot H L C₁ Cw hH hLH hC₁
  refine ⟨C₂, hC₂, ?_⟩
  intro G _ _ _ P ε s r p b E c V a hP hpr hb hE hc hK hV
  have hP0 : StepOK P ε Cw 0 :=
    ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1,
      fun l h1 h0 => absurd (h1.trans h0) (by omega)⟩
  obtain ⟨hVD, -⟩ := hstate G P ε s r p b c V a hP hpr hb hc hK hV
  rw [star sump sumr group model basic facts G P ε Cw s r p H L E c V a hP0 hpr hH hLH hE hc.1 hV]
  obtain ⟨hlin, hmono⟩ := basic G P ε Cw s r p hP0 hpr H E hH hE
  have hch := charge facts basic tries G P ε Cw s r p b H L E hP0 hpr hb hH hE
  have hK1 : treeMean P s r p H E (fun _ _ _ => 1) (fun _ => 0) = deferK P s r p H E := rfl
  -- the two-sided bound of the payments on the states of the forest
  have hpt : ∀ (m : ℕ) (T : ℕ → TCell G) (x : G), 2 ≤ m → Good H E m T → Present T m →
      Blocked H E T m (posOf T (m / 2) + x) →
      delta P s r p V m T x ≤ farPay b P E L m T x + (C₂ * ε ^ 4) * 1 ∧
      -(delta P s r p V m T x) ≤ farPay b P E L m T x + (C₂ * ε ^ 4) * 1 := by
    intro m T x hm hgood hpres hbl
    have h1 := abs_le.1 (hdelta G P ε s r p b V m T x hP hpr hb hVD hm hgood.1 hpres)
    have h2 := split G H L E m T x b P hH hL hE hb.1 hP.1 hm hgood hpres hbl
    have h3 : 0 ≤ lostPairs b P H L m T x := by
      unfold lostPairs
      split
      · exact Finset.sum_nonneg fun z _ =>
          mul_nonneg (mul_nonneg zero_le_two hb.1) (pow_nonneg (hP.1 _) 3)
      · exact le_rfl
    have h4 : 0 ≤ farPay b P E L m T x := h3.trans h2
    constructor <;> linarith [h1.1, h1.2]
  have hsum : treeMean P s r p H E
      (fun m T x => farPay b P E L m T x + (C₂ * ε ^ 4) * 1) (fun _ => (0 : ℝ) + (C₂ * ε ^ 4) * 0)
      = treeMean P s r p H E (fun m T x => farPay b P E L m T x) (fun _ => 0)
        + (C₂ * ε ^ 4) * deferK P s r p H E :=
    hlin (fun m T x => farPay b P E L m T x) (fun _ _ _ => 1) (fun _ => 0) (fun _ => 0) (C₂ * ε ^ 4)
  have hneg : treeMean P s r p H E (fun m T x => -(delta P s r p V m T x)) (fun _ => 0)
      = -treeMean P s r p H E (delta P s r p V) (fun _ => 0) := by
    have h := hlin (fun _ _ _ => 0) (delta P s r p V) (fun _ => 0) (fun _ => 0) (-1)
    have h0 := hlin (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ => 0) (fun _ => 0) 1
    simp only [zero_add, neg_one_mul, one_mul, mul_zero, add_zero] at h h0
    linarith
  have hup := hmono (delta P s r p V)
    (fun m T x => farPay b P E L m T x + (C₂ * ε ^ 4) * 1) (fun _ => 0)
    (fun _ => (0 : ℝ) + (C₂ * ε ^ 4) * 0)
    (fun m T x hm hg hp hb' => (hpt m T x hm hg hp hb').1) (fun _ _ => by simp)
  have hlo := hmono (fun m T x => -(delta P s r p V m T x))
    (fun m T x => farPay b P E L m T x + (C₂ * ε ^ 4) * 1) (fun _ => 0)
    (fun _ => (0 : ℝ) + (C₂ * ε ^ 4) * 0)
    (fun m T x hm hg hp hb' => (hpt m T x hm hg hp hb').2) (fun _ _ => by simp)
  rw [hsum] at hup hlo
  rw [hneg] at hlo
  rw [abs_le]
  constructor <;> linarith

end ArwLongrange.Forest
