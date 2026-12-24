import HighDimSeeded.UpperPieces

/-!
The pruning of the trees and the losses of one trial (l.228-236): the statements from which
`LossInterior`, `LossEnd` and `TrialCouple` are proved.
-/

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

/-- The situation of `LossSetting`, for an event which is bad for the whole trial: it is polynomially rare. -/
def FarSetting (Q : (h d n b : ℕ) → (Set (Site d)) → (Set (Site d)) → (ℝ × ℝ) → ℝ →
    (Fin b → Site d) → (Fin b → Marks d) → Prop) : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 3 ≤ k → 4 ∣ h → 1000 * (k + 3) ≤ h →
    ∀ K R₀ : ℝ, 1 ≤ K → 0 < R₀ → ∀ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) →
    (∀ᶠ d in atTop, tauOf d ^ k ≤ e d ∧ e d ≤ tauOf d) → ∀ᶠ d in atTop,
      let n : ℕ := ⌊K / e d⌋₊
      let L : ℝ := Real.sqrt (n / d)
      let b : ℕ := ⌈R₀ * n⌉₊
      let r := rh d lam h + e d
      ∀ (γ : ℝ) (V : State h → ℝ), PerronData lam h d r γ V →
      ∀ (F U : Set (Site d)) (w : ℝ × ℝ) (x : Fin b → Site d),
        (∀ i j, i ≠ j → Sh h < dist1 (x i) (x j)) → (∀ i, x i ∉ F) →
        (∀ i, ∀ y ∈ U, Sh h < dist1 (x i) y) →
        (∀ i, {y | y ∈ F ∧ dist1 (x i) y ≤ Hh h}.encard ≤ (Qh h : ℕ∞)) →
        (∀ i, nrm (proj2 (x i) - w) ≤ L) →
        {y | (y ∈ F ∨ y ∈ U) ∧ nrm (proj2 y - w) ≤ 28 * L + 2 * Sh h}.Finite →
        {y | (y ∈ F ∨ y ∈ U) ∧ nrm (proj2 y - w) ≤ 28 * L + 2 * Sh h}.ncard
            ≤ (2 * d) ^ (Bk k + 2) →
        (bLaw d b lam r).real {ω | Q h d n b F U w L x ω} ≤ tauOf d ^ (k + 1)

/-! ## The pieces -/

/-- A binary tree has at most `Σ_{j ≤ m} 3^j` vertices within distance `m` of a vertex. -/
def CloseCountStmt : Prop :=
  ∀ m v : ℕ, {v' | Close m v v'}.encard ≤ ((∑ j ∈ Finset.range (m + 1), 3 ^ j : ℕ) : ℕ∞)

/-- The steps of distinct vertices below the generation `g` are independent of everything up to the
generation `g`. -/
def FreshStepStmt : Prop :=
  ∀ d : ℕ, 0 < d → ∀ (lam r p : ℝ) (g ℓ : ℕ) (f : Fin ℓ → ℕ), Function.Injective f →
    (∀ i, g < gen (f i)) → ∀ A : Set (Marks d), MeasurableSet A →
    (∀ ω ω' : Marks d, (∀ k, gen k ≤ g → ω k = ω' k) → (ω ∈ A ↔ ω' ∈ A)) →
    ∀ T : Set (Fin ℓ → Site d),
      marksLaw d lam r p (A ∩ {ω | (fun i => (ω (f i)).1) ∈ T})
        = marksLaw d lam r p A * (Measure.pi fun _ : Fin ℓ => stepLaw d) T

open scoped Classical in
/-- The conditional descendant bound (l.231): whatever happened up to the generation of `c`, the
expected number of descendants of `c` at generation `n` is at most `2^(h+2) γ^(n - gen c)`. -/
def DescBoundGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 1 ≤ h → ∀ d : ℕ, 2 ^ (h + 1) ≤ d → ∀ r ∈ Set.Icc (0 : ℝ) 1,
    ∀ (γ : ℝ) (V : State h → ℝ), PerronData lam h d r γ V → 1 ≤ γ →
      ∀ c n : ℕ, gen c ≤ n → ∀ A : Set (Marks d), MeasurableSet A →
        (∀ ω ω' : Marks d, (∀ k, gen k ≤ gen c → ω k = ω' k) → (ω ∈ A ↔ ω' ∈ A)) →
        (∫⁻ ω in A, (((genSet n).filter fun k => Below c k ∧ Alive false h ω k).card : ℝ≥0∞)
            ∂marksLaw d lam r 1)
          ≤ ENNReal.ofReal (2 ^ (h + 2) * γ ^ (n - gen c)) *
              marksLaw d lam r 1 (A ∩ {ω | Alive false h ω c})

def DescBoundStmt : Prop :=
  VStepStmt → VLawStmt → StateTreeStmt → DescBoundGoal

/-! ### Events which are rare for the whole trial

In the three statements `R` is the radius of the meeting and `m` the number of fresh generations
used; the condition `2R + h ≤ m` leaves a factor `D^{-h/2}` after the union over the ball. -/

def Radii (R m : ℕ → ℕ) : Prop :=
  ∀ h, R h ≤ Sh h ∧ 2 * R h + h ≤ m h ∧ m h ≤ 4 * Sh h

/-- A vertex of generation at least `m` comes within `R` of a site which is already used. -/
def farHit (R m : ℕ → ℕ) (h d n b : ℕ) (F U : Set (Site d)) (w : ℝ × ℝ) (L : ℝ)
    (x : Fin b → Site d) (ω : Fin b → Marks d) : Prop :=
  ∃ (i : Fin b) (v : ℕ), m h ≤ gen v ∧ gen v ≤ n ∧ AliveT h ω i v ∧
    ∃ y, (y ∈ F ∨ y ∈ U) ∧ nrm (proj2 y - w) ≤ 28 * L + 2 * Sh h ∧
      dist1 (tpos x ω i v) y ≤ R h

/-- Two vertices of different trees, one of generation at least `m`, come within `R`. -/
def farCross (R m : ℕ → ℕ) (h d n b : ℕ) (_F _U : Set (Site d)) (_w : ℝ × ℝ) (_L : ℝ)
    (x : Fin b → Site d) (ω : Fin b → Marks d) : Prop :=
  ∃ (i i' : Fin b) (v v' : ℕ), i ≠ i' ∧ m h ≤ gen v ∧ gen v ≤ n ∧ gen v' ≤ n ∧
    AliveT h ω i v ∧ AliveT h ω i' v' ∧ dist1 (tpos x ω i v) (tpos x ω i' v') ≤ R h

/-- Two vertices of one tree, the later one at least `m` generations below their last common
ancestor, come within `R`. -/
def farSame (R m : ℕ → ℕ) (h d n b : ℕ) (_F _U : Set (Site d)) (_w : ℝ × ℝ) (_L : ℝ)
    (x : Fin b → Site d) (ω : Fin b → Marks d) : Prop :=
  ∃ (i : Fin b) (v v' : ℕ), (∀ a, Below a v → Below a v' → m h ≤ gen v - gen a) ∧
    gen v ≤ n ∧ gen v' ≤ gen v ∧ AliveT h ω i v ∧ AliveT h ω i v' ∧
    dist1 (tpos x ω i v) (tpos x ω i v') ≤ R h

def HitFarGoal : Prop := ∀ R m : ℕ → ℕ, Radii R m → FarSetting (farHit R m)
def CrossFarGoal : Prop := ∀ R m : ℕ → ℕ, Radii R m → FarSetting (farCross R m)
def SameFarGoal : Prop := ∀ R m : ℕ → ℕ, Radii R m → FarSetting (farSame R m)

def HitFarStmt : Prop :=
  FreshStepStmt → PointBoundStmt → SecondMomentGoal → PerronGoal → RhRootGoal → HitFarGoal
def CrossFarStmt : Prop :=
  FreshStepStmt → PointBoundStmt → SecondMomentGoal → PerronGoal → RhRootGoal → CrossFarGoal
def SameFarStmt : Prop :=
  FreshStepStmt → PointBoundStmt → SecondMomentGoal → PerronGoal → RhRootGoal → SameFarGoal

/-! ### Events which are rare for one tree -/

open scoped Classical in
/-- The number of existing vertices of generation `n` with the property `P`. -/
noncomputable def nearN {d : ℕ} (n h : ℕ) (P : Marks d → ℕ → Prop) (ω : Marks d) : ℕ :=
  ((genSet n).filter fun z => Alive false h ω z ∧ P ω z).card

/-- The expected number of endpoints of one tree with the property `N` is `O(γ^n / d)`. -/
def NearBound (N : (h d n : ℕ) → (Set (Site d)) → (Set (Site d)) → (ℝ × ℝ) → ℝ → Site d →
    Marks d → ℕ → Prop) : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 6000 ≤ h → ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ^ (h + 1) ≤ d →
    ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ (γ : ℝ) (V : State h → ℝ), PerronData lam h d r γ V → 1 ≤ γ →
      ∀ (F U : Set (Site d)) (w : ℝ × ℝ) (x : Site d), x ∉ F →
        {y | y ∈ F ∧ dist1 x y ≤ Hh h}.encard ≤ (Qh h : ℕ∞) → ∀ n : ℕ,
          1 ≤ Real.sqrt (n / d) →
          (∫⁻ ω, (nearN n h (N h d n F U w (Real.sqrt (n / d)) x) ω : ℝ≥0∞) ∂marksLaw d lam r 1)
            ≤ ENNReal.ofReal (C * γ ^ n / d)

/-- Another vertex of the consulted subtree of `z` has the position of `z`. -/
def nearEndP (h d n : ℕ) (_F _U : Set (Site d)) (_w : ℝ × ℝ) (_L : ℝ) (_x : Site d)
    (ω : Marks d) (z : ℕ) : Prop :=
  ∃ v', v' ≠ z ∧ gen v' ≤ n ∧ Below (top h z) v' ∧ Alive false h ω v' ∧ pos ω v' = pos ω z

/-- A relative of an ancestor of `z` within the first `H` generations stands on a used site. -/
def nearHitP (h d n : ℕ) (F _U : Set (Site d)) (_w : ℝ × ℝ) (_L : ℝ) (x : Site d)
    (ω : Marks d) (z : ℕ) : Prop :=
  ∃ j ≤ min (Hh h) n, ∃ a', gen a' = j ∧ top h a' = top h (parent^[n - j] z) ∧ x + pos ω a' ∈ F

/-- The ancestors of `z` stay within `27L` but a relative of one of them leaves `28L`. -/
def nearEdgeP (h d n : ℕ) (_F _U : Set (Site d)) (w : ℝ × ℝ) (L : ℝ) (x : Site d)
    (ω : Marks d) (z : ℕ) : Prop :=
  (∀ m ≤ n, nrm (proj2 (x + pos ω (parent^[m] z)) - w) ≤ 27 * L) ∧
    ∃ j ≤ n, ∃ a', gen a' = j ∧ top h a' = top h (parent^[n - j] z) ∧
      28 * L < nrm (proj2 (x + pos ω a') - w)

def NearEndStmt : Prop := FreshStepStmt → DescBoundGoal → NearBound nearEndP
def NearHitStmt : Prop := DescBoundGoal → NearBound nearHitP
def NearEdgeStmt : Prop := FreshStepStmt → DescBoundGoal → NearBound nearEdgeP

/-! ## The slots and the trees read from them -/

/-- A slot of the family of marks: the processing of the vertex `v` of the tree `i`, the step of
the root of the tree `i` (never used), or a spare slot for the step number `t`. -/
abbrev Slot (b : ℕ) := (Fin b × ℕ) ⊕ (Fin b ⊕ ℕ)

/-- The law of one mark of the exploration. -/
noncomputable def xMarkLaw (d : ℕ) (lam r : ℝ) : Measure (XMark d) :=
  (stepLaw d).prod ((stepLaw d).prod ((coin01 (sOf lam)).prod (coin01 r)))

/-- The trees: the mark for processing `v` holds the steps to both children of `v`, the fresh bit
and the proposed old bit of `v`. Every jump is retained. -/
def treeOf {d b : ℕ} (ξ : Slot b → XMark d) : Fin b → Marks d := fun i v =>
  (if v = 0 then (ξ (.inr (.inl i))).1
    else if childNo v = 0 then (ξ (.inl (i, parent v))).1 else (ξ (.inl (i, parent v))).2.1,
    (ξ (.inl (i, v))).2.2.1, (ξ (.inl (i, v))).2.2.2, true)

/-! ## Which vertices are processed -/

/-- The candidates in the order of processing: by generation, then tree, then index. -/
def procOrder (b n : ℕ) : List (Fin b × ℕ) :=
  (List.range n).flatMap fun j => (List.finRange b).flatMap fun i =>
    (List.range' (2 ^ j - 1) (2 ^ j)).map fun v => (i, v)

/-- The candidate `p` is processed after the vertices `done`: it exists, its parent is processed,
and no existing member of its group is forbidden or stands on a processed vertex outside its
consulted subtree. -/
def Take {d b : ℕ} (h : ℕ) (F U : Set (Site d)) (w : ℝ × ℝ) (L : ℝ) (x : Fin b → Site d)
    (ω : Fin b → Marks d) (done : List (Fin b × ℕ)) (p : Fin b × ℕ) : Prop :=
  AliveT h ω p.1 p.2 ∧ (p.2 = 0 ∨ (p.1, parent p.2) ∈ done) ∧
    ∀ a' : ℕ, gen a' = gen p.2 → top h a' = top h p.2 → AliveT h ω p.1 a' →
      (a' = 0 ∨ (p.1, parent a') ∈ done) →
        ¬ Forbid h F U w L (tpos x ω p.1 a') ∧
          ∀ q ∈ done, tpos x ω q.1 q.2 = tpos x ω p.1 a' → q.1 = p.1 ∧ Below (top h a') q.2

open scoped Classical in
noncomputable def keptStep {d b : ℕ} (h : ℕ) (F U : Set (Site d)) (w : ℝ × ℝ) (L : ℝ)
    (x : Fin b → Site d) (ω : Fin b → Marks d) (done : List (Fin b × ℕ)) (p : Fin b × ℕ) :
    List (Fin b × ℕ) :=
  if Take h F U w L x ω done p then done ++ [p] else done

/-- The processed vertices, in the order of processing. -/
noncomputable def keptList {d b : ℕ} (h n : ℕ) (F U : Set (Site d)) (w : ℝ × ℝ) (L : ℝ)
    (x : Fin b → Site d) (ω : Fin b → Marks d) : List (Fin b × ℕ) :=
  (procOrder b n).foldl (keptStep h F U w L x ω) []

/-! ## The three pieces -/

/-- The trees read from independent slots are independent trees with retention `1`. -/
def TreeReadStmt : Prop :=
  ∀ (d b : ℕ) (lam r : ℝ),
    (Measure.infinitePi fun _ : Slot b => xMarkLaw d lam r).map (treeOf (d := d) (b := b))
      = bLaw d b lam r

/-- The processed vertices exist, are placed legally and after their parents; the old bit which
the tree reads at a processed vertex is the bit stored by the processed vertices before it; and a
vertex of the last generation with no discarded group on the way has a processed parent. -/
def KeptStmt : Prop :=
  ∀ (d b h n : ℕ) (F U : Set (Site d)) (w : ℝ × ℝ) (L : ℝ) (x : Fin b → Site d)
    (ω : Fin b → Marks d), 1 ≤ L → Function.Injective x → (∀ i, x i ∉ F) →
    (∀ i, nrm (proj2 (x i) - w) ≤ L) → (∀ i, ∀ u ∈ U, Hh h < dist1 (x i) u) →
    (keptList h n F U w L x ω).Nodup ∧
    (∀ p ∈ keptList h n F U w L x ω,
      gen p.2 < n ∧ AliveT h ω p.1 p.2 ∧ ¬ Forbid h F U w L (tpos x ω p.1 p.2)) ∧
    (∀ (l₁ l₂ : List (Fin b × ℕ)) (p : Fin b × ℕ), keptList h n F U w L x ω = l₁ ++ p :: l₂ →
      (p.2 = 0 ∨ (p.1, parent p.2) ∈ l₁) ∧
      (data false h (ω p.1) p.2).2 =
        ((l₁.filter fun q => decide (tpos x ω q.1 q.2 = tpos x ω p.1 p.2)).getLast?.map
          fun q => (ω q.1 q.2).2.1).getD (ω p.1 p.2).2.2.1) ∧
    (∀ (i : Fin b) (z : ℕ), gen z = n → AliveT h ω i z → InteriorOK h n F U w L x ω (i, z) →
      z = 0 ∨ (i, parent z) ∈ keptList h n F U w L x ω)

/-- There is a strategy which processes the first `C` vertices of `keptList`, reading distinct
slots. -/
def MachineStmt : Prop :=
  KeptStmt → ∀ (d b h n C : ℕ) (U : Set (Site d)) (w : ℝ × ℝ) (L : ℝ) (x : Fin b → Site d)
    (s : XState d), 1 ≤ L → Function.Injective x → (∀ i, x i ∈ s.pending) →
    (∀ i, s.bits (x i) = none) → (∀ i, nrm (proj2 (x i) - w) ≤ L) →
    (∀ i, ∀ u ∈ U, Hh h < dist1 (x i) u) →
    ∃ (σ : Strategy d) (f : (m : ℕ) → (Fin m → XMark d) → Slot b) (N : ℕ),
      (∀ v : ℕ → XMark d, Function.Injective fun m => f m fun i => v i.val) ∧
      ∀ ξ : Slot b → XMark d,
        let K := (keptList h n {y | s.bits y ≠ none} U w L x (treeOf ξ)).take C
        let s' := xrun s σ (adaptRead f ξ) N
        (∀ y, s'.bits y ≠ none → s.bits y ≠ none ∨ ∃ q ∈ K, tpos x (treeOf ξ) q.1 q.2 = y) ∧
        (∀ (i : Fin b) (z : ℕ), (z = 0 ∨ (i, parent z) ∈ K) → AliveT h (treeOf ξ) i z →
          (i, z) ∉ K → tpos x (treeOf ξ) i z ∈ s'.pending)

end ArwHighDim.Seeded
