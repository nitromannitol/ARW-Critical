/-
Symmetry in final rotors: the torus proposition. The intermediate statements are given as `def ... : Prop`,
followed by the proof that together they give `torusCovariant`. This file proves only the assembly
(`torusCovariant_of`); the statements are proved in other files.

Each field is kept without its mean: `InE k` is the class of `E_k - ⟨E_k⟩`, `InA ℓ` that of `α_ℓ - ⟨α_ℓ⟩`.
The mean, and with it `ζ`, cancels in `η` (`etaOf`).

Where Lean differs from the text:
* The dual side is not stated a second time. `dualSwap` says that `a ↦ -(J a)` carries `InA ℓ` onto the class
  `InE (iℓ)` of the problem with `im` in place of `m` and another constant `c`. The statements on the primal side
  are for every coprime `m` and every admissible `c`, so they are used twice. The translation argument, the grid of
  fixed edges and the proof on the dual side are all covered by this one change of variables.
* The exclusion that picks the canonical field is `NoHalfCcw`: no counterclockwise circuit has circulation half
  its length.
* Covariance comes from the uniqueness of the canonical field (`canonUnique`); it is proved in
  `torusCovariant_of`.
* The dual cycles of `gridCycles` are `TorusCycle`s: the dual lattice is numbered by the lower left corners.
-/
import FinalRotors.X24

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

/-! ### The two classes at a label -/

/-- The energy `Σ |F|²` over one period. -/
noncomputable def energy (q : Z2) (F : Fin 2 → Z2 → ℝ) : ℝ := ∑ᶠ x ∈ fund q, (F 0 x ^ 2 + F 1 x ^ 2)

/-- The gradient of a vertex function. -/
def gradF (P : Z2 → ℝ) : Fin 2 → Z2 → ℝ := fun i x => P (x + unitStep i) - P x

/-- `E_k` minus its mean: periodic, mean zero, solenoidal, of class `L₀x + (k - c)/q̄`. -/
structure InE (q m : Z2) (c : ℂ) (k : Z2) (F : Fin 2 → Z2 → ℝ) : Prop where
  per : Periodic q F
  mean_zero : mean q F = 0
  sol : ∀ x, divg F x = 0
  cls : FracClass (fun x => L0 q m x + (toC k - c) / (starRingEnd ℂ) (toC q)) F

/-- `α_ℓ` minus its mean: a periodic gradient of mean zero in its class. -/
structure InA (q m : Z2) (c : ℂ) (ℓ : Z2) (a : Fin 2 → Z2 → ℝ) : Prop where
  grad : ∃ P : Z2 → ℝ, (∀ x z, P (x + mulG q z) = P x) ∧ a = gradF P
  mean_zero : mean q a = 0
  cls : FracClass (fun x => hhalf - L0 q m x + (c - toC ℓ - hhalf) / (starRingEnd ℂ) (toC q)) a

/-- A minimiser at `k`. -/
def IsMinE (q m : Z2) (c : ℂ) (k : Z2) (F : Fin 2 → Z2 → ℝ) : Prop :=
  InE q m c k F ∧ ∀ F', InE q m c k F' → energy q F ≤ energy q F'

/-- Every class is inhabited: `c` is a possible `c_q`. -/
def Adm (q m : Z2) (c : ℂ) : Prop := ∀ k, ∃ F, InE q m c k F

/-- The premises of the torus proposition. -/
def Prim (q m : Z2) : Prop := 5 ≤ ‖toC q‖ ∧ IsCoprime (gi m) (star (gi q))

/-- `η = E_k + α_ℓ`, from the parts without means. -/
noncomputable def etaOf (q k ℓ : Z2) (F a : Fin 2 → Z2 → ℝ) : Fin 2 → Z2 → ℝ :=
  fun i x => F i x + a i x + constField ((toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q)) i x

/-- Values `±1/2`. -/
def Half (η : Fin 2 → Z2 → ℝ) : Prop := ∀ i x, η i x = 1 / 2 ∨ η i x = -(1 / 2)

/-- -/
def NoHalfCcw (F : Fin 2 → Z2 → ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n] (l : Loop n), ∑ t : ZMod n, stepVal F (l.x t) (l.d t) ≠ (n : ℝ) / 2

/-- The canonical field at `k`: a minimiser with the exclusion. -/
def Canon (q m : Z2) (c : ℂ) (k : Z2) (F : Fin 2 → Z2 → ℝ) : Prop := IsMinE q m c k F ∧ NoHalfCcw F

/-- One step along a positive arrow of `β`. -/
def DStep (β : Fin 2 → Z2 → ℝ) (a b : Z2) : Prop := ∃ d, b = a + step d ∧ 0 < stepVal β a d

/-- The vertices of all the lifts of the two cycles. -/
def onGrid (q : Z2) {h : Fin 2 → Z2} (cyc : ∀ j, TorusCycle q (h j)) : Set Z2 :=
  {v | ∃ j n z, v = (cyc j).x n + mulG q z}

/-- One edge of the lifts, in either sense. -/
def GridStep (q : Z2) {h : Fin 2 → Z2} (cyc : ∀ j, TorusCycle q (h j)) (a b : Z2) : Prop :=
  ∃ j n z, (a = (cyc j).x n + mulG q z ∧ b = (cyc j).x (n + 1) + mulG q z) ∨
    (b = (cyc j).x n + mulG q z ∧ a = (cyc j).x (n + 1) + mulG q z)

/-- The grid of fixed edges: two dual cycles in two directions, positive for `Jη`, on which every
minimiser at `k` has the same values. -/
structure Grid (q m : Z2) (c : ℂ) (k ℓ : Z2) (F a : Fin 2 → Z2 → ℝ) {h : Fin 2 → Z2}
    (cyc : ∀ j, TorusCycle q (h j)) : Prop where
  cross : det2 (h 0) (h 1) ≠ 0
  dir : ∀ j n, 0 < stepVal (dualRot (etaOf q k ℓ F a)) ((cyc j).x n) ((cyc j).d n)
  fixed : ∀ F', IsMinE q m c k F' → ∀ j n,
    stepVal (dualRot F') ((cyc j).x n) ((cyc j).d n) = stepVal (dualRot F) ((cyc j).x n) ((cyc j).d n)

/-! ### Basics and the two statements about cycles -/

/-- `fund q` is one site per class; sums of periodic functions do not see a shift; a
periodic solenoidal field of mean zero has a periodic stream. -/
def torusBasics : Prop :=
  ∀ q : Z2, q ≠ 0 →
    (fund q).Finite ∧ ((fund q).ncard : ℝ) = NN q ∧ (∀ x, ∃ y ∈ fund q, ∃ z, x = y + mulG q z) ∧
    (∀ P : Z2 → ℝ, (∀ x z, P (x + mulG q z) = P x) → ∀ y, ∑ᶠ x ∈ fund q, P (x + y) = ∑ᶠ x ∈ fund q, P x) ∧
    (∀ F, Periodic q F → (∀ x, divg F x = 0) → mean q F = 0 →
      ∃ H : Z2 → ℝ, (∀ f z, H (f + mulG q z) = H f) ∧ gradF H = dualRot F)

/-- An integer circulation is a sum of simple cycles that go with its signs. -/
def cycleDecomp : Prop :=
  ∀ q : Z2, q ≠ 0 → ∀ A : Fin 2 → Z2 → ℝ, Periodic q A → (∀ i x, ∃ n : ℤ, A i x = n) → (∀ x, divg A x = 0) →
    ∃ (n : ℕ) (h : Fin n → Z2) (cyc : ∀ s, TorusCycle q (h s)),
      (∀ i x, A i x = ∑ s, (cyc s).flow i x) ∧ ∀ s t, 0 < stepVal A ((cyc s).x t) ((cyc s).d t)

/-- The unit flow of a cycle: its mean, pairing, energy and reverse. -/
def flowFacts : Prop :=
  ∀ q h : Z2, q ≠ 0 → ∀ cyc : TorusCycle q h,
    Periodic q cyc.flow ∧ (∀ i x, ∃ n : ℤ, cyc.flow i x = n) ∧ (∀ x, divg cyc.flow x = 0) ∧
    mean q cyc.flow = toC h / (starRingEnd ℂ) (toC q) ∧
    (∀ G, Periodic q G → ∑ᶠ x ∈ fund q, (G 0 x * cyc.flow 0 x + G 1 x * cyc.flow 1 x)
      = ∑ n ∈ Finset.range cyc.len, stepVal G (cyc.x n) (cyc.d n)) ∧
    energy q cyc.flow ≤ cyc.len ∧
    ∃ cyc' : TorusCycle q (-h), cyc'.flow = fun i x => -cyc.flow i x

/-! ### Minimisers -/

/-- There is a constant `c_q` as in the torus proposition. -/
def classExists : Prop := ∀ q m : Z2, Prim q m → ∃ c, Adm q m c

/-- Minimisers exist, their energy does not depend on the label, and translation
moves the label by `m ȳ`. -/
def minExists : Prop :=
  ∀ (q m : Z2) (c : ℂ), Prim q m → Adm q m c →
    (∀ k, ∃ F, IsMinE q m c k F) ∧
    (∀ k k' F F', IsMinE q m c k F → IsMinE q m c k' F' → energy q F = energy q F') ∧
    (∀ k y F, InE q m c k F → InE q m c (k + mulG m ![y 0, -y 1]) (fun i x => F i (x + y)) ∧
      energy q (fun i x => F i (x + y)) = energy q F)

/-- The optimality inequality for a minimiser and any integer circulation of winding `h`, before the
gradient is added; with the equality case. -/
def optIneq : Prop :=
  ∀ (q m : Z2) (c : ℂ), Prim q m → Adm q m c → ∀ k F, IsMinE q m c k F → ∀ A : Fin 2 → Z2 → ℝ, Periodic q A →
    (∀ i x, ∃ n : ℤ, A i x = n) → (∀ x, divg A x = 0) → ∀ h : Z2, mean q A = toC h / (starRingEnd ℂ) (toC q) →
    let G : Fin 2 → Z2 → ℝ := fun i x => F i x + A i x + constField (-(toC h) / (starRingEnd ℂ) (toC q)) i x
    InE q m c (k - h) G ∧
    Complex.normSq (toC h) / 2 ≤ ∑ᶠ x ∈ fund q, (F 0 x * A 0 x + F 1 x * A 1 x) + energy q A / 2 ∧
    (∑ᶠ x ∈ fund q, (F 0 x * A 0 x + F 1 x * A 1 x) + energy q A / 2 = Complex.normSq (toC h) / 2
      ↔ IsMinE q m c (k - h) G)

/-- The cycle bound. -/
def cycleBound : Prop :=
  ∀ (q m : Z2) (c : ℂ), Prim q m → Adm q m c → ∀ k F, IsMinE q m c k F → ∀ (h : Z2) (cyc : TorusCycle q h),
    ∑ n ∈ Finset.range cyc.len, stepVal F (cyc.x n) (cyc.d n) ≤ ((cyc.len : ℝ) - Complex.normSq (toC h)) / 2

/-! ### The compatible gradient -/

/-- Shortest paths for the costs `1/2 - B` give
a potential with `|η| ≤ 1/2`, and every vertex is reached from `0` by steps of value `1/2`. -/
def compatPotential : Prop :=
  ∀ (q m : Z2) (c : ℂ), Prim q m → Adm q m c → ∀ k ℓ, Compatible k ℓ → ∀ F, IsMinE q m c k F →
    ∃ P : Z2 → ℝ, (∀ x z, P (x + mulG q z) = P x) ∧ (∀ i x, |etaOf q k ℓ F (gradF P) i x| ≤ 1 / 2) ∧
      ∀ x, ∃ z, Relation.ReflTransGen
        (fun a b => ∃ d, b = a + step d ∧ stepVal (etaOf q k ℓ F (gradF P)) a d = 1 / 2) 0 (x + mulG q z)

/-- Such a potential has `η = ±1/2`: the reduced
costs are integers. -/
def compatHalf : Prop :=
  ∀ (q m : Z2) (c : ℂ), Prim q m → Adm q m c → ∀ k ℓ, Compatible k ℓ → ∀ F, IsMinE q m c k F →
    ∀ P : Z2 → ℝ, (∀ x z, P (x + mulG q z) = P x) → (∀ i x, |etaOf q k ℓ F (gradF P) i x| ≤ 1 / 2) →
      (∀ x, ∃ z, Relation.ReflTransGen
        (fun a b => ∃ d, b = a + step d ∧ stepVal (etaOf q k ℓ F (gradF P)) a d = 1 / 2) 0 (x + mulG q z)) →
      Half (etaOf q k ℓ F (gradF P))

/-- Summing the pointwise bound over all sites of the torus gives `(N - 1)/2` as a lower bound for
the sum of the two energies; it is attained exactly when `η = ±1/2`. -/
def etaEnergy : Prop :=
  ∀ (q m : Z2) (c : ℂ), Prim q m → ∀ k ℓ, Compatible k ℓ → ∀ F a, InE q m c k F → InA q m c ℓ a →
    (NN q - 1) / 2 ≤ energy q F + energy q a ∧
    (energy q F + energy q a = (NN q - 1) / 2 ↔ Half (etaOf q k ℓ F a))

/-- The changes of the gradient at fixed `k` give one essential dual cycle each. -/
def gridCycles : Prop :=
  ∀ (q m : Z2) (c : ℂ), Prim q m → Adm q m c → ∀ k ℓ, Compatible k ℓ → ∀ F a, IsMinE q m c k F →
    InA q m c ℓ a → Half (etaOf q k ℓ F a) →
    ∃ (h : Fin 2 → Z2) (cyc : ∀ j, TorusCycle q (h j)), Grid q m c k ℓ F a cyc

/-! ### The grid of cycles and circuits of `η` -/

/-- The lifts of the two cycles
are connected, and what is reached from a vertex off them without touching them is finite. -/
def cycleGrid : Prop :=
  ∀ q : Z2, q ≠ 0 → ∀ (h : Fin 2 → Z2) (cyc : ∀ j, TorusCycle q (h j)), det2 (h 0) (h 1) ≠ 0 →
    (∀ v ∈ onGrid q cyc, ∀ w ∈ onGrid q cyc, Relation.ReflTransGen (GridStep q cyc) v w) ∧
    (∀ f, f ∉ onGrid q cyc →
      {g | Relation.ReflTransGen (fun a b => (∃ d, b = a + step d) ∧ b ∉ onGrid q cyc) f g}.Finite)

/-- A finite set of faces that no arrow of `Jη` leaves has a counterclockwise
circuit of `η` around it. -/
def trapCircuit : Prop :=
  ∀ η : Fin 2 → Z2 → ℝ, Half η → ∀ U : Finset Z2, U.Nonempty →
    (∀ f ∈ U, ∀ g, DStep (dualRot η) f g → g ∈ U) → HasCcw η

/-- If arrows of `Jη` lead arbitrarily far from every face then `η` has no
counterclockwise circuit. -/
def escapeNoCcw : Prop :=
  ∀ η : Fin 2 → Z2 → ℝ,
    (∀ f : Z2, ∀ M : ℝ, ∃ g, M < ‖toC (g - f)‖ ∧ Relation.ReflTransGen (DStep (dualRot η)) f g) → ¬ HasCcw η

/-! ### The canonical field, and the change between two canonical fields -/

/-- The minimiser with the smallest stream reaches
the grid from every dual vertex. -/
def canonReach : Prop :=
  ∀ (q m : Z2) (c : ℂ), Prim q m → Adm q m c → ∀ k ℓ, Compatible k ℓ → ∀ F a, IsMinE q m c k F →
    InA q m c ℓ a → Half (etaOf q k ℓ F a) →
    ∀ (h : Fin 2 → Z2) (cyc : ∀ j, TorusCycle q (h j)), Grid q m c k ℓ F a cyc →
    ∃ F', IsMinE q m c k F' ∧
      ∀ f, ∃ v ∈ onGrid q cyc, Relation.ReflTransGen (DStep (dualRot (etaOf q k ℓ F' a))) f v

/-- Two minimisers that reach the grid from every
dual vertex are equal. -/
def canonUnique : Prop :=
  ∀ (q m : Z2) (c : ℂ), Prim q m → Adm q m c → ∀ k ℓ, Compatible k ℓ → ∀ F a, IsMinE q m c k F →
    InA q m c ℓ a → Half (etaOf q k ℓ F a) →
    ∀ (h : Fin 2 → Z2) (cyc : ∀ j, TorusCycle q (h j)), Grid q m c k ℓ F a cyc →
    ∀ F1 F2, IsMinE q m c k F1 → IsMinE q m c k F2 →
      (∀ f, ∃ v ∈ onGrid q cyc, Relation.ReflTransGen (DStep (dualRot (etaOf q k ℓ F1 a))) f v) →
      (∀ f, ∃ v ∈ onGrid q cyc, Relation.ReflTransGen (DStep (dualRot (etaOf q k ℓ F2 a))) f v) →
      F1 = F2

/-- The change between two
canonical fields is the unit flow of one simple cycle. -/
def unitCycle : Prop :=
  ∀ (q m : Z2) (c : ℂ), Prim q m → Adm q m c → ∀ (k : Z2) (j : Fin 2) F F', Canon q m c k F →
    Canon q m c (k + unitStep j) F' →
    ∃ cyc : TorusCycle q (-unitStep j), ∀ i x,
      F' i x + constField (-(toC (unitStep j)) / (starRingEnd ℂ) (toC q)) i x - F i x = cyc.flow i x

/-! ### The dual problem -/

/-- `-(J a)`. -/
def swapF (a : Fin 2 → Z2 → ℝ) : Fin 2 → Z2 → ℝ := fun i f => -dualRot a i f

/-- The inverse of `swapF`. -/
def unswapF (F : Fin 2 → Z2 → ℝ) : Fin 2 → Z2 → ℝ := fun i x => dualRot F i (x - ![1, 1])

/-- `im`. -/
def dualM (m : Z2) : Z2 := mulG ![0, 1] m

/-- The constant `c` of the dual problem. -/
noncomputable def dualC (q m : Z2) (c : ℂ) : ℂ :=
  I * c - I * hhalf -
    (1 - I) * (((1 : ℝ) / 2 - (toC m / (starRingEnd ℂ) (toC q)).im : ℝ) : ℂ) * (starRingEnd ℂ) (toC q)

/-- The dual side as a change of variables (`dualSwap`). -/
def dualSwap : Prop :=
  ∀ (q m : Z2) (c : ℂ), q ≠ 0 →
    (∀ ℓ a, InA q m c ℓ a ↔ InE q (dualM m) (dualC q m c) (mulG ![0, 1] ℓ) (swapF a)) ∧
    ∀ a, Periodic q a → energy q (swapF a) = energy q a

/-! ### The assembly -/

lemma swapF_unswapF (F : Fin 2 → Z2 → ℝ) : swapF (unswapF F) = F := by
  have h11 : (![1, 1] : Z2) = unitStep 0 + unitStep 1 := by
    funext t; fin_cases t <;> simp [unitStep]
  funext i f
  fin_cases i
  · have e : f + unitStep 0 - ![1, 1] + unitStep 1 = f := by rw [h11]; abel
    change - -(F 0 (f + unitStep 0 - ![1, 1] + unitStep 1)) = F 0 f
    rw [e, neg_neg]
  · have e : f + unitStep 1 - ![1, 1] + unitStep 0 = f := by rw [h11]; abel
    change - -(F 1 (f + unitStep 1 - ![1, 1] + unitStep 0)) = F 1 f
    rw [e, neg_neg]

lemma step_unit0 : (step 0 : Z2) = unitStep 0 := by
  funext t; fin_cases t <;> simp [step, unitStep]

lemma step_unit1 : (step 1 : Z2) = unitStep 1 := by
  funext t; fin_cases t <;> simp [step, unitStep]

lemma step_two (x : Z2) : x + step 2 = x - unitStep 0 := by
  funext t; fin_cases t <;> simp [step, unitStep, sub_eq_add_neg]

lemma step_three (x : Z2) : x + step 3 = x - unitStep 1 := by
  funext t; fin_cases t <;> simp [step, unitStep, sub_eq_add_neg]

lemma stepVal_add (F G : Fin 2 → Z2 → ℝ) (x : Z2) (d : Fin 4) :
    stepVal (fun i x => F i x + G i x) x d = stepVal F x d + stepVal G x d := by
  fin_cases d <;> simp [stepVal] <;> ring

lemma stepVal_neg (F : Fin 2 → Z2 → ℝ) (x : Z2) (d : Fin 4) :
    stepVal (fun i x => -F i x) x d = -stepVal F x d := by
  fin_cases d <;> simp [stepVal]

private lemma stepVal_grad (P : Z2 → ℝ) (x : Z2) (d : Fin 4) : stepVal (gradF P) x d = P (x + step d) - P x := by
  fin_cases d
  · simp [stepVal, gradF, step_unit0]
  · simp [stepVal, gradF, step_unit1]
  · simp [stepVal, gradF, step_two]
  · simp [stepVal, gradF, step_three]

lemma constField_grad (s : ℂ) : constField s = gradF (fun x => s.re * (x 0 : ℝ) + s.im * (x 1 : ℝ)) := by
  funext i x
  fin_cases i <;> simp [constField, gradF, unitStep] <;> ring

lemma sum_grad {n : ℕ} [NeZero n] (l : Loop n) (P : Z2 → ℝ) :
    ∑ t : ZMod n, stepVal (gradF P) (l.x t) (l.d t) = 0 := by
  have h1 : ∀ t : ZMod n, stepVal (gradF P) (l.x t) (l.d t) = P (l.x (t + 1)) - P (l.x t) := fun t => by
    rw [stepVal_grad, l.next]
  simp only [h1]
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun t => P (l.x t))

lemma sum_eta {n : ℕ} [NeZero n] (l : Loop n) (q k ℓ : Z2) (F : Fin 2 → Z2 → ℝ) (P : Z2 → ℝ) :
    ∑ t : ZMod n, stepVal (etaOf q k ℓ F (gradF P)) (l.x t) (l.d t)
      = ∑ t : ZMod n, stepVal F (l.x t) (l.d t) := by
  unfold etaOf
  simp only [stepVal_add, constField_grad, Finset.sum_add_distrib, sum_grad, add_zero]

lemma half_step {β : Fin 2 → Z2 → ℝ} (h : Half β) (x : Z2) (d : Fin 4) :
    stepVal β x d = 1 / 2 ∨ stepVal β x d = -(1 / 2) := by
  fin_cases d
  · simpa [stepVal] using h 0 x
  · simpa [stepVal] using h 1 x
  · rcases h 0 (x - unitStep 0) with e | e
    · right; simp [stepVal, e]
    · left; simp [stepVal, e]
  · rcases h 1 (x - unitStep 1) with e | e
    · right; simp [stepVal, e]
    · left; simp [stepVal, e]

lemma half_dualRot {β : Fin 2 → Z2 → ℝ} (h : Half β) : Half (dualRot β) := by
  intro i x
  fin_cases i
  · rcases h 1 (x + unitStep 0) with e | e
    · right; simp [dualRot, e]
    · left; simp [dualRot, e]
  · simpa [dualRot] using h 0 (x + unitStep 1)

/-- A circuit with all steps `≤ 1/2` and sum `n/2` has all steps `1/2`. -/
lemma all_half {n : ℕ} [NeZero n] (f : ZMod n → ℝ) (hf : ∀ t, f t ≤ 1 / 2) (hs : ∑ t, f t = (n : ℝ) / 2) :
    ∀ t, f t = 1 / 2 := by
  have h : ∑ t, f t = ∑ _t : ZMod n, (1 / 2 : ℝ) := by
    rw [hs, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
  intro t
  exact (Finset.sum_eq_sum_iff_of_le (fun t _ => hf t)).1 h t (Finset.mem_univ t)

lemma sum_half {n : ℕ} [NeZero n] (f : ZMod n → ℝ) (hf : ∀ t, f t = 1 / 2) : ∑ t, f t = (n : ℝ) / 2 := by
  simp only [hf, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring

/-- A circuit moved by `y`. -/
def Loop.shift {n : ℕ} (l : Loop n) (y : Z2) : Loop n where
  three := l.three
  x := fun t => l.x t + y
  d := l.d
  inj := fun a b h => l.inj (add_right_cancel h)
  next := fun t => by rw [l.next, add_right_comm]
  low := fun t => by simpa using l.low t
  left := fun t h => by
    have h' : l.x t 1 = l.x 0 1 := by simpa using h
    simpa using l.left t h'
  east := l.east

lemma noHalfCcw_shift {F : Fin 2 → Z2 → ℝ} (h : NoHalfCcw F) (y : Z2) : NoHalfCcw (fun i x => F i (x + y)) := by
  intro n _ l hs
  apply h n (Loop.shift l y)
  have e : ∀ (x : Z2) (d : Fin 4), stepVal (fun i x => F i (x + y)) x d = stepVal F (x + y) d := by
    intro x d
    fin_cases d <;> simp [stepVal, sub_add_eq_add_sub]
  simpa [Loop.shift, e] using hs

lemma dual_prim {q m : Z2} (h : Prim q m) : Prim q (dualM m) := by
  refine ⟨h.1, ?_⟩
  have e : gi (dualM m) = ⟨0, 1⟩ * gi m := by
    apply Zsqrtd.ext <;> simp [gi, dualM, mulG]
  have u : IsUnit (⟨0, 1⟩ : GaussianInt) :=
    IsUnit.of_mul_eq_one ⟨0, -1⟩ (by apply Zsqrtd.ext <;> simp)
  rw [e]
  exact (isCoprime_mul_unit_left_left u _ _).2 h.2

lemma prim_ne {q m : Z2} (h : Prim q m) : q ≠ 0 := by
  rintro rfl
  have h0 : toC (0 : Z2) = 0 := by apply Complex.ext <;> simp [toC]
  have := h.1
  rw [h0, norm_zero] at this
  linarith

lemma per_grad {q : Z2} {P : Z2 → ℝ} (hP : ∀ x z, P (x + mulG q z) = P x) : Periodic q (gradF P) := by
  intro i x z
  have : x + mulG q z + unitStep i = x + unitStep i + mulG q z := by abel
  simp only [gradF, this, hP]

lemma mean_grad (hB : torusBasics) {q : Z2} (hq : q ≠ 0) {P : Z2 → ℝ} (hP : ∀ x z, P (x + mulG q z) = P x) :
    mean q (gradF P) = 0 := by
  obtain ⟨hfin, -, -, hshift, -⟩ := hB q hq
  have h0 : ∀ i : Fin 2, ∑ x ∈ hfin.toFinset, gradF P i x = 0 := by
    intro i
    have h := hshift P hP (unitStep i)
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin] at h
    simp only [gradF, Finset.sum_sub_distrib, h, sub_self]
  unfold mean
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Complex.ofReal_sum, ← Complex.ofReal_sum, h0 0, h0 1]
  simp

/-- There is a compatible gradient for every minimiser. -/
lemma pair_of (hB : torusBasics) (hP : compatPotential) (hH : compatHalf) {q m : Z2} {c : ℂ}
    (hq : Prim q m) (hc : Adm q m c) {k ℓ : Z2} (hk : Compatible k ℓ) {F : Fin 2 → Z2 → ℝ}
    (hF : IsMinE q m c k F) : ∃ a, InA q m c ℓ a ∧ Half (etaOf q k ℓ F a) := by
  obtain ⟨P, hper, hle, hreach⟩ := hP q m c hq hc k ℓ hk F hF
  have hhalfη := hH q m c hq hc k ℓ hk F hF P hper hle hreach
  refine ⟨gradF P, ⟨⟨P, hper, rfl⟩, mean_grad hB (prim_ne hq) hper, ?_⟩, hhalfη⟩
  intro x
  have key : hhalf - L0 q m x + (c - toC ℓ - hhalf) / (starRingEnd ℂ) (toC q)
      = hhalf - (L0 q m x + (toC k - c) / (starRingEnd ℂ) (toC q))
        - (toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q) := by ring
  have half_int : ∀ v : ℝ, v = 1 / 2 ∨ v = -(1 / 2) → ∃ n : ℤ, v - 1 / 2 = n := by
    rintro v (rfl | rfl)
    · exact ⟨0, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
  have hre : hhalf.re = 1 / 2 := by simp [hhalf]
  have him : hhalf.im = 1 / 2 := by simp [hhalf]
  obtain ⟨⟨n0, h0⟩, ⟨n1, h1⟩⟩ := hF.1.cls x
  constructor
  · obtain ⟨j, hj⟩ := half_int _ (hhalfη 0 x)
    refine ⟨j - n0, ?_⟩
    dsimp only
    rw [key]
    simp only [etaOf, constField, if_true] at hj
    simp only [Complex.sub_re, hre]
    push_cast
    linarith
  · obtain ⟨j, hj⟩ := half_int _ (hhalfη 1 x)
    refine ⟨j - n1, ?_⟩
    dsimp only
    rw [key]
    simp only [etaOf, constField, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)] at hj
    simp only [Complex.sub_im, him]
    push_cast
    linarith

/-- For one problem: at every label there is exactly one canonical field. -/
lemma canon_unique_exists (hB : torusBasics) (h2 : minExists) (hP : compatPotential) (hH : compatHalf)
    (hE : etaEnergy) (hG : gridCycles) (h5 : cycleGrid) (hT : trapCircuit) (hN : escapeNoCcw)
    (hR : canonReach) (hU : canonUnique) {q m : Z2} {c : ℂ} (hq : Prim q m) (hc : Adm q m c) (k : Z2) :
    ∃ F, Canon q m c k F ∧ ∀ F', Canon q m c k F' → F' = F := by
  have hk : Compatible k k := fun i => Or.inl (sub_self _)
  obtain ⟨F0, hF0⟩ := (h2 q m c hq hc).1 k
  obtain ⟨a, ha, hhalf0⟩ := pair_of hB hP hH hq hc hk hF0
  obtain ⟨h, cyc, hgrid⟩ := hG q m c hq hc k k hk F0 a hF0 ha hhalf0
  have hq0 := prim_ne hq
  -- every minimiser is half-integral with the same gradient
  have hhalfmin : ∀ F, IsMinE q m c k F → Half (etaOf q k k F a) := by
    intro F hF
    have e : energy q F = energy q F0 := (h2 q m c hq hc).2.1 k k F F0 hF hF0
    refine (hE q m c hq k k hk F a hF.1 ha).2.1 ?_
    rw [e]
    exact (hE q m c hq k k hk F0 a hF0.1 ha).2.2 hhalf0
  have hsum : ∀ (F : Fin 2 → Z2 → ℝ) (n : ℕ) [NeZero n] (l : Loop n),
      ∑ t : ZMod n, stepVal (etaOf q k k F a) (l.x t) (l.d t) = ∑ t : ZMod n, stepVal F (l.x t) (l.d t) := by
    intro F n _ l
    obtain ⟨P, -, rfl⟩ := ha.grad
    exact sum_eta l q k k F P
  -- a minimiser with a half circuit has a positive circuit
  have hccw : ∀ F, IsMinE q m c k F → ¬ HasCcw (etaOf q k k F a) → NoHalfCcw F := by
    intro F hF hno n _ l hs
    rw [← hsum F n l] at hs
    have hle : ∀ t : ZMod n, stepVal (etaOf q k k F a) (l.x t) (l.d t) ≤ 1 / 2 := by
      intro t
      rcases half_step (hhalfmin F hF) (l.x t) (l.d t) with e | e <;> rw [e] <;> norm_num
    have hall := all_half _ hle hs
    exact hno ⟨n, l, fun t => by rw [hall t]; norm_num⟩
  -- existence
  obtain ⟨F', hF', hreach⟩ := hR q m c hq hc k k hk F0 a hF0 ha hhalf0 h cyc hgrid
  have hcanon : NoHalfCcw F' := by
    refine hccw F' hF' (hN _ ?_)
    intro f M
    obtain ⟨v, ⟨j, n, z, rfl⟩, hfv⟩ := hreach f
    -- follow the cycle of the grid from `v`
    have hdir : ∀ n, 0 < stepVal (dualRot (etaOf q k k F' a)) ((cyc j).x n) ((cyc j).d n) := by
      intro n
      have e := hgrid.fixed F' hF' j n
      have e' : stepVal (dualRot (etaOf q k k F' a)) ((cyc j).x n) ((cyc j).d n)
          = stepVal (dualRot (etaOf q k k F0 a)) ((cyc j).x n) ((cyc j).d n) := by
        have lin : ∀ G : Fin 2 → Z2 → ℝ, dualRot (etaOf q k k G a) = fun i x => dualRot G i x +
            dualRot (fun i x => a i x + constField ((toC k + FinalRotors.hhalf - toC k)
              / (starRingEnd ℂ) (toC q)) i x) i x := by
          intro G
          funext i x
          fin_cases i <;> simp [etaOf, dualRot] <;> ring
        rw [lin F', lin F0, stepVal_add, stepVal_add, e]
      rw [e']
      exact hgrid.dir j n
    have hinv : ∀ w : Z2, ∀ N : ℕ, Relation.ReflTransGen (DStep (dualRot (etaOf q k k F' a)))
        ((cyc j).x n + mulG q w) ((cyc j).x (n + N) + mulG q w) := by
      intro w N
      induction N with
      | zero => exact Relation.ReflTransGen.refl
      | succ N ih =>
        refine ih.tail ⟨(cyc j).d (n + N), ?_, ?_⟩
        · rw [← add_assoc, (cyc j).next, add_right_comm]
        · have per : ∀ (i : Fin 2) (x : Z2), dualRot (etaOf q k k F' a) i (x + mulG q w)
              = dualRot (etaOf q k k F' a) i x := by
            have pη : Periodic q (etaOf q k k F' a) := by
              intro i x z
              obtain ⟨P, hper, hPa⟩ := ha.grad
              have pa : Periodic q a := hPa ▸ per_grad hper
              simp only [etaOf, hF'.1.per i x z, pa i x z, constField]
            intro i x
            have sh : ∀ u : Z2, x + mulG q w + u = x + u + mulG q w := fun u => by abel
            fin_cases i <;> simp [dualRot, sh, pη _ _ w]
          have e : stepVal (dualRot (etaOf q k k F' a)) ((cyc j).x (n + N) + mulG q w) ((cyc j).d (n + N))
              = stepVal (dualRot (etaOf q k k F' a)) ((cyc j).x (n + N)) ((cyc j).d (n + N)) := by
            have sh : ∀ u : Z2, (cyc j).x (n + N) + mulG q w - u = (cyc j).x (n + N) - u + mulG q w :=
              fun u => by abel
            simp only [stepVal, sh, per]
          rw [e]
          exact hdir _
    have hper : ∀ T : ℕ, (cyc j).x (n + T * (cyc j).len) = (cyc j).x n + mulG q (fun i => T * h j i) := by
      intro T
      induction T with
      | zero =>
        have : mulG q (fun i => ((0 : ℕ) : ℤ) * h j i) = 0 := by
          funext i; fin_cases i <;> simp [mulG]
        rw [this, Nat.zero_mul, Nat.add_zero, add_zero]
      | succ T ih =>
        rw [Nat.succ_mul, ← add_assoc, (cyc j).winding, ih, add_assoc]
        congr 1
        funext i; fin_cases i <;> simp [mulG] <;> ring
    have toCadd : ∀ x y : Z2, toC (x + y) = toC x + toC y := fun x y => by
      apply Complex.ext <;> simp [toC]
    have toCmul : ∀ T : ℕ, toC (mulG q (fun i => T * h j i)) = (T : ℂ) * (toC q * toC (h j)) := fun T => by
      apply Complex.ext <;> simp [toC, mulG] <;> ring
    have hne : toC q * toC (h j) ≠ 0 := by
      have nz : ∀ x : Z2, x ≠ 0 → toC x ≠ 0 := by
        intro x hx e
        apply hx
        have e0 := congrArg Complex.re e
        have e1 := congrArg Complex.im e
        simp [toC] at e0 e1
        funext i; fin_cases i
        · simpa using e0
        · simpa using e1
      refine mul_ne_zero (nz q hq0) (nz (h j) ?_)
      intro e
      apply hgrid.cross
      fin_cases j
      · have e' : h 0 = 0 := e
        simp [det2, e']
      · have e' : h 1 = 0 := e
        simp [det2, e']
    have hpos : 0 < ‖toC q * toC (h j)‖ := norm_pos_iff.2 hne
    obtain ⟨T, hT⟩ := exists_nat_gt
      ((M + ‖toC ((cyc j).x n + mulG q z - f)‖) / ‖toC q * toC (h j)‖)
    refine ⟨(cyc j).x (n + T * (cyc j).len) + mulG q z, ?_, hfv.trans (hinv z _)⟩
    have e : (cyc j).x (n + T * (cyc j).len) + mulG q z - f
        = mulG q (fun i => T * h j i) + ((cyc j).x n + mulG q z - f) := by
      rw [hper]; abel
    rw [e, toCadd, toCmul]
    rw [div_lt_iff₀ hpos] at hT
    have tri := norm_sub_norm_le ((T : ℂ) * (toC q * toC (h j))) (-toC ((cyc j).x n + mulG q z - f))
    rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_natCast] at tri
    linarith
  refine ⟨F', ⟨hF', hcanon⟩, fun G hG' => ?_⟩
  -- uniqueness: a canonical field reaches the grid from every dual vertex
  have reach : ∀ H, Canon q m c k H → ∀ f, ∃ v ∈ onGrid q cyc,
      Relation.ReflTransGen (DStep (dualRot (etaOf q k k H a))) f v := by
    intro H hH' f
    by_contra hcon
    have hf : f ∉ onGrid q cyc := fun hf => hcon ⟨f, hf, Relation.ReflTransGen.refl⟩
    set U := {g | Relation.ReflTransGen (DStep (dualRot (etaOf q k k H a))) f g} with hU'
    have hoff : ∀ g ∈ U, g ∉ onGrid q cyc := fun g hg hg' => hcon ⟨g, hg', hg⟩
    have hsub : U ⊆ {g | Relation.ReflTransGen
        (fun a b => (∃ d, b = a + step d) ∧ b ∉ onGrid q cyc) f g} := by
      intro g hg
      change Relation.ReflTransGen _ f g at hg
      induction hg with
      | refl => exact Relation.ReflTransGen.refl
      | tail hab hbc ih =>
        obtain ⟨d, rfl, hd⟩ := hbc
        exact ih.tail ⟨⟨d, rfl⟩, hoff _ (hab.tail ⟨d, rfl, hd⟩)⟩
    have hfin : U.Finite := ((h5 q hq0 h cyc hgrid.cross).2 f hf).subset hsub
    have hc' : HasCcw (etaOf q k k H a) := by
      refine hT _ (hhalfmin H hH'.1) hfin.toFinset ⟨f, hfin.mem_toFinset.2 Relation.ReflTransGen.refl⟩ ?_
      intro g hg g' hgg
      exact hfin.mem_toFinset.2 (Relation.ReflTransGen.tail (hfin.mem_toFinset.1 hg) hgg)
    obtain ⟨n, l, hl⟩ := hc'
    have : NeZero n := ⟨by have := l.three; omega⟩
    refine hH'.2 n l ?_
    rw [← hsum H n l]
    refine sum_half _ fun t => ?_
    rcases half_step (hhalfmin H hH'.1) (l.x t) (l.d t) with e | e
    · exact e
    · have := hl t; rw [e] at this; norm_num at this
  exact hU q m c hq hc k k hk F0 a hF0 ha hhalf0 h cyc hgrid G F' hG'.1 hF'
    (reach G hG') (reach F' ⟨hF', hcanon⟩)

/-- The statements above give the torus proposition with the covariance of the current fields. -/
theorem torusCovariant_of (hB : torusBasics) (h1 : classExists) (h2 : minExists) (hP : compatPotential)
    (hH : compatHalf) (hE : etaEnergy) (hG : gridCycles) (h5 : cycleGrid) (hT : trapCircuit)
    (hN : escapeNoCcw) (hR : canonReach) (hU : canonUnique) (h7 : unitCycle) (hF : flowFacts) (hS : dualSwap) :
    torusCovariant := by
  intro q m h5q hco
  have hq : Prim q m := ⟨h5q, hco⟩
  have hq0 := prim_ne hq
  obtain ⟨c, hc⟩ := h1 q m hq
  -- the primal family
  have prim := fun k => canon_unique_exists hB h2 hP hH hE hG h5 hT hN hR hU hq hc k
  choose E hE1 hE2 using prim
  -- the dual family
  have hq' : Prim q (dualM m) := dual_prim hq
  have hc' : Adm q (dualM m) (dualC q m c) := by
    intro k'
    set ℓ := mulG ![0, -1] k' with hℓ
    have eℓ : mulG ![0, 1] ℓ = k' := by
      funext i; fin_cases i <;> simp [hℓ, mulG]
    have hk : Compatible ℓ ℓ := fun i => Or.inl (sub_self _)
    obtain ⟨F0, hF0⟩ := (h2 q m c hq hc).1 ℓ
    obtain ⟨a, ha, -⟩ := pair_of hB hP hH hq hc hk hF0
    exact ⟨swapF a, eℓ ▸ ((hS q m c hq0).1 ℓ a).1 ha⟩
  have dual := fun k => canon_unique_exists hB h2 hP hH hE hG h5 hT hN hR hU hq' hc' k
  choose D hD1 hD2 using dual
  set al0 : Z2 → Fin 2 → Z2 → ℝ := fun ℓ => unswapF (D (mulG ![0, 1] ℓ)) with hal
  have swal : ∀ ℓ, swapF (al0 ℓ) = D (mulG ![0, 1] ℓ) := fun ℓ => swapF_unswapF _
  have hA : ∀ ℓ, InA q m c ℓ (al0 ℓ) := fun ℓ =>
    ((hS q m c hq0).1 ℓ (al0 ℓ)).2 (by rw [swal]; exact (hD1 _).1.1)
  have perA : ∀ ℓ a, InA q m c ℓ a → Periodic q a := by
    intro ℓ a ha
    obtain ⟨P, hper, rfl⟩ := ha.grad
    exact per_grad hper
  have minA : ∀ ℓ a, InA q m c ℓ a → energy q (al0 ℓ) ≤ energy q a := by
    intro ℓ a ha
    have h := (hD1 (mulG ![0, 1] ℓ)).1.2 (swapF a) (((hS q m c hq0).1 ℓ a).1 ha)
    rw [← swal, (hS q m c hq0).2 _ (perA ℓ _ (hA ℓ)), (hS q m c hq0).2 _ (perA ℓ _ ha)] at h
    exact h
  have half : ∀ k ℓ, Compatible k ℓ → Half (etaOf q k ℓ (E k) (al0 ℓ)) := by
    intro k ℓ hk
    obtain ⟨a, ha, hη⟩ := pair_of hB hP hH hq hc hk (hE1 k).1
    have e1 := (hE q m c hq k ℓ hk (E k) a (hE1 k).1.1 ha).2.2 hη
    have e2 := (hE q m c hq k ℓ hk (E k) (al0 ℓ) (hE1 k).1.1 (hA ℓ)).1
    have e3 := minA ℓ a ha
    exact (hE q m c hq k ℓ hk (E k) (al0 ℓ) (hE1 k).1.1 (hA ℓ)).2.1 (le_antisymm (by linarith) e2)
  -- the fields
  let T : TorusFields q m :=
    { c := c
      E0 := E
      al0 := al0
      E0_per := fun k => (hE1 k).1.1.per
      E0_mean := fun k => (hE1 k).1.1.mean_zero
      E0_div := fun k x => (hE1 k).1.1.sol x
      E0_class := fun k => (hE1 k).1.1.cls
      al0_grad := fun ℓ => by
        obtain ⟨P, hper, e⟩ := (hA ℓ).grad
        exact ⟨P, hper, fun i x => by rw [e]; rfl⟩
      al0_mean := fun ℓ => (hA ℓ).mean_zero
      al0_class := fun ℓ => (hA ℓ).cls
      half := fun k ℓ hk i x => half k ℓ hk i x
      excl := by
        intro k ℓ hk
        change Excl (etaOf q k ℓ (E k) (al0 ℓ))
        have hη := half k ℓ hk
        obtain ⟨P, -, ePa⟩ := (hA ℓ).grad
        constructor
        · rintro ⟨n, l, hl⟩
          have : NeZero n := ⟨by have := l.three; omega⟩
          refine (hE1 k).2 n l ?_
          rw [← sum_eta l q k ℓ (E k) P, ← ePa]
          refine sum_half _ fun t => ?_
          rcases half_step hη (l.x t) (l.d t) with e | e
          · exact e
          · have := hl t; rw [e] at this; norm_num at this
        · rintro ⟨n, l, hl⟩
          have : NeZero n := ⟨by have := l.three; omega⟩
          obtain ⟨H, -, hH'⟩ := (hB q hq0).2.2.2.2 (E k) (hE1 k).1.1.per (hE1 k).1.1.sol (hE1 k).1.1.mean_zero
          set s : ℂ := (toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q) with hs
          have lin : dualRot (etaOf q k ℓ (E k) (al0 ℓ))
              = fun i x => (gradF H i x + -(swapF (al0 ℓ) i x)) + constField (I * s) i x := by
            rw [hH']
            funext i x
            fin_cases i <;> simp [etaOf, dualRot, swapF, constField, ← hs] <;> ring
          have hneg : ∀ t : ZMod n, stepVal (dualRot (etaOf q k ℓ (E k) (al0 ℓ))) (l.x t) (l.d t)
              = -(1 / 2) := by
            intro t
            rcases half_step (half_dualRot hη) (l.x t) (l.d t) with e | e
            · have := hl t; rw [e] at this; norm_num at this
            · exact e
          have hsumneg : ∑ t : ZMod n, stepVal (dualRot (etaOf q k ℓ (E k) (al0 ℓ))) (l.x t) (l.d t)
              = -((n : ℝ) / 2) := by
            simp only [hneg, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
          rw [lin] at hsumneg
          simp only [stepVal_add, stepVal_neg, constField_grad, Finset.sum_add_distrib,
            Finset.sum_neg_distrib, sum_grad, zero_add, add_zero] at hsumneg
          refine (hD1 (mulG ![0, 1] ℓ)).2 n l ?_
          rw [← swal]
          linarith
      unit_E := fun k j => h7 q m c hq hc k j (E k) (E (k + unitStep j)) (hE1 k) (hE1 _)
      unit_al := by
        intro ℓ j
        have lin : ∀ (s : ℂ) (a b : Fin 2 → Z2 → ℝ),
            dualRot (fun i x => a i x + constField s i x - b i x)
              = fun i x => -(swapF a i x - swapF b i x) + constField (I * s) i x := by
          intro s a b
          funext i x
          fin_cases i <;> simp [dualRot, swapF, constField] <;> ring
        have conv : ∀ (w w' : Z2), w = w' → ∀ (Q : (Fin 2 → Z2 → ℝ) → Prop),
            (∃ cyc : TorusCycle q w, Q cyc.flow) → ∃ cyc : TorusCycle q w', Q cyc.flow := by
          rintro w w' rfl Q h; exact h
        have hu1 : toC (unitStep 1) = I := by apply Complex.ext <;> simp [toC, unitStep]
        have hu0 : toC (unitStep 0) = 1 := by apply Complex.ext <;> simp [toC, unitStep]
        fin_cases j
        · -- `j = 0`: `i ℓ` moves by `e₁`, and the cycle is run backwards
          change ∃ cyc : TorusCycle q (mulG ![0, 1] (unitStep 0)), ∀ i x,
            dualRot (fun i x => al0 (ℓ + unitStep 0) i x
              + constField (toC (unitStep 0) / (starRingEnd ℂ) (toC q)) i x - al0 ℓ i x) i x = cyc.flow i x
          have ek : mulG ![0, 1] (ℓ + unitStep 0) = mulG ![0, 1] ℓ + unitStep 1 := by
            funext i; fin_cases i <;> simp [mulG, unitStep]
          obtain ⟨cyc, hcyc⟩ := h7 q (dualM m) (dualC q m c) hq' hc' (mulG ![0, 1] ℓ) 1
            (D (mulG ![0, 1] ℓ)) (D (mulG ![0, 1] ℓ + unitStep 1)) (hD1 _) (hD1 _)
          obtain ⟨cyc', hrev⟩ := (hF q _ hq0 cyc).2.2.2.2.2.2
          have ew : -(-unitStep 1 : Z2) = mulG ![0, 1] (unitStep 0) := by
            funext i; fin_cases i <;> simp [mulG, unitStep]
          refine conv _ _ ew (fun Φ => ∀ i x, dualRot (fun i x => al0 (ℓ + unitStep 0) i x
              + constField (toC (unitStep 0) / (starRingEnd ℂ) (toC q)) i x - al0 ℓ i x) i x = Φ i x)
            ⟨cyc', fun i x => ?_⟩
          rw [lin, hrev, swal, swal, ek]
          have h := hcyc i x
          rw [hu1] at h
          rw [hu0]
          have ec : constField (I * (1 / (starRingEnd ℂ) (toC q))) i x
              = -constField (-I / (starRingEnd ℂ) (toC q)) i x := by
            have : I * (1 / (starRingEnd ℂ) (toC q)) = -(-I / (starRingEnd ℂ) (toC q)) := by ring
            rw [this]
            fin_cases i <;> simp [constField]
          simp only [ec]
          linarith
        · -- `j = 1`: `i ℓ` moves by `-e₀`
          change ∃ cyc : TorusCycle q (mulG ![0, 1] (unitStep 1)), ∀ i x,
            dualRot (fun i x => al0 (ℓ + unitStep 1) i x
              + constField (toC (unitStep 1) / (starRingEnd ℂ) (toC q)) i x - al0 ℓ i x) i x = cyc.flow i x
          set k' := mulG ![0, 1] (ℓ + unitStep 1) with hk'
          have ek : mulG ![0, 1] ℓ = k' + unitStep 0 := by
            funext i; fin_cases i <;> simp [hk', mulG, unitStep]
          obtain ⟨cyc, hcyc⟩ := h7 q (dualM m) (dualC q m c) hq' hc' k' 0
            (D k') (D (k' + unitStep 0)) (hD1 _) (hD1 _)
          have ew : (-unitStep 0 : Z2) = mulG ![0, 1] (unitStep 1) := by
            funext i; fin_cases i <;> simp [mulG, unitStep]
          refine conv _ _ ew (fun Φ => ∀ i x, dualRot (fun i x => al0 (ℓ + unitStep 1) i x
              + constField (toC (unitStep 1) / (starRingEnd ℂ) (toC q)) i x - al0 ℓ i x) i x = Φ i x)
            ⟨cyc, fun i x => ?_⟩
          rw [lin, swal, swal, ek, ← hk']
          have h := hcyc i x
          rw [hu0] at h
          rw [hu1]
          have ec : constField (I * (I / (starRingEnd ℂ) (toC q))) i x
              = constField (-1 / (starRingEnd ℂ) (toC q)) i x := by
            have : I * (I / (starRingEnd ℂ) (toC q)) = -1 / (starRingEnd ℂ) (toC q) := by
              rw [← mul_div_assoc, Complex.I_mul_I]
            rw [this]
          simp only [ec]
          linarith }
  refine ⟨T, ?_⟩
  -- covariance, from uniqueness
  have shiftE : ∀ (M : Z2) (c0 : ℂ), Prim q M → Adm q M c0 → ∀ (G : Z2 → Fin 2 → Z2 → ℝ),
      (∀ k, Canon q M c0 k (G k)) → (∀ k F, Canon q M c0 k F → F = G k) → ∀ k y i x,
      G k i (x + y) = G (k + mulG M ![y 0, -y 1]) i x := by
    intro M c0 hM hc0 G hG1 hG2 k y i x
    have hmin := h2 q M c0 hM hc0
    obtain ⟨hin, hen⟩ := hmin.2.2 k y (G k) (hG1 k).1.1
    have hcan : Canon q M c0 (k + mulG M ![y 0, -y 1]) (fun i x => G k i (x + y)) := by
      refine ⟨⟨hin, fun F' hF' => ?_⟩, noHalfCcw_shift (hG1 k).2 y⟩
      rw [hen, hmin.2.1 k (k + mulG M ![y 0, -y 1]) (G k) _ (hG1 k).1 (hG1 _).1]
      exact (hG1 _).1.2 F' hF'
    exact congrFun (congrFun (hG2 _ _ hcan) i) x
  have perE : ∀ (M : Z2) (c0 : ℂ) (G : Z2 → Fin 2 → Z2 → ℝ),
      (∀ k, Canon q M c0 k (G k)) → (∀ k F, Canon q M c0 k F → F = G k) → ∀ k b,
      G (k + mulG ![q 0, -q 1] b) = G k := by
    intro M c0 G hG1 hG2 k b
    have eb : toC (mulG ![q 0, -q 1] b) = (starRingEnd ℂ) (toC q) * toC b := by
      apply Complex.ext <;> simp [toC, mulG]
    have hqc : (starRingEnd ℂ) (toC q) ≠ 0 := by
      rw [Ne, map_eq_zero]
      intro e
      have := h5q
      rw [e, norm_zero] at this
      linarith
    have shiftClass : ∀ F, InE q M c0 (k + mulG ![q 0, -q 1] b) F ↔ InE q M c0 k F := by
      intro F
      have key : ∀ x, L0 q M x + (toC (k + mulG ![q 0, -q 1] b) - c0) / (starRingEnd ℂ) (toC q)
          = L0 q M x + (toC k - c0) / (starRingEnd ℂ) (toC q) + toC b := by
        intro x
        have : toC (k + mulG ![q 0, -q 1] b) = toC k + (starRingEnd ℂ) (toC q) * toC b := by
          rw [← eb]; apply Complex.ext <;> simp [toC]
        rw [this]
        field_simp
        ring
      have re_b : (toC b).re = (b 0 : ℝ) := rfl
      have im_b : (toC b).im = (b 1 : ℝ) := rfl
      have cls : FracClass (fun x => L0 q M x + (toC (k + mulG ![q 0, -q 1] b) - c0) / (starRingEnd ℂ) (toC q)) F
          ↔ FracClass (fun x => L0 q M x + (toC k - c0) / (starRingEnd ℂ) (toC q)) F := by
        unfold FracClass
        refine forall_congr' fun x => and_congr ?_ ?_
        · simp only [key, Complex.add_re _ (toC b), re_b]
          constructor
          · rintro ⟨n, hn⟩; exact ⟨n + b 0, by push_cast; linarith⟩
          · rintro ⟨n, hn⟩; exact ⟨n - b 0, by push_cast; linarith⟩
        · simp only [key, Complex.add_im _ (toC b), im_b]
          constructor
          · rintro ⟨n, hn⟩; exact ⟨n + b 1, by push_cast; linarith⟩
          · rintro ⟨n, hn⟩; exact ⟨n - b 1, by push_cast; linarith⟩
      exact ⟨fun h => ⟨h.per, h.mean_zero, h.sol, cls.1 h.cls⟩,
        fun h => ⟨h.per, h.mean_zero, h.sol, cls.2 h.cls⟩⟩
    have hcan : Canon q M c0 (k + mulG ![q 0, -q 1] b) (G k) :=
      ⟨⟨(shiftClass _).2 (hG1 k).1.1, fun F' hF' => (hG1 k).1.2 F' ((shiftClass _).1 hF')⟩, (hG1 k).2⟩
    exact (hG2 _ _ hcan).symm
  refine ⟨shiftE m c hq hc E hE1 hE2, ?_, perE m c E hE1 hE2, ?_⟩
  · intro ℓ y i x
    change unswapF (D (mulG ![0, 1] ℓ)) i (x + y) = unswapF (D (mulG ![0, 1] (ℓ + mulG m ![y 0, -y 1]))) i x
    have e : mulG ![0, 1] (ℓ + mulG m ![y 0, -y 1]) = mulG ![0, 1] ℓ + mulG (dualM m) ![y 0, -y 1] := by
      funext t; fin_cases t <;> simp [dualM, mulG] <;> ring
    have sh := shiftE (dualM m) (dualC q m c) hq' hc' D hD1 hD2 (mulG ![0, 1] ℓ) y
    have sh' : D (mulG ![0, 1] ℓ + mulG (dualM m) ![y 0, -y 1]) = fun i x => D (mulG ![0, 1] ℓ) i (x + y) := by
      funext i x; exact (sh i x).symm
    rw [e, sh']
    have r : ∀ u : Z2, x + y - ![1, 1] + u = x - ![1, 1] + u + y := fun u => by abel
    fin_cases i
    · change -(D (mulG ![0, 1] ℓ) 1 (x + y - ![1, 1] + unitStep 0))
        = -(D (mulG ![0, 1] ℓ) 1 (x - ![1, 1] + unitStep 0 + y))
      rw [r]
    · change D (mulG ![0, 1] ℓ) 0 (x + y - ![1, 1] + unitStep 1)
        = D (mulG ![0, 1] ℓ) 0 (x - ![1, 1] + unitStep 1 + y)
      rw [r]
  · intro ℓ b
    change unswapF (D (mulG ![0, 1] (ℓ + mulG ![q 0, -q 1] b))) = unswapF (D (mulG ![0, 1] ℓ))
    have e : mulG ![0, 1] (ℓ + mulG ![q 0, -q 1] b)
        = mulG ![0, 1] ℓ + mulG ![q 0, -q 1] (mulG ![0, 1] b) := by
      funext t; fin_cases t <;> simp [mulG] <;> ring
    rw [e, perE (dualM m) (dualC q m c) D hD1 hD2]

#print axioms torusCovariant_of

end FinalRotors
