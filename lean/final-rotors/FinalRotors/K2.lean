/-
Symmetry in final rotors: the second half of the proof of the half error lemma, ending in
`halfError` of Interfaces.lean from the statements of K1.lean and seven statements here. Each has the form
`premises → conclusion`, and later statements take conclusions.

The largest radius `R` of the text is not a number here: the statements at a vertex hold for every `n` at which
`B_n` does not occur, with `e^{-n/2}` for `e^{-R/2}`, and the last statement chooses `n`.
-/
import FinalRotors.K1

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

section Defs

variable {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (X : Sys) (lam θ ζ : ℂ) (B : Set Z2) (x : Z2)
  (n : ℕ)

/-- A vertex of the system, with its neighbours, at which some reference with `k = k_*` has no stack loss. -/
def AtZero : Prop :=
  IsSystem B lam θ X ∧ x ∈ B ∧ (∀ d, x + step d ∈ B) ∧
    ∃ a0 : Ref, a0.1.1 = kstar (zetaAt T lam θ x) ∧
      lossS T R X lam (zetaAt T lam θ x) x a0.1.1 a0.1.2 = 0

/-- The same, and `B_n` does not occur. -/
def AtBall : Prop := AtZero T R X lam θ B x ∧ ¬ Bad T R X lam (zetaAt T lam θ x) x n

/-- A retained index: its label is in the ball and it has no stack loss. -/
def Retained (a : Ref) : Prop := InBall n (kstar ζ) a.1.1 ∧ lossS T R X lam ζ x a.1.1 a.1.2 = 0

/-- `β₀ = e^{-R/2} + 𝓛`. -/
noncomputable def ballBeta : ℝ := Real.exp (-(n : ℝ) / 2) + calL T R X lam ζ x

/-- The retained references vary on the directions `g`. -/
def VariesOn (g : Finset (Fin 4)) : Prop :=
  ∃ c c' : Ref, Retained T R X lam ζ x n c ∧ Retained T R X lam ζ x n c' ∧
    ∃ d ∈ g, stepVal (T.E ζ c.1.1) x d ≠ stepVal (T.E ζ c'.1.1) x d

end Defs

/-- The conclusion of `k1_groups`. -/
def IsGroups (n : ℕ) (kc : Z2) (e : Z2 → Fin 4 → ℝ) (a : Fin 4 → ℝ) (G : Finset (Finset (Fin 4))) : Prop :=
  (∀ g ∈ G, g.card = 2) ∧ (∀ g ∈ G, ∀ g' ∈ G, g ≠ g' → Disjoint g g') ∧
  ¬ (({0, 2} : Finset (Fin 4)) ∈ G ∧ ({1, 3} : Finset (Fin 4)) ∈ G) ∧
  (∀ k k', InBall n kc k → InBall n kc k' → ∀ d, (∀ g ∈ G, d ∉ g) → e k d = e k' d) ∧
  ∀ g ∈ G, ∃ r C : Fin 4 → ℝ, (∀ d ∈ g, C d = 1 ∨ C d = -1) ∧ ∑ d ∈ g, C d = 0 ∧
    (∀ k, InBall n kc k → (∀ d ∈ g, e k d = r d) ∨ ∀ d ∈ g, e k d = r d + C d) ∧
    ((∀ d ∈ g, a d = r d) ∨ ∀ d ∈ g, a d = r d + C d) ∧
    (∃ k, InBall n kc k ∧ ∀ d ∈ g, e k d = r d) ∧ ∃ k, InBall n kc k ∧ ∀ d ∈ g, e k d = r d + C d

/-- `IsGroups` for the references and the true current at the vertex `x`. -/
def GroupsAt {q m : Z2} (T : TorusFields q m) (X : Sys) (lam ζ : ℂ) (x : Z2) (n : ℕ)
    (G : Finset (Finset (Fin 4))) : Prop :=
  IsGroups n (kstar ζ) (fun k d => stepVal (T.E ζ k) x d) (fun d => stepVal X.E x d - corr lam q m d) G

/-- Where a stack loss against a reference with `k = k_*` vanishes, `E` and `rf` are within a bounded distance
of the retained references and of the weighted means. -/
def nearBound : Prop :=
  ∀ c0 Cu Cst : ℝ, 0 < c0 → 0 ≤ Cst → ∃ K : ℝ, ForLargePeriods c0 Cu fun σ one lam q _ T R =>
    ∀ (θ : ℂ) (B : Set Z2) (X : Sys) (x : Z2), AtZero T R X lam θ B x →
    ∀ s : Scale, (s = .sharp ∨ s = .one) →
      let ζ := zetaAt T lam θ x
      (∀ a : Ref, lossS T R X lam ζ x a.1.1 a.1.2 = 0 → ∀ d,
        |stepVal X.E x d - stepVal (T.E ζ a.1.1) x d| ≤ K ∧ |rfTrue X x d - rfRef T R ζ x a.1.1 a.1.2 d| ≤ K) ∧
      ∀ d, |stepVal X.E x d - Etil T Cst σ s one ζ x d| ≤ K ∧ |rfTrue X x d - rftil T R Cst σ s one ζ x d| ≤ K

/-- The indices that are not retained cost `β₀`, when summing one or the size of a reference
difference. -/
def discardBound : Prop :=
  ∀ c0 Cu : ℝ, 0 < c0 → ∃ K : ℝ, ForLargePeriods c0 Cu fun _ _ lam _ _ T R =>
    ∀ (θ : ℂ) (B : Set Z2) (X : Sys) (x : Z2) (n : ℕ), AtBall T R X lam θ B x n →
      let ζ := zetaAt T lam θ x
      ∀ d, let f := fun a : {a : Ref // ¬ Retained T R X lam ζ x n a} =>
          Wtail 1 ζ (toC a.1.1.1) * (1 + |stepVal (T.E ζ a.1.1.1) x d - stepVal (T.E ζ (kstar ζ)) x d|)
        Summable f ∧ ∑' a, f a ≤ K * ballBeta T R X lam ζ x n

/-- The zero-loss conclusion of the vertex lemma, on a group where the retained
references vary and on the support of `E - E°`. -/
def pairFacts : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m) (R : RotorFields T), q ≠ 0 →
    ∀ (lam θ : ℂ) (B : Set Z2) (X : Sys) (x : Z2) (n : ℕ), AtBall T R X lam θ B x n →
      let ζ := zetaAt T lam θ x
      (∀ G, GroupsAt T X lam ζ x n G → ∀ g ∈ G, VariesOn T R X lam ζ x n g →
        ∀ a b : Ref, Retained T R X lam ζ x n a → Retained T R X lam ζ x n b → ∀ d ∈ g, ∀ d' ∈ g,
          rfRef T R ζ x a.1.1 a.1.2 d - rfRef T R ζ x a.1.1 a.1.2 d'
            = rfRef T R ζ x b.1.1 b.1.2 d - rfRef T R ζ x b.1.1 b.1.2 d' ∧
          rfTrue X x d - rfRef T R ζ x a.1.1 a.1.2 d + corr lam q m d / 2
            = rfTrue X x d' - rfRef T R ζ x a.1.1 a.1.2 d' + corr lam q m d' / 2) ∧
      ∀ a : Ref, Retained T R X lam ζ x n a → ∀ d d',
        stepVal X.E x d - Eref T lam ζ x a.1.1 d ≠ 0 → stepVal X.E x d' - Eref T lam ζ x a.1.1 d' ≠ 0 →
          rfTrue X x d - rfRef T R ζ x a.1.1 a.1.2 d + corr lam q m d / 2
            = rfTrue X x d' - rfRef T R ζ x a.1.1 a.1.2 d' + corr lam q m d' / 2

/-- The directions outside every group on which the retained references vary. -/
def outBound : Prop :=
  ∀ c0 Cu Cst C : ℝ, 0 < c0 → 0 ≤ Cst → ∃ K : ℝ, ForLargePeriods c0 Cu fun σ one lam q m T R =>
    ∀ (θ : ℂ) (B : Set Z2) (X : Sys) (x : Z2) (n : ℕ), AtBall T R X lam θ B x n →
    let ζ := zetaAt T lam θ x
    ∀ G, GroupsAt T X lam ζ x n G →
    ∀ s : Scale, (s = .sharp ∨ s = .one) → ∀ (F : TrialFields T R Cst σ C s one lam θ) (d : Fin 4),
      (∀ g ∈ G, VariesOn T R X lam ζ x n g → d ∉ g) →
      (∀ a b : Ref, Retained T R X lam ζ x n a → Retained T R X lam ζ x n b →
        stepVal (T.E ζ a.1.1) x d = stepVal (T.E ζ b.1.1) x d) ∧
      |stepVal F.Et x d - Etil T Cst σ s one ζ x d|
        ≤ K * (σ ^ 2 * ballBeta T R X lam ζ x n + epsOf lam q m / NN q) ∧
      ∀ a : Ref, Retained T R X lam ζ x n a →
        |(stepVal X.E x d - Etil T Cst σ s one ζ x d) - (stepVal X.E x d - Eref T lam ζ x a.1.1 d)|
          ≤ K * (ballBeta T R X lam ζ x n + epsOf lam q m / NN q)

/-- The cancellations on a group where the retained references vary. -/
def groupBound : Prop :=
  ∀ c0 Cu Cst C : ℝ, 0 < c0 → 0 ≤ Cst → ∃ K : ℝ, ForLargePeriods c0 Cu fun σ one lam q m T R =>
    ∀ (θ : ℂ) (B : Set Z2) (X : Sys) (x : Z2) (n : ℕ), AtBall T R X lam θ B x n →
    let ζ := zetaAt T lam θ x
    ∀ G, GroupsAt T X lam ζ x n G →
    ∀ s : Scale, (s = .sharp ∨ s = .one) → ∀ F : TrialFields T R Cst σ C s one lam θ,
      ∀ g ∈ G, VariesOn T R X lam ζ x n g →
        let Y := fun d => stepVal F.Et x d - Etil T Cst σ s one ζ x d
        let Z := fun d => F.rft x d - rftil T R Cst σ s one ζ x d
        let W := fun d => rfTrue X x d - rftil T R Cst σ s one ζ x d
        let β := ballBeta T R X lam ζ x n
        let err := epsOf lam q m / NN q
        |∑ d ∈ g, (stepVal X.E x d - Etil T Cst σ s one ζ x d)| ≤ K * (β + err) ∧
        |∑ d ∈ g, Y d| ≤ K * (σ ^ 2 * β + err) ∧
        ∀ d ∈ g, ∀ d' ∈ g, |Z d - Z d'| ≤ K * (σ ^ 2 * β + err) ∧ |W d - W d'| ≤ K * (β + err)

/-- The three sums of the three half error sums at one vertex. -/
def vertexBound : Prop :=
  ∀ c0 Cu Cst C : ℝ, 0 < c0 → 0 ≤ Cst → ∃ K : ℝ, ForLargePeriods c0 Cu fun σ one lam q m T R =>
    ∀ (θ : ℂ) (B : Set Z2) (X : Sys) (x : Z2) (n : ℕ), AtBall T R X lam θ B x n →
    let ζ := zetaAt T lam θ x
    ∀ s : Scale, (s = .sharp ∨ s = .one) → ∀ F : TrialFields T R Cst σ C s one lam θ,
      |∑ d : Fin 4, (stepVal X.E x d - Etil T Cst σ s one ζ x d) * (F.rft x d - rftil T R Cst σ s one ζ x d)|
        + |∑ d : Fin 4, (stepVal F.Et x d - Etil T Cst σ s one ζ x d)
            * (rfTrue X x d - rftil T R Cst σ s one ζ x d)|
        + |∑ d : Fin 4, (stepVal F.Et x d - Etil T Cst σ s one ζ x d)
            * (F.rft x d - rftil T R Cst σ s one ζ x d)|
      ≤ K * (σ ^ 2 * ballBeta T R X lam ζ x n + epsOf lam q m / NN q)

/-- The indices that are not retained cost `β₀`. -/
def k2_near : Prop :=
  k1_vertex → weightUpper → e1_true → e1_corr → lemVertex → nearBound

/-- Exponential tails outside the ball; inside, `k1_groups`
bounds the differences by one, while each discarded loss is `≥ 1`. -/
def k2_discard : Prop :=
  k1_vertex → k1_groups → e1_true → e1_corr → lemVertex → discardBound

/-- Where the references vary on a group, the corrected `rf` differences agree in its two directions. -/
def k2_pair : Prop :=
  k1_vertex → e1_true → e1_corr → lemVertex → pairFacts

/-- Form (i) of the trial potential with `z0` the common current of the retained indices. -/
def k2_out : Prop :=
  trialForms → discardBound → weightUpper → k1_vertex → e1_corr → outBound

/-- Form (ii) with `z0` the common difference of the retained `rf`;
a bending group by form (i) for two consecutive directions, a straight one by the zero sum of `Y` and `outBound`
on the other two directions, which are not a group. -/
def k2_group : Prop :=
  pairFacts → nearBound → discardBound → outBound → trialForms → weightUpper → k1_vertex → e1_corr → groupBound

/-- The three sums at one vertex: split the four directions into the varying groups
and the rest. -/
def k2_vertex : Prop :=
  k1_vertex → k1_groups → crudeBound → trialForms → pairFacts → nearBound → discardBound → outBound →
    groupBound → e1_true → e1_corr → vertexBound

/-- The summation: `baseBound` where the base loss is positive,
`nearBound` and `crudeBound` where `B_0` occurs, else `vertexBound` at the largest `n` (or as `n → ∞`); then sum,
with `tailBound` and `∑ 𝓛 ≲ D_1^s` (`weightLower`; `D_1^s` is finite by `weightUpper` and `k1_vertex`). -/
def k2_sum : Prop :=
  vertexBound → nearBound → baseBound → crudeBound → tailBound → k1_vertex → weightUpper → weightLower →
    lemVertex → e1_true → e1_corr → halfError

theorem halfError_of (a1 : k1_exist) (a2 : k1_forms) (a3 : k1_vertex) (a4 : k1_groups) (a5 : k1_crude)
    (a6 : k1_base) (a7 : k1_tail) (b1 : k2_near) (b2 : k2_discard) (b3 : k2_pair) (b4 : k2_out) (b5 : k2_group)
    (b6 : k2_vertex) (b7 : k2_sum) (hu : weightUpper) (hl : weightLower) (hb : corBad) (hv : lemVertex)
    (e1 : e1_true) (e2 : e1_corr) : halfError := by
  have forms : trialForms := a2 a1 a3 hu
  have crude : crudeBound := a5 forms a3 hu
  have base : baseBound := a6 crude a3 hu e1 e2 hv
  have tail : tailBound := a7 hb
  have near : nearBound := b1 a3 hu e1 e2 hv
  have disc : discardBound := b2 a3 a4 e1 e2 hv
  have pair : pairFacts := b3 a3 e1 e2 hv
  have out : outBound := b4 forms disc hu a3 e2
  have grp : groupBound := b5 pair near disc out forms hu a3 e2
  have vert : vertexBound := b6 a3 a4 crude forms pair near disc out grp e1 e2
  exact b7 vert near base crude tail a3 hu hl hv e1 e2

end FinalRotors
