/-
Cut of the row `LimitPiece` (o.488, the passage from the torus to the tree).
  `TorusSameStmt`  the torus environment read off `ℤ^d`, and the walks agree off wrapping
  `TorusTailStmt`  exponential tail of the walk for `p < 1/8`, uniform over finite graphs
  `TorusSumStmt`   `T` and `J` on the torus as integrals of the walk, and their limits
`limitPiece_of_cut` proves `LimitPiece`. Its other inputs are proved in the upper half,
with the same words: `LeastWStmt`, `MeasWStmt`, `StabExistsStmt`, and `TreeMeasStmt` below.

The tree is reached through `WalkReadingStmt`, which reads the walk on `ℤ^d` as the tree with full
history. So the torus is compared with the walk on `ℤ^d`, not with the tree.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Pieces2

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology

namespace ArwHighDim.Seeded.Lower.LowerCut

/-- The representative in `(-(n + 1), n + 1]^d` of a site of the torus of side `2 n + 2`. -/
def liftT {d n : ℕ} (x : Torus d n) : Site d := fun i => (x i).valMinAbs

/-- The environment on the torus read off an environment on `ℤ^d`. -/
def torusEnv (d n : ℕ) (κ : KEnv d) : KEnvV (Torus d n) d :=
  ((fun x => κ.1.1 (liftT x), fun x => κ.1.2 (liftT x)), fun x => κ.2 (liftT x))

/-- The environment read off `ℤ^d` has the torus law. The walk from one particle at `0` visits
more than `m ≤ n` sites, or makes more than `m` jumps, on the torus exactly if it does so on
`ℤ^d`: until then it does not wrap. -/
def TorusSameStmt : Prop :=
  ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Icc (0 : ℝ) 1 →
    MeasurePreserving (torusEnv d n) (lawK d lam r p) (lawT d n lam r p) ∧
    ∀ (κ : KEnv d) (m : ℕ), m ≤ n →
      ((m : ℕ∞) < RK tstep (Finsupp.single (0 : Torus d n) 1) (torusEnv d n κ) ↔
        (m : ℕ∞) < RK nbr (Finsupp.single (0 : Site d) 1) κ) ∧
      ((m : ℕ∞) < JK tstep (Finsupp.single (0 : Torus d n) 1) (torusEnv d n κ) ↔
        (m : ℕ∞) < JK nbr (Finsupp.single (0 : Site d) 1) κ)

/-- o.488: the size of the walk from one particle has an exponential tail, uniformly in the finite
graph (the jumps are dominated by a binary tree with `Bin(2, p)` offspring). -/
def TorusTailStmt : Prop :=
  LeastWStmt → StabExistsStmt →
    ∀ (V : Type) [DecidableEq V] [Fintype V] (d : ℕ) (nxt : V → Fin d × Bool → V) (lam r p : ℝ),
      0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) (1 / 8) → ∀ (x : V) (m : ℕ),
        lawKV V d lam r p {κ | (m : ℕ∞) < RK nxt (Finsupp.single x 1) κ}
            ≤ ENNReal.ofReal (3 * (3 / 4) ^ m) ∧
        lawKV V d lam r p {κ | (m : ℕ∞) < JK nxt (Finsupp.single x 1) κ}
            ≤ ENNReal.ofReal (3 * (3 / 4) ^ m)

/-- The limit in the side: `T` and the mean number of jumps on the torus tend to the means of the
walk on `ℤ^d`, which are finite. -/
def TorusSumStmt : Prop :=
  WalkReadingStmt → LeastWStmt → MeasWStmt → StabExistsStmt → TorusSameStmt → TorusTailStmt →
    ∀ (d : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
      p ∈ Set.Ico (0 : ℝ) (1 / 8) →
      (∫⁻ κ, (RK nbr (Finsupp.single (0 : Site d) 1) κ : ℝ≥0∞) ∂lawK d lam r p) ≠ ⊤ ∧
      (∫⁻ κ, (JK nbr (Finsupp.single (0 : Site d) 1) κ : ℝ≥0∞) ∂lawK d lam r p) ≠ ⊤ ∧
      Tendsto (fun n => Tsum lam r p (Finsupp.single (0 : Torus d n) 1)) atTop
        (𝓝 (∫⁻ κ, (RK nbr (Finsupp.single (0 : Site d) 1) κ : ℝ≥0∞) ∂lawK d lam r p).toReal) ∧
      Tendsto (fun n => (∫⁻ κ, jumpsW κ (holdT (Finsupp.single (0 : Torus d n) 1) ∅ κ).2
          ∂lawT d n lam r p).toReal) atTop
        (𝓝 (∫⁻ κ, (JK nbr (Finsupp.single (0 : Site d) 1) κ : ℝ≥0∞) ∂lawK d lam r p).toReal)

/-- The counts of the tree are measurable. Not new: `MeasTreeStmt` of the upper half, the same
words. -/
def TreeMeasStmt : Prop :=
  ∀ (d : ℕ) (seed : Bool) (h : ℕ∞), Measurable (newCount seed h : Marks d → ℝ≥0∞) ∧
    Measurable (jumpTotal seed h : Marks d → ℝ≥0∞)

/-- The reading of the walk as the tree, for the two means. -/
lemma means_eq_of_walk (walk : WalkReadingStmt) (tree : TreeMeasStmt) {d : ℕ} {lam r p : ℝ}
    (hd : 0 < d)
    (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    newMean d lam ⊤ r p
        = ∫⁻ κ, (RK nbr (Finsupp.single (0 : Site d) 1) κ : ℝ≥0∞) ∂lawK d lam r p ∧
      jumpMean d lam ⊤ r p
        = ∫⁻ κ, (JK nbr (Finsupp.single (0 : Site d) 1) κ : ℝ≥0∞) ∂lawK d lam r p := by
  obtain ⟨hm, hmap⟩ := walk d lam r p false hd hlam hr hp
  have hseed : ∀ κ : KEnv d, seedEnv false κ = κ := fun κ => by simp [seedEnv]
  simp only [hseed] at hmap
  have hcast : Measurable fun k : ℕ∞ => (k : ℝ≥0∞) := measurable_of_countable _
  have hf : Measurable fun κ : KEnv d =>
      ((RK nbr (Finsupp.single (0 : Site d) 1) κ : ℝ≥0∞),
        (JK nbr (Finsupp.single (0 : Site d) 1) κ : ℝ≥0∞)) :=
    (hcast.comp (hm _).1).prodMk (hcast.comp (hm _).2)
  have hg : Measurable fun ω : Marks d =>
      ((newCount false ⊤ ω : ℝ≥0∞), (jumpTotal false ⊤ ω : ℝ≥0∞)) :=
    (tree d false ⊤).1.prodMk (tree d false ⊤).2
  have key : ∀ φ : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞, Measurable φ →
      ∫⁻ ω, φ ((newCount false ⊤ ω : ℝ≥0∞), (jumpTotal false ⊤ ω : ℝ≥0∞)) ∂marksLaw d lam r p
        = ∫⁻ κ, φ ((RK nbr (Finsupp.single (0 : Site d) 1) κ : ℝ≥0∞),
            (JK nbr (Finsupp.single (0 : Site d) 1) κ : ℝ≥0∞)) ∂lawK d lam r p := by
    intro φ hφ
    rw [← lintegral_map hφ hg, ← hmap, lintegral_map hφ hf]
  exact ⟨key Prod.fst measurable_fst, key Prod.snd measurable_snd⟩

theorem limitPiece_of_cut (least : LeastWStmt) (meas : MeasWStmt) (stab : StabExistsStmt)
    (tree : TreeMeasStmt) (same : TorusSameStmt) (tail : TorusTailStmt) (sum : TorusSumStmt) :
    LimitPiece := by
  intro walk lam hlam p hp0 hp
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by linarith)]
    linarith
  have h1 : min (sOf lam) (1 - sOf lam) ≤ sOf lam := min_le_left _ _
  have h2 : min (sOf lam) (1 - sOf lam) ≤ 1 - sOf lam := min_le_right _ _
  have h3 : 0 < min (sOf lam) (1 - sOf lam) := lt_min hs0 (by linarith)
  refine ⟨min (sOf lam) (1 - sOf lam), h3, 1, fun d hd r hr => ?_⟩
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hd0 : 0 < d := hd
  have hp1 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  obtain ⟨-, -, hR, hJ⟩ :=
    sum walk least meas stab same tail d lam r p hd0 hlam hr' ⟨hp0.le, hp⟩
  obtain ⟨eR, eJ⟩ := means_eq_of_walk walk tree hd0 hlam hr' hp1
  rw [eR, eJ]
  exact ⟨hR, hJ⟩

end ArwHighDim.Seeded.Lower.LowerCut
