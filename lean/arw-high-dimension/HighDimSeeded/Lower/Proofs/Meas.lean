/-
`MeasPiece` (o.284-290): the visited and occupied events of the weak stabilization and of the
release on the torus are measurable.
-/
import HighDimSeeded.Lower.Proofs.Least
import HighDimSeeded.Proofs.MeasW
import HighDimSeeded.Lower.Proofs.Shared.ReleaseFib

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower

theorem MeasPiece_holds : MeasPiece := by
  intro hW _ _ d n α b₀ S j x
  have hvis : ∀ (S : Finset (Torus d n)) (x : Torus d n),
      MeasurableSet (visT α S x : Set (KEnvV (Torus d n) d)) := fun S x =>
    ((hW (Torus d n) d tstep Set.univ ↑S α).2 x).1
  have hhold : ∀ (S : Finset (Torus d n)) (a : Conf (Torus d n) × (Torus d n → ℕ)),
      MeasurableSet {κ : KEnvV (Torus d n) d | holdT α S κ = a} := by
    intro S a
    have h : {κ : KEnvV (Torus d n) d | holdT α S κ = a}
        = (⋂ y, {κ | (holdT α S κ).1 y = a.1 y}) ∩ ⋂ y, {κ | (holdT α S κ).2 y = a.2 y} := by
      ext κ
      simp [Prod.ext_iff, funext_iff]
    rw [h]
    exact (MeasurableSet.iInter fun y => ((hW (Torus d n) d tstep Set.univ ↑S α).2 y).2.1 _).inter
      (.iInter fun y => ((hW (Torus d n) d tstep Set.univ ↑S α).2 y).2.2 _)
  -- an event which is read from the release at one depth
  have hrel : ∀ (k : ℕ) (Q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n) → Prop),
      MeasurableSet {κ : KEnvV (Torus d n) d | Q (relT α S j κ k)} := by
    intro k Q
    have hfib : ∀ c, MeasurableSet {κ : KEnvV (Torus d n) d | relT α S j κ k = c} :=
      measurableSet_bind (hhold (insert j S))
        (g := fun s (κ : KEnvV (Torus d n) d) => levelW tstep κ ↑S j s k)
        (fun s c => measurableSet_levelW tstep ↑S j s k c)
    have h : {κ : KEnvV (Torus d n) d | Q (relT α S j κ k)}
        = ⋃ (c) (_ : Q c), {κ | relT α S j κ k = c} := by
      ext κ
      simp
    rw [h]
    exact .iUnion fun c => .iUnion fun _ => hfib c
  have hocc : MeasurableSet (occT α S x : Set (KEnvV (Torus d n) d)) :=
    (((hW (Torus d n) d tstep Set.univ ↑S α).2 x).2.1 (some 0)).compl.congr <| by
      ext κ
      simp only [occT, occW, holdT, Set.mem_compl_iff, Set.mem_ofPred_eq, ne_eq]
      exact decide_eq_true_iff.symm
  refine ⟨hvis S x, hocc, hrel b₀ fun q => occW q.1.1 x = true, ?_, ?_,
    fun c m => hhold S (c, m)⟩
  · have h : (visHat α b₀ S j x : Set (KEnvV (Torus d n) d))
        = visT α (insert j S) x ∪ ⋃ (k) (_ : k < b₀), {κ | x ∈ (relT α S j κ k).2} := by
      ext κ
      simp [visHat]
    rw [h]
    exact (hvis _ _).union (.iUnion fun k => .iUnion fun _ => hrel k fun q => x ∈ q.2)
  · have h : (lateEv α b₀ S j x : Set (KEnvV (Torus d n) d))
        = visT α (insert j S) j ∩ ⋃ (k) (_ : b₀ ≤ k), {κ | x ∈ (relT α S j κ k).2} := by
      ext κ
      simp [lateEv]
    rw [h]
    exact (hvis _ _).inter (.iUnion fun k => .iUnion fun _ => hrel k fun q => x ∈ q.2)

theorem MeasStmt_holds : MeasStmt :=
  MeasPiece_holds MeasWStmt_holds LeastWStmt_holds LeastStmt_holds

end ArwHighDim.Seeded.Lower
