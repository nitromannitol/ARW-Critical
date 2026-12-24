/-
The walk on a finite vertex set seen through the weak stabilization `holdK`. Its visited set is
that of `holdK` with nothing held, and almost surely its number of jumps is the number of jumps
`jumpsW` of the instructions which `holdK` uses. Both counts are measurable, the number of jumps
up to a null set, and `jumpsW` of `holdK` is measurable for every domain and every held set.
-/
import HighDimSeeded.Proofs.LeastW
import HighDimSeeded.Proofs.MeasW
import HighDimSeeded.Proofs.Shared.Counts
import HighDimSeeded.Proofs.StabExists

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.WalkHeld

open Counts

variable {V : Type} [DecidableEq V] {d : ℕ} (nxt : V → Fin d × Bool → V) (α : V →₀ ℕ)

/-- The visited set of the walk is that of the weak stabilization with nothing held. -/
lemma visitedK_eq (κ : KEnvV V d) : VisitedK nxt α κ = VisitedW nxt Set.univ ∅ α κ := by
  ext x
  simp [VisitedK, VisitedW, LegalK, LegalW, keepsW]

/-- That a given site is visited is a measurable event. -/
lemma measurableSet_visitedK [Countable V] (x : V) :
    MeasurableSet {κ : KEnvV V d | x ∈ VisitedK nxt α κ} := by
  simp only [visitedK_eq]
  exact ((MeasWStmt_holds V d nxt Set.univ ∅ α).2 x).1

/-- The number of visited sites is measurable. -/
lemma measurable_RK [Fintype V] : Measurable fun κ : KEnvV V d => RK nxt α κ := by
  classical
  have e : (fun κ : KEnvV V d => RK nxt α κ)
      = (fun k : ℕ => (k : ℕ∞)) ∘ fun κ => ∑ x : V, if x ∈ VisitedK nxt α κ then 1 else 0 := by
    funext κ
    rw [Function.comp_apply, ← Finset.card_filter, RK, ← Set.encard_coe_eq_coe_finsetCard,
      Finset.coe_filter_univ]
    rfl
  rw [e]
  exact (measurable_of_countable _).comp <| Finset.measurable_fun_sum _ fun x _ =>
    Measurable.ite (measurableSet_visitedK nxt α x) measurable_const measurable_const

/-- The number of jumps used by the weak stabilization of `D` with `H` held is measurable. -/
lemma measurable_jumpsW_holdK [Fintype V] (D H : Set V) :
    Measurable fun κ : KEnvV V d => jumpsW κ (holdK nxt D H α κ).2 := by
  have h2 : Measurable fun κ : KEnvV V d => (holdK nxt D H α κ).2 :=
    measurable_pi_iff.2 fun x => measurable_to_countable' fun k =>
      ((MeasWStmt_holds V d nxt D H α).2 x).2.2 k
  have hg : Measurable fun q : KEnvV V d × (V → ℕ) => jumpsW q.1 q.2 := by
    refine measurable_from_prod_countable_left fun k => ?_
    simp only [jumpsW, tsum_fintype]
    refine Finset.measurable_fun_sum _ fun x _ =>
      (measurable_of_countable (fun j : ℕ => (j : ℝ≥0∞))).comp ?_
    simp only [Finset.card_filter]
    refine Finset.measurable_fun_sum _ fun i _ =>
      Measurable.ite ?_ measurable_const measurable_const
    exact (show Measurable fun κ : KEnvV V d => κ.1.2 x i by fun_prop)
      (MeasurableSet.of_discrete (s := {a : Instr d | a ≠ none}))
  exact Measurable.comp (g := fun q : KEnvV V d × (V → ℕ) => jumpsW q.1 q.2)
    (f := fun κ => (κ, (holdK nxt D H α κ).2)) hg (measurable_id.prodMk h2)

/-- With a stabilizing list, the number of jumps of the walk is that of `holdK`. -/
lemma jk_eq_jumps [Fintype V] (κ : KEnvV V d) (L : List V)
    (hL : LegalW nxt Set.univ ∅ α κ L) (hs : StableW nxt Set.univ ∅ α κ L) :
    (JK nxt α κ : ℝ≥0∞) = jumpsW κ (holdK nxt Set.univ ∅ α κ).2 := by
  obtain ⟨hmax, hhold, -⟩ := LeastWStmt_holds V d nxt Set.univ ∅ α κ L hL hs
  have hK : ∀ l, LegalK nxt α κ l ↔ LegalW nxt Set.univ ∅ α κ l := fun l => by
    simp [LegalK, LegalW, keepsW]
  have hJ : JK nxt α κ = (jumpCountK κ L : ℕ∞) := by
    refine le_antisymm (iSup₂_le fun l hl => Nat.cast_le.2 ?_)
      (le_iSup₂ (f := fun l (_ : LegalK nxt α κ l) => (jumpCountK κ l : ℕ∞)) L ((hK L).2 hL))
    rw [jumpCount_eq κ l Finset.univ fun _ _ => Finset.mem_univ _,
      jumpCount_eq κ L Finset.univ fun _ _ => Finset.mem_univ _]
    exact Finset.sum_le_sum fun x _ => Finset.card_le_card <|
      Finset.filter_subset_filter _ (Finset.range_mono (hmax l ((hK l).1 hl) x))
  rw [hJ, hhold, jumpsW, tsum_fintype, ENat.toENNReal_coe,
    jumpCount_eq κ L Finset.univ fun _ _ => Finset.mem_univ _, Nat.cast_sum]
  simp only [run_count]

/-- Almost surely the number of jumps of the walk is that of `holdK`. -/
lemma ae_jk_eq_jumps [Fintype V] {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    ∀ᵐ κ ∂lawKV V d lam r p,
      (JK nxt α κ : ℝ≥0∞) = jumpsW κ (holdK nxt Set.univ ∅ α κ).2 := by
  filter_upwards [StabExistsStmt_holds V d nxt lam r p hd hlam hr hp Set.univ ∅ α]
    with κ ⟨L, hL, hs⟩
  exact jk_eq_jumps nxt α κ L hL hs

/-- Almost surely, more than `m` jumps is the measurable event read off `holdK`. -/
lemma lt_JK_ae_eq [Fintype V] {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1) (m : ℕ) :
    {κ : KEnvV V d | (m : ℕ∞) < JK nxt α κ} =ᵐ[lawKV V d lam r p]
      {κ : KEnvV V d | ((m : ℕ∞) : ℝ≥0∞) < jumpsW κ (holdK nxt Set.univ ∅ α κ).2} := by
  refine (ae_jk_eq_jumps nxt α hd hlam hr hp).mono fun κ h => propext ?_
  change (m : ℕ∞) < JK nxt α κ ↔ ((m : ℕ∞) : ℝ≥0∞) < jumpsW κ _
  rw [← h, ENat.toENNReal_lt]

end ArwHighDim.Seeded.Lower.WalkHeld
