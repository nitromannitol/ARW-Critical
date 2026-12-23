/-
The definitions of `OdometerGrowth.Statements` marked (L) are those of the library. This file
proves it, one lemma per definition, so that the library's theorems can be used as they stand.

Most lemmas are equalities of functions, so that `rw` works under binders.
-/
import OdometerGrowth.Statements
import RandomSandpile.Defs.Odometer
import RandomSandpile.Defs.Recurrent
import RandomSandpile.Steps.Sec3.Burning

noncomputable section

open MeasureTheory
open scoped ENNReal Classical

namespace OdometerGrowth

variable {d : ℕ}

/-! ## The lattice -/

theorem unit_eq : @unit d = @LatticeProb.unit d := rfl

theorem adj_eq : @Adj d = @RandomSandpile.Adj d := rfl

theorem bdry_eq : @bdry d = @RandomSandpile.bdry d := rfl

theorem dClosure_eq : @dClosure d = @RandomSandpile.dClosure d := rfl

theorem lap_eq : @lap d = @LatticeProb.Sandpile.lap d := rfl

theorem lapR_eq : @lapR d = @RandomSandpile.lapR d := rfl

theorem toE_eq : @toE d = @RandomSandpile.toE d := rfl

theorem discretize_eq : @discretize d = @RandomSandpile.discretize d := rfl

theorem ql_eq : @ql d = @RandomSandpile.ql d := rfl

theorem supGrad_eq : @supGrad d = @RandomSandpile.supGrad d := rfl

theorem subGrad_eq : @subGrad d = @RandomSandpile.subGrad d := rfl

/-! ## Toppling -/

theorem dirac_eq : @dirac d = @LatticeProb.Sandpile.dirac d := by
  funext z x
  by_cases h : x = z <;> simp [dirac, LatticeProb.Sandpile.dirac, h]

theorem isTopplingFn_iff (A : Set (Site d)) (u : Site d → ℤ) :
    IsTopplingFn A u ↔ RandomSandpile.IsTopplingFn A u := Iff.rfl

theorem isLegal_iff (η : Site d → ℤ) (A : Set (Site d)) (u : Site d → ℤ) :
    IsLegal η A u ↔ RandomSandpile.IsLegal η A u := by
  unfold IsLegal RandomSandpile.IsLegal
  rw [dirac_eq, lap_eq]

theorem stabilizing_eq : @stabilizing d = @RandomSandpile.stabilizing d := rfl

theorem stabilizingSink_eq : @stabilizingSink d = @RandomSandpile.stabilizingOpen d := rfl

theorem pointwiseInf_eq : @pointwiseInf d = @RandomSandpile.pointwiseInf d := rfl

/-- The sink odometer is the library's `openOdometer`. -/
theorem wSink_eq : @wSink d = @RandomSandpile.openOdometer d := rfl

/-- The open odometer is the library's `freeOdometer`. -/
theorem vOpen_eq : @vOpen d = @RandomSandpile.freeOdometer d := rfl

theorem sOpen_eq : @sOpen d = @RandomSandpile.freeSandpile d := rfl

theorem isRecurrentFunction_iff (η : Site d → ℤ) (A : Set (Site d)) (r : Site d → ℤ) :
    IsRecurrentFunction η A r ↔ RandomSandpile.IsRecurrentFunction η A r := Iff.rfl

/-! ## The burning test -/

/-- A sum over the neighbours, written direction by direction. -/
theorem sum_nbrFinset (u : Site d → ℤ) (z : Site d) :
    ∑ y ∈ LatticeProb.nbrFinset z, u y = LatticeProb.Sandpile.nbrSumZ u z := by
  unfold LatticeProb.nbrFinset LatticeProb.Sandpile.nbrSumZ
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_pair]
    intro h
    have := congrFun h i
    simp only [LatticeProb.unit, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at this
    omega
  · intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl | rfl) (h | h) <;>
      · have h1 := congrFun h i
        have h2 := congrFun h j
        simp [LatticeProb.unit, Pi.single_eq_same, Pi.single_eq_of_ne, hij] at h1 h2

theorem mem_nbrFinset_iff_adj (z y : Site d) : y ∈ LatticeProb.nbrFinset z ↔ Adj z y := by
  simp only [LatticeProb.nbrFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Adj, unit, LatticeProb.unit]
  refine exists_congr fun i => or_congr Iff.rfl ?_
  constructor
  · rintro rfl; abel
  · rintro rfl; abel

/-- The Laplacian of the indicator of `D` at a point of `D`: neighbours in `D` minus `2d`. -/
theorem lap_indicator_one (D : Finset (Site d)) {z : Site d} (hz : z ∈ D) :
    LatticeProb.Sandpile.lap ((↑D : Set (Site d)).indicator fun _ => (1 : ℤ)) z =
      ((D.filter fun y => Adj z y).card : ℤ) - 2 * d := by
  have hf : D.filter (fun y => Adj z y) =
      (LatticeProb.nbrFinset z).filter (fun y => y ∈ D) := by
    ext y
    rw [Finset.mem_filter, Finset.mem_filter, mem_nbrFinset_iff_adj, and_comm]
  have hs : ∑ y ∈ LatticeProb.nbrFinset z, (↑D : Set (Site d)).indicator (fun _ => (1 : ℤ)) y =
      (((LatticeProb.nbrFinset z).filter fun y => y ∈ D).card : ℤ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : y ∈ D <;> simp [h]
  unfold LatticeProb.Sandpile.lap
  rw [← sum_nbrFinset, hs, hf, Set.indicator_of_mem (Finset.mem_coe.2 hz), mul_one]

/-- The burning test is the absence of forbidden subconfigurations. -/
theorem burnTest_iff (s : Site d → ℤ) (A : Set (Site d)) :
    BurnTest s A ↔ RandomSandpile.NoForbiddenSubconfig s A := by
  constructor
  · intro h B hBA hB hne
    obtain ⟨x, hx, hle⟩ := h hB.toFinset (hB.toFinset_nonempty.2 hne)
      (fun y hy => hBA (hB.mem_toFinset.1 hy))
    refine ⟨x, hB.mem_toFinset.1 hx, ?_⟩
    have hl := lap_indicator_one hB.toFinset hx
    rw [hB.coe_toFinset] at hl
    rw [hl]
    omega
  · intro h D hD hDA
    obtain ⟨z, hz, hle⟩ := h ↑D (fun y hy => hDA y hy) D.finite_toSet (Finset.coe_nonempty.2 hD)
    refine ⟨z, Finset.mem_coe.1 hz, ?_⟩
    rw [lap_indicator_one D (Finset.mem_coe.1 hz)] at hle
    omega

/-! ## The random field -/

theorem shift_eq : @shift d = @RandomSandpile.shift d := rfl

/-- A stationary ergodic bounded field is a random environment of the library. -/
def toEnvironment {P : Measure (Config d)} {M : ℤ} (h : IsErgodicField P M) :
    RandomSandpile.RandomEnvironment d where
  P := P
  isProb := h.prob
  ηmin := -M
  ηmax := M
  bounded x := (h.bounded x).mono fun _ hη => abs_le.mp hη
  stationary := h.stationary
  ergodic := h.ergodic

@[simp] theorem toEnvironment_P {P : Measure (Config d)} {M : ℤ} (h : IsErgodicField P M) :
    (toEnvironment h).P = P := rfl

@[simp] theorem toEnvironment_ηmin {P : Measure (Config d)} {M : ℤ} (h : IsErgodicField P M) :
    (toEnvironment h).ηmin = -M := rfl

@[simp] theorem toEnvironment_ηmax {P : Measure (Config d)} {M : ℤ} (h : IsErgodicField P M) :
    (toEnvironment h).ηmax = M := rfl

end OdometerGrowth

#print axioms OdometerGrowth.isLegal_iff
#print axioms OdometerGrowth.burnTest_iff
#print axioms OdometerGrowth.toEnvironment
