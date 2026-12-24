-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The value `S_j H(x) = sup_{σ ≤ j} E_x H(X_σ)` (l.278-281): it is the payoff plus the
odometer of `(P - I) H`, hence obeys the dynamic programming recursion.
-/
import D4.Objects
import Sandpile.Support.SceneryBridge
import Sandpile.External.BPSHProved

open MeasureTheory

namespace D4

/-! ### The optimal stopping value with a payoff at the stopping time -/

/-- Dynkin's formula for a stopping time of the walk bounded by `n`. -/
private lemma shared_svalRec_dynkin (H : Z4 → ℝ) : ∀ (n : ℕ) (x : Z4) (τ : (ℕ → Z4) → ℕ),
    LatticeProb.Graph.IsStopping τ → (∀ X, τ X ≤ n) →
    LatticeProb.Graph.walkExp (LatticeProb.lattice 4) n x
      (fun X => H (X (τ X))
        + -(∑ i ∈ Finset.range (τ X), (LatticeProb.walkOp H (X i) - H (X i)))) = H x := by
  intro n
  induction n with
  | zero =>
      intro x τ _ hle
      have h0 : τ (fun _ => x) = 0 := Nat.le_zero.mp (hle _)
      show H ((fun _ => x) (τ fun _ => x)) + _ = H x
      simp [h0]
  | succ n ih =>
      intro x τ hτ hle
      have hconn := LatticeProb.Graph.Zd.latticeConnected 4
      by_cases h0 : τ (fun _ => x) = 0
      · have hz : ∀ X : ℕ → Z4, τ (LatticeProb.Graph.cons x X) = 0 := by
          intro X
          refine hτ 0 (fun _ => x) _ (fun j hj => ?_) h0
          obtain rfl : j = 0 := Nat.le_zero.mp hj
          rfl
        have e : (fun X : ℕ → Z4 => (fun X => H (X (τ X))
              + -(∑ i ∈ Finset.range (τ X), (LatticeProb.walkOp H (X i) - H (X i))))
                (LatticeProb.Graph.cons x X)) = fun _ => H x := by
          funext X
          simp only [hz X, Finset.range_zero, Finset.sum_empty, neg_zero, add_zero]
          rfl
        rw [LatticeProb.Graph.walkExp_succ]
        simp only at e
        rw [e]
        simp_rw [LatticeProb.Graph.walkExp_const hconn]
        rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul,
          LatticeProb.Graph.Zd.degree_eq]
        push_cast
        ring
      · have hpos : ∀ X : ℕ → Z4, τ (LatticeProb.Graph.cons x X) ≠ 0 := by
          intro X h
          refine h0 (hτ 0 (LatticeProb.Graph.cons x X) _ (fun j hj => ?_) h)
          obtain rfl : j = 0 := Nat.le_zero.mp hj
          rfl
        set τ' : (ℕ → Z4) → ℕ := fun X => τ (LatticeProb.Graph.cons x X) - 1 with hτ'
        have hsucc : ∀ X, τ (LatticeProb.Graph.cons x X) = τ' X + 1 := fun X => by
          have := hpos X
          simp only [hτ']
          omega
        have hst : LatticeProb.Graph.IsStopping τ' := by
          intro k X Y hXY hk
          have h1 : τ (LatticeProb.Graph.cons x X) = k + 1 := by rw [hsucc, hk]
          have h2 : τ (LatticeProb.Graph.cons x Y) = k + 1 := by
            refine hτ (k + 1) _ _ (fun j hj => ?_) h1
            cases j with
            | zero => rfl
            | succ j => exact hXY j (by omega)
          simp only [hτ']
          omega
        have hle' : ∀ X, τ' X ≤ n := fun X => by
          have := hle (LatticeProb.Graph.cons x X)
          rw [hsucc] at this
          omega
        have e : (fun X : ℕ → Z4 => (fun X => H (X (τ X))
              + -(∑ i ∈ Finset.range (τ X), (LatticeProb.walkOp H (X i) - H (X i))))
                (LatticeProb.Graph.cons x X))
            = fun X => (H (X (τ' X))
              + -(∑ i ∈ Finset.range (τ' X), (LatticeProb.walkOp H (X i) - H (X i))))
              + -(LatticeProb.walkOp H x - H x) := by
          funext X
          simp only [hsucc X]
          rw [Finset.sum_range_succ']
          have e1 : LatticeProb.Graph.cons x X (τ' X + 1) = X (τ' X) := rfl
          have e2 : ∀ i, LatticeProb.Graph.cons x X (i + 1) = X i := fun _ => rfl
          have e3 : LatticeProb.Graph.cons x X 0 = x := rfl
          simp only [e1, e2, e3]
          ring
        rw [LatticeProb.Graph.walkExp_succ]
        simp only at e
        rw [e]
        have h3 : ∀ y : Z4, LatticeProb.Graph.walkExp (LatticeProb.lattice 4) n y
              (fun X => (H (X (τ' X))
                + -(∑ i ∈ Finset.range (τ' X), (LatticeProb.walkOp H (X i) - H (X i))))
                + -(LatticeProb.walkOp H x - H x))
            = H y + -(LatticeProb.walkOp H x - H x) := by
          intro y
          rw [LatticeProb.Graph.walkExp_add, ih y τ' hst hle',
            LatticeProb.Graph.walkExp_const hconn]
        simp_rw [h3]
        have h4 : (∑ y ∈ (LatticeProb.lattice 4).neighborFinset x, H y)
            / ((LatticeProb.lattice 4).degree x : ℝ) = LatticeProb.walkOp H x :=
          LatticeProb.Graph.Zd.walkOp_eq H x
        rw [Finset.sum_add_distrib, add_div, h4, Finset.sum_const,
          SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul,
          LatticeProb.Graph.Zd.degree_eq]
        push_cast
        ring

/-- `S_j H - H` is the odometer of `(P - I) H`. -/
theorem shared_sval_odometer (H : Z4 → ℝ) (j : ℕ) (x : Z4) :
    Sval H j x = H x + Sandpile.odometerOf (fun z => LatticeProb.walkOp H z - H z) j x := by
  set ζ : Z4 → ℝ := fun z => LatticeProb.walkOp H z - H z with hζ
  set S : Set ℝ := {a | ∃ τ : (ℕ → Z4) → ℕ, Sandpile.IsWalkStopping τ ∧ (∀ X, τ X ≤ j) ∧
    a = ∫ X, Sandpile.sceneryPartialSum ζ (τ X) X ∂(Sandpile.walkLaw 4 x)} with hS
  have hW := LatticeProb.Graph.walkAverageIsIntegral 4 (by norm_num) j x
  -- the two expectations are finite averages
  have hA : ∀ τ : (ℕ → Z4) → ℕ, Sandpile.IsWalkStopping τ → (∀ X, τ X ≤ j) →
      (∀ X Y : ℕ → Z4, (∀ i ≤ j, X i = Y i) → τ X = τ Y) := by
    intro τ hτ hle X Y h
    exact (hτ (τ X) X Y (fun i hi => h i (hi.trans (hle X))) rfl).symm
  have hB : ∀ τ : (ℕ → Z4) → ℕ, Sandpile.IsWalkStopping τ → (∀ X, τ X ≤ j) →
      ∫ X, H (X (τ X)) ∂(Sandpile.walkLaw 4 x)
        = H x + ∫ X, Sandpile.sceneryPartialSum ζ (τ X) X ∂(Sandpile.walkLaw 4 x) := by
    intro τ hτ hle
    have h1 := hW (fun X => H (X (τ X))) (fun X Y h => by
      rw [← hA τ hτ hle X Y h]
      exact congrArg H (h _ (hle X)))
    have h2 := hW (fun X => Sandpile.sceneryPartialSum ζ (τ X) X) (fun X Y h => by
      rw [← hA τ hτ hle X Y h]
      exact Finset.sum_congr rfl fun i hi => by
        rw [h i ((Finset.mem_range.mp hi).le.trans (hle X))])
    have h3 := shared_svalRec_dynkin H j x τ hτ hle
    rw [LatticeProb.Graph.walkExp_add] at h3
    have h4 : LatticeProb.Graph.walkExp (LatticeProb.lattice 4) j x
          (fun X => -(∑ i ∈ Finset.range (τ X), (LatticeProb.walkOp H (X i) - H (X i))))
        = -LatticeProb.Graph.walkExp (LatticeProb.lattice 4) j x
          (fun X => Sandpile.sceneryPartialSum ζ (τ X) X) := by
      have h5 := LatticeProb.Graph.walkExp_add (G := LatticeProb.lattice 4) j x
        (fun X => -(∑ i ∈ Finset.range (τ X), (LatticeProb.walkOp H (X i) - H (X i))))
        (fun X => Sandpile.sceneryPartialSum ζ (τ X) X)
      have e : (fun X : ℕ → Z4 =>
            -(∑ i ∈ Finset.range (τ X), (LatticeProb.walkOp H (X i) - H (X i)))
            + Sandpile.sceneryPartialSum ζ (τ X) X) = fun _ => (0 : ℝ) := by
        funext X
        simp [Sandpile.sceneryPartialSum, hζ]
      rw [e, LatticeProb.Graph.walkExp_const (LatticeProb.Graph.Zd.latticeConnected 4)] at h5
      linarith
    rw [h4, h1, h2] at h3
    change (∫ X, H (X (τ X)) ∂(LatticeProb.siteWalkLaw 4 x))
      = H x + ∫ X, Sandpile.sceneryPartialSum ζ (τ X) X ∂(LatticeProb.siteWalkLaw 4 x)
    linarith
  have hne : S.Nonempty :=
    ⟨_, fun _ => 0, fun k X Y _ h => h, fun _ => Nat.zero_le _, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨LatticeProb.Graph.walkExp (LatticeProb.lattice 4) j x
      (fun X => ∑ i ∈ Finset.range j, |ζ (X i)|), ?_⟩
    rintro a ⟨τ, hτ, hle, rfl⟩
    have h2 := hW (fun X => Sandpile.sceneryPartialSum ζ (τ X) X) (fun X Y h => by
      rw [← hA τ hτ hle X Y h]
      exact Finset.sum_congr rfl fun i hi => by
        rw [h i ((Finset.mem_range.mp hi).le.trans (hle X))])
    change (∫ X, Sandpile.sceneryPartialSum ζ (τ X) X ∂(LatticeProb.siteWalkLaw 4 x)) ≤ _
    rw [← h2]
    refine LatticeProb.Graph.walkExp_mono fun X => ?_
    refine (Finset.sum_le_sum fun i _ => le_abs_self (ζ (X i))).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hle X))
      fun i _ _ => abs_nonneg _
  have e : Sval H j x = sSup ((fun a => H x + a) '' S) := by
    unfold Sval Sandpile.stoppingSup
    congr 1
    ext a
    constructor
    · rintro ⟨τ, hτ, hle, rfl⟩
      exact ⟨_, ⟨τ, hτ, hle, rfl⟩, (hB τ hτ hle).symm⟩
    · rintro ⟨b, ⟨τ, hτ, hle, rfl⟩, rfl⟩
      exact ⟨τ, hτ, hle, (hB τ hτ hle).symm⟩
  have h5 : sSup ((fun a => H x + a) '' S) = H x + sSup S :=
    ((OrderIso.addLeft (H x)).map_csSup' hne hbdd).symm
  rw [e, h5, (Sandpile.External.optimalStopping 4 (by norm_num) ζ j x).1]
  rfl

/-- `S_0 H = H`. -/
theorem shared_sval_zero (H : Z4 → ℝ) (x : Z4) : Sval H 0 x = H x := by
  rw [shared_sval_odometer]
  simp [Sandpile.odometerOf]

/-- `S_{n+1} H = max (H, P S_n H)`. -/
theorem shared_sval_succ (H : Z4 → ℝ) (n : ℕ) (x : Z4) :
    Sval H (n + 1) x = max (H x) (LatticeProb.walkOp (Sval H n) x) := by
  have e : Sval H n = fun y =>
      H y + Sandpile.odometerOf (fun z => LatticeProb.walkOp H z - H z) n y :=
    funext fun y => shared_sval_odometer H n y
  have hadd : LatticeProb.walkOp (Sval H n) x = LatticeProb.walkOp H x
      + Sandpile.avg (Sandpile.odometerOf (fun z => LatticeProb.walkOp H z - H z) n) x := by
    rw [e]
    unfold Sandpile.avg LatticeProb.walkOp LatticeProb.nbrSum
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [shared_sval_odometer, hadd]
  show H x + max 0 _ = _
  rw [← max_add_add_left]
  congr 1 <;> ring

/-- A functional of the first `n` positions is integrable for the walk. -/
theorem shared_integrable_walk (n : ℕ) (x : Z4) (F : (ℕ → Z4) → ℝ)
    (hF : ∀ X Y : ℕ → Z4, (∀ i ≤ n, X i = Y i) → F X = F Y) :
    Integrable F (Sandpile.walkLaw 4 x) := by
  classical
  have : IsProbabilityMeasure (Sandpile.walkLaw 4 x) :=
    inferInstanceAs (IsProbabilityMeasure (LatticeProb.siteWalkLaw 4 x))
  have hm : Measurable F := LatticeProb.measurable_of_dependsUpTo (n := n) hF
  set B := LatticeProb.boxFinset x n with hB
  refine Integrable.of_bound hm.aestronglyMeasurable
    (∑ a ∈ Fintype.piFinset (fun _ : Fin (n + 1) => B),
      |F (LatticeProb.prefixExt n a)|) ?_
  have hae := LatticeProb.ae_adj_siteWalkLaw (d := 4) x
  change ∀ᵐ X ∂(LatticeProb.siteWalkLaw 4 x), _
  filter_upwards [hae] with X hX
  have hmem : (fun i : Fin (n + 1) => X i) ∈ Fintype.piFinset (fun _ : Fin (n + 1) => B) :=
    Fintype.mem_piFinset.2 fun i => LatticeProb.mem_boxFinset_of_adj hX.1
      (fun k _ => hX.2 k) (by omega : (i : ℕ) ≤ n)
  have hFX : F X = F (LatticeProb.prefixExt n fun i => X i) :=
    hF _ _ fun i hi => by rw [LatticeProb.prefixExt_apply _ hi]
  rw [Real.norm_eq_abs, hFX]
  exact Finset.single_le_sum
    (f := fun a : Fin (n + 1) → Z4 => |F (LatticeProb.prefixExt n a)|)
    (fun a _ => abs_nonneg _) hmem

/-- A stopping rule bounded by `n` gives no more than `S_n H`. -/
theorem shared_le_sval (H : Z4 → ℝ) (n : ℕ) (x : Z4) (τ : (ℕ → Z4) → ℕ)
    (hτ : Sandpile.IsWalkStopping τ) (hle : ∀ X, τ X ≤ n) :
    ∫ X, H (X (τ X)) ∂(Sandpile.walkLaw 4 x) ≤ Sval H n x := by
  have hW := LatticeProb.Graph.walkAverageIsIntegral 4 (by norm_num) n x
  have hdep : ∀ σ : (ℕ → Z4) → ℕ, Sandpile.IsWalkStopping σ → (∀ X, σ X ≤ n) →
      ∀ X Y : ℕ → Z4, (∀ i ≤ n, X i = Y i) → H (X (σ X)) = H (Y (σ Y)) := by
    intro σ hσ hσn X Y h
    have e : σ Y = σ X := hσ (σ X) X Y (fun i hi => h i (hi.trans (hσn X))) rfl
    rw [e, h _ (hσn X)]
  refine le_csSup ?_ ⟨τ, hτ, hle, rfl⟩
  refine ⟨LatticeProb.Graph.walkExp (LatticeProb.lattice 4) n x
    (fun X => ∑ i ∈ Finset.range (n + 1), |H (X i)|), ?_⟩
  rintro a ⟨σ, hσ, hσn, rfl⟩
  have h := hW (fun X => H (X (σ X))) (hdep σ hσ hσn)
  change (∫ X, H (X (σ X)) ∂(LatticeProb.siteWalkLaw 4 x)) ≤ _
  rw [← h]
  refine LatticeProb.Graph.walkExp_mono fun X => (le_abs_self _).trans ?_
  exact Finset.single_le_sum (f := fun i => |H (X i)|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (hσn X)))

end D4
