import HighDimSeeded.Lower.Cuts.Rules

/-!
A factor differs from its truncation only after a late delivery: a delivery to a site changes the
configuration at that site only, so without a delivery after the truncation depth the state at the
site is the one held at that depth.
-/

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

section Deliveries

variable {V : Type} [DecidableEq V] {d : ℕ} (nxt : V → Fin d × Bool → V) (κ : KEnvV V d)

private lemma emitW_other {x y : V} (h : x ≠ y) (q : (Conf V × (V → ℕ)) × List V) :
    (emitW nxt κ y q).1.1 x = q.1.1 x := by
  unfold emitW
  dsimp only
  split
  · exact Function.update_of_ne h _ _
  · exact Function.update_of_ne h _ _

private lemma localW_other (H : Set V) {x y : V} (h : x ≠ y) (s : Conf V × (V → ℕ)) :
    (localW nxt κ H y s).1.1 x = s.1 x := by
  have it : ∀ (m : ℕ) (q : (Conf V × (V → ℕ)) × List V),
      ((emitW nxt κ y)^[m] q).1.1 x = q.1.1 x := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro q
      rw [Function.iterate_succ_apply, ih, emitW_other nxt κ h]
  unfold localW
  split_ifs
  · rw [it]
  · rfl

private lemma foldl_other (H : Set V) {x : V} (l : List V) (q : (Conf V × (V → ℕ)) × List V)
    (h : x ∉ l) : (l.foldl (deliverW nxt κ H) q).1.1 x = q.1.1 x := by
  induction l generalizing q with
  | nil => rfl
  | cons y l ih =>
    rw [List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih _ h.2]
    unfold deliverW
    dsimp only
    rw [localW_other nxt κ H h.1]
    exact Function.update_of_ne h.1 _ _

/-- Without a delivery to `x` from depth `b` on, the state at `x` stays the same. -/
private lemma levelW_stays (H : Set V) (j x : V) (s : Conf V × (V → ℕ)) (b : ℕ)
    (h : ∀ k, b ≤ k → x ∉ (levelW nxt κ H j s k).2) (k : ℕ) (hk : b ≤ k) :
    (levelW nxt κ H j s k).1.1 x = (levelW nxt κ H j s b).1.1 x := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [← ih]
    exact foldl_other nxt κ H _ _ (h k hk)

end Deliveries

/-- **Changing a factor requires a delivery after the truncation.** -/
theorem LateStmt_holds : LateStmt := by
  intro abel d n lam r p hd hlam hr hp α b₀ S j hj
  filter_upwards [abel d n lam r p hd hlam hr hp α S j hj] with κ ha
  intro hv x hx
  have hno : ∀ k, b₀ ≤ k → x ∉ (relT α S j κ k).2 := fun k hk h => hx ⟨hv, k, hk, h⟩
  obtain ⟨⟨K, hK⟩, hvis⟩ := ha.2 hv
  constructor
  · rw [hvis x]
    unfold visHat
    rw [Set.mem_union, Set.mem_ofPred_eq]
    refine or_congr Iff.rfl ⟨fun ⟨k, hk⟩ => ⟨k, ?_, hk⟩, fun ⟨k, _, hk⟩ => ⟨k, hk⟩⟩
    exact lt_of_not_ge fun h => hno k h hk
  · have h1 : (holdT α S κ).1 x = (relT α S j κ b₀).1.1 x := by
      rw [← (hK (max K b₀) (le_max_left _ _)).2]
      exact levelW_stays tstep κ ↑S j x _ b₀ hno _ (le_max_right _ _)
    unfold occT occHat occW
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h1]

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.LateStmt_holds
