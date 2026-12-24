/-
o.296-297: off a late delivery at `j` the stored bit at `j` does not change. A delivery at another
site does not change the state at `j`, and the release ends in the weak stabilization with `j` not
held (`AbelStmt`).
-/
import HighDimSeeded.Lower.Pieces2

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower

section
variable {V : Type} [DecidableEq V] {d : ℕ} (nxt : V → Fin d × Bool → V) (κ : KEnvV V d)
  (H : Set V)

private lemma emit_ne (y : V) (q : (Conf V × (V → ℕ)) × List V) {x : V} (h : x ≠ y) :
    (emitW nxt κ y q).1.1 x = q.1.1 x := by
  unfold emitW
  cases hi : κ.1.2 y (q.1.2 y) <;>
    simp [hi, attempt, leave, Function.update_of_ne h]

private lemma iter_ne (y : V) (q : (Conf V × (V → ℕ)) × List V) {x : V} (h : x ≠ y) (m : ℕ) :
    ((emitW nxt κ y)^[m] q).1.1 x = q.1.1 x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', emit_ne nxt κ y _ h, ih]

private lemma deliver_ne (q : (Conf V × (V → ℕ)) × List V) (y : V) {x : V} (h : x ≠ y) :
    (deliverW nxt κ H q y).1.1 x = q.1.1 x := by
  have hl : ∀ s : Conf V × (V → ℕ), (localW nxt κ H y s).1.1 x = s.1 x := fun s => by
    unfold localW
    split
    · exact iter_ne nxt κ y _ h _
    · rfl
  unfold deliverW
  exact (hl _).trans (Function.update_of_ne h _ _)

private lemma fold_ne (l : List V) (q : (Conf V × (V → ℕ)) × List V) {x : V} (h : x ∉ l) :
    (l.foldl (deliverW nxt κ H) q).1.1 x = q.1.1 x := by
  induction l generalizing q with
  | nil => rfl
  | cons y l ih =>
    rw [List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih _ h.2, deliver_ne nxt κ H q y h.1]

/-- Without deliveries to `x` at the depths `> b₀` the state at `x` stays. -/
private lemma level_stay (j : V) (s : Conf V × (V → ℕ)) (b₀ : ℕ) {x : V}
    (h : ∀ k, b₀ ≤ k → x ∉ (levelW nxt κ H j s k).2) (k : ℕ) (hk : b₀ ≤ k) :
    (levelW nxt κ H j s k).1.1 x = (levelW nxt κ H j s b₀).1.1 x := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [← ih]; exact fold_ne nxt κ H _ _ (h k hk)

end

theorem stayStmt_of (abel : AbelStmt) : StayStmt := by
  intro d n lam r p hd hlam hr hp α b₀ j
  filter_upwards [abel d n lam r p hd hlam hr hp α ∅ j (Finset.notMem_empty j)] with κ h hvis hlate
  have hvis' : κ ∈ visT α (insert j ∅) j := hvis
  obtain ⟨⟨K, hK⟩, -⟩ := h.2 hvis'
  have hno : ∀ k, b₀ ≤ k → j ∉ (relT α ∅ j κ k).2 := fun k hk hm => hlate ⟨hvis', k, hk, hm⟩
  have hstay : (relT α ∅ j κ (max K b₀)).1.1 j = (relT α ∅ j κ b₀).1.1 j :=
    level_stay tstep κ _ j _ b₀ hno _ (le_max_right _ _)
  rw [(hK _ (le_max_left _ _)).2] at hstay
  show occW (holdT α ∅ κ).1 j = true ↔ occW (relT α ∅ j κ b₀).1.1 j = true
  unfold occW
  rw [hstay]

end ArwHighDim.Seeded.Lower

#print axioms ArwHighDim.Seeded.Lower.stayStmt_of
