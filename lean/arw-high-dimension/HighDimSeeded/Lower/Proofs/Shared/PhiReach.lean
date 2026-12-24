/-
Where the terms of one history of directions can lie: `aC` is the average over the histories of the
part of `phiW` which is read, and every term of `phiW` sits within reach of the root, with few
held sites.
-/
import HighDimSeeded.Lower.Proofs.Shared.BaseDefs

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut.Base

lemma aC_eq (hist : HistStmt) {b₀ d n : ℕ} {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1) (v : Torus d n) (k : ℕ)
    (A : Finset (Torus d n)) :
    aC lam r p b₀ v k A
      = (∑ σ : Fin k → Steps d (b₀ + 1), ev (rd (· = A) (phiW lam tstep b₀ v k σ)) r p 0)
          / Fintype.card (Fin k → Steps d (b₀ + 1)) := by
  classical
  have h : ∀ σ : Fin k → Steps d (b₀ + 1), ev (rd (· = A) (phiW lam tstep b₀ v k σ)) r p 0
      = ∑ t : Term d n,
          if t.2.2 = ∅ ∧ t.2.1 = A then ev (phiW lam tstep b₀ v k σ t) r p 0 else 0 := by
    intro σ
    unfold rd ev
    rw [Finsupp.sum_fintype]
    · rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> rfl
    · exact fun _ => ite_self _
  simp only [h]
  rw [Finset.sum_comm, Finset.sum_div]
  unfold aC
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · exact hist b₀ d n lam r p hd hlam hr hp v k t
  · simp

variable {V : Type} [DecidableEq V] {m : ℕ}

/-- A term after one more release comes from a term before it, with a coefficient which is not
`0`. -/
private lemma mem_succ {lam : ℝ} {nxt : V → Fin m × Bool → V} {b₀ k : ℕ} {v : V}
    {σ : Fin (k + 1) → Steps m (b₀ + 1)} {t' : TermV V}
    (h : t' ∈ (phiW lam nxt b₀ v (k + 1) σ).support) :
    ∃ t ∈ (phiW lam nxt b₀ v k (Fin.init σ)).support,
      t' ∈ candV nxt b₀ (σ (Fin.last k)) t ∧ nextW lam nxt b₀ (σ (Fin.last k)) t t' ≠ 0 := by
  rw [phiW] at h
  obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum h)
  obtain ⟨u, hu, h⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
  obtain ⟨rfl, h0⟩ := Finsupp.mem_support_single _ _ _ |>.1 h
  exact ⟨t, ht, hu, right_ne_zero_of_mul h0⟩

omit [DecidableEq V] in
/-- The sites of an address are reached from its root in at most as many steps as it is long. -/
private lemma addr_word (nxt : V → Fin m × Bool → V) {b : ℕ} (σ : Steps m b) (j : V)
    (w : List (Fin 2)) :
    ∃ l : List (Fin m × Bool), l.length ≤ w.length ∧ l.foldl nxt j = addrSite nxt σ j w := by
  have h : ∀ (L : List (List (Fin 2))) (y : V), ∃ l : List (Fin m × Bool), l.length ≤ L.length ∧
      l.foldl nxt y
        = L.foldl (fun x u => if h : u.length ≤ b then nxt x (σ ⟨u, h⟩) else x) y := by
    intro L
    induction L with
    | nil => exact fun y => ⟨[], le_rfl, rfl⟩
    | cons u L ih =>
      intro y
      by_cases hu : u.length ≤ b
      · obtain ⟨l, hl, e⟩ := ih (nxt y (σ ⟨u, hu⟩))
        refine ⟨σ ⟨u, hu⟩ :: l, Nat.succ_le_succ hl, ?_⟩
        rw [List.foldl_cons, List.foldl_cons, dite_eq_left hu, e]
      · obtain ⟨l, hl, e⟩ := ih y
        refine ⟨l, hl.trans (Nat.le_succ _), ?_⟩
        rw [List.foldl_cons, dite_eq_right hu, e]
  obtain ⟨l, hl, e⟩ := h w.inits.tail j
  exact ⟨l, by simpa using hl, e⟩

lemma phiW_reach {V : Type} [DecidableEq V] {m : ℕ} (lam : ℝ) (nxt : V → Fin m × Bool → V)
    (b₀ : ℕ) (v : V) (k : ℕ) (σ : Fin k → Steps m (b₀ + 1)) (t : TermV V)
    (ht : t ∈ (phiW lam nxt b₀ v k σ).support) :
    ∀ x ∈ t.1 ∪ t.2.1 ∪ t.2.2, x ∈ reachV nxt v (k * (b₀ + 1)) := by
  induction k generalizing t with
  | zero =>
    rw [phiW] at ht
    obtain ⟨rfl, -⟩ := Finsupp.mem_support_single _ _ _ |>.1 ht
    intro x hx
    simp only [Finset.union_idempotent, Finset.empty_union, Finset.mem_singleton] at hx
    exact ⟨[], Nat.zero_le _, hx.symm⟩
  | succ k ih =>
    obtain ⟨s, hs, hc, -⟩ := mem_succ ht
    have IH := ih (Fin.init σ) s hs
    intro x hx
    have hR : (k + 1) * (b₀ + 1) = k * (b₀ + 1) + (b₀ + 1) := by ring
    unfold candV at hc
    simp only [Finset.mem_product, Finset.mem_powerset] at hc
    have hxW := Finset.union_subset (Finset.union_subset hc.1 hc.2.1) hc.2.2 hx
    rcases Finset.mem_union.1 hxW with h | h
    · obtain ⟨l, hl, e⟩ := IH x h
      exact ⟨l, hl.trans (by omega), e⟩
    obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨l, hl, e⟩ := IH j hj
    obtain ⟨l', hl', e'⟩ := addr_word nxt (σ (Fin.last k)) j w.1
    refine ⟨l ++ l', ?_, by rw [List.foldl_append, e, e']⟩
    rw [List.length_append]
    exact hR ▸ Nat.add_le_add hl (hl'.trans w.2)

lemma phiW_card (lam : ℝ) (nxt : V → Fin m × Bool → V) (b₀ : ℕ) (v : V) (k : ℕ)
    (σ : Fin k → Steps m (b₀ + 1)) (t : TermV V) (ht : t ∈ (phiW lam nxt b₀ v k σ).support) :
    t.2.1 ⊆ t.1 ∧ t.1.card ≤ k := by
  induction k generalizing t with
  | zero =>
    rw [phiW] at ht
    obtain ⟨rfl, -⟩ := Finsupp.mem_support_single _ _ _ |>.1 ht
    simp
  | succ k ih =>
    obtain ⟨s, hs, -, h⟩ := mem_succ ht
    obtain ⟨hF, hcard⟩ := ih (Fin.init σ) s hs
    unfold nextW at h
    split at h
    · obtain ⟨j, -, hK⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
      unfold nodeK1 at hK
      split at hK
      case isFalse => exact absurd rfl hK
      case isTrue c =>
        refine ⟨c.2.1, ?_⟩
        rw [c.1]
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hcard)
    · obtain ⟨z, hz, hK⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hK' := right_ne_zero_of_mul hK
      simp only [Finset.mem_product, Finset.mem_powerset] at hz
      unfold nodeK2 at hK'
      split at hK'
      case isFalse => exact absurd rfl hK'
      case isTrue c =>
        refine ⟨c.2.1, ?_⟩
        rw [c.1]
        refine (Finset.card_le_card ?_).trans (hcard.trans (Nat.le_succ _))
        exact hz.1.trans (Finset.union_subset (Finset.Subset.refl _) hF)

end ArwHighDim.Seeded.Lower.LowerCut.Base
