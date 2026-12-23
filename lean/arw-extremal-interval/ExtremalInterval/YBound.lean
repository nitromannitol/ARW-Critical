/-
`Y_n ≤ n` almost surely: an input which visits neither end loses no particle.
-/
import ExtremalInterval.Pieces
import ExtremalInterval.Toppling

open MeasureTheory

namespace ArwExtremal

open ArwDensity ArwMonotonicity

/-- A site which is not visited is not used by any legal list. -/
lemma count_eq_zero_of_not_visits {V : Finset (Site 1)} {I : Instrs} {z : Site 1 → ℕ}
    {l : List (Site 1)} (hl : Legal 1 V (z, I) l) {x : Site 1} (hx : ¬ Visits V I z x) :
    l.count x = 0 := by
  refine List.count_eq_zero.2 fun hm => hx ?_
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
  refine ⟨l.take k, fun j hj => ?_, (hl k hk).2⟩
  have hjk : j < k := lt_of_lt_of_le hj (List.length_take_le _ _)
  have := hl j (hjk.trans hk)
  simpa [List.getElem_take, List.take_take, min_eq_left hjk.le] using this

lemma mem_cube_one {n : ℕ} {x : Site 1} : x ∈ cube 1 n ↔ 0 ≤ x 0 ∧ x 0 < (n : ℤ) := by
  simp [cube, Fintype.mem_piFinset, Fin.forall_fin_one]

lemma nbr_apply_zero (x : Site 1) (p : Fin 1 × Bool) :
    nbr x p 0 = x 0 + if p.2 then 1 else -1 := by
  have h : p.1 = 0 := Subsingleton.elim _ _
  simp [nbr, h]

lemma eq_site {x : Site 1} {i : ℤ} (h : x 0 = i) : x = site i :=
  funext fun j => by rw [Subsingleton.elim j 0]; exact h

/-- When the used sites have their neighbours in `V`, the arrivals in `V` are the jumps out of the
sites of `V`. -/
private lemma no_loss (V : Finset (Site 1)) (I : Instrs) (c : Site 1 → ℕ)
    (h0 : ∀ y ∉ V, c y = 0) (hn : ∀ y ∈ V, c y ≠ 0 → ∀ p, nbr y p ∈ V) :
    ∑ x ∈ V, arrivals I c x = ∑ x ∈ V, jumpsOut 1 (0, I) x (c x) := by
  have inner : ∀ x, arrivals I c x = ∑ y ∈ V, jumpsTo 1 (0, I) y x (c y) := by
    intro x
    unfold arrivals
    rw [Finset.sum_subset (Finset.subset_union_left (s₂ := V)),
      ← Finset.sum_subset (Finset.subset_union_right (s₁ := Finset.univ.image (nbr x)))]
    · intro y _ hy
      rw [h0 y hy]
      simp [jumpsTo]
    · intro y _ hy
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ => ?_)
      rintro ⟨p, -, rfl⟩
      exact hy (Finset.mem_image.2 ⟨(p.1, !p.2), Finset.mem_univ _, ArwPoint.nbr_back y p⟩)
  rw [Finset.sum_congr rfl fun x _ => inner x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  by_cases hc : c y = 0
  · simp [hc, jumpsTo, jumpsOut]
  have all : ∀ k, ∑ x ∈ V, jumpsTo 1 (0, I) y x k = jumpsOut 1 (0, I) y k := by
    intro k
    induction k with
    | zero => simp [jumpsTo, jumpsOut]
    | succ k ih =>
      simp_rw [jumpsTo_succ]
      rw [Finset.sum_add_distrib, ih, ArwPoint.jumpsOut_succ]
      congr 1
      change (∑ x ∈ V, if ∃ p, I y k = some p ∧ nbr y p = x then 1 else 0)
        = if I y k ≠ none then 1 else 0
      cases hI : I y k with
      | none => simp
      | some p => simp [hn y hy hc p]
  exact all _

theorem pYBound_holds : pYBound := by
  intro hstab hbal hsq _ lam hlam
  filter_upwards [ae_all_iff.2 (hstab lam hlam)] with I hI n
  have key : ∀ z, Supported (cube 1 n) z → Avoids n I z → mass (cube 1 n) z ≤ n := by
    intro z hz ha
    obtain ⟨l, hl, hst⟩ := hI n z hz
    have c0 : l.count (site 0) = 0 := count_eq_zero_of_not_visits hl ha.1
    have c1 : l.count (site (n - 1)) = 0 := count_eq_zero_of_not_visits hl ha.2
    have loss := no_loss (cube 1 n) I (fun y => l.count y)
      (fun y hy => List.count_eq_zero.2 fun h => hy (ArwPoint.legal_mem hl y h))
      (fun y hy hc p => by
        have h1 : y 0 ≠ 0 := fun h => hc (by rw [eq_site h]; exact c0)
        have h2 : y 0 ≠ (n : ℤ) - 1 := fun h => hc (by rw [eq_site h]; exact c1)
        rw [mem_cube_one] at hy ⊢
        rw [nbr_apply_zero]
        split_ifs <;> omega)
    have bal := Finset.sum_congr rfl fun x (_ : x ∈ cube 1 n) => hbal (cube 1 n) I z l hl x
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, loss] at bal
    have le1 : ∑ x ∈ cube 1 n, count ((runList 1 (z, I) l).1 x) ≤ ∑ _x ∈ cube 1 n, 1 :=
      Finset.sum_le_sum fun x hx => by
        rw [hsq (cube 1 n) I z l hl hst x hx]
        unfold asleep
        split_ifs <;> omega
    have card : (cube 1 n).card = n := by simp [cube, Fintype.card_piFinset]
    rw [Finset.sum_const, smul_eq_mul, mul_one, card] at le1
    change ∑ x ∈ cube 1 n, count ((runList 1 (z, I) l).1 x)
        + ∑ x ∈ cube 1 n, jumpsOut 1 (0, I) x (l.count x)
      = mass (cube 1 n) z + ∑ x ∈ cube 1 n, jumpsOut 1 (0, I) x (l.count x) at bal
    omega
  have bdd : BddAbove {k | ∃ z, Supported (cube 1 n) z ∧ mass (cube 1 n) z = k ∧ Avoids n I z} :=
    ⟨n, fun k ⟨z, hz, hm, ha⟩ => hm ▸ key z hz ha⟩
  exact ⟨csSup_le' fun k ⟨z, hz, hm, ha⟩ => hm ▸ key z hz ha,
    fun z hz ha => le_csSup bdd ⟨z, hz, rfl, ha⟩⟩

end ArwExtremal
