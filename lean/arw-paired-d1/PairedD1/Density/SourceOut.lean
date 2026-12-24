/-
`SourceOut` (l.358): two particles at every site of `B_s` force `s` departures somewhere in `B_s`.
More particles start in the box than can stay, and only the two ends send particles out.
-/
import PairedD1.Density.Statements

open MeasureTheory ArwMonotonicity ArwDensity ArwPoint
open scoped ENNReal Classical

namespace ArwPaired

/-- For a finite set the monotone limit is the odometer of the set itself. -/
private lemma odoOn_coe (V : Finset (Site 1)) (ω : SStacks 1) (x : Site 1) :
    odoOn ↑V ω x = sOdoV 1 V ω x := by
  refine le_antisymm (iSup₂_le fun W hW => ?_)
    (le_iSup₂ (f := fun (W : Finset (Site 1)) (_ : (↑W : Set (Site 1)) ⊆ ↑V) => sOdoV 1 W ω x)
      V subset_rfl)
  refine iSup₂_le fun l hl => ?_
  have hl' : SLegal 1 V ω l := fun k hk => ⟨hW (hl k hk).1, (hl k hk).2⟩
  exact le_iSup₂ (f := fun (l : List (Site 1)) (_ : SLegal 1 V ω l) => 2 * (l.count x : ℕ∞)) l hl'

theorem SourceOut_holds (hS : OdoStable) : SourceOut := by
  intro s ω hfin
  set V := box 1 s with hV
  set ω' := addTwo V ω with hω
  have hodo : ∀ x, odoOn ↑V ω' x = sOdoV 1 V ω' x := odoOn_coe V ω'
  obtain ⟨hstab, hbal⟩ := hS ↑V ω' fun x => by
    rw [hodo]
    exact hfin x
  set u : Site 1 → ℕ := fun y => (odoOn ↑V ω' y).toNat with hu
  have hoff : ∀ y, y ∉ V → u y = 0 := by
    intro y hy
    have h0 : sOdoV 1 V ω' y = 0 := by
      refine le_antisymm (iSup₂_le fun l hl => ?_) zero_le
      have : l.count y = 0 := List.count_eq_zero.2 fun hmem => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
        exact hy (hl k hk).1
      simp [this]
    simp only [hu, hodo, h0, ENat.toNat_zero]
  have hmemV : ∀ y : Site 1, y ∈ V ↔ -(s : ℤ) ≤ y 0 ∧ y 0 ≤ s := by
    intro y
    simp [hV, box, Fintype.mem_piFinset]
  set lo : Site 1 := fun _ => -(s : ℤ) with hlo
  set hi : Site 1 := fun _ => (s : ℤ) with hhi
  have hloV : lo ∈ V := (hmemV _).2 ⟨le_rfl, by simp only [hlo]; omega⟩
  have hhiV : hi ∈ V := (hmemV _).2 ⟨by simp only [hhi]; omega, le_rfl⟩
  -- jumps from `y` to `x`
  set c : Site 1 → Site 1 → ℕ := fun y x =>
    ((Finset.range (u y)).filter fun k => nbr y (ω'.2 y k) = x).card with hc
  have harr : ∀ x, arrivals ω'.2 u (nbrs x) x = ∑ y ∈ V, c y x := by
    intro x
    change ∑ y ∈ nbrs x, c y x = ∑ y ∈ V, c y x
    have h1 : ∀ y ∈ nbrs x ∪ V, y ∉ nbrs x → c y x = 0 := by
      intro y _ hy
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k _ e => hy ?_)
      refine Finset.mem_image.2 ⟨((ω'.2 y k).1, !(ω'.2 y k).2), Finset.mem_univ _, ?_⟩
      rw [← e]
      obtain ⟨i, b⟩ := ω'.2 y k
      funext j
      rw [Subsingleton.elim j i]
      cases b <;> simp [nbr]
    have h2 : ∀ y ∈ nbrs x ∪ V, y ∉ V → c y x = 0 := by
      intro y _ hy
      simp only [hc, hoff y hy, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
    rw [Finset.sum_subset (Finset.subset_union_left (s₂ := V)) h1,
      Finset.sum_subset (Finset.subset_union_right (s₁ := nbrs x)) h2]
  -- only the two ends send particles out
  have hout : ∀ y ∈ V, u y ≤ (∑ x ∈ V, c y x) + (if y = lo then u y else 0)
      + (if y = hi then u y else 0) := by
    intro y hy
    by_cases h1 : y = lo
    · rw [ite_eq_left h1]
      omega
    by_cases h2 : y = hi
    · rw [ite_eq_left h2]
      omega
    have hin : ∀ k, nbr y (ω'.2 y k) ∈ V := by
      intro k
      have hy' := (hmemV y).1 hy
      have n1 : y 0 ≠ -(s : ℤ) := fun e => h1 (funext fun j => by
        rw [Subsingleton.elim j 0, e])
      have n2 : y 0 ≠ (s : ℤ) := fun e => h2 (funext fun j => by
        rw [Subsingleton.elim j 0, e])
      rw [hmemV]
      obtain ⟨i, b⟩ := ω'.2 y k
      rw [Subsingleton.elim i 0]
      cases b <;> simp [nbr] <;> omega
    have : ∑ x ∈ V, c y x = u y := by
      have := Finset.card_eq_sum_card_fiberwise (s := Finset.range (u y)) (t := V)
        (f := fun k => nbr y (ω'.2 y k)) fun k _ => hin k
      rw [Finset.card_range] at this
      exact this.symm
    omega
  have hsum : ∑ y ∈ V, u y ≤ (∑ x ∈ V, arrivals ω'.2 u (nbrs x) x) + u lo + u hi := by
    have h := Finset.sum_le_sum hout
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' V lo u,
      Finset.sum_ite_eq' V hi u, ite_eq_left hloV, ite_eq_left hhiV, Finset.sum_comm] at h
    simp_rw [harr]
    exact h
  -- the count of particles
  have hcard : V.card = 2 * s + 1 := by
    rw [hV, box, Fintype.card_piFinset]
    simp
    omega
  have hb : ∑ x ∈ V, etaOn ↑V ω' x + ∑ x ∈ V, u x
      = ∑ x ∈ V, ω'.1 x + ∑ x ∈ V, arrivals ω'.2 u (nbrs x) x := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => hbal x
  have heta : ∑ x ∈ V, etaOn ↑V ω' x ≤ V.card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun x hx => hstab x (Finset.mem_coe.2 hx)
  have htwo : 2 * V.card ≤ ∑ x ∈ V, ω'.1 x := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    simp only [hω, addTwo, ite_eq_left hx]
    omega
  have hends : 2 * s + 1 ≤ u lo + u hi := by omega
  have key : ∀ x ∈ V, s ≤ u x → ∃ x ∈ V, (s : ℕ∞) ≤ sOdoV 1 V ω' x := by
    intro x hx h
    refine ⟨x, hx, ?_⟩
    rw [← hodo]
    exact le_trans (ENat.natCast_le_natCast.2 h) (ENat.natCast_toNat_le_self _)
  rcases le_or_gt s (u lo) with h | h
  · exact key lo hloV h
  · exact key hi hhiV (by omega)

end ArwPaired

#print axioms ArwPaired.SourceOut_holds
