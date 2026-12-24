/-
`eq:sbal` (l.313-316): on a window with finite odometer the particles are counted exactly. The
arrivals at a site come from its two neighbours, the right arrows of the left one and the left
arrows of the right one.
-/
import PairedD1.Density.LimitStatements

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

lemma WinBalance_nbr (k : ℤ) (p : Fin 1 × Bool) :
    nbr (pt k) p = pt (if p.2 then k + 1 else k - 1) := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨j, b⟩ := p
  obtain rfl : j = 0 := Subsingleton.elim _ _
  cases b <;> simp [nbr, pt, sub_eq_add_neg]

lemma WinBalance_pt_inj {k l : ℤ} : pt k = pt l ↔ k = l :=
  ⟨fun h => congrFun h 0, fun h => h ▸ rfl⟩

lemma WinBalance_nbrs (k : ℤ) : nbrs (pt k) = {pt (k - 1), pt (k + 1)} := by
  ext y
  simp only [nbrs, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨j, b⟩, rfl⟩
    rw [WinBalance_nbr]
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨(0, false), by rw [WinBalance_nbr]; rfl⟩
    · exact ⟨(0, true), by rw [WinBalance_nbr]; rfl⟩

lemma WinBalance_mem (a b k : ℤ) : pt k ∈ lineIcc a b ↔ a ≤ k ∧ k ≤ b := by
  unfold lineIcc
  rw [Finset.mem_image]
  constructor
  · rintro ⟨l, hl, h⟩
    rw [WinBalance_pt_inj] at h
    subst h
    exact Finset.mem_Icc.1 hl
  · exact fun h => ⟨k, Finset.mem_Icc.2 h, rfl⟩

/-- The arrows from the left neighbour which arrive are the right ones. -/
lemma WinBalance_fromLeft (a : Site 1 → ℕ → Fin 1 × Bool) (k : ℤ) (n : ℕ) :
    (Finset.range n).filter (fun j => nbr (pt (k - 1)) (a (pt (k - 1)) j) = pt k)
      = (Finset.range n).filter (fun j => (a (pt (k - 1)) j).2 = true) := by
  refine Finset.filter_congr fun j _ => ?_
  rw [WinBalance_nbr, WinBalance_pt_inj]
  cases (a (pt (k - 1)) j).2
  · simp only [Bool.false_eq_true, ite_false, iff_false]; omega
  · simp

lemma WinBalance_fromRight (a : Site 1 → ℕ → Fin 1 × Bool) (k : ℤ) (n : ℕ) :
    (Finset.range n).filter (fun j => nbr (pt (k + 1)) (a (pt (k + 1)) j) = pt k)
      = (Finset.range n).filter (fun j => ¬ (a (pt (k + 1)) j).2 = true) := by
  refine Finset.filter_congr fun j _ => ?_
  rw [WinBalance_nbr, WinBalance_pt_inj]
  cases (a (pt (k + 1)) j).2
  · simp
  · simp only [ite_true, not_true_eq_false, iff_false]; omega

theorem WinBalance_holds : WinBalance := by
  intro F OB w ω hfin k hk1 hk2
  set d := w.data ω with hd
  have hda : d.2 = ω.2 := rfl
  set u : Site 1 → ℕ := fun y => (sOdoV 1 w.sites d y).toNat with hu
  have hkW : pt k ∈ w.sites := (WinBalance_mem _ _ _).2 ⟨hk1, hk2⟩
  have hbal := F.balance w.sites d.1 d.2 hfin (pt k)
  change u (pt k) ≤ d.1 (pt k) + arrivals d.2 u w.sites (pt k) ∧
    (pt k ∈ w.sites → d.1 (pt k) + arrivals d.2 u w.sites (pt k) - u (pt k) ≤ 1) at hbal
  -- only the neighbours send particles
  have harr : arrivals d.2 u w.sites (pt k) = arrivals d.2 u (nbrs (pt k)) (pt k) := by
    unfold arrivals
    rw [Finset.sum_subset (Finset.subset_union_left (s₁ := w.sites) (s₂ := nbrs (pt k))),
      Finset.sum_subset (Finset.subset_union_right (s₁ := w.sites) (s₂ := nbrs (pt k)))]
    · intro y _ hy
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ h
      exact hy (Finset.mem_image.2 (by
        obtain ⟨⟨i, b⟩, hp⟩ : ∃ p, d.2 y j = p := ⟨_, rfl⟩
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [hp] at h
        refine ⟨(0, !b), Finset.mem_univ _, ?_⟩
        rw [← h]
        funext i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        cases b <;> simp [nbr]))
    · intro y _ hy
      have h0 : u y = 0 := by
        show (sOdoV 1 w.sites d y).toNat = 0
        rw [F.outside w.sites d y hy]
        rfl
      simp [h0]
  have hsum : arrivals d.2 u (nbrs (pt k)) (pt k)
      = ((Finset.range (u (pt (k - 1)))).filter fun j => (ω.2 (pt (k - 1)) j).2 = true).card
        + ((Finset.range (u (pt (k + 1)))).filter fun j =>
            ¬ (ω.2 (pt (k + 1)) j).2 = true).card := by
    unfold arrivals
    have hne : pt (k - 1) ≠ pt (k + 1) := by
      rw [Ne, WinBalance_pt_inj]; omega
    rw [WinBalance_nbrs, Finset.sum_pair hne, WinBalance_fromLeft, WinBalance_fromRight, hda]
  have hodo : ∀ m : ℤ, w.odo ω m = u (pt m) := fun _ => rfl
  have hocc : w.occ ω k = d.1 (pt k) + arrivals d.2 u (nbrs (pt k)) (pt k) - u (pt k) := by
    have e : (fun y => (odoOn ↑w.sites d y).toNat) = u := by
      funext y
      rw [OB.2.1]
    show etaOn ↑w.sites d (pt k) = _
    unfold etaOn endConf
    rw [e]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range (u (pt (k + 1))))
    (fun j => (ω.2 (pt (k + 1)) j).2 = true)
  rw [Finset.card_range] at hsplit
  rw [harr] at hbal
  have h1 := hbal.1
  have h2 := hbal.2 hkW
  refine ⟨by rw [hocc]; exact h2, ?_⟩
  rw [hodo k, hodo (k - 1), hodo (k + 1), hocc, Nat.cast_sub h1, hsum]
  unfold dirErr
  have hsplitR := congrArg (fun n : ℕ => (n : ℝ)) hsplit
  push_cast at hsplitR ⊢
  linear_combination hsplitR

end ArwPaired
