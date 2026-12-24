/-
The stabilization of any set with a finite odometer is stable and the particles are counted
(paired.tex l.313): `OdoStable`.  Finitely many values of the odometer of an infinite set are those
of a finite subset.
-/
import PairedD1.Density.Statements

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

lemma sOdoV_le_odoOn {V : Set (Site 1)} {W : Finset (Site 1)} (hW : (↑W : Set (Site 1)) ⊆ V)
    (ω : SStacks 1) (x : Site 1) : sOdoV 1 W ω x ≤ odoOn V ω x :=
  le_iSup₂ (f := fun (U : Finset (Site 1)) (_ : (↑U : Set (Site 1)) ⊆ V) => sOdoV 1 U ω x) W hW

/-- A finite value of `odoOn` is attained on a finite subset. -/
lemma odoOn_attained {V : Set (Site 1)} {ω : SStacks 1} {y : Site 1} (h : odoOn V ω y ≠ ⊤) :
    ∃ W : Finset (Site 1), (↑W : Set (Site 1)) ⊆ V ∧ sOdoV 1 W ω y = odoOn V ω y := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 h
  have hn' : odoOn V ω y = (n : ℕ∞) := hn.symm
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have hsub : (↑(∅ : Finset (Site 1)) : Set (Site 1)) ⊆ V := by simp
    refine ⟨∅, hsub, le_antisymm (sOdoV_le_odoOn hsub ω y) ?_⟩
    rw [hn', h0]
    exact bot_le
  by_contra hc
  push Not at hc
  have hle : odoOn V ω y ≤ ((n - 1 : ℕ) : ℕ∞) := by
    refine iSup₂_le fun W hW => ?_
    have hlt := lt_of_le_of_ne (sOdoV_le_odoOn hW ω y) (hc W hW)
    rw [hn'] at hlt
    revert hlt
    generalize sOdoV 1 W ω y = s
    intro hlt
    induction s using ENat.recTopCoe with
    | top => exact absurd hlt not_top_lt
    | coe m =>
      have : m < n := by exact_mod_cast hlt
      exact_mod_cast (by omega : m ≤ n - 1)
  rw [hn'] at hle
  have : n ≤ n - 1 := by exact_mod_cast hle
  omega

/-- Finitely many values of `odoOn` are those of one finite subset. -/
lemma odoOn_window (hF : ArwSOdo.SOdoFacts 1) {V : Set (Site 1)} {ω : SStacks 1}
    (hfin : ∀ x, odoOn V ω x ≠ ⊤) (F W0 : Finset (Site 1)) (h0 : (↑W0 : Set (Site 1)) ⊆ V) :
    ∃ W : Finset (Site 1), (↑W : Set (Site 1)) ⊆ V ∧ W0 ⊆ W ∧
      ∀ y ∈ F, sOdoV 1 W ω y = odoOn V ω y := by
  choose A hA hAy using fun y => odoOn_attained (hfin y)
  have hsub : (↑(W0 ∪ F.biUnion A) : Set (Site 1)) ⊆ V := by
    intro v hv
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion] at hv
    rcases hv with hv | ⟨y, _, hv⟩
    · exact h0 hv
    · exact hA y hv
  refine ⟨W0 ∪ F.biUnion A, hsub, Finset.subset_union_left, fun y hy =>
    le_antisymm (sOdoV_le_odoOn hsub ω y) ?_⟩
  rw [← hAy y]
  exact hF.mono_set _ _ _
    ((Finset.subset_biUnion_of_mem A hy).trans Finset.subset_union_right) y

lemma mem_nbrs_of_nbr_eq {x y : Site 1} {e : Fin 1 × Bool} (h : nbr y e = x) : y ∈ nbrs x := by
  refine Finset.mem_image.2 ⟨(e.1, !e.2), Finset.mem_univ _, ?_⟩
  rw [← h]
  funext i
  obtain rfl : i = e.1 := Subsingleton.elim _ _
  unfold nbr
  cases e.2 <;> simp

/-- Only the neighbours of `x` send particles to `x`. -/
lemma arrivals_window (a : Site 1 → ℕ → Fin 1 × Bool) (u : Site 1 → ℕ) (W : Finset (Site 1))
    (x : Site 1) (hu : ∀ y, y ∉ W → u y = 0) : arrivals a u W x = arrivals a u (nbrs x) x := by
  have h1 : arrivals a u W x = arrivals a u (W ∪ nbrs x) x := by
    refine Finset.sum_subset Finset.subset_union_left fun y _ hy => ?_
    rw [hu y hy]
    simp
  have h2 : arrivals a u (nbrs x) x = arrivals a u (W ∪ nbrs x) x := by
    refine Finset.sum_subset Finset.subset_union_right fun y _ hy => ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun k _ hk => hy (mem_nbrs_of_nbr_eq hk)
  rw [h1, h2]

theorem OdoStable_holds (hF : ArwSOdo.SOdoFacts 1) : OdoStable := by
  intro V ω hfin
  have key : ∀ x, (x ∈ V → etaOn V ω x ≤ 1) ∧
      etaOn V ω x + (odoOn V ω x).toNat
        = ω.1 x + arrivals ω.2 (fun y => (odoOn V ω y).toNat) (nbrs x) x := by
    intro x
    obtain ⟨W0, hW0, hx0⟩ : ∃ W0 : Finset (Site 1), (↑W0 : Set (Site 1)) ⊆ V ∧
        (x ∈ V → x ∈ W0) := by
      by_cases hx : x ∈ V
      · exact ⟨{x}, by simpa using hx, fun _ => Finset.mem_singleton_self x⟩
      · exact ⟨∅, by simp, fun h => absurd h hx⟩
    obtain ⟨W, hW, h0W, hval⟩ := odoOn_window hF hfin (insert x (nbrs x)) W0 hW0
    have hWfin : ∀ y, sOdoV 1 W (ω.1, ω.2) y ≠ ⊤ := fun y =>
      ne_top_of_le_ne_top (hfin y) (sOdoV_le_odoOn hW ω y)
    have bal := hF.balance W ω.1 ω.2 hWfin x
    dsimp only at bal
    have hux : (sOdoV 1 W (ω.1, ω.2) x).toNat = (odoOn V ω x).toNat :=
      congrArg ENat.toNat (hval x (Finset.mem_insert_self _ _))
    have harr : arrivals ω.2 (fun y => (sOdoV 1 W (ω.1, ω.2) y).toNat) W x
        = arrivals ω.2 (fun y => (odoOn V ω y).toNat) (nbrs x) x := by
      rw [arrivals_window _ _ W x (fun y hy => by rw [hF.outside W _ y hy]; rfl)]
      refine Finset.sum_congr rfl fun y hy => ?_
      have : (sOdoV 1 W (ω.1, ω.2) y).toNat = (odoOn V ω y).toNat :=
        congrArg ENat.toNat (hval y (Finset.mem_insert_of_mem hy))
      simp only [this]
    rw [hux, harr] at bal
    obtain ⟨b1, b2⟩ := bal
    unfold etaOn endConf
    refine ⟨fun hx => ?_, ?_⟩
    · exact b2 (h0W (hx0 hx))
    · dsimp only at b1 ⊢
      omega
  exact ⟨fun x hx => (key x).1 hx, fun x => (key x).2⟩

end ArwPaired
