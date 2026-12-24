/-
The least action principle for the sandpile on the graphs `G_d`, with chips of either sign:
legal toppling counts are nonnegative and lie below every nonnegative stable test function, a
finished sandpile exists below a finitely supported one, it is unique, and it is monotone in the
initial chips.
-/
import PeriodicBall.Root

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

variable {d : ℕ}

/-- Every edge joins a vertex to one in the same cell or in a neighbouring cell. -/
private lemma edge_near {Γ : DetectorGraphs d} {v w : Vertex d} (h : Edge Γ v w) :
    w.1 = v.1 ∨ ∃ s : Dir d, w.1 = v.1 + step s := by
  cases h with
  | hub => exact Or.inl rfl
  | detectorTransmitter => exact Or.inl rfl
  | detectors => exact Or.inl rfl
  | transmitters => exact Or.inl rfl
  | toDetector x i => exact Or.inr ⟨i, rfl⟩
  | across x i a j s => exact Or.inr ⟨s, rfl⟩

/-- The displacement of a cell to itself or to one of its neighbours. -/
private def disp : Option (Dir d × Bool) → Cell d
  | none => 0
  | some (s, b) => if b then -step s else step s

/-- The graph is locally finite: every set of neighbours is finite. -/
private lemma neighborSet_finite (Γ : DetectorGraphs d) (v : Vertex d) :
    ((graph Γ).neighborSet v).Finite := by
  refine (Set.finite_range
    (fun p : Option (Dir d × Bool) × Kind d => ((v.1 + disp p.1, p.2) : Vertex d))).subset ?_
  intro w hw
  have hw' : (graph Γ).Adj v w := hw
  simp only [graph, SimpleGraph.fromRel_adj] at hw'
  have key : w.1 = v.1 ∨ ∃ s : Dir d, w.1 = v.1 + step s ∨ w.1 = v.1 - step s := by
    rcases hw'.2 with h | h
    · rcases edge_near h with h1 | ⟨s, hs⟩
      · exact Or.inl h1
      · exact Or.inr ⟨s, Or.inl hs⟩
    · rcases edge_near h with h1 | ⟨s, hs⟩
      · exact Or.inl h1.symm
      · exact Or.inr ⟨s, Or.inr (eq_sub_of_add_eq hs.symm)⟩
  rcases key with h1 | ⟨s, h1 | h1⟩
  · exact ⟨(none, w.2), Prod.ext (by simp [disp, h1]) rfl⟩
  · exact ⟨(some (s, false), w.2), Prod.ext (by simp [disp, h1]) rfl⟩
  · exact ⟨(some (s, true), w.2), Prod.ext (by simp [disp, h1, sub_eq_add_neg]) rfl⟩

/-- Counts of a legal sequence of topplings are nonnegative. -/
private lemma legal_nonneg {Γ : DetectorGraphs d} {σ u : Vertex d → ℤ} (h : Legal Γ σ u)
    (v : Vertex d) : 0 ≤ u v := by
  induction h with
  | zero => simp
  | @topple u₀ _ x _ ih =>
    rw [Pi.add_apply, Pi.single_apply]
    split_ifs <;> omega

/-- If `u ≤ w` everywhere and `u = w` at `v`, then `v` carries at most as many chips under `u`
as under `w`. -/
private lemma chips_le {Γ : DetectorGraphs d} {σ u w : Vertex d → ℤ} (hle : ∀ x, u x ≤ w x)
    {v : Vertex d} (hv : u v = w v) : chips Γ σ u v ≤ chips Γ σ w v := by
  have hs := neighborSet_finite Γ v
  unfold chips
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs, hv]
  have := Finset.sum_le_sum (s := hs.toFinset) fun x _ => hle x
  linarith

/-- The least action principle: a legal sequence of topplings stays below every nonnegative
stable test function. -/
private lemma legal_le {Γ : DetectorGraphs d} {σ u w : Vertex d → ℤ} (h : Legal Γ σ u)
    (hw0 : ∀ v, 0 ≤ w v) (hw : Stable Γ σ w) : ∀ v, u v ≤ w v := by
  induction h with
  | zero => exact hw0
  | @topple u₀ _ x hx ih =>
    intro v
    rw [Pi.add_apply, Pi.single_apply]
    split_ifs with hvx
    · rw [hvx]
      rcases (ih x).lt_or_eq with hlt | heq
      · omega
      · exact absurd (hx.trans (chips_le ih heq)) (not_le.2 (hw x))
    · have := ih v
      omega

/-- Below a finitely supported nonnegative stable test function there is a finished sandpile:
a legal sequence with the largest total count is stable. -/
private lemma exists_pile {Γ : DetectorGraphs d} {σ w : Vertex d → ℤ}
    (hfin : (Function.support w).Finite) (hw0 : ∀ v, 0 ≤ w v) (hw : Stable Γ σ w) :
    ∃ u, Pile Γ σ u ∧ ∀ v, u v ≤ w v := by
  set S := hfin.toFinset with hS
  obtain ⟨m, ⟨u, hu, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ u, Legal Γ σ u ∧ z = ∑ v ∈ S, u v)
    ⟨∑ v ∈ S, w v, fun z ⟨u, hu, hz⟩ => by
      rw [hz]
      exact Finset.sum_le_sum fun v _ => legal_le hu hw0 hw v⟩
    ⟨0, 0, Legal.zero, by simp⟩
  refine ⟨u, ⟨hu, fun x => ?_⟩, legal_le hu hw0 hw⟩
  by_contra hx
  have hu' := hu.topple x (not_lt.1 hx)
  have h1 := legal_le hu' hw0 hw x
  have h2 := legal_nonneg hu x
  simp only [Pi.add_apply, Pi.single_eq_same] at h1
  have hxS : x ∈ S := by
    rw [hS, Set.Finite.mem_toFinset, Function.mem_support]
    omega
  have hlt : ∑ v ∈ S, u v < ∑ v ∈ S, (u + Pi.single x (1 : ℤ) : Vertex d → ℤ) v := by
    refine Finset.sum_lt_sum (fun v _ => ?_) ⟨x, hxS, ?_⟩
    · rw [Pi.add_apply, Pi.single_apply]
      split_ifs <;> omega
    · simp
  exact absurd (hmax _ ⟨_, hu', rfl⟩) (not_le.2 hlt)

/-- Row 11: least action for chips of either sign, with a test function of any support;
existence below a finitely supported test function, uniqueness, and monotonicity in the chips. -/
theorem row11_holds : Row11 := by
  intro d _ Γ
  refine ⟨fun σ u h v => legal_nonneg h v, fun σ u w h hw0 hw => legal_le h hw0 hw,
    fun σ w hfin hw0 hw => exists_pile hfin hw0 hw, fun σ u u' hu hu' => ?_,
    fun σ σ' u u' hσ hu hu' => ?_⟩
  · funext v
    exact le_antisymm (legal_le hu.legal (legal_nonneg hu'.legal) hu'.stable v)
      (legal_le hu'.legal (legal_nonneg hu.legal) hu.stable v)
  · refine legal_le hu.legal (legal_nonneg hu'.legal) fun v => ?_
    have := hu'.stable v
    unfold chips at this ⊢
    linarith [hσ v]

end LaplacianGrowth.PeriodicBall
