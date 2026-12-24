/-
A finite part of a set, with the particles which jump in from outside added at the start,
stabilizes as inside the large set (paired.tex l.339): `OdoRestrict`.
-/
import PairedD1.Density.Statements
import PairedD1.Density.OdoStable

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

lemma update_congr_at {f f' : Site 1 → ℕ} {p z : Site 1} (g : ℕ → ℕ) (h : f z = f' z) :
    Function.update f p (g (f p)) z = Function.update f' p (g (f' p)) z := by
  by_cases hz : z = p
  · subst hz
    simp [h]
  · simp [Function.update_of_ne hz, h]

private lemma sTopple_congr (a : Site 1 → ℕ → Fin 1 × Bool) {V : Finset (Site 1)}
    {s s' : (Site 1 → ℕ) × (Site 1 → ℕ)} (h1 : ∀ z ∈ V, s.1 z = s'.1 z) (h2 : s.2 = s'.2)
    (x : Site 1) :
    (∀ z ∈ V, (sTopple 1 a s x).1 z = (sTopple 1 a s' x).1 z) ∧
      (sTopple 1 a s x).2 = (sTopple 1 a s' x).2 := by
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [sTopple, h2]
    exact update_congr_at (· + 1) (update_congr_at (· + 1) (update_congr_at (· - 2) (h1 z hz)))
  · simp only [sTopple, h2]

lemma sRun_congr_on (a : Site 1 → ℕ → Fin 1 × Bool) {V : Finset (Site 1)}
    {h h' : Site 1 → ℕ} (H : ∀ z ∈ V, h z = h' z) (l : List (Site 1)) :
    (∀ z ∈ V, (sRun 1 (h, a) l).1 z = (sRun 1 (h', a) l).1 z) ∧
      (sRun 1 (h, a) l).2 = (sRun 1 (h', a) l).2 := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨H, rfl⟩
  | append_singleton l x ih =>
    have e : ∀ g : Site 1 → ℕ, sRun 1 (g, a) (l ++ [x]) = sTopple 1 a (sRun 1 (g, a) l) x :=
      fun g => by simp [sRun, List.foldl_append]
    rw [e, e]
    exact sTopple_congr a ih.1 ih.2 x

/-- The odometer of a finite set reads the particles of that set only. -/
lemma sOdoV_congr_on (a : Site 1 → ℕ → Fin 1 × Bool) {V : Finset (Site 1)} {h h' : Site 1 → ℕ}
    (H : ∀ z ∈ V, h z = h' z) (x : Site 1) : sOdoV 1 V (h, a) x = sOdoV 1 V (h', a) x := by
  have key : ∀ g g' : Site 1 → ℕ, (∀ z ∈ V, g z = g' z) → ∀ l, SLegal 1 V (g, a) l →
      SLegal 1 V (g', a) l := by
    intro g g' hg l hl k hk
    obtain ⟨h1, h2⟩ := hl k hk
    refine ⟨h1, ?_⟩
    rw [← (sRun_congr_on a hg (l.take k)).1 _ h1]
    exact h2
  unfold sOdoV
  apply le_antisymm
  · exact iSup₂_le fun l hl => le_iSup₂
      (f := fun (l : List (Site 1)) (_ : SLegal 1 V (h', a) l) => 2 * (l.count x : ℕ∞))
      l (key h h' H l hl)
  · exact iSup₂_le fun l hl => le_iSup₂
      (f := fun (l : List (Site 1)) (_ : SLegal 1 V (h, a) l) => 2 * (l.count x : ℕ∞))
      l (key h' h (fun z hz => (H z hz).symm) l hl)

private lemma arrivals_outside (a : Site 1 → ℕ → Fin 1 × Bool) (u : Site 1 → ℕ)
    (A W : Finset (Site 1)) (z : Site 1) (hu : ∀ y, y ∉ A → u y = 0) :
    arrivals a u (A \ W) z = arrivals a u ((nbrs z).filter fun y => y ∉ W) z := by
  have h := arrivals_window a (fun y => if y ∈ W then 0 else u y) A z
    (fun y hy => by simp [hu y hy])
  have e : ∀ F : Finset (Site 1), arrivals a (fun y => if y ∈ W then 0 else u y) F z
      = arrivals a u (F.filter fun y => y ∉ W) z := by
    intro F
    unfold arrivals
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ W <;> simp [hy]
  rw [e, e] at h
  rw [Finset.sdiff_eq_filter]
  exact h

theorem OdoRestrict_holds (hF : ArwSOdo.SOdoFacts 1) : OdoRestrict := by
  intro V W ω hWV hfin h' x hx
  obtain ⟨A, hA, hWA, hval⟩ := odoOn_window hF hfin (W ∪ W.biUnion nbrs) W hWV
  have hAfin : ∀ y, sOdoV 1 A (ω.1, ω.2) y ≠ ⊤ := fun y =>
    ne_top_of_le_ne_top (hfin y) (sOdoV_le_odoOn hA ω y)
  have hres := hF.restrict W A ω.1 ω.2 hWA hAfin
  have hin : ∀ z ∈ W, ω.1 z + arrivals ω.2 (fun y => (sOdoV 1 A (ω.1, ω.2) y).toNat) (A \ W) z
      = h' z := by
    intro z hz
    show _ = ω.1 z + arrivals ω.2 (fun y => (odoOn V ω y).toNat)
      ((nbrs z).filter fun y => y ∉ W) z
    congr 1
    rw [arrivals_outside _ _ A W z (fun y hy => by rw [hF.outside A _ y hy]; rfl)]
    refine Finset.sum_congr rfl fun y hy => ?_
    have : (sOdoV 1 A (ω.1, ω.2) y).toNat = (odoOn V ω y).toNat :=
      congrArg ENat.toNat (hval y (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨z, hz, (Finset.mem_filter.1 hy).1⟩)))
    simp only [this]
  have hW_val : ∀ y ∈ W, sOdoV 1 W (h', ω.2) y = odoOn V ω y := by
    intro y hy
    rw [sOdoV_congr_on ω.2 (fun z hz => (hin z hz).symm) y, ← hres y hy]
    exact hval y (Finset.mem_union_left _ hy)
  refine ⟨hW_val x hx, ?_⟩
  have hcoe : ∀ y, odoOn ↑W (h', ω.2) y = sOdoV 1 W (h', ω.2) y := fun y =>
    le_antisymm (iSup₂_le fun U hU => hF.mono_set U W _ (Finset.coe_subset.1 hU) y)
      (sOdoV_le_odoOn subset_rfl _ y)
  have hux : (odoOn ↑W (h', ω.2) x).toNat = (odoOn V ω x).toNat := by
    rw [hcoe, hW_val x hx]
  have harr : arrivals ω.2 (fun y => (odoOn ↑W (h', ω.2) y).toNat) (nbrs x) x
      = arrivals ω.2 (fun y => (odoOn V ω y).toNat) ((nbrs x).filter fun y => y ∈ W) x := by
    unfold arrivals
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ W
    · have : (odoOn ↑W (h', ω.2) y).toNat = (odoOn V ω y).toNat := by
        rw [hcoe, hW_val y hy]
      simp only [ite_eq_left hy, this]
    · have : (odoOn ↑W (h', ω.2) y).toNat = 0 := by
        rw [hcoe, hF.outside W _ y hy]
        rfl
      simp [ite_eq_right hy, this]
  have hsum : arrivals ω.2 (fun y => (odoOn V ω y).toNat) ((nbrs x).filter fun y => y ∈ W) x
        + arrivals ω.2 (fun y => (odoOn V ω y).toNat) ((nbrs x).filter fun y => y ∉ W) x
      = arrivals ω.2 (fun y => (odoOn V ω y).toNat) (nbrs x) x :=
    Finset.sum_filter_add_sum_filter_not (nbrs x) (fun y => y ∈ W) _
  have hh : h' x = ω.1 x + arrivals ω.2 (fun y => (odoOn V ω y).toNat)
      ((nbrs x).filter fun y => y ∉ W) x := rfl
  unfold etaOn endConf
  dsimp only
  rw [hux, harr, hh]
  omega

end ArwPaired
