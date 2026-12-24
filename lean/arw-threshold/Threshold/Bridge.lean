/-
The range of the walk on `ℤ^d` is the limit of the numbers of sites visited in the boxes.
-/
import Threshold.Pieces

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

variable {d : ℕ}

private lemma bridge_box_mono {n m : ℕ} (h : n ≤ m) : box d n ⊆ box d m := by
  intro x hx
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro i
  have := hx i
  omega

private lemma bridge_subset_box (K : Finset (Site d)) : ∃ n, K ⊆ box d n := by
  refine ⟨K.sup fun x => Finset.univ.sup fun i => (x i).natAbs, fun x hx => ?_⟩
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have h1 : (x i).natAbs ≤ Finset.univ.sup fun j => (x j).natAbs :=
    Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i)
  have h2 : (Finset.univ.sup fun j => (x j).natAbs)
      ≤ K.sup fun y => Finset.univ.sup fun j => (y j).natAbs :=
    Finset.le_sup (f := fun y : Site d => Finset.univ.sup fun j => (y j).natAbs) hx
  omega

/-- Toppling in `K` only is legal toppling through sites of `K`. -/
private lemma bridge_legalFor (K : Finset (Site d)) (ω : Env d) (l : List (Site d)) :
    LegalFor (thr K ∅) ω l ↔ Legal ω l ∧ ∀ y ∈ l, y ∈ K := by
  have key : ∀ (y : Site d) (a : ℕ), thr K ∅ y ≤ (a : ℕ∞) ↔ y ∈ K ∧ 0 < a := by
    intro y a
    by_cases hy : y ∈ K
    · have e : thr K ∅ y = 1 := by simp [thr, hy]
      rw [e, Nat.one_le_cast]
      exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
    · simp [thr, hy]
  constructor
  · intro h
    refine ⟨fun k hk => ((key _ _).1 (h k hk)).2, fun y hy => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    exact ((key _ _).1 (h k hk)).1
  · rintro ⟨h, hm⟩ k hk
    exact (key _ _).2 ⟨hm _ (List.getElem_mem hk), h k hk⟩

private lemma bridge_mem_visK (K : Finset (Site d)) (ω : Env d) (x : Site d) :
    x ∈ visK K ω ↔ x ∈ K ∧ ∃ l, LegalFor (thr K ∅) ω l ∧ 0 < actives ((runList ω l).1 x) := by
  classical
  simp [visK]

private lemma bridge_visK_mono {K K' : Finset (Site d)} (h : K ⊆ K') (ω : Env d) :
    visK K ω ⊆ visK K' ω := by
  intro x hx
  obtain ⟨hxK, l, hl, hpos⟩ := (bridge_mem_visK K ω x).1 hx
  obtain ⟨hleg, hmem⟩ := (bridge_legalFor K ω l).1 hl
  exact (bridge_mem_visK K' ω x).2
    ⟨h hxK, l, (bridge_legalFor K' ω l).2 ⟨hleg, fun y hy => h (hmem y hy)⟩, hpos⟩

private lemma bridge_mem_visited (ω : Env d) (x : Site d) :
    x ∈ Visited ω ↔ ∃ n, x ∈ visK (box d n) ω := by
  constructor
  · rintro ⟨l, hl, hpos⟩
    obtain ⟨n, hn⟩ := bridge_subset_box (insert x l.toFinset)
    refine ⟨n, (bridge_mem_visK _ ω x).2 ⟨hn (Finset.mem_insert_self _ _), l, ?_, hpos⟩⟩
    exact (bridge_legalFor _ ω l).2
      ⟨hl, fun y hy => hn (Finset.mem_insert_of_mem (List.mem_toFinset.2 hy))⟩
  · rintro ⟨n, hn⟩
    obtain ⟨-, l, hl, hpos⟩ := (bridge_mem_visK _ ω x).1 hn
    exact ⟨l, ((bridge_legalFor _ ω l).1 hl).1, hpos⟩

theorem BridgePiece_holds : BridgePiece := by
  intro d ω
  have hmono : Monotone (fun n => visK (box d n) ω) :=
    fun n m h => bridge_visK_mono (bridge_box_mono h) ω
  refine ⟨hmono, le_antisymm ?_ (iSup_le fun n => ?_)⟩
  · -- every finite set of visited sites is visited in one box
    have hfin : ∀ t : Finset (Site d), (∀ x ∈ t, x ∈ Visited ω) →
        ∃ n, t ⊆ visK (box d n) ω := by
      intro t ht
      choose! f hf using fun x hx => (bridge_mem_visited ω x).1 (ht x hx)
      exact ⟨t.sup f, fun x hx => hmono (Finset.le_sup hx) (hf x hx)⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
    rw [← hm] at hlt
    obtain ⟨t, ht, hcard⟩ := Set.exists_subset_encard_eq (s := Visited ω)
      (k := (m : ℕ∞) + 1) (Order.add_one_le_of_lt hlt)
    have htf : t.Finite := Set.finite_of_encard_eq_coe (k := m + 1) (by simpa using hcard)
    obtain ⟨n, hn⟩ := hfin htf.toFinset fun x hx => ht (htf.mem_toFinset.1 hx)
    have hle : t.encard ≤ (m : ℕ∞) := by
      rw [htf.encard_eq_coe_toFinset_card, hm]
      exact le_iSup_of_le n (by exact_mod_cast Finset.card_le_card hn)
    rw [hcard] at hle
    have : m + 1 ≤ m := by exact_mod_cast hle
    omega
  · rw [← Set.encard_coe_eq_coe_finsetCard]
    exact Set.encard_le_encard fun x hx => (bridge_mem_visited ω x).2 ⟨n, hx⟩

end ArwThreshold
