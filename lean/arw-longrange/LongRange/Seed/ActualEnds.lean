/-
The total number of jumps and the number of visited sites, read off the exploration.
-/
import LongRange.Seed.ActualDom
import LongRange.Model.GapCountPiece

set_option autoImplicit false

open ArwMonotonicity ArwDensity
open ArwLongrange.GapCountFacts (arrivals_snoc move_other)

namespace ArwLongrange.StageB.Actual

variable {d : ℕ}

/-- The sites of the processed and of the waiting vertices. -/
def sites (S : State d) : Finset (Site d) :=
  (S.1.1.map Visit.pos ++ S.1.2.map Prod.snd).toFinset

lemma mem_sites (S : State d) (x : Site d) : x ∈ sites S ↔ 0 < vis S x + wait S x := by
  rw [sites, List.mem_toFinset, List.mem_append, Nat.add_pos_iff_pos_or_pos, vis, wait,
    List.countP_pos_iff, List.countP_pos_iff]
  simp only [List.mem_map, decide_eq_true_eq]

lemma arrivals_mono (s : MStacks (Site d)) (l l' : List (Site d))
    (h : ∀ y, l.count y ≤ l'.count y) (x : Site d) : arrivals s l x ≤ arrivals s l' x := by
  refine (Finset.sum_le_sum fun y _ => Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.range_mono (h y)))).trans
    (Finset.sum_le_sum_of_subset fun y hy => ?_)
  rw [List.mem_toFinset, ← List.count_pos_iff] at hy ⊢
  exact hy.trans_le (h y)

lemma jumpCount_mono (a : Site d → Bool) (ins : Site d → ℕ → Step d) (l l' : List (Site d))
    (h : ∀ y, l.count y ≤ l'.count y) : jumpCount ins l ≤ jumpCount ins l' := by
  rw [jumpCount_eq_sum a ins l _ Finset.subset_union_left,
    jumpCount_eq_sum a ins l' (l.toFinset ∪ l'.toFinset) Finset.subset_union_right]
  exact Finset.sum_le_sum fun y _ => Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.range_mono (h y)))

/-- A site other than the origin which has received nothing holds no active particle. -/
lemma quiet (a : Site d → Bool) (s : MStacks (Site d)) (x : Site d) (hx : x ≠ 0)
    (l : List (Site d)) (hl : TLegal (fun _ => 1) s (seedInit a) l) (h : arrivals s l x = 0) :
    (mrun s (seedInit a) l).1 x = seedInit a x ∧ actives (seedInit a x) = 0 := by
  have h0 : actives (seedInit a x) = 0 := by
    unfold seedInit
    rw [ite_eq_right hx]
    split <;> rfl
  refine ⟨?_, h0⟩
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton p z ih =>
    obtain ⟨-, hsnoc, hleg, -⟩ := RunPiece_holds (Site d) s (seedInit a)
    obtain ⟨hp, hz⟩ := (hleg (fun _ => 1) p z).1 hl
    rw [arrivals_snoc] at h
    have ih' := ih hp (by omega)
    have hzx : z ≠ x := by
      intro e
      rw [e, ih', h0] at hz
      have : (1 : ℕ) ≤ 0 := by exact_mod_cast hz
      omega
    have hj : s z (p.count z) ≠ some (some x) := fun e => by
      rw [ite_eq_left e] at h; omega
    rw [hsnoc, move_other hzx _ hj, ih']

/-- A site which has received a particle has held an active one. -/
lemma woken (a : Site d → Bool) (s : MStacks (Site d)) (x : Site d) (l : List (Site d))
    (hl : TLegal (fun _ => 1) s (seedInit a) l) (h : arrivals s l x ≠ 0) :
    x ∈ visitedSites (fun _ => 1) s (seedInit a) := by
  induction l using List.reverseRecOn with
  | nil => simp [arrivals] at h
  | append_singleton p z ih =>
    obtain ⟨-, hsnoc, hleg, -⟩ := RunPiece_holds (Site d) s (seedInit a)
    obtain ⟨hp, -⟩ := (hleg (fun _ => 1) p z).1 hl
    by_cases hpx : arrivals s p x = 0
    swap
    · exact ih hp hpx
    rw [arrivals_snoc, hpx] at h
    have hj : s z (p.count z) = some (some x) := by
      by_contra e
      rw [ite_eq_right e] at h
      exact h rfl
    refine ⟨p ++ [z], hl, ?_⟩
    have e : (mrun s (seedInit a) (p ++ [z])).1 x
        = arrive (leave (mrun s (seedInit a) p).1 z x) := by
      rw [hsnoc, hj]
      exact Function.update_self ..
    rw [e]
    cases leave (mrun s (seedInit a) p).1 z x <;> simp [arrive, actives]

/-- **J and R from the exploration.** -/
lemma ends (a : Site d → Bool) (ins : Site d → ℕ → Step d)
    (hf : ∀ x, {j | ins x j ≠ none}.Infinite) (n n' : ℕ) :
    ((n : ℕ∞) ≤ J (a, ins) ∧ (n' : ℕ∞) ≤ R (a, ins)) ↔
      (∃ m, n + 1 ≤ size (prun a ins m)) ∧ ∃ m, n' ≤ (sites (prun a ins m)).card := by
  obtain ⟨L, hL, mono⟩ := chain a ins hf
  obtain ⟨-, hlegal, -, hrange⟩ := BridgePiece_holds d (seedInit a) ins
  refine and_congr ?_ ?_
  · change (n : ℕ∞) ≤ ⨆ (l : List (Site d)) (_ : Legal (seedInit a) ins l),
      (jumpCount ins l : ℕ∞) ↔ _
    constructor
    · intro h
      by_contra hc
      push Not at hc
      have h0 := hc 0
      have hsize : 1 ≤ size (prun a ins 0) := le_rfl
      have : (⨆ (l : List (Site d)) (_ : Legal (seedInit a) ins l), (jumpCount ins l : ℕ∞))
          ≤ ((n - 1 : ℕ) : ℕ∞) := by
        refine iSup₂_le fun l hl => ?_
        obtain ⟨m, hm⟩ := dom a ins hf L hL mono l ((hlegal l).1 hl)
        have h1 := jumpCount_mono a ins l (L m) hm
        have h2 := (hL m).jc
        have h3 := hc m
        exact_mod_cast (show jumpCount ins l ≤ n - 1 by omega)
      have : n ≤ n - 1 := by exact_mod_cast h.trans this
      omega
    · rintro ⟨m, hm⟩
      have h2 := (hL m).jc
      refine le_iSup₂_of_le (L m) ((hlegal _).2 (hL m).leg) ?_
      exact_mod_cast (show n ≤ jumpCount ins (L m) by omega)
  · have mem : ∀ m x, x ∈ sites (prun a ins m) ↔
        0 < arrivals (ofSteps ins) (L m) x + (if x = 0 then 1 else 0) := fun m x => by
      rw [mem_sites, (hL m).arr]
    have smono : ∀ m m', m ≤ m' → sites (prun a ins m) ⊆ sites (prun a ins m') := by
      intro m m' h x hx
      rw [mem] at hx ⊢
      have := arrivals_mono (ofSteps ins) _ _ (mono m m' h) x
      omega
    have hU : visitedSites (fun _ => 1) (ofSteps ins) (seedInit a)
        = ⋃ m, (sites (prun a ins m) : Set (Site d)) := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_coe]
      constructor
      · rintro ⟨l, hl, hx⟩
        obtain ⟨m, hm⟩ := dom a ins hf L hL mono l hl
        refine ⟨m, (mem m x).2 ?_⟩
        by_cases h0 : x = 0
        · simp [h0]
        have : arrivals (ofSteps ins) l x ≠ 0 := by
          intro h
          obtain ⟨e, e0⟩ := quiet a _ x h0 l hl h
          rw [e, e0] at hx
          omega
        have := arrivals_mono (ofSteps ins) _ _ hm x
        omega
      · rintro ⟨m, hx⟩
        rw [mem] at hx
        by_cases h0 : x = 0
        · refine ⟨[], fun k hk => by simp at hk, ?_⟩
          change 0 < actives (seedInit a x)
          simp [seedInit, h0, actives]
        rw [ite_eq_right h0] at hx
        exact woken a _ x (L m) (hL m).leg (by omega)
    change (n' : ℕ∞) ≤ range (seedInit a) ins ↔ _
    rw [hrange, hU]
    constructor
    · intro h
      obtain ⟨t, ht, htc⟩ := Set.exists_subset_encard_eq h
      have tfin : t.Finite := Set.finite_of_encard_eq_coe htc
      have : ∀ s : Finset (Site d), (s : Set (Site d)) ⊆ (⋃ m, (sites (prun a ins m) : Set _)) →
          ∃ m, s ⊆ sites (prun a ins m) := by
        intro s
        induction s using Finset.induction with
        | empty => exact fun _ => ⟨0, Finset.empty_subset _⟩
        | insert x s _ ih =>
          intro hs
          rw [Finset.coe_insert, Set.insert_subset_iff] at hs
          obtain ⟨m1, h1⟩ := Set.mem_iUnion.1 hs.1
          obtain ⟨m2, h2⟩ := ih hs.2
          exact ⟨max m1 m2, Finset.insert_subset (smono _ _ (le_max_left _ _) h1)
            (h2.trans (smono _ _ (le_max_right _ _)))⟩
      obtain ⟨m, hm⟩ := this tfin.toFinset (by simpa using ht)
      refine ⟨m, le_trans (le_of_eq ?_) (Finset.card_le_card hm)⟩
      rw [tfin.encard_eq_coe_toFinset_card] at htc
      exact_mod_cast htc.symm
    · rintro ⟨m, hm⟩
      refine le_trans ?_ (Set.encard_le_encard
        (Set.subset_iUnion (fun m => (sites (prun a ins m) : Set (Site d))) m))
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hm

end ArwLongrange.StageB.Actual
