/-
The end of the coarse comparison uses a finite legal list which leaves every site stable. It exists
when the range is finite, and then every site has made exactly the jumps which its number of
arrivals prescribes. A set of jumps which are all made by the list delivers no more than the list.

Text: line 167.
-/
import LongRange.StageBBox
import LongRange.Model.BoxPiece
import LongRange.Model.ComparisonPiece
import LongRange.Model.LeastActionPiece
import LongRange.Model.RunPiece
import LongRange.Model.BridgePiece
import LongRange.Model.GapCountPiece

open ArwMonotonicity ArwDensity

namespace ArwLongrange.StageB.BoxLegal

variable {d : ℕ}

/-- The destination of jump `p.2` of the site `p.1`. -/
noncomputable def dest (ins : Site d → ℕ → Step d) (p : Site d × ℕ) : Site d :=
  p.1 + gapDir (ins p.1) p.2

/-- The jumps of `U` are all made by the list `l`. -/
def Real (ins : Site d → ℕ → Step d) (l : List (Site d)) (U : Finset (Site d × ℕ)) : Prop :=
  ∀ p ∈ U, p.2 < departures (ofSteps ins) p.1 (l.count p.1)

/-- A legal list from the single seed which leaves every site without an active particle. -/
def Stable (a : Site d → Bool) (ins : Site d → ℕ → Step d) (l : List (Site d)) : Prop :=
  TLegal (fun _ => 1) (ofSteps ins) (seedInit a) l ∧
    ∀ x, actives ((mrun (ofSteps ins) (seedInit a) l).1 x) = 0

lemma seedInit_eq (a : Site d → Bool) :
    seedInit a = initConf (⇑(Finsupp.single (0 : Site d) 1)) (Function.update a 0 false) := by
  funext x
  by_cases hx : x = 0
  · subst hx
    simp [seedInit, initConf]
  · simp [seedInit, initConf, hx]

lemma gapBit_ofSteps (ins : Site d → ℕ → Step d) (x : Site d) :
    gapBit (ofSteps ins x) = gapBit (ins x) := by
  funext j
  simp [gapBit, ofSteps]

lemma departures_ofSteps (ins : Site d → ℕ → Step d) (x : Site d) (n : ℕ) :
    departures (ofSteps ins) x n = Nat.count (fun j => ins x j ≠ none) n := by
  rw [Nat.count_eq_card_filter_range]
  simp [departures, ofSteps]

lemma exists_stable (a : Site d → Bool) (ins : Site d → ℕ → Step d)
    (hleave : ∀ W : Finset (Site d), ∀ x ∈ W, {j : ℕ | ∃ y, ins x j = some y ∧ x + y ∉ W}.Infinite)
    (hR : range (seedInit a) ins ≠ ⊤) : ∃ l, Stable a ins l := by
  obtain ⟨-, -, -, hrange⟩ := BridgePiece_holds d (seedInit a) ins
  rw [hrange, Ne, Set.encard_eq_top_iff, Set.not_infinite] at hR
  set W : Finset (Site d) := hR.toFinset with hW
  set s := ofSteps ins with hs
  have hinf : ∀ x ∈ W, {j : ℕ | s x j ≠ none ∧ ∀ y ∈ W, s x j ≠ some (some y)}.Infinite := by
    intro x hx
    refine (hleave W x hx).mono ?_
    rintro j ⟨y, e, hy⟩
    have h : s x j = some (some (x + y)) := by
      simp [hs, ofSteps, e]
    refine ⟨by rw [h]; simp, fun z hz h' => hy ?_⟩
    rw [h] at h'
    rwa [Option.some_injective _ (Option.some_injective _ h')]
  obtain ⟨l, hl, hst, -⟩ := BoxPiece_holds RunPiece_holds ComparisonPiece_holds
    LeastActionPiece_holds (Site d) (fun _ => 1) W s (seedInit a) (fun _ => le_rfl) hinf
  have h1 : ∀ x : Site d, 1 ≤ inside (↑W) (fun _ => 1) x := fun x => by
    unfold inside
    split
    · exact le_rfl
    · exact le_top
  have hleg : TLegal (fun _ => 1) s (seedInit a) l := fun k hk => (h1 _).trans (hl k hk)
  refine ⟨l, hleg, fun x => ?_⟩
  by_cases hx : x ∈ W
  · have h := hst x (Set.mem_univ _)
    unfold inside at h
    rw [ite_eq_left (Finset.mem_coe.2 hx)] at h
    exact Nat.cast_lt_one.1 h
  · by_contra h
    refine hx ?_
    rw [hW, Set.Finite.mem_toFinset]
    exact ⟨l, hleg, Nat.pos_of_ne_zero h⟩

/-- The jumps of a site after a stable list, in terms of its arrivals. -/
lemma departures_stable {a : Site d → Bool} {ins : Site d → ℕ → Step d} {l : List (Site d)}
    (h : Stable a ins l) (x : Site d) :
    departures (ofSteps ins) x (l.count x)
      = gapCount (gapBit (ins x)) (Function.update a 0 false x)
          ((if x = 0 then 1 else 0) + arrivals (ofSteps ins) l x) := by
  classical
  have hheld : (held (∅ : Set (Site d))) = fun _ => (1 : ℕ∞) := by
    funext y
    simp [held]
  have hleg : TLegal (held ∅) (ofSteps ins)
      (initConf (⇑(Finsupp.single (0 : Site d) 1)) (Function.update a 0 false)) l := by
    rw [hheld, ← seedInit_eq]
    exact h.1
  have hst : (actives ((mrun (ofSteps ins)
      (initConf (⇑(Finsupp.single (0 : Site d) 1)) (Function.update a 0 false)) l).1 x) : ℕ∞)
      < held ∅ x := by
    rw [hheld, ← seedInit_eq, h.2 x]
    exact zero_lt_one
  have key := (GapCountPiece_holds RunPiece_holds).2 (Site d) (ofSteps ins) _ _ ∅ l x hleg hst
  rw [ite_eq_right (Set.notMem_empty x), gapBit_ofSteps] at key
  rw [key, Finsupp.single_apply]
  congr 2
  simp [eq_comm]

/-- A set of jumps made by the list delivers to `z` no more than the list. -/
lemma card_dest_le {ins : Site d → ℕ → Step d} (hinf : ∀ x, {j : ℕ | ins x j ≠ none}.Infinite)
    {l : List (Site d)} {U : Finset (Site d × ℕ)} (hU : Real ins l U) (z : Site d) :
    (U.filter fun p => dest ins p = z).card ≤ arrivals (ofSteps ins) l z := by
  classical
  unfold arrivals
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn
    (fun p => ⟨p.1, Nat.nth (fun i => ins p.1 i ≠ none) p.2⟩) (fun p hp => ?_) ?_
  · obtain ⟨hpU, hpz⟩ := Finset.mem_filter.1 hp
    have hlt := hU p hpU
    rw [departures_ofSteps] at hlt
    have hn : Nat.nth (fun i => ins p.1 i ≠ none) p.2 < l.count p.1 := Nat.nth_lt_of_lt_count hlt
    have hmem : ins p.1 (Nat.nth (fun i => ins p.1 i ≠ none) p.2) ≠ none :=
      Nat.nth_mem_of_infinite (p := fun i => ins p.1 i ≠ none) (hinf p.1) p.2
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hmem
    have hz : p.1 + y = z := by
      simpa [dest, gapDir, hy] using hpz
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, List.mem_toFinset,
      Finset.mem_filter, Finset.mem_range]
    exact ⟨List.count_pos_iff.1 (lt_of_le_of_lt (Nat.zero_le _) hn), hn,
      by simp [ofSteps, hy, hz]⟩
  · rintro p - q - e
    obtain ⟨x, m⟩ := p
    obtain ⟨y, n⟩ := q
    simp only [Sigma.mk.injEq, heq_eq_eq] at e
    obtain ⟨rfl, e⟩ := e
    rw [Nat.nth_injective (hinf x) e]

end ArwLongrange.StageB.BoxLegal
