/-
Particles are conserved when a finite set is stabilized: the particles left asleep on the visited
sites and the jumps out of the set add up to the particle at the origin and the sleepers on the
visited sites.
-/
import Threshold.RunFacts

open ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

variable {d : ℕ}

private lemma nbr_back {x y : Site d} {p : Fin d × Bool} (h : nbr y p = x) :
    y = nbr x (p.1, !p.2) := by
  subst h
  funext i
  by_cases hi : i = p.1
  · subst hi
    cases hp : p.2 <;> simp [nbr, hp]
  · simp [nbr, hi]

open Classical in
/-- The jumps from `y` into `K` and out of `K` are all the jumps from `y`. -/
private lemma sum_jumpsTo_add_out (K : Finset (Site d)) (ω : Env d) (y : Site d) (k : ℕ) :
    ∑ x ∈ K, jumpsTo d (stk ω) y x k
        + ((Finset.range k).filter fun j => ∃ p, ω.2 y j = some p ∧ nbr y p ∉ K).card
      = jumpsOut d (stk ω) y k := by
  classical
  have hto : ∀ x, jumpsTo d (stk ω) y x k
      = ∑ j ∈ Finset.range k, if ∃ p, ω.2 y j = some p ∧ nbr y p = x then 1 else 0 := by
    intro x
    unfold jumpsTo
    convert Finset.card_filter _ _
    rfl
  have hout : jumpsOut d (stk ω) y k
      = ∑ j ∈ Finset.range k, if ω.2 y j ≠ none then 1 else 0 := by
    unfold jumpsOut
    convert Finset.card_filter _ _
    rfl
  simp only [hto, hout, Finset.card_filter]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases h : ω.2 y j with
  | none => simp
  | some p =>
    by_cases hK : nbr y p ∈ K <;> simp [hK]

private lemma useInstr_other {x a : Site d} (h : x ≠ a) (ins : Instr d) (η : Site d → Option ℕ) :
    useInstr d a ins η x = η x ∨ 0 < actives (useInstr d a ins η x) := by
  cases ins with
  | none => exact Or.inl (by simp [useInstr, Function.update_of_ne h])
  | some p =>
    by_cases hx : x = nbr a p
    · refine Or.inr ?_
      simp only [useInstr, ← hx, Function.update_self]
      generalize Function.update η a (some (actives (η a) - 1)) x = o
      cases o <;> simp [arrive, actives]
    · exact Or.inl (by simp [useInstr, Function.update_of_ne hx, Function.update_of_ne h])

/-- A site of `K` which is never active keeps its initial state. -/
private lemma unvisited (hRF : RunFactsPiece) (K : Finset (Site d)) (ω : Env d) (x : Site d)
    (hx : x ∈ K) (hv : x ∉ visK K ω) (l : List (Site d)) (hl : LegalFor (thr K ∅) ω l) :
    (runList ω l).1 x = initState ω.1 x := by
  have key : ∀ m, LegalFor (thr K ∅) ω m → actives ((runList ω m).1 x) = 0 := by
    intro m hm
    by_contra h
    exact hv (by
      classical
      exact Finset.mem_filter.2 ⟨hx, m, hm, Nat.pos_of_ne_zero h⟩)
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    obtain ⟨hl', ha⟩ := ((hRF d ω).2.1 _ l a).1 hl
    have hxa : x ≠ a := by
      rintro rfl
      rw [key l hl'] at ha
      simp [thr, hx] at ha
    have hs : (runList ω (l ++ [a])).1
        = useInstr d a ((stk ω).2 a ((runList ω l).2 a)) (runList ω l).1 := by
      simp [runList, List.foldl_append, toppleAt]
    rcases useInstr_other hxa ((stk ω).2 a ((runList ω l).2 a)) (runList ω l).1 with h | h
    · rw [hs, h, ih hl']
    · rw [← hs, key _ hl] at h
      exact absurd h (lt_irrefl 0)

theorem ConservationPiece_of_runFacts (hRF : RunFactsPiece) : ConservationPiece := by
  classical
  intro _ hBox d hd K ω hG h0
  set L := stabList (thr K ∅) ω with hL
  have hspec : LegalFor (thr K ∅) ω L ∧ StableFor (thr K ∅) ω L := by
    have h := hBox d hd K ∅ ω hG
    rw [hL, stabList, dite_eq_left h]
    exact h.choose_spec
  have hth : ∀ x, 1 ≤ thr K ∅ x := by
    intro x
    unfold thr
    split_ifs <;> simp
  have hfin : final (thr K ∅) ω = (runList ω L).1 := rfl
  -- sites outside `K` are not toppled
  have hzero : ∀ y ∉ K, L.count y = 0 := by
    intro y hy
    refine List.count_eq_zero.2 fun hmem => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
    have := hspec.1 k hk
    simp [thr, hy] at this
  have hbal : ∀ x, count (final (thr K ∅) ω x) + jumpsOut d (stk ω) x (L.count x)
      = count (initState ω.1 x)
        + ∑ y ∈ K, jumpsTo d (stk ω) y x (L.count y) := by
    intro x
    rw [hfin, (hRF d ω).2.2.2 _ L hth hspec.1 x]
    congr 1
    refine Finset.sum_congr_of_eq_on_inter (fun y _ hy => ?_) (fun y _ hy => ?_) fun _ _ _ => rfl
    · rw [hzero y hy]
      simp [jumpsTo]
    · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ => ?_)
      rintro ⟨p, -, hp⟩
      exact hy (Finset.mem_image.2 ⟨_, Finset.mem_univ _, (nbr_back hp).symm⟩)
  have hstable : ∀ x ∈ K, count (final (thr K ∅) ω x)
      = if final (thr K ∅) ω x = none then 1 else 0 := by
    intro x hx
    have h := hspec.2 x
    rw [← hfin] at h
    cases hf : final (thr K ∅) ω x with
    | none => simp [count]
    | some k =>
      rw [hf] at h
      simp [thr, hx, actives] at h
      simp [count, h]
  have hinit : ∀ x, count (initState ω.1 x)
      = (if x = 0 then 1 else 0) + if x ≠ 0 ∧ ω.1 x = true then 1 else 0 := by
    intro x
    by_cases hx : x = 0
    · simp [initState, hx, count]
    · cases h : ω.1 x <;> simp [initState, hx, h, count]
  have htot : (K.filter fun x => final (thr K ∅) ω x = none).card + ∑ v ∈ K, outK K ω v
      = 1 + (K.filter fun x => x ≠ 0 ∧ ω.1 x = true).card := by
    have hsum := Finset.sum_congr rfl fun x (_ : x ∈ K) => hbal x
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (s := K) (t := K)] at hsum
    have hjumps : ∑ x ∈ K, jumpsOut d (stk ω) x (L.count x)
        = ∑ y ∈ K, ∑ x ∈ K, jumpsTo d (stk ω) y x (L.count y) + ∑ v ∈ K, outK K ω v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← sum_jumpsTo_add_out K ω y]
      rfl
    have hF : ∑ x ∈ K, count (final (thr K ∅) ω x)
        = (K.filter fun x => final (thr K ∅) ω x = none).card := by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl hstable
    have hI : ∑ x ∈ K, count (initState ω.1 x)
        = 1 + (K.filter fun x => x ≠ 0 ∧ ω.1 x = true).card := by
      simp only [hinit]
      rw [Finset.sum_add_distrib, Finset.card_filter, Finset.sum_ite_eq' K (0 : Site d),
        ite_eq_left h0]
    rw [hjumps, hF, hI] at hsum
    omega
  -- unvisited sites count the same on both sides
  have hsub : visK K ω ⊆ K := Finset.filter_subset _ _
  have hsame : ∀ x ∈ K \ visK K ω,
      (if final (thr K ∅) ω x = none then 1 else 0)
        = if x ≠ 0 ∧ ω.1 x = true then 1 else 0 := by
    intro x hx
    obtain ⟨hxK, hxv⟩ := Finset.mem_sdiff.1 hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      refine hxv (Finset.mem_filter.2 ⟨hxK, [], fun k hk => absurd hk (by simp), ?_⟩)
      simp [runList, initState, actives]
    rw [hfin, unvisited hRF K ω x hxK hxv L hspec.1]
    cases h : ω.1 x <;> simp [initState, hx0, h]
  have h1 := Finset.sum_sdiff (f := fun x => if final (thr K ∅) ω x = none then 1 else 0) hsub
  have h2 := Finset.sum_sdiff (f := fun x => if x ≠ 0 ∧ ω.1 x = true then 1 else 0) hsub
  rw [Finset.sum_congr rfl hsame] at h1
  simp only [← Finset.card_filter] at h1 h2
  omega

theorem ConservationPiece_holds : ConservationPiece :=
  ConservationPiece_of_runFacts RunFactsPiece_holds

end ArwThreshold
