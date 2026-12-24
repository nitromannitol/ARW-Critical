/-
The width of a state at most doubles in one step of the state tree: the vertices added to the
pattern of a state are at most as many as its width, each of them has at most two children, and
the two child states are read from disjoint sets of the added vertices.
-/
import HighDimSeeded.UpperPieces
import HighDimSeeded.Proofs.VStep
import HighDimSeeded.Proofs.StateTreeAsm

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace WidthStep

open VStep StateTree

variable {h : ℕ}

/-- If the value of an exploration does not vanish, then the value of `Φ` does not vanish at some
forest which differs from the start only at processed vertices which were pending. -/
private lemma exists_final (lam r p τ : ℝ) (Φ : Forest h → MvPolynomial (Fin 3) ℝ) :
    ∀ (ks : List ℕ) (F : Forest h), (∀ j ∈ ks, parent j ∉ ks) →
      ev (explore lam Φ ks F) r p τ ≠ 0 →
      ∃ G : Forest h, ev (Φ G) r p τ ≠ 0 ∧ ∀ j, G j ≠ F j → j ∈ ks ∧ pending F j = true := by
  intro ks
  induction ks with
  | nil =>
    intro F _ hne
    exact ⟨F, by simpa only [explore] using hne, fun j hj => absurd rfl hj⟩
  | cons k ks ih =>
    intro F hks hne
    have hks' : ∀ j ∈ ks, parent j ∉ ks := fun j hj hp =>
      hks j (List.mem_cons_of_mem _ hj) (List.mem_cons_of_mem _ hp)
    simp only [explore] at hne
    split_ifs at hne with hk
    · unfold ev at hne
      rw [map_sum] at hne
      obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [map_mul] at hc
      obtain ⟨G, hG, hch⟩ := ih (addNode F k c) hks' (right_ne_zero_of_mul hc)
      refine ⟨G, hG, fun j hj => ?_⟩
      by_cases h1 : G j = addNode F k c j
      · have hjk : j = k := by
          by_contra hjk
          exact hj (h1.trans (addNode_of_ne F k c j hjk))
        subst hjk
        exact ⟨List.mem_cons_self, hk⟩
      · obtain ⟨hmem, hp⟩ := hch j h1
        have hpk : parent j ≠ k := fun e =>
          hks j (List.mem_cons_of_mem _ hmem) (e ▸ List.mem_cons_self)
        refine ⟨List.mem_cons_of_mem _ hmem, ?_⟩
        unfold pending at hp ⊢
        rwa [addNode_of_ne F k c _ hpk] at hp
    · obtain ⟨G, hG, hch⟩ := ih F hks' hne
      exact ⟨G, hG, fun j hj => ⟨List.mem_cons_of_mem _ (hch j hj).1, (hch j hj).2⟩⟩

/-- The number of children of a vertex, zero if there is no vertex. -/
private def kids (o : Option (Node h)) : ℝ :=
  o.elim 0 (fun n => ((n.kid 0).toNat : ℝ) + (n.kid 1).toNat)

/-- The last generation of a pattern. -/
private def lastGen (h : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ h - 1)).filter fun k => gen k = h - 1

private lemma mem_lastGen (hh : 1 ≤ h) (k : ℕ) : k ∈ lastGen h ↔ gen k = h - 1 := by
  unfold lastGen
  rw [Finset.mem_filter, Finset.mem_range, gen_lt_iff]
  omega

private lemma sum_fin_lastGen (s : RawState h) (f : ℕ → ℝ)
    (hf : ∀ k : Fin (2 ^ h - 1), f k.val = kids (s k)) :
    (∑ k : Fin (2 ^ h - 1), if gen k.val = h - 1 then kids (s k) else 0)
      = ∑ k ∈ lastGen h, f k := by
  unfold lastGen
  rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range (fun k => if gen k = h - 1 then f k else 0)]
  exact Finset.sum_congr rfl fun k _ => by rw [hf]

private lemma stateWidth_eq (t : State h) :
    stateWidth t = ∑ k ∈ lastGen h, kids (ofState t.1 k) := by
  refine sum_fin_lastGen t.1 _ fun k => ?_
  unfold ofState
  rw [dite_eq_left k.isLt]

private lemma kids_canon (F : Forest h) (ix : ℕ → ℕ) (k : Fin (2 ^ h - 1)) :
    kids (canon F ix k) = kids (F (ix k.val)) := by
  unfold canon kids
  cases F (ix k.val) with
  | none => rfl
  | some n =>
    simp only [Option.map_some, Option.elim_some]
    split_ifs <;> rfl

/-- The width of a child state is at most the number of children of the vertices of the forest
from which it is read. -/
private lemma childWidth_le (G : Forest h) (w : ℕ) :
    (childSt G w).elim 0 stateWidth ≤ ∑ k ∈ lastGen h, kids (G (subIx w k)) := by
  cases hs : childSt G w with
  | none =>
    refine Finset.sum_nonneg fun k _ => ?_
    unfold kids
    cases G (subIx w k) with
    | none => exact le_rfl
    | some n => exact add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  | some s =>
    have e := ((childSt_eq_some G w s).1 hs).2
    refine le_of_eq (sum_fin_lastGen s.1 (fun k => kids (G (subIx w k))) fun k => ?_)
    rw [← e, kids_canon]

private lemma kids_le (o : Option (Node h)) : kids o ≤ 2 * if o.isSome then 1 else 0 := by
  unfold kids
  cases o with
  | none => simp
  | some n =>
    have h0 := Bool.toNat_le (n.kid 0)
    have h1 := Bool.toNat_le (n.kid 1)
    simp only [Option.elim_some, Option.isSome_some, ite_true, mul_one]
    exact_mod_cast (by omega : (n.kid 0).toNat + (n.kid 1).toNat ≤ 2)

/-- Twice the number of vertices of the next generation which are read is at most twice the
number of pending children. -/
private lemma card_le (hh : 1 ≤ h) (F G : Forest h) (S : Finset ℕ)
    (hS : ∀ j ∈ S, gen j = h) (hG : ∀ j ∈ S, (G j).isSome = true → pending F j = true) :
    (∑ j ∈ S, if (G j).isSome then (1 : ℝ) else 0) ≤ ∑ k ∈ lastGen h, kids (F k) := by
  have hsub : S.filter (fun j => (G j).isSome = true) ⊆
      ((lastGen h).filter fun k => (F k).elim false (fun n => n.kid 0) = true).image
          (fun k => 2 * k + 1) ∪
        ((lastGen h).filter fun k => (F k).elim false (fun n => n.kid 1) = true).image
          (fun k => 2 * k + 2) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    have hg := hS j hj.1
    have hj0 : j ≠ 0 := by
      rintro rfl
      have : gen 0 = 0 := gen_eq 0 0 (by norm_num) (by norm_num)
      omega
    obtain ⟨q, c, hc, hjq, hpar, hno⟩ := eq_child j hj0
    have hq : q ∈ lastGen h := by
      rw [mem_lastGen hh]
      rw [hjq, gen_child q c hc] at hg
      omega
    have hp := hG j hj.1 hj.2
    unfold pending at hp
    rw [hpar, hno] at hp
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    interval_cases c
    · exact Or.inl ⟨q, Finset.mem_filter.2 ⟨hq, hp⟩, by omega⟩
    · exact Or.inr ⟨q, Finset.mem_filter.2 ⟨hq, hp⟩, by omega⟩
  have hcard := (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans <|
    add_le_add Finset.card_image_le Finset.card_image_le
  have hb : ∀ b b' : Bool, ((b.toNat : ℝ) + b'.toNat)
      = (if b = true then 1 else 0) + (if b' = true then 1 else 0) := by
    intro b b'
    cases b <;> cases b' <;> simp
  have hk : ∀ k, kids (F k)
      = (if (F k).elim false (fun n => n.kid 0) = true then (1 : ℝ) else 0)
        + (if (F k).elim false (fun n => n.kid 1) = true then (1 : ℝ) else 0) := by
    intro k
    unfold kids
    cases F k with
    | none => simp
    | some n => exact hb _ _
  rw [Finset.sum_boole, Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib,
    Finset.sum_boole, Finset.sum_boole]
  exact_mod_cast hcard

end WidthStep

open VStep WidthStep in
theorem WidthStepStmt_holds : WidthStepStmt := by
  intro lam h r p τ t c hh hne
  have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  have hlist : ∀ j ∈ List.range' (2 ^ h - 1) (2 ^ h),
      parent j ∉ List.range' (2 ^ h - 1) (2 ^ h) := by
    intro j hj hp
    have h2 : 2 ≤ 2 ^ h := Nat.le_self_pow (by omega) 2
    rw [List.mem_range'_1] at hj hp
    unfold parent at hp
    omega
  obtain ⟨G, hG, hch⟩ := exists_final lam r p τ _ _ (ofState t.1) hlist hne
  have hc : (childSt G 0, childSt G 1) = c := by
    by_contra hc
    exact hG (by rw [ite_eq_right hc]; exact map_zero _)
  subst hc
  have hgen : ∀ w < 2, ∀ k ∈ lastGen h, gen (subIx w k) = h := by
    intro w hw k hk
    rw [mem_lastGen hh] at hk
    rw [gen_subIx w k hw]
    omega
  -- the two sets of added vertices are disjoint
  have hinj : ∀ w, Set.InjOn (subIx w) (lastGen h) := by
    intro w a ha b hb e
    rw [Finset.mem_coe, mem_lastGen hh] at ha hb
    unfold subIx at e
    rw [ha, hb] at e
    omega
  have hdisj : Disjoint ((lastGen h).image (subIx 0)) ((lastGen h).image (subIx 1)) := by
    rw [Finset.disjoint_left]
    intro j h0 h1
    rw [Finset.mem_image] at h0 h1
    obtain ⟨a, ha, rfl⟩ := h0
    obtain ⟨b, hb, e⟩ := h1
    rw [mem_lastGen hh] at ha hb
    have ba := gen_bounds a
    have bb := gen_bounds b
    have h2 : 2 ^ (h - 1 + 1) = 2 * 2 ^ (h - 1) := by rw [pow_succ]; ring
    unfold subIx at e
    rw [ha] at ba e
    rw [hb] at bb e
    omega
  set S := (lastGen h).image (subIx 0) ∪ (lastGen h).image (subIx 1) with hSdef
  have hS : ∀ j ∈ S, gen j = h := by
    intro j hj
    rw [hSdef, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hj
    rcases hj with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact hgen 0 two_pos k hk
    · exact hgen 1 one_lt_two k hk
  have hadd : ∀ j ∈ S, (G j).isSome = true → pending (ofState t.1) j = true := by
    intro j hj hs
    refine (hch j fun e => ?_).2
    have hlt : ¬ j < 2 ^ h - 1 := by
      rw [gen_lt_iff, hS j hj]
      omega
    rw [e, ofState, dite_eq_right hlt] at hs
    simp at hs
  have hcount := card_le hh (ofState t.1) G S hS hadd
  rw [hSdef, Finset.sum_union hdisj, Finset.sum_image (hinj 0),
    Finset.sum_image (hinj 1), ← stateWidth_eq] at hcount
  have hw : ∀ w, (childSt G w).elim 0 stateWidth
      ≤ 2 * ∑ k ∈ lastGen h, if (G (subIx w k)).isSome then (1 : ℝ) else 0 := by
    intro w
    refine (childWidth_le G w).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => kids_le _
  have h0 := hw 0
  have h1 := hw 1
  simp only
  linarith

end ArwHighDim.Seeded
