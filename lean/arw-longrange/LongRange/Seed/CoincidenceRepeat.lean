/-
A repeat outside the ancestor subtree, seen from the generations (line 144). The processed vertices
after any number of steps are an initial part, in processing order, of the list of all generations.
Hence such a repeat gives a vertex `w` of generation `i > h` and an earlier vertex which is decided
by nothing that reads the last `h / 2` steps of `w`.
-/
import LongRange.Seed.CoincidenceGen

open MeasureTheory Filter ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Coinc

variable {d : ℕ} (K : Set (Site d)) (h : ℕ)

/-! ## The processed vertices after `n` steps -/

lemma done_suffix (ω : List (Fin 2) → Mark d) (s : Exploration d) (n m : ℕ) (hnm : n ≤ m) :
    ((exploreKeep K h ω)^[n] s).1 <:+ ((exploreKeep K h ω)^[m] s).1 := by
  induction m, hnm using Nat.le_induction with
  | base => exact List.suffix_refl _
  | succ m _ ih =>
    refine ih.trans ?_
    rw [Function.iterate_succ_apply']
    obtain ⟨D, q⟩ := (exploreKeep K h ω)^[m] s
    cases q with
    | nil => exact List.suffix_refl _
    | cons e rest =>
      obtain ⟨b, kids, hs, -⟩ := explore_cons K h ω D e rest
      rw [hs]
      exact List.suffix_cons _ _

/-- The first `n` steps stay within the generations up to `n`. -/
lemma after_suffix (ω : List (Fin 2) → Mark d) (n : ℕ) :
    (after K h n ω).1 <:+ (gen K h ω (n + 1)).1 := by
  have orbit : ∀ j, ∃ N, gen K h ω j = (exploreKeep K h ω)^[N] ([], [([], 0)]) ∧
      (j ≤ N ∨ (gen K h ω j).2 = []) := by
    intro j
    induction j with
    | zero => exact ⟨0, rfl, Or.inl le_rfl⟩
    | succ j ih =>
      obtain ⟨N, e, hN⟩ := ih
      refine ⟨(gen K h ω j).2.length + N, ?_, ?_⟩
      · rw [Function.iterate_add_apply, ← e]; rfl
      cases hq : (gen K h ω j).2 with
      | nil =>
        right
        change ((exploreKeep K h ω)^[(gen K h ω j).2.length] (gen K h ω j)).2 = []
        simp [hq]
      | cons c rest =>
        rcases hN with hN | hN
        · left; simp; omega
        · simp [hq] at hN
  obtain ⟨N, e, hN⟩ := orbit (n + 1)
  rcases Nat.le_total n N with hn | hn
  · rw [e]; exact done_suffix K h ω _ n N hn
  · have hq : (gen K h ω (n + 1)).2 = [] := hN.resolve_left fun _ => by omega
    have fix : exploreKeep K h ω (gen K h ω (n + 1)) = gen K h ω (n + 1) := by
      generalize gen K h ω (n + 1) = s at hq ⊢
      obtain ⟨D, q⟩ := s
      subst hq
      rfl
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    unfold after
    rw [Function.iterate_add_apply, ← e, Function.iterate_fixed fix]

/-- All generations below `J`, in processing order. -/
noncomputable def upto (ω : List (Fin 2) → Mark d) (J : ℕ) : List (Entry d) :=
  (List.range J).flatMap fun j => (gen K h ω j).2

lemma gen_done (ω : List (Fin 2) → Mark d) (J : ℕ) :
    (gen K h ω J).1.map entry = (upto K h ω J).reverse := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [(gen_succ K h ω J).1, ih]
    simp [upto, List.range_succ]

lemma mem_upto (ω : List (Fin 2) → Mark d) (J : ℕ) (c : Entry d) (hc : c ∈ upto K h ω J) :
    c.1.length < J ∧ c ∈ (gen K h ω c.1.length).2 := by
  obtain ⟨j, hj, hc⟩ := List.mem_flatMap.1 hc
  have e := (gen_queue K h ω j c hc).1
  rw [e]
  exact ⟨List.mem_range.1 hj, hc⟩

/-- The processing order is by depth. -/
lemma upto_sorted (ω : List (Fin 2) → Mark d) (J : ℕ) :
    (upto K h ω J).Pairwise fun a b => a.1.length ≤ b.1.length := by
  induction J with
  | zero => exact List.Pairwise.nil
  | succ J ih =>
    have e : upto K h ω (J + 1) = upto K h ω J ++ (gen K h ω J).2 := by
      simp [upto, List.range_succ]
    rw [e, List.pairwise_append]
    refine ⟨ih, ?_, fun a ha b hb => ?_⟩
    · refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
      rw [(gen_queue K h ω J a ha).1, (gen_queue K h ω J b hb).1]
    · have := (mem_upto K h ω J a ha).1
      rw [(gen_queue K h ω J b hb).1]
      omega

/-- **A repeat outside the ancestor subtree**, seen from generation `j = i - h / 2`. -/
theorem bad_repeat (h2h : 2 ≤ h) (ω : List (Fin 2) → Mark d) (n : ℕ) (hb : ¬ NoOutsideRepeat K h n ω) :
    ∃ i, h < i ∧ i ≤ n ∧ ∃ w v : List (Fin 2), site ω w = site ω v ∧ w.length = i ∧
      (gen K h ω (i - h / 2)).2.length ≤ n ∧ (gen K h ω (i - h / 2)).1.length ≤ n ∧
      w.take (i - h / 2) ∈ (gen K h ω (i - h / 2)).2.map Prod.fst ∧
      (v ∈ (gen K h ω (i - h / 2)).1.map Visit.addr ∨
        (i - h / 2 ≤ v.length ∧ v.length ≤ i ∧
          v.take (i - h / 2) ∈ (gen K h ω (i - h / 2)).2.map Prod.fst ∧
          v.take (i - h / 2) ≠ w.take (i - h / 2))) := by
  -- the two vertices
  have pair : ∃ w v : Visit d, [w, v].Sublist (after K h n ω).1 ∧ w.pos = v.pos ∧
      ¬ w.addr.take (w.addr.length - h) <+: v.addr := by
    by_contra hc
    refine hb (List.pairwise_iff_forall_sublist.2 fun {a b} hs hp => ?_)
    by_contra hx
    exact hc ⟨a, b, hs, hp, hx⟩
  obtain ⟨w, v, hsub, hpos, hout⟩ := pair
  have hih : h < w.addr.length := by
    by_contra hc
    exact hout (by rw [Nat.sub_eq_zero_of_le (by omega)]; simp)
  -- in processing order
  set P := (after K h n ω).1.reverse.map entry with hP
  have hPlen : P.length ≤ n := by
    have : ∀ m, ((exploreKeep K h ω)^[m] ([], [([], 0)])).1.length ≤ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        generalize (exploreKeep K h ω)^[m] ([], [([], 0)]) = s at ih ⊢
        obtain ⟨D, q⟩ := s
        cases q with
        | nil => exact Nat.le_succ_of_le ih
        | cons e rest =>
          obtain ⟨b, kids, hs, -⟩ := explore_cons K h ω D e rest
          rw [hs]
          exact Nat.succ_le_succ ih
    simpa [hP, after] using this n
  have hpre : P <+: upto K h ω (n + 1) := by
    have h1 := ((after_suffix K h ω n).map entry).reverse
    rwa [gen_done, List.reverse_reverse, ← List.map_reverse] at h1
  have hvw : [entry v, entry w].Sublist P := by
    have := (hsub.reverse).map entry
    simpa [hP] using this
  set i := w.addr.length with hi
  have hwP : entry w ∈ P := hvw.subset (by simp)
  have hvP : entry v ∈ P := hvw.subset (by simp)
  have hwQ := (mem_upto K h ω _ _ (hpre.subset hwP)).2
  have hvQ := (mem_upto K h ω _ _ (hpre.subset hvP)).2
  change entry w ∈ (gen K h ω i).2 at hwQ
  change entry v ∈ (gen K h ω v.addr.length).2 at hvQ
  have hlen : v.addr.length ≤ i :=
    List.pairwise_iff_forall_sublist.1 (upto_sorted K h ω (n + 1)) (hvw.trans hpre.sublist)
  -- all earlier generations have been processed
  have hN : (upto K h ω i).length < P.length := by
    by_contra hc
    have h1 : upto K h ω i <+: upto K h ω (n + 1) := by
      have hin : i ≤ n + 1 := (Nat.le_of_lt (mem_upto K h ω _ _ (hpre.subset hwP)).1)
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hin
      rw [hm]
      unfold upto
      rw [List.range_add, List.flatMap_append]
      exact List.prefix_append _ _
    have := (mem_upto K h ω i _ ((List.prefix_of_prefix_length_le hpre h1 (by omega)).subset
      hwP)).1
    exact lt_irrefl i this
  have hj : i - h / 2 < i := by omega
  set j := i - h / 2 with hjdef
  have hsplit : (upto K h ω j).length + (gen K h ω j).2.length ≤ (upto K h ω i).length := by
    have e : upto K h ω (j + 1) = upto K h ω j ++ (gen K h ω j).2 := by
      simp [upto, List.range_succ]
    rw [← List.length_append, ← e]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj)
    have : upto K h ω (j + 1) <+: upto K h ω i := by
      conv_rhs => rw [hm]
      unfold upto
      rw [List.range_add (n := j + 1), List.flatMap_append]
      exact List.prefix_append _ _
    exact this.length_le
  have hdone : (gen K h ω j).1.length = (upto K h ω j).length := by
    have := congrArg List.length (gen_done K h ω j)
    simpa using this
  have hin : i ≤ n := by
    have : ∀ l ≤ i, l ≤ (upto K h ω l).length := by
      intro l hl
      induction l with
      | zero => exact Nat.zero_le _
      | succ l ih =>
        have e : upto K h ω (l + 1) = upto K h ω l ++ (gen K h ω l).2 := by
          simp [upto, List.range_succ]
        obtain ⟨c, hc, -⟩ := (gen_queue K h ω i _ hwQ).2.2 l (by omega)
        have := List.length_pos_of_mem hc
        have := ih (by omega)
        rw [e, List.length_append]
        omega
    have := this i le_rfl
    omega
  have hfin : (upto K h ω j).length + (gen K h ω j).2.length ≤ n :=
    hsplit.trans (hN.le.trans hPlen)
  have hQn : (gen K h ω j).2.length ≤ n := le_trans (Nat.le_add_left _ _) hfin
  have hDn : (gen K h ω j).1.length ≤ n := hdone ▸ le_trans (Nat.le_add_right _ _) hfin
  refine ⟨i, hih, hin, w.addr, v.addr, ?_, hi.symm, hQn, hDn, ?_, ?_⟩
  · have h1 := (gen_queue K h ω _ _ hwQ).2.1
    have h2 := (gen_queue K h ω _ _ hvQ).2.1
    change w.pos = site ω w.addr at h1
    change v.pos = site ω v.addr at h2
    rw [← h1, ← h2, hpos]
  · obtain ⟨c, hc, e⟩ := (gen_queue K h ω i _ hwQ).2.2 j hj.le
    exact List.mem_map.2 ⟨c, hc, e⟩
  · rcases Nat.lt_or_ge v.addr.length j with hvj | hvj
    · left
      have : entry v ∈ (gen K h ω j).1.map entry := by
        rw [gen_done, List.mem_reverse]
        exact List.mem_flatMap.2 ⟨_, List.mem_range.2 hvj, hvQ⟩
      obtain ⟨v', hv', e⟩ := List.mem_map.1 this
      exact List.mem_map.2 ⟨v', hv', congrArg Prod.fst e⟩
    · right
      refine ⟨hvj, hlen, ?_, fun e => hout ?_⟩
      · obtain ⟨c, hc, e⟩ := (gen_queue K h ω _ _ hvQ).2.2 j hvj
        exact List.mem_map.2 ⟨c, hc, e⟩
      · have hih' : i - h ≤ j := by
          have : h / 2 ≤ h := Nat.div_le_self _ _
          omega
        have : w.addr.take (i - h) = v.addr.take (i - h) := by
          have := congrArg (List.take (i - h)) e
          rwa [List.take_take, List.take_take, min_eq_left hih', eq_comm] at this
        rw [this]
        exact List.take_prefix _ _

end Coinc
end StageB
end ArwLongrange
