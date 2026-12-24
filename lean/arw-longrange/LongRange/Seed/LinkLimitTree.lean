/-
Counting facts about the exploration with omitted steps: the words which are taken or waiting are
distinct and closed under taking parents, and the counts by depth.
-/
import LongRange.Seed.ExploreMeasurable

open ArwMonotonicity
open scoped ENNReal

namespace ArwLongrange
namespace StageB
namespace LinkLimit

variable {d h : ℕ} {K : Set (Site d)} {ω : List (Fin 2) → Mark d}

/-- The words of the processed vertices. -/
def doneW (a : Exploration d) : List (List (Fin 2)) := a.1.map Visit.addr

/-- The words which are processed or waiting. -/
def allW (a : Exploration d) : List (List (Fin 2)) := a.1.map Visit.addr ++ a.2.map Prod.fst

/-- The word `u` is processed at some time. -/
def Proc (K : Set (Site d)) (h : ℕ) (ω : List (Fin 2) → Mark d) (u : List (Fin 2)) : Prop :=
  ∃ n : ℕ, u ∈ doneW (after K h n ω)

/-- The words of the retained children are among the two children. -/
lemma kids_sublist (done : List (Visit d)) (w : List (Fin 2)) (x : Site d) :
    ((keptKids K h ω done w x).map Prod.fst).Sublist [w ++ [0], w ++ [1]] := by
  classical
  have two : ∀ (a b : Bool), 1 + a.toNat - b.toNat ≤ 2 := by decide
  unfold keptKids
  refine (List.filter_sublist.map _).trans ?_
  rw [List.map_map]
  exact (List.range_sublist.2 (two _ _)).map _

lemma allW_step (n : ℕ) {done : List (Visit d)} {w : List (Fin 2)} {x : Site d}
    {rest : List (List (Fin 2) × Site d)} (e : after K h n ω = (done, (w, x) :: rest)) :
    (allW (after K h (n + 1) ω)).Perm
      (allW (after K h n ω) ++ (keptKids K h ω done w x).map Prod.fst) := by
  rw [after_succ, e, exploreKeep_cons]
  simp only [allW, List.map_cons, List.map_append, List.cons_append]
  refine ((List.perm_middle.append_right _).trans ?_).symm
  simp only [List.cons_append, List.append_assoc]
  exact List.Perm.refl _

/-- The words are distinct, and the parent of each of them is processed. -/
lemma inv (n : ℕ) : (allW (after K h n ω)).Nodup ∧
    ∀ u ∈ allW (after K h n ω), u ≠ [] → u.dropLast ∈ doneW (after K h n ω) := by
  induction n with
  | zero => simp [after, allW]
  | succ n ih =>
    rcases e : after K h n ω with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
    · have e' : after K h (n + 1) ω = after K h n ω := by rw [after_succ, e, exploreKeep_nil]
      rw [e', e]
      rwa [e] at ih
    have P := allW_step n e
    have hd : doneW (after K h (n + 1) ω) = w :: done.map Visit.addr := by
      rw [after_succ, e, exploreKeep_cons]
      rfl
    have hsub := kids_sublist (K := K) (h := h) (ω := ω) done w x
    have hkid : ∀ b ∈ (keptKids K h ω done w x).map Prod.fst, ∃ c : Fin 2, b = w ++ [c] := by
      intro b hb
      have := hsub.subset hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      exact this.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)
    have hw : w ∉ done.map Visit.addr := by
      intro hw
      have := ih.1
      rw [e] at this
      exact (List.nodup_append.1 this).2.2 w hw w List.mem_cons_self rfl
    constructor
    · rw [P.nodup_iff, List.nodup_append]
      refine ⟨ih.1, hsub.nodup (by simp), fun a ha b hb hab => ?_⟩
      subst hab
      obtain ⟨c, rfl⟩ := hkid _ hb
      have := ih.2 _ ha (by simp)
      rw [List.dropLast_concat, e] at this
      exact hw this
    · intro u hu hne
      rw [hd]
      rcases List.mem_append.1 (P.mem_iff.1 hu) with h1 | h1
      · have := ih.2 u h1 hne
        rw [e] at this
        exact List.mem_cons_of_mem _ this
      · obtain ⟨c, rfl⟩ := hkid _ h1
        rw [List.dropLast_concat]
        exact List.mem_cons_self

lemma done_mono {n k : ℕ} (hnk : n ≤ k) : doneW (after K h n ω) ⊆ doneW (after K h k ω) := by
  induction k, hnk using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ k _ ih =>
    refine List.Subset.trans ih ?_
    rw [after_succ]
    rcases after K h k ω with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
    · rw [exploreKeep_nil]
    · rw [exploreKeep_cons]
      exact List.subset_cons_self _ _

lemma proc_prefix {u : List (Fin 2)} (hu : Proc K h ω u) : ∀ v, v <+: u → Proc K h ω v := by
  induction u using List.reverseRecOn with
  | nil =>
    intro v hv
    rwa [List.prefix_nil.1 hv]
  | append_singleton l a ih =>
    intro v hv
    rcases List.prefix_concat_iff.1 hv with rfl | hv
    · exact hu
    refine ih ?_ v hv
    obtain ⟨n, hn⟩ := hu
    have := (inv (K := K) (h := h) (ω := ω) n).2 _ (List.mem_append_left _ hn) (by simp)
    rw [List.dropLast_concat] at this
    exact ⟨n, this⟩

/-! ## The counts by depth -/

lemma levelCount_eq (m : ℕ) :
    levelCount K h ω m = Set.ncard {u : List (Fin 2) | u.length = m ∧ Proc K h ω u} := by
  have e : {u : List (Fin 2) | u.length = m ∧ Proc K h ω u}
      = List.ofFn '' {w : Fin m → Fin 2 | ∃ n : ℕ, ∃ v ∈ (after K h n ω).1,
          v.addr = List.ofFn w} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_image, Proc, doneW, List.mem_map]
    constructor
    · rintro ⟨rfl, hu⟩
      exact ⟨fun i => u[i], by simpa using hu, by simp⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨List.length_ofFn, hw⟩
  rw [e, Set.ncard_image_of_injective _ List.ofFn_injective, levelCount]

lemma levelCount_ne_zero (m : ℕ) :
    levelCount K h ω m ≠ 0 ↔ ∃ u : List (Fin 2), u.length = m ∧ Proc K h ω u := by
  rw [levelCount_eq]
  refine ⟨fun H => Set.nonempty_of_ncard_ne_zero H, fun ⟨u, hu⟩ => ?_⟩
  exact Set.ncard_ne_zero_of_mem (a := u) hu
    ((List.finite_length_eq (Fin 2) m).subset fun _ H => H.1)

lemma levelCount_ne_mono {j m : ℕ} (hjm : j ≤ m) (hm : levelCount K h ω m ≠ 0) :
    levelCount K h ω j ≠ 0 := by
  obtain ⟨u, hu, hp⟩ := (levelCount_ne_zero m).1 hm
  exact (levelCount_ne_zero j).2
    ⟨u.take j, by rw [List.length_take]; omega, proc_prefix hp _ (List.take_prefix _ _)⟩

lemma levelCount_le (m : ℕ) : levelCount K h ω m ≤ 2 ^ m := by
  refine (Set.ncard_le_card _).trans_eq ?_
  simp

lemma sum_levelCount_le (n : ℕ) : ∑ m ∈ Finset.range n, levelCount K h ω m ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := levelCount_le (K := K) (h := h) (ω := ω) n
    omega

lemma sum_levelCount_eq (N : ℕ) : ∑ m ∈ Finset.range N, levelCount K h ω m
    = Set.ncard {u : List (Fin 2) | u.length < N ∧ Proc K h ω u} := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : {u : List (Fin 2) | u.length < N + 1 ∧ Proc K h ω u}
        = {u | u.length < N ∧ Proc K h ω u} ∪ {u | u.length = N ∧ Proc K h ω u} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_union, Nat.lt_succ_iff_lt_or_eq, or_and_right]
    have f1 : {u : List (Fin 2) | u.length < N ∧ Proc K h ω u}.Finite :=
      (List.finite_length_lt (Fin 2) N).subset fun _ H => H.1
    have f2 : {u : List (Fin 2) | u.length = N ∧ Proc K h ω u}.Finite :=
      (List.finite_length_eq (Fin 2) N).subset fun _ H => H.1
    have dis : Disjoint {u : List (Fin 2) | u.length < N ∧ Proc K h ω u}
        {u | u.length = N ∧ Proc K h ω u} := by
      rw [Set.disjoint_left]
      rintro u ⟨h1, _⟩ ⟨h2, _⟩
      omega
    rw [Finset.sum_range_succ, ih, levelCount_eq, e, Set.ncard_union_eq dis f1 f2]

end LinkLimit
end StageB
end ArwLongrange
