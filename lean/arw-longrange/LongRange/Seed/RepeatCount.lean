/-
Repeats inside the ancestor subtree (line 159). The vertices revealed by the exploration, processed
or pending, form a list to which each step appends at most two children. A vertex repeats if its
site was revealed before inside the subtree of its ancestor `h` generations up.
-/
import LongRange.Seed.CoincidenceGen
import LongRange.Seed.ExploreMeasurable

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Reps

open Coinc

variable {d : ℕ} (h H : ℕ)

/-- The vertices revealed so far, in the order of the queue. -/
def revealed (s : Exploration d) : List (Entry d) := (s.1.map entry).reverse ++ s.2

/-- The site of `c` is that of an earlier vertex below the ancestor of `c`. -/
def Rep (c : Entry d) (l : List (Entry d)) : Prop :=
  ∃ v ∈ l, v.2 = c.2 ∧ c.1.take (c.1.length - h) <+: v.1

/-- The number of repeats in a list given latest first. -/
noncomputable def bad : List (Entry d) → ℕ
  | [] => 0
  | c :: l => bad l + open Classical in if Rep h c l then 1 else 0

/-- The number of children of the vertex `w` at `x` with the mark `m`. -/
noncomputable def cnt (done : List (Visit d)) (w : List (Fin 2)) (x : Site d) (m : Mark d) : ℕ :=
  open Classical in
  1 + (match done.find? fun (v : Visit d) => decide (v.pos = x ∧ w.take (w.length - H) <+: v.addr) with
    | some v => v.bit
    | none => m.1).toNat - m.2.1.toNat

/-- The children appended. -/
def kids (ω : List (Fin 2) → Mark d) (w : List (Fin 2)) (x : Site d) (n : ℕ) : List (Entry d) :=
  (List.range n).map fun i => (w ++ [Fin.ofNat 2 i], x + (ω (w ++ [Fin.ofNat 2 i])).2.2)

lemma cnt_le (done : List (Visit d)) (w : List (Fin 2)) (x : Site d) (m : Mark d) :
    cnt H done w x m ≤ 2 := by
  unfold cnt
  have h1 : ∀ b c : Bool, 1 + b.toNat - c.toNat ≤ 2 := by decide
  split <;> exact h1 _ _

lemma keep_eq (ω : List (Fin 2) → Mark d) (done : List (Visit d)) (w : List (Fin 2)) (x : Site d)
    (rest : List (Entry d)) :
    exploreKeep Set.univ H ω (done, (w, x) :: rest)
      = (⟨w, x, (ω w).2.1⟩ :: done, rest ++ kids ω w x (cnt H done w x (ω w))) := by
  simp only [exploreKeep, kids, cnt, Set.mem_univ, decide_true, List.filter_true]
  rfl

lemma revealed_step (ω : List (Fin 2) → Mark d) (done : List (Visit d)) (w : List (Fin 2))
    (x : Site d) (rest : List (Entry d)) :
    revealed (exploreKeep Set.univ H ω (done, (w, x) :: rest))
      = revealed (done, (w, x) :: rest) ++ kids ω w x (cnt H done w x (ω w)) := by
  rw [keep_eq]
  simp [revealed, entry]

/-- What the revealed vertices satisfy after every step. -/
structure Good (ω : List (Fin 2) → Mark d) (s : Exploration d) : Prop where
  nodup : ((revealed s).map Prod.fst).Nodup
  parent : ∀ v ∈ revealed s, v.1 ≠ [] → v.1.dropLast ∈ s.1.map Visit.addr
  pos : ∀ v ∈ revealed s, v.2 = Coinc.site ω v.1
  sorted : (revealed s).Pairwise fun a b => a.1.length ≤ b.1.length
  deep : ∀ a ∈ s.2.head?, ∀ b ∈ revealed s, b.1.length ≤ a.1.length + 1

/-- The children of the first pending vertex have not been revealed. -/
lemma child_new {ω : List (Fin 2) → Mark d} {done : List (Visit d)} {w : List (Fin 2)}
    {x : Site d} {rest : List (Entry d)} (g : Good ω (done, (w, x) :: rest)) (a : Fin 2) :
    w ++ [a] ∉ (revealed (done, (w, x) :: rest)).map Prod.fst := by
  intro hm
  obtain ⟨v, hv, e⟩ := List.mem_map.1 hm
  have h1 := g.parent v hv (by rw [e]; simp)
  rw [e, List.dropLast_concat] at h1
  have h2 := g.nodup
  rw [revealed, List.map_append, List.nodup_append] at h2
  refine h2.2.2 w ?_ w (by simp) rfl
  simpa [entry, Function.comp_def] using h1

lemma good (ω : List (Fin 2) → Mark d) (j : ℕ) : Good ω (after Set.univ H j ω) := by
  induction j with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [after, revealed, Coinc.site]
  | succ j ih =>
    rw [after_succ]
    rcases e : after Set.univ H j ω with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
    · rw [e] at ih
      exact ih
    rw [e] at ih
    set n := cnt H done w x (ω w) with hn
    have hn2 : n ≤ 2 := cnt_le H done w x (ω w)
    have hR := revealed_step H ω done w x rest
    rw [← hn] at hR
    have hkid : ∀ v ∈ kids ω w x n, ∃ a : Fin 2, v = (w ++ [a], x + (ω (w ++ [a])).2.2) := by
      intro v hv
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
      exact ⟨_, rfl⟩
    have hw : (w, x) ∈ revealed (done, (w, x) :: rest) := by simp [revealed]
    have hsplit := ih.sorted
    rw [revealed, List.pairwise_append, List.pairwise_cons] at hsplit
    have hdone : (exploreKeep Set.univ H ω (done, (w, x) :: rest)).1.map Visit.addr
        = w :: done.map Visit.addr := by rw [keep_eq]; rfl
    refine ⟨?_, fun v hv h0 => ?_, fun v hv => ?_, ?_, fun a ha b hb => ?_⟩
    · rw [hR, List.map_append, List.nodup_append]
      refine ⟨ih.nodup, ?_, fun u hu u' hu' e' => ?_⟩
      · have : ∀ i < n, ∀ i' < n, Fin.ofNat 2 i = Fin.ofNat 2 i' → i = i' := by
          intro i hi i' hi' e'
          have := congrArg Fin.val e'
          simp only [Fin.val_ofNat] at this
          omega
        rw [kids, List.map_map]
        refine List.Nodup.map_on (fun i hi i' hi' e' => ?_) List.nodup_range
        rw [List.mem_range] at hi hi'
        exact this i hi i' hi' (by simpa using e')
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu'
        obtain ⟨a, rfl⟩ := hkid v hv
        exact child_new ih a ((show u = w ++ [a] from e') ▸ hu)
    · rw [hdone]
      rw [hR, List.mem_append] at hv
      rcases hv with hv | hv
      · exact List.mem_cons_of_mem _ (ih.parent v hv h0)
      · obtain ⟨a, rfl⟩ := hkid v hv
        rw [List.dropLast_concat]
        exact List.mem_cons_self ..
    · rw [hR, List.mem_append] at hv
      rcases hv with hv | hv
      · exact ih.pos v hv
      · obtain ⟨a, rfl⟩ := hkid v hv
        have hx : x = Coinc.site ω w := ih.pos _ hw
        rw [Coinc.site_snoc, ← hx]
    · rw [hR, List.pairwise_append]
      refine ⟨ih.sorted, List.pairwise_of_forall_mem_list fun a ha b hb => ?_,
        fun a ha b hb => ?_⟩
      · obtain ⟨_, rfl⟩ := hkid a ha
        obtain ⟨_, rfl⟩ := hkid b hb
        simp
      · obtain ⟨c, rfl⟩ := hkid b hb
        simpa using ih.deep (w, x) rfl a ha
    · have ha' : a ∈ rest ++ kids ω w x n := by
        rw [keep_eq, ← hn] at ha
        exact List.mem_of_head? ha
      have hwa : w.length ≤ a.1.length := by
        rcases List.mem_append.1 ha' with h1 | h1
        · exact hsplit.2.1.1 a h1
        · obtain ⟨_, rfl⟩ := hkid a h1
          simp
      rw [hR, List.mem_append] at hb
      rcases hb with hb | hb
      · exact (ih.deep (w, x) rfl b hb).trans (by simpa using hwa)
      · obtain ⟨_, rfl⟩ := hkid b hb
        simpa using hwa

end Reps
end StageB
end ArwLongrange
