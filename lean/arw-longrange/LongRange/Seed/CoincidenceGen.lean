/-
The exploration with omitted steps, one generation at a time (line 144). The queue after the
generations below `j` is generation `j`; its vertices have depth `j`, and it reads only the marks at
addresses of length at most `j`.
-/
import LongRange.StageBSeedParts

open MeasureTheory Filter ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Coinc

variable {d : ℕ} (K : Set (Site d)) (h : ℕ)

/-- A vertex of the queue: its address and its site. -/
abbrev Entry (d : ℕ) := List (Fin 2) × Site d

/-- The exploration when the generations below `j` have been processed. -/
noncomputable def gen (ω : List (Fin 2) → Mark d) : ℕ → Exploration d
  | 0 => ([], [([], 0)])
  | j + 1 => (exploreKeep K h ω)^[(gen ω j).2.length] (gen ω j)

/-- A processed vertex, without its bit. -/
def entry (v : Visit d) : Entry d := (v.addr, v.pos)

/-- The site of the address `w`: the sum of the steps along it. -/
def site (ω : List (Fin 2) → Mark d) (w : List (Fin 2)) : Site d :=
  ∑ l ∈ Finset.range w.length, (ω (w.take (l + 1))).2.2

lemma site_snoc (ω : List (Fin 2) → Mark d) (w : List (Fin 2)) (a : Fin 2) :
    site ω (w ++ [a]) = site ω w + (ω (w ++ [a])).2.2 := by
  unfold site
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [List.take_append_of_le_length (by omega)]
  · rw [List.take_of_length_le (by simp)]

/-- One step: the first vertex of the queue is processed and its children are appended. -/
lemma explore_cons (ω : List (Fin 2) → Mark d) (D : List (Visit d)) (e : Entry d)
    (rest : List (Entry d)) :
    ∃ (b : Bool) (kids : List (Entry d)),
      exploreKeep K h ω (D, e :: rest) = (⟨e.1, e.2, b⟩ :: D, rest ++ kids) ∧
      ∀ c ∈ kids, ∃ a : Fin 2, c = (e.1 ++ [a], e.2 + (ω (e.1 ++ [a])).2.2) := by
  obtain ⟨w, x⟩ := e
  refine ⟨_, _, rfl, fun c hc => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hc).1
  exact ⟨Fin.ofNat 2 i, rfl⟩

/-- Processing a whole block of the queue. -/
lemma explore_block (ω : List (Fin 2) → Mark d) (q : List (Entry d)) :
    ∀ (D : List (Visit d)) (rest : List (Entry d)), ∃ (new : List (Visit d))
      (kids : List (Entry d)),
      (exploreKeep K h ω)^[q.length] (D, q ++ rest) = (new ++ D, rest ++ kids) ∧
      new.map entry = q.reverse ∧
      ∀ c ∈ kids, ∃ e ∈ q, ∃ a : Fin 2, c = (e.1 ++ [a], e.2 + (ω (e.1 ++ [a])).2.2) := by
  induction q with
  | nil => exact fun D rest => ⟨[], [], by simp, rfl, by simp⟩
  | cons e q ih =>
    intro D rest
    obtain ⟨b, k1, h1, hk1⟩ := explore_cons K h ω D e (q ++ rest)
    obtain ⟨new, k2, h2, hn, hk2⟩ := ih (⟨e.1, e.2, b⟩ :: D) (rest ++ k1)
    refine ⟨new ++ [⟨e.1, e.2, b⟩], k1 ++ k2, ?_, ?_, fun c hc => ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, List.cons_append, h1,
        List.append_assoc q, h2]
      simp
    · simp [hn, entry]
    · rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨a, ha⟩ := hk1 c hc
        exact ⟨e, List.mem_cons_self .., a, ha⟩
      · obtain ⟨e', he', a, ha⟩ := hk2 c hc
        exact ⟨e', List.mem_cons_of_mem _ he', a, ha⟩

/-- Generation `j + 1` from generation `j`. -/
lemma gen_succ (ω : List (Fin 2) → Mark d) (j : ℕ) :
    (gen K h ω (j + 1)).1.map entry
        = (gen K h ω j).2.reverse ++ (gen K h ω j).1.map entry ∧
      ∀ c ∈ (gen K h ω (j + 1)).2, ∃ e ∈ (gen K h ω j).2, ∃ a : Fin 2,
        c = (e.1 ++ [a], e.2 + (ω (e.1 ++ [a])).2.2) := by
  obtain ⟨new, kids, h1, h2, h3⟩ :=
    explore_block K h ω (gen K h ω j).2 (gen K h ω j).1 []
  rw [List.append_nil, List.nil_append] at h1
  have e : gen K h ω (j + 1) = (new ++ (gen K h ω j).1, kids) := h1
  rw [e]
  exact ⟨by rw [List.map_append, h2], h3⟩

/-- Every vertex of generation `j` has depth `j`, sits at the end of its path, and has its
ancestors in the earlier generations. -/
lemma gen_queue (ω : List (Fin 2) → Mark d) (j : ℕ) :
    ∀ c ∈ (gen K h ω j).2, c.1.length = j ∧ c.2 = site ω c.1 ∧
      ∀ l ≤ j, ∃ c' ∈ (gen K h ω l).2, c'.1 = c.1.take l := by
  induction j with
  | zero =>
    intro c hc
    obtain rfl : c = ([], 0) := by simpa [gen] using hc
    refine ⟨rfl, by simp [site], fun l hl => ?_⟩
    obtain rfl : l = 0 := by omega
    exact ⟨([], 0), by simp [gen], rfl⟩
  | succ j ih =>
    intro c hc
    obtain ⟨e, he, a, rfl⟩ := (gen_succ K h ω j).2 c hc
    obtain ⟨h1, h2, h3⟩ := ih e he
    have hlen : (e.1 ++ [a]).length = j + 1 := by simp [h1]
    refine ⟨hlen, by rw [site_snoc, h2], fun l hl => ?_⟩
    rcases Nat.lt_or_ge l (j + 1) with hl' | hl'
    · obtain ⟨c', hc', e'⟩ := h3 l (by omega)
      refine ⟨c', hc', ?_⟩
      rw [e', List.take_append_of_le_length (by omega)]
    · obtain rfl : l = j + 1 := by omega
      exact ⟨_, hc, (List.take_of_length_le hlen.le).symm⟩

/-- Generation `j` reads only the marks at addresses of length at most `j`. -/
lemma gen_congr (ω ω' : List (Fin 2) → Mark d) (j : ℕ)
    (hw : ∀ w : List (Fin 2), w.length ≤ j → ω w = ω' w) : gen K h ω j = gen K h ω' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e := ih fun w hl => hw w (by omega)
    have block : ∀ (q : List (Entry d)) (D : List (Visit d)) (rest : List (Entry d)),
        (∀ c ∈ q, c.1.length = j) →
        (exploreKeep K h ω)^[q.length] (D, q ++ rest)
          = (exploreKeep K h ω')^[q.length] (D, q ++ rest) := by
      intro q
      induction q with
      | nil => exact fun _ _ _ => rfl
      | cons c q ihq =>
        intro D rest hq
        have hc := hq c (List.mem_cons_self ..)
        have one : exploreKeep K h ω (D, c :: (q ++ rest))
            = exploreKeep K h ω' (D, c :: (q ++ rest)) := by
          obtain ⟨w, x⟩ := c
          replace hc : w.length = j := hc
          have h0 : ω w = ω' w := hw w (by omega)
          have h1 : ∀ a : Fin 2, ω (w ++ [a]) = ω' (w ++ [a]) := fun a => hw _ (by simp [hc])
          simp only [exploreKeep, h0, h1]
          refine Prod.ext rfl (congrArg (HAppend.hAppend _) (List.filter_congr fun c hc => ?_))
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
          have h2 := h1 (Fin.ofNat 2 i)
          classical
          exact congrArg (fun m : Mark d => decide (m.2.2 ∈ K)) h2
        rw [List.length_cons, Function.iterate_succ_apply, Function.iterate_succ_apply,
          List.cons_append, ← one]
        obtain ⟨b, kids, hs, -⟩ := explore_cons K h ω D c (q ++ rest)
        rw [hs, List.append_assoc]
        exact ihq _ _ fun c' hc' => hq c' (List.mem_cons_of_mem _ hc')
    change (exploreKeep K h ω)^[(gen K h ω j).2.length] (gen K h ω j)
      = (exploreKeep K h ω')^[(gen K h ω' j).2.length] (gen K h ω' j)
    rw [← e]
    have := block (gen K h ω j).2 (gen K h ω j).1 [] fun c hc => (gen_queue K h ω j c hc).1
    rwa [List.append_nil] at this

end Coinc
end StageB
end ArwLongrange
