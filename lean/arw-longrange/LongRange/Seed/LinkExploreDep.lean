/-
`LinkExplorePiece`: the state of the exploration with omitted steps after one step, and which bits
and steps the later steps read.
-/
import LongRange.Seed.ExploreMeasurable
import LongRange.Tree.TreeMarkPiece

open MeasureTheory ArwMonotonicity ArwLongrange.TreeMark
open scoped ENNReal

namespace ArwLongrange
namespace StageB
namespace Link

variable {d h : ℕ} {K : Set (Site d)}

/-! ## The state after one step, as a function of what is read -/

/-- The bit read at the site `x` by the word `w`, the fresh bit being `a`. -/
def memBit (h : ℕ) (done : List (Visit d)) (w : List (Fin 2)) (x : Site d) (a : Bool) : Bool :=
  match done.find? fun v => decide (v.pos = x ∧ w.take (w.length - h) <+: v.addr) with
  | some v => v.bit
  | none => a

/-- The children which are kept when `n` are born and the step to the child `i` is `y i`. -/
noncomputable def kidsK (K : Set (Site d)) (w : List (Fin 2)) (x : Site d) (n : ℕ)
    (y : Fin 2 → Site d) : List (List (Fin 2) × Site d) :=
  open Classical in
  ((List.range n).filter fun i => decide (y (Fin.ofNat 2 i) ∈ K)).map
    fun i => (w ++ [Fin.ofNat 2 i], x + y (Fin.ofNat 2 i))

/-- The state after the first word `w` has read the bits `a`, `b` and the steps `y`. -/
noncomputable def nextState (K : Set (Site d)) (h : ℕ) (done : List (Visit d)) (w : List (Fin 2))
    (x : Site d) (rest : List (List (Fin 2) × Site d)) (a b : Bool) (y : Fin 2 → Site d) :
    Exploration d :=
  (⟨w, x, b⟩ :: done, rest ++ kidsK K w x (1 + (memBit h done w x a).toNat - b.toNat) y)

lemma exploreKeep_eq_next (ω : List (Fin 2) → Mark d) (done : List (Visit d)) (w : List (Fin 2))
    (x : Site d) (rest : List (List (Fin 2) × Site d)) :
    exploreKeep K h ω (done, (w, x) :: rest)
      = nextState K h done w x rest (ω w).1 (ω w).2.1 fun i => (ω (w ++ [i])).2.2 := by
  rw [exploreKeep_cons, nextState, keptKids, kidsK, List.filter_map]
  rfl

lemma mem_kidsK {w : List (Fin 2)} {x : Site d} {n : ℕ} {y : Fin 2 → Site d}
    {q : List (Fin 2) × Site d} (hq : q ∈ kidsK K w x n y) : ∃ c : Fin 2, q.1 = w ++ [c] := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hq
  exact ⟨_, rfl⟩

/-! ## What the later steps read -/

/-- The state after `s` steps, if the waiting words have length at most `n - s`, depends on the marks
at words of length at most `n` only. -/
lemma iterate_congr_length {ω ω' : List (Fin 2) → Mark d} (n : ℕ)
    (e : ∀ w : List (Fin 2), w.length ≤ n → ω w = ω' w) (s : ℕ) (σ : Exploration d)
    (hσ : ∀ q ∈ σ.2, q.1.length + s ≤ n) :
    (exploreKeep K h ω)^[s] σ = (exploreKeep K h ω')^[s] σ := by
  induction s generalizing σ with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    obtain ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩ := σ
    · rw [exploreKeep_nil, exploreKeep_nil]
      exact ih _ (by simp)
    · have hw : w.length + (s + 1) ≤ n := hσ (w, x) List.mem_cons_self
      have h1 : ω w = ω' w := e w (by omega)
      have h2 : ∀ c : Fin 2, ω (w ++ [c]) = ω' (w ++ [c]) := fun c => e _ (by simp; omega)
      rw [exploreKeep_cons, exploreKeep_cons, keptKids_congr h1 h2, h1]
      refine ih _ fun q hq => ?_
      rcases List.mem_append.1 hq with hr | hc
      · have := hσ q (List.mem_cons_of_mem _ hr)
        omega
      · rw [length_keptKids hc]
        omega

/-- The later steps read the bits at the extensions of the waiting words, and the steps at their
strict extensions. -/
lemma iterate_congr_under {ω ω' : List (Fin 2) → Mark d} (s : ℕ) (σ : Exploration d)
    (hb : ∀ q ∈ σ.2, ∀ u, q.1 <+: u → (ω u).1 = (ω' u).1 ∧ (ω u).2.1 = (ω' u).2.1)
    (hy : ∀ q ∈ σ.2, ∀ u, q.1 <+: u → u ≠ q.1 → (ω u).2.2 = (ω' u).2.2) :
    (exploreKeep K h ω)^[s] σ = (exploreKeep K h ω')^[s] σ := by
  induction s generalizing σ with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    obtain ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩ := σ
    · rw [exploreKeep_nil, exploreKeep_nil]
      exact ih _ hb hy
    · have h1 := hb (w, x) List.mem_cons_self w (List.prefix_refl _)
      have h2 : (fun i => (ω (w ++ [i])).2.2) = fun i => (ω' (w ++ [i])).2.2 := by
        funext c
        exact hy (w, x) List.mem_cons_self _ (List.prefix_append _ _) (by simp)
      rw [exploreKeep_eq_next, exploreKeep_eq_next, h1.1, h1.2, h2]
      have key : ∀ q ∈ (nextState K h done w x rest (ω' w).1 (ω' w).2.1
          fun i => (ω' (w ++ [i])).2.2).2, ∃ q0 ∈ (w, x) :: rest, q0.1 <+: q.1 := by
        intro q hq
        rcases List.mem_append.1 hq with hr | hc
        · exact ⟨q, List.mem_cons_of_mem _ hr, List.prefix_refl _⟩
        · obtain ⟨c, hc'⟩ := mem_kidsK hc
          exact ⟨(w, x), List.mem_cons_self, hc' ▸ List.prefix_append _ _⟩
      refine ih _ (fun q hq u hu => ?_) (fun q hq u hu hne => ?_)
      · obtain ⟨q0, hq0, hp⟩ := key q hq
        exact hb q0 hq0 u (hp.trans hu)
      · obtain ⟨q0, hq0, hp⟩ := key q hq
        refine hy q0 hq0 u (hp.trans hu) fun hc => hne ?_
        subst hc
        exact hu.eq_of_length_le hp.length_le |>.symm

/-- A function of the state after `s` steps from `σ` is measurable in the marks. -/
lemma measurable_iterate {β : Type*} [MeasurableSpace β] (s : ℕ) (σ : Exploration d)
    (F : Exploration d → β) : Measurable fun ω => F ((exploreKeep K h ω)^[s] σ) := by
  refine measurable_of_dep _ ((σ.2.map fun q => q.1.length).sum + s) fun ω ω' e => ?_
  rw [iterate_congr_length _ e s σ fun q hq => ?_]
  have : q.1.length ≤ (σ.2.map fun q => q.1.length).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨q, hq, rfl⟩)
  omega

end Link
end StageB
end ArwLongrange
