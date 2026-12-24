/-
Measurability of the exploration with omitted steps and of the variables read off it. The state after
`n` steps reads the marks only at words of length at most `n`, so every function of it is measurable.
-/
import LongRange.StageBSeedLink

open MeasureTheory ArwMonotonicity
open scoped ENNReal

namespace ArwLongrange
namespace StageB

variable {d h : ℕ} {K : Set (Site d)}

/-! ## One step -/

/-- The children which `exploreKeep` adds to the queue. -/
noncomputable def keptKids (K : Set (Site d)) (h : ℕ) (ω : List (Fin 2) → Mark d)
    (done : List (Visit d)) (w : List (Fin 2)) (x : Site d) : List (List (Fin 2) × Site d) :=
  open Classical in
  let old : Bool :=
    match done.find? fun v => decide (v.pos = x ∧ w.take (w.length - h) <+: v.addr) with
    | some v => v.bit
    | none => (ω w).1
  ((List.range (1 + old.toNat - (ω w).2.1.toNat)).map fun i =>
    (w ++ [Fin.ofNat 2 i], x + (ω (w ++ [Fin.ofNat 2 i])).2.2)).filter
      fun c => decide ((ω c.1).2.2 ∈ K)

lemma exploreKeep_nil (ω : List (Fin 2) → Mark d) (done : List (Visit d)) :
    exploreKeep K h ω (done, []) = (done, []) := rfl

lemma exploreKeep_cons (ω : List (Fin 2) → Mark d) (done : List (Visit d)) (w : List (Fin 2))
    (x : Site d) (rest : List (List (Fin 2) × Site d)) :
    exploreKeep K h ω (done, (w, x) :: rest)
      = (⟨w, x, (ω w).2.1⟩ :: done, rest ++ keptKids K h ω done w x) := rfl

lemma after_succ (ω : List (Fin 2) → Mark d) (n : ℕ) :
    after K h (n + 1) ω = exploreKeep K h ω (after K h n ω) :=
  Function.iterate_succ_apply' _ _ _

/-- A child which is added is the word of its parent with one letter more. -/
lemma length_keptKids {ω : List (Fin 2) → Mark d} {done : List (Visit d)} {w : List (Fin 2)}
    {x : Site d} {a : List (Fin 2) × Site d} (ha : a ∈ keptKids K h ω done w x) :
    a.1.length = w.length + 1 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 (List.mem_filter.1 ha).1
  simp

/-- The children depend on the marks of the parent and of its two children. -/
lemma keptKids_congr {ω ω' : List (Fin 2) → Mark d} {done : List (Visit d)} {w : List (Fin 2)}
    {x : Site d} (h1 : ω w = ω' w) (h2 : ∀ c : Fin 2, ω (w ++ [c]) = ω' (w ++ [c])) :
    keptKids K h ω done w x = keptKids K h ω' done w x := by
  unfold keptKids
  simp only [h1, h2]
  refine List.filter_congr fun a ha => ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha
  rw [h2 (Fin.ofNat 2 i)]

/-! ## The marks which are read -/

/-- The words waiting after `n` steps have length at most `n`. -/
lemma length_queue_keep (ω : List (Fin 2) → Mark d) (n : ℕ) :
    ∀ a ∈ (after K h n ω).2, a.1.length ≤ n := by
  induction n with
  | zero =>
    intro a ha
    simp only [after, Function.iterate_zero, id_eq, List.mem_singleton] at ha
    simp [ha]
  | succ n ih =>
    rw [after_succ]
    rcases e : after K h n ω with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
    · simp [exploreKeep_nil]
    · rw [e] at ih
      rw [exploreKeep_cons]
      intro a ha
      rcases List.mem_append.1 ha with h1 | h1
      · exact (ih a (List.mem_cons_of_mem _ h1)).trans (Nat.le_succ n)
      · rw [length_keptKids h1]
        exact Nat.succ_le_succ (ih (w, x) List.mem_cons_self)

/-- The state after `n` steps reads the marks only at words of length at most `n`. -/
lemma after_congr {ω ω' : List (Fin 2) → Mark d} (n : ℕ)
    (e : ∀ w : List (Fin 2), w.length ≤ n → ω w = ω' w) : after K h n ω = after K h n ω' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [after_succ, after_succ, ← ih fun w hw => e w (hw.trans (Nat.le_succ n))]
    have hq := length_queue_keep (K := K) (h := h) ω n
    rcases e' : after K h n ω with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
    · rfl
    · rw [e'] at hq
      have hw : w.length ≤ n := hq (w, x) List.mem_cons_self
      have h1 : ω w = ω' w := e w (hw.trans (Nat.le_succ n))
      have h2 : ∀ c : Fin 2, ω (w ++ [c]) = ω' (w ++ [c]) := fun c => e _ (by simpa using hw)
      rw [exploreKeep_cons, exploreKeep_cons, keptKids_congr h1 h2, h1]

/-! ## Measurability -/

/-- A function of the marks at words of length at most `n` is measurable. -/
lemma measurable_of_dep {β : Type*} [MeasurableSpace β] (F : (List (Fin 2) → Mark d) → β) (n : ℕ)
    (hF : ∀ ω ω', (∀ w : List (Fin 2), w.length ≤ n → ω w = ω' w) → F ω = F ω') :
    Measurable F := by
  classical
  have : Finite {w : List (Fin 2) | w.length ≤ n} := (List.finite_length_le _ n).to_subtype
  let R : (List (Fin 2) → Mark d) → ({w : List (Fin 2) | w.length ≤ n} → Mark d) :=
    fun ω w => ω w
  let E : ({w : List (Fin 2) | w.length ≤ n} → Mark d) → (List (Fin 2) → Mark d) :=
    fun g w => if hw : w.length ≤ n then g ⟨w, hw⟩ else (false, false, 0)
  have hR : Measurable R := measurable_pi_iff.2 fun w => measurable_pi_apply (w : List (Fin 2))
  have e : F = (fun g => F (E g)) ∘ R := by
    funext ω
    refine hF _ _ fun w hw => ?_
    simp only [E, R, dite_eq_left hw]
  rw [e]
  exact (Measurable.of_discrete).comp hR

/-- Every function of the state after `n` steps is measurable. -/
lemma measurable_after {β : Type*} [MeasurableSpace β] (n : ℕ) (F : Exploration d → β) :
    Measurable fun ω => F (after K h n ω) :=
  measurable_of_dep _ n fun ω ω' e => by rw [after_congr n e]

lemma measurable_rootZero : Measurable (rootZero (d := d)) := by
  refine measurable_pi_iff.2 fun w => ?_
  by_cases hw : w = []
  · subst hw
    simp only [rootZero, Function.update_self]
    exact measurable_const.prodMk (measurable_pi_apply ([] : List (Fin 2))).snd
  · simp only [rootZero, Function.update_of_ne hw]
    exact measurable_pi_apply w

lemma measurable_sizeAfter (n : ℕ) : Measurable fun ω => sizeAfter K h n ω :=
  measurable_after n fun a => a.1.length + a.2.length

lemma measurable_treeJ : Measurable fun ω => treeJ K h ω := by
  have hle : ∀ k : ℕ∞, MeasurableSet {ω : List (Fin 2) → Mark d | treeJ K h ω ≤ k} := by
    intro k
    simp only [treeJ, iSup_le_iff, Set.ofPred_forall]
    exact MeasurableSet.iInter fun n =>
      measurable_sizeAfter n (MeasurableSet.of_discrete (s := {m : ℕ | ((m - 1 : ℕ) : ℕ∞) ≤ k}))
  refine measurable_to_countable' fun k => ?_
  have e : (fun ω => treeJ K h ω) ⁻¹' {k}
      = {ω : List (Fin 2) → Mark d | treeJ K h ω ≤ k}
        \ ⋃ j ∈ {j : ℕ∞ | j < k}, {ω | treeJ K h ω ≤ j} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_iUnion, exists_prop, not_exists, not_and]
    constructor
    · rintro rfl
      exact ⟨le_rfl, fun j hj hjle => absurd (hj.trans_le hjle) (lt_irrefl _)⟩
    · rintro ⟨h1, h2⟩
      exact le_antisymm h1 (not_lt.1 fun hlt => h2 _ hlt le_rfl)
  rw [e]
  exact (hle k).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ => hle j)

/-- `J` of the tree as an extended real, as in `LinkPiece`. -/
lemma measurable_treeJ_ennreal : Measurable fun ω => (treeJ K h ω : ℝ≥0∞) :=
  (measurable_of_countable fun k : ℕ∞ => (k : ℝ≥0∞)).comp measurable_treeJ

lemma measurable_lapl (z : ℝ) : Measurable (lapl z) :=
  Measurable.ite (measurableSet_singleton ⊤) measurable_const
    (Real.measurable_exp.comp (measurable_const.mul ENNReal.measurable_toReal).neg)

/-! ## The counts by depth -/

/-- The event that the word `u` is processed at some time. -/
lemma measurableSet_processed (u : List (Fin 2)) :
    MeasurableSet {ω : List (Fin 2) → Mark d | ∃ n : ℕ, ∃ v ∈ (after K h n ω).1, v.addr = u} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n => (measurable_after n fun a => ∃ v ∈ a.1, v.addr = u).setOf

lemma measurable_levelCount (m : ℕ) : Measurable fun ω => levelCount K h ω m := by
  classical
  have e : (fun ω => levelCount K h ω m) = fun ω => ∑ w : Fin m → Fin 2,
      if ∃ n : ℕ, ∃ v ∈ (after K h n ω).1, v.addr = List.ofFn w then 1 else 0 := by
    funext ω
    rw [levelCount, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
  rw [e]
  exact Finset.measurable_sum _ fun w _ =>
    Measurable.ite (measurableSet_processed _) measurable_const measurable_const

end StageB
end ArwLongrange
