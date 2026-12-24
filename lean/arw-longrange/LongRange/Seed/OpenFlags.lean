/-
A trial of a box which processes `L` vertices has few jumps of the long-jump component only with
probability at most `exp (m - (w / 4) (L - 1))`: `exp (-count + (w / 4) * vertices)` does not grow
in the mean, the kinds of the children of a processed vertex being fresh.

Text: line 165.
-/
import LongRange.StageBSeedParts
import LongRange.StepLaw
import LongRange.MarkLaws
import LongRange.Seed.LaplaceTree

open MeasureTheory ArwMonotonicity ProbabilityTheory
open scoped ENNReal

namespace ArwLongrange.StageB.Open

variable {d : ℕ}

/-- A function of finitely many coordinates of a countable alphabet is measurable. -/
lemma measurable_of_coords {ι κ β : Type*} [Countable κ] [Nonempty κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [MeasurableSpace β] (A : Finset ι) (f : (ι → κ) → β)
    (h : ∀ ω ω' : ι → κ, (∀ a ∈ A, ω a = ω' a) → f ω = f ω') : Measurable f := by
  classical
  let ext : (A → κ) → ι → κ := fun v a => if ha : a ∈ A then v ⟨a, ha⟩ else Classical.arbitrary κ
  have e : f = (fun v => f (ext v)) ∘ fun ω (a : A) => ω a := by
    funext ω
    exact h _ _ fun a ha => by simp [ext, ha]
  rw [e]
  exact (Measurable.of_discrete (f := fun v => f (ext v))).comp
    (Measurable.of_eval fun a : A => measurable_pi_apply (a : ι))

/-- Functions of disjoint sets of coordinates are independent. -/
lemma lintegral_coords_mul {ι κ : Type*} [Countable κ] [Nonempty κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (ν : Measure κ) [IsProbabilityMeasure ν] (A T : Finset ι)
    (hAT : Disjoint A T) (f g : (ι → κ) → ℝ≥0∞)
    (hf : ∀ ω ω' : ι → κ, (∀ a ∈ A, ω a = ω' a) → f ω = f ω')
    (hg : ∀ ω ω' : ι → κ, (∀ a ∈ T, ω a = ω' a) → g ω = g ω') :
    ∫⁻ ω, f ω * g ω ∂Measure.infinitePi (fun _ : ι => ν)
      = (∫⁻ ω, f ω ∂Measure.infinitePi (fun _ : ι => ν))
        * ∫⁻ ω, g ω ∂Measure.infinitePi (fun _ : ι => ν) := by
  classical
  have hind : iIndepFun (fun (i : ι) (ω : ι → κ) => ω i) (Measure.infinitePi fun _ : ι => ν) :=
    iIndepFun_infinitePi (P := fun _ : ι => ν) (X := fun _ => id) fun _ => measurable_id
  have h2 := hind.indepFun_finset A T hAT fun i => measurable_pi_apply i
  let ext : (S : Finset ι) → (S → κ) → ι → κ :=
    fun S v a => if ha : a ∈ S then v ⟨a, ha⟩ else Classical.arbitrary κ
  have h3 := h2.comp (φ := fun v => f (ext A v)) (ψ := fun v => g (ext T v))
    Measurable.of_discrete Measurable.of_discrete
  have ef : ((fun v => f (ext A v)) ∘ fun (ω : ι → κ) (a : A) => ω a) = f := by
    funext ω
    exact hf _ _ fun a ha => by simp [ext, ha]
  have eg : ((fun v => g (ext T v)) ∘ fun (ω : ι → κ) (a : T) => ω a) = g := by
    funext ω
    exact hg _ _ fun a ha => by simp [ext, ha]
  rw [ef, eg] at h3
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (measurable_of_coords A f hf)
    (measurable_of_coords T g hg) h3

/-! ## The addresses which a trial has read -/

/-- The root and the children of the processed vertices. -/
def seen (done : List (Visit d)) : Finset (List (Fin 2)) :=
  insert [] (done.flatMap fun v => [v.addr ++ [0], v.addr ++ [1]]).toFinset

/-- The addresses of the processed and of the pending vertices are distinct and have been seen. -/
def Good (t : Exploration d) : Prop :=
  (t.1.map Visit.addr ++ t.2.map Prod.fst).Nodup ∧
    ∀ a ∈ t.1.map Visit.addr ++ t.2.map Prod.fst, a = [] ∨ ∃ v ∈ t.1, ∃ i : Fin 2, a = v.addr ++ [i]

lemma mem_seen {done : List (Visit d)} {a : List (Fin 2)} :
    a ∈ seen done ↔ a = [] ∨ ∃ v ∈ done, ∃ i : Fin 2, a = v.addr ++ [i] := by
  simp only [seen, Finset.mem_insert, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, Fin.exists_fin_two]

lemma seen_mono (v : Visit d) (done : List (Visit d)) : seen done ⊆ seen (v :: done) := by
  intro a ha
  rcases mem_seen.1 ha with h | ⟨u, hu, hi⟩
  · exact mem_seen.2 (Or.inl h)
  · exact mem_seen.2 (Or.inr ⟨u, List.mem_cons_of_mem _ hu, hi⟩)

/-- The number of children of the vertex `w` at the site `x`. -/
def number (ω : List (Fin 2) → BoxMark d) (done : List (Visit d)) (w : List (Fin 2)) (x : Site d) :
    ℕ :=
  1 + (match done.find? (fun v : Visit d => decide (v.pos = x)) with
    | some v => v.bit
    | none => if w = [] then false else (ω w).1).toNat - (ω w).2.1.toNat

def children (w : List (Fin 2)) (n : ℕ) : List (List (Fin 2)) :=
  (List.range n).map fun i => w ++ [Fin.ofNat 2 i]

lemma boxStep_cons (ω : List (Fin 2) → BoxMark d) (done w x rest c) :
    boxStep ω ((done, (w, x) :: rest), c)
      = ((⟨w, x, (ω w).2.1⟩ :: done,
          rest ++ ((children w (number ω done w x)).filter fun a => decide ((ω a).2.2.1 = 0)).map
            fun a => (a, x + (ω a).2.2.2)),
        c + ((children w (number ω done w x)).filter fun a => decide ((ω a).2.2.1 = 1)).length) := rfl

lemma number_le (ω : List (Fin 2) → BoxMark d) (done w x) : number ω done w x ≤ 2 := by
  have h := Bool.toNat_le (match done.find? (fun v : Visit d => decide (v.pos = x)) with
    | some v => v.bit
    | none => if w = [] then false else (ω w).1)
  unfold number
  omega

lemma children_nodup {w : List (Fin 2)} {n : ℕ} (hn : n ≤ 2) : (children w n).Nodup := by
  have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp [children, List.range_succ]

lemma mem_children {w a : List (Fin 2)} {n : ℕ} (h : a ∈ children w n) :
    ∃ i : Fin 2, a = w ++ [i] := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
  exact ⟨_, rfl⟩

/-- A child of a pending vertex has not been met. -/
lemma child_fresh {done w x rest} (hg : Good (d := d) (done, (w, x) :: rest)) (i : Fin 2) :
    w ++ [i] ∉ seen done ∧ w ++ [i] ∉ done.map Visit.addr ++ ((w, x) :: rest).map Prod.fst := by
  have hw : w ∉ done.map Visit.addr := fun h =>
    (List.nodup_append.1 hg.1).2.2 w h w (by simp) rfl
  have h1 : w ++ [i] ∉ seen done := fun h => by
    rcases mem_seen.1 h with h | ⟨v, hv, j, e⟩
    · simp at h
    · obtain ⟨e1, -⟩ := List.append_inj' e rfl
      exact hw (List.mem_map.2 ⟨v, hv, e1.symm⟩)
  exact ⟨h1, fun h => h1 (mem_seen.2 (hg.2 _ h))⟩

lemma good_step (ω : List (Fin 2) → BoxMark d) (s : Exploration d × ℕ) (hg : Good s.1) :
    Good (boxStep ω s).1 := by
  obtain ⟨⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩, c⟩ := s
  · exact hg
  rw [boxStep_cons]
  set L := (children w (number ω done w x)).filter fun a => decide ((ω a).2.2.1 = 0) with hL
  have hLn : L.Nodup := (children_nodup (number_le _ _ _ _)).filter _
  have hLm : ∀ a ∈ L, ∃ i : Fin 2, a = w ++ [i] := fun a ha =>
    mem_children (List.mem_of_mem_filter ha)
  have e : (rest ++ L.map fun a => (a, x + (ω a).2.2.2)).map Prod.fst = rest.map Prod.fst ++ L := by
    simp [Function.comp_def]
  have hperm : (List.map Visit.addr (⟨w, x, (ω w).2.1⟩ :: done) ++ (rest.map Prod.fst ++ L)).Perm
      ((done.map Visit.addr ++ ((w, x) :: rest).map Prod.fst) ++ L) := by
    simp only [List.map_cons, List.cons_append, List.append_assoc]
    exact List.perm_middle.symm
  constructor
  · rw [e, hperm.nodup_iff, List.nodup_append]
    refine ⟨hg.1, hLn, fun a ha b hb hab => ?_⟩
    obtain ⟨i, rfl⟩ := hLm b hb
    exact (child_fresh hg i).2 (hab ▸ ha)
  · intro a ha
    rw [e] at ha
    rcases List.mem_append.1 (hperm.mem_iff.1 ha) with h | h
    · exact (hg.2 a h).imp_right fun ⟨v, hv, h'⟩ => ⟨v, List.mem_cons_of_mem _ hv, h'⟩
    · obtain ⟨i, rfl⟩ := hLm a h
      exact Or.inr ⟨_, List.mem_cons_self .., i, rfl⟩

/-- The state of the trial after `n` steps. -/
def state (ω : List (Fin 2) → BoxMark d) (n : ℕ) : Exploration d × ℕ :=
  (boxStep ω)^[n] (([], [([], 0)]), 0)

lemma state_succ (ω : List (Fin 2) → BoxMark d) (n : ℕ) :
    state ω (n + 1) = boxStep ω (state ω n) :=
  Function.iterate_succ_apply' ..

lemma good_state (ω : List (Fin 2) → BoxMark d) (n : ℕ) : Good (state ω n).1 := by
  induction n with
  | zero => simp [state, Good]
  | succ n ih =>
    rw [state_succ]
    exact good_step ω _ ih

lemma seen_step (ω : List (Fin 2) → BoxMark d) (s : Exploration d × ℕ) :
    seen s.1.1 ⊆ seen (boxStep ω s).1.1 := by
  obtain ⟨⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩, c⟩ := s
  · exact Finset.Subset.rfl
  · exact seen_mono _ _

/-- The state depends only on the marks at the addresses seen. -/
lemma state_congr (ω ω' : List (Fin 2) → BoxMark d) (n : ℕ)
    (h : ∀ a ∈ seen (state ω n).1.1, ω a = ω' a) : state ω' n = state ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsub : seen (state ω n).1.1 ⊆ seen (state ω (n + 1)).1.1 := by
      rw [state_succ]
      exact seen_step _ _
    have e := ih fun a ha => h a (hsub ha)
    have hg := good_state ω n
    rw [state_succ, e, state_succ]
    rw [state_succ] at h
    revert h hg
    generalize state ω n = s
    obtain ⟨⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩, c⟩ := s
    · exact fun _ _ => rfl
    intro h hg
    rw [boxStep_cons] at h
    have hw : ω w = ω' w :=
      h w (seen_mono _ _ (mem_seen.2 (hg.2 w (by simp))))
    have hch : ∀ a ∈ children w (number ω done w x), ω a = ω' a := fun a ha => by
      obtain ⟨i, rfl⟩ := mem_children ha
      exact h _ (mem_seen.2 (Or.inr ⟨_, List.mem_cons_self .., i, rfl⟩))
    have hn : number ω' done w x = number ω done w x := by
      simp only [number, hw]
    rw [boxStep_cons, boxStep_cons, hn, hw]
    have f0 : ∀ j : Fin 3,
        (children w (number ω done w x)).filter (fun a => decide ((ω' a).2.2.1 = j))
          = (children w (number ω done w x)).filter fun a => decide ((ω a).2.2.1 = j) :=
      fun j => List.filter_congr fun a ha => by rw [hch a ha]
    rw [f0, f0]
    refine Prod.ext (Prod.ext rfl (congrArg (rest ++ ·) (List.map_congr_left fun a ha => ?_))) rfl
    rw [hch a (List.mem_of_mem_filter ha)]

end ArwLongrange.StageB.Open
