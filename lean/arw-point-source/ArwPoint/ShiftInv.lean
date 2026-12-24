/-
Translating the sites translates the numbers of particles and the instructions: the law of the
instructions is unchanged, and the stabilization of the translated data is the translation of
the stabilization.
-/
import ArwPoint.PiecesB
import ArwDensity.MissPieces
import ArwDensity.StackProb

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

private lemma nbr_add_shift (x z : Site d) (p : Fin d × Bool) : nbr (x + z) p = nbr x p + z := by
  funext i
  simp only [nbr, Pi.add_apply, Function.update_apply]
  split_ifs
  all_goals try subst i
  all_goals ring

private lemma useInstr_shift (x z y : Site d) (m : Instr d) (η : Site d → Option ℕ) :
    useInstr d x m (fun w => η (w + z)) y = useInstr d (x + z) m η (y + z) := by
  cases m with
  | none => simp only [useInstr, Function.update_apply, add_left_inj]
  | some p => simp only [useInstr, Function.update_apply, nbr_add_shift, add_left_inj]

private lemma runList_snoc (ω : Stacks d) (l : List (Site d)) (x : Site d) :
    runList d ω (l ++ [x]) = toppleAt d ω (runList d ω l) x := by
  simp [runList, List.foldl_append]

private lemma runList_shift (z : Site d) (ω : Stacks d) (l : List (Site d)) :
    (runList d (shiftStacks z ω) l).1 = (fun w => (runList d ω (l.map (· + z))).1 (w + z)) ∧
      (runList d (shiftStacks z ω) l).2 = fun w => (runList d ω (l.map (· + z))).2 (w + z) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton l x ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [List.map_append, List.map_singleton, runList_snoc, runList_snoc]
    constructor
    · funext y
      simp only [toppleAt, h1, h2]
      exact useInstr_shift x z y _ _
    · funext y
      simp only [toppleAt, h2, Function.update_apply, add_left_inj]

private lemma legal_shift (z : Site d) (ω : Stacks d) (V : Finset (Site d)) (l : List (Site d)) :
    Legal d V (shiftStacks z ω) l ↔ Legal d (ArwDensity.shift d z V) ω (l.map (· + z)) := by
  have hmem : ∀ w : Site d, w + z ∈ ArwDensity.shift d z V ↔ w ∈ V := fun w =>
    Finset.mem_map' (Equiv.addRight z).toEmbedding
  have key : ∀ (k : ℕ) (h : k < l.length),
      (runList d (shiftStacks z ω) (l.take k)).1 l[k] =
        (runList d ω ((l.map (· + z)).take k)).1 (l[k] + z) := by
    intro k h
    rw [(runList_shift z ω (l.take k)).1, List.map_take]
  constructor
  · intro H k hk
    have hk' : k < l.length := by simpa using hk
    obtain ⟨a, b⟩ := H k hk'
    rw [List.getElem_map]
    exact ⟨(hmem _).2 a, key k hk' ▸ b⟩
  · intro H k hk
    have hk' : k < (l.map (· + z)).length := by simpa using hk
    obtain ⟨a, b⟩ := H k hk'
    rw [List.getElem_map] at a b
    exact ⟨(hmem _).1 a, (key k hk).symm ▸ b⟩

/-- The odometer of the translated data. -/
theorem odoV_translate (z : Site d) (ω : Stacks d) (V : Finset (Site d)) (x : Site d) :
    odoV d V (shiftStacks z ω) x = odoV d (ArwDensity.shift d z V) ω (x + z) := by
  have hc : ∀ l : List (Site d), (l.map (· + z)).count (x + z) = l.count x := fun l =>
    List.count_map_of_injective l (· + z) (add_left_injective z) x
  refine le_antisymm (iSup₂_le fun l hl => ?_) (iSup₂_le fun l hl => ?_)
  · exact le_iSup₂_of_le (l.map (· + z)) ((legal_shift z ω V l).1 hl) (by rw [hc])
  · have e : (l.map (· - z)).map (· + z) = l := by
      simp [Function.comp_def]
    refine le_iSup₂_of_le (l.map (· - z)) ((legal_shift z ω V _).2 (e.symm ▸ hl)) ?_
    rw [← hc, e]

private lemma shift_image_sub (z : Site d) (Q : Finset (Site d)) :
    ArwDensity.shift d z (Q.image fun y => y - z) = Q := by
  ext w
  simp [ArwDensity.shift, sub_eq_iff_eq_add]

/-- The odometer of a set of sites translated together with the data. -/
theorem odoV_image (z : Site d) (Q : Finset (Site d)) (h : Site d → ℕ)
    (ins : Site d → ℕ → Instr d) (x : Site d) :
    odoV d (Q.image fun y => y - z) (fun y => h (y + z), fun y => ins (y + z)) x
      = odoV d Q (h, ins) (x + z) := by
  have := odoV_translate z (h, ins) (Q.image fun y => y - z) x
  rwa [shift_image_sub] at this

private lemma jumpsTo_translate (z : Site d) (h : Site d → ℕ) (ins : Site d → ℕ → Instr d)
    (y x : Site d) (k : ℕ) :
    jumpsTo d (fun w => h (w + z), fun w => ins (w + z)) y x k
      = jumpsTo d (h, ins) (y + z) (x + z) k := by
  simp only [jumpsTo, nbr_add_shift, add_left_inj]

private lemma image_nbr_add (x z : Site d) :
    Finset.univ.image (nbr (x + z)) = (Finset.univ.image (nbr x)).image (· + z) := by
  rw [Finset.image_image]
  exact Finset.image_congr fun p _ => nbr_add_shift x z p

private lemma partCount_translate (z : Site d) (h : Site d → ℕ) (ins : Site d → ℕ → Instr d)
    (u : Site d → ℕ) (x : Site d) :
    partCount d (fun w => h (w + z), fun w => ins (w + z)) (fun w => u (w + z)) x
      = partCount d (h, ins) u (x + z) := by
  have hs : ∑ y ∈ Finset.univ.image (nbr (x + z)), jumpsTo d (h, ins) y (x + z) (u y)
      = ∑ y ∈ Finset.univ.image (nbr x),
          jumpsTo d (fun w => h (w + z), fun w => ins (w + z)) y x (u (y + z)) := by
    rw [image_nbr_add, Finset.sum_image fun a _ b _ e => add_right_cancel e]
    exact Finset.sum_congr rfl fun y _ => (jumpsTo_translate z h ins y x _).symm
  unfold partCount
  rw [hs]
  rfl

private lemma translate_measurePreserving (lam : ℝ) (hlam : 0 < lam) [NeZero d] (z : Site d) :
    MeasurePreserving (fun ins : Site d → ℕ → Instr d => fun y => ins (y + z))
      (instrMeasure d lam) (instrMeasure d lam) := by
  have : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) hlam
  have hm : Measurable (fun ins : Site d → ℕ → Instr d => fun y => ins (y + z)) :=
    Measurable.of_eval fun y => measurable_pi_apply (y + z)
  refine ⟨hm, ?_⟩
  have h := Measure.infinitePi_map_piCongrLeft
    (μ := fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam) (Equiv.subRight z)
  have e : (MeasurableEquiv.piCongrLeft (fun _ : Site d => ℕ → Instr d) (Equiv.subRight z) :
        (Site d → ℕ → Instr d) → Site d → ℕ → Instr d)
      = fun ins y => ins (y + z) := by
    funext ins y
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site d => ℕ → Instr d)
      (Equiv.subRight z) ins (y + z)
    simpa using this
  unfold instrMeasure
  rw [e] at h
  exact h

theorem ShiftInv_holds : ShiftInv := by
  intro d _ lam hlam z
  refine ⟨translate_measurePreserving lam hlam z, fun Q h ins x => ?_⟩
  have ho : ∀ w, odoV d (Q.image fun y => y - z) (fun y => h (y + z), fun y => ins (y + z)) w
      = odoV d Q (h, ins) (w + z) := fun w => odoV_image z Q h ins w
  refine ⟨?_, ?_, fun k => rfl⟩
  · simp only [arwModel, ho]
    rfl
  · simp only [arwModel, finalOcc, ho]
    have hp := partCount_translate z h ins (fun y => (odoV d Q (h, ins) y).toNat) x
    have hm : x ∈ Q.image (fun y => y - z) ↔ x + z ∈ Q := by
      simp [sub_eq_iff_eq_add]
    rw [hp]
    exact decide_eq_decide.2 (and_congr_left' hm)

end ArwPoint
