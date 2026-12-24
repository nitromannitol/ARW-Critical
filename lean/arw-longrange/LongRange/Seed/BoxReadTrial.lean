import LongRange.Seed.BoxReadDefs
import LongRange.Seed.BoxTrialPiece

/-!
The trial of a box is the exploration of its fields.
-/

open MeasureTheory ArwMonotonicity

namespace ArwLongrange.StageB.BoxRead

variable {d : ℕ}

/-- A site of box `i` is at offset `x - M i`. -/
lemma offset_of_boxIndex (d k : ℕ) (α : ℝ) (i x : Site d)
    (h : boxIndex (boxSide d k α) x = i) :
    offset d k α i x = x - (boxSide d k α : ℤ) • i := by
  have hodd : Odd (boxSide d k α) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := hodd
  refine ite_eq_left fun t => ?_
  have ht := congrFun h t
  unfold boxIndex at ht
  have h2 : ((boxSide d k α / 2 : ℕ) : ℤ) = m := by
    rw [show boxSide d k α / 2 = m by omega]
  have hM : (boxSide d k α : ℤ) = 2 * m + 1 := by exact_mod_cast hm
  rw [h2] at ht
  have h0 : (0 : ℤ) < boxSide d k α := by omega
  have h3 := Int.emod_nonneg (x t + m) h0.ne'
  have h4 := Int.emod_lt_of_pos (x t + m) h0
  have h5 := Int.emod_add_mul_ediv (x t + m) (boxSide d k α)
  rw [ht] at h5
  have h6 : |x t - (boxSide d k α : ℤ) * i t| ≤ m := abs_le.2 ⟨by omega, by omega⟩
  omega

/-- The state of the field exploration which the state of the trial stands for. -/
def proj (s : Exploration d × List (Site d × Site d)) : Exploration d × List (Site d) :=
  (s.1, s.2.map Prod.fst)

/-- One step of the trial is one step of the exploration of its fields, when the vertex processed is
in the box. -/
lemma proj_trialStep (d k : ℕ) (α c : ℝ) (i e : Site d) (ζ : Source d)
    (s : Exploration d × List (Site d × Site d))
    (hs : ∀ p ∈ s.1.2, boxIndex (boxSide d k α) p.2 = i) :
    proj (trialStep d k α c i e ζ s)
      = fieldStep ((boxSide d k α : ℤ) • i + e) (srcFields d k α c i ζ).1.1
          (srcFields d k α c i ζ).1.2.1 (srcFields d k α c i ζ).1.2.2 (proj s) := by
  obtain ⟨⟨done, q⟩, l⟩ := s
  rcases q with _ | ⟨⟨w, x⟩, rest⟩
  · rfl
  have hx : offset d k α i x = x - (boxSide d k α : ℤ) • i :=
    offset_of_boxIndex d k α i x (hs (w, x) (List.mem_cons_self ..))
  set n := (done.filter fun v => decide (v.pos = x)).length with hn
  set a : Bool := if x = (boxSide d k α : ℤ) • i + e then false else ζ.1.1 x with ha
  set bits := gapBit (ζ.1.2 x) with hbits
  set old : Bool := if n = 0 then a else bits (n - 1 + a.toNat) with hold
  set new : Bool := bits (n + a.toNat) with hnew
  set first := gapCount bits a n with hfirst
  set K := fun j => (srcFields d k α c i ζ).1.2.2 x j with hK
  set out := (List.range (1 + old.toNat - new.toNat)).map fun t =>
    (w ++ [Fin.ofNat 2 t], gapDir (ζ.1.2 x) (first + t),
      stepKind d k α c (x - (boxSide d k α : ℤ) • i) (gapDir (ζ.1.2 x) (first + t))
        (ζ.2.1 x (first + t))) with hout
  have hmarks : ((List.range (1 + old.toNat - new.toNat)).map fun t =>
        (w ++ [Fin.ofNat 2 t], K (first + t)))
      = out.map fun p => (p.1, ((p.2.2.1, if p.2.2.1 = 0 then p.2.1 else 0),
          if p.2.2.1 = 1 then p.2.2.2.1 else 0)) := by
    rw [hout, List.map_map]
    refine List.map_congr_left fun t _ => ?_
    simp only [hK, srcFields, oneMark, hx, Function.comp_apply]
  have htrial : trialStep d k α c i e ζ ((done, (w, x) :: rest), l)
      = ((⟨w, x, new⟩ :: done,
          rest ++ (out.filter fun p => decide (p.2.2.1 = 0)).map fun p => (p.1, x + p.2.1)),
        l ++ (out.filter fun p => decide (p.2.2.1 = 1)).map fun p => p.2.2.2) := rfl
  have hfield : fieldStep ((boxSide d k α : ℤ) • i + e) (srcFields d k α c i ζ).1.1
        (srcFields d k α c i ζ).1.2.1 (srcFields d k α c i ζ).1.2.2
        ((done, (w, x) :: rest), l.map Prod.fst)
      = ((⟨w, x, new⟩ :: done,
          rest ++ (((List.range (1 + old.toNat - new.toNat)).map fun t =>
              (w ++ [Fin.ofNat 2 t], K (first + t))).filter
                fun p => decide (p.2.1.1 = 0)).map fun p => (p.1, x + p.2.1.2)),
        l.map Prod.fst ++ (((List.range (1 + old.toNat - new.toNat)).map fun t =>
              (w ++ [Fin.ofNat 2 t], K (first + t))).filter
                fun p => decide (p.2.1.1 = 1)).map fun p => p.2.2) := rfl
  clear_value out
  change proj (trialStep d k α c i e ζ ((done, (w, x) :: rest), l))
    = fieldStep _ _ _ _ ((done, (w, x) :: rest), l.map Prod.fst)
  rw [htrial, hfield, hmarks]
  unfold proj
  dsimp only
  simp only [List.map_append, List.filter_map, List.map_map]
  refine Prod.ext (Prod.ext rfl (congrArg (rest ++ ·) ?_)) (congrArg (l.map Prod.fst ++ ·) ?_)
  · refine List.map_congr_left fun p hp => ?_
    have h0 : p.2.2.1 = 0 := of_decide_eq_true (List.mem_filter.1 hp).2
    simp [h0]
  · refine List.map_congr_left fun p hp => ?_
    have h1 : p.2.2.1 = 1 := of_decide_eq_true (List.mem_filter.1 hp).2
    simp [h1]

theorem trial_eq_field (d k : ℕ) (α c : ℝ) (i e : Site d) (he : e ∈ central d (boxSide d k α))
    (ζ : Source d) :
    let x₀ := (boxSide d k α : ℤ) • i + e
    let F := (fieldStep x₀ (srcFields d k α c i ζ).1.1 (srcFields d k α c i ζ).1.2.1
      (srcFields d k α c i ζ).1.2.2)^[seedL d k α] (([], [([], x₀)]), [])
    (trial d k α c i e ζ).1.1.length = F.1.1.length ∧
      (trial d k α c i e ζ).2.map Prod.fst = F.2 := by
  intro x₀ F
  have key : ∀ t, t ≤ seedL d k α →
      proj ((trialStep d k α c i e ζ)^[t] (BoxLegal.start (boxSide d k α) i e))
        = (fieldStep x₀ (srcFields d k α c i ζ).1.1 (srcFields d k α c i ζ).1.2.1
            (srcFields d k α c i ζ).1.2.2)^[t] (([], [([], x₀)]), []) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih (by omega)]
      refine proj_trialStep d k α c i e ζ _ fun p hp => ?_
      exact BoxLegal.trial_local d k α c i e he ζ t (by omega) p.2
        (List.mem_append_right _ (List.mem_map_of_mem hp))
  have h : proj (trial d k α c i e ζ) = F := key _ le_rfl
  rw [← h]
  exact ⟨rfl, rfl⟩

end ArwLongrange.StageB.BoxRead
