/-
The direction of a delivery which is still in the queue of the forest was drawn with its parent.
Nothing has read it: replacing it by a fresh uniform direction does not change the law of the
state after any number of moves.
-/
import HighDimSeeded.Lower.Proofs.Shared.FreshTree

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-! ## Turning one jump -/

/-- The retained jump number `i` gets the direction `e`. -/
def turnJ (e : Fin d × Bool) : ℕ → List ((Fin d × Bool) × Bool) → List ((Fin d × Bool) × Bool)
  | _, [] => []
  | i, (a, false) :: l => (a, false) :: turnJ e i l
  | 0, (_, true) :: l => (e, true) :: l
  | i + 1, (a, true) :: l => (a, true) :: turnJ e i l

def turnOut (i : ℕ) (e : Fin d × Bool) (o : Out d) : Out d := (o.1, o.2.1, turnJ e i o.2.2)

lemma turnJ_take (e : Fin d × Bool) (l : List ((Fin d × Bool) × Bool)) (i k : ℕ) :
    turnJ e i (l.take k) = (turnJ e i l).take k := by
  induction l generalizing i k with
  | nil => simp [turnJ]
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    cases k with
    | zero => simp [turnJ]
    | succ k =>
      cases b
      · simp [turnJ, ih]
      · cases i <;> simp [turnJ, ih]

lemma targets_turnOut (y : Torus d n) (i : ℕ) (e : Fin d × Bool) (o : Out d) :
    targets y (turnOut i e o) = (targets y o).set i (tstep y e) := by
  unfold targets turnOut
  simp only
  generalize o.2.2 = l
  induction l generalizing i with
  | nil => simp [turnJ]
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    cases b
    · simpa [turnJ] using ih i
    · cases i with
      | zero => simp [turnJ]
      | succ i => simp [turnJ, ih]

/-! ## Turning one pending delivery of a state -/

/-- The name of the parent. -/
def parW (w : Vtx) : Vtx := (w.1, w.2.dropLast)

/-- The number among the children. -/
def idxW (w : Vtx) : ℕ := w.2.getLast?.getD 0

lemma parW_append (t : ℕ) (a : List ℕ) (i : ℕ) : parW (t, a ++ [i]) = (t, a) := by
  simp [parW]

lemma idxW_append (t : ℕ) (a : List ℕ) (i : ℕ) : idxW (t, a ++ [i]) = i := by
  simp [idxW]

/-- The record with the name of the parent of `w` gets the direction `e` for the child `w`. -/
def turnRec (w : Vtx) (e : Fin d × Bool) (q : Rec d n) : Rec d n :=
  if q.2.1 = parW w then (q.1, q.2.1, turnOut (idxW w) e q.2.2) else q

/-- The queue entry named `w` moves to the neighbour of the parent in direction `e`. -/
def turnQ (w : Vtx) (e : Fin d × Bool) (recs : List (Rec d n)) (x : Torus d n × Vtx) :
    Torus d n × Vtx :=
  if x.2 = w then
    ((recs.find? fun q => decide (q.2.1 = parW w)).elim x.1 fun q => tstep q.1 e, x.2)
  else x

/-- The delivery named `w` is in the queue and is not a root. -/
def Pend (w : Vtx) (P : Exp d n × List (Rec d n)) : Prop :=
  w.2 ≠ [] ∧ ∃ x ∈ P.1.queue, x.2 = w

instance (w : Vtx) (P : Exp d n × List (Rec d n)) : Decidable (Pend w P) := by
  unfold Pend; infer_instance

/-- Redirect the pending delivery named `w`. -/
def turn (w : Vtx) (e : Fin d × Bool) (P : Exp d n × List (Rec d n)) :
    Exp d n × List (Rec d n) :=
  if Pend w P then
    ({ P.1 with queue := P.1.queue.map (turnQ w e P.2) }, P.2.map (turnRec w e))
  else P

lemma turnRec_name (w : Vtx) (e : Fin d × Bool) (q : Rec d n) : (turnRec w e q).2.1 = q.2.1 := by
  unfold turnRec; split_ifs <;> rfl

lemma turnRec_site (w : Vtx) (e : Fin d × Bool) (q : Rec d n) : (turnRec w e q).1 = q.1 := by
  unfold turnRec; split_ifs <;> rfl

lemma turnQ_name (w : Vtx) (e : Fin d × Bool) (recs : List (Rec d n)) (x : Torus d n × Vtx) :
    (turnQ w e recs x).2 = x.2 := by
  unfold turnQ; split_ifs <;> rfl

lemma turnQ_of_ne (w : Vtx) (e : Fin d × Bool) (recs : List (Rec d n)) (x : Torus d n × Vtx)
    (h : x.2 ≠ w) : turnQ w e recs x = x := by
  simp [turnQ, h]

lemma turn_of_not (w : Vtx) (e : Fin d × Bool) (P : Exp d n × List (Rec d n))
    (h : ¬ Pend w P) : turn w e P = P := ite_eq_right h

private lemma turnJ_turnJ (e e' : Fin d × Bool) (l : List ((Fin d × Bool) × Bool)) (i : ℕ) :
    turnJ e i (turnJ e' i l) = turnJ e i l := by
  induction l generalizing i with
  | nil => simp [turnJ]
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    cases b
    · simp [turnJ, ih]
    · cases i <;> simp [turnJ, ih]

private lemma turn_turn (w : Vtx) (e e' : Fin d × Bool) (P : Exp d n × List (Rec d n)) :
    turn w e (turn w e' P) = turn w e P := by
  by_cases h : Pend w P
  swap
  · rw [turn_of_not w e' P h]
  have h1 : turn w e' P
      = ({ P.1 with queue := P.1.queue.map (turnQ w e' P.2) }, P.2.map (turnRec w e')) :=
    ite_eq_left h
  have h' : Pend w (turn w e' P) := by
    obtain ⟨hne, x, hx, hxw⟩ := h
    refine ⟨hne, turnQ w e' P.2 x, ?_, by rw [turnQ_name, hxw]⟩
    rw [h1]
    exact List.mem_map_of_mem hx
  have h2 : turn w e (turn w e' P)
      = ({ (turn w e' P).1 with
            queue := (turn w e' P).1.queue.map (turnQ w e (turn w e' P).2) },
          (turn w e' P).2.map (turnRec w e)) := ite_eq_left h'
  have h3 : turn w e P
      = ({ P.1 with queue := P.1.queue.map (turnQ w e P.2) }, P.2.map (turnRec w e)) :=
          ite_eq_left h
  have hrec : ∀ q : Rec d n, turnRec w e (turnRec w e' q) = turnRec w e q := by
    intro q
    unfold turnRec
    by_cases hq : q.2.1 = parW w
    · simp [hq, turnOut, turnJ_turnJ]
    · simp [hq]
  have hfind : ∀ l : List (Rec d n),
      (l.map (turnRec w e')).find? (fun q => decide (q.2.1 = parW w))
        = (l.find? fun q => decide (q.2.1 = parW w)).map (turnRec w e') := by
    intro l
    rw [List.find?_map]
    congr 1
    refine congrArg (fun f => List.find? f l) (funext fun q => ?_)
    simp [turnRec_name]
  have hq : ∀ x, turnQ w e (P.2.map (turnRec w e')) (turnQ w e' P.2 x) = turnQ w e P.2 x := by
    intro x
    by_cases hx : x.2 = w
    · unfold turnQ
      simp only [hx, ite_true, hfind]
      generalize P.2.find? (fun q => decide (q.2.1 = parW w)) = o
      cases o <;> simp [turnRec_site]
    · rw [turnQ_of_ne w e' _ x hx, turnQ_of_ne w e _ x hx, turnQ_of_ne w e _ x hx]
  rw [h2, h3, h1]
  simp only [List.map_map]
  congr 1
  · congr 1
    exact List.map_congr_left fun x _ => hq x
  · exact List.map_congr_left fun q _ => hrec q

/-! ## What the reachable states satisfy -/

/-- Every queued delivery with a parent is a retained jump of a record; names are distinct; the
deferred deliveries have no parent. -/
structure QueueInv (P : Exp d n × List (Rec d n)) : Prop where
  par : ∀ x ∈ P.1.queue, x.2.2 ≠ [] →
    ∃ q ∈ P.2, q.2.1 = parW x.2 ∧ (targets q.1 q.2.2)[idxW x.2]? = some x.1
  nodup : ((P.1.queue.map Prod.snd).filter fun w => decide (w.2 ≠ [])).Nodup
  deferred : P.1.forest = false → ∀ x ∈ P.1.queue, x.2.2 = []

lemma queueInv_start (α : Torus d n →₀ ℕ) : QueueInv (dstart α) :=
  ⟨fun x hx => by simp [dstart, Exp.start] at hx, by simp [dstart, Exp.start],
    fun _ x hx => by simp [dstart, Exp.start] at hx⟩

/-- A list of roots satisfies the invariant. -/
private lemma queueInv_roots {P : Exp d n × List (Rec d n)}
    (h : ∀ x ∈ P.1.queue, x.2.2 = []) : QueueInv P := by
  refine ⟨fun x hx hne => absurd (h x hx) hne, ?_, fun _ => h⟩
  have : (P.1.queue.map Prod.snd).filter (fun w => decide (w.2 ≠ [])) = [] := by
    rw [List.filter_eq_nil_iff]
    intro w hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    simp [h x hx]
  rw [this]
  exact List.nodup_nil

/-- The invariant is kept by one move, if the names of the new records are distinct. -/
lemma queueInv_step (g : ℕ → Drw d) (H : ℕ) (P : Exp d n × List (Rec d n)) (I : QueueInv P)
    (hnd : ((dstep g H P).2.map fun q => q.2.1).Nodup) : QueueInv (dstep g H P) := by
  classical
  rcases hq : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
  · by_cases hf : P.1.forest = true
    · refine queueInv_roots ?_
      simp only [dstep, hq, ite_eq_left hf]
      intro x hx
      obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
      rfl
    · by_cases hb : P.1.bdry = []
      · have : dstep g H P = P := by simp only [dstep, hq, ite_eq_right hf, ite_eq_left hb]
        rw [this]; exact I
      · refine queueInv_roots ?_
        simp only [dstep, hq, ite_eq_right hf, ite_eq_right hb]
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
        simp
  · have hrest : ∀ x ∈ rest, x ∈ P.1.queue := fun x hx => by
      rw [hq]; exact List.mem_cons_of_mem _ hx
    have hndrest : ((rest.map Prod.snd).filter fun w => decide (w.2 ≠ [])).Nodup := by
      refine I.nodup.sublist (List.Sublist.filter _ ?_)
      rw [hq]
      exact (List.sublist_cons_self _ _).map _
    by_cases hf : P.1.forest = true
    · by_cases ha : P.1.accepts H y w
      · set o := dout g P.1 y with ho
        have hP2 : (dstep g H P).2 = P.2 ++ [(y, w, o)] := by
          simp only [dstep, hq, ite_eq_left hf, ite_eq_left ha, ho]
        have hQ : (dstep g H P).1.queue
            = rest ++ (targets y o).mapIdx fun i z => (z, (w.1, w.2 ++ [i])) := by
          simp only [dstep, hq, ite_eq_left hf, ite_eq_left ha, ho]
        have hF : (dstep g H P).1.forest = true := by
          simp only [dstep, hq, ite_eq_left hf, ite_eq_left ha]
          exact hf
        have hw : w ∉ P.2.map fun q => q.2.1 := by
          rw [hP2, List.map_append, List.nodup_append] at hnd
          exact fun h => hnd.2.2 w h w (by simp) rfl
        refine ⟨fun x hx hne => ?_, ?_, fun h => absurd hF (by simp [h])⟩
        · rw [hQ, List.mem_append] at hx
          rw [hP2]
          rcases hx with hx | hx
          · obtain ⟨q, hq', h1, h2⟩ := I.par x (hrest x hx) hne
            exact ⟨q, List.mem_append_left _ hq', h1, h2⟩
          · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hx
            refine ⟨(y, w, o), by simp, ?_, ?_⟩
            · simp [parW_append]
            · simp [idxW_append, hi]
        · rw [hQ, List.map_append, List.filter_append, List.nodup_append]
          refine ⟨hndrest, ?_, fun a ha' b hb hab => ?_⟩
          · refine List.Nodup.filter _ ?_
            rw [List.nodup_iff_injective_get]
            intro i j hij
            simp only [List.get_eq_getElem, List.getElem_map, List.getElem_mapIdx,
              Prod.mk.injEq, true_and, List.append_cancel_left_eq, List.cons.injEq,
              and_true] at hij
            exact Fin.ext hij
          · subst hab
            obtain ⟨ha1, ha2⟩ := List.mem_filter.1 ha'
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha1
            obtain ⟨hb1, _⟩ := List.mem_filter.1 hb
            obtain ⟨x', hx', hxx⟩ := List.mem_map.1 hb1
            obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hx'
            obtain ⟨q, hq', h1, _⟩ := I.par x (hrest x hx) (by simpa using ha2)
            rw [← hxx, parW_append] at h1
            exact hw (List.mem_map.2 ⟨q, hq', h1⟩)
      · have hP2 : (dstep g H P).2 = P.2 := by
          simp only [dstep, hq, ite_eq_left hf, ite_eq_right ha]
        have hQ : (dstep g H P).1.queue = rest := by
          simp only [dstep, hq, ite_eq_left hf, ite_eq_right ha]
        have hF : (dstep g H P).1.forest = true := by
          simp only [dstep, hq, ite_eq_left hf, ite_eq_right ha]
          exact hf
        refine ⟨?_, by rw [hQ]; exact hndrest, fun h => absurd hF (by simp [h])⟩
        rw [hQ, hP2]
        exact fun x hx => I.par x (hrest x hx)
    · have hf' : P.1.forest = false := by simpa using hf
      have hw : w.2 = [] := I.deferred hf' (y, w) (by rw [hq]; exact List.mem_cons_self ..)
      refine queueInv_roots fun x hx => ?_
      simp only [dstep, hq, ite_eq_right hf, List.mem_append, List.mem_map] at hx
      rcases hx with hx | ⟨z, _, rfl⟩
      · exact I.deferred hf' x (hrest x hx)
      · exact hw

lemma queueInv_stateN (hR : RecordStmt) (α : Torus d n →₀ ℕ) (H : ℕ) (hH : 1 ≤ H)
    (g : ℕ → Drw d) (N : ℕ) : QueueInv (stateN α H N g) := by
  induction N with
  | zero => exact queueInv_start α
  | succ N ih =>
    have h := (hR d n α H hH g (N + 1)).2.2.1
    rw [stateN_succ]
    refine queueInv_step g H _ ih ?_
    change ((stateN α H (N + 1) g).2.map fun q => q.2.1).Nodup at h
    rwa [stateN_succ] at h

/-! ## The jumps of a draw -/

/-- The slot of the retained jump number `i`, from the two retention bits. -/
private def jpos (i : ℕ) (b0 b1 : Bool) : Option (Fin 2) :=
  match i with
  | 0 => if b0 then some 0 else if b1 then some 1 else none
  | 1 => if b0 && b1 then some 1 else none
  | _ => none

private def turnF (i : ℕ) (e : Fin d × Bool) (f : Fin 2 → (Fin d × Bool) × Bool) :
    Fin 2 → (Fin d × Bool) × Bool :=
  (jpos i (f 0).2 (f 1).2).elim f fun j => Function.update f j (e, (f j).2)

/-- The retained jump number `i` of a draw gets the direction `e`. -/
def turnD (i : ℕ) (e : Fin d × Bool) (D : Drw d) : Drw d := (D.1, D.2.1, turnF i e D.2.2)

private lemma map_turnF (i : ℕ) (e : Fin d × Bool) (f : Fin 2 → (Fin d × Bool) × Bool) :
    (List.finRange 2).map (turnF i e f) = turnJ e i ((List.finRange 2).map f) := by
  have h2 : List.finRange 2 = [0, 1] := rfl
  rw [h2]
  simp only [List.map_cons, List.map_nil]
  unfold turnF
  rcases h0 : f 0 with ⟨a0, b0⟩
  rcases h1 : f 1 with ⟨a1, b1⟩
  rcases i with _ | _ | i <;> cases b0 <;> cases b1 <;> simp [jpos, turnJ, h0, h1]

lemma dout_turnD (i : ℕ) (e : Fin d × Bool) (D : Drw d) (E : Exp d n) (y : Torus d n) :
    dout (fun _ => turnD i e D) E y = turnOut i e (dout (fun _ => D) E y) := by
  unfold dout turnOut turnD
  simp only
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [List.map_take, turnJ_take, map_turnF]

/-! ## The law of one draw does not change -/

/-- The average over the directions. -/
noncomputable def avgE (f : Fin d × Bool → ℝ≥0∞) : ℝ≥0∞ :=
  ((2 * d : ℕ) : ℝ≥0∞)⁻¹ * ∑ e, f e

lemma avgE_const (hd : 0 < d) (c : ℝ≥0∞) : avgE (d := d) (fun _ => c) = c := by
  unfold avgE
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, ← mul_assoc, mul_comm d 2, ENNReal.inv_mul_cancel,
    one_mul]
  · exact Nat.cast_ne_zero.2 (by omega)
  · exact ENNReal.natCast_ne_top _

private lemma lintegral_avgE {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (G : Fin d × Bool → α → ℝ≥0∞) (hG : ∀ e, Measurable (G e)) :
    ∫⁻ a, avgE (fun e => G e a) ∂μ = avgE fun e => ∫⁻ a, G e a ∂μ := by
  unfold avgE
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun e _ => hG e),
    lintegral_finsetSum _ fun e _ => hG e]

private lemma avgE_comm (G : Fin d × Bool → Fin d × Bool → ℝ≥0∞) :
    (avgE fun a => avgE fun b => G a b) = avgE fun b => avgE fun a => G a b := by
  unfold avgE
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

private lemma lintegral_jump (p : ℝ) (h : (Fin d × Bool) × Bool → ℝ≥0∞) :
    ∫⁻ x, h x ∂((((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e).prod (coin01 p))
      = ∫⁻ b, avgE (fun e => h (e, b)) ∂coin01 p := by
  rw [lintegral_prod_symm _ (Measurable.of_discrete).aemeasurable]
  refine lintegral_congr fun b => ?_
  rw [lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_dirac, smul_eq_mul, avgE]

private lemma lintegral_two (hd : 0 < d) (p : ℝ) (i : ℕ)
    (f : (Fin 2 → (Fin d × Bool) × Bool) → ℝ≥0∞) :
    ∫⁻ x, avgE (fun e => f (turnF i e x)) ∂(Measure.pi fun _ : Fin 2 =>
        (((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e).prod (coin01 p))
      = ∫⁻ x, f x ∂(Measure.pi fun _ : Fin 2 =>
        (((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e).prod (coin01 p)) := by
  have : IsProbabilityMeasure
      (((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e) :=
    ArwHighDim.Seeded.PointBound.unif_prob hd
  set μ := (((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e).prod (coin01 p) with hμ
  have key : ∀ F : (Fin 2 → (Fin d × Bool) × Bool) → ℝ≥0∞,
      ∫⁻ x, F x ∂(Measure.pi fun _ : Fin 2 => μ)
        = ∫⁻ b0, ∫⁻ b1, avgE (fun e0 => avgE fun e1 => F ![(e0, b0), (e1, b1)])
            ∂coin01 p ∂coin01 p := by
    intro F
    have h := (measurePreserving_finTwoArrow μ).symm.lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _) F
    rw [← h, lintegral_prod _ (Measurable.of_discrete).aemeasurable, hμ, lintegral_jump]
    refine lintegral_congr fun b0 => ?_
    simp only [lintegral_jump]
    exact (lintegral_avgE _ _ fun _ => Measurable.of_discrete).symm
  rw [key, key]
  refine lintegral_congr fun b0 => lintegral_congr fun b1 => ?_
  have hsw : ∀ (G : Fin d × Bool → Fin d × Bool → Fin d × Bool → ℝ≥0∞),
      avgE (fun a => avgE fun b => avgE fun c => G a b c)
        = avgE fun c => avgE fun a => avgE fun b => G a b c := by
    intro G
    rw [show (fun a => avgE fun b => avgE fun c => G a b c)
        = fun a => avgE fun c => avgE fun b => G a b c from funext fun a => avgE_comm _]
    exact avgE_comm _
  rw [hsw]
  have h0 : ∀ e0 e1 e : Fin d × Bool,
      turnF i e ![(e0, b0), (e1, b1)]
        = (jpos i b0 b1).elim ![(e0, b0), (e1, b1)] fun j =>
            if j = 0 then ![(e, b0), (e1, b1)] else ![(e0, b0), (e, b1)] := by
    intro e0 e1 e
    unfold turnF
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases jpos i b0 b1 with _ | j
    · rfl
    · fin_cases j <;> · funext k; fin_cases k <;> simp
  simp only [h0]
  rcases jpos i b0 b1 with _ | j
  · simp only [Option.elim_none, avgE_const hd]
  · fin_cases j
    · simp only [Option.elim_some, Fin.zero_eta, ite_true, avgE_const hd]
    · simp only [Option.elim_some, Fin.mk_one, one_ne_zero, ite_false, avgE_const hd]
      exact avgE_comm _

/-- Turning a jump of one draw at random does not change its law. -/
lemma lintegral_turnD (hd : 0 < d) {lam r : ℝ} (p : ℝ) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) (f : Drw d → ℝ≥0∞) :
    ∫⁻ D, avgE (fun e => f (turnD i e D)) ∂drwOne d lam r p = ∫⁻ D, f D ∂drwOne d lam r p := by
  have := isProb_drwOne p hd hlam hr
  have : IsProbabilityMeasure
      (((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e) :=
    ArwHighDim.Seeded.PointBound.unif_prob hd
  have hc : ∀ q : ℝ, q ∈ Set.Icc (0 : ℝ) 1 → IsProbabilityMeasure (coin q) := by
    intro q hq
    have : coin01 q = coin q := by rw [coin01, min_eq_left hq.2, max_eq_right hq.1]
    rw [← this]
    infer_instance
  have h1 := hc r hr
  have h2 := hc (sOf lam) ⟨div_nonneg hlam.le (by linarith),
    (div_le_one (by linarith)).2 (by linarith)⟩
  unfold drwOne
  rw [lintegral_prod _ (Measurable.of_discrete).aemeasurable,
    lintegral_prod _ (Measurable.of_discrete).aemeasurable]
  refine lintegral_congr fun a => ?_
  rw [lintegral_prod _ (Measurable.of_discrete).aemeasurable,
    lintegral_prod _ (Measurable.of_discrete).aemeasurable]
  refine lintegral_congr fun b => ?_
  exact lintegral_two hd p i fun x => f (a, b, x)

/-! ## The law of the state does not change -/

/-- A move not at the delivery `w`, which is pending, commutes with turning it. -/
private lemma dstep_turn_pend (g : ℕ → Drw d) (H : ℕ) (P : Exp d n × List (Rec d n))
    (I : QueueInv P) (hnd : ((dstep g H P).2.map fun q => q.2.1).Nodup) (w : Vtx)
    (e : Fin d × Bool) (hw : Pend w P) (hhead : ∀ x, P.1.queue.head? = some x → x.2 ≠ w) :
    dstep g H (turn w e P) = turn w e (dstep g H P) := by
  classical
  obtain ⟨hne, x, hx, hxw⟩ := hw
  rcases hq : P.1.queue with _ | ⟨⟨y, v⟩, rest⟩
  · rw [hq] at hx; simp at hx
  have hvw : v ≠ w := hhead (y, v) (by rw [hq]; rfl)
  have hxr : x ∈ rest := by
    rw [hq, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact absurd hxw hvw
    · exact hx
  have hf : P.1.forest = true := by
    by_contra h
    exact hne (hxw ▸ I.deferred (by simpa using h) x (by rw [hq]; exact List.mem_cons_of_mem _ hxr))
  have hpar : ∃ q ∈ P.2, q.2.1 = parW w := by
    obtain ⟨q, hq1, h1, _⟩ := I.par x (by rw [hq]; exact List.mem_cons_of_mem _ hxr)
      (by rw [hxw]; exact hne)
    exact ⟨q, hq1, hxw ▸ h1⟩
  have hPw : Pend w P := ⟨hne, x, hx, hxw⟩
  have hT : turn w e P
      = ({ P.1 with queue := (y, v) :: rest.map (turnQ w e P.2) }, P.2.map (turnRec w e)) := by
    unfold turn
    rw [ite_eq_left hPw, hq, List.map_cons, turnQ_of_ne w e P.2 (y, v) hvw]
  have hmem : turnQ w e P.2 x ∈ rest.map (turnQ w e P.2) := List.mem_map_of_mem hxr
  have hacc : (turn w e P).1.accepts H y v ↔ P.1.accepts H y v := by
    rw [hT]; exact Iff.rfl
  have hout : dout g (turn w e P).1 y = dout g P.1 y := by
    rw [hT]; rfl
  have hfT : (turn w e P).1.forest = true := by rw [hT]; exact hf
  have hqT : (turn w e P).1.queue = (y, v) :: rest.map (turnQ w e P.2) := by rw [hT]
  by_cases ha : P.1.accepts H y v
  · set o := dout g P.1 y with ho
    have hP2 : (dstep g H P).2 = P.2 ++ [(y, v, o)] := by
      simp only [dstep, hq, ite_eq_left hf, ite_eq_left ha, ho]
    have hvp : v ≠ parW w := by
      intro h
      obtain ⟨q, hq1, h1⟩ := hpar
      rw [hP2, List.map_append, List.nodup_append] at hnd
      exact hnd.2.2 _ (List.mem_map.2 ⟨q, hq1, h1⟩) v (by simp) h.symm
    have hkids : ∀ z ∈ (targets y o).mapIdx (fun i z => (z, (v.1, v.2 ++ [i]))), z.2 ≠ w := by
      intro z hz h
      obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.1 hz
      exact hvp (by rw [← h, parW_append])
    have hfind : ∀ z : Torus d n × Vtx,
        turnQ w e (P.2 ++ [(y, v, o)]) z = turnQ w e P.2 z := by
      intro z
      unfold turnQ
      have : ([(y, v, o)].find? fun q => decide (q.2.1 = parW w)) = none := by
        simp [hvp]
      rw [List.find?_append, this, Option.or_none]
    have hPw' : Pend w (dstep g H P) := by
      refine ⟨hne, x, ?_, hxw⟩
      simp only [dstep, hq, ite_eq_left hf, ite_eq_left ha]
      exact List.mem_append_left _ hxr
    have e1 : turn w e (dstep g H P)
        = ({ (dstep g H P).1 with
              queue := (dstep g H P).1.queue.map (turnQ w e (dstep g H P).2) },
            (dstep g H P).2.map (turnRec w e)) := ite_eq_left hPw'
    rw [e1, hP2]
    have haT := hacc.2 ha
    have hrec : turnRec w e (y, v, o) = (y, v, o) := ite_eq_right hvp
    have hk : ((targets y o).mapIdx fun i z => (z, (v.1, v.2 ++ [i]))).map
          (turnQ w e (P.2 ++ [(y, v, o)]))
        = (targets y o).mapIdx fun i z => (z, (v.1, v.2 ++ [i])) := by
      conv_rhs => rw [← List.map_id ((targets y o).mapIdx fun i z => (z, (v.1, v.2 ++ [i])))]
      exact List.map_congr_left fun z hz => turnQ_of_ne _ _ _ _ (hkids z hz)
    have hr' : rest.map (turnQ w e (P.2 ++ [(y, v, o)])) = rest.map (turnQ w e P.2) :=
      List.map_congr_left fun z _ => hfind z
    have hQ : (dstep g H P).1.queue.map (turnQ w e (P.2 ++ [(y, v, o)]))
        = rest.map (turnQ w e P.2)
          ++ (targets y o).mapIdx fun i z => (z, (v.1, v.2 ++ [i])) := by
      rw [show (dstep g H P).1.queue
          = rest ++ (targets y o).mapIdx fun i z => (z, (v.1, v.2 ++ [i])) by
        simp only [dstep, hq, ite_eq_left hf, ite_eq_left ha, ho], List.map_append, hr', hk]
    rw [hQ, List.map_append, List.map_cons, List.map_nil, hrec]
    have l : dstep g H (turn w e P)
        = ({ (turn w e P).1 with
              conf := Function.update (turn w e P).1.conf y (if o.2.1 then none else some 0)
              cnt := Function.update (turn w e P).1.cnt y ((turn w e P).1.cnt y + 1)
              queue := rest.map (turnQ w e P.2)
                ++ (targets y o).mapIdx fun i z => (z, (v.1, v.2 ++ [i]))
              acc := (turn w e P).1.acc ++ [(y, v)] },
            (turn w e P).2 ++ [(y, v, o)]) := by
      simp only [dstep, hqT, ite_eq_left hfT, ite_eq_left haT, hout]
    rw [l, hT]
    simp only [dstep, hq, ite_eq_left hf, ite_eq_left ha, ← ho]
  · have haT := mt hacc.1 ha
    have hPw' : Pend w (dstep g H P) := by
      refine ⟨hne, x, ?_, hxw⟩
      simp only [dstep, hq, ite_eq_left hf, ite_eq_right ha]
      exact hxr
    have e1 : turn w e (dstep g H P)
        = ({ (dstep g H P).1 with
              queue := (dstep g H P).1.queue.map (turnQ w e (dstep g H P).2) },
            (dstep g H P).2.map (turnRec w e)) := ite_eq_left hPw'
    rw [e1]
    have l : dstep g H (turn w e P)
        = ({ (turn w e P).1 with
              queue := rest.map (turnQ w e P.2)
              dfr := (turn w e P).1.dfr ++ [y]
              defer := (turn w e P).1.defer + 1 },
            (turn w e P).2) := by
      simp only [dstep, hqT, ite_eq_left hfT, ite_eq_right haT]
    rw [l, hT]
    simp only [dstep, hq, ite_eq_left hf, ite_eq_right ha]

/-- A move which makes `w` pending: turning it is turning a jump of the draw. -/
private lemma dstep_turn_new (D : Drw d) (H : ℕ) (P : Exp d n × List (Rec d n))
    (I : QueueInv P) (w : Vtx) (e : Fin d × Bool) (hw : ¬ Pend w P)
    (hw' : Pend w (dstep (fun _ => D) H P))
    (hnd : ((dstep (fun _ => D) H P).2.map fun q => q.2.1).Nodup) :
    turn w e (dstep (fun _ => D) H P) = dstep (fun _ => turnD (idxW w) e D) H P := by
  classical
  have I' := queueInv_step (fun _ => D) H P I hnd
  obtain ⟨hne, x, hx, hxw⟩ := hw'
  have hold : ∀ z ∈ P.1.queue, z.2 ≠ w := fun z hz h => hw ⟨hne, z, hz, h⟩
  rcases hq : P.1.queue with _ | ⟨⟨y, v⟩, rest⟩
  · exfalso
    refine hne (hxw ▸ ?_)
    by_cases hf : P.1.forest = true
    · simp only [dstep, hq, ite_eq_left hf] at hx
      obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
      rfl
    · by_cases hb : P.1.bdry = []
      · simp [dstep, hq, hf, hb] at hx
      · simp only [dstep, hq, ite_eq_right hf, ite_eq_right hb] at hx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
        simp
  have hrest : ∀ z ∈ rest, z ∈ P.1.queue := fun z hz => by
    rw [hq]; exact List.mem_cons_of_mem _ hz
  by_cases hf : P.1.forest = true
  swap
  · exfalso
    have hf' : P.1.forest = false := by simpa using hf
    refine hne (hxw ▸ ?_)
    simp only [dstep, hq, ite_eq_right hf, List.mem_append, List.mem_map] at hx
    rcases hx with hx | ⟨z, _, rfl⟩
    · exact I.deferred hf' x (hrest x hx)
    · exact I.deferred hf' (y, v) (by rw [hq]; exact List.mem_cons_self ..)
  by_cases ha : P.1.accepts H y v
  swap
  · exfalso
    simp only [dstep, hq, ite_eq_left hf, ite_eq_right ha] at hx
    exact hold x (hrest x hx) hxw
  set o := dout (fun _ => D) P.1 y with ho
  have hP2 : (dstep (fun _ => D) H P).2 = P.2 ++ [(y, v, o)] := by
    simp only [dstep, hq, ite_eq_left hf, ite_eq_left ha, ho]
  have hQ : (dstep (fun _ => D) H P).1.queue
      = rest ++ (targets y o).mapIdx fun i z => (z, (v.1, v.2 ++ [i])) := by
    simp only [dstep, hq, ite_eq_left hf, ite_eq_left ha, ho]
  have hx' := hx
  rw [hQ, List.mem_append] at hx'
  rcases hx' with h | h
  · exact absurd hxw (hold x (hrest x h))
  obtain ⟨i, hi, hix⟩ := List.mem_mapIdx.1 h
  have hwv : w = (v.1, v.2 ++ [i]) := by rw [← hxw, ← hix]
  have hpar : parW w = v := by rw [hwv, parW_append]
  have hidx : idxW w = i := by rw [hwv, idxW_append]
  have hvP : ∀ q ∈ P.2, q.2.1 ≠ v := by
    intro q hq1 h1
    rw [hP2, List.map_append, List.nodup_append] at hnd
    exact hnd.2.2 _ (List.mem_map.2 ⟨q, hq1, h1⟩) v (by simp) rfl
  have hrec : (P.2 ++ [(y, v, o)]).map (turnRec w e) = P.2 ++ [(y, v, turnOut i e o)] := by
    rw [List.map_append, List.map_cons, List.map_nil]
    congr 1
    · conv_rhs => rw [← List.map_id P.2]
      refine List.map_congr_left fun q hq1 => ?_
      exact ite_eq_right (by rw [hpar]; exact hvP q hq1)
    · simp [turnRec, hpar, hidx]
  have hfind : (P.2 ++ [(y, v, o)]).find? (fun q => decide (q.2.1 = parW w)) = some (y, v, o) := by
    have : P.2.find? (fun q => decide (q.2.1 = parW w)) = none := by
      rw [List.find?_eq_none]
      intro q hq1
      simpa [hpar] using hvP q hq1
    rw [List.find?_append, this]
    simp [hpar]
  have hqr : rest.map (turnQ w e (P.2 ++ [(y, v, o)])) = rest := by
    conv_rhs => rw [← List.map_id rest]
    exact List.map_congr_left fun z hz => turnQ_of_ne _ _ _ _ (hold z (hrest z hz))
  have hk : ((targets y o).mapIdx fun k z => (z, (v.1, v.2 ++ [k]))).map
        (turnQ w e (P.2 ++ [(y, v, o)]))
      = ((targets y o).set i (tstep y e)).mapIdx fun k z => (z, (v.1, v.2 ++ [k])) := by
    refine List.ext_getElem (by simp) fun k h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_set]
    unfold turnQ
    simp only [hfind, Option.elim_some]
    by_cases hik : i = k
    · subst hik
      simp [hwv]
    · rw [ite_eq_right, ite_eq_right hik]
      rw [hwv]
      simp [Ne.symm hik]
  have e1 : turn w e (dstep (fun _ => D) H P)
      = ({ (dstep (fun _ => D) H P).1 with
            queue := (dstep (fun _ => D) H P).1.queue.map
              (turnQ w e (dstep (fun _ => D) H P).2) },
          (dstep (fun _ => D) H P).2.map (turnRec w e)) := ite_eq_left ⟨hne, x, hx, hxw⟩
  rw [e1, hP2, hQ, List.map_append, hqr, hk, hrec]
  have hout : dout (fun _ => turnD (idxW w) e D) P.1 y = turnOut i e o := by
    rw [dout_turnD, hidx]
  have l : dstep (fun _ => turnD (idxW w) e D) H P
      = ({ P.1 with
            conf := Function.update P.1.conf y (if o.2.1 then none else some 0)
            cnt := Function.update P.1.cnt y (P.1.cnt y + 1)
            queue := rest ++ ((targets y o).set i (tstep y e)).mapIdx
              fun k z => (z, (v.1, v.2 ++ [k]))
            acc := P.1.acc ++ [(y, v)] },
          P.2 ++ [(y, v, turnOut i e o)]) := by
    simp only [dstep, hq, ite_eq_left hf, ite_eq_left ha, hout, targets_turnOut]
    rfl
  rw [l]
  simp only [dstep, hq, ite_eq_left hf, ite_eq_left ha, ← ho]

/-- A delivery which has just been served is not pending any more. -/
private lemma not_pend_served (g : ℕ → Drw d) (H : ℕ) (P : Exp d n × List (Rec d n))
    (I : QueueInv P) (w : Vtx) (e : Fin d × Bool) (hw : Pend w P)
    (hhead : ¬ ∀ x, P.1.queue.head? = some x → x.2 ≠ w) :
    ¬ Pend w (dstep g H (turn w e P)) := by
  classical
  push Not at hhead
  obtain ⟨x, hx, hxw⟩ := hhead
  have hne := hw.1
  rcases hq : P.1.queue with _ | ⟨⟨y, v⟩, rest⟩
  · rw [hq] at hx; simp at hx
  rw [hq] at hx
  obtain rfl : (y, v) = x := by simpa using hx
  obtain rfl : v = w := hxw
  have hf : P.1.forest = true := by
    by_contra h
    exact hne (I.deferred (by simpa using h) (y, v) (by rw [hq]; exact List.mem_cons_self ..))
  have hnr : ∀ z ∈ rest, z.2 ≠ v := by
    intro z hz h
    have hnd := I.nodup
    rw [hq, List.map_cons, List.filter_cons_of_pos (by simpa using hne), List.nodup_cons] at hnd
    exact hnd.1 (List.mem_filter.2 ⟨List.mem_map.2 ⟨z, hz, h⟩, by simpa using hne⟩)
  have hT : turn v e P
      = ({ P.1 with queue := turnQ v e P.2 (y, v) :: rest.map (turnQ v e P.2) },
          P.2.map (turnRec v e)) := by
    unfold turn
    rw [ite_eq_left hw, hq, List.map_cons]
  have hqT : (turn v e P).1.queue
      = ((turnQ v e P.2 (y, v)).1, v) :: rest.map (turnQ v e P.2) := by
    rw [hT]
    exact congrArg (· :: _) (Prod.ext rfl (turnQ_name _ _ _ _))
  have hfT : (turn v e P).1.forest = true := by rw [hT]; exact hf
  have hr : ∀ z ∈ rest.map (turnQ v e P.2), z.2 ≠ v := by
    intro z hz
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
    rw [turnQ_name]
    exact hnr z' hz'
  rintro ⟨_, z, hz, hzv⟩
  by_cases ha : (turn v e P).1.accepts H (turnQ v e P.2 (y, v)).1 v
  · simp only [dstep, hqT, ite_eq_left hfT, ite_eq_left ha, List.mem_append] at hz
    rcases hz with hz | hz
    · exact hr z hz hzv
    · obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.1 hz
      have := congrArg (fun u : Vtx => u.2.length) hzv
      simp at this
  · simp only [dstep, hqT, ite_eq_left hfT, ite_eq_right ha] at hz
    exact hr z hz hzv

/-- The law of the state after `N` moves does not change if a pending delivery is turned in a
uniform direction. -/
theorem lintegral_turn (hR : RecordStmt) (lam r p : ℝ) (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (α : Torus d n →₀ ℕ) (H : ℕ) (hH : 1 ≤ H) (N : ℕ) (w : Vtx)
    (F : Exp d n × List (Rec d n) → ℝ≥0∞) :
    ∫⁻ g, F (stateN α H N g) ∂drwLaw d lam r p
      = ∫⁻ g, avgE (fun e => F (turn w e (stateN α H N g))) ∂drwLaw d lam r p := by
  classical
  have := isProb_drwOne p hd hlam hr
  induction N generalizing F with
  | zero =>
    refine lintegral_congr fun g => ?_
    have h : ¬ Pend w (stateN α H 0 g) := by
      rintro ⟨_, x, hx, _⟩
      simp [stateN, dstart, Exp.start] at hx
    simp only [turn_of_not w _ _ h]
    exact (avgE_const hd _).symm
  | succ N ih =>
    have hm : ∀ G : Exp d n × List (Rec d n) → ℝ≥0∞, ∀ M,
        Measurable fun g => G (stateN α H M g) := fun G M => measurable_stateN α H M G
    have havg : ∀ M, Measurable fun g => avgE (fun e => F (turn w e (stateN α H M g))) :=
      fun M => hm (fun P => avgE fun e => F (turn w e P)) M
    rw [lintegral_dstep lam r p hd hlam hr α H N F,
      lintegral_dstep lam r p hd hlam hr α H N (fun P => avgE fun e => F (turn w e P))]
    rw [ih (fun P => ∫⁻ D, F (dstep (fun _ => D) H P) ∂drwOne d lam r p),
      ih (fun P => ∫⁻ D, avgE (fun e => F (turn w e (dstep (fun _ => D) H P)))
        ∂drwOne d lam r p)]
    refine lintegral_congr fun g => ?_
    have I := queueInv_stateN hR α H hH g N
    set P := stateN α H N g with hP
    have hnd : ∀ D : Drw d, ((dstep (fun _ => D) H P).2.map fun q => q.2.1).Nodup := by
      intro D
      -- the same move as part of a run
      have hsp := (hR d n α H hH (fun i => if i < usedN P then g i else D) (N + 1)).2.2.1
      have hrun : stateN α H N (fun i => if i < usedN P then g i else D) = P :=
        dstep_adapted α H N g _ (fun i hi => ite_eq_left hi) N le_rfl
      change ((stateN α H (N + 1) fun i => if i < usedN P then g i else D).2.map
        fun q => q.2.1).Nodup at hsp
      rw [stateN_succ, hrun,
        dstep_congr (fun _ => D) (fun i => if i < usedN P then g i else D) H P
          (ite_eq_right (lt_irrefl _))] at hsp
      exact hsp
    by_cases hw : Pend w P
    swap
    · -- `w` is not pending before the move
      have hT : ∀ e, turn w e P = P := fun e => turn_of_not w e P hw
      simp only [hT]
      rw [avgE_const hd, avgE_const hd]
      have key : ∀ D, avgE (fun e => F (turn w e (dstep (fun _ => D) H P)))
          = avgE (fun e => F (dstep (fun _ => turnD (idxW w) e D) H P))
            ∨ (¬ Pend w (dstep (fun _ => D) H P)) := by
        intro D
        by_cases h : Pend w (dstep (fun _ => D) H P)
        · exact Or.inl (by simp only [dstep_turn_new D H P I w _ hw h (hnd D)])
        · exact Or.inr h
      have key2 : ∀ D, avgE (fun e => F (turn w e (dstep (fun _ => D) H P)))
          = avgE (fun e => (fun D' => if Pend w (dstep (fun _ => D') H P)
              then F (dstep (fun _ => D') H P) else 0) (turnD (idxW w) e D))
            + (if Pend w (dstep (fun _ => D) H P) then 0 else F (dstep (fun _ => D) H P)) := by
        intro D
        have hiff : ∀ e, Pend w (dstep (fun _ => turnD (idxW w) e D) H P)
            ↔ Pend w (dstep (fun _ => D) H P) := by
          intro e
          have hl : ∀ y, (targets y (dout (fun _ => turnD (idxW w) e D) P.1 y)).length
              = (targets y (dout (fun _ => D) P.1 y)).length := by
            intro y
            rw [dout_turnD, targets_turnOut, List.length_set]
          have hnames : (dstep (fun _ => turnD (idxW w) e D) H P).1.queue.map Prod.snd
                = (dstep (fun _ => D) H P).1.queue.map Prod.snd
              ∨ ((∀ x ∈ (dstep (fun _ => turnD (idxW w) e D) H P).1.queue, x.2.2 = [])
                ∧ ∀ x ∈ (dstep (fun _ => D) H P).1.queue, x.2.2 = []) := by
            rcases hq : P.1.queue with _ | ⟨⟨y, v⟩, rest⟩
            · refine Or.inl ?_
              simp only [dstep, hq]
            · by_cases hf : P.1.forest = true
              · refine Or.inl ?_
                by_cases ha : P.1.accepts H y v
                · simp only [dstep, hq, ite_eq_left hf, ite_eq_left ha, List.map_append]
                  congr 1
                  refine List.ext_getElem (by simp [hl]) fun k h1 h2 => ?_
                  simp
                · simp only [dstep, hq, ite_eq_left hf, ite_eq_right ha]
              · refine Or.inr ?_
                have hf' : P.1.forest = false := by simpa using hf
                have hv : v.2 = [] :=
                  I.deferred hf' (y, v) (by rw [hq]; exact List.mem_cons_self ..)
                have : ∀ D' : Drw d, ∀ x ∈ (dstep (fun _ => D') H P).1.queue, x.2.2 = [] := by
                  intro D' x hx
                  simp only [dstep, hq, ite_eq_right hf, List.mem_append, List.mem_map] at hx
                  rcases hx with hx | ⟨z, _, rfl⟩
                  · exact I.deferred hf' x (by rw [hq]; exact List.mem_cons_of_mem _ hx)
                  · exact hv
                exact ⟨this _, this _⟩
          have hP' : ∀ Q : Exp d n × List (Rec d n),
              Pend w Q ↔ w.2 ≠ [] ∧ w ∈ Q.1.queue.map Prod.snd := by
            intro Q; simp [Pend]
          rcases hnames with h | ⟨h1, h2⟩
          · rw [hP', hP', h]
          · constructor
            · rintro ⟨hne, x, hx, rfl⟩
              exact absurd (h1 x hx) hne
            · rintro ⟨hne, x, hx, rfl⟩
              exact absurd (h2 x hx) hne
        by_cases h : Pend w (dstep (fun _ => D) H P)
        · rw [ite_eq_left h, add_zero]
          simp only [hiff, ite_eq_left h, dstep_turn_new D H P I w _ hw h (hnd D)]
        · rw [ite_eq_right h]
          have hn : ∀ e, turn w e (dstep (fun _ => D) H P) = dstep (fun _ => D) H P :=
            fun e => turn_of_not w e _ h
          simp only [hn, hiff, ite_eq_right h]
          rw [avgE_const hd, avgE_const hd, zero_add]
      simp only [key2]
      rw [lintegral_add_left Measurable.of_discrete,
        lintegral_turnD hd p hlam hr (idxW w) (fun D' => if Pend w (dstep (fun _ => D') H P)
          then F (dstep (fun _ => D') H P) else 0),
        ← lintegral_add_left Measurable.of_discrete]
      refine lintegral_congr fun D => ?_
      split_ifs <;> simp
    by_cases hhead : ∀ x, P.1.queue.head? = some x → x.2 ≠ w
    · -- another delivery is served
      have hc : ∀ (D : Drw d) e, dstep (fun _ => D) H (turn w e P)
          = turn w e (dstep (fun _ => D) H P) :=
        fun D e => dstep_turn_pend _ H P I (hnd D) w e hw hhead
      have hsw : ∀ G : Fin d × Bool → Drw d → ℝ≥0∞,
          ∫⁻ D, avgE (fun e => G e D) ∂drwOne d lam r p
            = avgE fun e => ∫⁻ D, G e D ∂drwOne d lam r p := by
        intro G
        exact lintegral_avgE _ _ fun _ => Measurable.of_discrete
      have h2 : ∀ e', (∫⁻ D, avgE (fun e => F (turn w e (dstep (fun _ => D) H (turn w e' P))))
            ∂drwOne d lam r p)
          = avgE fun e => ∫⁻ D, F (turn w e (dstep (fun _ => D) H P)) ∂drwOne d lam r p := by
        intro e'
        simp only [hc, turn_turn]
        exact hsw fun e D => F (turn w e (dstep (fun _ => D) H P))
      simp only [h2]
      rw [avgE_const hd]
      simp only [hc]
    · -- the delivery `w` is served
      have hnp : ∀ (D : Drw d) e e', turn w e (dstep (fun _ => D) H (turn w e' P))
          = dstep (fun _ => D) H (turn w e' P) :=
        fun D e e' => turn_of_not _ _ _ (not_pend_served _ H P I w e' hw hhead)
      simp only [hnp, avgE_const hd]

#print axioms lintegral_turn

end ArwHighDim.Seeded.Lower.LowerCut
