/-
The potential of a record: the mean of the values of its children, the deliveries to relative depth
`H` which are still in the queue being averaged over their draws, minus `M V` at its state. A
deferred delivery is a delivery to relative depth `H` of one record only, its ancestor `H`
generations up, so it changes one potential and by at most `4 B`.
-/
import HighDimSeeded.Lower.Proofs.PendingDir
import HighDimSeeded.Proofs.InitLaw

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open ArwHighDim.Seeded.Init (RForest rexp rcanon wt Wb bw)
open scoped ENNReal Matrix

namespace ArwHighDim.Seeded.Lower.LowerCut

namespace ChildPot

variable {d n : ℕ}

/-! ## The forest of a record and its pending deliveries -/

/-- The address of the delivery at the heap number `k` below `q`. -/
def nameAt (l : List (Rec d n)) (q : Rec d n) (k : ℕ) : Option Vtx :=
  (heapR l q (parent k)).bind fun v =>
    if keptO v.1.2.2 (childNo k) then some (v.1.2.1.1, v.1.2.1.2 ++ [rankO v.1.2.2 (childNo k)])
    else none

/-- The records below `q` through relative depth `H`, as a forest on `ℤ^d`. -/
noncomputable def realF (H : ℕ) (l : List (Rec d n)) (q : Rec d n) : RForest d := fun k =>
  if k < 2 ^ (H + 1) - 1 then
    (heapR l q k).map fun v =>
      (v.2.elim 0 (fun e => nbr (0 : Site d) e), v.1.2.2.1, v.1.2.2.2.1, isFirstR l v.1,
        if gen k + 1 < H then (childR l v.1 0).isSome else keptO v.1.2.2 0,
        if gen k + 1 < H then (childR l v.1 1).isSome else keptO v.1.2.2 1)
  else none

/-- At relative depth `H - 1` a state of a child counts the children which exist. -/
def trim (H : ℕ) (G : RForest d) : RForest d := fun k =>
  (G k).map fun a =>
    if gen k = H - 1 then
      (a.1, a.2.1, a.2.2.1, a.2.2.2.1, (G (2 * k + 1)).isSome, (G (2 * k + 2)).isSome)
    else a

/-- The sum of `V` over the states of the children of the root. -/
noncomputable def kidV (H : ℕ) (V : State H → ℝ) (G : RForest d) : ℝ :=
  ∑ w : Fin 2, if (G (w.val + 1)).isSome then vR V (rcanon H (trim H G ∘ subIx w.val)) else 0

/-- The heap numbers of relative depth `H` whose deliveries are in the queue. -/
def pend (H : ℕ) (P : Exp d n × List (Rec d n)) (q : Rec d n) : List ℕ :=
  (List.range' (2 ^ H - 1) (2 ^ H)).filter fun k =>
    decide (∃ x ∈ P.1.queue, nameAt P.2 q k = some x.2)

/-- The potential of `q`. -/
noncomputable def pot (lam r p : ℝ) (H : ℕ) (V : State H → ℝ) (P : Exp d n × List (Rec d n))
    (q : Rec d n) : ℝ :=
  rexp (sOf lam) r p (kidV H V) (pend H P q) (realF H P.2 q)
    - vR ((matAt lam H r p (tauOf d)).mulVec V) (stateR H P.2 q)

/-! ## Bounds -/

lemma sOf_unit {lam : ℝ} (hlam : 0 < lam) : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
  unfold sOf
  exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩

lemma vR_abs_le {H : ℕ} (V : State H → ℝ) (B : ℝ) (hB : 0 ≤ B) (hV : ∀ t, |V t| ≤ B)
    (t : RawState H) : |vR V t| ≤ B := by
  unfold vR
  split_ifs with h
  · exact hV _
  · simpa using hB

lemma kidV_abs_le {H : ℕ} (V : State H → ℝ) (B : ℝ) (hB : 0 ≤ B) (hV : ∀ t, |V t| ≤ B)
    (G : RForest d) : |kidV H V G| ≤ 2 * B := by
  unfold kidV
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul Finset.univ _ B fun w _ => ?_).trans_eq (by simp)
  split_ifs
  · exact vR_abs_le V B hB hV _
  · simpa using hB

lemma wt_nonneg {s r p : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (v : Init.ADraw d) : 0 ≤ wt s r p v := by
  have h : ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ b, 0 ≤ bw q b := by
    intro q hq b
    unfold bw
    split_ifs
    · exact hq.1
    · exact sub_nonneg.2 hq.2
  unfold wt Wb
  exact mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (mul_nonneg (h s hs _) (h r hr _)) (h p hp _)) (h p hp _))

lemma rexp_abs_le (hd : 0 < d) {s r p : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (φ : RForest d → ℝ) (M : ℝ)
    (hφ : ∀ G, |φ G| ≤ M) (ks : List ℕ) (G : RForest d) : |rexp s r p φ ks G| ≤ M := by
  induction ks generalizing G with
  | nil => exact hφ G
  | cons k ks ih =>
    rw [rexp]
    split_ifs
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun v => wt s r p v * M) fun v _ => ?_).trans_eq ?_
      · rw [abs_mul, abs_of_nonneg (wt_nonneg hs hr hp v)]
        exact mul_le_mul_of_nonneg_left (ih _) (wt_nonneg hs hr hp v)
      · rw [← Finset.sum_mul, Init.sum_wt hd, one_mul]
    · exact ih _

/-! ## The place of a delivery -/

lemma heapR_name (l : List (Rec d n)) (q : Rec d n) (k : ℕ) :
    ∀ v, heapR l q k = some v → v.1.2.1.1 = q.2.1.1 ∧ q.2.1.2 <+: v.1.2.1.2 ∧
      v.1.2.1.2.length = q.2.1.2.length + gen k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hv
    rcases k with _ | k
    · rw [heapR] at hv
      obtain rfl := (Option.some.inj hv).symm
      exact ⟨rfl, List.prefix_refl _, by simp [gen]⟩
    rw [heapR] at hv
    obtain ⟨u, hu, hv⟩ := Option.bind_eq_some_iff.1 hv
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hv
    obtain ⟨h1, h2, h3⟩ := ih (parent (k + 1)) (by unfold parent; omega) u hu
    unfold childR at hc
    split_ifs at hc
    have e := List.find?_some hc
    rw [decide_eq_true_eq] at e
    have hg := Init.gen_parent (k := k + 1) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · show c.2.1.1 = q.2.1.1
      rw [e]; exact h1
    · show q.2.1.2 <+: c.2.1.2
      rw [e]; exact h2.trans (List.prefix_append _ _)
    · show c.2.1.2.length = _
      rw [e]
      simp only [List.length_append, List.length_singleton]
      omega

lemma nameAt_spec (l : List (Rec d n)) (q : Rec d n) (k : ℕ) (hk : k ≠ 0) (w : Vtx)
    (h : nameAt l q k = some w) :
    w.1 = q.2.1.1 ∧ q.2.1.2 <+: w.2 ∧ w.2.length = q.2.1.2.length + gen k := by
  unfold nameAt at h
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h
  obtain rfl := Option.some.inj h
  obtain ⟨h1, h2, h3⟩ := heapR_name l q _ u hu
  have hg := Init.gen_parent hk
  refine ⟨h1, h2.trans (List.prefix_append _ _), ?_⟩
  simp only [List.length_append, List.length_singleton]
  omega

lemma gen_of_mem (H k : ℕ) (hk : k ∈ List.range' (2 ^ H - 1) (2 ^ H)) : gen k = H := by
  rw [List.mem_range'_1] at hk
  have h1 : 1 ≤ 2 ^ H := Nat.one_le_two_pow
  have h2 : 2 ^ (H + 1) = 2 * 2 ^ H := by rw [pow_succ, mul_comm]
  unfold gen
  rw [Nat.log2_eq_log_two]
  exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)

/-- The record whose potential a delivery to the address `w` can change. -/
def anc (H : ℕ) (w : Vtx) : Vtx := (w.1, w.2.take (w.2.length - H))

/-- A delivery is at relative depth `H` only for the record `anc H` of its address. -/
lemma name_anc (H : ℕ) (hH : 1 ≤ H) (l : List (Rec d n)) (q : Rec d n) (k : ℕ)
    (hk : k ∈ List.range' (2 ^ H - 1) (2 ^ H)) (w : Vtx) (h : nameAt l q k = some w) :
    q.2.1 = anc H w := by
  have hg := gen_of_mem H k hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    have h0 : gen 0 = 0 := by simp [gen]
    omega
  obtain ⟨h1, h2, h3⟩ := nameAt_spec l q k hk0 w h
  refine Prod.ext h1.symm ?_
  show q.2.1.2 = w.2.take (w.2.length - H)
  rw [h3, hg, Nat.add_sub_cancel]
  exact List.prefix_iff_eq_take.1 h2

/-! ## One deferred delivery -/

/-- A rejected delivery changes the potential of no record but `anc H w`, and that one by at most
`4 B`. -/
theorem defer_one (hd : 0 < d) (lam r p : ℝ) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (H : ℕ) (hH : 1 ≤ H) (V : State H → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hV : ∀ t, |V t| ≤ B) (g : ℕ → Drw d) (P : Exp d n × List (Rec d n)) (y : Torus d n)
    (w : Vtx) (rest : List (Torus d n × Vtx)) (hq : P.1.queue = (y, w) :: rest)
    (hf : P.1.forest = true) (ha : ¬ P.1.accepts H y w) (q : Rec d n) :
    |pot lam r p H V (dstep g H P) q - pot lam r p H V P q|
      ≤ if q.2.1 = anc H w then 4 * B else 0 := by
  have e1 : (dstep g H P).2 = P.2 := by simp [dstep, hq, hf, ha]
  have e2 : (dstep g H P).1.queue = rest := by simp [dstep, hq, hf, ha]
  unfold pot
  rw [e1, sub_sub_sub_cancel_right]
  split_ifs with h
  · have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := sOf_unit hlam
    have b := fun ks => rexp_abs_le hd hs hr hp (kidV H V) (2 * B)
      (kidV_abs_le V B hB hV) ks (realF H P.2 q)
    refine (abs_sub _ _).trans ?_
    linarith [b (pend H (dstep g H P) q), b (pend H P q)]
  · have e : pend H (dstep g H P) q = pend H P q := by
      unfold pend
      refine List.filter_congr fun k hk => ?_
      rw [decide_eq_decide, e1, e2, hq]
      constructor
      · rintro ⟨x, hx, hn⟩
        exact ⟨x, List.mem_cons_of_mem _ hx, hn⟩
      · rintro ⟨x, hx, hn⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd (name_anc H hH _ q k hk _ hn) h
        · exact ⟨x, hx, hn⟩
    rw [e, sub_self, abs_zero]

/-- Over all records a rejected delivery costs at most `4 B`. -/
theorem defer_sum (hd : 0 < d) (lam r p : ℝ) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (H : ℕ) (hH : 1 ≤ H) (V : State H → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hV : ∀ t, |V t| ≤ B) (g : ℕ → Drw d) (P : Exp d n × List (Rec d n)) (y : Torus d n)
    (w : Vtx) (rest : List (Torus d n × Vtx)) (hq : P.1.queue = (y, w) :: rest)
    (hf : P.1.forest = true) (ha : ¬ P.1.accepts H y w)
    (hN : (P.2.map fun q => q.2.1).Nodup) :
    (P.2.map fun q => |pot lam r p H V (dstep g H P) q - pot lam r p H V P q|).sum ≤ 4 * B := by
  have key : ∀ l : List (Rec d n), (l.map fun q => q.2.1).Nodup →
      (l.map fun q => if q.2.1 = anc H w then 4 * B else 0).sum ≤ 4 * B := by
    intro l
    induction l with
    | nil => intro _; simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hB
    | cons a l ih =>
      intro h
      rw [List.map_cons, List.nodup_cons] at h
      rw [List.map_cons, List.sum_cons]
      split_ifs with ha
      · have h0 : (l.map fun q => if q.2.1 = anc H w then 4 * B else 0).sum = 0 := by
          refine List.sum_eq_zero fun x hx => ?_
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
          rw [ite_eq_right]
          intro e
          exact h.1 (List.mem_map.2 ⟨c, hc, e.trans ha.symm⟩)
        rw [h0, add_zero]
      · rw [zero_add]
        exact ih h.2
  refine le_trans ?_ (key _ hN)
  exact List.sum_le_sum fun q _ =>
    defer_one hd lam r p hlam hr hp H hH V B hB hV g P y w rest hq hf ha q

end ChildPot

end ArwHighDim.Seeded.Lower.LowerCut
