/-
Lines 125 and 295: at strong killing the tree is finite in the mean. The weight of a state, `2` to
the depth summed over its vertices plus `2 ^ (h + 1)` times the number of pending visits, is at
least halved in mean by one step when `p ≤ 1 / 8`. So the powers of the mean operator decay
geometrically, and `ν` applied to the linear system can be summed.
-/
import LongRange.Tree.OrderPiece
import LongRange.Tree.OperatorPiece
import LongRange.Tree.RealOps
import LongRange.Tree.Heap

open Filter
open scoped Topology

namespace ArwLongrange
namespace StageB
namespace StrongKill

open TorusLimit OrderAux ArwLongrange.TreeVisits

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {P : G → ℝ} {δ s r p B : ℝ}

/-! ## Levels of a tree -/

/-- The number of vertices of depth `k`. -/
noncomputable def lev (T : ℕ → TCell G) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), if Present T m then 1 else 0

/-- The number of children of the vertices of depth `k`. -/
noncomputable def chil (T : ℕ → TCell G) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), if Present T m then (((T m).kids : ℕ) : ℝ) else 0

/-- The weight of a state. -/
noncomputable def Phi (t : TState G h) : ℝ :=
  (∑ k ∈ Finset.range h, (2 : ℝ) ^ k * lev t.tree k) + 2 ^ (h + 1) * chil t.tree (h - 1)

lemma sum_double (g : ℕ → ℝ) (a : ℕ) : ∀ b, a ≤ b →
    ∑ m ∈ Finset.Ico (2 * a) (2 * b), g m = ∑ v ∈ Finset.Ico a b, (g (2 * v) + g (2 * v + 1)) := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ← ih, show 2 * (b + 1) = 2 * b + 1 + 1 by ring,
      Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), add_assoc]

omit [AddCommGroup G] [DecidableEq G] in
lemma lev_succ (T : ℕ → TCell G) (k : ℕ) : lev T (k + 1) = chil T k := by
  unfold lev chil
  rw [show Finset.Ico (2 ^ (k + 1)) (2 ^ (k + 1 + 1))
    = Finset.Ico (2 * 2 ^ k) (2 * 2 ^ (k + 1)) by rw [← pow_succ', ← pow_succ']]
  rw [sum_double _ _ _ (Nat.pow_le_pow_right two_pos k.le_succ)]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv1 : 1 ≤ v := Nat.one_le_two_pow.trans (Finset.mem_Ico.1 hv).1
  have e0 := present_child T (v := v) (c := 0) hv1 (by omega)
  have e1 := present_child T (v := v) (c := 1) hv1 (by omega)
  rw [add_zero] at e0
  simp only [e0, e1]
  by_cases hp : Present T v
  · rw [ite_eq_left hp]
    have := (T v).kids.isLt
    generalize (T v).kids = c at this ⊢
    fin_cases c <;> simp [hp]
    norm_num
  · simp [hp]

omit [AddCommGroup G] [DecidableEq G] in
lemma lev_nonneg (T : ℕ → TCell G) (k : ℕ) : 0 ≤ lev T k :=
  Finset.sum_nonneg fun _ _ => by split <;> norm_num

omit [AddCommGroup G] [DecidableEq G] in
lemma chil_nonneg (T : ℕ → TCell G) (k : ℕ) : 0 ≤ chil T k :=
  Finset.sum_nonneg fun _ _ => by split <;> simp

omit [AddCommGroup G] [DecidableEq G] in
lemma lev_le (T : ℕ → TCell G) (k : ℕ) : lev T k ≤ 2 ^ k := by
  refine (Finset.sum_le_card_nsmul _ _ (1 : ℝ) fun m _ => by split <;> norm_num).trans_eq ?_
  rw [Nat.card_Ico, pow_succ, show 2 ^ k * 2 - 2 ^ k = 2 ^ k by omega]
  simp

omit [AddCommGroup G] [DecidableEq G] in
lemma lev_zero (T : ℕ → TCell G) : lev T 0 = 1 := by
  unfold lev
  rw [show Finset.Ico (2 ^ 0) (2 ^ (0 + 1)) = {1} by rfl, Finset.sum_singleton,
    ite_eq_left (present_one T)]

omit [DecidableEq G] in
lemma one_le_Phi (hh : 1 ≤ h) (t : TState G h) : 1 ≤ Phi t := by
  unfold Phi
  have h1 : (2 : ℝ) ^ 0 * lev t.tree 0 ≤ ∑ k ∈ Finset.range h, (2 : ℝ) ^ k * lev t.tree k :=
    Finset.single_le_sum (f := fun k => (2 : ℝ) ^ k * lev t.tree k)
      (fun k _ => mul_nonneg (by positivity) (lev_nonneg _ _)) (Finset.mem_range.2 hh)
  rw [lev_zero, pow_zero, one_mul] at h1
  exact le_add_of_le_of_nonneg h1 (mul_nonneg (by positivity) (chil_nonneg _ _))

/-- A bound for the weight. -/
noncomputable def top (h : ℕ) : ℝ :=
  (∑ k ∈ Finset.range h, (2 : ℝ) ^ k * 2 ^ k) + 2 ^ (h + 1) * 2 ^ h

omit [DecidableEq G] in
lemma Phi_le (hh : 1 ≤ h) (t : TState G h) : Phi t ≤ top h := by
  refine add_le_add (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (lev_le _ _) (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← lev_succ, Nat.sub_add_cancel hh]
  exact lev_le _ _

/-! ## The states of the children -/

omit [DecidableEq G] in
/-- Vertex `i` of the child `j` of the root is the vertex `i + (1 + j) 2 ^ depth` of the tree. -/
lemma present_cs (T : ℕ → TCell G) (j : Fin 2) (hj : (j : ℕ) < ((T 1).kids : ℕ)) :
    ∀ i, 1 ≤ i → i < 2 ^ h →
      (Present (childState h T j).tree i ↔ Present T (i + (1 + (j : ℕ)) * 2 ^ Nat.log2 i)) := by
  refine heapInd (fun _ => ?_) fun i c hi hc ih hlt => ?_
  · have h0 : Nat.log2 1 = 0 := by decide
    have hj2 := j.isLt
    rw [h0, pow_zero, mul_one, show 1 + (1 + (j : ℕ)) = 2 * 1 + j by omega,
      present_child T le_rfl hj2]
    exact iff_of_true (present_one _) ⟨present_one _, hj⟩
  · have hi' : i < 2 ^ h := by omega
    rw [log2_child hi hc, show 2 * i + c + (1 + (j : ℕ)) * 2 ^ (Nat.log2 i + 1)
        = 2 * (i + (1 + (j : ℕ)) * 2 ^ Nat.log2 i) + c by rw [pow_succ]; ring,
      present_child _ hi hc, present_child T (by omega) hc, ih hi',
      childState_tree (by omega) hi']

/-- The vertices of depth `k` of the two children are those of depth `k + 1`. -/
lemma sum_split (g : ℕ → ℝ) (k : ℕ) :
    ∑ j : Fin 2, ∑ i ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), g (i + (1 + (j : ℕ)) * 2 ^ k)
      = ∑ m ∈ Finset.Ico (2 ^ (k + 1)) (2 ^ (k + 1 + 1)), g m := by
  rw [Fin.sum_univ_two, Finset.sum_Ico_add', Finset.sum_Ico_add']
  have e1 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  have e2 : 2 ^ (k + 1 + 1) = 2 ^ k * 4 := by rw [pow_succ, pow_succ]; ring
  simp only [Fin.val_zero, Fin.val_one]
  rw [show 2 ^ k + (1 + 0) * 2 ^ k = 2 ^ (k + 1) by omega,
    show 2 ^ (k + 1) + (1 + 0) * 2 ^ k = 2 ^ k * 3 by omega,
    show 2 ^ k + (1 + 1) * 2 ^ k = 2 ^ k * 3 by omega,
    show 2 ^ (k + 1) + (1 + 1) * 2 ^ k = 2 ^ (k + 1 + 1) by omega]
  exact Finset.sum_Ico_consecutive g (by omega) (by omega)

omit [DecidableEq G] in
lemma kidSum_level (T : ℕ → TCell G) (k : ℕ) (hk : k < h) (w : TCell G → ℝ) :
    (∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then
        ∑ i ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
          if Present (childState h T j).tree i then w ((childState h T j).tree i) else 0
      else 0)
      = ∑ j : Fin 2, ∑ i ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
          if Present T (i + (1 + (j : ℕ)) * 2 ^ k) ∧ (j : ℕ) < ((T 1).kids : ℕ) then
            w ((childState h T j).tree i) else 0 := by
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  swap
  · simp [hj]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.1 hi
  have hi1 : 1 ≤ i := Nat.one_le_two_pow.trans hlo
  have hlog : Nat.log2 i = k := (Nat.log2_eq_iff (by omega)).2 ⟨hlo, hhi⟩
  have hih : i < 2 ^ h := hhi.trans_le (Nat.pow_le_pow_right two_pos hk)
  have := present_cs (h := h) T j hj i hi1 hih
  rw [hlog] at this
  simp only [this, hj, and_true]

omit [AddCommGroup G] [DecidableEq G] in
/-- A vertex below the child `j` is there only if the root has that child. -/
lemma root_kid {T : ℕ → TCell G} {j : Fin 2} {k i : ℕ}
    (hi : i ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1))) (hp : Present T (i + (1 + (j : ℕ)) * 2 ^ k)) :
    (j : ℕ) < ((T 1).kids : ℕ) := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.1 hi
  have hj := j.isLt
  have e1 : (i + (1 + (j : ℕ)) * 2 ^ k) / 2 ^ k = 2 + j := by
    have h1 : i / 2 ^ k = 1 := by
      refine Nat.div_eq_of_lt_le (by simpa using hlo) ?_
      rw [show (1 + 1) * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ]; ring]
      exact hhi
    rw [Nat.add_mul_div_right _ _ (by positivity), h1]
    omega
  have h0 : i + (1 + (j : ℕ)) * 2 ^ k ≠ 0 := by
    have := Nat.one_le_two_pow (n := k)
    omega
  have hlog : k ≤ Nat.log2 (i + (1 + (j : ℕ)) * 2 ^ k) := by
    rw [Nat.le_log2 h0]
    omega
  have h2 := present_div hp hlog
  rw [e1, show 2 + (j : ℕ) = 2 * 1 + j by omega, present_child T le_rfl hj] at h2
  exact h2.2

omit [DecidableEq G] in
lemma kidSum_lev (T : ℕ → TCell G) (k : ℕ) (hk : k < h) :
    (∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then lev (childState h T j).tree k else 0)
      = lev T (k + 1) := by
  unfold lev
  rw [kidSum_level T k hk fun _ => 1, ← sum_split _ k]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
  by_cases hp : Present T (i + (1 + (j : ℕ)) * 2 ^ k)
  · rw [ite_eq_left ⟨hp, root_kid hi hp⟩, ite_eq_left hp]
  · rw [ite_eq_right fun c => hp c.1, ite_eq_right hp]

omit [DecidableEq G] in
lemma kidSum_chil (T : ℕ → TCell G) (k : ℕ) (hk : k < h) :
    (∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then chil (childState h T j).tree k else 0)
      = chil T (k + 1) := by
  unfold chil
  rw [kidSum_level T k hk fun c => ((c.kids : ℕ) : ℝ), ← sum_split _ k]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
  by_cases hp : Present T (i + (1 + (j : ℕ)) * 2 ^ k)
  · obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.1 hi
    have hi1 : 1 ≤ i := Nat.one_le_two_pow.trans hlo
    have hlog : Nat.log2 i = k := (Nat.log2_eq_iff (by omega)).2 ⟨hlo, hhi⟩
    have hih : i < 2 ^ h := hhi.trans_le (Nat.pow_le_pow_right two_pos hk)
    rw [ite_eq_left ⟨hp, root_kid hi hp⟩, ite_eq_left hp, childState_tree (by omega) hih, hlog]
  · rw [ite_eq_right fun c => hp c.1, ite_eq_right hp]

omit [DecidableEq G] in
lemma kidSum_Phi (hh : 1 ≤ h) (T : ℕ → TCell G) :
    kidSum (Phi (G := G) (h := h)) T
      = (∑ k ∈ Finset.range h, (2 : ℝ) ^ k * lev T (k + 1)) + 2 ^ (h + 1) * chil T h := by
  have e : kidSum (Phi (G := G) (h := h)) T
      = (∑ k ∈ Finset.range h, (2 : ℝ) ^ k * ∑ j : Fin 2,
          if (j : ℕ) < ((T 1).kids : ℕ) then lev (childState h T j).tree k else 0)
        + 2 ^ (h + 1) * ∑ j : Fin 2,
          if (j : ℕ) < ((T 1).kids : ℕ) then chil (childState h T j).tree (h - 1) else 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [Phi]
    · simp
  rw [e, kidSum_chil T (h - 1) (by omega), Nat.sub_add_cancel hh]
  congr 1
  exact Finset.sum_congr rfl fun k hk => by rw [kidSum_lev T k (Finset.mem_range.1 hk)]

/-! ## The visits of depth `h` -/

omit [AddCommGroup G] [DecidableEq G] in
lemma level_keep {m u : ℕ} (hm : 2 ^ h ≤ m) (hu : u < 2 ^ (h + 1)) (t : ℕ → TCell G)
    (c : TCell G) : Present (Function.update t m c) u ↔ Present t u := by
  refine present_update t c ?_
  rw [pow_succ] at hu
  omega

omit [AddCommGroup G] [DecidableEq G] in
lemma lev_keep {m k : ℕ} (hm : 2 ^ h ≤ m) (hk : k ≤ h) (t : ℕ → TCell G) (c : TCell G) :
    lev (Function.update t m c) k = lev t k := by
  refine Finset.sum_congr rfl fun u hu => ?_
  have : u < 2 ^ (h + 1) :=
    (Finset.mem_Ico.1 hu).2.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  simp only [level_keep hm this]

/-- The mean number of retained children of one visit is at most `2 p`. -/
lemma mean_kids (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (a : Bool) :
    emitSum s p a (fun _ k => ((k : ℕ) : ℝ)) ≤ 2 * p := by
  obtain ⟨s0, s1⟩ := hs
  obtain ⟨p0, p1⟩ := hp
  cases a <;>
    · simp [emitSum, bern, binw, Fin.sum_univ_three]
      nlinarith [mul_nonneg s0 p0, mul_nonneg (sub_nonneg.2 s1) p0]

lemma emitSum_le (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp8 : p ≤ 1 / 8)
    (a : Bool) {g : Bool → Fin 3 → ℝ} {R D : ℝ} (hD : 0 ≤ D)
    (hg : ∀ b k, g b k ≤ R + D * ((k : ℕ) : ℝ)) : emitSum s p a g ≤ R + D / 4 := by
  have h0 := emitSum_nonneg hs hp a (g := fun b k => R + D * ((k : ℕ) : ℝ) - g b k)
    fun b k => sub_nonneg.2 (hg b k)
  rw [emitSum_sub] at h0
  have h1 : emitSum s p a (fun _ k => R + D * ((k : ℕ) : ℝ))
      = R + D * emitSum s p a (fun _ k => ((k : ℕ) : ℝ)) := by
    cases a <;>
      · simp [emitSum, bern, binw, Fin.sum_univ_three]
        ring
  have h2 := mul_le_mul_of_nonneg_left (mean_kids hs hp a) hD
  have h3 := mul_le_mul_of_nonneg_left hp8 hD
  linarith

lemma oldSum_le (hr : r ∈ Set.Icc (0 : ℝ) 1) (o : Option Bool) {g : Bool → Bool → ℝ} {M : ℝ}
    (hg : ∀ a n, g a n ≤ M) : oldSum r o g ≤ M := by
  cases o with
  | some a => exact hg a false
  | none =>
    have h1 := mul_le_mul_of_nonneg_left (hg true true) hr.1
    have h2 := mul_le_mul_of_nonneg_left (hg false true) (sub_nonneg.2 hr.2)
    simp only [oldSum]
    linarith

variable (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
  (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp8 : p ≤ 1 / 8)
include hP hs hr hp hp8

/-- The bound during the visits: a vertex still to be visited counts `1 / 4` child. -/
lemma visits_le {g : (ℕ → TCell G) → ℝ} (hg : ∀ t, ‖g t‖ ≤ B)
    (hgP : ∀ t, g t = (∑ k ∈ Finset.range h, (2 : ℝ) ^ k * lev t (k + 1))
      + 2 ^ (h + 1) * chil t h) :
    ∀ l : List ℕ, l.Nodup → (∀ m ∈ l, m ∈ Finset.Ico (2 ^ h) (2 ^ (h + 1))) →
      ∀ t, visits P s r p l g t
        ≤ (∑ k ∈ Finset.range h, (2 : ℝ) ^ k * lev t (k + 1))
          + 2 ^ (h + 1) * ∑ u ∈ Finset.Ico (2 ^ h) (2 ^ (h + 1)),
              if Present t u then (if u ∈ l then 1 / 4 else (((t u).kids : ℕ) : ℝ)) else 0 := by
  intro l
  induction l with
  | nil =>
    intro _ _ t
    simp only [visits, hgP, chil, List.not_mem_nil, ite_false, le_refl]
  | cons m l ih =>
    intro hnd hl t
    obtain ⟨hml, hnd'⟩ := List.nodup_cons.1 hnd
    have hmI := hl m List.mem_cons_self
    have hm := (Finset.mem_Ico.1 hmI).1
    have IH := ih hnd' fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [visits, visit]
    split_ifs with hpm
    swap
    · refine (IH t).trans_eq ?_
      congr 2
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : Present t u
      · have : u ≠ m := fun e => hpm (e ▸ hu)
        simp [List.mem_cons, this]
      · simp [hu]
    set D : ℝ := 2 ^ (h + 1) with hD
    have hD0 : 0 ≤ D := by positivity
    set C : ℝ := ∑ k ∈ Finset.range h, (2 : ℝ) ^ k * lev t (k + 1) with hC
    set S : ℝ := ∑ u ∈ Finset.Ico (2 ^ h) (2 ^ (h + 1)),
      if Present t u then (if u ∈ m :: l then 1 / 4 else (((t u).kids : ℕ) : ℝ)) else 0 with hS
    have step : ∀ c : TCell G, visits P s r p l g (Function.update t m c)
        ≤ (C + D * (S - 1 / 4)) + D * ((c.kids : ℕ) : ℝ) := by
      intro c
      refine (IH _).trans_eq ?_
      have e1 : (∑ k ∈ Finset.range h, (2 : ℝ) ^ k * lev (Function.update t m c) (k + 1)) = C :=
        Finset.sum_congr rfl fun k hk => by
          rw [lev_keep hm (Finset.mem_range.1 hk)]
      have e2 : (∑ u ∈ Finset.Ico (2 ^ h) (2 ^ (h + 1)),
            if Present (Function.update t m c) u then
              (if u ∈ l then 1 / 4 else (((Function.update t m c u).kids : ℕ) : ℝ)) else 0)
          = S - 1 / 4 + ((c.kids : ℕ) : ℝ) := by
        rw [hS, ← Finset.add_sum_erase _ _ hmI, ← Finset.add_sum_erase _ _ hmI,
          ite_eq_left ((level_keep hm (Finset.mem_Ico.1 hmI).2 t c).2 hpm), ite_eq_left hpm,
          ite_eq_right hml, ite_eq_left List.mem_cons_self, Function.update_self]
        have : ∀ u ∈ (Finset.Ico (2 ^ h) (2 ^ (h + 1))).erase m,
            (if Present (Function.update t m c) u then
              (if u ∈ l then 1 / 4 else (((Function.update t m c u).kids : ℕ) : ℝ)) else 0)
            = if Present t u then
              (if u ∈ m :: l then 1 / 4 else (((t u).kids : ℕ) : ℝ)) else 0 := by
          intro u hu
          obtain ⟨hum, huI⟩ := Finset.mem_erase.1 hu
          simp only [level_keep hm (Finset.mem_Ico.1 huI).2, Function.update_of_ne hum,
            List.mem_cons, hum, false_or]
        rw [Finset.sum_congr rfl this]
        ring
      rw [e1, e2]
      ring
    have hbound : ∀ x, ‖oldSum r (lastBit t m (posOf t (m / 2) + x)) fun a n =>
        emitSum s p a fun b k => visits P s r p l g (Function.update t m ⟨x, b, n, k⟩)‖ ≤ B :=
      fun x => norm_oldSum_le (𝕜 := ℝ) hr _ fun a n =>
        norm_emitSum_le (𝕜 := ℝ) hs hp a fun b k => norm_visits_le (𝕜 := ℝ) hP hs hr hp l hg _
    have hsum := summable_step (𝕜 := ℝ) hP (B := B) hbound
    have hle : ∀ x, P x * (oldSum r (lastBit t m (posOf t (m / 2) + x)) fun a n =>
        emitSum s p a fun b k => visits P s r p l g (Function.update t m ⟨x, b, n, k⟩))
        ≤ P x * (C + D * S) := by
      intro x
      refine mul_le_mul_of_nonneg_left (oldSum_le hr _ fun a n => ?_) (hP.1 x)
      refine (emitSum_le hs hp hp8 a (R := C + D * (S - 1 / 4)) hD0 fun b k => step _).trans_eq ?_
      ring
    refine (hsum.tsum_le_tsum hle (hP.2.1.summable.mul_right _)).trans_eq ?_
    rw [tsum_mul_right, hP.2.1.tsum_eq, one_mul]

omit hp8 in
lemma meanOp_nonneg {f : TState G h → ℝ} (hf : ∀ t, 0 ≤ f t) (t : TState G h) :
    0 ≤ meanOp P s r p f t :=
  visits_nonneg hP hs hr hp _ (g := kidSum f)
    (fun T => Finset.sum_nonneg fun j _ => by split <;> simp [hf]) _

lemma meanOp_Phi (hh : 1 ≤ h) (t : TState G h) :
    meanOp P s r p Phi t ≤ Phi t / 2 := by
  have hbd : ∀ u : TState G h, ‖Phi u‖ ≤ top h := fun u => by
    rw [Real.norm_of_nonneg (zero_le_one.trans (one_le_Phi hh u))]
    exact Phi_le hh u
  have H := visits_le hP hs hr hp hp8 (g := kidSum (Phi (G := G) (h := h)))
    (norm_kidSum_le (𝕜 := ℝ) hbd) (kidSum_Phi hh) (List.range' (2 ^ h) (2 ^ h))
    List.nodup_range' (fun m hm => by
      rw [List.mem_range'_1] at hm
      rw [Finset.mem_Ico, pow_succ]
      omega) t.tree
  refine H.trans ?_
  have hW : (∑ u ∈ Finset.Ico (2 ^ h) (2 ^ (h + 1)),
      if Present t.tree u then
        (if u ∈ List.range' (2 ^ h) (2 ^ h) then 1 / 4 else (((t.tree u).kids : ℕ) : ℝ)) else 0)
      = chil t.tree (h - 1) / 4 := by
    rw [← lev_succ, Nat.sub_add_cancel hh, lev, Finset.sum_div]
    refine Finset.sum_congr rfl fun u hu => ?_
    have : u ∈ List.range' (2 ^ h) (2 ^ h) := by
      rw [Finset.mem_Ico, pow_succ] at hu
      rw [List.mem_range'_1]
      omega
    rw [ite_eq_left this]
    split <;> simp
  rw [hW]
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  rw [Phi, Nat.add_sub_cancel, Finset.sum_range_succ,
    Finset.sum_range_succ' (fun k => (2 : ℝ) ^ k * lev t.tree k), lev_succ t.tree n, lev_zero]
  have e : ∑ k ∈ Finset.range n, (2 : ℝ) ^ (k + 1) * lev t.tree (k + 1)
      = 2 * ∑ k ∈ Finset.range n, (2 : ℝ) ^ k * lev t.tree (k + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [pow_succ']; ring
  rw [e]
  simp only [pow_succ, pow_zero, one_mul]
  linarith

/-! ## Powers of the operator -/

omit hp8 in
lemma meanOp_bdd {f : TState G h → ℝ} (hf : ∀ t, ‖f t‖ ≤ B) (t : TState G h) :
    ‖meanOp P s r p f t‖ ≤ B + B :=
  norm_visits_le (𝕜 := ℝ) hP hs hr hp _ (g := kidSum f) (norm_kidSum_le (𝕜 := ℝ) hf) _

omit [AddCommGroup G] [DecidableEq G] hP hs hr hp hp8 in
lemma ofReal_bdd {f : TState G h → ℝ} (hf : ∀ t, ‖f t‖ ≤ B) :
    Bdd B (fun t => (f t : ℂ)) := fun t => by
  rw [Complex.norm_real]
  exact hf t

omit hp8 in
lemma lin (hh : 1 ≤ h) {f g : TState G h → ℝ} {Bf Bg : ℝ} (hf : ∀ t, ‖f t‖ ≤ Bf)
    (hg : ∀ t, ‖g t‖ ≤ Bg) (c : ℝ) :
    (∀ t, meanOp P s r p (fun x => c * f x + g x) t
        = c * meanOp P s r p f t + meanOp P s r p g t) ∧
      nu P s r p (fun x => c * f x + g x) = c * nu P s r p f + nu P s r p g := by
  obtain ⟨C, _, H⟩ := OperatorPiece_holds h hh
  have hr2 : ‖(r : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.1]
    exact hr.2.trans one_le_two
  have hp2 : ‖(p : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hp.1]
    exact hp.2.trans one_le_two
  have H' := (((H G P δ hP s hs r p hr2 hp2).2.2 (fun t => (f t : ℂ)) (fun t => (g t : ℂ))
    (max Bf Bg) (ofReal_bdd fun t => (hf t).trans (le_max_left _ _))
    (ofReal_bdd fun t => (hg t).trans (le_max_right _ _))).2.2.2.2 (c : ℂ))
  have e : (fun x => (c : ℂ) * (f x : ℂ) + (g x : ℂ))
      = fun x => ((c * f x + g x : ℝ) : ℂ) := by
    funext x
    push_cast
    rfl
  rw [e] at H'
  simp only [meanOp_cast, nu_cast] at H'
  exact ⟨fun t => by exact_mod_cast H'.1 t, by exact_mod_cast H'.2.1⟩

lemma iterate_le (hh : 1 ≤ h) {f : TState G h → ℝ} (hf : ∀ t, ‖f t‖ ≤ B) (n : ℕ) (t : TState G h) :
    ‖(meanOp P s r p)^[n] f t‖ ≤ B * (1 / 2) ^ n * Phi t := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf t)
  have hPhi : ∀ u : TState G h, ‖Phi u‖ ≤ top h := fun u => by
    rw [Real.norm_of_nonneg (zero_le_one.trans (one_le_Phi hh u))]
    exact Phi_le hh u
  induction n generalizing t with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, mul_one]
    exact (hf t).trans (le_mul_of_one_le_right hB (one_le_Phi hh t))
  | succ n ih =>
    set c : ℝ := B * (1 / 2) ^ n with hc
    have hc0 : 0 ≤ c := by positivity
    set g := (meanOp P s r p)^[n] f with hg
    have hgb : ∀ u, ‖g u‖ ≤ c * top h := fun u =>
      (ih u).trans (mul_le_mul_of_nonneg_left (Phi_le hh u) hc0)
    -- `c Φ + e g` is nonnegative for `e = ±1`
    have key : ∀ e : ℝ, ‖e‖ = 1 → 0 ≤ e * meanOp P s r p g t + c * meanOp P s r p Phi t := by
      intro e he
      have h1 : ∀ u, ‖c * Phi u‖ ≤ c * top h := fun u => by
        rw [norm_mul, Real.norm_of_nonneg hc0]
        exact mul_le_mul_of_nonneg_left (hPhi u) hc0
      have h2 := (lin hP hs hr hp hh hgb h1 e).1 t
      have h3 := (lin hP hs hr hp hh hPhi (g := fun _ => 0) (Bg := 0) (by simp) c).1 t
      have h4 := (lin hP hs hr hp hh hPhi (g := fun _ => 0) (Bg := 0) (by simp) 0).1 t
      have h5 := (lin hP hs hr hp hh (f := fun _ : TState G h => (0 : ℝ)) (Bf := 0) (by simp)
        (g := fun _ => 0) (Bg := 0) (by simp) 1).1 t
      simp only [add_zero, zero_mul, mul_zero, one_mul, zero_add] at h3 h4 h5
      have h0 : meanOp P s r p (fun _ : TState G h => (0 : ℝ)) t = 0 := by linarith
      rw [h0, add_zero] at h3
      rw [h3] at h2
      rw [← h2]
      refine meanOp_nonneg hP hs hr hp (fun u => ?_) t
      have := ih u
      have he' : ‖e * g u‖ ≤ c * Phi u := by rwa [norm_mul, he, one_mul]
      rw [Real.norm_eq_abs] at he'
      linarith [(abs_le.1 he').1]
    have k1 := key 1 (by simp)
    have k2 := key (-1) (by simp)
    have h6 := mul_le_mul_of_nonneg_left (meanOp_Phi hP hs hr hp hp8 hh t) hc0
    rw [Function.iterate_succ_apply', ← hg, Real.norm_eq_abs, abs_le,
      show B * (1 / 2) ^ (n + 1) * Phi t = c * (Phi t / 2) by rw [hc, pow_succ]; ring]
    constructor <;> linarith

omit hp8 in
lemma norm_nu {f : TState G h → ℝ} (hf : ∀ t, ‖f t‖ ≤ B) : ‖nu P s r p f‖ ≤ B := by
  unfold nu rootMean
  exact norm_oldSum_le (𝕜 := ℝ) hr _ fun a _ => norm_emitSum_le (𝕜 := ℝ) hs hp a fun _ _ =>
    norm_visits_le (𝕜 := ℝ) hP hs hr hp _ (fun _ => hf _) _

lemma summable_nu (hh : 1 ≤ h) {f : TState G h → ℝ} (hf : ∀ t, ‖f t‖ ≤ B) :
    Summable (fun n => nu P s r p ((meanOp P s r p)^[n] f)) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf fun _ => blank)
  refine Summable.of_norm_bounded (g := fun n => B * top h * (1 / 2) ^ n)
    (summable_geometric_two.mul_left _) fun n => norm_nu hP hs hr hp fun t => ?_
  refine (iterate_le hP hs hr hp hp8 hh hf n t).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Phi_le hh t) hB) (by positivity)

omit hp8 in
lemma iterate_bdd {f : TState G h → ℝ} (hf : ∀ t, ‖f t‖ ≤ B) (n : ℕ) :
    ∃ C, ∀ t, ‖(meanOp P s r p)^[n] f t‖ ≤ C := by
  induction n with
  | zero => exact ⟨B, hf⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C + C, fun t => ?_⟩
    rw [Function.iterate_succ_apply']
    exact meanOp_bdd hP hs hr hp hC t

omit hp8 in
lemma iterate_lin (hh : 1 ≤ h) {f g : TState G h → ℝ} {Bf Bg : ℝ} (hf : ∀ t, ‖f t‖ ≤ Bf)
    (hg : ∀ t, ‖g t‖ ≤ Bg) (c : ℝ) (n : ℕ) :
    (meanOp P s r p)^[n] (fun x => c * f x + g x)
      = fun t => c * (meanOp P s r p)^[n] f t + (meanOp P s r p)^[n] g t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨C, hC⟩ := iterate_bdd hP hs hr hp hf n
    obtain ⟨D, hD⟩ := iterate_bdd hP hs hr hp hg n
    funext t
    simp only [Function.iterate_succ_apply', ih]
    exact (lin hP hs hr hp hh hC hD c).1 t

/-- `ν` of the linear system, summed. -/
lemma system (hh : 1 ≤ h) {f V : TState G h → ℝ} {a c Bf BV : ℝ} (hf : ∀ t, ‖f t‖ ≤ Bf)
    (hV : ∀ t, ‖V t‖ ≤ BV) (heq : ∀ t, V t - meanOp P s r p V t + a * Ffun t = f t)
    (hc : nu P s r p V = c) :
    c = (∑' n, nu P s r p ((meanOp P s r p)^[n] f))
      - a * ∑' n, nu P s r p ((meanOp P s r p)^[n] (Ffun (G := G) (h := h))) := by
  have hF : ∀ t : TState G h, ‖(Ffun t : ℝ)‖ ≤ 1 := fun t => by
    unfold Ffun
    split <;> simp
  set w : TState G h → ℝ := fun t => -a * Ffun t + f t with hw
  have hwb : ∀ t, ‖w t‖ ≤ ‖a‖ + Bf := fun t => by
    refine (norm_add_le _ _).trans (add_le_add ?_ (hf t))
    rw [norm_mul, norm_neg]
    exact mul_le_of_le_one_right (norm_nonneg _) (hF t)
  have hV' : V = fun t => 1 * meanOp P s r p V t + w t := by
    funext t
    have := heq t
    simp only [hw]
    linarith
  have step : ∀ n, nu P s r p ((meanOp P s r p)^[n] V)
      = nu P s r p ((meanOp P s r p)^[n + 1] V)
        + (nu P s r p ((meanOp P s r p)^[n] f)
          - a * nu P s r p ((meanOp P s r p)^[n] (Ffun (G := G) (h := h)))) := by
    intro n
    have h1 := iterate_lin hP hs hr hp hh (meanOp_bdd hP hs hr hp hV) hwb 1 n
    rw [← hV'] at h1
    have h2 : (meanOp P s r p)^[n] w = fun t => -a * (meanOp P s r p)^[n] Ffun t
        + (meanOp P s r p)^[n] f t := iterate_lin hP hs hr hp hh hF hf (-a) n
    obtain ⟨C, hC⟩ := iterate_bdd hP hs hr hp (meanOp_bdd hP hs hr hp hV) n
    obtain ⟨D, hD⟩ := iterate_bdd hP hs hr hp hwb n
    obtain ⟨E, hE⟩ := iterate_bdd hP hs hr hp hF n
    obtain ⟨E', hE'⟩ := iterate_bdd hP hs hr hp hf n
    rw [h1, (lin hP hs hr hp hh hC hD 1).2, h2, (lin hP hs hr hp hh hE hE' (-a)).2,
      Function.iterate_succ_apply]
    ring
  have tel : ∀ N, c = nu P s r p ((meanOp P s r p)^[N] V)
      + ((∑ n ∈ Finset.range N, nu P s r p ((meanOp P s r p)^[n] f))
        - a * ∑ n ∈ Finset.range N,
            nu P s r p ((meanOp P s r p)^[n] (Ffun (G := G) (h := h)))) := by
    intro N
    induction N with
    | zero => simp [hc]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linear_combination ih + step N
  have l1 := (summable_nu hP hs hr hp hp8 hh hV).tendsto_atTop_zero
  have l2 := (summable_nu hP hs hr hp hp8 hh hf).hasSum.tendsto_sum_nat
  have l3 := (summable_nu hP hs hr hp hp8 hh hF).hasSum.tendsto_sum_nat
  have L := l1.add (l2.sub (l3.const_mul a))
  rw [zero_add] at L
  exact tendsto_nhds_unique (tendsto_const_nhds.congr tel) L

end StrongKill

open StrongKill OrderAux

theorem StrongKillingPiece_holds : StrongKillingPiece := by
  intro h hh lam hlam
  have hs0 : 0 < sOf lam := div_pos hlam (by linarith)
  have hs1 : sOf lam < 1 := (div_lt_one (by linarith)).2 (by linarith)
  refine ⟨1, min (sOf lam) (1 - sOf lam), one_pos, lt_min hs0 (sub_pos.2 hs1), ?_⟩
  intro G _ _ P δ hP _ r p hrs hpI
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨h1, h2⟩ := abs_le.1 hrs
    have := min_le_left (sOf lam) (1 - sOf lam)
    have := min_le_right (sOf lam) (1 - sOf lam)
    exact ⟨by linarith, by linarith⟩
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hpI.1], by linarith [hpI.2]⟩
  have hF : ∀ t : TState G h, ‖(Ffun t : ℝ)‖ ≤ 1 := fun t => by
    unfold Ffun
    split <;> simp
  have hS := summable_nu hP hs hr hp hpI.2 hh hF
  refine ⟨hS, ?_, fun f c V a ⟨Bf, hf⟩ ⟨⟨BV, hV⟩, heq, hc⟩ =>
    ⟨summable_nu hP hs hr hp hpI.2 hh hf, system hP hs hr hp hpI.2 hh hf hV heq hc⟩⟩
  have h1 : nu P (sOf lam) r p (Ffun (G := G) (h := h)) = 1 := by
    obtain ⟨C, _, H⟩ := OperatorPiece_holds h hh
    have hr2 : ‖(r : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr.1]
      exact hr.2.trans one_le_two
    have hp2 : ‖(p : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hp.1]
      exact hp.2.trans one_le_two
    have H1 := (H G P δ hP (sOf lam) hs r p hr2 hp2).1
    have e : (Ffun : TState G h → ℂ) = fun t => ((Ffun t : ℝ) : ℂ) := by
      funext t
      unfold Ffun
      split <;> simp
    rw [e, nu_cast] at H1
    exact_mod_cast H1
  have h0 : ∀ n, 0 ≤ nu P (sOf lam) r p
      ((meanOp P (sOf lam) r p)^[n] (Ffun (G := G) (h := h))) := by
    intro n
    have : ∀ t, 0 ≤ (meanOp P (sOf lam) r p)^[n] (Ffun (G := G) (h := h)) t := by
      induction n with
      | zero =>
        intro t
        rw [Function.iterate_zero_apply]
        unfold Ffun
        split <;> norm_num
      | succ n ih =>
        intro t
        rw [Function.iterate_succ_apply']
        exact meanOp_nonneg hP hs hr hp ih t
    unfold nu rootMean
    exact oldSum_nonneg hr _ fun a _ => emitSum_nonneg hs hp a fun _ _ =>
      visits_nonneg hP hs hr hp _ (fun _ => this _) _
  refine le_trans ?_ (hS.le_tsum 0 fun n _ => h0 n)
  rw [Function.iterate_zero_apply, h1]

end StageB
end ArwLongrange
