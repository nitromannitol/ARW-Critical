/-
The oriented states of the children of a vertex are read off one generation of the exploration:
exploring the depth `h` below `v` from the oriented state of `v`, with the marks of those vertices,
reproduces the nodes of the tree through relative depth `h`.
-/
import HighDimSeeded.Cuts.ManyToOne
import HighDimSeeded.Proofs.VStep
import HighDimSeeded.Proofs.Shared.OSub

set_option autoImplicit false

open ArwMonotonicity ArwThreshold

namespace ArwHighDim.Seeded

namespace ORead

variable {d : ℕ} [NeZero d] (h : ℕ) (ω : Marks d)

open scoped Classical in
/-- What the vertex `u` of the tree puts into an oriented state. -/
private noncomputable def node (u : ℕ) : Option (ONode d) :=
  if Alive false h ω u then
    some (odir (ω u).1, (data false h ω u).2, (ω u).2.1, decide (IsNew false h ω u),
      decide (Alive false h ω (2 * u + 1)), decide (Alive false h ω (2 * u + 2)))
  else none

private lemma ostate_eq (v : ℕ) (j : Fin (2 ^ h - 1)) :
    ostate h ω v j = node h ω (osub v j.val) := rfl

private lemma isSome_node (u : ℕ) : (node h ω u).isSome = true ↔ Alive false h ω u := by
  unfold node
  split <;> simp [*]

/-- The earlier vertices whose bit the vertex `u` can read. -/
private noncomputable def prior (u : ℕ) : Finset ℕ :=
  (Finset.range u).filter fun j =>
    (data false h ω j).1 = true ∧ Below (top h u) j ∧ pos ω j = pos ω u

omit [NeZero d] in
private lemma data_snd (u : ℕ) :
    (data false h ω u).2
      = if hp : (prior h ω u).Nonempty then (ω ((prior h ω u).max' hp)).2.1 else (ω u).2.2.1 := by
  have key : ∀ T : Finset ℕ, T = prior h ω u →
      (if hp : T.Nonempty then (ω (T.max' hp)).2.1 else (ω u).2.2.1)
        = if hp : (prior h ω u).Nonempty then (ω ((prior h ω u).max' hp)).2.1
          else (ω u).2.2.1 := by
    rintro T rfl
    rfl
  rw [data]
  dsimp only
  refine key _ ?_
  ext a
  simp [prior]
  exact and_comm

omit [NeZero d] in
private lemma isNew_iff (u : ℕ) : IsNew false h ω u ↔ ¬ (prior h ω u).Nonempty := by
  simp [IsNew, Alive, prior, Finset.Nonempty]

variable (hg : OGood ω)
include hg

omit [NeZero d] in
private lemma alive_child (u : ℕ) (hu : Alive false h ω u) (c : ℕ) (hc : c < 2) :
    Alive false h ω (2 * u + 1 + c)
      ↔ c + (ω u).2.1.toNat < 1 + (data false h ω u).2.toNat := by
  have hk : 2 * u + 1 + c ≠ 0 := by omega
  have hp : parent (2 * u + 1 + c) = u := by unfold parent; omega
  have hcn : childNo (2 * u + 1 + c) = c := by unfold childNo; omega
  unfold Alive at hu ⊢
  rw [data]
  simp only [dite_eq_right hk, hp, hcn, (hg _).2, hu, Bool.true_and, decide_eq_true_eq]

private lemma step_eq (u : ℕ) : nbr (0 : Site d) (odir (ω u).1) = (ω u).1 := by
  obtain ⟨e, he⟩ := (hg u).1
  exact Classical.epsilon_spec (p := fun e => nbr (0 : Site d) e = (ω u).1) ⟨e, he.symm⟩

omit [NeZero d] hg in
private lemma pos_of_ne (k : ℕ) (hk : k ≠ 0) : pos ω k = pos ω (parent k) + (ω k).1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [pos]

/-- Positions in a forest which has the true nodes below `k` are the true positions seen
from `v`. -/
private lemma opos_eq (v k : ℕ) (F : OForest d) (hF : ∀ i < k, F i = node h ω (osub v i)) :
    ∀ i < k, Alive false h ω (osub v i) → opos F i + pos ω v = pos ω (osub v i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro hik hal
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [opos, osub_zero, zero_add]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      have hm0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
      have hlt : parent (m + 1) < m + 1 := by unfold parent; omega
      have hpa : Alive false h ω (osub v (parent (m + 1))) := by
        rw [← parent_osub v hm0]
        exact VStep.alive_parent false h ω _ (osub_ne_zero v hm0) hal
      have hstep : (F (m + 1)).elim 0 (fun n => nbr (0 : Site d) n.1)
          = (ω (osub v (m + 1))).1 := by
        rw [hF _ hik, node, ite_eq_left hal]
        exact step_eq ω hg _
      rw [opos, hstep, add_right_comm, ih _ hlt (hlt.trans hik) hpa,
        pos_of_ne ω _ (osub_ne_zero v hm0), parent_osub v hm0]

/-- Processing a vertex of relative depth `h` puts its true node into the forest. -/
private lemma oAdd_eq (v k : ℕ) (hk : gen k = h) (hk0 : k ≠ 0) (F : OForest d)
    (hF : ∀ i < k, F i = node h ω (osub v i)) (hal : Alive false h ω (osub v k)) :
    oAdd F k (ocmark (ω (osub v k))) = Function.update F k (node h ω (osub v k)) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, c = ocmark (ω (osub v k)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = opos F (parent k) + nbr (0 : Site d) c.1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Finset ℕ,
      P = (Finset.range k).filter fun j => (F j).isSome = true ∧ opos F j = x := ⟨_, rfl⟩
  have hu0 : osub v k ≠ 0 := osub_ne_zero v hk0
  have hpk : parent k < k := by unfold parent; omega
  have hop := opos_eq h ω hg v k F hF
  have hpal : Alive false h ω (osub v (parent k)) := by
    rw [← parent_osub v hk0]
    exact VStep.alive_parent false h ω _ hu0 hal
  have hxp : x + pos ω v = pos ω (osub v k) := by
    have e : nbr (0 : Site d) c.1 = (ω (osub v k)).1 := by
      rw [hc]
      exact step_eq ω hg _
    rw [hx, e, add_right_comm, hop _ hpk hpal, pos_of_ne ω _ hu0, parent_osub v hk0]
  have htop : top h (osub v k) = v := by
    have e : (min (h : ℕ∞) (gen (osub v k) : ℕ∞)).toNat = h := by
      rw [gen_osub rfl, hk, min_eq_left (by exact_mod_cast Nat.le_add_left _ _), ENat.toNat_natCast]
    rw [top, e]
    exact parent_iter_osub_top hk
  have himg : prior h ω (osub v k) = P.image (osub v) := by
    ext a
    simp only [prior, hP, Finset.mem_filter, Finset.mem_range, Finset.mem_image, htop,
      OSub.below_iff]
    constructor
    · rintro ⟨ha, hala, ⟨j, rfl⟩, hpos⟩
      have hjk : j < k := (OSub.osub_strictMono v).lt_iff_lt.1 ha
      refine ⟨j, ⟨hjk, ?_, ?_⟩, rfl⟩
      · rw [hF j hjk, isSome_node]
        exact hala
      · apply add_right_cancel (b := pos ω v)
        rw [hop j hjk hala, hxp, hpos]
    · rintro ⟨j, ⟨hjk, hsome, hpos⟩, rfl⟩
      have halj : Alive false h ω (osub v j) := by rwa [hF j hjk, isSome_node] at hsome
      refine ⟨OSub.osub_strictMono v hjk, halj, ⟨j, rfl⟩, ?_⟩
      rw [← hop j hjk halj, hpos, hxp]
  have hmax : ∀ (T : Finset ℕ) (hT : T.Nonempty) (hne : P.Nonempty), T = P.image (osub v) →
      T.max' hT = osub v (P.max' hne) := by
    rintro T hT hne rfl
    exact Finset.max'_image (OSub.osub_strictMono v).monotone _ _
  have hold : (if hp : P.Nonempty then (F (P.max' hp)).elim false (fun n => n.2.2.1) else c.2.2)
      = (data false h ω (osub v k)).2 := by
    rw [data_snd]
    by_cases hne : P.Nonempty
    · have hne' : (prior h ω (osub v k)).Nonempty := by
        rw [himg]
        exact hne.image _
      rw [dite_eq_left hne, dite_eq_left hne', hmax _ hne' hne himg]
      have hm := Finset.max'_mem P hne
      generalize P.max' hne = m at hm ⊢
      rw [hP, Finset.mem_filter, Finset.mem_range] at hm
      obtain ⟨hmk, hms, -⟩ := hm
      rw [hF m hmk, isSome_node] at hms
      rw [hF m hmk, node, ite_eq_left hms]
      rfl
    · have hne' : ¬ (prior h ω (osub v k)).Nonempty := by
        rw [himg, Finset.image_nonempty]
        exact hne
      rw [dite_eq_right hne, dite_eq_right hne', hc]
      rfl
  have hnew : (!decide P.Nonempty) = decide (IsNew false h ω (osub v k)) := by
    rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, isNew_iff,
      himg, Finset.image_nonempty]
  have h0 : Alive false h ω (2 * osub v k + 1)
      ↔ 0 + (ω (osub v k)).2.1.toNat < 1 + (data false h ω (osub v k)).2.toNat :=
    alive_child h ω hg _ hal 0 two_pos
  have h1 : Alive false h ω (2 * osub v k + 2)
      ↔ 1 + (ω (osub v k)).2.1.toNat < 1 + (data false h ω (osub v k)).2.toNat :=
    alive_child h ω hg _ hal 1 one_lt_two
  rw [← hc]
  unfold oAdd
  dsimp only
  rw [← hx, ← hP, hold]
  congr 1
  rw [node, ite_eq_left hal]
  refine congrArg some (Prod.ext (by rw [hc]; rfl) (Prod.ext rfl (Prod.ext (by rw [hc]; rfl)
    (Prod.ext hnew (Prod.ext ?_ ?_)))))
  · show (!(c.2.1 && !(data false h ω (osub v k)).2)) = decide (Alive false h ω (2 * osub v k + 1))
    have e : c.2.1 = (ω (osub v k)).2.1 := by rw [hc]; rfl
    rw [e, Bool.eq_iff_iff, decide_eq_true_eq, h0]
    cases (ω (osub v k)).2.1 <;> cases (data false h ω (osub v k)).2 <;> simp
  · show ((data false h ω (osub v k)).2 && !c.2.1) = decide (Alive false h ω (2 * osub v k + 2))
    have e : c.2.1 = (ω (osub v k)).2.1 := by rw [hc]; rfl
    rw [e, Bool.eq_iff_iff, decide_eq_true_eq, h1]
    cases (ω (osub v k)).2.1 <;> cases (data false h ω (osub v k)).2 <;> simp

omit hg in
/-- A vertex is asked for by its parent exactly when it exists. -/
private lemma oPending_iff (v k : ℕ) (hk0 : k ≠ 0) (F : OForest d)
    (hF : F (parent k) = node h ω (osub v (parent k))) :
    oPending F k = true ↔ Alive false h ω (osub v k) := by
  classical
  obtain ⟨w, hw⟩ := child_parent hk0
  have hcn : childNo k = w.val := by
    have := w.isLt
    unfold parent at hw
    unfold childNo
    omega
  have hu : osub v k = 2 * osub v (parent k) + 1 + w.val := by
    conv_lhs => rw [hw]
    exact osub_child _ _ _
  unfold oPending
  rw [hF]
  by_cases hap : Alive false h ω (osub v (parent k))
  · rw [node, ite_eq_left hap, hu, hcn]
    simp only [Option.elim_some]
    fin_cases w <;> simp
  · rw [node, ite_eq_right hap]
    simp only [Option.elim_none, Bool.false_eq_true, false_iff]
    intro hal
    have := VStep.alive_parent false h ω _ (osub_ne_zero v hk0) hal
    rw [parent_osub v hk0] at this
    exact hap this

/-- The exploration of the depth `h` below `v`, one vertex at a time. -/
private lemma run (hh : 1 ≤ h) (v : ℕ) : ∀ n ≤ 2 ^ h, ∀ i,
    oRun (fun k => ocmark (ω (osub v k))) (List.range' (2 ^ h - 1) n) (oForest (ostate h ω v)) i
      = if i < 2 ^ h - 1 + n then node h ω (osub v i) else none := by
  intro n
  induction n with
  | zero =>
      intro _ i
      show oForest (ostate h ω v) i = _
      rw [Nat.add_zero]
      unfold oForest
      split
      · exact ostate_eq h ω v _
      · rfl
  | succ n ih =>
      intro hn i
      have ih' := ih (by omega)
      obtain ⟨G, hG⟩ : ∃ G, G = oRun (fun k => ocmark (ω (osub v k)))
          (List.range' (2 ^ h - 1) n) (oForest (ostate h ω v)) := ⟨_, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k, k = 2 ^ h - 1 + n := ⟨_, rfl⟩
      have h2 : 2 ≤ 2 ^ h := Nat.le_self_pow (by omega) 2
      have hk0 : k ≠ 0 := by omega
      have hgen : gen k = h := by
        rw [gen_eq_iff, pow_succ]
        omega
      have hstep : oRun (fun k => ocmark (ω (osub v k))) (List.range' (2 ^ h - 1) (n + 1))
          (oForest (ostate h ω v))
            = if oPending G k then oAdd G k (ocmark (ω (osub v k))) else G := by
        rw [List.range'_1_concat, ← hk, hG]
        unfold oRun
        rw [List.foldl_append]
        rfl
      have hGlt : ∀ j < k, G j = node h ω (osub v j) := fun j hj => by
        rw [hG, ih' j, ite_eq_left (by omega)]
      have hGi : G i = if i < k then node h ω (osub v i) else none := by
        rw [hG, ih' i, hk]
      have hpk : parent k < k := by unfold parent; omega
      have hpend := oPending_iff h ω v k hk0 G (hGlt _ hpk)
      have hlt : i < 2 ^ h - 1 + (n + 1) ↔ i < k ∨ i = k := by omega
      rw [hstep]
      by_cases hal : Alive false h ω (osub v k)
      · rw [ite_eq_left (hpend.2 hal), oAdd_eq h ω hg v k hgen hk0 G hGlt hal,
          Function.update_apply]
        by_cases hik : i = k
        · rw [ite_eq_left hik, ite_eq_left (hlt.2 (Or.inr hik)), hik]
        · rw [ite_eq_right hik, hGi]
          exact ite_congr (propext (by omega)) (fun _ => rfl) (fun _ => rfl)
      · rw [ite_eq_right (fun hh => hal (hpend.1 hh)), hGi]
        by_cases hik : i = k
        · rw [ite_eq_right (by omega), ite_eq_left (hlt.2 (Or.inr hik)), hik, node,
            ite_eq_right hal]
        · exact ite_congr (propext (by omega)) (fun _ => rfl) (fun _ => rfl)

end ORead

theorem OReadStmt_holds : OReadStmt := by
  intro d _ h hh ω hg v _ w F
  have h16 : 2 ^ 4 ≤ 2 ^ h := Nat.pow_le_pow_right two_pos hh
  have hF : ∀ i < 2 ^ (h + 1) - 1, F i = ORead.node h ω (osub v i) := by
    intro i hi
    refine (ORead.run h ω hg (by omega) v (2 ^ h) le_rfl i).trans (ite_eq_left ?_)
    rw [pow_succ] at hi
    omega
  have hw := w.isLt
  have hchild : osub v (w.val + 1) = 2 * v + 1 + w.val := by
    have e := osub_child v 0 w
    rw [osub_zero] at e
    rw [← e]
    congr 1
    omega
  refine ⟨?_, fun _ => ?_⟩
  · have hlt : w.val + 1 < 2 ^ (h + 1) - 1 := by
      rw [pow_succ]
      omega
    rw [hF _ hlt, ORead.isSome_node, hchild]
  · funext j
    have e : osub (2 * v + 1 + w.val) j.val = osub v (subIx w.val j.val) :=
      (VStep.sub_subIx v w.val j.val hw).symm
    rw [ORead.ostate_eq, e, hF _ ((VStep.subIx_lt_iff _ _ _ hw).2 j.isLt)]

end ArwHighDim.Seeded
