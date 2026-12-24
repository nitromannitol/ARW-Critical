/-
The redirected tree of o.300-302 (the part `RedirectDetStmt` of the cut of `RedirectTreeStmt`).
In `t` the marked vertex `w` is a leaf: it turns the bit at `j` from `0` to `1` and sends nothing.
In `t'` it is replaced by a line which keeps every bit and sends one jump each, and the later
deliveries to `j` go from `(1, 1)` to `(0, 0)`. The two runs are compared delivery by delivery.
-/
import HighDimSeeded.Lower.Proofs.Shared.ReleaseTree
import HighDimSeeded.Lower.Proofs.Shared.TreeBits

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-! ## A list of deliveries -/

/-- The deliveries of the list `l` from the bits `c`: the new bits and the children. -/
private def RedirectDet_run (t : List (Fin 2) → TreeDatum d) (c : Conf (Torus d n))
    (l : List (Torus d n × List (Fin 2))) :
    Conf (Torus d n) × List (Torus d n × List (Fin 2)) :=
  l.foldl (treeDeliver t) (c, [])

private lemma RedirectDet_one (t : List (Fin 2) → TreeDatum d) (c : Conf (Torus d n))
    (v : Torus d n × List (Fin 2)) :
    treeDeliver t (c, []) v =
      (Function.update c v.1 (if (t v.2).1 then none else some 0),
        treeKids v.1 v.2 (t v.2)
          (1 + (if c v.1 = none then 1 else 0) - (if (t v.2).1 then 1 else 0))) := by
  simp [treeDeliver]

private lemma RedirectDet_fold (t : List (Fin 2) → TreeDatum d) (c : Conf (Torus d n))
    (l : List (Torus d n × List (Fin 2))) :
    RedirectDet_run t c l = (bitsRun t c l, kidsRun t c l) := by
  rw [RedirectDet_run, fold_treeDeliver, List.nil_append]

private lemma RedirectDet_acc (t : List (Fin 2) → TreeDatum d)
    (l : List (Torus d n × List (Fin 2))) (c : Conf (Torus d n))
    (acc : List (Torus d n × List (Fin 2))) :
    l.foldl (treeDeliver t) (c, acc) =
      ((RedirectDet_run t c l).1, acc ++ (RedirectDet_run t c l).2) := by
  rw [fold_treeDeliver, RedirectDet_fold]

private lemma RedirectDet_cons (t : List (Fin 2) → TreeDatum d) (c : Conf (Torus d n))
    (v : Torus d n × List (Fin 2)) (l : List (Torus d n × List (Fin 2))) :
    RedirectDet_run t c (v :: l) =
      ((RedirectDet_run t (treeDeliver t (c, []) v).1 l).1,
        (treeDeliver t (c, []) v).2 ++ (RedirectDet_run t (treeDeliver t (c, []) v).1 l).2) :=
  RedirectDet_acc t l _ _

private lemma RedirectDet_append (t : List (Fin 2) → TreeDatum d) (c : Conf (Torus d n))
    (l m : List (Torus d n × List (Fin 2))) :
    RedirectDet_run t c (l ++ m) =
      ((RedirectDet_run t (RedirectDet_run t c l).1 m).1,
        (RedirectDet_run t c l).2 ++ (RedirectDet_run t (RedirectDet_run t c l).1 m).2) := by
  conv_lhs => unfold RedirectDet_run
  rw [List.foldl_append]
  exact RedirectDet_acc t m _ _

/-! ## Addresses of the children -/

private lemma RedirectDet_mem (t : List (Fin 2) → TreeDatum d)
    (l : List (Torus d n × List (Fin 2))) (c : Conf (Torus d n))
    (x : Torus d n × List (Fin 2)) (hx : x ∈ (RedirectDet_run t c l).2) :
    ∃ v ∈ l, ∃ i : Fin 2, ((t v.2).2 i).2 = true ∧
      x = (tstep v.1 ((t v.2).2 i).1, v.2 ++ [i]) := by
  rw [RedirectDet_fold] at hx
  obtain ⟨l1, v, l2, rfl, hv⟩ := mem_kidsRun t _ _ hx
  obtain ⟨i, _, h1, h2⟩ := mem_treeKids.1 hv
  exact ⟨v, by simp, i, h1, h2⟩

private lemma RedirectDet_lt_append {a b : List (Fin 2)} (h : a < b) :
    a.length = b.length → ∀ x y : List (Fin 2), a ++ x < b ++ y := by
  change List.Lex (· < ·) a b at h
  induction h with
  | nil => intro hl; simp at hl
  | rel h => intro _ x y; exact List.Lex.rel h
  | cons _ ih => intro hl x y; exact List.Lex.cons (ih (by simpa using hl) x y)

private lemma RedirectDet_kids_sorted (y : Torus d n) (w : List (Fin 2)) (D : TreeDatum d)
    (m : ℕ) : (treeKids y w D m).Pairwise (fun a b => a.2 < b.2) := by
  unfold treeKids
  rw [List.pairwise_map]
  refine ((List.pairwise_lt_finRange 2).filter _).imp fun h => ?_
  exact List.Lex.append_left _ (List.Lex.rel h) w

private lemma RedirectDet_sorted (t : List (Fin 2) → TreeDatum d) (k : ℕ)
    (l : List (Torus d n × List (Fin 2))) (c : Conf (Torus d n))
    (hl : ∀ v ∈ l, v.2.length = k) (hs : l.Pairwise (fun a b => a.2 < b.2)) :
    (RedirectDet_run t c l).2.Pairwise (fun a b => a.2 < b.2) := by
  induction l generalizing c with
  | nil => simp [RedirectDet_run]
  | cons v l ih =>
    rw [List.pairwise_cons] at hs
    rw [RedirectDet_cons, List.pairwise_append]
    refine ⟨?_, ih _ (fun u hu => hl u (List.mem_cons_of_mem _ hu)) hs.2, fun a ha b hb => ?_⟩
    · rw [RedirectDet_one]
      exact RedirectDet_kids_sorted _ _ _ _
    · rw [RedirectDet_one] at ha
      simp only [treeKids, List.mem_map] at ha
      obtain ⟨i, _, rfl⟩ := ha
      obtain ⟨u, hu, i', _, rfl⟩ := RedirectDet_mem t l _ b hb
      exact RedirectDet_lt_append (hs.1 u hu)
        ((hl v List.mem_cons_self).trans (hl u (List.mem_cons_of_mem _ hu)).symm) _ _

/-! ## The levels and the trace -/

private lemma RedirectDet_order (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n))
    (j : Torus d n) (k : ℕ) :
    (treeLevels t st j k).2.Pairwise (fun a b => a.2 < b.2) := by
  induction k with
  | zero => exact RedirectDet_kids_sorted _ _ _ _
  | succ k ih =>
    exact RedirectDet_sorted t (k + 1) _ _ (levels_length t st j k) ih

private lemma RedirectDet_split (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n))
    (j : Torus d n) (k b : ℕ) (h : k ≤ b) :
    ∃ R, trace t st j b = trace t st j k ++ R ∧ ∀ v ∈ R, k < v.2.length := by
  induction b, h using Nat.le_induction with
  | base => exact ⟨[], by simp, by simp⟩
  | succ b hb ih =>
    obtain ⟨R, hR, hlen⟩ := ih
    refine ⟨R ++ (treeLevels t st j b).2, ?_, fun v hv => ?_⟩
    · rw [trace_succ, hR, List.append_assoc]
    · rcases List.mem_append.1 hv with hv | hv
      · exact hlen v hv
      · rw [levels_length t st j b v hv]
        omega

/-! ## Steps on the torus -/

private lemma RedirectDet_step_ne (x : Torus d n) (e : Fin d × Bool) : tstep x e ≠ x := by
  have : Fact (1 < 2 * n + 2) := ⟨by omega⟩
  intro h
  have := congrFun h e.1
  simp only [tstep, Function.update_self, add_eq_left] at this
  split at this
  · exact one_ne_zero this
  · exact one_ne_zero (neg_eq_zero.1 this)

private lemma RedirectDet_step_back (x : Torus d n) (e : Fin d × Bool) :
    tstep (tstep x e) (e.1, !e.2) = x := by
  obtain ⟨a, s⟩ := e
  funext i
  by_cases hi : i = a
  · subst hi
    cases s <;> simp [tstep]
  · simp [tstep, Function.update_of_ne hi]

/-! ## The two runs -/

/-- A line vertex keeps the bit which it meets and sends one jump. -/
private lemma RedirectDet_line (t : List (Fin 2) → TreeDatum d) (c : Conf (Torus d n))
    (s : Torus d n) (a : List (Fin 2)) (hc : c s = some 0 ∨ c s = none)
    (h1 : (t a).1 = decide (c s = none)) (h2 : ((t a).2 0).2 = true) :
    treeDeliver t (c, []) (s, a) = (c, [(tstep s ((t a).2 0).1, a ++ [0])]) := by
  have hk : treeKids s a (t a) 1 = [(tstep s ((t a).2 0).1, a ++ [0])] := by
    simp [treeKids, List.finRange_succ, h2]
  rw [RedirectDet_one]
  dsimp only
  rcases hc with hc | hc
  · have h1' : (t a).1 = false := by simp [h1, hc]
    have hu : Function.update c s (some 0) = c := by rw [← hc, Function.update_eq_self]
    simp [h1', hc, hu, hk]
  · have h1' : (t a).1 = true := by simp [h1, hc]
    have hu : Function.update c s none = c := by rw [← hc, Function.update_eq_self]
    simp [h1', hc, hu, hk]

/-- After the bit at `j` has become `1` in `t` and stayed `0` in `t'`. -/
private lemma RedirectDet_shadow (t t' : List (Fin 2) → TreeDatum d) (j : Torus d n)
    (l : List (Torus d n × List (Fin 2))) (c : Conf (Torus d n)) (hc : c j = none)
    (h1 : ∀ v ∈ l, v.1 = j →
      (t v.2).1 = true ∧ (t' v.2).1 = false ∧ (t' v.2).2 = (t v.2).2)
    (h2 : ∀ v ∈ l, v.1 ≠ j → t' v.2 = t v.2) :
    RedirectDet_run t' (Function.update c j (some 0)) l =
        (Function.update (RedirectDet_run t c l).1 j (some 0), (RedirectDet_run t c l).2) ∧
      (RedirectDet_run t c l).1 j = none := by
  induction l generalizing c with
  | nil => exact ⟨rfl, hc⟩
  | cons v l ih =>
    have key : treeDeliver t' (Function.update c j (some 0), []) v =
          (Function.update (treeDeliver t (c, []) v).1 j (some 0), (treeDeliver t (c, []) v).2) ∧
        (treeDeliver t (c, []) v).1 j = none := by
      rw [RedirectDet_one, RedirectDet_one]
      by_cases hv : v.1 = j
      · obtain ⟨a, b, e⟩ := h1 v List.mem_cons_self hv
        have hu : Function.update c j none = c := by rw [← hc, Function.update_eq_self]
        have hk : ∀ m, treeKids v.1 v.2 (t' v.2) m = treeKids v.1 v.2 (t v.2) m := fun m => by
          simp [treeKids, e]
        rw [hv] at hk ⊢
        simp [a, b, hc, hu, hk]
      · have e := h2 v List.mem_cons_self hv
        refine ⟨?_, by dsimp only; rw [Function.update_of_ne (Ne.symm hv), hc]⟩
        rw [e, Function.update_of_ne hv, Function.update_comm (Ne.symm hv)]
    obtain ⟨hstep, hj⟩ := key
    obtain ⟨ih1, ih2⟩ := ih _ hj (fun u hu => h1 u (List.mem_cons_of_mem _ hu))
      (fun u hu => h2 u (List.mem_cons_of_mem _ hu))
    rw [RedirectDet_cons, RedirectDet_cons, hstep]
    exact ⟨by rw [ih1], ih2⟩

/-- The level of the parent of `w`: only the site of the child `w` changes. -/
private lemma RedirectDet_parent (t t' : List (Fin 2) → TreeDatum d)
    (φ : Torus d n × List (Fin 2) → Torus d n × List (Fin 2))
    (l : List (Torus d n × List (Fin 2))) (c : Conf (Torus d n))
    (h : ∀ v ∈ l, ∀ c : Conf (Torus d n), treeDeliver t' (c, []) v =
      ((treeDeliver t (c, []) v).1, (treeDeliver t (c, []) v).2.map φ)) :
    RedirectDet_run t' c l = ((RedirectDet_run t c l).1, (RedirectDet_run t c l).2.map φ) := by
  induction l generalizing c with
  | nil => rfl
  | cons v l ih =>
    rw [RedirectDet_cons, RedirectDet_cons, h v List.mem_cons_self,
      ih _ fun u hu => h u (List.mem_cons_of_mem _ hu), List.map_append]

/-- The depth of `w`: `t` turns the bit at `j` to `1` there, `t'` sends the line past `j`. -/
private lemma RedirectDet_mark (t t' : List (Fin 2) → TreeDatum d) (j s : Torus d n)
    (w : List (Fin 2)) (c : Conf (Torus d n)) (A B : List (Torus d n × List (Fin 2)))
    (z : Torus d n × List (Fin 2)) (hA : ∀ v ∈ A, t' v.2 = t v.2)
    (hj : (RedirectDet_run t c A).1 j = some 0) (hw : (t w).1 = true)
    (hz : treeDeliver t' ((RedirectDet_run t c A).1, []) (s, w) =
      ((RedirectDet_run t c A).1, [z]))
    (h1 : ∀ v ∈ B, v.1 = j →
      (t v.2).1 = true ∧ (t' v.2).1 = false ∧ (t' v.2).2 = (t v.2).2)
    (h2 : ∀ v ∈ B, v.1 ≠ j → t' v.2 = t v.2) :
    let c1 := Function.update (RedirectDet_run t c A).1 j none
    RedirectDet_run t c (A ++ (j, w) :: B) =
        ((RedirectDet_run t c1 B).1, (RedirectDet_run t c A).2 ++ (RedirectDet_run t c1 B).2) ∧
      RedirectDet_run t' c (A ++ (s, w) :: B) =
        (Function.update (RedirectDet_run t c1 B).1 j (some 0),
          (RedirectDet_run t c A).2 ++ z :: (RedirectDet_run t c1 B).2) ∧
      (RedirectDet_run t c1 B).1 j = none := by
  intro c1
  have hAt : RedirectDet_run t' c A = RedirectDet_run t c A := by
    refine List.foldl_ext _ _ _ fun q v hv => ?_
    simp only [treeDeliver, hA v hv]
  have hd : treeDeliver t ((RedirectDet_run t c A).1, []) (j, w) = (c1, []) := by
    rw [RedirectDet_one]
    simp [hw, hj, treeKids, c1]
  have hc1 : Function.update c1 j (some 0) = (RedirectDet_run t c A).1 := by
    rw [Function.update_idem, ← hj, Function.update_eq_self]
  obtain ⟨hsh, hshj⟩ :=
    RedirectDet_shadow t t' j B c1 (Function.update_self _ _ _) h1 h2
  rw [hc1] at hsh
  refine ⟨?_, ?_, hshj⟩
  · rw [RedirectDet_append, RedirectDet_cons, hd]
    simp
  · rw [RedirectDet_append, hAt, RedirectDet_cons, hz, hsh]
    simp

/-- A later depth: the line vertex `(s, a)` stands between the deliveries `A` and `B`. -/
private lemma RedirectDet_next (t t' : List (Fin 2) → TreeDatum d) (j s : Torus d n)
    (a : List (Fin 2)) (c : Conf (Torus d n)) (A B : List (Torus d n × List (Fin 2)))
    (z : Torus d n × List (Fin 2)) (hj : c j = none)
    (h1 : ∀ v ∈ A ++ B, v.1 = j →
      (t v.2).1 = true ∧ (t' v.2).1 = false ∧ (t' v.2).2 = (t v.2).2)
    (h2 : ∀ v ∈ A ++ B, v.1 ≠ j → t' v.2 = t v.2)
    (hz : treeDeliver t' (Function.update (RedirectDet_run t c A).1 j (some 0), []) (s, a) =
      (Function.update (RedirectDet_run t c A).1 j (some 0), [z])) :
    let c1 := (RedirectDet_run t c A).1
    RedirectDet_run t c (A ++ B) =
        ((RedirectDet_run t c1 B).1, (RedirectDet_run t c A).2 ++ (RedirectDet_run t c1 B).2) ∧
      RedirectDet_run t' (Function.update c j (some 0)) (A ++ (s, a) :: B) =
        (Function.update (RedirectDet_run t c1 B).1 j (some 0),
          (RedirectDet_run t c A).2 ++ z :: (RedirectDet_run t c1 B).2) ∧
      (RedirectDet_run t c1 B).1 j = none := by
  intro c1
  obtain ⟨hsh, hshj⟩ := RedirectDet_shadow t t' j A c hj
    (fun v hv => h1 v (List.mem_append_left _ hv))
    (fun v hv => h2 v (List.mem_append_left _ hv))
  obtain ⟨hsh', hshj'⟩ := RedirectDet_shadow t t' j B c1 hshj
    (fun v hv => h1 v (List.mem_append_right _ hv))
    (fun v hv => h2 v (List.mem_append_right _ hv))
  refine ⟨RedirectDet_append _ _ _ _, ?_, hshj'⟩
  rw [RedirectDet_append, hsh, RedirectDet_cons, hz, hsh']
  simp [c1]

theorem RedirectDetStmt_holds : RedirectDetStmt := by
  intro d n st j hst b t t' w hw1 hwb hmark hred
  obtain ⟨hroot, pre, post, htr, hwt, hpre, hpost⟩ := hmark
  obtain ⟨hsame, hu1, hu2, hu3, hline, hrun⟩ := hred
  set y := tstep j ((parentDir t w).1, !(parentDir t w).2) with hy
  obtain ⟨m, hm⟩ : ∃ m, w.length = m + 1 := ⟨w.length - 1, by omega⟩
  -- the marked delivery is made at the level `m`
  have hjw : (j, w) ∈ (treeLevels t st j m).2 := by
    have h : (j, w) ∈ trace t st j b := by rw [htr]; simp
    simp only [trace, List.mem_flatMap, List.mem_range] at h
    obtain ⟨i, _, h⟩ := h
    have := levels_length t st j i _ h
    obtain rfl : i = m := by dsimp only at this; omega
    exact h
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
    refine ⟨m - 1, (Nat.succ_pred_eq_of_ne_zero fun h0 => ?_).symm⟩
    subst h0
    simp only [treeLevels, treeKids, List.mem_map, Prod.mk.injEq] at hjw
    obtain ⟨i, _, hi, _⟩ := hjw
    exact RedirectDet_step_ne _ _ hi
  -- its parent
  set u := w.dropLast with hu
  set i := w.getLastD 0 with hi
  have hul : u.length = m' + 1 := by rw [hu, List.length_dropLast]; omega
  obtain ⟨v0, hv0, i0, hret, hv0e⟩ :=
    RedirectDet_mem t (treeLevels t st j m').2 (treeLevels t st j m').1 (j, w) hjw
  simp only [Prod.mk.injEq] at hv0e
  obtain ⟨hj0, hw0⟩ := hv0e
  have hu0 : v0.2 = u := by rw [hu, hw0, List.dropLast_concat]
  have hi0 : i0 = i := by
    rw [hi, hw0, List.getLastD_eq_getLast?, List.getLast?_concat, Option.getD_some]
  rw [hu0, hi0] at hret hj0
  have hwu : w = u ++ [i] := by rw [hw0, hu0, hi0]
  have hdir : parentDir t w = ((t u).2 i).1 := rfl
  have hyv : y = v0.1 := by rw [hy, hdir, hj0, RedirectDet_step_back]
  have hyj : y ≠ j := by
    rw [hyv, hj0]
    exact (RedirectDet_step_ne _ _).symm
  -- the trace around the marked delivery
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hjw
  have hsort := RedirectDet_order t st j (m' + 1)
  have hlen := levels_length t st j (m' + 1)
  rw [hAB, List.pairwise_append, List.pairwise_cons] at hsort
  have hA : ∀ x ∈ A, x.2 < w := fun x hx => hsort.2.2 x hx (j, w) List.mem_cons_self
  have hB : ∀ x ∈ B, w < x.2 := hsort.2.1.1
  have hAl : ∀ x ∈ A, x.2.length = w.length := fun x hx => by
    rw [hlen x (by rw [hAB]; simp [hx]), hm]
  have hBl : ∀ x ∈ B, x.2.length = w.length := fun x hx => by
    rw [hlen x (by rw [hAB]; simp [hx]), hm]
  obtain ⟨R, hR, hRl⟩ := RedirectDet_split t st j (m' + 2) b (by omega)
  have htr' : trace t st j b = (trace t st j (m' + 1) ++ A) ++ (j, w) :: (B ++ R) := by
    rw [hR, trace_succ, hAB]
    simp
  have huniq : ∀ pre' post', trace t st j b = pre' ++ (j, w) :: post' →
      pre' = trace t st j (m' + 1) ++ A ∧ post' = B ++ R := fun _ _ h =>
    trace_split_unique h htr'
  obtain ⟨hpre', hpost'⟩ := huniq pre post htr
  rw [hpre'] at hpre
  rw [hpost'] at hpost
  have hat : ∀ x ∈ trace t st j b, ∀ z ∈ trace t st j b, x.2 = z.2 → x = z :=
    fun x hx z hz h => List.inj_on_of_nodup_map (trace_nodup t st j b) hx hz h
  have hrunAt : ∀ a ∈ runAt t st j b w, (j, a) ∈ B ++ R := by
    rintro a ⟨pre', post', h, ha⟩
    rwa [(huniq pre' post' h).2] at ha
  have hrunlen : ∀ a ∈ runAt t st j b w, w.length ≤ a.length := by
    intro a ha
    rcases List.mem_append.1 (hrunAt a ha) with h | h
    · exact (hBl _ h).ge
    · have := hRl _ h
      dsimp only at this
      omega
  have hmemB : ∀ x ∈ B ++ R, x ∈ trace t st j b := fun x hx => by
    rw [htr']
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  have hlineTake : ∀ l, (lineAdr w l).take w.length = w := fun l => by simp [lineAdr]
  -- the data which are unchanged
  have hshort : ∀ a : List (Fin 2), a.length ≤ m' + 1 → a ≠ u → t' a = t a := by
    intro a ha hau
    refine hsame a hau (fun l _ h => ?_) fun h => ?_
    · rw [h] at ha
      simp [lineAdr] at ha
      omega
    · have := hrunlen a h
      omega
  -- the deliveries which follow `w`
  have hcond : ∀ x ∈ B ++ R, x.2.take w.length ≠ w →
      (x.1 = j → (t x.2).1 = true ∧ (t' x.2).1 = false ∧ (t' x.2).2 = (t x.2).2) ∧
        (x.1 ≠ j → t' x.2 = t x.2) := by
    intro x hx hpx
    refine ⟨fun hxj => ?_, fun hxj => ?_⟩
    · have hr : x.2 ∈ runAt t st j b w :=
        ⟨_, _, htr', by rwa [show (j, x.2) = x from by rw [← hxj]]⟩
      exact ⟨hpost x hx hxj, hrun x.2 hr⟩
    · have hxl : w.length ≤ x.2.length := by
        rcases List.mem_append.1 hx with h | h
        · exact (hBl _ h).ge
        · have := hRl _ h
          omega
      refine hsame x.2 (fun h => ?_) (fun l _ h => hpx (h ▸ hlineTake l)) fun h => hxj ?_
      · rw [h] at hxl
        omega
      · have := hat x (hmemB x hx) (j, x.2) (hmemB _ (hrunAt _ h)) rfl
        rw [this]
  -- the levels before `w`
  have hbefore : ∀ k ≤ m', treeLevels t' st j k = treeLevels t st j k := by
    intro k
    induction k with
    | zero =>
      intro _
      have h : t' [] = t [] := hshort [] (by simp) fun h => by
        rw [← h] at hul
        simp at hul
      simp only [treeLevels, h]
    | succ k ih =>
      intro hk
      change (treeLevels t' st j k).2.foldl (treeDeliver t') ((treeLevels t' st j k).1, []) =
        (treeLevels t st j k).2.foldl (treeDeliver t) ((treeLevels t st j k).1, [])
      rw [ih (by omega)]
      refine List.foldl_ext _ _ _ fun q v hv => ?_
      have hvl := levels_length t st j k v hv
      have h : t' v.2 = t v.2 := hshort _ (by omega) fun h => by
        rw [h] at hvl
        omega
      simp only [treeDeliver, h]
  have hlevel : treeLevels t' st j (m' + 1) =
      RedirectDet_run t' (treeLevels t st j m').1 (treeLevels t st j m').2 := by
    change RedirectDet_run t' (treeLevels t' st j m').1 (treeLevels t' st j m').2 = _
    rw [hbefore m' le_rfl]
  -- the level of the parent
  set s0 := tstep y ((t' u).2 i).1 with hs0
  let φ : Torus d n × List (Fin 2) → Torus d n × List (Fin 2) :=
    fun x => if x.2 = w then (s0, w) else x
  have hpar : ∀ v ∈ (treeLevels t st j m').2, ∀ c : Conf (Torus d n),
      treeDeliver t' (c, []) v =
        ((treeDeliver t (c, []) v).1, (treeDeliver t (c, []) v).2.map φ) := by
    intro v hv c
    have hvl := levels_length t st j m' v hv
    rw [RedirectDet_one, RedirectDet_one]
    by_cases hvu : v.2 = u
    · have hv0' : v = v0 := by
        have hs := RedirectDet_order t st j m'
        have : ((treeLevels t st j m').2.map Prod.snd).Nodup := by
          rw [List.Nodup, List.pairwise_map]
          exact hs.imp fun h => ne_of_lt h
        exact List.inj_on_of_nodup_map this hv hv0 (hvu.trans hu0.symm)
      have hvy : v.1 = y := by rw [hv0', hyv]
      rw [hvu, hvy, hu1]
      refine Prod.ext rfl ?_
      have hf : ∀ k : Fin 2, ((t' u).2 k).2 = ((t u).2 k).2 := fun k => by
        by_cases hk : k = i
        · rw [hk, hu3, hret]
        · rw [hu2 k hk]
      simp only [treeKids, hf, List.map_map]
      refine List.map_congr_left fun k _ => ?_
      by_cases hk : k = i
      · subst hk
        simp [φ, ← hwu, hs0]
      · have : u ++ [k] ≠ w := fun h => hk (by
          rw [hwu] at h
          simpa using List.append_cancel_left h)
        simp [φ, this, hu2 k hk]
    · have h : t' v.2 = t v.2 := hshort _ hvl.le hvu
      rw [h]
      refine Prod.ext rfl (Eq.symm ?_)
      conv_rhs => rw [← List.map_id (treeKids _ _ _ _)]
      refine List.map_congr_left fun x hx => ?_
      simp only [treeKids, List.mem_map] at hx
      obtain ⟨k, _, rfl⟩ := hx
      have : v.2 ++ [k] ≠ w := fun h => hvu (by
        rw [hwu] at h
        exact (List.append_inj' h rfl).1)
      simp [φ, this]
  have hP' : treeLevels t' st j (m' + 1) =
      ((treeLevels t st j (m' + 1)).1, A ++ (s0, w) :: B) := by
    rw [hlevel, RedirectDet_parent t t' φ _ _ hpar]
    refine Prod.ext rfl ?_
    change (treeLevels t st j (m' + 1)).2.map φ = _
    have hid : ∀ l : List (Torus d n × List (Fin 2)), (∀ x ∈ l, x.2 ≠ w) → l.map φ = l := by
      intro l hl
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun x hx => by simp [φ, hl x hx]
    rw [hAB, List.map_append, List.map_cons, hid A fun x hx => ne_of_lt (hA x hx),
      hid B fun x hx => ne_of_gt (hB x hx)]
    simp [φ]
  -- bits only
  set c0 := (treeLevels t st j 0).1 with hc0
  have hbits0 : ∀ x, c0 x = some 0 ∨ c0 x = none := by
    intro x
    have h : c0 = Function.update st j (some 0) := by simp [hc0, treeLevels, hroot]
    rw [h]
    by_cases hx : x = j
    · simp [hx]
    · rw [Function.update_of_ne hx]
      exact hst.2 x hx
  have hbits : ∀ k x, (treeLevels t st j k).1 x = some 0 ∨ (treeLevels t st j k).1 x = none := by
    intro k x
    rw [levels_bits]
    exact bitsRun_stable t _ _ hbits0 x
  have hbitsA : ∀ k (l : List (Torus d n × List (Fin 2))) x,
      (RedirectDet_run t (treeLevels t st j k).1 l).1 x = some 0 ∨
        (RedirectDet_run t (treeLevels t st j k).1 l).1 x = none := fun k l x => by
    rw [RedirectDet_fold]
    exact bitsRun_stable t _ _ (hbits k) x
  have hseen : ∀ l k (L : List (Torus d n × List (Fin 2))), w.length + l - 1 = k →
      (treeLevels t st j k).2.filter (fun v => decide (v.2.take w.length < w)) = L →
      seenBy t st j w l = (RedirectDet_run t (treeLevels t st j k).1 L).1 := by
    intro l k L hk hL
    rw [RedirectDet_fold, levels_bits, seenBy, hk, hL]
    simp [bitsRun, List.foldl_append]
  -- the levels after `w`
  have hafter : ∀ l, m' + 2 + l ≤ b → ∃ A' B' : List (Torus d n × List (Fin 2)),
      (treeLevels t st j (m' + 2 + l)).2 = A' ++ B' ∧
      (treeLevels t' st j (m' + 2 + l)).2 =
        A' ++ (lineSite t' w y ((t' u).2 i).1 (l + 1), lineAdr w (l + 1)) :: B' ∧
      (treeLevels t st j (m' + 2 + l)).1 j = none ∧
      (treeLevels t' st j (m' + 2 + l)).1 =
        Function.update (treeLevels t st j (m' + 2 + l)).1 j (some 0) ∧
      (∀ x ∈ A', x.2.take w.length < w) ∧ (∀ x ∈ B', w < x.2.take w.length) := by
    have htake : ∀ (a : List (Fin 2)) (k : Fin 2), w.length ≤ a.length →
        (a ++ [k]).take w.length = a.take w.length := fun a k h =>
      List.take_append_of_le_length h
    have hkids : ∀ (L : List (Torus d n × List (Fin 2))) (c : Conf (Torus d n))
        (P : List (Fin 2) → Prop), (∀ x ∈ L, w.length ≤ x.2.length ∧ P (x.2.take w.length)) →
        ∀ x ∈ (RedirectDet_run t c L).2, P (x.2.take w.length) := by
      intro L c P h x hx
      obtain ⟨v, hv, k, _, rfl⟩ := RedirectDet_mem t L c x hx
      dsimp only
      rw [htake _ _ (h v hv).1]
      exact (h v hv).2
    intro l
    induction l with
    | zero =>
      intro hl
      set cA := (RedirectDet_run t (treeLevels t st j (m' + 1)).1 A).1 with hcA
      have hcAj : cA j = some 0 := by
        rw [hcA, RedirectDet_fold, levels_bits]
        rw [← hpre]
        simp [bitsRun, List.foldl_append, hc0]
      have hAt : ∀ v ∈ A, t' v.2 = t v.2 := by
        intro v hv
        have hvl := hAl v hv
        have hvne : v.2 ≠ w := ne_of_lt (hA v hv)
        refine hsame v.2 (fun h => ?_) (fun k _ h => hvne ?_) fun h => ?_
        · rw [h] at hvl
          omega
        · have h' := congrArg (List.take w.length) h
          rwa [hlineTake, ← hvl, List.take_length] at h'
        · rcases List.mem_append.1 (hrunAt _ h) with h | h
          · exact lt_asymm (hB _ h) (hA v hv)
          · have := hRl _ h
            dsimp only at this
            omega
      have h0 := hline 0 (Nat.zero_le _)
      have hfil : (treeLevels t st j (m' + 1)).2.filter
          (fun v => decide (v.2.take w.length < w)) = A := by
        have e1 : A.filter (fun v => decide (v.2.take w.length < w)) = A := by
          refine List.filter_eq_self.2 fun x hx => ?_
          rw [← hAl x hx, List.take_length]
          simpa using hA x hx
        have e2 : B.filter (fun v => decide (v.2.take w.length < w)) = [] := by
          refine List.filter_eq_nil_iff.2 fun x hx => ?_
          rw [← hBl x hx, List.take_length]
          simpa using le_of_lt (hB x hx)
        rw [hAB, List.filter_append, e1, List.filter_cons_of_neg (by simp), e2, List.append_nil]
      have hw' : treeDeliver t' (cA, []) (s0, w) =
          (cA, [(lineSite t' w y ((t' u).2 i).1 1, lineAdr w 1)]) := by
        have e0 : lineAdr w 0 = w := by simp [lineAdr]
        have hsee : seenBy t st j w 0 = cA := hseen 0 (m' + 1) A (by omega) hfil
        have h1 := h0.2.1
        have h2 := h0.2.2
        rw [e0, hsee] at h1
        rw [e0] at h2
        have e1 : lineSite t' w y ((t' u).2 i).1 1 = tstep s0 ((t' w).2 0).1 := by
          change tstep s0 ((t' (lineAdr w 0)).2 0).1 = _
          rw [e0]
        rw [e1]
        exact RedirectDet_line t' cA s0 w (hbitsA _ _ _) h1 h2
      have hBc : ∀ x ∈ B, x.2.take w.length ≠ w := fun x hx => by
        rw [← hBl x hx, List.take_length]
        exact ne_of_gt (hB x hx)
      obtain ⟨e, e', hshj⟩ := RedirectDet_mark t t' j s0 w (treeLevels t st j (m' + 1)).1 A B
        (lineSite t' w y ((t' u).2 i).1 1, lineAdr w 1) hAt hcAj hwt hw'
        (fun x hx => (hcond x (List.mem_append_left _ hx) (hBc x hx)).1)
        (fun x hx => (hcond x (List.mem_append_left _ hx) (hBc x hx)).2)
      rw [← hcA] at e e' hshj
      rw [← hAB] at e
      replace e : treeLevels t st j (m' + 2) = _ := e
      replace e' : treeLevels t' st j (m' + 2) =
          (Function.update (RedirectDet_run t (Function.update cA j none) B).1 j (some 0),
            (RedirectDet_run t (treeLevels t st j (m' + 1)).1 A).2 ++
              (lineSite t' w y ((t' u).2 i).1 1, lineAdr w 1) ::
                (RedirectDet_run t (Function.update cA j none) B).2) := by
        change RedirectDet_run t' (treeLevels t' st j (m' + 1)).1
          (treeLevels t' st j (m' + 1)).2 = _
        rw [hP']
        exact e'
      simp only [Nat.add_zero, Nat.zero_add]
      rw [e, e']
      refine ⟨_, _, rfl, rfl, hshj, rfl, ?_, ?_⟩
      · refine hkids A _ (· < w) fun x hx => ⟨(hAl x hx).ge, ?_⟩
        rw [← hAl x hx, List.take_length]
        exact hA x hx
      · refine hkids B _ (w < ·) fun x hx => ⟨(hBl x hx).ge, ?_⟩
        rw [← hBl x hx, List.take_length]
        exact hB x hx
    | succ l ih =>
      intro hl
      obtain ⟨A', B', hP, hPt', hj, hC, hA', hB'⟩ := ih (by omega)
      set k := m' + 2 + l with hk
      have hlev := levels_length t st j k
      rw [hP] at hlev
      have hin : ∀ x ∈ A' ++ B', x ∈ B ++ R := by
        intro x hx
        have h1 : x ∈ trace t st j b := by
          simp only [trace, List.mem_flatMap, List.mem_range]
          exact ⟨k, by omega, by rw [hP]; exact hx⟩
        have h2 := hlev x hx
        rw [hR, List.mem_append] at h1
        rcases h1 with h1 | h1
        · have := (trace_length t st j _ x h1).2
          omega
        · exact List.mem_append_right _ h1
      have hne : ∀ x ∈ A' ++ B', x.2.take w.length ≠ w := by
        intro x hx
        rcases List.mem_append.1 hx with h | h
        · exact ne_of_lt (hA' x h)
        · exact ne_of_gt (hB' x h)
      have hc := fun x (hx : x ∈ A' ++ B') => hcond x (hin x hx) (hne x hx)
      set cA := (RedirectDet_run t (treeLevels t st j k).1 A').1 with hcA
      have hlin := hline (l + 1) (by omega)
      set s := lineSite t' w y ((t' u).2 i).1 (l + 1) with hs
      have hsee : seenBy t st j w (l + 1) = cA := by
        refine hseen (l + 1) k A' (by omega) ?_
        have e1 : A'.filter (fun v => decide (v.2.take w.length < w)) = A' :=
          List.filter_eq_self.2 fun x hx => by simpa using hA' x hx
        have e2 : B'.filter (fun v => decide (v.2.take w.length < w)) = [] :=
          List.filter_eq_nil_iff.2 fun x hx => by simpa using le_of_lt (hB' x hx)
        rw [hP, List.filter_append, e1, e2, List.append_nil]
      have hstep : treeDeliver t' (Function.update cA j (some 0), []) (s, lineAdr w (l + 1)) =
          (Function.update cA j (some 0),
            [(lineSite t' w y ((t' u).2 i).1 (l + 2), lineAdr w (l + 2))]) := by
        have hcs : Function.update cA j (some 0) s = cA s := Function.update_of_ne hlin.1 _ _
        have h1 := hlin.2.1
        rw [hsee, ← hcs] at h1
        have e2 : lineAdr w (l + 2) = lineAdr w (l + 1) ++ [0] := by
          rw [lineAdr, lineAdr, List.replicate_succ' (n := l + 1), List.append_assoc]
        rw [e2]
        refine RedirectDet_line t' _ s _ ?_ h1 hlin.2.2
        rw [hcs]
        exact hbitsA _ _ _
      obtain ⟨e, e', hshj'⟩ := RedirectDet_next t t' j s (lineAdr w (l + 1))
        (treeLevels t st j k).1 A' B'
        (lineSite t' w y ((t' u).2 i).1 (l + 2), lineAdr w (l + 2)) hj
        (fun x hx => (hc x hx).1) (fun x hx => (hc x hx).2) hstep
      rw [← hcA] at e e' hshj'
      rw [← hP] at e
      rw [← hPt', ← hC] at e'
      replace e : treeLevels t st j (k + 1) = _ := e
      replace e' : treeLevels t' st j (k + 1) = _ := e'
      rw [show m' + 2 + (l + 1) = k + 1 from by omega, e, e']
      refine ⟨_, _, rfl, rfl, hshj', rfl, ?_, ?_⟩
      · refine hkids A' _ (· < w) fun x hx => ⟨?_, hA' x hx⟩
        rw [hlev x (List.mem_append_left _ hx)]
        omega
      · refine hkids B' _ (w < ·) fun x hx => ⟨?_, hB' x hx⟩
        rw [hlev x (List.mem_append_right _ hx)]
        omega
  obtain ⟨A', B', hP, hPt', hj, hC, -, -⟩ := hafter (b - (m' + 2)) (by omega)
  rw [show m' + 2 + (b - (m' + 2)) = b from by omega] at hP hPt' hj hC
  refine ⟨hj, hC, ?_⟩
  unfold endPend
  rw [hP, hPt']
  exact ((List.sublist_cons_self _ _).append_left _ |>.map _).subperm

end ArwHighDim.Seeded.Lower.LowerCut
