/-
o.337-341, "grafting the subtree below the marked edge onto the old target, and generating all
remaining steps independently".  A release which hits an old site is read as a labelled tree: the
old tree, and below it the addresses of the release, without the root and without the hit address;
their children hang below the old target.  The direction of the hit address is then forced, which
gives the factor `tauOf d`.
-/
import HighDimSeeded.Lower.Cuts.TreeStep
import HighDimSeeded.Lower.Proofs.Shared.Dom
import HighDimSeeded.Lower.Proofs.Shared.TStep

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n b : ℕ}

/-! ### The sites of the addresses -/

private lemma nodeSite_nil (j : Torus d n) (σ : Steps d b) (w : Node b) (hw : w.1 = []) :
    nodeSite j σ w = j := by
  simp [nodeSite, hw]

private lemma nodeSite_rec (j : Torus d n) (σ : Steps d b) (w p : Node b) (hw : w.1 ≠ [])
    (hp : p.1 = w.1.dropLast) : nodeSite j σ w = tstep (nodeSite j σ p) (σ w) := by
  have hsplit : p.1 ++ [w.1.getLast hw] = w.1 := by rw [hp, List.dropLast_append_getLast]
  have htail : w.1.inits.tail = p.1.inits.tail ++ [w.1] := by
    conv_lhs => rw [← hsplit, List.inits_append]
    have hne : p.1.inits ≠ [] := by cases p.1 <;> simp
    rw [List.tail_append_of_ne_nil hne]
    simp [hsplit]
  unfold nodeSite
  rw [htail, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  exact dite_eq_left w.2

/-- The site of an address reads the directions at its prefixes only. -/
private lemma nodeSite_congr (j : Torus d n) (σ σ' : Steps d b) (p : Node b)
    (h : ∀ w : Node b, w.1.length ≤ p.1.length → σ w = σ' w) :
    nodeSite j σ p = nodeSite j σ' p := by
  unfold nodeSite
  refine List.foldl_ext _ _ _ fun x w hw => ?_
  have hwp : w <+: p.1 := (List.mem_inits _ _).1 (List.mem_of_mem_tail hw)
  by_cases hb : w.length ≤ b
  · rw [dite_eq_left hb, dite_eq_left hb, h ⟨w, hb⟩ hwp.length_le]
  · rw [dite_eq_right hb, dite_eq_right hb]

/-! ### The addresses below the root, shortest first -/

private noncomputable def words (b : ℕ) : List (Node b) :=
  ((Finset.univ.filter fun w : Node b => w.1 ≠ []).toList).mergeSort
    fun x y => decide (x.1.length ≤ y.1.length)

private noncomputable def rest (u : Node b) : List (Node b) :=
  (words b).filter fun w => decide (w ≠ u)

private lemma mem_words {w : Node b} : w ∈ words b ↔ w.1 ≠ [] := by
  simp [words]

private lemma mem_rest {u w : Node b} : w ∈ rest u ↔ w.1 ≠ [] ∧ w ≠ u := by
  simp [rest, mem_words]

private lemma nodup_words : (words b).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)

private lemma sorted_rest (u : Node b) :
    (rest u).Pairwise fun x y => x.1.length ≤ y.1.length := by
  refine List.Pairwise.filter _ ?_
  refine List.Pairwise.imp (fun h => of_decide_eq_true h) (List.pairwise_mergeSort ?_ ?_ _)
  · intro x y z hxy hyz
    exact decide_eq_true ((of_decide_eq_true hxy).trans (of_decide_eq_true hyz))
  · intro x y
    simpa using le_total x.1.length y.1.length

/-- All addresses but the root and `u`. -/
private lemma card_node {u : Node b} (hu : u.1 ≠ []) :
    Fintype.card (Node b) = (rest u).length + 2 := by
  have hnil : ([] : List (Fin 2)).length ≤ b := Nat.zero_le _
  have h1 : (rest u).toFinset = (Finset.univ.erase (⟨[], hnil⟩ : Node b)).erase u := by
    ext w
    rw [List.mem_toFinset, mem_rest, Finset.mem_erase, Finset.mem_erase]
    have : w.1 ≠ [] ↔ w ≠ ⟨[], hnil⟩ := by rw [ne_eq, ne_eq, Subtype.ext_iff]
    rw [this]
    simp [and_comm]
  have h2 : u ∈ Finset.univ.erase (⟨[], hnil⟩ : Node b) :=
    Finset.mem_erase.2 ⟨fun h => hu (by rw [h]), Finset.mem_univ _⟩
  have h3 := List.toFinset_card_of_nodup (l := rest u) (nodup_words.filter _)
  rw [h1, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ] at h3
  have h4 : 1 < Fintype.card (Node b) :=
    Fintype.one_lt_card_iff.2 ⟨u, ⟨[], hnil⟩, fun h => hu (by rw [h])⟩
  omega

/-! ### Labelled trees -/

/-- The sum of the laws of the trees of `Ls`, at the term `t`. -/
private noncomputable def law (v : Torus d n) (Ls : List Shape) (t : Term d n) : ℝ :=
  (Ls.map fun T =>
    ((Finset.univ.filter fun e : Fin T.k → Fin d × Bool => T.term v e = t).card : ℝ) /
      (2 * d : ℝ) ^ T.k).sum

private lemma law_nonneg (v : Torus d n) (Ls : List Shape) (t : Term d n) : 0 ≤ law v Ls t := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨T, -, rfl⟩ := List.mem_map.1 hx
  positivity

private lemma law_append (v : Torus d n) (L L' : List Shape) (t : Term d n) :
    law v (L ++ L') t = law v L t + law v L' t := by
  simp [law]

private lemma law_flatMap {ι : Type} (v : Torus d n) (l : List ι) (f : ι → List Shape)
    (t : Term d n) : law v (l.flatMap f) t = (l.map fun x => law v (f x) t).sum := by
  induction l with
  | nil => simp [law]
  | cons x l ih => simp [law_append, ih]

private abbrev Labels (k : ℕ) := Finset (Fin (k + 1)) × Finset (Fin (k + 1)) × Finset (Fin (k + 1))

/-- The same tree with other labels. -/
private abbrev relabel (T : Shape) (L : Labels T.k) : Shape :=
  ⟨T.k, T.par, T.earlier, L.1, L.2.1, L.2.2⟩

private noncomputable def relabels (T : Shape) : List Shape :=
  (Finset.univ : Finset (Labels T.k)).toList.map (relabel T)

private lemma pos_relabel (T : Shape) (L : Labels T.k)
    (v : Torus d n) (e : Fin T.k → Fin d × Bool) (m : ℕ) :
    (relabel T L).pos v e m = T.pos v e m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp only [Shape.pos]
    | succ m =>
      simp only [Shape.pos]
      by_cases h : m < T.k
      · rw [dite_eq_left (show m < (relabel T L).k from h), dite_eq_left h, ih _ (by omega)]
      · rw [dite_eq_right (show ¬m < (relabel T L).k from h), dite_eq_right h]

/-- The sites of the vertices. -/
private def sites (R : Shape) (v : Torus d n) (e : Fin R.k → Fin d × Bool) : Finset (Torus d n) :=
  Finset.univ.image fun a : Fin (R.k + 1) => R.pos v e a.val

private lemma mem_sites {R : Shape} {v : Torus d n} {e : Fin R.k → Fin d × Bool} {m : ℕ}
    (hm : m ≤ R.k) : R.pos v e m ∈ sites R v e :=
  Finset.mem_image.2 ⟨⟨m, by omega⟩, Finset.mem_univ _, rfl⟩

private def Sub (t : Term d n) (s : Finset (Torus d n)) : Prop :=
  t.1 ⊆ s ∧ t.2.1 ⊆ s ∧ t.2.2 ⊆ s

/-- A term inside the sites of a tree is the term of a relabelled tree. -/
private lemma exists_relabel (R : Shape) (v : Torus d n) (e : Fin R.k → Fin d × Bool)
    (t : Term d n) (h : Sub t (sites R v e)) : ∃ L, (relabel R L).term v e = t := by
  classical
  have key : ∀ s : Finset (Torus d n), s ⊆ sites R v e →
      (Finset.univ.filter fun a : Fin (R.k + 1) => R.pos v e a.val ∈ s).image
        (fun a => R.pos v e a.val) = s := by
    intro s hs
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact (Finset.mem_filter.1 ha).2
    · intro hx
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (hs hx)
      exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha ▸ hx⟩, ha⟩
  refine ⟨(Finset.univ.filter fun a => R.pos v e a.val ∈ t.1,
    Finset.univ.filter fun a => R.pos v e a.val ∈ t.2.1,
    Finset.univ.filter fun a => R.pos v e a.val ∈ t.2.2), ?_⟩
  unfold Shape.term
  simp only [pos_relabel]
  exact Prod.ext (key _ h.1) (Prod.ext (key _ h.2.1) (key _ h.2.2))

private lemma card_le_law (R : Shape) (v : Torus d n) (t : Term d n)
    (s : Finset (Fin R.k → Fin d × Bool)) (hs : ∀ e ∈ s, Sub t (sites R v e)) :
    (s.card : ℝ) / (2 * d : ℝ) ^ R.k ≤ law v (relabels R) t := by
  classical
  have h1 : s.card ≤ ∑ L : Labels R.k, (Finset.univ.filter fun e : Fin R.k → Fin d × Bool =>
      (relabel R L).term v e = t).card := by
    refine le_trans (Finset.card_le_card fun e he => ?_) Finset.card_biUnion_le
    obtain ⟨L, hL⟩ := exists_relabel R v e t (hs e he)
    exact Finset.mem_biUnion.2 ⟨L, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hL⟩⟩
  have h2 : law v (relabels R) t = (∑ L : Labels R.k,
      ((Finset.univ.filter fun e : Fin R.k → Fin d × Bool =>
      (relabel R L).term v e = t).card : ℝ)) / (2 * d : ℝ) ^ R.k := by
    unfold law relabels
    rw [List.map_map, Finset.sum_div]
    exact Finset.sum_map_toList _ _
  rw [h2]
  gcongr
  exact_mod_cast h1

/-! ### The grafted tree -/

/-- The old tree `T`, and below it the addresses other than the root and `u`: the children of the
root hang at the vertex `a`, those of `u` at the old target `c`.  Labels are put on later. -/
private noncomputable def graft (T : Shape) (a : Fin (T.k + 1)) (u : Node b)
    (c : Fin (T.k + 1)) : Shape where
  k := T.k + (rest u).length
  par i :=
    if h : i.val < T.k then ⟨(T.par ⟨i.val, h⟩).val, by have := (T.par ⟨i.val, h⟩).2; omega⟩
    else
      let w := (rest u)[i.val - T.k]'(by have := i.2; omega)
      let p : Node b := ⟨w.1.dropLast, le_trans (by simp) w.2⟩
      if p.1 = [] then ⟨a.val, by have := a.2; omega⟩
      else if p = u then ⟨c.val, by have := c.2; omega⟩
      else if h' : (rest u).idxOf p < i.val - T.k then
        ⟨T.k + 1 + (rest u).idxOf p, by have := i.2; omega⟩
      else ⟨0, by omega⟩
  earlier i := by
    have ha := a.2
    have hc := c.2
    split
    · rename_i h
      exact T.earlier ⟨i.val, h⟩
    · dsimp only
      split
      · dsimp only
        omega
      split
      · dsimp only
        omega
      split
      · dsimp only
        omega
      · exact Nat.zero_le _
  S := ∅
  F := ∅
  C := ∅

/-- The directions of the grafted tree. -/
private noncomputable def gdir (T : Shape) (a : Fin (T.k + 1)) (u : Node b) (c : Fin (T.k + 1))
    (e : Fin T.k → Fin d × Bool) (σ : Steps d b) : Fin (graft T a u c).k → Fin d × Bool :=
  Fin.append e fun i : Fin (rest u).length => σ ((rest u)[i.val])

private lemma gdir_old (T : Shape) (a : Fin (T.k + 1)) (u : Node b) (c : Fin (T.k + 1))
    (e : Fin T.k → Fin d × Bool) (σ : Steps d b) (m : ℕ) (hm : m < T.k)
    (hm' : m < (graft T a u c).k) : gdir T a u c e σ ⟨m, hm'⟩ = e ⟨m, hm⟩ :=
  Fin.append_left (m := T.k) (n := (rest u).length) e
    (fun i => σ ((rest u)[i.val])) ⟨m, hm⟩

private lemma gdir_new (T : Shape) (a : Fin (T.k + 1)) (u : Node b) (c : Fin (T.k + 1))
    (e : Fin T.k → Fin d × Bool) (σ : Steps d b) (i : ℕ) (hi : i < (rest u).length)
    (hm' : T.k + i < (graft T a u c).k) :
    gdir T a u c e σ ⟨T.k + i, hm'⟩ = σ ((rest u)[i]) :=
  Fin.append_right (m := T.k) (n := (rest u).length) e
    (fun i => σ ((rest u)[i.val])) ⟨i, hi⟩

private lemma pos_old (T : Shape) (a : Fin (T.k + 1)) (u : Node b) (c : Fin (T.k + 1))
    (v : Torus d n) (e : Fin T.k → Fin d × Bool) (σ : Steps d b) (m : ℕ) (hm : m ≤ T.k) :
    (graft T a u c).pos v (gdir T a u c e σ) m = T.pos v e m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp only [Shape.pos]
    | succ m =>
      have h : m < T.k := by omega
      have h' : m < (graft T a u c).k := Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
      simp only [Shape.pos]
      rw [dite_eq_left h', dite_eq_left h, gdir_old T a u c e σ m h h']
      have hp : ((graft T a u c).par ⟨m, h'⟩).val = (T.par ⟨m, h⟩).val := by
        simp only [graft, dite_eq_left h]
      rw [hp, ih _ (by omega) (by omega)]

private lemma pos_new (T : Shape) (a : Fin (T.k + 1)) (u : Node b) (c : Fin (T.k + 1))
    (v : Torus d n) (e : Fin T.k → Fin d × Bool) (σ : Steps d b)
    (hit : nodeSite (T.pos v e a.val) σ u = T.pos v e c.val) (i : ℕ) (hi : i < (rest u).length) :
    (graft T a u c).pos v (gdir T a u c e σ) (T.k + i + 1)
      = nodeSite (T.pos v e a.val) σ ((rest u)[i]) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have h' : T.k + i < (graft T a u c).k := Nat.add_lt_add_left hi _
    have ha : a.val ≤ T.k := Nat.le_of_lt_succ a.2
    have hc : c.val ≤ T.k := Nat.le_of_lt_succ c.2
    set w := (rest u)[i] with hw
    have hwne : w.1 ≠ [] := (mem_rest.1 (List.getElem_mem hi)).1
    set p : Node b := ⟨w.1.dropLast, le_trans (by simp) w.2⟩ with hp
    rw [Shape.pos, dite_eq_left h', gdir_new T a u c e σ i hi h',
      nodeSite_rec (T.pos v e a.val) σ w p hwne rfl]
    congr 1
    have hnot : ¬T.k + i < T.k := by omega
    have hsub : T.k + i - T.k = i := by omega
    have hpar : ((graft T a u c).par ⟨T.k + i, h'⟩).val
        = if p.1 = [] then a.val else if p = u then c.val
          else if (rest u).idxOf p < i then T.k + 1 + (rest u).idxOf p else 0 := by
      simp only [graft, dite_eq_right hnot, hsub, ← hw, ← hp]
      split_ifs <;> rfl
    rw [hpar]
    by_cases h1 : p.1 = []
    · rw [ite_eq_left h1, Nat.min_eq_left (by omega), pos_old T a u c v e σ _ ha,
        nodeSite_nil _ _ _ h1]
    rw [ite_eq_right h1]
    by_cases h2 : p = u
    · rw [ite_eq_left h2, Nat.min_eq_left (by omega), pos_old T a u c v e σ _ hc, h2, hit]
    rw [ite_eq_right h2]
    have hmem : p ∈ rest u := mem_rest.2 ⟨h1, h2⟩
    have hidx : (rest u).idxOf p < (rest u).length := List.idxOf_lt_length_iff.2 hmem
    have hlt : (rest u).idxOf p < i := by
      by_contra hcon
      have hlen : w.1.length ≤ p.1.length := by
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hcon) with h | h
        · have hwp : w = p := by
            rw [hw]
            simp only [h, List.getElem_idxOf]
          rw [hwp]
        · have := List.pairwise_iff_getElem.1 (sorted_rest u) i _ hi hidx h
          rwa [← hw, List.getElem_idxOf] at this
      have : p.1.length = w.1.length - 1 := List.length_dropLast
      have := List.length_pos_iff.2 hwne
      omega
    rw [ite_eq_left hlt, Nat.min_eq_left (by omega),
      show T.k + 1 + (rest u).idxOf p = T.k + (rest u).idxOf p + 1 by omega,
      ih _ hlt hidx, List.getElem_idxOf]

/-- Every site of the release is a site of the grafted tree. -/
private lemma sites_graft (T : Shape) (a : Fin (T.k + 1)) (u : Node b) (c : Fin (T.k + 1))
    (v : Torus d n) (e : Fin T.k → Fin d × Bool) (σ : Steps d b)
    (hit : nodeSite (T.pos v e a.val) σ u = T.pos v e c.val) :
    sites T v e ∪ nodeSites (T.pos v e a.val) σ
      ⊆ sites (graft T a u c) v (gdir T a u c e σ) := by
  have old : ∀ m ≤ T.k, T.pos v e m ∈ sites (graft T a u c) v (gdir T a u c e σ) := by
    intro m hm
    rw [← pos_old T a u c v e σ m hm]
    exact mem_sites (le_trans hm (Nat.le_add_right _ _))
  intro x hx
  rcases Finset.mem_union.1 hx with hx | hx
  · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hx
    exact old _ (Nat.le_of_lt_succ m.2)
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hx
  by_cases h1 : w.1 = []
  · rw [nodeSite_nil _ _ _ h1]
    exact old _ (Nat.le_of_lt_succ a.2)
  by_cases h2 : w = u
  · rw [h2, hit]
    exact old _ (Nat.le_of_lt_succ c.2)
  have hmem : w ∈ rest u := mem_rest.2 ⟨h1, h2⟩
  have hidx : (rest u).idxOf w < (rest u).length := List.idxOf_lt_length_iff.2 hmem
  have h3 := pos_new T a u c v e σ hit _ hidx
  rw [List.getElem_idxOf] at h3
  rw [← h3]
  exact mem_sites (show T.k + (rest u).idxOf w + 1 ≤ T.k + (rest u).length by omega)

/-! ### The count -/

/-- The release from the vertex `a` hits the vertex `c` at the address `u`, and `t` lies on old
and proposed sites. -/
private def Q (T : Shape) (v : Torus d n) (t : Term d n) (a : Fin (T.k + 1)) (u : Node b)
    (c : Fin (T.k + 1)) (e : Fin T.k → Fin d × Bool) (σ : Steps d b) : Prop :=
  u.1 ≠ [] ∧ nodeSite (T.pos v e a.val) σ u = T.pos v e c.val ∧
    Sub t (sites T v e ∪ nodeSites (T.pos v e a.val) σ)

open scoped Classical in
/-- The hit costs one direction. -/
private lemma count_le (hd : 0 < d) (hn : 1 ≤ n) (T : Shape) (v : Torus d n) (t : Term d n)
    (a : Fin (T.k + 1)) (u : Node b) (c : Fin (T.k + 1)) :
    (∑ e : Fin T.k → Fin d × Bool, stepAvg (d := d) (b := b)
        (fun σ => if Q T v t a u c e σ then (1 : ℝ) else 0)) / (2 * d : ℝ) ^ T.k
      ≤ tauOf d * law v (relabels (graft T a u c)) t := by
  have h2d : (0 : ℝ) < 2 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hτ : 0 ≤ tauOf d := by
    unfold tauOf
    positivity
  by_cases hu : u.1 = []
  · have : ∀ e σ, ¬Q T v t a u c e σ := fun e σ h => h.1 hu
    simp only [stepAvg, this, ite_false, Finset.sum_const_zero, zero_div]
    exact mul_nonneg hτ (law_nonneg _ _ _)
  set X := Finset.univ.filter fun x : (Fin T.k → Fin d × Bool) × Steps d b =>
    Q T v t a u c x.1 x.2 with hX
  set Y := Finset.univ.filter fun e' : Fin (graft T a u c).k → Fin d × Bool =>
    Sub t (sites (graft T a u c) v e') with hY
  have hnil : ([] : List (Fin 2)).length ≤ b := Nat.zero_le _
  have hXY : X.card ≤ Y.card * (2 * d) := by
    have h1 : X.card ≤ (Y ×ˢ (Finset.univ : Finset (Fin d × Bool))).card := by
      refine Finset.card_le_card_of_injOn
        (fun x => (gdir T a u c x.1 x.2, x.2 ⟨[], hnil⟩)) (fun x hx => ?_) (fun x hx y hy h => ?_)
      · have hq : Q T v t a u c x.1 x.2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
        have hs := sites_graft T a u c v x.1 x.2 hq.2.1
        exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
          hq.2.2.1.trans hs, hq.2.2.2.1.trans hs, hq.2.2.2.2.trans hs⟩, Finset.mem_univ _⟩)
      have hqx : Q T v t a u c x.1 x.2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
      have hqy : Q T v t a u c y.1 y.2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
      obtain ⟨e, σ⟩ := x
      obtain ⟨e', σ'⟩ := y
      dsimp only at h hqx hqy
      obtain ⟨hg, h0⟩ := Prod.mk.inj h
      have he : e = e' := by
        funext m
        have h' : m.val < (graft T a u c).k := Nat.lt_of_lt_of_le m.2 (Nat.le_add_right _ _)
        have := congrFun hg ⟨m.val, h'⟩
        rwa [gdir_old T a u c e σ m.val m.2 h', gdir_old T a u c e' σ' m.val m.2 h'] at this
      subst he
      have hoff : ∀ w : Node b, w ≠ u → σ w = σ' w := by
        intro w hwu
        by_cases h1 : w.1 = []
        · have : w = ⟨[], hnil⟩ := Subtype.ext h1
          rw [this]
          exact h0
        have hmem : w ∈ rest u := mem_rest.2 ⟨h1, hwu⟩
        have hidx : (rest u).idxOf w < (rest u).length := List.idxOf_lt_length_iff.2 hmem
        have h' : T.k + (rest u).idxOf w < (graft T a u c).k := Nat.add_lt_add_left hidx _
        have := congrFun hg ⟨T.k + (rest u).idxOf w, h'⟩
        rwa [gdir_new T a u c e σ _ hidx h', gdir_new T a u c e σ' _ hidx h',
          List.getElem_idxOf] at this
      have hu' : σ u = σ' u := by
        set p : Node b := ⟨u.1.dropLast, le_trans (by simp) u.2⟩ with hp
        have hlen : p.1.length < u.1.length := by
          have h1 : p.1.length = u.1.length - 1 := List.length_dropLast
          have := List.length_pos_iff.2 hu
          omega
        have hsame : nodeSite (T.pos v e a.val) σ p = nodeSite (T.pos v e a.val) σ' p :=
          nodeSite_congr _ _ _ _ fun w hw => hoff w fun h => by
            rw [h] at hw
            omega
        have h1 := hqx.2.1
        have h2 := hqy.2.1
        rw [nodeSite_rec _ σ u p hu rfl] at h1
        rw [nodeSite_rec _ σ' u p hu rfl, ← hsame] at h2
        exact tstep_injective hn _ (h1.trans h2.symm)
      have : σ = σ' := by
        funext w
        by_cases hwu : w = u
        · rw [hwu]
          exact hu'
        · exact hoff w hwu
      rw [this]
    refine h1.trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, mul_comm d]
  have hcard : (Fintype.card (Steps d b) : ℝ) = (2 * d : ℝ) ^ ((rest u).length + 2) := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, card_node hu]
    push_cast
    ring
  have hsum : (∑ e : Fin T.k → Fin d × Bool, ∑ σ : Steps d b,
      (if Q T v t a u c e σ then (1 : ℝ) else 0)) = X.card := by
    rw [← Fintype.sum_prod_type', hX, Finset.sum_boole]
  have hlaw : (Y.card : ℝ) / (2 * d : ℝ) ^ (T.k + (rest u).length)
      ≤ law v (relabels (graft T a u c)) t :=
    card_le_law (graft T a u c) v t Y fun e' he' => (Finset.mem_filter.1 he').2
  have hXY' : (X.card : ℝ) ≤ Y.card * (2 * d) := by exact_mod_cast hXY
  unfold stepAvg
  rw [← Finset.sum_div, hsum, hcard, div_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlaw hτ)
  refine (div_le_div_of_nonneg_right hXY' (by positivity)).trans (le_of_eq ?_)
  unfold tauOf
  rw [pow_add, pow_add]
  field_simp

/-! ### The releases from one tree -/

open scoped Classical in
private lemma hitInd_le (T : Shape) (v : Torus d n) (t : Term d n) (e : Fin T.k → Fin d × Bool)
    (S F C : Finset (Torus d n)) (j : Torus d n) (a : Fin (T.k + 1))
    (ha : T.pos v e a.val = j) (hS : S ⊆ sites T v e) (hF : F ⊆ sites T v e)
    (hC : C ⊆ sites T v e) (σ : Steps d b) :
    hitInd S F C j σ t
      ≤ ∑ u : Node b, ∑ c : Fin (T.k + 1), if Q T v t a u c e σ then (1 : ℝ) else 0 := by
  have h0 : ∀ (u : Node b) (c : Fin (T.k + 1)),
      (0 : ℝ) ≤ if Q T v t a u c e σ then (1 : ℝ) else 0 := fun u c => by
    split <;> norm_num
  unfold hitInd
  split
  · rename_i h
    obtain ⟨⟨u, hu, hhit⟩, hlab⟩ := h
    have hx : nodeSite j σ u ∈ sites T v e := by
      rcases Finset.mem_union.1 hhit with h | h
      · exact hF h
      · exact hC h
    obtain ⟨c, -, hc⟩ := Finset.mem_image.1 hx
    have hj : j ∈ sites T v e := ha ▸ mem_sites (Nat.le_of_lt_succ a.2)
    have hq : Q T v t a u c e σ := by
      refine ⟨hu, by rw [ha]; exact hc.symm, ?_, ?_, ?_⟩
      · rw [hlab.1]
        exact Finset.insert_subset (Finset.mem_union_left _ hj)
          (hS.trans Finset.subset_union_left)
      · rw [ha]
        refine hlab.2.1.trans (Finset.insert_subset (Finset.mem_union_left _ hj) ?_)
        exact Finset.union_subset (hF.trans Finset.subset_union_left) Finset.subset_union_right
      · rw [ha]
        exact hlab.2.2.trans
          (Finset.union_subset (hC.trans Finset.subset_union_left) Finset.subset_union_right)
    refine le_trans ?_ (Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun c _ => h0 u c)
      (Finset.mem_univ u))
    refine le_trans ?_ (Finset.single_le_sum (fun c _ => h0 u c) (Finset.mem_univ c))
    rw [ite_eq_left hq]
  · exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun c _ => h0 u c

private lemma sum_powerset_le {ι α : Type} [Fintype ι] [DecidableEq α] (f : ι → α)
    (U : Finset α) (hU : U ⊆ Finset.univ.image f) (g : Finset α → ℝ) (hg : ∀ s, 0 ≤ g s)
    [DecidableEq ι] (B : ℝ) (hB : ∀ A : Finset ι, g (A.image f) ≤ B)
    (hsub : ∀ s ∈ U.powerset, g s ≤ B) :
    ∑ s ∈ U.powerset, g s ≤ (2 : ℝ) ^ Fintype.card ι * B := by
  have hB0 : 0 ≤ B := le_trans (hg _) (hB ∅)
  have hcard : U.powerset.card ≤ 2 ^ Fintype.card ι := by
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by norm_num)
      (le_trans (Finset.card_le_card hU) Finset.card_image_le)
  refine (Finset.sum_le_card_nsmul _ _ B hsub).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB0

open scoped Classical in
private lemma Big_le (b₀ : ℕ) (T : Shape) (v : Torus d n) (t : Term d n)
    (e : Fin T.k → Fin d × Bool) :
    Big b₀ (T.term v e) t ≤ (8 : ℝ) ^ (T.k + 1) *
      ∑ a : Fin (T.k + 1), ∑ u : Node b₀, ∑ c : Fin (T.k + 1),
        stepAvg (d := d) (b := b₀) fun σ => if Q T v t a u c e σ then (1 : ℝ) else 0 := by
  set U := (T.term v e).1 ∪ (T.term v e).2.2 with hUdef
  have hU : U ⊆ sites T v e := by
    refine Finset.union_subset ?_ ?_ <;>
      exact Finset.image_subset_iff.2 fun i _ => mem_sites (Nat.le_of_lt_succ i.2)
  set g : Fin (T.k + 1) → ℝ := fun a => ∑ u : Node b₀, ∑ c : Fin (T.k + 1),
    stepAvg (d := d) (b := b₀) fun σ => if Q T v t a u c e σ then (1 : ℝ) else 0 with hg
  have hg0 : ∀ a, 0 ≤ g a := fun a => Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun c _ =>
    div_nonneg (Finset.sum_nonneg fun σ _ => by split <;> norm_num) (Nat.cast_nonneg _)
  set G := ∑ a, g a with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun a _ => hg0 a
  have hj : ∀ S ∈ U.powerset, ∀ F ∈ U.powerset, ∀ C ∈ U.powerset,
      ∑ j ∈ U, stepAvg (d := d) (b := b₀) (fun σ => hitInd S F C j σ t) ≤ G := by
    intro S hS F hF C hC
    have hS' := (Finset.mem_powerset.1 hS).trans hU
    have hF' := (Finset.mem_powerset.1 hF).trans hU
    have hC' := (Finset.mem_powerset.1 hC).trans hU
    set f : Torus d n → ℝ := fun j => stepAvg (d := d) (b := b₀) fun σ => hitInd S F C j σ t
      with hf
    have hf0 : ∀ j, 0 ≤ f j := fun j =>
      div_nonneg (Finset.sum_nonneg fun σ _ => by
        unfold hitInd
        split <;> norm_num) (Nat.cast_nonneg _)
    refine (sum_le_sum_pos T v e hU f hf0).trans (Finset.sum_le_sum fun a _ => ?_)
    simp only [hf, hg, stepAvg]
    simp only [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum fun σ _ =>
      hitInd_le T v t e S F C _ a rfl hS' hF' hC' σ).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
  have hpow : U.powerset.card ≤ 2 ^ (T.k + 1) := by
    rw [Finset.card_powerset]
    refine Nat.pow_le_pow_right (by norm_num) ((Finset.card_le_card hU).trans ?_)
    exact Finset.card_image_le.trans (by simp)
  have step : ∀ (h : Finset (Torus d n) → ℝ) (B : ℝ), 0 ≤ B → (∀ s ∈ U.powerset, h s ≤ B) →
      ∑ s ∈ U.powerset, h s ≤ (2 : ℝ) ^ (T.k + 1) * B := by
    intro h B hB0 hh
    refine (Finset.sum_le_card_nsmul _ _ B hh).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpow) hB0
  have h8 : (8 : ℝ) ^ (T.k + 1) * G
      = 2 ^ (T.k + 1) * (2 ^ (T.k + 1) * (2 ^ (T.k + 1) * G)) := by
    rw [show (8 : ℝ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]
    ring
  unfold Big
  rw [← hUdef, h8]
  exact step _ _ (by positivity) fun S hS => step _ _ (by positivity) fun F hF =>
    step _ _ hG0 fun C hC => hj S hS F hF C hC

/-! ### The piece -/

/-- The trees of the right side which come from `T`. -/
private noncomputable def newTrees (b₀ : ℕ) (T : Shape) : List Shape :=
  relabels T ++
    (Finset.univ : Finset (Fin (T.k + 1) × Node b₀ × Fin (T.k + 1))).toList.flatMap
      fun x => relabels (graft T x.1 x.2.1 x.2.2)

theorem GraftStmt_holds : GraftStmt := by
  classical
  intro b₀ Ts
  set K : ℝ := (Ts.map fun T => (8 : ℝ) ^ (T.k + 1)).sum + 1 with hK
  have hs0 : ∀ x ∈ Ts.map fun T => (8 : ℝ) ^ (T.k + 1), (0 : ℝ) ≤ x := by
    intro x hx
    obtain ⟨T, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have hK1 : 1 ≤ K := by
    have := List.sum_nonneg hs0
    linarith
  have hK8 : ∀ T ∈ Ts, (8 : ℝ) ^ (T.k + 1) ≤ K := by
    intro T hT
    have := List.single_le_sum hs0 _ (List.mem_map_of_mem (f := fun T => (8 : ℝ) ^ (T.k + 1)) hT)
    linarith
  refine ⟨Ts.flatMap (newTrees b₀), K, fun d n hd hn v C Φ hC hdom => ?_⟩
  have hτ : 0 ≤ tauOf d := by
    unfold tauOf
    positivity
  have hK0 : 0 ≤ K := le_trans zero_le_one hK1
  have assemble : ∀ (W : Term d n → Term d n → ℝ), (∀ t t', 0 ≤ W t t') → ∀ (M : ℝ) (t' : Term d n),
      (∀ T ∈ Ts, (∑ e : Fin T.k → Fin d × Bool, W (T.term v e) t') / (2 * d : ℝ) ^ T.k
        ≤ M * law v (newTrees b₀ T) t') →
      |∑ t : Term d n, |Φ t| * W t t'| ≤ C * M * law v (Ts.flatMap (newTrees b₀)) t' := by
    intro W hW M t' h
    rw [abs_of_nonneg (Finset.sum_nonneg fun t _ => mul_nonneg (abs_nonneg _) (hW _ _))]
    refine (dom_sum_le hdom (fun t => W t t') fun t => hW _ _).trans ?_
    rw [mul_assoc, law_flatMap]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum h
  constructor
  · intro t'
    have hB0 : ∀ t t' : Term d n, 0 ≤ Big b₀ t t' := fun t t' =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => div_nonneg (Finset.sum_nonneg fun σ _ => by
          unfold hitInd
          split <;> norm_num) (Nat.cast_nonneg _)
    refine (assemble (Big b₀) hB0 (K * tauOf d) t' fun T hT => ?_).trans (le_of_eq ?_)
    swap
    · change _ = K * C * tauOf d * law v _ t'
      ring
    have h2d : (0 : ℝ) ≤ (2 * d : ℝ) ^ T.k := by positivity
    have h1 : (∑ e : Fin T.k → Fin d × Bool, Big b₀ (T.term v e) t') / (2 * d : ℝ) ^ T.k
        ≤ (8 : ℝ) ^ (T.k + 1) * ∑ a : Fin (T.k + 1), ∑ u : Node b₀, ∑ c : Fin (T.k + 1),
          (∑ e : Fin T.k → Fin d × Bool, stepAvg (d := d) (b := b₀)
            (fun σ => if Q T v t' a u c e σ then (1 : ℝ) else 0)) / (2 * d : ℝ) ^ T.k := by
      refine (div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun e _ => Big_le b₀ T v t' e) h2d).trans (le_of_eq ?_)
      rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_comm, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm, Finset.sum_div]
    have h2 : (∑ a : Fin (T.k + 1), ∑ u : Node b₀, ∑ c : Fin (T.k + 1),
          (∑ e : Fin T.k → Fin d × Bool, stepAvg (d := d) (b := b₀)
            (fun σ => if Q T v t' a u c e σ then (1 : ℝ) else 0)) / (2 * d : ℝ) ^ T.k)
        ≤ tauOf d * law v (newTrees b₀ T) t' := by
      have h3 : (∑ a : Fin (T.k + 1), ∑ u : Node b₀, ∑ c : Fin (T.k + 1),
          law v (relabels (graft T a u c)) t') ≤ law v (newTrees b₀ T) t' := by
        unfold newTrees
        rw [law_append, law_flatMap, Finset.sum_map_toList]
        refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (law_nonneg _ _ _))
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 hτ)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ => count_le hd hn T v t' a u c
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hK8 T hT) (mul_nonneg hτ (law_nonneg _ _ _))
  · intro t'
    have hR0 : ∀ t t' : Term d n, 0 ≤ Relab t t' := by
      intro t t'
      unfold Relab
      split <;> norm_num
    refine (assemble Relab hR0 K t' fun T _ => ?_).trans (le_of_eq ?_)
    swap
    · change _ = K * C * law v _ t'
      ring
    set s := Finset.univ.filter fun e : Fin T.k → Fin d × Bool => Sub t' (sites T v e) with hs
    have h1 : (∑ e : Fin T.k → Fin d × Bool, Relab (T.term v e) t') ≤ s.card := by
      rw [hs, ← Finset.sum_boole]
      refine Finset.sum_le_sum fun e _ => ?_
      have hU : (T.term v e).1 ∪ (T.term v e).2.2 ⊆ sites T v e := by
        refine Finset.union_subset ?_ ?_ <;>
          exact Finset.image_subset_iff.2 fun i _ => mem_sites (Nat.le_of_lt_succ i.2)
      unfold Relab
      split
      · rename_i h
        rw [ite_eq_left (show Sub t' (sites T v e) from
          ⟨h.1.trans hU, h.2.1.trans hU, h.2.2.trans hU⟩)]
      · split <;> norm_num
    have h2 : (s.card : ℝ) / (2 * d : ℝ) ^ T.k ≤ law v (newTrees b₀ T) t' := by
      refine (card_le_law T v t' s fun e he => (Finset.mem_filter.1 he).2).trans ?_
      unfold newTrees
      rw [law_append]
      exact le_add_of_nonneg_right (law_nonneg _ _ _)
    refine (div_le_div_of_nonneg_right h1 (by positivity)).trans (h2.trans ?_)
    exact le_mul_of_one_le_left (law_nonneg _ _ _) hK1

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.GraftStmt_holds
