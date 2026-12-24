/-
Facts of the release tree `treeLevels`: a depth as the bits (`bitsRun`) and the children
(`kidsRun`) of the deliveries of the depth before, the addresses of the deliveries (length, order,
distinctness), their sites, the absence of descendants below a delivery which emits nothing, and
the locality in the addresses.
-/
import HighDimSeeded.Lower.Cuts.RedirectTree

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-- The bits after one delivery. -/
def bitsStep (t : List (Fin 2) → TreeDatum d) (c : Conf (Torus d n))
    (v : Torus d n × List (Fin 2)) : Conf (Torus d n) :=
  Function.update c v.1 (if (t v.2).1 then none else some 0)

/-- The number of jumps of one delivery. -/
def emitN (t : List (Fin 2) → TreeDatum d) (c : Conf (Torus d n))
    (v : Torus d n × List (Fin 2)) : ℕ :=
  1 + (if c v.1 = none then 1 else 0) - (if (t v.2).1 then 1 else 0)

/-- The children of the deliveries of the list `l`, made in this order. -/
def kidsRun (t : List (Fin 2) → TreeDatum d) :
    Conf (Torus d n) → List (Torus d n × List (Fin 2)) → List (Torus d n × List (Fin 2))
  | _, [] => []
  | c, v :: l => treeKids v.1 v.2 (t v.2) (emitN t c v) ++ kidsRun t (bitsStep t c v) l

lemma fold_treeDeliver (t : List (Fin 2) → TreeDatum d)
    (l : List (Torus d n × List (Fin 2))) :
    ∀ (c : Conf (Torus d n)) (acc : List (Torus d n × List (Fin 2))),
      l.foldl (treeDeliver t) (c, acc) = (bitsRun t c l, acc ++ kidsRun t c l) := by
  induction l with
  | nil => intro c acc; simp [bitsRun, kidsRun]
  | cons v l ih =>
    intro c acc
    rw [List.foldl_cons,
      show treeDeliver t (c, acc) v
        = (bitsStep t c v, acc ++ treeKids v.1 v.2 (t v.2) (emitN t c v)) from rfl, ih]
    simp [bitsRun, bitsStep, kidsRun]

lemma levels_succ (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n)) (j : Torus d n)
    (k : ℕ) : treeLevels t st j (k + 1)
      = (bitsRun t (treeLevels t st j k).1 (treeLevels t st j k).2,
          kidsRun t (treeLevels t st j k).1 (treeLevels t st j k).2) := by
  simp only [treeLevels]
  rw [fold_treeDeliver, List.nil_append]

lemma trace_succ (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n)) (j : Torus d n)
    (k : ℕ) : trace t st j (k + 1) = trace t st j k ++ (treeLevels t st j k).2 := by
  unfold trace
  rw [List.range_succ, List.flatMap_append]
  simp

lemma levels_bits (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n)) (j : Torus d n)
    (k : ℕ) : (treeLevels t st j k).1
      = bitsRun t (treeLevels t st j 0).1 (trace t st j k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [levels_succ, trace_succ]
    simp only [bitsRun, List.foldl_append] at ih ⊢
    rw [← ih]

lemma mem_treeKids {y : Torus d n} {w : List (Fin 2)} {D : TreeDatum d} {m : ℕ}
    {v : Torus d n × List (Fin 2)} : v ∈ treeKids y w D m ↔
      ∃ i : Fin 2, i.val < m ∧ (D.2 i).2 = true ∧ v = (tstep y (D.2 i).1, w ++ [i]) := by
  simp only [treeKids, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    exact ⟨i, h1, h2, rfl⟩
  · rintro ⟨i, h1, h2, rfl⟩
    exact ⟨i, ⟨h1, h2⟩, rfl⟩

lemma mem_kidsRun (t : List (Fin 2) → TreeDatum d) {v : Torus d n × List (Fin 2)}
    (l : List (Torus d n × List (Fin 2))) :
    ∀ c : Conf (Torus d n), v ∈ kidsRun t c l →
      ∃ l1 x l2, l = l1 ++ x :: l2 ∧
        v ∈ treeKids x.1 x.2 (t x.2) (emitN t (bitsRun t c l1) x) := by
  induction l with
  | nil => intro c h; simp [kidsRun] at h
  | cons a l ih =>
    intro c h
    rw [kidsRun, List.mem_append] at h
    rcases h with h | h
    · exact ⟨[], a, l, rfl, h⟩
    · obtain ⟨l1, x, l2, rfl, hv⟩ := ih _ h
      exact ⟨a :: l1, x, l2, rfl, hv⟩

/-- A delivery of depth `k + 2` is a child of a delivery of depth `k + 1`. -/
lemma mem_levels_succ {t : List (Fin 2) → TreeDatum d} {st : Conf (Torus d n)} {j : Torus d n}
    {k : ℕ} {v : Torus d n × List (Fin 2)} (h : v ∈ (treeLevels t st j (k + 1)).2) :
    ∃ x ∈ (treeLevels t st j k).2, ∃ i : Fin 2, ((t x.2).2 i).2 = true ∧
      v = (tstep x.1 ((t x.2).2 i).1, x.2 ++ [i]) := by
  rw [levels_succ] at h
  obtain ⟨l1, x, l2, hl, hv⟩ := mem_kidsRun t _ _ h
  obtain ⟨i, _, h2, h3⟩ := mem_treeKids.1 hv
  exact ⟨x, by rw [hl]; simp, i, h2, h3⟩

lemma levels_length (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n)) (j : Torus d n)
    (k : ℕ) : ∀ v ∈ (treeLevels t st j k).2, v.2.length = k + 1 := by
  induction k with
  | zero =>
    intro v hv
    obtain ⟨i, _, _, rfl⟩ := mem_treeKids.1 hv
    rfl
  | succ k ih =>
    intro v hv
    obtain ⟨x, hx, i, _, rfl⟩ := mem_levels_succ hv
    simp [ih x hx]

lemma nodup_treeKids (y : Torus d n) (w : List (Fin 2)) (D : TreeDatum d) (m : ℕ) :
    ((treeKids y w D m).map Prod.snd).Nodup := by
  unfold treeKids
  rw [List.map_map]
  refine ((List.nodup_finRange 2).filter _).map fun a b h => ?_
  simpa using h

lemma nodup_kidsRun (t : List (Fin 2) → TreeDatum d) (l : List (Torus d n × List (Fin 2))) :
    ∀ c : Conf (Torus d n), (l.map Prod.snd).Nodup → ((kidsRun t c l).map Prod.snd).Nodup := by
  induction l with
  | nil => intro c _; simp [kidsRun]
  | cons v l ih =>
    intro c h
    rw [List.map_cons, List.nodup_cons] at h
    rw [kidsRun, List.map_append, List.nodup_append]
    refine ⟨nodup_treeKids _ _ _ _, ih _ h.2, fun a ha b hb hab => h.1 ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
    obtain ⟨i, _, _, rfl⟩ := mem_treeKids.1 hp
    obtain ⟨l1, x, l2, rfl, hx⟩ := mem_kidsRun t _ _ hq
    obtain ⟨i', _, _, rfl⟩ := mem_treeKids.1 hx
    have h' : v.2 = x.2 := by
      have := congrArg List.dropLast hab
      simpa using this
    rw [h']
    exact List.mem_map_of_mem (by simp)

lemma levels_nodup (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n)) (j : Torus d n)
    (k : ℕ) : ((treeLevels t st j k).2.map Prod.snd).Nodup := by
  induction k with
  | zero => exact nodup_treeKids _ _ _ _
  | succ k ih =>
    rw [levels_succ]
    exact nodup_kidsRun t _ _ ih

lemma trace_length (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n)) (j : Torus d n)
    (k : ℕ) : ∀ v ∈ trace t st j k, 1 ≤ v.2.length ∧ v.2.length ≤ k := by
  induction k with
  | zero => intro v hv; simp [trace] at hv
  | succ k ih =>
    intro v hv
    rw [trace_succ, List.mem_append] at hv
    rcases hv with hv | hv
    · exact ⟨(ih v hv).1, (ih v hv).2.trans (Nat.le_succ k)⟩
    · have := levels_length t st j k v hv
      omega

lemma trace_nodup (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n)) (j : Torus d n)
    (k : ℕ) : ((trace t st j k).map Prod.snd).Nodup := by
  induction k with
  | zero => simp [trace]
  | succ k ih =>
    rw [trace_succ, List.map_append, List.nodup_append]
    refine ⟨ih, levels_nodup t st j k, fun a ha b hb hab => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
    have h1 := (trace_length t st j k p hp).2
    have h2 := levels_length t st j k q hq
    rw [hab] at h1
    omega

/-- Deliveries are made in the order of the depths. -/
lemma trace_sorted (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n)) (j : Torus d n)
    (k : ℕ) : (trace t st j k).Pairwise fun a b => a.2.length ≤ b.2.length := by
  induction k with
  | zero => simp [trace]
  | succ k ih =>
    rw [trace_succ, List.pairwise_append]
    refine ⟨ih, List.Pairwise.imp_of_mem (R := fun _ _ => True) (fun ha hb _ => ?_)
      (List.pairwise_of_forall fun _ _ => trivial), fun a ha b hb => ?_⟩
    · rw [levels_length t st j k _ ha, levels_length t st j k _ hb]
    · have h1 := (trace_length t st j k a ha).2
      have h2 := levels_length t st j k b hb
      omega

lemma mem_trace {t : List (Fin 2) → TreeDatum d} {st : Conf (Torus d n)} {j : Torus d n} {k : ℕ}
    {v : Torus d n × List (Fin 2)} : v ∈ trace t st j k ↔ ∃ i < k, v ∈ (treeLevels t st j i).2 := by
  simp [trace, List.mem_flatMap]

/-! ### Sites -/

/-- The site of the address `a`, the root being at `j`. -/
def siteOf (t : List (Fin 2) → TreeDatum d) (j : Torus d n) (a : List (Fin 2)) : Torus d n :=
  (a.foldl (fun q i => (q.1 ++ [i], tstep q.2 ((t q.1).2 i).1)) (([] : List (Fin 2)), j)).2

lemma siteOf_snoc (t : List (Fin 2) → TreeDatum d) (j : Torus d n) (a : List (Fin 2))
    (i : Fin 2) : siteOf t j (a ++ [i]) = tstep (siteOf t j a) ((t a).2 i).1 := by
  have h : ∀ (a p : List (Fin 2)) (x : Torus d n),
      (a.foldl (fun q i => (q.1 ++ [i], tstep q.2 ((t q.1).2 i).1)) (p, x)).1 = p ++ a := by
    intro a
    induction a with
    | nil => intro p x; simp
    | cons i a ih =>
      intro p x
      rw [List.foldl_cons, ih]
      simp
  unfold siteOf
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [h, List.nil_append]

lemma siteOf_congr {t t' : List (Fin 2) → TreeDatum d} (j : Torus d n) (a : List (Fin 2))
    (h : ∀ v : List (Fin 2), v.length < a.length → t v = t' v) : siteOf t j a = siteOf t' j a := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a i ih =>
    rw [siteOf_snoc, siteOf_snoc, ih fun v hv => h v (by simp; omega), h a (by simp)]

lemma levels_site (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n)) (j : Torus d n)
    (k : ℕ) : ∀ v ∈ (treeLevels t st j k).2, v.1 = siteOf t j v.2 := by
  induction k with
  | zero =>
    intro v hv
    obtain ⟨i, _, _, rfl⟩ := mem_treeKids.1 hv
    exact (siteOf_snoc t j [] i).symm
  | succ k ih =>
    intro v hv
    obtain ⟨x, hx, i, _, rfl⟩ := mem_levels_succ hv
    rw [ih x hx]
    exact (siteOf_snoc t j x.2 i).symm

/-- A delivery comes through a retained edge of its parent. -/
lemma levels_retained (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n)) (j : Torus d n)
    (k : ℕ) : ∀ v ∈ (treeLevels t st j k).2,
      ∃ a i, v.2 = a ++ [i] ∧ ((t a).2 i).2 = true := by
  cases k with
  | zero =>
    intro v hv
    obtain ⟨i, _, h, rfl⟩ := mem_treeKids.1 hv
    exact ⟨[], i, rfl, h⟩
  | succ k =>
    intro v hv
    obtain ⟨x, _, i, h, rfl⟩ := mem_levels_succ hv
    exact ⟨x.2, i, rfl, h⟩

/-! ### A delivery without jumps -/

private lemma split_unique {α β : Type*} (f : α → β) (v : α) :
    ∀ (A B C D : List α), ((A ++ v :: B).map f).Nodup → A ++ v :: B = C ++ v :: D → A = C := by
  intro A
  induction A with
  | nil =>
    intro B C D hn h
    cases C with
    | nil => rfl
    | cons c C =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rw [List.nil_append, List.map_cons, List.nodup_cons] at hn
      exact absurd (List.mem_map_of_mem (f := f) (show v ∈ B by rw [h.2]; simp)) hn.1
  | cons a A ih =>
    intro B C D hn h
    rw [List.cons_append, List.map_cons, List.nodup_cons] at hn
    cases C with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (List.mem_map_of_mem (f := f)
        (show a ∈ A ++ v :: B by rw [h.1]; simp)) hn.1
    | cons c C =>
      simp only [List.cons_append, List.cons.injEq] at h
      rw [h.1, ih B C D hn.2 h.2]

/-- The delivery of the address `w`, found in the trace, has one place there. -/
lemma trace_split_unique {t : List (Fin 2) → TreeDatum d} {st : Conf (Torus d n)} {j : Torus d n}
    {b : ℕ} {v : Torus d n × List (Fin 2)} {pre post pre' post' : List (Torus d n × List (Fin 2))}
    (h : trace t st j b = pre ++ v :: post) (h' : trace t st j b = pre' ++ v :: post') :
    pre = pre' ∧ post = post' := by
  have hn := trace_nodup t st j b
  rw [h] at hn
  have e : pre ++ v :: post = pre' ++ v :: post' := h.symm.trans h'
  have h1 := split_unique Prod.snd v _ _ _ _ hn e
  subst h1
  exact ⟨rfl, (List.cons.inj (List.append_cancel_left e)).2⟩

/-- A delivery which finds bit `0` and draws the new bit `1` has no descendants. -/
lemma no_descendants {t : List (Fin 2) → TreeDatum d} {st : Conf (Torus d n)} {j y : Torus d n}
    {b : ℕ} {w : List (Fin 2)} {pre post : List (Torus d n × List (Fin 2))}
    (hsplit : trace t st j b = pre ++ (y, w) :: post) (hbit : (t w).1 = true)
    (hstate : bitsRun t (treeLevels t st j 0).1 pre y = some 0) (i : Fin 2) (k : ℕ) :
    ∀ v ∈ (treeLevels t st j k).2, ¬ (w ++ [i]) <+: v.2 := by
  have hw : (y, w) ∈ trace t st j b := by rw [hsplit]; simp
  have hwl : 1 ≤ w.length := (trace_length t st j b _ hw).1
  induction k with
  | zero =>
    intro v hv h
    have h1 := h.length_le
    have h2 := levels_length t st j 0 v hv
    rw [List.length_append, h2, List.length_singleton] at h1
    omega
  | succ k ih =>
    intro v hv h
    have hv0 := hv
    rw [levels_succ] at hv
    obtain ⟨l1, x, l2, hl, hk⟩ := mem_kidsRun t _ _ hv
    obtain ⟨c, hc, _, rfl⟩ := mem_treeKids.1 hk
    have hx : x ∈ (treeLevels t st j k).2 := by rw [hl]; simp
    rcases List.prefix_concat_iff.1 h with h' | h'
    · have hxw : w = x.2 := by
        have := congrArg List.dropLast h'
        simpa using this
      have hklen : w.length = k + 1 := hxw ▸ levels_length t st j k x hx
      have hkb : k < b := by
        have : w.length ≤ b := (trace_length t st j b _ hw).2
        omega
      -- `x` is the delivery `(y, w)`, and the trace before it is `pre`
      have hxt : x ∈ trace t st j b := mem_trace.2 ⟨k, hkb, hx⟩
      have hxy : x = (y, w) :=
        List.inj_on_of_nodup_map (trace_nodup t st j b) hxt hw hxw.symm
      have hsplit' : ∃ rest, trace t st j b = (trace t st j k ++ l1) ++ x :: rest := by
        have hmono : ∀ m, trace t st j (k + 1) <+: trace t st j (k + 1 + m) := by
          intro m
          induction m with
          | zero => exact List.prefix_rfl
          | succ m ihm =>
            rw [← add_assoc, trace_succ _ _ _ (k + 1 + m)]
            exact ihm.trans (List.prefix_append _ _)
        obtain ⟨r, hr⟩ := hmono (b - (k + 1))
        rw [Nat.add_sub_cancel' hkb] at hr
        refine ⟨l2 ++ r, ?_⟩
        rw [← hr, trace_succ, hl]
        simp
      obtain ⟨rest, hrest⟩ := hsplit'
      rw [hxy] at hrest
      have hpre := (trace_split_unique hsplit hrest).1
      have hzero : emitN t (bitsRun t (treeLevels t st j k).1 l1) x = 0 := by
        have hs : bitsRun t (treeLevels t st j k).1 l1 y = some 0 := by
          have : bitsRun t (treeLevels t st j k).1 l1
              = bitsRun t (treeLevels t st j 0).1 pre := by
            rw [levels_bits, hpre]
            simp only [bitsRun, List.foldl_append]
          rw [this]
          exact hstate
        rw [hxy]
        simp [emitN, hs, hbit]
      rw [hzero] at hc
      exact Nat.not_lt_zero _ hc
    · exact ih x hx h'

/-! ### Locality -/

/-- The depth `k ≤ b` reads the addresses of length at most `b` only. -/
lemma treeLevels_congr {t t' : List (Fin 2) → TreeDatum d} (st : Conf (Torus d n))
    (j : Torus d n) (b : ℕ) (h : ∀ v : List (Fin 2), v.length ≤ b → t v = t' v) (k : ℕ)
    (hk : k ≤ b) : treeLevels t st j k = treeLevels t' st j k := by
  induction k with
  | zero => simp only [treeLevels, h [] (Nat.zero_le _)]
  | succ k ih =>
    have ih' := ih (by omega)
    simp only [treeLevels]
    rw [← ih']
    refine List.foldl_ext _ _ _ fun q v hv => ?_
    have hv' : t v.2 = t' v.2 := h _ (by rw [levels_length t st j k v hv]; omega)
    simp only [treeDeliver, hv']

end ArwHighDim.Seeded.Lower.LowerCut
