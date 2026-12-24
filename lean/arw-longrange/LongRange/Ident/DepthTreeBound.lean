/-
**Up to depth `H` the forest with the lookback `H` and no obstacle is the tree with the full
history** (`DepthTreeBound` of `StageBStrong`).

A number below `2 ^ (H + 1)` is never deferred, so there the forest is the visits of the tree; a
later number changes nothing which is counted; and the count of depth `m ≤ H` sees neither the
visits after depth `m` nor the lookback.
-/
import LongRange.StageBStrong
import LongRange.Tree.Heap
import LongRange.Tree.Visits

namespace ArwLongrange
namespace Forest

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {P : G → ℝ} {s r p : ℝ}

/-! ## The low numbers -/

private lemma max_one_div_low {h m : ℕ} (hm : m < 2 ^ (h + 1)) : max 1 (m / 2 ^ h) = 1 := by
  have : m / 2 ^ h < 2 := Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
  omega

private lemma under_one_of_pos {j : ℕ} (hj : 1 ≤ j) : Under 1 j := by
  have h1 : Nat.log2 1 = 0 := by decide
  have h2 := Nat.log2_self_le (n := j) (by omega)
  have h3 := Nat.lt_log2_self (n := j)
  rw [pow_succ] at h3
  rw [Under, h1, Nat.sub_zero]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- Among no obstacles nothing is blocked below `2 ^ (H + 1)`: the ancestor `H` generations up is
the root. -/
lemma not_blocked_of_lt {G : Type} [AddCommGroup G] [DecidableEq G] {H m : ℕ}
    (hm : m < 2 ^ (H + 1)) (T : ℕ → TCell G) (z : G) : ¬ Blocked H ∅ T m z := by
  rintro (h | ⟨j, -, hj, -, hu⟩)
  · simp at h
  · rw [max_one_div_low hm] at hu
    exact hu (under_one_of_pos hj.1)

private lemma deliver_low {H m : ℕ} (hm : m < 2 ^ (H + 1)) (pay : (ℕ → TCell G) → G → ℝ)
    (g : (ℕ → TCell G) → ℝ) (T : ℕ → TCell G) :
    deliver P s r p H ∅ pay m g 2 T = visitBack P s r p H m g T := by
  simp only [deliver, visitBack, tsum_fintype, ite_eq_right (not_blocked_of_lt hm T _),
    RCLike.ofReal_real_eq_id, id_eq, acc]

private lemma forest_low {H : ℕ} (pay : ℕ → (ℕ → TCell G) → G → ℝ) (g : (ℕ → TCell G) → ℝ)
    (l l' : List ℕ) (hl : ∀ m ∈ l, m < 2 ^ (H + 1)) :
    forest P s r p H ∅ pay (l ++ l') g
      = visitsBack P s r p H l (forest P s r p H ∅ pay l' g) := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    funext T
    simp only [List.cons_append, forest, visitsBack]
    rw [ih fun n hn => hl n (List.mem_cons_of_mem _ hn)]
    exact deliver_low (hl m List.mem_cons_self) _ _ _

/-! ## The numbers which change nothing -/

private lemma deliver_inv (hP : ∑ x, P x = 1) (H : ℕ) (E : Finset G) (m : ℕ)
    (g : (ℕ → TCell G) → ℝ) (hu : ∀ T c, g (Function.update T m c) = g T)
    (hd : ∀ T, g (dropKid T m) = g T) (k : ℕ) (T : ℕ → TCell G) :
    deliver P s r p H E (fun _ _ => 0) m g k T = g T := by
  induction k generalizing T with
  | zero => rfl
  | succ k ih =>
    by_cases hp : Present T m
    · simp only [deliver, ite_eq_left hp]
      rw [Finset.sum_congr rfl (g := fun x => P x * g T), ← Finset.sum_mul, hP, one_mul]
      intro x _
      congr 1
      split_ifs
      · rw [zero_add, ih, hd]
      · simp only [acc, hu, TreeVisits.emitSum_const, TreeVisits.oldSum_const]
    · simp only [deliver, ite_eq_right hp]

private lemma forest_inv (hP : ∑ x, P x = 1) (H : ℕ) (E : Finset G) (g : (ℕ → TCell G) → ℝ)
    (l : List ℕ) (hu : ∀ m ∈ l, ∀ T c, g (Function.update T m c) = g T)
    (hd : ∀ m ∈ l, ∀ T, g (dropKid T m) = g T) :
    forest P s r p H E (fun _ _ _ => 0) l g = g := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    funext T
    simp only [forest]
    rw [ih (fun n hn => hu n (List.mem_cons_of_mem _ hn))
      (fun n hn => hd n (List.mem_cons_of_mem _ hn))]
    exact deliver_inv hP H E m g (hu m List.mem_cons_self) (hd m List.mem_cons_self) 2 T

/-! ## Visits of the tree: the lookback, the cut and linearity -/

private lemma visitsBack_lookback {h h' : ℕ} (g : (ℕ → TCell G) → ℝ) (l : List ℕ)
    (hl : ∀ m ∈ l, m < 2 ^ (h + 1) ∧ m < 2 ^ (h' + 1)) :
    visitsBack P s r p h l g = visitsBack P s r p h' l g := by
  have _ := ‹Fintype G›
  induction l with
  | nil => rfl
  | cons m l ih =>
    have hb : ∀ (t : ℕ → TCell G) (x : G), lastBitBack h t m x = lastBitBack h' t m x := by
      intro t x
      unfold lastBitBack
      rw [max_one_div_low (hl m List.mem_cons_self).1,
        max_one_div_low (hl m List.mem_cons_self).2]
    funext t
    simp only [visitsBack, visitBack, hb]
    rw [ih fun n hn => hl n (List.mem_cons_of_mem _ hn)]

private lemma visitsBack_cut (hP : ∑ x, P x = 1) {H m : ℕ} (hm : m ≤ H)
    (g : (ℕ → TCell G) → ℝ)
    (hg : ∀ T T' : ℕ → TCell G, (∀ i < 2 ^ (m + 1), T' i = T i) → g T' = g T) :
    visitsBack P s r p H (List.range' 2 (2 ^ (H + 1) - 2)) g
      = visitsBack P s r p m (List.range' 2 (2 ^ (m + 1) - 2)) g := by
  have hs : HasSum P 1 := hP ▸ hasSum_fintype P
  have h2 : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
  have hle : 2 ^ (m + 1) ≤ 2 ^ (H + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e : List.range' 2 (2 ^ (H + 1) - 2)
      = List.range' 2 (2 ^ (m + 1) - 2)
        ++ List.range' (2 ^ (m + 1)) (2 ^ (H + 1) - 2 ^ (m + 1)) := by
    have h := List.range'_append_1 (s := 2) (m := 2 ^ (m + 1) - 2)
      (n := 2 ^ (H + 1) - 2 ^ (m + 1))
    rw [show 2 + (2 ^ (m + 1) - 2) = 2 ^ (m + 1) by omega] at h
    rw [h]
    congr 1
    omega
  have hhigh : visitsBack P s r p H
      (List.range' (2 ^ (m + 1)) (2 ^ (H + 1) - 2 ^ (m + 1))) g = g := by
    funext t
    rw [TreeVisits.visitsBack_eq]
    refine TreeVisits.visitsW_of_const hs _ t (g t) fun t' ht' => hg t t' fun i hi => ht' i ?_
    rw [List.mem_range'_1]
    omega
  rw [e, TreeVisits.visitsBack_eq, TreeVisits.visitsW_append, ← TreeVisits.visitsBack_eq,
    ← TreeVisits.visitsBack_eq, hhigh]
  refine visitsBack_lookback g _ fun n hn => ?_
  rw [List.mem_range'_1] at hn
  omega

private lemma emitSum_sum {ι : Type} (S : Finset ι) (a : Bool) (f : ι → Bool → Fin 3 → ℝ) :
    (emitSum s p a fun b k => ∑ v ∈ S, f v b k) = ∑ v ∈ S, emitSum s p a (f v) := by
  simp only [emitSum, Finset.mul_sum]
  rw [Finset.sum_comm (s := S)]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

private lemma oldSum_sum {ι : Type} (S : Finset ι) (o : Option Bool) (f : ι → Bool → Bool → ℝ) :
    (oldSum r o fun a n => ∑ v ∈ S, f v a n) = ∑ v ∈ S, oldSum r o (f v) := by
  cases o with
  | some a => rfl
  | none => simp only [oldSum, Finset.mul_sum, ← Finset.sum_add_distrib]

private lemma visitsBack_sum {ι : Type} (S : Finset ι) (g : ι → (ℕ → TCell G) → ℝ) (h : ℕ)
    (l : List ℕ) :
    visitsBack P s r p h l (fun t => ∑ v ∈ S, g v t)
      = fun t => ∑ v ∈ S, visitsBack P s r p h l (g v) t := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    funext t
    simp only [visitsBack, ih]
    unfold visitBack
    split_ifs
    · simp only [tsum_fintype, emitSum_sum, oldSum_sum, Finset.mul_sum]
      exact Finset.sum_comm
    · rfl

/-! ## Signs -/

private lemma emitSum_pos (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (a : Bool)
    (g : Bool → Fin 3 → ℝ) (hg : ∀ b k, 0 ≤ g b k) : 0 ≤ emitSum s p a g := by
  refine Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg ?_ ?_) (hg b k)
  · unfold bern
    split_ifs
    · exact hs.1
    · exact sub_nonneg.2 hs.2
  · have h1 : 0 ≤ 1 - p := sub_nonneg.2 hp.2
    have h0 : 0 ≤ p := hp.1
    unfold binw
    positivity

private lemma oldSum_pos (hr : r ∈ Set.Icc (0 : ℝ) 1) (o : Option Bool) (g : Bool → Bool → ℝ)
    (hg : ∀ a n, 0 ≤ g a n) : 0 ≤ oldSum r o g := by
  cases o with
  | some a => exact hg _ _
  | none => exact add_nonneg (mul_nonneg hr.1 (hg _ _)) (mul_nonneg (sub_nonneg.2 hr.2) (hg _ _))

private lemma visitsBack_pos (hP : ∀ x, 0 ≤ P x) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (h : ℕ) (l : List ℕ)
    (g : (ℕ → TCell G) → ℝ) (hg : ∀ t, 0 ≤ g t) (t : ℕ → TCell G) :
    0 ≤ visitsBack P s r p h l g t := by
  induction l generalizing t with
  | nil => exact hg t
  | cons m l ih =>
    simp only [visitsBack, visitBack]
    split_ifs
    · simp only [tsum_fintype, RCLike.ofReal_real_eq_id, id_eq]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x)
        (oldSum_pos hr _ _ fun a n => emitSum_pos hs hp a _ fun b k => ih _)
    · exact ih t

/-! ## The counts -/

private lemma card_split (H : ℕ) (Q : ℕ → Prop) [DecidablePred Q] (h0 : ¬ Q 0) :
    ((Finset.range (2 ^ (H + 1))).filter Q).card
      = ∑ m ∈ Finset.range (H + 1), ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Q).card := by
  simp only [Finset.card_filter]
  induction H with
  | zero =>
    rw [Finset.sum_range_one, show (2 : ℕ) ^ (0 + 1) = 2 from rfl, show (2 : ℕ) ^ 0 = 1 from rfl,
      Finset.sum_range_eq_add_Ico _ (by norm_num : 0 < 2), ite_eq_right h0, zero_add]
  | succ H ih =>
    rw [Finset.sum_range_succ _ (H + 1), ← ih, Finset.sum_range_add_sum_Ico]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The mean over the root. -/
private noncomputable def rootAv (s r p : ℝ) (F : (ℕ → TCell G) → ℝ) : ℝ :=
  oldSum r none fun a _ => emitSum s p a fun b k =>
    F (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩)

private lemma rootAv_sum {ι : Type} (S : Finset ι) (F : ι → (ℕ → TCell G) → ℝ) :
    rootAv s r p (fun t => ∑ v ∈ S, F v t) = ∑ v ∈ S, rootAv s r p (F v) := by
  have _ := ‹DecidableEq G›
  have _ := ‹Fintype G›
  simp only [rootAv, emitSum_sum, oldSum_sum]

/-- **A count to depth `H` of the forest is the sum of the counts of the depths of the tree.** `Q`
says which vertices are counted. -/
private lemma treeMean_count (hP : ∑ x, P x = 1) (H : ℕ) (Q : (ℕ → TCell G) → ℕ → Prop)
    [∀ T, DecidablePred (Q T)] (h0 : ∀ T, ¬ Q T 0)
    (hQ : ∀ (n i : ℕ) (T T' : ℕ → TCell G), i < 2 ^ (n + 1) → (∀ u < 2 ^ n, T' u = T u) →
      (T' i).new = (T i).new → (Q T' i ↔ Q T i)) :
    treeMean P s r p H ∅ (fun _ _ _ => 0)
        (fun T => (((Finset.range (2 ^ (H + 1))).filter (Q T)).card : ℝ))
      = ∑ m ∈ Finset.range (H + 1), rootAv s r p (visitsBack P s r p m
          (List.range' 2 (2 ^ (m + 1) - 2))
          fun T => (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (Q T)).card : ℝ)) := by
  set g : (ℕ → TCell G) → ℝ :=
    fun T => (((Finset.range (2 ^ (H + 1))).filter (Q T)).card : ℝ) with hgdef
  have hlow : ∀ T T' : ℕ → TCell G, (∀ u < 2 ^ H, T' u = T u) →
      (∀ u < 2 ^ (H + 1), (T' u).new = (T u).new) → g T' = g T := by
    intro T T' h1 h2
    simp only [hgdef]
    congr 2
    refine Finset.filter_congr fun i hi => ?_
    rw [Finset.mem_range] at hi
    exact hQ H i T T' hi h1 (h2 i hi)
  have h2 : 2 ≤ 2 ^ (H + 1) := Nat.le_self_pow (by omega) 2
  have hN : 2 ^ (H + 1) ≤ numBound H (Fintype.card G) := by
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have : H + 1 ≤ (H + 1) * Fintype.card G := Nat.le_mul_of_pos_right _ Fintype.card_pos
    omega
  have e : List.range' 2 (numBound H (Fintype.card G) - 2)
      = List.range' 2 (2 ^ (H + 1) - 2)
        ++ List.range' (2 ^ (H + 1)) (numBound H (Fintype.card G) - 2 ^ (H + 1)) := by
    have h := List.range'_append_1 (s := 2) (m := 2 ^ (H + 1) - 2)
      (n := numBound H (Fintype.card G) - 2 ^ (H + 1))
    rw [show 2 + (2 ^ (H + 1) - 2) = 2 ^ (H + 1) by omega] at h
    rw [h]
    congr 1
    omega
  have hhigh : forest P s r p H ∅ (fun _ _ _ => 0)
      (List.range' (2 ^ (H + 1)) (numBound H (Fintype.card G) - 2 ^ (H + 1))) g = g := by
    have key : ∀ m ∈ List.range' (2 ^ (H + 1)) (numBound H (Fintype.card G) - 2 ^ (H + 1)),
        ∀ (T : ℕ → TCell G) (i : ℕ) (c : TCell G), m ≤ i →
          g (Function.update T i c) = g T := by
      intro m hm T i c hi
      rw [List.mem_range'_1] at hm
      have hp : 2 ^ H ≤ 2 ^ (H + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      refine hlow _ _ (fun u hu => ?_) fun u hu => ?_
      · exact Function.update_of_ne (by omega) _ _
      · rw [Function.update_of_ne (by omega)]
    refine forest_inv hP H ∅ g _ (fun m hm T c => key m hm T m c le_rfl) fun m hm T => ?_
    rw [List.mem_range'_1] at hm
    have hm2 : 2 ^ H ≤ m / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num), ← pow_succ]
      exact hm.1
    refine hlow _ _ (fun u hu => ?_) fun u _ => ?_
    · exact Function.update_of_ne (by omega) _ _
    · unfold dropKid
      rcases eq_or_ne u (m / 2) with h | h
      · rw [h, Function.update_self]
      · rw [Function.update_of_ne h]
  have hsplit : g = fun T => ∑ m ∈ Finset.range (H + 1),
      (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (Q T)).card : ℝ) := by
    funext T
    simp only [hgdef]
    rw [card_split H (Q T) (h0 T), Nat.cast_sum]
  have hstart : treeMean P s r p H ∅ (fun _ _ _ => 0) g
      = rootAv s r p (visitsBack P s r p H (List.range' 2 (2 ^ (H + 1) - 2)) g) := by
    have hf : forest P s r p H ∅ (fun _ _ _ => 0)
          (List.range' 2 (numBound H (Fintype.card G) - 2)) g
        = visitsBack P s r p H (List.range' 2 (2 ^ (H + 1) - 2)) g := by
      rw [e, forest_low _ _ _ _ fun m hm => ?_, hhigh]
      rw [List.mem_range'_1] at hm
      omega
    unfold treeMean rootAv
    rw [hf]
  rw [hstart, hsplit, visitsBack_sum, rootAv_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [visitsBack_cut hP (by omega : m ≤ H)]
  intro T T' h
  congr 2
  refine Finset.filter_congr fun i hi => ?_
  rw [Finset.mem_Ico] at hi
  exact hQ (m + 1) i T T' (hi.2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))) h
    (by rw [h i hi.2])

theorem DepthTreeBound_holds : DepthTreeBound := by
  intro G _ _ _ P s r p hP
  have hpres : ∀ (n i : ℕ) (T T' : ℕ → TCell G), i < 2 ^ (n + 1) → (∀ u < 2 ^ n, T' u = T u) →
      (Present T' i ↔ Present T i) := by
    intro n i T T' hi h
    refine TreeVisits.present_congr fun u hu => h u ?_
    rw [pow_succ] at hi
    omega
  have h0 : ∀ T : ℕ → TCell G, ¬ Present T 0 := fun T h => by simpa using h.1
  refine ⟨fun H E => ?_, fun H _ => ⟨?_, ?_⟩, fun hP0 hs hr hp m => ⟨?_, ?_⟩⟩
  · unfold treeMean
    rw [forest_inv hP H E (fun _ => 0) _ (fun _ _ _ _ => rfl) fun _ _ _ => rfl]
    simp only [TreeVisits.emitSum_const, TreeVisits.oldSum_const]
  · exact treeMean_count hP H (fun T i => Present T i) h0
      fun n i T T' hi h _ => hpres n i T T' hi h
  · exact treeMean_count hP H (fun T i => Present T i ∧ (T i).new = true)
      (fun T h => h0 T h.1) fun n i T T' hi h hn => by rw [hpres n i T T' hi h, hn]
  · exact oldSum_pos hr _ _ fun a _ => emitSum_pos hs hp a _ fun b k =>
      visitsBack_pos hP0 hs hr hp _ _ _ (fun _ => Nat.cast_nonneg _) _
  · exact oldSum_pos hr _ _ fun a _ => emitSum_pos hs hp a _ fun b k =>
      visitsBack_pos hP0 hs hr hp _ _ _ (fun _ => Nat.cast_nonneg _) _

end Forest
end ArwLongrange
