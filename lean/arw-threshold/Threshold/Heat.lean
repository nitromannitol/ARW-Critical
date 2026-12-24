import Threshold.Pieces

/-
Return counts of the simple random walk, and hence all transition probabilities, are small
(l. 161). The words of length `n` are counted by the site at which they end.
-/

open ArwMonotonicity ArwDensity
open scoped Nat

namespace ArwThreshold

namespace Heat

variable {b n : ℕ}

/-- The step of one letter. -/
def step (a : Fin b × Bool) : Site b := nbr 0 a

/-- The opposite letter. -/
def opp : Fin b × Bool ≃ Fin b × Bool :=
  Function.Involutive.toPerm (fun a => (a.1, !a.2)) fun a => by simp

@[simp] lemma opp_apply (a : Fin b × Bool) : opp a = (a.1, !a.2) := rfl

/-- The end point of a word. -/
def ep (w : Fin n → Fin b × Bool) : Site b := ∑ i, step (w i)

/-- The number of words of length `n` which end at `x`. -/
def cnt (b n : ℕ) (x : Site b) : ℕ := ∑ w : Fin n → Fin b × Bool, if ep w = x then 1 else 0

lemma nbr_eq_add (x : Site b) (a : Fin b × Bool) : nbr x a = x + step a := by
  funext k
  by_cases h : k = a.1
  · subst h; simp [step, nbr]
  · simp [step, nbr, h]

lemma foldl_nbr (x : Site b) (l : List (Fin b × Bool)) :
    l.foldl nbr x = x + (l.map step).sum := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih, nbr_eq_add, List.map_cons, List.sum_cons, add_assoc]

lemma pos_length (w : Fin n → Fin b × Bool) : pos w n = ep w := by
  rw [pos, List.take_of_length_le (by simp), foldl_nbr, zero_add, List.map_ofFn,
    List.sum_ofFn]
  rfl

lemma step_opp (a : Fin b × Bool) : step (opp a) = -step a := by
  rcases a with ⟨i, s⟩
  funext k
  by_cases h : k = i
  · subst h; cases s <;> simp [step, nbr]
  · simp [step, nbr, h]

lemma ep_opp (w : Fin n → Fin b × Bool) : ep (opp ∘ w) = -ep w := by
  simp only [ep, Function.comp_apply, step_opp, Finset.sum_neg_distrib]

lemma cnt_neg (x : Site b) : cnt b n (-x) = cnt b n x := by
  unfold cnt
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) opp) _ _ fun w => ?_
  have e : Equiv.arrowCongr (Equiv.refl (Fin n)) opp w = opp ∘ w := rfl
  simp only [e, ep_opp, neg_eq_iff_eq_neg]

/-- A word is a prefix followed by a suffix. -/
lemma cnt_add (m k : ℕ) (x : Site b) :
    cnt b (m + k) x = ∑ p : Fin m → Fin b × Bool, cnt b k (x - ep p) := by
  unfold cnt
  rw [← (Fin.appendEquiv m k).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have e : ep (Fin.appendEquiv m k (p, q)) = ep p + ep q := by
    simp [ep, Fin.sum_univ_add]
  rw [e]
  exact ite_congr (propext eq_sub_iff_add_eq'.symm) (fun _ => rfl) fun _ => rfl

/-- The inequality of Cauchy and Schwarz for the numbers of preimages. -/
lemma sum_card_sub_le {U G : Type*} [Fintype U] [AddCommGroup G] [DecidableEq G] (s : U → G)
    (f : G → ℕ) (hf : ∀ y, f y = ∑ u, if s u = y then 1 else 0) (x : G) :
    ∑ u, f (x - s u) ≤ ∑ u, f (s u) := by
  set Y : Finset G := Finset.univ.image s ∪ Finset.univ.image (fun u => x - s u) with hY
  have hmem : ∀ u, s u ∈ Y := fun u =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
  have hfib : ∀ g : G → ℕ, ∑ u, g (s u) = ∑ y ∈ Y, f y * g y := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (fun u _ => hmem u)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.1 hu).2], Finset.sum_const,
      hf y, ← Finset.card_filter, smul_eq_mul]
  have hrefl : ∀ y ∈ Y, x - y ∈ Y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩)
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 h
      rw [sub_sub_cancel]
      exact hmem u
  have hsq : ∑ y ∈ Y, f (x - y) * f (x - y) = ∑ y ∈ Y, f y * f y :=
    Finset.sum_nbij' (fun y => x - y) (fun y => x - y) hrefl hrefl
      (fun y _ => sub_sub_cancel x y) (fun y _ => sub_sub_cancel x y) fun _ _ => rfl
  rw [hfib (fun y => f (x - y)), hfib f]
  have h : ∑ y ∈ Y, 2 * (f y * f (x - y)) ≤ ∑ y ∈ Y, (f y * f y + f (x - y) * f (x - y)) :=
    Finset.sum_le_sum fun y _ => by
      have := two_mul_le_add_sq (f y) (f (x - y))
      rwa [sq, sq, mul_assoc] at this
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hsq] at h
  omega

/-- The origin is the most likely end point at an even time. -/
lemma cnt_le_closed (r : ℕ) (x : Site b) : cnt b (r + r) x ≤ cnt b (r + r) 0 := by
  rw [cnt_add, cnt_add]
  simp only [zero_sub, cnt_neg]
  exact sum_card_sub_le (fun p : Fin r → Fin b × Bool => ep p) (cnt b r) (fun _ => rfl) x

/-- A closed word has a later letter which is opposite to the first. -/
lemma exists_opp (a : Fin b × Bool) (u : Fin n → Fin b × Bool) (h : step a + ep u = 0) :
    ∃ i, u i = opp a := by
  by_contra hc
  push Not at hc
  have h1 : step a a.1 + ∑ i, step (u i) a.1 = 0 := by
    simpa [ep, Finset.sum_apply] using congrFun h a.1
  have h2 : ∀ i, 0 ≤ step a a.1 * step (u i) a.1 := by
    intro i
    have hi := hc i
    rcases hu : u i with ⟨j, t⟩
    rw [hu] at hi
    rcases a with ⟨k, s⟩
    by_cases hj : k = j
    · subst hj
      have : t = s := by
        have hts : t ≠ !s := fun e => hi (by simp [e])
        cases s <;> cases t <;> simp_all
      subst this
      exact mul_self_nonneg _
    · simp [step, nbr, hj]
  have h3 : step a a.1 * step a a.1 = 1 := by
    rcases a with ⟨k, s⟩
    cases s <;> simp [step, nbr]
  have h4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h2 i
  rw [← Finset.mul_sum] at h4
  have h5 : ∑ i, step (u i) a.1 = -step a a.1 := by omega
  rw [h5, mul_neg, h3] at h4
  omega

lemma cnt_closed_step (m : ℕ) : cnt b (m + 2) 0 ≤ (m + 1) * (2 * b) * cnt b m 0 := by
  classical
  have hcard : ∀ k : ℕ, cnt b k 0
      = (Finset.univ.filter fun w : Fin k → Fin b × Bool => ep w = 0).card := fun k =>
    (Finset.card_filter _ _).symm
  rw [hcard, hcard]
  set C := Finset.univ.filter fun w : Fin m → Fin b × Bool => ep w = 0 with hC
  have hsub : (Finset.univ.filter fun w : Fin (m + 2) → Fin b × Bool => ep w = 0)
      ⊆ (Finset.univ ×ˢ C).image fun z : (Fin (m + 1) × (Fin b × Bool)) × (Fin m → Fin b × Bool) =>
          (Fin.cons z.1.2 (Fin.insertNth z.1.1 (opp z.1.2) z.2) : Fin (m + 2) → Fin b × Bool) := by
    intro w hw
    have hw0 : step (w 0) + ep (Fin.tail w) = 0 := by
      have := (Finset.mem_filter.1 hw).2
      unfold ep at this ⊢
      rwa [Fin.sum_univ_succ] at this
    obtain ⟨i, hi⟩ := exists_opp (w 0) (Fin.tail w) hw0
    have hu : Fin.insertNth i (opp (w 0)) (Fin.removeNth i (Fin.tail w)) = Fin.tail w := by
      rw [← hi]
      exact Fin.insertNth_self_removeNth _ _
    have hrest : ep (Fin.removeNth i (Fin.tail w)) = 0 := by
      have h : ep (Fin.tail w) = step (opp (w 0)) + ep (Fin.removeNth i (Fin.tail w)) := by
        rw [← hi]
        exact Fin.sum_univ_succAbove (fun j => step (Fin.tail w j)) i
      rw [h, step_opp, add_neg_cancel_left] at hw0
      exact hw0
    refine Finset.mem_image.2 ⟨((i, w 0), Fin.removeNth i (Fin.tail w)), ?_, ?_⟩
    · exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hrest⟩⟩
    · change Fin.cons (w 0) (Fin.insertNth i (opp (w 0)) (Fin.removeNth i (Fin.tail w))) = w
      rw [hu, Fin.cons_self_tail]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, mul_comm b 2]

lemma cnt_closed_le (r : ℕ) : cnt b (2 * r) 0 ≤ (2 * r - 1)‼ * (2 * b) ^ r := by
  induction r with
  | zero => simp [cnt, ep]
  | succ r ih =>
    have e : (2 * (r + 1) - 1)‼ = (2 * r + 1) * (2 * r - 1)‼ :=
      Nat.doubleFactorial_add_one (2 * r)
    calc cnt b (2 * r + 2) 0 ≤ (2 * r + 1) * (2 * b) * cnt b (2 * r) 0 := cnt_closed_step _
      _ ≤ (2 * r + 1) * (2 * b) * ((2 * r - 1)‼ * (2 * b) ^ r) := Nat.mul_le_mul_left _ ih
      _ = (2 * (r + 1) - 1)‼ * (2 * b) ^ (r + 1) := by rw [e]; ring

lemma cnt_le (r j : ℕ) (x : Site b) (h : 2 * r ≤ j) :
    cnt b j x * (2 * b) ^ r ≤ (2 * r - 1)‼ * (2 * b) ^ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  have h1 : cnt b (m + 2 * r) x ≤ (2 * b) ^ m * cnt b (2 * r) 0 := by
    rw [cnt_add]
    refine (Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
      show cnt b (2 * r) (x - ep p) ≤ cnt b (2 * r) 0 from ?_).trans_eq ?_
    · rw [two_mul]
      exact cnt_le_closed r _
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, smul_eq_mul, mul_comm b 2]
  calc cnt b (m + 2 * r) x * (2 * b) ^ r
      ≤ (2 * b) ^ m * ((2 * r - 1)‼ * (2 * b) ^ r) * (2 * b) ^ r :=
        Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_left _ (cnt_closed_le r)))
    _ = (2 * r - 1)‼ * (2 * b) ^ (m + 2 * r) := by ring

end Heat

theorem HeatPiece_holds : HeatPiece := by
  classical
  intro b _ r j x h
  have e : (Finset.univ.filter fun w : Fin j → Fin b × Bool => pos w j = x).card
      = Heat.cnt b j x := by
    simp only [Heat.cnt, Finset.card_filter, Heat.pos_length]
  rw [e]
  exact Heat.cnt_le r j x h

end ArwThreshold
