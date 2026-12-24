/-
`h` generations of the free exploration forget the state except for its width.

One free generation is a mean over independent draws, one for each vertex of the generation. This
mean passes to the two subtrees of the root, so `k` generations are a sum over the vertices `v` of
depth `k` of `k` such means on the subtree of `v`. After `h` steps the subtrees are empty: what is
left is the law of a state grown from a new vertex, and the number of vertices of depth `h`.
-/
import HighDimSeeded.Cuts.TiltMix
import HighDimSeeded.Proofs.VStep

set_option autoImplicit false

open ArwMonotonicity ArwDensity ArwThreshold
open scoped Matrix

namespace ArwHighDim.Seeded

namespace OFree

variable {d : ℕ}

private abbrev Draw (d : ℕ) := (Fin d × Bool) × Bool × Bool

/-- The vertex which the free rule makes from a draw. -/
private def node (c : Draw d) : ONode d :=
  (c.1, c.2.2, c.2.1, true, !(c.2.1 && !c.2.2), c.2.2 && !c.2.1)

/-- The number of children of a vertex. -/
private def kids (o : Option (ONode d)) : ℕ :=
  o.elim 0 (fun n => n.2.2.2.2.1.toNat + n.2.2.2.2.2.toNat)

/-- The vertex `i` is the root or a child which its parent has: draw it from `c`. -/
private def born (F : OForest d) (i : ℕ) (c : Draw d) : Option (ONode d) :=
  if i = 0 ∨ oPending F i = true then some (node c) else none

/-- Keep the generations below `m` of `F` and draw generation `m`. -/
private def ext (m : ℕ) (F : OForest d) (c : Fin (2 ^ m) → Draw d) : OForest d := fun i =>
  if i < 2 ^ m - 1 then F i
  else if h : i < 2 ^ (m + 1) - 1 then born F i (c ⟨i - (2 ^ m - 1), by rw [pow_succ] at h; omega⟩)
  else none

/-- The subtree of the child `w` of the root. -/
private def sub (w : ℕ) (F : OForest d) : OForest d := fun i => F (subIx w i)

/-- A vertex below the root exists exactly when its parent has that child. -/
private def Cl (m : ℕ) (F : OForest d) : Prop :=
  ∀ i, 0 < i → i < 2 ^ m - 1 → (F i).isSome = oPending F i

/-! ## Heap indices -/

private lemma two_le {m : ℕ} (hm : 1 ≤ m) : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2

private lemma parent_lt {i m : ℕ} (hi : i < 2 ^ (m + 1) - 1) (h0 : 0 < i) :
    parent i < 2 ^ m - 1 := by
  rw [pow_succ] at hi
  unfold parent
  omega

private lemma subIx_pos (w i : ℕ) : 0 < subIx w i := by
  have : 0 < (w + 1) * 2 ^ gen i := Nat.mul_pos (Nat.succ_pos w) (Nat.two_pow_pos _)
  unfold subIx
  omega

private lemma subIx_zero (w : ℕ) : subIx w 0 = w + 1 := by
  have : gen 0 = 0 := VStep.gen_eq 0 0 (by simp) (by simp)
  simp [subIx, this]

private lemma sub_index {w i : ℕ} (_hw : w < 2) (hi : 0 < i) :
    parent (subIx w i) = subIx w (parent i) ∧ childNo (subIx w i) = childNo i := by
  obtain ⟨p, c, hc, e, hp, -⟩ := VStep.eq_child i (Nat.pos_iff_ne_zero.1 hi)
  have hg : gen i = gen p + 1 := by rw [e]; exact VStep.gen_child p c hc
  have hs : subIx w i = 2 * subIx w p + 1 + c := by
    unfold subIx
    rw [hg, pow_succ, e]
    ring
  rw [hp, hs]
  have h0 := subIx_pos w p
  constructor
  · unfold parent
    omega
  · rw [e]
    unfold childNo
    omega

private lemma pending_sub {w i : ℕ} (hw : w < 2) (hi : 0 < i) (F : OForest d) :
    oPending (sub w F) i = oPending F (subIx w i) := by
  obtain ⟨h1, h2⟩ := sub_index hw hi
  unfold oPending sub
  rw [h1, h2]

private lemma pending_congr {F G : OForest d} {i : ℕ} (h : F (parent i) = G (parent i)) :
    oPending F i = oPending G i := by
  unfold oPending
  rw [h]

/-! ## Draws of one generation -/

private lemma ext_old {m i : ℕ} (F : OForest d) (c : Fin (2 ^ m) → Draw d) (hi : i < 2 ^ m - 1) :
    ext m F c i = F i :=
  ite_eq_left hi

private lemma ext_new {m i : ℕ} (F : OForest d) (c : Fin (2 ^ m) → Draw d) (h1 : 2 ^ m - 1 ≤ i)
    (h2 : i < 2 ^ (m + 1) - 1) (j : Fin (2 ^ m)) (hj : j.val = i - (2 ^ m - 1)) :
    ext m F c i = born F i (c j) := by
  unfold ext
  rw [ite_eq_right (not_lt.2 h1), dite_eq_left h2]
  congr 2
  exact Fin.ext hj.symm

private lemma ext_out {m i : ℕ} (F : OForest d) (c : Fin (2 ^ m) → Draw d)
    (hi : 2 ^ (m + 1) - 1 ≤ i) : ext m F c i = none := by
  have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right two_pos (by omega)
  unfold ext
  rw [ite_eq_right (by omega), dite_eq_right (by omega)]

private lemma closed_ext {m : ℕ} {F : OForest d} (hF : Cl m F) (c : Fin (2 ^ m) → Draw d) :
    Cl (m + 1) (ext m F c) := by
  intro i h0 hi
  have hp := parent_lt hi h0
  have e : oPending (ext m F c) i = oPending F i := pending_congr (ext_old F c hp)
  rw [e]
  by_cases h : i < 2 ^ m - 1
  · rw [ext_old F c h]
    exact hF i h0 h
  · rw [ext_new F c (not_lt.1 h) hi ⟨i - (2 ^ m - 1), by rw [pow_succ] at hi; omega⟩ rfl]
    unfold born
    cases hq : oPending F i <;> simp [h0.ne']

private lemma closed_sub {m w : ℕ} (hw : w < 2) {F : OForest d} (hF : Cl (m + 1) F) :
    Cl m (sub w F) := by
  intro i h0 hi
  rw [pending_sub hw h0]
  exact hF _ (subIx_pos w i) ((VStep.subIx_lt_iff w i m hw).2 hi)

/-- The place of the draw `j` of the subtree of the child `w`. -/
private def inj (n : ℕ) (w : Fin 2) (j : Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  ⟨w.val * 2 ^ n + j.val, by
    have h := j.isLt
    have hw : w.val * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ]
    omega⟩

private lemma inj_injective (n : ℕ) (w : Fin 2) : Function.Injective (inj n w) := by
  intro a b h
  have := Fin.val_eq_of_eq h
  simp only [inj] at this
  exact Fin.ext (by omega)

private lemma sub_ext {n : ℕ} (w : Fin 2) (F : OForest d) (c : Fin (2 ^ (n + 1)) → Draw d)
    (h : 1 ≤ n ∨ oPending F (w.val + 1) = true) :
    sub w.val (ext (n + 1) F c) = ext n (sub w.val F) (c ∘ inj n w) := by
  funext i
  have hw := w.isLt
  have h1 := VStep.subIx_lt_iff w.val i n hw
  have h2 := VStep.subIx_lt_iff w.val i (n + 1) hw
  show ext (n + 1) F c (subIx w.val i) = _
  by_cases ho : i < 2 ^ n - 1
  · rw [ext_old F c (h1.2 ho), ext_old _ _ ho]
    rfl
  by_cases hi : i < 2 ^ (n + 1) - 1
  · have hg : gen i = n := by
      have a := (VStep.gen_lt_iff i (n + 1)).1 hi
      have b := mt (VStep.gen_lt_iff i n).2 ho
      omega
    have hj : i - (2 ^ n - 1) < 2 ^ n := by rw [pow_succ] at hi; omega
    have hs : subIx w.val i = i + (w.val * 2 ^ n + 2 ^ n) := by
      unfold subIx
      rw [hg]
      ring
    have hn := Nat.one_le_two_pow (n := n)
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    rw [ext_new F c (not_lt.1 (mt h1.1 ho)) (h2.2 hi) (inj n w ⟨_, hj⟩)
        (by simp only [inj]; omega),
      ext_new _ _ (not_lt.1 ho) hi ⟨_, hj⟩ rfl]
    have hb : (subIx w.val i = 0 ∨ oPending F (subIx w.val i) = true)
        ↔ (i = 0 ∨ oPending (sub w.val F) i = true) := by
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · have hn0 : n = 0 := by
          have : gen 0 = 0 := VStep.gen_eq 0 0 (by simp) (by simp)
          omega
        rw [subIx_zero]
        simp [h.resolve_left (by omega)]
      · rw [pending_sub hw h0]
        simp [h0.ne', (subIx_pos w.val i).ne']
    unfold born
    simp only [hb, Function.comp_apply]
  · rw [ext_out F c (not_lt.1 (mt h2.1 hi)), ext_out _ _ (not_lt.1 hi)]

/-! ## Means over the draws -/

variable {lam r : ℝ}

/-- The weight of a family of independent draws. -/
private noncomputable def pw (lam r : ℝ) {α : Type*} [Fintype α] (c : α → Draw d) : ℝ :=
  ∏ a, oWeight d lam r (c a)

private lemma pw_sum (hd : 1 ≤ d) (α : Type*) [Fintype α] [DecidableEq α] :
    ∑ c : α → Draw d, pw lam r c = 1 := by
  unfold pw
  rw [← Fintype.prod_sum (fun (_ : α) (x : Draw d) => oWeight d lam r x)]
  simp [oWeight_sum hd]

/-- Draws which are not read can be forgotten. -/
private lemma marg (hd : 1 ≤ d) {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {e : α → β} (he : Function.Injective e) (g : (α → Draw d) → ℝ) :
    ∑ c : β → Draw d, pw lam r c * g (c ∘ e) = ∑ c' : α → Draw d, pw lam r c' * g c' := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun c : β → Draw d => c ∘ e) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.sum_congr rfl (g := fun c => pw lam r c * g c')
    fun c hc => by rw [(Finset.mem_filter.1 hc).2], ← Finset.sum_mul]
  congr 1
  set t : β → Finset (Draw d) := fun b => Finset.univ.filter fun x => ∀ a, e a = b → x = c' a
    with ht
  have hfib : Finset.univ.filter (fun c : β → Draw d => c ∘ e = c') = Fintype.piFinset t := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, ht]
    constructor
    · rintro h b a rfl
      exact congrFun h a
    · exact fun h => funext fun a => h (e a) a rfl
  rw [hfib]
  unfold pw
  rw [← Finset.prod_univ_sum t (fun _ x => oWeight d lam r x)]
  refine (Fintype.prod_of_injective e he (fun a => oWeight d lam r (c' a))
    (fun b => ∑ x ∈ t b, oWeight d lam r x) (fun b hb => ?_) (fun a => ?_)).symm
  · have : t b = Finset.univ := Finset.filter_true_of_mem fun x _ a ha => (hb ⟨a, ha⟩).elim
    rw [this, oWeight_sum hd]
  · have : t (e a) = {c' a} := by
      ext x
      simp only [ht, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => h a rfl, fun h a' ha' => by rw [he ha']; exact h⟩
    rw [this, Finset.sum_singleton]

/-- The mean of `g` over the draws of generation `m`. -/
private noncomputable def E (lam r : ℝ) (m : ℕ) (g : OForest d → ℝ) (F : OForest d) : ℝ :=
  ∑ c : Fin (2 ^ m) → Draw d, pw lam r c * g (ext m F c)

/-- The free exploration of the vertices `a, ..., a + j - 1`, all with older parents. -/
private lemma explore_range (hd : 1 ≤ d) (Φ : OForest d → ℝ) (b : ℕ) :
    ∀ (j a : ℕ) (F : OForest d), 0 < a → (∀ i < a + j, parent i < b) → b ≤ a →
      (∀ i, a ≤ i → F i = none) →
      gExplore oFreeAdd lam r Φ (List.range' a j) F
        = ∑ c : Fin j → Draw d, pw lam r c * Φ (fun i =>
            if h : a ≤ i ∧ i < a + j then born F i (c ⟨i - a, by omega⟩) else F i) := by
  intro j
  induction j with
  | zero =>
      intro a F _ _ _ _
      have e : ∀ c : Fin 0 → Draw d, (fun i => if h : a ≤ i ∧ i < a + 0 then
          born F i (c ⟨i - a, by omega⟩) else F i) = F := fun c =>
        funext fun i => dite_eq_right (by omega)
      have h1 : pw lam r (default : Fin 0 → Draw d) = 1 := by simp [pw]
      rw [Fintype.sum_unique, h1, e, one_mul]
      rfl
  | succ j ih =>
      intro a F ha hpar hb hF
      set G : Draw d → OForest d := fun x =>
        if oPending F a = true then oFreeAdd F a x else F with hG
      have hstep : gExplore oFreeAdd lam r Φ (List.range' a (j + 1)) F
          = ∑ x, oWeight d lam r x
              * gExplore oFreeAdd lam r Φ (List.range' (a + 1) j) (G x) := by
        rw [List.range'_succ]
        simp only [gExplore, hG]
        split
        · rfl
        · rw [← Finset.sum_mul, oWeight_sum hd, one_mul]
      have hGa : ∀ x i, i ≠ a → G x i = F i := by
        intro x i hi
        simp only [hG]
        split
        · exact Function.update_of_ne hi _ _
        · rfl
      have hGat : ∀ x, G x a = born F a x := by
        intro x
        simp only [hG, born, ha.ne', false_or]
        split
        · exact Function.update_self ..
        · exact hF a le_rfl
      have hcons : ∀ f : (Fin (j + 1) → Draw d) → ℝ,
          ∑ c, f c = ∑ x, ∑ c : Fin j → Draw d, f (Fin.cons x c) := fun f => by
        rw [← (Fin.consEquiv fun _ : Fin (j + 1) => Draw d).sum_comp f, Fintype.sum_prod_type]
        rfl
      rw [hstep, hcons]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ih (a + 1) (G x) (by omega) (fun i hi => hpar i (by omega)) (by omega)
        (fun i hi => by rw [hGa x i (by omega)]; exact hF i (by omega)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hw : pw lam r (Fin.cons x c : Fin (j + 1) → Draw d)
          = oWeight d lam r x * pw lam r c := by
        unfold pw
        rw [Fin.prod_univ_succ]
        simp
      rw [hw, mul_assoc]
      congr 3
      funext i
      by_cases h1 : a + 1 ≤ i ∧ i < a + 1 + j
      · have h2 : a ≤ i ∧ i < a + (j + 1) := by omega
        have hp : G x (parent i) = F (parent i) :=
          hGa x _ (by have := hpar i (by omega); omega)
        have e : (⟨i - a, by omega⟩ : Fin (j + 1)) = Fin.succ ⟨i - (a + 1), by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [dite_eq_left h1, dite_eq_left h2, e, Fin.cons_succ]
        unfold born
        rw [pending_congr hp]
      · rw [dite_eq_right h1]
        by_cases h3 : i = a
        · have h2 : a ≤ i ∧ i < a + (j + 1) := by omega
          have e : (⟨i - a, by omega⟩ : Fin (j + 1)) = 0 := Fin.ext (by simp [h3])
          rw [dite_eq_left h2, e, Fin.cons_zero, h3, hGat]
        · rw [dite_eq_right (by omega), hGa x i h3]

private lemma explore_gen (hd : 1 ≤ d) {m : ℕ} (hm : 1 ≤ m) (Φ : OForest d → ℝ) (F : OForest d)
    (hF : ∀ i, 2 ^ m - 1 ≤ i → F i = none) :
    gExplore oFreeAdd lam r Φ (List.range' (2 ^ m - 1) (2 ^ m)) F = E lam r m Φ F := by
  have h2 := two_le hm
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  rw [explore_range hd Φ (2 ^ m - 1) (2 ^ m) (2 ^ m - 1) F (by omega)
    (fun i hi => by unfold parent; omega) le_rfl hF]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 2
  funext i
  by_cases h1 : i < 2 ^ m - 1
  · rw [dite_eq_right (by omega), ext_old F c h1]
  by_cases h3 : i < 2 ^ (m + 1) - 1
  · rw [dite_eq_left (by omega), ext_new F c (not_lt.1 h1) h3 ⟨i - (2 ^ m - 1), by omega⟩ rfl]
  · rw [dite_eq_right (by omega), ext_out F c (not_lt.1 h3)]
    exact hF i (by omega)

/-! ## The subtrees at depth `k` -/

/-- The sum of `g` over the subtrees of the vertices of depth `k`. -/
private noncomputable def S : ℕ → (OForest d → ℝ) → OForest d → ℝ
  | 0, g, F => g F
  | k + 1, g, F => ∑ w : Fin 2, if oPending F (w.val + 1) = true then S k g (sub w.val F) else 0

/-- `k` means, for the generations `m, ..., m + k - 1`. -/
private noncomputable def I (lam r : ℝ) : ℕ → ℕ → (OForest d → ℝ) → OForest d → ℝ
  | _, 0, g => g
  | m, k + 1, g => E lam r m (I lam r (m + 1) k g)

/-- The mean of a generation passes to the subtrees. -/
private lemma comm (hd : 1 ≤ d) (g : OForest d → ℝ) : ∀ (k m : ℕ), k ≤ m → ∀ F : OForest d,
    E lam r m (S k g) F = S k (E lam r (m - k) g) F := by
  intro k
  induction k with
  | zero => intro m _ F; rfl
  | succ k ih =>
      intro m hm F
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have hroot : ∀ (c : Fin (2 ^ (n + 1)) → Draw d) (w : Fin 2),
          oPending (ext (n + 1) F c) (w.val + 1) = oPending F (w.val + 1) := by
        intro c w
        have := w.isLt
        have := two_le (Nat.succ_pos n)
        have e : parent (w.val + 1) = 0 := by unfold parent; omega
        exact pending_congr (by rw [e]; exact ext_old F c (by omega))
      have e : n + 1 - (k + 1) = n - k := by omega
      rw [e]
      show ∑ c, pw lam r c * S (k + 1) g (ext (n + 1) F c) = S (k + 1) (E lam r (n - k) g) F
      simp only [S, Finset.mul_sum, hroot]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      split
      · rename_i hp
        have hn : 1 ≤ n ∨ oPending F (w.val + 1) = true := Or.inr hp
        rw [← ih n (by omega)]
        simp only [sub_ext w F _ hn]
        exact marg hd (inj_injective n w) (fun c' => S k g (ext n (sub w.val F) c'))
      · simp

private lemma S_const (a : ℝ) : ∀ (k : ℕ) (F : OForest d),
    S k (fun _ => a) F = a * S k (fun _ => 1) F := by
  intro k
  induction k with
  | zero => intro F; simp [S]
  | succ k ih =>
      intro F
      simp only [S, Finset.mul_sum, mul_ite, mul_zero]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [ih]

private lemma I_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ∀ (k m : ℕ) (g : ι → OForest d → ℝ) (F : OForest d),
      I lam r m k (fun G => ∑ i ∈ s, g i G * a i) F = ∑ i ∈ s, I lam r m k (g i) F * a i := by
  intro k
  induction k with
  | zero => intro m g F; rfl
  | succ k ih =>
      intro m g F
      simp only [I, E, ih, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm

private lemma I_nonneg (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∀ (k m : ℕ) (g : OForest d → ℝ), (∀ G, 0 ≤ g G) → ∀ F, 0 ≤ I lam r m k g F := by
  intro k
  induction k with
  | zero => intro m g hg F; exact hg F
  | succ k ih =>
      intro m g hg F
      exact Finset.sum_nonneg fun c _ => mul_nonneg
        (Finset.prod_nonneg fun a _ => oWeight_nonneg hlam hr _) (ih _ g hg _)

/-- In a closed forest a child which is missing has an empty subtree. -/
private lemma sub_empty {m w : ℕ} (hw : w < 2) {F : OForest d} (hF : Cl (m + 2) F)
    (hp : ¬oPending F (w + 1) = true) : ∀ i < 2 ^ (m + 1) - 1, sub w F i = none := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro hi
      rw [← Option.not_isSome_iff_eq_none]
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · have h4 : 2 ^ 2 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right two_pos (by omega)
        show ¬(F (subIx w 0)).isSome = true
        rw [subIx_zero, hF (w + 1) (by omega) (by omega)]
        exact hp
      · have hpar : parent i < i := by unfold parent; omega
        rw [closed_sub hw hF i h0 hi]
        unfold oPending
        rw [ih _ hpar (by omega)]
        simp

/-- The vertices of depth `m + 1` are the children of the vertices of depth `m`. -/
private lemma count : ∀ (m : ℕ) (F : OForest d), Cl (m + 1) F →
    S (m + 1) (fun _ => (1 : ℝ)) F
      = ∑ j ∈ Finset.range (2 ^ m), (kids (F (2 ^ m - 1 + j)) : ℝ) := by
  intro m
  induction m with
  | zero =>
      intro F _
      have h1 : parent 1 = 0 := rfl
      have h2 : parent 2 = 0 := rfl
      have c1 : childNo 1 = 0 := rfl
      have c2 : childNo 2 = 1 := rfl
      simp only [S, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.reduceAdd,
        oPending, h1, h2, c1, c2, pow_zero, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
        ite_true, one_ne_zero, ite_false]
      unfold kids
      rcases F 0 with _ | ⟨s, o, a, first, k0, k1⟩
      · simp
      · cases k0 <;> cases k1 <;> norm_num
  | succ m ih =>
      intro F hF
      have hp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
      have hn := Nat.one_le_two_pow (n := m)
      have hw : ∀ w : Fin 2, (if oPending F (w.val + 1) = true then
            S (m + 1) (fun _ => (1 : ℝ)) (sub w.val F) else 0)
          = ∑ j ∈ Finset.range (2 ^ m),
              (kids (F (2 ^ (m + 1) - 1 + (w.val * 2 ^ m + j))) : ℝ) := by
        intro w
        have e : ∀ j ∈ Finset.range (2 ^ m), sub w.val F (2 ^ m - 1 + j)
            = F (2 ^ (m + 1) - 1 + (w.val * 2 ^ m + j)) := by
          intro j hj
          rw [Finset.mem_range] at hj
          have hg : gen (2 ^ m - 1 + j) = m :=
            VStep.gen_eq _ _ (by omega) (by omega)
          show F (subIx w.val _) = _
          congr 1
          unfold subIx
          rw [hg, add_mul, one_mul]
          omega
        rw [ih _ (closed_sub w.isLt hF)]
        split
        · exact Finset.sum_congr rfl fun j hj => by rw [e j hj]
        · rename_i hnp
          refine (Finset.sum_eq_zero fun j hj => ?_).symm
          rw [← e j hj, sub_empty w.isLt hF hnp _ (by rw [Finset.mem_range] at hj; omega)]
          simp [kids]
      show ∑ w : Fin 2, _ = _
      rw [Finset.sum_congr rfl fun w _ => hw w, Fin.sum_univ_two, hp, Finset.sum_range_add]
      simp

/-! ## The matrix -/

variable {h : ℕ}

private def res (h : ℕ) (F : OForest d) : OState d h := fun j => F j.val

private lemma oForest_res {F : OForest d} (hF : ∀ i, 2 ^ h - 1 ≤ i → F i = none) :
    oForest (res h F) = F := by
  funext i
  unfold oForest res
  split
  · rfl
  · exact (hF i (by omega)).symm

private lemma res_oForest (t : OState d h) : res h (oForest t) = t := by
  funext j
  exact dite_eq_left j.isLt

private lemma out_oForest (t : OState d h) : ∀ i, 2 ^ h - 1 ≤ i → oForest t i = none :=
  fun _ hi => dite_eq_right (by omega)

/-- `k` steps of the free matrix. -/
private lemma pow_eq (hd : 1 ≤ d) (hh : 2 ≤ h) (f : OState d h → ℝ) :
    ∀ k ≤ h, ∀ t : OState d h, Cl h (oForest t) →
      (oFreeMat d h lam r ^ k).mulVec f t
        = S k (I lam r (h - k) k fun F => f (res h F)) (oForest t) := by
  intro k
  induction k with
  | zero =>
      intro _ t _
      rw [pow_zero, Matrix.one_mulVec]
      show f t = f (res h (oForest t))
      rw [res_oForest]
  | succ k ih =>
      intro hk t ht
      have h4 : 4 ≤ 2 ^ h := Nat.pow_le_pow_right two_pos hh
      obtain ⟨n, hn⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
      set F := oForest t with hF
      set f' : OForest d → ℝ := fun G => f (res h G) with hf'
      set J := I lam r (h - k) k f' with hJ
      set g := (oFreeMat d h lam r ^ k).mulVec f with hg
      have hroot : ∀ w : Fin 2, (F (w.val + 1)).isSome = oPending F (w.val + 1) := fun w => by
        have := w.isLt
        exact ht _ (by omega) (by omega)
      have hstep : E lam r h (oKids g) F
          = ∑ w : Fin 2, if oPending F (w.val + 1) = true then
              E lam r n (S k J) (sub w.val F) else 0 := by
        subst hn
        have h2 := two_le (show 1 ≤ n by omega)
        have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
        unfold E oKids
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hw := w.isLt
        have hsome : ∀ c : Fin (2 ^ (n + 1)) → Draw d,
            (ext (n + 1) F c (w.val + 1)).isSome = oPending F (w.val + 1) := fun c => by
          rw [ext_old F c (by omega), hroot]
        simp only [hsome]
        split
        · rename_i hpw
          have e : ∀ c : Fin (2 ^ (n + 1)) → Draw d,
              g (fun j => ext (n + 1) F c (subIx w.val j.val))
                = S k J (ext n (sub w.val F) (c ∘ inj n w)) := by
            intro c
            have es := sub_ext w F c (Or.inr hpw)
            have eg : (fun j : Fin (2 ^ (n + 1) - 1) => ext (n + 1) F c (subIx w.val j.val))
                = res (n + 1) (ext n (sub w.val F) (c ∘ inj n w)) := by
              funext j
              exact congrFun es j.val
            have eo : oForest (res (n + 1) (ext n (sub w.val F) (c ∘ inj n w)))
                = ext n (sub w.val F) (c ∘ inj n w) := oForest_res fun i hi => ext_out _ _ hi
            rw [eg, ih (by omega) _ (by rw [eo]; exact closed_ext (closed_sub hw ht) _), eo]
          simp only [e]
          exact marg hd (inj_injective n w) (fun c' => S k J (ext n (sub w.val F) c'))
        · simp
      rw [pow_succ', ← Matrix.mulVec_mulVec, ← hg, oFreeMat_mulVec,
        explore_gen hd (by omega) _ _ (out_oForest t), ← hF, hstep]
      have e1 : h - (k + 1) = n - k := by omega
      have e2 : n - k + 1 = h - k := by omega
      have e3 : I lam r (h - (k + 1)) (k + 1) f' = E lam r (n - k) J := by
        rw [e1, hJ, ← e2]
        rfl
      rw [e3]
      show _ = ∑ w : Fin 2, _
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [comm hd J k n (by omega)]

/-- In the forest of a state each existing child belongs to a parent which has it. -/
private lemma closed_state (t : OState d h) (hc : IsState (oCanon t)) : Cl h (oForest t) := by
  intro i h0 hi
  have hpar : parent i < 2 ^ h - 1 := lt_of_le_of_lt (by unfold parent; omega) hi
  have e := hc.1 ⟨i, hi⟩
  rw [ite_eq_right (Nat.pos_iff_ne_zero.1 h0)] at e
  have el : (oCanon t ⟨i, hi⟩).isSome = (oForest t i).isSome := by
    unfold oCanon oForest
    rw [Option.isSome_map, dite_eq_left hi]
  rw [el] at e
  rw [e]
  unfold oPending oCanon
  have ep : oForest t (parent i) = t ⟨parent i, hpar⟩ := dite_eq_left hpar
  rw [ep]
  rcases t ⟨parent i, hpar⟩ with _ | n
  · rfl
  · simp only [Option.map_some, Option.elim_some]
    split <;> simp [Node.kid, *]

private lemma oW_eq {m : ℕ} (t : OState d (m + 1)) :
    oW t = ∑ j ∈ Finset.range (2 ^ m), (kids (oForest t (2 ^ m - 1 + j)) : ℝ) := by
  have hn := Nat.one_le_two_pow (n := m)
  have hp : 2 ^ (m + 1) - 1 = (2 ^ m - 1) + 2 ^ m := by rw [pow_succ]; omega
  set φ : ℕ → ℕ := fun k => if gen k = m then kids (oForest t k) else 0 with hφ
  have e : oW t = ((∑ k ∈ Finset.range (2 ^ (m + 1) - 1), φ k : ℕ) : ℝ) := by
    unfold oW
    rw [← Fin.sum_univ_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : oForest t k.val = t k := dite_eq_left k.isLt
    simp only [hφ, hk, Nat.add_sub_cancel]
    rfl
  rw [e, hp, Finset.sum_range_add, Finset.sum_eq_zero, zero_add, Nat.cast_sum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hg : gen (2 ^ m - 1 + j) = m := VStep.gen_eq _ _ (by omega) (by rw [pow_succ]; omega)
    simp only [hφ, ite_eq_left hg]
  · intro k hk
    rw [Finset.mem_range] at hk
    have := (VStep.gen_lt_iff k m).1 hk
    exact ite_eq_right (by omega)

end OFree

open scoped Classical in
theorem OFreeStmt_holds : OFreeStmt := by
  intro lam hlam h hh d hd r hr
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  refine ⟨fun t' => OFree.I lam r 0 (m + 1)
    (fun F => if OFree.res (m + 1) F = t' then 1 else 0) (fun _ => none), fun t' => ?_,
    fun t hc f => ?_⟩
  · exact OFree.I_nonneg hlam hr _ _ _ (fun G => by split <;> norm_num) _
  have ht := OFree.closed_state t hc
  rw [OFree.pow_eq hd (by omega) f (m + 1) le_rfl t ht, Nat.sub_self]
  -- after `h` generations nothing of the old state is left
  have hconst : ∀ g : OForest d → ℝ, ∀ F : OForest d,
      OFree.I lam r 0 (m + 1) g F = OFree.I lam r 0 (m + 1) g (fun _ => none) := by
    intro g F
    have e : ∀ c : Fin (2 ^ 0) → (Fin d × Bool) × Bool × Bool,
        OFree.ext 0 F c = OFree.ext 0 (fun _ => none) c := by
      intro c
      funext i
      unfold OFree.ext
      split
      · omega
      split
      · have hi : i = 0 := by
          rename_i h1
          simpa using h1
        simp [OFree.born, hi]
      · rfl
    exact Finset.sum_congr rfl fun c _ => by rw [e c]
  set a : ℝ := OFree.I lam r 0 (m + 1) (fun F => f (OFree.res (m + 1) F)) (fun _ => none)
  have ha : OFree.I lam r 0 (m + 1) (fun F => f (OFree.res (m + 1) F)) = fun _ => a :=
    funext fun F => hconst _ F
  rw [ha, OFree.S_const, OFree.count m _ ht, ← OFree.oW_eq, mul_comm]
  congr 1
  have e : (fun F : OForest d => f (OFree.res (m + 1) F))
      = fun F => ∑ t' : OState d (m + 1),
          (if OFree.res (m + 1) F = t' then (1 : ℝ) else 0) * f t' := by
    funext F
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [a]
  rw [e, OFree.I_sum]

end ArwHighDim.Seeded
