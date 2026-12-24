/-
The first half of the estimates of line 110: without looking back, `ν` of the sum of `f` over the
states of the two children is `b` times `ν f`, since each child of the root has below it a tree with
the law of the root.
-/
import LongRange.Tree.Fresh

namespace ArwLongrange
namespace StageB
namespace RankMean

variable {G : Type} [AddCommGroup G] [DecidableEq G] {𝕜 : Type} [RCLike 𝕜] {h : ℕ}

/-! ## The subtrees of the two children -/

/-- The vertex of the tree which is vertex `i` of the subtree of the child `j` of the root. -/
private def sig (j : Fin 2) (i : ℕ) : ℕ := i + (1 + (j : ℕ)) * 2 ^ Nat.log2 i

/-- The subtree of the child `j`, with the step to its root erased. -/
private def sub (j : Fin 2) (t : ℕ → TCell G) : ℕ → TCell G := fun i =>
  if i = 0 then blank else if i = 1 then { t (sig j i) with step := 0 } else t (sig j i)

private lemma log2_half {i : ℕ} (hi : 2 ≤ i) : Nat.log2 i = Nat.log2 (i / 2) + 1 := by
  rw [Nat.log2_def, ite_eq_left hi]

private lemma sig_one (j : Fin 2) : sig j 1 = 2 + j := by
  simp [sig, Nat.log2_def]
  omega

private lemma sig_half (j : Fin 2) {i : ℕ} (hi : 2 ≤ i) :
    sig j i / 2 = sig j (i / 2) ∧ sig j i % 2 = i % 2 := by
  have : (1 + (j : ℕ)) * 2 ^ Nat.log2 i = 2 * ((1 + (j : ℕ)) * 2 ^ Nat.log2 (i / 2)) := by
    rw [log2_half hi, pow_succ]
    ring
  unfold sig
  omega

private lemma sig_strictMono (j : Fin 2) : StrictMono (sig j) := fun a b hab => by
  have : Nat.log2 a ≤ Nat.log2 b := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right hab.le
  exact add_lt_add_of_lt_of_le hab
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos this))

private lemma le_sig (j : Fin 2) (i : ℕ) : i + 1 ≤ sig j i := by
  unfold sig
  have : 1 ≤ (1 + (j : ℕ)) * 2 ^ Nat.log2 i := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  omega

omit [AddCommGroup G] [DecidableEq G] in
lemma present_one (t : ℕ → TCell G) : Present t 1 :=
  ⟨le_rfl, fun k hk => by simp [Nat.log2_def] at hk⟩

omit [AddCommGroup G] [DecidableEq G] in
private lemma present_step (t : ℕ → TCell G) {i : ℕ} (hi : 2 ≤ i) :
    Present t i ↔ Present t (i / 2) ∧ i % 2 < ((t (i / 2)).kids : ℕ) := by
  have h2 : ∀ k, i / 2 ^ (k + 1) = i / 2 / 2 ^ k := fun k => by
    rw [Nat.div_div_eq_div_mul, pow_succ']
  unfold Present
  rw [log2_half hi, Nat.forall_lt_succ_left]
  simp only [pow_zero, Nat.div_one, h2, zero_add, pow_one]
  constructor
  · exact fun ⟨_, h0, hk⟩ => ⟨⟨by omega, hk⟩, h0⟩
  · exact fun ⟨⟨_, hk⟩, h0⟩ => ⟨by omega, h0, hk⟩

omit [AddCommGroup G] [DecidableEq G] in
lemma present_congr {t t' : ℕ → TCell G} {n : ℕ} (ht : ∀ a < n, t a = t' a) :
    Present t n ↔ Present t' n := by
  unfold Present
  refine and_congr_right fun hn => forall₂_congr fun k _ => ?_
  rw [ht _ (Nat.div_lt_self hn (Nat.one_lt_two_pow (Nat.succ_ne_zero k)))]

omit [DecidableEq G] in
private lemma kids_sub (j : Fin 2) (t : ℕ → TCell G) {i : ℕ} (hi : 1 ≤ i) :
    (sub j t i).kids = (t (sig j i)).kids := by
  unfold sub
  rw [ite_eq_right (by omega)]
  split_ifs <;> rfl

omit [DecidableEq G] in
private lemma present_sig (j : Fin 2) (t : ℕ → TCell G) (i : ℕ) (hi : 1 ≤ i) :
    Present t (sig j i) ↔ (j : ℕ) < ((t 1).kids : ℕ) ∧ Present (sub j t) i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have h2 : 2 ≤ sig j i := (Nat.succ_le_succ hi).trans (le_sig j i)
    rw [present_step t h2]
    rcases eq_or_lt_of_le hi with rfl | hi2
    · have hj := j.2
      rw [sig_one, show (2 + (j : ℕ)) / 2 = 1 by omega, show (2 + (j : ℕ)) % 2 = j by omega]
      simp only [present_one, true_and, and_true]
    · have hi2 : 2 ≤ i := hi2
      rw [(sig_half j hi2).1, (sig_half j hi2).2, present_step (sub j t) hi2,
        ih (i / 2) (by omega) (by omega), kids_sub j t (by omega : 1 ≤ i / 2), and_assoc]

/-! ## Counting a level -/

private lemma sum_double (f : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Finset.Ico (2 * a) (2 * b), f m
      = ∑ v ∈ Finset.Ico a b, (f (2 * v) + f (2 * v + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ← ih, show 2 * (b + 1) = 2 * b + 1 + 1 by ring,
      Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), add_assoc]

omit [AddCommGroup G] [DecidableEq G] in
/-- The number of vertices at a level is the number of children at the level above. -/
lemma count_level (t : ℕ → TCell G) (h : ℕ) (hh : 1 ≤ h) :
    (∑ m ∈ Finset.Ico (2 ^ h) (2 ^ (h + 1)), if Present t m then 1 else 0)
      = ∑ v ∈ Finset.Ico (2 ^ (h - 1)) (2 ^ h),
          if Present t v then ((t v).kids : ℕ) else 0 := by
  have h1 : 2 ^ h = 2 * 2 ^ (h - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hh]
  conv_lhs => rw [pow_succ' 2 h]
  conv_lhs => arg 1; arg 1; rw [h1]
  rw [sum_double _ (by omega)]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv1 : 1 ≤ v := (Nat.two_pow_pos _).trans_le (Finset.mem_Ico.1 hv).1
  simp only [present_step t (by omega : 2 ≤ 2 * v), present_step t (by omega : 2 ≤ 2 * v + 1),
    show 2 * v / 2 = v by omega, show 2 * v % 2 = 0 by omega,
    show (2 * v + 1) / 2 = v by omega, show (2 * v + 1) % 2 = 1 by omega]
  have := (t v).kids.isLt
  by_cases hP : Present t v
  · simp only [hP, true_and, ite_true]
    split_ifs <;> omega
  · simp [hP]

omit [DecidableEq G] in
/-- The children at depth `h` are the pending visits of the two child states. -/
lemma level_children (t : ℕ → TCell G) (h : ℕ) (hh : 1 ≤ h) :
    (∑ m ∈ Finset.Ico (2 ^ h) (2 ^ (h + 1)), if Present t m then ((t m).kids : ℕ) else 0)
      = ∑ j : Fin 2, if (j : ℕ) < ((t 1).kids : ℕ) then frontier (childState h t j) else 0 := by
  set H := 2 ^ (h - 1) with hH
  have h1 : 2 ^ h = 2 * H := by rw [hH, ← pow_succ', Nat.sub_add_cancel hh]
  have h2 : 2 ^ (h + 1) = 4 * H := by rw [pow_succ, h1]; ring
  set f : ℕ → ℕ := fun m => if Present t m then ((t m).kids : ℕ) else 0 with hf
  have key : ∀ j : Fin 2, (∑ i ∈ Finset.Ico H (2 * H), f (i + (1 + (j : ℕ)) * H))
      = if (j : ℕ) < ((t 1).kids : ℕ) then frontier (childState h t j) else 0 := by
    intro j
    have term : ∀ i ∈ Finset.Ico H (2 * H), f (i + (1 + (j : ℕ)) * H)
        = if (j : ℕ) < ((t 1).kids : ℕ) then
            (if Present (childState h t j).tree i then (((childState h t j).tree i).kids : ℕ) else 0)
          else 0 := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hi1 : 1 ≤ i := (Nat.two_pow_pos _).trans_le hi.1
      have hlt : i < 2 ^ h := h1 ▸ hi.2
      have hsig : i + (1 + (j : ℕ)) * H = sig j i := by
        have : Nat.log2 i = h - 1 := by
          rw [Nat.log2_eq_iff (by omega), Nat.sub_add_cancel hh]
          exact ⟨hi.1, hlt⟩
        rw [sig, this]
      have htree : ∀ a < 2 ^ h, (childState h t j).tree a = sub j t a := fun a ha => by
        rw [TState.tree, dite_eq_left ha]
        rfl
      have hpres : Present (childState h t j).tree i ↔ Present (sub j t) i :=
        present_congr fun a ha => htree a (ha.trans hlt)
      simp only [hf, hsig, present_sig j t i hi1, hpres, htree i hlt, kids_sub j t hi1, ite_and]
    rw [Finset.sum_congr rfl term]
    split_ifs
    · rw [frontier, h1, ← hH]
    · exact Finset.sum_const_zero
  rw [Fin.sum_univ_two, ← key, ← key, h1, h2]
  rw [← Finset.sum_Ico_consecutive f (by omega : 2 * H ≤ 3 * H) (by omega : 3 * H ≤ 4 * H)]
  congr 1
  · simp only [Fin.val_zero, add_zero, one_mul]
    rw [Finset.sum_Ico_add' f, show H + H = 2 * H by ring, show 2 * H + H = 3 * H by ring]
  · simp only [Fin.val_one, show (1 + 1) * H = 2 * H by ring]
    rw [Finset.sum_Ico_add' f, show H + 2 * H = 3 * H by ring, show 2 * H + 2 * H = 4 * H by ring]

/-! ## The visits of one subtree -/

omit [DecidableEq G] in
private lemma sub_update (j : Fin 2) (t : ℕ → TCell G) {i : ℕ} (hi : 2 ≤ i) (c : TCell G) :
    sub j (Function.update t (sig j i) c) = Function.update (sub j t) i c := by
  funext a
  rcases eq_or_ne a i with rfl | ha
  · rw [Function.update_self, sub, ite_eq_right (by omega), ite_eq_right (by omega), Function.update_self]
  · rw [Function.update_of_ne ha]
    simp only [sub, Function.update_of_ne ((sig_strictMono j).injective.ne ha)]

omit [DecidableEq G] in
private lemma relabel (P : G → ℝ) (s : ℝ) (r p : 𝕜) (j : Fin 2) (g : (ℕ → TCell G) → 𝕜)
    (l : List ℕ) (hl : ∀ i ∈ l, 2 ≤ i) (t : ℕ → TCell G) (hj : (j : ℕ) < ((t 1).kids : ℕ)) :
    freshVisits P s r p (l.map (sig j)) (fun T => g (sub j T)) t
      = freshVisits P s r p l g (sub j t) := by
  induction l generalizing t with
  | nil => rfl
  | cons i l ih =>
    have hi : 2 ≤ i := hl i List.mem_cons_self
    have ih' := ih fun a ha => hl a (List.mem_cons_of_mem _ ha)
    have h1 : ∀ c, freshVisits P s r p (l.map (sig j)) (fun T => g (sub j T))
          (Function.update t (sig j i) c)
        = freshVisits P s r p l g (Function.update (sub j t) i c) := fun c => by
      rw [ih', sub_update j t hi]
      rw [Function.update_of_ne]
      · exact hj
      · have := le_sig j i
        omega
    have h2 : Present t (sig j i) ↔ Present (sub j t) i := by
      rw [present_sig j t i (by omega), and_iff_right hj]
    simp only [List.map_cons, freshVisits, freshVisit, h1, h2, ih' t hj]

/-! ## The identities without looking back -/

def rootState (b : Bool) (k : Fin 3) : ℕ → TCell G :=
  Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩

/-- `ν` without looking back. -/
noncomputable def freshNu (P : G → ℝ) (s : ℝ) (r p : 𝕜) (f : TState G h → 𝕜) : 𝕜 :=
  rootAvg s r p fun b k =>
    freshVisits P s r p (List.range' 2 (2 ^ h - 2)) (fun T => f fun i => T i) (rootState b k)

private lemma sig_ancestor (j : Fin 2) (k : ℕ) : ∀ i, 1 ≤ i → 2 ≤ sig j i / 2 ^ k →
    ∃ a, 1 ≤ a ∧ a ≤ i ∧ sig j a = sig j i / 2 ^ k := by
  induction k with
  | zero => exact fun i hi _ => ⟨i, hi, le_rfl, by rw [pow_zero, Nat.div_one]⟩
  | succ k ih =>
    intro i hi hk
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at hk ⊢
    rcases eq_or_lt_of_le hi with rfl | hi2
    · have hj := j.2
      rw [sig_one, show (2 + (j : ℕ)) / 2 = 1 by omega] at hk
      have := Nat.div_le_self 1 (2 ^ k)
      omega
    · have hi2 : 2 ≤ i := hi2
      rw [(sig_half j hi2).1] at hk ⊢
      obtain ⟨a, ha, hai, he⟩ := ih (i / 2) (by omega) hk
      exact ⟨a, ha, hai.trans (Nat.div_le_self _ _), he⟩

variable {P : G → ℝ} {δ s : ℝ} {r p : 𝕜}

omit [DecidableEq G] in
/-- The visits below one child of the root see a tree with the law of the root. -/
lemma fresh_child (hP : IsStepLaw P δ) (hh : 1 ≤ h) (f : TState G h → 𝕜) (j : Fin 2)
    (b : Bool) (k : Fin 3) (hj : (j : ℕ) < (k : ℕ)) :
    freshVisits P s r p (List.range' 2 (2 ^ (h + 1) - 2)) (fun T => f (childState h T j))
      (rootState b k) = freshNu P s r p f := by
  have h2 : 2 ≤ 2 ^ h := Nat.le_self_pow (by omega) 2
  have hs : ∀ i, 1 ≤ i → i < 2 ^ h → sig j i < 2 ^ (h + 1) := by
    intro i hi hlt
    have h1 : 2 ^ Nat.log2 i ≤ 2 ^ (h - 1) := by
      refine Nat.pow_le_pow_right two_pos (Nat.le_sub_one_of_lt ?_)
      exact (Nat.log2_lt (by omega)).2 hlt
    have h3 : 2 ^ h = 2 * 2 ^ (h - 1) := by rw [← pow_succ', Nat.sub_add_cancel hh]
    have h4 : (1 + (j : ℕ)) * 2 ^ Nat.log2 i ≤ 2 * 2 ^ (h - 1) :=
      Nat.mul_le_mul (by omega) h1
    rw [sig, pow_succ]
    omega
  set q : ℕ → Prop := fun m => m ∈ (List.range' 1 (2 ^ h - 1)).map (sig j) with hq
  have hfil : (List.range' 2 (2 ^ (h + 1) - 2)).filter (fun m => q m)
      = (List.range' 1 (2 ^ h - 1)).map (sig j) := by
    refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ((List.pairwise_lt_range' 1).filter _)
      ((List.pairwise_lt_range' 1).map _ fun a b hab => sig_strictMono j hab) fun m => ?_
    rw [List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right, fun hm => ⟨?_, hm⟩⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
    rw [List.mem_range'_1] at hi ⊢
    have := le_sig j i
    have := hs i hi.1 (by omega)
    omega
  rw [freshVisits_filter hP q, hfil, show 2 ^ h - 1 = 2 ^ h - 2 + 1 by omega, List.range'_succ,
    List.map_cons]
  · have hpres : Present (rootState (G := G) b k) (sig j 1) :=
      (present_sig j _ 1 le_rfl).2 ⟨by simpa [rootState] using hj, present_one _⟩
    simp only [freshVisits, freshVisit, ite_eq_left hpres]
    refine freshMean_of_new hP fun x b' k' => ?_
    have hne : sig j 1 ≠ 1 := by have := le_sig j 1; omega
    have hsub : sub j (Function.update (rootState b k) (sig j 1) ⟨x, b', true, k'⟩) = rootState b' k' := by
      funext a
      rcases eq_or_ne a 0 with rfl | ha0
      · simp [sub, rootState]
      rcases eq_or_ne a 1 with rfl | ha1
      · simp [sub, rootState]
      have h3 : sig j a ≠ 1 := by have := le_sig j a; omega
      simp [sub, rootState, ha0, ha1, h3, (sig_strictMono j).injective.ne ha1]
    refine (relabel P s r p j (fun T => f fun i => T i) _
      (fun i hi => (List.mem_range'_1.1 hi).1) _ ?_).trans (by rw [hsub])
    rw [Function.update_of_ne hne.symm]
    simpa [rootState] using hj
  · intro m _ hm t c
    refine congrArg f (funext fun i => ?_)
    change sub j (Function.update t m c) i = sub j t i
    rcases eq_or_ne (i : ℕ) 0 with h0 | h0
    · simp [sub, h0]
    have : sig j i ≠ m := fun e => hm (List.mem_map.2
      ⟨i, List.mem_range'_1.2 ⟨by omega, by have := i.2; omega⟩, e⟩)
    simp [sub, Function.update_of_ne this]
  · intro n _ hn k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn
    rw [List.mem_range'_1] at hi
    obtain ⟨a, ha, hai, he⟩ := sig_ancestor j (k + 1) i hi.1 (List.mem_range'_1.1 hk).1
    exact List.mem_map.2 ⟨a, List.mem_range'_1.2 ⟨ha, by omega⟩, he⟩

omit [DecidableEq G] in
/-- `ν` of the sum over the children is `b` times `ν`. -/
lemma fresh_root (hP : IsStepLaw P δ) (H : Small s r p) (hh : 1 ≤ h)
    (f : TState G h → 𝕜) {B : ℝ} (hf : Bdd B f) :
    rootAvg s r p (fun b k => freshVisits P s r p (List.range' 2 (2 ^ (h + 1) - 2))
        (fun T => ∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then f (childState h T j) else 0)
        (rootState (G := G) b k))
      = p * (1 - (s : 𝕜) + r) * freshNu P s r p f := by
  have key : ∀ b k, freshVisits P s r p (List.range' 2 (2 ^ (h + 1) - 2))
      (fun T => ∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then f (childState h T j) else 0)
      (rootState (G := G) b k) = freshNu P s r p f * ((k : ℕ) : 𝕜) := by
    intro b k
    set a : Fin 2 → (ℕ → TCell G) → 𝕜 := fun j T => if (j : ℕ) < ((T 1).kids : ℕ) then 1 else 0
    have hB : ∀ (j : Fin 2) (T : ℕ → TCell G), ‖a j T * f (childState h T j)‖ ≤ B := by
      intro j T
      simp only [a, ite_mul, one_mul, zero_mul]
      split_ifs
      · exact hf _
      · rw [norm_zero]
        exact (norm_nonneg _).trans (hf (childState h T j))
    have e : (fun T : ℕ → TCell G =>
          ∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then f (childState h T j) else 0)
        = fun T => ∑ j : Fin 2, a j T * f (childState h T j) := by
      simp only [a, ite_mul, one_mul, zero_mul]
    have h1 : ∀ j : Fin 2, freshVisits P s r p (List.range' 2 (2 ^ (h + 1) - 2))
        (fun T => a j T * f (childState h T j)) (rootState b k)
          = if (j : ℕ) < (k : ℕ) then freshNu P s r p f else 0 := by
      intro j
      rw [freshVisits_mul]
      · have : a j (rootState b k) = if (j : ℕ) < (k : ℕ) then 1 else 0 := by simp [a, rootState]
        simp only [this, ite_mul, one_mul, zero_mul]
        split_ifs with hj
        · exact fresh_child hP hh f j b k hj
        · rfl
      · intro m hm t c
        have : (1 : ℕ) ≠ m := by have := (List.mem_range'_1.1 hm).1; omega
        simp only [a, Function.update_of_ne this]
    rw [e, freshVisits_sum hP H _ _ hB]
    simp only [h1, Fin.sum_univ_two]
    fin_cases k <;> simp [mul_two]
  simp only [key]
  rw [← rootAvg_kids]
  exact (cellVal_mul s r p none _ (fun c : TCell G => ((c.kids : ℕ) : 𝕜)) (0 : G)).trans
    (mul_comm _ _)

end RankMean
end StageB
end ArwLongrange
