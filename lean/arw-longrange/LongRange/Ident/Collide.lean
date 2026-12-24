/-
The window lemma (line 294 of the text): two lookbacks `h ≤ h'` give the same tree unless two
vertices of the free tree are at the same site and one is not under the ancestor `h` generations
above the other; and two such vertices are at the same site with probability at most
`P^{*(h+1)}`.
-/
import LongRange.Ident.Free
import LongRange.Model.WalkConv

namespace ArwLongrange.Ident

open ArwLongrange ArwLongrange.TreeVisits

/-! ## Ancestors -/

lemma under_of_div {a j t : ℕ} (ha : 1 ≤ a) (e : j / 2 ^ t = a) : Under a j := by
  have hl : Nat.log2 a = Nat.log2 j - t := by
    rw [← e, Nat.log2_eq_log_two, Nat.log_div_base_pow, ← Nat.log2_eq_log_two]
  have hj : j ≠ 0 := by
    rintro rfl
    rw [Nat.zero_div] at e
    omega
  have ht : t ≤ Nat.log2 j := by
    refine (Nat.le_log2 hj).2 ?_
    by_contra hc
    rw [Nat.div_eq_of_lt (by omega)] at e
    omega
  unfold Under
  rw [show Nat.log2 j - Nat.log2 a = t by omega, e]

/-- A longer lookback sees more. -/
lemma under_lookback {h h' m j : ℕ} (hh : h ≤ h') (hu : Under (max 1 (m / 2 ^ h)) j) :
    Under (max 1 (m / 2 ^ h')) j := by
  have e : m / 2 ^ h' = m / 2 ^ h / 2 ^ (h' - h) := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hh]
  unfold Under at hu
  by_cases h0 : 1 ≤ m / 2 ^ h'
  · have h1 : 1 ≤ m / 2 ^ h := le_trans h0 (e ▸ Nat.div_le_self _ _)
    rw [max_eq_right h1] at hu
    rw [max_eq_right h0]
    refine under_of_div h0 (t := (Nat.log2 j - Nat.log2 (m / 2 ^ h)) + (h' - h)) ?_
    rw [pow_add, ← Nat.div_div_eq_div_mul, hu, e]
  · rw [show max 1 (m / 2 ^ h') = 1 by omega]
    have hj : j ≠ 0 := by
      rintro rfl
      rw [Nat.zero_div] at hu
      omega
    refine under_of_div le_rfl (t := Nat.log2 j) (Nat.div_eq_of_lt_le ?_ ?_)
    · simpa using Nat.log2_self_le hj
    · have := Nat.lt_log2_self (n := j)
      rw [pow_succ] at this
      omega

/-- A vertex `w'` which lookback `h` does not show to `w` is off the last `h + 1` vertices of the
way to `w`. -/
lemma off_path {h w w' : ℕ} (hw : 1 ≤ w) (hw' : 1 ≤ w')
    (hu : ¬ Under (max 1 (w / 2 ^ h)) w') :
    h < Nat.log2 w ∧ ∀ k ≤ h, ∀ j, w' / 2 ^ j ≠ w / 2 ^ k := by
  have h2 : 2 ≤ w / 2 ^ h := by
    by_contra hc
    refine hu ?_
    rw [show max 1 (w / 2 ^ h) = 1 by omega]
    refine under_of_div le_rfl (t := Nat.log2 w') (Nat.div_eq_of_lt_le ?_ ?_)
    · simpa using Nat.log2_self_le (by omega : w' ≠ 0)
    · have := Nat.lt_log2_self (n := w')
      rw [pow_succ] at this
      omega
  refine ⟨?_, fun k hk j e => hu ?_⟩
  · have : 2 ^ (h + 1) ≤ w := by
      rw [pow_succ, mul_comm]
      exact (Nat.le_div_iff_mul_le (by positivity)).1 h2
    exact (Nat.le_log2 (by omega)).2 this
  · rw [max_eq_right (by omega : 1 ≤ w / 2 ^ h)]
    refine under_of_div (by omega) (t := j + (h - k)) ?_
    rw [pow_add, ← Nat.div_div_eq_div_mul, e, Nat.div_div_eq_div_mul, ← pow_add,
      Nat.add_sub_cancel' hk]

/-! ## The trees of two lookbacks -/

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h h' : ℕ} {ω : ℕ → TMark G}

/-- The record of a vertex which is there. -/
lemma grow_record {i n : ℕ} (hi : 1 ≤ i) (hin : i < n) (hp : Present (grow h ω n) i) :
    (2 ≤ i → (grow h ω n i).step = (ω i).step) ∧ (grow h ω n i).kids ≤ kept (ω i) 2 := by
  have le : ∀ (μ : TMark G) (k : ℕ), kept μ k ≤ kept μ 2 := by
    intro μ k
    change (kept μ k).val ≤ (kept μ 2).val
    simp only [kept]
    cases μ.keep₁ <;> cases μ.keep₂ <;> simp <;> split_ifs <;> omega
  rw [grow_stable ω (Nat.lt_succ_self i) hin]
  rcases eq_or_lt_of_le hi with rfl | h2
  · exact ⟨fun h => by omega, le _ _⟩
  · have hpi : Present (grow h ω i) i := by
      refine (present_congr fun u hu => ?_).1 hp
      exact grow_stable ω (by omega) hin.le
    rw [grow_succ h2, stepT, ite_eq_left hpi]
    simp only [Function.update_self]
    exact ⟨fun _ => trivial, le _ _⟩

/-- Every vertex of the tree is in the free tree, at the same site. -/
lemma grow_free {n : ℕ} : ∀ i, 1 ≤ i → i < n → Present (grow h ω n) i →
    Present (freeT ω) i ∧ posOf (grow h ω n) i = posOf (freeT ω) i := by
  intro i hi
  refine heapInd (C := fun i => i < n → Present (grow h ω n) i →
    Present (freeT ω) i ∧ posOf (grow h ω n) i = posOf (freeT ω) i) ?_ ?_ i hi
  · intro _ _
    exact ⟨present_one _, by rw [posOf_one, posOf_one]⟩
  · intro v c hv hc ih hn hp
    have hvn : v < n := by omega
    obtain ⟨hpv, hck⟩ := (present_child _ hv hc).1 hp
    obtain ⟨fv, pv⟩ := ih hvn hpv
    refine ⟨(present_child _ hv hc).2 ⟨fv, lt_of_lt_of_le hck (grow_record hv hvn hpv).2⟩, ?_⟩
    rw [posOf_child _ hv hc, posOf_child _ hv hc, pv,
      (grow_record (by omega) hn hp).1 (by omega)]
    rfl

/-- **Off the bad event the two lookbacks give the same tree.** -/
lemma grow_eq (hh : h ≤ h') : ∀ n : ℕ,
    (∀ i < n, ∀ j < i, 1 ≤ j → Present (freeT ω) i → Present (freeT ω) j →
      posOf (freeT ω) j = posOf (freeT ω) i → Under (max 1 (i / 2 ^ h)) j) →
    grow h ω n = grow h' ω n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro H
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n <;> rfl
    have e := ih fun i hi => H i (by omega)
    rw [grow_succ hn, grow_succ hn, ← e]
    unfold stepT
    split_ifs with hp
    swap
    · rfl
    have key : lastBitBack h (grow h ω n) n (posOf (grow h ω n) (n / 2) + (ω n).step)
        = lastBitBack h' (grow h ω n) n (posOf (grow h ω n) (n / 2) + (ω n).step) := by
      have hnext : Present (grow h ω (n + 1)) n :=
        (present_congr fun u hu => (grow_stable ω (by omega) (Nat.le_succ n)).symm).1 hp
      obtain ⟨fn, pn⟩ := grow_free (h := h) (ω := ω) n (by omega) (Nat.lt_succ_self n) hnext
      have site : posOf (freeT ω) n = posOf (grow h ω n) (n / 2) + (ω n).step := by
        have hv : 1 ≤ n / 2 := by omega
        have en : 2 * (n / 2) + n % 2 = n := by omega
        have pc := posOf_child (grow h ω (n + 1)) hv (Nat.mod_lt n two_pos)
        rw [en] at pc
        rw [← pn, pc, (grow_record (by omega) (Nat.lt_succ_self n) hnext).1 hn]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have := Nat.div_le_self (n / 2) (2 ^ k)
        rw [grow_stable ω (show n / 2 / 2 ^ k < n by omega) (Nat.le_succ n)]
      unfold lastBitBack
      congr 1
      refine List.find?_congr fun j hj => ?_
      rw [List.mem_reverse, List.mem_range] at hj
      rw [decide_eq_decide]
      refine and_congr_right fun pj => and_congr_right fun ej =>
        ⟨under_lookback hh, fun _ => ?_⟩
      obtain ⟨fj, qj⟩ := grow_free (h := h) (ω := ω) j pj.1 hj pj
      exact H n (Nat.lt_succ_self n) j hj pj.1 fn fj (by rw [← qj, ej, site])
    simp only [key]

/-! ## The probability of a coincidence -/

variable [Countable G] {P : G → ℝ} {s r p : ℝ}

omit [AddCommGroup G] [DecidableEq G] [Countable G] in
/-- A mark redrawn at `v` moves only the step there. -/
private lemma tsum_step (_hP : IsLaw P) (hW : IsLaw (markWt P s r p)) {f : G → ℝ} {B : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ B) : ∑' μ, markWt P s r p μ * f μ.step = ∑' x, P x * f x := by
  have hs : Summable fun μ : TMark G => markWt P s r p μ * f μ.step := by
    refine Summable.of_norm_bounded (hW.2.summable.mul_right B) fun μ => ?_
    rw [norm_mul, Real.norm_of_nonneg (hW.1 μ)]
    exact mul_le_mul_of_nonneg_left (hf _) (hW.1 μ)
  rw [tsum_mark hs]
  refine tsum_congr fun x => ?_
  congr 1
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  simp [bern]

omit [Countable G] in
/-- A sum of steps at different vertices, shifted by something which does not use these marks,
is at a given site with probability at most the largest mass of the convolution power. -/
lemma coincide_le (hP : IsLaw P) (hW : IsLaw (markWt P s r p)) {K : ℕ} {κ : ℝ}
    (U : Finset ℕ) (hU : ∀ v ∈ U, v < K) (j : ℕ) (hκ : ∀ x, convPow P (j + U.card) x ≤ κ)
    (c : (ℕ → TMark G) → G) (hc : ∀ ω μ, ∀ v ∈ U, c (Function.update ω v μ) = c ω) :
    pmean (markWt P s r p) blankMark K (fun ω => convPow P j (c ω - ∑ v ∈ U, (ω v).step)) ≤ κ := by
  have h0 := hP.1
  have hs := hP.2.summable
  have h1 : ∑' x, P x ≤ 1 := hP.2.tsum_eq.le
  have bd : ∀ l x, ‖convPow P l x‖ ≤ 1 := fun l x => by
    rw [Real.norm_of_nonneg (WalkConv.conv_nonneg P h0 hs h1 l x)]
    exact WalkConv.conv_le_one P h0 hs h1 l x
  induction U using Finset.induction_on generalizing j c with
  | empty =>
    simp only [Finset.sum_empty, sub_zero]
    refine (pmean_mono hW ⟨1, fun _ => bd _ _⟩ ⟨‖κ‖, fun _ => le_rfl⟩ fun ω => ?_).trans_eq
      (pmean_const hW κ)
    exact hκ _
  | insert v U hv ih =>
    rw [pmean_split hW (hU v (Finset.mem_insert_self _ _)) ⟨1, fun _ => bd _ _⟩]
    have e : ∀ ω : ℕ → TMark G, (∑' μ, markWt P s r p μ
        * convPow P j (c (Function.update ω v μ)
            - ∑ u ∈ insert v U, (Function.update ω v μ u).step))
          = convPow P (j + 1) (c ω - ∑ u ∈ U, (ω u).step) := by
      intro ω
      have e1 : ∀ μ : TMark G, c (Function.update ω v μ)
          - ∑ u ∈ insert v U, (Function.update ω v μ u).step
            = (c ω - ∑ u ∈ U, (ω u).step) - μ.step := by
        intro μ
        rw [hc ω μ v (Finset.mem_insert_self _ _), Finset.sum_insert hv, Function.update_self,
          Finset.sum_congr rfl fun u hu => by
            rw [Function.update_of_ne (ne_of_mem_of_not_mem hu hv)]]
        abel
      simp only [e1]
      exact tsum_step hP hW (f := fun x => convPow P j (c ω - ∑ u ∈ U, (ω u).step - x))
        fun x => bd _ _
    simp only [e]
    refine ih (fun u hu => hU u (Finset.mem_insert_of_mem hu)) (j + 1) (fun x => ?_) c
      (fun ω μ u hu => hc ω μ u (Finset.mem_insert_of_mem hu))
    rw [show j + 1 + U.card = j + (insert v U).card by
      rw [Finset.card_insert_of_notMem hv]; ring]
    exact hκ x

omit [Countable G] in
/-- **Two vertices of which lookback `h` does not show the one to the other** are at the same
site with probability at most `κ`. -/
lemma site_le (hP : IsLaw P) (hW : IsLaw (markWt P s r p)) {K h w w' : ℕ} {κ : ℝ}
    (hκ : ∀ x, convPow P (h + 1) x ≤ κ) (hw : 1 ≤ w) (hw' : 1 ≤ w') (hK : w < K)
    (hu : ¬ Under (max 1 (w / 2 ^ h)) w') :
    pmean (markWt P s r p) blankMark K
      (fun ω => if posOf (freeT ω) w' = posOf (freeT ω) w then 1 else 0) ≤ κ := by
  obtain ⟨hl, off⟩ := off_path hw hw' hu
  set U : Finset ℕ := (Finset.range (h + 1)).image fun k => w / 2 ^ k with hUdef
  have inj : Set.InjOn (fun k => w / 2 ^ k) (Finset.range (h + 1) : Set ℕ) := by
    intro a ha b hb e
    rw [Finset.coe_range, Set.mem_Iio] at ha hb
    have := congrArg Nat.log2 e
    simp only [Nat.log2_eq_log_two, Nat.log_div_base_pow] at this
    rw [← Nat.log2_eq_log_two] at this
    omega
  have card : U.card = h + 1 := by
    rw [hUdef, Finset.card_image_of_injOn inj, Finset.card_range]
  have mem : ∀ v ∈ U, ∃ k ≤ h, v = w / 2 ^ k := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨k, by rw [Finset.mem_range] at hk; omega, rfl⟩
  have sub : U ⊆ (Finset.range (Nat.log2 w)).image fun k => w / 2 ^ k :=
    Finset.image_subset_image fun k hk => by
      rw [Finset.mem_range] at hk ⊢
      omega
  have injw : Set.InjOn (fun k => w / 2 ^ k) (Finset.range (Nat.log2 w) : Set ℕ) := by
    intro a ha b hb e
    rw [Finset.coe_range, Set.mem_Iio] at ha hb
    have := congrArg Nat.log2 e
    simp only [Nat.log2_eq_log_two, Nat.log_div_base_pow] at this
    rw [← Nat.log2_eq_log_two] at this
    omega
  have pos : ∀ (ω : ℕ → TMark G) (i : ℕ),
      posOf (freeT ω) i = ∑ k ∈ Finset.range (Nat.log2 i), (ω (i / 2 ^ k)).step := fun _ _ => rfl
  set c : (ℕ → TMark G) → G := fun ω => posOf (freeT ω) w'
    - ∑ v ∈ ((Finset.range (Nat.log2 w)).image fun k => w / 2 ^ k) \ U, (ω v).step with hc
  have split : ∀ ω : ℕ → TMark G, (if posOf (freeT ω) w' = posOf (freeT ω) w then (1 : ℝ) else 0)
      = convPow P 0 (c ω - ∑ v ∈ U, (ω v).step) := by
    intro ω
    have e : c ω - ∑ v ∈ U, (ω v).step = posOf (freeT ω) w' - posOf (freeT ω) w := by
      rw [hc, pos ω w, ← Finset.sum_image (f := fun v => (ω v).step) injw,
        ← Finset.sum_sdiff sub]
      exact sub_sub _ _ _
    rw [e]
    simp only [convPow, sub_eq_zero]
  simp only [split]
  refine coincide_le hP hW U (fun v hv => ?_) 0 (by rwa [card, zero_add]) c
    (fun ω μ v hv => ?_)
  · obtain ⟨k, _, rfl⟩ := mem v hv
    exact lt_of_le_of_lt (Nat.div_le_self _ _) hK
  · obtain ⟨k, hk, rfl⟩ := mem v hv
    rw [hc]
    simp only [pos]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Function.update_of_ne (off k hk i)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      rw [Function.update_of_ne fun e => (Finset.mem_sdiff.1 hu).2 (by rw [e]; exact hv)]

end ArwLongrange.Ident
