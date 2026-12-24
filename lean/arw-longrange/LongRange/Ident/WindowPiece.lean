/-
The window lemma for the means (line 294 of the text): two lookbacks give sums over the depths of
`newDepthMean` and of `depthMean` which differ by at most `6 κ`, where `κ` bounds the masses of
`P^{*(h+1)}`; and the mean size of the tree is at most `4 / 3`. The two trees differ only if the
free tree has two vertices at one site, one of them not under the ancestor `h` generations above
the other. There are at most `S (S - 1) / 2` such pairs in a free tree of size `S`, each counts at
most `S`, and `S ^ 2 (S - 1) / 2 ≤ (25 / 16) 2 ^ S`.
-/
import LongRange.Ident.Collide

namespace ArwLongrange.StageB

open ArwLongrange ArwLongrange.TreeVisits ArwLongrange.Ident

/-! ## Counting -/

private lemma sum_depth (Q : ℕ → Prop) [DecidablePred Q] (n : ℕ) :
    ∑ m ∈ Finset.range n, ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Q).card
      = ((Finset.Ico 1 (2 ^ n)).filter Q).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ n)
    rw [Finset.sum_range_succ, ih, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
      ← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico h1 h2]

private lemma two_pairs (F : Finset ℕ) :
    2 * ∑ w ∈ F, ((F.filter (· < w)).card : ℝ) ≤ (F.card : ℝ) * ((F.card : ℝ) - 1) := by
  induction F using Finset.induction_on_max with
  | empty => simp
  | insert a F ha ih =>
    have haF : a ∉ F := fun h => lt_irrefl a (ha a h)
    have top : (insert a F).filter (· < a) = F := by
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl a), Finset.filter_true_of_mem ha]
    have low : ∀ w ∈ F, (insert a F).filter (· < w) = F.filter (· < w) := fun w hw => by
      rw [Finset.filter_insert, ite_eq_right (not_lt.2 (ha w hw).le)]
    rw [Finset.sum_insert haF, top, Finset.sum_congr rfl fun w hw => by rw [low w hw],
      Finset.card_insert_of_notMem haF]
    push_cast
    nlinarith

private lemma sq_le_exp (k : ℕ) : (k : ℝ) ^ 2 * ((k : ℝ) - 1) / 2 ≤ 25 / 16 * 2 ^ k := by
  rcases lt_or_ge k 5 with h | h
  · interval_cases k <;> norm_num
  induction k, h using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h5 : (5 : ℝ) ≤ k := by exact_mod_cast hk
    have q : ((k : ℝ) + 1) ^ 2 ≤ 2 * k * ((k : ℝ) - 1) := by nlinarith
    have := mul_le_mul_of_nonneg_right q (by positivity : (0 : ℝ) ≤ k)
    rw [pow_succ (2 : ℝ)]
    push_cast
    nlinarith

private lemma isBdd_count {α : Type*} (S : Finset ℕ) (Q : α → ℕ → Prop)
    [∀ a, DecidablePred (Q a)] : IsBdd fun a => (((S.filter (Q a)).card : ℕ) : ℝ) :=
  ⟨S.card, fun a => by
    rw [Real.norm_natCast]
    exact_mod_cast Finset.card_filter_le _ _⟩

/-! ## The bad event -/

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- Both `w` and `w'` are in the free tree and lookback `h` does not show `w'` to `w`. -/
private def Hidden (h : ℕ) (ω : ℕ → TMark G) (w w' : ℕ) : Prop :=
  Present (freeT ω) w ∧ Present (freeT ω) w' ∧ ¬ Under (max 1 (w / 2 ^ h)) w'

private instance (h : ℕ) (ω : ℕ → TMark G) (w w' : ℕ) : Decidable (Hidden h ω w w') := by
  unfold Hidden
  infer_instance

/-- The size of the free tree, once for every hidden pair at one site. -/
private def bad (h K : ℕ) (ω : ℕ → TMark G) : ℝ :=
  ∑ w ∈ Finset.Ico 1 K, ∑ w' ∈ Finset.Ico 1 w,
    (freeSize K ω : ℝ) * (if Hidden h ω w w' then 1 else 0)
      * (if posOf (freeT ω) w' = posOf (freeT ω) w then 1 else 0)

omit [AddCommGroup G] [DecidableEq G] in
private lemma isBdd_weight (h K w w' : ℕ) :
    IsBdd fun ω : ℕ → TMark G => (freeSize K ω : ℝ) * (if Hidden h ω w w' then 1 else 0) := by
  refine ⟨K, fun ω => ?_⟩
  have := freeSize_le K ω
  dsimp only
  split_ifs
  · rw [mul_one, Real.norm_natCast]
    exact_mod_cast this
  · simp

private lemma isBdd_term (h K w w' : ℕ) :
    IsBdd fun ω : ℕ → TMark G => (freeSize K ω : ℝ) * (if Hidden h ω w w' then 1 else 0)
      * (if posOf (freeT ω) w' = posOf (freeT ω) w then 1 else 0) := by
  obtain ⟨B, hB⟩ := isBdd_weight (G := G) h K w w'
  refine ⟨B, fun ω => ?_⟩
  dsimp only
  split_ifs <;> first
    | (rw [mul_one]; simpa [*] using hB ω)
    | (rw [mul_zero, norm_zero]; exact (norm_nonneg _).trans (hB ω))

/-- A count in the tree with one lookback is at most the count with the other plus `bad`. -/
private lemma count_le {h h₁ h₂ K : ℕ} (e : ∀ ω : ℕ → TMark G,
      (∀ i < K, ∀ j < i, 1 ≤ j → Present (freeT ω) i → Present (freeT ω) j →
        posOf (freeT ω) j = posOf (freeT ω) i → Under (max 1 (i / 2 ^ h)) j) →
      grow h₁ ω K = grow h₂ ω K)
    (Q : (ℕ → TCell G) → ℕ → Prop) [∀ T, DecidablePred (Q T)]
    (hQ : ∀ T i, Q T i → Present T i) (ω : ℕ → TMark G) :
    (((Finset.Ico 1 K).filter (Q (grow h₁ ω K))).card : ℝ)
      ≤ (((Finset.Ico 1 K).filter (Q (grow h₂ ω K))).card : ℝ) + bad h K ω := by
  have nonneg : ∀ w w' : ℕ, (0 : ℝ) ≤ (freeSize K ω : ℝ) * (if Hidden h ω w w' then 1 else 0)
      * (if posOf (freeT ω) w' = posOf (freeT ω) w then 1 else 0) := fun w w' =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num))
      (by split_ifs <;> norm_num)
  by_cases H : ∀ i < K, ∀ j < i, 1 ≤ j → Present (freeT ω) i → Present (freeT ω) j →
      posOf (freeT ω) j = posOf (freeT ω) i → Under (max 1 (i / 2 ^ h)) j
  · rw [e ω H]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun w' _ => nonneg w w')
  push Not at H
  obtain ⟨i, hi, j, hj, hj1, fi, fj, site, hu⟩ := H
  have le : ((Finset.Ico 1 K).filter (Q (grow h₁ ω K))).card ≤ freeSize K ω := by
    unfold freeSize
    rw [← Finset.card_filter]
    refine Finset.card_le_card fun x hx => ?_
    rw [Finset.mem_filter] at hx ⊢
    rw [Finset.mem_Ico] at hx ⊢
    exact ⟨hx.1, (grow_free x hx.1.1 hx.1.2 (hQ _ _ hx.2)).1⟩
  have le' : (((Finset.Ico 1 K).filter (Q (grow h₁ ω K))).card : ℝ) ≤ bad h K ω := by
    refine le_trans ?_ (Finset.single_le_sum (fun w _ => Finset.sum_nonneg fun w' _ => nonneg w w')
      (Finset.mem_Ico.2 ⟨by omega, hi⟩ : i ∈ Finset.Ico 1 K))
    refine le_trans ?_ (Finset.single_le_sum (fun w' _ => nonneg i w')
      (Finset.mem_Ico.2 ⟨hj1, hj⟩ : j ∈ Finset.Ico 1 i))
    rw [ite_eq_left (show Hidden h ω i j from ⟨fi, fj, hu⟩), ite_eq_left site, mul_one, mul_one]
    exact_mod_cast le
  exact le'.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

omit [AddCommGroup G] [DecidableEq G] in
/-- There are at most `S (S - 1) / 2` hidden pairs. -/
private lemma pairs_le (h K : ℕ) (ω : ℕ → TMark G) :
    ∑ w ∈ Finset.Ico 1 K, ∑ w' ∈ Finset.Ico 1 w,
        (freeSize K ω : ℝ) * (if Hidden h ω w w' then 1 else 0)
      ≤ 25 / 16 * 2 ^ freeSize K ω := by
  set F := (Finset.Ico 1 K).filter (Present (freeT ω)) with hF
  have hS : freeSize K ω = F.card := (Finset.card_filter _ _).symm
  have inner : ∀ w ∈ Finset.Ico 1 K, (∑ w' ∈ Finset.Ico 1 w,
      if Hidden h ω w w' then (1 : ℝ) else 0)
        ≤ if Present (freeT ω) w then ((F.filter (· < w)).card : ℝ) else 0 := by
    intro w hw
    split_ifs with hp
    · rw [Finset.sum_boole]
      refine Nat.cast_le.2 (Finset.card_le_card fun x hx => ?_)
      rw [Finset.mem_filter, Finset.mem_Ico] at hx
      rw [Finset.mem_filter, hF, Finset.mem_filter, Finset.mem_Ico]
      rw [Finset.mem_Ico] at hw
      exact ⟨⟨⟨hx.1.1, hx.1.2.trans hw.2⟩, hx.2.2.1⟩, hx.1.2⟩
    · exact (Finset.sum_eq_zero fun w' _ => ite_eq_right fun c => hp c.1).le
  have count : (∑ w ∈ Finset.Ico 1 K, ∑ w' ∈ Finset.Ico 1 w,
      if Hidden h ω w w' then (1 : ℝ) else 0) ≤ ∑ w ∈ F, ((F.filter (· < w)).card : ℝ) := by
    refine (Finset.sum_le_sum inner).trans_eq ?_
    rw [← Finset.sum_filter]
  simp only [← Finset.mul_sum]
  refine le_trans ?_ (sq_le_exp (freeSize K ω))
  have two := two_pairs F
  rw [← hS] at two
  have := mul_le_mul_of_nonneg_left count (Nat.cast_nonneg (freeSize K ω) : (0 : ℝ) ≤ _)
  have := mul_le_mul_of_nonneg_left two (Nat.cast_nonneg (freeSize K ω) : (0 : ℝ) ≤ _)
  nlinarith

variable [Countable G] {P : G → ℝ} {s r p : ℝ}

omit [Countable G] in
/-- **The mean of `bad`.** The steps are drawn again; the free tree does not use them. -/
private lemma mean_bad (hP : IsLaw P) (hW : IsLaw (markWt P s r p))
    (hp : p ∈ Set.Icc (0 : ℝ) (1 / 8)) {h K : ℕ} {κ : ℝ} (hκ : ∀ x, convPow P (h + 1) x ≤ κ)
    (κ0 : 0 ≤ κ) (hK : 1 ≤ K) :
    pmean (markWt P s r p) blankMark K (bad h K) ≤ 6 * κ := by
  set μ := pmean (markWt P s r p) (blankMark : TMark G) K with hμ
  have one : ∀ w ∈ Finset.Ico 1 K, ∀ w' ∈ Finset.Ico 1 w,
      μ (fun ω => (freeSize K ω : ℝ) * (if Hidden h ω w w' then 1 else 0)
          * (if posOf (freeT ω) w' = posOf (freeT ω) w then 1 else 0))
        ≤ κ * μ (fun ω => (freeSize K ω : ℝ) * (if Hidden h ω w w' then 1 else 0)) := by
    intro w hw w' hw'
    rw [Finset.mem_Ico] at hw hw'
    let mix : ℕ → TMark G → TMark G → TMark G := fun _ a b => { a with step := b.step }
    have redraw := pmean_mix (d := blankMark) (K := K) hW mix (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ a b => by simp only [mix, markWt]; ring) (isBdd_term (G := G) h K w w')
    have inner : ∀ a : ℕ → TMark G,
        (μ fun b => (freeSize K (fun i => mix i (a i) (b i)) : ℝ)
            * (if Hidden h (fun i => mix i (a i) (b i)) w w' then 1 else 0)
            * (if posOf (freeT fun i => mix i (a i) (b i)) w'
                = posOf (freeT fun i => mix i (a i) (b i)) w then 1 else 0))
          = ((freeSize K a : ℝ) * (if Hidden h a w w' then 1 else 0))
              * μ (fun b => if posOf (freeT b) w' = posOf (freeT b) w then 1 else 0) := by
      intro a
      rw [hμ, ← pmean_const_mul]
      rfl
    rw [hμ, redraw, ← hμ]
    simp only [inner]
    rw [hμ, ← pmean_const_mul]
    obtain ⟨B, hB⟩ := isBdd_weight (G := G) h K w w'
    have site : ∀ a : ℕ → TMark G,
        ((freeSize K a : ℝ) * (if Hidden h a w w' then 1 else 0))
            * μ (fun b => if posOf (freeT b) w' = posOf (freeT b) w then 1 else 0)
          ≤ κ * ((freeSize K a : ℝ) * (if Hidden h a w w' then 1 else 0)) := by
      intro a
      by_cases c : Hidden h a w w'
      · rw [mul_comm κ]
        exact mul_le_mul_of_nonneg_left (site_le hP hW hκ hw.1 hw'.1 hw.2 c.2.2)
          (by rw [ite_eq_left c, mul_one]; exact Nat.cast_nonneg _)
      · simp [ite_eq_right c]
    refine pmean_mono hW ⟨B * ‖μ (fun b => if posOf (freeT b) w' = posOf (freeT b) w
      then 1 else 0)‖, fun a => ?_⟩ ⟨‖κ‖ * B, fun a => ?_⟩ site
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB a) (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB a) (norm_nonneg _)
  have split : μ (bad h K) = ∑ w ∈ Finset.Ico 1 K, ∑ w' ∈ Finset.Ico 1 w,
      μ (fun ω => (freeSize K ω : ℝ) * (if Hidden h ω w w' then 1 else 0)
        * (if posOf (freeT ω) w' = posOf (freeT ω) w then 1 else 0)) := by
    unfold bad
    rw [hμ, pmean_sum hW _ fun w _ => isBdd_sum _ fun w' _ => isBdd_term h K w w']
    exact Finset.sum_congr rfl fun w _ => pmean_sum hW _ fun w' _ => isBdd_term h K w w'
  have join : (∑ w ∈ Finset.Ico 1 K, ∑ w' ∈ Finset.Ico 1 w,
      μ (fun ω => (freeSize K ω : ℝ) * (if Hidden h ω w w' then 1 else 0)))
        = μ (fun ω => ∑ w ∈ Finset.Ico 1 K, ∑ w' ∈ Finset.Ico 1 w,
          (freeSize K ω : ℝ) * (if Hidden h ω w w' then 1 else 0)) := by
    rw [hμ, pmean_sum hW _ fun w _ => isBdd_sum _ fun w' _ => isBdd_weight h K w w']
    exact Finset.sum_congr rfl fun w _ => (pmean_sum hW _ fun w' _ => isBdd_weight h K w w').symm
  have size : μ (fun ω => ∑ w ∈ Finset.Ico 1 K, ∑ w' ∈ Finset.Ico 1 w,
      (freeSize K ω : ℝ) * (if Hidden h ω w w' then 1 else 0)) ≤ 6 := by
    refine (pmean_mono hW (isBdd_sum _ fun w _ => isBdd_sum _ fun w' _ => isBdd_weight h K w w')
      (isBdd_free (fun a _ => 25 / 16 * (2 : ℝ) ^ a) K) (pairs_le h K)).trans ?_
    rw [pmean_const_mul]
    have := pmean_free_exp hP hW hp hK
    linarith
  rw [split]
  refine (Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun w' hw' => one w hw w' hw').trans ?_
  simp only [← Finset.mul_sum]
  rw [join, mul_comm 6]
  exact mul_le_mul_of_nonneg_left size κ0

omit [Countable G] in
private lemma isBdd_bad (h K : ℕ) : IsBdd (bad (G := G) h K) :=
  isBdd_sum _ fun w _ => isBdd_sum _ fun w' _ => isBdd_term h K w w'

/-! ## The piece -/

omit [Countable G] in
/-- A count over the vertices of depth below `n` whose depthwise means are `f`. -/
private lemma abs_le_six (hP : IsLaw P) (hW : IsLaw (markWt P s r p))
    (hp : p ∈ Set.Icc (0 : ℝ) (1 / 8)) {h h' K : ℕ} (hh : h ≤ h') {κ : ℝ}
    (hκ : ∀ x, convPow P (h + 1) x ≤ κ) (κ0 : 0 ≤ κ) (hK : 1 ≤ K)
    (Q : (ℕ → TCell G) → ℕ → Prop) [∀ T, DecidablePred (Q T)]
    (hQ : ∀ T i, Q T i → Present T i) :
    |pmean (markWt P s r p) blankMark K
          (fun ω => (((Finset.Ico 1 K).filter (Q (grow h ω K))).card : ℝ))
        - pmean (markWt P s r p) blankMark K
          (fun ω => (((Finset.Ico 1 K).filter (Q (grow h' ω K))).card : ℝ))| ≤ 6 * κ := by
  have half : ∀ h₁ h₂ : ℕ, (∀ ω : ℕ → TMark G,
      (∀ i < K, ∀ j < i, 1 ≤ j → Present (freeT ω) i → Present (freeT ω) j →
        posOf (freeT ω) j = posOf (freeT ω) i → Under (max 1 (i / 2 ^ h)) j) →
      grow h₁ ω K = grow h₂ ω K) →
      pmean (markWt P s r p) blankMark K
          (fun ω => (((Finset.Ico 1 K).filter (Q (grow h₁ ω K))).card : ℝ))
        ≤ pmean (markWt P s r p) blankMark K
            (fun ω => (((Finset.Ico 1 K).filter (Q (grow h₂ ω K))).card : ℝ)) + 6 * κ := by
    intro h₁ h₂ e
    have b := isBdd_count (Finset.Ico 1 K) fun ω : ℕ → TMark G => Q (grow h₂ ω K)
    have bb := isBdd_bad (G := G) h K
    have bsum : IsBdd fun ω : ℕ → TMark G =>
        (((Finset.Ico 1 K).filter (Q (grow h₂ ω K))).card : ℝ) + bad h K ω := by
      obtain ⟨B, hB⟩ := b
      obtain ⟨C, hC⟩ := bb
      exact ⟨B + C, fun ω => (norm_add_le _ _).trans (add_le_add (hB ω) (hC ω))⟩
    refine (pmean_mono hW (isBdd_count _ _) bsum (count_le e Q hQ)).trans ?_
    have add : pmean (markWt P s r p) blankMark K (fun ω =>
        (((Finset.Ico 1 K).filter (Q (grow h₂ ω K))).card : ℝ) + bad h K ω)
          = pmean (markWt P s r p) blankMark K
              (fun ω => (((Finset.Ico 1 K).filter (Q (grow h₂ ω K))).card : ℝ))
            + pmean (markWt P s r p) blankMark K (bad h K) := by
      simp only [pmean, mul_add]
      exact (summable_pmean hW b).tsum_add (summable_pmean hW bb)
    rw [add]
    exact add_le_add le_rfl (mean_bad hP hW hp hκ κ0 hK)
  have up := half h h' fun ω H => grow_eq hh K H
  have down := half h' h fun ω H => (grow_eq hh K H).symm
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

theorem WindowPiece_holds : WindowPiece := by
  intro G _ _ _ P δ hP h h' κ hh hκ s hs r hr p hp n
  have hIs : IsLaw P := ⟨hP.1, hP.2.1⟩
  have hp1 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.trans (by norm_num)⟩
  have hW := isLaw_markWt hIs hs hr hp1
  have κ0 : 0 ≤ κ :=
    le_trans (WalkConv.conv_nonneg P hP.1 hP.2.1.summable hP.2.1.tsum_eq.le (h + 1) 0) (hκ 0)
  have hK : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hm : ∀ m ∈ Finset.range n, 2 ^ (m + 1) ≤ 2 ^ n := fun m hm =>
    Nat.pow_le_pow_right two_pos (Finset.mem_range.1 hm)
  have all : ∀ H : ℕ, ∑ m ∈ Finset.range n, depthMean P s r p H m
      = pmean (markWt P s r p) blankMark (2 ^ n) (fun ω =>
          (((Finset.Ico 1 (2 ^ n)).filter (Present (grow H ω (2 ^ n)))).card : ℝ)) := by
    intro H
    rw [Finset.sum_congr rfl fun m h => depthMean_eq hIs hs hr hp1 (hm m h),
      ← pmean_sum hW _ fun m _ => isBdd_count _ _]
    simp only [← Nat.cast_sum, sum_depth]
  have new : ∀ H : ℕ, ∑ m ∈ Finset.range n, newDepthMean P s r p H m
      = pmean (markWt P s r p) blankMark (2 ^ n) (fun ω =>
          (((Finset.Ico 1 (2 ^ n)).filter fun i => Present (grow H ω (2 ^ n)) i
            ∧ (grow H ω (2 ^ n) i).new = true).card : ℝ)) := by
    intro H
    rw [Finset.sum_congr rfl fun m h => newDepthMean_eq hIs hs hr hp1 (hm m h),
      ← pmean_sum hW _ fun m _ => isBdd_count _ _]
    simp only [← Nat.cast_sum, sum_depth]
  refine ⟨?_, ?_, ?_⟩
  · rw [new h, new h']
    exact abs_le_six hIs hW hp hh hκ κ0 hK (fun T i => Present T i ∧ (T i).new = true)
      fun _ _ q => q.1
  · rw [all h, all h']
    exact abs_le_six hIs hW hp hh hκ κ0 hK Present fun _ _ q => q
  · rw [all h]
    refine le_trans (pmean_mono hW (isBdd_count _ _) (isBdd_free (fun a _ => (a : ℝ)) (2 ^ n))
      fun ω => ?_) (pmean_free_size hIs hW hp hK)
    refine Nat.cast_le.2 ?_
    unfold freeSize
    rw [← Finset.card_filter]
    refine Finset.card_le_card fun x hx => ?_
    rw [Finset.mem_filter] at hx ⊢
    have hx1 := Finset.mem_Ico.1 hx.1
    exact ⟨hx.1, (grow_free x hx1.1 hx1.2 hx.2).1⟩

end ArwLongrange.StageB
