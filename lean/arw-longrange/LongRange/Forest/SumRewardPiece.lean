/-
`SumRewardPiece` (lines 238-291 of the text): the rewards of all states add up to the sum over the
sets of new vertices with diameter at most `L`. A set is counted in the state of its last common
ancestor and in no other.
-/
import LongRange.StageBForest
import LongRange.Tree.Visits

namespace ArwLongrange.Forest

open ArwLongrange.TreeVisits

private lemma log2_shift (i t : ℕ) : Nat.log2 (i / 2 ^ t) = Nat.log2 i - t := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log_div_base_pow]

private lemma log2_sub {v i : ℕ} (hv : 1 ≤ v) (hi : 1 ≤ i) :
    Nat.log2 (sub v i) = Nat.log2 v + Nat.log2 i := by
  have h3 : 2 ^ Nat.log2 v ≤ v := Nat.log2_self_le (by omega)
  have h4 : v < 2 ^ (Nat.log2 v + 1) := Nat.lt_log2_self
  refine log2_of_mem ?_ ?_
  · rw [pow_add]
    exact (Nat.mul_le_mul_right _ h3).trans (mul_le_sub hv hi)
  · rw [add_right_comm, pow_add]
    exact (sub_lt_mul hv).trans_le (Nat.mul_le_mul_right _ h4)

private lemma one_le_shift {i t : ℕ} (hi : 1 ≤ i) (ht : t ≤ Nat.log2 i) : 1 ≤ i / 2 ^ t :=
  (Nat.one_le_div_iff (by positivity)).2
    ((Nat.pow_le_pow_right (by omega) ht).trans (Nat.log2_self_le (by omega)))

private lemma shift_log {i : ℕ} (hi : 1 ≤ i) : i / 2 ^ Nat.log2 i = 1 := by
  have h1 : 2 ^ Nat.log2 i ≤ i := Nat.log2_self_le (by omega)
  have h2 : i < 2 ^ (Nat.log2 i + 1) := Nat.lt_log2_self
  rw [pow_succ] at h2
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

private lemma sub_shift (v : ℕ) {i t : ℕ} (ht : t ≤ Nat.log2 i) :
    sub v i / 2 ^ t = sub v (i / 2 ^ t) := by
  unfold sub
  rw [log2_shift]
  obtain ⟨d, hd⟩ : ∃ d, Nat.log2 i = d + t := ⟨Nat.log2 i - t, by omega⟩
  rw [hd, add_tsub_cancel_right, pow_add, ← mul_assoc,
    Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ t)]

private lemma under_sub {v a i : ℕ} (hv : 1 ≤ v) (ha : 1 ≤ a) (hi : 1 ≤ i) :
    Under (sub v a) (sub v i) ↔ Under a i := by
  unfold Under
  rw [log2_sub hv ha, log2_sub hv hi, Nat.add_sub_add_left, sub_shift v (Nat.sub_le _ _)]
  exact ⟨fun e => sub_inj v (one_le_shift hi (Nat.sub_le _ _)) ha e, fun e => by rw [e]⟩

private lemma meet_spec {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    i / 2 ^ (Nat.log2 i - meet i j) = j / 2 ^ (Nat.log2 j - meet i j) := by
  refine Nat.findGreatest_spec
    (P := fun k => i / 2 ^ (Nat.log2 i - k) = j / 2 ^ (Nat.log2 j - k)) (m := 0)
    (Nat.zero_le _) ?_
  simp only [Nat.sub_zero]
  rw [shift_log hi, shift_log hj]

private lemma meet_le (i j : ℕ) : meet i j ≤ Nat.log2 i ∧ meet i j ≤ Nat.log2 j :=
  ⟨(Nat.findGreatest_le _).trans (min_le_left _ _),
    (Nat.findGreatest_le _).trans (min_le_right _ _)⟩

private lemma meet_sub {v i j : ℕ} (hv : 1 ≤ v) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    meet (sub v i) (sub v j) = Nat.log2 v + meet i j := by
  have key : ∀ k,
      (sub v i / 2 ^ (Nat.log2 (sub v i) - (Nat.log2 v + k))
          = sub v j / 2 ^ (Nat.log2 (sub v j) - (Nat.log2 v + k)) ↔
        i / 2 ^ (Nat.log2 i - k) = j / 2 ^ (Nat.log2 j - k)) := by
    intro k
    rw [log2_sub hv hi, log2_sub hv hj, Nat.add_sub_add_left, Nat.add_sub_add_left,
      sub_shift v (Nat.sub_le _ _), sub_shift v (Nat.sub_le _ _)]
    exact ⟨fun e => sub_inj v (one_le_shift hi (Nat.sub_le _ _))
      (one_le_shift hj (Nat.sub_le _ _)) e, fun e => by rw [e]⟩
  have hm := meet_le i j
  refine Nat.findGreatest_eq_iff.2 ⟨?_, fun _ => (key _).2 (meet_spec hi hj), fun k hk hle e => ?_⟩
  · rw [log2_sub hv hi, log2_sub hv hj]
    omega
  · rw [log2_sub hv hi, log2_sub hv hj] at hle
    obtain ⟨d, rfl⟩ : ∃ d, k = Nat.log2 v + d := ⟨k - Nat.log2 v, by omega⟩
    exact Nat.findGreatest_is_greatest
      (P := fun k => i / 2 ^ (Nat.log2 i - k) = j / 2 ^ (Nat.log2 j - k))
      (n := min (Nat.log2 i) (Nat.log2 j)) (k := d) (Nat.lt_of_add_lt_add_left hk) (by omega)
      ((key d).1 e)

lemma vdist_sub {v i j : ℕ} (hv : 1 ≤ v) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    vdist (sub v i) (sub v j) = vdist i j := by
  have hm := meet_le i j
  unfold vdist
  rw [log2_sub hv hi, log2_sub hv hj, meet_sub hv hi hj]
  omega

private lemma under_log {a i : ℕ} (h : Under a i) : Nat.log2 a ≤ Nat.log2 i := by
  by_contra hc
  unfold Under at h
  rw [Nat.sub_eq_zero_of_le (by omega : Nat.log2 i ≤ Nat.log2 a), pow_zero, Nat.div_one] at h
  rw [h] at hc
  exact hc le_rfl

private lemma under_up {w i t : ℕ} (h : Under w i) (ht : t ≤ Nat.log2 w) :
    Under (w / 2 ^ t) i := by
  have hl := under_log h
  unfold Under at h ⊢
  rw [log2_shift, show Nat.log2 i - (Nat.log2 w - t) = (Nat.log2 i - Nat.log2 w) + t by omega,
    pow_add, ← Nat.div_div_eq_div_mul, h]

/-- The last common ancestor of the vertices of `B` is `v`. -/
private def Top (v : ℕ) (B : Finset ℕ) : Prop :=
  (∀ i ∈ B, Under v i) ∧ ¬ ∃ a ∈ ({2 * v, 2 * v + 1} : Finset ℕ), ∀ i ∈ B, Under a i

private instance (v : ℕ) (B : Finset ℕ) : Decidable (Top v B) := by
  unfold Top
  infer_instance

private lemma present_of_under {G : Type} [AddCommGroup G] [DecidableEq G] {T : ℕ → TCell G}
    {a i : ℕ} (ha : 1 ≤ a) (h : Under a i) (hp : Present T i) : Present T a := by
  obtain ⟨k, hk, rfl⟩ := (under_iff ha).1 h
  exact ((present_sub T ha k hk).1 hp).1

private lemma exists_top {G : Type} [AddCommGroup G] [DecidableEq G] {T : ℕ → TCell G}
    {B : Finset ℕ} (hB : B.Nonempty) (hp : ∀ i ∈ B, Present T i) :
    ∃ v, Present T v ∧ Top v B ∧ ∀ w, 1 ≤ w → Top w B → w = v := by
  obtain ⟨i₀, hi₀⟩ := hB
  have hi1 : 1 ≤ i₀ := (hp i₀ hi₀).1
  set A := (Finset.range (i₀ + 1)).filter fun a => 1 ≤ a ∧ ∀ i ∈ B, Under a i with hA
  have le_of : ∀ a, Under a i₀ → a ≤ i₀ := fun a h => by
    unfold Under at h
    exact h ▸ Nat.div_le_self _ _
  have memA : ∀ a, a ∈ A ↔ 1 ≤ a ∧ ∀ i ∈ B, Under a i := fun a => by
    rw [hA, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (le_of a (h.2 i₀ hi₀)), h⟩⟩
  have one : 1 ∈ A := (memA 1).2 ⟨le_rfl, fun i hi => by
    have h0 : Nat.log2 1 = 0 := by decide
    unfold Under
    rw [h0, Nat.sub_zero, shift_log (hp i hi).1]⟩
  have hne : A.Nonempty := ⟨1, one⟩
  set v := A.max' hne with hv
  have hvA := (memA v).1 (A.max'_mem hne)
  have top : Top v B := by
    refine ⟨hvA.2, ?_⟩
    rintro ⟨a, ha, h⟩
    have : v < a := by
      have := hvA.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    exact absurd (A.le_max' a ((memA a).2 ⟨by omega, h⟩)) (by omega)
  refine ⟨v, present_of_under hvA.1 (hvA.2 i₀ hi₀) (hp i₀ hi₀), top, fun w hw htw => ?_⟩
  have hwA : w ∈ A := (memA w).2 ⟨hw, htw.1⟩
  have hwv : w ≤ v := A.le_max' w hwA
  have lw := under_log (htw.1 i₀ hi₀)
  have lv := under_log (top.1 i₀ hi₀)
  have ew : i₀ / 2 ^ (Nat.log2 i₀ - Nat.log2 w) = w := htw.1 i₀ hi₀
  have ev : i₀ / 2 ^ (Nat.log2 i₀ - Nat.log2 v) = v := top.1 i₀ hi₀
  have hlog : Nat.log2 w ≤ Nat.log2 v := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right hwv
  rcases hlog.lt_or_eq with hlt | heq
  swap
  · rw [← ew, ← ev, heq]
  exfalso
  refine htw.2 ⟨v / 2 ^ (Nat.log2 v - Nat.log2 w - 1), ?_, fun i hi =>
    under_up (top.1 i hi) (by omega)⟩
  have half : v / 2 ^ (Nat.log2 v - Nat.log2 w - 1) / 2 = w := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ,
      show Nat.log2 v - Nat.log2 w - 1 + 1 = Nat.log2 v - Nat.log2 w by omega]
    conv_lhs => arg 1; rw [← ev]
    rw [Nat.div_div_eq_div_mul, ← pow_add,
      show Nat.log2 i₀ - Nat.log2 v + (Nat.log2 v - Nat.log2 w) = Nat.log2 i₀ - Nat.log2 w by
        omega, ew]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem SumRewardPiece_holds : SumRewardPiece := by
  intro G _ _ _ H L n T c hc hLH hn hinj
  set S := (Finset.range n).filter (Present T) with hS
  set N := newV n T with hN
  have memN : ∀ i, i ∈ N ↔ Present T i ∧ (T i).new = true := fun i => by
    rw [hN, newV, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨hn i h.1, h⟩⟩
  have state : ∀ v ∈ S, reward c L (stateAt H T v) = ∑ B ∈ N.powerset,
      if (2 ≤ B.card ∧ ∀ i ∈ B, ∀ j ∈ B, vdist i j ≤ L) ∧ Top v B
      then c (B.image (posOf T)) else 0 := by
    intro v hv
    rw [hS, Finset.mem_filter] at hv
    have hpv := hv.2
    have hv1 : 1 ≤ v := hpv.1
    set t : TState G H := stateAt H T v with ht
    have tree_eq : ∀ i < 2 ^ H, t.tree i = subtree v T i := fun i hi => by
      rw [TState.tree, dite_eq_left hi]
      rfl
    have new_eq : ∀ i, 1 ≤ i → (subtree v T i).new = (T (sub v i)).new := fun i hi => by
      unfold subtree
      rw [ite_eq_right (by omega)]
      split_ifs with h1
      · subst h1
        rw [sub_one hv1]
      · rfl
    have present_eq : ∀ i < 2 ^ H, (Present t.tree i ↔ Present (subtree v T) i) := fun i hi =>
      present_congr fun u hu => tree_eq u (by omega)
    have pos_eq : ∀ i, 1 ≤ i → i < 2 ^ H → posOf T (sub v i) = posOf t.tree i + posOf T v := by
      intro i hi hiH
      have e : posOf t.tree i = posOf (subtree v T) i := by
        unfold posOf
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [tree_eq _ (lt_of_le_of_lt (Nat.div_le_self _ _) hiH)]
      rw [posOf_sub T hv1 i hi, e, add_comm]
    set R := newV (2 ^ H) t.tree with hR
    have memR : ∀ i, i ∈ R ↔ 1 ≤ i ∧ i < 2 ^ H ∧ sub v i ∈ N := fun i => by
      rw [hR, newV, Finset.mem_filter, Finset.mem_range, memN]
      constructor
      · rintro ⟨hiH, hp, hnew⟩
        have hi : 1 ≤ i := hp.1
        refine ⟨hi, hiH, (present_sub T hv1 i hi).2 ⟨hpv, (present_eq i hiH).1 hp⟩, ?_⟩
        rwa [tree_eq i hiH, new_eq i hi] at hnew
      · rintro ⟨hi, hiH, hp, hnew⟩
        refine ⟨hiH, (present_eq i hiH).2 ((present_sub T hv1 i hi).1 hp).2, ?_⟩
        rwa [tree_eq i hiH, new_eq i hi]
    have img : R.image (sub v) ⊆ N := fun k hk => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
      exact ((memR i).1 hi).2.2
    have s2 : sub v 2 = 2 * v := by
      have := sub_child (v := v) (i := 1) (c := 0) le_rfl (by omega)
      rwa [sub_one hv1] at this
    have s3 : sub v 3 = 2 * v + 1 := by
      have := sub_child (v := v) (i := 1) (c := 1) le_rfl (by omega)
      rwa [sub_one hv1] at this
    have term : ∀ B ∈ R.powerset,
        (if 2 ≤ B.card ∧ (∀ i ∈ B, ∀ j ∈ B, vdist i j ≤ L) ∧
            ¬ (∃ a ∈ ({2, 3} : Finset ℕ), ∀ i ∈ B, Under a i) ∧
            (∀ i ∈ B, ∀ j ∈ B, posOf t.tree i = posOf t.tree j → i = j)
          then c (B.image (posOf t.tree)) else 0)
        = if (2 ≤ (B.image (sub v)).card ∧
              ∀ i ∈ B.image (sub v), ∀ j ∈ B.image (sub v), vdist i j ≤ L) ∧
              Top v (B.image (sub v))
          then c ((B.image (sub v)).image (posOf T)) else 0 := by
      intro B hB
      rw [Finset.mem_powerset] at hB
      have mB : ∀ i ∈ B, 1 ≤ i ∧ i < 2 ^ H ∧ sub v i ∈ N := fun i hi => (memR i).1 (hB hi)
      have card : (B.image (sub v)).card = B.card :=
        Finset.card_image_of_injOn fun a ha b hb e => sub_inj v (mB a ha).1 (mB b hb).1 e
      have diam : (∀ i ∈ B.image (sub v), ∀ j ∈ B.image (sub v), vdist i j ≤ L)
          ↔ ∀ i ∈ B, ∀ j ∈ B, vdist i j ≤ L := by
        simp only [Finset.forall_mem_image]
        exact forall₂_congr fun i hi => forall₂_congr fun j hj => by
          rw [vdist_sub hv1 (mB i hi).1 (mB j hj).1]
      have root : (∃ a ∈ ({2 * v, 2 * v + 1} : Finset ℕ), ∀ i ∈ B.image (sub v), Under a i)
          ↔ ∃ a ∈ ({2, 3} : Finset ℕ), ∀ i ∈ B, Under a i := by
        have e : ∀ a, 1 ≤ a → ((∀ i ∈ B.image (sub v), Under (sub v a) i)
            ↔ ∀ i ∈ B, Under a i) := fun a ha => by
          rw [Finset.forall_mem_image]
          exact forall₂_congr fun i hi => under_sub hv1 ha (mB i hi).1
        simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
        rw [← s3, ← s2, e 2 (by omega), e 3 (by omega)]
      have top : Top v (B.image (sub v)) ↔ ¬ ∃ a ∈ ({2, 3} : Finset ℕ), ∀ i ∈ B, Under a i := by
        unfold Top
        rw [root, and_iff_right]
        intro k hk
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
        exact (under_iff hv1).2 ⟨i, (mB i hi).1, rfl⟩
      have sites : ∀ i ∈ B, ∀ j ∈ B, posOf t.tree i = posOf t.tree j → i = j := by
        intro i hi j hj e
        refine sub_inj v (mB i hi).1 (mB j hj).1 (hinj (mB i hi).2.2 (mB j hj).2.2 ?_)
        rw [pos_eq i (mB i hi).1 (mB i hi).2.1, pos_eq j (mB j hj).1 (mB j hj).2.1, e]
      have val : c ((B.image (sub v)).image (posOf T)) = c (B.image (posOf t.tree)) := by
        rw [← hc (B.image (posOf t.tree)) (posOf T v), Finset.image_image, Finset.image_image]
        congr 1
        exact Finset.image_congr fun i hi => pos_eq i (mB i hi).1 (mB i hi).2.1
      rw [val]
      refine if_congr ?_ rfl rfl
      rw [card, diam, top, and_assoc]
      exact and_congr_right fun _ => and_congr_right fun _ => and_iff_left sites
    have back : ∀ B ⊆ R, R.filter (fun x => sub v x ∈ B.image (sub v)) = B := fun B hB => by
      ext x
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hx, y, hy, e⟩
        rwa [← sub_inj v ((memR y).1 (hB hy)).1 ((memR x).1 hx).1 e]
      · exact fun hx => ⟨hB hx, x, hx, rfl⟩
    have inj : Set.InjOn (fun B : Finset ℕ => B.image (sub v)) R.powerset := by
      intro B₁ h₁ B₂ h₂ e
      rw [Finset.mem_coe, Finset.mem_powerset] at h₁ h₂
      simp only at e
      rw [← back B₁ h₁, ← back B₂ h₂, e]
    unfold reward
    rw [← hR, Finset.sum_congr rfl term]
    refine (Finset.sum_image (f := fun B => if (2 ≤ B.card ∧ ∀ i ∈ B, ∀ j ∈ B, vdist i j ≤ L) ∧
      Top v B then c (B.image (posOf T)) else 0) inj).symm.trans ?_
    rw [← Finset.powerset_image]
    refine Finset.sum_subset (Finset.powerset_mono.2 img) fun B hB hB' => ite_eq_right fun h => hB' ?_
    rw [Finset.mem_powerset] at hB ⊢
    obtain ⟨⟨-, hdiam⟩, htop⟩ := h
    intro k hk
    obtain ⟨i, hi, rfl⟩ := (under_iff hv1).1 (htop.1 k hk)
    refine Finset.mem_image.2 ⟨i, (memR i).2 ⟨hi, ?_, hB hk⟩, rfl⟩
    rcases hi.eq_or_lt with rfl | hi2
    · exact Nat.one_lt_two_pow (by omega)
    have h1 : 1 ≤ Nat.log2 i := by
      rw [Nat.log2_eq_log_two]
      exact Nat.log_pos (by omega) hi2
    set a := i / 2 ^ (Nat.log2 i - 1) with ha
    have la : Nat.log2 a = 1 := by
      rw [ha, log2_shift]
      omega
    have ha1 : 1 ≤ a := one_le_shift hi (Nat.sub_le _ _)
    have ha23 : a = 2 ∨ a = 3 := by
      have h2 : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le (by omega)
      have h3 : a < 2 ^ (Nat.log2 a + 1) := Nat.lt_log2_self
      rw [la] at h2 h3
      omega
    have hua : Under a i := by
      unfold Under
      rw [la]
    have hmem : sub v a ∈ ({2 * v, 2 * v + 1} : Finset ℕ) := by
      rcases ha23 with h | h <;> rw [h]
      · rw [s2]
        exact Finset.mem_insert_self _ _
      · rw [s3]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have : ¬ ∀ j ∈ B, Under (sub v a) j := fun h => htop.2 ⟨_, hmem, h⟩
    push Not at this
    obtain ⟨k', hk', hnu⟩ := this
    obtain ⟨j, hj, rfl⟩ := (under_iff hv1).1 (htop.1 k' hk')
    rw [under_sub hv1 ha1 hj] at hnu
    have hm : meet i j = 0 := by
      by_contra hm
      have hle := meet_le i j
      have e := meet_spec hi hj
      apply hnu
      have hui : Under (i / 2 ^ (Nat.log2 i - meet i j)) j := by
        unfold Under
        rw [log2_shift, show Nat.log2 i - (Nat.log2 i - meet i j) = meet i j by omega, ← e]
      have := under_up (t := meet i j - 1) hui (by rw [log2_shift]; omega)
      rwa [Nat.div_div_eq_div_mul, ← pow_add,
        show Nat.log2 i - meet i j + (meet i j - 1) = Nat.log2 i - 1 by omega, ← ha] at this
    have hd := hdiam _ hk _ hk'
    rw [vdist_sub hv1 hi hj, vdist, hm] at hd
    exact (Nat.log2_lt (by omega)).1 (by omega)
  rw [Finset.sum_congr rfl state, Finset.sum_comm]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [Finset.mem_powerset] at hB
  by_cases h : 2 ≤ B.card ∧ ∀ i ∈ B, ∀ j ∈ B, vdist i j ≤ L
  swap
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun v _ => ite_eq_right fun h' => h h'.1
  rw [ite_eq_left h]
  obtain ⟨v, hpv, htop, huniq⟩ := exists_top (T := T) (B := B)
    (Finset.card_pos.1 (by omega)) fun i hi => ((memN i).1 (hB hi)).1
  have hvS : v ∈ S := by
    rw [hS, Finset.mem_filter, Finset.mem_range]
    exact ⟨hn v hpv, hpv⟩
  rw [Finset.sum_eq_single v, ite_eq_left ⟨h, htop⟩]
  · intro w hw hne
    rw [hS, Finset.mem_filter] at hw
    exact ite_eq_right fun h' => hne (huniq w hw.2.1 h'.2)
  · exact fun h' => absurd hvS h'

end ArwLongrange.Forest
