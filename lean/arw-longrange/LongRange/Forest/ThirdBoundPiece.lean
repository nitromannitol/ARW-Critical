/-
The third bound of (eq:far), for one tree. A deferred jump either lands far, in the tree distance,
from the site which it leaves, and is charged to that pair of sites, or it is a coincidence of the
kind of `CoinPiece`.
-/
import LongRange.Forest.VDist

namespace ArwLongrange.Forest

namespace Third

open ArwLongrange

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- The share of one new vertex `v` in `B(P)`: the sites of `E`, and the sites of the tree at tree
distance more than `L`. -/
noncomputable def share (P : G → ℝ) (E : Finset G) (L N : ℕ) (T : ℕ → TCell G) (v : ℕ) : ℝ :=
  ∑ e ∈ E, P (e - posOf T v)
    + ∑ u ∈ (newV N T).filter (fun u => L < vdist u v), P (posOf T u - posOf T v)

/-- The bound for one try of the parent `i`: the share of the first vertex at its site. -/
noncomputable def bound (P : G → ℝ) (E : Finset G) (L N : ℕ) (i : ℕ) (T : ℕ → TCell G) : ℝ :=
  ∑ v ∈ (newV N T).filter (fun v => posOf T v = posOf T i), share P E L N T v

/-- A blocked jump which is not a coincidence. -/
noncomputable def farJump (E : Finset G) (H D m : ℕ) (T : ℕ → TCell G) (x : G) : ℝ :=
  open Classical in
  if Blocked H E T m (posOf T (m / 2) + x) ∧ coinPay H D m T x = 0 then 1 else 0

lemma share_nonneg {P : G → ℝ} (hP : ∀ x, 0 ≤ P x) (E : Finset G) (L N : ℕ) (T : ℕ → TCell G)
    (v : ℕ) : 0 ≤ share P E L N T v :=
  have _ := ‹DecidableEq G›
  have _ := ‹Fintype G›
  add_nonneg (Finset.sum_nonneg fun _ _ => hP _) (Finset.sum_nonneg fun _ _ => hP _)

lemma mem_newV {n i : ℕ} {T : ℕ → TCell G} :
    i ∈ newV n T ↔ i < n ∧ Present T i ∧ (T i).new = true := by
  have _ := ‹AddCommGroup G›
  have _ := ‹DecidableEq G›
  have _ := ‹Fintype G›
  rw [newV, Finset.mem_filter, Finset.mem_range]

lemma pos_same {m j : ℕ} {T T' : ℕ → TCell G} (h : SameBelow m T T') (hj : j < m) :
    posOf T' j = posOf T j :=
  have _ := ‹DecidableEq G›
  have _ := ‹Fintype G›
  Finset.sum_congr rfl fun _k _ =>
    (h _ (lt_of_le_of_lt (Nat.div_le_self _ _) hj)).2.1.symm

/-- A new vertex of a state which is kept before `m` is older than `m`, and stays. -/
lemma new_same {H m N : ℕ} {E : Finset G} {T T' : ℕ → TCell G} (hg : Good H E m T)
    (h : SameBelow m T T') {v : ℕ} (hv : v ∈ newV N T) : v < m ∧ v ∈ newV N T' := by
  obtain ⟨hvN, hp, hn⟩ := mem_newV.1 hv
  have hvm : v < m := by
    by_contra hc
    rw [hg.1 v (not_lt.1 hc)] at hn
    exact Bool.false_ne_true hn
  refine ⟨hvm, mem_newV.2 ⟨hvN, (h v hvm).1.1 hp, ?_⟩⟩
  rw [← (h v hvm).2.2.2]
  exact hn

lemma bound_mono {P : G → ℝ} (hP : ∀ x, 0 ≤ P x) {H L N m i : ℕ} {E : Finset G}
    {T T' : ℕ → TCell G} (him : i < m) (hg : Good H E m T) (h : SameBelow m T T') :
    bound P E L N i T ≤ bound P E L N i T' := by
  have hshare : ∀ v ∈ newV N T, share P E L N T v ≤ share P E L N T' v := by
    intro v hv
    have hvm := (new_same hg h hv).1
    unfold share
    rw [pos_same h hvm]
    refine add_le_add le_rfl ?_
    have hsub : (newV N T).filter (fun u => L < vdist u v)
        ⊆ (newV N T').filter (fun u => L < vdist u v) := by
      intro u hu
      obtain ⟨hu, hd⟩ := Finset.mem_filter.1 hu
      exact Finset.mem_filter.2 ⟨(new_same hg h hu).2, hd⟩
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun u hu => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hP _)
    rw [pos_same h (new_same hg h (Finset.mem_filter.1 hu).1).1]
  have hsub : (newV N T).filter (fun v => posOf T v = posOf T i)
      ⊆ (newV N T').filter (fun v => posOf T' v = posOf T' i) := by
    intro v hv
    obtain ⟨hv, he⟩ := Finset.mem_filter.1 hv
    obtain ⟨hvm, hv'⟩ := new_same hg h hv
    refine Finset.mem_filter.2 ⟨hv', ?_⟩
    rw [pos_same h hvm, pos_same h him]
    exact he
  refine (Finset.sum_le_sum fun v hv => hshare v (Finset.mem_filter.1 hv).1).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => share_nonneg hP _ _ _ _ _

/-- In a state of the forest there is a first vertex at each used site, and it is new. -/
lemma exists_new {H m N i : ℕ} {E : Finset G} {T : ℕ → TCell G} (hg : Good H E m T) (him : i < m)
    (hiN : i < N) (hi : Present T i) : ∃ v ∈ newV N T, v ≤ i ∧ posOf T v = posOf T i := by
  have hex : ∃ j, Present T j ∧ posOf T j = posOf T i := ⟨i, hi, rfl⟩
  obtain ⟨hp, hx⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ i := Nat.find_min' hex ⟨hi, rfl⟩
  refine ⟨Nat.find hex, mem_newV.2 ⟨by omega, hp, ?_⟩, hle, hx⟩
  refine (hg.2.2.1 _ (by omega) hp).2 fun j hj hpj e => ?_
  exact Nat.find_min hex hj ⟨hpj, e.trans hx⟩

/-- One try of the parent: a far jump goes to a site of `E`, or to a site of the tree at tree
distance more than `L` from the first vertex of the parent's site. -/
lemma one_try (facts : GoodFactsPiece) {P : G → ℝ} (hP : ∀ x, 0 ≤ P x) {H L N m : ℕ}
    {E : Finset G} {T : ℕ → TCell G} (hH : 1 ≤ H) (hE : (0 : G) ∉ E) (hm : 2 ≤ m)
    (hN : N = numBound H (Fintype.card G))
    (hg : Good H E m T) (hpm : Present T m) :
    ∑ x, P x * farJump E H (4 * H + L + 1) m T x ≤ bound P E L N (m / 2) T := by
  have hsplit : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
  have hpar : Present T (m / 2) := by
    refine ⟨by omega, fun k hk => ?_⟩
    have hl : Nat.log2 m = Nat.log2 (m / 2) + 1 := by
      rw [Nat.log2_def, ite_eq_left hm]
    have h := hpm.2 (k + 1) (by omega)
    have e : ∀ n, m / 2 ^ (n + 1) = m / 2 / 2 ^ n := fun n => by
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
    rwa [e, e] at h
  have hmpar : vdist m (m / 2) = 1 := by
    rw [vdist_comm]
    have h := vdist_child (i := m / 2) (c := m % 2) (by omega) (Nat.mod_lt _ two_pos)
    rwa [← hsplit] at h
  have hmN : m < N := by
    have h1 := (facts G H E m T hH hE hg).2.2.1 (m / 2) (by omega) hpar
    have hl : Nat.log2 m = Nat.log2 (m / 2) + 1 := by
      rw [Nat.log2_def, ite_eq_left hm]
    rw [hN, numBound, ← Nat.log2_lt (by omega)]
    omega
  obtain ⟨v, hv, hvi, hvx⟩ := exists_new (N := N) hg (by omega) (by omega) hpar
  obtain ⟨-, hvp, hvn⟩ := mem_newV.1 hv
  set y := posOf T (m / 2) with hy
  set far := (newV N T).filter (fun u => L < vdist u v) with hfar
  have hcase : ∀ x, farJump E H (4 * H + L + 1) m T x
      ≤ (∑ e ∈ E, if e - y = x then (1 : ℝ) else 0)
        + ∑ u ∈ far, if posOf T u - y = x then (1 : ℝ) else 0 := by
    intro x
    have h0 : (0 : ℝ) ≤ ∑ e ∈ E, if e - y = x then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have h0' : (0 : ℝ) ≤ ∑ u ∈ far, if posOf T u - y = x then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    unfold farJump
    split_ifs with h
    swap
    · exact add_nonneg h0 h0'
    obtain ⟨hb, hc⟩ := h
    rw [← hy] at hb
    rcases hb with hzE | ⟨j, hjm, hpj, hjx, hnu⟩
    · have h1 : (1 : ℝ) ≤ ∑ e ∈ E, if e - y = x then (1 : ℝ) else 0 := by
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) hzE)
        rw [ite_eq_left (add_sub_cancel_left y x)]
      linarith
    obtain ⟨u, hu, huj, hux⟩ := exists_new (N := N) hg hjm (by omega) hpj
    obtain ⟨-, hup, hun⟩ := mem_newV.1 hu
    have hfaru : L < vdist u v := by
      by_contra hnear
      have h1 : H < vdist m j := lt_vdist_of_not_under (by omega) hpj.1 hnu
      have h2 : vdist v (m / 2) ≤ 2 * H :=
        (facts G H E m T hH hE hg).1 v (m / 2) (by omega) (by omega) hvp hpar hvn hvx.symm
      have h3 : vdist u j ≤ 2 * H :=
        (facts G H E m T hH hE hg).1 u j (by omega) hjm hup hpj hun hux.symm
      have h4 := vdist_triangle m (m / 2) j
      have h5 := vdist_triangle (m / 2) v j
      have h6 := vdist_triangle v u j
      rw [vdist_comm (m / 2) v] at h5
      rw [vdist_comm v u] at h6
      have h7 : vdist m j ≤ 4 * H + L + 1 := by omega
      have h8 : coinPay H (4 * H + L + 1) m T x = 1 := by
        unfold coinPay
        rw [ite_eq_left ⟨j, hjm, hpj, hjx, h1, h7⟩]
      rw [h8] at hc
      exact one_ne_zero hc
    have h1 : (1 : ℝ) ≤ ∑ u ∈ far, if posOf T u - y = x then (1 : ℝ) else 0 := by
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num)
        (Finset.mem_filter.2 ⟨hu, hfaru⟩ : u ∈ far))
      rw [ite_eq_left (by rw [hux, hjx, add_sub_cancel_left])]
    linarith
  have hsum : ∀ {α : Type} (S : Finset α) (f : α → G),
      ∑ x, P x * (∑ a ∈ S, if f a = x then (1 : ℝ) else 0) = ∑ a ∈ S, P (f a) := by
    intro α S f
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h1 : ∑ x, P x * farJump E H (4 * H + L + 1) m T x ≤ share P E L N T v := by
    refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hcase x) (hP x)).trans ?_
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hsum E (fun e => e - y), hsum far (fun u => posOf T u - y)]
    unfold share
    rw [hvx]
  refine h1.trans ?_
  exact Finset.single_le_sum (f := fun v => share P E L N T v)
    (fun w _ => share_nonneg hP _ _ _ _ _) (Finset.mem_filter.2 ⟨hv, hvx⟩)

/-- At the end the bounds of all vertices add up to at most `2 ^ (2 H + 1)` shares for each new
site. -/
lemma sum_bound (facts : GoodFactsPiece) {P : G → ℝ} (hP : ∀ x, 0 ≤ P x) {H L N : ℕ}
    {E : Finset G} {T : ℕ → TCell G} (hH : 1 ≤ H) (hE : (0 : G) ∉ E) (hg : Good H E N T) :
    ∑ i ∈ (Finset.range N).filter (Present T), bound P E L N i T
      ≤ 2 ^ (2 * H + 1) * ∑ v ∈ newV N T, share P E L N T v := by
  unfold bound
  simp only [Finset.sum_filter (fun v => posOf T v = posOf T _)]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (share_nonneg hP _ _ _ _ _)
  have h := (facts G H E N T hH hE hg).2.1 (posOf T v)
  rw [Finset.filter_filter]
  have e : (Finset.range N).filter (fun i => Present T i ∧ posOf T v = posOf T i)
      = (Finset.range N).filter (fun i => Present T i ∧ posOf T i = posOf T v) :=
    Finset.filter_congr fun i _ => by rw [eq_comm (a := posOf T v)]
  rw [e]
  exact_mod_cast h

end Third

/-! ## The piece -/

open Third in
theorem ThirdBoundPiece_holds : ThirdBoundPiece := by
  intro facts basic tries coin H L Cw hH hL
  obtain ⟨C, hC, hcoin⟩ := coin facts basic H (4 * H + L + 1) Cw hH
  refine ⟨max C (2 ^ (2 * H + 2)), le_max_of_le_left hC, ?_⟩
  intro G _ _ _ P ε s r p E hOK hpr hE
  have hOK' := hOK
  obtain ⟨hP, hP0, hsym, hP1, h2ε, hε1, -⟩ := hOK'
  have hε : 0 ≤ ε := by
    have := h2ε 0
    rw [hP0] at this
    linarith
  have hOK0 : StepOK P ε Cw 0 :=
    ⟨hP, hP0, hsym, hP1, h2ε, hε1, fun l h1 h0 => absurd h0 (by omega)⟩
  obtain ⟨hlin, hmono⟩ := basic G P ε Cw s r p hOK0 hpr H E hH hE
  set N := numBound H (Fintype.card G) with hN
  set zero : ℕ → (ℕ → TCell G) → G → ℝ := fun _ _ _ => 0 with hzero
  set far : ℕ → (ℕ → TCell G) → G → ℝ := fun m T x => farJump E H (4 * H + L + 1) m T x with hfar
  set shares : (ℕ → TCell G) → ℝ := fun T =>
    ∑ z ∈ newV N T, (2 * ∑ x ∈ E, P (x - posOf T z)
      + ∑ x ∈ (newV N T).filter (fun x => L < vdist x z), P (posOf T x - posOf T z)) with hshares
  have hfs : farSum P s r p H E P L = treeMean P s r p H E zero shares := rfl
  have hZ : treeMean P s r p H E zero (fun _ => 0) = 0 := by
    have h := hlin zero zero (fun _ => 0) (fun _ => 0) 1
    simp only [hzero, mul_zero, add_zero] at h
    simp only [hzero]
    linarith
  have hscale : ∀ (u : ℝ) (g : (ℕ → TCell G) → ℝ),
      treeMean P s r p H E zero (fun T => u * g T) = u * treeMean P s r p H E zero g := by
    intro u g
    have h := hlin zero zero (fun _ => 0) g u
    simp only [hzero, mul_zero, add_zero, zero_add] at h hZ ⊢
    rw [h, hZ, zero_add]
  have hshare0 : ∀ T : ℕ → TCell G, 0 ≤ shares T := fun T =>
    Finset.sum_nonneg fun z _ => add_nonneg
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => hP _))
      (Finset.sum_nonneg fun _ _ => hP _)
  have hfs0 : 0 ≤ farSum P s r p H E P L := by
    rw [hfs, ← hZ]
    exact hmono zero zero _ _ (fun _ _ _ _ _ _ _ => le_rfl) (fun T _ => hshare0 T)
  have hsize0 : 0 ≤ sizeT P s r p H E := by
    have h : treeMean P s r p H E zero (fun _ => 0) ≤ sizeT P s r p H E :=
      hmono zero zero _ _ (fun _ _ _ _ _ _ _ => le_rfl) (fun T _ => Nat.cast_nonneg _)
    rwa [hZ] at h
  have hsplit : deferK P s r p H E
      ≤ treeMean P s r p H E (fun m T x => far m T x + coinPay H (4 * H + L + 1) m T x)
          (fun _ => 0) := by
    refine hmono _ _ _ _ (fun m T x _ _ _ hb => ?_) (fun _ _ => le_rfl)
    show (1 : ℝ) ≤ farJump E H (4 * H + L + 1) m T x + coinPay H (4 * H + L + 1) m T x
    have h01 : coinPay H (4 * H + L + 1) m T x = 0 ∨ coinPay H (4 * H + L + 1) m T x = 1 := by
      unfold coinPay
      split_ifs
      exacts [Or.inr rfl, Or.inl rfl]
    rcases h01 with h | h
    · unfold farJump
      rw [ite_eq_left ⟨hb, h⟩, h, add_zero]
    · have h2 : 0 ≤ farJump E H (4 * H + L + 1) m T x := by
        unfold farJump
        split_ifs <;> norm_num
      rw [h]
      linarith
  have hadd : treeMean P s r p H E (fun m T x => far m T x + coinPay H (4 * H + L + 1) m T x)
        (fun _ => 0)
      = treeMean P s r p H E far (fun _ => 0)
        + treeMean P s r p H E (coinPay H (4 * H + L + 1)) (fun _ => 0) := by
    have h := hlin far (coinPay H (4 * H + L + 1)) (fun _ => 0) (fun _ => 0) 1
    simpa only [one_mul, mul_zero, add_zero] using h
  have hfarle : treeMean P s r p H E far (fun _ => 0)
      ≤ 2 ^ (2 * H + 2) * farSum P s r p H E P L := by
    have h1 := tries G P ε Cw s r p H E hOK0 hpr hH hE far (fun i T => bound P E L N i T)
      (fun m T x => by
        simp only [hfar]
        unfold farJump
        split_ifs <;> norm_num)
      (fun i T => Finset.sum_nonneg fun _ _ => share_nonneg hP _ _ _ _ _)
      (fun i m T T' him hg h => bound_mono hP him hg h)
      (fun m T hm hg hpm => by
        refine le_trans (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hP x))
          (one_try facts (L := L) (N := N) hP hH hE hm hN hg hpm)
        simp only [hfar]
        split_ifs
        · exact le_rfl
        · unfold farJump
          split_ifs <;> norm_num)
    have h2 : treeMean P s r p H E zero (fun T => 2 * ∑ i ∈ (Finset.range N).filter (Present T),
          bound P E L N i T)
        ≤ treeMean P s r p H E zero (fun T => 2 ^ (2 * H + 2) * shares T) := by
      refine hmono zero zero _ _ (fun _ _ _ _ _ _ _ => le_rfl) (fun T hg => ?_)
      have h3 := sum_bound facts (L := L) hP hH hE hg
      have h4 : ∑ v ∈ newV N T, share P E L N T v ≤ shares T := by
        refine Finset.sum_le_sum fun v _ => ?_
        unfold share
        have : 0 ≤ ∑ e ∈ E, P (e - posOf T v) := Finset.sum_nonneg fun _ _ => hP _
        linarith
      have h5 : (2 : ℝ) ^ (2 * H + 2) = 2 * 2 ^ (2 * H + 1) := by
        rw [← pow_succ']
      rw [h5, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))) zero_le_two
    rw [hscale _ shares, ← hfs] at h2
    exact h1.trans h2
  have hc := hcoin G P ε s r p E hOK hpr hE
  have h1 : treeMean P s r p H E far (fun _ => 0)
      ≤ max C (2 ^ (2 * H + 2)) * farSum P s r p H E P L :=
    hfarle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hfs0)
  have h2 : treeMean P s r p H E (coinPay H (4 * H + L + 1)) (fun _ => 0)
      ≤ max C (2 ^ (2 * H + 2)) * (ε ^ (H + 1) * sizeT P s r p H E) := by
    refine hc.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (pow_nonneg hε _) hsize0)
  rw [mul_add]
  exact hsplit.trans (hadd.le.trans (add_le_add h1 h2))

end ArwLongrange.Forest
