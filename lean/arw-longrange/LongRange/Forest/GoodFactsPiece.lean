/-
The states of the forest are finite trees: the vertices at one site are close to the first of them,
the depth is bounded by the number of new vertices above, and no number reaches `numBound`.
-/
import LongRange.Forest.VDist
import LongRange.Tree.RealOps

namespace ArwLongrange.Forest

open ArwLongrange

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma log2_mono {i j : ℕ} (h : i ≤ j) : Nat.log2 i ≤ Nat.log2 j := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

/-- The vertex which the lookback uses, as an ancestor. -/
lemma max_one_div_eq_anc {H i : ℕ} (hi : 1 ≤ i) :
    max 1 (i / 2 ^ H) = anc i (Nat.log2 i - H) := by
  rcases Nat.lt_or_ge (Nat.log2 i) H with h | h
  · have hlt : i < 2 ^ H := (Nat.log2_lt (by omega)).1 h
    rw [Nat.div_eq_of_lt hlt, Nat.sub_eq_zero_of_le h.le, anc_zero hi]
    rfl
  · have hle : 2 ^ H ≤ i := (Nat.le_log2 (by omega)).1 h
    rw [max_eq_right ((Nat.one_le_div_iff (Nat.two_pow_pos H)).2 hle), anc,
      show Nat.log2 i - (Nat.log2 i - H) = H by omega]

/-- If `f` is below the ancestor of `j` which is `H` generations up, then `j` is below the ancestor
of `f` which is `H` generations up, at most `2 H` further down. -/
lemma under_up {H f j : ℕ} (hj : 1 ≤ j) (hd : Nat.log2 f ≤ Nat.log2 j)
    (h : Under (max 1 (j / 2 ^ H)) f) :
    Under (anc f (Nat.log2 f - H)) j ∧ Nat.log2 j ≤ Nat.log2 f + H := by
  rw [max_one_div_eq_anc hj] at h
  set k := Nat.log2 j - H with hk
  have h' : anc f (Nat.log2 (anc j k)) = anc j k := h
  rw [log2_anc (by omega)] at h'
  have hkf : k ≤ Nat.log2 f := by
    have e := congrArg Nat.log2 h'
    rw [log2_anc (show k ≤ Nat.log2 j by omega)] at e
    by_contra hc
    rw [anc_of_le (by omega)] at e
    omega
  refine ⟨?_, by omega⟩
  show anc j (Nat.log2 (anc f (Nat.log2 f - H))) = anc f (Nat.log2 f - H)
  rw [log2_anc (by omega), anc_anc (show Nat.log2 f - H ≤ k by omega) (by omega),
    anc_anc (show Nat.log2 f - H ≤ k by omega) hkf, h']

omit [Fintype G] in
/-- The first vertex at the site of `i`: it is new, and `i` is at most `H` generations deeper. -/
lemma exists_first {H m i : ℕ} {E : Finset G} {T : ℕ → TCell G} (hG : Good H E m T) (hi : i < m)
    (hp : Present T i) :
    ∃ f ≤ i, Present T f ∧ posOf T f = posOf T i ∧ (T f).new = true ∧
      (∀ j, Present T j → posOf T j = posOf T i → f ≤ j) ∧ Nat.log2 i ≤ Nat.log2 f + H := by
  classical
  have hex : ∃ f, Present T f ∧ posOf T f = posOf T i := ⟨i, hp, rfl⟩
  obtain ⟨hfp, hfx⟩ := Nat.find_spec hex
  set f := Nat.find hex
  have hmin : ∀ j, Present T j → posOf T j = posOf T i → f ≤ j :=
    fun j h1 h2 => Nat.find_min' hex ⟨h1, h2⟩
  have hfi : f ≤ i := hmin i hp rfl
  refine ⟨f, hfi, hfp, hfx, ?_, hmin, ?_⟩
  · refine (hG.2.2.1 f (by omega) hfp).2 fun j hj h1 h2 => ?_
    have := hmin j h1 (h2.trans hfx)
    omega
  rcases eq_or_lt_of_le hfi with h | h
  · rw [h]; omega
  have hu := hG.2.2.2 i hi hp f h hfp hfx
  have := (under_up hp.1 (log2_mono hfi) hu).2
  omega

/-- A new vertex is at most `H + 1` generations deeper than the previous ones. -/
lemma log2_new_le {H m : ℕ} {E : Finset G} {T : ℕ → TCell G} (hG : Good H E m T) :
    ∀ g < m, Present T g → (T g).new = true →
      Nat.log2 g + (H + 1) ≤ (H + 1) * (newV (g + 1) T).card := by
  have _ := ‹Fintype G›
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro hg hp hn
    have hmem : g ∈ newV (g + 1) T :=
      Finset.mem_filter.2 ⟨Finset.self_mem_range_succ g, hp, hn⟩
    rcases Nat.lt_or_ge g 2 with h2 | h2
    · have h1 : g = 1 := by have := hp.1; omega
      have h10 : Nat.log2 1 = 0 := by decide
      have hc : 0 < (newV (g + 1) T).card := Finset.card_pos.2 ⟨g, hmem⟩
      have := Nat.mul_le_mul_left (H + 1) (Nat.succ_le_of_lt hc)
      rw [h1] at this ⊢
      rw [h10]
      omega
    have hlog : 1 ≤ Nat.log2 g := (Nat.le_log2 (by omega)).2 (by omega)
    have hq : Present T (g / 2) := by
      have := StageB.present_div hp hlog
      rwa [pow_one] at this
    have hql : Nat.log2 (g / 2) = Nat.log2 g - 1 := by
      have := log2_div_pow g 1
      rwa [pow_one] at this
    obtain ⟨f, hfq, hfp, -, hfn, -, hd⟩ := exists_first hG (by omega : g / 2 < m) hq
    have hIH := ih f (by omega) (by omega) hfp hfn
    have hc : (newV (f + 1) T).card + 1 ≤ (newV (g + 1) T).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨g, hmem, fun h => ?_⟩)
      · exact Finset.filter_subset_filter _ (Finset.range_subset_range.2 (by omega))
      · have := Finset.mem_range.1 (Finset.mem_filter.1 h).1
        omega
    have := Nat.mul_le_mul_left (H + 1) hc
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

theorem GoodFactsPiece_holds : GoodFactsPiece := by
  intro G _ _ _ H E m T hH h0 hG
  have part3 : ∀ (m : ℕ) (T : ℕ → TCell G), Good H E m T → ∀ i < m, Present T i →
      Nat.log2 i ≤ (H + 1) * Fintype.card G := by
    intro m T hG i hi hp
    obtain ⟨f, hfi, hfp, -, hfn, -, hd⟩ := exists_first hG hi hp
    have h1 := log2_new_le hG f (by omega) hfp hfn
    have hc : (newV (f + 1) T).card ≤ Fintype.card G := by
      refine Finset.card_le_card_of_injOn (posOf T) (fun _ _ => Finset.mem_univ _) ?_
      intro u hu v hv huv
      obtain ⟨hur, hup, -⟩ := Finset.mem_filter.1 hu
      obtain ⟨hvr, hvp, hvn⟩ := Finset.mem_filter.1 hv
      have hum := Finset.mem_range.1 hur
      have hvm := Finset.mem_range.1 hvr
      rcases lt_trichotomy u v with h | h | h
      · exact absurd huv ((hG.2.2.1 v (by omega) hvp).1 hvn u h hup)
      · exact h
      · have hun := (Finset.mem_filter.1 hu).2.2
        exact absurd huv.symm ((hG.2.2.1 u (by omega) hup).1 hun v h hvp)
    have := Nat.mul_le_mul_left (H + 1) hc
    omega
  refine ⟨?_, ?_, part3 m T hG, ?_⟩
  · intro i j hi hj hpi hpj hn hx
    rcases lt_trichotomy j i with h | h | h
    · exact absurd hx ((hG.2.2.1 i hi hpi).1 hn j h hpj)
    · rw [h, vdist_self]; omega
    · rw [vdist_comm]
      exact vdist_le_of_under hpj.1 hpi.1 (hG.2.2.2 j hj hpj i h hpi hx.symm) (log2_mono h.le)
  · intro x
    set S := (Finset.range m).filter fun i => Present T i ∧ posOf T i = x with hS
    rcases S.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · rw [h]; simp
    obtain ⟨him, hpi, hix⟩ := Finset.mem_filter.1 hi
    obtain ⟨f, hfi, hfp, hfx, -, hmin, -⟩ := exists_first hG (Finset.mem_range.1 him) hpi
    have hsub : S ⊆ desc (anc f (Nat.log2 f - H)) (2 * H) := by
      intro j hj
      obtain ⟨hjm, hpj, hjx⟩ := Finset.mem_filter.1 hj
      have hfj : f ≤ j := hmin j hpj (hjx.trans hix.symm)
      have key : Under (anc f (Nat.log2 f - H)) j ∧ Nat.log2 j ≤ Nat.log2 f + H := by
        rcases eq_or_lt_of_le hfj with h | h
        · rw [← h]
          exact ⟨under_anc (by omega), by omega⟩
        exact under_up hpj.1 (log2_mono hfj)
          (hG.2.2.2 j (Finset.mem_range.1 hjm) hpj f h hfp (hfx.trans (hix.trans hjx.symm)))
      refine mem_desc key.1 ?_
      rw [log2_anc (by omega)]
      omega
    have h1 := Finset.card_le_card hsub
    have h2 := card_desc (anc f (Nat.log2 f - H)) (2 * H)
    omega
  · intro hm i hp
    by_contra hc
    have hbig : (H + 1) * Fintype.card G + 2 ≤ Nat.log2 i := by
      refine (Nat.le_log2 (by have := hp.1; omega)).2 ?_
      have : m ≤ i := by omega
      rwa [hm] at this
    set d := (H + 1) * Fintype.card G + 1 with hd
    have ha := StageB.present_div (j := Nat.log2 i - d) hp (by omega)
    have hal : Nat.log2 (i / 2 ^ (Nat.log2 i - d)) = d := by
      rw [log2_div_pow]; omega
    have ham : i / 2 ^ (Nat.log2 i - d) < m := by
      have h1 := Nat.lt_log2_self (n := i / 2 ^ (Nat.log2 i - d))
      rw [hal] at h1
      rw [hm]
      exact h1
    have := part3 m T hG _ ham ha
    omega

end ArwLongrange.Forest
