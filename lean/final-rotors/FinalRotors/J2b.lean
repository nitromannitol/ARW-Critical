/-
Symmetry in final rotors, the disk lemma: the selected edges at one level, the
non-crossing rule at a vertex, the maximal paths that follow it, and the switches.

`pair_noCycle` and `pair_traceExists` take `disk_inside` as a hypothesis: the ends of an edge
that meets the disk lie in the box, where `A` has no directed circuit.
-/
import FinalRotors.J2P

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit

private lemma step_ne_zero (d : Fin 4) : step d ≠ 0 := by
  revert d; decide

lemma Sel_rev_iff {H : Z2 → ℤ} {t : ℤ} {x : Z2} {d : Fin 4} :
    Sel H t (x + step d) (d + 2) ↔ t < H (Loop.face x (d - 1)) ∧ ¬ t < H (Loop.face x d) := by
  unfold Sel
  rw [face_rev, show d + 2 - 1 = d + 1 by revert d; decide, Loop.face_step]

/-! ### `pair_balance` and `pair_alongA` -/

theorem pair_balance_holds : pair_balance := by
  intro H t x
  have key : ∀ b : Fin 4 → Bool, (Finset.univ.filter fun d => b d = true ∧ b (d - 1) = false).card
      = (Finset.univ.filter fun d => b (d - 1) = true ∧ b d = false).card := by decide
  have h := key fun d => decide (t < H (Loop.face x d))
  have e1 : {d : Fin 4 | Sel H t x d}
      = ↑(Finset.univ.filter fun d => decide (t < H (Loop.face x d)) = true ∧
          decide (t < H (Loop.face x (d - 1))) = false) := by
    ext d
    simp only [Sel, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_univ, true_and, decide_eq_true_iff,
      decide_eq_false_iff_not]
  have e2 : {d : Fin 4 | Sel H t (x + step d) (d + 2)}
      = ↑(Finset.univ.filter fun d => decide (t < H (Loop.face x (d - 1))) = true ∧
          decide (t < H (Loop.face x d)) = false) := by
    ext d
    simp only [Sel_rev_iff, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_univ, true_and,
      decide_eq_true_iff, decide_eq_false_iff_not]
  rw [e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact h

/-- The flow of `A` out of `x` is the jump of its stream across the edge. -/
lemma flowZ_stream {X : DiskData} {H : Z2 → ℤ} (hH : IsStreamZ X H) {x : Z2} {d : Fin 4}
    (hm : X.meets (edgeOf x d)) : flowZ X.A x d = H (Loop.face x d) - H (Loop.face x (d - 1)) := by
  have h := hH _ hm
  have hd4 : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  have hd := hd4 d
  have f0 : Loop.face x 0 = x := by funext i; fin_cases i <;> simp [Loop.face]
  have f1 : Loop.face x 1 = x - unitStep 0 := by funext i; fin_cases i <;> simp [Loop.face, unitStep]
  have f2 : Loop.face x 2 = x - unitStep 0 - unitStep 1 := by
    funext i; fin_cases i <;> simp [Loop.face, unitStep]
  have f3 : Loop.face x 3 = x - unitStep 1 := by funext i; fin_cases i <;> simp [Loop.face, unitStep]
  rcases hd with rfl | rfl | rfl | rfl
  · rw [show (0 : Fin 4) - 1 = 3 by decide, f0, f3]
    exact h
  · rw [show (1 : Fin 4) - 1 = 0 by decide, f1, f0]
    exact h
  · rw [show (2 : Fin 4) - 1 = 1 by decide, f2, f1]
    have h' : X.A 0 (x - unitStep 0) = H (x - unitStep 0) - H (x - unitStep 0 - unitStep 1) := h
    show -X.A 0 (x - unitStep 0) = _
    rw [h', neg_sub]
  · rw [show (3 : Fin 4) - 1 = 2 by decide, f3, f2]
    have h' : X.A 1 (x - unitStep 1) = H (x - unitStep 1 - unitStep 0) - H (x - unitStep 1) := h
    show -X.A 1 (x - unitStep 1) = _
    rw [h', neg_sub, sub_right_comm]

theorem pair_alongA_holds : pair_alongA := by
  intro X _ H hH t x d hs hm
  rw [flowZ_stream hH hm]
  have h1 := hs.1
  have h2 := hs.2
  omega

/-! ### No closed walk of selected edges -/

lemma flowZ_rev (F : Fin 2 → Z2 → ℤ) (x : Z2) (d : Fin 4) : flowZ F (x + step d) (d + 2) = -flowZ F x d := by
  have h0 : step 0 = unitStep 0 := by decide
  have h1 : step 1 = unitStep 1 := by decide
  have h2 : step 2 = -unitStep 0 := by decide
  have h3 : step 3 = -unitStep 1 := by decide
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by revert d; decide
  rcases hd with rfl | rfl | rfl | rfl
  · show -F 0 (x + step 0 - unitStep 0) = -F 0 x
    rw [h0, add_sub_cancel_right]
  · show -F 1 (x + step 1 - unitStep 1) = -F 1 x
    rw [h1, add_sub_cancel_right]
  · show F 0 (x + step 2) = - -F 0 (x - unitStep 0)
    rw [neg_neg, h2, ← sub_eq_add_neg]
  · show F 1 (x + step 3) = - -F 1 (x - unitStep 1)
    rw [neg_neg, h3, ← sub_eq_add_neg]

/-- A simple closed walk of length at least three, read from its lowest leftmost site in the counterclockwise
sense, is a `Loop`. -/
lemma loop_of_cycle {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : ZMod n → Z2) (d : ZMod n → Fin 4)
    (inj : Function.Injective v) (next : ∀ k, v (k + 1) = v k + step (d k)) :
    ∃ l : Loop n, (∀ i, ∃ j, l.x i = v j ∧ l.d i = d j) ∨
      (∀ i, ∃ j, l.x i = v j + step (d j) ∧ l.d i = d j + 2) := by
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image (Finset.univ : Finset (ZMod n))
    (fun k => toLex (v k 1, v k 0)) Finset.univ_nonempty
  have hmin : ∀ k, v m 1 < v k 1 ∨ (v m 1 = v k 1 ∧ v m 0 ≤ v k 0) := fun k =>
    Prod.Lex.le_iff.1 (hm k (Finset.mem_univ _))
  have s00 : step 0 0 = 1 ∧ step 0 1 = 0 := by decide
  have s10 : step 1 0 = 0 ∧ step 1 1 = 1 := by decide
  have s20 : step 2 0 = -1 ∧ step 2 1 = 0 := by decide
  have s30 : step 3 0 = 0 ∧ step 3 1 = -1 := by decide
  have hd4 : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  have val : ∀ (k : ZMod n) (i : Fin 2), v (k + 1) i = v k i + step (d k) i := fun k i => by
    rw [next k]; rfl
  have hdm : d m = 0 ∨ d m = 1 := by
    have h := hmin (m + 1)
    rw [val, val] at h
    rcases hd4 (d m) with e | e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · rw [e, s20.1, s20.2] at h; omega
    · rw [e, s30.1, s30.2] at h; omega
  rcases hdm with h0 | h1
  · refine ⟨⟨hn, fun i => v (m + i), fun i => d (m + i), ?_, ?_, ?_, ?_, ?_⟩, Or.inl fun i => ⟨m + i, rfl, rfl⟩⟩
    · intro a b h
      exact add_left_cancel (inj h)
    · intro k
      show v (m + (k + 1)) = v (m + k) + step (d (m + k))
      rw [← add_assoc, next]
    · intro k
      show v (m + 0) 1 ≤ v (m + k) 1
      rw [add_zero]
      rcases hmin (m + k) with h | h <;> omega
    · intro k h
      change v (m + k) 1 = v (m + 0) 1 at h
      show v (m + 0) 0 ≤ v (m + k) 0
      rw [add_zero] at h ⊢
      rcases hmin (m + k) with h' | h' <;> omega
    · show d (m + 0) = 0
      rw [add_zero, h0]
  · have hback : ∀ i : ZMod n, v (m - i) = v (m - i - 1) + step (d (m - i - 1)) := fun i => by
      rw [← next, sub_add_cancel]
    have two : (2 : ZMod n) ≠ 0 := by
      have : ((2 : ℕ) : ZMod n) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
      simpa using this
    have hp : d (m - 1) = 2 := by
      have h := hmin (m - 1)
      have e1 : v m = v (m - 1) + step (d (m - 1)) := by rw [← next, sub_add_cancel]
      have a0 : v m 0 = v (m - 1) 0 + step (d (m - 1)) 0 := by rw [e1]; rfl
      have a1 : v m 1 = v (m - 1) 1 + step (d (m - 1)) 1 := by rw [e1]; rfl
      rcases hd4 (d (m - 1)) with e | e | e | e
      · rw [e, s00.1] at a0; rw [e, s00.2] at a1; omega
      · rw [e, s10.2] at a1; omega
      · exact e
      · exfalso
        have : v (m + 1) = v (m - 1) := by
          rw [next, h1]
          funext i
          have hi : i = 0 ∨ i = 1 := by omega
          rcases hi with rfl | rfl
          · rw [e, s30.1] at a0
            rw [Pi.add_apply, s10.1]; omega
          · rw [e, s30.2] at a1
            rw [Pi.add_apply, s10.2]; omega
        exact two (by linear_combination inj this)
    refine ⟨⟨hn, fun i => v (m - i), fun i => d (m - i - 1) + 2, ?_, ?_, ?_, ?_, ?_⟩,
      Or.inr fun i => ⟨m - i - 1, hback i, rfl⟩⟩
    · intro a b h
      exact sub_right_injective (inj h)
    · intro k
      show v (m - (k + 1)) = v (m - k) + step (d (m - k - 1) + 2)
      rw [hback k, step_step_add_two, sub_sub]
    · intro k
      show v (m - 0) 1 ≤ v (m - k) 1
      rw [sub_zero]
      rcases hmin (m - k) with h | h <;> omega
    · intro k h
      change v (m - k) 1 = v (m - 0) 1 at h
      show v (m - 0) 0 ≤ v (m - k) 0
      rw [sub_zero] at h ⊢
      rcases hmin (m - k) with h' | h' <;> omega
    · show d (m - 0 - 1) + 2 = 0
      rw [sub_zero, hp]; decide

/-- The ends of an edge that meets the disk lie in the box. -/
lemma box_of_meets (h_in : disk_inside) {X : DiskData} (hX : X.Good) {x : Z2} {d : Fin 4}
    (hm : X.meets (edgeOf x d)) : x ∈ Set.Icc X.p X.q := by
  have key : x ∈ X.inside ∨ x + step d ∈ X.inside := by
    rcases edgeOf_ends x d with ⟨a, b⟩ | ⟨a, b⟩ <;> unfold DiskData.meets at hm <;> rw [b, a] at hm
    · exact hm
    · exact hm.symm
  have hs4 : ∀ (a : Fin 4) (i : Fin 2), -1 ≤ step a i ∧ step a i ≤ 1 := by decide
  have hs := hs4 d
  have u : ∀ i : Fin 2, (unitStep 0 : Z2) i + (unitStep 1 : Z2) i = 1 := by decide
  have all : ∀ i : Fin 2, X.p i ≤ x i ∧ x i ≤ X.q i := by
    intro i
    have hu := u i
    have hsi := hs i
    rcases key with h | h <;> obtain ⟨a, b⟩ := h_in X hX h <;> have a := a i <;> have b := b i <;>
      simp only [Pi.add_apply, Pi.sub_apply] at a b <;> constructor <;> omega
  exact ⟨fun i => (all i).1, fun i => (all i).2⟩

/-- No closed walk of selected edges that meet the disk: it would contain a directed circuit of `A`. -/
private lemma no_closed (h_in : disk_inside) {X : DiskData} (hX : X.Good) {H : Z2 → ℤ} (hH : IsStreamZ X H) {t : ℤ}
    (w : ℕ → Z2) (e : ℕ → Fin 4) (N : ℕ) (hN : 0 < N) (hc : w N = w 0)
    (hs : ∀ i < N, w (i + 1) = w i + step (e i) ∧ Sel H t (w i) (e i) ∧ X.meets (edgeOf (w i) (e i))) :
    False := by
  classical
  have hP : ∃ n, 0 < n ∧ ∃ i, i + n ≤ N ∧ w (i + n) = w i := ⟨N, hN, 0, by omega, by simpa using hc⟩
  obtain ⟨hn0, i, hi, hw⟩ := Nat.find_spec hP
  set n := Nat.find hP with hn
  have hdist : ∀ a b, a < b → b < n → w (i + a) ≠ w (i + b) := by
    intro a b hab hb h
    refine Nat.find_min hP (m := b - a) (by omega) ⟨by omega, i + a, by omega, ?_⟩
    rw [show i + a + (b - a) = i + b by omega, ← h]
  have h1 : n ≠ 1 := by
    intro h
    have a := (hs i (by omega)).1
    rw [h] at hw
    rw [hw] at a
    exact step_ne_zero (e i) (add_eq_left.1 a.symm)
  have h2 : n ≠ 2 := by
    intro h
    obtain ⟨a, sa, -⟩ := hs i (by omega)
    obtain ⟨b, sb, -⟩ := hs (i + 1) (by omega)
    rw [h] at hw
    rw [show i + 1 + 1 = i + 2 by omega, hw, a, add_assoc] at b
    have hz : step (e i) + step (e (i + 1)) = 0 := add_eq_left.1 b.symm
    have key : ∀ p q : Fin 4, step p + step q = 0 → q = p + 2 := by decide
    rw [a, key _ _ hz] at sb
    exact Sel_not_rev sa sb
  have h3 : 3 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have hinj : Function.Injective fun k : ZMod n => w (i + k.val) := by
    intro a b h
    refine ZMod.val_injective n ?_
    rcases lt_trichotomy a.val b.val with hab | hab | hab
    · exact absurd h (hdist _ _ hab (ZMod.val_lt b))
    · exact hab
    · exact absurd h.symm (hdist _ _ hab (ZMod.val_lt a))
  have hk : ∀ k : ZMod n, i + k.val < N := fun k => by
    have := ZMod.val_lt k
    omega
  have hnext : ∀ k : ZMod n, w (i + (k + 1).val) = w (i + k.val) + step (e (i + k.val)) := by
    intro k
    rw [← (hs _ (hk k)).1, ZMod.val_add, ZMod.val_one]
    have := ZMod.val_lt k
    by_cases h : k.val + 1 < n
    · rw [Nat.mod_eq_of_lt h, add_assoc]
    · have h' : k.val + 1 = n := by omega
      rw [h', Nat.mod_self, add_zero, show i + k.val + 1 = i + n by omega, hw]
  obtain ⟨l, hl⟩ := loop_of_cycle h3 (fun k => w (i + k.val)) (fun k => e (i + k.val)) hinj hnext
  have hbox : ∀ k : ZMod n, w (i + k.val) ∈ Set.Icc X.p X.q ∧
      w (i + k.val) + step (e (i + k.val)) ∈ Set.Icc X.p X.q := by
    intro k
    obtain ⟨-, -, hm⟩ := hs _ (hk k)
    refine ⟨box_of_meets h_in hX hm, box_of_meets h_in hX (d := e (i + k.val) + 2) ?_⟩
    rw [edgeOf_rev]
    exact hm
  have hpos : ∀ k : ZMod n, 0 < flowZ X.A (w (i + k.val)) (e (i + k.val)) := fun k => by
    obtain ⟨-, hsel, hm⟩ := hs _ (hk k)
    exact pair_alongA_holds X hX H hH t _ _ hsel hm
  refine hX.noA ⟨n, l, ?_, ?_⟩
  · intro a
    rcases hl with hl | hl <;> obtain ⟨j, hx, -⟩ := hl a <;> rw [hx]
    · exact (hbox j).1
    · exact (hbox j).2
  · rcases hl with hl | hl
    · left
      intro a
      obtain ⟨j, hx, hd⟩ := hl a
      rw [hx, hd]
      exact hpos j
    · right
      intro a
      obtain ⟨j, hx, hd⟩ := hl a
      rw [hx, hd, flowZ_rev]
      have := hpos j
      omega

theorem pair_noCycle_holds (h_in : disk_inside) : pair_noCycle := by
  rintro X hX H hH t ⟨γ, hp, hc, hs⟩
  exact no_closed h_in hX hH γ.w γ.e γ.len hp hc fun i hi =>
    ⟨(hs i hi).1, (hs i hi).2.1, meets_of_inside X (hs i hi).2.2 _⟩

/-! ### The non-crossing rule at a vertex -/

/-- The way out for the entrance `a`, when `O` are the exits: the next side, else the previous one. -/
private def localMate (O : Finset (Fin 4)) (a : Fin 4) : Fin 4 :=
  if a + 1 ∈ O then a + 1 else if a - 1 ∈ O then a - 1 else a + 2

private lemma localMate_spec : ∀ I O : Finset (Fin 4), Disjoint I O → I.card = O.card →
    (∀ a ∈ I, ∀ b ∈ I, localMate O a = localMate O b → a = b) ∧ (∀ a ∈ I, localMate O a ∈ O) ∧
      ¬ ∃ a ∈ I, ∃ b ∈ I, ({a, localMate O a} : Finset (Fin 4)) = {0, 2} ∧
        ({b, localMate O b} : Finset (Fin 4)) = {1, 3} := by
  decide

theorem pair_local_holds : pair_local := by
  intro I O hd hc
  obtain ⟨h1, h2, h3⟩ := localMate_spec I O hd hc
  exact ⟨localMate O, fun a ha b hb h => h1 a ha b hb h, h2, h3⟩

theorem pair_rule_holds : pair_rule := by
  classical
  intro X H t
  have key : ∀ x : Z2, ∃ f : Fin 4 → Fin 4, Set.InjOn f {a | Sel H t (x + step a) (a + 2)} ∧
      (∀ a, Sel H t (x + step a) (a + 2) → Sel H t x (f a)) ∧
      ¬ ∃ a b, Sel H t (x + step a) (a + 2) ∧ Sel H t (x + step b) (b + 2) ∧
        ({a, f a} : Finset (Fin 4)) = {0, 2} ∧ ({b, f b} : Finset (Fin 4)) = {1, 3} := by
    intro x
    set I := Finset.univ.filter fun a => Sel H t (x + step a) (a + 2) with hI
    set O := Finset.univ.filter fun d => Sel H t x d with hO
    have mI : ∀ a, a ∈ I ↔ Sel H t (x + step a) (a + 2) := fun a => by simp [hI]
    have mO : ∀ a, a ∈ O ↔ Sel H t x a := fun a => by simp [hO]
    have hdis : Disjoint I O := by
      rw [Finset.disjoint_left]
      intro a ha hb
      exact Sel_not_rev ((mO a).1 hb) ((mI a).1 ha)
    have hcard : I.card = O.card := by
      have e1 : {d : Fin 4 | Sel H t x d} = ↑O := by ext a; exact (mO a).symm
      have e2 : {d : Fin 4 | Sel H t (x + step d) (d + 2)} = ↑I := by ext a; exact (mI a).symm
      have := pair_balance_holds H t x
      rw [e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset] at this
      exact this.symm
    obtain ⟨f, f1, f2, f3⟩ := pair_local_holds I O hdis hcard
    refine ⟨f, fun a ha b hb h => f1 ((mI a).2 ha) ((mI b).2 hb) h, fun a ha => (mO _).1 (f2 a ((mI a).2 ha)), ?_⟩
    rintro ⟨a, b, ha, hb, h⟩
    exact f3 ⟨a, (mI a).2 ha, b, (mI b).2 hb, h⟩
  choose f f1 f2 f3 using key
  exact ⟨⟨f, fun x _ _ a ha => f2 x a ha, fun x _ _ => f1 x, fun x _ _ => f3 x⟩⟩

/-! ### The maximal paths -/

section

variable {X : DiskData} {H : Z2 → ℤ} {t : ℤ}

/-- Every way out of a vertex off the arc is taken by some entrance. -/
private lemma PairRule.surj (ν : PairRule X H t) {v : Z2} (hv : v ∈ X.inside) (ho : ∀ j ≤ X.n, v ≠ X.c j) {d : Fin 4}
    (hd : Sel H t v d) : ∃ a, Sel H t (v + step a) (a + 2) ∧ ν.next v a = d := by
  classical
  set I := Finset.univ.filter fun a => Sel H t (v + step a) (a + 2) with hI
  set O := Finset.univ.filter fun d => Sel H t v d with hO
  have mI : ∀ a, a ∈ I ↔ Sel H t (v + step a) (a + 2) := fun a => by simp [hI]
  have mO : ∀ a, a ∈ O ↔ Sel H t v a := fun a => by simp [hO]
  have hcard : O.card ≤ I.card := by
    have e1 : {d : Fin 4 | Sel H t v d} = ↑O := by ext a; exact (mO a).symm
    have e2 : {d : Fin 4 | Sel H t (v + step d) (d + 2)} = ↑I := by ext a; exact (mI a).symm
    have := pair_balance_holds H t v
    rw [e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset] at this
    exact this.le
  have himg : I.image (ν.next v) = O := by
    refine Finset.eq_of_subset_of_card_le (fun b hb => ?_) ?_
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      exact (mO _).2 (ν.sel v hv ho a ((mI a).1 ha))
    · rw [Finset.card_image_of_injOn]
      · exact hcard
      · intro a ha b hb h
        exact ν.inj v hv ho ((mI a).1 ha) ((mI b).1 hb) h
  have : d ∈ I.image (ν.next v) := by rw [himg]; exact (mO d).2 hd
  obtain ⟨a, ha, h⟩ := Finset.mem_image.1 this
  exact ⟨a, (mI a).1 ha, h⟩

/-- A vertex that is not a site of the arc is on no edge of the arc. -/
private lemma not_onArc (hX : X.Good) {v : Z2} (ho : ∀ j ≤ X.n, v ≠ X.c j) (d : Fin 4) : ¬ OnArc X v d := by
  rintro ⟨j, hj, h⟩
  rcases edgeOf_eq h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact ho j hj.le h1.symm
  · exact ho (j + 1) hj (by rw [h1, hX.next j hj])

/-- A piece of a path: the conditions of `Trace` without the two stops and without `simple`. -/
private def Partial (ν : PairRule X H t) (γ : Walk) : Prop :=
  (∀ i < γ.len, γ.w (i + 1) = γ.w i + step (γ.e i) ∧ Sel H t (γ.w i) (γ.e i) ∧
    X.meets (edgeOf (γ.w i) (γ.e i)) ∧ ¬ OnArc X (γ.w i) (γ.e i)) ∧
  ∀ i, 0 < i → i < γ.len → γ.w i ∈ X.inside ∧ (∀ j ≤ X.n, γ.w i ≠ X.c j) ∧
    γ.e i = ν.next (γ.w i) (γ.e (i - 1) + 2)

variable {ν : PairRule X H t}

private lemma Partial.simple (h_in : disk_inside) (hX : X.Good) (hH : IsStreamZ X H) {γ : Walk} (h : Partial ν γ) :
    Set.InjOn γ.w (Set.Iic γ.len) := by
  have key : ∀ a b, a < b → b ≤ γ.len → γ.w a ≠ γ.w b := by
    intro a b hab hb he
    refine no_closed h_in hX hH (t := t) (fun i => γ.w (a + i)) (fun i => γ.e (a + i)) (b - a) (by omega) ?_ ?_
    · show γ.w (a + (b - a)) = γ.w (a + 0)
      rw [show a + (b - a) = b by omega, add_zero, he]
    · intro i hi
      obtain ⟨s1, s2, s3, -⟩ := h.1 (a + i) (by omega)
      exact ⟨s1, s2, s3⟩
  intro a ha b hb he
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd he (key a b hab hb)
  · exact hab
  · exact absurd he.symm (key b a hab ha)

private lemma Partial.len_le (h_in : disk_inside) (hX : X.Good) (hH : IsStreamZ X H) {γ : Walk} (h : Partial ν γ) :
    γ.len ≤ (Finset.Icc X.p X.q).card := by
  have hs := h.simple h_in hX hH
  have := Finset.card_le_card_of_injOn (s := Finset.range γ.len) (t := Finset.Icc X.p X.q) γ.w
    (fun i hi => Finset.mem_Icc.2 (box_of_meets h_in hX (h.1 i (Finset.mem_range.1 hi)).2.2.1))
    (fun a ha b hb he => hs (Set.mem_Iic.2 (Finset.mem_range.1 (Finset.mem_coe.1 ha)).le)
      (Set.mem_Iic.2 (Finset.mem_range.1 (Finset.mem_coe.1 hb)).le) he)
  rwa [Finset.card_range] at this

private lemma off_of_not_stop {v : Z2} (h : ¬ Stop X v) : v ∈ X.inside ∧ ∀ j ≤ X.n, v ≠ X.c j := by
  unfold Stop at h
  rw [not_or, not_not, not_exists] at h
  exact ⟨h.2, fun j hj he => h.1 j ⟨hj, he⟩⟩

/-- A piece that does not stop at its last vertex can be continued. -/
private lemma Partial.forward (hX : X.Good) {γ : Walk} (h : Partial ν γ) (hp : 0 < γ.len) (hns : ¬ Stop X (γ.w γ.len)) :
    ∃ γ' : Walk, Partial ν γ' ∧ γ'.len = γ.len + 1 ∧ ∀ i < γ.len, γ'.w i = γ.w i ∧ γ'.e i = γ.e i := by
  obtain ⟨hin, hoff⟩ := off_of_not_stop hns
  set v := γ.w γ.len with hv
  obtain ⟨s1, s2, -, -⟩ := h.1 (γ.len - 1) (by omega)
  rw [show γ.len - 1 + 1 = γ.len by omega, ← hv] at s1
  have hent : Sel H t (v + step (γ.e (γ.len - 1) + 2)) (γ.e (γ.len - 1) + 2 + 2) := by
    rw [fin4_add_two_two, s1, step_step_add_two]; exact s2
  set k := ν.next v (γ.e (γ.len - 1) + 2) with hk
  have hsel : Sel H t v k := ν.sel v hin hoff _ hent
  set γ' : Walk := ⟨γ.len + 1, fun i => if i ≤ γ.len then γ.w i else v + step k,
    fun i => if i < γ.len then γ.e i else k⟩ with hγ'
  have w1 : ∀ i ≤ γ.len, γ'.w i = γ.w i := fun i hi => if_pos hi
  have w2 : γ'.w (γ.len + 1) = v + step k := if_neg (by omega)
  have e1 : ∀ i < γ.len, γ'.e i = γ.e i := fun i hi => if_pos hi
  have e2 : γ'.e γ.len = k := if_neg (lt_irrefl _)
  refine ⟨γ', ⟨fun i hi => ?_, fun i hi0 hi => ?_⟩, rfl, fun i hi => ⟨w1 i hi.le, e1 i hi⟩⟩
  · change i < γ.len + 1 at hi
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi' | rfl
    · rw [w1 (i + 1) hi', w1 i hi'.le, e1 i hi']
      exact h.1 i hi'
    · rw [w2, w1 _ le_rfl, e2, ← hv]
      exact ⟨rfl, hsel, meets_of_inside X hin _, not_onArc hX hoff _⟩
  · change i < γ.len + 1 at hi
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi' | rfl
    · rw [w1 i hi'.le, e1 i hi', e1 (i - 1) (by omega)]
      exact h.2 i hi0 hi'
    · rw [w1 _ le_rfl, e2, e1 (γ.len - 1) (by omega), ← hv]
      exact ⟨hin, hoff, hk⟩

/-- A piece that does not start at a stop can be continued backwards. -/
private lemma Partial.backward (hX : X.Good) {γ : Walk} (h : Partial ν γ) (hp : 0 < γ.len) (hns : ¬ Stop X (γ.w 0)) :
    ∃ γ' : Walk, Partial ν γ' ∧ γ'.len = γ.len + 1 ∧ ∀ i < γ.len, γ'.w (i + 1) = γ.w i ∧ γ'.e (i + 1) = γ.e i := by
  obtain ⟨hin, hoff⟩ := off_of_not_stop hns
  set v := γ.w 0 with hv
  have s2 := (h.1 0 hp).2.1
  rw [← hv] at s2
  obtain ⟨a, hent, ha⟩ := ν.surj hin hoff s2
  set γ' : Walk := ⟨γ.len + 1, fun i => if i = 0 then v + step a else γ.w (i - 1),
    fun i => if i = 0 then a + 2 else γ.e (i - 1)⟩ with hγ'
  have w0 : γ'.w 0 = v + step a := rfl
  have w1 : ∀ i, γ'.w (i + 1) = γ.w i := fun i => rfl
  have e0 : γ'.e 0 = a + 2 := rfl
  have e1 : ∀ i, γ'.e (i + 1) = γ.e i := fun i => rfl
  refine ⟨γ', ⟨fun i hi => ?_, fun i hi0 hi => ?_⟩, rfl, fun i _ => ⟨w1 i, e1 i⟩⟩
  · rcases i with _ | i
    · rw [w1, w0, e0, ← hv]
      refine ⟨(step_step_add_two _ _).symm, hent, ?_, ?_⟩
      · rw [edgeOf_rev]; exact meets_of_inside X hin _
      · rw [OnArc_congr (edgeOf_rev _ _)]; exact not_onArc hX hoff _
    · change i + 1 < γ.len + 1 at hi
      rw [w1, w1, e1]
      exact h.1 i (by omega)
  · rcases i with _ | i
    · exact absurd hi0 (lt_irrefl _)
    change i + 1 < γ.len + 1 at hi
    rw [w1, e1]
    rcases i with _ | i
    · rw [Nat.add_sub_cancel, e0, fin4_add_two_two, ← hv]
      exact ⟨hin, hoff, ha.symm⟩
    · rw [Nat.add_sub_cancel, e1]
      exact h.2 (i + 1) (by omega) (by omega)

end

theorem pair_traceExists_holds (h_in : disk_inside) : pair_traceExists := by
  classical
  intro X hX H hH t ν x d hsel hmeet harc
  set P : ℕ → Prop := fun n => ∃ γ : Walk, Partial ν γ ∧ γ.len = n ∧ ∃ i < γ.len, γ.w i = x ∧ γ.e i = d with hP
  have h1 : P 1 := by
    refine ⟨⟨1, fun i => if i = 0 then x else x + step d, fun _ => d⟩, ⟨fun i hi => ?_, fun i hi0 hi => ?_⟩,
      rfl, 0, Nat.one_pos, rfl, rfl⟩
    · obtain rfl : i = 0 := by change i < 1 at hi; omega
      exact ⟨rfl, hsel, hmeet, harc⟩
    · change i < 1 at hi; omega
  have hb : ∀ n, P n → n ≤ (Finset.Icc X.p X.q).card := by
    rintro n ⟨γ, h, rfl, -⟩
    exact h.len_le h_in hX hH
  set M := Nat.findGreatest P (Finset.Icc X.p X.q).card with hM
  have hPM : P M := Nat.findGreatest_spec (hb 1 h1) h1
  have hmax : ¬ P (M + 1) := fun h =>
    Nat.findGreatest_is_greatest (Nat.lt_succ_self M) (hb _ h) h
  obtain ⟨γ, hγ, hlen, i, hi, hw, he⟩ := hPM
  have hpos : 0 < γ.len := by omega
  have hlast : Stop X (γ.w γ.len) := by
    by_contra hns
    obtain ⟨γ', h', hl, hold⟩ := hγ.forward hX hpos hns
    exact hmax ⟨γ', h', by omega, i, by omega, (hold i hi).1.trans hw, (hold i hi).2.trans he⟩
  have hfirst : Stop X (γ.w 0) := by
    by_contra hns
    obtain ⟨γ', h', hl, hold⟩ := hγ.backward hX hpos hns
    exact hmax ⟨γ', h', by omega, i + 1, by omega, (hold i hi).1.trans hw, (hold i hi).2.trans he⟩
  exact ⟨γ, ⟨hpos, hγ.1, hγ.simple h_in hX hH, hγ.2, hfirst, hlast⟩, i, hi, hw, he⟩

/-! ### Two paths with a common edge -/

theorem pair_traceUnique_holds : pair_traceUnique := by
  intro X _ H _ t ν γ γ' hγ hγ' ⟨i, hi, i', hi', hw, he⟩
  have notStop : ∀ {v : Z2}, v ∈ X.inside → (∀ j ≤ X.n, v ≠ X.c j) → ¬ Stop X v := by
    rintro v hin hoff (⟨j, hj, h⟩ | h)
    exacts [hoff j hj h, h hin]
  have fwd : ∀ (δ δ' : Walk), Trace ν δ → Trace ν δ' → ∀ i i', i < δ.len → i' < δ'.len → δ.w i = δ'.w i' →
      δ.e i = δ'.e i' → ∀ k, i + k < δ.len → i' + k < δ'.len ∧ δ.w (i + k) = δ'.w (i' + k) ∧
        δ.e (i + k) = δ'.e (i' + k) := by
    intro δ δ' h h' i i' hi hi' hw he k
    induction k with
    | zero => intro _; exact ⟨hi', hw, he⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, b, c⟩ := ih (by omega)
      have hw' : δ.w (i + k + 1) = δ'.w (i' + k + 1) := by
        rw [(h.step _ (by omega)).1, (h'.step _ a).1, b, c]
      obtain ⟨t1, t2, t3⟩ := h.through (i + k + 1) (by omega) (by omega)
      have hlt : i' + k + 1 < δ'.len := by
        by_contra hge
        have hl : δ'.len = i' + k + 1 := by omega
        have := h'.last
        rw [hl, ← hw'] at this
        exact notStop t1 t2 this
      obtain ⟨-, -, u3⟩ := h'.through (i' + k + 1) (by omega) hlt
      refine ⟨hlt, hw', ?_⟩
      show δ.e (i + k + 1) = δ'.e (i' + k + 1)
      rw [t3, u3, Nat.add_sub_cancel, Nat.add_sub_cancel, hw', c]
  have bwd : ∀ (δ δ' : Walk), Trace ν δ → Trace ν δ' → ∀ i i', i < δ.len → i' < δ'.len → δ.w i = δ'.w i' →
      δ.e i = δ'.e i' → ∀ k, k ≤ i → k ≤ i' ∧ δ.w (i - k) = δ'.w (i' - k) ∧ δ.e (i - k) = δ'.e (i' - k) := by
    intro δ δ' h h' i i' hi hi' hw he k
    induction k with
    | zero => intro _; exact ⟨Nat.zero_le _, hw, he⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, b, c⟩ := ih (by omega)
      obtain ⟨t1, t2, t3⟩ := h.through (i - k) (by omega) (by omega)
      have hpos : 0 < i' - k := by
        by_contra hz
        have h0 : i' - k = 0 := by omega
        have := h'.first
        rw [← h0, ← b] at this
        exact notStop t1 t2 this
      obtain ⟨-, -, u3⟩ := h'.through (i' - k) hpos (by omega)
      have back : ∀ (ε : Walk), Trace ν ε → ∀ m, 0 < m → m < ε.len →
          ε.w m + step (ε.e (m - 1) + 2) = ε.w (m - 1) ∧
            Sel H t (ε.w m + step (ε.e (m - 1) + 2)) (ε.e (m - 1) + 2 + 2) := by
        intro ε hε m hm hml
        obtain ⟨s1, s2, -⟩ := hε.step (m - 1) (by omega)
        rw [show m - 1 + 1 = m by omega] at s1
        have e1 : ε.w m + step (ε.e (m - 1) + 2) = ε.w (m - 1) := by rw [s1, step_step_add_two]
        exact ⟨e1, by rw [e1, fin4_add_two_two]; exact s2⟩
      obtain ⟨p1, q1⟩ := back δ h (i - k) (by omega) (by omega)
      obtain ⟨p2, q2⟩ := back δ' h' (i' - k) hpos (by omega)
      have hent : δ.e (i - k - 1) + 2 = δ'.e (i' - k - 1) + 2 := by
        refine ν.inj (δ.w (i - k)) t1 t2 q1 (by rw [b]; exact q2) ?_
        rw [← t3, c, u3, b]
      have hee : δ.e (i - k - 1) = δ'.e (i' - k - 1) := add_right_cancel hent
      refine ⟨by omega, ?_, ?_⟩
      · rw [show i - (k + 1) = i - k - 1 by omega, show i' - (k + 1) = i' - k - 1 by omega, ← p1, ← p2, b, hee]
      · rw [show i - (k + 1) = i - k - 1 by omega, show i' - (k + 1) = i' - k - 1 by omega]
        exact hee
  have hii : i = i' := le_antisymm (bwd γ γ' hγ hγ' i i' hi hi' hw he i le_rfl).1
    (bwd γ' γ hγ' hγ i' i hi' hi hw.symm he.symm i' le_rfl).1
  subst hii
  have hlen : γ.len = γ'.len := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := (fwd γ' γ hγ' hγ i i hi' hi hw.symm he.symm (γ.len - i) (by omega)).1
      omega
    · have := (fwd γ γ' hγ hγ' i i hi hi' hw he (γ'.len - i) (by omega)).1
      omega
  have hedge : ∀ m < γ.len, γ.w m = γ'.w m ∧ γ.e m = γ'.e m := by
    intro m hm
    rcases le_or_gt i m with h | h
    · have := fwd γ γ' hγ hγ' i i hi hi' hw he (m - i) (by omega)
      rw [show i + (m - i) = m by omega] at this
      exact this.2
    · have := bwd γ γ' hγ hγ' i i hi hi' hw he (i - m) (by omega)
      rw [show i - (i - m) = m by omega] at this
      exact this.2
  refine ⟨hlen, fun m hm => ?_, fun m hm => (hedge m hm).2⟩
  rcases hm.lt_or_eq with h | h
  · exact (hedge m h).1
  · subst h
    have hp := hγ.pos
    have a := (hγ.step (γ.len - 1) (by omega)).1
    have b := (hγ'.step (γ.len - 1) (by omega)).1
    rw [show γ.len - 1 + 1 = γ.len by omega] at a b
    rw [a, b, (hedge (γ.len - 1) (by omega)).1, (hedge (γ.len - 1) (by omega)).2]

/-! ### The switches -/

private lemma sectorDirs_mem : ∀ (s : Bool) (d d' k : Fin 4), d' ≠ d + 2 → k ∈ sectorDirs s d d' →
    k ≠ d' ∧ k ≠ d + 2 := by decide

private lemma sectorDirs_cover : ∀ d d' k : Fin 4, d' ≠ d + 2 → k ≠ d' → k ≠ d + 2 →
    ∃ s, k ∈ sectorDirs s d d' := by decide

private lemma sectorDirs_disj : ∀ d d' k : Fin 4, d' ≠ d + 2 → k ∈ sectorDirs true d d' →
    k ∉ sectorDirs false d d' := by decide

private lemma sectorDirs_nodup : ∀ (s : Bool) (d d' : Fin 4), (sectorDirs s d d').Nodup := by decide

lemma mem_switches {X : DiskData} {H : Z2 → ℤ} {t : ℤ} {s : Bool} {j : ℕ} {k : Fin 4} :
    (j, k) ∈ switches X H t s ↔ (0 < j ∧ j < X.n) ∧ k ∈ sectorDirs s (X.d (j - 1)) (X.d j) ∧
      (decide (t < H (Loop.face (X.c j) k)) != decide (t < H (Loop.face (X.c j) (k - 1)))) = true := by
  unfold switches
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j', hj', h⟩
    obtain ⟨k', hk', e⟩ := List.mem_map.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rw [List.mem_range'_1] at hj'
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hk'
    exact ⟨by omega, h1, h2⟩
  · rintro ⟨hj, h1, h2⟩
    refine ⟨j, ?_, List.mem_map.2 ⟨k, List.mem_filter.2 ⟨h1, h2⟩, rfl⟩⟩
    rw [List.mem_range'_1]
    omega

lemma switches_nodup (X : DiskData) (H : Z2 → ℤ) (t : ℤ) (s : Bool) : (switches X H t s).Nodup := by
  unfold switches
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · exact ((sectorDirs_nodup _ _ _).filter _).map fun a b h => (Prod.mk.inj h).2
  · refine List.Pairwise.imp (fun {a b} hab => ?_) (List.nodup_range' (s := 1) (n := X.n - 1))
    rw [Function.onFun, List.disjoint_left]
    intro p hp hq
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨_, -, e⟩ := List.mem_map.1 hq
    exact hab (Prod.mk.inj e).1.symm

/-- The arc does not turn back. -/
lemma arc_no_reversal {X : DiskData} (hX : X.Good) {j : ℕ} (hj0 : 0 < j) (hjn : j < X.n) :
    X.d j ≠ X.d (j - 1) + 2 := by
  intro h
  have a := hX.next (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at a
  have b := hX.next j hjn
  rw [h, a, step_step_add_two] at b
  have := hX.inj (Set.mem_Iic.2 (show j + 1 ≤ X.n by omega)) (Set.mem_Iic.2 (show j - 1 ≤ X.n by omega)) b
  omega

/-- The two directions of the arc at an interior site: the one by which it leaves, and the opposite
of the one by which it came. -/
lemma onArc_iff {X : DiskData} (hX : X.Good) {j : ℕ} (hj0 : 0 < j) (hjn : j < X.n) (k : Fin 4) :
    OnArc X (X.c j) k ↔ k = X.d j ∨ k = X.d (j - 1) + 2 := by
  have a := hX.next (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at a
  constructor
  · rintro ⟨i, hi, h⟩
    rcases edgeOf_eq h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hX.inj (Set.mem_Iic.2 hi.le) (Set.mem_Iic.2 hjn.le) h1
      subst this
      exact Or.inl h2.symm
    · rw [← hX.next i hi] at h1
      have := hX.inj (Set.mem_Iic.2 hjn.le) (Set.mem_Iic.2 (show i + 1 ≤ X.n by omega)) h1
      obtain rfl : i = j - 1 := by omega
      exact Or.inr h2
  · rintro (rfl | rfl)
    · exact ⟨j, hjn, rfl⟩
    · refine ⟨j - 1, by omega, ?_⟩
      rw [a, edgeOf_rev]

theorem pair_switch_holds : pair_switch := by
  intro X hX H _ t
  have sel : ∀ (v : Z2) (k : Fin 4),
      (decide (t < H (Loop.face v k)) != decide (t < H (Loop.face v (k - 1)))) = true →
      (decide (t < H (Loop.face v k)) = true → Sel H t v k) ∧
      (decide (t < H (Loop.face v k)) = false → Sel H t (v + step k) (k + 2)) := by
    intro v k h
    rw [Sel_rev_iff]
    unfold Sel
    by_cases a : t < H (Loop.face v k) <;> by_cases b : t < H (Loop.face v (k - 1)) <;> simp [a, b] at h ⊢
  have getD : ∀ s a, a < (switches X H t s).length → sw X H t s a ∈ switches X H t s := by
    intro s a ha
    unfold sw
    rw [List.getD_eq_getElem _ _ ha]
    exact List.getElem_mem ha
  refine ⟨fun s a ha => ?_, fun j k hj0 hjn harc hsel => ?_⟩
  · have hm := getD s a ha
    have hm' : ((sw X H t s a).1, (sw X H t s a).2) ∈ switches X H t s := hm
    obtain ⟨⟨h0, h1⟩, hk, hf⟩ := mem_switches.1 hm'
    have hsec := sectorDirs_mem _ _ _ _ (arc_no_reversal hX h0 h1) hk
    refine ⟨h0, h1, ?_, fun hd => (sel _ _ hf).1 hd, fun hd => (sel _ _ hf).2 hd⟩
    rw [onArc_iff hX h0 h1, not_or]
    exact hsec
  · rw [onArc_iff hX hj0 hjn, not_or] at harc
    have hnr := arc_no_reversal hX hj0 hjn
    have hflip : (decide (t < H (Loop.face (X.c j) k)) != decide (t < H (Loop.face (X.c j) (k - 1)))) = true := by
      rcases hsel with h | h
      · have h1 := h.1
        have h2 := h.2
        simp [h1, h2]
      · rw [Sel_rev_iff] at h
        have h1 := h.1
        have h2 := h.2
        simp [h1, h2]
    obtain ⟨s, hs⟩ := sectorDirs_cover _ _ _ hnr harc.1 harc.2
    have hm : (j, k) ∈ switches X H t s := mem_switches.2 ⟨⟨hj0, hjn⟩, hs, hflip⟩
    obtain ⟨a, ha, he⟩ := List.mem_iff_getElem.1 hm
    refine ⟨(s, a), ⟨ha, ?_⟩, ?_⟩
    · show sw X H t s a = (j, k)
      unfold sw
      rw [List.getD_eq_getElem _ _ ha, he]
    · rintro ⟨s', a'⟩ ⟨ha', he'⟩
      change a' < (switches X H t s').length at ha'
      change sw X H t s' a' = (j, k) at he'
      have hm' := getD s' a' ha'
      rw [he'] at hm'
      have hs' := (mem_switches.1 hm').2.1
      have hss : s' = s := by
        cases s <;> cases s'
        · rfl
        · exact absurd hs (sectorDirs_disj _ _ _ hnr hs')
        · exact absurd hs' (sectorDirs_disj _ _ _ hnr hs)
        · rfl
      subst hss
      unfold sw at he'
      rw [List.getD_eq_getElem _ _ ha', ← he] at he'
      rw [(switches_nodup X H t s').getElem_inj_iff] at he'
      rw [he']

/-- The pairing needs no more than the two statements on the disk and the two on the sides of the arc. -/
theorem pairing_of_sides (h_in : disk_inside) (h_cr : disk_crossed) (h_side : pair_side) (h_nc : pair_noncross) :
    pairing :=
  pairing_of pair_rule_holds (pair_traceExists_holds h_in) pair_traceUnique_holds pair_switch_holds h_side h_nc h_cr

#print axioms pairing_of_sides
#print axioms pair_balance_holds
#print axioms pair_alongA_holds
#print axioms pair_noCycle_holds
#print axioms pair_local_holds
#print axioms pair_rule_holds
#print axioms pair_traceExists_holds
#print axioms pair_traceUnique_holds
#print axioms pair_switch_holds

end FinalRotors
