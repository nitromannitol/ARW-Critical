import FinalRotors.G1a0
import FinalRotors.X4a
import FinalRotors.J2Walk
import FinalRotors.G1a2
import FinalRotors.G1a3
import FinalRotors.X4b

/-!
The change between two canonical fields at adjacent labels is the unit flow of one simple cycle
(`unitCycle`).
-/

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace X7

lemma step_add_two (d : Fin 4) : step (d + 2) = -step d := by revert d; decide

lemma step_ne (d : Fin 4) : step d ≠ 0 := by revert d; decide

lemma two_of_back (d e : Fin 4) : step d + step e = 0 → e = d + 2 := by revert d e; decide

lemma mulG_add' (q a b : Z2) : mulG q (a + b) = mulG q a + mulG q b := by
  funext i; fin_cases i <;> simp [mulG] <;> ring

lemma mulG_zero' (q : Z2) : mulG q 0 = 0 := by
  funext i; fin_cases i <;> simp [mulG]

lemma mulG_neg' (q a : Z2) : mulG q (-a) = -mulG q a := by
  funext i; fin_cases i <;> simp [mulG] <;> ring

lemma toC_add'' (a b : Z2) : toC (a + b) = toC a + toC b := by
  apply Complex.ext <;> simp [toC]

lemma toC_mulG' (q z : Z2) : toC (mulG q z) = toC q * toC z := by
  apply Complex.ext <;> simp [toC, mulG]

lemma stepVal_back (F : Fin 2 → Z2 → ℝ) (y : Z2) (d : Fin 4) :
    stepVal F (y + step d) (d + 2) = -stepVal F y d := by
  have h0 : step 0 = unitStep 0 := by decide
  have h1 : step 1 = unitStep 1 := by decide
  have h2 : step 2 = -unitStep 0 := by decide
  have h3 : step 3 = -unitStep 1 := by decide
  fin_cases d
  · simp [stepVal, h0]
  · simp [stepVal, h1, show (1 : Fin 4) + 2 = 3 by decide, show (3 : Fin 4) ≠ 0 by decide,
      show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide]
  · simp [stepVal, h2, show (2 : Fin 4) + 2 = 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 1 by decide, ← sub_eq_add_neg]
  · simp [stepVal, h3, show (3 : Fin 4) + 2 = 1 by decide, show (3 : Fin 4) ≠ 0 by decide,
      show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, ← sub_eq_add_neg]

lemma stepVal_per {q : Z2} {F : Fin 2 → Z2 → ℝ} (hF : Periodic q F) (y z : Z2) (d : Fin 4) :
    stepVal F (y + mulG q z) d = stepVal F y d := by
  unfold stepVal
  rw [add_sub_right_comm, add_sub_right_comm, hF, hF, hF, hF]

lemma stepVal_comb (F G H : Fin 2 → Z2 → ℝ) (y : Z2) (d : Fin 4) :
    stepVal (fun i x => F i x + G i x - H i x) y d
      = stepVal F y d + stepVal G y d - stepVal H y d := by
  unfold stepVal
  split_ifs <;> ring

lemma stepVal_constField (c : ℂ) (y : Z2) (d : Fin 4) :
    stepVal (constField c) y d = c.re * (step d 0 : ℝ) + c.im * (step d 1 : ℝ) := by
  have h : step 0 0 = 1 ∧ step 0 1 = 0 ∧ step 1 0 = 0 ∧ step 1 1 = 1 ∧ step 2 0 = -1 ∧
      step 2 1 = 0 ∧ step 3 0 = 0 ∧ step 3 1 = -1 := by decide
  obtain ⟨a, b, c', e, f, g, i, j⟩ := h
  fin_cases d
  · simp [stepVal, constField, a, b]
  · simp [stepVal, constField, c', e]
  · simp [stepVal, constField, f, g, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide]
  · simp [stepVal, constField, i, j, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide]

lemma stepVal_int {A : Fin 2 → Z2 → ℝ} (hA : ∀ i x, ∃ n : ℤ, A i x = n) (y : Z2) (d : Fin 4) :
    ∃ n : ℤ, stepVal A y d = n := by
  unfold stepVal
  split_ifs
  · exact hA _ _
  · exact hA _ _
  · obtain ⟨n, hn⟩ := hA 0 (y - unitStep 0)
    exact ⟨-n, by rw [hn]; push_cast; ring⟩
  · obtain ⟨n, hn⟩ := hA 1 (y - unitStep 1)
    exact ⟨-n, by rw [hn]; push_cast; ring⟩

section cycle

variable {q h : Z2} (c : TorusCycle q h)

lemma x_add (m k : ℕ) : c.x (m + c.len * k) = c.x m + mulG q ((k : ℤ) • h) := by
  induction k with
  | zero => simp [mulG_zero']
  | succ k ih =>
    rw [Nat.mul_succ, ← add_assoc, c.winding, ih, add_assoc, ← mulG_add', Nat.cast_add,
      Nat.cast_one, add_smul, one_smul]

lemma d_add (m k : ℕ) : c.d (m + c.len * k) = c.d m := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← add_assoc, c.dper, ih]

lemma x_mod (m : ℕ) : c.x m = c.x (m % c.len) + mulG q (((m / c.len : ℕ) : ℤ) • h) := by
  conv_lhs => rw [← Nat.mod_add_div m c.len]
  rw [x_add]

lemma d_mod (m : ℕ) : c.d m = c.d (m % c.len) := by
  conv_lhs => rw [← Nat.mod_add_div m c.len]
  rw [d_add]

lemma back_index (n : ℕ) : n * (c.len - 1) + c.len = (n + 1) * (c.len - 1) + 1 := by
  have := c.pos
  rw [Nat.succ_mul]
  omega

lemma back_step (n : ℕ) :
    c.x (n * (c.len - 1)) - mulG q ((n : ℤ) • h)
      = c.x ((n + 1) * (c.len - 1)) - mulG q (((n + 1 : ℕ) : ℤ) • h)
        + step (c.d ((n + 1) * (c.len - 1))) := by
  have a := c.winding (n * (c.len - 1))
  rw [back_index, c.next] at a
  have e : mulG q (((n + 1 : ℕ) : ℤ) • h) = mulG q ((n : ℤ) • h) + mulG q h := by
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, mulG_add']
  rw [e, eq_sub_of_add_eq a.symm]
  abel

/-- The same cycle run backwards. -/
def rev : TorusCycle q (-h) where
  len := c.len
  pos := c.pos
  x n := c.x (n * (c.len - 1)) - mulG q ((n : ℤ) • h)
  d n := c.d ((n + 1) * (c.len - 1)) + 2
  next n := by
    rw [step_add_two, back_step c n]
    abel
  dper n := by
    have e : (n + c.len + 1) * (c.len - 1) = (n + 1) * (c.len - 1) + c.len * (c.len - 1) := by
      rw [add_right_comm, add_mul]
    rw [e, d_add]
  winding n := by
    have e : (n + c.len) * (c.len - 1) = n * (c.len - 1) + c.len * (c.len - 1) := by rw [add_mul]
    have l1 : ((c.len - 1 : ℕ) : ℤ) = c.len - 1 := by
      have := c.pos
      omega
    have e2 : ((c.len - 1 : ℕ) : ℤ) • h - ((n + c.len : ℕ) : ℤ) • h = -((n : ℤ) • h) + -h := by
      rw [l1, Nat.cast_add, sub_smul, add_smul, one_smul]
      abel
    have e3 : mulG q (((c.len - 1 : ℕ) : ℤ) • h) - mulG q (((n + c.len : ℕ) : ℤ) • h)
        = -mulG q ((n : ℤ) • h) + mulG q (-h) := by
      rw [sub_eq_add_neg, ← mulG_neg', ← mulG_add', ← sub_eq_add_neg, e2, mulG_add', mulG_neg']
    rw [e, x_add, add_sub_assoc, e3]
    abel
  simple n k hn hk := by
    rintro ⟨z, hz⟩
    have key : c.x (n * (c.len - 1) % c.len) = c.x (k * (c.len - 1) % c.len)
        + mulG q (z + (n : ℤ) • h - (k : ℤ) • h + (((k * (c.len - 1) / c.len : ℕ)) : ℤ) • h
          - (((n * (c.len - 1) / c.len : ℕ)) : ℤ) • h) := by
      rw [x_mod c (n * (c.len - 1)), x_mod c (k * (c.len - 1))] at hz
      simp only [sub_eq_add_neg, mulG_add', mulG_neg'] at hz ⊢
      rw [← sub_eq_zero] at hz ⊢
      rw [← hz]
      abel
    have r := c.simple _ _ (Nat.mod_lt _ c.pos) (Nat.mod_lt _ c.pos) ⟨_, key⟩
    have s : ∀ m : ℕ, m * (c.len - 1) + m = c.len * m := fun m => by
      have := c.pos
      rw [← Nat.mul_succ, mul_comm]
      congr 1
      omega
    have z0 : ∀ m : ℕ, c.len * m ≡ 0 [MOD c.len] := fun m =>
      Nat.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)
    have a : n * (c.len - 1) + n + k ≡ k [MOD c.len] := by
      rw [s]
      simpa using (z0 n).add_right k
    have b : n * (c.len - 1) + n + k ≡ n [MOD c.len] := by
      have r' : n * (c.len - 1) ≡ k * (c.len - 1) [MOD c.len] := r
      have := (r'.add_right n).add_right k
      refine this.trans ?_
      rw [add_right_comm, s]
      simpa using (z0 k).add_right n
    exact (b.symm.trans a).eq_of_lt_of_lt hn hk

/-- The sum of a periodic field along the reversed cycle. -/
lemma sum_rev {F : Fin 2 → Z2 → ℝ} (hF : Periodic q F) :
    ∑ n ∈ Finset.range (rev c).len, stepVal F ((rev c).x n) ((rev c).d n)
      = -∑ n ∈ Finset.range c.len, stepVal F (c.x n) (c.d n) := by
  show ∑ n ∈ Finset.range c.len, stepVal F (c.x (n * (c.len - 1)) - mulG q ((n : ℤ) • h))
      (c.d ((n + 1) * (c.len - 1)) + 2) = _
  rw [← Finset.sum_range_reflect (fun n => stepVal F (c.x n) (c.d n)) c.len, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  have m : (n + 1) * (c.len - 1) = (c.len - 1 - n) + c.len * n := by
    have a := back_index c n
    have b : n * (c.len - 1) + n = c.len * n := by
      have := c.pos
      rw [← Nat.mul_succ, mul_comm]
      congr 1
      omega
    omega
  rw [back_step c n, stepVal_back, sub_eq_add_neg, ← mulG_neg', stepVal_per hF, m, x_add,
    stepVal_per hF, d_add]

end cycle

lemma sum_val (n : ℕ) [NeZero n] (f : ℕ → ℝ) : ∑ k : ZMod n, f k.val = ∑ m ∈ Finset.range n, f m := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n => exact Fin.sum_univ_eq_sum_range f (n + 1)

/-- A cycle without winding cannot carry the difference of two canonical fields. -/
lemma not_flat {q : Z2} {F F' A : Fin 2 → Z2 → ℝ} (c : TorusCycle q 0) (hn : NoHalfCcw F)
    (hn' : NoHalfCcw F')
    (hpos : ∀ t, 0 < stepVal A (c.x t) (c.d t))
    (h1 : ∑ n ∈ Finset.range c.len, stepVal F' (c.x n) (c.d n) = (c.len : ℝ) / 2)
    (h2 : ∑ n ∈ Finset.range c.len, stepVal F (c.x n) (c.d n) = -((c.len : ℝ) / 2)) : False := by
  have per : ∀ m, c.x m = c.x (m % c.len) := fun m => by
    rw [x_mod c m, smul_zero, mulG_zero', add_zero]
  have h3 : 3 ≤ c.len := by
    by_contra hlt
    have := c.pos
    rcases (show c.len = 1 ∨ c.len = 2 by omega) with e | e
    · have a := c.winding 0
      rw [e, mulG_zero', add_zero, c.next] at a
      exact step_ne _ (add_left_cancel (a.trans (add_zero _).symm))
    · have a := c.winding 0
      rw [e, mulG_zero', add_zero, show 0 + 2 = 0 + 1 + 1 by rfl, c.next, c.next, add_assoc] at a
      have b := two_of_back _ _ (add_left_cancel (a.trans (add_zero _).symm))
      have p0 := hpos 0
      have p1 := hpos (0 + 1)
      rw [c.next, b, stepVal_back] at p1
      linarith
  haveI : NeZero c.len := ⟨by omega⟩
  haveI : Fact (1 < c.len) := ⟨by omega⟩
  set X : ZMod c.len → Z2 := fun k => c.x k.val with hX
  set D : ZMod c.len → Fin 4 := fun k => c.d k.val with hD
  have inj : Function.Injective X := fun a b e => by
    have := c.simple a.val b.val (ZMod.val_lt a) (ZMod.val_lt b)
      ⟨0, by rw [mulG_zero', add_zero]; exact e⟩
    exact ZMod.val_injective _ this
  have next : ∀ k, X (k + 1) = X k + step (D k) := fun k => by
    show c.x (k + 1).val = c.x k.val + step (c.d k.val)
    rw [ZMod.val_add, ZMod.val_one, ← per, c.next]
  obtain ⟨k0, ⟨l, lx, ld⟩ | ⟨l, lx, ld⟩⟩ := J2W.loop_of_closed h3 X D inj next
  · apply hn' c.len l
    rw [← h1, ← sum_val c.len fun m => stepVal F' (c.x m) (c.d m)]
    exact Fintype.sum_equiv (Equiv.addRight k0) _ _ fun k => by rw [lx, ld]; rfl
  · apply hn c.len l
    have e : ∑ k : ZMod c.len, stepVal F (l.x k) (l.d k)
        = -∑ k : ZMod c.len, stepVal F (X k) (D k) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.subLeft (k0 - 1)) _ _ fun k => ?_
      rw [lx, ld, Equiv.subLeft_apply, sub_right_comm k0 1 k]
      have a := next (k0 - k - 1)
      rw [sub_add_cancel] at a
      rw [a, stepVal_back]
    rw [e, hX, hD, sum_val c.len fun m => stepVal F (c.x m) (c.d m), h2, neg_neg]

end X7

open X7 in
theorem unitCycle_of (hF : flowFacts) (hb : cycleBound) : unitCycle := by
  intro q m c hq hc k j F F' hk hk'
  have q0 : q ≠ 0 := by
    intro e
    have h5 := hq.1
    rw [e, show toC (0 : Z2) = 0 by apply Complex.ext <;> simp [toC], norm_zero] at h5
    norm_num at h5
  have cq : toC q ≠ 0 := fun e => by
    have h5 := hq.1
    rw [e, norm_zero] at h5
    norm_num at h5
  have cq' : (starRingEnd ℂ) (toC q) ≠ 0 := by simpa using cq
  have mi := hk.1.1
  have mi' := hk'.1.1
  set e : Z2 := unitStep j with he
  set w : ℂ := -(toC e) / (starRingEnd ℂ) (toC q) with hw
  set A : Fin 2 → Z2 → ℝ := fun i x => F' i x + constField w i x - F i x with hA
  have Aper : Periodic q A := fun i x z => by
    simp only [hA, mi'.per i x z, mi.per i x z]
    rfl
  have Aint : ∀ i x, ∃ n : ℤ, A i x = n := by
    intro i x
    have s : L0 q m x + (toC (k + e) - c) / (starRingEnd ℂ) (toC q) + w
        = L0 q m x + (toC k - c) / (starRingEnd ℂ) (toC q) := by
      rw [hw, toC_add'']
      ring
    have sre := congrArg Complex.re s
    have sim := congrArg Complex.im s
    rw [Complex.add_re] at sre
    rw [Complex.add_im] at sim
    fin_cases i
    · obtain ⟨a, ha⟩ := (mi'.cls x).1
      obtain ⟨b, hb'⟩ := (mi.cls x).1
      refine ⟨a - b, ?_⟩
      show F' 0 x + w.re - F 0 x = _
      push_cast
      linarith
    · obtain ⟨a, ha⟩ := (mi'.cls x).2
      obtain ⟨b, hb'⟩ := (mi.cls x).2
      refine ⟨a - b, ?_⟩
      show F' 1 x + w.im - F 1 x = _
      push_cast
      linarith
  have Adiv : ∀ x, divg A x = 0 := by
    intro x
    have a := mi'.sol x
    have b := mi.sol x
    unfold divg at a b ⊢
    rw [Fin.sum_univ_two] at a b ⊢
    simp only [hA, constField]
    linarith
  obtain ⟨n, h, cyc, hsum, hpos⟩ := cycleDecomp_holds q q0 A Aper Aint Adiv
  -- the windings add to that of the constant
  have tot : ∑ s, toC (h s) = -toC e := by
    obtain ⟨fin, card, -⟩ := torusBasics_holds q q0
    set S := fin.toFinset with hS
    have hN : (NN q : ℂ) ≠ 0 := by
      have : NN q ≠ 0 := by
        unfold NN
        exact fun h => cq (Complex.normSq_eq_zero.1 h)
      exact_mod_cast this
    have cardS : (S.card : ℂ) = (NN q : ℂ) := by
      rw [Set.ncard_eq_toFinset_card _ fin] at card
      exact_mod_cast card
    have mS : ∀ G : Fin 2 → Z2 → ℝ,
        mean q G = (∑ x ∈ S, ((G 0 x : ℂ) + (G 1 x : ℂ) * I)) / (NN q : ℂ) := fun G => by
      unfold mean
      rw [finsum_mem_eq_finite_toFinset_sum _ fin]
    have zero : ∀ G : Fin 2 → Z2 → ℝ, mean q G = 0 → ∑ x ∈ S, ((G 0 x : ℂ) + (G 1 x : ℂ) * I) = 0 :=
      fun G hG => by
        rw [mS, div_eq_zero_iff] at hG
        exact hG.resolve_right hN
    have m1 : mean q A = w := by
      rw [mS, div_eq_iff hN]
      have split : ∀ x, ((A 0 x : ℂ) + (A 1 x : ℂ) * I)
          = ((F' 0 x : ℂ) + (F' 1 x : ℂ) * I) + w - ((F 0 x : ℂ) + (F 1 x : ℂ) * I) := fun x => by
        have : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im w).symm
        conv_rhs => arg 1; arg 2; rw [this]
        simp only [hA, constField, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false]
        push_cast
        ring
      rw [Finset.sum_congr rfl fun x _ => split x, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        zero F' mi'.mean_zero, zero F mi.mean_zero, Finset.sum_const, nsmul_eq_mul, cardS]
      ring
    have m2 : mean q A = ∑ s, toC (h s) / (starRingEnd ℂ) (toC q) := by
      have each : ∀ s, toC (h s) / (starRingEnd ℂ) (toC q) = mean q (cyc s).flow := fun s =>
        ((hF q (h s) q0 (cyc s)).2.2.2.1).symm
      rw [Finset.sum_congr rfl fun s _ => each s, mS]
      simp only [mS]
      rw [← Finset.sum_div, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hsum 0 x, hsum 1 x]
      push_cast
      rw [Finset.sum_mul, Finset.sum_add_distrib]
    have := m1.symm.trans m2
    rw [← Finset.sum_div, hw, div_left_inj' cq'] at this
    exact this.symm
  -- each winding is zero or that of the constant
  have each : ∀ s, h s = -e := by
    intro s
    set C := cyc s with hC'
    have low : (C.len : ℝ) ≤ ∑ t ∈ Finset.range C.len, stepVal A (C.x t) (C.d t) := by
      have : ∀ t ∈ Finset.range C.len, (1 : ℝ) ≤ stepVal A (C.x t) (C.d t) := fun t _ => by
        obtain ⟨z, hz⟩ := stepVal_int Aint (C.x t) (C.d t)
        have p := hpos s t
        rw [← hC', hz] at p
        rw [hz]
        have : (0 : ℤ) < z := by exact_mod_cast p
        exact_mod_cast (show (1 : ℤ) ≤ z by omega)
      simpa using Finset.sum_le_sum this
    have const : ∑ t ∈ Finset.range C.len, stepVal (constField w) (C.x t) (C.d t)
        = -((toC e).re * (toC (h s)).re + (toC e).im * (toC (h s)).im) := by
      have tel : ∀ i, ∑ t ∈ Finset.range C.len, (step (C.d t) i : ℝ) = (mulG q (h s) i : ℝ) := by
        intro i
        have a : ∀ t, (step (C.d t) i : ℝ) = (C.x (t + 1) i : ℝ) - (C.x t i : ℝ) := fun t => by
          rw [C.next, Pi.add_apply]
          push_cast
          ring
        rw [Finset.sum_congr rfl fun t _ => a t, Finset.sum_range_sub fun t => (C.x t i : ℝ)]
        have b := C.winding 0
        rw [zero_add] at b
        rw [b, Pi.add_apply]
        push_cast
        ring
      rw [Finset.sum_congr rfl fun t _ => stepVal_constField w (C.x t) (C.d t),
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, tel 0, tel 1]
      have a : w.re * (mulG q (h s) 0 : ℝ) + w.im * (mulG q (h s) 1 : ℝ)
          = ((starRingEnd ℂ) w * toC (mulG q (h s))).re := by
        simp [Complex.mul_re, toC]
      have b : (starRingEnd ℂ) w * toC (mulG q (h s)) = -((starRingEnd ℂ) (toC e) * toC (h s)) := by
        rw [toC_mulG', hw, map_div₀, map_neg, Complex.conj_conj]
        field_simp
      rw [a, b]
      simp [Complex.mul_re]
    have up := hb q m c hq hc (k + unitStep j) F' hk'.1 (h s) C
    have down := hb q m c hq hc k F hk.1 (-h s) (rev C)
    rw [sum_rev C mi.per, show (rev C).len = C.len from rfl] at down
    have nn : Complex.normSq (toC (-h s)) = Complex.normSq (toC (h s)) := by
      rw [show toC (-h s) = -toC (h s) by apply Complex.ext <;> simp [toC], Complex.normSq_neg]
    rw [nn] at down
    have split : ∑ t ∈ Finset.range C.len, stepVal A (C.x t) (C.d t)
        = ∑ t ∈ Finset.range C.len, stepVal F' (C.x t) (C.d t)
          + ∑ t ∈ Finset.range C.len, stepVal (constField w) (C.x t) (C.d t)
          - ∑ t ∈ Finset.range C.len, stepVal F (C.x t) (C.d t) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => stepVal_comb F' (constField w) F _ _
    by_cases h0 : h s = 0
    · exfalso
      have cz : ∑ t ∈ Finset.range C.len, stepVal (constField w) (C.x t) (C.d t) = 0 := by
        rw [const, h0, show toC (0 : Z2) = 0 by apply Complex.ext <;> simp [toC]]
        simp
      have z : Complex.normSq (toC (h s)) = 0 := by
        rw [h0, show toC (0 : Z2) = 0 by apply Complex.ext <;> simp [toC], map_zero]
      rw [z, sub_zero] at up down
      have p := hpos s
      rw [← hC'] at p
      have flat : ∃ D : TorusCycle q 0, D.len = C.len ∧ D.x = C.x ∧ D.d = C.d :=
        ⟨{ len := C.len, pos := C.pos, x := C.x, d := C.d, next := C.next, dper := C.dper
           winding := fun n => by
             exact (C.winding n).trans (congrArg (fun z => C.x n + mulG q z) h0)
           simple := C.simple }, rfl, rfl, rfl⟩
      obtain ⟨D, dl, dx, dd⟩ := flat
      refine not_flat (A := A) D hk.2 hk'.2 (by rw [dx, dd]; exact p) ?_ ?_
      · rw [dl, dx, dd]; linarith
      · rw [dl, dx, dd]; linarith
    · have ineq : Complex.normSq (toC (h s))
          ≤ -((toC e).re * (toC (h s)).re + (toC e).im * (toC (h s)).im) := by
        linarith
      have int : h s 0 * h s 0 + h s 1 * h s 1 ≤ -(e 0 * h s 0 + e 1 * h s 1) := by
        rw [Complex.normSq_apply] at ineq
        simp only [toC] at ineq
        exact_mod_cast ineq
      have sq0 : ∀ a : ℤ, a * a + a ≤ 0 → a = 0 ∨ a = -1 := fun a ha => by
        have : -1 ≤ a := by nlinarith
        have : a ≤ 0 := by nlinarith
        omega
      have e01 : (e 0 = 1 ∧ e 1 = 0 ∧ j = 0) ∨ (e 0 = 0 ∧ e 1 = 1 ∧ j = 1) := by
        rw [he]
        fin_cases j
        · left; decide
        · right; decide
      rcases e01 with ⟨a, b, -⟩ | ⟨a, b, -⟩
      · rw [a, b] at int
        have x1 : h s 1 = 0 := by
          have : h s 1 * h s 1 = 0 := by
            have p : 0 ≤ h s 0 * h s 0 + h s 0 := by
              rcases le_or_gt 0 (h s 0) with c0 | c0
              · nlinarith
              · nlinarith [show h s 0 + 1 ≤ 0 by omega]
            have := mul_self_nonneg (h s 1)
            omega
          exact mul_self_eq_zero.1 this
        rcases sq0 (h s 0) (by rw [x1] at int; omega) with x0 | x0
        · exact absurd (by funext i; fin_cases i <;> assumption) h0
        · funext i
          fin_cases i
          · show h s 0 = -e 0
            rw [x0, a]
          · show h s 1 = -e 1
            rw [x1, b, neg_zero]
      · rw [a, b] at int
        have x0 : h s 0 = 0 := by
          have : h s 0 * h s 0 = 0 := by
            have p : 0 ≤ h s 1 * h s 1 + h s 1 := by
              rcases le_or_gt 0 (h s 1) with c1 | c1
              · nlinarith
              · nlinarith [show h s 1 + 1 ≤ 0 by omega]
            have := mul_self_nonneg (h s 0)
            omega
          exact mul_self_eq_zero.1 this
        rcases sq0 (h s 1) (by rw [x0] at int; omega) with x1 | x1
        · exact absurd (by funext i; fin_cases i <;> assumption) h0
        · funext i
          fin_cases i
          · show h s 0 = -e 0
            rw [x0, a, neg_zero]
          · show h s 1 = -e 1
            rw [x1, b]
  have te : toC e ≠ 0 := by
    intro z
    have a := congrArg Complex.re z
    have b := congrArg Complex.im z
    simp only [toC, Complex.zero_re, Complex.zero_im] at a b
    have a' : e 0 = 0 := by exact_mod_cast a
    have b' : e 1 = 0 := by exact_mod_cast b
    have : e j = 1 := by rw [he]; simp [unitStep]
    fin_cases j
    · exact one_ne_zero (this.symm.trans a')
    · exact one_ne_zero (this.symm.trans b')
  have one : n = 1 := by
    have neg : toC (-e) = -toC e := by apply Complex.ext <;> simp [toC]
    rw [Finset.sum_congr rfl fun s _ => by rw [each s, neg], Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at tot
    have : (n : ℂ) * toC e = 1 * toC e := by linear_combination -tot
    exact_mod_cast mul_right_cancel₀ te this
  subst one
  have flow : ∀ i x, A i x = (cyc 0).flow i x := fun i x => by
    rw [hsum i x, Fin.sum_univ_one]
  have last : ∃ D : TorusCycle q (-e), D.flow = (cyc 0).flow := by
    have h0 := each 0
    have key : ∀ (a : Z2) (C : TorusCycle q a), a = -e → ∃ D : TorusCycle q (-e), D.flow = C.flow := by
      rintro a C rfl
      exact ⟨C, rfl⟩
    exact key _ (cyc 0) h0
  obtain ⟨D, hD⟩ := last
  refine ⟨D, fun i x => ?_⟩
  rw [hD, ← flow i x]

theorem unitCycle_holds : unitCycle :=
  unitCycle_of flowFacts_holds (cycleBound_of (optIneq_of torusBasics_holds minExists_holds) flowFacts_holds)

end FinalRotors

#print axioms FinalRotors.unitCycle_holds
