/-
The change of the current in one coordinate is the unit flow of one lattice line.
-/
import FinalRotors.J3
import FinalRotors.J1b
import FinalRotors.X24a

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace J3Arc

lemma flowZ_neg (F : Fin 2 → Z2 → ℤ) (x : Z2) (d : Fin 4) :
    flowZ (fun i x => -F i x) x d = -flowZ F x d := by
  unfold flowZ; split_ifs <;> rfl

lemma flowZ_back (F : Fin 2 → Z2 → ℤ) (x : Z2) (d : Fin 4) :
    flowZ F (x + step d) (d + 2) = -flowZ F x d := by
  have u0 : x + step 2 = x - unitStep 0 := by rw [step2_eq, ← sub_eq_add_neg]
  have u1 : x + step 3 = x - unitStep 1 := by rw [step3_eq, ← sub_eq_add_neg]
  fin_cases d
  · show flowZ F (x + step 0) 2 = -flowZ F x 0
    simp [flowZ, step0_eq, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide]
  · show flowZ F (x + step 1) 3 = -flowZ F x 1
    simp [flowZ, step1_eq, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide]
  · show flowZ F (x + step 2) 0 = -flowZ F x 2
    rw [u0]
    simp [flowZ, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide]
  · show flowZ F (x + step 3) 1 = -flowZ F x 3
    rw [u1]
    simp [flowZ, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide]

/-! ### A cycle with nonzero winding does not run an edge in both senses -/

section

variable {q h : Z2} (c : TorusCycle q h)

/-- The edge leaving `x` in direction `d` is run by the cycle, in that sense. -/
def Runs (x : Z2) (d : Fin 4) : Prop := ∃ n < c.len, (∃ z, c.x n = x + mulG q z) ∧ c.d n = d

lemma step_eq_mulG (hq : 5 ≤ ‖toC q‖) (d : Fin 4) (w : Z2) : step d ≠ mulG q w := by
  intro e
  have h1 := congrArg (fun v => ‖toC v‖) e
  simp only [X24a.toC_mulG, norm_mul] at h1
  have h2 : ‖toC (step d)‖ = 1 := by
    fin_cases d <;> simp [step, toC, Complex.norm_def, Complex.normSq_apply]
  have h3 : w ≠ 0 := by
    intro h0
    rw [h0] at h1
    have : toC (0 : Z2) = 0 := by apply Complex.ext <;> simp [toC]
    rw [this, norm_zero, mul_zero, h2] at h1
    exact one_ne_zero h1
  have h4 : 1 ≤ ‖toC w‖ := by
    have : 1 ≤ Complex.normSq (toC w) := by
      have hw : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
        by_contra hc
        rw [not_or, not_not, not_not] at hc
        apply h3
        funext i
        fin_cases i
        · exact hc.1
        · exact hc.2
      have e2 : Complex.normSq (toC w) = ((w 0 * w 0 + w 1 * w 1 : ℤ) : ℝ) := by
        simp [Complex.normSq_apply, toC]
      rw [e2]
      have : 1 ≤ w 0 * w 0 + w 1 * w 1 := by
        rcases hw with hw | hw
        · have := mul_self_pos.2 hw
          nlinarith [mul_self_nonneg (w 1)]
        · have := mul_self_pos.2 hw
          nlinarith [mul_self_nonneg (w 0)]
      exact_mod_cast this
    rw [Complex.norm_def]
    exact Real.one_le_sqrt.2 this
  rw [h2] at h1
  nlinarith

lemma not_both (hq : 5 ≤ ‖toC q‖) (hh : h ≠ 0) (x : Z2) (d : Fin 4) (hx : Runs c x d) :
    ¬ Runs c (x + step d) (d + 2) := by
  have hq0 : q ≠ 0 := by
    intro h0
    have : toC q = 0 := by rw [h0]; apply Complex.ext <;> simp [toC]
    rw [this, norm_zero] at hq
    norm_num at hq
  rintro ⟨m, hm, ⟨z', hz'⟩, dm⟩
  obtain ⟨n, hn, ⟨z, hz⟩, dn⟩ := hx
  have back : step (d + 2) = -step d := by fin_cases d <;> decide
  -- each of the two passes ends where the other starts
  have a : c.x (n + 1) = c.x m + mulG q (z - z') := by
    rw [c.next, dn, hz, hz', mulG_sub]; abel
  have b : c.x (m + 1) = c.x n + mulG q (z' - z) := by
    rw [c.next, dm, hz', hz, mulG_sub, back]; abel
  have red : ∀ k < c.len, ∀ l w, c.x (k + 1) = c.x l + mulG q w → l < c.len →
      (k + 1) % c.len = l := by
    intro k _ l w e hl
    have hr : (k + 1) % c.len < c.len := Nat.mod_lt _ c.pos
    refine c.simple _ _ hr hl ⟨w - (((k + 1) / c.len : ℕ) : ℤ) • h, ?_⟩
    have := X24a.x_mod c (k + 1)
    rw [e] at this
    rw [mulG_sub, X24a.mulG_zsmul, ← add_sub_assoc, this, add_sub_cancel_right]
  have r1 := red n hn m _ a hm
  have r2 := red m hm n _ b hn
  have cases_mod : ∀ k < c.len, (k + 1) % c.len = if k + 1 = c.len then 0 else k + 1 := by
    intro k hk
    split_ifs with e
    · rw [e, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [cases_mod n hn] at r1
  rw [cases_mod m hm] at r2
  have hlen : c.len = 1 ∨ c.len = 2 := by
    split_ifs at r1 r2 <;> omega
  have wind := c.winding 0
  have p0 : mulG q h ≠ 0 := X24a.mulG_ne_zero hq0 hh
  rcases hlen with l1 | l2
  · rw [l1, c.next] at wind
    exact step_eq_mulG hq _ h (add_left_cancel wind)
  · have hnm : m = n + 1 ∨ n = m + 1 := by
      split_ifs at r1 r2 <;> omega
    have dd : c.d 1 = c.d 0 + 2 := by
      rcases hnm with e | e
      · have h0 : n = 0 := by omega
        have h1 : m = 1 := by omega
        rw [h0] at dn
        rw [h1] at dm
        rw [dm, dn]
      · have h0 : m = 0 := by omega
        have h1 : n = 1 := by omega
        rw [h0] at dm
        rw [h1] at dn
        rw [dn, dm]
        fin_cases d <;> decide
    apply p0
    rw [l2, c.next, c.next, dd] at wind
    have back' : ∀ e : Fin 4, step (e + 2) = -step e := fun e => by fin_cases e <;> decide
    rw [back', add_neg_cancel_right] at wind
    exact left_eq_add.1 wind

/-! ### The unit flow of the cycle -/

/-- The value along a step, for an integer field that is the unit flow of the cycle. -/
lemma flow_iff (hq : 5 ≤ ‖toC q‖) (hh : h ≠ 0) (F : Fin 2 → Z2 → ℤ)
    (hF : ∀ i x, (F i x : ℝ) = c.flow i x) (x : Z2) (d : Fin 4) :
    flowZ F x d = 1 ↔ Runs c x d := by
  classical
  -- the flow along an edge, forward
  have key : ∀ (i : Fin 2) (y : Z2), c.flow i y
      = (if Runs c y (![(0 : Fin 4), 1] i) then 1 else 0)
        - (if Runs c (y + unitStep i) (![(2 : Fin 4), 3] i) then 1 else 0) := by
    intro i y
    have one : ∀ (P : ℕ → Prop) [DecidablePred P],
        (∀ a b, a < c.len → b < c.len → P a → P b → a = b) →
        ∑ n ∈ Finset.range c.len, (if P n then (1 : ℝ) else 0)
          = if ∃ n < c.len, P n then 1 else 0 := by
      intro P _ u
      split_ifs with e
      · obtain ⟨n, hn, pn⟩ := e
        rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.2 hn), if_pos pn]
        intro b hb ne
        rw [if_neg fun pb => ne (u b n (Finset.mem_range.1 hb) hn pb pn)]
      · exact Finset.sum_eq_zero fun n hn => if_neg fun pn => e ⟨n, Finset.mem_range.1 hn, pn⟩
    have cong : ∀ a b : ℕ, a < c.len → b < c.len → ∀ z z' p : Z2,
        c.x a = p + mulG q z → c.x b = p + mulG q z' → a = b := by
      intro a b ha hb z z' p h1 h2
      refine c.simple a b ha hb ⟨z - z', ?_⟩
      rw [h1, h2, mulG_sub]; abel
    have st : step (![(2 : Fin 4), 3] i) = -unitStep i := by
      fin_cases i
      · exact step2_eq
      · exact step3_eq
    have e : c.flow i y
        = ∑ n ∈ Finset.range c.len,
            (if (∃ z, c.x n = y + mulG q z) ∧ c.d n = ![(0 : Fin 4), 1] i then (1 : ℝ) else 0)
          - ∑ n ∈ Finset.range c.len,
            (if (∃ z, c.x (n + 1) = y + mulG q z) ∧ c.d n = ![(2 : Fin 4), 3] i
              then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      unfold TorusCycle.flow
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [Set.indicator_apply, Set.mem_setOf_eq]
    have back : ∀ n, ((∃ z, c.x (n + 1) = y + mulG q z) ∧ c.d n = ![(2 : Fin 4), 3] i)
        ↔ ((∃ z, c.x n = y + unitStep i + mulG q z) ∧ c.d n = ![(2 : Fin 4), 3] i) := by
      intro n
      refine and_congr_left fun dn => exists_congr fun z => ?_
      rw [c.next, dn, st]
      constructor
      · intro h1
        have h2 := congrArg (· + unitStep i) h1
        simp only [neg_add_cancel_right] at h2
        rw [h2]; abel
      · intro h1
        rw [h1]; abel
    rw [e]
    simp only [back]
    rw [one _ (by
        rintro a b ha hb ⟨⟨z, hz⟩, _⟩ ⟨⟨z', hz'⟩, _⟩
        exact cong a b ha hb z z' _ hz hz'),
      one _ (by
        rintro a b ha hb ⟨⟨z, hz⟩, _⟩ ⟨⟨z', hz'⟩, _⟩
        exact cong a b ha hb z z' _ hz hz')]
    unfold Runs
    convert rfl
  -- the flow along any step
  have val : ∀ (x : Z2) (d : Fin 4), (flowZ F x d : ℝ)
      = (if Runs c x d then 1 else 0) - (if Runs c (x + step d) (d + 2) then 1 else 0) := by
    have fwd : ∀ (i : Fin 2) (y : Z2),
        (flowZ F y (![(0 : Fin 4), 1] i) : ℝ)
          = (if Runs c y (![(0 : Fin 4), 1] i) then 1 else 0)
            - (if Runs c (y + step (![(0 : Fin 4), 1] i)) (![(0 : Fin 4), 1] i + 2)
                then 1 else 0) := by
      intro i y
      have e1 : flowZ F y (![(0 : Fin 4), 1] i) = F i y := by
        fin_cases i <;> simp [flowZ]
      have e2 : step (![(0 : Fin 4), 1] i) = unitStep i := by
        fin_cases i
        · exact step0_eq
        · exact step1_eq
      have e3 : ![(0 : Fin 4), 1] i + 2 = ![(2 : Fin 4), 3] i := by fin_cases i <;> decide
      rw [e1, e2, e3, hF, key]
    intro x d
    have bwd : ∀ i : Fin 2, (flowZ F x (![(0 : Fin 4), 1] i + 2) : ℝ)
        = (if Runs c x (![(0 : Fin 4), 1] i + 2) then 1 else 0)
          - (if Runs c (x + step (![(0 : Fin 4), 1] i + 2)) (![(0 : Fin 4), 1] i + 2 + 2)
              then 1 else 0) := by
      intro i
      set e := ![(0 : Fin 4), 1] i with he
      set y := x + step (e + 2) with hy
      have s : step (e + 2) = -step e := by
        fin_cases i <;> simp only [he] <;> decide
      have xe : x = y + step e := by rw [hy, s, neg_add_cancel_right]
      have d4 : e + 2 + 2 = e := by
        fin_cases i <;> simp only [he] <;> decide
      rw [d4]
      have := fwd i y
      rw [← he, ← xe] at this
      have fb := flowZ_back F y e
      rw [← xe] at fb
      rw [fb, Int.cast_neg, this]
      ring
    fin_cases d
    · exact fwd 0 x
    · exact fwd 1 x
    · exact bwd 0
    · exact bwd 1
  have nb : Runs c x d → ¬ Runs c (x + step d) (d + 2) := not_both c hq hh x d
  have v := val x d
  constructor
  · intro e
    rw [e] at v
    by_contra r
    rw [if_neg r] at v
    split_ifs at v <;> norm_num at v
  · intro r
    rw [if_pos r, if_neg (nb r), sub_zero] at v
    exact_mod_cast v

/-- The lift of the cycle runs exactly the edges that the cycle runs. -/
lemma runs_iff_lift (hq : q ≠ 0) (hh : h ≠ 0) (x : Z2) (d : Fin 4) :
    Runs c x d ↔ ∃ n z, x = (X24a.lift c 0 hq hh).X n + mulG q z
      ∧ d = (X24a.lift c 0 hq hh).D n := by
  constructor
  · rintro ⟨n, _, ⟨z, hz⟩, dn⟩
    have l := X24a.lift_at c 0 0 n
    rw [zero_mul, zero_add, zero_smul, add_zero, X24a.mulG_zero, add_zero] at l
    refine ⟨n, -z, ?_, ?_⟩
    · show x = X24a.liftX c 0 n + mulG q (-z)
      rw [l.1, hz, X24a.mulG_neg, add_neg_cancel_right]
    · show d = X24a.liftD c n
      rw [l.2, dn]
  · rintro ⟨m, z, hx, hd⟩
    obtain ⟨k, n, hn, rfl⟩ := X24a.decomp c m
    have l := X24a.lift_at c 0 k n
    rw [X24a.mulG_zero, add_zero] at l
    change x = X24a.liftX c 0 _ + _ at hx
    change d = X24a.liftD c _ at hd
    rw [l.1] at hx
    rw [l.2] at hd
    refine ⟨n, hn, ⟨-(k • h + z), ?_⟩, hd.symm⟩
    rw [hx, X24a.mulG_neg, X24a.mulG_add, X24a.mulG_zsmul]
    abel

/-- Two times of the lift at sites equal modulo `q` differ by a multiple of the length. -/
lemma lift_simple (hq : q ≠ 0) (hh : h ≠ 0) (n n' : ℤ) (z : Z2)
    (e : (X24a.lift c 0 hq hh).X n' = (X24a.lift c 0 hq hh).X n + mulG q z) :
    ∃ t : ℤ, n' = n + t * (X24a.lift c 0 hq hh).len := by
  obtain ⟨k, a, ha, rfl⟩ := X24a.decomp c n
  obtain ⟨k', b, hb, rfl⟩ := X24a.decomp c n'
  change X24a.liftX c 0 _ = X24a.liftX c 0 _ + _ at e
  rw [(X24a.lift_at c 0 k a).1, (X24a.lift_at c 0 k' b).1, X24a.mulG_zero, add_zero,
    add_zero] at e
  have : b = a := by
    refine c.simple b a hb ha ⟨z + k • h - k' • h, ?_⟩
    rw [mulG_sub, X24a.mulG_add, X24a.mulG_zsmul, X24a.mulG_zsmul, ← add_sub_assoc,
      eq_sub_iff_add_eq, e]
    abel
  subst this
  refine ⟨k' - k, ?_⟩
  show (k' * c.len + b : ℤ) = k * c.len + b + (k' - k) * c.len
  ring

end

/-- The same line, run backwards. -/
def rev (L : LatticeLine) : LatticeLine where
  X n := L.X (-n)
  D n := L.D (-n - 1) + 2
  len := L.len
  p := -L.p
  pos := L.pos
  p_ne := neg_ne_zero.2 L.p_ne
  next n := by
    have h := L.next (-n - 1)
    have back : ∀ e : Fin 4, step (e + 2) = -step e := fun e => by fin_cases e <;> decide
    rw [sub_add_cancel] at h
    rw [show -(n + 1) = -n - 1 by ring, h, back, add_neg_cancel_right]
  per n := by
    have h := L.per (-(n + L.len))
    rw [show -(n + (L.len : ℤ)) + L.len = -n by ring] at h
    rw [h, add_neg_cancel_right]
  inj _ _ h := neg_injective (L.inj h)

/-- The edges of the reversed line are those of the line, in the other sense. -/
lemma rev_edges (q : Z2) (L : LatticeLine) (x : Z2) (d : Fin 4) :
    (∃ n z, x = (rev L).X n + mulG q z ∧ d = (rev L).D n)
      ↔ ∃ n z, x + step d = L.X n + mulG q z ∧ d + 2 = L.D n := by
  have back : ∀ e : Fin 4, step (e + 2) = -step e := fun e => by fin_cases e <;> decide
  have two : ∀ e : Fin 4, e + 2 + 2 = e := by decide
  constructor
  · rintro ⟨m, z, hx, hd⟩
    change x = L.X (-m) + _ at hx
    change d = L.D (-m - 1) + 2 at hd
    refine ⟨-m - 1, z, ?_, by rw [hd, two]⟩
    have h := L.next (-m - 1)
    rw [sub_add_cancel] at h
    rw [hx, hd, back, h]
    abel
  · rintro ⟨n, z, hx, hd⟩
    have e : d = L.D n + 2 := by rw [← hd, two]
    refine ⟨-n - 1, z, ?_, ?_⟩
    · show x = L.X (-(-n - 1)) + _
      rw [show -(-n - 1) = n + 1 by ring, L.next]
      rw [← hd, back] at *
      rw [show L.X n + -step d + mulG q z = L.X n + mulG q z - step d by abel, ← hx,
        add_sub_cancel_right]
    · show d = L.D (-(-n - 1) - 1) + 2
      rw [show -(-n - 1) - 1 = n by ring, e]

end J3Arc

open J3Arc

theorem unitArc_holds : unitArc := by
  intro q m T hq ζ k ℓ hc j
  have hq0 : q ≠ 0 := by
    intro h0
    have : toC q = 0 := by rw [h0]; apply Complex.ext <;> simp [toC]
    rw [this, norm_zero] at hq
    norm_num at hq
  set k' := flipK k ℓ j with hk'
  -- the flip moves the label by one unit
  have hw : k' = k + unitStep j ∨ k = k' + unitStep j := by
    have e : k' = k + (2 * ℓ j + 1 - 2 * k j) • unitStep j := by
      funext a
      rw [hk']
      unfold flipK
      by_cases ha : a = j
      · subst ha
        simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, unitStep,
          Pi.single_eq_same, smul_eq_mul]
        ring
      · simp [Function.update_of_ne ha, unitStep, Pi.single_eq_of_ne ha]
    rcases hc j with h | h
    · left
      rw [e, show 2 * ℓ j + 1 - 2 * k j = 1 by omega, one_smul]
    · right
      rw [e, show 2 * ℓ j + 1 - 2 * k j = -1 by omega, neg_one_smul, neg_add_cancel_right]
  have hn : Nbr k k' := ⟨j, hw⟩
  set Ct := CtOf T k k' with hCt
  have unit : ∀ i x, ((∀ ζ : ℂ, (Ct i x : ℝ) = T.E ζ k' i x - T.E ζ k i x)) ∧ |Ct i x| ≤ 1 := by
    intro i x
    obtain ⟨n, h, hle⟩ := E_unit T hn i x
    have e : Ct i x = n := by
      rw [hCt]; unfold CtOf; rw [h 0, round_intCast]
    exact ⟨fun ζ => by rw [e, h ζ], by rw [e]; exact hle⟩
  have eq : ∀ i x, (Ct i x : ℝ) = T.E ζ k' i x - T.E ζ k i x := fun i x => (unit i x).1 ζ
  have sol : ∀ x, ∑ d : Fin 4, flowZ Ct x d = 0 := by
    intro x
    refine sum_flowZ_eq_zero _ _ ?_
    have d : divg (fun i x => (Ct i x : ℝ)) x = divg (T.E ζ k') x - divg (T.E ζ k) x := by
      simp only [divg, eq]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [d, divg_E, divg_E, sub_zero]
  have vals : ∀ i x, Ct i x = 0 ∨ Ct i x = 1 ∨ Ct i x = -1 := by
    intro i x
    have := abs_le.1 (unit i x).2
    omega
  have hh : -unitStep j ≠ (0 : Z2) := by
    intro h0
    have := congrFun (neg_eq_zero.1 h0) j
    simp [unitStep] at this
  have zc : ∀ i x, constField 0 i x = 0 := fun i x => by
    unfold constField; split_ifs <;> simp
  rcases hw with hw | hw
  · obtain ⟨cyc, hcyc⟩ := T.unit_E k j
    have hF : ∀ i x, (Ct i x : ℝ) = cyc.flow i x := by
      intro i x
      have e : (toC k - toC k') / (starRingEnd ℂ) (toC q)
          = -(toC (unitStep j)) / (starRingEnd ℂ) (toC q) := by
        rw [hw, toC_add']; ring
      rw [eq, E_sub_E, e, ← hcyc i x, hw]
      ring
    refine ⟨Ct, X24a.lift cyc 0 hq0 hh, eq, sol, vals, ?_, fun x d => ?_, fun n n' z e => ?_⟩
    · show mulG q (-unitStep j) = mulG q (k - k')
      rw [hw, sub_add_cancel_left]
    · rw [flow_iff cyc hq hh Ct hF, runs_iff_lift cyc hq0 hh]
    · exact lift_simple cyc hq0 hh n n' z e
  · obtain ⟨cyc, hcyc⟩ := T.unit_E k' j
    have hF : ∀ i x, ((-Ct i x : ℤ) : ℝ) = cyc.flow i x := by
      intro i x
      have e : (toC k - toC k') / (starRingEnd ℂ) (toC q)
          = 0 - -(toC (unitStep j)) / (starRingEnd ℂ) (toC q) := by
        rw [hw, toC_add']; ring
      rw [Int.cast_neg, eq, E_sub_E, e, constField_sub, zc, ← hcyc i x, ← hw]
      ring
    refine ⟨Ct, rev (X24a.lift cyc 0 hq0 hh), eq, sol, vals, ?_, fun x d => ?_,
      fun n n' z e => ?_⟩
    · show -mulG q (-unitStep j) = mulG q (k - k')
      have e : k - k' = unitStep j := by rw [hw, add_sub_cancel_left]
      rw [e, X24a.mulG_neg, neg_neg]
    · have a : flowZ Ct x d = 1
          ↔ flowZ (fun i x => -Ct i x) (x + step d) (d + 2) = 1 := by
        rw [flowZ_back, flowZ_neg, neg_neg]
      rw [a, flow_iff cyc hq hh _ hF, runs_iff_lift cyc hq0 hh, rev_edges]
    · obtain ⟨t, ht⟩ := lift_simple cyc hq0 hh (-n) (-n') z e
      refine ⟨-t, ?_⟩
      change -n' = -n + t * ((X24a.lift cyc 0 hq0 hh).len : ℤ) at ht
      show n' = n + -t * ((X24a.lift cyc 0 hq0 hh).len : ℤ)
      linear_combination -ht

end FinalRotors

#print axioms FinalRotors.unitArc_holds
