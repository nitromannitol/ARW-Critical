/-
Symmetry in final rotors: the unit flow of a torus cycle is periodic, integer and
solenoidal, its mean is `h/q̄`, its pairing with a periodic field is the sum along the cycle, its energy is at
most the length, and it has a reverse.
-/
import FinalRotors.X4a

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace X4b

open X4a

variable {q h : Z2}

/-! ### `fund q` has one site in each class -/

lemma NN_eq (q : Z2) : NN q = ((q 0 * q 0 + q 1 * q 1 : ℤ) : ℝ) := by
  unfold NN toC
  rw [Complex.normSq_mk]
  push_cast
  ring

lemma mem_fund {q x : Z2} : x ∈ fund q ↔
    0 ≤ x 0 * q 0 + x 1 * q 1 ∧ x 0 * q 0 + x 1 * q 1 < q 0 * q 0 + q 1 * q 1 ∧
    0 ≤ x 1 * q 0 - x 0 * q 1 ∧ x 1 * q 0 - x 0 * q 1 < q 0 * q 0 + q 1 * q 1 := by
  have re : (toC x * (starRingEnd ℂ) (toC q)).re = ((x 0 * q 0 + x 1 * q 1 : ℤ) : ℝ) := by
    simp [toC, Complex.mul_re]
  have im : (toC x * (starRingEnd ℂ) (toC q)).im = ((x 1 * q 0 - x 0 * q 1 : ℤ) : ℝ) := by
    simp [toC, Complex.mul_im]
    ring
  unfold fund
  rw [Set.mem_setOf_eq, re, im, NN_eq]
  norm_cast

lemma N_pos {q : Z2} (hq : q ≠ 0) : 0 < q 0 * q 0 + q 1 * q 1 := by
  have h : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    apply hq
    ext i
    fin_cases i
    · exact hc.1
    · exact hc.2
  rcases h with h | h
  · have := mul_self_pos.2 h
    have := mul_self_nonneg (q 1)
    omega
  · have := mul_self_pos.2 h
    have := mul_self_nonneg (q 0)
    omega

lemma exists_rep {q : Z2} (hq : q ≠ 0) (x : Z2) : ∃ y ∈ fund q, (y : V q) = x := by
  have hN := N_pos hq
  set N := q 0 * q 0 + q 1 * q 1 with hNd
  set a := x 0 * q 0 + x 1 * q 1 with ha
  set b := x 1 * q 0 - x 0 * q 1 with hb
  set z : Z2 := ![-(a / N), -(b / N)] with hz
  refine ⟨x + mulG q z, ?_, mk_eq_iff.2 ⟨z, rfl⟩⟩
  have e1 : (x + mulG q z) 0 * q 0 + (x + mulG q z) 1 * q 1 = a % N := by
    have := Int.emod_add_mul_ediv a N
    simp [hz, mulG]
    linear_combination -this + (-(a / N)) * hNd.symm + ha.symm
  have e2 : (x + mulG q z) 1 * q 0 - (x + mulG q z) 0 * q 1 = b % N := by
    have := Int.emod_add_mul_ediv b N
    simp [hz, mulG]
    linear_combination -this + (-(b / N)) * hNd.symm + hb.symm
  rw [mem_fund, e1, e2]
  exact ⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN, Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩

lemma rep_unique {q x y : Z2} (hq : q ≠ 0) (hx : x ∈ fund q) (hy : y ∈ fund q) (e : (x : V q) = y) : x = y := by
  have hN := N_pos hq
  obtain ⟨z, rfl⟩ := mk_eq_iff.1 e
  rw [mem_fund] at hx hy
  set N := q 0 * q 0 + q 1 * q 1 with hNd
  have e1 : (y + mulG q z) 0 * q 0 + (y + mulG q z) 1 * q 1 = (y 0 * q 0 + y 1 * q 1) + N * z 0 := by
    simp [mulG, hNd]
    ring
  have e2 : (y + mulG q z) 1 * q 0 - (y + mulG q z) 0 * q 1 = (y 1 * q 0 - y 0 * q 1) + N * z 1 := by
    simp [mulG, hNd]
    ring
  rw [e1, e2] at hx
  have key : ∀ a t : ℤ, 0 ≤ a → a < N → 0 ≤ a + N * t → a + N * t < N → t = 0 := by
    intro a t h1 h2 h3 h4
    rcases lt_trichotomy t 0 with c | c | c
    · have : N * t ≤ N * (-1) := mul_le_mul_of_nonneg_left (by omega) hN.le
      omega
    · exact c
    · have : N * 1 ≤ N * t := mul_le_mul_of_nonneg_left (by omega) hN.le
      omega
  have z0 := key _ _ hy.1 hy.2.1 hx.1 hx.2.1
  have z1 := key _ _ hy.2.2.1 hy.2.2.2 hx.2.2.1 hx.2.2.2
  have : z = 0 := by
    ext i
    fin_cases i
    · exact z0
    · exact z1
  rw [this]
  have : mulG q 0 = 0 := (mulHom q).map_zero
  rw [this, add_zero]

lemma finite_fund {q : Z2} (hq : q ≠ 0) : (fund q).Finite := by
  have := finite_V hq
  refine Set.Finite.of_finite_image (f := fun x : Z2 => (x : V q)) (Set.toFinite _) ?_
  intro x hx y hy e
  exact rep_unique hq hx hy e

open Classical in
/-- A sum over one period that sees one class only. -/
lemma sum_class {q : Z2} (hq : q ≠ 0) (s : Finset Z2) (hs : ∀ x, x ∈ s ↔ x ∈ fund q) (g : Z2 → ℝ)
    (hg : ∀ x y : Z2, (x : V q) = y → g x = g y) (w : Z2) (P : Prop) [Decidable P] :
    ∑ x ∈ s, g x * (if (w : V q) = x ∧ P then 1 else 0) = if P then g w else 0 := by
  obtain ⟨r, hr, er⟩ := exists_rep hq w
  rw [Finset.sum_eq_single r]
  · rw [hg r w er]
    by_cases hP : P
    · rw [if_pos ⟨er.symm, hP⟩, if_pos hP, mul_one]
    · rw [if_neg fun a => hP a.2, if_neg hP, mul_zero]
  · intro x hx hxr
    rw [if_neg, mul_zero]
    rintro ⟨a, -⟩
    exact hxr (rep_unique hq ((hs x).1 hx) hr (a.symm.trans er.symm))
  · exact fun c => absurd ((hs r).2 hr) c

/-! ### The pairing -/

open Classical in
lemma pairing_sum (hq : q ≠ 0) (c : TorusCycle q h) (s : Finset Z2) (hs : ∀ x, x ∈ s ↔ x ∈ fund q)
    (G : Fin 2 → Z2 → ℝ) (hG : Periodic q G) :
    ∑ x ∈ s, (G 0 x * c.flow 0 x + G 1 x * c.flow 1 x) = ∑ n ∈ Finset.range c.len, stepVal G (c.x n) (c.d n) := by
  have one : ∀ i : Fin 2, ∑ x ∈ s, G i x * c.flow i x = ∑ n ∈ Finset.range c.len,
      ((if c.d n = ![(0 : Fin 4), 1] i then G i (c.x n) else 0)
        - (if c.d n = ![(2 : Fin 4), 3] i then G i (c.x (n + 1)) else 0)) := by
    intro i
    simp only [flow_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [sum_class hq s hs (G i) (fun x y e => per_eq hG i e), sum_class hq s hs (G i) (fun x y e => per_eq hG i e)]
  rw [Finset.sum_add_distrib, one 0, one 1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [c.next n]
  rcases fin4_cases (c.d n) with e | e | e | e <;> rw [e]
  · rw [sv0]
    simp
  · rw [sv1]
    simp
  · rw [sv2]
    simp [step_two, ← sub_eq_add_neg]
  · rw [sv3]
    simp [step_three, ← sub_eq_add_neg]

/-! ### The reverse cycle -/

lemma x_add (c : TorusCycle q h) (m k : ℕ) : (c.x (m + k * c.len) : V q) = c.x m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m + (k + 1) * c.len = m + k * c.len + c.len by ring, c.winding, ← ih]
    exact mk_eq_iff.2 ⟨h, rfl⟩

lemma d_add (c : TorusCycle q h) (m k : ℕ) : c.d (m + k * c.len) = c.d m := by
  induction k with
  | zero => simp
  | succ k ih => rw [show m + (k + 1) * c.len = m + k * c.len + c.len by ring, c.dper, ih]

lemma x_wind (c : TorusCycle q h) (m k : ℕ) : c.x (m + k * c.len) = c.x m + mulG q (k • h) := by
  have add : ∀ a b : Z2, mulG q (a + b) = mulG q a + mulG q b := (mulHom q).map_add
  induction k with
  | zero =>
    have : mulG q 0 = 0 := (mulHom q).map_zero
    simp [this]
  | succ k ih =>
    rw [show m + (k + 1) * c.len = m + k * c.len + c.len by ring, c.winding, ih, succ_nsmul, add, add_assoc]

lemma rev_index (c : TorusCycle q h) (n : ℕ) (hn : n ≤ c.len) :
    n * (c.len - 1) + 1 * c.len = (c.len - n) + n * c.len := by
  have := c.pos
  have h1 : n * (c.len - 1) + n = n * c.len := by
    rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right n this)]
  omega

/-- Seen modulo `q`, the `n`-th site back is the site `len - n` of the walk. -/
lemma x_back (c : TorusCycle q h) (n : ℕ) (hn : n ≤ c.len) :
    (c.x (n * (c.len - 1)) : V q) = c.x (c.len - n) := by
  rw [← x_add c (n * (c.len - 1)) 1, rev_index c n hn, x_add]

lemma d_back (c : TorusCycle q h) (n : ℕ) (hn : n ≤ c.len) : c.d (n * (c.len - 1)) = c.d (c.len - n) := by
  rw [← d_add c (n * (c.len - 1)) 1, rev_index c n hn, d_add]

/-- The walk backwards. -/
def rev (c : TorusCycle q h) : TorusCycle q (-h) where
  len := c.len
  pos := c.pos
  x n := c.x (n * (c.len - 1)) - mulG q (n • h)
  d n := c.d ((n + 1) * (c.len - 1)) + 2
  next n := by
    have hl := c.pos
    have add : ∀ a b : Z2, mulG q (a + b) = mulG q a + mulG q b := (mulHom q).map_add
    set m := n * (c.len - 1) with hm
    have e1 : (n + 1) * (c.len - 1) = m + (c.len - 1) := by rw [hm]; ring
    have e2 : c.x (m + (c.len - 1)) = c.x m + mulG q h - step (c.d (m + (c.len - 1))) := by
      have a := c.next (m + (c.len - 1))
      rw [show m + (c.len - 1) + 1 = m + c.len by omega, c.winding] at a
      rw [a, add_sub_cancel_right]
    have s : ∀ e : Fin 4, step (e + 2) = -step e := by decide
    rw [e1, e2, s, succ_nsmul, add]
    abel
  dper n := by
    have e : (n + c.len + 1) * (c.len - 1) = (n + 1) * (c.len - 1) + (c.len - 1) * c.len := by ring
    rw [e, d_add]
  winding n := by
    have e : (n + c.len) * (c.len - 1) = n * (c.len - 1) + (c.len - 1) * c.len := by ring
    have add : ∀ a b : Z2, mulG q (a + b) = mulG q a + mulG q b := (mulHom q).map_add
    have neg : ∀ a : Z2, mulG q (-a) = -mulG q a := (mulHom q).map_neg
    have hs : (c.len - 1) • h + h = c.len • h := by
      rw [← succ_nsmul, Nat.sub_add_cancel c.pos]
    rw [e, x_wind, add_nsmul, add, neg, ← hs, add]
    abel
  simple n k hn hk hz := by
    have hl := c.pos
    have e : (c.x (n * (c.len - 1)) : V q) = c.x (k * (c.len - 1)) := by
      obtain ⟨z, hz⟩ := hz
      have add : ∀ a b : Z2, mulG q (a + b) = mulG q a + mulG q b := (mulHom q).map_add
      have sub : ∀ a b : Z2, mulG q (a - b) = mulG q a - mulG q b := (mulHom q).map_sub
      refine mk_eq_iff.2 ⟨z + n • h - k • h, ?_⟩
      rw [sub, add]
      have := congrArg (· + mulG q (n • h)) hz
      simp only [sub_add_cancel] at this
      rw [this]
      abel
    rw [x_back c n hn.le, x_back c k hk.le] at e
    -- the two sites `len - n` and `len - k`, taken modulo the length
    have md : ∀ m, (c.x m : V q) = c.x (m % c.len) := by
      intro m
      conv_lhs => rw [← Nat.mod_add_div' m c.len]
      rw [x_add]
    rw [md (c.len - n), md (c.len - k)] at e
    have := c.simple _ _ (Nat.mod_lt _ hl) (Nat.mod_lt _ hl) (mk_eq_iff.1 e)
    have val : ∀ m < c.len, (c.len - m) % c.len = if m = 0 then 0 else c.len - m := by
      intro m hm
      split_ifs with a
      · rw [a, Nat.sub_zero, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [val n hn, val k hk] at this
    split_ifs at this <;> omega

open Classical in
lemma rev_flow (c : TorusCycle q h) : (rev c).flow = fun i x => -c.flow i x := by
  funext i y
  have hl := c.pos
  rw [flow_eq, flow_eq, ← Finset.sum_neg_distrib,
    ← Finset.sum_range_reflect (fun n => -((if (c.x n : V q) = y ∧ c.d n = ![(0 : Fin 4), 1] i then (1 : ℝ) else 0)
      - (if (c.x (n + 1) : V q) = y ∧ c.d n = ![(2 : Fin 4), 3] i then 1 else 0))) c.len]
  show ∑ n ∈ Finset.range c.len, _ = _
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  set j := c.len - 1 - n with hj
  have mu : ∀ a : Z2, ∀ x : Z2, ((x - mulG q a : Z2) : V q) = x := by
    intro a x
    have neg : mulG q (-a) = -mulG q a := (mulHom q).map_neg a
    exact mk_eq_iff.2 ⟨-a, by rw [neg, sub_eq_add_neg]⟩
  have a1 : ((rev c).x n : V q) = c.x (j + 1) := by
    show ((c.x (n * (c.len - 1)) - mulG q (n • h) : Z2) : V q) = _
    rw [mu, x_back c n hn.le, show c.len - n = j + 1 by omega]
  have a2 : ((rev c).x (n + 1) : V q) = c.x j := by
    show ((c.x ((n + 1) * (c.len - 1)) - mulG q ((n + 1) • h) : Z2) : V q) = _
    rw [mu, x_back c (n + 1) (by omega), show c.len - (n + 1) = j by omega]
  have a3 : (rev c).d n = c.d j + 2 := by
    show c.d ((n + 1) * (c.len - 1)) + 2 = _
    rw [d_back c (n + 1) (by omega), show c.len - (n + 1) = j by omega]
  have s1 : ∀ (e : Fin 4) (i : Fin 2), e + 2 = ![(0 : Fin 4), 1] i ↔ e = ![(2 : Fin 4), 3] i := by decide
  have s2 : ∀ (e : Fin 4) (i : Fin 2), e + 2 = ![(2 : Fin 4), 3] i ↔ e = ![(0 : Fin 4), 1] i := by decide
  rw [a1, a2, a3]
  simp only [s1, s2, neg_sub]

end X4b

open X4a X4b in
/-- The facts on the unit flow of a torus cycle (`flowFacts`). -/
theorem flowFacts_holds : flowFacts := by
  intro q h hq c
  classical
  set s := (finite_fund hq).toFinset with hsd
  have hs : ∀ x, x ∈ s ↔ x ∈ fund q := fun x => (finite_fund hq).mem_toFinset
  have sumf : ∀ g : Z2 → ℝ, ∑ᶠ x ∈ fund q, g x = ∑ x ∈ s, g x :=
    fun g => finsum_mem_eq_finite_toFinset_sum g (finite_fund hq)
  have sumfC : ∀ g : Z2 → ℂ, ∑ᶠ x ∈ fund q, g x = ∑ x ∈ s, g x :=
    fun g => finsum_mem_eq_finite_toFinset_sum g (finite_fund hq)
  refine ⟨flow_periodic c, fun i x => ?_, flow_divg c, ?_, fun G hG => ?_, ?_, rev c, rev_flow c⟩
  · refine ⟨∑ n ∈ Finset.range c.len,
      ((if (c.x n : V q) = x ∧ c.d n = ![(0 : Fin 4), 1] i then (1 : ℤ) else 0)
        - (if (c.x (n + 1) : V q) = x ∧ c.d n = ![(2 : Fin 4), 3] i then 1 else 0)), ?_⟩
    rw [flow_eq, Int.cast_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast
    rfl
  · -- the mean: the pairing with the two constant fields
    have comp : ∀ i : Fin 2, ∑ x ∈ s, c.flow i x = ∑ n ∈ Finset.range c.len, (step (c.d n) i : ℝ) := by
      intro i
      have := pairing_sum hq c s hs (fun k _ => if k = i then 1 else 0) (fun _ _ _ => rfl)
      have l : ∀ x, ((if (0 : Fin 2) = i then (1 : ℝ) else 0) * c.flow 0 x
          + (if (1 : Fin 2) = i then (1 : ℝ) else 0) * c.flow 1 x) = c.flow i x := by
        intro x
        fin_cases i <;> simp
      simp only [l] at this
      rw [this]
      refine Finset.sum_congr rfl fun n _ => ?_
      rcases fin4_cases (c.d n) with e | e | e | e <;> rw [e] <;> fin_cases i <;>
        simp [sv0, sv1, sv2, sv3, X4a.step_zero, X4a.step_one, X4a.step_two, X4a.step_three, unitStep]
    have tele : ∀ i : Fin 2, ∑ n ∈ Finset.range c.len, step (c.d n) i = mulG q h i := by
      intro i
      have : ∀ n, step (c.d n) i = c.x (n + 1) i - c.x n i := by
        intro n
        rw [c.next n, Pi.add_apply]
        ring
      simp only [this]
      rw [Finset.sum_range_sub (fun n => c.x n i)]
      have w := c.winding 0
      rw [Nat.zero_add] at w
      rw [w, Pi.add_apply]
      ring
    have tot : ∀ i : Fin 2, ∑ x ∈ s, c.flow i x = (mulG q h i : ℝ) := by
      intro i
      rw [comp, ← tele i, Int.cast_sum]
    have e : ∑ x ∈ s, ((c.flow 0 x : ℂ) + (c.flow 1 x : ℂ) * I) = toC q * toC h := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum, tot, tot]
      apply Complex.ext <;> simp [toC, mulG, Complex.mul_re, Complex.mul_im]
    have hq0 : toC q ≠ 0 := by
      intro z
      have a := congrArg Complex.re z
      have b := congrArg Complex.im z
      simp [toC] at a b
      apply hq
      ext i
      fin_cases i
      · exact a
      · exact b
    have hN : (NN q : ℂ) = toC q * (starRingEnd ℂ) (toC q) := by
      rw [Complex.mul_conj]
      rfl
    unfold mean
    rw [sumfC, e, hN, mul_div_mul_left _ _ hq0]
  · rw [sumf]
    exact pairing_sum hq c s hs G hG
  · -- the energy: an edge carries at most one passage each way
    unfold energy
    rw [sumf]
    set F : ℕ → Fin 2 → Z2 → ℝ := fun n i x =>
      if (c.x n : V q) = x ∧ c.d n = ![(0 : Fin 4), 1] i then 1 else 0 with hF
    set B : ℕ → Fin 2 → Z2 → ℝ := fun n i x =>
      if (c.x (n + 1) : V q) = x ∧ c.d n = ![(2 : Fin 4), 3] i then 1 else 0 with hB
    have flowFB : ∀ i x, c.flow i x = ∑ n ∈ Finset.range c.len, F n i x - ∑ n ∈ Finset.range c.len, B n i x := by
      intro i x
      rw [flow_eq, Finset.sum_sub_distrib]
    have one : ∀ n < c.len, ∀ k < c.len, (c.x n : V q) = c.x k → n = k :=
      fun n hn k hk a => c.simple n k hn hk (mk_eq_iff.1 a)
    have le1 : ∀ (P : ℕ → Prop) [DecidablePred P], (∀ n < c.len, ∀ k < c.len, P n → P k → n = k) →
        ∑ n ∈ Finset.range c.len, (if P n then (1 : ℝ) else 0) = 0 ∨
        ∑ n ∈ Finset.range c.len, (if P n then (1 : ℝ) else 0) = 1 := by
      intro P _ hP
      rw [Finset.sum_boole]
      have : ((Finset.range c.len).filter P).card ≤ 1 := by
        refine Finset.card_le_one.2 fun n hn k hk => ?_
        rw [Finset.mem_filter, Finset.mem_range] at hn hk
        exact hP n hn.1 k hk.1 hn.2 hk.2
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with a | a
      · left; rw [a]; simp
      · right; rw [a]; simp
    have sq : ∀ i x, c.flow i x ^ 2 ≤ ∑ n ∈ Finset.range c.len, F n i x + ∑ n ∈ Finset.range c.len, B n i x := by
      intro i x
      have a := le1 (fun n => (c.x n : V q) = x ∧ c.d n = ![(0 : Fin 4), 1] i)
        (fun n hn k hk u v => one n hn k hk (u.1.trans v.1.symm))
      have b := le1 (fun n => (c.x (n + 1) : V q) = x ∧ c.d n = ![(2 : Fin 4), 3] i)
        (fun n hn k hk u v => one n hn k hk (by
          have a := u.1.trans v.1.symm
          rw [c.next n, c.next k, u.2, v.2] at a
          exact (mk_add_iff _).1 a))
      rw [flowFB]
      simp only [hF, hB]
      rcases a with a | a <;> rcases b with b | b <;> rw [a, b] <;> norm_num
    have each : ∀ n, ∑ x ∈ s, ((F n 0 x + B n 0 x) + (F n 1 x + B n 1 x)) = 1 := by
      intro n
      have sF : ∀ i, ∑ x ∈ s, F n i x = if c.d n = ![(0 : Fin 4), 1] i then 1 else 0 := by
        intro i
        have := sum_class hq s hs (fun _ => 1) (fun _ _ _ => rfl) (c.x n) (c.d n = ![(0 : Fin 4), 1] i)
        simpa only [one_mul, hF] using this
      have sB : ∀ i, ∑ x ∈ s, B n i x = if c.d n = ![(2 : Fin 4), 3] i then 1 else 0 := by
        intro i
        have := sum_class hq s hs (fun _ => 1) (fun _ _ _ => rfl) (c.x (n + 1)) (c.d n = ![(2 : Fin 4), 3] i)
        simpa only [one_mul, hB] using this
      simp only [Finset.sum_add_distrib, sF, sB]
      rcases fin4_cases (c.d n) with e | e | e | e <;> rw [e] <;>
        simp (config := { decide := true })
    calc ∑ x ∈ s, (c.flow 0 x ^ 2 + c.flow 1 x ^ 2)
        ≤ ∑ x ∈ s, ∑ n ∈ Finset.range c.len, ((F n 0 x + B n 0 x) + (F n 1 x + B n 1 x)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          simp only [Finset.sum_add_distrib]
          exact add_le_add (sq 0 x) (sq 1 x)
      _ = (c.len : ℝ) := by
          rw [Finset.sum_comm]
          simp only [each, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

#print axioms flowFacts_holds

end FinalRotors
