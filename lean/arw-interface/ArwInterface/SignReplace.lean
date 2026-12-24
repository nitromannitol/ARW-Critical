/-
The identity `eq:replacement`: the model has F7.

For fixed first state and additions, the instructions are read in the order given by `ReadOrder`:
first all instructions used by the stabilizations, then, in the list of each site `j`, on to the
jump number `m_j`. The weight is `b_j` on a used instruction which has at least `m_j` jumps
before it, `-b_j` on an instruction read in the second part, and `0` otherwise. The sum of the
weighted signs is `∑ b_j (M_j - M*_j)`, the sum of the squares is `∑ b_j² |u_j - m_j|`, and
`FreshSigns` gives the identity.
-/
import ArwInterface.VarModel
import ArwInterface.Jumps

open MeasureTheory ProbabilityTheory Filter LatticeProb ArwMonotonicity ArwDensity
open scoped ENNReal Topology

namespace ArwInterface

open Process

namespace SignRep

/-! ### One list of instructions -/

/-- A sum over positions of a function which vanishes outside `p` is a sum over the points of
`p` in their order. -/
lemma sum_range_eq_sum_nth (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℝ)
    (hf : ∀ t, ¬ p t → f t = 0) (N : ℕ) :
    ∑ t ∈ Finset.range N, f t = ∑ k ∈ Finset.range (Nat.count p N), f (Nat.nth p k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.count_succ]
    split_ifs with h
    · rw [Finset.sum_range_succ, Nat.nth_count h]
    · rw [hf N h, add_zero, add_zero]

/-- The positions below `U` minus the positions with fewer than `m` points of `p` before them. -/
lemma sum_range_diff (p : ℕ → Prop) [DecidablePred p] (hp : (Set.ofPred p).Infinite) (f : ℕ → ℝ)
    (hf : ∀ t, ¬ p t → f t = 0) (U m N : ℕ) (hU : U ≤ N) (hN : Nat.nth p m ≤ N) :
    ∑ t ∈ Finset.range N,
        f t * ((if t < U then (1 : ℝ) else 0) - (if Nat.count p t < m then 1 else 0))
      = ∑ k ∈ Finset.range (Nat.count p U), f (Nat.nth p k)
        - ∑ k ∈ Finset.range m, f (Nat.nth p k) := by
  have hm : Nat.count p (Nat.nth p m) = m := Nat.count_nth_of_infinite hp m
  have h1 : ∑ t ∈ Finset.range N, f t * (if t < U then (1 : ℝ) else 0)
      = ∑ t ∈ Finset.range U, f t := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have h2 : ∑ t ∈ Finset.range N, f t * (if Nat.count p t < m then (1 : ℝ) else 0)
      = ∑ t ∈ Finset.range (Nat.nth p m), f t := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_subset (fun t ht => ?_) (fun t ht hnot => ?_)
    · rw [Finset.mem_filter] at ht
      rw [Finset.mem_range]
      by_contra hcon
      have := Nat.count_monotone p (not_lt.1 hcon)
      omega
    · refine hf t fun hpt => hnot ?_
      rw [Finset.mem_range] at ht
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨lt_of_lt_of_le ht hN, ?_⟩
      have := Nat.count_strict_mono hpt ht
      omega
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h1, h2, sum_range_eq_sum_nth p f hf U, sum_range_eq_sum_nth p f hf (Nat.nth p m), hm]

/-- The points of `p` among these positions number `|count U - m|`. -/
lemma sum_range_diff_sq (p : ℕ → Prop) [DecidablePred p] (hp : (Set.ofPred p).Infinite) (f : ℕ → ℝ)
    (hf : ∀ t, f t = if p t then 1 else 0) (U m N : ℕ) (hU : U ≤ N) (hN : Nat.nth p m ≤ N) :
    ∑ t ∈ Finset.range N,
        f t * ((if t < U then (1 : ℝ) else 0) - (if Nat.count p t < m then 1 else 0)) ^ 2
      = |(Nat.count p U : ℝ) - m| := by
  have h0 : ∀ t, ¬ p t → f t = 0 := fun t ht => by rw [hf, ite_eq_right ht]
  have h1 : ∀ k, f (Nat.nth p k) = 1 := fun k => by
    rw [hf, ite_eq_left (Nat.nth_mem_of_infinite hp k)]
  have hd := sum_range_diff p hp f h0 U m N hU hN
  simp only [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hd
  rcases le_or_gt m (Nat.count p U) with hle | hlt
  · rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hle)), ← hd]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hpt : p t
    · by_cases ha : t < U
      · simp only [ite_eq_left ha]
        split_ifs <;> ring
      · have := Nat.count_monotone p (not_lt.1 ha)
        rw [ite_eq_right ha, ite_eq_right (show ¬ Nat.count p t < m by omega)]
        ring
    · rw [h0 t hpt, zero_mul, zero_mul]
  · rw [abs_of_nonpos (sub_nonpos.2 (Nat.cast_le.2 hlt.le)), ← hd, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hpt : p t
    · by_cases ha : t < U
      · have := Nat.count_strict_mono hpt ha
        rw [ite_eq_left ha, ite_eq_left (show Nat.count p t < m by omega)]
        ring
      · simp only [ite_eq_right ha]
        split_ifs <;> ring
    · rw [h0 t hpt, zero_mul, zero_mul, neg_zero]

/-! ### The sites -/

/-- The number of a site. -/
def num (x : Site 1) : ℕ := (x 0).toNat

lemma num_pt (j : ℕ) : num (pt j) = j := by simp [num, pt]

lemma mem_dom (n : ℕ) (x : Site 1) : x ∈ dom n ↔ ∃ j ∈ Finset.Icc 1 n, pt j = x := by
  constructor
  · intro hx
    rw [dom, ArwHyper.seg, Finset.mem_map] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [Finset.mem_Ico] at hz
    refine ⟨z.toNat, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    funext i
    change (z.toNat : ℤ) = z
    omega
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    rw [dom, ArwHyper.seg, Finset.mem_map]
    refine ⟨(j : ℤ), Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
    funext i
    rfl

/-! ### The weight -/

/-- The number of jumps before the position `c` in the list of its site. -/
def before (ω : Coord → Instr 1) (c : Coord) : ℕ :=
  jumpsOut 1 (0, Function.curry ω) c.1 c.2

lemma before_eq_count (ω : Coord → Instr 1) (x : Site 1) (k : ℕ) :
    before ω (x, k) = Nat.count (fun t => ω (x, t) ≠ none) k := by
  rw [Nat.count_eq_card_filter_range]
  rfl

lemma measurable_before (c : Coord) : Measurable fun ω : Coord → Instr 1 => before ω c := by
  have h : (fun ω : Coord → Instr 1 => before ω c)
      = fun ω => ∑ k ∈ Finset.range c.2, if ω (c.1, k) ≠ none then 1 else 0 := by
    funext ω
    rw [show before ω c = before ω (c.1, c.2) from rfl, before_eq_count,
      Nat.count_eq_card_filter_range, Finset.card_filter]
  rw [h]
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (measurable_of_countable fun e : Instr 1 => if e ≠ none then 1 else 0).comp
    (measurable_pi_apply (c.1, k))

/-- The coefficient of the site of a position; `0` outside `{1, ..., n}`. -/
def coef (n : ℕ) (b : ℕ → ℝ) (c : Coord) : ℝ := if c.1 ∈ dom n then b (num c.1) else 0

lemma abs_coef_le (n : ℕ) (b : ℕ → ℝ) (c : Coord) :
    |coef n b c| ≤ ∑ j ∈ Finset.Icc 1 n, |b j| := by
  unfold coef
  split_ifs with h
  · obtain ⟨j, hj, hjc⟩ := (mem_dom n c.1).1 h
    rw [← hjc, num_pt]
    exact Finset.single_le_sum (f := fun j => |b j|) (fun _ _ => abs_nonneg _) hj
  · rw [abs_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The weight of a position `c` read in the phase `ph`. -/
def weight (n : ℕ) (b : ℕ → ℝ) (ph : Fin 3) (ω : Coord → Instr 1) (c : Coord) : ℝ :=
  if ph = 0 ∧ mNat n (num c.1) ≤ before ω c then coef n b c
  else if ph = 1 then -coef n b c else 0

lemma abs_weight_le (n : ℕ) (b : ℕ → ℝ) (ph : Fin 3) (ω : Coord → Instr 1) (c : Coord) :
    |weight n b ph ω c| ≤ ∑ j ∈ Finset.Icc 1 n, |b j| := by
  unfold weight
  split_ifs
  · exact abs_coef_le n b c
  · rw [abs_neg]
    exact abs_coef_le n b c
  · rw [abs_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma measurable_weight (n : ℕ) (b : ℕ → ℝ) (ph : (Coord → Instr 1) → Fin 3)
    (idx : (Coord → Instr 1) → Coord) (hph : Measurable ph) (hidx : Measurable idx) :
    Measurable fun ω => weight n b (ph ω) ω (idx ω) := by
  have h : Measurable fun q : (Coord → Instr 1) × (Coord × Fin 3) =>
      weight n b q.2.2 q.1 q.2.1 := by
    refine measurable_from_prod_countable_left fun y => ?_
    change Measurable fun ω => weight n b y.2 ω y.1
    unfold weight
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (MeasurableSet.const (y.2 = 0)).inter
      (measurableSet_le measurable_const (measurable_before y.1))
  exact h.comp (measurable_id.prodMk (hidx.prodMk hph))

/-! ### The sum and the sum of squares along the reading -/

/-- The sign as a real number. -/
def sgn (e : Instr 1) : ℝ := (signOf e : ℝ)

lemma sgn_none : sgn none = 0 := by simp [sgn, signOf]

lemma sgn_sq (e : Instr 1) : sgn e ^ 2 = if e ≠ none then 1 else 0 := by
  rcases e with _ | p
  · simp [sgn, signOf]
  · cases h : p.2 <;> simp [sgn, signOf, h]

lemma abs_sgn_le (e : Instr 1) : |sgn e| ≤ 1 := by
  rcases e with _ | p
  · simp [sgn, signOf]
  · cases h : p.2 <;> simp [sgn, signOf, h]

/-- `∑ b_j (M_j - M*_j)`. -/
noncomputable def F (lam : ℝ) (n : ℕ) (b : ℕ → ℝ) (ω : Sample n) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n,
    b j * (((modelProcess lam).M n j ω : ℝ) - (modelProcess lam).Mstar n j ω)

/-- `∑ b_j² |u_j - m_j|`. -/
noncomputable def Vsum (n : ℕ) (b : ℕ → ℝ) (ω : Sample n) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, b j ^ 2 * |(modelU n j ω : ℝ) - m n j|

lemma Vsum_nonneg (n : ℕ) (b : ℕ → ℝ) (ω : Sample n) : 0 ≤ Vsum n b ω :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)

lemma cast_mNat (n j : ℕ) (hj : j ∈ Finset.Icc 1 n) : (mNat n j : ℝ) = m n j := by
  rw [Finset.mem_Icc] at hj
  rw [mNat, m, Nat.cast_mul, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- A sum over a set of positions which lists, for each site, an initial part of its list. -/
lemma sum_positions (n : ℕ) (N : ℕ → ℕ) (g : Coord → ℝ) :
    ∑ c ∈ (Finset.Icc 1 n).biUnion (fun j => (Finset.range (N j)).image fun k => (pt j, k)), g c
      = ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range (N j), g (pt j, k) := by
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_image]
    intro a _ a' _ h
    exact (Prod.ext_iff.1 h).2
  · intro i _ j _ hij
    refine Finset.disjoint_left.2 fun c hi hj => hij ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨_, _, h⟩ := Finset.mem_image.1 hj
    have := congrArg num (Prod.ext_iff.1 h).1
    rwa [num_pt, num_pt, eq_comm] at this

/-- The sum and the sum of squares, for one outcome on which the two readings are complete. -/
lemma pointwise (lam : ℝ) (n : ℕ) (b : ℕ → ℝ) (ξ : dom n → Bool) (X : Fin n → dom n)
    (idx : ℕ → (Coord → Instr 1) → Coord) (phase : ℕ → (Coord → Instr 1) → Fin 3)
    (ω : Coord → Instr 1) (hinj : Function.Injective fun t => idx t ω)
    (hinf : ∀ x : Site 1, {t | ω (x, t) ≠ none}.Infinite)
    (h0 : ∀ c : Coord, (∃ t, phase t ω = 0 ∧ idx t ω = c) ↔
      c.1 ∈ dom n ∧ c.2 < (final n (ξ, X, Function.curry ω)).2.1 c.1)
    (h2 : ∀ c : Coord, (∃ t, phase t ω ≠ 2 ∧ idx t ω = c) ↔
      c.1 ∈ dom n ∧ (c.2 < (final n (ξ, X, Function.curry ω)).2.1 c.1 ∨
        jumpsOut 1 (0, Function.curry ω) c.1 c.2 < mNat n (c.1 0).toNat)) :
    (∀ᶠ N in atTop, readSum idx sgn (fun t ω => weight n b (phase t ω) ω (idx t ω)) N ω
        = F lam n b (ξ, X, Function.curry ω)) ∧
      readSq idx sgn (fun t ω => weight n b (phase t ω) ω (idx t ω)) ω
        = ENNReal.ofReal (Vsum n b (ξ, X, Function.curry ω)) := by
  classical
  set U : Site 1 → ℕ := (final n (ξ, X, Function.curry ω)).2.1 with hUdef
  set p : ℕ → ℕ → Prop := fun j t => ω (pt j, t) ≠ none with hp
  set N : ℕ → ℕ := fun j => max (U (pt j)) (Nat.nth (p j) (mNat n j)) with hNdef
  set E : Finset Coord :=
    (Finset.Icc 1 n).biUnion fun j => (Finset.range (N j)).image fun k => (pt j, k) with hE
  set W : Coord → ℝ := fun c => coef n b c *
    ((if c.2 < U c.1 then (1 : ℝ) else 0)
      - (if before ω c < mNat n (num c.1) then 1 else 0)) with hW
  -- the positions read in the phases `0` and `1` are among `E`, and `W` vanishes on the rest
  have hsub : ∀ t, phase t ω ≠ 2 → idx t ω ∈ E := by
    intro t ht
    obtain ⟨hd, hc⟩ := (h2 (idx t ω)).1 ⟨t, ht, rfl⟩
    obtain ⟨j, hj, hjx⟩ := (mem_dom n _).1 hd
    refine Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_image.2 ⟨(idx t ω).2, ?_, ?_⟩⟩
    · rw [Finset.mem_range]
      rcases hc with hc | hc
      · rw [← hjx] at hc
        exact lt_of_lt_of_le hc (le_max_left _ _)
      · refine lt_of_lt_of_le ?_ (le_max_right _ _)
        by_contra hcon
        have hmono := Nat.count_monotone (p j) (not_lt.1 hcon)
        rw [Nat.count_nth_of_infinite (hinf (pt j))] at hmono
        change before ω (idx t ω) < mNat n (num (idx t ω).1) at hc
        rw [show idx t ω = (pt j, (idx t ω).2) from Prod.ext hjx.symm rfl, before_eq_count,
          num_pt] at hc
        exact absurd hmono (not_le.2 hc)
    · exact Prod.ext hjx rfl
  have hzero : ∀ c ∈ E, (¬ ∃ t, phase t ω ≠ 2 ∧ idx t ω = c) → W c = 0 := by
    intro c hc hnot
    obtain ⟨j, hj, hck⟩ := Finset.mem_biUnion.1 hc
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hck
    have hd : pt j ∈ dom n := (mem_dom n _).2 ⟨j, hj, rfl⟩
    have hn := (not_congr (h2 (pt j, k))).1 hnot
    have hn' : ¬ (k < U (pt j) ∨ before ω (pt j, k) < mNat n (num (pt j))) :=
      fun h => hn ⟨hd, h⟩
    rw [not_or] at hn'
    simp only [hW, ite_eq_right hn'.1, ite_eq_right hn'.2, sub_self, mul_zero]
  -- on a position read, the weight is `W`
  have hw : ∀ t, phase t ω ≠ 2 → weight n b (phase t ω) ω (idx t ω) = W (idx t ω) := by
    intro t ht
    obtain ⟨hd, hc⟩ := (h2 (idx t ω)).1 ⟨t, ht, rfl⟩
    rcases (show phase t ω = 0 ∨ phase t ω = 1 by omega) with h | h
    · have hlt := ((h0 (idx t ω)).1 ⟨t, h, rfl⟩).2
      simp only [weight, h, true_and, hW, ite_eq_left hlt]
      rw [ite_eq_right (show ¬ (0 : Fin 3) = 1 by decide)]
      split_ifs with h1 h3 h3
      · omega
      · ring
      · ring
      · omega
    · have hge : ¬ (idx t ω).2 < U (idx t ω).1 := by
        intro hlt
        obtain ⟨s, hs, hsi⟩ := (h0 (idx t ω)).2 ⟨hd, hlt⟩
        have : s = t := hinj hsi
        rw [this, h] at hs
        exact absurd hs (by decide)
      have hb : before ω (idx t ω) < mNat n (num (idx t ω).1) := by
        rcases hc with hc | hc
        · exact absurd hc hge
        · exact hc
      have e1 : ¬ ((1 : Fin 3) = 0 ∧ mNat n (num (idx t ω).1) ≤ before ω (idx t ω)) :=
        fun h' => absurd h'.1 (by decide)
      rw [weight, h, ite_eq_right e1, ite_eq_left rfl]
      simp only [hW, ite_eq_right hge, ite_eq_left hb]
      ring
  have hfin : {t | phase t ω ≠ 2}.Finite := by
    refine Set.Finite.of_finite_image (f := fun t => idx t ω) ?_ hinj.injOn
    refine E.finite_toSet.subset ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hsub t ht
  set T : Finset ℕ := hfin.toFinset with hT
  have hmemT : ∀ t, t ∈ T ↔ phase t ω ≠ 2 := fun t => by rw [hT, Set.Finite.mem_toFinset]; rfl
  have hout : ∀ t ∉ T, weight n b (phase t ω) ω (idx t ω) = 0 := by
    intro t ht
    have h : phase t ω = 2 := by
      by_contra h
      exact ht ((hmemT t).2 h)
    simp only [weight, h]
    rw [ite_eq_right (fun h' => absurd h'.1 (by decide)), ite_eq_right (by decide)]
  -- moving a sum from the times to the positions
  have hmove : ∀ G : Coord → ℝ, (∀ c, W c = 0 → G c = 0) →
      ∑ t ∈ T, G (idx t ω) = ∑ c ∈ E, G c := by
    intro G hG
    rw [← Finset.sum_image (f := G) (g := fun t => idx t ω) (s := T) hinj.injOn]
    refine Finset.sum_subset ?_ fun c hc hnot => hG c (hzero c hc ?_)
    · intro c hc
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hc
      exact hsub t ((hmemT t).1 ht)
    · rintro ⟨t, ht, rfl⟩
      exact hnot (Finset.mem_image.2 ⟨t, (hmemT t).2 ht, rfl⟩)
  have hUle : ∀ j, U (pt j) ≤ N j := fun j => le_max_left _ _
  have hNle : ∀ j, Nat.nth (p j) (mNat n j) ≤ N j := fun j => le_max_right _ _
  have hWpt : ∀ j ∈ Finset.Icc 1 n, ∀ k, W (pt j, k)
      = b j * ((if k < U (pt j) then (1 : ℝ) else 0)
        - (if Nat.count (p j) k < mNat n j then 1 else 0)) := by
    intro j hj k
    have hd : pt j ∈ dom n := (mem_dom n _).2 ⟨j, hj, rfl⟩
    simp only [hW, coef, ite_eq_left hd, num_pt, before_eq_count, hp]
  have hU : ∀ j, modelU n j (ξ, X, Function.curry ω) = Nat.count (p j) (U (pt j)) :=
    fun j => before_eq_count ω (pt j) (U (pt j))
  have hsum : ∑ c ∈ E, W c * sgn (ω c) = F lam n b (ξ, X, Function.curry ω) := by
    rw [hE, sum_positions]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := sum_range_diff (p j) (hinf (pt j)) (fun t => sgn (ω (pt j, t)))
      (fun t ht => by rw [not_not.1 ht, sgn_none]) (U (pt j)) (mNat n j) (N j) (hUle j) (hNle j)
    have hM : ((modelProcess lam).M n j (ξ, X, Function.curry ω) : ℝ)
        = ∑ k ∈ Finset.range (Nat.count (p j) (U (pt j))),
            sgn (ω (pt j, Nat.nth (p j) k)) := by
      rw [← hU j]
      simp only [Process.M, modelProcess, Int.cast_sum]
      rfl
    have hS : ((modelProcess lam).Mstar n j (ξ, X, Function.curry ω) : ℝ)
        = ∑ k ∈ Finset.range (mNat n j), sgn (ω (pt j, Nat.nth (p j) k)) := by
      simp only [Process.Mstar, modelProcess, Int.cast_sum]
      rfl
    rw [hM, hS, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hWpt j hj]
    ring
  have hsq : ∑ c ∈ E, (W c * sgn (ω c)) ^ 2 = Vsum n b (ξ, X, Function.curry ω) := by
    rw [hE, sum_positions]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := sum_range_diff_sq (p j) (hinf (pt j))
      (fun t => if ω (pt j, t) ≠ none then (1 : ℝ) else 0)
      (fun _ => rfl) (U (pt j)) (mNat n j) (N j) (hUle j) (hNle j)
    rw [hU j, ← cast_mNat n j hj, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hWpt j hj, mul_pow, sgn_sq]
    ring
  constructor
  · filter_upwards [eventually_ge_atTop (T.sup id + 1)] with M hM
    have hTM : T ⊆ Finset.range M := fun t ht => by
      have := Finset.le_sup (f := id) ht
      simp only [id] at this
      rw [Finset.mem_range]
      omega
    rw [readSum, ← hsum, ← hmove (fun c => W c * sgn (ω c)) (fun c h => by rw [h, zero_mul]),
      ← Finset.sum_subset hTM (fun t _ ht => by rw [hout t ht, zero_mul])]
    exact Finset.sum_congr rfl fun t ht => by rw [hw t ((hmemT t).1 ht)]
  · rw [readSq, tsum_eq_sum (s := T)
      (fun t ht => by rw [hout t ht, zero_mul, zero_pow two_ne_zero, ENNReal.ofReal_zero]),
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), ← hsq,
      ← hmove (fun c => (W c * sgn (ω c)) ^ 2)
        (fun c h => by rw [h, zero_mul, zero_pow two_ne_zero])]
    exact congrArg _ (Finset.sum_congr rfl fun t ht => by rw [hw t ((hmemT t).1 ht)])

/-! ### Fixed first state and additions -/

/-- The weight is predictable along the reading. -/
lemma predictable_weight (n : ℕ) (b : ℕ → ℝ) (idx : ℕ → (Coord → Instr 1) → Coord)
    (phase : ℕ → (Coord → Instr 1) → Fin 3)
    (hro : ReadsOnlyRevealed (X := fun _ => Instr 1) idx) (hph : Predictable idx phase)
    (horder : ∀ ω t, phase t ω ≠ 2 → ∀ k < (idx t ω).2, ∃ s < t, idx s ω = ((idx t ω).1, k)) :
    Predictable idx fun t ω => weight n b (phase t ω) ω (idx t ω) := by
  intro t ω ω' h
  have hi : idx t ω = idx t ω' := hro t ω ω' h
  have hp : phase t ω = phase t ω' := hph t ω ω' h
  simp only [← hi, ← hp]
  rcases eq_or_ne (phase t ω) 2 with h2 | h2
  · simp [weight, h2]
  · have hb : before ω (idx t ω) = before ω' (idx t ω) := by
      rw [show idx t ω = ((idx t ω).1, (idx t ω).2) from rfl, before_eq_count, before_eq_count,
        Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      refine congrArg _ (Finset.filter_congr fun k hk => ?_)
      obtain ⟨s, hs, hsi⟩ := horder ω t h2 k (Finset.mem_range.1 hk)
      have := (h s hs).2
      rw [hsi] at this
      rw [this]
    simp only [weight, hb]

/-- The second moment of `F` at a fixed first state and fixed additions. -/
lemma fixed (hF : FreshSigns) (hUL : UncurryLaw) (hSM : SignMean) (hRO : ReadOrder)
    (lam : ℝ) (hlam : 0 < lam) (n : ℕ) (b : ℕ → ℝ) (ξ : dom n → Bool) (X : Fin n → dom n)
    (hFm : Measurable fun ins => F lam n b (ξ, X, ins))
    (hVm : Measurable fun ins => Vsum n b (ξ, X, ins))
    (hfin : ∫⁻ ins, ENNReal.ofReal (Vsum n b (ξ, X, ins)) ∂insLaw lam ≠ ⊤) :
    ∫⁻ ins, ENNReal.ofReal (F lam n b (ξ, X, ins) ^ 2) ∂insLaw lam
      = ∫⁻ ins, ENNReal.ofReal (Vsum n b (ξ, X, ins)) ∂insLaw lam := by
  have := isProbabilityMeasure_instrLaw 1 lam le_rfl hlam
  obtain ⟨idx, phase, hexp, hro, hphm, hph, -, horder, hae⟩ :=
    hRO n lam hlam ξ X (fun j => mNat n j)
  have hpres : MeasurePreserving (MeasurableEquiv.curry (Site 1) ℕ (Instr 1)) (coordLaw lam)
      (insLaw lam) :=
    MeasurePreserving.symm (MeasurableEquiv.curry (Site 1) ℕ (Instr 1)).symm (hUL lam hlam)
  have hinf : ∀ᵐ ω ∂coordLaw lam, ∀ x : Site 1, {t | ω (x, t) ≠ none}.Infinite :=
    hpres.quasiMeasurePreserving.ae (infiniteJumps_holds lam hlam)
  set w : ℕ → (Coord → Instr 1) → ℝ := fun t ω => weight n b (phase t ω) ω (idx t ω) with hw
  have hgood : ∀ᵐ ω ∂coordLaw lam,
      (∀ᶠ N in atTop, readSum idx sgn w N ω = F lam n b (ξ, X, Function.curry ω)) ∧
        readSq idx sgn w ω = ENNReal.ofReal (Vsum n b (ξ, X, Function.curry ω)) := by
    filter_upwards [hae, hinf] with ω hω hωi
    have hinj : Function.Injective fun t => idx t ω := by
      intro s t h
      rcases lt_trichotomy s t with hlt | heq | hlt
      · exact absurd h (hexp.fresh t ω s hlt)
      · exact heq
      · exact absurd h.symm (hexp.fresh s ω t hlt)
    exact pointwise lam n b ξ X idx phase ω hinj hωi hω.1 hω.2
  have htr : ∀ G : (Site 1 → ℕ → Instr 1) → ℝ≥0∞, Measurable G →
      ∫⁻ ω, G (Function.curry ω) ∂coordLaw lam = ∫⁻ ins, G ins ∂insLaw lam :=
    fun G hG => hpres.lintegral_comp hG
  have hsq : ∫⁻ ω, readSq idx sgn w ω ∂coordLaw lam
      = ∫⁻ ins, ENNReal.ofReal (Vsum n b (ξ, X, ins)) ∂insLaw lam := by
    rw [← htr _ hVm.ennreal_ofReal]
    exact lintegral_congr_ae (hgood.mono fun ω h => h.2)
  have hmean : ∫ a, sgn a ∂instrLaw 1 lam = 0 := hSM lam hlam
  obtain ⟨S, -, hlim, -, -, hS⟩ := hF Coord (Instr 1) (instrLaw 1 lam) sgn abs_sgn_le hmean
    idx hexp hro w (fun t => measurable_weight n b _ _ (hphm t) (hexp.meas t))
    ⟨_, fun t ω => abs_weight_le n b _ ω _⟩
    (predictable_weight n b idx phase hro hph horder) (by rw [← coordLaw, hsq]; exact hfin)
  rw [← coordLaw] at hlim hS
  rw [← hsq, ← hS, ← htr _ (hFm.pow_const 2).ennreal_ofReal]
  refine lintegral_congr_ae ?_
  filter_upwards [hgood, hlim] with ω h hl
  have : S ω = F lam n b (ξ, X, Function.curry ω) :=
    tendsto_nhds_unique hl (tendsto_const_nhds.congr' (h.1.mono fun N hN => hN.symm))
  rw [this]

/-! ### All first states and additions -/

lemma measurable_sum_range {Ω : Type*} [MeasurableSpace Ω] (u : Ω → ℕ) (hu : Measurable u)
    (s : ℕ → Ω → ℤ) (hs : ∀ k, Measurable (s k)) :
    Measurable fun ω => ∑ k ∈ Finset.range (u ω), s k ω := by
  have h : Measurable fun q : Ω × ℕ => ∑ k ∈ Finset.range q.2, s k q.1 :=
    measurable_from_prod_countable_left fun N => by
      change Measurable fun ω => ∑ k ∈ Finset.range N, s k ω
      exact Finset.measurable_sum _ fun k _ => hs k
  exact h.comp (measurable_id.prodMk hu)

lemma measurable_F (lam : ℝ) (n : ℕ) (b : ℕ → ℝ) (hB : Basic (modelProcess lam)) :
    Measurable (F lam n b) := by
  refine Finset.measurable_sum _ fun j _ => Measurable.const_mul ?_ _
  have hsig : ∀ k, Measurable (modelSig n j k) := (hB n).2.2.1 j
  have hu : Measurable (modelU n j) := ((hB n).2.1 j).1
  refine Measurable.sub ?_ ?_
  · exact (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      (measurable_sum_range (modelU n j) hu (modelSig n j) hsig)
  · exact (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      (Finset.measurable_sum (Finset.range (mNat n j)) fun k _ => hsig k)

end SignRep

open SignRep in
/-- `eq:replacement`: the model has F7. -/
theorem signReplace_holds : SignReplace := by
  intro hF hUL hSM hRO lam hlam hB hint n b
  change Integrable (fun ω => F lam n b ω ^ 2) (sampleLaw lam n) ∧
    ∫ ω, F lam n b ω ^ 2 ∂sampleLaw lam n
      = ∑ j ∈ Finset.Icc 1 n, b j ^ 2 * ∫ ω, |(modelU n j ω : ℝ) - m n j| ∂sampleLaw lam n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [F]
  have := isProbabilityMeasure_instrLaw 1 lam le_rfl hlam
  have : IsProbabilityMeasure (sampleLaw lam n) := (hB n).1
  have : IsFiniteMeasure ((n : ℝ≥0∞)⁻¹ • Measure.count : Measure (dom n)) :=
    Measure.smul_finite _ (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hn))
  have : IsFiniteMeasure (addLaw n) := by
    unfold addLaw
    infer_instance
  have : IsFiniteMeasure (firstLaw lam n) := by
    refine ⟨?_⟩
    rw [firstLaw, Measure.finsetSum_apply]
    refine ENNReal.sum_lt_top.2 fun y _ => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have : IsProbabilityMeasure (insLaw lam) := by
    unfold insLaw
    infer_instance
  have hFm : Measurable (F lam n b) := measurable_F lam n b hB
  have hUm : ∀ j, Measurable (modelU n j) := fun j => ((hB n).2.1 j).1
  have hVm : Measurable (Vsum n b) := by
    refine Finset.measurable_sum _ fun j _ => Measurable.const_mul ?_ _
    exact (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hUm j)).sub_const _).norm
  have hVint : ∀ j ∈ Finset.Icc 1 n,
      Integrable (fun ω => b j ^ 2 * |(modelU n j ω : ℝ) - m n j|) (sampleLaw lam n) :=
    fun j hj => (((hint n j hj).sub (integrable_const _)).abs).const_mul _
  have hVi : Integrable (Vsum n b) (sampleLaw lam n) := integrable_finsetSum _ hVint
  have hsplit : ∀ G : Sample n → ℝ≥0∞, Measurable G →
      ∫⁻ ω, G ω ∂sampleLaw lam n
        = ∫⁻ ξ, ∫⁻ X, ∫⁻ ins, G (ξ, X, ins) ∂insLaw lam ∂addLaw n ∂firstLaw lam n := by
    intro G hG
    rw [sampleLaw, lintegral_prod _ hG.aemeasurable]
    refine lintegral_congr fun ξ => ?_
    exact lintegral_prod _ (hG.comp measurable_prodMk_left).aemeasurable
  have hVfin : ∫⁻ ω, ENNReal.ofReal (Vsum n b ω) ∂sampleLaw lam n ≠ ⊤ :=
    hVi.lintegral_lt_top.ne
  have hmain : ∫⁻ ω, ENNReal.ofReal (F lam n b ω ^ 2) ∂sampleLaw lam n
      = ∫⁻ ω, ENNReal.ofReal (Vsum n b ω) ∂sampleLaw lam n := by
    rw [hsplit _ (hFm.pow_const 2).ennreal_ofReal, hsplit _ hVm.ennreal_ofReal]
    rw [hsplit _ hVm.ennreal_ofReal] at hVfin
    have hm2 : Measurable fun q : (dom n → Bool) × (Fin n → dom n) =>
        ∫⁻ ins, ENNReal.ofReal (Vsum n b (q.1, q.2, ins)) ∂insLaw lam :=
      Measurable.lintegral_prod_right' (ν := insLaw lam)
        (f := fun r : ((dom n → Bool) × (Fin n → dom n)) × (Site 1 → ℕ → Instr 1) =>
          ENNReal.ofReal (Vsum n b (r.1.1, r.1.2, r.2)))
        (hVm.comp (measurable_fst.fst.prodMk
          (measurable_fst.snd.prodMk measurable_snd))).ennreal_ofReal
    have hm1 : Measurable fun ξ : dom n → Bool =>
        ∫⁻ X, ∫⁻ ins, ENNReal.ofReal (Vsum n b (ξ, X, ins)) ∂insLaw lam ∂addLaw n :=
      Measurable.lintegral_prod_right' (ν := addLaw n) hm2
    refine lintegral_congr_ae ?_
    filter_upwards [ae_lt_top hm1 hVfin] with ξ hξ
    refine lintegral_congr_ae ?_
    filter_upwards [ae_lt_top (hm2.comp (measurable_prodMk_left (x := ξ))) hξ.ne] with X hX
    have hmk : Measurable fun ins : Site 1 → ℕ → Instr 1 => ((ξ, X, ins) : Sample n) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    exact fixed hF hUL hSM hRO lam hlam n b ξ X (hFm.comp hmk) (hVm.comp hmk) hX.ne
  have hFi : Integrable (fun ω => F lam n b ω ^ 2) (sampleLaw lam n) := by
    refine ⟨(hFm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _), hmain]
    exact hVfin.lt_top
  refine ⟨hFi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _)
      (hFm.pow_const 2).aestronglyMeasurable, hmain,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => Vsum_nonneg n b ω)
      hVm.aestronglyMeasurable]
  unfold Vsum
  rw [integral_finsetSum _ hVint]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

end ArwInterface
