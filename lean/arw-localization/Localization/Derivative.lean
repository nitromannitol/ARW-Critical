/-
The derivative in the Poisson mean, integrated (`localization.tex`, l.640-649).

With the mass balance, the mean of `u_V(x)` is a function of the means of the counts, and its
derivative in the common mean of the sites outside `W` is the sum of `H_i(x)` over these sites.
-/
import Localization.Visits

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity Filter
open scoped NNReal ENNReal Classical Topology Nat

namespace ArwLocalization

variable {d : ℕ} {lam : ℝ} {V : Finset (Site d)}

/-! ### The Green function -/

lemma summable_green (hd : 1 ≤ d) (hlam : 0 < lam) (i x : V) :
    Summable (fun n => ((net d lam V).P ^ n) i x) := by
  obtain ⟨C, hC⟩ := bddAbove_powers hd hlam i x
  refine summable_of_sum_range_le (c := C) (fun n => pow_entry_nonneg hd hlam _ _ _) fun n => ?_
  have := hC ⟨n, rfl⟩
  simpa [Matrix.sum_apply] using this

lemma green_step (hd : 1 ≤ d) (hlam : 0 < lam) (y x : V) :
    green d lam V y x = (if y = x then 1 else 0)
      + ∑ z, (net d lam V).P y z * green d lam V z x := by
  unfold green
  rw [(summable_green hd hlam y x).tsum_eq_zero_add, pow_zero, Matrix.one_apply]
  congr 1
  simp only [pow_succ', Matrix.mul_apply]
  rw [Summable.tsum_finsetSum fun z _ => (summable_green hd hlam z x).mul_left _]
  simp only [tsum_mul_left]

/-- The mass balance solved by the Green function. -/
lemma hJumps_green (hd : 1 ≤ d) (hlam : 0 < lam) (hV : Visits) {μ : Fn d V}
    (hμ : InCone (net d lam V) Finset.univ μ) (hmass : μ (fun _ => 1) = 1) (i x : V) :
    hJumps d lam V i x μ = green d lam V i x
      - ∑ z, (addOp d lam V i μ (occAt d V z) - μ (occAt d V z)) * green d lam V z x := by
  set H : V → ℝ := fun z => hJumps d lam V i z μ with hH
  set P := (net d lam V).P with hP
  have bal : ∀ z, H z - ∑ y, H y * P y z = (if z = i then 1 else 0)
      - (addOp d lam V i μ (occAt d V z) - μ (occAt d V z)) := fun z => by
    have := (hV d lam hd hlam V μ hμ i).2 z
    rwa [hmass] at this
  have left : ∑ z, (H z - ∑ y, H y * P y z) * green d lam V z x = H x := by
    have e : ∑ z, (∑ y, H y * P y z) * green d lam V z x
        = ∑ y, H y * (green d lam V y x - if y = x then 1 else 0) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [green_step hd hlam y x, add_sub_cancel_left, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by rw [hP]; ring
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [e]
    simp [mul_sub, Finset.sum_sub_distrib]
  change H x = _
  rw [← left]
  simp only [bal, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ### Sums over the counts -/

/-- Products of a summable nonnegative sequence are summable over all tuples. -/
lemma summable_tuple {ι : Type*} [Fintype ι] (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n) (hb : Summable b) :
    Summable (fun h : ι → ℕ => ∏ i, b (h i)) := by
  set μ : Measure ℕ := Measure.sum fun n => ENNReal.ofReal (b n) • Measure.dirac n with hμ
  have single : ∀ n, μ {n} = ENNReal.ofReal (b n) := fun n => by
    rw [hμ, Measure.sum_smul_dirac_singleton]
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact hb.tsum_ofReal_lt_top
  have total : ∑' h : ι → ℕ, Measure.pi (fun _ => μ) {h} ≠ ⊤ := by
    rw [← measure_iUnion (fun a b hab => Set.disjoint_singleton.2 hab)
      (fun _ => MeasurableSet.singleton _)]
    exact measure_ne_top _ _
  refine (ENNReal.summable_toReal total).congr fun h => ?_
  rw [Measure.pi_singleton, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [single, ENNReal.toReal_ofReal (hb0 _)]

/-- The Poisson weight, for any real mean. -/
noncomputable def pw (q : ℝ) (k : ℕ) : ℝ := Real.exp (-q) * q ^ k / k !

/-- Its derivative in the mean. -/
noncomputable def pw' (q : ℝ) (k : ℕ) : ℝ := (if k = 0 then 0 else pw q (k - 1)) - pw q k

lemma hasDerivAt_pw (q : ℝ) (k : ℕ) : HasDerivAt (fun q => pw q k) (pw' q k) q := by
  have he : HasDerivAt (fun q : ℝ => Real.exp (-q)) (-Real.exp (-q)) q := by
    simpa using (hasDerivAt_neg q).exp
  have h := (he.mul (hasDerivAt_pow k q)).div_const (k ! : ℝ)
  refine h.congr_deriv ?_
  cases k with
  | zero => simp [pw', pw]
  | succ m =>
    have h1 : (m ! : ℝ) ≠ 0 := by positivity
    have h2 : ((m : ℝ) + 1) ≠ 0 := by positivity
    simp only [pw', pw, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-- A summable bound for the weight and its derivative, for means of size at most `R`. -/
noncomputable def pb (R : ℝ) (k : ℕ) : ℝ :=
  Real.exp R * (R ^ k / k ! + if k = 0 then 0 else R ^ (k - 1) / (k - 1)!)

lemma summable_pb (R : ℝ) : Summable (pb R) := by
  refine ((Real.summable_pow_div_factorial R).add ?_).mul_left _
  refine (summable_nat_add_iff 1).1 ?_
  simpa using Real.summable_pow_div_factorial R

lemma pw_bounds {q R : ℝ} (hq : |q| ≤ R) (k : ℕ) : |pw q k| ≤ pb R k ∧ |pw' q k| ≤ pb R k := by
  have hR : 0 ≤ R := (abs_nonneg q).trans hq
  have one : ∀ m : ℕ, |pw q m| ≤ Real.exp R * (R ^ m / m !) := fun m => by
    rw [pw, abs_div, abs_mul, Real.abs_exp, abs_pow, Nat.abs_cast, mul_div_assoc]
    refine mul_le_mul (Real.exp_le_exp.2 ((neg_le_abs q).trans hq)) ?_ (by positivity)
      (by positivity)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg q) hq m) (by positivity)
  have n0 : ∀ m : ℕ, 0 ≤ Real.exp R * (R ^ m / m !) := fun m => by positivity
  unfold pb pw'
  rw [mul_add]
  cases k with
  | zero =>
    simp only [ite_true, mul_zero, add_zero, zero_sub, abs_neg]
    exact ⟨one 0, one 0⟩
  | succ m =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    refine ⟨(one _).trans (le_add_of_nonneg_right (n0 _)), (abs_sub _ _).trans ?_⟩
    rw [add_comm (Real.exp R * _)]
    exact add_le_add (one m) (one (m + 1))

/-- The value of `g` after stabilizing the counts `h`. -/
noncomputable def cnt (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (g : Conf V → ℝ) (h : V → ℕ) : ℝ :=
  stab (net d lam V) Finset.univ g (fun i => some (h i))

/-- The mean of `g` as a series in the means of the counts. -/
noncomputable def ser (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (g : Conf V → ℝ) (q : V → ℝ) : ℝ :=
  ∑' h : V → ℕ, cnt d lam V g h * ∏ i, pw (q i) (h i)

/-- `g` takes its values in `[0, 1]`. -/
def Unit01 (g : Conf V → ℝ) : Prop := ∀ η, 0 ≤ g η ∧ g η ≤ 1

lemma unit01_stab (hN : Admissible (net d lam V)) {g : Conf V → ℝ} (hg : Unit01 g) :
    Unit01 (stab (net d lam V) Finset.univ g) := fun η =>
  ⟨stab_nonneg hN (fun ζ _ => (hg ζ).1) η,
    (stab_mono hN (fun ζ _ => (hg ζ).2) η).trans_eq (stab_const hN _ _)⟩

lemma abs_cnt (hN : Admissible (net d lam V)) {g : Conf V → ℝ} (hg : Unit01 g) (h : V → ℕ) :
    |cnt d lam V g h| ≤ 1 := by
  have := unit01_stab hN hg (fun i => some (h i))
  exact abs_le.2 ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans this.1, this.2⟩

lemma muP_eq_ser (hN : Admissible (net d lam V)) {g : Conf V → ℝ} (hg : Unit01 g)
    (q : V → ℝ≥0) : muP d lam V q g = ser d lam V g (fun i => q i) := by
  unfold muP ser
  have int : Integrable (cnt d lam V g) (Measure.pi fun i => poissonMeasure (q i)) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Eventually.of_forall fun h => abs_cnt hN hg h)
  change ∫ h, cnt d lam V g h ∂_ = _
  rw [integral_countable int]
  refine tsum_congr fun h => ?_
  rw [smul_eq_mul, mul_comm, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← measureReal_def, poissonMeasure_real_singleton, pw]

/-! ### The derivative -/

lemma summable_ser {a : (V → ℕ) → ℝ} {R : ℝ} (hR : 0 ≤ R) (ha : ∀ h, |a h| ≤ ∏ i, pb R (h i)) :
    Summable a :=
  .of_norm_bounded (summable_tuple (pb R) (fun n => by unfold pb; positivity) (summable_pb R)) ha

/-- One coordinate: the derivative adds one particle there. -/
lemma tsum_shift (hN : Admissible (net d lam V)) {g : Conf V → ℝ} (hg : Unit01 g)
    {q : V → ℝ} {R : ℝ} (hq : ∀ i, |q i| ≤ R) (i : V) :
    ∑' h : V → ℕ, cnt d lam V g h * ((∏ j ∈ Finset.univ.erase i, pw (q j) (h j)) * pw' (q i) (h i))
      = ser d lam V (fun η => stab (net d lam V) Finset.univ g (addParticle η i)) q
        - ser d lam V g q := by
  have hR : 0 ≤ R := (abs_nonneg _).trans (hq i)
  set rest : (V → ℕ) → ℝ := fun h => ∏ j ∈ Finset.univ.erase i, pw (q j) (h j) with hrest
  set low : (V → ℕ) → ℝ := fun h => if h i = 0 then 0 else pw (q i) (h i - 1) with hlow
  have split : ∀ h : V → ℕ, ∏ j, pw (q j) (h j) = rest h * pw (q i) (h i) := fun h =>
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  have bound : ∀ (a : (V → ℕ) → ℝ), (∀ h, |a h| ≤ pb R (h i)) → ∀ h,
      |cnt d lam V g h * (rest h * a h)| ≤ ∏ j, pb R (h j) := by
    intro a ha h
    rw [abs_mul, abs_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    refine (mul_le_of_le_one_left (by positivity) (abs_cnt hN hg h)).trans ?_
    refine mul_le_mul ?_ (ha h) (abs_nonneg _)
      (Finset.prod_nonneg fun j _ => (abs_nonneg _).trans (pw_bounds (hq j) _).1)
    rw [hrest, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => (pw_bounds (hq j) _).1
  have S1 : Summable fun h => cnt d lam V g h * (rest h * low h) := by
    refine summable_ser hR (bound low fun h => ?_)
    have e : low h = pw' (q i) (h i) + pw (q i) (h i) := by simp [hlow, pw']
    rw [hlow]
    dsimp only
    split
    · simpa using (abs_nonneg _).trans (pw_bounds (hq i) (h i)).1
    next hk =>
      unfold pb
      rw [ite_eq_right hk, mul_add]
      refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [pw, abs_div, abs_mul, Real.abs_exp, abs_pow, Nat.abs_cast, mul_div_assoc]
      refine mul_le_mul (Real.exp_le_exp.2 ((neg_le_abs _).trans (hq i))) ?_ (by positivity)
        (by positivity)
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hq i) _) (by positivity)
  have S2 : Summable fun h => cnt d lam V g h * (rest h * pw (q i) (h i)) :=
    summable_ser hR (bound _ fun h => (pw_bounds (hq i) _).1)
  have e : (fun h => cnt d lam V g h * (rest h * pw' (q i) (h i)))
      = fun h => cnt d lam V g h * (rest h * low h)
        - cnt d lam V g h * (rest h * pw (q i) (h i)) := by
    funext h
    simp only [hlow, pw']
    ring
  change ∑' h, cnt d lam V g h * (rest h * pw' (q i) (h i)) = _
  rw [e, S1.tsum_sub S2]
  congr 1
  swap
  · exact tsum_congr fun h => by rw [split]
  set up : (V → ℕ) → (V → ℕ) := fun k => Function.update k i (k i + 1) with hup
  have inj : Function.Injective up := by
    intro a b hab
    funext j
    have := congrFun hab j
    by_cases hj : j = i
    · subst hj; simpa [hup] using this
    · simpa [hup, Function.update_of_ne hj] using this
  have supp : Function.support (fun h => cnt d lam V g h * (rest h * low h)) ⊆ Set.range up := by
    intro h hh
    have h0 : h i ≠ 0 := fun h0 => hh (by simp [hlow, h0])
    refine ⟨Function.update h i (h i - 1), ?_⟩
    simp only [hup, Function.update_self, Function.update_idem]
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0), Function.update_eq_self]
  rw [← inj.tsum_eq supp]
  refine tsum_congr fun k => ?_
  have c : cnt d lam V g (up k)
      = cnt d lam V (fun η => stab (net d lam V) Finset.univ g (addParticle η i)) k := by
    have add : addParticle (fun j => some (k j)) i = fun j => some (up k j) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [addParticle, hup, arrive]
      · simp [addParticle, hup, Function.update_of_ne hj]
    unfold cnt
    rw [← add]
    exact congrFun (stab_addParticle hN i g) _
  have r : rest (up k) = rest k := Finset.prod_congr rfl fun j hj => by
    simp [hup, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have l : low (up k) = pw (q i) (k i) := by simp [hlow, hup]
  rw [c, r, l, split]

/-- The means: `p` on `W`, `t` elsewhere. -/
noncomputable def mt (V W : Finset (Site d)) (p t : ℝ) : V → ℝ :=
  fun i => if (i : Site d) ∈ W then p else t

lemma hasDerivAt_ser (hN : Admissible (net d lam V)) {g : Conf V → ℝ} (hg : Unit01 g)
    (W : Finset (Site d)) {p R t : ℝ} (hp : |p| ≤ R) (ht : |t| < R) :
    HasDerivAt (fun t => ser d lam V g (mt V W p t))
      (∑ i ∈ Finset.univ.filter (fun i : V => (i : Site d) ∉ W),
        (ser d lam V (fun η => stab (net d lam V) Finset.univ g (addParticle η i)) (mt V W p t)
          - ser d lam V g (mt V W p t))) t := by
  have hR : 0 ≤ R := (abs_nonneg p).trans hp
  have hm : ∀ s ∈ Set.Ioo (-R) R, ∀ i, |mt V W p s i| ≤ R := fun s hs i => by
    unfold mt
    split
    exacts [hp, (abs_lt.2 hs).le]
  set term : V → (V → ℕ) → ℝ → ℝ := fun i h s => cnt d lam V g h *
    ((∏ j ∈ Finset.univ.erase i, pw (mt V W p s j) (h j))
      * (if (i : Site d) ∈ W then 0 else pw' s (h i))) with hterm
  have bound : ∀ i h, ∀ s ∈ Set.Ioo (-R) R, |term i h s| ≤ ∏ j, pb R (h j) := by
    intro i h s hs
    rw [hterm]
    dsimp only
    rw [abs_mul, abs_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    refine (mul_le_of_le_one_left (by positivity) (abs_cnt hN hg h)).trans ?_
    refine mul_le_mul ?_ ?_ (abs_nonneg _)
      (Finset.prod_nonneg fun j _ => (abs_nonneg _).trans (pw_bounds (hm s hs j) _).1)
    · rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => (pw_bounds (hm s hs j) _).1
    · split
      · simpa using (abs_nonneg _).trans (pw_bounds (hm s hs i) (h i)).1
      · exact (pw_bounds (abs_lt.2 hs).le _).2
  have each : ∀ h, ∀ s ∈ Set.Ioo (-R) R,
      HasDerivAt (fun s => cnt d lam V g h * ∏ i, pw (mt V W p s i) (h i))
        (∑ i, term i h s) s := by
    intro h s _
    have one : ∀ i ∈ (Finset.univ : Finset V),
        HasDerivAt (fun s => pw (mt V W p s i) (h i))
          (if (i : Site d) ∈ W then 0 else pw' s (h i)) s := by
      intro i _
      unfold mt
      split
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_pw _ _
    have := (HasDerivAt.fun_finsetProd one).const_mul (cnt d lam V g h)
    refine this.congr_deriv ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hterm, smul_eq_mul]
  have tI : t ∈ Set.Ioo (-R) R := abs_lt.1 ht
  have hder := hasDerivAt_tsum_of_isPreconnected
    (u := fun h : V → ℕ => (Fintype.card V : ℝ) * ∏ j, pb R (h j))
    ((summable_tuple (pb R) (fun n => by unfold pb; positivity) (summable_pb R)).mul_left _)
    isOpen_Ioo isPreconnected_Ioo each
    (fun h s hs => by
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => bound i h s hs).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    tI (summable_ser hR fun h => by
      rw [abs_mul, Finset.abs_prod]
      refine (mul_le_of_le_one_left (by positivity) (abs_cnt hN hg h)).trans ?_
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => (pw_bounds (hm t tI j) _).1)
    tI
  refine hder.congr_deriv ?_
  rw [Summable.tsum_finsetSum fun i _ => summable_ser hR fun h => bound i h t tI,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (i : Site d) ∈ W
  · simp [hterm, hi]
  · rw [ite_eq_left hi, ← tsum_shift hN hg (hm t tI) i]
    refine tsum_congr fun h => ?_
    have e : mt V W p t i = t := ite_eq_right hi
    simp only [hterm, ite_eq_right hi, e]

/-! ### The theorem -/

/-- The derivative in the Poisson mean, integrated (l.640-649). -/
theorem Derivative_holds : Derivative := by
  intro hB hV hP d lam hd hlam V W p x M hM0 hM
  have hN : Admissible (net d lam V) := gridAdmissible d hd lam hlam V
  have occ01 : ∀ y : V, Unit01 (occAt d V y) := fun y η => by
    unfold occAt; split <;> norm_num
  -- the mean of `u_V(x)` when the mean outside `W` is `t`
  set f : ℝ → ℝ := fun t => ∑ y : V,
    (mt V W p t y - ser d lam V (occAt d V y) (mt V W p t)) * green d lam V y x with hf
  have value : ∀ (q : Site d → ℝ≥0) (t : ℝ), (∀ v : V, (q v : ℝ) = mt V W p t v) →
      ∫ ω, uV d V ω x ∂stackP d lam q = f t := by
    intro q t hq
    rw [(hB d lam hd hlam V q x).2]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [muP_eq_ser hN (occ01 y), funext hq, hq y]
  have h1 : ∫ ω, uV d V ω x ∂stackP d lam (fun y => if y ∈ V then p else 0) = f p := by
    refine value _ _ fun v => ?_
    simp [mt, v.2]
  have h0 : ∫ ω, uV d V ω x ∂stackP d lam (fun y => if y ∈ W then p else 0) = f 0 := by
    refine value _ _ fun v => ?_
    unfold mt
    split <;> simp
  set R : ℝ := (p : ℝ) + 1 with hR
  have pR : |(p : ℝ)| ≤ R := by rw [NNReal.abs_eq]; linarith
  set U := Finset.univ.filter (fun i : V => (i : Site d) ∉ W) with hU
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) p, HasDerivAt f (∑ y : V,
      ((if (y : Site d) ∈ W then 0 else 1) - ∑ i ∈ U,
        (ser d lam V (fun η => stab (net d lam V) Finset.univ (occAt d V y) (addParticle η i))
            (mt V W p t) - ser d lam V (occAt d V y) (mt V W p t))) * green d lam V y x) t := by
    intro t ht
    have tR : |t| < R := by rw [abs_of_nonneg ht.1, hR]; linarith [ht.2]
    refine HasDerivAt.fun_sum fun y _ => (HasDerivAt.sub ?_
      (hasDerivAt_ser hN (occ01 y) W pR tR)).mul_const _
    unfold mt
    split
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id' _
  have le : ∀ t ∈ Set.Icc (0 : ℝ) p, deriv f t ≤ U.card * M := by
    intro t ht
    set q : V → ℝ≥0 := fun v => if (v : Site d) ∈ W then p else t.toNNReal with hq
    have qt : (fun v => (q v : ℝ)) = mt V W p t := by
      funext v
      simp only [hq, mt]
      split
      · rfl
      · exact Real.coe_toNNReal _ ht.1
    have cone := hP d lam hd hlam V q
    have tp : t.toNNReal ≤ p := Real.toNNReal_le_iff_le_coe.2 ht.2
    have mu : ∀ g : Conf V → ℝ, Unit01 g → ser d lam V g (mt V W p t) = muP d lam V q g :=
      fun g hg => by rw [muP_eq_ser hN hg, qt]
    have add : ∀ (i y : V),
        ser d lam V (fun η => stab (net d lam V) Finset.univ (occAt d V y) (addParticle η i))
          (mt V W p t) = addOp d lam V i (muP d lam V q) (occAt d V y) := fun i y =>
      mu _ fun η => unit01_stab hN (occ01 y) _
    have D : deriv f t = ∑ i ∈ U, hJumps d lam V i x (muP d lam V q) := by
      rw [(hder t ht).deriv]
      have H : ∀ i, hJumps d lam V i x (muP d lam V q) = green d lam V i x
          - ∑ z, (addOp d lam V i (muP d lam V q) (occAt d V z) - muP d lam V q (occAt d V z))
              * green d lam V z x := fun i =>
        hJumps_green hd hlam hV cone.1 cone.2 i x
      simp only [H, add, mu _ (occ01 _), sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [hU, Finset.sum_filter]
        exact Finset.sum_congr rfl fun y _ => by
          by_cases hy : (y : Site d) ∈ W <;> simp [hy]
      · simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        congr 1
        exact Finset.sum_comm
    rw [D, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
    exact hM _ tp i (Finset.mem_filter.1 hi).2
  have mvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc (0 : ℝ) p)
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => le t (interior_subset ht)) 0 (Set.left_mem_Icc.2 p.2) p
    (Set.right_mem_Icc.2 p.2) p.2
  rw [h1, h0]
  refine mvt.trans ?_
  rw [sub_zero, mul_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hM0) p.2
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)

end ArwLocalization
