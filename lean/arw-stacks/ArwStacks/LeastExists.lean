/-
Least supersolutions exist almost surely.

By the strong law in both directions of each stack, `arr y = y P + o(|y|)`. The three sets of supersolutions are
closed under the pointwise minimum. Transience gives one supersolution `⌈n x⌉`, where `x (I - P) = 1`, and a
lower bound for all supersolutions below it.
-/
import ArwStacks.LeastSolves
import ArwStacks.PopStops

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Classical Matrix

namespace ArwStacks

universe u v

namespace Least

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

/-- The number of letters with head `j` among those at the indices `1, ..., n` at `i`. -/
noncomputable def Np (e : Dirs A) (i j : V) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, if net.head i (e i ((m : ℤ) + 1)) = some j then 1 else 0

omit [Fintype V] in
lemma ae_tendsto_pos (i j : V) :
    ∀ᵐ e ∂net.dirLaw, Tendsto (fun n : ℕ => Np net e i j n / n) atTop (𝓝 (net.P i j)) := by
  set μ : Measure (ℤ → A i) := Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure with hμ
  set f : A i → ℝ := fun a => if net.head i a = some j then 1 else 0 with hf
  have hfm : Measurable f := measurable_of_finite f
  set X : ℕ → (ℤ → A i) → ℝ := fun m s => f (s ((m : ℤ) + 1)) with hX
  have hXm : ∀ m, Measurable (X m) := fun m => hfm.comp (measurable_pi_apply _)
  have hmap : ∀ m, μ.map (X m) = (net.p i).toMeasure.map f := by
    intro m
    have h := measurePreserving_eval_infinitePi (fun _ : ℤ => (net.p i).toMeasure) ((m : ℤ) + 1)
    rw [← h.map_eq, Measure.map_map hfm h.measurable]
    rfl
  have hint : Integrable (X 0) μ := by
    refine Integrable.of_bound (hXm 0).aestronglyMeasurable 1 (ae_of_all _ fun s => ?_)
    simp only [hX, hf]
    split_ifs <;> simp
  have hind : iIndepFun (fun (l : ℤ) (s : ℤ → A i) => f (s l)) μ :=
    iIndepFun_infinitePi (P := fun _ : ℤ => (net.p i).toMeasure) (X := fun _ => f) fun _ => hfm
  have hinj : Function.Injective fun m : ℕ => (m : ℤ) + 1 := fun a b h => by simpa using h
  have hpair : Pairwise (Function.onFun (fun a b => IndepFun a b μ) X) := fun a b hab =>
    (hind.precomp hinj).indepFun hab
  have hident : ∀ m, IdentDistrib (X m) (X 0) μ μ := fun m =>
    ⟨(hXm m).aemeasurable, (hXm 0).aemeasurable, by rw [hmap, hmap]⟩
  have hmean : ∫ s, X 0 s ∂μ = net.P i j := by
    have h1 : ∫ s, X 0 s ∂μ = ∫ x, x ∂μ.map (X 0) :=
      (integral_map (hXm 0).aemeasurable aestronglyMeasurable_id).symm
    have h2 : ∫ x, x ∂(net.p i).toMeasure.map f = ∫ a, f a ∂(net.p i).toMeasure :=
      integral_map hfm.aemeasurable aestronglyMeasurable_id
    rw [h1, hmap, h2, PMF.integral_eq_sum]
    simp [Net.P, hf]
  have h := strong_law_ae_real X hint hpair hident
  rw [hmean] at h
  have hmp := measurePreserving_eval_infinitePi
    (fun i => Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure) i
  exact hmp.quasiMeasurePreserving.ae h

omit [Fintype V] [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma count_pos (e : Dirs A) (i j : V) (n : ℕ) :
    (count (e i) {a | net.head i a = some j} (n : ℤ) : ℝ) = Np net e i j n := by
  induction n with
  | zero => simp [Np, Compare.count_zero]
  | succ n ih =>
    have h := Compare.count_succ (e i) {a | net.head i a = some j} (n : ℤ)
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    simp only [Set.mem_ofPred_eq, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero] at h'
    unfold Np at ih ⊢
    rw [Finset.sum_range_succ, Nat.cast_add_one, h', ih]

/-- Both frequencies converge. -/
def Freq (e : Dirs A) : Prop :=
  ∀ i j, Tendsto (fun n : ℕ => Stops.N net e i j n / n) atTop (𝓝 (net.P i j)) ∧
    Tendsto (fun n : ℕ => Np net e i j n / n) atTop (𝓝 (net.P i j))

lemma ae_freq : ∀ᵐ e ∂net.dirLaw, Freq net e := by
  unfold Freq
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  exact fun j => (Stops.ae_tendsto net i j).and (ae_tendsto_pos net i j)

/-- `arr y` is `y P` up to a small linear error. -/
lemma arr_bound {e : Dirs A} (he : Freq net e) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (y : V → ℤ) (j : V),
      |(net.arr e y j : ℝ) - ∑ i, (y i : ℝ) * net.P i j| ≤ c + ε * ∑ i, |(y i : ℝ)| := by
  have key : ∀ i j, ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℤ,
      |(count (e i) {a | net.head i a = some j} l : ℝ) - l * net.P i j| ≤ C + ε * |(l : ℝ)| := by
    intro i j
    obtain ⟨C1, h1, H1⟩ := Stops.linear_bound (he i j).1 hε
    obtain ⟨C2, h2, H2⟩ := Stops.linear_bound (he i j).2 hε
    refine ⟨C1 + C2, add_nonneg h1 h2, fun l => ?_⟩
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg l
    · rw [count_pos, Int.cast_natCast, Nat.abs_cast]
      exact (H2 n).trans (by linarith)
    · rw [Stops.count_eq, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast,
        show -Stops.N net e i j n - -(n : ℝ) * net.P i j = -(Stops.N net e i j n - n * net.P i j) by
          ring, abs_neg]
      exact (H1 n).trans (by linarith)
  choose C hC0 hC using key
  refine ⟨∑ i, ∑ j, C i j,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC0 i j, fun y j => ?_⟩
  have e1 : (net.arr e y j : ℝ) - ∑ i, (y i : ℝ) * net.P i j
      = ∑ i, ((count (e i) {a | net.head i a = some j} (y i) : ℝ) - y i * net.P i j) := by
    rw [Finset.sum_sub_distrib]
    simp [Net.arr]
  rw [e1, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (hC i j (y i)).trans (add_le_add ?_ le_rfl)
  exact Finset.single_le_sum (f := fun j => C i j) (fun j _ => hC0 i j) (Finset.mem_univ j)

omit [Fintype V] [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma P_nonneg (i j : V) : 0 ≤ net.P i j := by
  simp only [Net.P, Matrix.of_apply]
  exact Finset.sum_nonneg fun a _ => by split_ifs <;> simp

omit [Fintype V] [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma P_le_one (i j : V) : net.P i j ≤ 1 := by
  have h1 : ∑ a, (net.p i a).toReal = 1 := by
    have h2 : ∑ a, net.p i a = 1 := by
      rw [← (net.p i).tsum_coe]
      exact (tsum_eq_sum fun a ha => absurd (Finset.mem_univ a) ha).symm
    rw [← ENNReal.toReal_sum fun a _ => (net.p i).apply_ne_top a, h2, ENNReal.toReal_one]
  simp only [Net.P, Matrix.of_apply]
  refine (Finset.sum_le_sum fun a _ => ?_).trans_eq h1
  split_ifs <;> simp

lemma green_nonneg (h : net.Transient) (i j : V) : 0 ≤ (1 - net.P)⁻¹ i j := by
  set G : Matrix V V ℝ := (1 - net.P)⁻¹ with hG
  have hinv : (1 - net.P) * G = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (Stops.det_ne_zero net h))
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, net.P ^ k = (1 - net.P ^ n) * G := by
    intro n
    rw [← geom_sum_mul_neg, Matrix.mul_assoc, hinv, Matrix.mul_one]
  have hpow : ∀ (k : ℕ) (a b : V), 0 ≤ (net.P ^ k) a b := by
    intro k
    induction k with
    | zero => intro a b; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ k ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun c _ => mul_nonneg (ih a c) (P_nonneg net c b)
  have hlim : Tendsto (fun n : ℕ => ((1 - net.P ^ n) * G) i j) atTop (𝓝 (G i j)) := by
    have hc : Continuous fun M : Matrix V V ℝ => ((1 - M) * G) i j :=
      ((continuous_const.sub continuous_id).matrix_mul continuous_const).matrix_elem i j
    have := (hc.tendsto 0).comp h
    simpa [Function.comp_def] using this
  refine ge_of_tendsto' hlim fun n => ?_
  rw [← hsum, Matrix.sum_apply]
  exact Finset.sum_nonneg fun k _ => hpow k i j

omit [DecidableEq V] in
/-- A set of integer vectors which is closed under the minimum, not empty and bounded below has a least
element. -/
lemma exists_isLeast {S : Set (V → ℤ)} (hne : S.Nonempty) (hinf : ∀ z ∈ S, ∀ w ∈ S, z ⊓ w ∈ S)
    (B : ℤ) (hB : ∀ z ∈ S, ∀ i, B ≤ z i) : ∃ z, IsLeast S z := by
  obtain ⟨m, ⟨z, hz, hzm⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun m => ∃ z ∈ S, ∑ i, z i = m)
    ⟨∑ _i : V, B, fun m ⟨z, hz, h⟩ => h ▸ Finset.sum_le_sum fun i _ => hB z hz i⟩
    (let ⟨z, hz⟩ := hne; ⟨_, z, hz, rfl⟩)
  refine ⟨z, hz, fun w hw i => ?_⟩
  have h1 := hmin _ ⟨z ⊓ w, hinf z hz w hw, rfl⟩
  have h2 : ∀ j, (z ⊓ w) j ≤ z j := fun j => min_le_left _ _
  have h3 : ∑ j, (z ⊓ w) j = ∑ j, z j :=
    le_antisymm (Finset.sum_le_sum fun j _ => h2 j) (hzm ▸ h1)
  have h4 := (Finset.sum_eq_sum_iff_of_le fun j _ => h2 j).1 h3 i (Finset.mem_univ _)
  exact h4 ▸ min_le_right _ _

/-- Supersolutions of `z = t + arr (f z)`, for `f` monotone and within one of the identity. -/
lemma least_of_freq (h : net.Transient) {e : Dirs A} (he : Freq net e) (t : V → ℤ)
    (f : (V → ℤ) → V → ℤ) (hf : Monotone f) (hf1 : ∀ z i, |f z i - z i| ≤ 1) :
    ∃ z, IsLeast {z | ∀ j, t j + net.arr e (f z) j ≤ z j} z := by
  set G : Matrix V V ℝ := (1 - net.P)⁻¹ with hG
  have hG0 : ∀ i j, 0 ≤ G i j := green_nonneg net h
  have hunit : IsUnit (1 - net.P).det := isUnit_iff_ne_zero.2 (Stops.det_ne_zero net h)
  set x : V → ℝ := (fun _ => 1) ᵥ* G with hx
  have hx0 : ∀ i, 0 ≤ x i := fun i => Finset.sum_nonneg fun j _ => by
    rw [one_mul]
    exact hG0 j i
  have hxP : ∀ j, ∑ i, x i * net.P i j = x j - 1 := by
    intro j
    have h1 : x ᵥ* (1 - net.P) = fun _ => 1 := by
      rw [hx, Matrix.vecMul_vecMul, hG, Matrix.nonsing_inv_mul _ hunit, Matrix.vecMul_one]
    have h2 := congrFun h1 j
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply] at h2
    change x j - ∑ i, x i * net.P i j = 1 at h2
    linarith
  set d : ℝ := (Fintype.card V : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set X : ℝ := ∑ i, x i with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun i _ => hx0 i
  set M : ℝ := ∑ i, ∑ j, G j i with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hG0 j i
  set ε : ℝ := 1 / (2 * (X + M + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεX : ε * X ≤ 1 / 2 := by
    rw [hε, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have hεM : ε * M ≤ 1 / 2 := by
    rw [hε, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨c, hc0, hc⟩ := arr_bound net he hε0
  set T : ℝ := ∑ j, |(t j : ℝ)| with hT
  have htT : ∀ j, |(t j : ℝ)| ≤ T := fun j =>
    Finset.single_le_sum (f := fun j => |(t j : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  -- one large supersolution
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * (T + 2 * d + c + ε * (2 * d)))
  set up : V → ℤ := fun i => ⌈(n : ℝ) * x i⌉ with hup
  have hsum2 : ∀ y : V → ℤ, (∀ i, |(y i : ℝ) - n * x i| ≤ 2) → ∀ j,
      (t j : ℝ) + net.arr e y j ≤ n * x j := by
    intro y hy j
    have h1 := (abs_le.1 (hc y j)).2
    have h2 : ∑ i, (y i : ℝ) * net.P i j ≤ n * (x j - 1) + 2 * d := by
      calc ∑ i, (y i : ℝ) * net.P i j ≤ ∑ i, ((n : ℝ) * (x i * net.P i j) + 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h3 := (abs_le.1 (hy i)).2
            have h4 := P_nonneg net i j
            have h5 := P_le_one net i j
            nlinarith
        _ = n * (x j - 1) + 2 * d := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hxP, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, mul_comm d]
    have h6 : ∑ i, |(y i : ℝ)| ≤ n * X + 2 * d := by
      calc ∑ i, |(y i : ℝ)| ≤ ∑ i, ((n : ℝ) * x i + 2) := by
            refine Finset.sum_le_sum fun i _ => abs_le.2 ?_
            have h3 := abs_le.1 (hy i)
            have h4 : 0 ≤ (n : ℝ) * x i := mul_nonneg (Nat.cast_nonneg _) (hx0 i)
            constructor <;> linarith
        _ = n * X + 2 * d := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, mul_comm d]
    have h7 : ε * ∑ i, |(y i : ℝ)| ≤ n * (1 / 2) + ε * (2 * d) := by
      refine (mul_le_mul_of_nonneg_left h6 hε0.le).trans ?_
      have : (n : ℝ) * (ε * X) ≤ n * (1 / 2) := mul_le_mul_of_nonneg_left hεX (Nat.cast_nonneg _)
      linarith
    have h8 := (le_abs_self _).trans (htT j)
    linarith
  have hupmem : ∀ j, t j + net.arr e (f up) j ≤ up j := by
    intro j
    have hy : ∀ i, |(f up i : ℝ) - n * x i| ≤ 2 := by
      intro i
      have h1 : |(f up i : ℝ) - up i| ≤ 1 := by exact_mod_cast hf1 up i
      have h2 : (n : ℝ) * x i ≤ up i := Int.le_ceil _
      have h3 : (up i : ℝ) < n * x i + 1 := Int.ceil_lt_add_one _
      have h4 := abs_le.1 h1
      refine abs_le.2 ⟨?_, ?_⟩ <;> linarith
    have h9 := (hsum2 _ hy j).trans (Int.le_ceil _)
    exact_mod_cast h9
  have hinf : ∀ z w : V → ℤ, (∀ j, t j + net.arr e (f z) j ≤ z j) →
      (∀ j, t j + net.arr e (f w) j ≤ w j) → ∀ j, t j + net.arr e (f (z ⊓ w)) j ≤ (z ⊓ w) j :=
    fun z w hz hw j => le_min
      ((add_le_add le_rfl (arr_mono net e (hf inf_le_left) j)).trans (hz j))
      ((add_le_add le_rfl (arr_mono net e (hf inf_le_right) j)).trans (hw j))
  -- a lower bound below the large one
  set K : ℝ := T + d + c + ε * d with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  set U : ℝ := ∑ i, |(up i : ℝ)| with hU
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set L : ℝ := 2 * (K * M + ε * U * M) with hL
  have low : ∀ z : V → ℤ, (∀ j, t j + net.arr e (f z) j ≤ z j) → z ≤ up → ∀ i, -L ≤ (z i : ℝ) := by
    intro z hz hzu
    set Zm : ℝ := ∑ i, max (-(z i : ℝ)) 0 with hZm
    have hZm0 : 0 ≤ Zm := Finset.sum_nonneg fun _ _ => le_max_right _ _
    have habs : ∑ i, |(z i : ℝ)| ≤ Zm + U := by
      rw [hZm, hU, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => abs_le.2 ⟨?_, ?_⟩
      · have h1 := le_max_left (-(z i : ℝ)) 0
        have h2 := abs_nonneg (up i : ℝ)
        linarith
      · have h1 : (z i : ℝ) ≤ up i := by exact_mod_cast hzu i
        have h2 := le_abs_self (up i : ℝ)
        have h3 := le_max_right (-(z i : ℝ)) 0
        linarith
    set r : V → ℝ := (fun i => (z i : ℝ)) ᵥ* (1 - net.P) with hr
    set R : ℝ := K + ε * (Zm + U) with hR
    have hR0 : 0 ≤ R := add_nonneg hK0 (mul_nonneg hε0.le (add_nonneg hZm0 hU0))
    have hrj : ∀ j, -R ≤ r j := by
      intro j
      have h1 := (abs_le.1 (hc (f z) j)).1
      have hfz : ∀ i, |(f z i : ℝ) - z i| ≤ 1 := fun i => by exact_mod_cast hf1 z i
      have h2 : (∑ i, (z i : ℝ) * net.P i j) - d ≤ ∑ i, (f z i : ℝ) * net.P i j := by
        have : ∑ i, ((z i : ℝ) * net.P i j - 1) ≤ ∑ i, (f z i : ℝ) * net.P i j := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h3 := (abs_le.1 (hfz i)).1
          have h4 := P_nonneg net i j
          have h5 := P_le_one net i j
          nlinarith
        simpa [Finset.sum_sub_distrib] using this
      have h6 : ∑ i, |(f z i : ℝ)| ≤ (∑ i, |(z i : ℝ)|) + d := by
        have : ∑ i, |(f z i : ℝ)| ≤ ∑ i, (|(z i : ℝ)| + 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h3 := abs_sub_abs_le_abs_sub (f z i : ℝ) (z i)
          have h4 := hfz i
          linarith
        simpa [Finset.sum_add_distrib] using this
      have h7 : ε * ∑ i, |(f z i : ℝ)| ≤ ε * (Zm + U) + ε * d := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (h6.trans (add_le_add habs le_rfl)) hε0.le
      have h8 : (t j : ℝ) + net.arr e (f z) j ≤ z j := by exact_mod_cast hz j
      have h9 := (neg_le_abs _).trans (htT j)
      have e1 : r j = (z j : ℝ) - ∑ i, (z i : ℝ) * net.P i j := by
        rw [hr, Matrix.vecMul_sub, Matrix.vecMul_one]
        rfl
      rw [e1]
      linarith
    have hzr : (fun i => (z i : ℝ)) = r ᵥ* G := by
      rw [hr, Matrix.vecMul_vecMul, hG, Matrix.mul_nonsing_inv _ hunit, Matrix.vecMul_one]
    have hzi : ∀ i, -(R * ∑ j, G j i) ≤ (z i : ℝ) := by
      intro i
      have h1 := congrFun hzr i
      change (z i : ℝ) = ∑ j, r j * G j i at h1
      rw [h1, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (hrj j) (hG0 j i)
    have hZR : Zm ≤ R * M := by
      rw [hM, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => max_le ?_ ?_
      · have := hzi i
        linarith
      · exact mul_nonneg hR0 (Finset.sum_nonneg fun j _ => hG0 j i)
    have hZL : Zm ≤ L := by
      have h1 : ε * M * Zm ≤ 1 / 2 * Zm := mul_le_mul_of_nonneg_right hεM hZm0
      have h2 : R * M = K * M + ε * M * Zm + ε * U * M := by
        rw [hR]
        ring
      rw [hL]
      linarith
    intro i
    have h1 : max (-(z i : ℝ)) 0 ≤ Zm :=
      Finset.single_le_sum (f := fun i => max (-(z i : ℝ)) 0) (fun _ _ => le_max_right _ _)
        (Finset.mem_univ i)
    have h2 := le_max_left (-(z i : ℝ)) 0
    linarith
  refine exists_isLeast ⟨up, hupmem⟩ (fun z hz w hw => hinf z w hz hw) (-⌈L⌉) fun z hz i => ?_
  have h1 := low (z ⊓ up) (hinf z up hz hupmem) inf_le_right i
  have h2 : -⌈L⌉ ≤ (z ⊓ up) i := by
    have h3 : -(⌈L⌉ : ℝ) ≤ ((z ⊓ up) i : ℝ) := (neg_le_neg (Int.le_ceil L)).trans h1
    exact_mod_cast h3
  exact h2.trans (min_le_left _ _)

end Least

open Least

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A) (ν : Measure (Bits V))

theorem LeastExists_holds : LeastExists net ν := by
  intro hν h
  have : IsProbabilityMeasure ν := hν.prob
  have : IsProbabilityMeasure net.dirLaw := by
    unfold Net.dirLaw
    infer_instance
  have hae : ∀ᵐ ω ∂net.law ν, Freq net ω.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_freq net)
  filter_upwards [hae] with ω he t
  have hdep : ∀ (z : V → ℤ) (i : V), |dep ω.2 z i - z i| ≤ 1 := by
    intro z i
    simp only [dep, bit, Pi.sub_apply, abs_le]
    split_ifs <;> omega
  refine ⟨?_, ?_, ?_⟩
  · exact least_of_freq net h he t (dep ω.2) (fun _ _ hz => Compare.dep_mono _ hz) hdep
  · exact least_of_freq net h he t id monotone_id fun z i => by simp
  · have hmono : Monotone (dL ω.2) := fun _ _ hz => sub_le_sub_right (Compare.dep_mono _ hz) _
    have h1 : ∀ (z : V → ℤ) (i : V), |dL ω.2 z i - z i| ≤ 1 := by
      intro z i
      simp only [dL, dep, bit, Pi.sub_apply, Pi.zero_apply, abs_le]
      split_ifs <;> omega
    have hset : {z | t ≤ net.H ω z} = {z | ∀ j, t j + net.arr ω.1 (dL ω.2 z) j ≤ z j} := by
      ext z
      refine forall_congr' fun j => ?_
      simp only [Net.H, Pi.sub_apply]
      omega
    rw [hset]
    exact least_of_freq net h he t (dL ω.2) hmono h1

end ArwStacks
