/-
Backward cycle popping stops almost surely.

At a cursor `k` reached by legal pops every popped site has one arrow in and one out, so `∑ i, N_ij(k_i) = k_j`,
where `N_ij(n)` counts the first `n` popped letters at `i` with head `j`. By the strong law
`N_ij(n) = n P(i,j) + o(n)`, hence `k (I - P) = o(|k|)` and the legal cursors are bounded. A legal cursor of
largest total is terminal.
-/
import ArwStacks.PopCompare
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Classical Matrix

namespace ArwStacks

universe u v

namespace Stops

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

/-- The number of letters with head `j` among the first `n` popped letters at `i`. -/
noncomputable def N (e : Dirs A) (i j : V) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, if net.head i (e i (-(m : ℤ))) = some j then 1 else 0

omit [Fintype V] in
/-- The strong law at one pair of sites. -/
lemma ae_tendsto (i j : V) :
    ∀ᵐ e ∂net.dirLaw, Tendsto (fun n : ℕ => N net e i j n / n) atTop (𝓝 (net.P i j)) := by
  set μ : Measure (ℤ → A i) := Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure with hμ
  set f : A i → ℝ := fun a => if net.head i a = some j then 1 else 0 with hf
  have hfm : Measurable f := measurable_of_finite f
  set X : ℕ → (ℤ → A i) → ℝ := fun m s => f (s (-(m : ℤ))) with hX
  have hXm : ∀ m, Measurable (X m) := fun m => hfm.comp (measurable_pi_apply _)
  have hmap : ∀ m, μ.map (X m) = (net.p i).toMeasure.map f := by
    intro m
    have h := measurePreserving_eval_infinitePi (fun _ : ℤ => (net.p i).toMeasure) (-(m : ℤ))
    rw [← h.map_eq, Measure.map_map hfm h.measurable]
    rfl
  have hint : Integrable (X 0) μ := by
    refine Integrable.of_bound (hXm 0).aestronglyMeasurable 1 (ae_of_all _ fun s => ?_)
    simp only [hX, hf]
    split_ifs <;> simp
  have hind : iIndepFun (fun (l : ℤ) (s : ℤ → A i) => f (s l)) μ :=
    iIndepFun_infinitePi (P := fun _ : ℤ => (net.p i).toMeasure) (X := fun _ => f) fun _ => hfm
  have hneg : Function.Injective fun m : ℕ => -(m : ℤ) := fun a b h => by simpa using h
  have hpair : Pairwise (Function.onFun (fun a b => IndepFun a b μ) X) := fun a b hab =>
    (hind.precomp hneg).indepFun hab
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
lemma count_eq (e : Dirs A) (i j : V) (n : ℕ) :
    (count (e i) {a | net.head i a = some j} (-(n : ℤ)) : ℝ) = -N net e i j n := by
  induction n with
  | zero => simp [N, Compare.count_zero]
  | succ n ih =>
    have h := Compare.count_succ (e i) {a | net.head i a = some j} (-((n + 1 : ℕ) : ℤ))
    rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring] at h
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    simp only [Set.mem_ofPred_eq, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero] at h'
    unfold N at ih ⊢
    rw [Finset.sum_range_succ]
    linarith

lemma flux (e : Dirs A) (k : V → ℕ) (h : Relation.ReflTransGen (net.PopStep e) 0 k) (j : V) :
    (k j : ℝ) = ∑ i, N net e i j (k i) := by
  have h' := congrArg (fun z : ℤ => (z : ℝ)) (Compare.arr_neg net e k h j)
  simp only [Net.arr, Int.cast_sum, count_eq, Int.cast_neg, Int.cast_natCast, Finset.sum_neg_distrib] at h'
  linarith

/-- A convergent frequency gives a linear error bound. -/
lemma linear_bound {x : ℕ → ℝ} {p : ℝ} (h : Tendsto (fun n : ℕ => x n / n) atTop (𝓝 p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |x n - n * p| ≤ C + ε * n := by
  obtain ⟨n0, h0⟩ := Metric.tendsto_atTop.1 h ε hε
  set C := ∑ n ∈ Finset.range (n0 + 1), |x n - n * p| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C, hC0, fun n => ?_⟩
  have hεn : 0 ≤ ε * n := by positivity
  rcases le_or_gt n n0 with hn | hn
  · have : |x n - n * p| ≤ C := Finset.single_le_sum (f := fun n : ℕ => |x n - n * p|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
    linarith
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h1 := h0 n hn.le
    rw [Real.dist_eq] at h1
    have e1 : x n - n * p = n * (x n / n - p) := by field_simp
    rw [e1, abs_mul, abs_of_pos hnpos]
    have := mul_le_mul_of_nonneg_left h1.le hnpos.le
    nlinarith

omit [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma det_ne_zero (h : net.Transient) : (1 - net.P).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_eq_zero] at hv0
  have hpow : ∀ n : ℕ, v ᵥ* net.P ^ n = v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← Matrix.vecMul_vecMul, ← hv0, ih]
  apply hv
  funext i
  have h1 : Tendsto (fun n : ℕ => (v ᵥ* net.P ^ n) i) atTop (𝓝 ((v ᵥ* (0 : Matrix V V ℝ)) i)) := by
    have hc : Continuous fun M : Matrix V V ℝ => (v ᵥ* M) i := by
      simp only [Matrix.vecMul, dotProduct]
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_id.matrix_elem j i)
    exact (hc.tendsto 0).comp h
  simp only [hpow, Matrix.vecMul_zero, Pi.zero_apply] at h1
  exact tendsto_nhds_unique tendsto_const_nhds h1

/-- The legal cursors are bounded. -/
lemma bounded (h : net.Transient) (e : Dirs A)
    (he : ∀ i j, Tendsto (fun n : ℕ => N net e i j n / n) atTop (𝓝 (net.P i j))) :
    ∃ B : ℕ, ∀ k : V → ℕ, Relation.ReflTransGen (net.PopStep e) 0 k → ∑ i, k i ≤ B := by
  set G : Matrix V V ℝ := (1 - net.P)⁻¹ with hG
  set M : ℝ := ∑ j, ∑ i, |G j i| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set ε : ℝ := 1 / (2 * (M + 1) * (1 : ℝ)) with hε
  have hε0 : 0 < ε := by positivity
  choose C hC0 hC using fun i j => linear_bound (he i j) hε0
  set C' : ℝ := ∑ i, ∑ j, C i j with hC'
  have hC'0 : 0 ≤ C' := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC0 i j
  have hCle : ∀ i j, C i j ≤ C' := fun i j =>
    (Finset.single_le_sum (f := fun j => C i j) (fun j _ => hC0 i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, C i j) (fun i _ => Finset.sum_nonneg fun j _ => hC0 i j)
        (Finset.mem_univ i))
  set c : ℝ := (Fintype.card V : ℝ) * C' with hc
  have hc0 : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) hC'0
  refine ⟨⌊2 * c * M⌋₊, fun k hk => Nat.le_floor ?_⟩
  set K : ℝ := ∑ i, (k i : ℝ) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set x : V → ℝ := fun i => (k i : ℝ) with hx
  set w : V → ℝ := x ᵥ* (1 - net.P) with hw
  have hwj : ∀ j, |w j| ≤ c + ε * K := by
    intro j
    have e1 : w j = ∑ i, (N net e i j (k i) - (k i : ℝ) * net.P i j) := by
      rw [Finset.sum_sub_distrib, ← flux net e k hk j, hw, Matrix.vecMul_sub, Matrix.vecMul_one]
      rfl
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (hC i j (k i)).trans
      (add_le_add (hCle i j) le_rfl)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hxw : x = w ᵥ* G := by
    rw [hw, Matrix.vecMul_vecMul, hG,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_ne_zero net h)), Matrix.vecMul_one]
  have hKM : K ≤ (c + ε * K) * M := by
    have h0 : 0 ≤ c + ε * K := add_nonneg hc0 (mul_nonneg hε0.le hK0)
    calc K = ∑ i, ∑ j, w j * G j i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact congrFun hxw i
      _ ≤ ∑ i, ∑ j, (c + ε * K) * |G j i| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hwj j) (abs_nonneg _)
      _ = (c + ε * K) * M := by
          rw [Finset.sum_comm]
          simp only [← Finset.mul_sum]
          rfl
  have hεM : ε * M ≤ 1 / 2 := by
    rw [hε, mul_one, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have : ε * M * K ≤ 1 / 2 * K := mul_le_mul_of_nonneg_right hεM hK0
  push_cast
  rw [← hK]
  nlinarith

omit [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
/-- A cursor which is not terminal has a legal step. -/
lemma exists_step (e : Dirs A) (k : V → ℕ) (h : ¬ net.Acyclic fun i => e i (-(k i : ℤ))) :
    ∃ l, net.PopStep e k l ∧ ∑ i, k i < ∑ i, l i := by
  set a : ∀ i, A i := fun i => e i (-(k i : ℤ)) with ha
  let Closed : Finset V → Prop := fun C => C.Nonempty ∧ ∀ i ∈ C, ∃ j ∈ C, net.head i (a i) = some j
  have hex : (Finset.univ.powerset.filter Closed).Nonempty := by
    unfold Net.Acyclic at h
    push Not at h
    obtain ⟨C, hC, h'⟩ := h
    exact ⟨C, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hC, h'⟩⟩
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image _ Finset.card hex
  obtain ⟨-, hCne, hCcl⟩ := Finset.mem_filter.1 hC
  choose σ hσC hσ using fun i : C => hCcl i.1 i.2
  let τ : C → C := fun i => ⟨σ i, hσC i⟩
  set D : Finset V := C.attach.image σ with hD
  have hDC : D ⊆ C := by
    intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
    exact hσC i
  have hDcl : Closed D := by
    refine ⟨?_, fun j hj => ?_⟩
    · obtain ⟨i, hi⟩ := hCne
      exact ⟨_, Finset.mem_image_of_mem σ (Finset.mem_attach C ⟨i, hi⟩)⟩
    · exact ⟨_, Finset.mem_image_of_mem σ (Finset.mem_attach C ⟨j, hDC hj⟩), hσ ⟨j, hDC hj⟩⟩
  have hDeq : D = C := Finset.eq_of_subset_of_card_le hDC
    (hmin D (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hDcl⟩))
  have hτ : Function.Surjective τ := by
    intro j
    have : j.1 ∈ D := hDeq.symm ▸ j.2
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
    exact ⟨i, Subtype.ext hi⟩
  refine ⟨fun i => if i ∈ C then k i + 1 else k i,
    ⟨C, hCne, ⟨Equiv.ofBijective τ (Finite.surjective_iff_bijective.1 hτ), hσ⟩, rfl⟩, ?_⟩
  obtain ⟨i, hi⟩ := hCne
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · split_ifs <;> omega
  · rw [ite_eq_left hi]; omega

lemma exists_popsTo (h : net.Transient) (e : Dirs A)
    (he : ∀ i j, Tendsto (fun n : ℕ => N net e i j n / n) atTop (𝓝 (net.P i j))) :
    ∃ k, net.PopsTo e k := by
  obtain ⟨B, hB⟩ := bounded net h e he
  let Q : ℕ → Prop := fun n => ∃ k, Relation.ReflTransGen (net.PopStep e) 0 k ∧ ∑ i, k i = n
  have h0 : Q 0 := ⟨0, Relation.ReflTransGen.refl, by simp⟩
  obtain ⟨k, hk, hsum⟩ : Q (Nat.findGreatest Q B) := Nat.findGreatest_spec (Nat.zero_le B) h0
  refine ⟨k, hk, ?_⟩
  by_contra hac
  obtain ⟨l, hstep, hlt⟩ := exists_step net e k hac
  have hl := hk.tail hstep
  have := Nat.le_findGreatest (P := Q) (hB l hl) ⟨l, hl, rfl⟩
  omega

end Stops

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

theorem PopStops_holds : PopStops net := by
  intro h
  have hae : ∀ᵐ e ∂net.dirLaw, ∀ i j,
      Tendsto (fun n : ℕ => Stops.N net e i j n / n) atTop (𝓝 (net.P i j)) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact fun j => Stops.ae_tendsto net i j
  filter_upwards [hae] with e he
  exact Stops.exists_popsTo net h e he

end ArwStacks
