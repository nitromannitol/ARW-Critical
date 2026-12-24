/-
The increments of the rescaled field of additions `B_n` between two nodes have `L^p` norms of
order the square root of the distance of the nodes, uniformly in `n`. The increment is a centred
sum of independent indicators of one probability, so the bound follows from the moment bound for
such sums.
-/
import ArwInterface.SpatialModel
import ArwInterface.SpatialPieces

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology unitInterval

namespace ArwInterface

open Process

/-- The event that the addition number `r` lands in the sites `a < j ≤ b`. -/
private def addEvent (Φ : Process) (n a b : ℕ) (r : Fin n) : Set (Φ.Ω n) :=
  {ω | (a : ℤ) < (Φ.X n r ω : ℤ) ∧ (Φ.X n r ω : ℤ) ≤ b}

/-- The sum of `H_j - 1` over the sites `a < j ≤ b` is the number of additions which land
there, minus its mean. -/
private lemma sum_H_sub (Φ : Process) (n a b : ℕ) (hn : n ≠ 0) (hab : a ≤ b) (ω : Φ.Ω n) :
    ∑ j ∈ Finset.Icc 1 b, ((Φ.H n j ω : ℝ) - 1) - ∑ j ∈ Finset.Icc 1 a, ((Φ.H n j ω : ℝ) - 1)
      = ∑ r : Fin n, ((addEvent Φ n a b r).indicator (fun _ => (1 : ℝ)) ω
          - ((b : ℝ) - a) / n) := by
  have hI : ∀ c : ℕ, Finset.Icc 1 c = Finset.Ioc 0 c := fun c => by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hI, hI, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le a) hab, add_sub_cancel_left,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hH : ∑ j ∈ Finset.Ioc a b, (Φ.H n j ω : ℝ)
      = ∑ r : Fin n, (addEvent Φ n a b r).indicator (fun _ => (1 : ℝ)) ω := by
    simp only [Process.H, Finset.natCast_card_filter]
    rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_ite_eq]
    simp [addEvent, Set.indicator_apply]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [hH]
  simp only [Finset.sum_const, Nat.card_Ioc, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  rw [Nat.cast_sub hab, mul_div_cancel₀ _ hn']

/-- `B_n` at the node `l` minus `B_n` at the node `k` as a centred sum of indicators. -/
private lemma bNode_sub (Φ : Process) (n k l : ℕ) (hn : n ≠ 0) (hkl : k ≤ l) (ω : Φ.Ω n) :
    bNode Φ n l ω - bNode Φ n k ω =
      (∑ r : Fin n, ((addEvent Φ n (min k n) (min l n) r).indicator (fun _ => (1 : ℝ)) ω
        - (((min l n : ℕ) : ℝ) - (min k n : ℕ)) / n)) / Real.sqrt n := by
  simp only [bNode]
  rw [← sub_div, sum_H_sub Φ n _ _ hn (min_le_min_right n hkl)]

private lemma addEvent_meas (Φ : Process) (hB : Basic Φ) (n a b : ℕ) (r : Fin n) :
    MeasurableSet (addEvent Φ n a b r) :=
  ((hB n).2.1 r).2.1 (MeasurableSet.of_discrete (s := {j : ℕ | (a : ℤ) < j ∧ (j : ℤ) ≤ b}))

/-- The events of distinct additions are independent, since the additions are. -/
private lemma addEvent_indep (Φ : Process) (hB : Basic Φ) (hI : Independence Φ) (n a b : ℕ) :
    iIndepSet (addEvent Φ n a b) (Φ.P n) := by
  have := (hB n).1
  have hf : iIndepFun (fun r : Fin n => indepVar Φ n (Sum.inl r)) (Φ.P n) :=
    (hI n).1.precomp Sum.inl_injective
  rw [iIndepSet_iff_meas_biInter (addEvent_meas Φ hB n a b)]
  intro s
  exact hf.measure_inter_preimage_eq_mul s (sets := fun _ => {z : ℤ | (a : ℤ) < z ∧ z ≤ b})
    (fun _ _ => MeasurableSet.of_discrete)

/-- Each addition lands in `a < j ≤ b` with probability `(b - a) / n`. -/
private lemma addEvent_prob (Φ : Process) (hB : Basic Φ) (hI : Independence Φ) (n a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ n) (r : Fin n) :
    (Φ.P n).real (addEvent Φ n a b r) = ((b : ℝ) - a) / n := by
  have hset : addEvent Φ n a b r = Φ.X n r ⁻¹' ↑(Finset.Ioc a b) := by
    ext ω; simp [addEvent]
  have hsum := sum_measure_preimage_singleton (μ := Φ.P n) (Finset.Ioc a b) (f := Φ.X n r)
    (fun _ _ => ((hB n).2.1 r).2.1 MeasurableSet.of_discrete)
  have hj : ∀ j ∈ Finset.Ioc a b, Φ.P n (Φ.X n r ⁻¹' {j}) = (n : ℝ≥0∞)⁻¹ := by
    intro j hj
    rw [Finset.mem_Ioc] at hj
    exact (hI n).2.1 r r.2 j (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  rw [hset, measureReal_def, ← hsum, Finset.sum_congr rfl hj, Finset.sum_const, Nat.card_Ioc,
    nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Nat.cast_sub hab, div_eq_mul_inv]

/-- A moment bound of order `p` for `S` gives the `L^p` bound for `S / √n` in the form of the
node increments, with `x` in the place of the distance of the nodes. -/
private lemma scaled_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → ℝ} {p C x : ℝ} {n : ℕ} (hp : 2 ≤ p) (hC : 0 ≤ C)
    (hn : 1 ≤ n) (hx : 0 ≤ x) (hS : MemLp S (ENNReal.ofReal p) P)
    (hmom : ∫ ω, |S ω| ^ p ∂P ≤ C * x ^ (p / 2)) :
    MemLp (fun ω => S ω / Real.sqrt n) (ENNReal.ofReal p) P ∧
      eLpNorm (fun ω => S ω / Real.sqrt n) (ENNReal.ofReal p) P
        ≤ ENNReal.ofReal ((C * 2 ^ (p / 2)) ^ p⁻¹ * (x / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)) := by
  have hp0 : 0 < p := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmem : MemLp (fun ω => S ω / Real.sqrt n) (ENNReal.ofReal p) P := by
    have h : (fun ω => S ω / Real.sqrt n) = fun ω => (Real.sqrt n)⁻¹ * S ω := by
      funext ω; ring
    rw [h]; exact hS.const_mul _
  refine ⟨hmem, ?_⟩
  rw [hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
  apply ENNReal.ofReal_le_ofReal
  have hD : 0 ≤ C * 2 ^ (p / 2) := by positivity
  have ht : 0 ≤ x / ((n : ℝ) + 1) := by positivity
  rw [Real.rpow_inv_le_iff_of_pos (integral_nonneg fun _ => by positivity) (by positivity)
      hp0, Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow hD hp0.ne',
    ← Real.rpow_mul ht]
  have hint : (fun ω => ‖S ω / Real.sqrt n‖ ^ p)
      = fun ω => |S ω| ^ p / (n : ℝ) ^ (p / 2) := by
    funext ω
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.div_rpow (abs_nonneg _) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (Nat.cast_nonneg n), show (1 : ℝ) / 2 * p = p / 2 by ring]
  rw [hint, integral_div, show (1 : ℝ) / 2 * p = p / 2 by ring]
  have hle : x / n ≤ 2 * (x / ((n : ℝ) + 1)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hn' (by positivity)]
    nlinarith
  calc (∫ ω, |S ω| ^ p ∂P) / (n : ℝ) ^ (p / 2) ≤ C * x ^ (p / 2) / (n : ℝ) ^ (p / 2) :=
        div_le_div_of_nonneg_right hmom (by positivity)
    _ = C * (x / n) ^ (p / 2) := by rw [Real.div_rpow hx hn'.le]; ring
    _ ≤ C * (2 * (x / ((n : ℝ) + 1))) ^ (p / 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle (by linarith)) hC
    _ = C * 2 ^ (p / 2) * (x / ((n : ℝ) + 1)) ^ (p / 2) := by
        rw [Real.mul_rpow (by norm_num) ht]; ring

/-- The `L^p` norm of an increment of `B_n` between the nodes `k < l` is at most a constant
times the square root of `(l - k) / (n + 1)`. -/
theorem bnIncrement_of_binomialMoment : BinomialMoment → BnIncrement := by
  intro hBin Φ hB hI p hp
  obtain ⟨C, hC, hmom⟩ := hBin p (by linarith)
  refine ⟨(C * 2 ^ (p / 2)) ^ p⁻¹, by positivity, fun n hn k l hkl _ => ?_⟩
  have := (hB n).1
  have hab : min k n ≤ min l n := min_le_min_right n hkl.le
  have hn0 : n ≠ 0 := by omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hdiff : ((min l n : ℕ) : ℝ) - (min k n : ℕ) ≤ (l : ℝ) - k := by
    have h : min l n + k ≤ l + min k n := by omega
    have h' : ((min l n + k : ℕ) : ℝ) ≤ ((l + min k n : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h' ⊢
    linarith
  have hkl1 : (1 : ℝ) ≤ (l : ℝ) - k := by
    have h' : ((k + 1 : ℕ) : ℝ) ≤ l := Nat.cast_le.mpr hkl
    push_cast at h'
    linarith
  simp only [bNode_sub Φ n k l hn0 hkl.le]
  refine scaled_bound hp hC hn ?_ ?_ ?_
  · linarith
  · exact memLp_finsetSum _ fun r _ =>
      (memLp_indicator_const _ (addEvent_meas Φ hB n _ _ r) (1 : ℝ)
        (Or.inr (measure_ne_top _ _))).sub (memLp_const _)
  · refine (hmom (Φ.Ω n) (Φ.P n) n (addEvent Φ n (min k n) (min l n)) _
      (addEvent_meas Φ hB n _ _) (addEvent_indep Φ hB hI n _ _)
      (addEvent_prob Φ hB hI n _ _ hab (min_le_right _ _))).trans ?_
    refine mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _)) ?_ (by linarith)) hC
    rw [mul_div_cancel₀ _ hnR]
    exact max_le hkl1 hdiff

end ArwInterface
