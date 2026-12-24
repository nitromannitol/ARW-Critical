import HighDimSeeded.UpperTrialsRoot
import HighDimSeeded.Proofs.Shared.Index

/-!
The far meetings of one trial (l.228-236): what the union bounds have in common.  The last `m`
steps of a vertex are fresh, so a given point is hit with probability `O(d^{-j})`, `2j ≤ m`,
and the expected number of ancestors is bounded by the second moment.
-/

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded.FarTools

variable {d : ℕ}

/-! ## The ball of the lattice -/

/-- The zero step or a step to a nearest neighbour. -/
def stepOf (s : Option (Fin d × Bool)) : Site d :=
  match s with
  | none => 0
  | some e => Pi.single e.1 (if e.2 then 1 else -1)

/-- The points within `ℓ¹` distance `R` of the origin. -/
def latticeBall (d : ℕ) : ℕ → Finset (Site d)
  | 0 => {0}
  | R + 1 => Finset.univ.biUnion fun s => (latticeBall d R).image fun z => z + stepOf s

theorem card_latticeBall_le (d R : ℕ) : (latticeBall d R).card ≤ (2 * d + 1) ^ R := by
  induction R with
  | zero => simp [latticeBall]
  | succ R ih =>
    rw [latticeBall, pow_succ']
    refine le_trans (Finset.card_biUnion_le_card_mul _ _ ((2 * d + 1) ^ R)
      fun s _ => le_trans Finset.card_image_le ih) (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, mul_comm d 2]

theorem mem_latticeBall (R : ℕ) (z : Site d) (hz : ∑ c, (z c).natAbs ≤ R) :
    z ∈ latticeBall d R := by
  induction R generalizing z with
  | zero =>
    have h0 : z = 0 := by
      funext c
      have := Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hz) c (Finset.mem_univ c)
      simpa using this
    simp [latticeBall, h0]
  | succ R ih =>
    rw [latticeBall, Finset.mem_biUnion]
    by_cases h0 : z = 0
    · refine ⟨none, Finset.mem_univ _, Finset.mem_image.2 ⟨z, ih z ?_, by simp [stepOf]⟩⟩
      simp [h0]
    obtain ⟨c, hc⟩ := Function.ne_iff.1 h0
    have hc0 : z c ≠ 0 := by simpa using hc
    let s : Option (Fin d × Bool) := some (c, decide (0 < z c))
    refine ⟨s, Finset.mem_univ _,
      Finset.mem_image.2 ⟨z - stepOf s, ih _ ?_, sub_add_cancel _ _⟩⟩
    have key : ∑ c', ((z - stepOf s) c').natAbs + 1 = ∑ c', (z c').natAbs := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
        ← Finset.add_sum_erase _ (fun c' => (z c').natAbs) (Finset.mem_univ c)]
      have h1 : ∑ c' ∈ Finset.univ.erase c, ((z - stepOf s) c').natAbs
          = ∑ c' ∈ Finset.univ.erase c, (z c').natAbs := by
        refine Finset.sum_congr rfl fun c' hc' => ?_
        simp [s, stepOf, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hc')]
      have h2 : ((z - stepOf s) c).natAbs + 1 = (z c).natAbs := by
        simp only [s, stepOf, Pi.sub_apply, Pi.single_eq_same, decide_eq_true_eq]
        split <;> omega
      omega
    omega

/-! ## The binary tree -/

theorem succ_parent (k : ℕ) (hk : k ≠ 0) : parent k + 1 = (k + 1) / 2 := by
  unfold parent; omega

theorem gen_parent (k : ℕ) : gen (parent k) = gen k - 1 :=
  Index.gen_parent k

theorem gen_iterate_parent (i k : ℕ) : gen (parent^[i] k) = gen k - i :=
  Index.gen_iterate i k

theorem ne_zero_of_gen_pos (k : ℕ) (hk : 0 < gen k) : k ≠ 0 := by
  rintro rfl
  simp [gen, Nat.log2_eq_log_two] at hk

theorem succ_iterate_parent (i k : ℕ) (hi : i ≤ gen k) :
    parent^[i] k + 1 = (k + 1) / 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h0 : parent^[i] k ≠ 0 :=
      ne_zero_of_gen_pos _ (by rw [gen_iterate_parent]; omega)
    rw [Function.iterate_succ_apply', succ_parent _ h0, ih (by omega), Nat.div_div_eq_div_mul,
      ← pow_succ]

theorem mem_genSet_gen (k : ℕ) : k ∈ genSet (gen k) :=
  (Index.mem_genSet k _).2 rfl

/-- A vertex has at most `2^m` descendants `m` generations below it. -/
theorem card_fiber_le (g m a : ℕ) (hm : m ≤ g) :
    ((genSet g).filter fun v => parent^[m] v = a).card ≤ 2 ^ m := by
  refine le_trans (Finset.card_le_card (t := Finset.Ico (2 ^ m * (a + 1) - 1)
    (2 ^ m * (a + 1) - 1 + 2 ^ m)) fun v hv => ?_) (by simp)
  obtain ⟨hv, ha⟩ := Finset.mem_filter.1 hv
  have h1 := succ_iterate_parent m v (by rw [gen_of_mem_genSet hv]; exact hm)
  rw [ha] at h1
  have hp : 0 < 2 ^ m := Nat.two_pow_pos m
  have h2 := Nat.div_add_mod (v + 1) (2 ^ m)
  have h3 := Nat.mod_lt (v + 1) hp
  rw [← h1] at h2
  have h4 : 1 ≤ 2 ^ m * (a + 1) := Nat.mul_pos hp (by omega)
  rw [Finset.mem_Ico]
  omega

theorem alive_parent (h : ℕ∞) (ω : Marks d) (k : ℕ) (hk : Alive false h ω k) :
    Alive false h ω (parent k) :=
  Index.alive_parent false h ω k hk

theorem alive_iterate_parent (h : ℕ∞) (ω : Marks d) (i k : ℕ) (hk : Alive false h ω k) :
    Alive false h ω (parent^[i] k) :=
  Index.alive_parent_iterate false h ω i k hk

/-- The position is that of the ancestor plus the last `m` steps. -/
theorem pos_path (ω : Marks d) (m v : ℕ) (hm : m ≤ gen v) :
    pos ω v = pos ω (parent^[m] v) + ∑ i : Fin m, (ω (parent^[i.val] v)).1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h0 : parent^[m] v ≠ 0 := ne_zero_of_gen_pos _ (by rw [gen_iterate_parent]; omega)
    have hstep : pos ω (parent^[m] v)
        = pos ω (parent (parent^[m] v)) + (ω (parent^[m] v)).1 := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hj, Nat.succ_eq_add_one, pos]
    rw [ih (by omega), hstep, Fin.sum_univ_castSucc, Function.iterate_succ_apply']
    simp only [Fin.val_castSucc, Fin.val_last]
    abel

/-! ## Events of one tree -/

theorem measurableSet_vertex (h : ℕ∞) (v : ℕ) (P : Site d → Prop) :
    MeasurableSet {ω : Marks d | Alive false h ω v ∧ P (pos ω v)} := by
  refine measurableSet_of_congr1 (n := gen v) fun ω ω' H hω => ?_
  have H' : ∀ k ≤ v, ω k = ω' k := fun k hk => H k (gen_mono hk)
  simpa only [Set.mem_ofPred_eq, Alive, data_congr false h v H', pos_congr v H'] using hω

theorem measurableSet_exists_vertex (h : ℕ∞) (v : ℕ) :
    MeasurableSet {ω : Marks d | Alive false h ω v} := by
  simpa using measurableSet_vertex (d := d) h v fun _ => True

/-- The marginal of one tree. -/
theorem bLaw_tree {b : ℕ} (lam r : ℝ) (i : Fin b) {T : Set (Marks d)} (hT : MeasurableSet T) :
    bLaw d b lam r {ω | ω i ∈ T} = marksLaw d lam r 1 T := by
  unfold bLaw
  exact (measurePreserving_eval (μ := fun _ : Fin b => marksLaw d lam r 1) i).measure_preimage
    hT.nullMeasurableSet

/-! ## The fresh steps -/

/-- The last `m` steps are independent of the existence and the position of the ancestor. -/
theorem fresh_le (hF : FreshStepStmt) (lam r : ℝ) (h : ℕ∞) (hd : 0 < d) (m v : ℕ)
    (hm : m ≤ gen v) (z : Site d) (c : ℝ≥0∞)
    (hc : ∀ x : Site d, (Measure.pi fun _ : Fin m => stepLaw d) {e | ∑ i, e i = x} ≤ c) :
    marksLaw d lam r 1 {ω | Alive false h ω (parent^[m] v) ∧ pos ω v = z}
      ≤ c * marksLaw d lam r 1 {ω | Alive false h ω (parent^[m] v)} := by
  set a := parent^[m] v with ha
  set f : Fin m → ℕ := fun i => parent^[i.val] v with hf_def
  have hgf : ∀ i : Fin m, gen (f i) = gen v - i.val := fun i => gen_iterate_parent _ _
  have hfi : Function.Injective f := by
    intro i j hij
    have := congrArg gen hij
    rw [hgf, hgf] at this
    exact Fin.ext (by omega)
  have hag : gen a = gen v - m := gen_iterate_parent _ _
  have hlt : ∀ i, gen a < gen (f i) := fun i => by rw [hag, hgf]; omega
  set A : Site d → Set (Marks d) := fun y => {ω | Alive false h ω a ∧ pos ω a = y} with hA_def
  have hcongr : ∀ y, ∀ ω ω' : Marks d, (∀ k, gen k ≤ gen a → ω k = ω' k) →
      (ω ∈ A y ↔ ω' ∈ A y) := by
    intro y ω ω' H
    have H' : ∀ k ≤ a, ω k = ω' k := fun k hk => H k (gen_mono hk)
    simp only [hA_def, Set.mem_ofPred_eq, Alive, data_congr false h a H', pos_congr a H']
  have hAm : ∀ y, MeasurableSet (A y) := fun y => measurableSet_vertex h a (· = y)
  set T : Site d → Set (Fin m → Site d) := fun y => {e | ∑ i, e i = z - y} with hT_def
  have hsub : {ω : Marks d | Alive false h ω a ∧ pos ω v = z}
      ⊆ ⋃ y, A y ∩ {ω | (fun i => (ω (f i)).1) ∈ T y} := by
    rintro ω ⟨h1, h2⟩
    refine Set.mem_iUnion.2 ⟨pos ω a, ⟨h1, rfl⟩, ?_⟩
    show ∑ i, (ω (f i)).1 = z - pos ω a
    rw [← h2, pos_path ω m v hm, ← ha, add_sub_cancel_left]
  have hterm : ∀ y, marksLaw d lam r 1 (A y ∩ {ω | (fun i => (ω (f i)).1) ∈ T y})
      ≤ c * marksLaw d lam r 1 (A y) := by
    intro y
    rw [hF d hd lam r 1 (gen a) m f hfi hlt (A y) (hAm y) (hcongr y) (T y), mul_comm]
    exact mul_le_mul' (hc _) le_rfl
  refine le_trans (measure_mono hsub) (le_trans (measure_iUnion_le _) ?_)
  refine le_trans (ENNReal.tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl (le_of_eq ?_)
  rw [← measure_iUnion (fun y y' hy => ?_) hAm]
  · congr 1
    ext ω
    simp [hA_def]
  · exact Set.disjoint_left.2 fun ω h1 h2 => hy (h1.2.symm.trans h2.2)

/-- The expected number of vertices of the generation `g` within `R` of `y`. -/
theorem count_near_le (hF : FreshStepStmt) (lam r : ℝ) (h : ℕ∞) (hd : 0 < d) (R m g : ℕ)
    (hm : m ≤ g) (x y : Site d) (c : ℝ≥0∞)
    (hc : ∀ x : Site d, (Measure.pi fun _ : Fin m => stepLaw d) {e | ∑ i, e i = x} ≤ c) :
    ∑ v ∈ genSet g, marksLaw d lam r 1 {ω | Alive false h ω v ∧ dist1 (x + pos ω v) y ≤ R}
      ≤ (((2 * d + 1) ^ R * 2 ^ m : ℕ) : ℝ≥0∞) * c *
          ∑ a ∈ genSet (g - m), marksLaw d lam r 1 {ω | Alive false h ω a} := by
  classical
  set μ := marksLaw d lam r 1 with hμ
  have hv : ∀ v ∈ genSet g, μ {ω | Alive false h ω v ∧ dist1 (x + pos ω v) y ≤ R}
      ≤ (((2 * d + 1) ^ R : ℕ) : ℝ≥0∞) * c * μ {ω | Alive false h ω (parent^[m] v)} := by
    intro v hv
    have hg : m ≤ gen v := by rw [gen_of_mem_genSet hv]; exact hm
    have hsub : {ω : Marks d | Alive false h ω v ∧ dist1 (x + pos ω v) y ≤ R}
        ⊆ ⋃ z ∈ latticeBall d R,
            {ω | Alive false h ω (parent^[m] v) ∧ pos ω v = y - x + z} := by
      rintro ω ⟨h1, h2⟩
      refine Set.mem_biUnion (x := pos ω v - (y - x)) (mem_latticeBall R _ ?_)
        ⟨alive_iterate_parent h ω m v h1, (add_sub_cancel _ _).symm⟩
      have he : pos ω v - (y - x) = x + pos ω v - y := by abel
      rw [he]
      exact h2
    refine le_trans (measure_mono hsub) (le_trans (measure_biUnion_finset_le _ _) ?_)
    refine le_trans (Finset.sum_le_sum fun z _ =>
      fresh_le hF lam r h hd m v hg (y - x + z) c hc) ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' (by exact_mod_cast card_latticeBall_le d R) le_rfl) le_rfl
  refine le_trans (Finset.sum_le_sum hv) ?_
  have hre : ∀ X Y Z W : ℝ≥0∞, X * Y * Z * W = X * Z * (Y * W) := fun _ _ _ _ => by ring
  rw [← Finset.mul_sum, Nat.cast_mul, hre]
  refine mul_le_mul' le_rfl ?_
  have hmaps : ∀ v ∈ genSet g, parent^[m] v ∈ genSet (g - m) := by
    intro v hv
    have := mem_genSet_gen (parent^[m] v)
    rwa [gen_iterate_parent, gen_of_mem_genSet hv] at this
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => μ {ω | Alive false h ω a})
    fun v hv => by rw [(Finset.mem_filter.1 hv).2], Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul' (by exact_mod_cast card_fiber_le g m a hm) le_rfl

/-! ## The expected number of vertices -/

theorem sum_alive_eq (lam r : ℝ) (h : ℕ) (t : ℕ) :
    ∑ a ∈ genSet t, marksLaw d lam r 1 {ω | Alive false h ω a}
      = ∫⁻ ω, (aliveN h t ω : ℝ≥0∞) ∂marksLaw d lam r 1 := by
  classical
  have he : (fun ω : Marks d => (aliveN h t ω : ℝ≥0∞))
      = fun ω => ∑ a ∈ genSet t, {ω : Marks d | Alive false h ω a}.indicator 1 ω := by
    funext ω
    unfold aliveN
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Set.indicator_apply]
  rw [he, lintegral_finsetSum _ fun a _ =>
    measurable_one.indicator (measurableSet_exists_vertex h a)]
  exact Finset.sum_congr rfl fun a _ =>
    (lintegral_indicator_one (measurableSet_exists_vertex h a)).symm

/-- Up to the generation `n = ⌊K/e⌋` a generation has `O(n)` vertices in the mean. -/
theorem moments (hS : SecondMomentGoal) (hP : PerronGoal) (hR : RhRootGoal) (lam : ℝ)
    (hlam : 0 < lam) (k h : ℕ) (hh : 4 ≤ h) (K : ℝ) (hK : 1 ≤ K) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (hek : ∀ᶠ d in atTop, tauOf d ^ k ≤ e d ∧ e d ≤ tauOf d) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ d in atTop, ∀ γ V, PerronData lam h d (rh d lam h + e d) γ V →
      ∀ t ≤ ⌊K / e d⌋₊,
        ∑ a ∈ genSet t, marksLaw d lam (rh d lam h + e d) 1 {ω | Alive false h ω a}
          ≤ ENNReal.ofReal (M * (⌊K / e d⌋₊ + 1)) := by
  classical
  obtain ⟨C, ρ, d₀, hρ, H⟩ := hS lam hlam h hh
  have hC1 : (0 : ℝ) < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max C 1 * Real.exp (2 * K) ^ 2, by positivity, ?_⟩
  filter_upwards [near_and_one_le hP hR lam hlam h hh k e he hek ρ hρ, eventually_ge_atTop d₀,
    eventually_gt_atTop 0, hek] with d hdr hd₀ hd0 hde
  intro γ V hV t ht
  set n := ⌊K / e d⌋₊ with hn
  obtain ⟨hrρ, -, hγ'⟩ := hdr
  obtain ⟨hγ1, hγ2⟩ := hγ' γ V hV
  have he0 : 0 < e d := lt_of_lt_of_le (pow_pos (tauOf_pos hd0) k) hde.1
  have hne : (n : ℝ) * e d ≤ K := by
    have h1 : (n : ℝ) ≤ K / e d :=
      Nat.floor_le (div_nonneg (le_trans zero_le_one hK) he0.le)
    exact (le_div_iff₀ he0).1 h1
  have hγn : γ ^ n ≤ Real.exp (2 * K) := by
    have h1 : γ ≤ Real.exp (2 * e d) := by
      have := Real.add_one_le_exp (2 * e d)
      linarith
    refine le_trans (pow_le_pow_left₀ (le_trans zero_le_one hγ1) h1 n) ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by linarith)
  have hγt : γ ^ (2 * t) ≤ Real.exp (2 * K) ^ 2 := by
    refine le_trans (pow_le_pow_right₀ hγ1 (Nat.mul_le_mul_left 2 ht)) ?_
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (le_trans zero_le_one hγ1) _) hγn 2
  rw [sum_alive_eq]
  refine le_trans (lintegral_mono fun ω => ?_) (le_trans (H d hd₀ _ hrρ γ V hV hγ1 t)
    (ENNReal.ofReal_le_ofReal ?_))
  · have key : ∀ N : ℕ, (N : ℝ≥0∞) ≤ (N : ℝ≥0∞) ^ 2 := fun N => by
      exact_mod_cast Nat.le_self_pow two_ne_zero N
    refine le_trans (key _) (le_of_eq ?_)
    unfold aliveN
    congr
  · have htn : (t : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ ht
    have hγ0 : (0 : ℝ) ≤ γ ^ (2 * t) := pow_nonneg (le_trans zero_le_one hγ1) _
    calc C * (t + 1) * γ ^ (2 * t) ≤ max C 1 * (n + 1) * Real.exp (2 * K) ^ 2 :=
          mul_le_mul (mul_le_mul (le_max_left _ _) htn (by positivity) hC1.le) hγt hγ0
            (by positivity)
      _ = max C 1 * Real.exp (2 * K) ^ 2 * (n + 1) := by ring

/-- One tree: the expected number of its vertices up to the generation `n`, and of those from the
generation `m h` on which come within `R h` of a given point. -/
theorem tree_far (hF : FreshStepStmt) (hPB : PointBoundStmt) (hS : SecondMomentGoal)
    (hP : PerronGoal) (hR : RhRootGoal) (lam : ℝ) (hlam : 0 < lam) (R m : ℕ → ℕ)
    (hRm : Radii R m) (k h : ℕ) (h4 : 4 ∣ h) (hh : 4 ≤ h) (K : ℝ) (hK : 1 ≤ K) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (hek : ∀ᶠ d in atTop, tauOf d ^ k ≤ e d ∧ e d ≤ tauOf d) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ d in atTop,
      ((⌊K / e d⌋₊ : ℝ) + 1) * tauOf d ^ k ≤ 2 * K ∧
      ∀ γ V, PerronData lam h d (rh d lam h + e d) γ V →
        (∑ g ∈ Finset.range (⌊K / e d⌋₊ + 1), ∑ v ∈ genSet g,
            marksLaw d lam (rh d lam h + e d) 1 {ω | Alive false h ω v}
          ≤ ENNReal.ofReal (A * (⌊K / e d⌋₊ + 1) ^ 2)) ∧
        ∀ x y : Site d, ∑ g ∈ Finset.Ico (m h) (⌊K / e d⌋₊ + 1), ∑ v ∈ genSet g,
            marksLaw d lam (rh d lam h + e d) 1
              {ω | Alive false h ω v ∧ dist1 (x + pos ω v) y ≤ R h}
          ≤ ENNReal.ofReal (A * (⌊K / e d⌋₊ + 1) ^ 2 * tauOf d ^ (h / 2)) := by
  obtain ⟨M, hM, HM⟩ := moments hS hP hR lam hlam k h hh K hK e he hek
  set j : ℕ := R h + h / 2 with hj
  obtain ⟨C, hC, HC⟩ := hPB j
  have h2j : 2 * j ≤ m h := by
    have := (hRm h).2.1
    omega
  set B : ℝ := 3 ^ R h * 2 ^ m h * C * 2 ^ (h / 2) * M with hB
  have hB0 : 0 < B := by positivity
  refine ⟨M + B, by positivity, ?_⟩
  filter_upwards [HM, eventually_gt_atTop 0, hek] with d hdM hd0 hde
  set n := ⌊K / e d⌋₊ with hn
  have hτ : 0 < tauOf d := tauOf_pos hd0
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have he0 : 0 < e d := lt_of_lt_of_le (pow_pos hτ k) hde.1
  refine ⟨?_, fun γ V hV => ?_⟩
  · have h1 : (n : ℝ) * e d ≤ K :=
      (le_div_iff₀ he0).1 (Nat.floor_le (div_nonneg (le_trans zero_le_one hK) he0.le))
    have h2 : (n : ℝ) * tauOf d ^ k ≤ K :=
      le_trans (mul_le_mul_of_nonneg_left hde.1 (Nat.cast_nonneg _)) h1
    have h3 : tauOf d ^ k ≤ 1 := by
      refine pow_le_one₀ hτ.le ?_
      unfold tauOf
      rw [div_le_one (by positivity)]
      linarith
    nlinarith
  have hn0 : (0 : ℝ) ≤ n + 1 := by positivity
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℝ≥0∞) (a : ℝ), 0 ≤ a → s.card ≤ n + 1 →
      (∀ g ∈ s, f g ≤ ENNReal.ofReal a) → ∑ g ∈ s, f g ≤ ENNReal.ofReal ((n + 1) * a) := by
    intro s f a ha hs hf
    refine le_trans (Finset.sum_le_card_nsmul s f _ hf) ?_
    rw [nsmul_eq_mul, ENNReal.ofReal_mul hn0]
    refine mul_le_mul' ?_ le_rfl
    rw [← Nat.cast_add_one, ENNReal.ofReal_natCast]
    exact_mod_cast hs
  constructor
  · refine le_trans (hsum _ _ (M * (n + 1)) (by positivity) (Finset.card_range _).le
      fun g hg => hdM γ V hV g (by rw [Finset.mem_range] at hg; omega))
      (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ B * ((n : ℝ) + 1) ^ 2 := by positivity
    nlinarith
  intro x y
  have hc : ∀ z : Site d, (Measure.pi fun _ : Fin (m h) => stepLaw d) {e | ∑ i, e i = z}
      ≤ ENNReal.ofReal (C / (d : ℝ) ^ j) := by
    intro z
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (HC d hd0 (m h) h2j z)
  have hgen : ∀ g ∈ Finset.Ico (m h) (n + 1), ∑ v ∈ genSet g,
      marksLaw d lam (rh d lam h + e d) 1
        {ω | Alive false h ω v ∧ dist1 (x + pos ω v) y ≤ R h}
      ≤ ENNReal.ofReal (B * (n + 1) * tauOf d ^ (h / 2)) := by
    intro g hg
    rw [Finset.mem_Ico] at hg
    refine le_trans (count_near_le hF lam _ h hd0 (R h) (m h) g hg.1 x y _ hc) ?_
    refine le_trans (mul_le_mul' le_rfl (hdM γ V hV (g - m h) (by omega))) ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (((2 * d + 1) ^ R h * 2 ^ m h : ℕ) : ℝ) ≤ (3 * d) ^ R h * 2 ^ m h := by
      push_cast
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    have h2 : (3 * (d : ℝ)) ^ R h * 2 ^ m h * (C / (d : ℝ) ^ j) * (M * (n + 1))
        = B * (n + 1) * tauOf d ^ (h / 2) := by
      have h3 : (2 : ℝ) ^ (h / 2) * tauOf d ^ (h / 2) = 1 / (d : ℝ) ^ (h / 2) := by
        rw [← mul_pow, ← one_div_pow]
        congr 1
        unfold tauOf
        field_simp
      have h4' : B * (n + 1) * tauOf d ^ (h / 2)
          = 3 ^ R h * 2 ^ m h * C * M * (n + 1) * (2 ^ (h / 2) * tauOf d ^ (h / 2)) := by
        rw [hB]; ring
      rw [h4', h3, hj, pow_add, mul_pow]
      field_simp
    rw [← h2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
      (by positivity)
  refine le_trans (hsum _ _ (B * (n + 1) * tauOf d ^ (h / 2)) (by positivity)
    (by rw [Nat.card_Ico]; omega) hgen) (ENNReal.ofReal_le_ofReal ?_)
  have h5 : 0 ≤ M * ((n : ℝ) + 1) ^ 2 * tauOf d ^ (h / 2) := by positivity
  nlinarith

/-- A polynomial number of polynomially rare events. -/
theorem eventually_small (K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) (k p q : ℕ)
    (hq : p * k + k + 2 ≤ q) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, ((n : ℝ) + 1) * tauOf d ^ k ≤ 2 * K →
      B * ((n : ℝ) + 1) ^ p * tauOf d ^ q ≤ tauOf d ^ (k + 1) := by
  have hδ : (0 : ℝ) < 1 / (B * (2 * K) ^ p + 1) := by
    have : 0 ≤ B * (2 * K) ^ p := mul_nonneg hB (pow_nonneg (by linarith) _)
    exact div_pos one_pos (by linarith)
  filter_upwards [tauOf_tendsto.eventually (ge_mem_nhds hδ), eventually_gt_atTop 0]
    with d hdδ hd0
  intro n hn
  have hτ : 0 < tauOf d := tauOf_pos hd0
  have hτ1 : tauOf d ≤ 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    unfold tauOf
    rw [div_le_one (by positivity)]
    linarith
  have hBK : 0 ≤ B * (2 * K) ^ p := mul_nonneg hB (pow_nonneg (by linarith) _)
  have h1 : B * (2 * K) ^ p * tauOf d ≤ 1 := by
    rw [le_div_iff₀ (by linarith)] at hdδ
    nlinarith
  have h2 : B * ((n : ℝ) + 1) ^ p * tauOf d ^ q
      = B * (((n : ℝ) + 1) * tauOf d ^ k) ^ p * tauOf d ^ (q - p * k) := by
    rw [mul_pow, ← pow_mul, mul_comm k p, mul_assoc, mul_assoc, mul_assoc, ← pow_add,
      Nat.add_sub_cancel' (by omega)]
  rw [h2]
  have h3 : B * (((n : ℝ) + 1) * tauOf d ^ k) ^ p ≤ B * (2 * K) ^ p :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn p) hB
  have h4 : tauOf d ^ (q - p * k) ≤ tauOf d * tauOf d ^ (k + 1) := by
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hτ.le hτ1 (by omega)
  refine le_trans (mul_le_mul h3 h4 (pow_nonneg hτ.le _) hBK) ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg hτ.le _) h1

end ArwHighDim.Seeded.FarTools
