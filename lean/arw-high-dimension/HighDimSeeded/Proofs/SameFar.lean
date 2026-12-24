/-
Two vertices of one tree whose later one is far below their last common ancestor do not come close
(l.228-236).  Both are cut at the generation `t`, `m` steps above the later one; the two paths
below the cut are disjoint, so all their steps are fresh, and only the two ancestors above the cut
are asked to exist.
-/
import HighDimSeeded.UpperTrials
import HighDimSeeded.Proofs.Shared.FarMeet

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

namespace SameFar

open FarTools

variable {d : ℕ}

/-- A prescribed difference between the sum of `m` steps and the sum of `l` further steps. -/
private lemma diff_le (m : ℕ) (c : ℝ≥0∞)
    (hc : ∀ x : Site d, (Measure.pi fun _ : Fin m => stepLaw d) {e | ∑ i, e i = x} ≤ c)
    (l : ℕ) (y : Site d) :
    (Measure.pi fun _ : Fin (m + l) => stepLaw d)
      {e | ∑ i : Fin m, e (Fin.castAdd l i) = y + ∑ j : Fin l, e (Fin.natAdd m j)} ≤ c := by
  induction l generalizing y with
  | zero => simpa using hc y
  | succ l ih =>
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + l + 1) => stepLaw d)
      (Fin.last (m + l))
    set S : Set (Site d × (Fin (m + l) → Site d)) :=
      {q | ∑ i : Fin m, q.2 (Fin.castAdd l i)
        = (y + q.1) + ∑ j : Fin l, q.2 (Fin.natAdd m j)} with hS
    have hSm : MeasurableSet S := (Set.to_countable _).measurableSet
    have hpre : {e : Fin (m + (l + 1)) → Site d | ∑ i : Fin m, e (Fin.castAdd (l + 1) i)
          = y + ∑ j : Fin (l + 1), e (Fin.natAdd m j)}
        = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + l + 1) => Site d)
            (Fin.last (m + l))) ⁻¹' S := by
      ext e
      change _ ↔ ∑ i : Fin m, e ((Fin.last (m + l)).succAbove (Fin.castAdd l i))
          = (y + e (Fin.last (m + l)))
            + ∑ j : Fin l, e ((Fin.last (m + l)).succAbove (Fin.natAdd m j))
      simp only [Fin.succAbove_last]
      have h1 : ∀ i : Fin m, Fin.castAdd (l + 1) i = Fin.castSucc (Fin.castAdd l i) :=
        fun _ => rfl
      have h2 : ∀ j : Fin l, Fin.natAdd m (Fin.castSucc j) = Fin.castSucc (Fin.natAdd m j) :=
        fun _ => rfl
      have h3 : Fin.natAdd m (Fin.last l) = Fin.last (m + l) := rfl
      rw [Set.mem_ofPred_eq, Fin.sum_univ_castSucc (fun j : Fin (l + 1) => e (Fin.natAdd m j))]
      simp only [h1, h2, h3]
      rw [add_comm (∑ j : Fin l, e (Fin.castSucc (Fin.natAdd m j))), add_assoc]
    rw [hpre]
    refine (hmp.measure_preimage hSm.nullMeasurableSet).le.trans ?_
    rw [Measure.prod_apply hSm]
    refine le_trans (lintegral_mono (g := fun _ => c) fun a => ih (y + a)) ?_
    simp

/-- The steps of the two paths below the cut are fresh. -/
private lemma fresh_pair (hF : FreshStepStmt) (lam r : ℝ) (h : ℕ∞) (hd : 0 < d) (m l v v' : ℕ)
    (hm : m ≤ gen v) (hl : l = gen v' - (gen v - m))
    (hdis : ∀ i < m, ∀ j < l, parent^[i] v ≠ parent^[j] v') (z : Site d) (c : ℝ≥0∞)
    (hc : ∀ x : Site d, (Measure.pi fun _ : Fin m => stepLaw d) {e | ∑ i, e i = x} ≤ c) :
    marksLaw d lam r 1 {ω | (Alive false h ω (parent^[m] v) ∧ Alive false h ω (parent^[l] v')) ∧
        pos ω v - pos ω v' = z}
      ≤ c * marksLaw d lam r 1
          {ω | Alive false h ω (parent^[m] v) ∧ Alive false h ω (parent^[l] v')} := by
  set a := parent^[m] v with ha
  set a' := parent^[l] v' with ha'
  set f : Fin (m + l) → ℕ :=
    Fin.append (fun i : Fin m => parent^[i.val] v) (fun j : Fin l => parent^[j.val] v') with hf
  have hlv : l ≤ gen v' := by omega
  have hag : gen a = gen v - m := gen_iterate_parent _ _
  have hag' : gen a' ≤ gen a := by rw [hag, ha', gen_iterate_parent]; omega
  have hfl : ∀ i : Fin m, f (Fin.castAdd l i) = parent^[i.val] v := fun i => by
    rw [hf, Fin.append_left]
  have hfr : ∀ j : Fin l, f (Fin.natAdd m j) = parent^[j.val] v' := fun j => by
    rw [hf, Fin.append_right]
  have hfi : Function.Injective f := by
    intro p
    refine Fin.addCases (fun i => ?_) (fun j => ?_) p
    · intro q
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) q
      · intro hq
        rw [hfl, hfl] at hq
        have := congrArg gen hq
        rw [gen_iterate_parent, gen_iterate_parent] at this
        exact congrArg _ (Fin.ext (by omega))
      · intro hq
        rw [hfl, hfr] at hq
        exact absurd hq (hdis _ i.isLt _ j'.isLt)
    · intro q
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) q
      · intro hq
        rw [hfr, hfl] at hq
        exact absurd hq.symm (hdis _ i'.isLt _ j.isLt)
      · intro hq
        rw [hfr, hfr] at hq
        have := congrArg gen hq
        rw [gen_iterate_parent, gen_iterate_parent] at this
        exact congrArg _ (Fin.ext (by omega))
  have hlt : ∀ p, gen a < gen (f p) := by
    intro p
    refine Fin.addCases (fun i => ?_) (fun j => ?_) p
    · rw [hfl, hag, gen_iterate_parent]; omega
    · rw [hfr, hag, gen_iterate_parent]; omega
  set A : Site d → Set (Marks d) :=
    fun y => {ω | (Alive false h ω a ∧ Alive false h ω a') ∧ pos ω a - pos ω a' = y} with hA
  have hcongr : ∀ y, ∀ ω ω' : Marks d, (∀ k, gen k ≤ gen a → ω k = ω' k) →
      (ω ∈ A y ↔ ω' ∈ A y) := by
    intro y ω ω' H
    have H1 : ∀ k ≤ a, ω k = ω' k := fun k hk => H k (gen_mono hk)
    have H2 : ∀ k ≤ a', ω k = ω' k := fun k hk => H k ((gen_mono hk).trans hag')
    simp only [hA, Set.mem_ofPred_eq, Alive, data_congr false h a H1, pos_congr a H1,
      data_congr false h a' H2, pos_congr a' H2]
  have hAm : ∀ y, MeasurableSet (A y) := by
    intro y
    have he : A y = ⋃ u : Site d, {ω | Alive false h ω a ∧ pos ω a - u = y} ∩
        {ω | Alive false h ω a' ∧ pos ω a' = u} := by
      ext ω
      simp only [hA, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨_, ⟨h1, h3⟩, h2, rfl⟩
      · rintro ⟨u, ⟨h1, h3⟩, h2, h4⟩
        exact ⟨⟨h1, h2⟩, h4 ▸ h3⟩
    rw [he]
    exact MeasurableSet.iUnion fun u =>
      (measurableSet_vertex h a (fun p => p - u = y)).inter
        (measurableSet_vertex h a' (· = u))
  set T : Site d → Set (Fin (m + l) → Site d) := fun y =>
    {e | ∑ i : Fin m, e (Fin.castAdd l i) = (z - y) + ∑ j : Fin l, e (Fin.natAdd m j)} with hT
  have hsub : {ω : Marks d | (Alive false h ω a ∧ Alive false h ω a') ∧ pos ω v - pos ω v' = z}
      ⊆ ⋃ y, A y ∩ {ω | (fun p => (ω (f p)).1) ∈ T y} := by
    rintro ω ⟨h1, h2⟩
    refine Set.mem_iUnion.2 ⟨pos ω a - pos ω a', ⟨h1, rfl⟩, ?_⟩
    show ∑ i : Fin m, (ω (f (Fin.castAdd l i))).1
      = (z - (pos ω a - pos ω a')) + ∑ j : Fin l, (ω (f (Fin.natAdd m j))).1
    simp only [hfl, hfr]
    rw [← h2, pos_path ω m v hm, pos_path ω l v' hlv, ← ha, ← ha']
    abel
  have hterm : ∀ y, marksLaw d lam r 1 (A y ∩ {ω | (fun p => (ω (f p)).1) ∈ T y})
      ≤ c * marksLaw d lam r 1 (A y) := by
    intro y
    rw [hF d hd lam r 1 (gen a) (m + l) f hfi hlt (A y) (hAm y) (hcongr y) (T y), mul_comm]
    exact mul_le_mul' (diff_le m c hc l (z - y)) le_rfl
  refine le_trans (measure_mono hsub) (le_trans (measure_iUnion_le _) ?_)
  refine le_trans (ENNReal.tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl (le_of_eq ?_)
  rw [← measure_iUnion (fun y y' hy => ?_) hAm]
  · congr 1
    ext ω
    simp [hA]
  · exact Set.disjoint_left.2 fun ω h1 h2 => hy (h1.2.symm.trans h2.2)

/-- A sum over a generation through the ancestors `m` steps up. -/
private lemma sum_fiber (g m : ℕ) (hm : m ≤ g) (F : ℕ → ℝ≥0∞) :
    ∑ v ∈ genSet g, F (parent^[m] v) ≤ ((2 ^ m : ℕ) : ℝ≥0∞) * ∑ a ∈ genSet (g - m), F a := by
  have hmaps : ∀ v ∈ genSet g, parent^[m] v ∈ genSet (g - m) := by
    intro v hv
    have := mem_genSet_gen (parent^[m] v)
    rwa [gen_iterate_parent, gen_of_mem_genSet hv] at this
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => F a)
    fun v hv => by rw [(Finset.mem_filter.1 hv).2], Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul' (by exact_mod_cast card_fiber_le g m a hm) le_rfl

/-- The pairs of vertices of the generations `g' ≤ g`. -/
private lemma level_le (hF : FreshStepStmt) (lam r : ℝ) (h : ℕ∞) (hd : 0 < d) (R m g g' : ℕ)
    (hm : m ≤ g) (hg' : g' ≤ g) (x : Site d) (c : ℝ≥0∞)
    (hc : ∀ x : Site d, (Measure.pi fun _ : Fin m => stepLaw d) {e | ∑ i, e i = x} ≤ c) :
    ∑ v ∈ genSet g, ∑ v' ∈ genSet g', marksLaw d lam r 1
        {ω | (∀ a, Below a v → Below a v' → m ≤ gen v - gen a) ∧ Alive false h ω v ∧
          Alive false h ω v' ∧ dist1 (x + pos ω v) (x + pos ω v') ≤ R}
      ≤ (((2 * d + 1) ^ R : ℕ) : ℝ≥0∞) * c * (((2 ^ m : ℕ) : ℝ≥0∞) * ((2 ^ m : ℕ) : ℝ≥0∞)) *
          ∑ a ∈ genSet (g - m), ∑ b ∈ genSet (min g' (g - m)),
            marksLaw d lam r 1 {ω | Alive false h ω a ∧ Alive false h ω b} := by
  set μ := marksLaw d lam r 1 with hμ
  set l := g' - (g - m) with hl
  set F : ℕ → ℕ → ℝ≥0∞ := fun a b => μ {ω | Alive false h ω a ∧ Alive false h ω b} with hF'
  set k : ℝ≥0∞ := (((2 * d + 1) ^ R : ℕ) : ℝ≥0∞) * c with hk
  have hpair : ∀ v ∈ genSet g, ∀ v' ∈ genSet g', μ
        {ω | (∀ a, Below a v → Below a v' → m ≤ gen v - gen a) ∧ Alive false h ω v ∧
          Alive false h ω v' ∧ dist1 (x + pos ω v) (x + pos ω v') ≤ R}
      ≤ k * F (parent^[m] v) (parent^[l] v') := by
    intro v hv v' hv'
    have hgv : gen v = g := gen_of_mem_genSet hv
    have hgv' : gen v' = g' := gen_of_mem_genSet hv'
    by_cases hfar : ∀ a, Below a v → Below a v' → m ≤ gen v - gen a
    swap
    · refine le_trans (le_of_eq (measure_mono_null ?_ measure_empty)) zero_le
      exact fun ω hω => (hfar hω.1).elim
    have hdis : ∀ i < m, ∀ j < l, parent^[i] v ≠ parent^[j] v' := by
      intro i hi j hj heq
      have h1 : gen (parent^[i] v) = gen v - i := gen_iterate_parent _ _
      have h2 : gen (parent^[i] v) = gen v' - j := by rw [heq, gen_iterate_parent]
      have hb : Below (parent^[i] v) v := by
        refine ⟨by omega, ?_⟩
        rw [show gen v - gen (parent^[i] v) = i by omega]
      have hb' : Below (parent^[i] v) v' := by
        refine ⟨by omega, ?_⟩
        rw [show gen v' - gen (parent^[i] v) = j by omega, ← heq]
      have := hfar _ hb hb'
      omega
    have hsub : {ω : Marks d | (∀ a, Below a v → Below a v' → m ≤ gen v - gen a) ∧
          Alive false h ω v ∧ Alive false h ω v' ∧ dist1 (x + pos ω v) (x + pos ω v') ≤ R}
        ⊆ ⋃ z ∈ latticeBall d R,
            {ω | (Alive false h ω (parent^[m] v) ∧ Alive false h ω (parent^[l] v')) ∧
              pos ω v - pos ω v' = z} := by
      rintro ω ⟨-, h1, h2, h3⟩
      refine Set.mem_biUnion (x := pos ω v - pos ω v') (mem_latticeBall R _ ?_)
        ⟨⟨alive_iterate_parent h ω m v h1, alive_iterate_parent h ω l v' h2⟩, rfl⟩
      have he : pos ω v - pos ω v' = (x + pos ω v) - (x + pos ω v') := by abel
      rw [he]
      exact h3
    refine le_trans (measure_mono hsub) (le_trans (measure_biUnion_finset_le _ _) ?_)
    refine le_trans (Finset.sum_le_sum fun z _ => fresh_pair hF lam r h hd m l v v'
      (by omega) (by omega) hdis z c hc) ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' (by exact_mod_cast card_latticeBall_le d R) le_rfl) le_rfl
  refine le_trans (Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun v' hv' =>
    hpair v hv v' hv') ?_
  simp only [← Finset.mul_sum]
  rw [mul_assoc k]
  refine mul_le_mul' le_rfl ?_
  have hl' : l ≤ g' := by omega
  have hmin : g' - l = min g' (g - m) := by omega
  have hinner : ∀ a, ∑ v' ∈ genSet g', F a (parent^[l] v')
      ≤ ((2 ^ m : ℕ) : ℝ≥0∞) * ∑ b ∈ genSet (min g' (g - m)), F a b := by
    intro a
    refine le_trans (sum_fiber g' l hl' (F a)) ?_
    rw [hmin]
    refine mul_le_mul' ?_ le_rfl
    exact_mod_cast Nat.pow_le_pow_right two_pos (show l ≤ m by omega)
  refine le_trans (sum_fiber g m hm fun a => ∑ v' ∈ genSet g', F a (parent^[l] v')) ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => hinner a

/-- The pairs of existing vertices are bounded by the second moments. -/
private lemma pairs_le (lam r : ℝ) (h t t' : ℕ) :
    ∑ a ∈ genSet t, ∑ b ∈ genSet t',
        marksLaw d lam r 1 {ω | Alive false h ω a ∧ Alive false h ω b}
      ≤ (∫⁻ ω, (aliveN h t ω : ℝ≥0∞) ^ 2 ∂marksLaw d lam r 1)
        + ∫⁻ ω, (aliveN h t' ω : ℝ≥0∞) ^ 2 ∂marksLaw d lam r 1 := by
  classical
  have hm : ∀ a b : ℕ, MeasurableSet {ω : Marks d | Alive false h ω a ∧ Alive false h ω b} :=
    fun a b => (measurableSet_exists_vertex h a).inter (measurableSet_exists_vertex h b)
  have h1 : ∑ a ∈ genSet t, ∑ b ∈ genSet t',
        marksLaw d lam r 1 {ω | Alive false h ω a ∧ Alive false h ω b}
      = ∫⁻ ω, ∑ a ∈ genSet t, ∑ b ∈ genSet t',
          {ω : Marks d | Alive false h ω a ∧ Alive false h ω b}.indicator 1 ω
          ∂marksLaw d lam r 1 := by
    rw [lintegral_finsetSum _ fun a _ => Finset.measurable_sum _ fun b _ =>
      measurable_one.indicator (hm a b)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [lintegral_finsetSum _ fun b _ => measurable_one.indicator (hm a b)]
    exact Finset.sum_congr rfl fun b _ => (lintegral_indicator_one (hm a b)).symm
  have h2 : ∀ ω : Marks d, ∑ a ∈ genSet t, ∑ b ∈ genSet t',
        {ω : Marks d | Alive false h ω a ∧ Alive false h ω b}.indicator (1 : Marks d → ℝ≥0∞) ω
      = (aliveN h t ω : ℝ≥0∞) * (aliveN h t' ω : ℝ≥0∞) := by
    intro ω
    unfold aliveN
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases ha : Alive false h ω a <;> by_cases hb : Alive false h ω b <;>
      simp [ha, hb]
  have hN : ∀ s : ℕ, Measurable fun ω : Marks d => (aliveN h s ω : ℝ≥0∞) := by
    intro s
    have he : (fun ω : Marks d => (aliveN h s ω : ℝ≥0∞))
        = fun ω => ∑ a ∈ genSet s, {ω : Marks d | Alive false h ω a}.indicator 1 ω := by
      funext ω
      unfold aliveN
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Set.indicator_apply]
    rw [he]
    exact Finset.measurable_sum _ fun a _ =>
      measurable_one.indicator (measurableSet_exists_vertex h a)
  rw [h1, ← lintegral_add_left ((hN t).pow_const 2)]
  refine lintegral_mono fun ω => ?_
  rw [h2]
  have key : ∀ p q : ℕ, p * q ≤ p ^ 2 + q ^ 2 := by
    intro p q
    rcases le_total p q with hpq | hpq
    · exact le_trans (Nat.mul_le_mul_right q hpq) (by rw [sq q]; omega)
    · exact le_trans (Nat.mul_le_mul_left p hpq) (by rw [sq p]; omega)
  have := (Nat.cast_le (α := ℝ≥0∞)).2 (key (aliveN h t ω) (aliveN h t' ω))
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using this

private lemma below_zero (v : ℕ) : Below 0 v := by
  have h0 : gen 0 = 0 := by simp [gen, Nat.log2_eq_log_two]
  refine ⟨by omega, ?_⟩
  rw [h0, Nat.sub_zero]
  have h1 := succ_iterate_parent (gen v) v le_rfl
  have h2 := mem_genSet_gen v
  unfold genSet at h2
  rw [Finset.mem_Ico] at h2
  have h3 : (v + 1) / 2 ^ gen v = 1 := by
    refine Nat.div_eq_of_lt_le (by omega) ?_
    rw [show (1 + 1) * 2 ^ gen v = 2 ^ (gen v + 1) by rw [pow_succ]; ring]
    have : 2 ^ gen v ≤ 2 ^ (gen v + 1) := Nat.pow_le_pow_right two_pos (by omega)
    have h4 : 2 ^ (gen v + 1) = 2 * 2 ^ gen v := by rw [pow_succ, mul_comm]
    omega
  omega

end SameFar

open SameFar FarTools in
theorem SameFarStmt_holds : SameFarStmt := by
  intro hF hPB hS hP hR R m hRm lam hlam k h _ h4 hh K R₀ hK hR₀ e he hek
  have hh4 : 4 ≤ h := by omega
  obtain ⟨C, hC, HC⟩ := hPB (R h + h / 2)
  have h2j : 2 * (R h + h / 2) ≤ m h := by
    have := (hRm h).2.1
    omega
  obtain ⟨_, _, HT⟩ := tree_far hF hPB hS hP hR lam hlam R m hRm k h h4 hh4 K hK e he hek
  obtain ⟨Cs, ρ, d₀, hρ, H2⟩ := hS lam hlam h hh4
  set M : ℝ := max Cs 1 * Real.exp (2 * K) ^ 2 with hM
  have hM0 : 0 < M := by
    have : (0 : ℝ) < max Cs 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    positivity
  set Q : ℝ := 3 ^ R h * (2 ^ m h * 2 ^ m h) * C * 2 ^ (h / 2) * (2 * M) with hQ
  have hQ0 : 0 < Q := by positivity
  filter_upwards [HT, near_and_one_le hP hR lam hlam h hh4 k e he hek ρ hρ,
    eventually_ge_atTop d₀, eventually_gt_atTop 0, hek,
    eventually_small K ((R₀ + 1) * Q) (by linarith) (by positivity) k 4 (h / 2) (by omega)]
    with d hT hdr hd₀ hd0 hde hsmall
  intro n L b r γ V hV F U w x _ _ _ _ _ _ _
  set μ := marksLaw d lam r 1 with hμ
  have hτ : 0 < tauOf d := tauOf_pos hd0
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have he0 : 0 < e d := lt_of_lt_of_le (pow_pos hτ k) hde.1
  obtain ⟨hrρ, -, hγ'⟩ := hdr
  obtain ⟨hγ1, hγ2⟩ := hγ' γ V hV
  have hne : (n : ℝ) * e d ≤ K :=
    (le_div_iff₀ he0).1 (Nat.floor_le (div_nonneg (le_trans zero_le_one hK) he0.le))
  have hγn : γ ^ n ≤ Real.exp (2 * K) := by
    have h1 : γ ≤ Real.exp (2 * e d) := by
      have := Real.add_one_le_exp (2 * e d)
      linarith
    refine le_trans (pow_le_pow_left₀ (le_trans zero_le_one hγ1) h1 n) ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by linarith)
  -- the second moment up to the generation `n`
  have hsq : ∀ t ≤ n, ∫⁻ ω, (aliveN h t ω : ℝ≥0∞) ^ 2 ∂μ
      ≤ ENNReal.ofReal (M * (n + 1)) := by
    intro t ht
    have hγt : γ ^ (2 * t) ≤ Real.exp (2 * K) ^ 2 := by
      refine le_trans (pow_le_pow_right₀ hγ1 (Nat.mul_le_mul_left 2 ht)) ?_
      rw [mul_comm, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (le_trans zero_le_one hγ1) _) hγn 2
    refine le_trans (le_of_eq ?_) (le_trans (H2 d hd₀ _ hrρ γ V hV hγ1 t)
      (ENNReal.ofReal_le_ofReal ?_))
    · unfold aliveN
      congr
    · have htn : (t : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ ht
      have hγ0 : (0 : ℝ) ≤ γ ^ (2 * t) := pow_nonneg (le_trans zero_le_one hγ1) _
      have hC1 : (0 : ℝ) < max Cs 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      calc Cs * (t + 1) * γ ^ (2 * t) ≤ max Cs 1 * (n + 1) * Real.exp (2 * K) ^ 2 :=
            mul_le_mul (mul_le_mul (le_max_left _ _) htn (by positivity) hC1.le) hγt hγ0
              (by positivity)
        _ = M * (n + 1) := by rw [hM]; ring
  have hc : ∀ z : Site d, (Measure.pi fun _ : Fin (m h) => stepLaw d) {e | ∑ i, e i = z}
      ≤ ENNReal.ofReal (C / (d : ℝ) ^ (R h + h / 2)) := by
    intro z
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (HC d hd0 (m h) h2j z)
  set Ev : Fin b → ℕ → ℕ → Set (Marks d) := fun i v v' =>
    {ω | (∀ a, Below a v → Below a v' → m h ≤ gen v - gen a) ∧ Alive false h ω v ∧
      Alive false h ω v' ∧ dist1 (x i + pos ω v) (x i + pos ω v') ≤ R h} with hEv
  set One : Fin b → Set (Marks d) := fun i => ⋃ g ∈ Finset.Ico (m h) (n + 1),
    ⋃ g' ∈ Finset.range (g + 1), ⋃ v ∈ genSet g, ⋃ v' ∈ genSet g', Ev i v v' with hOne
  -- one pair of generations
  have hlev : ∀ i, ∀ g ∈ Finset.Ico (m h) (n + 1), ∀ g' ∈ Finset.range (g + 1),
      ∑ v ∈ genSet g, ∑ v' ∈ genSet g', μ (Ev i v v')
        ≤ ENNReal.ofReal (Q * (n + 1) * tauOf d ^ (h / 2)) := by
    intro i g hg g' hg'
    rw [Finset.mem_Ico] at hg
    rw [Finset.mem_range] at hg'
    refine le_trans (level_le hF lam r h hd0 (R h) (m h) g g' hg.1 (by omega) (x i) _ hc) ?_
    refine le_trans (mul_le_mul' le_rfl (le_trans (pairs_le lam r h (g - m h) _)
      (add_le_add (hsq (g - m h) (by omega)) (hsq (min g' (g - m h)) (by omega))))) ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_natCast (2 ^ m h), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (((2 * d + 1) ^ R h : ℕ) : ℝ) ≤ (3 * d) ^ R h := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : (3 * (d : ℝ)) ^ R h * (C / (d : ℝ) ^ (R h + h / 2))
          * (((2 ^ m h : ℕ) : ℝ) * ((2 ^ m h : ℕ) : ℝ)) * (M * (n + 1) + M * (n + 1))
        = Q * (n + 1) * tauOf d ^ (h / 2) := by
      have h3 : (2 : ℝ) ^ (h / 2) * tauOf d ^ (h / 2) = 1 / (d : ℝ) ^ (h / 2) := by
        rw [← mul_pow, ← one_div_pow]
        congr 1
        unfold tauOf
        field_simp
      have h4' : Q * (n + 1) * tauOf d ^ (h / 2)
          = 3 ^ R h * (2 ^ m h * 2 ^ m h) * C * (2 * M) * (n + 1)
            * (2 ^ (h / 2) * tauOf d ^ (h / 2)) := by
        rw [hQ]; ring
      rw [h4', h3, pow_add, mul_pow]
      push_cast
      field_simp
      ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)) (by positivity)
  have hn0 : (0 : ℝ) ≤ n + 1 := by positivity
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℝ≥0∞) (a : ℝ), s.card ≤ n + 1 →
      (∀ g ∈ s, f g ≤ ENNReal.ofReal a) → ∑ g ∈ s, f g ≤ ENNReal.ofReal ((n + 1) * a) := by
    intro s f a hs hf
    refine le_trans (Finset.sum_le_card_nsmul s f _ hf) ?_
    rw [nsmul_eq_mul, ENNReal.ofReal_mul hn0]
    refine mul_le_mul' ?_ le_rfl
    rw [← Nat.cast_add_one, ENNReal.ofReal_natCast]
    exact_mod_cast hs
  have hone : ∀ i, μ (One i)
      ≤ ENNReal.ofReal ((n + 1) * ((n + 1) * (Q * (n + 1) * tauOf d ^ (h / 2)))) := by
    intro i
    refine le_trans (measure_biUnion_finset_le _ _) ?_
    refine hsum _ _ _ (by rw [Nat.card_Ico]; omega) fun g hg => ?_
    refine le_trans (measure_biUnion_finset_le _ _) ?_
    refine hsum _ _ _ ?_ fun g' hg' => ?_
    · rw [Finset.mem_Ico] at hg
      rw [Finset.card_range]
      omega
    refine le_trans (measure_biUnion_finset_le _ _) (le_trans (Finset.sum_le_sum fun v _ =>
      measure_biUnion_finset_le _ _) ?_)
    exact hlev i g hg g' hg'
  have hsub : {ω : Fin b → Marks d | farSame R m h d n b F U w L x ω}
      ⊆ ⋃ i : Fin b, {ω | ω i ∈ toMeasurable μ (One i)} := by
    rintro ω ⟨i, v, v', hfar, hvn, hv'v, hv, hv', hdist⟩
    refine Set.mem_iUnion.2 ⟨i, subset_toMeasurable _ _ ?_⟩
    have hmv : m h ≤ gen v := by
      have h0 : gen 0 = 0 := by simp [gen, Nat.log2_eq_log_two]
      have := hfar 0 (below_zero v) (below_zero v')
      omega
    simp only [hOne, Set.mem_iUnion]
    refine ⟨gen v, Finset.mem_Ico.2 ⟨hmv, by omega⟩, gen v', Finset.mem_range.2 (by omega),
      v, mem_genSet_gen v, v', mem_genSet_gen v', ?_⟩
    exact ⟨hfar, hv, hv', hdist⟩
  have hall : bLaw d b lam r {ω | farSame R m h d n b F U w L x ω}
      ≤ ENNReal.ofReal ((R₀ + 1) * Q * (n + 1) ^ 4 * tauOf d ^ (h / 2)) := by
    refine le_trans (measure_mono hsub) (le_trans (measure_iUnion_fintype_le _ _) ?_)
    have hi : ∀ i : Fin b, bLaw d b lam r {ω | ω i ∈ toMeasurable μ (One i)}
        ≤ ENNReal.ofReal ((n + 1) * ((n + 1) * (Q * (n + 1) * tauOf d ^ (h / 2)))) := by
      intro i
      rw [bLaw_tree lam r i (measurableSet_toMeasurable _ _), measure_toMeasurable]
      exact hone i
    refine le_trans (Finset.sum_le_sum fun i _ => hi i) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast b, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb : (b : ℝ) ≤ (R₀ + 1) * (n + 1) := by
      have h1 : (b : ℝ) < R₀ * n + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hR₀.le (Nat.cast_nonneg _))
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h0 : (0 : ℝ) ≤ (n + 1) * ((n + 1) * (Q * (n + 1) * tauOf d ^ (h / 2))) := by
      positivity
    refine (mul_le_mul_of_nonneg_right hb h0).trans (le_of_eq ?_)
    ring
  refine le_trans (ENNReal.toReal_le_of_le_ofReal (by positivity) hall) ?_
  exact hsmall n (hT.1)

end ArwHighDim.Seeded
