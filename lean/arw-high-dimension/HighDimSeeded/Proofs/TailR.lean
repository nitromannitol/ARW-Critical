/-
The tail of the range (l.188): `R ≤ 1 + J`, and few visits repeat.

In the tree of depth `h` a vertex repeats only if its step hits one of fewer than `2^{h+1}` earlier
positions, which has probability at most `2^{h+1}/(2d)` whatever happened before. So the number of
repeats among the first `M` vertices has an exponential moment bounded by `(1 + p)^M`.
-/
import HighDimSeeded.Proofs.TailJ

set_option autoImplicit false

namespace ArwHighDim.Seeded

open MeasureTheory Filter Set ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology

variable {d : ℕ}

/-! ## One step -/

lemma TailR_step (d : ℕ) (hd : 0 < d) (S : Finset (Site d)) :
    stepLaw d ↑S ≤ (S.card : ℝ≥0∞) * ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
  have hinj : Function.Injective fun e : Fin d × Bool => nbr (0 : Site d) e := by
    rintro ⟨i, b⟩ ⟨j, c⟩ hij
    have h1 := congrFun hij i
    simp only [nbr, Function.update_self, Pi.zero_apply, zero_add] at h1
    by_cases hij' : i = j
    · subst hij'
      rw [Function.update_self] at h1
      cases b <;> cases c <;> simp at h1 ⊢
    · rw [Function.update_of_ne hij'] at h1
      cases b <;> simp at h1
  have hpt : ∀ z : Site d, stepLaw d {z} ≤ ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
    intro z
    unfold stepLaw
    rw [ite_eq_left hd]
    simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
    refine mul_le_of_le_one_right zero_le ?_
    have h1 : ∀ e : Fin d × Bool, Measure.dirac (nbr (0 : Site d) e) {z}
        = if nbr (0 : Site d) e = z then 1 else 0 := by
      intro e
      rw [Measure.dirac_apply' _ (measurableSet_singleton z)]
      simp [indicator_apply]
    simp only [h1, Finset.sum_boole]
    have h2 : (Finset.univ.filter fun e : Fin d × Bool => nbr (0 : Site d) e = z).card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb => hinj ?_
      rw [Finset.mem_filter] at ha hb
      simp only [ha.2, hb.2]
    exact_mod_cast h2
  calc stepLaw d ↑S = stepLaw d (⋃ z ∈ S, {z}) := by
        congr 1; ext x; simp
    _ ≤ ∑ z ∈ S, stepLaw d {z} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _z ∈ S, ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := Finset.sum_le_sum fun z _ => hpt z
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ## The consulted subtree -/

lemma TailR_parent_iter (m j : ℕ) : parent^[m] j = (j + 1) / 2 ^ m - 1 := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    have h1 : parent j + 1 = (j + 1) / 2 ∨ j = 0 := by unfold parent; omega
    rcases h1 with h1 | rfl
    · rw [h1, Nat.div_div_eq_div_mul, pow_succ, mul_comm (2 ^ m)]
    · have h2 : (1 : ℕ) / 2 ^ (m + 1) = 0 :=
        Nat.div_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero m))
      have h3 : parent 0 = 0 := rfl
      simp only [h3, zero_add]
      rw [h2]
      have : (1 : ℕ) / 2 ^ m ≤ 1 := Nat.div_le_self _ _
      omega

/-- The vertices of the first `h` generations below `u`. -/
def TailR_block (h u : ℕ) : Finset ℕ :=
  (Finset.range (h + 1)).biUnion fun m => Finset.Ico (2 ^ m * (u + 1) - 1) (2 ^ m * (u + 1) - 1 + 2 ^ m)

lemma TailR_block_card (h u : ℕ) : (TailR_block h u).card ≤ 2 ^ (h + 1) := by
  refine le_trans Finset.card_biUnion_le ?_
  simp only [Nat.card_Ico, Nat.add_sub_cancel_left]
  have : ∀ k, ∑ m ∈ Finset.range k, 2 ^ m ≤ 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
  exact this _

lemma TailR_mem_block (h v j : ℕ) (hj : j < v) (hb : Below (top h v) j) :
    j ∈ TailR_block h (top h v) := by
  obtain ⟨hg, hp⟩ := hb
  set u := top h v with hu
  have hgen : gen j ≤ gen v := by
    unfold gen
    simp only [Nat.log2_eq_log_two]
    exact Nat.log_mono_right (by omega)
  have htop : gen v ≤ gen u + h := by
    have h1 : ∀ m k : ℕ, m ≤ gen k → gen (parent^[m] k) + m = gen k := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro k hk
        have hk0 : k ≠ 0 := by
          rintro rfl
          simp [gen, Nat.log2_eq_log_two] at hk
        have h2 : gen (parent k) + 1 = gen k := by
          unfold gen parent
          simp only [Nat.log2_eq_log_two]
          have e : (k - 1) / 2 + 1 = (k + 1) / 2 := by omega
          rw [e, Nat.log_div_base]
          have : 1 ≤ Nat.log 2 (k + 1) := Nat.le_log_of_pow_le one_lt_two (by omega)
          omega
        rw [Function.iterate_succ_apply]
        have := ih (parent k) (by omega)
        omega
    have h3 : u = parent^[min h (gen v)] v := by
      rw [hu]
      unfold top
      congr 2
    have h4 := h1 (min h (gen v)) v (min_le_right _ _)
    rw [← h3] at h4
    omega
  set m := gen j - gen u with hm
  refine Finset.mem_biUnion.2 ⟨m, Finset.mem_range.2 (by omega), ?_⟩
  rw [TailR_parent_iter] at hp
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have h5 : 1 ≤ (j + 1) / 2 ^ m := by
    rw [Nat.le_div_iff_mul_le hpos, one_mul]
    have h6 : 2 ^ gen j ≤ j + 1 := by
      unfold gen
      rw [Nat.log2_eq_log_two]
      exact Nat.pow_log_le_self 2 (Nat.succ_ne_zero j)
    exact le_trans (Nat.pow_le_pow_right two_pos (by omega)) h6
  have h7 : (j + 1) / 2 ^ m = u + 1 := by omega
  have h8 := Nat.div_add_mod (j + 1) (2 ^ m)
  rw [h7] at h8
  have h9 := Nat.mod_lt (j + 1) hpos
  have h10 : 0 < 2 ^ m * (u + 1) := Nat.mul_pos hpos (Nat.succ_pos _)
  rw [Finset.mem_Ico]
  omega

/-! ## The product measure, one coordinate at a time -/

lemma TailR_lintegral_update (lam r p : ℝ) (v : ℕ) (f : Marks d → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, f ω ∂marksLaw d lam r p
      = ∫⁻ ω, ∫⁻ m, f (Function.update ω v m) ∂markLaw d lam r p ∂marksLaw d lam r p := by
  have hprob : IsProbabilityMeasure (marksLaw d lam r p) := by unfold marksLaw; infer_instance
  have hg : Measurable fun q : Marks d × Mark d => Function.update q.1 v q.2 := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i = v
    · subst hi; simp only [Function.update_self]; exact measurable_snd
    · simp only [Function.update_of_ne hi]; exact (measurable_pi_apply i).comp measurable_fst
  have hmap : ((marksLaw d lam r p).prod (markLaw d lam r p)).map
      (fun q => Function.update q.1 v q.2) = marksLaw d lam r p := by
    conv_rhs => unfold marksLaw
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    rw [Measure.map_apply hg (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
    have h1 : (fun q : Marks d × Mark d => Function.update q.1 v q.2) ⁻¹' (Set.pi (↑s) t)
        = (Set.pi (↑(s.erase v)) t) ×ˢ (if v ∈ s then t v else Set.univ) := by
      ext ⟨ω, m⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, ?_⟩
        · have := h i hi.2
          rwa [Function.update_of_ne hi.1] at this
        · split
          · rename_i hv
            have := h v hv
            rwa [Function.update_self] at this
          · trivial
      · rintro ⟨h1, h2⟩ i hi
        by_cases hiv : i = v
        · subst hiv
          rw [ite_eq_left hi] at h2
          rwa [Function.update_self]
        · rw [Function.update_of_ne hiv]
          exact h1 i ⟨hiv, hi⟩
    rw [h1, Measure.prod_prod]
    have h2 : marksLaw d lam r p (Set.pi (↑(s.erase v)) t)
        = ∏ i ∈ s.erase v, markLaw d lam r p (t i) := by
      unfold marksLaw
      exact Measure.infinitePi_pi _ fun i _ => ht i
    rw [h2]
    split
    · rename_i hv
      exact Finset.prod_erase_mul s (fun i => markLaw d lam r p (t i)) hv
    · rename_i hv
      rw [measure_univ, mul_one, Finset.erase_eq_of_notMem hv]
  conv_lhs => rw [← hmap]
  rw [lintegral_map hf hg, lintegral_prod (fun q => f (Function.update q.1 v q.2))
    (hf.comp hg).aemeasurable]

/-! ## The number of repeats -/

/-- `v` is one of the first `M` vertices. -/
def TailR_Q (h M : ℕ) (ω : Marks d) (v : ℕ) : Prop :=
  Alive true h ω v ∧ rankA true h ω v < M

/-- `v` is one of the first `M` vertices and its visit is not new. -/
def TailR_X (h M : ℕ) (ω : Marks d) (v : ℕ) : Prop :=
  TailR_Q h M ω v ∧ ¬ IsNew true h ω v

lemma TailR_rank_meas (seed : Bool) (h : ℕ∞) (v : ℕ) :
    Measurable fun ω : Marks d => rankA seed h ω v := by
  classical
  induction v with
  | zero => simp [rankA]
  | succ v ih =>
    simp only [TailJ_rank_succ]
    exact ih.add (Measurable.ite (TailJ_alive_meas seed h v) measurable_const measurable_const)

lemma TailR_Q_meas (h M v : ℕ) : MeasurableSet {ω : Marks d | TailR_Q h M ω v} :=
  (TailJ_alive_meas true h v).inter
    (measurableSet_lt (TailR_rank_meas true h v) measurable_const)

lemma TailR_X_meas (h M v : ℕ) : MeasurableSet {ω : Marks d | TailR_X h M ω v} :=
  (TailR_Q_meas h M v).inter (TailJ_isNew_meas true h v).compl

/-- What is at `j < v` does not depend on the mark at `v`. -/
lemma TailR_update_lt (h : ℕ∞) (ω : Marks d) (v j : ℕ) (m : Mark d) (hj : j < v) :
    pos (Function.update ω v m) j = pos ω j
      ∧ data true h (Function.update ω v m) j = data true h ω j := by
  have h1 : ∀ i ≤ j, Function.update ω v m i = ω i := fun i hi =>
    Function.update_of_ne (by omega) _ _
  exact ⟨TailJ_pos_congr _ _ j h1, TailJ_data_congr true h _ _ j h1⟩

lemma TailR_rank_update (h : ℕ∞) (ω : Marks d) (v k : ℕ) (m : Mark d) (hk : k ≤ v) :
    rankA true h (Function.update ω v m) k = rankA true h ω k := by
  classical
  unfold rankA
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  have hj' : j < v := lt_of_lt_of_le (Finset.mem_range.1 hj) hk
  unfold Alive
  rw [(TailR_update_lt h ω v j m hj').2]

/-- Whether `v ≠ 0` exists does not depend on the step which leads to it. -/
lemma TailR_alive_update (h : ℕ∞) (ω : Marks d) (v : ℕ) (hv : v ≠ 0) (e e' : Site d)
    (rest : Bool × Bool × Bool) :
    Alive true h (Function.update ω v (e, rest)) v
      ↔ Alive true h (Function.update ω v (e', rest)) v := by
  have hp : parent v < v := by unfold parent; omega
  unfold Alive
  rw [data.eq_def true h (Function.update ω v (e, rest)) v,
    data.eq_def true h (Function.update ω v (e', rest)) v]
  simp only [hv, dite_false, (TailR_update_lt h ω v _ _ hp).2, Function.update_self,
    Function.update_of_ne hp.ne]

open scoped Classical in
/-- One factor of the supermartingale. -/
noncomputable def TailR_F (h M : ℕ) (c : ℝ≥0∞) (v : ℕ) (ω : Marks d) : ℝ≥0∞ :=
  (if TailR_X h M ω v then 2 else 1) * (if TailR_Q h M ω v then c⁻¹ else 1)

lemma TailR_F_meas (h M : ℕ) (c : ℝ≥0∞) (v : ℕ) :
    Measurable (TailR_F h M c v : Marks d → ℝ≥0∞) := by
  classical
  exact (Measurable.ite (TailR_X_meas h M v) measurable_const measurable_const).mul
    (Measurable.ite (TailR_Q_meas h M v) measurable_const measurable_const)

/-- The conditional expectation of one factor is at most one. -/
lemma TailR_F_int (lam r : ℝ) (hd : 0 < d) (h M v : ℕ) (c : ℝ≥0∞)
    (hc : c = 1 + ((2 ^ (h + 1) : ℕ) : ℝ≥0∞) * ((2 * d : ℕ) : ℝ≥0∞)⁻¹) (ω : Marks d) :
    ∫⁻ m, TailR_F h M c v (Function.update ω v m) ∂markLaw d lam r 1 ≤ 1 := by
  classical
  have hc1 : 1 ≤ c := by rw [hc]; exact le_self_add
  by_cases hv : v = 0
  · -- the root is a new visit
    refine le_trans (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun m => ?_) (by simp)
    have hX : ¬ TailR_X h M (Function.update ω v m) v := by
      rintro ⟨_, h2⟩
      subst hv
      exact h2 fun j hj => absurd hj (Nat.not_lt_zero _)
    unfold TailR_F
    rw [ite_eq_right hX, one_mul]
    split
    · exact ENNReal.inv_le_one.2 hc1
    · exact le_rfl
  have hp : parent v < v := by unfold parent; omega
  have hmeas : Measurable fun m : Mark d => TailR_F h M c v (Function.update ω v m) :=
    measurable_of_countable _
  unfold markLaw
  rw [lintegral_prod_symm _ hmeas.aemeasurable]
  set ρ := (coin01 (sOf lam)).prod ((coin01 r).prod (coin01 (1 : ℝ))) with hρ
  refine le_trans (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun rest => ?_) (by simp)
  -- the set of steps which lead to a repeat
  set S : Finset (Site d) := (TailR_block h (top h v)).image
    fun j => pos ω j - pos ω (parent v) with hS
  set q : Prop := TailR_Q h M (Function.update ω v ((0 : Site d), rest)) v with hq
  have hQ : ∀ e : Site d, TailR_Q h M (Function.update ω v (e, rest)) v ↔ q := by
    intro e
    rw [hq]
    unfold TailR_Q
    rw [TailR_alive_update h ω v hv e 0 rest, TailR_rank_update h ω v v _ le_rfl,
      TailR_rank_update h ω v v _ le_rfl]
  have hX : ∀ e : Site d, TailR_X h M (Function.update ω v (e, rest)) v → q ∧ e ∈ S := by
    intro e he
    refine ⟨(hQ e).1 he.1, ?_⟩
    have h2 := he.2
    unfold IsNew at h2
    push Not at h2
    obtain ⟨j, hj, _, hb, hpos⟩ := h2
    refine Finset.mem_image.2 ⟨j, TailR_mem_block h v j hj hb, ?_⟩
    have h3 : pos (Function.update ω v (e, rest)) v = pos ω (parent v) + e := by
      obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv
      rw [pos, (TailR_update_lt h ω (w + 1) _ _ hp).1, Function.update_self]
    rw [(TailR_update_lt h ω v j _ hj).1, h3] at hpos
    rw [hpos]; abel
  by_cases hqq : q
  · have h1 : ∀ e : Site d, TailR_F h M c v (Function.update ω v (e, rest))
        ≤ (1 + (↑S : Set (Site d)).indicator 1 e) * c⁻¹ := by
      intro e
      unfold TailR_F
      rw [ite_eq_left ((hQ e).2 hqq)]
      refine mul_le_mul_left ?_ _
      split
      · rename_i hx
        rw [indicator_of_mem (Finset.mem_coe.2 (hX e hx).2), Pi.one_apply, one_add_one_eq_two]
      · exact le_self_add
    refine le_trans (lintegral_mono h1) ?_
    rw [lintegral_mul_const _ (measurable_of_countable _),
      lintegral_add_left measurable_const, lintegral_indicator_one (S.measurableSet),
      lintegral_const, measure_univ, mul_one]
    have h2 : 1 + stepLaw d ↑S ≤ c := by
      rw [hc]
      gcongr
      refine le_trans (TailR_step d hd S) (mul_le_mul_left ?_ _)
      exact_mod_cast le_trans Finset.card_image_le (TailR_block_card h _)
    exact le_trans (mul_le_mul_left h2 _) (ENNReal.mul_inv_le_one c)
  · refine le_trans (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun e => ?_) (by simp)
    unfold TailR_F
    rw [ite_eq_right (mt (hQ e).1 hqq), ite_eq_right (fun hx => hqq (hX e hx).1), one_mul]

lemma TailR_Z (lam r : ℝ) (hd : 0 < d) (h M : ℕ) (c : ℝ≥0∞)
    (hc : c = 1 + ((2 ^ (h + 1) : ℕ) : ℝ≥0∞) * ((2 * d : ℕ) : ℝ≥0∞)⁻¹) (V : ℕ) :
    ∫⁻ ω, ∏ v ∈ Finset.range V, TailR_F h M c v ω ∂marksLaw d lam r 1 ≤ 1 := by
  classical
  induction V with
  | zero =>
    have hprob : IsProbabilityMeasure (marksLaw d lam r 1) := by unfold marksLaw; infer_instance
    simp
  | succ V ih =>
    have hm : Measurable fun ω : Marks d => ∏ v ∈ Finset.range (V + 1), TailR_F h M c v ω :=
      Finset.measurable_prod _ fun v _ => TailR_F_meas h M c v
    rw [TailR_lintegral_update lam r 1 V _ hm]
    refine le_trans (lintegral_mono fun ω => ?_) ih
    have h1 : ∀ m, ∏ v ∈ Finset.range (V + 1), TailR_F h M c v (Function.update ω V m)
        = (∏ v ∈ Finset.range V, TailR_F h M c v ω)
          * TailR_F h M c V (Function.update ω V m) := by
      intro m
      rw [Finset.prod_range_succ]
      congr 1
      refine Finset.prod_congr rfl fun v hv => ?_
      have hv' : v < V := Finset.mem_range.1 hv
      have hup := TailR_update_lt (d := d) h ω V
      have hQ : TailR_Q h M (Function.update ω V m) v ↔ TailR_Q h M ω v := by
        unfold TailR_Q Alive
        rw [(hup v m hv').2, TailR_rank_update h ω V v m hv'.le]
      have hN : IsNew true h (Function.update ω V m) v ↔ IsNew true h ω v := by
        unfold IsNew Alive
        refine forall₂_congr fun j hj => ?_
        rw [(hup j m (hj.trans hv')).2, (hup j m (hj.trans hv')).1, (hup v m hv').1]
      unfold TailR_F TailR_X
      simp only [hQ, hN]
      try (split_ifs <;> rfl)
    simp only [h1]
    rw [lintegral_const_mul _ (measurable_of_countable _)]
    exact mul_le_of_le_one_right zero_le (TailR_F_int lam r hd h M V c hc ω)

open scoped Classical in
lemma TailR_count_Q (h M : ℕ) (ω : Marks d) (V : ℕ) :
    ((Finset.range V).filter fun v => TailR_Q h M ω v).card ≤ M := by
  have h1 : ∀ V, ((Finset.range V).filter fun v => TailR_Q h M ω v).card
      ≤ min (rankA true h ω V) M := by
    intro V
    induction V with
    | zero => simp
    | succ V ih =>
      rw [Finset.range_add_one, Finset.filter_insert, TailJ_rank_succ]
      by_cases hQ : TailR_Q h M ω V
      · rw [ite_eq_left hQ, Finset.card_insert_of_notMem (by simp), ite_eq_left hQ.1]
        have h2 := hQ.2
        omega
      · rw [ite_eq_right hQ]
        refine le_trans ih (min_le_min_right _ (Nat.le_add_right _ _))
  exact le_trans (h1 V) (min_le_right _ _)

open scoped Classical in
/-- The exponential bound for the number of repeats. -/
lemma TailR_repeats (lam r : ℝ) (hd : 0 < d) (h M K : ℕ) :
    marksLaw d lam r 1 {ω | ∃ V, K ≤ ((Finset.range V).filter fun v => TailR_X h M ω v).card}
      ≤ (1 + ((2 ^ (h + 1) : ℕ) : ℝ≥0∞) * ((2 * d : ℕ) : ℝ≥0∞)⁻¹) ^ M * (2 ^ K)⁻¹ := by
  set c : ℝ≥0∞ := 1 + ((2 ^ (h + 1) : ℕ) : ℝ≥0∞) * ((2 * d : ℕ) : ℝ≥0∞)⁻¹ with hc
  have hc0 : c ≠ 0 := (lt_of_lt_of_le one_pos (le_self_add)).ne'
  have hct : c ≠ ⊤ := by
    rw [hc]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.2 ?_)⟩
    exact_mod_cast (by omega : 2 * d ≠ 0)
  have hmono : Monotone fun V => {ω : Marks d |
      K ≤ ((Finset.range V).filter fun v => TailR_X h M ω v).card} := by
    intro a b hab ω hω
    exact le_trans hω (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.range_mono hab)))
  rw [ofPred_exists, hmono.measure_iUnion]
  refine iSup_le fun V => ?_
  have hm : Measurable fun ω : Marks d => ∏ v ∈ Finset.range V, TailR_F h M c v ω :=
    Finset.measurable_prod _ fun v _ => TailR_F_meas h M c v
  -- on the event the product is large
  have hbig : {ω : Marks d | K ≤ ((Finset.range V).filter fun v => TailR_X h M ω v).card}
      ⊆ {ω | 2 ^ K * (c ^ M)⁻¹ ≤ ∏ v ∈ Finset.range V, TailR_F h M c v ω} := by
    intro ω hω
    unfold TailR_F
    simp only [mem_ofPred_eq, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const,
      one_pow, mul_one]
    refine mul_le_mul' (pow_le_pow_right₀ one_le_two hω) ?_
    rw [← ENNReal.inv_pow]
    exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (le_self_add) (TailR_count_Q h M ω V))
  have h1 := mul_meas_ge_le_lintegral (μ := marksLaw d lam r 1) hm (2 ^ K * (c ^ M)⁻¹)
  have h2 := h1.trans (TailR_Z lam r hd h M c hc V)
  refine le_trans (measure_mono hbig) ?_
  have hcM0 : c ^ M ≠ 0 := pow_ne_zero _ hc0
  have hcMt : c ^ M ≠ ⊤ := ENNReal.pow_ne_top hct
  have h2K0 : (2 : ℝ≥0∞) ^ K ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2Kt : (2 : ℝ≥0∞) ^ K ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  set P := marksLaw d lam r 1 {ω | 2 ^ K * (c ^ M)⁻¹ ≤ ∏ v ∈ Finset.range V, TailR_F h M c v ω}
  calc P = (c ^ M * (2 ^ K)⁻¹) * ((2 ^ K * (c ^ M)⁻¹) * P) := by
        have e : (c ^ M * (2 ^ K)⁻¹) * (2 ^ K * (c ^ M)⁻¹) = 1 := by
          rw [mul_assoc, ← mul_assoc ((2 : ℝ≥0∞) ^ K)⁻¹, ENNReal.inv_mul_cancel h2K0 h2Kt,
            one_mul, ENNReal.mul_inv_cancel hcM0 hcMt]
        rw [← mul_assoc, e, one_mul]
    _ ≤ (c ^ M * (2 ^ K)⁻¹) * 1 := mul_le_mul_right h2 _
    _ = c ^ M * (2 ^ K)⁻¹ := mul_one _

/-! ## The range on the good event -/

open scoped Classical in
/-- Many vertices and few repeats give many new visits, in the tree of full history too. -/
lemma TailR_lower (h M N K : ℕ) (ω : Marks d) (hMN : M ≤ N)
    (hgood : ω ∉ TailJ_bad h N d)
    (hM : (M : ℝ≥0∞) ≤ ∑' k, if Alive true h ω k then (1 : ℝ≥0∞) else 0)
    (hrep : ¬ ∃ V, K ≤ ((Finset.range V).filter fun v => TailR_X h M ω v).card) :
    ((M - K : ℕ) : ℝ≥0∞) ≤ newCount true ⊤ ω := by
  have hex : ∃ V, M ≤ rankA true h ω V := by
    by_contra hc
    push Not at hc
    cases M with
    | zero => exact absurd (hc 0) (Nat.not_lt_zero _)
    | succ M =>
      have h1 : (∑' k, if Alive true h ω k then (1 : ℝ≥0∞) else 0) ≤ M := by
        refine ENNReal.tsum_le_of_sum_range_le fun V => ?_
        rw [Finset.sum_boole]
        have := hc V
        unfold rankA at this
        exact_mod_cast Nat.lt_succ_iff.1 this
      have h2 := hM.trans h1
      have h3 : M + 1 ≤ M := by exact_mod_cast h2
      omega
  set v₀ := Nat.find hex with hv₀
  have hv0 : M ≤ rankA true h ω v₀ := Nat.find_spec hex
  have hlt : ∀ j < v₀, rankA true h ω j < M := fun j hj => not_le.1 (Nat.find_min hex hj)
  have hg : ∀ v, Alive true h ω v → rankA true h ω v < N →
      data true ⊤ ω v = data true h ω v ∧ (IsNew true ⊤ ω v ↔ IsNew true h ω v) := by
    intro v ha hr
    constructor
    · by_contra hne
      exact hgood ⟨v, ha, hr, Or.inl hne⟩
    · by_contra hne
      exact hgood ⟨v, ha, hr, Or.inr hne⟩
  have hag := TailJ_agree h ω N (fun v ha hr => (hg v ha hr).1) v₀
    (fun j hj => lt_of_lt_of_le (hlt j hj) hMN)
  set F := (Finset.range v₀).filter fun v => Alive true h ω v with hF
  have hFcard : M ≤ F.card := hv0
  have hXF : (F.filter fun v => ¬ IsNew true h ω v).card < K := by
    refine lt_of_le_of_lt (Finset.card_le_card fun v hv => ?_)
      (not_le.1 fun hK => hrep ⟨v₀, hK⟩)
    rw [Finset.mem_filter, hF, Finset.mem_filter] at hv
    rw [Finset.mem_filter]
    exact ⟨hv.1.1, ⟨hv.1.2, hlt v (Finset.mem_range.1 hv.1.1)⟩, hv.2⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := F) (fun v => IsNew true h ω v)
  have hcard : M - K ≤ (F.filter fun v => IsNew true h ω v).card := by omega
  have hsub : ∀ v ∈ F.filter (fun v => IsNew true h ω v), Alive true ⊤ ω v ∧ IsNew true ⊤ ω v := by
    intro v hv
    rw [Finset.mem_filter, hF, Finset.mem_filter] at hv
    have hv1 : v < v₀ := Finset.mem_range.1 hv.1.1
    exact ⟨(hag v hv1).1.2 hv.1.2,
      (hg v hv.1.2 (lt_of_lt_of_le (hlt v hv1) hMN)).2.2 hv.2⟩
  unfold newCount
  refine le_trans ?_ (ENNReal.sum_le_tsum (F.filter fun v => IsNew true h ω v))
  rw [Finset.sum_congr rfl fun v hv => ite_eq_left (hsub v hv), Finset.sum_const, nsmul_eq_mul,
    mul_one]
  exact_mod_cast hcard

/-! ## The limit law is continuous in the level -/

lemma TailR_tailLimit_cont (lam a x : ℝ) (hlam : 0 < lam) (hx : 0 < x) :
    ContinuousAt (tailLimit lam a) x := by
  have hs : 0 < sOf lam := div_pos hlam (by linarith)
  have hu : 0 < uOf lam := by
    unfold uOf sOf
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  set f : ℝ → ℝ := fun y => y ^ (-(3 / 2) : ℝ) * Real.exp (-(a ^ 2 * y) / (4 * sOf lam * uOf lam))
    with hf
  have hfm : Measurable f := by
    rw [hf]
    exact (measurable_id.pow_const _).mul
      (((measurable_const.mul measurable_id).neg.div_const _).exp)
  have hint : IntegrableOn f (Ioi (x / 2)) := by
    refine Integrable.mono' (g := fun y => y ^ (-(3 / 2) : ℝ))
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)) hfm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y (hy : x / 2 < y) => ?_)
    have hy0 : 0 < y := lt_trans (by linarith) hy
    rw [hf, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hy0.le _)
      (Real.exp_nonneg _))]
    refine mul_le_of_le_one_right (Real.rpow_nonneg hy0.le _) (Real.exp_le_one_iff.2 ?_)
    refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg (sq_nonneg a) hy0.le)) ?_
    positivity
  have h1 : ContinuousAt (fun z => ∫ y in Ioi z, f y) x := by
    have h2 : ∀ z ∈ Ioi (x / 2), ∫ y in Ioi z, f y
        = (∫ y in Ioi (x / 2), f y) - ∫ y in (x / 2)..z, f y := by
      intro z (hz : x / 2 < z)
      rw [← intervalIntegral.integral_Ioi_sub_Ioi hint hz.le]
      ring
    have h3 : ContinuousOn (fun z => ∫ y in (x / 2)..z, f y) (Icc (x / 2) (2 * x)) := by
      have h4 : IntervalIntegrable f volume (x / 2) (2 * x) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
          (hint.mono_set Ioc_subset_Ioi_self)
      have := intervalIntegral.continuousOn_primitive_interval' h4 left_mem_uIcc
      rwa [uIcc_of_le (by linarith)] at this
    have h5 : ContinuousAt (fun z => (∫ y in Ioi (x / 2), f y) - ∫ y in (x / 2)..z, f y) x :=
      continuousAt_const.sub (h3.continuousAt (Icc_mem_nhds (by linarith) (by linarith)))
    refine h5.congr ?_
    filter_upwards [Ioi_mem_nhds (show x / 2 < x by linarith)] with z hz
    exact (h2 z hz).symm
  unfold tailLimit
  exact continuousAt_const.add (continuousAt_const.mul h1)

/-! ## The theorem -/

theorem TailRStmt_holds : TailRStmt := by
  intro hTJ _ hCouple _ hWalk hRh lam hlam k h hk h4 hh n hn hnD r a hra x hx
  have hJ := hTJ lam hlam k h hk h4 hh n hn hnD r a hra
  refine ⟨hJ x hx, ?_⟩
  have h4h : 4 ≤ h := by omega
  have hs0 : 0 < sOf lam := div_pos hlam (by linarith)
  have hs1 : sOf lam < 1 := by
    unfold sOf; rw [div_lt_one (by linarith)]; linarith
  have hr : Tendsto r atTop (𝓝 (sOf lam)) :=
    TailJ_r_tendsto hRh lam hlam h h4h n hn r a hra
  obtain ⟨ρ, hρ, hC⟩ := hCouple lam hlam k h hk h4 hh
  have hnR : Tendsto (fun d => (n d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  set PJ : ℝ → ℕ → ℝ := fun y d => Real.sqrt (n d) *
    (law d lam (r d)).real {ω | ENNReal.ofReal (y * n d) ≤ (J ω : ℝ≥0∞)} with hPJ
  set PR : ℕ → ℝ := fun d => Real.sqrt (n d) *
    (law d lam (r d)).real {ω | ENNReal.ofReal (x * n d) ≤ (R ω : ℝ≥0∞)} with hPR
  show Tendsto PR atTop (𝓝 (tailLimit lam a x))
  have hcont := TailR_tailLimit_cont lam a x hlam hx
  have h2d : Tendsto (fun d : ℕ => ((2 * d : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).inv_tendsto_atTop
  -- common facts for large `d`
  have hcommon : ∀ᶠ d in atTop, 0 < d ∧ r d ∈ Set.Icc (0 : ℝ) 1 ∧ |r d - sOf lam| ≤ ρ := by
    have hrρ : ∀ᶠ d in atTop, |r d - sOf lam| ≤ ρ := by
      have := (Metric.tendsto_nhds.1 hr) ρ hρ
      filter_upwards [this] with d hd
      exact le_of_lt (by simpa [Real.dist_eq] using hd)
    filter_upwards [eventually_gt_atTop 0, hr.eventually_const_lt hs0,
      hr.eventually_lt_const hs1, hrρ] with d h1 h2 h3 h4'
    exact ⟨h1, ⟨h2.le, h3.le⟩, h4'⟩
  -- the upper bound
  have hupper : ∀ x' : ℝ, 0 < x' → x' < x → ∀ᶠ d in atTop, PR d ≤ PJ x' d := by
    intro x' hx' hxx
    filter_upwards [hcommon, hnR.eventually_ge_atTop (1 / (x - x'))] with d ⟨hd0, hr1, _⟩ hbig
    have hprob : IsProbabilityMeasure (marksLaw d lam (r d) 1) := by
      unfold marksLaw; infer_instance
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have e1 : (law d lam (r d)).real {ω | ENNReal.ofReal (x * n d) ≤ (R ω : ℝ≥0∞)}
        = (marksLaw d lam (r d) 1).real {ω | ENNReal.ofReal (x * n d) ≤ newCount true ⊤ ω} :=
      TailJ_walk hWalk d lam (r d) hd0 hlam hr1 {p | ENNReal.ofReal (x * n d) ≤ p.1}
        (measurableSet_le measurable_const measurable_fst)
    have e2 : (law d lam (r d)).real {ω | ENNReal.ofReal (x' * n d) ≤ (J ω : ℝ≥0∞)}
        = (marksLaw d lam (r d) 1).real {ω | ENNReal.ofReal (x' * n d) ≤ jumpTotal true ⊤ ω} :=
      TailJ_walk hWalk d lam (r d) hd0 hlam hr1 {p | ENNReal.ofReal (x' * n d) ≤ p.2}
        (measurableSet_le measurable_const measurable_snd)
    rw [e1, e2]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [TailJ_ret_ae (d := d) lam (r d)] with ω hret
    intro (hω : ENNReal.ofReal (x * n d) ≤ newCount true ⊤ ω)
    show ENNReal.ofReal (x' * n d) ≤ jumpTotal true ⊤ ω
    classical
    have h1 : newCount true ⊤ ω ≤ 1 + jumpTotal true ⊤ ω := by
      rw [← TailJ_count true ⊤ ω hret]
      unfold newCount
      refine ENNReal.tsum_le_tsum fun m => ?_
      split
      · rename_i hm
        rw [ite_eq_left hm.1]
      · exact zero_le
    have h2 : ENNReal.ofReal (x' * n d) + 1 ≤ ENNReal.ofReal (x * n d) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : 1 ≤ (x - x') * n d := by
        have h4' := mul_le_mul_of_nonneg_left hbig (sub_pos.2 hxx).le
        rwa [mul_one_div_cancel (sub_pos.2 hxx).ne'] at h4'
      nlinarith
    have h5 := (h2.trans hω).trans h1
    rw [add_comm 1] at h5
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 h5
  -- the lower bound
  have hlower : ∀ x' : ℝ, x < x' → ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ d in atTop, PJ x' d - err d ≤ PR d := by
    intro x' hxx
    have hx' : 0 < x' := hx.trans hxx
    set δ := x' - x with hδ
    have hδ0 : 0 < δ := sub_pos.2 hxx
    refine ⟨fun d => (2 * d : ℝ)⁻¹ + Real.sqrt (n d) * Real.exp (-(δ / 8) * n d), ?_, ?_⟩
    · have h1 : Tendsto (fun t : ℝ => t ^ ((1 : ℝ) / 2) * Real.exp (-(δ / 8) * t)) atTop (𝓝 0) :=
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ (by positivity)
      have h2 := h2d.add (h1.comp hnR)
      rw [add_zero] at h2
      refine h2.congr fun d => ?_
      simp only [Function.comp, Real.sqrt_eq_rpow]
    set p : ℕ → ℝ := fun d => (2 : ℝ) ^ (h + 1) * (2 * d : ℝ)⁻¹ with hp
    have hp0 : Tendsto p atTop (𝓝 0) := by
      have := h2d.const_mul ((2 : ℝ) ^ (h + 1))
      rwa [mul_zero] at this
    have hpsmall : ∀ᶠ d in atTop, p d * (x' + 1) ≤ δ / 8 := by
      have := hp0.mul_const (x' + 1)
      rw [zero_mul] at this
      exact this.eventually_le_const (by positivity)
    filter_upwards [hcommon, hC, hnD, hpsmall,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (x' + 2),
      hnR.eventually_ge_atTop (max 1 (8 / δ))] with d ⟨hd0, hr1, hrd⟩ hCd hnd hpd hdx hnbig
    have hprob : IsProbabilityMeasure (marksLaw d lam (r d) 1) := by
      unfold marksLaw; infer_instance
    have hn1 : (1 : ℝ) ≤ n d := le_trans (le_max_left _ _) hnbig
    have hn8 : 8 ≤ δ * n d := by
      have := mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) hnbig) hδ0.le
      rwa [mul_div_cancel₀ _ hδ0.ne'] at this
    set N := (2 * d) ^ Bk k with hN
    set M := ⌈x' * n d⌉₊ with hM
    set K := ⌈δ * n d⌉₊ - 1 with hK
    set y := ENNReal.ofReal (x' * n d) with hy
    have hyN : y + 1 ≤ (N : ℝ≥0∞) :=
      TailJ_level d k hd0 x' (n d) hx'.le (Nat.cast_nonneg _) hnd hdx
    have hMN : M ≤ N := by
      refine Nat.ceil_le.2 ?_
      have h1 : ENNReal.ofReal (x' * n d) ≤ (N : ℝ≥0∞) := le_trans le_self_add hyN
      rw [← ENNReal.ofReal_natCast] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).1 h1
    -- the numbers
    have hMlo : x' * n d ≤ M := Nat.le_ceil _
    have hMhi : (M : ℝ) < x' * n d + 1 := Nat.ceil_lt_add_one (by positivity)
    have hceil1 : 1 ≤ ⌈δ * n d⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
    have hKr : (K : ℝ) = (⌈δ * n d⌉₊ : ℝ) - 1 := by rw [hK, Nat.cast_sub hceil1, Nat.cast_one]
    have hKlo : δ * n d - 1 ≤ K := by rw [hKr]; linarith [Nat.le_ceil (δ * n d)]
    have hKhi : (K : ℝ) < δ * n d := by
      rw [hKr]; linarith [Nat.ceil_lt_add_one (show 0 ≤ δ * n d by positivity)]
    have hMK : x * n d ≤ ((M - K : ℕ) : ℝ) := by
      have h1 : (M : ℝ) - K ≤ ((M - K : ℕ) : ℝ) := by
        rcases le_total K M with h | h
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]; exact_mod_cast h
      have h2 : x * n d = x' * n d - δ * n d := by rw [hδ]; ring
      linarith
    set bad : Set (Marks d) := TailJ_bad h N d with hbad
    have hb : (marksLaw d lam (r d) 1).real bad ≤ tauOf d ^ (2 * k + 1) := hCd (r d) hrd true
    set rep : Set (Marks d) :=
      {ω | ∃ V, K ≤ (open scoped Classical in (Finset.range V).filter fun v => TailR_X h M ω v).card}
      with hrep
    have hrepb : (marksLaw d lam (r d) 1).real rep ≤ Real.exp (-(δ / 8) * n d) := by
      have h1 := TailR_repeats (d := d) lam (r d) hd0 h M K
      have hD : ((2 * d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * d) := by
        rw [← ENNReal.ofReal_natCast]; push_cast; rfl
      have e1 : (1 + ((2 ^ (h + 1) : ℕ) : ℝ≥0∞) * ((2 * d : ℕ) : ℝ≥0∞)⁻¹)
          = ENNReal.ofReal (1 + p d) := by
        have hd' : (0 : ℝ) < 2 * d := by
          have : (0 : ℝ) < d := by exact_mod_cast hd0
          linarith
        rw [hp]
        simp only
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hd', hD,
          ← ENNReal.ofReal_natCast (2 ^ (h + 1))]
        push_cast; rfl
      have hpn : 0 ≤ p d := by rw [hp]; positivity
      have e2 : ((2 : ℝ≥0∞) ^ K)⁻¹ = ENNReal.ofReal ((2 ^ K)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
          ENNReal.ofReal_ofNat]
      rw [e1, e2, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h1
      have h2 : (marksLaw d lam (r d) 1).real rep ≤ (1 + p d) ^ M * (2 ^ K)⁻¹ :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) h1
      refine h2.trans ?_
      have h3 : (1 + p d) ^ M ≤ Real.exp (p d * M) := by
        rw [mul_comm, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
      have h4' : ((2 : ℝ) ^ K)⁻¹ = Real.exp (-(K * Real.log 2)) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos]
      refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
      rw [h4', ← Real.exp_add, Real.exp_le_exp]
      have h5 : p d * M ≤ δ / 8 * n d := by
        have h6 : (M : ℝ) ≤ (x' + 1) * n d := by nlinarith
        calc p d * M ≤ p d * ((x' + 1) * n d) := mul_le_mul_of_nonneg_left h6 hpn
          _ = (p d * (x' + 1)) * n d := by ring
          _ ≤ δ / 8 * n d := mul_le_mul_of_nonneg_right hpd (Nat.cast_nonneg _)
      have h7 : δ / 4 * n d ≤ K * Real.log 2 := by
        have h8 : (1 : ℝ) / 2 ≤ Real.log 2 := by
          have := Real.log_two_gt_d9
          linarith
        have h9 : δ / 2 * n d ≤ K := by nlinarith
        calc δ / 4 * n d = (δ / 2 * n d) * (1 / 2) := by ring
          _ ≤ K * Real.log 2 := mul_le_mul h9 h8 (by norm_num) (Nat.cast_nonneg _)
      nlinarith
    -- the events
    have eJ : (law d lam (r d)).real {ω | y ≤ (J ω : ℝ≥0∞)}
        = (marksLaw d lam (r d) 1).real {ω | y ≤ jumpTotal true ⊤ ω} :=
      TailJ_walk hWalk d lam (r d) hd0 hlam hr1 {q | y ≤ q.2}
        (measurableSet_le measurable_const measurable_snd)
    have eR : (law d lam (r d)).real {ω | ENNReal.ofReal (x * n d) ≤ (R ω : ℝ≥0∞)}
        = (marksLaw d lam (r d) 1).real {ω | ENNReal.ofReal (x * n d) ≤ newCount true ⊤ ω} :=
      TailJ_walk hWalk d lam (r d) hd0 hlam hr1 {q | ENNReal.ofReal (x * n d) ≤ q.1}
        (measurableSet_le measurable_const measurable_fst)
    have hmain : (marksLaw d lam (r d) 1).real {ω | y ≤ jumpTotal true ⊤ ω}
        ≤ (marksLaw d lam (r d) 1).real {ω | ENNReal.ofReal (x * n d) ≤ newCount true ⊤ ω}
          + (marksLaw d lam (r d) 1).real bad + (marksLaw d lam (r d) 1).real rep := by
      have h1 : marksLaw d lam (r d) 1 {ω | y ≤ jumpTotal true ⊤ ω}
          ≤ marksLaw d lam (r d) 1
            (({ω | ENNReal.ofReal (x * n d) ≤ newCount true ⊤ ω} ∪ bad) ∪ rep) := by
        refine measure_mono_ae ?_
        filter_upwards [TailJ_ret_ae (d := d) lam (r d)] with ω hret
        intro (hω : y ≤ jumpTotal true ⊤ ω)
        by_cases hb' : ω ∈ bad
        · exact Or.inl (Or.inr hb')
        by_cases hr' : ω ∈ rep
        · exact Or.inr hr'
        refine Or.inl (Or.inl ?_)
        have hjh : y ≤ jumpTotal true h ω := by
          refine (TailJ_same h ω N hret (fun v ha hv => ?_) y hyN).1 hω
          by_contra hne
          exact hb' ⟨v, ha, hv, Or.inl hne⟩
        have hcount : (M : ℝ≥0∞) ≤ ∑' m, (open scoped Classical in
            if Alive true h ω m then (1 : ℝ≥0∞) else 0) := by
          classical
          rw [TailJ_count true h ω hret]
          have h1 : (M : ℝ≥0∞) ≤ y + 1 := by
            rw [hy, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one,
              ← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal hMhi.le
          rw [add_comm 1]
          exact h1.trans (by gcongr)
        have h2 := TailR_lower h M N K ω hMN hb' hcount hr'
        show ENNReal.ofReal (x * n d) ≤ newCount true ⊤ ω
        refine le_trans ?_ h2
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hMK
      refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) h1) ?_
      refine le_trans (measureReal_union_le _ _) ?_
      exact add_le_add (measureReal_union_le _ _) le_rfl
    have hsq : Real.sqrt (n d) ≤ (2 * d : ℝ) ^ k := by
      rw [Real.sqrt_le_left (by positivity), ← pow_mul, mul_comm k 2]
      exact hnd
    have hD1 : (1 : ℝ) ≤ 2 * d := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd0
      linarith
    have hbadsq : Real.sqrt (n d) * (marksLaw d lam (r d) 1).real bad ≤ (2 * d : ℝ)⁻¹ := by
      refine le_trans (mul_le_mul hsq hb measureReal_nonneg (by positivity)) ?_
      have htau : tauOf d = (2 * d : ℝ)⁻¹ := by unfold tauOf; rw [one_div]
      have hD0 : (2 * d : ℝ) ≠ 0 := by positivity
      have e : (2 * d : ℝ) ^ k * tauOf d ^ (2 * k + 1) = (2 * d : ℝ)⁻¹ ^ (k + 1) := by
        rw [htau, show 2 * k + 1 = k + (k + 1) by ring, pow_add, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hD0, one_pow, one_mul]
      rw [e]
      exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hD1) (Nat.succ_ne_zero k)
    have h1 := mul_le_mul_of_nonneg_left hmain (Real.sqrt_nonneg (n d))
    have h2 := mul_le_mul_of_nonneg_left hrepb (Real.sqrt_nonneg (n d))
    rw [hPJ, hPR]
    simp only
    rw [eJ, eR]
    rw [mul_add, mul_add] at h1
    linarith
  -- conclusion
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨θ, hθ, hθc⟩ := Metric.continuousAt_iff.1 hcont (η / 2) (by positivity)
  set δ := min (θ / 2) (x / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδθ : δ < θ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδx : δ < x := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hd1 : dist (x - δ) x < θ := by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ0]
    exact hδθ
  have hd2 : dist (x + δ) x < θ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ0]
    exact hδθ
  have hm := hθc hd1
  have hp := hθc hd2
  obtain ⟨err, herr, hlow⟩ := hlower (x + δ) (by linarith)
  have h1 := (Metric.tendsto_nhds.1 (hJ (x - δ) (by linarith))) (η / 2) (by positivity)
  have h2 := (Metric.tendsto_nhds.1 (hJ (x + δ) (by linarith))) (η / 4) (by positivity)
  have h3 := (Metric.tendsto_nhds.1 herr) (η / 4) (by positivity)
  filter_upwards [h1, h2, h3, hlow, hupper (x - δ) (by linarith) (by linarith)] with d a1 a2 a3 a4 a5
  have c1 : |PJ (x - δ) d - tailLimit lam a (x - δ)| < η / 2 := a1
  have c2 : |PJ (x + δ) d - tailLimit lam a (x + δ)| < η / 4 := a2
  rw [Real.dist_eq, sub_zero] at a3
  rw [Real.dist_eq] at hm hp ⊢
  rw [abs_lt] at c1 c2 a3 hm hp ⊢
  constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, a3.1, a3.2, hm.1, hm.2, hp.1, hp.2]

end ArwHighDim.Seeded
