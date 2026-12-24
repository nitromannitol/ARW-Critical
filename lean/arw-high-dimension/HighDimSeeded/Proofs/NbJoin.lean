/-
The visited neighbours of the visited sites: the unvisited ones carry fresh sleeper bits, the
visited ones are read off the retention tree when no coordinate axis repeats.
-/
import HighDimSeeded.UpperReturns
import HighDimSeeded.Proofs.FullHistoryCouple
import ArwPoint.CapStab
import ArwStacks.S1c1

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded
namespace NbJoin

variable {d : ℕ}

/-- `v` is visited from one particle at the origin. -/
def Vis (v : Site d) : Set (KEnv d) := {κ | v ∈ VisitedK nbr (δ₀ d) κ}

/-- The neighbour of `v` in direction `e` is visited while `v` holds its particle. -/
def Near (v : Site d) (e : Fin d × Bool) : Set (KEnv d) :=
  {κ | nbr v e ∈ VisitedW nbr Set.univ {v} (δ₀ d) κ}

/-- The occupation of that neighbour after the weak stabilization. -/
noncomputable def occ (v : Site d) (e : Fin d × Bool) (κ : KEnv d) : ℝ :=
  ((occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v e)).toNat : ℝ)

/-- The centred occupations of the visited neighbours of the visited site `v`. -/
noncomputable def F (r : ℝ) (v : Site d) (κ : KEnv d) : ℝ :=
  ∑ e : Fin d × Bool, (Vis v ∩ Near v e).indicator (fun κ => occ v e κ - r) κ

lemma measurableSet_vis (meas : MeasWStmt) (v : Site d) : MeasurableSet (Vis v) := by
  have h : Vis v = {κ : KEnv d | v ∈ VisitedW nbr Set.univ ∅ (δ₀ d) κ} := by
    ext κ
    simp [Vis, VisitedK, VisitedW, LegalK, LegalW, keepsW]
  rw [h]
  exact ((meas (Site d) d nbr Set.univ ∅ (δ₀ d)).2 v).1

lemma measurableSet_near (meas : MeasWStmt) (v : Site d) (e : Fin d × Bool) :
    MeasurableSet (Near v e) :=
  ((meas (Site d) d nbr Set.univ {v} (δ₀ d)).2 (nbr v e)).1

lemma measurable_occ (meas : MeasWStmt) (v : Site d) (e : Fin d × Bool) :
    Measurable (occ v e : KEnv d → ℝ) := by
  classical
  have h := ((meas (Site d) d nbr Set.univ {v} (δ₀ d)).2 (nbr v e)).2.1 (some 0)
  have he : (occ v e : KEnv d → ℝ) = fun κ =>
      if (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v e) = some 0 then 0 else 1 := by
    funext κ
    by_cases hx : (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v e) = some 0 <;>
      simp [occ, occW, hx]
  rw [he]
  exact Measurable.ite h measurable_const measurable_const

lemma occ_mem (v : Site d) (e : Fin d × Bool) (κ : KEnv d) : occ v e κ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold occ
  cases occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v e) <;> simp

lemma abs_occ_sub {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (v : Site d) (e : Fin d × Bool)
    (κ : KEnv d) : |occ v e κ - r| ≤ 1 := by
  have h := occ_mem v e κ
  rw [abs_le]
  exact ⟨by linarith [h.1, hr.2], by linarith [h.2, hr.1]⟩

lemma near_vis {v : Site d} {e : Fin d × Bool} {κ : KEnv d} (h : κ ∈ Near v e) :
    nbr v e ∈ VisitedK nbr (δ₀ d) κ := by
  obtain ⟨-, l, hl, ha⟩ := h
  exact ⟨l, fun k hk => lt_of_le_of_lt (Nat.zero_le _) (hl k hk).2, ha⟩

lemma abs_term {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (v : Site d) (e : Fin d × Bool)
    (κ : KEnv d) : |(Vis v ∩ Near v e).indicator (fun κ => occ v e κ - r) κ|
      ≤ (Vis v ∩ Near v e).indicator (fun _ => (1 : ℝ)) κ := by
  by_cases h : κ ∈ Vis v ∩ Near v e
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    exact abs_occ_sub hr v e κ
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, abs_zero]

lemma F_of_notMem (r : ℝ) {v : Site d} {κ : KEnv d} (h : κ ∉ Vis v) : F r v κ = 0 :=
  Finset.sum_eq_zero fun _ _ => Set.indicator_of_notMem (fun h' => h h'.1) _

lemma abs_F {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (v : Site d) (κ : KEnv d) :
    |F r v κ| ≤ (Vis v).indicator (fun _ => ((2 * d : ℕ) : ℝ)) κ := by
  by_cases h : κ ∈ Vis v
  · rw [Set.indicator_of_mem h]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (1 : ℝ) fun e _ => ?_).trans_eq ?_
    · refine (abs_term hr v e κ).trans ?_
      exact Set.indicator_le_self' (fun _ _ => zero_le_one) κ
    · simp [mul_comm]
  · rw [F_of_notMem r h, abs_zero, Set.indicator_of_notMem h]

/-- The integral of a fresh sleeper bit. -/
lemma integral_bit {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (w : Site d) :
    ∫ b : ({w} : Finset (Site d)) → Bool, ((b ⟨w, Finset.mem_singleton_self w⟩).toNat : ℝ)
      ∂(Measure.pi fun _ : ({w} : Finset (Site d)) => coin01 r) = r := by
  have h := measurePreserving_eval (fun _ : ({w} : Finset (Site d)) => coin01 r)
    ⟨w, Finset.mem_singleton_self w⟩
  have h2 : ∫ x : Bool, (x.toNat : ℝ) ∂coin01 r = r := by
    have hc : coin01 r = coin r := by
      unfold coin01
      rw [min_eq_left hr.2, max_eq_right hr.1]
    have ht : (coin01 r).real {true} = r := by
      rw [hc, measureReal_def]
      simp [coin, ENNReal.toReal_ofReal hr.1]
    rw [integral_fintype Integrable.of_finite]
    simp [ht]
  rw [← h.map_eq, integral_map h.measurable.aemeasurable (by fun_prop)] at h2
  exact h2

lemma integral_indicator_occ (meas : MeasWStmt) (unv : UnvisitedGoal) {lam r p : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    [IsProbabilityMeasure (lawK d lam r p)] (hbd : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ)
    (v : Site d) (e : Fin d × Bool) :
    ∫ κ, (Vis v).indicator (occ v e) κ ∂lawK d lam r p
      = r * (lawK d lam r p).real (Vis v)
        + ∫ κ, (Vis v ∩ Near v e).indicator (fun κ => occ v e κ - r) κ ∂lawK d lam r p := by
  classical
  set μ := lawK d lam r p with hμ
  have hA := measurableSet_vis meas v
  have hB := measurableSet_near meas v e
  have hocc := measurable_occ (d := d) meas v e
  have hint : Integrable (occ v e) μ :=
    Integrable.of_bound hocc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun κ => by
      have h := occ_mem v e κ
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
  have hfar : ∫ κ, (Vis v \ Near v e).indicator (occ v e) κ ∂μ
      = μ.real (Vis v \ Near v e) * r := by
    have h := unv d lam r p hd hlam hr hp hbd v {nbr v e}
      (fun b => ((b ⟨nbr v e, Finset.mem_singleton_self _⟩).toNat : ℝ))
    rw [integral_bit hr] at h
    have hset : {κ : KEnv d | v ∈ VisitedK nbr (δ₀ d) κ ∧
        ∀ w ∈ ({nbr v e} : Finset (Site d)), w ∉ VisitedW nbr Set.univ {v} (δ₀ d) κ}
        = Vis v \ Near v e := by
      ext κ
      simp [Vis, Near]
    rw [hset] at h
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun κ => ?_)
    dsimp only
    by_cases hx : κ ∈ Vis v \ Near v e
    · have hx' : v ∈ VisitedK nbr (δ₀ d) κ ∧ ∀ w ∈ ({nbr v e} : Finset (Site d)),
          w ∉ VisitedW nbr Set.univ {v} (δ₀ d) κ := by
        rw [← hset] at hx; exact hx
      rw [Set.indicator_of_mem hx, ite_eq_left hx']
      rfl
    · have hx' : ¬ (v ∈ VisitedK nbr (δ₀ d) κ ∧ ∀ w ∈ ({nbr v e} : Finset (Site d)),
          w ∉ VisitedW nbr Set.univ {v} (δ₀ d) κ) := by
        rw [← hset] at hx; exact hx
      rw [Set.indicator_of_notMem hx, ite_eq_right hx']
  have hsplit : ∀ κ, (Vis v).indicator (occ v e) κ
      = (Vis v ∩ Near v e).indicator (fun κ => occ v e κ - r) κ
        + (Vis v ∩ Near v e).indicator (fun _ => r) κ
        + (Vis v \ Near v e).indicator (occ v e) κ := by
    intro κ
    by_cases h1 : κ ∈ Vis v <;> by_cases h2 : κ ∈ Near v e <;>
      simp [h1, h2]
  have i1 : Integrable ((Vis v ∩ Near v e).indicator (fun κ => occ v e κ - r)) μ :=
    (hint.sub (integrable_const r)).indicator (hA.inter hB)
  have i2 : Integrable ((Vis v ∩ Near v e).indicator (fun _ => r)) μ :=
    (integrable_const r).indicator (hA.inter hB)
  have i3 : Integrable ((Vis v \ Near v e).indicator (occ v e)) μ := hint.indicator (hA.diff hB)
  rw [integral_congr_ae (Filter.Eventually.of_forall hsplit)]
  rw [integral_add (by exact i1.add i2) i3, integral_add i1 i2, hfar,
    integral_indicator_const _ (hA.inter hB), smul_eq_mul,
    ← measureReal_inter_add_sdiff (μ := μ) (s := Vis v) hB]
  ring

lemma integral_site (meas : MeasWStmt) (unv : UnvisitedGoal) {lam r p : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    [IsProbabilityMeasure (lawK d lam r p)] (hbd : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ)
    (v : Site d) [DecidablePred fun κ : KEnv d => v ∈ VisitedK nbr (δ₀ d) κ] :
    ∫ κ, (if v ∈ VisitedK nbr (δ₀ d) κ then ∑ e : Fin d × Bool, occ v e κ else 0)
        ∂lawK d lam r p
      = r * (2 * d) * (lawK d lam r p).real (Vis v) + ∫ κ, F r v κ ∂lawK d lam r p := by
  have hA := measurableSet_vis meas v
  have hint : ∀ e, Integrable (occ v e) (lawK d lam r p) := fun e =>
    Integrable.of_bound (measurable_occ meas v e).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun κ => by
        have h := occ_mem v e κ
        rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
  have h1 : (fun κ => if v ∈ VisitedK nbr (δ₀ d) κ then ∑ e : Fin d × Bool, occ v e κ else 0)
      = fun κ => ∑ e : Fin d × Bool, (Vis v).indicator (occ v e) κ := by
    funext κ
    by_cases h : v ∈ VisitedK nbr (δ₀ d) κ
    · have h' : κ ∈ Vis v := h
      simp [h, h']
    · have h' : κ ∉ Vis v := h
      simp [h, h']
  have h2 : ∀ e, Integrable ((Vis v ∩ Near v e).indicator (fun κ => occ v e κ - r))
      (lawK d lam r p) := fun e =>
    ((hint e).sub (integrable_const r)).indicator (hA.inter (measurableSet_near meas v e))
  unfold F
  rw [h1, integral_finsetSum _ fun e _ => (hint e).indicator hA,
    integral_finsetSum _ fun e _ => h2 e,
    Finset.sum_congr rfl fun e _ => integral_indicator_occ meas unv hd hlam hr hp hbd v e,
    Finset.sum_add_distrib]
  simp [Finset.card_univ]
  ring

/-! ## The tree side -/

lemma measurableSet_alive (k : ℕ) : MeasurableSet {ω : Marks d | Alive false ⊤ ω k} := by
  classical
  have h : Measurable fun ω : Marks d => decide (Alive false ⊤ ω k) := by
    refine BranchLaplace.measurable_of_agree _ k fun ω ω' hω => ?_
    unfold Alive
    rw [(BranchLaplace.agree_pos_data false ⊤ ω ω' k hω).2]
  have := h (measurableSet_singleton true)
  simpa [Set.preimage] using this

open scoped Classical in
lemma measurable_newCount : Measurable (newCount false ⊤ : Marks d → ℝ≥0∞) := by
  unfold newCount
  refine Measurable.tsum fun k => BranchLaplace.measurable_of_agree _ k fun ω ω' hω => ?_
  have h : ∀ j ≤ k, pos ω j = pos ω' j ∧ data false ⊤ ω j = data false ⊤ ω' j := fun j hj =>
    BranchLaplace.agree_pos_data false ⊤ ω ω' j fun i hi => hω i (hi.trans hj)
  have ha : Alive false ⊤ ω k ↔ Alive false ⊤ ω' k := by
    unfold Alive; rw [(h k le_rfl).2]
  have hn : IsNew false ⊤ ω k ↔ IsNew false ⊤ ω' k := by
    refine forall₂_congr fun j hj => ?_
    unfold Alive
    rw [(h j hj.le).2, (h j hj.le).1, (h k le_rfl).1]
  exact ite_congr (propext (and_congr ha hn)) (fun _ => rfl) fun _ => rfl

open scoped Classical in
lemma measurable_treeNb (r : ℝ) (k : ℕ) : Measurable fun ω : Marks d => treeNb r ω k := by
  refine BranchLaplace.measurable_of_agree _ (2 * k + 1) fun ω ω' hω => ?_
  have h1 : data false ⊤ ω k = data false ⊤ ω' k :=
    (BranchLaplace.agree_pos_data false ⊤ ω ω' k fun i hi => hω i (by omega)).2
  have h2 : data false ⊤ ω (2 * k + 1) = data false ⊤ ω' (2 * k + 1) :=
    (BranchLaplace.agree_pos_data false ⊤ ω ω' _ hω).2
  have h3 : ω (parent k) = ω' (parent k) := hω _ (by unfold parent; omega)
  unfold treeNb Alive
  rw [h1, h2, h3, hω (2 * k + 1) le_rfl]

open scoped Classical in
lemma measurable_bad :
    Measurable fun ω : Marks d => if (1 : ℕ∞) ≤ axisReps ω then (1 : ℝ≥0∞) else 0 := by
  refine Measurable.ite ?_ measurable_const measurable_const
  have h : {ω : Marks d | (1 : ℕ∞) ≤ axisReps ω} = ⋃ k, ⋃ j, {ω : Marks d | k ≠ 0 ∧
      Retained ω k ∧ j < k ∧ j ≠ 0 ∧ Retained ω j ∧ ∃ i : Fin d, (ω j).1 i ≠ 0 ∧
        (ω k).1 i ≠ 0} := by
    ext ω
    unfold axisReps
    simp only [Set.mem_ofPred_eq, Set.one_le_encard_iff_nonempty, Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk, hr, j, hj, h⟩
      exact ⟨k, j, hk, hr, hj, h⟩
    · rintro ⟨k, j, hk, hr, hj, h⟩
      exact ⟨k, hk, hr, j, hj, h⟩
  rw [h]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun j => ?_
  have hm : Measurable fun ω : Marks d => decide (k ≠ 0 ∧ Retained ω k ∧ j < k ∧ j ≠ 0 ∧
      Retained ω j ∧ ∃ i : Fin d, (ω j).1 i ≠ 0 ∧ (ω k).1 i ≠ 0) := by
    refine BranchLaplace.measurable_of_agree _ (max j k) fun ω ω' hω => ?_
    have hj : ω j = ω' j := hω j (le_max_left _ _)
    have hk : ω k = ω' k := hω k (le_max_right _ _)
    have hrj : Retained ω j ↔ Retained ω' j := FullHistory.retained_congr j fun i hi => by
      rw [hω i (hi.trans (le_max_left _ _))]
    have hrk : Retained ω k ↔ Retained ω' k := FullHistory.retained_congr k fun i hi => by
      rw [hω i (hi.trans (le_max_right _ _))]
    exact decide_eq_decide.2 (by rw [hj, hk, hrj, hrk])
  have := hm (measurableSet_singleton true)
  simpa [Set.preimage] using this

lemma retSize_eq (ω : Marks d) : retSize ω = ({k | Retained ω k}.encard : ℝ≥0∞) := by
  classical
  rw [← ENNReal.tsum_set_one, tsum_subtype {k | Retained ω k} fun _ => (1 : ℝ≥0∞)]
  refine tsum_congr fun k => ?_
  simp [Set.indicator_apply]

lemma measurable_retSize : Measurable (retSize : Marks d → ℝ≥0∞) := by
  unfold retSize
  exact Measurable.tsum fun k => FullHistory.measurable_retained k

open scoped Classical in
/-- One environment with a finite retention tree: the sum over sites against the sum over
vertices. -/
lemma compare (tw : TreeWeakGoal) (hd : 0 < d) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (κ : KEnv d) (ω' ω : Marks d) (hω : ω = walkMarks false κ ω')
    (hinf : ∀ x : Site d, {i | κ.1.2 x i ≠ none}.Infinite) (hfin : retSize ω < ⊤)
    (hRK : newCount false ⊤ ω = (RK nbr (δ₀ d) κ : ℝ≥0∞)) :
    |(∑' v, F r v κ) - ∑' k, (if Alive false ⊤ ω k then treeNb r ω k else 0)|
      ≤ 3 * (retSize ω ^ 2 * (if (1 : ℕ∞) ≤ axisReps ω then 1 else 0)).toReal ∧
    |(∑' k, (if Alive false ⊤ ω k then (1 : ℝ) else 0))
        - ((RK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞).toReal|
      ≤ (retSize ω ^ 2 * (if (1 : ℕ∞) ≤ axisReps ω then 1 else 0)).toReal ∧
    |∑' k, (if Alive false ⊤ ω k then treeNb r ω k else 0)| ≤ 2 * (retSize ω).toReal ∧
    |∑' k, (if Alive false ⊤ ω k then (1 : ℝ) else 0)| ≤ (retSize ω).toReal := by
  classical
  have htw := tw d κ ω' hd hinf
  dsimp only at htw
  rw [← hω] at htw
  -- the retention tree and the alive vertices
  have hRfin : {k | Retained ω k}.Finite := by
    rw [retSize_eq] at hfin
    rw [← Set.encard_lt_top_iff]
    exact_mod_cast hfin
  have hsub : {k | Alive false ⊤ ω k} ⊆ {k | Retained ω k} := fun k hk =>
    FullHistory.retained_of_alive false ⊤ ω k hk
  have hAfin := hRfin.subset hsub
  set S := hAfin.toFinset with hS
  set m := hRfin.toFinset.card with hm
  have hmem : ∀ k, k ∈ S ↔ Alive false ⊤ ω k := fun k => by simp [hS]
  have hSm : S.card ≤ m :=
    Finset.card_le_card fun k hk => by
      rw [Set.Finite.mem_toFinset]; exact hsub ((hmem k).1 hk)
  have hm1 : 1 ≤ m := by
    refine Finset.card_pos.2 ⟨0, ?_⟩
    rw [Set.Finite.mem_toFinset]
    intro n hn
    exact absurd (Nat.le_zero.1 (FullHistory.iterate_le n 0)) hn
  have hret : retSize ω = (m : ℝ≥0∞) := by
    rw [retSize_eq, hRfin.encard_eq_coe_toFinset_card]
    rfl
  have hsum : ∀ f : ℕ → ℝ, (∑' k, if Alive false ⊤ ω k then f k else 0) = ∑ k ∈ S, f k := by
    intro f
    rw [tsum_eq_sum (s := S) fun k hk => ite_eq_right (mt (hmem k).2 hk)]
    exact Finset.sum_congr rfl fun k hk => ite_eq_left ((hmem k).1 hk)
  have hn : (∑' k, if Alive false ⊤ ω k then (1 : ℝ) else 0) = S.card := by
    rw [hsum fun _ => (1 : ℝ)]; simp
  have hnew : newCount false ⊤ ω ≤ (S.card : ℝ≥0∞) := by
    unfold newCount
    refine (ENNReal.tsum_le_tsum (g := fun k => if k ∈ S then (1 : ℝ≥0∞) else 0)
      fun k => ?_).trans_eq ?_
    · split_ifs with h h'
      · exact le_rfl
      · exact absurd ((hmem k).2 h.1) h'
      all_goals exact bot_le
    · rw [tsum_eq_sum (s := S) fun k hk => ite_eq_right hk, Finset.sum_ite_mem]
      simp
  -- the visited set
  have hVle : (VisitedK nbr (δ₀ d) κ).encard ≤ (S.card : ℕ∞) := by
    have h := hRK ▸ hnew
    unfold RK at h
    exact_mod_cast h
  have hVfin : (VisitedK nbr (δ₀ d) κ).Finite := Set.finite_of_encard_le_coe hVle
  set T := hVfin.toFinset with hT
  have hTmem : ∀ v, v ∈ T ↔ κ ∈ Vis v := fun v => by simp [hT, Vis]
  have hTS : T.card ≤ S.card := by
    rw [hVfin.encard_eq_coe_toFinset_card] at hVle
    exact_mod_cast hVle
  have hRKT : ((RK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞).toReal = T.card := by
    unfold RK
    rw [hVfin.encard_eq_coe_toFinset_card]
    simp [hT]
  have hFsum : (∑' v, F r v κ) = ∑ v ∈ T, F r v κ :=
    tsum_eq_sum (s := T) fun v hv => F_of_notMem r (mt (hTmem v).2 hv)
  have hFv : ∀ v, |F r v κ| ≤ (T.card : ℝ) := by
    intro v
    set E := Finset.univ.filter fun e : Fin d × Bool => nbr v e ∈ T with hE
    have hEc : E.card ≤ T.card :=
      Finset.card_le_card_of_injOn (nbr v) (fun e he => (Finset.mem_filter.1 he).2)
        (ArwStacks.Trap.nbr_inj v).injOn
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (Nat.cast_le.2 hEc))
    rw [hE, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun e _ => (abs_term hr v e κ).trans ?_
    by_cases h : κ ∈ Vis v ∩ Near v e
    · have : nbr v e ∈ T := (hTmem _).2 (near_vis h.2)
      rw [Set.indicator_of_mem h, ite_eq_left this, Nat.cast_one]
    · rw [Set.indicator_of_notMem h]
      exact Nat.cast_nonneg _
  have htree : ∀ k, |treeNb r ω k| ≤ 2 := by
    intro k
    have hb : ∀ b : Bool, |(b.toNat : ℝ) - r| ≤ 1 := by
      intro b
      cases b <;> rw [abs_le] <;> simp <;> constructor <;> linarith [hr.1, hr.2]
    unfold treeNb
    refine (abs_add_le _ _).trans ((add_le_add (?_ : _ ≤ (1 : ℝ)) (?_ : _ ≤ (1 : ℝ))).trans_eq
      one_add_one_eq_two)
    · split_ifs
      · simp
      · exact hb _
    · split_ifs
      · exact hb _
      · simp
  have hG : |∑' k, if Alive false ⊤ ω k then treeNb r ω k else 0| ≤ 2 * (S.card : ℝ) := by
    rw [hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul S _ (2 : ℝ) fun k _ => htree k).trans_eq ?_
    simp [mul_comm]
  have hSmR : (S.card : ℝ) ≤ m := Nat.cast_le.2 hSm
  have hTSR : (T.card : ℝ) ≤ S.card := Nat.cast_le.2 hTS
  have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hW : ((1 : ℕ∞) ≤ axisReps ω →
        (retSize ω ^ 2 * (if (1 : ℕ∞) ≤ axisReps ω then 1 else 0)).toReal = (m : ℝ) ^ 2) := by
    intro h
    rw [ite_eq_left h, mul_one, hret]
    simp
  have hgood : ¬ (1 : ℕ∞) ≤ axisReps ω →
      (∑' v, F r v κ) = (∑' k, if Alive false ⊤ ω k then treeNb r ω k else 0) ∧
        (S.card : ℝ) = T.card := by
    intro h
    have h0 : axisReps ω = 0 := by
      by_contra h'
      exact h (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h'))
    obtain ⟨hinj, hvis, hsite⟩ := htw hAfin h0
    have hTim : T = S.image (pos ω) := by
      ext v
      rw [hTmem, Finset.mem_image]
      simp only [Vis, Set.mem_ofPred_eq, hvis, Set.mem_image, hmem]
    have hinjS : Set.InjOn (pos ω) S := fun a ha b hb hab =>
      hinj ((hmem a).1 ha) ((hmem b).1 hb) hab
    refine ⟨?_, ?_⟩
    · rw [hFsum, hsum, hTim, Finset.sum_image hinjS]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := (hmem k).1 hk
      have hv : κ ∈ Vis (pos ω k) := by
        show pos ω k ∈ VisitedK nbr (δ₀ d) κ
        rw [hvis]; exact ⟨k, hk', rfl⟩
      rw [← hsite k hk' r]
      unfold F
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hn : κ ∈ Near (pos ω k) e
      · rw [Set.indicator_of_mem (show κ ∈ Vis (pos ω k) ∩ Near (pos ω k) e from ⟨hv, hn⟩)]
        exact (ite_eq_left (show nbr (pos ω k) e ∈
          VisitedW nbr Set.univ {pos ω k} (δ₀ d) κ from hn)).symm
      · rw [Set.indicator_of_notMem (fun h => hn h.2)]
        exact (ite_eq_right (show ¬ nbr (pos ω k) e ∈
          VisitedW nbr Set.univ {pos ω k} (δ₀ d) κ from hn)).symm
    · rw [hTim, Finset.card_image_of_injOn hinjS]
  have hWnn := ENNReal.toReal_nonneg
    (a := retSize ω ^ 2 * (if (1 : ℕ∞) ≤ axisReps ω then 1 else 0))
  have hretR : (retSize ω).toReal = m := by rw [hret]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : (1 : ℕ∞) ≤ axisReps ω
    · rw [hW h]
      have hF : |∑' v, F r v κ| ≤ (m : ℝ) ^ 2 := by
        rw [hFsum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_card_nsmul T _ (T.card : ℝ) fun v _ => hFv v).trans ?_
        rw [nsmul_eq_mul, sq]
        exact mul_le_mul (hTSR.trans hSmR) (hTSR.trans hSmR) (Nat.cast_nonneg _)
          (Nat.cast_nonneg _)
      refine (abs_sub _ _).trans ?_
      linarith
    · rw [(hgood h).1, sub_self, abs_zero]
      positivity
  · rw [hn, hRKT]
    by_cases h : (1 : ℕ∞) ≤ axisReps ω
    · rw [hW h, abs_of_nonneg (by linarith)]
      have : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
      linarith
    · rw [(hgood h).2, sub_self, abs_zero]
      exact hWnn
  · rw [hretR]; linarith
  · rw [hn, hretR, abs_of_nonneg (Nat.cast_nonneg _)]
    exact hSmR

end NbJoin

open NbJoin in
theorem NbJoinStmt_holds : NbJoinStmt := by
  classical
  intro _ fin rep tw mean unv wml wr meas _ lam hlam p hp0 hp8
  obtain ⟨C₀, hC₀⟩ := fin lam hlam p hp0 hp8 1
  obtain ⟨C₂, hC₂⟩ := rep lam hlam p hp0 hp8 1 2
  obtain ⟨C₃, hC₃⟩ := mean lam hlam p hp0 hp8
  obtain ⟨C₄, hC₄⟩ := rep lam hlam p hp0 hp8 0 1
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf; rw [div_lt_one (by linarith)]; linarith
  refine ⟨6 * max C₂ 0 + C₃, min (sOf lam) (1 - sOf lam), 1,
    lt_min hs0 (by linarith), fun d hd1 r hrρ => ?_⟩
  have hd : 0 < d := hd1
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := abs_le.1 (hrρ.trans (min_le_left _ _))
    have h2 := abs_le.1 (hrρ.trans (min_le_right _ _))
    exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  set μ := lawK d lam r p with hμ
  set ν := marksLaw d lam r p with hν
  have : IsProbabilityMeasure ν := by rw [hν]; unfold marksLaw; infer_instance
  have hinst : IsProbabilityMeasure (ArwPoint.instrMeasure d lam) := by
    have := isProbabilityMeasure_instrLaw d lam hd hlam
    unfold ArwPoint.instrMeasure
    infer_instance
  have : IsProbabilityMeasure μ := by
    have := isProbabilityMeasure_instrLaw d lam hd hlam
    have hc : coin r = coin01 r := by
      unfold coin01
      rw [min_eq_left hr.2, max_eq_right hr.1]
    have : IsProbabilityMeasure (coin r) := by rw [hc]; infer_instance
    rw [hμ]; unfold lawK lawKV
    infer_instance
  obtain ⟨hΦm, hΦ⟩ := wml d lam r p false hd hlam hr hp
  set Φ : KEnv d × Marks d → Marks d := fun z => walkMarks false z.1 z.2 with hΦdef
  rw [← hμ, ← hν] at hΦ
  have hbd : ∀ᵐ κ ∂μ, WalkBounded κ := (hC₀ d r hd hr).1
  -- the range
  set R : KEnv d → ℝ≥0∞ := fun κ => ((RK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞) with hR
  have hRsum : ∀ κ, R κ = ∑' v : Site d, (Vis v).indicator 1 κ := by
    intro κ
    simp only [hR, RK]
    rw [← ENNReal.tsum_set_one, tsum_subtype (VisitedK nbr (δ₀ d) κ) fun _ => (1 : ℝ≥0∞)]
    exact tsum_congr fun v => by simp [Set.indicator_apply, Vis]
  have hRm : Measurable R := by
    have : R = fun κ => ∑' v : Site d, (Vis v).indicator 1 κ := funext hRsum
    rw [this]
    exact Measurable.tsum fun v => measurable_one.indicator (measurableSet_vis meas v)
  have hRint : ∫⁻ κ, R κ ∂μ = ∑' v : Site d, μ (Vis v) := by
    simp only [hRsum]
    rw [lintegral_tsum fun v =>
      (measurable_one.indicator (measurableSet_vis meas v)).aemeasurable]
    exact tsum_congr fun v => lintegral_indicator_one (measurableSet_vis meas v)
  have hRtop : ∫⁻ κ, R κ ∂μ ≠ ⊤ := by
    have h := (hC₀ d r hd hr).2
    rw [← hμ] at h
    simp only [pow_one] at h
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hsumμ : Summable fun v : Site d => μ.real (Vis v) :=
    ENNReal.summable_toReal (hRint ▸ hRtop)
  set Rm := (∫⁻ κ, R κ ∂μ).toReal with hRmdef
  have htsumμ : ∑' v : Site d, μ.real (Vis v) = Rm := by
    rw [hRmdef, hRint, ENNReal.tsum_toReal_eq fun v => measure_ne_top _ _]
    rfl
  -- the sum over sites
  have hFm : ∀ v : Site d, Measurable (F r v) := fun v =>
    Finset.measurable_sum _ fun e _ => ((measurable_occ meas v e).sub_const r).indicator
      ((measurableSet_vis meas v).inter (measurableSet_near meas v e))
  have hFint : ∀ v : Site d, Integrable (F r v) μ := fun v =>
    Integrable.of_bound (hFm v).aestronglyMeasurable ((2 * d : ℕ) : ℝ)
      (Filter.Eventually.of_forall fun κ => by
        rw [Real.norm_eq_abs]
        exact (abs_F hr v κ).trans (Set.indicator_le_self' (fun _ _ => Nat.cast_nonneg _) κ))
  have hFnorm : Summable fun v : Site d => ∫ κ, ‖F r v κ‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun v => integral_nonneg fun _ => norm_nonneg _)
      (fun v => ?_) (hsumμ.mul_left ((2 * d : ℕ) : ℝ))
    have h : ∫ κ, ‖F r v κ‖ ∂μ
        ≤ ∫ κ, (Vis v).indicator (fun _ => ((2 * d : ℕ) : ℝ)) κ ∂μ := by
      refine integral_mono (hFint v).norm
        ((integrable_const _).indicator (measurableSet_vis meas v)) fun κ => ?_
      rw [Real.norm_eq_abs]
      exact abs_F hr v κ
    rw [integral_indicator_const _ (measurableSet_vis meas v), smul_eq_mul, mul_comm] at h
    exact h
  have hFsumI : Summable fun v : Site d => ∫ κ, F r v κ ∂μ :=
    Summable.of_norm_bounded hFnorm fun v => norm_integral_le_integral_norm _
  have hLHS : (∑' v : Site d, ∫ κ, (if v ∈ VisitedK nbr (δ₀ d) κ then
        ∑ e : Fin d × Bool,
          ((occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v e)).toNat : ℝ)
      else 0) ∂μ) = r * (2 * d) * Rm + ∫ κ, (∑' v : Site d, F r v κ) ∂μ := by
    have h : ∀ v : Site d, ∫ κ, (if v ∈ VisitedK nbr (δ₀ d) κ then
        ∑ e : Fin d × Bool,
          ((occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v e)).toNat : ℝ)
        else 0) ∂μ = r * (2 * d) * μ.real (Vis v) + ∫ κ, F r v κ ∂μ :=
      fun v => integral_site meas unv hd hlam hr hp hbd v
    rw [tsum_congr h, Summable.tsum_add (hsumμ.mul_left _) hFsumI, tsum_mul_left, htsumμ,
      integral_tsum_of_summable_integral_norm hFint hFnorm]
  -- the tree
  set G : Marks d → ℝ := fun ω => ∑' k, if Alive false ⊤ ω k then treeNb r ω k else 0 with hG
  set N : Marks d → ℝ := fun ω => ∑' k, if Alive false ⊤ ω k then (1 : ℝ) else 0 with hN
  set W : Marks d → ℝ≥0∞ := fun ω =>
    retSize ω ^ 2 * (if (1 : ℕ∞) ≤ axisReps ω then 1 else 0) with hW
  have hWm : Measurable W := (measurable_retSize.pow_const 2).mul measurable_bad
  have hGm : Measurable G :=
    Measurable.tsum fun k => Measurable.ite (measurableSet_alive k) (measurable_treeNb r k)
      measurable_const
  have hNm : Measurable N :=
    Measurable.tsum fun k => Measurable.ite (measurableSet_alive k) measurable_const
      measurable_const
  have hWint : ∫⁻ ω, W ω ∂ν ≤ ENNReal.ofReal (max C₂ 0 * tauOf d) := by
    have h := hC₂ d r hd hr
    rw [pow_one, Nat.cast_one, ← hν] at h
    refine h.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_))
    unfold tauOf; positivity
  have hStop : ∫⁻ ω, retSize ω ∂ν ≠ ⊤ := by
    have h := hC₄ d r hd hr
    rw [← hν] at h
    simp only [pow_one, pow_zero, mul_one, Nat.cast_zero, zero_le, ite_true] at h
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hmap : ∀ f : Marks d → ℝ≥0∞, Measurable f →
      ∫⁻ z, f (Φ z) ∂μ.prod ν = ∫⁻ ω, f ω ∂ν := by
    intro f hf
    rw [← lintegral_map hf hΦm, hΦ]
  have hmapR : ∀ f : Marks d → ℝ, Measurable f →
      ∫ z, f (Φ z) ∂μ.prod ν = ∫ ω, f ω ∂ν := by
    intro f hf
    rw [← integral_map hΦm.aemeasurable hf.aestronglyMeasurable, hΦ]
  have hmapI : ∀ f : Marks d → ℝ, Integrable f ν → Integrable (fun z => f (Φ z)) (μ.prod ν) := by
    intro f hf
    rw [← hΦ] at hf
    exact hf.comp_measurable hΦm
  have hSi : Integrable (fun ω => (retSize ω).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top measurable_retSize.aemeasurable hStop
  have hWtop : ∫⁻ ω, W ω ∂ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hWint
  have hWi : Integrable (fun ω => (W ω).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hWm.aemeasurable hWtop
  have hWR : ∫ z, (W (Φ z)).toReal ∂μ.prod ν ≤ max C₂ 0 * tauOf d := by
    rw [hmapR (fun ω => (W ω).toReal) hWm.ennreal_toReal,
      integral_toReal hWm.aemeasurable (ae_lt_top hWm hWtop)]
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (le_max_right _ _) (by unfold tauOf; positivity)) hWint
  -- the facts which hold almost surely
  have hjumps : ∀ᵐ κ ∂μ, ∀ x, {j | κ.1.2 x j ≠ none}.Infinite := by
    have h : ∀ᵐ s ∂ArwPoint.instrMeasure d lam, ∀ x, {j | s x j ≠ none}.Infinite :=
      ArwPoint.ae_infinite_jumps (Nat.succ_le_of_lt hd) hlam
    have h1 : ∀ᵐ a ∂(Measure.infinitePi fun _ : Site d => coin r).prod (ArwPoint.instrMeasure d lam),
        ∀ x, {j | a.2 x j ≠ none}.Infinite := Measure.quasiMeasurePreserving_snd.ae h
    exact Measure.quasiMeasurePreserving_fst.ae h1
  have hfin : ∀ᵐ z ∂μ.prod ν, retSize (Φ z) < ⊤ := by
    have h := ae_lt_top measurable_retSize hStop
    rw [← hΦ] at h
    exact ae_of_ae_map hΦm.aemeasurable h
  have hcmp : ∀ᵐ z ∂μ.prod ν,
      |(∑' v, F r v z.1) - G (Φ z)| ≤ 3 * (W (Φ z)).toReal ∧
      |N (Φ z) - (R z.1).toReal| ≤ (W (Φ z)).toReal ∧
      |G (Φ z)| ≤ 2 * (retSize (Φ z)).toReal ∧ |N (Φ z)| ≤ (retSize (Φ z)).toReal ∧
      newCount false ⊤ (Φ z) = R z.1 := by
    filter_upwards [hfin, wr d lam r p false hd hlam hr hp,
      Measure.quasiMeasurePreserving_fst.ae hjumps] with z h1 h2 h3
    have h4 : newCount false ⊤ (walkMarks false z.1 z.2) = R z.1 := h2.1
    have h := compare tw hd hr z.1 z.2 (Φ z) rfl h3 h1 h4
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, h4⟩
  have hGi : Integrable (fun z => G (Φ z)) (μ.prod ν) := by
    refine Integrable.mono' ((hmapI _ hSi).const_mul 2)
      (hGm.comp hΦm).aestronglyMeasurable ?_
    filter_upwards [hcmp] with z hz
    rw [Real.norm_eq_abs]; exact hz.2.2.1
  have hNi : Integrable (fun z => N (Φ z)) (μ.prod ν) := by
    refine Integrable.mono' (hmapI _ hSi) (hNm.comp hΦm).aestronglyMeasurable ?_
    filter_upwards [hcmp] with z hz
    rw [Real.norm_eq_abs]; exact hz.2.2.2.1
  have hFtm : Measurable fun κ : KEnv d => ∑' v : Site d, F r v κ := Measurable.tsum hFm
  have hFi : Integrable (fun z : KEnv d × Marks d => ∑' v : Site d, F r v z.1) (μ.prod ν) := by
    refine Integrable.mono' (hGi.norm.add ((hmapI _ hWi).const_mul 3))
      (hFtm.comp measurable_fst).aestronglyMeasurable ?_
    filter_upwards [hcmp] with z hz
    have h := abs_sub_abs_le_abs_sub (∑' v, F r v z.1) (G (Φ z))
    simp only [Pi.add_apply, Real.norm_eq_abs]
    linarith [hz.1]
  have hRi : Integrable (fun z : KEnv d × Marks d => (R z.1).toReal) (μ.prod ν) :=
    (integrable_toReal_of_lintegral_ne_top hRm.aemeasurable hRtop).comp_fst ν
  have hRI : ∫ z, (R z.1).toReal ∂μ.prod ν = Rm := by
    rw [integral_fun_fst fun κ => (R κ).toReal, probReal_univ, one_smul,
      integral_toReal hRm.aemeasurable (ae_lt_top hRm hRtop)]
  have hnewI : ∫⁻ ω, newCount false ⊤ ω ∂ν = ∫⁻ κ, R κ ∂μ := by
    have h1 : ∫⁻ z, newCount false ⊤ (Φ z) ∂μ.prod ν = ∫⁻ ω, newCount false ⊤ ω ∂ν :=
      hmap (newCount false ⊤) measurable_newCount
    have h2 : ∫⁻ z, newCount false ⊤ (Φ z) ∂μ.prod ν = ∫⁻ z, R z.1 ∂μ.prod ν :=
      lintegral_congr_ae (hcmp.mono fun z hz => hz.2.2.2.2)
    have h3 : ∫⁻ z, R z.1 ∂μ.prod ν = ∫⁻ κ, R κ ∂μ := by
      rw [← lintegral_map hRm measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    exact h1.symm.trans (h2.trans h3)
  have hTm : Tm d lam r p = Rm := congrArg ENNReal.toReal hnewI
  have hFI : ∫ z, (∑' v : Site d, F r v z.1) ∂μ.prod ν = ∫ κ, (∑' v : Site d, F r v κ) ∂μ := by
    rw [integral_fun_fst fun κ => ∑' v : Site d, F r v κ, probReal_univ, one_smul]
  -- the three errors
  have e1 : |(∫ κ, (∑' v : Site d, F r v κ) ∂μ) - ∫ ω, G ω ∂ν|
      ≤ 3 * (max C₂ 0 * tauOf d) := by
    rw [← hFI, ← hmapR G hGm, ← integral_sub hFi hGi]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono_ae (hFi.sub hGi).abs ((hmapI _ hWi).const_mul 3)
      (hcmp.mono fun z hz => hz.1)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hWR (by norm_num)
  have e2 := hC₃ d r hd hr
  rw [← hν] at e2
  change |(∫ ω, G ω ∂ν) - p * (r * sOf lam - r * (uOf lam + r) + r * (sOf lam - r))
    * ∫ ω, N ω ∂ν| ≤ C₃ * tauOf d at e2
  have e3 : |(∫ ω, N ω ∂ν) - Rm| ≤ max C₂ 0 * tauOf d := by
    rw [← hRI, ← hmapR N hNm, ← integral_sub hNi hRi]
    refine abs_integral_le_integral_abs.trans ?_
    exact (integral_mono_ae (hNi.sub hRi).abs (hmapI _ hWi)
      (hcmp.mono fun z hz => hz.2.1)).trans hWR
  set c := p * (r * sOf lam - r * (uOf lam + r) + r * (sOf lam - r)) with hc
  have hc3 : |c| ≤ 3 := by
    have hu : uOf lam = 1 - sOf lam := rfl
    have h1 : |2 * sOf lam - uOf lam - 2 * r| ≤ 3 := by
      rw [hu, abs_le]; constructor <;> linarith [hr.1, hr.2]
    have h2 : c = (p * r) * (2 * sOf lam - uOf lam - 2 * r) := by rw [hc]; ring
    have h3 : |p * r| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hp.1 hr.1)]
      exact (mul_le_mul hp.2 hr.2 hr.1 zero_le_one).trans_eq (one_mul _)
    rw [h2, abs_mul]
    exact (mul_le_mul h3 h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have e4 : |c * ((∫ ω, N ω ∂ν) - Rm)| ≤ 3 * (max C₂ 0 * tauOf d) := by
    rw [abs_mul]
    exact mul_le_mul hc3 e3 (abs_nonneg _) (by norm_num)
  dsimp only
  rw [hLHS, hTm]
  have key : r * (2 * d) * Rm + (∫ κ, (∑' v : Site d, F r v κ) ∂μ) - (r * (2 * d) + c) * Rm
      = ((∫ κ, (∑' v : Site d, F r v κ) ∂μ) - ∫ ω, G ω ∂ν)
        + ((∫ ω, G ω ∂ν) - c * ∫ ω, N ω ∂ν) + c * ((∫ ω, N ω ∂ν) - Rm) := by
    ring
  rw [key]
  refine (abs_add_three _ _ _).trans ?_
  linarith

end ArwHighDim.Seeded
