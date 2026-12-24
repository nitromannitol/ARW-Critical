/-
The expected number of endpoints of one tree whose ancestors stay within `27 L` of the centre
while a close relative of one of them leaves `28 L` is `O(γ^n / d)` (l.228-236).

Such a relative needs two steps in the first two coordinates inside one block of depth `h`, which
costs `O(1/d^2)` at every level, and only `O(h^2 d)` levels matter.
-/
import HighDimSeeded.UpperTrialsRoot
import HighDimSeeded.Proofs.Shared.Close

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace NearEdge

variable {d : ℕ}

/-! ## The tree -/

lemma below_root (k : ℕ) : Below 0 k :=
  Index.below_zero k

lemma alive_up (h : ℕ∞) (ω : Marks d) (k : ℕ) (ha : Alive false h ω k) (m : ℕ) :
    Alive false h ω (parent^[m] k) :=
  Index.alive_parent_iterate false h ω m k ha

lemma pos_up (ω : Marks d) (a : ℕ) :
    ∀ m ≤ gen a, pos ω a = pos ω (parent^[m] a) + ∑ i ∈ Finset.range m, (ω (parent^[i] a)).1 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    have h0 : parent^[m] a ≠ 0 := by
      intro h0
      have h1 := gen_iterate m a
      have hg : gen 0 = 0 := VStep.gen_eq 0 0 (by norm_num) (by norm_num)
      rw [h0, hg] at h1
      omega
    rw [ih (by omega), Close_pos_succ ω h0, Finset.sum_range_succ,
      Function.iterate_succ_apply']
    abel

/-- The vertices strictly below the top of `c`, not deeper than `c`. -/
noncomputable def block (h c : ℕ) : Finset ℕ :=
  (Close_ball (2 * h) c).filter fun v => gen (top (h : ℕ∞) c) < gen v ∧ gen v ≤ gen c

lemma mem_block {h j c a i : ℕ} (hc : gen c = j) (ha : gen a = j)
    (htop : top (h : ℕ∞) a = top (h : ℕ∞) c) (hi : i < min h j) :
    parent^[i] a ∈ block h c := by
  have hu : top (h : ℕ∞) c = parent^[min h j] c := by rw [top_eq_iterate, hc]
  have hua : parent^[min h j] a = parent^[min h j] c := by
    rw [← hu, ← htop, top_eq_iterate, ha]
  have hgu : gen (top (h : ℕ∞) c) = j - min h j := by rw [hu, gen_iterate, hc]
  unfold block
  rw [Finset.mem_filter, gen_iterate, hgu, ha, hc]
  refine ⟨?_, by omega, by omega⟩
  unfold Close_ball
  rw [Finset.mem_biUnion]
  refine ⟨min h j + (min h j - i), Finset.mem_range.2 (by omega), ?_⟩
  refine Close_down c _ _ _ ?_
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le, hua]
  exact Close_up c _

lemma card_block (h c : ℕ) : (block h c).card ≤ ∑ j ∈ Finset.range (2 * h + 1), 3 ^ j :=
  (Finset.card_filter_le _ _).trans (Close_card_ball _ _)

lemma card_fibre (h j u : ℕ) :
    ((genSet j).filter fun c => top (h : ℕ∞) c = u).card
      ≤ ∑ i ∈ Finset.range (h + 1), 3 ^ i := by
  refine (Finset.card_le_card fun c hc => ?_).trans (Close_card_ball h u)
  rw [Finset.mem_filter] at hc
  unfold Close_ball
  rw [Finset.mem_biUnion]
  refine ⟨min h (gen c), Finset.mem_range.2 (by omega), ?_⟩
  have h1 := Close_down u 0 (min h (gen c)) c (by
    rw [← top_eq_iterate, hc.2]
    simp [Close_sph])
  rwa [zero_add] at h1

/-! ## One step -/

/-- The step moves one of the first two coordinates. -/
def Planar (y : Site d) : Prop := ∃ c : Fin d, c.val < 2 ∧ y c ≠ 0

lemma stepLaw_planar (hd : 2 ≤ d) :
    stepLaw d {y : Site d | Planar y} ≤ ENNReal.ofReal (2 / d) := by
  have hd0 : 0 < d := by omega
  set S : Finset (Fin d × Bool) := {⟨0, hd0⟩, ⟨1, by omega⟩} ×ˢ Finset.univ with hS
  have hind : ∀ e : Fin d × Bool, Measure.dirac (nbr (0 : Site d) e) {y : Site d | Planar y}
      ≤ if e ∈ S then 1 else 0 := by
    intro e
    rw [Measure.dirac_apply]
    refine Set.indicator_apply_le' (fun he => ?_) fun _ => zero_le
    obtain ⟨c, hc, hne⟩ := he
    have hce : c = e.1 := by
      by_contra hce
      exact hne (by simp [nbr, Function.update_of_ne hce])
    have hmem : e ∈ S := by
      rw [hS, Finset.mem_product]
      refine ⟨?_, Finset.mem_univ _⟩
      rw [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff, ← hce]
      change c.val = 0 ∨ c.val = 1
      omega
    simp [hmem]
  have hcard : S.card ≤ 4 := by
    rw [hS, Finset.card_product, Finset.card_univ, Fintype.card_bool]
    exact Nat.mul_le_mul_right 2 Finset.card_le_two
  have hsum : ∑ e : Fin d × Bool, Measure.dirac (nbr (0 : Site d) e) {y : Site d | Planar y}
      ≤ 4 := by
    refine (Finset.sum_le_sum fun e _ => hind e).trans ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  unfold stepLaw
  rw [ite_eq_left hd0, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
  refine (mul_le_mul_right hsum _).trans (le_of_eq ?_)
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  rw [ENNReal.ofReal_div_of_pos hdr, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, Nat.cast_mul,
    Nat.cast_ofNat, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
    show (4 : ℝ≥0∞) = 2 * 2 by norm_num, div_eq_mul_inv]
  have h2 : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  calc (2 : ℝ≥0∞)⁻¹ * (d : ℝ≥0∞)⁻¹ * (2 * 2)
      = ((2 : ℝ≥0∞)⁻¹ * 2) * (2 * (d : ℝ≥0∞)⁻¹) := by ring
    _ = 2 * (d : ℝ≥0∞)⁻¹ := by rw [h2, one_mul]

/-! ## Leaving the square -/

lemma far (hd : 2 ≤ d) (ω : Marks d) (hω : UnitSteps ω) (x : Site d) (w : ℝ × ℝ) (a m : ℕ)
    (hm : m ≤ gen a) [DecidablePred fun i => Planar (ω (parent^[i] a)).1] :
    nrm (proj2 (x + pos ω a) - w) ≤ nrm (proj2 (x + pos ω (parent^[m] a)) - w)
      + ((Finset.range m).filter fun i => Planar (ω (parent^[i] a)).1).card := by
  have hstep : ∀ c : Fin d, c.val < 2 →
      |∑ i ∈ Finset.range m, (((ω (parent^[i] a)).1 c : ℤ) : ℝ)|
        ≤ ((Finset.range m).filter fun i => Planar (ω (parent^[i] a)).1).card := by
    intro c hc
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : ((ω (parent^[i] a)).1 c).natAbs ≤ 1 := by
      have h2 := hω (parent^[i] a)
      unfold dist1 at h2
      simp only [Pi.zero_apply, sub_zero] at h2
      exact (Finset.single_le_sum (f := fun c => ((ω (parent^[i] a)).1 c).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans h2
    split
    · rw [Nat.cast_one, ← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast h1
    · rename_i hp
      have h0 : (ω (parent^[i] a)).1 c = 0 := by
        by_contra h0
        exact hp ⟨c, hc, h0⟩
      simp [h0]
  have hco : ∀ (c : Fin d), c.val < 2 → ∀ v : ℝ,
      |(((x + pos ω a) c : ℤ) : ℝ) - v| ≤ |(((x + pos ω (parent^[m] a)) c : ℤ) : ℝ) - v|
        + ((Finset.range m).filter fun i => Planar (ω (parent^[i] a)).1).card := by
    intro c hc v
    have h1 : (((x + pos ω a) c : ℤ) : ℝ) - v
        = ((((x + pos ω (parent^[m] a)) c : ℤ) : ℝ) - v)
          + ∑ i ∈ Finset.range m, (((ω (parent^[i] a)).1 c : ℤ) : ℝ) := by
      rw [pos_up ω a m hm]
      simp only [Pi.add_apply, Finset.sum_apply, Int.cast_add, Int.cast_sum]
      ring
    rw [h1]
    exact (abs_add_le _ _).trans (add_le_add_right (hstep c hc) _)
  unfold nrm proj2
  simp only [dite_eq_left hd, Prod.fst_sub, Prod.snd_sub]
  refine max_le ?_ ?_
  · exact (hco ⟨0, by omega⟩ (by simp) w.1).trans (add_le_add_left (le_max_left _ _) _)
  · exact (hco ⟨1, by omega⟩ (by simp) w.2).trans (add_le_add_left (le_max_right _ _) _)

/-- Two vertices of the block whose steps move the first two coordinates, and `L < h`. -/
lemma two_steps (hd : 2 ≤ d) (ω : Marks d) (hω : UnitSteps ω) (x : Site d) (w : ℝ × ℝ)
    (L : ℝ) (hL : 1 ≤ L) (h n z : ℕ) (hz : gen z = n)
    (hP : nearEdgeP h d n ∅ ∅ w L x ω z) :
    L < h ∧ ∃ j ≤ n, ∃ q ∈ (block h (parent^[n - j] z)).offDiag,
      Planar (ω q.1).1 ∧ Planar (ω q.2).1 := by
  classical
  obtain ⟨hin, j, hj, a, ha, htop, hout⟩ := hP
  set c := parent^[n - j] z with hc
  have hgc : gen c = j := by rw [hc, gen_iterate, hz]; omega
  set m := min h j with hm
  have hua : parent^[m] a = top (h : ℕ∞) c := by rw [← htop, top_eq_iterate, ha]
  have huz : top (h : ℕ∞) c = parent^[m + (n - j)] z := by
    rw [top_eq_iterate, hgc, ← hm, hc, ← Function.iterate_add_apply]
  have h27 := hin (m + (n - j)) (by omega)
  rw [← huz, ← hua] at h27
  have h1 := far hd ω hω x w a m (by omega)
  set I := (Finset.range m).filter fun i => Planar (ω (parent^[i] a)).1 with hI
  have hLI : L < (I.card : ℝ) := by linarith
  have hIm : I.card ≤ m := (Finset.card_filter_le _ _).trans (Finset.card_range m).le
  refine ⟨hLI.trans_le (by exact_mod_cast hIm.trans (min_le_left h j)), j, hj, ?_⟩
  have h2 : 1 < I.card := by exact_mod_cast hL.trans_lt hLI
  obtain ⟨i, hi, k, hk, hik⟩ := Finset.one_lt_card.1 h2
  rw [hI, Finset.mem_filter, Finset.mem_range] at hi hk
  refine ⟨(parent^[i] a, parent^[k] a), Finset.mem_offDiag.2 ⟨?_, ?_, ?_⟩, hi.2, hk.2⟩
  · exact mem_block hgc ha htop hi.1
  · exact mem_block hgc ha htop hk.1
  · intro he
    have h3 := congrArg gen (show parent^[i] a = parent^[k] a from he)
    rw [gen_iterate, gen_iterate, ha] at h3
    omega

/-! ## The expectation -/

/-- Both vertices of the pair have a step in the first two coordinates. -/
def Both (q : ℕ × ℕ) : Set (Marks d) := {ω | Planar (ω q.1).1 ∧ Planar (ω q.2).1}

lemma both_meas (q : ℕ × ℕ) : MeasurableSet (Both (d := d) q) := by
  have h : ∀ k : ℕ, MeasurableSet {ω : Marks d | Planar (ω k).1} := fun k =>
    (measurable_fst.comp (measurable_pi_apply k))
      (Set.to_countable {y : Site d | Planar y}).measurableSet
  exact (h q.1).inter (h q.2)

open scoped Classical in
/-- The number of existing endpoints below `c`. -/
noncomputable def cnt (h n c : ℕ) (ω : Marks d) : ℝ≥0∞ :=
  (((genSet n).filter fun k => Below c k ∧ Alive false (h : ℕ∞) ω k).card : ℝ≥0∞)

lemma cnt_meas (h n c : ℕ) : Measurable (cnt (d := d) h n c) := by
  classical
  have h1 : cnt (d := d) h n c = fun ω => ∑ k ∈ genSet n,
      if Below c k ∧ Alive false (h : ℕ∞) ω k then (1 : ℝ≥0∞) else 0 := by
    funext ω
    unfold cnt
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ => by split <;> simp
  rw [h1]
  refine Finset.measurable_sum _ fun k _ => Measurable.ite ?_ measurable_const measurable_const
  by_cases hk : Below c k
  · simpa only [hk, true_and] using TailJ_alive_meas false (h : ℕ∞) k
  · simp [hk]

lemma nearN_le (hd : 2 ≤ d) (ω : Marks d) (hω : UnitSteps ω) (F U : Set (Site d)) (x : Site d)
    (w : ℝ × ℝ) (L : ℝ) (hL : 1 ≤ L) (h n : ℕ) [∀ q : ℕ × ℕ, Decidable (ω ∈ Both (d := d) q)] :
    (nearN n h (nearEdgeP h d n F U w L x) ω : ℝ≥0∞)
      ≤ ∑ j ∈ Finset.range (n + 1), ∑ c ∈ genSet j, ∑ q ∈ (block h c).offDiag,
          (Both q).indicator (cnt h n c) ω := by
  classical
  have h1 : nearN n h (nearEdgeP h d n F U w L x) ω
      ≤ ∑ j ∈ Finset.range (n + 1), ∑ c ∈ genSet j, ∑ q ∈ (block h c).offDiag,
          if ω ∈ Both q then
            ((genSet n).filter fun k => Below c k ∧ Alive false (h : ℕ∞) ω k).card else 0 := by
    have hsub : ((genSet n).filter fun z =>
          Alive false (h : ℕ∞) ω z ∧ nearEdgeP h d n F U w L x ω z)
        ⊆ (Finset.range (n + 1)).biUnion fun j => (genSet j).biUnion fun c =>
          (block h c).offDiag.biUnion fun q => if ω ∈ Both q then
            (genSet n).filter fun k => Below c k ∧ Alive false (h : ℕ∞) ω k else ∅ := by
      intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzn, hal, hP⟩ := hz
      have hgz := (Close_mem_genSet z n).1 hzn
      obtain ⟨-, j, hj, q, hq, hq1, hq2⟩ := two_steps hd ω hω x w L hL h n z hgz hP
      have hgc : gen (parent^[n - j] z) = j := by rw [gen_iterate, hgz]; omega
      simp only [Finset.mem_biUnion, Finset.mem_range]
      refine ⟨j, by omega, parent^[n - j] z, (Close_mem_genSet _ _).2 hgc, q, hq, ?_⟩
      rw [ite_eq_left (show ω ∈ Both q from ⟨hq1, hq2⟩), Finset.mem_filter]
      refine ⟨hzn, ⟨by omega, ?_⟩, hal⟩
      rw [hgz, hgc]
    unfold nearN
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun j _ => Finset.card_biUnion_le.trans ?_
    refine Finset.sum_le_sum fun c _ => Finset.card_biUnion_le.trans ?_
    refine Finset.sum_le_sum fun q _ => ?_
    split <;> simp
  refine (Nat.cast_le.2 h1).trans (le_of_eq ?_)
  simp only [Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : ω ∈ Both q
  · rw [ite_eq_left hq, Set.indicator_of_mem hq]
    rfl
  · rw [ite_eq_right hq, Set.indicator_of_notMem hq, Nat.cast_zero]

/-- The constant of one level. -/
def M (h : ℕ) : ℕ :=
  (∑ j ∈ Finset.range (2 * h + 1), 3 ^ j) ^ 2 * (∑ j ∈ Finset.range (h + 1), 3 ^ j)
    * 2 ^ (h + 2) * 2 ^ (h + 2)

lemma level (hfresh : FreshStepStmt) (hdesc : DescBoundGoal) (lam : ℝ) (hlam : 0 < lam)
    (h : ℕ) (hh : 1 ≤ h) (hd : 2 ^ (h + 1) ≤ d) (hd2 : 2 ≤ d) (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (γ : ℝ) (V : State h → ℝ) (hP : PerronData lam h d r γ V) (hγ : 1 ≤ γ) (n j : ℕ)
    (hj : j ≤ n) :
    ∑ c ∈ genSet j, ∑ q ∈ (block h c).offDiag,
        ∫⁻ ω, (Both q).indicator (cnt h n c) ω ∂marksLaw d lam r 1
      ≤ ENNReal.ofReal (M h * γ ^ n * (2 / d) ^ 2) := by
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  set μ := marksLaw d lam r 1 with hμ
  have hμ1 : IsProbabilityMeasure μ := by rw [hμ]; unfold marksLaw; infer_instance
  set K := ∑ j ∈ Finset.range (2 * h + 1), 3 ^ j with hK
  set K1 := ∑ j ∈ Finset.range (h + 1), 3 ^ j with hK1
  set P := ENNReal.ofReal (2 / d) ^ 2 with hPdef
  set X := ENNReal.ofReal (2 ^ (h + 2) * γ ^ (n - j)) with hX
  -- one pair of one vertex of level `j`
  have hpair : ∀ c ∈ genSet j, ∀ q ∈ (block h c).offDiag,
      ∫⁻ ω, (Both q).indicator (cnt h n c) ω ∂μ
        ≤ X * (μ {ω | Alive false (h : ℕ∞) ω (top (h : ℕ∞) c)} * P) := by
    intro c hc q hq
    have hgc := (Close_mem_genSet c j).1 hc
    obtain ⟨hq1, hq2, hne⟩ := Finset.mem_offDiag.1 hq
    unfold block at hq1 hq2
    rw [Finset.mem_filter] at hq1 hq2
    have hdep : ∀ ω ω' : Marks d, (∀ k, gen k ≤ gen c → ω k = ω' k) →
        (ω ∈ Both q ↔ ω' ∈ Both q) := by
      intro ω ω' hag
      unfold Both
      simp only [Set.mem_ofPred_eq, hag q.1 hq1.2.2, hag q.2 hq2.2.2]
    have h1 := hdesc lam hlam h hh d hd r hr γ V hP hγ c n (by omega) (Both q)
      (both_meas q) hdep
    rw [lintegral_indicator (both_meas q)]
    refine h1.trans ?_
    rw [hgc, ← hμ, ← hX]
    refine mul_le_mul_right ?_ _
    set u := top (h : ℕ∞) c with hu
    have hmono : Both q ∩ {ω | Alive false (h : ℕ∞) ω c}
        ⊆ {ω | Alive false (h : ℕ∞) ω u}
          ∩ {ω | (fun i => (ω (![q.1, q.2] i)).1)
              ∈ Set.univ.pi fun _ : Fin 2 => {y : Site d | Planar y}} := by
      rintro ω ⟨hb, hal⟩
      refine ⟨?_, fun i _ => ?_⟩
      · rw [hu, top_eq_iterate]
        exact alive_up _ ω c hal _
      · fin_cases i
        exacts [hb.1, hb.2]
    have hinj : Function.Injective ![q.1, q.2] := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab hne
      · exact absurd hab.symm hne
      · rfl
    have h2 := hfresh d (by omega) lam r 1 (gen u) 2 ![q.1, q.2] hinj
      (fun i => by fin_cases i; exacts [hq1.2.1, hq2.2.1])
      {ω | Alive false (h : ℕ∞) ω u} (TailJ_alive_meas false (h : ℕ∞) u)
      (fun ω ω' hag => by
        have h3 := TailJ_data_congr false (h : ℕ∞) ω ω' u
          fun i hi => hag i (Close_gen_mono hi)
        simp only [Set.mem_ofPred_eq, Alive, h3])
      (Set.univ.pi fun _ : Fin 2 => {y : Site d | Planar y})
    refine (measure_mono hmono).trans (h2.le.trans (mul_le_mul_right ?_ _))
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hPdef]
    exact pow_le_pow_left' (stepLaw_planar hd2) 2
  -- the ancestors at the top of the blocks
  have hroot : ∑ u ∈ genSet (j - h), μ {ω | Alive false (h : ℕ∞) ω u}
      ≤ ENNReal.ofReal (2 ^ (h + 2) * γ ^ (j - h)) := by
    have hg : gen 0 = 0 := VStep.gen_eq 0 0 (by norm_num) (by norm_num)
    have h1 := hdesc lam hlam h hh d hd r hr γ V hP hγ 0 (j - h) (by omega) Set.univ
      MeasurableSet.univ (fun _ _ _ => by simp)
    rw [setLIntegral_univ, ← hμ, hg, Nat.sub_zero] at h1
    have h2 : ∫⁻ ω, cnt h (j - h) 0 ω ∂μ
        = ∑ u ∈ genSet (j - h), μ {ω | Alive false (h : ℕ∞) ω u} := by
      classical
      have h3 : ∀ ω : Marks d, cnt h (j - h) 0 ω = ∑ u ∈ genSet (j - h),
          {ω | Alive false (h : ℕ∞) ω u}.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
        intro ω
        unfold cnt
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [below_root u, true_and, Set.indicator_apply, Set.mem_ofPred_eq]
        split <;> simp
      simp only [h3]
      rw [lintegral_finsetSum _ fun u _ =>
        measurable_const.indicator (TailJ_alive_meas false (h : ℕ∞) u)]
      exact Finset.sum_congr rfl fun u _ =>
        lintegral_indicator_one (TailJ_alive_meas false (h : ℕ∞) u)
    rw [← h2]
    refine h1.trans ?_
    exact (mul_le_mul_right prob_le_one _).trans (mul_one _).le
  have htops : ∑ c ∈ genSet j, μ {ω | Alive false (h : ℕ∞) ω (top (h : ℕ∞) c)}
      ≤ K1 * ENNReal.ofReal (2 ^ (h + 2) * γ ^ (j - h)) := by
    have hmaps : ∀ c ∈ genSet j, top (h : ℕ∞) c ∈ genSet (j - h) := by
      intro c hc
      have hgc := (Close_mem_genSet c j).1 hc
      rw [Close_mem_genSet, top_eq_iterate, gen_iterate, hgc]
      omega
    rw [← Finset.sum_fiberwise_of_maps_to' hmaps
      (fun u => μ {ω | Alive false (h : ℕ∞) ω u})]
    refine le_trans ?_ (mul_le_mul_right hroot _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_left (by exact_mod_cast card_fibre h j u) _
  have hc : ∀ c ∈ genSet j, ∑ q ∈ (block h c).offDiag,
        ∫⁻ ω, (Both q).indicator (cnt h n c) ω ∂μ
      ≤ ((K ^ 2 : ℕ) : ℝ≥0∞) * X * P
          * μ {ω | Alive false (h : ℕ∞) ω (top (h : ℕ∞) c)} := by
    intro c hc
    refine (Finset.sum_le_card_nsmul _ _ _ (hpair c hc)).trans ?_
    have hcard : (block h c).offDiag.card ≤ K ^ 2 := by
      rw [Finset.offDiag_card, sq]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (card_block h c) (card_block h c))
    rw [nsmul_eq_mul]
    refine (mul_le_mul_left (Nat.cast_le.2 hcard) _).trans (le_of_eq ?_)
    ring
  refine (Finset.sum_le_sum hc).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_right htops _).trans ?_
  have hpow : γ ^ (n - j) * γ ^ (j - h) ≤ γ ^ n := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hγ (by omega)
  have h2d : (0 : ℝ) ≤ 2 / d := by positivity
  rw [hX, hPdef, ← ENNReal.ofReal_natCast (K ^ 2), ← ENNReal.ofReal_natCast K1,
    ← ENNReal.ofReal_pow h2d, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hM : (M h : ℝ) = ((K ^ 2 : ℕ) : ℝ) * K1 * 2 ^ (h + 2) * 2 ^ (h + 2) := by
    unfold M
    rw [← hK, ← hK1]
    push_cast
    ring
  rw [hM]
  calc ((K ^ 2 : ℕ) : ℝ) * (2 ^ (h + 2) * γ ^ (n - j)) * (2 / d) ^ 2
        * ((K1 : ℝ) * (2 ^ (h + 2) * γ ^ (j - h)))
      = ((K ^ 2 : ℕ) : ℝ) * K1 * 2 ^ (h + 2) * 2 ^ (h + 2)
          * (γ ^ (n - j) * γ ^ (j - h)) * (2 / d) ^ 2 := by ring
    _ ≤ ((K ^ 2 : ℕ) : ℝ) * K1 * 2 ^ (h + 2) * 2 ^ (h + 2) * γ ^ n * (2 / d) ^ 2 := by
        gcongr

end NearEdge

open NearEdge in
theorem NearEdgeStmt_holds : NearEdgeStmt := by
  intro hfresh hdesc lam hlam h hh
  have hM : 0 < M h := by
    unfold M
    have h1 : ∀ k : ℕ, 0 < ∑ j ∈ Finset.range (k + 1), 3 ^ j := fun k =>
      Finset.sum_pos (fun _ _ => by positivity) ⟨0, Finset.mem_range.2 (by omega)⟩
    have h2 := h1 (2 * h)
    have h3 := h1 h
    positivity
  refine ⟨((h : ℝ) ^ 2 + 1) * M h * 4, by
    have : (0 : ℝ) < M h := by exact_mod_cast hM
    positivity, ?_⟩
  intro d hd r hr γ V hP hγ F U w x _ _ n hL
  have hd2 : 2 ≤ d := by
    have : 2 ^ 1 ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  set L := Real.sqrt (n / d) with hLdef
  set μ := marksLaw d lam r 1 with hμ
  have hae : ∀ᵐ ω ∂μ, UnitSteps ω := ae_unitSteps d lam r 1
  by_cases hbig : (h : ℝ) ≤ L
  · have h0 : ∀ᵐ ω ∂μ, (nearN n h (nearEdgeP h d n F U w L x) ω : ℝ≥0∞) = 0 := by
      filter_upwards [hae] with ω hω
      classical
      rw [Nat.cast_eq_zero]
      unfold nearN
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro z hz ⟨-, hPz⟩
      have h1 := (two_steps hd2 ω hω x w L hL h n z ((Close_mem_genSet z n).1 hz) hPz).1
      linarith
    rw [lintegral_congr_ae h0, lintegral_zero]
    exact zero_le
  have hn : n + 1 ≤ (h ^ 2 + 1) * d := by
    have h1 : L < h := lt_of_not_ge hbig
    rw [hLdef, Real.sqrt_lt' (by exact_mod_cast (show 0 < h by omega)), div_lt_iff₀ hdr] at h1
    have h2 : n < h ^ 2 * d := by exact_mod_cast h1
    rw [add_mul, one_mul]
    omega
  classical
  have hmeas : ∀ (c : ℕ) (q : ℕ × ℕ),
      Measurable ((Both (d := d) q).indicator (cnt h n c)) := fun c q =>
    (cnt_meas h n c).indicator (both_meas q)
  have hle : ∫⁻ ω, (nearN n h (nearEdgeP h d n F U w L x) ω : ℝ≥0∞) ∂μ
      ≤ ∑ j ∈ Finset.range (n + 1), ∑ c ∈ genSet j, ∑ q ∈ (block h c).offDiag,
          ∫⁻ ω, (Both q).indicator (cnt h n c) ω ∂μ := by
    refine (lintegral_mono_ae (g := fun ω => ∑ j ∈ Finset.range (n + 1), ∑ c ∈ genSet j,
      ∑ q ∈ (block h c).offDiag, (Both q).indicator (cnt h n c) ω) ?_).trans (le_of_eq ?_)
    · filter_upwards [hae] with ω hω
      exact nearN_le hd2 ω hω F U x w L hL h n
    rw [lintegral_finsetSum _ fun j _ => Finset.measurable_sum _ fun c _ =>
      Finset.measurable_sum _ fun q _ => hmeas c q]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_finsetSum _ fun c _ => Finset.measurable_sum _ fun q _ => hmeas c q]
    exact Finset.sum_congr rfl fun c _ => lintegral_finsetSum _ fun q _ => hmeas c q
  refine hle.trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (M h * γ ^ n * (2 / d) ^ 2))
    fun j hj => level hfresh hdesc lam hlam h (by omega) hd hd2 r hr γ V hP hγ n j
      (by rw [Finset.mem_range] at hj; omega)).trans ?_
  rw [Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnr : ((n + 1 : ℕ) : ℝ) ≤ ((h : ℝ) ^ 2 + 1) * d := by exact_mod_cast hn
  calc ((n + 1 : ℕ) : ℝ) * (M h * γ ^ n * (2 / d) ^ 2)
      ≤ (((h : ℝ) ^ 2 + 1) * d) * (M h * γ ^ n * (2 / d) ^ 2) :=
        mul_le_mul_of_nonneg_right hnr (by positivity)
    _ = ((h : ℝ) ^ 2 + 1) * M h * 4 * γ ^ n / d := by
        field_simp
        ring

end ArwHighDim.Seeded
