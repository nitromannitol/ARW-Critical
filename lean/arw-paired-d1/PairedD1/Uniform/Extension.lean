/-
The extra reverse test of the sites `0, ..., n` is the event that the height never returns to
zero, it has probability `(n + 2) / (2 (n + 1))`, and on it the bits have the terminal law.
-/
import PairedD1.Uniform.ExtCommon
import PairedD1.Avalanche.AvalancheBasics
import ArwStacks.RestGreatest

open MeasureTheory ProbabilityTheory ArwStacks ArwPoint
open scoped Classical ENNReal

namespace ArwPaired

open ExtC

/-- The reverse deliveries to the sites when `a i` inputs are taken back at the site `i`. -/
private noncomputable def rev (m : ℕ) (ω : Env fun _ : Fin m => Bool) (a : Fin m → ℕ)
    (j : Fin m) : ℤ :=
  -(ArwHyper.lineZ m).arr ω.1 (dL ω.2 fun i => -(a i : ℤ)) j

private lemma mem_Gev_iff (m : ℕ) (ω : Env fun _ : Fin m => Bool) :
    ω ∈ (ArwHyper.lineZ m).Gev ↔ ∀ w : Fin m → ℕ, w ≠ 0 → ∃ j, rev m ω w j < w j :=
  Iff.rfl

/-- The left exits of the first site of the old interval. -/
private noncomputable def lefts (n : ℕ) (τ : Env fun _ : Fin n => Bool) (a : Fin n → ℕ) : ℤ :=
  ∑ i : Fin n, if i.1 = 0 then -count (τ.1 i) {false} (dL τ.2 (fun i => -(a i : ℤ)) i) else 0

private lemma neg_count_dL (n : ℕ) (τ : Env fun _ : Fin n => Bool) (a : Fin n → ℕ) (s : Bool)
    (i : Fin n) :
    -count (τ.1 i) {s} (dL τ.2 (fun i => -(a i : ℤ)) i)
      = (((Finset.Ioc (-(ell (τ.2 i) (a i) : ℤ)) 0).filter fun k => τ.1 i k = s).card : ℤ) := by
  rw [dL_neg n τ.2 (fun i => -(a i : ℤ)) i (a i) rfl, count_neg, neg_neg]

private lemma lefts_mono (n : ℕ) (τ : Env fun _ : Fin n => Bool) {a b : Fin n → ℕ}
    (h : a ≤ b) : lefts n τ a ≤ lefts n τ b := by
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · rw [neg_count_dL, neg_count_dL]
    refine Int.ofNat_le.2 (Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.Ioc_subset_Ioc_left ?_)))
    have := ell_mono (τ.2 i) (h i)
    omega
  · exact le_rfl

private lemma lefts_nonneg (n : ℕ) (τ : Env fun _ : Fin n => Bool) (a : Fin n → ℕ) :
    0 ≤ lefts n τ a := by
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · rw [neg_count_dL]
    exact Int.natCast_nonneg _
  · exact le_rfl

private lemma head_true (m : ℕ) (i j : Fin m) :
    (ArwHyper.lineZ m).head i true = some j ↔ i.1 + 1 = j.1 := by
  simp only [ArwHyper.lineZ, Bool.cond_true]
  split
  · rw [Option.some_inj, Fin.ext_iff]
  · have := j.2
    simp only [reduceCtorEq, false_iff]
    omega

private lemma head_false (m : ℕ) (i j : Fin m) :
    (ArwHyper.lineZ m).head i false = some j ↔ i.1 = j.1 + 1 := by
  simp only [ArwHyper.lineZ, Bool.cond_false]
  split
  · simp only [reduceCtorEq, false_iff]
    omega
  · rw [Option.some_inj, Fin.ext_iff]
    simp only []
    omega

/-- Arrivals in the network on `0, ..., n` at a site of the old interval. -/
private lemma arr_succ (n : ℕ) (e : Dirs fun _ : Fin (n + 1) => Bool) (y : Fin (n + 1) → ℤ)
    (j : Fin n) :
    (ArwHyper.lineZ (n + 1)).arr e y j.succ
      = (if j.1 = 0 then count (e 0) {true} (y 0) else 0)
        + (ArwHyper.lineZ n).arr (fun i => e i.succ) (fun i => y i.succ) j := by
  unfold Net.arr
  rw [Fin.sum_univ_succ]
  congr 1
  · have h : {a : Bool | (ArwHyper.lineZ (n + 1)).head 0 a = some j.succ}
        = if j.1 = 0 then {true} else ∅ := by
      ext a
      rw [Set.mem_ofPred_eq]
      cases a
      · rw [head_false]
        refine iff_of_false (by simp) ?_
        split_ifs <;> simp
      · rw [head_true, Fin.val_zero, Fin.val_succ]
        split_ifs with h
        · exact iff_of_true (by omega) rfl
        · exact iff_of_false (by omega) (Set.notMem_empty _)
    rw [h]
    split_ifs
    · rfl
    · simp [count]
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ext a
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    cases a
    · rw [head_false, head_false, Fin.val_succ, Fin.val_succ]
      omega
    · rw [head_true, head_true, Fin.val_succ, Fin.val_succ]
      omega

/-- Arrivals at the site `0`. -/
private lemma arr_zero' (n : ℕ) (e : Dirs fun _ : Fin (n + 1) => Bool) (y : Fin (n + 1) → ℤ) :
    (ArwHyper.lineZ (n + 1)).arr e y 0
      = ∑ i : Fin n, if i.1 = 0 then count (e i.succ) {false} (y i.succ) else 0 := by
  unfold Net.arr
  rw [Fin.sum_univ_succ]
  have h0 : {a : Bool | (ArwHyper.lineZ (n + 1)).head 0 a = some 0} = ∅ := by
    ext a
    rw [Set.mem_ofPred_eq]
    cases a
    · rw [head_false]
      exact iff_of_false (by simp) (Set.notMem_empty _)
    · rw [head_true]
      exact iff_of_false (by simp) (Set.notMem_empty _)
  have h1 : ∀ i : Fin n, {a : Bool | (ArwHyper.lineZ (n + 1)).head i.succ a = some 0}
      = if i.1 = 0 then {false} else ∅ := by
    intro i
    ext a
    rw [Set.mem_ofPred_eq]
    cases a
    · rw [head_false, Fin.val_zero, Fin.val_succ]
      split_ifs with h
      · exact iff_of_true (by omega) rfl
      · exact iff_of_false (by omega) (Set.notMem_empty _)
    · rw [head_true, Fin.val_zero]
      refine iff_of_false (by omega) ?_
      split_ifs <;> simp
  have hz : ∀ (s : ℤ → Bool) (l : ℤ), count s ∅ l = 0 := fun s l => by simp [count]
  rw [h0, hz, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1]
  split_ifs
  · rfl
  · rw [hz]

private lemma rev_zero (n : ℕ) (ω : Env fun _ : Fin (n + 1) => Bool) (w : Fin (n + 1) → ℕ) :
    rev (n + 1) ω w 0 = lefts n (tailEnv n ω) fun i => w i.succ := by
  unfold rev lefts
  rw [arr_zero', ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · rw [neg_zero]

private lemma rev_succ (n : ℕ) (ω : Env fun _ : Fin (n + 1) => Bool) (w : Fin (n + 1) → ℕ)
    (j : Fin n) :
    rev (n + 1) ω w j.succ
      = (if j.1 = 0 then (retCount n ω (w 0) : ℤ) else 0)
        + rev n (tailEnv n ω) (fun i => w i.succ) j := by
  have h : -count (ω.1 0) {true} (dL ω.2 (fun i => -(w i : ℤ)) 0) = retCount n ω (w 0) := by
    rw [neg_count_dL (n + 1) ω w true 0, retCount_eq]
    rfl
  unfold rev
  rw [arr_succ, neg_add]
  congr 1
  split_ifs
  · exact h
  · rw [neg_zero]

/-- The extended interval passes the test only if the old one does. -/
private lemma tail_mem_Gev (n : ℕ) (ω : Env fun _ : Fin (n + 1) => Bool)
    (h : ω ∈ (ArwHyper.lineZ (n + 1)).Gev) : tailEnv n ω ∈ (ArwHyper.lineZ n).Gev := by
  rw [mem_Gev_iff] at h ⊢
  intro a ha
  have hw : (Fin.cons (α := fun _ => ℕ) 0 a) ≠ 0 := fun hc => ha <| funext fun i => by
    simpa using congrFun hc i.succ
  obtain ⟨j, hj⟩ := h _ hw
  induction j using Fin.cases with
  | zero =>
    rw [rev_zero] at hj
    simp only [Fin.cons_zero, Nat.cast_zero] at hj
    exact absurd hj (not_lt.2 (lefts_nonneg _ _ _))
  | succ j =>
    rw [rev_succ] at hj
    simp only [Fin.cons_zero, Fin.cons_succ, retCount_zero, Nat.cast_zero, ite_self,
      zero_add] at hj
    exact ⟨j, hj⟩

/-- The greatest reverse solution of the old interval at the input `k`, and `F k`. -/
private def Greatest (n : ℕ) (τ : Env fun _ : Fin n => Bool) : Prop :=
  ∀ k : ℕ, ∃ s : Fin n → ℕ,
    (∀ j, (s j : ℤ) ≤ (if j.1 = 0 then (k : ℤ) else 0) + rev n τ s j) ∧
    (∀ a : Fin n → ℕ, (∀ j, (a j : ℤ) ≤ (if j.1 = 0 then (k : ℤ) else 0) + rev n τ a j) →
      a ≤ s) ∧
    F n τ k = lefts n τ s

private lemma ae_greatest (n : ℕ) : ∀ᵐ τ ∂pileEnv n, Greatest n τ := by
  filter_upwards [GreatestBackward_holds (ArwHyper.lineZ n) parityBits (stat_bits n)
    (LineAux.transient_lineZ n)] with τ h k
  set t : Fin n → ℕ := fun i => if i.1 = 0 then k else 0 with ht
  obtain ⟨hz, hg⟩ := h t
  set z := (ArwHyper.lineZ n).zL τ (fun i => -(t i : ℤ)) with hzdef
  have hsrc : (fun i => -(t i : ℤ)) = src n (-(k : ℤ)) := by
    funext i
    simp only [ht, src]
    split_ifs <;> simp
  have hcast : ∀ j : Fin n, (t j : ℤ) = if j.1 = 0 then (k : ℤ) else 0 := fun j => by
    simp only [ht]
    split_ifs <;> simp
  have hset : ∀ a : Fin n → ℕ,
      (∀ j, (a j : ℤ) ≤ t j - (ArwHyper.lineZ n).arr τ.1 (dL τ.2 fun i => -(a i : ℤ)) j) ↔
      ∀ j, (a j : ℤ) ≤ (if j.1 = 0 then (k : ℤ) else 0) + rev n τ a j := fun a => by
    refine forall_congr' fun j => ?_
    rw [← hcast, sub_eq_add_neg]
    rfl
  refine ⟨fun i => (-(z i)).toNat, (hset _).1 hg.1, fun a ha => hg.2 ((hset a).2 ha), ?_⟩
  have hzs : (fun i => -(((-(z i)).toNat : ℕ) : ℤ)) = z := by
    funext i
    have : z i ≤ 0 := hz i
    omega
  unfold F exits lefts outCount
  rw [hzs, ← hsrc, ← hzdef, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · rw [neg_zero]

/-- The extra test: no input `x > 0` at the site `0` satisfies `x ≤ F (L x)`. -/
private lemma mem_Gev_succ_iff (n : ℕ) (ω : Env fun _ : Fin (n + 1) => Bool)
    (hτ : tailEnv n ω ∈ (ArwHyper.lineZ n).Gev) (hg : Greatest n (tailEnv n ω)) :
    ω ∈ (ArwHyper.lineZ (n + 1)).Gev
      ↔ ∀ x : ℕ, 0 < x → F n (tailEnv n ω) (retCount n ω x) < x := by
  rw [mem_Gev_iff]
  constructor
  · intro h x hx
    by_contra hc
    obtain ⟨s, hs, -, hF⟩ := hg (retCount n ω x)
    have hw : (Fin.cons (α := fun _ => ℕ) x s) ≠ 0 := fun h0 => by
      have := congrFun h0 0
      simp only [Fin.cons_zero, Pi.zero_apply] at this
      omega
    obtain ⟨j, hj⟩ := h _ hw
    induction j using Fin.cases with
    | zero =>
      have e : (fun i : Fin n => Fin.cons (α := fun _ => ℕ) x s i.succ) = s :=
        funext fun i => Fin.cons_succ ..
      rw [rev_zero, e, Fin.cons_zero] at hj
      omega
    | succ j =>
      rw [rev_succ] at hj
      simp only [Fin.cons_zero, Fin.cons_succ] at hj
      exact absurd hj (not_lt.2 (hs j))
  · intro h w hw
    by_contra hc
    have hc' : ∀ j, (w j : ℤ) ≤ rev (n + 1) ω w j := fun j => not_lt.1 fun hj => hc ⟨j, hj⟩
    set a : Fin n → ℕ := fun i => w i.succ with ha
    have hsys : ∀ j, (a j : ℤ)
        ≤ (if j.1 = 0 then (retCount n ω (w 0) : ℤ) else 0) + rev n (tailEnv n ω) a j :=
      fun j => by
        have := hc' j.succ
        rwa [rev_succ] at this
    rcases Nat.eq_zero_or_pos (w 0) with h0 | h0
    · have ha0 : a = 0 := by
        by_contra hne
        obtain ⟨j, hj⟩ := (mem_Gev_iff n _).1 hτ a hne
        have := hsys j
        rw [h0, retCount_zero] at this
        simp only [Nat.cast_zero, ite_self, zero_add] at this
        omega
      refine hw (funext fun i => ?_)
      induction i using Fin.cases with
      | zero => exact h0
      | succ i => exact congrFun ha0 i
    · obtain ⟨s, -, hs, hF⟩ := hg (retCount n ω (w 0))
      have h1 := lefts_mono n (tailEnv n ω) (hs a hsys)
      have h2 := hc' 0
      rw [rev_zero, ← ha] at h2
      have h3 := h _ h0
      omega

theorem Extension_holds : ExitCounts → Extension := by
  intro hE n hn
  obtain ⟨hae, hrest⟩ := hE n hn
  have hprob := extLaw_prob n
  -- the pointwise facts
  have hmain : ∀ᵐ ω ∂extLaw n, hgt n ω 0 = 0 ∧ (∀ i, hgt n ω (i + 1) ≤ hgt n ω i + 1) ∧
      (∀ i, retCount n ω i ≤ i + 1) ∧
      (ω ∈ (ArwHyper.lineZ (n + 1)).Gev ↔ ω ∈ rise n 0) := by
    filter_upwards [ae_tail n hae, ae_tail n (ae_greatest n), ae_tail_Gev n] with ω h1 h2 h3
    have h0 : hgt n ω 0 = 0 := by
      unfold hgt
      rw [retCount_zero, h1.1]
      simp
    have hmono : Monotone fun k => F n (tailEnv n ω) k := monotone_nat_of_le_succ h1.2.1
    refine ⟨h0, fun i => ?_, retCount_le n ω, ?_⟩
    · have := hmono (retCount_mono n ω (Nat.le_succ i))
      simp only [Nat.succ_eq_add_one] at this
      unfold hgt
      push_cast
      omega
    · rw [mem_Gev_succ_iff n ω h3 h2]
      change _ ↔ ∀ j, 0 < j → hgt n ω 0 < hgt n ω j
      refine forall₂_congr fun x _ => ?_
      rw [h0]
      unfold hgt
      omega
  have hae' : (rise n 0 : Set (Env fun _ : Fin (n + 1) => Bool))
      =ᵐ[extLaw n] (ArwHyper.lineZ (n + 1)).Gev := by
    filter_upwards [hmain] with ω h
    exact propext h.2.2.2.symm
  have hsub : {ω | tailEnv n ω ∈ (ArwHyper.lineZ n).Gev} ∩ (ArwHyper.lineZ (n + 1)).Gev
      = (ArwHyper.lineZ (n + 1)).Gev :=
    Set.inter_eq_right.2 fun ω h => tail_mem_Gev n ω h
  refine ⟨hprob, measurable_hgt n fun k => (hrest k).1, hmain, ?_, ?_⟩
  · rw [measure_congr hae']
    unfold extLaw
    rw [cond_apply (measurable_tail_Gev n), hsub, law_tail_Gev, law_Gev, law_Gev]
    have h1 : ∀ m : ℕ, ((m : ℝ≥0∞) + 1) / 2 ^ m ≠ ∞ := fun m =>
      ENNReal.div_ne_top (by simp) (by simp)
    have h2 : ((n : ℝ≥0∞) + 1) / 2 ^ n ≠ 0 :=
      (ENNReal.div_pos (by simp) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).ne'
    have h3 : 0 ≤ p0 n := by unfold p0; positivity
    refine (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 h2) (h1 (n + 1))) ENNReal.ofReal_ne_top).1 ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal h3, ENNReal.toReal_div,
      ENNReal.toReal_div, ENNReal.toReal_add (by simp) (by simp),
      ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
    unfold p0
    have h4 : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [pow_succ]
    field_simp
    ring
  · have hcond : (extLaw n)[|rise n 0] = (ArwHyper.lineZ (n + 1)).lawG parityBits := by
      have h : (extLaw n)[|rise n 0] = (extLaw n)[|(ArwHyper.lineZ (n + 1)).Gev] := by
        unfold ProbabilityTheory.cond
        rw [measure_congr hae', Measure.restrict_congr_set hae']
      rw [h]
      unfold extLaw Net.lawG
      rw [cond_cond_eq_cond_inter (measurable_tail_Gev n) (measurable_Gev (n + 1)), hsub]
    have h := congrArg (Measure.map Prod.fst) (AvBasics.law_now_future (n + 1))
    rw [Measure.map_map measurable_fst
        ((AvBasics.measurable_now (n + 1)).prodMk (AvBasics.measurable_future (n + 1))),
      Measure.map_fst_prod, measure_univ, one_smul] at h
    rw [hcond]
    exact h

end ArwPaired
