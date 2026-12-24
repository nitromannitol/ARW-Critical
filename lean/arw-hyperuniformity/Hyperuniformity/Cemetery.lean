/-
The weighted chain at weights `r ≤ 1` is the weight-one chain of the network `aug r`, which has one
more site receiving the lost weight: `aug r` is admissible, and the weighted probability of ending
in a stable pattern is the probability that `aug r` ends there with the extra site empty.
-/
import Hyperuniformity.Weight
import Hyperuniformity.WlawBasic
import ArwMonotonicity.Abelian

open MeasureTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwStacks

namespace ArwLower

namespace Sys

variable (S : Sys) (r : ∀ i, S.A i → ℝ≥0∞)

private lemma letter_le (hr : ∀ i a, r i a ≤ 1) (i : S.V) (a : S.A i) :
    (S.net.p i a * r i a).toReal ≤ (S.net.p i a).toReal :=
  ENNReal.toReal_mono (PMF.apply_ne_top _ _) (mul_le_of_le_one_right' (hr i a))

/-- A sum over the letters of `i`, sorted by their heads. -/
private lemma sum_heads (i : S.V) (w : S.A i → ℝ) (u : S.V → ℝ) (v : ℝ) :
    ∑ a, w a * (S.net.head i a).elim v u
      = ∑ j, (∑ a, if S.net.head i a = some j then w a else 0) * u j
        + (∑ a, if S.net.head i a = none then w a else 0) * v := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases h : S.net.head i a with
  | none => simp
  | some k => simp [ite_mul]

private lemma sum_wP_add (i : S.V) :
    ∑ j, S.wP r i j + S.wSink r i = ∑ a, (S.net.p i a * r i a).toReal := by
  have h := S.sum_heads i (fun a => (S.net.p i a * r i a).toReal) (fun _ => 1) 1
  simp only [mul_one] at h
  unfold wP wSink
  rw [← h]
  exact Finset.sum_congr rfl fun a _ => by cases S.net.head i a <;> simp

private lemma wP_nonneg (i j : S.V) : 0 ≤ S.wP r i j :=
  Finset.sum_nonneg fun a _ => by split_ifs <;> positivity

private lemma sum_wP_add_le (hr : ∀ i a, r i a ≤ 1) (i : S.V) :
    ∑ j, S.wP r i j + S.wSink r i ≤ 1 := by
  have h1 : ∑ a, (S.net.p i a).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun a _ => PMF.apply_ne_top _ _,
      ← tsum_fintype (L := .unconditional _), (S.net.p i).tsum_coe, ENNReal.toReal_one]
  rw [S.sum_wP_add]
  exact (Finset.sum_le_sum fun a _ => S.letter_le r hr i a).trans h1.le

private lemma wP_le (hr : ∀ i a, r i a ≤ 1) (i j : S.V) : S.wP r i j ≤ S.net.P i j := by
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs
  exacts [S.letter_le r hr i a, le_rfl]

/-! ### Admissibility -/

private lemma aug_pow_none (n : ℕ) (y : Option S.V) : ((S.aug r).P ^ (n + 1)) none y = 0 := by
  rw [pow_succ', Matrix.mul_apply]
  exact Finset.sum_eq_zero fun x _ => zero_mul _

private lemma aug_pow_nonneg (hr : ∀ i a, r i a ≤ 1) (n : ℕ) (x y : Option S.V) :
    0 ≤ ((S.aug r).P ^ n) x y := by
  have h0 : ∀ x y, 0 ≤ (S.aug r).P x y := by
    rintro (_ | i) (_ | j)
    · exact le_rfl
    · exact le_rfl
    · have := S.sum_wP_add_le r hr i
      change 0 ≤ 1 - ∑ j, S.wP r i j - S.wSink r i
      linarith
    · exact S.wP_nonneg r i j
  induction n generalizing x y with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (h0 z y)

private lemma aug_pow_le (hr : ∀ i a, r i a ≤ 1) (n : ℕ) (i j : S.V) :
    ((S.aug r).P ^ n) (some i) (some j) ≤ (S.net.P ^ n) i j := by
  induction n generalizing j with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_option]
    have h0 : (S.aug r).P none (some j) = 0 := rfl
    rw [h0, mul_zero, zero_add]
    refine Finset.sum_le_sum fun k _ => ?_
    exact mul_le_mul (ih k) (S.wP_le r hr k j) (S.wP_nonneg r k j)
      ((S.aug_pow_nonneg r hr n _ _).trans (ih k))

private lemma aug_transient (hr : ∀ i a, r i a ≤ 1) :
    Tendsto (fun n : ℕ => (S.aug r).P ^ n) atTop (𝓝 0) := by
  have hP : ∀ i j, Tendsto (fun n : ℕ => (S.net.P ^ n) i j) atTop (𝓝 0) := fun i j =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 S.transient i) j
  have hQ : ∀ i j, Tendsto (fun n : ℕ => ((S.aug r).P ^ n) (some i) (some j)) atTop (𝓝 0) :=
    fun i j => squeeze_zero (fun n => S.aug_pow_nonneg r hr n _ _)
      (fun n => S.aug_pow_le r hr n i j) (hP i j)
  refine tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun y => ?_
  change Tendsto (fun n : ℕ => ((S.aug r).P ^ n) x y) atTop (𝓝 0)
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  cases x with
  | none => simp only [S.aug_pow_none, tendsto_const_nhds]
  | some i =>
    cases y with
    | some j => exact (tendsto_add_atTop_iff_nat 1).2 (hQ i j)
    | none =>
      have e : ∀ n : ℕ, ((S.aug r).P ^ (n + 1)) (some i) none
          = ∑ k, ((S.aug r).P ^ n) (some i) (some k) * (S.aug r).P (some k) none := by
        intro n
        have h0 : (S.aug r).P none none = 0 := rfl
        rw [pow_succ, Matrix.mul_apply, Fintype.sum_option, h0, mul_zero, zero_add]
      simp only [e]
      have := tendsto_finsetSum Finset.univ fun k (_ : k ∈ Finset.univ) =>
        (hQ i k).mul_const ((S.aug r).P (some k) none)
      simpa using this

private lemma aug_admissible (hr : ∀ i a, r i a ≤ 1) : Admissible (S.aug r) where
  nonneg x y := by simpa using S.aug_pow_nonneg r hr 1 x y
  row_le_one x := by
    rw [Fintype.sum_option]
    cases x with
    | none =>
      have h : ∀ y, (S.aug r).P none y = 0 := fun _ => rfl
      simp [h]
    | some i =>
      change (1 - ∑ j, S.wP r i j - S.wSink r i) + ∑ j, S.wP r i j ≤ 1
      have : 0 ≤ S.wSink r i := Finset.sum_nonneg fun a _ => by split_ifs <;> positivity
      linarith
  zero_diag x := by
    cases x with
    | none => rfl
    | some i =>
      exact le_antisymm ((S.wP_le r hr i i).trans (S.zeroDiag i).le) (S.wP_nonneg r i i)
  transient := S.aug_transient r hr
  lam_pos x := by
    cases x with
    | none => exact one_pos
    | some i => exact div_pos (S.s_pos i) (sub_pos.2 (S.s_lt i))

private lemma sleepProb_aug (i : S.V) : sleepProb (S.aug r) (some i) = S.s i := by
  have h : 1 - S.s i ≠ 0 := (sub_pos.2 (S.s_lt i)).ne'
  change S.s i / (1 - S.s i) / (1 + S.s i / (1 - S.s i)) = S.s i
  field_simp
  ring

/-! ### The two iterations -/

/-- The state of the network seen in a state of `aug`. -/
private def rest (ζ : Conf (Option S.V)) : Conf S.V := fun i => ζ (some i)

/-- Ring the site which the weighted chain chooses. -/
private noncomputable def pol (ζ : Conf (Option S.V)) (k : Option S.V) : ℝ :=
  if h : ∃ i, 0 < actives (ζ (some i)) then (if k = some h.choose then 1 else 0) else 0

private lemma stableOn_onV (ζ : Conf (Option S.V)) :
    StableOn S.onV ζ ↔ Stable (S.rest ζ) := by
  simp [StableOn, Stable, onV, rest]

private lemma exists_active_rest {ζ : Conf (Option S.V)} (h : ¬ StableOn S.onV ζ) :
    ∃ i, 0 < actives (S.rest ζ i) := by
  rw [S.stableOn_onV] at h
  obtain ⟨i, hi⟩ := not_forall.1 h
  exact ⟨i, Nat.pos_of_ne_zero hi⟩

private lemma pol_legal : LegalPolicy S.onV S.pol where
  nonneg ζ k := by
    unfold pol
    split_ifs <;> norm_num
  sum_one ζ h := by
    have h' : ∃ i, 0 < actives (ζ (some i)) := S.exists_active_rest h
    simp only [pol, dite_eq_left h']
    simp
  legal ζ k h := by
    unfold pol at h
    split_ifs at h with h1 h2
    · subst h2
      exact ⟨by simp [onV], h1.choose_spec⟩
    all_goals exact absurd rfl h

private noncomputable def test (y : S.V → Bool) (ζ : Conf S.V) : ℝ≥0∞ :=
  if Stable ζ ∧ pattern ζ = y then 1 else 0

private lemma it_le_one (hr : ∀ i a, r i a ≤ 1) (y : S.V → Bool) (n : ℕ) (η : Conf S.V) :
    (S.wstep r)^[n] (S.test y) η ≤ 1 :=
  (le_iSup (fun m => (S.wstep r)^[m] (S.test y) η) n).trans (pieceL1_holds S r hr η y).1

/-- One jump of `aug` from an active site of the network, for a test which vanishes when the held
site has a particle. -/
private lemma topple_aug (hr : ∀ i a, r i a ≤ 1) (i : S.V) (F : Conf (Option S.V) → ℝ)
    (G : Conf S.V → ℝ≥0∞) (hG : ∀ η, G η ≠ ⊤) (ζ : Conf (Option S.V))
    (hF : ∀ ξ, ξ none = ζ none → F ξ = if ζ none = some 0 then (G (S.rest ξ)).toReal else 0)
    (hF' : ∀ ξ, ξ none ≠ some 0 → F ξ = 0) (h0 : ζ none = some 0) :
    topple (S.aug r) (some i) F ζ
      = (ENNReal.ofReal (S.s i) * G (attempt (S.rest ζ) i)
        + ENNReal.ofReal (1 - S.s i) * S.jumpSum r G (S.rest ζ) i).toReal := by
  have hatt : attempt ζ (some i) none = ζ none := by simp [attempt]
  have hlv : leave ζ (some i) none = ζ none := by simp [leave]
  have hjp : ∀ j : S.V, jump ζ (some i) (some j) none = ζ none := fun j => by simp [jump, leave]
  have hsink : F (jump ζ (some i) none) = 0 := by
    refine hF' _ ?_
    simp only [jump, Function.update_self]
    exact arrive_ne_empty _
  have ratt : S.rest (attempt ζ (some i)) = attempt (S.rest ζ) i := by
    funext k
    simp [rest, attempt, Function.update_apply]
  have rlv : S.rest (leave ζ (some i)) = leave (S.rest ζ) i := by
    funext k
    simp [rest, leave, Function.update_apply]
  have rjp : ∀ j, S.rest (jump ζ (some i) (some j)) = jump (S.rest ζ) i j := by
    intro j
    funext k
    simp [rest, jump, leave, Function.update_apply]
  have hrow : 1 - ∑ x, (S.aug r).P (some i) x = S.wSink r i := by
    rw [Fintype.sum_option]
    change 1 - ((1 - ∑ j, S.wP r i j - S.wSink r i) + ∑ j, S.wP r i j) = S.wSink r i
    ring
  have hJ : (S.jumpSum r G (S.rest ζ) i).toReal
      = ∑ j, S.wP r i j * (G (jump (S.rest ζ) i j)).toReal
        + S.wSink r i * (G (leave (S.rest ζ) i)).toReal := by
    have h := S.sum_heads i (fun a => (S.net.p i a * r i a).toReal)
      (fun j => (G (jump (S.rest ζ) i j)).toReal) ((G (leave (S.rest ζ) i)).toReal)
    unfold jumpSum wP wSink
    rw [← h, ENNReal.toReal_sum fun a _ => ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ne_top_of_le_ne_top ENNReal.one_ne_top (hr i a)))
      (hG _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.toReal_mul]
    cases S.net.head i a <;> rfl
  have hJt : S.jumpSum r G (S.rest ζ) i ≠ ⊤ := by
    unfold jumpSum
    exact ENNReal.sum_ne_top.2 fun a _ => ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ne_top_of_le_ne_top ENNReal.one_ne_top (hr i a)))
      (hG _)
  unfold topple
  rw [S.sleepProb_aug, hrow, Fintype.sum_option, hsink, mul_zero, zero_add,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hG _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJt),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (S.s_pos i).le,
    ENNReal.toReal_ofReal (sub_nonneg.2 (S.s_lt i).le), hJ,
    hF _ hatt, hF _ hlv, ite_eq_left h0, ite_eq_left h0, ratt, rlv]
  refine congrArg _ (congrArg _ (congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)))
  rw [hF _ (hjp j), ite_eq_left h0, rjp]
  rfl

private lemma pstep_iterate_aug (hr : ∀ i a, r i a ≤ 1) (y : S.V → Bool) (n : ℕ) :
    ∀ ζ, (pstep (S.aug r) S.onV S.pol)^[n] (onStable S.onV (S.ind y)) ζ
      = if ζ none = some 0 then ((S.wstep r)^[n] (S.test y) (S.rest ζ)).toReal else 0 := by
  have hbase : ∀ ζ, StableOn S.onV ζ →
      onStable S.onV (S.ind y) ζ = if ζ none = some 0 then (S.test y (S.rest ζ)).toReal else 0 := by
    intro ζ h
    have h' := (S.stableOn_onV ζ).1 h
    have hp : pattern (fun i => ζ (some i)) = pattern (S.rest ζ) := rfl
    simp only [onStable, ind, test, ite_eq_left h, h', true_and, hp]
    split_ifs <;> simp_all
  induction n with
  | zero =>
    intro ζ
    by_cases h : StableOn S.onV ζ
    · exact hbase ζ h
    have h' : ¬ Stable (S.rest ζ) := fun c => h ((S.stableOn_onV ζ).2 c)
    simp [onStable, test, h, h']
  | succ n ih =>
    intro ζ
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set F := (pstep (S.aug r) S.onV S.pol)^[n] (onStable S.onV (S.ind y)) with hFdef
    set G := (S.wstep r)^[n] (S.test y) with hGdef
    by_cases h : StableOn S.onV ζ
    · have h' := (S.stableOn_onV ζ).1 h
      rw [pstep, ite_eq_left h, S.wstep_of_stable r G _ h', ih]
    have hex : ∃ i, 0 < actives (S.rest ζ i) := S.exists_active_rest h
    have hex' : ∃ i, 0 < actives (ζ (some i)) := hex
    have hsum : pstep (S.aug r) S.onV S.pol F ζ = topple (S.aug r) (some hex.choose) F ζ := by
      rw [pstep, ite_eq_right h]
      simp only [pol, dite_eq_left hex']
      simp [ite_mul, rest]
    rw [hsum, S.wstep_of_active r G _ hex]
    by_cases h0 : ζ none = some 0
    · rw [ite_eq_left h0]
      refine S.topple_aug r hr _ F G (fun η => ?_) ζ (fun ξ hξ => ?_) (fun ξ hξ => ?_) h0
      · exact ne_top_of_le_ne_top ENNReal.one_ne_top (S.it_le_one r hr y n η)
      · rw [ih, hξ]
      · rw [ih, ite_eq_right hξ]
    rw [ite_eq_right h0]
    -- a particle at the held site stays there
    have hstays : ∀ ξ : Conf (Option S.V), ξ none ≠ some 0 → F ξ = 0 := fun ξ hξ => by
      rw [ih, ite_eq_right hξ]
    have h1 : F (attempt ζ (some hex.choose)) = 0 := hstays _ (by simpa [attempt] using h0)
    have h2 : F (leave ζ (some hex.choose)) = 0 := hstays _ (by simpa [leave] using h0)
    have h3 : ∀ x, F (jump ζ (some hex.choose) x) = 0 := fun x => by
      refine hstays _ ?_
      cases x with
      | none =>
        simp only [jump, leave, Function.update_self]
        exact arrive_ne_empty _
      | some j => simpa [jump, leave] using h0
    simp [topple, h1, h2, h3]

private lemma wlaw_eq_stab (hr : ∀ i a, r i a ≤ 1) (η : Conf S.V) (y : S.V → Bool) :
    S.wlaw r η y = ENNReal.ofReal (stab (S.aug r) S.onV (S.ind y) (S.liftC η)) := by
  have hstart : S.test y ≤ S.wstep r (S.test y) := by
    intro ζ
    by_cases h : Stable ζ
    · rw [S.wstep_of_stable r _ ζ h]
    have : S.test y ζ = 0 := ite_eq_right fun hc => h hc.1
    rw [this]
    exact zero_le
  have hlim : Tendsto (fun n => (S.wstep r)^[n] (S.test y) η) atTop (𝓝 (S.wlaw r η y)) :=
    tendsto_atTop_iSup fun a b hab =>
      Monotone.monotone_iterate_of_le_map (S.wstep_mono r) hstart hab η
  have htop : S.wlaw r η y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pieceL1_holds S r hr η y).1
  have h1 := (ENNReal.tendsto_toReal htop).comp hlim
  have h2 := anyOrder (Option S.V) (S.aug r) (S.aug_admissible r hr) S.onV S.pol S.pol_legal
    (S.ind y) (S.liftC η)
  have e : (fun n => (pstep (S.aug r) S.onV S.pol)^[n] (onStable S.onV (S.ind y)) (S.liftC η))
      = ENNReal.toReal ∘ fun n => (S.wstep r)^[n] (S.test y) η := by
    funext n
    rw [S.pstep_iterate_aug r hr, ite_eq_left (show S.liftC η none = some 0 from rfl)]
    rfl
  rw [e] at h2
  rw [tendsto_nhds_unique h2 h1, ENNReal.ofReal_toReal htop]

end Sys

open Sys

theorem PieceCemetery_holds : PieceCemetery :=
  ⟨fun S r hr => S.aug_admissible r hr, fun S r hr η y => S.wlaw_eq_stab r hr η y⟩

end ArwLower
