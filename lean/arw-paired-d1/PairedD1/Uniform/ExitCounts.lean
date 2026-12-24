/-
The reverse exit counts `F(k)` of the interval `1, ..., n`: `F(0) = 0`, `F` is nondecreasing with
additive increments under the addition operators, it has the law of the forward exit count, and
its mean is `n k / (n + 1)`.
-/
import PairedD1.Avalanche.AvalancheBasics
import PairedD1.Uniform.Statements
import ArwStacks.RestAll
import PairedD1.Chain.LineGreen
import PairedD1.Chain.LineTransient

open MeasureTheory ProbabilityTheory ArwStacks ArwPoint
open scoped Classical ENNReal

namespace ArwPaired

private lemma count_mono' {α : Type} (s : ℤ → α) (S : Set α) {a b : ℤ} (h : a ≤ b) :
    count s S a ≤ count s S b := by
  have hc := CountCocycle_holds s S a (b - a)
  rw [add_sub_cancel] at hc
  rw [hc]
  refine le_add_of_nonneg_right ?_
  unfold count
  rw [Finset.Ioc_eq_empty (a := b - a) (b := 0) (by omega), Finset.sum_empty, sub_zero]
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num

private lemma dL_apply' {V : Type} (b : Bits V) (z : V → ℤ) (i : V) :
    dL b z i = (z i - if b i (z i) then 1 else 0) - (0 - if b i 0 then 1 else 0) := rfl

private lemma dL_mono' {V : Type} (b : Bits V) {z z' : V → ℤ} (h : z ≤ z') (i : V) :
    dL b z i ≤ dL b z' i := by
  rw [dL_apply', dL_apply']
  refine sub_le_sub_right ?_ _
  rcases (h i).lt_or_eq with hl | he
  · have h1 : (if b i (z' i) then (1 : ℤ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have h2 : (0 : ℤ) ≤ if b i (z i) then 1 else 0 := by split_ifs <;> norm_num
    have h3 : z i + 1 ≤ z' i := hl
    linarith
  · rw [he]

private lemma out_add {n : ℕ} (ω : Env fun _ : Fin n => Bool) (z z' : Fin n → ℤ) (i : Fin n)
    (a : Bool) : outCount ω (z + z') i a = outCount ω z i a + outCount (T ω z) z' i a := by
  have hd : dL ω.2 (z + z') i = dL ω.2 z i + dL (T ω z).2 z' i := by
    have h1 : (T ω z).2 i (z' i) = ω.2 i (z i + z' i) := rfl
    have h2 : (T ω z).2 i 0 = ω.2 i (z i) := by
      change ω.2 i (z i + 0) = ω.2 i (z i)
      rw [add_zero]
    rw [dL_apply', dL_apply', dL_apply', h1, h2, Pi.add_apply]
    ring
  unfold outCount
  rw [hd, CountCocycle_holds]
  rfl

private lemma exits_eq {n : ℕ} (hn : 1 ≤ n) (ω : Env fun _ : Fin n => Bool) (k : ℤ) :
    exits n ω k = outCount ω ((ArwHyper.lineZ n).zL ω (src n k)) ⟨0, hn⟩ false := by
  unfold exits
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro b _ hb
    rw [ite_eq_right]
    exact fun h => hb (Fin.ext h)
  · simp

private lemma meas_zL (n : ℕ) (t : Fin n → ℤ) :
    Measurable fun ω : Env fun _ : Fin n => Bool => (ArwHyper.lineZ n).zL ω t :=
  (AllMeasurable_holds (ArwHyper.lineZ n)).2.2.2.1 t

private lemma meas_count_at {V : Type} [Fintype V] [DecidableEq V] {A : V → Type}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (z : Env A → V → ℤ) (hz : Measurable z) (i : V) (a : A i) :
    Measurable fun ω => outCount ω (z ω) i a := by
  have hc : ∀ l : ℤ, Measurable fun ω : Env A => count (ω.1 i) {a} l := fun l =>
    AllMeas.measurable_count (fun ω : Env A => ω.1 i)
      (fun k => (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst))
      {a} (measurableSet_singleton a) l
  have h : Measurable fun p : ℤ × Env A => count (p.2.1 i) {a} p.1 :=
    measurable_from_prod_countable_right hc
  have hy : ∀ y : V → ℤ, Measurable fun ω : Env A => dL ω.2 y i := fun y =>
    (measurable_pi_apply i).comp (AllMeas.measurable_dL y)
  have hp : Measurable fun p : (V → ℤ) × Env A => dL p.2.2 p.1 i :=
    measurable_from_prod_countable_right hy
  have hd : Measurable fun ω : Env A => dL ω.2 (z ω) i := (hp.comp (hz.prodMk measurable_id) :)
  change Measurable fun ω : Env A => count (ω.1 i) {a} (dL ω.2 (z ω) i)
  exact (h.comp (hd.prodMk measurable_id) :)

private lemma meas_out (n : ℕ) (t : Fin n → ℤ) (i : Fin n) (a : Bool) :
    Measurable fun ω : Env fun _ : Fin n => Bool =>
      outCount ω ((ArwHyper.lineZ n).zL ω t) i a :=
  meas_count_at (fun ω => (ArwHyper.lineZ n).zL ω t) (meas_zL n t) i a

private lemma meas_bit (n : ℕ) (t : Fin n → ℤ) :
    Measurable fun ω : Env fun _ : Fin n => Bool =>
      (fun i => ω.2 i ((ArwHyper.lineZ n).zL ω t i) : Fin n → Bool) := by
  refine Measurable.of_eval fun i => ?_
  have h : Measurable fun p : (Env fun _ : Fin n => Bool) × ℤ => p.1.2 i p.2 :=
    measurable_from_prod_countable_left fun l =>
      (measurable_pi_apply l).comp ((measurable_pi_apply i).comp measurable_snd)
  have hz : Measurable fun ω : Env fun _ : Fin n => Bool => (ArwHyper.lineZ n).zL ω t i :=
    ((measurable_pi_apply i).comp (meas_zL n t) :)
  exact (h.comp (measurable_id.prodMk hz) :)

/-- The count at the input `k` and minus the count at the input `-k` have the same law. -/
private lemma map_exits (n : ℕ) (i : Fin n) (s : Fin n → ℤ) :
    Measure.map (fun ω => -(outCount ω ((ArwHyper.lineZ n).zL ω (-s)) i false)) (pileEnv n)
      = Measure.map (fun ω => outCount ω ((ArwHyper.lineZ n).zL ω s) i false) (pileEnv n) := by
  set net := ArwHyper.lineZ n with hnet
  have h := ForwardBackward_of net parityBits (ZeroAtZero_holds net)
    (AdditionCocycle_holds net _) (AdditionsPreserve_holds net _) (AvBasics.stat_bits n)
    (LineAux.transient_lineZ n) s
  have h1 : Measurable fun ω : Env fun _ : Fin n => Bool =>
      ((fun i => ω.2 i (net.zL ω s i) : Fin n → Bool), outCount ω (net.zL ω s)) :=
    (meas_bit n s).prodMk
      (Measurable.of_eval fun i => Measurable.of_eval fun a => meas_out n s i a)
  have h2 : Measurable fun ω : Env fun _ : Fin n => Bool =>
      ((fun i => ω.2 i 0 : Fin n → Bool), -(outCount ω (net.zL ω (-s)))) :=
    (Measurable.of_eval fun i => (measurable_pi_apply _).comp
      ((measurable_pi_apply _).comp measurable_snd)).prodMk
      (Measurable.of_eval fun i => Measurable.of_eval fun a => meas_out n (-s) i a).neg
  have hg : Measurable fun p : (Fin n → Bool) × (Fin n → Bool → ℤ) => p.2 i false :=
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
  have h3 := congrArg (Measure.map fun p : (Fin n → Bool) × (Fin n → Bool → ℤ) => p.2 i false) h
  rw [Measure.map_map hg h1, Measure.map_map hg h2] at h3
  exact h3.symm

theorem ExitCounts_holds : ExitCounts := by
  intro n hn
  set net := ArwHyper.lineZ n with hnet
  have hν := AvBasics.stat_bits n
  have htr : net.Transient := LineAux.transient_lineZ n
  set i0 : Fin n := ⟨0, hn⟩ with hi0
  have hF : ∀ (ω : Env fun _ : Fin n => Bool) (k : ℕ),
      F n ω k = -(outCount ω (net.zL ω (src n (-(k : ℤ)))) i0 false) := fun ω k => by
    rw [F, exits_eq hn]
  constructor
  · have hG : ∀ᵐ ω ∂pileEnv n, ω ∈ net.Gev := ae_cond_mem (AllMeas.measurableSet_Gev net)
    have hL := (cond_absolutelyContinuous (μ := net.law parityBits) (s := net.Gev)).ae_le
      (LeastExists_holds net parityBits hν htr)
    have hc := AdditionCocycle_holds net parityBits hν htr
    filter_upwards [hG, hL, hc] with ω hω hL hc
    have hz : ∀ t, IsLeast {z | t ≤ net.H ω z} (net.zL ω t) := fun t => by
      unfold Net.zL least
      rw [dite_eq_left (hL t).2.2]
      exact (hL t).2.2.choose_spec
    refine ⟨?_, fun k => ?_, fun i j => ?_⟩
    · have h0 : src n (-((0 : ℕ) : ℤ)) = 0 := funext fun m => by simp [src]
      have h1 : net.zL ω 0 = 0 := (hz 0).unique (ZeroAtZero_holds net ω hω)
      rw [hF, h0, h1]
      simp [outCount, dL, count]
    · rw [hF, hF]
      refine neg_le_neg (count_mono' _ _ (dL_mono' _ ?_ _))
      refine (LeastMonotone_holds net ω _ _ _ _ fun m => ?_).2.2 (hz _) (hz _)
      simp only [src]
      split_ifs <;> omega
    · have hs : src n (-((i + j : ℕ) : ℤ)) = src n (-(i : ℤ)) + src n (-(j : ℤ)) :=
        funext fun m => by
          simp only [src, Pi.add_apply]
          split_ifs <;> omega
      rw [hF, hF, hF, hs, (hc _ _).2, out_add, neg_add]
      rfl
  · intro k
    have hs : src n (-(k : ℤ)) = -(src n k) := funext fun m => by
      simp only [src, Pi.neg_apply]
      split_ifs <;> simp
    have hX : ∀ ω : Env fun _ : Fin n => Bool,
        exits n ω k = outCount ω (net.zL ω (src n k)) i0 false := fun ω => exits_eq hn ω k
    obtain ⟨hint, hmean⟩ := (PartBRest_holds.{0, 0}.1 (Fin n) (fun _ => Bool)).2.2 net
      parityBits hν htr (src n (-(k : ℤ))) i0 false
    have hcast : (fun ω => (F n ω k : ℝ))
        = fun ω => -(outCount ω (net.zL ω (src n (-(k : ℤ)))) i0 false : ℝ) :=
      funext fun ω => by rw [hF, Int.cast_neg]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [hF]
      exact (meas_out n _ _ _).neg
    · simp only [hX]
      exact meas_out n _ _ _
    · simp only [hF, hX, hs]
      exact map_exits n i0 (src n k)
    · rw [hcast]
      exact hint.neg
    · rw [hcast, integral_neg]
      change -(∫ ω, (outCount ω (net.zL ω (src n (-(k : ℤ)))) i0 false : ℝ) ∂net.lawG parityBits)
        = _
      have hsum : ∑ j, net.green j i0 * (src n (-(k : ℤ)) j : ℝ)
          = net.green i0 i0 * (-(k : ℝ)) := by
        rw [Finset.sum_eq_single i0]
        · simp [src, hi0]
        · intro b _ hb
          have : b.1 ≠ 0 := fun h => hb (Fin.ext h)
          simp [src, this]
        · simp
      have hp : (net.p i0 false).toReal = 1 / 2 := LineAux.coin_half false
      rw [hmean, hsum, hp, hnet, (LineGreen_holds n).1 i0 i0]
      simp only [hi0, min_self, max_self, Nat.cast_zero, zero_add, sub_zero]
      ring

end ArwPaired
