/-
Lemma 13, the queue of boxes: the root box succeeds and `K_{n+1}` boxes are processed with almost
the probability of the root box.
-/
import LongRange.BoxesCommon

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short
namespace BoxesPiece

open Boxes MarkLaws
open BoxTools (fib_cat_vv)

variable {d : ℕ}

/-- The factor `e^(-1)` for each waiting box. -/
noncomputable def w : ℝ := Real.exp (-1)

/-- The factor of one use of a jump. -/
noncomputable def cq (lam : ℝ) : ℝ := 1 - qOf lam * (1 - w)

/-- The factor of one trial of a box. -/
noncomputable def ba (lam : ℝ) : ℝ := 1 - aOf lam * (1 - w)

theorem w_pos : 0 < w := Real.exp_pos _

theorem w_le : w ≤ 1 / 2 := by
  have h := Real.exp_neg_one_lt_d9
  unfold w
  linarith

theorem a_bounds {lam : ℝ} (hlam : 0 < lam) : 0 < aOf lam ∧ aOf lam ≤ 1 := by
  have h1 : 0 < uOf lam := by
    unfold uOf sOf
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  have h2 : uOf lam ≤ 1 := by
    unfold uOf sOf
    have : 0 ≤ lam / (1 + lam) := by positivity
    linarith
  have hg : 0 < gOf lam / 2 := by unfold gOf; linarith
  have h3 : Real.exp (-(gOf lam / 2)) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have h4 := Real.exp_pos (-(gOf lam / 2))
  unfold aOf
  constructor
  · have := mul_pos h1 (sub_pos.2 h3)
    linarith
  · have := mul_le_mul h2 (show 1 - Real.exp (-(gOf lam / 2)) ≤ 1 by linarith)
      (by linarith) zero_le_one
    linarith

/-- The potential. -/
noncomputable def phi (lam : ℝ) (sc : Scale) (n : ℕ) (e : Site d) (s : St d) : ℝ≥0∞ :=
  if s.phase = 0 then ENNReal.ofReal (piN d lam sc n e * cq lam ^ rootUse d sc n)
  else if s.phase = 1 then
    if kn sc (n + 1) ≤ s.proc.length then 0
    else ENNReal.ofReal (w ^ s.queue.length * cq lam ^ s.cur.length
      * if s.pend.isSome then ba lam else 1)
  else 0

theorem phi_run (lam : ℝ) (sc : Scale) (n : ℕ) (e : Site d) (s : St d) (h : s.phase = 1) :
    phi lam sc n e s = if kn sc (n + 1) ≤ s.proc.length then 0
      else ENNReal.ofReal (w ^ s.queue.length * cq lam ^ s.cur.length
        * if s.pend.isSome then ba lam else 1) := by
  simp [phi, h]

section
variable {lam : ℝ} (hlam : 0 < lam)
include hlam

theorem cq_nonneg : 0 ≤ cq lam := by
  have ha := a_bounds hlam
  have hw := w_pos
  have hw' := w_le
  unfold cq qOf
  nlinarith

theorem cq_le : cq lam ≤ 1 := by
  have ha := a_bounds hlam
  have hw' := w_le
  unfold cq qOf
  nlinarith

theorem ba_nonneg : 0 ≤ ba lam := by
  have ha := a_bounds hlam
  have hw := w_pos
  unfold ba
  nlinarith

/-- `k` uses pay for one waiting box. -/
theorem cq_pow_k : cq lam ^ kOf lam ≤ w := by
  have ha := a_bounds hlam
  have hw' := w_le
  have hq : 0 < qOf lam := by unfold qOf; linarith [ha.1]
  have h1 : cq lam ≤ Real.exp (-(qOf lam * (1 - w))) := by
    have := Real.add_one_le_exp (-(qOf lam * (1 - w)))
    unfold cq
    linarith
  refine (pow_le_pow_left₀ (cq_nonneg hlam) h1 _).trans ?_
  unfold w
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hk : 2 / qOf lam ≤ (kOf lam : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ hq] at hk
  change (kOf lam : ℝ) * -(qOf lam * (1 - w)) ≤ -1
  nlinarith

/-- Taking the next box does not increase the potential. -/
theorem phi_norm (sc : Scale) (hsck : sc.k = kOf lam) (n : ℕ) (e : Site d) (s : St d)
    (h1 : s.phase = 1) (hp : s.pend = none) (hlen : ∀ L ∈ s.queue, sc.k ≤ L.length) :
    phi lam sc n e (norm sc n s) ≤ phi lam sc n e s := by
  rcases norm_cases sc n s with ⟨L, rest, hc, hq, hlt, hn⟩ | ⟨hn, _⟩
  swap
  · rw [hn]
  have h1' : (norm sc n s).phase = 1 := by simpa using h1
  rw [phi_run lam sc n e _ h1', phi_run lam sc n e s h1, hn]
  have htake : (L.take sc.k).length = sc.k := by
    rw [List.length_take]
    exact min_eq_left (hlen L (by simp [hq]))
  simp only [List.length_append, htake, hp, Option.isSome_none,
    Bool.false_eq_true, ite_false, mul_one, hc, hq, List.length_cons, List.length_nil, pow_zero]
  split
  · exact zero_le
  rw [ite_eq_right (by omega)]
  apply ENNReal.ofReal_le_ofReal
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left (hsck ▸ cq_pow_k hlam) (pow_nonneg w_pos.le _)

end

theorem BoxesPiece_aux (hEnv : EnvPiece) (hSp : SplitPiece) (hTm : TrialMeasurablePiece)
    (hPot : PotentialPiece) (hGr : GrowthPiece) (lam c₀ C₀ α : ℝ) (h : Setting d lam c₀ C₀ α)
    (hL : ∀ n, 1 ≤ n → LocalClaim d (scaleOf d lam c₀ α) n) (n : ℕ) (hn : 1 ≤ n)
    (hpi : ∀ e' : Site d, Central d (scaleOf d lam c₀ α) n e' →
      aOf lam ≤ piN d lam (scaleOf d lam c₀ α) n e')
    (e : Site d) (he : Central d (scaleOf d lam c₀ α) n e) :
    piN d lam (scaleOf d lam c₀ α) n e
        * (1 - 2 * Real.exp (-(qOf lam * rootUse d (scaleOf d lam c₀ α) n / 8)))
      ≤ (marksLaw d lam (scaleOf d lam c₀ α)).real (FullUp (scaleOf d lam c₀ α) n e) := by
  set sc := scaleOf d lam c₀ α with hsc
  have hsck : sc.k = kOf lam := rfl
  have hlam : 0 < lam := h.2.1
  have ha := a_bounds hlam
  have hw := w_pos
  have hw' := w_le
  have hq : 0 < qOf lam := by unfold qOf; linarith [ha.1]
  have hlaw : Probs d lam sc := probs_of_split hSp h
  have hmarks := hlaw.marks
  have hgood : ∀ᵐ x ∂marksLaw d lam sc, Good d sc x := (hEnv hSp d lam c₀ C₀ α h 0).2.2.2
  have hk1 : 1 ≤ sc.k := by
    rw [hsck]
    exact Nat.one_le_ceil_iff.2 (div_pos two_pos hq)
  have hF : Facts d sc n := by
    refine ⟨hk1, ((hGr hSp d lam c₀ C₀ α h).2 n hn).2.1, ?_⟩
    have hK : 2 ≤ bigK d lam c₀ α := by
      apply Nat.le_floor
      exact_mod_cast le_trans (le_max_left _ _) h.2.2.2.2.2.1
    show 1 ≤ 2 ^ (n + 1 - 1) * bigK d lam c₀ α
    exact Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by positivity) (by omega))
  have hJK : rootUse d sc n ≤ kn sc (n + 1) := min_le_right _ _
  set ν := Measure.infinitePi fun _ : Coord d => marksLaw d lam sc with hν
  have hmix : MeasurePreserving (mix (d := d) sc n) ν (marksLaw d lam sc) :=
    mix_preserving sc n hlaw
  set T := bound d sc n + 1 with hT
  -- the potential does not increase
  have hpot : ∫⁻ ω, phi lam sc n e (runT sc n e ω T) ∂ν ≤ phi lam sc n e start := by
    refine hPot (Coord d) (St d) (fun _ => Marks d) (fun _ => marksLaw d lam sc) (nextOf sc n e)
      (step sc n e) St.seen (phi lam sc n e) ?_ start T
    intro s i hi
    obtain ⟨hs, hx⟩ := nextOf_some sc n e s i hi
    have hstep := fun x => inv_step sc n e hF s i x hs hx
    obtain ⟨x0⟩ : Nonempty (Marks d) := nonempty_of_isProbabilityMeasure (marksLaw d lam sc)
    refine ⟨(hstep x0).2.1, fun x => (hstep x).2.2.ge, fib_step sc n e hTm s i hx, ?_⟩
    rcases nxt_cases sc n e s i hx with ⟨h0, rfl⟩ | ⟨h1, p, hp, rfl⟩ | ⟨h1, hp, j, rest, hc, rfl⟩
    · -- the root box
      obtain rfl := hs.1 h0
      set A : Set (Marks d) := {x | (accept sc n (boxAt d sc n e) e x).isSome} with hA
      have hAm : MeasurableSet A := by
        have := (fib_accept sc n hTm (boxAt d sc n e) e).comp Option.isSome true
        exact this
      have hAle : (marksLaw d lam sc).real A ≤ piN d lam sc n e := by
        refine measureReal_mono (fun x hx' => ?_) (measure_ne_top _ _)
        change (accept sc n (boxAt d sc n e) e x).isSome at hx'
        show (trial d sc x n e).isSome
        unfold accept at hx'
        cases htr : trial d sc x n e with
        | none => simp [htr] at hx'
        | some L => rfl
      have hcJ : 0 ≤ cq lam ^ rootUse d sc n := pow_nonneg (cq_nonneg hlam) _
      have hbound : ∫⁻ x, phi lam sc n e (step sc n e start (.inl (boxAt d sc n e)) x)
          ∂marksLaw d lam sc
          ≤ ∫⁻ x, A.indicator (fun _ => ENNReal.ofReal (cq lam ^ rootUse d sc n)) x
              ∂marksLaw d lam sc := by
        refine lintegral_mono fun x => ?_
        show phi lam sc n e (step sc n e start _ x) ≤ A.indicator _ x
        rw [step_start sc n e _ h0]
        unfold rootStep
        cases hac : accept sc n (boxAt d sc n e) e x with
        | none => simp [phi]
        | some L =>
          have hxA : x ∈ A := by simp [hA, hac]
          rw [Set.indicator_of_mem hxA]
          have hlen := (accept_spec sc n hac).1
          refine (phi_norm hlam sc hsck n e _ rfl rfl (by simp)).trans ?_
          rw [phi_run _ _ _ _ _ rfl]
          split
          · exact zero_le
          apply ENNReal.ofReal_le_ofReal
          have htl : (L.take (rootUse d sc n)).length = rootUse d sc n := by
            rw [List.length_take, hlen]
            exact min_eq_left ((min_le_left _ _).trans (Nat.div_le_self _ _))
          simp [htl]
      refine hbound.trans ?_
      rw [lintegral_indicator_const hAm]
      have : phi lam sc n e start
          = ENNReal.ofReal (piN d lam sc n e * cq lam ^ rootUse d sc n) := by
        simp [phi, start]
      rw [this, mul_comm (piN d lam sc n e), ENNReal.ofReal_mul hcJ]
      gcongr
      rw [← ofReal_measureReal (measure_ne_top _ A)]
      exact ENNReal.ofReal_le_ofReal hAle
    · -- a box is tried
      obtain ⟨a, _⟩ := hs.2.2 h1
      obtain ⟨_, _, hb, hcen⟩ := a.pend p hp
      set A : Set (Marks d) := {x | (accept sc n p.1 p.2 x).isSome} with hA
      have hAm : MeasurableSet A := (fib_accept sc n hTm p.1 p.2).comp Option.isSome true
      have hAge : aOf lam ≤ (marksLaw d lam sc).real A :=
        (hpi p.2 hcen).trans (accept_prob sc n hlaw (hL n hn) hgood p.1 p.2 hb hcen)
      have hlen : ∀ (x : Marks d), ∀ L ∈ s.queue ++ (accept sc n p.1 p.2 x).toList,
          sc.k ≤ L.length := by
        intro x L hLm
        have hm : L.length = mOut d sc n := by
          rcases List.mem_append.1 hLm with h' | h'
          · exact a.len L (List.mem_append_right _ h')
          · rw [Option.mem_toList] at h'
            exact (accept_spec sc n h').1
        have := hF.km
        omega
      have hstepx : ∀ x, phi lam sc n e (step sc n e s (.inl p.1) x)
          ≤ phi lam sc n e { s with queue := s.queue ++ (accept sc n p.1 p.2 x).toList,
                                     pend := none, seen := insert (.inl p.1) s.seen } := by
        intro x
        rw [step_box sc n e s h1 p hp]
        exact phi_norm hlam sc hsck n e _ h1 rfl (hlen x)
      have hval : phi lam sc n e s = if kn sc (n + 1) ≤ s.proc.length then 0
          else ENNReal.ofReal (w ^ s.queue.length * cq lam ^ s.cur.length * ba lam) := by
        rw [phi_run _ _ _ _ _ h1, hp]
        rfl
      rw [hval]
      split
      · rename_i hfull
        refine le_of_eq (lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x => ?_))
        refine le_antisymm ((hstepx x).trans_eq ?_) zero_le
        rw [phi_run _ _ _ _ _ (by exact h1), ite_eq_left hfull]
        rfl
      rename_i hfull
      set β := w ^ s.queue.length * cq lam ^ s.cur.length with hβ
      have hβ0 : 0 ≤ β := mul_nonneg (pow_nonneg hw.le _) (pow_nonneg (cq_nonneg hlam) _)
      have h2 := two_point (marksLaw d lam sc) hAm
        (fun x => phi lam sc n e (step sc n e s (.inl p.1) x)) (a := β * w) (b := β)
        (p := aOf lam) (mul_nonneg hβ0 hw.le)
        (mul_le_of_le_one_right hβ0 (by linarith)) hAge
        (fun x hx' => by
          obtain ⟨L, hac⟩ := Option.isSome_iff_exists.1 hx'
          refine (hstepx x).trans_eq ?_
          rw [phi_run _ _ _ _ _ (by exact h1)]
          rw [ite_eq_right hfull]
          congr 1
          simp [hac, hβ, pow_succ]
          ring)
        (fun x hx' => by
          have hac : accept sc n p.1 p.2 x = none := by
            simpa [hA] using hx'
          refine (hstepx x).trans_eq ?_
          rw [phi_run _ _ _ _ _ (by exact h1)]
          rw [ite_eq_right hfull]
          congr 1
          simp [hac, hβ])
      refine h2.trans_eq ?_
      congr 1
      unfold ba
      ring
    · -- a jump is used
      obtain ⟨a, _⟩ := hs.2.2 h1
      set A : Set (Marks d) := {x | cat x (n + 1) j.1 = 0 ∧
        boxAt d sc n j.1.1 + vv x (n + 1) j.1 ∉ s.tried} with hA
      have hAm : MeasurableSet A := by
        have := (fib_cat_vv (n + 1) j.1).comp
          (fun cv => decide (cv.1 = 0 ∧ boxAt d sc n j.1.1 + cv.2 ∉ s.tried)) true
        simpa [hA] using this
      have htried : s.tried.length ≤ (kOf lam + 2) * kn sc (n + 1) := by
        have h1' := a.triedLe
        have h2' : sc.k * (s.proc.length - 1) ≤ sc.k * kn sc (n + 1) :=
          Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans a.le)
        have h3' := hF.K1
        rw [← hsck, Nat.add_mul]
        omega
      have hAge : 1 / 2 ≤ (marksLaw d lam sc).real A :=
        jump_prob hSp h n hn j.1 (boxAt d sc n j.1.1) s.tried htried
      have hlen : ∀ L ∈ s.queue, sc.k ≤ L.length := by
        intro L hLm
        have := a.len L (List.mem_append_right _ hLm)
        have := hF.km
        omega
      have hval : phi lam sc n e s = if kn sc (n + 1) ≤ s.proc.length then 0
          else ENNReal.ofReal (w ^ s.queue.length * cq lam ^ (rest.length + 1)) := by
        rw [phi_run _ _ _ _ _ h1, hp, hc]
        simp
      have hother : ∀ x ∉ A, phi lam sc n e (step sc n e s (.inr j.1) x)
          ≤ phi lam sc n e { s with cur := rest, seen := insert (.inr j.1) s.seen } := by
        intro x hx'
        rw [step_jump sc n e s h1 hp j rest hc]
        unfold jumpStep
        rw [ite_eq_right (by exact hx')]
        exact phi_norm hlam sc hsck n e _ h1 hp hlen
      have hnew : ∀ x ∈ A, phi lam sc n e (step sc n e s (.inr j.1) x)
          = if kn sc (n + 1) ≤ s.proc.length then 0
            else ENNReal.ofReal (w ^ s.queue.length * cq lam ^ rest.length * ba lam) := by
        intro x hx'
        rw [step_jump sc n e s h1 hp j rest hc]
        unfold jumpStep
        rw [ite_eq_left (by exact hx'), phi_run _ _ _ _ _ (by exact h1)]
        rfl
      have hrest : phi lam sc n e { s with cur := rest, seen := insert (.inr j.1) s.seen }
          = if kn sc (n + 1) ≤ s.proc.length then 0
            else ENNReal.ofReal (w ^ s.queue.length * cq lam ^ rest.length) := by
        rw [phi_run _ _ _ _ _ (by exact h1)]
        simp [hp]
      rw [hval]
      split
      · rename_i hfull
        refine le_of_eq (lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x => ?_))
        refine le_antisymm ?_ zero_le
        by_cases hx' : x ∈ A
        · exact (hnew x hx').le.trans (by rw [ite_eq_left hfull]; rfl)
        · exact (hother x hx').trans (by rw [hrest, ite_eq_left hfull]; rfl)
      rename_i hfull
      set β := w ^ s.queue.length * cq lam ^ rest.length with hβ
      have hβ0 : 0 ≤ β := mul_nonneg (pow_nonneg hw.le _) (pow_nonneg (cq_nonneg hlam) _)
      have hba : ba lam ≤ 1 := by
        unfold ba
        have := mul_nonneg ha.1.le (show 0 ≤ 1 - w by linarith)
        linarith
      have h2 := two_point (marksLaw d lam sc) hAm
        (fun x => phi lam sc n e (step sc n e s (.inr j.1) x)) (a := β * ba lam) (b := β)
        (p := 1 / 2) (mul_nonneg hβ0 (ba_nonneg hlam)) (mul_le_of_le_one_right hβ0 hba) hAge
        (fun x hx' => (hnew x hx').le.trans (by rw [ite_eq_right hfull]))
        (fun x hx' => (hother x hx').trans (by rw [hrest, ite_eq_right hfull]))
      refine h2.trans_eq ?_
      congr 1
      rw [pow_succ, ← mul_assoc, ← hβ]
      unfold ba cq qOf
      ring
  -- the end of the run
  have hstart : phi lam sc n e (start : St d)
      = ENNReal.ofReal (piN d lam sc n e * cq lam ^ rootUse d sc n) := by
    simp [phi, start]
  rw [hstart] at hpot
  set E : Set (Marks d) := {ξ | (trial d sc ξ n e).isSome} with hE
  have hEm : MeasurableSet E := by
    have : E = ({ξ | trial d sc ξ n e = none})ᶜ := by
      ext ξ
      simp [hE, Option.isSome_iff_ne_none]
    rw [this]
    exact (hTm d sc n e none).compl
  have hfib : Measurable fun ω => phi lam sc n e (runT sc n e ω T) := by
    let : MeasurableSpace (St d) := ⊤
    have : Measurable fun ω : Coord d → Marks d => runT sc n e ω T :=
      measurable_to_countable' fun t => fib_run sc n e hTm T t
    exact (measurable_from_top (f := phi lam sc n e)).comp this
  have hsub : ∀ᵐ ω ∂ν, ω ∈ mix sc n ⁻¹' E →
      ω ∈ mix sc n ⁻¹' FullUp sc n e ∨ 1 ≤ phi lam sc n e (runT sc n e ω T) := by
    filter_upwards [ae_of_ae_map hmix.measurable.aemeasurable (hmix.map_eq.symm ▸ hgood)]
      with ω hG hωE
    have hd := run_done sc n e hF ω T (by omega)
    have hinv := (run_inv sc n e hF ω T).1
    have hsim := run_sim sc n e hF (hL n hn) he ω hG T
    obtain ⟨hf1, hf2⟩ := final sc n e _ _ hinv hsim hd
    have h1 := hf2 hωE
    obtain ⟨L₀, h0, hdone⟩ := hf1 h1
    by_cases hfull : kn sc (n + 1) ≤ (runT sc n e ω T).proc.length
    · left
      refine ⟨L₀, h0, ?_⟩
      rw [hdone, List.length_map]
      exact le_antisymm (hinv.2.2 h1).1.le hfull
    · right
      obtain ⟨_, hN⟩ := hinv.2.2 h1
      have hpc : (runT sc n e ω T).pend = none ∧ (runT sc n e ω T).cur = [] := by
        unfold nxt at hd
        rw [ite_eq_right (by simp [h1]), ite_eq_left h1] at hd
        split at hd
        · cases hd
        · rename_i hp
          exact ⟨hp, by simpa using hd⟩
      have hqe := hN hpc.1 (by omega) hpc.2
      rw [phi_run _ _ _ _ _ h1, ite_eq_right hfull, hqe, hpc.1, hpc.2]
      simp
  have hmain : marksLaw d lam sc E ≤ marksLaw d lam sc (FullUp sc n e)
      + ENNReal.ofReal (piN d lam sc n e * cq lam ^ rootUse d sc n) := by
    calc marksLaw d lam sc E = ν (mix sc n ⁻¹' E) :=
          (hmix.measure_preimage hEm.nullMeasurableSet).symm
      _ ≤ ν (mix sc n ⁻¹' FullUp sc n e ∪ {ω | 1 ≤ phi lam sc n e (runT sc n e ω T)}) := by
          refine measure_mono_ae ?_
          filter_upwards [hsub] with ω hω h'
          exact hω h'
      _ ≤ ν (mix sc n ⁻¹' FullUp sc n e) + ν {ω | 1 ≤ phi lam sc n e (runT sc n e ω T)} :=
          measure_union_le _ _
      _ ≤ _ := by
          refine add_le_add ?_ (le_trans ?_ hpot)
          · have := Measure.le_map_apply (μ := ν) hmix.measurable.aemeasurable (FullUp sc n e)
            rwa [hmix.map_eq] at this
          · have := mul_meas_ge_le_lintegral (μ := ν) hfib 1
            rwa [one_mul] at this
  have hpi0 : 0 ≤ piN d lam sc n e := measureReal_nonneg
  have hcJ : 0 ≤ cq lam ^ rootUse d sc n := pow_nonneg (cq_nonneg hlam) _
  have hreal : piN d lam sc n e ≤ (marksLaw d lam sc).real (FullUp sc n e)
      + piN d lam sc n e * cq lam ^ rootUse d sc n := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)
      hmain
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg hpi0 hcJ)] at this
  have hexp : cq lam ^ rootUse d sc n
      ≤ 2 * Real.exp (-(qOf lam * rootUse d sc n / 8)) := by
    have h1 : cq lam ≤ Real.exp (-(qOf lam / 8)) := by
      have h2 := Real.add_one_le_exp (-(qOf lam / 8))
      unfold cq
      nlinarith
    refine (pow_le_pow_left₀ (cq_nonneg hlam) h1 _).trans ?_
    rw [← Real.exp_nat_mul,
      show (rootUse d sc n : ℝ) * -(qOf lam / 8) = -(qOf lam * rootUse d sc n / 8) by ring]
    have := Real.exp_pos (-(qOf lam * rootUse d sc n / 8))
    linarith
  have := mul_le_mul_of_nonneg_left hexp hpi0
  nlinarith

end BoxesPiece

theorem BoxesPiece_holds : BoxesPiece := by
  intro hEnv hSp hTm hPot hGr d lam c₀ C₀ α h sc hL n hn hpi e he
  exact BoxesPiece.BoxesPiece_aux hEnv hSp hTm hPot hGr lam c₀ C₀ α h hL n hn hpi e he

end Short
end ArwLongrange
