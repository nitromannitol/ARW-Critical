/-
Lines 632-690: the variance of the box average of the left response, the
blocks being revealed from right to left.

In one step the future, the sites to the left of the block, of the old sample is the shifted copy
of that of the new one (`ShiftId`), the two responses are compared by `StepLeft`, and the box is
translated in the left input. The random shift enters the block only, and its size is given by
`ShiftTail`.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import PairedD1.FirstBound.RevealBlocks
import PairedD1.FirstBound.BoxAvg

open MeasureTheory ProbabilityTheory ArwStacks
open scoped Topology ENNReal

namespace ArwHyper

theorem P1_VarLeft_holds (𝓜 : Set Model) : P1_VarLeft 𝓜 := by
  intro hsol hpin hout _ _ hsid hslaw hstail hrv hstep
  obtain ⟨C, hC, htail⟩ := hstail
  refine ⟨C, hC, fun lam hlam h n K s hs0 hsK hmono E hE W D t ht p r e h0 q M hq hM hlen hWD
    hbad hsup => ?_⟩
  have := Lib_Reveal_prob lam
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    have hn : n = 0 := by rw [← hsK, hs0]
    subst hn
    have c : ∀ σ τ : LineEnv, (avgS h σ 0 W).1 = (avgS h τ 0 W).1 := fun σ τ => by
      simp [avgS, respS, outS]
    have e0 : ∀ σ : LineEnv, (avgS h σ 0 W).1 - ∫ τ, (avgS h τ 0 W).1 ∂lawLeft lam = 0 :=
      fun σ => by
        rw [integral_congr_ae (Filter.Eventually.of_forall fun τ => c τ σ)]
        simp
    simp [e0]
  -- the step `i` reveals the block `i.rev`
  set blk : ℤ → Fin K := fun y => (Lib_BoxAvg_blk s K hK y).rev with hblk
  have sn : ∀ i : Fin K, s (i.rev + 1) ≤ n := fun i =>
    (Lib_BoxAvg_mono hmono (Nat.succ_le_of_lt i.rev.isLt) le_rfl).trans_eq hsK
  have si : ∀ i : Fin K, s i.rev < s (i.rev + 1) := fun i => hmono _ i.rev.isLt
  set m : Fin K → ℕ := fun i => s (i.rev + 1) - s i.rev with hm
  set l : Fin K → ℕ := fun i => n - s (i.rev + 1) with hl
  set k0 : Fin K → ℕ := fun i => s i.rev with hk0
  set j : Fin K → ℤ := fun i => 10 * E i.rev with hj
  set d : Fin K → ℤ := fun i =>
    -(4 * ((m i : ℤ) + 1) * E i.rev) - ((k0 i : ℤ) - 1) * j i with hd
  have sml : ∀ i : Fin K, k0 i + m i = s (i.rev + 1) ∧ k0 i + m i + l i = n ∧ 1 ≤ m i := by
    intro i
    have h1 := si i
    have h2 := sn i
    simp only [hm, hl, hk0]
    omega
  -- the sites of the future
  have fut : ∀ (i : Fin K) (y : ℤ), (0 : ℤ) < y → y ≤ (0 : ℤ) + k0 i → i < blk y := by
    intro i y h1 h2
    have := Lib_BoxAvg_before hK hmono hs0 i.rev y h1 (by simpa [hk0] using h2)
    simpa [hblk] using Fin.rev_lt_rev.2 this
  set T : Fin K → LineEnv → LineEnv :=
    fun i => shiftEnv h h 0 (k0 i) (d i) (j i) with hT
  have Tmp : ∀ i, MeasurePreserving (T i) (lawLeft lam) (lawLeft lam) := fun i =>
    (hslaw lam hlam h h 0 (k0 i) (d i) (j i)).2
  have Tloc : ∀ i σ σ', (∀ y, i < blk y → σ.1 y = σ'.1 y ∧ σ.2 y = σ'.2 y) →
      ∀ y, i < blk y → (T i σ).1 y = (T i σ').1 y ∧ (T i σ).2 y = (T i σ').2 y :=
    fun i σ σ' hσ y hy =>
      Lib_BoxAvg_shift_local h h 0 (k0 i) (d i) (j i) σ σ'
        (fun z h1 h2 => (hσ z (fut i z h1 h2)).1) y (hσ y hy).1 (hσ y hy).2
  set f : LineEnv → ℝ := fun σ => (avgS h σ n W).1 with hf
  set S : LineEnv → ℝ := fun σ => supDev h σ n D h0 with hS
  have fm : Measurable f := by
    simp only [hf, avgS]
    refine Measurable.div_const (Finset.measurable_sum _ fun a _ =>
      Finset.measurable_sum _ fun c _ => ?_) _
    exact measurable_fst.comp (hout h 0 n a c).2.2
  have Sm : Measurable S := Lib_BoxAvg_supDev_meas hout h n D h0
  have hWD' : W ≤ D := by
    have h1 := hWD 0 hK
    have h2 : (0 : ℤ) ≤ 30 * (n + 1) * E 0 := by
      have := hE 0 hK
      positivity
    omega
  have fS : ∀ σ, |f σ - h0.1| ≤ S σ := by
    intro σ
    refine Lib_BoxAvg_avg_abs (fun a c => (respS h σ 0 n a c).1) W h0.1 (S σ)
      fun a ha c hc => ?_
    exact (Lib_BoxAvg_le_supDev h σ n D h0 a c
      (by rw [abs_of_nonneg (Int.natCast_nonneg a)]; omega)
      (by rw [abs_of_nonneg (Int.natCast_nonneg c)]; omega)).1
  set Bad : Fin K → Set LineEnv := fun i =>
    {σ | ¬ GoodBlock h σ n (k0 i) (m i) (E i.rev) (p i.rev) r (e i.rev) W} with hBad
  set V : Fin K → ℝ := fun i => 10 * ((n : ℝ) + 1) * E i.rev with hV
  set Bsh : Fin K → Set LineEnv := fun i => {ω | ∃ k ≤ k0 i,
    C * (Real.sqrt (k0 i * t * V i) + k0 i * t)
      < |(dlt h h 0 (d i) (j i) ω k : ℝ) - traj h h 0 (d i) (j i) k|} with hBsh
  have pBad : ∀ i, lawLeft lam (Bad i) ≤ ENNReal.ofReal q := fun i => hbad _ i.rev.isLt
  have pBsh : ∀ i, lawLeft lam (Bsh i) ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
    intro i
    refine htail lam hlam h h 0 (k0 i) (d i) (j i) (V i) (fun k hk => ?_) t ht
    have hEi := hE _ i.rev.isLt
    have h1 := sml i
    have E0 : (0 : ℤ) ≤ E i.rev := by omega
    have key : |d i + k * j i| ≤ 10 * ((n : ℤ) + 1) * E i.rev := by
      have e1 : d i + k * j i = -(4 * ((m i : ℤ) + 1) * E i.rev)
          - 10 * (((k0 i : ℤ) - 1 - k) * E i.rev) := by
        simp only [hd, hj]; ring
      have up : ((k0 i : ℤ) - 1 - k) * E i.rev ≤ (k0 i : ℤ) * E i.rev :=
        mul_le_mul_of_nonneg_right (by omega) E0
      have lo : (-1 : ℤ) * E i.rev ≤ ((k0 i : ℤ) - 1 - k) * E i.rev :=
        mul_le_mul_of_nonneg_right (by omega) E0
      have h2 : 4 * ((m i : ℤ) + 1) + 10 * k0 i ≤ 10 * ((n : ℤ) + 1) := by omega
      have h3 := mul_le_mul_of_nonneg_right h2 E0
      have h4 : 4 * ((m i : ℤ) + 1) + 10 ≤ 10 * ((n : ℤ) + 1) := by omega
      have h5 := mul_le_mul_of_nonneg_right h4 E0
      have h6 : (0 : ℤ) ≤ 4 * ((m i : ℤ) + 1) * E i.rev := by positivity
      have h7 : (0 : ℤ) ≤ 10 * (k0 i : ℤ) * E i.rev := by positivity
      rw [e1, abs_le]
      constructor <;> linarith
    rw [Lib_BoxAvg_traj]
    simp only [hV]
    exact_mod_cast key
  set a : Fin K → ℝ := fun i => 10 * (E i.rev : ℝ) with ha
  set b : Fin K → ℝ := fun i => 20 * (((n : ℝ) + 1) * E i.rev / ((W : ℝ) + 1)) with hb
  have step : ∀ i σ σ' ω, (∀ y, blk y < i → σ.1 y = σ'.1 y ∧ σ.2 y = σ'.2 y) →
      (∀ y, i < blk y → σ'.1 y = ω.1 y ∧ σ'.2 y = ω.2 y) →
      (∀ y, i < blk y → σ.1 y = (T i ω).1 y ∧ σ.2 y = (T i ω).2 y) →
      GoodEnv ω → GoodEnv σ → GoodEnv σ' → σ ∉ Bad i → σ' ∉ Bad i → ω ∉ Bsh i →
      f σ - f σ' ≤ a i + b i * S σ' := by
    intro i σ σ' ω past new shf gω gσ gσ' n1 n2 n3
    obtain ⟨um, smln, m1⟩ := sml i
    have hEi := hE _ i.rev.isLt
    have E0 : (0 : ℤ) ≤ E i.rev := by omega
    have E0r : (0 : ℝ) ≤ E i.rev := by exact_mod_cast E0
    have mE : (0 : ℝ) ≤ ((m i : ℝ) + 1) * E i.rev := by positivity
    simp only [hBad, Set.mem_ofPred_eq, not_not] at n1 n2
    simp only [hBsh, Set.mem_ofPred_eq] at n3
    have G1 : GoodBlock h σ n (k0 i) (m i) (E i.rev) (p i.rev) r (e i.rev) W := n1
    have G2 : GoodBlock h σ' n (k0 i) (m i) (E i.rev) (p i.rev) r (e i.rev) W := n2
    set Δ := dlt h h 0 (d i) (j i) ω (k0 i) with hΔ
    have ln : k0 i ≤ n := by omega
    have size := Lib_BoxAvg_size C t hC ht n (k0 i) (m i) ln (E i.rev) hEi (hlen _ i.rev.isLt)
    have near : |(Δ : ℝ) - (d i : ℝ) - k0 i * j i| ≤ ((m i : ℝ) + 1) * E i.rev := by
      have h1 : ¬ C * (Real.sqrt (k0 i * t * V i) + k0 i * t)
          < |(Δ : ℝ) - traj h h 0 (d i) (j i) (k0 i)| :=
        fun hc => n3 ⟨k0 i, le_rfl, hc⟩
      rw [Lib_BoxAvg_traj] at h1
      push_cast at h1
      rw [sub_sub]
      exact (not_lt.1 h1).trans size
    have nearZ : |Δ - d i - k0 i * j i| ≤ ((m i : ℤ) + 1) * E i.rev := by exact_mod_cast near
    have shiftZ : |d i - j i| ≤ 10 * ((n : ℤ) + 1) * E i.rev := by
      have e1 : d i - j i = -(4 * ((m i : ℤ) + 1) * E i.rev + 10 * (k0 i : ℤ) * E i.rev) := by
        simp only [hd, hj]; ring
      have h2 : (0 : ℤ) ≤ 4 * ((m i : ℤ) + 1) * E i.rev + 10 * (k0 i : ℤ) * E i.rev := by
        positivity
      rw [e1, abs_neg, abs_of_nonneg h2]
      have h3 : 4 * ((m i : ℤ) + 1) + 10 * k0 i ≤ 10 * ((n : ℤ) + 1) := by omega
      have := mul_le_mul_of_nonneg_right h3 E0
      linarith
    obtain ⟨gT, hresp⟩ := hsid ω gω h h 0 (k0 i) (d i) (j i)
    -- the responses compared for every pair of the box
    have cmp : ∀ y x : ℕ, y ≤ W → x ≤ W →
        (respS h σ 0 n x y).1 - a i
          ≤ (respS h σ' 0 n ((x : ℤ) + (d i - j i)) y).1 := by
      intro y x hy hx
      have st := hstep h σ σ' (T i ω) (Lib_BoxAvg_sol gσ) (Lib_BoxAvg_sol gσ')
        (Lib_BoxAvg_sol gT) (k0 i) (m i) (l i) m1 (E i.rev) hEi (e i.rev) x y Δ
      dsimp only at st
      rw [smln, um] at st
      have sh : ∀ x y : ℤ,
          respS h σ' 0 (k0 i)
              (x + (-(4 * ((m i : ℤ) + 1) * E i.rev) - ((k0 i : ℤ) - 1) * (10 * E i.rev))
                - 10 * E i.rev) (y + Δ)
            = respS h (T i ω) 0 (k0 i) x y
              + (-((10 * E i.rev : ℤ) : ℝ), ((10 * E i.rev : ℤ) : ℝ)) := by
        intro x y
        have loc := Lib_BoxAvg_resp_local h σ' ω 0 (k0 i)
          (fun z h1 h2 => new z (fut i z h1 h2)) (x + d i - j i) (y + Δ)
        have := hresp x y
        rw [Lib_BoxAvg_flux] at this
        exact loc.trans this
      have fut' : ∀ z : ℤ, 0 < z → z ≤ (k0 i : ℤ) →
          σ.1 z = (T i ω).1 z ∧ σ.2 z = (T i ω).2 z :=
        fun z h1 h2 => shf z (fut i z h1 (by omega))
      have past' : ∀ z : ℤ, (s (i.rev + 1) : ℕ) < z → z ≤ (n : ℤ) →
          σ.1 z = σ'.1 z ∧ σ.2 z = σ'.2 z := by
        intro z h1 h2
        refine past z ?_
        have := Lib_BoxAvg_after hK hmono i.rev z h1 (by rw [hsK]; exact h2)
        have := Fin.rev_lt_rev.2 this
        rwa [Fin.rev_rev] at this
      have c1 := G1.1 x (Finset.mem_Icc.2 ⟨Int.natCast_nonneg x, by exact_mod_cast hx⟩) y
        (Finset.mem_Icc.2 ⟨Int.natCast_nonneg y, by exact_mod_cast hy⟩)
      rw [um] at c1
      set ai := cutR h σ 0 n x y (k0 i) with hai
      set ci := cutL h σ 0 n x y (s (i.rev + 1)) with hci
      have c1a : |(ai : ℝ) - (p i.rev).1| ≤ r := (le_max_left _ _).trans c1
      have c1c : |(ci : ℝ) - (p i.rev).2| ≤ r := (le_max_right _ _).trans c1
      have r1 := G1.2 ai ci (by linarith) (by linarith)
      have Δj : |(Δ : ℝ) - (j i : ℝ)| ≤ 5 * (((m i : ℝ) + 1) * E i.rev) := by
        have e1 : (Δ : ℝ) - (j i : ℝ)
            = ((Δ : ℝ) - (d i : ℝ) - k0 i * j i) - 4 * (((m i : ℝ) + 1) * E i.rev) := by
          have : (d i : ℝ) = -(4 * ((m i : ℝ) + 1) * E i.rev) - ((k0 i : ℝ) - 1) * j i := by
            simp only [hd]; push_cast; ring
          rw [this]; ring
        rw [e1]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (show (0 : ℝ) ≤ 4 * (((m i : ℝ) + 1) * E i.rev) by positivity)]
        linarith
      have r2 := G2.2 (ai + (Δ - 10 * E i.rev)) ci (by
        have e1 : ((ai + (Δ - 10 * E i.rev) : ℤ) : ℝ) - (p i.rev).1
            = ((ai : ℝ) - (p i.rev).1) + ((Δ : ℝ) - (j i : ℝ)) := by
          simp only [hj]; push_cast; ring
        rw [e1]
        refine (abs_add_le _ _).trans ?_
        linarith) (by linarith)
      have res := st sh nearZ fut' past' r1 r2
      simp only [ha]
      have ev : (x : ℤ) + (d i - j i) = x
          + (-(4 * ((m i : ℤ) + 1) * E i.rev) - ((k0 i : ℤ) - 1) * (10 * E i.rev)
            - 10 * E i.rev) := rfl
      rw [ev]
      exact res
    have WD : (W : ℤ) + |d i - j i| ≤ D := by
      have h1 := hWD _ i.rev.isLt
      have h2 : (0 : ℤ) ≤ 20 * ((n : ℤ) + 1) * E i.rev := by positivity
      linarith
    have av := Lib_BoxAvg_avg_shift (fun y x => (respS h σ 0 n x y).1)
      (fun y x => (respS h σ' 0 n x y).1) W D (d i - j i) (a i) (S σ') h0.1 WD cmp
      (fun y x hy hx => (Lib_BoxAvg_le_supDev h σ' n D h0 x y hx hy).1)
    have sw : ∀ τ : LineEnv,
        (∑ y ∈ Finset.range (W + 1), ∑ x ∈ Finset.range (W + 1), (respS h τ 0 n x y).1)
          / ((W : ℝ) + 1) ^ 2 = f τ := fun τ => by
      rw [Finset.sum_comm]
      rfl
    have av2 : f σ - f σ' ≤ a i + 2 * |((d i - j i : ℤ) : ℝ)| * S σ' / ((W : ℝ) + 1) := by
      rw [← sw σ, ← sw σ']
      exact av
    refine av2.trans (add_le_add le_rfl ?_)
    have S0 : 0 ≤ S σ' := (abs_nonneg _).trans (fS σ')
    have Δr : |((d i - j i : ℤ) : ℝ)| ≤ 10 * ((n : ℝ) + 1) * E i.rev := by
      exact_mod_cast shiftZ
    have eb : b i * S σ' = 2 * (10 * ((n : ℝ) + 1) * E i.rev) * S σ' / ((W : ℝ) + 1) := by
      simp only [hb]; ring
    rw [eb]
    gcongr
  have main := Lib_Reveal_bound hrv lam blk f S fm Sm h0.1 fS M hsup T Tmp Tloc GoodEnv
    (Lib_BoxAvg_good 𝓜 hpin hsol lam hlam) a b Bad Bsh q (2 * Real.exp (-t)) hq (by positivity)
    pBad pBsh step
  refine main.trans ?_
  set F : ℕ → ℝ := fun i => 2000 * ((E i : ℝ) ^ 2
    + (((n : ℝ) + 1) * E i / ((W : ℝ) + 1)) ^ 2 * M ^ 2
    + Real.sqrt (q + Real.exp (-t)) * M ^ 2) with hF
  change _ ≤ ∑ i ∈ Finset.range K, F i
  rw [← Fin.sum_univ_eq_sum_range F K,
    ← Equiv.sum_comp Fin.revPerm (fun i : Fin K => F i)]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [ha, hb, hF, Fin.revPerm_apply]
  exact Lib_BoxAvg_num _ _ M q _ hq (Real.exp_pos _).le

end ArwHyper
