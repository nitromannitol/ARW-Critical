/-
Lines 632-690: the variance of the box average of the right response, the
blocks being revealed from left to right.

In one step the future of the old sample is the shifted copy of the future of the new one
(`ShiftId`), the two responses are compared by `StepRight`, and the box is translated by the
random shift of the right input, whose size is given by `ShiftTail`.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import PairedD1.FirstBound.RevealBlocks
import PairedD1.FirstBound.BoxAvg

open MeasureTheory ProbabilityTheory ArwStacks
open scoped Topology ENNReal

namespace ArwHyper

theorem P1_VarRight_holds (𝓜 : Set Model) : P1_VarRight 𝓜 := by
  intro hsol hpin hout _ _ hsid hslaw hstail hrv hstep
  obtain ⟨C, hC, htail⟩ := hstail
  refine ⟨C, hC, fun lam hlam h n K s hs0 hsK hmono E hE W D t ht p r e h0 q M hq hM hlen hWD
    hbad hsup => ?_⟩
  have := Lib_Reveal_prob lam
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    have hn : n = 0 := by rw [← hsK, hs0]
    subst hn
    have c : ∀ σ τ : LineEnv, (avgS h σ 0 W).2 = (avgS h τ 0 W).2 := fun σ τ => by
      simp [avgS, respS, outS]
    have e0 : ∀ σ : LineEnv, (avgS h σ 0 W).2 - ∫ τ, (avgS h τ 0 W).2 ∂lawLeft lam = 0 :=
      fun σ => by
        rw [integral_congr_ae (Filter.Eventually.of_forall fun τ => c τ σ)]
        simp
    simp [e0]
  set blk := Lib_BoxAvg_blk s K hK with hblk
  have sn : ∀ i : Fin K, s (i + 1) ≤ n := fun i =>
    (Lib_BoxAvg_mono hmono (Nat.succ_le_of_lt i.isLt) le_rfl).trans_eq hsK
  have si : ∀ i : Fin K, s i < s (i + 1) := fun i => hmono i i.isLt
  set m : Fin K → ℕ := fun i => s (i + 1) - s i with hm
  set l : Fin K → ℕ := fun i => n - s (i + 1) with hl
  set d : Fin K → ℤ := fun i => -(4 * ((m i : ℤ) + 1) * E i) with hd
  set j : Fin K → ℤ := fun i => -(10 * E i) with hj
  have sml : ∀ i : Fin K, s i + m i = s (i + 1) ∧ s i + m i + l i = n ∧ 1 ≤ m i := by
    intro i
    have h1 := si i
    have h2 := sn i
    simp only [hm, hl]
    omega
  -- the sites of the future
  have fut : ∀ (i : Fin K) (y : ℤ), (s (i + 1) : ℤ) < y → y ≤ (s (i + 1) : ℤ) + l i →
      i < blk y := by
    intro i y h1 h2
    have h3 := sn i
    exact Lib_BoxAvg_after hK hmono i y h1 (by rw [hsK]; simp only [hl] at h2; omega)
  set T : Fin K → LineEnv → LineEnv :=
    fun i => shiftEnv h h (s (i + 1)) (l i) (d i) (j i) with hT
  have Tmp : ∀ i, MeasurePreserving (T i) (lawLeft lam) (lawLeft lam) := fun i =>
    (hslaw lam hlam h h (s (i + 1)) (l i) (d i) (j i)).2
  have Tloc : ∀ i σ σ', (∀ y, i < blk y → σ.1 y = σ'.1 y ∧ σ.2 y = σ'.2 y) →
      ∀ y, i < blk y → (T i σ).1 y = (T i σ').1 y ∧ (T i σ).2 y = (T i σ').2 y :=
    fun i σ σ' hσ y hy =>
      Lib_BoxAvg_shift_local h h (s (i + 1)) (l i) (d i) (j i) σ σ'
        (fun z h1 h2 => (hσ z (fut i z h1 h2)).1) y (hσ y hy).1 (hσ y hy).2
  set f : LineEnv → ℝ := fun σ => (avgS h σ n W).2 with hf
  set S : LineEnv → ℝ := fun σ => supDev h σ n D h0 with hS
  have fm : Measurable f := by
    simp only [hf, avgS]
    refine Measurable.div_const (Finset.measurable_sum _ fun a _ =>
      Finset.measurable_sum _ fun c _ => ?_) _
    exact measurable_snd.comp (hout h 0 n a c).2.2
  have Sm : Measurable S := Lib_BoxAvg_supDev_meas hout h n D h0
  have hWD' : W ≤ D := by
    have := hE (⟨0, hK⟩ : Fin K) hK
    have h1 := hWD 0 hK
    have h2 : (0 : ℤ) ≤ 30 * (n + 1) * E 0 := by
      have := hE 0 hK
      positivity
    omega
  have fS : ∀ σ, |f σ - h0.2| ≤ S σ := by
    intro σ
    refine Lib_BoxAvg_avg_abs (fun a c => (respS h σ 0 n a c).2) W h0.2 (S σ)
      fun a ha c hc => ?_
    exact (Lib_BoxAvg_le_supDev h σ n D h0 a c
      (by rw [abs_of_nonneg (Int.natCast_nonneg a)]; omega)
      (by rw [abs_of_nonneg (Int.natCast_nonneg c)]; omega)).2
  set Bad : Fin K → Set LineEnv := fun i =>
    {σ | ¬ GoodBlock h σ n (s i) (m i) (E i) (p i) r (e i) W} with hBad
  set V : Fin K → ℝ := fun i => 10 * ((n : ℝ) + 1) * E i with hV
  set Bsh : Fin K → Set LineEnv := fun i => {ω | ∃ k ≤ l i,
    C * (Real.sqrt (l i * t * V i) + l i * t)
      < |(dlt h h (s (i + 1)) (d i) (j i) ω k : ℝ) - traj h h (s (i + 1)) (d i) (j i) k|}
    with hBsh
  have pBad : ∀ i, lawLeft lam (Bad i) ≤ ENNReal.ofReal q := fun i => hbad i i.isLt
  have pBsh : ∀ i, lawLeft lam (Bsh i) ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
    intro i
    refine htail lam hlam h h (s (i + 1)) (l i) (d i) (j i) (V i) (fun k hk => ?_) t ht
    have hEi := hE i i.isLt
    have h1 := sml i
    have key : |d i + k * j i| ≤ 10 * ((n : ℤ) + 1) * E i := by
      have e1 : d i + k * j i = -(4 * ((m i : ℤ) + 1) * E i + 10 * k * E i) := by
        simp only [hd, hj]; ring
      have h2 : (0 : ℤ) ≤ 4 * ((m i : ℤ) + 1) * E i + 10 * k * E i := by
        have : (0 : ℤ) ≤ E i := by omega
        positivity
      rw [e1, abs_neg, abs_of_nonneg h2]
      have h3 : 4 * ((m i : ℤ) + 1) + 10 * k ≤ 10 * ((n : ℤ) + 1) := by omega
      have := mul_le_mul_of_nonneg_right h3 (show (0 : ℤ) ≤ E i by omega)
      linarith
    rw [Lib_BoxAvg_traj]
    simp only [hV]
    exact_mod_cast key
  set a : Fin K → ℝ := fun i => 10 * (E i : ℝ) with ha
  set b : Fin K → ℝ := fun i => 20 * (((n : ℝ) + 1) * E i / ((W : ℝ) + 1)) with hb
  have step : ∀ i σ σ' ω, (∀ y, blk y < i → σ.1 y = σ'.1 y ∧ σ.2 y = σ'.2 y) →
      (∀ y, i < blk y → σ'.1 y = ω.1 y ∧ σ'.2 y = ω.2 y) →
      (∀ y, i < blk y → σ.1 y = (T i ω).1 y ∧ σ.2 y = (T i ω).2 y) →
      GoodEnv ω → GoodEnv σ → GoodEnv σ' → σ ∉ Bad i → σ' ∉ Bad i → ω ∉ Bsh i →
      f σ - f σ' ≤ a i + b i * S σ' := by
    intro i σ σ' ω past new shf gω gσ gσ' n1 n2 n3
    obtain ⟨um, smln, m1⟩ := sml i
    have hEi := hE i i.isLt
    simp only [hBad, Set.mem_ofPred_eq, not_not] at n1 n2
    simp only [hBsh, Set.mem_ofPred_eq] at n3
    have G1 : GoodBlock h σ n (s i) (m i) (E i) (p i) r (e i) W := n1
    have G2 : GoodBlock h σ' n (s i) (m i) (E i) (p i) r (e i) W := n2
    set Δ := dlt h h (s (i + 1)) (d i) (j i) ω (l i) with hΔ
    have ln : l i ≤ n := by omega
    have size := Lib_BoxAvg_size C t hC ht n (l i) (m i) ln (E i) hEi (hlen i i.isLt)
    have near : |(Δ : ℝ) - ((d i : ℝ) + l i * j i)| ≤ ((m i : ℝ) + 1) * E i := by
      have h1 : ¬ C * (Real.sqrt (l i * t * V i) + l i * t)
          < |(Δ : ℝ) - traj h h (s (i + 1)) (d i) (j i) (l i)| :=
        fun hc => n3 ⟨l i, le_rfl, hc⟩
      rw [Lib_BoxAvg_traj] at h1
      push_cast at h1
      exact (not_lt.1 h1).trans size
    have nearZ : |Δ - (d i + l i * j i)| ≤ ((m i : ℤ) + 1) * E i := by exact_mod_cast near
    have Δb : |Δ| ≤ 10 * ((n : ℤ) + 1) * E i := by
      have h1 := abs_le.1 nearZ
      have E0 : (0 : ℤ) ≤ E i := by omega
      have h2 : 5 * ((m i : ℤ) + 1) + 10 * l i ≤ 10 * ((n : ℤ) + 1) := by omega
      have h3 := mul_le_mul_of_nonneg_right h2 E0
      have h4 : (0 : ℤ) ≤ 3 * ((m i : ℤ) + 1) * E i := by positivity
      have e1 : d i + l i * j i = -(4 * ((m i : ℤ) + 1) * E i) - 10 * l i * E i := by
        simp only [hd, hj]; ring
      have h5 : (0 : ℤ) ≤ 10 * l i * E i := by positivity
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2]
    obtain ⟨gT, hresp⟩ := hsid ω gω h h (s (i + 1)) (l i) (d i) (j i)
    -- the responses compared for every pair of the box
    have cmp : ∀ x y : ℕ, x ≤ W → y ≤ W →
        (respS h σ 0 n x y).2 - a i ≤ (respS h σ' 0 n x (y + Δ)).2 := by
      intro x y hx hy
      have st := hstep h σ σ' (T i ω) (Lib_BoxAvg_sol gσ) (Lib_BoxAvg_sol gσ')
        (Lib_BoxAvg_sol gT) (s i) (m i) (l i) m1 (E i) hEi (e i) x y Δ
      dsimp only at st
      rw [smln, um] at st
      have sh : ∀ x y : ℤ,
          respS h σ' (s (i + 1) : ℕ) (l i) (x + -(4 * ((m i : ℤ) + 1) * E i) - -(10 * E i))
              (y + Δ)
            = respS h (T i ω) (s (i + 1) : ℕ) (l i) x y
              + (-((-(10 * E i) : ℤ) : ℝ), ((-(10 * E i) : ℤ) : ℝ)) := by
        intro x y
        have loc := Lib_BoxAvg_resp_local h σ' ω (s (i + 1)) (l i)
          (fun z h1 h2 => new z (fut i z h1 h2))
          (x + -(4 * ((m i : ℤ) + 1) * E i) - -(10 * E i)) (y + Δ)
        rw [loc]
        have := hresp x y
        rw [Lib_BoxAvg_flux] at this
        exact this
      have past' : ∀ z : ℤ, 0 < z → z ≤ (s i : ℤ) → σ.1 z = σ'.1 z ∧ σ.2 z = σ'.2 z :=
        fun z h1 h2 => past z (Lib_BoxAvg_before hK hmono hs0 i z h1 h2)
      have fut' : ∀ z : ℤ, (s (i + 1) : ℕ) < z → z ≤ (n : ℤ) →
          σ.1 z = (T i ω).1 z ∧ σ.2 z = (T i ω).2 z :=
        fun z h1 h2 => shf z (Lib_BoxAvg_after hK hmono i z h1 (by rw [hsK]; exact h2))
      have c1 := G1.1 x (Finset.mem_Icc.2 ⟨Int.natCast_nonneg x, by exact_mod_cast hx⟩) y
        (Finset.mem_Icc.2 ⟨Int.natCast_nonneg y, by exact_mod_cast hy⟩)
      rw [um] at c1
      set ai := cutR h σ 0 n x y (s i) with hai
      set ci := cutL h σ 0 n x y (s (i + 1)) with hci
      have c1a : |(ai : ℝ) - (p i).1| ≤ r := (le_max_left _ _).trans c1
      have c1c : |(ci : ℝ) - (p i).2| ≤ r := (le_max_right _ _).trans c1
      have E0 : (0 : ℝ) ≤ E i := by exact_mod_cast (show (0 : ℤ) ≤ E i by omega)
      have mE : (0 : ℝ) ≤ ((m i : ℝ) + 1) * E i := by positivity
      have r1 := G1.2 ai ci (by linarith) (by linarith)
      have r2 := G2.2 ai (ci + -(4 * ((m i : ℤ) + 1) * E i)) (by linarith) (by
        have e1 : ((ci + -(4 * ((m i : ℤ) + 1) * E i) : ℤ) : ℝ) - (p i).2
            = ((ci : ℝ) - (p i).2) - 4 * (((m i : ℝ) + 1) * E i) := by
          push_cast; ring
        rw [e1]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (show (0 : ℝ) ≤ 4 * (((m i : ℝ) + 1) * E i) by positivity)]
        linarith)
      have res := st sh past' fut' r1 r2
      simp only [ha]
      exact res
    have WD : (W : ℤ) + |Δ| ≤ D := by
      have h1 := hWD i i.isLt
      have h2 : (0 : ℤ) ≤ 20 * ((n : ℤ) + 1) * E i := by
        have : (0 : ℤ) ≤ E i := by omega
        positivity
      linarith
    have av := Lib_BoxAvg_avg_shift (fun x y => (respS h σ 0 n x y).2)
      (fun x y => (respS h σ' 0 n x y).2) W D Δ (a i) (S σ') h0.2 WD cmp
      (fun x y hx hy => (Lib_BoxAvg_le_supDev h σ' n D h0 x y hx hy).2)
    change f σ - f σ' ≤ a i + 2 * |(Δ : ℝ)| * S σ' / ((W : ℝ) + 1) at av
    refine av.trans (add_le_add le_rfl ?_)
    have S0 : 0 ≤ S σ' := (abs_nonneg _).trans (fS σ')
    have Δr : |(Δ : ℝ)| ≤ 10 * ((n : ℝ) + 1) * E i := by exact_mod_cast Δb
    have eb : b i * S σ' = 2 * (10 * ((n : ℝ) + 1) * E i) * S σ' / ((W : ℝ) + 1) := by
      simp only [hb]; ring
    rw [eb]
    gcongr
  have main := Lib_Reveal_bound hrv lam blk f S fm Sm h0.2 fS M hsup T Tmp Tloc GoodEnv
    (Lib_BoxAvg_good 𝓜 hpin hsol lam hlam) a b Bad Bsh q (2 * Real.exp (-t)) hq (by positivity)
    pBad pBsh step
  refine main.trans ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i => 2000 * ((E i : ℝ) ^ 2
    + (((n : ℝ) + 1) * E i / ((W : ℝ) + 1)) ^ 2 * M ^ 2
    + Real.sqrt (q + Real.exp (-t)) * M ^ 2)) K]
  exact Finset.sum_le_sum fun i _ =>
    Lib_BoxAvg_num _ _ M q _ hq (Real.exp_pos _).le

end ArwHyper
