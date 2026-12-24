-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Example critical: no limit vanishes at infinity (eq. l. 192).
-/
import DirectedSandpile.Defs
import DirectedSandpile.FbarDefs
import DirectedSandpile.Proofs.Shared.OdometerLimit
import DirectedSandpile.Proofs.Phi_conv
import DirectedSandpile.Proofs.Comparison
import DirectedSandpile.Proofs.cone
import DirectedSandpile.Proofs.FinalBounds
import DirectedSandpile.Proofs.StepProfiles
import DirectedSandpile.Proofs.wn_bound

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

private theorem critical_lower_bdd (Y : Pt 1) : Bdd 0 2 (shift Y eta0) := by
  intro z
  simp only [shift, eta0]
  split_ifs <;> norm_num

private theorem critical_lower_odo_nonneg (η : Config 1) (n : ℕ) (z : Pt 1) : 0 ≤ odo η n z := by
  unfold odo
  split_ifs
  · exact le_rfl
  · rw [layer]
    exact Int.ediv_nonneg (le_max_left _ _) (by norm_num)

/-- `v_n` is a supersolution at positive times. -/
private theorem critical_lower_super (η : Config 1) (n : ℕ) (z : Pt 1) (hz : 0 < z.1) :
    T (odo η n) z + η z ≤ 2 * ((1 : ℕ) : ℤ) := by
  have h := (final_bounds η n z hz.le).1
  have hc : chips n z = 0 := by
    rw [chips, ite_eq_right]
    rintro rfl
    exact lt_irrefl _ hz
  simpa [final, hc] using h

private theorem critical_lower_parents {z w : Pt 1} (hw : w ∈ parents z) :
    w.1 = z.1 - 1 ∧ z.2 0 - 1 ≤ w.2 0 ∧ w.2 0 ≤ z.2 0 + 1 := by
  simp only [parents, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hw
  rcases hw with rfl | ⟨i, rfl | rfl⟩
  · exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
  all_goals
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨rfl, ?_, ?_⟩ <;>
      simp only [Pi.add_apply, Pi.sub_apply, LatticeProb.unit, Pi.single_eq_same] <;> omega

private theorem critical_lower_site (x : Site 1) : x = fun _ => x 0 :=
  funext fun i => congrArg x (Subsingleton.elim i 0)

/-- `T` in one dimension for a function of `(t, x)`. -/
private theorem critical_lower_T (G : ℤ → ℤ → ℤ) (t x : ℤ) :
    T (fun z : Pt 1 => G z.1 (z.2 0)) (t, fun _ => x) =
      -3 * G t x + G (t - 1) x + (G (t - 1) (x + 1) + G (t - 1) (x - 1)) := by
  simp only [T, nbr, Fin.sum_univ_one, Pi.add_apply, Pi.sub_apply, LatticeProb.unit,
    Pi.single_eq_same]
  norm_num

private theorem critical_lower_ceil (x X : ℤ) :
    ⌈((x : ℝ) - X) / 40⌉ = -((X - x) / 40) := by
  have h1 := Int.mul_ediv_add_emod (X - x) 40
  have h2 := Int.emod_nonneg (X - x) (show (40 : ℤ) ≠ 0 by norm_num)
  have h3 : (X - x) % 40 ≤ 39 := by
    have := Int.emod_lt_of_pos (X - x) (show (0 : ℤ) < 40 by norm_num)
    omega
  set q := (X - x) / 40
  set r := (X - x) % 40
  have e : (X : ℝ) - x = 40 * q + r := by exact_mod_cast h1.symm
  have h2' : (0 : ℝ) ≤ r := by exact_mod_cast h2
  have h3' : (r : ℝ) ≤ 39 := by exact_mod_cast h3
  rw [Int.ceil_eq_iff]
  push_cast
  constructor <;> linarith

/-- Steps down: the lower bound on the right half line at time `2 t0` (l. 182–186). -/
private theorem critical_lower_right (Y : Pt 1) (n : ℕ) (t0 : ℤ) (ht0 : 0 < t0)
    (hbase : ∀ t, t0 ≤ t → t ≤ 2 * t0 → t0 ≤ odo (shift Y eta0) n (t, fun _ => 0))
    (x : ℤ) (hx : 0 < x) :
    t0 / 480 - 3 - x / 40 ≤ odo (shift Y eta0) n (2 * t0, fun _ => x) := by
  set η := shift Y eta0 with hη
  obtain ⟨X, hX0, hXv, hXg⟩ := step_down Y t0 0 ht0.le
  set G : ℤ → ℤ → ℤ := fun t x => (X t - x) / 40 with hG
  set g : Pt 1 → ℤ := fun z => G z.1 (z.2 0) with hg
  have hgsol : ∀ z : Pt 1, t0 < z.1 → 0 ≤ T g z + η z ∧ T g z + η z ≤ 2 := by
    refine hXg g fun z => ?_
    rw [critical_lower_ceil, neg_neg]
  have hstep : ∀ t x : ℤ, t0 < t → G t x ≤ G (t - 1) (x - 1) := by
    intro t x ht
    have h := (hgsol (t, fun _ => x) ht).1
    have h2 := (critical_lower_bdd Y (t, fun _ => x)).2
    rw [← hη] at h2
    rw [hg, critical_lower_T G t x] at h
    have a1 : G (t - 1) x ≤ G (t - 1) (x - 1) := by simp only [hG]; omega
    have a2 : G (t - 1) (x + 1) ≤ G (t - 1) (x - 1) := by simp only [hG]; omega
    omega
  have hspeed : ∀ (k : ℕ) (x : ℤ), G (t0 + k) x ≤ G t0 (x - k) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have h := hstep (t0 + (k + 1 : ℕ)) x (by omega)
      rw [show t0 + ((k + 1 : ℕ) : ℤ) - 1 = t0 + k by push_cast; ring] at h
      refine h.trans ((ih (x - 1)).trans (le_of_eq (congrArg _ ?_)))
      push_cast
      ring
  have hcomp := comparison {z : Pt 1 | t0 < z.1 ∧ z.1 ≤ 2 * t0 ∧ 0 < z.2 0} t0
    (fun z hz => hz.1.le) η g (odo η n) (fun z hz => (hgsol z hz.1).1)
    (fun z hz => critical_lower_super η n z (ht0.trans hz.1)) (by
      intro z hz w hw hwA
      obtain ⟨hz1, hz2, hz3⟩ := hz
      obtain ⟨hw1, hw2, _⟩ := critical_lower_parents hw
      by_cases h : w.1 = t0
      · refine le_trans ?_ (critical_lower_odo_nonneg η n w)
        simp only [hg, hG, h, hX0]
        omega
      · have h0 : w.2 0 = 0 := by
          by_contra hne
          exact hwA ⟨by omega, by omega, by omega⟩
        have ew : w = (w.1, fun _ => 0) :=
          Prod.ext rfl ((critical_lower_site w.2).trans (by rw [h0]))
        have hb := hbase w.1 (by omega) (by omega)
        rw [← ew] at hb
        refine le_trans ?_ hb
        have hs := hspeed (w.1 - t0).toNat 0
        rw [show t0 + ((w.1 - t0).toNat : ℤ) = w.1 by omega] at hs
        simp only [hg, h0]
        refine hs.trans ?_
        simp only [hG, hX0]
        omega)
  have h := hcomp (2 * t0, fun _ => x) ⟨by dsimp only; omega, le_rfl, hx⟩
  refine le_trans ?_ h
  have hv := (hXv (2 * t0) t0 le_rfl (by omega)).2
  rw [hX0] at hv
  have hv' : t0 - 696 ≤ 12 * X (2 * t0) := by
    have : (t0 : ℝ) - 696 ≤ 12 * (X (2 * t0) : ℝ) := by
      push_cast at hv
      linarith
    exact_mod_cast this
  simp only [hg, hG]
  omega

/-- Steps up: the same on the left half line. -/
private theorem critical_lower_left (Y : Pt 1) (n : ℕ) (t0 : ℤ) (ht0 : 0 < t0)
    (hbase : ∀ t, t0 ≤ t → t ≤ 2 * t0 → t0 ≤ odo (shift Y eta0) n (t, fun _ => 0))
    (x : ℤ) (hx : x < 0) :
    t0 / 480 - 3 - (-x) / 40 ≤ odo (shift Y eta0) n (2 * t0, fun _ => x) := by
  set η := shift Y eta0 with hη
  obtain ⟨X, hX0, hXv, hXg⟩ := step_up Y t0 0 ht0.le
  set G : ℤ → ℤ → ℤ := fun t x => -((X t - x) / 40) with hG
  set g : Pt 1 → ℤ := fun z => G z.1 (z.2 0) with hg
  have hgsol : ∀ z : Pt 1, t0 < z.1 → 0 ≤ T g z + η z ∧ T g z + η z ≤ 2 := by
    refine hXg g fun z => ?_
    rw [critical_lower_ceil]
  have hstep : ∀ t x : ℤ, t0 < t → G t x ≤ G (t - 1) (x + 1) := by
    intro t x ht
    have h := (hgsol (t, fun _ => x) ht).1
    have h2 := (critical_lower_bdd Y (t, fun _ => x)).2
    rw [← hη] at h2
    rw [hg, critical_lower_T G t x] at h
    have a1 : G (t - 1) x ≤ G (t - 1) (x + 1) := by simp only [hG]; omega
    have a2 : G (t - 1) (x - 1) ≤ G (t - 1) (x + 1) := by simp only [hG]; omega
    omega
  have hspeed : ∀ (k : ℕ) (x : ℤ), G (t0 + k) x ≤ G t0 (x + k) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have h := hstep (t0 + (k + 1 : ℕ)) x (by omega)
      rw [show t0 + ((k + 1 : ℕ) : ℤ) - 1 = t0 + k by push_cast; ring] at h
      refine h.trans ((ih (x + 1)).trans (le_of_eq (congrArg _ ?_)))
      push_cast
      ring
  have hcomp := comparison {z : Pt 1 | t0 < z.1 ∧ z.1 ≤ 2 * t0 ∧ z.2 0 < 0} t0
    (fun z hz => hz.1.le) η g (odo η n) (fun z hz => (hgsol z hz.1).1)
    (fun z hz => critical_lower_super η n z (ht0.trans hz.1)) (by
      intro z hz w hw hwA
      obtain ⟨hz1, hz2, hz3⟩ := hz
      obtain ⟨hw1, _, hw3⟩ := critical_lower_parents hw
      by_cases h : w.1 = t0
      · refine le_trans ?_ (critical_lower_odo_nonneg η n w)
        simp only [hg, hG, h, hX0]
        omega
      · have h0 : w.2 0 = 0 := by
          by_contra hne
          exact hwA ⟨by omega, by omega, by omega⟩
        have ew : w = (w.1, fun _ => 0) :=
          Prod.ext rfl ((critical_lower_site w.2).trans (by rw [h0]))
        have hb := hbase w.1 (by omega) (by omega)
        rw [← ew] at hb
        refine le_trans ?_ hb
        have hs := hspeed (w.1 - t0).toNat 0
        rw [show t0 + ((w.1 - t0).toNat : ℤ) = w.1 by omega] at hs
        simp only [hg, h0]
        refine hs.trans ?_
        simp only [hG, hX0]
        omega)
  have h := hcomp (2 * t0, fun _ => x) ⟨by dsimp only; omega, le_rfl, hx⟩
  refine le_trans ?_ h
  have hv := (hXv (2 * t0) t0 le_rfl (by omega)).2
  rw [hX0] at hv
  have hv' : 12 * X (2 * t0) ≤ 696 - t0 := by
    have : 12 * (X (2 * t0) : ℝ) ≤ 696 - (t0 : ℝ) := by
      push_cast at hv
      linarith
    exact_mod_cast this
  simp only [hg, hG]
  omega

/-- The cone of steps: the lower bound at all later times (l. 186–190). -/
private theorem critical_lower_all (Y : Pt 1) (n : ℕ) (t0 : ℤ) (ht0 : 0 < t0)
    (hbase : ∀ t, t0 ≤ t → t ≤ 2 * t0 → t0 ≤ odo (shift Y eta0) n (t, fun _ => 0))
    (t : ℤ) (ht : 2 * t0 ≤ t) (x : Site 1) :
    (t0 : ℝ) / 480 - |(x 0 : ℝ)| / 40 - 5 ≤ (odo (shift Y eta0) n (t, x) : ℝ) := by
  set η := shift Y eta0 with hη
  set b : ℤ := t0 / 480 - 3 with hb
  have hstart : ∀ y : Site 1, b - |y 0| / 40 ≤ odo η n (2 * t0, y) := by
    intro y
    rw [critical_lower_site y]
    dsimp only
    rcases lt_trichotomy (y 0) 0 with h | h | h
    · rw [abs_of_neg h]
      exact critical_lower_left Y n t0 ht0 hbase _ h
    · rw [h]
      have := hbase (2 * t0) (by omega) le_rfl
      rw [abs_zero]
      omega
    · rw [abs_of_pos h]
      exact critical_lower_right Y n t0 ht0 hbase _ h
  obtain ⟨u, hu0, husol, hulow⟩ := cone Y (2 * t0) b (by omega)
  have hcomp := comparison {z : Pt 1 | 2 * t0 < z.1} (2 * t0) (fun z (hz : 2 * t0 < z.1) => hz.le)
    η u (odo η n) (fun z hz => (husol z hz).1)
    (fun z (hz : 2 * t0 < z.1) => critical_lower_super η n z (by omega)) (by
      intro z (hz : 2 * t0 < z.1) w hw (hwA : ¬ 2 * t0 < w.1)
      have hw1 := (critical_lower_parents hw).1
      have ew : w = (2 * t0, w.2) := Prod.ext (by dsimp only; omega) rfl
      rw [ew, hu0]
      exact hstart w.2)
  have huv : u (t, x) ≤ odo η n (t, x) := by
    rcases ht.lt_or_eq with h | h
    · exact hcomp (t, x) h
    · rw [← h, hu0]
      exact hstart x
  have h1 := hulow (t, x) ht
  have h2 : (u (t, x) : ℝ) ≤ (odo η n (t, x) : ℝ) := by exact_mod_cast huv
  have h3 : (t0 : ℝ) / 480 - 1 ≤ ((t0 / 480 : ℤ) : ℝ) := by
    have h4 : t0 ≤ 480 * (t0 / 480) + 480 := by omega
    have h5 : (t0 : ℝ) ≤ 480 * ((t0 / 480 : ℤ) : ℝ) + 480 := by exact_mod_cast h4
    linarith
  have h6 : (b : ℝ) = ((t0 / 480 : ℤ) : ℝ) - 3 := by
    rw [hb, Int.cast_sub]
    norm_num
  dsimp only at h1
  linarith

/-- `v_n(t, 0) ≥ t0` for `t0 ≤ t ≤ 2 t0`, `t0 = ⌊R_n²/10⌋` (l. 181–182). -/
private theorem critical_lower_base (Y : Pt 1) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℤ, ⌊Rn 1 n ^ 2 / 10⌋ ≤ t → t ≤ 2 * ⌊Rn 1 n ^ 2 / 10⌋ →
      ⌊Rn 1 n ^ 2 / 10⌋ ≤ odo (shift Y eta0) n (t, fun _ => 0) := by
  set η := shift Y eta0 with hη
  set K : Set (ℝ × Rd 1) := Set.Icc (9 / 100 : ℝ) (1 / 5) ×ˢ {0} with hK
  have hKD : K ⊆ Dom 1 := by
    rintro z ⟨⟨h1, _⟩, _⟩
    have h0 : (0 : ℝ) < z.1 := lt_of_lt_of_le (by norm_num) h1
    exact ⟨h0.le, fun h => by rw [h] at h0; exact lt_irrefl _ h0⟩
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hconv := Metric.tendstoUniformlyOn_iff.1 (Phi_conv (d := 1) le_rfl K hKD hKc)
    (1 / 100) (by norm_num)
  have hR : Tendsto (fun n : ℕ => Rn 1 n ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hconv, hR.eventually_ge_atTop 100] with n hn hn100 t ht1 ht2
  set S : ℝ := Rn 1 n ^ 2 with hS
  have hS0 : 0 < S := by linarith
  set t0 : ℤ := ⌊S / 10⌋ with ht0
  have hf1 : (t0 : ℝ) ≤ S / 10 := Int.floor_le _
  have hf2 : S / 10 < t0 + 1 := Int.lt_floor_add_one _
  have ht1' : (t0 : ℝ) ≤ t := by exact_mod_cast ht1
  have ht2' : (t : ℝ) ≤ 2 * t0 := by exact_mod_cast ht2
  set s : ℝ := t / S with hs
  have hs1 : 9 / 100 ≤ s := by
    rw [hs, le_div_iff₀ hS0]
    linarith
  have hs2 : s ≤ 1 / 5 := by
    rw [hs, div_le_iff₀ hS0]
    linarith
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs1
  have hmem : ((s, 0) : ℝ × Rd 1) ∈ K := ⟨⟨hs1, hs2⟩, rfl⟩
  have hpt : latticePt 1 n (s, 0) = (t, fun _ => 0) := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · change ⌊Rn 1 n ^ 2 * s⌋ = t
      rw [← hS, hs, mul_div_cancel₀ _ hS0.ne', Int.floor_intCast]
    · change ⌊Rn 1 n * (0 : Rd 1) i⌋ = 0
      simp
  have hPhi : (36 / 100 : ℝ) ≤ Phi (d := 1) (s, 0) := by
    have e : Phi (d := 1) (s, 0) = 1 / 3 * Real.sqrt (3 / (4 * Real.pi * s)) := by
      rw [Phi, ite_eq_left (show (0 : ℝ) < (s, (0 : Rd 1)).1 from hs0), Real.sqrt_eq_rpow]
      norm_num
    have h1 : (108 / 100 : ℝ) ≤ Real.sqrt (3 / (4 * Real.pi * s)) := by
      have hπ := Real.pi_pos
      have hπ' := Real.pi_lt_d2
      rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
      have : Real.pi * s ≤ 3.15 * (1 / 5) := mul_le_mul hπ'.le hs2 hs0.le (by norm_num)
      nlinarith
    rw [e]
    linarith
  have h := hn _ hmem
  rw [Real.dist_eq, abs_lt, hpt] at h
  have hN : (35 / 100 : ℝ) * S ≤ PhiN n ((t, fun _ => 0) : Pt 1) := by
    have h1 : (35 / 100 : ℝ) ≤ PhiN n ((t, fun _ => 0) : Pt 1) / S := by linarith [h.2]
    rwa [le_div_iff₀ hS0] at h1
  have htpos : (0 : ℤ) ≤ t := by
    have : (0 : ℤ) ≤ t0 := Int.floor_nonneg.2 (by positivity)
    omega
  have hw := wn_bound (d := 1) le_rfl η n 0 2 (critical_lower_bdd Y) (by norm_num)
    (t, fun _ => 0) htpos
  have hC : Czero 1 0 = 2 / 3 := by norm_num [Czero]
  rw [hC, wn, abs_le] at hw
  have hw1 := hw.1
  dsimp only at hw1
  have : (t0 : ℝ) ≤ (odo η n (t, fun _ => 0) : ℝ) := by linarith
  exact_mod_cast this

theorem critical_lower :
    ∀ᵐ η ∂lawCritical, ∀ w : ℝ × Rd 1 → ℝ, IsLimit η w →
      ∀ z : ℝ × Rd 1, 1 / 5 ≤ z.1 → 1 / 4800 ≤ w z + Phi z := by
  have key : ∀ Y : Pt 1, ∀ w : ℝ × Rd 1 → ℝ, IsLimit (shift Y eta0) w →
      ∀ z : ℝ × Rd 1, 1 / 5 ≤ z.1 → 1 / 4800 ≤ w z + Phi z := by
    intro Y w hw z hz
    obtain ⟨m, hm, hconv⟩ := hw
    have hz0 : (0 : ℝ) < z.1 := lt_of_lt_of_le (by norm_num) hz
    have hzD : z ∈ Dom 1 := ⟨hz0.le, fun h => by rw [h] at hz0; exact lt_irrefl _ hz0⟩
    have hlim := (odometerLimit (d := 1) le_rfl _ m hm w hconv {z} (Set.singleton_subset_iff.2 hzD)
      isCompact_singleton).tendsto_at (Set.mem_singleton z)
    set R : ℕ → ℝ := fun k => Rn 1 (m k) with hRdef
    have hR : Tendsto R atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp
        (tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop)
    set y : ℝ := |z.2 0| with hy
    set L : ℕ → ℝ := fun k =>
      1 / 4800 - (1 / 480 + 1 / 40 + 5) * ((R k)⁻¹) ^ 2 - y / 40 * (R k)⁻¹ with hL
    have hLlim : Tendsto L atTop (𝓝 (1 / 4800)) := by
      have h0 := tendsto_inv_atTop_zero.comp hR
      have h := (tendsto_const_nhds (x := (1 / 4800 : ℝ))).sub
        ((h0.pow 2).const_mul (1 / 480 + 1 / 40 + 5)) |>.sub (h0.const_mul (y / 40))
      simpa [Function.comp_def, hL] using h
    refine le_of_tendsto_of_tendsto hLlim hlim ?_
    filter_upwards [hm.tendsto_atTop.eventually (critical_lower_base Y),
      hR.eventually_ge_atTop 10] with k hbase hk
    have hR0 : 0 < R k := by linarith
    have hS : 100 ≤ R k ^ 2 := by nlinarith
    set t0 : ℤ := ⌊R k ^ 2 / 10⌋ with ht0
    have hf1 : (t0 : ℝ) ≤ R k ^ 2 / 10 := Int.floor_le _
    have hf2 : R k ^ 2 / 10 < t0 + 1 := Int.lt_floor_add_one _
    have ht0pos : 0 < t0 := by
      have : (0 : ℝ) < t0 := by linarith
      exact_mod_cast this
    have ht : 2 * t0 ≤ ⌊R k ^ 2 * z.1⌋ := by
      rw [Int.le_floor]
      push_cast
      have := mul_le_mul_of_nonneg_left hz (sq_nonneg (R k))
      linarith
    have h := critical_lower_all Y (m k) t0 ht0pos hbase _ ht fun i => ⌊R k * z.2 i⌋
    have hx : |(⌊R k * z.2 0⌋ : ℝ)| ≤ R k * y + 1 := by
      have h1 := Int.floor_le (R k * z.2 0)
      have h2 := Int.lt_floor_add_one (R k * z.2 0)
      have h3 : |R k * z.2 0| = R k * y := by rw [abs_mul, abs_of_pos hR0]
      have h4 := abs_le.1 h3.le
      rw [abs_le]
      constructor <;> linarith [h4.1, h4.2]
    have e : L k = (R k ^ 2 / 4800 - (1 / 480 + 1 / 40 + 5) - R k * y / 40) / R k ^ 2 := by
      have := hR0.ne'
      simp only [hL]
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right (le_trans ?_ h) (sq_nonneg _)
    dsimp only
    linarith
  rw [ae_iff, lawCritical, Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun Y _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem, smul_zero]
  exact fun h => h (key _)

end DirectedSandpile
