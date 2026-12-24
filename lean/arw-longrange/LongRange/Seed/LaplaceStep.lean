/-
`LaplaceStep`: `√n E [1 - exp (-t J / n)]` is `√n ν₀ q_(t/n)` for the tree with lookback `h` up to
errors which vanish, and the projected equation for `q_(t/n)` is a quadratic equation up to errors
which vanish.

Text: line 159.
-/
import LongRange.StageBSeedParts
import LongRange.Seed.LaplaceTransfer

open MeasureTheory ArwMonotonicity Filter
open scoped Topology ENNReal

namespace ArwLongrange.StageB

open Laplace

theorem LaplaceStep_holds : LaplaceStep := by
  intro hCo hA hL hPr hNu hO _ hSp hGa hCr d hd lam hlam k h hk hh a α n r hW t ht
  have h1 : 1 ≤ h := by omega
  set s := sOf lam with hsdef
  set u := uOf lam with hudef
  have hs0 : 0 < s := div_pos hlam (by linarith)
  have hs1 : s < 1 := Short.MarkLaws.sOf_lt_one hlam
  have hsm : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
  have hp1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hu0 : 0 < u := by
    have : u = 1 - s := rfl
    linarith
  -- the step law
  obtain ⟨hα4, hepos, he0, hstep, hprob⟩ := scale hd hW.alpha
  set e : ℕ → ℝ := fun m => eps d (α m) with hedef
  set P : ℕ → Site d → ℝ := fun m x => stepP (α m) x with hPdef
  have hev : ∀ b : ℝ, 0 < b → ∀ᶠ m in atTop, α m ∈ Set.Ioc 0 b :=
    fun b hb => hW.alpha (Ioc_mem_nhdsGT hb)
  have hele : ∀ b : ℝ, 0 < b → ∀ᶠ m in atTop, e m ≤ b :=
    fun b hb => he0.eventually_le_const hb
  -- the densities
  set rc : ℕ → ℝ := fun m => rCrit d lam (α m) h with hrcdef
  obtain ⟨αc, Cc, hαc, hCc, hcrit⟩ := hCr d hd lam hlam h h1
  have hrc : Tendsto rc atTop (𝓝 s) := by
    have h0 : Tendsto (fun m => Cc * e m) atTop (𝓝 0) := by simpa using he0.const_mul Cc
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    filter_upwards [hev αc hαc] with m hm using (hcrit _ hm).1
  have hn0 : Tendsto (fun m => (n m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hW.size
  have hsq : Tendsto (fun m => Real.sqrt (n m)) atTop atTop := Real.tendsto_sqrt_atTop.comp hn0
  have hn1 : ∀ᶠ m in atTop, 1 ≤ n m := hW.size.eventually_ge_atTop 1
  have hr : Tendsto r atTop (𝓝 s) := by
    have h0 : Tendsto (fun m => r m - rc m) atTop (𝓝 0) := by
      refine (hW.near.div_atTop hsq).congr' ?_
      filter_upwards [hn1] with m hm
      have : Real.sqrt (n m) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hm)).ne'
      exact mul_div_cancel_left₀ _ this
    simpa using h0.add hrc
  have hclose : ∀ {f : ℕ → ℝ}, Tendsto f atTop (𝓝 s) → ∀ b : ℝ, 0 < b →
      ∀ᶠ m in atTop, |f m - s| ≤ b := fun hf b hb => by
    filter_upwards [Metric.tendsto_nhds.1 hf b hb] with m hm using hm.le
  have htn : Tendsto (fun m => t / n m) atTop (𝓝 0) := hn0.const_div_atTop t
  -- the eigenvalue and the eigenvectors
  obtain ⟨δs, ρs, C₀, hδs, hρs, hC₀, hspec⟩ := hSp h h1 lam hlam
  have hchoose : ∀ m, ∃ (γ : ℝ) (V l : TState (Site d) h → ℝ),
      α m ∈ Set.Ioc (0 : ℝ) (1 / 4) → e m ≤ δs → |r m - s| ≤ ρs →
        IsSpec lam (P m) (r m) 1 C₀ (e m) γ V l := by
    intro m
    by_cases hm : α m ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧ e m ≤ δs ∧ |r m - s| ≤ ρs
    · obtain ⟨γ, V, l, H⟩ := hspec (Site d) (P m) (e m) (hstep m hm.1) hm.2.1 (r m) 1 hm.2.2
        ⟨by linarith, le_rfl⟩
      exact ⟨γ, V, l, fun _ _ _ => H⟩
    · exact ⟨0, 0, 0, fun x y z => (hm ⟨x, y, z⟩).elim⟩
  choose γ V l hVl using hchoose
  have hspecev : ∀ᶠ m in atTop, IsSpec lam (P m) (r m) 1 C₀ (e m) (γ m) (V m) (l m) := by
    filter_upwards [hα4, hele δs hδs, hclose hr ρs hρs] with m x y z using hVl m x y z
  -- `γ - 1 ~ r - r_h`
  have hb : Tendsto (fun m => Real.sqrt (n m) * (γ m - 1)) atTop (𝓝 a) := by
    obtain ⟨δg, ρg, Cg, hδg, hρg, hCg, hroot⟩ := hGa h h1 lam hlam C₀ hC₀
    have h0 : Tendsto (fun m => Real.sqrt (n m) * (γ m - 1)
        - Real.sqrt (n m) * (r m - rc m)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun m => Cg * e m * |Real.sqrt (n m) * (r m - rc m)|) atTop (𝓝 0) := by
        simpa using (he0.const_mul Cg).mul hW.near.abs
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
      filter_upwards [hα4, hev αc hαc, hele δg hδg, hclose hr ρg hρg, hclose hrc ρg hρg,
        hspecev] with m m4 mc md mr mrc msp
      have H := hroot (Site d) (P m) (e m) (hstep m m4) md (r m) (rc m) (γ m) mr mrc
        (hcrit _ mc).2 (V m) (l m) msp
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_left_comm]
      exact mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg _)
    have h3 := (h0.add hW.near).congr (f₂ := fun m => Real.sqrt (n m) * (γ m - 1)) (fun m => by
      change _ - Real.sqrt (n m) * (r m - rc m) + Real.sqrt (n m) * (r m - rc m) = _
      ring)
    rwa [zero_add] at h3
  -- the solution of `eq:q` and its projection
  set q : ℕ → TState (Site d) h → ℝ := fun m => qz (P m) s (r m) 1 (t / n m) with hqdef
  set v : ℕ → ℝ := fun m => rowSum (l m) (q m) with hvdef
  set x : ℕ → ℝ := fun m => Real.sqrt (n m) * v m with hxdef
  have hproj : ∀ η : ℝ, 0 < η → ∃ Cp : ℝ, 0 < Cp ∧ ∀ᶠ m in atTop,
      0 ≤ v m ∧ (∀ T, |q m T - v m * V m T| ≤ Cp * (t / n m + v m ^ 2)) ∧
        |s * u * v m ^ 2 - t / n m - (γ m - 1) * v m| ≤ η * (t / n m + v m ^ 2) := by
    intro η hη
    obtain ⟨δp, ρp, zp, Cp, hδp, hρp, hzp, hCp, H⟩ := hPr h h1 lam hlam C₀ η hC₀ hη
    refine ⟨Cp, hCp, ?_⟩
    filter_upwards [hα4, hele δp hδp, hclose hr ρp hρp, hspecev, htn.eventually_le_const hzp]
      with m m4 md mr msp mz
    have K := H (Site d) (P m) (e m) (hstep m m4) md (r m) 1 mr ⟨by linarith, le_rfl⟩ (γ m)
      (V m) (l m) msp (t / n m) ⟨div_nonneg ht.le (Nat.cast_nonneg _), mz⟩
    exact ⟨K.1, K.2.1, K.2.2.2⟩
  have hsqrt : ∀ m, 1 ≤ n m → Real.sqrt (n m) ^ 2 = n m ∧ 0 < Real.sqrt (n m) ∧
      (0 : ℝ) < n m := fun m hm => by
    have : (0 : ℝ) < n m := by exact_mod_cast hm
    exact ⟨Real.sq_sqrt this.le, Real.sqrt_pos.2 this, this⟩
  have hx : Tendsto x atTop (𝓝 ((a + Real.sqrt (a ^ 2 + 4 * (s * u) * t)) / (2 * (s * u)))) := by
    refine tendsto_root (mul_pos hs0 hu0) ht hb fun η hη => ?_
    obtain ⟨Cp, -, H⟩ := hproj η hη
    filter_upwards [H, hn1] with m ⟨m0, _, m2⟩ m1
    obtain ⟨hq2, hq0, hnpos⟩ := hsqrt m m1
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) m0, ?_⟩
    have e1 : s * u * x m ^ 2 - t - Real.sqrt (n m) * (γ m - 1) * x m
        = n m * (s * u * v m ^ 2 - t / n m - (γ m - 1) * v m) := by
      have : (n m : ℝ) * (t / n m) = t := mul_div_cancel₀ _ hnpos.ne'
      simp only [hxdef]
      linear_combination (s * u * v m ^ 2 - (γ m - 1) * v m) * hq2 + this
    have e2 : η * (t + x m ^ 2) = n m * (η * (t / n m + v m ^ 2)) := by
      have : (n m : ℝ) * (t / n m) = t := mul_div_cancel₀ _ hnpos.ne'
      simp only [hxdef]
      linear_combination η * v m ^ 2 * hq2 - η * this
    rw [e1, e2, abs_mul, abs_of_pos hnpos]
    exact mul_le_mul_of_nonneg_left m2 hnpos.le
  set X := (a + Real.sqrt (a ^ 2 + 4 * (s * u) * t)) / (2 * (s * u)) with hXdef
  -- `ν₀`
  obtain ⟨Cn, hCn, hnu⟩ := nuZero_real hO h h1
  set ν : ℕ → (TState (Site d) h → ℝ) → ℝ := fun m f => nuZero (P m) s (r m) 1 f with hνdef
  have hWb : ∀ T : TState (Site d) h, |(Wfun T : ℝ)| ≤ 2 ^ h * 2 := fun T => by
    have h2 : (Wfun T : ℝ) = (frontier T : ℝ) := rfl
    rw [h2, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast frontier_le_two_pow T
  have hV : Tendsto (fun m => ν m (V m)) atTop (𝓝 u) := by
    have hW' : Tendsto (fun m => ν m (Wfun (G := Site d) (h := h))) atTop (𝓝 u) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨δn, ρn, hδn, hρn, H⟩ := hNu h h1 lam hlam (η / 2) (half_pos hη)
      filter_upwards [hα4, hele δn hδn, hclose hr ρn hρn] with m m4 md mr
      have K := H (Site d) (P m) (e m) (hstep m m4) md (r m) 1 mr ⟨by linarith, le_rfl⟩
      rw [Real.dist_eq]
      exact lt_of_le_of_lt K (half_lt_self hη)
    have h0 : Tendsto (fun m => ν m (V m) - ν m (Wfun (G := Site d) (h := h))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun m => Cn * (C₀ * e m)) atTop (𝓝 0) := by
        simpa using (he0.const_mul C₀).const_mul Cn
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
      filter_upwards [hα4, hspecev] with m m4 msp
      have K := hnu (Site d) (P m) (e m) (hstep m m4) s hsm (r m) (hW.density m) 1 hp1
        (V m) (Wfun (G := Site d) (h := h)) 1 (2 ^ h * 2) (C₀ * e m) hWb
        (fun T => by rw [one_mul]; exact msp.V_near T)
      rwa [one_mul, ← Real.norm_eq_abs] at K
    simpa using h0.add hW'
  have hνq : Tendsto (fun m => Real.sqrt (n m) * ν m (q m)) atTop (𝓝 (X * u)) := by
    have h0 : Tendsto (fun m => Real.sqrt (n m) * ν m (q m) - x m * ν m (V m)) atTop (𝓝 0) := by
      obtain ⟨Cp, hCp, H⟩ := hproj 1 one_pos
      have h2 : Tendsto (fun m => Cn * Cp * (t / Real.sqrt (n m) + x m * (x m / Real.sqrt (n m))))
          atTop (𝓝 0) := by
        simpa using ((hsq.const_div_atTop t).add (hx.mul (hx.div_atTop hsq))).const_mul (Cn * Cp)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
      filter_upwards [hα4, hspecev, H, hn1, hele 1 one_pos] with m m4 msp ⟨_, mq, _⟩ m1 me1
      obtain ⟨hq2, hq0, hnpos⟩ := hsqrt m m1
      have K := hnu (Site d) (P m) (e m) (hstep m m4) s hsm (r m) (hW.density m) 1 hp1
        (q m) (V m) (v m) (2 ^ h * 2 + C₀) (Cp * (t / n m + v m ^ 2))
        (fun T => by
          have h3 := (msp.V_near T).trans (mul_le_of_le_one_right hC₀.le me1)
          have h4 := hWb T
          rw [abs_le] at h3 h4 ⊢
          constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]) mq
      have e1 : Real.sqrt (n m) * ν m (q m) - x m * ν m (V m)
          = Real.sqrt (n m) * (ν m (q m) - v m * ν m (V m)) := by
        simp only [hxdef]
        ring
      have e2 : Cn * Cp * (t / Real.sqrt (n m) + x m * (x m / Real.sqrt (n m)))
          = Real.sqrt (n m) * (Cn * (Cp * (t / n m + v m ^ 2))) := by
        have h5 : t / Real.sqrt (n m) = Real.sqrt (n m) * (t / n m) := by
          rw [mul_div_assoc', div_eq_div_iff hq0.ne' hnpos.ne']
          linear_combination (-t) * hq2
        have h6 : x m * (x m / Real.sqrt (n m)) = Real.sqrt (n m) * v m ^ 2 := by
          simp only [hxdef]
          field_simp
        rw [h5, h6]
        ring
      rw [Real.norm_eq_abs, e1, e2, abs_mul, abs_of_pos hq0]
      exact mul_le_mul_of_nonneg_left K hq0.le
    simpa using h0.add (hx.mul hV)
  -- the tree with lookback `h`
  set T : ℕ → ℝ := fun m => ∫ ω, (1 - lapl (t / n m) (treeJ Set.univ h (rootZero ω)))
    ∂markLaw d lam (α m) (r m) with hTdef
  have htree : Tendsto (fun m => Real.sqrt (n m) * T m) atTop (𝓝 (X * u)) := by
    obtain ⟨αl, Cl, hαl, hCl, H⟩ := hL d hd lam hlam h h1
    have h0 : Tendsto (fun m => Real.sqrt (n m) * T m - Real.sqrt (n m) * ν m (q m))
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun m => Cl * (t / Real.sqrt (n m))) atTop (𝓝 0) := by
        simpa using (hsq.const_div_atTop t).const_mul Cl
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
      filter_upwards [hα4, hev αl hαl, hn1, htn.eventually_le_const one_pos] with m m4 ml m1 mz
      obtain ⟨hq2, hq0, hnpos⟩ := hsqrt m m1
      have := hprob m m4
      have hmass : (stepLaw d (α m)).real Set.univ = 1 := probReal_univ
      have hcond : condStep (α m) (Set.univ : Set (Site d)) = P m := by
        funext y
        simp [condStep, hPdef]
      have K := (H (α m) ml (r m) (hW.density m) Set.univ (by rw [hmass]; norm_num)).2
        (t / n m) ⟨div_pos ht hnpos, mz⟩
      rw [hmass, hcond] at K
      have h5 : Cl * (t / Real.sqrt (n m)) = Real.sqrt (n m) * (Cl * (t / n m)) := by
        have : t / Real.sqrt (n m) = Real.sqrt (n m) * (t / n m) := by
          rw [mul_div_assoc', div_eq_div_iff hq0.ne' hnpos.ne']
          linear_combination (-t) * hq2
        rw [this]
        ring
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hq0, abs_sub_comm, h5]
      exact mul_le_mul_of_nonneg_left K hq0.le
    simpa using h0.add hνq
  -- the particle system
  have hfin := transfer hCo hA hd hlam hk hh hW ht htree
  -- the limit
  have hlim : X * u = (a + Real.sqrt (a ^ 2 + 4 * s * u * t)) / (2 * s) := by
    rw [hXdef, show 4 * (s * u) * t = 4 * s * u * t by ring]
    field_simp
  rw [← hlim]
  exact hfin

end ArwLongrange.StageB
