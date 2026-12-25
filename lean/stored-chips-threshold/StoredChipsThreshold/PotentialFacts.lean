import StoredChipsThreshold.Claims
import StoredChipsThreshold.JumpCountFacts
import StoredChips.MarkovProperty
import ArwStacks.GreenBasic

/-!
Facts that `StationaryFromStored`, `LargeJumpCounts` and `SmallCubeAverages` use: the potential is
linear and monotone, bounds for `g_m`, ordinary walks are almost surely finite, and chains from the
height `0` almost surely start there and rise by at most `1`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule State Heights)

namespace HeightStacks.Threshold.LargeJumps

variable {d : ℕ} {R : Rule}

instance (h : Fin (R.B + 1)) : IsProbabilityMeasure (chainLaw R h) := by
  unfold chainLaw
  infer_instance

instance [NeZero d] : IsProbabilityMeasure (dirLaw d) := by
  unfold dirLaw
  infer_instance

instance (x0 : Site d → Fin (R.B + 1)) : IsProbabilityMeasure (heightLaw R d x0) := by
  unfold heightLaw
  infer_instance

/-! ### The potential -/

lemma gpot_eq_sum' (V : Finset (Site d)) (f : Site d → ℝ) {x : Site d} (hx : x ∈ V) :
    gpot V f x = ∑ j : V, greenMat d V ⟨x, hx⟩ j * f j := by
  rw [gpot, ext0, dite_eq_left hx]
  rfl

lemma gBound_pos [NeZero d] {m : ℕ} (hm : 1 ≤ m) : 0 < gBound d m := by
  unfold gBound
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  split_ifs
  · linarith
  · exact Real.log_pos (by linarith)

lemma log_two_le_gBound [NeZero d] {m : ℕ} (hm : 1 ≤ m) : Real.log 2 ≤ gBound d m := by
  unfold gBound
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  split_ifs
  · have := Real.log_two_lt_d9
    linarith
  · exact Real.log_le_log two_pos (by linarith)

lemma greenMat_nonneg_cube [NeZero d] {m : ℕ} (hm : 1 ≤ m) (z : Site d)
    (i j : shift d z (cube d m)) : 0 ≤ greenMat d (shift d z (cube d m)) i j := by
  obtain ⟨C, -, h⟩ := GreenBasicAll_holds d (Nat.one_le_iff_ne_zero.2 (NeZero.ne d))
  exact ((h m hm z _ subset_rfl).2 i j).1

lemma gpot_mono [NeZero d] {m : ℕ} (hm : 1 ≤ m) (z : Site d) {f g : Site d → ℝ}
    (hfg : ∀ y, f y ≤ g y) {x : Site d} (hx : x ∈ shift d z (cube d m)) :
    gpot (shift d z (cube d m)) f x ≤ gpot (shift d z (cube d m)) g x := by
  rw [gpot_eq_sum' _ _ hx, gpot_eq_sum' _ _ hx]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hfg _) (greenMat_nonneg_cube hm z _ j)

lemma gpot_div (V : Finset (Site d)) (f : Site d → ℝ) {x : Site d} (hx : x ∈ V) (a : ℝ) :
    gpot V (fun y => f y / a) x = gpot V f x / a := by
  rw [gpot_eq_sum' _ _ hx, gpot_eq_sum' _ _ hx, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma gpot_nonneg [NeZero d] {m : ℕ} (hm : 1 ≤ m) (z : Site d) (h : Site d → ℕ) {x : Site d}
    (hx : x ∈ shift d z (cube d m)) :
    0 ≤ gpot (shift d z (cube d m)) (fun y => (h y : ℝ)) x := by
  rw [gpot_eq_sum' _ _ hx]
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (greenMat_nonneg_cube hm z _ j) (Nat.cast_nonneg _)

/-! ### Ordinary walks are finite -/

/-- The estimate (walk) for large deviations shows that the visits are almost surely finite. -/
lemma ae_walk_ne_top (h10 : VisitDeviation) [NeZero d] {m : ℕ} (hm : 1 ≤ m) (z : Site d)
    (s : Site d → ℕ) {x : Site d} (hx : x ∈ shift d z (cube d m)) :
    dirLaw d {e | walkVisits (shift d z (cube d m)) s e x = ⊤} = 0 := by
  obtain ⟨c, hc, h⟩ := h10 d
  have hg : 0 < gBound d m := gBound_pos hm
  set w := gpot (shift d z (cube d m)) (fun y => (s y : ℝ)) x with hw
  have hw0 : 0 ≤ w := gpot_nonneg hm z s hx
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * Real.exp (-(c / (2 * gBound d m) * n))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => c / (2 * gBound d m) * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (div_pos hc (by linarith)) tendsto_natCast_atTop_atTop
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 2
    rw [mul_zero] at h2
    have h3 := ENNReal.tendsto_ofReal h2
    rwa [ENNReal.ofReal_zero] at h3
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  filter_upwards [eventually_ge_atTop (⌈w⌉₊ + 1)] with n hn
  have hn' : w + 1 ≤ n := by
    have : ((⌈w⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this
    linarith [Nat.le_ceil w]
  have hn0 : (0 : ℝ) < n := by linarith
  refine le_trans (measure_mono fun e (he : walkVisits (shift d z (cube d m)) s e x = ⊤) => ?_)
    ((h m hm z s x hx n hn0).trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro ⟨r, hr, -⟩
    rw [he] at hr
    exact ENat.natCast_ne_top r hr.symm
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) zero_le_two
    rw [← hw]
    have hden : 0 < gBound d m * (w + n) := mul_pos hg (by linarith)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) hden]
    have h1 : c * (n : ℝ) * (gBound d m * (w + n)) ≤ c * n * (gBound d m * (2 * n)) := by
      have : w + (n : ℝ) ≤ 2 * n := by linarith
      gcongr
    calc c * (n : ℝ) * (gBound d m * (w + n)) ≤ c * n * (gBound d m * (2 * n)) := h1
      _ = c * (n : ℝ) ^ 2 * (2 * gBound d m) := by ring

/-! ### The chains from the height `0` -/

lemma ae_chain (h : Fin (R.B + 1)) :
    ∀ᵐ c ∂chainLaw R h, c 0 = h ∧ ∀ n, R.K (c n) (c (n + 1)) ≠ 0 := by
  have key : ∀ n : ℕ, ∀ᵐ c ∂chainLaw R h, c 0 = h ∧ ∀ j < n, R.K (c j) (c (j + 1)) ≠ 0 := by
    intro n
    rw [ae_iff]
    let ext : (Fin (n + 1) → Fin (R.B + 1)) → ℕ → Fin (R.B + 1) := fun v j =>
      if hj : j < n + 1 then v ⟨j, hj⟩ else h
    let bad : Set (Fin (n + 1) → Fin (R.B + 1)) :=
      {v | ¬ (ext v 0 = h ∧ ∀ j < n, R.K (ext v j) (ext v (j + 1)) ≠ 0)}
    refine measure_mono_null (t := ⋃ v ∈ bad, initialCylinder n (ext v)) (fun c hc => ?_) ?_
    · have hagree : ∀ j ≤ n, c j = ext (fun i => c i) j := fun j hj => by
        simp only [ext, dite_eq_left (Nat.lt_succ_of_le hj)]
      refine Set.mem_biUnion (x := fun i : Fin (n + 1) => c i) ?_ hagree
      intro ⟨h0, hstep⟩
      refine hc ⟨(hagree 0 (Nat.zero_le _)).trans h0, fun j hj => ?_⟩
      rw [hagree j hj.le, hagree (j + 1) hj]
      exact hstep j hj
    · refine (measure_biUnion_null_iff (Set.to_countable _)).2 fun v hv => ?_
      rw [chainLaw_initialCylinder]
      by_cases h0 : ext v 0 = h
      · have : ∃ j < n, R.K (ext v j) (ext v (j + 1)) = 0 := by
          by_contra hne
          exact hv ⟨h0, fun j hj h' => hne ⟨j, hj, h'⟩⟩
        obtain ⟨j, hj, hj0⟩ := this
        rw [Finset.prod_eq_zero (Finset.mem_range.2 hj) hj0, mul_zero]
      · rw [ite_eq_right h0, zero_mul]
  filter_upwards [ae_all_iff.2 key] with c hc
  exact ⟨(hc 0).1, fun n => (hc (n + 1)).2 n (Nat.lt_succ_self n)⟩

lemma ae_fromZero [NeZero d] :
    ∀ᵐ ω ∂stackLaw R d (fun _ => 0), FromZero ω.2 := by
  have h1 : ∀ᵐ b ∂heightLaw R d (fun _ => 0), FromZero b := by
    have hx : ∀ x : Site d, ∀ᵐ b ∂heightLaw R d (fun _ => 0),
        b x 0 = 0 ∧ ∀ n, (b x (n + 1) : ℕ) ≤ (b x n : ℕ) + 1 := by
      intro x
      have hmp : MeasurePreserving (fun b : HtSt R d => b x) (heightLaw R d fun _ => 0)
          (chainLaw R 0) := by
        exact measurePreserving_eval_infinitePi (fun _ : Site d => chainLaw R (0 : Fin (R.B + 1))) x
      have h2 : ∀ᵐ c ∂chainLaw R (0 : Fin (R.B + 1)),
          c 0 = 0 ∧ ∀ n, (c (n + 1) : ℕ) ≤ (c n : ℕ) + 1 := by
        filter_upwards [ae_chain (R := R) 0] with c hc
        exact ⟨hc.1, fun n => R.jump _ _ (hc.2 n)⟩
      rw [← hmp.map_eq] at h2
      exact ae_of_ae_map hmp.measurable.aemeasurable h2
    exact ae_all_iff.2 hx
  exact Measure.quasiMeasurePreserving_snd.ae h1

end HeightStacks.Threshold.LargeJumps
