/-
The odometer of a finite set is almost surely finite: the walks in a cube containing the set make
finitely many steps, and they dominate the activated walk.
-/
import ArwPoint.PiecesB
import ArwPoint.CapStab
import ArwPoint.GreenBox
import ArwPoint.Toppling

open Filter MeasureTheory ArwMonotonicity ArwDensity ArwStacks
open scoped ENNReal Topology

namespace ArwPoint

variable {d : ℕ}

/-- The odometer of a set is at most that of a larger set. -/
lemma odoV_mono {V W : Finset (Site d)} (h : V ⊆ W) (ω : Stacks d) (x : Site d) :
    odoV d V ω x ≤ odoV d W ω x :=
  iSup₂_le fun l hl => le_iSup₂_of_le l (fun k hk => ⟨h (hl k hk).1, (hl k hk).2⟩) le_rfl

lemma gBound_pos (d : ℕ) {m : ℕ} (hm : 1 ≤ m) : 0 < gBound d m := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold gBound
  split_ifs
  · linarith
  · exact Real.log_pos (by linarith)

/-- The walks in a cube take finitely many steps at every point, almost surely. -/
private lemma ae_walk_finite [NeZero d] (hwc : WalkConc) (hd : 1 ≤ d) (m : ℕ) (hm : 1 ≤ m)
    (z : Site d) (h : Site d → ℕ) (j : ArwDensity.shift d z (cube d m)) :
    ∀ᵐ a ∂arrowMeasure d, walkOdo d (ArwDensity.shift d z (cube d m)) h a j ≠ ⊤ := by
  obtain ⟨c, hc, hW⟩ := hwc d hd
  set w := meanVisits d (ArwDensity.shift d z (cube d m)) h j with hw
  set L := gBound d m with hL
  have hL0 : 0 < L := gBound_pos d hm
  set r := c / (2 * L) with hr
  have hr0 : 0 < r := div_pos hc (mul_pos two_pos hL0)
  have h1 : ∀ᶠ t : ℝ in atTop,
      arrowMeasure d {a | walkOdo d (ArwDensity.shift d z (cube d m)) h a j = ⊤}
        ≤ ENNReal.ofReal (2 * Real.exp (-r * t)) := by
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (|w| + 1)] with t ht htw
    have hwt : 0 < w + t := by linarith [neg_abs_le w]
    have h2t : w + t ≤ 2 * t := by linarith [le_abs_self w]
    refine (measure_mono ?_).trans ((hW m hm z h j t ht).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two)))
    · intro a ha n hn
      rw [Set.mem_ofPred_eq, hn] at ha
      exact absurd ha (ENat.natCast_ne_top n)
    · rw [← hw, ← hL, neg_mul, neg_div, neg_mul, neg_le_neg_iff, hr, div_mul_eq_mul_div,
        div_le_div_iff₀ (mul_pos two_pos hL0) (mul_pos hL0 hwt)]
      have h3 := mul_le_mul_of_nonneg_left h2t (mul_pos (mul_pos hc ht) hL0).le
      linarith
  have h2 : Tendsto (fun t : ℝ => ENNReal.ofReal (2 * Real.exp (-r * t))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero, ← mul_zero (2 : ℝ)]
    exact ENNReal.tendsto_ofReal ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hr0))).const_mul 2)
  refine ae_iff.2 ?_
  simp only [ne_eq, not_not]
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto h2 h1)

theorem BoxFinite_holds : BoxFinite := by
  intro hwc hdom hpush d _ hd lam hlam V h
  obtain ⟨hm, hmap⟩ := hpush d lam hlam
  set M := V.sup supNorm with hM
  set Q := ArwDensity.shift d (fun _ => -(M : ℤ)) (cube d (2 * M + 1)) with hQ
  have hVQ : V ⊆ Q := fun x hx =>
    box_subset_shift M ((mem_box_iff_supNorm _ _).2 (Finset.le_sup hx))
  have hw : ∀ᵐ ins ∂instrMeasure d lam, ∀ j : Q,
      walkOdo d Q h ((arwModel d lam).arrow ins) j ≠ ⊤ := by
    refine ae_all_iff.2 fun j => ?_
    have h1 := ae_walk_finite hwc hd (2 * M + 1) (by omega) (fun _ => -(M : ℤ)) h j
    rw [← hmap] at h1
    exact ae_of_ae_map hm.aemeasurable h1
  filter_upwards [hw, ae_infinite_jumps hd hlam] with ins hw hinf
  refine ⟨hinf, fun x => ?_⟩
  by_cases hx : x ∈ Q
  · refine ne_top_of_le_ne_top (fun htop => ?_) (odoV_mono hVQ _ x)
    have hle := hdom d lam Q h ins (fun y _ => hinf y) x
    have e : (arwModel d lam).jumps Q h ins x = ⊤ := ite_eq_left htop
    rw [e] at hle
    exact hw ⟨x, hx⟩ (top_le_iff.1 hle)
  · rw [odoV_eq_zero_of_notMem (h, ins) fun h => hx (hVQ h)]
    exact ENat.zero_ne_top

end ArwPoint
