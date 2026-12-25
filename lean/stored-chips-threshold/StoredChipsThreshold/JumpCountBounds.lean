import StoredChipsThreshold.LegalListSupremum
import StoredChipsThreshold.LegalWithStoredParticles
import PairedD1.Density.WalkMgf1

/-!
For `JumpCountEquation`: the jump counts grow with the input and the set, and they are at most those
of ordinary walks. A legal list of walks that store nothing is a legal list of the walk stacks, so
the jump counts of these walks are at most the odometer of the stacks, which has an exponential
moment and hence a finite mean.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred poissonInput)

namespace HeightStacks.Threshold

variable {d : ℕ}

/-! ### Monotonicity in the input and the set -/

theorem jumps_mono_set {B : ℕ} {V W : Finset (Site d)} {t t' : Site d → ℕ} (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) (hVW : V ⊆ W) (ht : t ≤ t') :
    jumps V t e b ≤ jumps W t' e b := by
  set w := jumps W t' e b with hw
  let u : Site d → ℕ∞ := fun x => if x ∈ V then w x else 0
  have huw : u ≤ w := fun x => by
    dsimp only [u]
    split_ifs
    exacts [le_rfl, zero_le]
  refine le_trans (jumps_le V t e b (u := u) fun x => ?_) huw
  by_cases hx : x ∈ V
  swap
  · unfold required
    rw [ite_eq_right hx]
    exact zero_le
  have hux : u x = w x := ite_eq_left hx
  rw [hux]
  conv_rhs => rw [hw, ← required_jumps W t' e b, ← hw]
  unfold required
  rw [ite_eq_left hx, ite_eq_left (hVW hx)]
  refine upto_mono _ (add_le_add (Nat.cast_le.2 (ht x)) ?_)
  exact (Finset.sum_le_sum fun y _ => upto_mono _ (huw y)).trans (Finset.sum_le_sum_of_subset hVW)

/-! ### Domination by ordinary walks -/

/-- Heights that require at most `n + B` jumps after `n` arrivals give at most the jumps of the
walks with `B` more particles at every site. -/
theorem jumps_le_walk {B : ℕ} (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) (hb : ∀ x n, needed (b x) n ≤ n + B) :
    jumps V t e b ≤ jumps V (fun x => t x + B) e (fun _ => store 0) := by
  set w := jumps V (fun x => t x + B) e (fun _ => store 0) with hw
  refine jumps_le V t e b fun x => ?_
  conv_rhs => rw [hw, ← required_jumps V (fun x => t x + B) e (fun _ => store 0), ← hw]
  unfold required
  split_ifs
  swap
  · exact le_rfl
  refine upto_le fun n hn => ?_
  have h1 : ((n + B : ℕ) : ℕ∞)
      ≤ ((t x + B : ℕ) : ℕ∞) + ∑ y ∈ V, upto (sentTo e y x) (w y) := by
    rw [Nat.cast_add, Nat.cast_add, add_right_comm]
    exact add_le_add hn le_rfl
  refine le_trans (Nat.cast_le.2 (?_ : needed (b x) n ≤ needed (store 0) (n + B))) (le_upto h1)
  rw [needed_store, Nat.sub_zero]
  exact hb x n

private lemma runList_ne_none (ω : Stacks d) (hω : ∀ x k, ω.2 x k ≠ none) (l : List (Site d))
    (x : Site d) : (runList d ω l).1 x ≠ none := by
  induction l using List.reverseRecOn generalizing x with
  | nil => exact Option.some_ne_none _
  | append_singleton l a ih =>
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (hω a ((runList d ω l).2 a))
    have harr : ∀ o : Option ℕ, arrive o ≠ none := fun o =>
      by cases o <;> exact Option.some_ne_none _
    rw [runList_snoc]
    change useInstr d a (ω.2 a ((runList d ω l).2 a)) (runList d ω l).1 x ≠ none
    rw [hp]
    simp only [useInstr]
    rw [Function.update_apply]
    split_ifs
    · exact harr _
    · rw [Function.update_apply]
      split_ifs
      exacts [Option.some_ne_none _, ih x]

/-- A list that is legal when nothing is stored is a legal list of the walk stacks. -/
theorem legal_walk (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d) (l : List (Site d)) :
    LegalList V t e (fun _ => store 0) l → Legal d V (t, fun y k => some (e y k)) l := by
  set ω : Stacks d := (t, fun y k => some (e y k)) with hω
  have hne : ∀ x k, ω.2 x k ≠ none := fun _ _ => Option.some_ne_none _
  induction l using List.reverseRecOn with
  | nil => exact fun _ k hk => absurd hk (Nat.not_lt_zero _)
  | append_singleton l a ih =>
    intro h
    obtain ⟨hl, ha, hc⟩ := legal_snoc.1 h
    have hL := ih hl
    rw [ArwDensity.legal_snoc]
    refine ⟨hL, ha, ?_⟩
    rw [needed_store, Nat.sub_zero] at hc
    have hcount := ArwPoint.count_add_jumpsOut V ω l hL a
    have hout : jumpsOut d ω a (l.count a) = l.count a := by
      unfold jumpsOut
      rw [Finset.filter_true_of_mem fun j _ => hne a j, Finset.card_range]
    have hto : ∀ y, jumpsTo d ω y a (l.count y) = sentTo e y a (l.count y) := fun y => by
      unfold jumpsTo sentTo
      refine congrArg Finset.card (Finset.filter_congr fun k _ => ?_)
      simp only [hω, Option.some.injEq, exists_eq_left']
    have hsum : ∑ y ∈ Finset.univ.image (nbr a), sentTo e y a (l.count y)
        = deliver V e (fun y => l.count y) a := by
      unfold deliver
      rw [Finset.sum_subset (Finset.subset_union_left (s₂ := V)) fun y _ hy => ?_]
      · refine (Finset.sum_subset Finset.subset_union_right fun y _ hy => ?_).symm
        rw [List.count_eq_zero.2 fun hm => hy (ArwPoint.legal_mem hL y hm)]
        rfl
      · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k _ hk => hy ?_)
        refine Finset.mem_image.2 ⟨((e y k).1, !(e y k).2), Finset.mem_univ _, ?_⟩
        rw [← hk, ArwPoint.nbr_back]
    rw [hout, Finset.sum_congr rfl fun y _ => hto y, hsum] at hcount
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 (runList_ne_none ω hne l a)
    rw [hn] at hcount ⊢
    change n + l.count a = t a + _ at hcount
    change 0 < n
    omega

/-- The walks of the jump count make at most the jumps of the odometer of the walk stacks. -/
theorem jumps_walk_le_odo (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d) (x : Site d) :
    jumps V t e (fun _ => store 0) x ≤ ArwPoint.walkOdo d V t e x := by
  obtain ⟨L, hL, -, hsup⟩ := exists_legal_seq_jumps V t e fun _ => store 0
  rw [hsup x]
  exact iSup_le fun k => le_iSup₂ (f := fun (l : List (Site d))
    (_ : Legal d V (t, fun y k => some (e y k)) l) => (l.count x : ℕ∞))
    (L k) (legal_walk V t e (L k) (hL k))

private lemma arrowMeasure_eq [NeZero d] : ArwPoint.arrowMeasure d = dirLaw d := by
  have h : ArwPoint.arrowLaw d = (PMF.uniformOfFintype (Fin d × Bool)).toMeasure := by
    refine (Measure.ext_of_singleton fun p => ?_).symm
    have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
    have hsing : ArwPoint.arrowLaw d {p} = ENNReal.ofReal (1 / (2 * d)) := by
      unfold ArwPoint.arrowLaw
      rw [Measure.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single p]
      · simp
      · intro q _ hq
        simp [hq]
      · simp
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p), hsing,
      PMF.uniformOfFintype_apply, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, mul_comm, ENNReal.ofReal_ofNat]
  unfold ArwPoint.arrowMeasure dirLaw
  rw [h]

/-- The odometer of the walk stacks has a finite mean. -/
theorem lintegral_walkOdo_lt_top [NeZero d] (V : Finset (Site d)) (h : Site d → ℕ) (j : V) :
    ∫⁻ e, ENat.toENNReal (ArwPoint.walkOdo d V h e j) ∂dirLaw d < ⊤ := by
  set g := greenAt d V j j with hg
  set c : ℝ := 1 / (|g| + 1) with hc
  have hg1 : 0 < |g| + 1 := by positivity
  have hc0 : 0 < c := one_div_pos.2 hg1
  set θ := Real.log (1 + c) with hθ
  have hθ0 : 0 < θ := Real.log_pos (by linarith)
  have hexp : Real.exp θ - 1 = c := by
    rw [hθ, Real.exp_log (by linarith), add_sub_cancel_left]
  have hsmall : (g - 1) * (Real.exp θ - 1) < 1 := by
    rw [hexp, hc, mul_one_div, div_lt_one hg1]
    linarith [le_abs_self g]
  obtain ⟨hfin, hmgf⟩ := ArwPoint.walkMgf_anyDim V h j θ hsmall
  rw [arrowMeasure_eq] at hfin hmgf
  have hpt : ∀ᵐ e ∂dirLaw d, ENat.toENNReal (ArwPoint.walkOdo d V h e j)
      ≤ ENNReal.ofReal (1 / θ)
        * ENNReal.ofReal (Real.exp (θ * ((ArwPoint.walkOdo d V h e j).toNat : ℝ))) := by
    filter_upwards [hfin] with e he
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 he
    rw [← hn, ENat.toNat_natCast, ← ENNReal.ofReal_mul (one_div_pos.2 hθ0).le]
    change (n : ℝ≥0∞) ≤ _
    rw [← ENNReal.ofReal_natCast n]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hθ0, mul_comm]
    linarith [Real.add_one_le_exp (θ * (n : ℝ))]
  refine (lintegral_mono_ae hpt).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hmgf.trans_lt ENNReal.ofReal_lt_top)

end HeightStacks.Threshold
