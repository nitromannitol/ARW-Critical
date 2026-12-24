/-
The mean change of one translate of the test under the forced jump, on a set of histories of the
drive, is at most the mean reward of one further particle (lower.tex, l.709).

The drive preserves the law and turns the set into an event of the backward addition, which reads
no letter of positive index. So the forced jumps through the letters may still be averaged on it,
and the forced jumps are at most those of the ordinary addition. No Markov property at a random
time is used.
-/
import Hyperuniformity.MeanUpper
import Hyperuniformity.ShiftedTest
import ArwStacks.GreenBasic
import ArwStacks.GreenFreeAll

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical

open ArwStacks ArwMonotonicity ArwDensity

namespace ArwLower

section Past
variable (S : Sys)

/-- The backward addition of `-t` makes no jump at `i`. -/
private def past (i : S.V) (t : S.V → ℕ) : Set (Env S.A) :=
  {ω | S.net.zL ω (fun j => -(t j : ℤ)) i = 0}

private lemma stat_bits (hShared : SharedUsed) : Stationary (iidBits S.s) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hBit, -, -⟩ :=
    hShared.1 S (iidBits S.s)
  exact hBit.1 S.s

private lemma measurableSet_past (hShared : SharedUsed) (i : S.V) (t : S.V → ℕ) :
    MeasurableSet (past S i t) := by
  have hA := (hShared.1 S (iidBits S.s)).1
  exact ((measurable_pi_apply i).comp (hA.2.2.2.1 fun j => -(t j : ℤ)))
    (measurableSet_singleton 0)

/-- The backward addition is the least nonpositive supersolution. -/
lemma ae_back_nonpos (hShared : SharedUsed) (hRest : RestUsed) (t : S.V → ℕ) :
    ∀ᵐ ω ∂S.law,
      let z := S.net.zL ω (fun j => -(t j : ℤ))
      z ≤ 0 ∧ (fun j => -(t j : ℤ)) ≤ S.net.H ω z ∧
        ∀ w : S.V → ℤ, w ≤ 0 → (fun j => -(t j : ℤ)) ≤ S.net.H ω w → z ≤ w := by
  obtain ⟨-, -, -, -, -, -, hGB, -⟩ := hRest S (iidBits S.s)
  filter_upwards [hGB (stat_bits S hShared) S.transient] with ω hω
  obtain ⟨hz, hg⟩ := hω t
  set z := S.net.zL ω (fun j => -(t j : ℤ)) with hzdef
  have hback : (fun i => -(((-(z i)).toNat : ℕ) : ℤ)) = z := by
    funext j
    have : z j ≤ 0 := hz j
    omega
  refine ⟨hz, fun j => ?_, fun w hw hsup j => ?_⟩
  · have h := hg.1 j
    dsimp only at h
    rw [hback] at h
    have : z j ≤ 0 := hz j
    simp only [Net.H, Pi.sub_apply]
    omega
  · have hback' : (fun i => -(((-(w i)).toNat : ℕ) : ℤ)) = w := by
      funext k
      have : w k ≤ 0 := hw k
      omega
    have hmem : (fun i => (-(w i)).toNat) ∈
        {a : S.V → ℕ | ∀ j, (a j : ℤ) ≤ t j - S.net.arr ω.1 (dL ω.2 fun i => -(a i : ℤ)) j} := by
      intro k
      have h := hsup k
      have : w k ≤ 0 := hw k
      dsimp only
      rw [hback']
      simp only [Net.H, Pi.sub_apply] at h
      omega
    have h := hg.2 hmem j
    have h1 : z j ≤ 0 := hz j
    have h2 : w j ≤ 0 := hw j
    have e : ((-(w j)).toNat : ℤ) ≤ ((-(z j)).toNat : ℤ) := Int.ofNat_le.2 h
    rw [Int.toNat_of_nonneg (neg_nonneg.2 h2), Int.toNat_of_nonneg (neg_nonneg.2 h1)] at e
    exact neg_le_neg_iff.1 e

/-- The event of the backward addition does not read a letter of positive index. -/
private lemma past_redraw (hShared : SharedUsed) (hRest : RestUsed) (i l : S.V) (t : S.V → ℕ)
    (m : ℤ) (hm : 0 < m) :
    ∀ᵐ q ∂(S.net.p l).toMeasure.prod S.law,
      (redrawLetter l m q ∈ past S i t ↔ q.2 ∈ past S i t) := by
  have hst := stat_bits S hShared
  have := hst.prob
  have : IsZeroOrProbabilityMeasure S.law := by unfold Sys.law Net.lawG; infer_instance
  have hA := (hShared.1 S (iidBits S.s)).1
  have h1 := ae_back_nonpos S hShared hRest t
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := (S.net.p l).toMeasure)
    (ν := S.law)).ae h1
  have h3 := (redraw_preserving_cond S.net (iidBits S.s) hA.2.1 l m hm).quasiMeasurePreserving.ae h1
  filter_upwards [h2, h3] with q hq hq'
  obtain ⟨a, ω⟩ := q
  have hH : ∀ w : S.V → ℤ, w ≤ 0 → S.net.H (redrawLetter l m (a, ω)) w = S.net.H ω w := by
    intro w hw
    have hd : dL ω.2 w ≤ 0 := sub_nonpos.2 (Compare.dep_mono _ hw)
    exact congrArg (w - ·) (arr_redraw_nonpos S.net l m hm a ω _ hd)
  obtain ⟨hz, hs, hl⟩ := hq
  obtain ⟨hz', hs', hl'⟩ := hq'
  have e : S.net.zL (redrawLetter l m (a, ω)) (fun j => -(t j : ℤ))
      = S.net.zL ω (fun j => -(t j : ℤ)) :=
    le_antisymm (hl' _ hz (by rw [hH _ hz]; exact hs))
      (hl _ hz' (by rw [← hH _ hz']; exact hs'))
  change (S.net.zL (redrawLetter l m (a, ω)) _ i = 0) ↔ S.net.zL ω _ i = 0
  rw [e]

lemma drive_preserving (hShared : SharedUsed) (hRest : RestUsed) (t : S.V → ℤ) :
    MeasurePreserving (S.net.U t) S.law S.law := by
  have hst := stat_bits S hShared
  obtain ⟨hA, -, hSh, -⟩ := hShared.1 S (iidBits S.s)
  obtain ⟨-, -, -, hAP, -⟩ := hRest S (iidBits S.s)
  refine ⟨?_, hAP hst S.transient t⟩
  have h : Measurable fun p : Env S.A × (S.V → ℤ) => T p.1 p.2 :=
    measurable_from_prod_countable_left (f := fun p : Env S.A × (S.V → ℤ) => T p.1 p.2)
      fun z => ((hSh hst).2 z).measurable
  exact h.comp (measurable_id.prodMk (hA.2.2.2.1 t))

/-- After the drive, the backward addition undoes it. -/
lemma ae_drive_undone (hShared : SharedUsed) (hRest : RestUsed) (t : S.V → ℤ) :
    ∀ᵐ ω ∂S.law, S.net.zL (S.net.U t ω) (-t) = -S.net.zL ω t := by
  have hst := stat_bits S hShared
  obtain ⟨hA, -⟩ := hShared.1 S (iidBits S.s)
  obtain ⟨-, hZ, -, -, hAC, -⟩ := hRest S (iidBits S.s)
  have hG : ∀ᵐ ω ∂S.law, ω ∈ S.net.Gev := ae_cond_mem hA.2.1
  filter_upwards [hAC hst S.transient, hG] with ω hω hg
  have h0 : S.net.zL ω 0 = 0 := by
    have h : ∃ z, IsLeast {z | (0 : S.V → ℤ) ≤ S.net.H ω z} z := ⟨0, hZ ω hg⟩
    unfold Net.zL least
    rw [dite_eq_left h]
    exact h.choose_spec.unique (hZ ω hg)
  have h := (hω t (-t)).2
  rw [add_neg_cancel, h0] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- On a set of histories of the drive, the mean change of a test under the forced jump is at most
the mean number of jumps of one further particle, weighted by a bound on `v - P v`. -/
private lemma reward_on (hShared : SharedUsed) (hRest : RestUsed) (i : S.V) (t : S.V → ℕ)
    (h : S.V → ℤ) (hh : h = fun j => (t j : ℤ)) (v c : S.V → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hv : ∀ j, v j - ∑ k, S.net.P j k * v k ≤ c j) :
    let g : Env S.A → ℝ := fun ω =>
      ∑ j, c j * (dL ω.2 (S.net.zL ω (Pi.single i 1)) j : ℝ)
    ∫ ω in {ω | S.net.zL ω h i = 0},
        (∑ j, v j * Sys.num (bits0 (S.net.U h ω) j))
          - (∑ j, v j * Sys.num (S.forcedBits i (S.net.U h ω) j)) ∂S.law
      ≤ ∫ ω in {ω | S.net.zL ω h i = 0}, g (S.net.U h ω) ∂S.law := by
  intro g
  have hst := stat_bits S hShared
  have hU := drive_preserving S hShared hRest h
  have hE'm := measurableSet_past S hShared i t
  have hneg : (fun j => -(t j : ℤ)) = -h := by
    subst hh
    rfl
  have hEE : {ω | S.net.zL ω h i = 0} =ᵐ[S.law] S.net.U h ⁻¹' past S i t := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [ae_drive_undone S hShared hRest h] with ω hω
    change S.net.zL ω h i = 0 ↔ S.net.zL (S.net.U h ω) (fun j => -(t j : ℤ)) i = 0
    rw [hneg, hω, Pi.neg_apply, neg_eq_zero]
  have move : ∀ f : Env S.A → ℝ, AEStronglyMeasurable f S.law →
      ∫ ω in {ω | S.net.zL ω h i = 0}, f (S.net.U h ω) ∂S.law
        = ∫ ω in past S i t, f ω ∂S.law := by
    intro f hf
    have hf' : AEStronglyMeasurable f (Measure.map (S.net.U h) S.law) := by rwa [hU.map_eq]
    rw [setIntegral_congr_set hEE, ← setIntegral_map hE'm hf' hU.aemeasurable, hU.map_eq]
  have hred := fun l m hm => past_redraw S hShared hRest i l t m hm
  have hF := fun E hEm hE => integral_forced_reward_on hShared hRest S i v E hEm hE
  have hf : Integrable (fun ω => (∑ j, v j * Sys.num (bits0 ω j))
      - (∑ j, v j * Sys.num (S.forcedBits i ω j))) S.law := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      (hF Set.univ MeasurableSet.univ fun _ _ _ => by simp).1
  have hN : ∀ j, Integrable (fun ω => (dL ω.2 (S.net.zL ω (Pi.single i 1)) j : ℝ)) S.law := by
    intro j
    obtain ⟨-, -, hMJ, -⟩ := hRest S (iidBits S.s)
    exact (hMJ hst S.transient (Pi.single i 1) j).1
  have hg : Integrable g S.law := integrable_finsetSum _ fun j _ => (hN j).const_mul _
  rw [move _ hf.aestronglyMeasurable, move g hg.aestronglyMeasurable,
    (hF _ hE'm hred).2]
  simp only [g]
  rw [integral_finsetSum _ fun j _ => ((hN j).const_mul (c j)).restrict]
  refine Finset.sum_le_sum fun j _ => ?_
  have hW : ∀ᵐ ω ∂S.law, 0 ≤ (S.W i j ω : ℝ) ∧
      (S.W i j ω : ℝ) ≤ (dL ω.2 (S.net.zL ω (Pi.single i 1)) j : ℝ) := by
    filter_upwards [ae_forced_addition hShared hRest S i] with ω hω
    exact ⟨by exact_mod_cast (hω.1 j).1, by exact_mod_cast (hω.1 j).2⟩
  have h0 : 0 ≤ ∫ ω in past S i t, (S.W i j ω : ℝ) ∂S.law :=
    integral_nonneg_of_ae (ae_restrict_of_ae (hW.mono fun ω h => h.1))
  have h1 : ∫ ω in past S i t, (S.W i j ω : ℝ) ∂S.law
      ≤ ∫ ω in past S i t, (dL ω.2 (S.net.zL ω (Pi.single i 1)) j : ℝ) ∂S.law :=
    integral_mono_ae (mean_W hShared hRest S i j).1.restrict (hN j).restrict
      (ae_restrict_of_ae (hW.mono fun ω h => h.2))
  rw [integral_const_mul, mul_comm (c j)]
  exact (mul_le_mul_of_nonneg_left (hv j) h0).trans (mul_le_mul_of_nonneg_right h1 (hc j))

end Past
/-! ### The walk on a finite set -/
/-- The signed counts of the single letters sum to the number of letters read. -/
private lemma sum_count_letters {α : Type*} [Fintype α] [DecidableEq α] (s : ℤ → α) (n : ℕ) :
    (∑ a, ArwStacks.count s {a} n = n) ∧ ∀ a, 0 ≤ ArwStacks.count s {a} n := by
  induction n with
  | zero => simp [ArwStacks.count]
  | succ n ih =>
    refine ⟨?_, fun a => ?_⟩
    · simp only [Nat.cast_succ, Compare.count_succ, Finset.sum_add_distrib, ih.1,
        Set.mem_singleton_iff, Finset.sum_ite_eq, Finset.mem_univ, ite_eq_left]
    · rw [Nat.cast_succ, Compare.count_succ]
      have := ih.2 a
      split_ifs <;> omega

/-- The reward of the cube counts the jumps from the sites of the cube. -/
private lemma gridReward_cube (d L : ℕ) (hL : 0 < L) (V : Finset (Site d)) (y : Site d)
    (ω : Env fun _ : V => Fin d × Bool) (z : V → ℤ) (hz : ∀ j, 0 ≤ dL ω.2 z j) :
    gridReward d V (cubeReward d L V y) ω z
      = ENNReal.ofReal (∑ j : V,
          (if (j : Site d) - y ∈ cube d L then ((L : ℝ) ^ 2)⁻¹ else 0) * (dL ω.2 z j : ℝ)) := by
  have hnn : ∀ j : V, (0 : ℝ)
      ≤ (if (j : Site d) - y ∈ cube d L then ((L : ℝ) ^ 2)⁻¹ else 0) * (dL ω.2 z j : ℝ) :=
    fun j => mul_nonneg (by split_ifs <;> positivity) (by exact_mod_cast hz j)
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hnn j]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hz j)
  have hs := sum_count_letters (ω.1 j) n
  have hcount : ∑ a, ((outCount ω z j a).toNat : ℝ≥0∞) = (n : ℝ≥0∞) := by
    rw [← Nat.cast_sum]
    congr 1
    have h : ((∑ a, (outCount ω z j a).toNat : ℕ) : ℤ) = (n : ℤ) := by
      rw [Nat.cast_sum, ← hs.1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [outCount, hn, Int.toNat_of_nonneg (hs.2 a)]
    exact_mod_cast h
  unfold cubeReward
  rw [← Finset.mul_sum, hcount, hn, Int.cast_natCast]
  split_ifs with hj
  · have h2 : (0 : ℝ) < (L : ℝ) ^ 2 := by
      have : (0 : ℝ) < L := by exact_mod_cast hL
      positivity
    rw [ENNReal.ofReal_mul (inv_nonneg.2 h2.le), ENNReal.ofReal_inv_of_pos h2,
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_natCast]
  · simp

/-- `ResponseByReward`, from the bounds of the shifted test. -/
private lemma reward_of_shifted (hR1 : ShiftedTest) (hShared : SharedUsed) (hRest : RestUsed) :
    ResponseByReward := by
  intro d _ hd lam hlam K hK L hL
  obtain ⟨⟨C, hphi⟩, hlap⟩ := hR1 d hd K hK
  refine ⟨box d ((K + 3) * L), fun V hV i _ y hy k => ?_⟩
  intro h
  let S : Sys := gridSys d V lam hlam
  let t : V → ℕ := fun j => if (j : Site d) = far d L then k else 0
  let v : V → ℝ := fun j => phi d K L ((j : Site d) - y)
  let c : V → ℝ := fun j => if (j : Site d) - y ∈ cube d L then ((L : ℝ) ^ 2)⁻¹ else 0
  have hc : ∀ j : V, 0 ≤ c j := fun j => by
    simp only [c]
    split_ifs <;> positivity
  have hP : S.net.P = walk d V := hShared.2.1 d V
  have hv : ∀ j : V, v j - ∑ l, S.net.P j l * v l ≤ c j := by
    intro j
    obtain ⟨h1, h2, -⟩ := hlap L hL y hy V hV
    have e : ∑ l, S.net.P j l * v l = (walk d V).mulVec v j := by
      rw [hP]
      rfl
    rw [e]
    by_cases hj : ((j : V) : Site d) - y ∈ box d (K * L)
    · exact (h1 j hj).le
    · have hv0 : v j = 0 := h2 j hj
      have hsum : 0 ≤ (walk d V).mulVec v j := by
        refine Finset.sum_nonneg fun l _ => mul_nonneg ?_ (hphi L hL _).1
        simp only [walk, Matrix.of_apply]
        split_ifs <;> positivity
      have := hc j
      linarith
  have hh : h = fun j => (t j : ℤ) := by
    funext j
    change (if (j : Site d) = far d L then (k : ℤ) else 0)
      = ((if (j : Site d) = far d L then k else 0 : ℕ) : ℤ)
    split_ifs <;> simp
  have hmain := reward_on S hShared hRest i t h hh v c hc hv
  have hpos : ∀ᵐ ω ∂S.law, ∀ j, 0 ≤ dL ω.2 (S.net.zL ω (Pi.single i 1)) j := by
    filter_upwards [ae_forced_addition hShared hRest S i] with ω hω
    exact fun j => (hω.1 j).1.trans (hω.1 j).2
  have hU := drive_preserving S hShared hRest h
  have hpos' := hU.quasiMeasurePreserving.ae hpos
  refine le_trans (le_of_eq ?_) (hmain.trans (le_of_eq ?_))
  · rfl
  set g : Env S.A → ℝ := fun ω => ∑ j, c j * (dL ω.2 (S.net.zL ω (Pi.single i 1)) j : ℝ)
  have hgint : Integrable g S.law := by
    obtain ⟨-, -, hMJ, -⟩ := hRest S (iidBits S.s)
    exact integrable_finsetSum _ fun j _ =>
      (hMJ (stat_bits S hShared) S.transient (Pi.single i 1) j).1.const_mul _
  have hg0 : ∀ᵐ ω ∂S.law, 0 ≤ g (S.net.U h ω) := hpos'.mono fun ω hω =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (by exact_mod_cast hω j)
  have hgm : AEStronglyMeasurable (fun ω => g (S.net.U h ω)) S.law :=
    hgint.aestronglyMeasurable.comp_quasiMeasurePreserving hU.quasiMeasurePreserving
  change ∫ ω in {ω | S.net.zL ω h i = 0}, g (S.net.U h ω) ∂S.law = _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hg0) hgm.restrict]
  refine congrArg ENNReal.toReal (lintegral_congr_ae (ae_restrict_of_ae ?_))
  filter_upwards [hpos'] with ω hω
  exact (gridReward_cube d L (by omega) V y _ _ hω).symm

theorem PieceReward_holds : PieceReward := fun hShared hRest _ =>
  reward_of_shifted (pR1_holds hShared GreenBasic_holds GreenFree_holds) hShared hRest

end ArwLower
