/-
`TreeSecondPiece`: the sum over the depths. The recursion of `TreeSecondStep` is summed for
lookback `2`, the lookback changes the mean tree little (`WindowPiece`), and the last step gives
the expansion.
-/
import LongRange.Ident.TreeSecondStep
import LongRange.Ident.TreeAllPiece
import LongRange.Ident.WindowPiece
import LongRange.Tree.StrongKillingPiece

namespace ArwLongrange.TreeSecond

open ArwLongrange ArwLongrange.TreeVisits ArwLongrange.StageB ArwLongrange.StageB.OrderAux Filter
open scoped Topology

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [DecidableEq G] (Q : Par G)

/-! ## `ν M ^ n` -/

lemma bdd_smul {f : TState G 2 → ℝ} (c : ℝ) (hf : IsBdd f) : IsBdd fun t => c * f t := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨‖c‖ * B, fun t => (norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _))⟩

lemma L_lin (n : ℕ) {f g : TState G 2 → ℝ} (hf : IsBdd f) (hg : IsBdd g) (c : ℝ) :
    Q.L n (fun t => c * f t + g t) = c * Q.L n f + Q.L n g := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨B', hB'⟩ := hg
  have two : (1 : ℕ) ≤ 2 := by norm_num
  unfold Par.L Par.M
  rw [StrongKill.iterate_lin (law Q) (s_mem Q) (s_mem Q) (p_mem Q) two hB hB' c n]
  obtain ⟨C, hC⟩ := StrongKill.iterate_bdd (law Q) (s_mem Q) (s_mem Q) (p_mem Q) hB n
  obtain ⟨C', hC'⟩ := StrongKill.iterate_bdd (law Q) (s_mem Q) (s_mem Q) (p_mem Q) hB' n
  exact (StrongKill.lin (law Q) (s_mem Q) (s_mem Q) (p_mem Q) two hC hC' c).2

lemma L_add (n : ℕ) {f g : TState G 2 → ℝ} (hf : IsBdd f) (hg : IsBdd g) :
    Q.L n (fun t => f t + g t) = Q.L n f + Q.L n g := by
  simpa only [one_mul] using L_lin Q n hf hg 1

lemma L_smul (n : ℕ) (c : ℝ) {f : TState G 2 → ℝ} (hf : IsBdd f) :
    Q.L n (fun t => c * f t) = c * Q.L n f := by
  have b0 : IsBdd fun _ : TState G 2 => (0 : ℝ) := ⟨0, fun _ => by simp⟩
  have z : Q.L n (fun _ => 0) = 0 := by
    have h := L_lin Q n b0 b0 1
    simp only [mul_zero, add_zero, one_mul] at h
    linarith
  have h := L_lin Q n hf b0 c
  simpa only [add_zero, z] using h

lemma iterate_nonneg {h : ℕ} {f : TState G h → ℝ} (hf : ∀ t, 0 ≤ f t) (n : ℕ) :
    ∀ t, 0 ≤ (meanOp Q.P Q.s Q.s Q.p)^[n] f t := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro t
    rw [Function.iterate_succ_apply']
    exact StrongKill.meanOp_nonneg (law Q) (s_mem Q) (s_mem Q) (p_mem Q) ih t

lemma nu_nonneg {h : ℕ} {f : TState G h → ℝ} (hf : ∀ t, 0 ≤ f t) :
    0 ≤ nu Q.P Q.s Q.s Q.p f := by
  unfold nu rootMean
  exact oldSum_nonneg (s_mem Q) _ fun a _ => emitSum_nonneg (s_mem Q) (p_mem Q) a fun _ _ =>
    visits_nonneg (law Q) (s_mem Q) (s_mem Q) (p_mem Q) _ (fun _ => hf _) _

lemma L_mono (n : ℕ) {f g : TState G 2 → ℝ} (hf : IsBdd f) (hg : IsBdd g) (h : ∀ t, f t ≤ g t) :
    Q.L n f ≤ Q.L n g := by
  have e := L_lin Q n hf hg (-1)
  have h0 : 0 ≤ Q.L n (fun t => -1 * f t + g t) :=
    nu_nonneg Q (iterate_nonneg Q (fun t => by linarith [h t]) n)
  linarith

/-! ## The sum over the depths -/

/-- The approximate solution of the recursion. -/
private noncomputable def Par.F (t : TState G 2) : ℝ := Ffun t + Q.V t

/-- Its error. -/
private noncomputable def Par.res (t : TState G 2) : ℝ := Q.M Q.F t - Q.V t

private lemma bdd_F : IsBdd Q.F := bdd_G Q

private lemma bdd_res : IsBdd Q.res := by
  obtain ⟨B, hB⟩ := bdd_M Q (bdd_F Q)
  obtain ⟨B', hB'⟩ := bdd_V Q
  exact ⟨B + B', fun t => (norm_sub_le _ _).trans (add_le_add (hB t) (hB' t))⟩

private lemma telescope (N : ℕ) : ∑ n ∈ Finset.range N, newDepthMean Q.P Q.s Q.s Q.p 2 n
    = Q.L 0 Q.F - Q.L N Q.F + ∑ n ∈ Finset.range N, Q.L n Q.res := by
  have two : (1 : ℕ) ≤ 2 := by norm_num
  have hstep : ∀ n, newDepthMean Q.P Q.s Q.s Q.p 2 n
      = (Q.L n Q.F - Q.L (n + 1) Q.F) + Q.L n Q.res := fun n => by
    rw [← TreeNewPiece_holds G Q.P Q.δ (law Q) ℝ Q.s Q.s Q.p 2 two n]
    change Q.L n Ffun = _
    have bFf : IsBdd (Ffun : TState G 2 → ℝ) := isBdd_Ffun
    have e : (fun t => Ffun t + Q.M Q.F t) = fun t => Q.F t + Q.res t := by
      funext t
      simp only [Par.F, Par.res]
      ring
    have h' := congrArg (Q.L n) e
    rw [L_add Q n bFf (bdd_M Q (bdd_F Q)), L_add Q n (bdd_F Q) (bdd_res Q)] at h'
    have es : Q.L (n + 1) Q.F = Q.L n (Q.M Q.F) := rfl
    linarith
  rw [Finset.sum_congr rfl fun n _ => hstep n, Finset.sum_add_distrib,
    Finset.sum_range_sub' fun n => Q.L n Q.F]

private lemma env_le {κ : ℝ} (h3 : ∀ a, convPow Q.P 3 a ≤ κ) (n : ℕ) :
    Q.L n Q.env ≤ (20 * Q.pi * Q.δ + 160 * κ) * Q.L n (fun _ => 1) := by
  have b1 : IsBdd fun _ : TState G 2 => (1 : ℝ) := ⟨1, fun _ => norm_one.le⟩
  cases n with
  | zero =>
    have h1 : Q.L 0 (fun _ => 1) = 1 := by
      rw [Par.L, Function.iterate_zero_apply, nu_eq]
      simp only [run_const, av_const]
    have hq1 : ∀ a : G, (∑' x, Q.P x * Q.q (x - a)) ≤ κ := fun a => conv_three Q a ▸ h3 a
    have hq0 : (∑' x, Q.P x * Q.q x) ≤ κ := by simpa using hq1 0
    rw [h1, mul_one, Par.L, Function.iterate_zero_apply, nu_eq]
    refine (av_mono Q _ (F' := fun _ _ _ => 20 * Q.pi * Q.δ + 160 * κ) fun b _ k => ?_).trans_eq
      (av_const Q _ _)
    exact envKid_mean Q hq0 hq1 (v := 1) le_rfl (present_one (rootTree b k))
  | succ n =>
    have h := L_mono Q n (bdd_M Q (bdd_env Q))
      (bdd_smul (20 * Q.pi * Q.δ + 160 * κ) (bdd_M Q b1)) (M_env Q h3)
    rw [L_smul Q n _ (bdd_M Q b1)] at h
    exact h

private lemma res_mean {κ : ℝ} (h3 : ∀ a, convPow Q.P 3 a ≤ κ) (n : ℕ) :
    |Q.L n Q.res| ≤ (20 * Q.pi * Q.δ + 160 * κ) * Q.L n (fun _ => 1) := by
  have hr := fun t => abs_le.1 (res_le Q t)
  have up := L_mono Q n (bdd_res Q) (bdd_env Q) fun t => (hr t).2
  have lo := L_mono Q n (bdd_smul (-1) (bdd_env Q)) (bdd_res Q) fun t => by
    rw [neg_one_mul]
    exact (hr t).1
  rw [L_smul Q n _ (bdd_env Q), neg_one_mul] at lo
  exact abs_le.2 ⟨(neg_le_neg (env_le Q h3 n)).trans lo, up.trans (env_le Q h3 n)⟩

private lemma end_le {B : ℝ} (hB : ∀ t, ‖Q.F t‖ ≤ B) (N : ℕ) :
    |Q.L N Q.F| ≤ B * Q.L N (fun _ => 1) := by
  have b1 : IsBdd fun _ : TState G 2 => (1 : ℝ) := ⟨1, fun _ => norm_one.le⟩
  have hb := fun t => abs_le.1 (hB t)
  have up := L_mono Q N (bdd_F Q) (bdd_smul B b1) fun t => by rw [mul_one]; exact (hb t).2
  have lo := L_mono Q N (bdd_smul (-B) b1) (bdd_F Q) fun t => by rw [mul_one]; exact (hb t).1
  rw [L_smul Q N _ b1] at up lo
  rw [neg_mul] at lo
  exact abs_le.2 ⟨lo, up⟩

/-- The mean number of new visits is the value of the approximate solution at the root. -/
private lemma sum_close [Countable G] (hW : WindowPiece) {κ : ℝ} (h3 : ∀ a, convPow Q.P 3 a ≤ κ)
    (hκ0 : 0 ≤ κ) {h : ℕ} (hh : 2 ≤ h) {T : ℝ}
    (hT : HasSum (fun m => newDepthMean Q.P Q.s Q.s Q.p h m) T) :
    |T - Q.L 0 Q.F| ≤ 6 * κ + (20 * Q.pi * Q.δ + 160 * κ) * (4 / 3) := by
  set K := 20 * Q.pi * Q.δ + 160 * κ with hK
  have hK0 : 0 ≤ K := by
    have := mul_nonneg (pi_nonneg Q) (delta_nonneg Q)
    rw [hK]
    linarith
  have two : (1 : ℕ) ≤ 2 := by norm_num
  have hdm : ∀ n, Q.L n (fun _ => 1) = depthMean Q.P Q.s Q.s Q.p 2 n := fun n =>
    TreeAllPiece_holds G Q.P Q.δ (law Q) ℝ Q.s Q.s Q.p 2 two n
  have hWN := fun N => hW G Q.P Q.δ (law Q) 2 h κ hh h3 Q.s (s_mem Q) Q.s (s_mem Q) Q.p
    ⟨Q.hp0, Q.hp1⟩ N
  have hdepth : ∀ N, ∑ n ∈ Finset.range N, Q.L n (fun _ => 1) ≤ 4 / 3 := fun N => by
    rw [Finset.sum_congr rfl fun n _ => hdm n]
    exact (hWN N).2.2
  have hlim : Tendsto (fun N => Q.L N (fun _ => 1)) atTop (𝓝 0) :=
    (summable_of_sum_range_le (fun n => nu_nonneg Q (iterate_nonneg Q (fun _ => zero_le_one) n))
      hdepth).tendsto_atTop_zero
  obtain ⟨B, hB⟩ := bdd_F Q
  have hfin : ∀ N, |∑ m ∈ Finset.range N, newDepthMean Q.P Q.s Q.s Q.p h m - Q.L 0 Q.F|
      ≤ 6 * κ + B * Q.L N (fun _ => 1) + K * (4 / 3) := by
    intro N
    have hs : |∑ n ∈ Finset.range N, Q.L n Q.res| ≤ K * (4 / 3) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun n _ => res_mean Q h3 n).trans ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hdepth N) hK0
    have hw := abs_le.1 (hWN N).1
    have h2 := abs_le.1 hs
    have h4 := abs_le.1 (end_le Q hB N)
    have e := telescope Q N
    rw [abs_le]
    constructor <;> linarith [hw.1, hw.2, h2.1, h2.2, h4.1, h4.2]
  have hr : Tendsto (fun N => 6 * κ + B * Q.L N (fun _ => 1) + K * (4 / 3)) atTop
      (𝓝 (6 * κ + B * 0 + K * (4 / 3))) := ((hlim.const_mul B).const_add _).add_const _
  rw [mul_zero, add_zero] at hr
  exact le_of_tendsto_of_tendsto' ((hT.tendsto_sum_nat.sub_const _).abs) hr hfin

/-- The root is a new visit, so the mean number of new visits is at least `1`. -/
private lemma one_le_mean {h : ℕ} (hh : 1 ≤ h) {T : ℝ}
    (hT : HasSum (fun m => newDepthMean Q.P Q.s Q.s Q.p h m) T) : 1 ≤ T := by
  have h0 : newDepthMean Q.P Q.s Q.s Q.p h 0 = 1 := by
    have e : newDepthMean Q.P Q.s Q.s Q.p h 0 = Q.av none fun _ _ _ => 1 := by
      unfold newDepthMean Par.av
      congr 1
      funext a _
      congr 1
      funext b k
      simp [visitsBack, Finset.filter_singleton, present_one]
    rw [e, av_const]
  rw [← h0]
  refine le_hasSum hT 0 fun m _ => ?_
  rw [← TreeNewPiece_holds G Q.P Q.δ (law Q) ℝ Q.s Q.s Q.p h hh m]
  exact nu_nonneg Q (iterate_nonneg Q (fun t => by unfold Ffun; split_ifs <;> norm_num) m)

end ArwLongrange.TreeSecond

namespace ArwLongrange.StageB

open ArwLongrange ArwLongrange.TreeSecond

theorem TreeSecond_of (hW : WindowPiece) : TreeSecondPiece := by
  intro lam hlam
  refine ⟨440, by norm_num, fun G _ _ _ P δ κ hP hsym hz h3 hδ _ h hh p hp T hT => ?_⟩
  have hs0 : 0 ≤ sOf lam := div_nonneg hlam.le (by linarith)
  have hs1 : sOf lam ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp.1
  let Q : Par G := ⟨P, δ, sOf lam, p, hP.1, hP.2.1, hP.2.2, hsym, hz, hs0, hs1, hp0, hp.2⟩
  have hκ0 : 0 ≤ κ := (tsum_nonneg fun x => mul_nonneg (Q.hP0 x) (q_nonneg Q _)).trans
    ((conv_three Q 0).symm.le.trans (h3 0))
  have hT1 : 1 ≤ T := one_le_mean Q (h := h) (by omega) hT
  have hTL := sum_close Q hW h3 hκ0 hh hT
  have hroot : |Q.L 0 Q.F - (Q.d + Q.pi * Q.cst)| ≤ 3 * Q.pi * δ := root_V Q
  have hge := value_ge Q hδ
  have hlast : |1 / (Q.d + Q.pi * Q.cst)
      - ((1 - p) * (1 + (1 + sOf lam * uOf lam) * p ^ 2 * convPow P 2 0)
        + sOf lam * uOf lam * p ^ 3 * convPow P 2 0)| ≤ Q.pi * δ :=
    last_step Q lam rfl hδ _ (root_value Q).symm
  have hpi : convPow P 2 0 = Q.pi := pi_conv Q
  have hpd : 0 ≤ Q.pi * δ := mul_nonneg (pi_nonneg Q) ((pi_nonneg Q).trans (pi_le Q))
  set Ts := Q.d + Q.pi * Q.cst with hTs
  have hTT : |T - Ts| ≤ 220 * κ + 30 * (Q.pi * δ) := by
    have h2 := abs_sub_le T (Q.L 0 Q.F) Ts
    have e2 : Q.δ = δ := rfl
    rw [e2] at hTL
    linarith
  have hinv : |1 / T - 1 / Ts| ≤ 2 * |T - Ts| := by
    have hT0 : 0 < T := by linarith
    have hTs0 : 0 < Ts := by linarith
    have hm : 1 / 2 ≤ T * Ts := by nlinarith
    rw [div_sub_div _ _ hT0.ne' hTs0.ne', abs_div, abs_of_pos (mul_pos hT0 hTs0),
      div_le_iff₀ (mul_pos hT0 hTs0), one_mul, mul_one, abs_sub_comm]
    nlinarith [abs_nonneg (T - Ts)]
  refine (abs_sub_le _ (1 / Ts) _).trans ?_
  rw [hpi] at hlast ⊢
  linarith

theorem TreeSecondPiece_holds : TreeSecondPiece := TreeSecond_of WindowPiece_holds

end ArwLongrange.StageB
