/-
The averaging and the limit of the run: one move changes the mean of the sum of the potentials by at
most `8 B` times the mean number of deferrals which it adds, and at the end of the run the sum is
`childSum`.
-/
import HighDimSeeded.Lower.Proofs.ChildAcceptStmt
import HighDimSeeded.Lower.Proofs.ChildPotStmt
import HighDimSeeded.Lower.Proofs.Shared.TreeLaw

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open ArwHighDim.Seeded.Init (ADraw wt rexp)
open scoped ENNReal Matrix

namespace ArwHighDim.Seeded.Lower.LowerCut

namespace ChildRun

open ChildPot EpochInv

variable {d n : ℕ}

/-! ## Moves -/

lemma len_step (g : ℕ → Drw d) (H : ℕ) (P : Exp d n × List (Rec d n)) :
    P.2.length ≤ (dstep g H P).2.length ∧ (dstep g H P).2.length ≤ P.2.length + 1 ∧
      P.1.defer ≤ (dstep g H P).1.defer ∧ (dstep g H P).1.defer ≤ P.1.defer + 1 := by
  classical
  rcases hQ : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
  · by_cases hf : P.1.forest = true
    · simp [dstep, hQ, hf]
    by_cases hbd : P.1.bdry = [] <;> simp [dstep, hQ, hf, hbd]
  by_cases hf : P.1.forest = true
  swap
  · simp [dstep, hQ, hf]
  by_cases ha : P.1.accepts H y w <;> simp [dstep, hQ, hf, ha]

lemma len_stateN (α : Torus d n →₀ ℕ) (H N : ℕ) (g : ℕ → Drw d) :
    (stateN α H N g).2.length ≤ N := by
  induction N with
  | zero => simp [stateN, dstart]
  | succ N ih =>
    rw [stateN_succ]
    have := (len_step g H (stateN α H N g)).2.1
    omega

lemma st_stateN (hRec : RecordStmt) (α : Torus d n →₀ ℕ) (H : ℕ) (hH : 1 ≤ H) (g : ℕ → Drw d) :
    ∀ N, St H (stateN α H N g) := by
  have mk : ∀ N, (∀ q ∈ (stateN α H N g).2, ¬ Complete H (stateN α H N g) q →
      Slots H (stateN α H N g) q) → St H (stateN α H N g) := by
    intro N hs
    have h := hRec d n α H hH g N
    exact ⟨⟨_, inv_run hRec α H hH g N⟩, h.2.2.1, h.2.2.2.1, h.1,
      queueInv_stateN hRec α H hH g N, h.2.2.2.2.1, hs⟩
  intro N
  induction N with
  | zero => exact mk 0 (by simp [stateN, dstart])
  | succ N ih =>
    refine mk _ ?_
    have h : ((stateN α H (N + 1) g).2.map fun q => q.2.1).Nodup :=
      (hRec d n α H hH g (N + 1)).2.2.1
    rw [stateN_succ] at h ⊢
    exact slots_step g H hH _ ih h

/-! ## The average over the directions -/

noncomputable def avg (f : Fin d × Bool → ℝ) : ℝ := (2 * (d : ℝ))⁻¹ * ∑ e, f e

lemma avg_const (hd : 0 < d) (c : ℝ) : avg (d := d) (fun _ => c) = c := by
  unfold avg
  have h := ArwHighDim.Seeded.Init.sum_dirs hd
  rw [Finset.mul_sum, ← Finset.sum_mul, h, one_mul]

lemma avg_mono {f g : Fin d × Bool → ℝ} (h : ∀ e, f e ≤ g e) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => h e) (by positivity)

lemma avg_abs_le {f g : Fin d × Bool → ℝ} (h : ∀ e, |f e| ≤ g e) : |avg f| ≤ avg g := by
  unfold avg
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * (d : ℝ))⁻¹)]
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => h e)) (by positivity)

lemma ofReal_avg (hd : 0 < d) (f : Fin d × Bool → ℝ) (hf : ∀ e, 0 ≤ f e) :
    ENNReal.ofReal (avg f) = avgE fun e => ENNReal.ofReal (f e) := by
  have h : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  unfold avg avgE
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun e _ => hf e),
    ENNReal.ofReal_inv_of_pos h]
  congr 2
  rw [← ENNReal.ofReal_natCast]
  push_cast
  rfl

lemma avgE_eq_zero {f : Fin d × Bool → ℝ≥0∞} (h : avgE f = 0) (e : Fin d × Bool) : f e = 0 := by
  unfold avgE at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (ENNReal.inv_eq_zero.1 h) (ENNReal.natCast_ne_top _)
  · exact Finset.sum_eq_zero_iff.1 h e (Finset.mem_univ _)

/-! ## Turning the first delivery, chosen by its own address -/

/-- The address of the first delivery in the queue. -/
def headName (P : Exp d n × List (Rec d n)) : Vtx := (P.1.queue.head?.map Prod.snd).getD (0, [])

lemma turn_names (w : Vtx) (e : Fin d × Bool) (P : Exp d n × List (Rec d n)) :
    (turn w e P).1.queue.map Prod.snd = P.1.queue.map Prod.snd ∧
      (turn w e P).1.forest = P.1.forest ∧ (turn w e P).1.defer = P.1.defer ∧
      (turn w e P).2.length = P.2.length := by
  unfold turn
  split_ifs
  · refine ⟨?_, rfl, rfl, List.length_map ..⟩
    rw [List.map_map]
    exact List.map_congr_left fun x _ => turnQ_name ..
  · exact ⟨rfl, rfl, rfl, rfl⟩

lemma headName_turn (w : Vtx) (e : Fin d × Bool) (P : Exp d n × List (Rec d n)) :
    headName (turn w e P) = headName P := by
  unfold headName
  rw [← List.head?_map, ← List.head?_map, (turn_names w e P).1]

section Law

variable {lam r p : ℝ} {H : ℕ}

lemma lintegral_turnH (hRec : RecordStmt) (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hH : 1 ≤ H) (α : Torus d n →₀ ℕ) (N : ℕ)
    (F : Exp d n × List (Rec d n) → ℝ≥0∞) :
    ∫⁻ g, F (stateN α H N g) ∂drwLaw d lam r p
      = ∫⁻ g, avgE (fun e => F (turn (headName (stateN α H N g)) e (stateN α H N g)))
          ∂drwLaw d lam r p := by
  classical
  have split : ∀ G : Exp d n × List (Rec d n) → Vtx → ℝ≥0∞,
      ∫⁻ g, G (stateN α H N g) (headName (stateN α H N g)) ∂drwLaw d lam r p
        = ∑' w, ∫⁻ g, (if headName (stateN α H N g) = w then G (stateN α H N g) w else 0)
            ∂drwLaw d lam r p := by
    intro G
    rw [← lintegral_tsum fun w => (measurable_stateN α H N
      fun P => if headName P = w then G P w else 0).aemeasurable]
    refine lintegral_congr fun g => ?_
    rw [tsum_eq_single (headName (stateN α H N g)) fun w hw => ite_eq_right (Ne.symm hw),
      ite_eq_left rfl]
  rw [split fun P _ => F P, split fun P w => avgE fun e => F (turn w e P)]
  refine tsum_congr fun w => ?_
  rw [lintegral_turn hRec lam r p hd hlam hr α H hH N w fun P => if headName P = w then F P else 0]
  refine lintegral_congr fun g => ?_
  simp only [headName_turn w]
  split_ifs
  · rfl
  · exact avgE_const hd 0

lemma int_eq_of_lintegral (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {f g : (ℕ → Drw d) → ℝ} (mf : Measurable f) (mg : Measurable g) {c : ℝ}
    (hf : ∀ x, |f x| ≤ c) (hg : ∀ x, |g x| ≤ c)
    (h : ∫⁻ x, ENNReal.ofReal (f x + c) ∂drwLaw d lam r p
      = ∫⁻ x, ENNReal.ofReal (g x + c) ∂drwLaw d lam r p) :
    ∫ x, f x ∂drwLaw d lam r p = ∫ x, g x ∂drwLaw d lam r p := by
  have := isProb_drwOne p hd hlam hr
  have : IsProbabilityMeasure (drwLaw d lam r p) := by rw [drwLaw_eq]; infer_instance
  have key : ∀ f : (ℕ → Drw d) → ℝ, Measurable f → (∀ x, |f x| ≤ c) →
      (∫ x, f x ∂drwLaw d lam r p) + c
        = (∫⁻ x, ENNReal.ofReal (f x + c) ∂drwLaw d lam r p).toReal := by
    intro f mf hf
    have hi : Integrable f (drwLaw d lam r p) :=
      Integrable.of_bound mf.aestronglyMeasurable c (.of_forall hf)
    rw [← integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun x => by have := abs_le.1 (hf x); simp only [Pi.zero_apply]; linarith)
      (mf.add_const c).aestronglyMeasurable, integral_add hi (integrable_const c)]
    simp
  have h1 := key f mf hf
  have h2 := key g mg hg
  rw [h] at h1
  linarith

/-- The mean of a function of the state is that of its average over the turned states. -/
lemma int_turn (hRec : RecordStmt) (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hH : 1 ≤ H) (α : Torus d n →₀ ℕ) (N : ℕ) (G : Exp d n × List (Rec d n) → ℝ) (c : ℝ)
    (hG : ∀ P, |G P| ≤ c) :
    ∫ g, G (stateN α H N g) ∂drwLaw d lam r p
      = ∫ g, avg (fun e => G (turn (headName (stateN α H N g)) e (stateN α H N g)))
          ∂drwLaw d lam r p := by
  have hc : ∀ P, 0 ≤ G P + c := fun P => by have := abs_le.1 (hG P); linarith
  have hA : ∀ P : Exp d n × List (Rec d n), |avg fun e => G (turn (headName P) e P)| ≤ c :=
    fun P => (avg_abs_le fun e => hG _).trans_eq (avg_const hd c)
  refine int_eq_of_lintegral hd hlam hr (measurable_stateN α H N G)
    (measurable_stateN α H N fun P => avg fun e => G (turn (headName P) e P))
    (fun _ => hG _) (fun _ => hA _) ?_
  rw [lintegral_turnH hRec hd hlam hr hH α N fun P => ENNReal.ofReal (G P + c)]
  refine lintegral_congr fun g => ?_
  rw [← ofReal_avg hd _ fun e => hc _]
  congr 1
  conv_rhs => arg 2; rw [← avg_const hd c]
  unfold avg
  rw [← mul_add, ← Finset.sum_add_distrib]

/-- One more move takes one fresh draw. -/
lemma int_dstep (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (α : Torus d n →₀ ℕ) (N : ℕ) (G : Exp d n × List (Rec d n) → ℝ) (c : ℝ)
    (hG : ∀ P, |G P| ≤ c) :
    ∫ g, G (stateN α H (N + 1) g) ∂drwLaw d lam r p
      = ∫ g, (∫ D, G (dstep (fun _ => D) H (stateN α H N g)) ∂drwOne d lam r p)
          ∂drwLaw d lam r p := by
  have := isProb_drwOne p hd hlam hr
  have hc : ∀ P, 0 ≤ G P + c := fun P => by have := abs_le.1 (hG P); linarith
  have hA : ∀ P : Exp d n × List (Rec d n),
      |∫ D, G (dstep (fun _ => D) H P) ∂drwOne d lam r p| ≤ c := fun P => by
    have := norm_integral_le_of_norm_le_const (μ := drwOne d lam r p)
      (f := fun D => G (dstep (fun _ => D) H P)) (C := c) (.of_forall fun D => hG _)
    simpa using this
  refine int_eq_of_lintegral hd hlam hr (measurable_stateN α H (N + 1) G)
    (measurable_stateN α H N fun P => ∫ D, G (dstep (fun _ => D) H P) ∂drwOne d lam r p)
    (fun _ => hG _) (fun _ => hA _) ?_
  rw [lintegral_dstep lam r p hd hlam hr α H N fun P => ENNReal.ofReal (G P + c)]
  refine lintegral_congr fun g => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal .of_finite (.of_forall fun D => hc _),
    integral_add .of_finite (integrable_const c)]
  simp

/-- The increment of the mean in one move. -/
lemma int_diff (hRec : RecordStmt) (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hH : 1 ≤ H) (α : Torus d n →₀ ℕ) (N : ℕ) (G : Exp d n × List (Rec d n) → ℝ) (c : ℝ)
    (hG : ∀ P, |G P| ≤ c) :
    (∫ g, G (stateN α H (N + 1) g) ∂drwLaw d lam r p)
        - ∫ g, G (stateN α H N g) ∂drwLaw d lam r p
      = ∫ g, avg (fun e => ∫ D,
          (G (dstep (fun _ => D) H (turn (headName (stateN α H N g)) e (stateN α H N g)))
            - G (turn (headName (stateN α H N g)) e (stateN α H N g))) ∂drwOne d lam r p)
          ∂drwLaw d lam r p := by
  have := isProb_drwOne p hd hlam hr
  have : IsProbabilityMeasure (drwLaw d lam r p) := by rw [drwLaw_eq]; infer_instance
  have hA : ∀ P : Exp d n × List (Rec d n),
      |∫ D, G (dstep (fun _ => D) H P) ∂drwOne d lam r p| ≤ c := fun P => by
    have := norm_integral_le_of_norm_le_const (μ := drwOne d lam r p)
      (f := fun D => G (dstep (fun _ => D) H P)) (C := c) (.of_forall fun D => hG _)
    simpa using this
  have hi : ∀ F : Exp d n × List (Rec d n) → ℝ, (∀ P, |F P| ≤ c) →
      Integrable (fun g => avg fun e => F (turn (headName (stateN α H N g)) e (stateN α H N g)))
        (drwLaw d lam r p) := fun F hF =>
    Integrable.of_bound (measurable_stateN α H N
      fun P => avg fun e => F (turn (headName P) e P)).aestronglyMeasurable c
      (.of_forall fun g => (avg_abs_le fun e => hF _).trans_eq (avg_const hd c))
  rw [int_dstep hd hlam hr α N G c hG, int_turn hRec hd hlam hr hH α N G c hG,
    int_turn hRec hd hlam hr hH α N _ c hA, ← integral_sub (hi _ hA) (hi _ hG)]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [avg]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  rw [integral_sub .of_finite (integrable_const _)]
  simp

/-- The turned states, and their successors, have the properties used. -/
lemma ae_turned (hRec : RecordStmt) (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hH : 1 ≤ H) (α : Torus d n →₀ ℕ) (N : ℕ) :
    ∀ᵐ g ∂drwLaw d lam r p, ∀ w e, St H (turn w e (stateN α H N g)) ∧
      ∀ᵐ D ∂drwOne d lam r p, St H (dstep (fun _ => D) H (turn w e (stateN α H N g))) := by
  classical
  have := isProb_drwOne p hd hlam hr
  set bad : Exp d n × List (Rec d n) → ℝ≥0∞ := fun P => if St H P then 0 else 1 with hbad
  have hb : ∀ P, bad P = 0 → St H P := fun P h => by
    by_contra hc
    simp [hbad, hc] at h
  have h0 : ∀ M, ∫⁻ g, bad (stateN α H M g) ∂drwLaw d lam r p = 0 := fun M => by
    simp [hbad, st_stateN hRec α H hH _ M]
  have key : ∀ (w : Vtx) (F : Exp d n × List (Rec d n) → ℝ≥0∞),
      ∫⁻ g, F (stateN α H N g) ∂drwLaw d lam r p = 0 →
      ∀ᵐ g ∂drwLaw d lam r p, ∀ e, F (turn w e (stateN α H N g)) = 0 := by
    intro w F hF
    rw [lintegral_turn hRec lam r p hd hlam hr α H hH N w F, lintegral_eq_zero_iff
      (measurable_stateN α H N fun P => avgE fun e => F (turn w e P))] at hF
    filter_upwards [hF] with g hg e
    exact avgE_eq_zero hg e
  rw [ae_all_iff]
  intro w
  have k1 := key w bad (h0 N)
  have k2 := key w (fun P => ∫⁻ D, bad (dstep (fun _ => D) H P) ∂drwOne d lam r p)
    ((lintegral_dstep lam r p hd hlam hr α H N bad).symm.trans (h0 (N + 1)))
  filter_upwards [k1, k2] with g h1 h2 e
  refine ⟨hb _ (h1 e), ?_⟩
  filter_upwards [(lintegral_eq_zero_iff (measurable_of_finite _)).1 (h2 e)] with D hD
  exact hb _ hD

end Law

/-! ## The bits of one draw -/

lemma integral_coin' {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (f : Bool → ℝ) :
    ∫ b, f b ∂coin s = s * f true + (1 - s) * f false := by
  unfold coin
  rw [integral_add_measure (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)
    (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hs.1,
    ENNReal.toReal_ofReal (by linarith [hs.2])]
  simp only [smul_eq_mul]

/-- The direction and the four bits of a draw have the weights `wt`. -/
lemma marginal (hd : 0 < d) {lam r p : ℝ} (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (f : ADraw d → ℝ) :
    avg (fun e => ∫ D, f (e, D.2.1, D.1, (D.2.2 0).2, (D.2.2 1).2) ∂drwOne d lam r p)
      = ∑ v, wt (sOf lam) r p v * f v := by
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := sOf_unit hlam
  have := TreeLaw.isProbabilityMeasure_coin hp
  have := TreeLaw.isProbabilityMeasure_coin hr
  have := TreeLaw.isProbabilityMeasure_coin hs
  set u := PointBound.unif d with hu
  have : IsProbabilityMeasure u := PointBound.unif_prob hd
  have mp : MeasurePreserving (fun h : Fin 2 → (Fin d × Bool) × Bool => ((h 0).2, (h 1).2))
      (Measure.pi fun _ => u.prod (coin p)) ((coin p).prod (coin p)) :=
    (MeasurePreserving.prod measurePreserving_snd measurePreserving_snd).comp
      (measurePreserving_finTwoArrow (u.prod (coin p)))
  have key : ∀ F : Bool × Bool × Bool × Bool → ℝ,
      ∫ D : Drw d, F (D.2.1, D.1, (D.2.2 0).2, (D.2.2 1).2) ∂drwOne d lam r p
        = ∑ c, ArwHighDim.Seeded.Init.Wb (sOf lam) r p c * F c := by
    intro F
    have inner : ∀ a b : Bool,
        ∫ h : Fin 2 → (Fin d × Bool) × Bool, F (b, a, (h 0).2, (h 1).2)
            ∂Measure.pi (fun _ => u.prod (coin p))
          = ∫ c : Bool × Bool, F (b, a, c.1, c.2) ∂(coin p).prod (coin p) := by
      intro a b
      rw [← mp.map_eq, integral_map mp.measurable.aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]
    unfold drwOne
    rw [← TreeLaw.coin_eq_coin01 hp,
      show ((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e = u from hu.symm ▸ rfl,
      integral_prod _ .of_finite, integral_coin' hr]
    simp only [integral_prod _ Integrable.of_finite (μ := coin (sOf lam)), integral_coin' hs, inner]
    simp only [integral_prod _ Integrable.of_finite (μ := coin p), integral_coin' hp]
    simp only [ArwHighDim.Seeded.Init.Wb, ArwHighDim.Seeded.Init.bw, Fintype.sum_prod_type,
      Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    ring
  rw [ArwHighDim.Seeded.Init.sum_wt_mul]
  unfold avg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [key fun c => f (e, c), Finset.mul_sum]

/-! ## One move -/

/-- The bound for one move, after averaging over the direction and the draw. -/
lemma step_bound (hZ : PotZeroStmt) (hA : PotAcceptStmt) {H : ℕ} (hH : 1 ≤ H)
    (hd : 2 ^ (H + 1) ≤ d) (hn : H ≤ n) {lam r p : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (V : State H → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hV : ∀ t, |V t| ≤ B) (P : Exp d n × List (Rec d n)) (S : St H P)
    (hQ : ∀ e, St H (turn (headName P) e P))
    (hD : ∀ e, ∀ᵐ D ∂drwOne d lam r p, St H (dstep (fun _ => D) H (turn (headName P) e P))) :
    |avg (fun e => ∫ D, (Ssum lam r p H V (dstep (fun _ => D) H (turn (headName P) e P))
        - Ssum lam r p H V (turn (headName P) e P)) ∂drwOne d lam r p)|
      ≤ 8 * B * avg (fun e => ∫ D,
        (((dstep (fun _ => D) H (turn (headName P) e P)).1.defer : ℝ)
          - ((turn (headName P) e P).1.defer : ℝ)) ∂drwOne d lam r p) := by
  classical
  have hd0 : 0 < d := lt_of_lt_of_le (Nat.two_pow_pos _) hd
  have := isProb_drwOne (d := d) p hd0 hlam hr
  set ν := drwOne d lam r p with hν
  set w := headName P with hw
  set δ : Fin d × Bool → Drw d → ℝ := fun e D =>
    ((dstep (fun _ => D) H (turn w e P)).1.defer : ℝ) - ((turn w e P).1.defer : ℝ) with hδ
  have δ0 : ∀ e D, 0 ≤ δ e D := fun e D =>
    sub_nonneg.2 (Nat.cast_le.2 (len_step (fun _ => D) H (turn w e P)).2.2.1)
  have rhs0 : 0 ≤ 8 * B * avg fun e => ∫ D, δ e D ∂ν :=
    mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => integral_nonneg (δ0 e)))
  have zero : (∀ e, ∀ᵐ D ∂ν, Ssum lam r p H V (dstep (fun _ => D) H (turn w e P))
        - Ssum lam r p H V (turn w e P) = 0) →
      |avg fun e => ∫ D, (Ssum lam r p H V (dstep (fun _ => D) H (turn w e P))
        - Ssum lam r p H V (turn w e P)) ∂ν| ≤ 8 * B * avg fun e => ∫ D, δ e D ∂ν := by
    intro h
    have e0 : (fun e => ∫ D, (Ssum lam r p H V (dstep (fun _ => D) H (turn w e P))
        - Ssum lam r p H V (turn w e P)) ∂ν) = fun _ => (0 : ℝ) :=
      funext fun e => integral_eq_zero_of_ae (h e)
    rw [e0, avg_const hd0, abs_zero]
    exact rhs0
  by_cases hcase : P.1.forest = true ∧ P.1.queue ≠ []
  swap
  · -- nothing of relative depth `H` is pending, before or after
    refine zero fun e => ?_
    have hall : ∀ x ∈ P.1.queue, x.2.2 = [] := by
      intro x hx
      by_cases hf : P.1.forest = true
      · exact absurd ⟨hf, List.ne_nil_of_mem hx⟩ hcase
      · exact S.que.deferred (by simpa using hf) x hx
    have ht : turn w e P = P := by
      refine turn_of_not _ _ _ ?_
      rintro ⟨h1, x, hx, h2⟩
      exact h1 (h2 ▸ hall x hx)
    filter_upwards [hD e] with D hD'
    rw [ht] at hD' ⊢
    have h2 : (dstep (fun _ => D) H P).2 = P.2 ∧
        ∀ x ∈ (dstep (fun _ => D) H P).1.queue, x.2.2 = [] := by
      rcases hq : P.1.queue with _ | ⟨⟨y, v⟩, rest⟩
      · by_cases hf : P.1.forest = true
        · simp [dstep, hq, hf]
        by_cases hbd : P.1.bdry = []
        · simp [dstep, hq, hf, hbd]
        refine ⟨by simp [dstep, hq, hf, hbd], fun x hx => ?_⟩
        simp only [dstep, hq, hf, hbd, Bool.false_eq_true, ite_false, List.mem_mapIdx] at hx
        obtain ⟨i, _, rfl⟩ := hx
        rfl
      have hf : ¬ P.1.forest = true := fun hf => hcase ⟨hf, by simp [hq]⟩
      refine ⟨by simp [dstep, hq, hf], fun x hx => ?_⟩
      simp only [dstep, hq, hf, Bool.false_eq_true, ite_false, List.mem_append,
        List.mem_map] at hx
      rcases hx with h | ⟨z, _, rfl⟩
      · exact hall x (by simp [hq, h])
      · exact hall (y, v) (by simp [hq])
    have nil : ∀ Q : Exp d n × List (Rec d n), (∀ x ∈ Q.1.queue, x.2.2 = []) →
        ∀ q, pend H Q q = [] := by
      intro Q hQ' q
      unfold pend
      rw [List.filter_eq_nil_iff]
      intro k hk h
      rw [decide_eq_true_eq] at h
      obtain ⟨x, hx, h⟩ := h
      have hg := gen_of_mem H k hk
      have hk0 : k ≠ 0 := by
        rintro rfl
        have h0 : gen 0 = 0 := by simp [gen]
        omega
      have h3 := (nameAt_spec Q.2 q k hk0 x.2 h).2.2
      rw [hQ' x hx, List.length_nil] at h3
      omega
    rw [Ssum_step hZ hH hd hlam hr hp V _ P S hD']
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 ha
    split_ifs
    swap
    · rfl
    have h3 : pot lam r p H V (dstep (fun _ => D) H P) q = pot lam r p H V P q := by
      unfold pot
      rw [h2.1, nil _ h2.2, nil P hall]
    rw [h3, sub_self]
  -- a delivery of the forest
  obtain ⟨hf, hne⟩ := hcase
  obtain ⟨⟨y, v⟩, rest, hq⟩ := List.exists_cons_of_ne_nil hne
  have hwv : w = v := by simp [hw, headName, hq]
  subst hwv
  have hrecs : ∀ e, (turn w e P).2 = P.2.map (turnRec w e) := by
    intro e
    unfold turn
    split_ifs with hP
    · rfl
    symm
    refine (List.map_congr_left fun q hq' => ?_).trans (List.map_id _)
    unfold turnRec
    refine ite_eq_right fun h => ?_
    have hm : (y, w) ∈ P.1.queue := by simp [hq]
    have h0 : w.2 = [] := by
      by_contra h0
      exact hP ⟨h0, _, hm, rfl⟩
    have h1 : q.2.1 = w := by
      rw [h]
      exact Prod.ext rfl (by simp [parW, h0])
    obtain ⟨A, I⟩ := S.inv
    obtain ⟨eq, heq, rfl⟩ := ent_of_rec I hq'
    have h2 := (bfs_rec I hf heq hm (congrArg Prod.fst h1)).1
    rw [← h1, pos_ent I S.nodup heq] at h2
    exact lt_irrefl _ h2
  have hhead : ∀ e, ∃ y' rest', (turn w e P).1.queue = (y', w) :: rest' := by
    intro e
    have h := (turn_names w e P).1
    rw [hq, List.map_cons] at h
    obtain ⟨⟨y', v'⟩, rest', h1, h2, _⟩ := List.map_eq_cons_iff.1 h
    obtain rfl : v' = w := h2
    exact ⟨y', rest', h1⟩
  have hsum : ∀ e, ∀ᵐ D ∂ν, Ssum lam r p H V (dstep (fun _ => D) H (turn w e P))
        - Ssum lam r p H V (turn w e P)
      = (P.2.map fun q => if Complete H P q then
          pot lam r p H V (dstep (fun _ => D) H (turn w e P)) (turnRec w e q)
            - pot lam r p H V P q else 0).sum := by
    intro e
    filter_upwards [hD e] with D hD'
    rw [Ssum_step hZ hH hd hlam hr hp V _ _ (hQ e) hD', hrecs e, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun q hq' => ?_)
    have hc : Complete H (turn w e P) (turnRec w e q) ↔ Complete H P q := by
      have hb : ∀ u, Below (turnRec w e q) u ↔ Below q u := fun u => by
        unfold Below
        rw [turnRec_name]
      unfold Complete
      rw [(turn_names w e P).2.1, turnRec_name]
      refine imp_congr_right fun _ => ⟨fun h x hx hxb => ?_, fun h x hx hxb => ?_⟩
      · have : x.2 ∈ (turn w e P).1.queue.map Prod.snd := by
          rw [(turn_names w e P).1]
          exact List.mem_map_of_mem hx
        obtain ⟨z, hz, ez⟩ := List.mem_map.1 this
        rw [← ez] at hxb ⊢
        exact h z hz ((hb _).2 hxb)
      · have : x.2 ∈ P.1.queue.map Prod.snd := by
          rw [← (turn_names w e P).1]
          exact List.mem_map_of_mem hx
        obtain ⟨z, hz, ez⟩ := List.mem_map.1 this
        rw [← ez] at hxb ⊢
        exact h z hz ((hb _).1 hxb)
    change (if _ then _ else _) = _
    by_cases h : Complete H P q
    · rw [ite_eq_left (hc.2 h), ite_eq_left h,
        (hA d n H hH hd hn lam r p hlam hr hp V B hB hV P S y w rest hq hf q hq' h).1 e]
    · rw [ite_eq_right (mt hc.1 h), ite_eq_right h]
  have acc := fun q hq' h =>
    hA d n H hH hd hn lam r p hlam hr hp V B hB hV P S y w rest hq hf q hq' h
  have rej : ∀ e D y' rest', (turn w e P).1.queue = (y', w) :: rest' →
      ¬ (turn w e P).1.accepts H y' w → ∀ q ∈ P.2, Complete H P q →
      |pot lam r p H V (dstep (fun _ => D) H (turn w e P)) (turnRec w e q) - pot lam r p H V P q|
          ≤ (if q.2.1 = ChildPot.anc H w then 4 * B else 0) ∧ δ e D = 1 := by
    intro e D y' rest' h1 h2 q hq' h
    have hfo : (turn w e P).1.forest = true := by rw [(turn_names w e P).2.1]; exact hf
    constructor
    · have h3 := defer_one hd0 lam r p hlam hr hp H hH V B hB hV (fun _ => D) (turn w e P) y' w
        rest' h1 hfo h2 (turnRec w e q)
      rwa [turnRec_name, (acc q hq' h).1 e] at h3
    · have h3 := (step_reject (fun _ => D) H (turn w e P) h1 hfo h2).2.2.2
      simp [hδ, h3]
  have other : ∀ q ∈ P.2, Complete H P q → q.2.1 ≠ ChildPot.anc H w → ∀ e D,
      pot lam r p H V (dstep (fun _ => D) H (turn w e P)) (turnRec w e q)
        - pot lam r p H V P q = 0 := by
    intro q hq' hc hna e D
    obtain ⟨y', rest', h1⟩ := hhead e
    by_cases ha : (turn w e P).1.accepts H y' w
    · rw [(acc q hq' hc).2.1 hna e D y' (by rw [h1]; rfl) ha, sub_self]
    · have h2 := (rej e D y' rest' h1 ha q hq' hc).1
      rw [ite_eq_right hna] at h2
      exact abs_nonpos_iff.1 h2
  by_cases hex : ∃ q ∈ P.2, Complete H P q ∧ q.2.1 = ChildPot.anc H w
  swap
  · refine zero fun e => ?_
    filter_upwards [hsum e] with D h
    rw [h]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨q, hq', rfl⟩ := List.mem_map.1 ha
    split_ifs with hc
    · exact other q hq' hc (fun h => hex ⟨q, hq', hc, h⟩) e D
    · rfl
  obtain ⟨q, hq', hc, hqa⟩ := hex
  obtain ⟨f, hfb, hmean, hacc⟩ := (acc q hq' hc).2.2 hqa
  set R := pot lam r p H V P q with hR
  set F : Fin d × Bool → Drw d → ℝ := fun e D =>
    f (e, D.2.1, D.1, (D.2.2 0).2, (D.2.2 1).2) - R with hF
  set Δ : Fin d × Bool → Drw d → ℝ := fun e D =>
    pot lam r p H V (dstep (fun _ => D) H (turn w e P)) (turnRec w e q) - R with hΔ
  have h1 : ∀ e D, |Δ e D - F e D| ≤ 8 * B * δ e D := by
    intro e D
    obtain ⟨y', rest', h1⟩ := hhead e
    by_cases ha : (turn w e P).1.accepts H y' w
    · have h2 : Δ e D - F e D = 0 := by
        simp only [hΔ, hF]
        rw [hacc e D y' (by rw [h1]; rfl) ha, sub_self]
      rw [h2, abs_zero]
      exact mul_nonneg (by positivity) (δ0 e D)
    · obtain ⟨h2, h3⟩ := rej e D y' rest' h1 ha q hq' hc
      rw [ite_eq_left hqa] at h2
      rw [h3, mul_one]
      have h4 := hfb (e, D.2.1, D.1, (D.2.2 0).2, (D.2.2 1).2)
      exact (abs_sub _ _).trans (by linarith)
  have h2 : ∀ e, ∫ D, (Ssum lam r p H V (dstep (fun _ => D) H (turn w e P))
      - Ssum lam r p H V (turn w e P)) ∂ν = ∫ D, Δ e D ∂ν := by
    intro e
    refine integral_congr_ae ?_
    filter_upwards [hsum e] with D h
    rw [h, ← List.sum_toFinset _ (List.Nodup.of_map _ S.nodup),
      Finset.sum_eq_single q]
    · rw [ite_eq_left hc]
    · intro q' hq'' hne'
      rw [List.mem_toFinset] at hq''
      split_ifs with hc'
      swap
      · rfl
      exact other q' hq'' hc' (fun h => hne' (rec_inj S.nodup hq'' hq' (h.trans hqa.symm))) e D
    · exact fun h => absurd (List.mem_toFinset.2 hq') h
  have h3 : avg (fun e => ∫ D, F e D ∂ν) = 0 := by
    have e1 : (fun e => ∫ D, F e D ∂ν)
        = fun e => (∫ D, f (e, D.2.1, D.1, (D.2.2 0).2, (D.2.2 1).2) ∂ν) - R := by
      funext e
      rw [hF, integral_sub .of_finite (integrable_const _)]
      simp
    have e2 := marginal hd0 hlam hr hp f
    rw [← hν, hmean] at e2
    rw [e1]
    unfold avg at e2 ⊢
    rw [Finset.sum_sub_distrib, mul_sub, e2]
    have e3 := avg_const hd0 R
    unfold avg at e3
    rw [e3, sub_self]
  have h4 : avg (fun e => ∫ D, Δ e D ∂ν) = avg fun e => ∫ D, (Δ e D - F e D) ∂ν := by
    have e1 : (fun e => ∫ D, (Δ e D - F e D) ∂ν)
        = fun e => (∫ D, Δ e D ∂ν) - ∫ D, F e D ∂ν :=
      funext fun e => integral_sub .of_finite .of_finite
    rw [e1]
    unfold avg at h3 ⊢
    rw [Finset.sum_sub_distrib, mul_sub, h3, sub_zero]
  simp only [h2]
  rw [h4]
  refine (avg_abs_le (g := fun e => 8 * B * ∫ D, δ e D ∂ν) fun e => ?_).trans_eq ?_
  · refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    exact integral_mono .of_finite .of_finite (h1 e)
  · unfold avg
    rw [← Finset.mul_sum]
    ring

/-! ## The end of the run -/

lemma S_done (hE : PotEndStmt) {H : ℕ} (hH : 1 ≤ H) (lam r p : ℝ) (V W : State H → ℝ)
    (hW : W = (matAt lam H r p (tauOf d)).mulVec V) (P : Exp d n × List (Rec d n)) (S : St H P)
    (hq : P.1.queue = []) : Ssum lam r p H V P = childSum H V W P.2 := by
  classical
  unfold Ssum childSum
  refine congrArg List.sum (List.map_congr_left fun q hq' => ?_)
  have hc : Complete H P q := fun _ x hx => by simp [hq] at hx
  rw [ite_eq_left hc, hW]
  refine hE d n H hH lam r p V P q S.nodup (by simp [pend, hq]) fun c hc' hch => ?_
  obtain ⟨A, I⟩ := S.inv
  obtain ⟨ec, hec, rfl⟩ := ent_of_rec I hc'
  rw [isChild, decide_eq_true_eq] at hch
  obtain ⟨h1, h2, h3⟩ := hch
  rcases I.node ec hec with ⟨h0, _⟩ | ⟨u, hu, s, j, hs, hj, _, hw, _⟩
  · exact absurd h0 h2
  have huq : u.1 = q := by
    refine rec_inj S.nodup (rec_of_ent I hu) hq' (Prod.ext ?_ ?_)
    · rw [← h1, hw]
    · rw [← h3, hw]
      simp
  have hk : keptO q.2.2 s = true := by
    rw [← huq, keptO_iff]
    exact ⟨j, hs, hj⟩
  refine ⟨s, slot_lt (huq ▸ I.len u hu) hk, ?_⟩
  have hn : ec.1.2.1 = (q.2.1.1, q.2.1.2 ++ [rankO q.2.2 s]) := by
    rw [hw, ← huq]
  unfold childR
  rw [ite_eq_left hk]
  rcases h : P.2.find? (fun x => decide (x.2.1 = (q.2.1.1, q.2.1.2 ++ [rankO q.2.2 s]))) with _ | z
  · exact absurd (List.find?_eq_none.1 h _ hc') (by simp [hn])
  have hz := List.find?_some h
  rw [decide_eq_true_eq] at hz
  rw [h, rec_inj S.nodup (List.mem_of_find?_eq_some h) hc' (hz.trans hn.symm)]

lemma length_le_card {β γ : Type*} [Fintype γ] [DecidableEq γ] (l : List β) (f : β → γ) (M : ℕ)
    (h : ∀ x, (l.filter fun a => decide (f a = x)).length ≤ M) :
    l.length ≤ Fintype.card γ * M := by
  have key : l.length = ∑ x, (l.filter fun a => decide (f a = x)).length := by
    clear h
    induction l with
    | nil => simp
    | cons a l ih =>
      have e : ∀ x, ((a :: l).filter fun b => decide (f b = x)).length
          = (l.filter fun b => decide (f b = x)).length + if f a = x then 1 else 0 := by
        intro x
        by_cases hx : f a = x <;> simp [hx]
      simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        List.length_cons, ← ih]
  rw [key]
  exact (Finset.sum_le_sum fun x _ => h x).trans (by simp)

end ChildRun

open ChildRun ChildPot in
/-- The sum of `childTerm` over the records has mean at most `8 B` times the number of deferrals. -/
theorem child_of (hZ : PotZeroStmt) (hE : PotEndStmt) (hA : PotAcceptStmt) : ChildStmt := by
  intro hExp hLazy hRec _ lam hlam H hH
  refine ⟨8, by norm_num, 2 ^ (H + 1), fun d hd => ⟨H, fun n hn => ?_⟩⟩
  intro r p hr hp α V B hB hV
  classical
  have hp' : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.le⟩
  have hd0 : 0 < d := lt_of_lt_of_le (Nat.two_pow_pos _) hd
  have := isProb_drwOne (d := d) p hd0 hlam hr
  have : IsProbabilityMeasure (drwLaw d lam r p) := by rw [drwLaw_eq]; infer_instance
  set μ := drwLaw d lam r p with hμ
  set W : State H → ℝ := (matAt lam H r p (tauOf d)).mulVec V with hW
  obtain ⟨M, hM⟩ := hExp H
  obtain ⟨obs, hobs, hfin, hae⟩ := hLazy hExp H d n lam r p hd0 hlam hr hp α
  set N0 := Fintype.card (Torus d n) * M with hN0
  -- the records are bounded
  let : MeasurableSpace (List (Rec d n) × ℕ) := ⊤
  have : DiscreteMeasurableSpace (List (Rec d n) × ℕ) := ⟨fun _ => trivial⟩
  have mX : Measurable obs := measurable_to_countable' fun c => (hobs c).1
  have mY : Measurable fun g : ℕ → Drw d => obsD α H g :=
    measurable_to_countable' fun c => (hobs c).2.1
  have hmap : (lawT d n lam r p).map obs = μ.map fun g => obsD α H g := by
    refine Measure.ext_of_singleton fun c => ?_
    rw [Measure.map_apply mX (measurableSet_singleton c),
      Measure.map_apply mY (measurableSet_singleton c)]
    exact (hobs c).2.2
  have hlen : ∀ᵐ g ∂μ, (obsD α H g).1.length ≤ N0 := by
    have h1 : ∀ᵐ κ ∂lawT d n lam r p, (obs κ).1.length ≤ N0 := by
      filter_upwards [hae, hM d n lam r p hd0 hlam hr hp α] with κ h1 h2
      have h3 : (explo α H κ).acc.length ≤ N0 := length_le_card _ Prod.fst M fun x => h2.2.2.2 x
      rw [h1.1, List.length_map] at h3
      exact h3
    have hS : MeasurableSet {c : List (Rec d n) × ℕ | c.1.length ≤ N0} := .of_discrete
    have h2 := (ae_map_iff mX.aemeasurable hS).2 h1
    rw [hmap] at h2
    exact (ae_map_iff mY.aemeasurable hS).1 h2
  -- a bound for the potentials
  set K : ℝ := 2 * B + ∑ t, |W t| with hK
  have hK0 : 0 ≤ K := add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hpot : ∀ (P : Exp d n × List (Rec d n)) q, |pot lam r p H V P q| ≤ K := by
    intro P q
    unfold pot
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact rexp_abs_le hd0 (sOf_unit hlam) hr hp' (kidV H V) (2 * B)
        (kidV_abs_le V B hB hV) _ _
    · rw [← hW]
      exact vR_abs_le W _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (fun t => Finset.single_le_sum (f := fun t => |W t|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ t)) _
  set S : Exp d n × List (Rec d n) → ℝ := Ssum lam r p H V with hS
  have hSb : ∀ (P : Exp d n × List (Rec d n)) (N : ℕ), P.2.length ≤ N → |S P| ≤ N * K := by
    intro P N hN
    have h : ∀ l : List (Rec d n),
        |(l.map fun q => if Complete H P q then pot lam r p H V P q else 0).sum|
          ≤ l.length * K := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul,
          add_comm ((l.length : ℝ) * K)]
        refine (abs_add_le _ _).trans (add_le_add ?_ ih)
        split_ifs
        · exact hpot _ _
        · simpa using hK0
    exact (h P.2).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hN) hK0)
  have hdef : ∀ (g : ℕ → Drw d) N, (stateN α H N g).1.defer ≤ 2 * (stateN α H N g).2.length :=
    fun g N => (hRec d n α H hH g N).2.1
  set Df : Exp d n × List (Rec d n) → ℝ := fun P => (P.1.defer : ℝ) with hDf
  -- the bound after any number of moves
  have step : ∀ N, |(∫ g, S (stateN α H (N + 1) g) ∂μ) - ∫ g, S (stateN α H N g) ∂μ|
      ≤ 8 * B * ((∫ g, Df (stateN α H (N + 1) g) ∂μ) - ∫ g, Df (stateN α H N g) ∂μ) := by
    intro N
    set clip : ℝ → ℝ → ℝ := fun c x => max (-c) (min c x) with hclip
    have cb : ∀ c x, 0 ≤ c → |clip c x| ≤ c := fun c x hc =>
      abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have ce : ∀ c x, |x| ≤ c → clip c x = x := fun c x h => by
      obtain ⟨h1, h2⟩ := abs_le.1 h
      simp only [hclip]
      rw [min_eq_right h2, max_eq_right h1]
    set c1 : ℝ := ((N + 1 : ℕ) : ℝ) * K with hc1
    set c2 : ℝ := ((2 * N + 2 : ℕ) : ℝ) with hc2
    have c10 : 0 ≤ c1 := mul_nonneg (Nat.cast_nonneg _) hK0
    have c20 : 0 ≤ c2 := Nat.cast_nonneg _
    have e1 : ∀ M, M ≤ N + 1 → (fun g => S (stateN α H M g))
        = fun g => clip c1 (S (stateN α H M g)) := fun M hM => funext fun g =>
      (ce _ _ (hSb _ _ ((len_stateN α H M g).trans hM))).symm
    have dfb : ∀ (P : Exp d n × List (Rec d n)) (m : ℕ), P.1.defer ≤ m → m ≤ 2 * N + 2 →
        |Df P| ≤ c2 := fun P m h1 h2 => by
      rw [hDf, abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.2 (h1.trans h2)
    have e2 : ∀ M, M ≤ N + 1 → (fun g => Df (stateN α H M g))
        = fun g => clip c2 (Df (stateN α H M g)) := fun M hM => funext fun g =>
      (ce _ _ (dfb _ _ (hdef g M) (by have := len_stateN α H M g; omega))).symm
    rw [e1 (N + 1) le_rfl, e1 N (Nat.le_succ N), e2 (N + 1) le_rfl, e2 N (Nat.le_succ N),
      int_diff hRec hd0 hlam hr hH α N (fun P => clip c1 (S P)) c1 (fun P => cb _ _ c10),
      int_diff hRec hd0 hlam hr hH α N (fun P => clip c2 (Df P)) c2 (fun P => cb _ _ c20),
      ← integral_const_mul]
    have hint : ∀ (G : Exp d n × List (Rec d n) → ℝ) (c : ℝ), (∀ P, |G P| ≤ c) →
        Integrable (fun g => avg fun e => ∫ D,
          (G (dstep (fun _ => D) H (turn (headName (stateN α H N g)) e (stateN α H N g)))
            - G (turn (headName (stateN α H N g)) e (stateN α H N g))) ∂drwOne d lam r p) μ := by
      intro G c hG
      refine Integrable.of_bound (measurable_stateN α H N fun P => avg fun e => ∫ D,
        (G (dstep (fun _ => D) H (turn (headName P) e P)) - G (turn (headName P) e P))
          ∂drwOne d lam r p).aestronglyMeasurable (c + c) (.of_forall fun g => ?_)
      refine (avg_abs_le (g := fun _ => c + c) fun e => ?_).trans_eq (avg_const hd0 _)
      have h := norm_integral_le_of_norm_le_const (μ := drwOne d lam r p) (C := c + c)
        (f := fun D => G (dstep (fun _ => D) H (turn (headName (stateN α H N g)) e
          (stateN α H N g))) - G (turn (headName (stateN α H N g)) e (stateN α H N g)))
        (.of_forall fun D => (norm_sub_le _ _).trans (add_le_add (hG _) (hG _)))
      simpa using h
    refine abs_integral_le_integral_abs.trans (integral_mono_ae
      (hint (fun P => clip c1 (S P)) c1 fun P => cb _ _ c10).abs
      ((hint (fun P => clip c2 (Df P)) c2 fun P => cb _ _ c20).const_mul _) ?_)
    filter_upwards [ae_turned hRec hd0 hlam hr hH α N (p := p)] with g hg
    set P := stateN α H N g with hP
    have hPl : P.2.length ≤ N := len_stateN α H N g
    have hPd : P.1.defer ≤ 2 * N := (hdef g N).trans (Nat.mul_le_mul_left 2 hPl)
    have a1 : ∀ e D, clip c1 (S (dstep (fun _ => D) H (turn (headName P) e P)))
          - clip c1 (S (turn (headName P) e P))
        = S (dstep (fun _ => D) H (turn (headName P) e P)) - S (turn (headName P) e P) := by
      intro e D
      have h1 := (turn_names (headName P) e P).2.2.2
      have h2 := (len_step (fun _ => D) H (turn (headName P) e P)).2.1
      rw [ce _ _ (hSb _ (N + 1) (by omega)), ce _ _ (hSb _ (N + 1) (by omega))]
    have a2 : ∀ e D, clip c2 (Df (dstep (fun _ => D) H (turn (headName P) e P)))
          - clip c2 (Df (turn (headName P) e P))
        = Df (dstep (fun _ => D) H (turn (headName P) e P)) - Df (turn (headName P) e P) := by
      intro e D
      have h1 := (turn_names (headName P) e P).2.2.1
      have h2 := (len_step (fun _ => D) H (turn (headName P) e P)).2.2.2
      rw [ce _ _ (dfb _ (2 * N + 1) (by omega) (by omega)),
        ce _ _ (dfb _ (2 * N) (by omega) (by omega))]
    simp only [a1, a2]
    exact step_bound hZ hA hH hd hn hlam hr hp' V B hB hV P (st_stateN hRec α H hH g N)
      (fun e => (hg _ e).1) (fun e => (hg _ e).2)
  have bound : ∀ N, |∫ g, S (stateN α H N g) ∂μ| ≤ 8 * B * ∫ g, Df (stateN α H N g) ∂μ := by
    intro N
    induction N with
    | zero =>
      have h1 : (fun g => S (stateN α H 0 g)) = fun _ => (0 : ℝ) := by
        funext g
        simp [hS, Ssum, stateN, dstart]
      have h2 : (fun g => Df (stateN α H 0 g)) = fun _ => (0 : ℝ) := by
        funext g
        simp [hDf, stateN, dstart, Exp.start]
      simp [h1, h2]
    | succ N ih =>
      have h := step N
      have := abs_sub_abs_le_abs_sub (∫ g, S (stateN α H (N + 1) g) ∂μ)
        (∫ g, S (stateN α H N g) ∂μ)
      linarith
  -- the limit
  have hgood : ∀ᵐ g ∂μ, (∀ N, (stateN α H N g).2.length ≤ N0) ∧
      (∀ᶠ N in Filter.atTop, stateN α H N g = drun α H g) ∧ (drun α H g).1.queue = [] ∧
      St H (drun α H g) := by
    filter_upwards [hfin, hlen] with g h1 h2
    have h1' : ∃ N, (stateN α H N g).1.done := h1
    set N1 := Nat.find h1' with hN1
    have hdone : (stateN α H N1 g).1.done := Nat.find_spec h1'
    have hrun : drun α H g = stateN α H N1 g := by
      unfold drun
      exact dite_eq_left h1
    have hstay : ∀ N, N1 ≤ N → stateN α H N g = stateN α H N1 g := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => rfl
      | succ N _ ih =>
        obtain ⟨hq, hf, hb⟩ := hdone
        rw [stateN_succ, ih]
        simp [dstep, hq, hf, hb]
    have hmono : Monotone fun N => (stateN α H N g).2.length :=
      monotone_nat_of_le_succ fun N => by
        rw [stateN_succ]
        exact (len_step g H _).1
    have hN1l : (stateN α H N1 g).2.length ≤ N0 := by
      rw [← hrun]
      exact h2
    refine ⟨fun N => ?_, ?_, ?_, ?_⟩
    · rcases le_total N N1 with h | h
      · exact (hmono h).trans hN1l
      · rw [hstay N h]
        exact hN1l
    · exact Filter.eventually_atTop.2 ⟨N1, fun N hN => (hstay N hN).trans hrun.symm⟩
    · rw [hrun]
      exact hdone.1
    · rw [hrun]
      exact st_stateN hRec α H hH g N1
  have lim : ∀ (G : Exp d n × List (Rec d n) → ℝ) (c : ℝ),
      (∀ g N, (∀ N, (stateN α H N g).2.length ≤ N0) → |G (stateN α H N g)| ≤ c) →
      Filter.Tendsto (fun N => ∫ g, G (stateN α H N g) ∂μ) Filter.atTop
        (nhds (∫ g, G (drun α H g) ∂μ)) := by
    intro G c hG
    refine tendsto_integral_of_dominated_convergence (fun _ => c)
      (fun N => (measurable_stateN α H N G).aestronglyMeasurable) (integrable_const c)
      (fun N => ?_) ?_
    · filter_upwards [hgood] with g hg
      exact hG g N hg.1
    · filter_upwards [hgood] with g hg
      exact tendsto_const_nhds.congr' (hg.2.1.mono fun N h => (congrArg G h).symm)
  have l1 := lim S (N0 * K) fun g N h => hSb _ _ (h N)
  have l2 := lim Df ((2 * N0 : ℕ) : ℝ) fun g N h => by
    rw [hDf, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.2 ((hdef g N).trans (Nat.mul_le_mul_left 2 (h N)))
  have final := le_of_tendsto_of_tendsto' l1.abs (l2.const_mul (8 * B)) bound
  have e1 : (∫ g, childSum H V W (obsD α H g).1 ∂μ) = ∫ g, S (drun α H g) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hgood] with g hg
    exact (S_done hE hH lam r p V W hW _ hg.2.2.2 hg.2.2.1).symm
  rw [e1]
  exact final

end ArwHighDim.Seeded.Lower.LowerCut
