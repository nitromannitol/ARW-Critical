/-
`FarFirstAsmPiece`: the first bound of `eq:far` from the split over the first visits, the two
cases and the one visit of the new site. The ball has radius `3 * 2 ^ L`.
-/
import LongRange.StageBFarCut
import LongRange.Forest.MeasurablePiece

set_option autoImplicit false

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB

/-! ## One state of the process -/

section State

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {H L : ℕ}

private lemma step_of_done (s : MStacks G) {σ : PState G} (h : Done σ) : step H s σ = σ := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [Option.isNone_iff_eq_none] at h1
  simp only [step, h1, h2, h3]

private lemma newSite_done {σ : PState G} (h : Done σ) : newSite H σ = none := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [Option.isNone_iff_eq_none] at h1
  simp only [newSite, h1, h2, h3]

private lemma stateSeq_of_done (s : MStacks G) (a : G → Bool) (β : G → ℕ) {n₀ n : ℕ}
    (h : Done (stateSeq H s a β n₀)) (hn : n₀ ≤ n) :
    stateSeq H s a β n = stateSeq H s a β n₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [stateSeq, Function.iterate_add_apply]
  exact Function.iterate_fixed (step_of_done s h) k

private lemma newSite_notMem {σ : PState G} {y : G} (h : newSite H σ = some y) : y ∉ σ.used := by
  unfold newSite at h
  split at h
  · split_ifs at h
    split at h
    · exact absurd h (by simp)
    · split_ifs at h with hz
      cases h
      exact fun hy => hz (Or.inr hy)
  · split at h
    · split_ifs at h with hx
      cases h
      exact hx
    · exact absurd h (by simp)

/-- At this state the new site is `y`, the used site `x` is not near, the second case holds and
the chosen site of the ball around `x` is `w`. -/
private def Charged (H L : ℕ) (R : Finset G) (x y w : G) (σ : PState G) : Prop :=
  newSite H σ = some y ∧ x ∈ σ.used ∧ ¬ NearNew L σ x ∧ Case2 L R σ x y ∧ pick R σ x y = some w

private lemma charged_bit (R : Finset G) (x y w : G) (σ : PState G) (b : Bool) :
    Charged H L R x y w { σ with bit := Function.update σ.bit y b } ↔ Charged H L R x y w σ :=
  Iff.rfl

private lemma charged_unused {R : Finset G} {x y w : G} {σ : PState G} (hy : y ∈ σ.used) :
    ¬ Charged H L R x y w σ :=
  fun h => newSite_notMem h.1 hy

private lemma charged_mem {R : Finset G} {x y w : G} {σ : PState G} (h : Charged H L R x y w σ) :
    w - x ∈ R ∧ w ≠ y := by
  classical
  have hp := h.2.2.2.2
  unfold pick at hp
  have hm := List.mem_of_find?_eq_some hp
  have hf := List.find?_some hp
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm
  refine ⟨by rwa [add_sub_cancel_left, ← Finset.mem_toList], fun he => ?_⟩
  exact of_decide_eq_true hf (Or.inr (Or.inl he))

/-- The summand of `moments` at one state. -/
private noncomputable def term (H L : ℕ) (f : PState G → G → G → ℝ) (σ : PState G) : ℝ :=
  open Classical in
  (newSite H σ).elim 0 fun y => ∑ x ∈ σ.used, if NearNew L σ x then 0 else f σ x y

private lemma moments_eq (s : MStacks G) (a : G → Bool) (β : G → ℕ) (n₀ : ℕ)
    (f : PState G → G → G → ℝ) :
    moments H L s a β n₀ f = ∑ n ∈ Finset.range n₀, term H L f (stateSeq H s a β n) :=
  rfl

open Classical in
private lemma moments_split (R : Finset G) (K : G → ℝ) (s : MStacks G) (a : G → Bool) (β : G → ℕ)
    (n₀ : ℕ) :
    (moments H L s a β n₀ fun _ x y => K (y - x))
      = (moments H L s a β n₀ fun σ x y => if Case2 L R σ x y then 0 else K (y - x))
        + moments H L s a β n₀ fun σ x y => if Case2 L R σ x y then K (y - x) else 0 := by
  simp only [moments_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold term
  cases newSite H (stateSeq H s a β n) with
  | none => simp
  | some y =>
    simp only [Option.elim_some, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp

open Classical in
/-- The second case at one state is paid by the chosen sites. -/
private lemma term_case2_le (s : MStacks G) (a : G → Bool) (β : G → ℕ) (n : ℕ)
    (pickB : FirstPickBound) (hH : 1 ≤ H) (R : Finset G) (h0 : (0 : G) ∉ R)
    (hR : 3 * 2 ^ L ≤ R.card) (K : G → ℝ) (hK : ∀ z, 0 ≤ K z) :
    term H L (fun σ x y => if Case2 L R σ x y then K (y - x) else 0) (stateSeq H s a β n)
      ≤ ∑ x, ∑ y, ∑ w, if Charged H L R x y w (stateSeq H s a β n) then K (y - x) else 0 := by
  have hnn : ∀ x y w : G,
      0 ≤ if Charged H L R x y w (stateSeq H s a β n) then K (y - x) else 0 := by
    intro x y w
    split_ifs
    exacts [hK _, le_rfl]
  have hnn2 := fun x y => Finset.sum_nonneg (s := Finset.univ) fun w _ => hnn x y w
  have hnn1 := fun x => Finset.sum_nonneg (s := Finset.univ) fun y _ => hnn2 x y
  unfold term
  rcases hy : newSite H (stateSeq H s a β n) with _ | y
  · exact Finset.sum_nonneg fun x _ => hnn1 x
  refine le_trans (Finset.sum_le_sum fun x hx => ?_)
    (Finset.sum_le_univ_sum_of_nonneg hnn1)
  dsimp only
  split_ifs with hn h2
  · exact hnn1 x
  · obtain ⟨w, hw⟩ := pickB G H L s a β n hH R h0 hR x y hy hx h2
    have hc : Charged H L R x y w (stateSeq H s a β n) := ⟨hy, hx, hn, h2, hw⟩
    calc K (y - x) = if Charged H L R x y w (stateSeq H s a β n) then K (y - x) else 0 :=
          (ite_eq_left hc).symm
      _ ≤ ∑ w, if Charged H L R x y w (stateSeq H s a β n) then K (y - x) else 0 :=
          Finset.single_le_sum (fun w _ => hnn x y w) (Finset.mem_univ w)
      _ ≤ _ := Finset.single_le_sum (fun y _ => hnn2 x y) (Finset.mem_univ y)
  · exact hnn1 x

open Classical in
/-- Each charged triple with a kept first jump is counted once by `FirstChargeBound`. -/
private lemma charge_le_term (s : MStacks G) (a : G → Bool) (R : Finset G) (σ : PState G) :
    (∑ x, ∑ y, ∑ w, if Charged H L R x y w σ ∧ FirstKept s a y w then (1 : ℝ) else 0)
      ≤ term H L (fun σ x y =>
          if Case2 L R σ x y ∧ ∃ w, pick R σ x y = some w ∧ FirstKept s a y w then 1 else 0)
          σ := by
  unfold term
  rcases hy : newSite H σ with _ | y₀
  · refine le_of_eq (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
      Finset.sum_eq_zero fun w _ => ite_eq_right fun h => ?_)
    have := h.1.1
    rw [hy] at this
    cases this
  have hne : ∀ x y w, y ≠ y₀ → ¬ Charged H L R x y w σ := by
    intro x y w hyy h
    have := h.1
    rw [hy] at this
    exact hyy (Option.some.inj this).symm
  rw [Option.elim_some, ← Finset.sum_subset (Finset.subset_univ σ.used) fun x _ hx =>
    Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun w _ => ite_eq_right fun h => hx h.1.2.1]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_eq_single y₀ (fun y _ hyy => Finset.sum_eq_zero fun w _ =>
    ite_eq_right fun h => hne x y w hyy h.1) (fun h => absurd (Finset.mem_univ _) h)]
  dsimp only
  split_ifs with hn h2
  · exact le_of_eq (Finset.sum_eq_zero fun w _ => ite_eq_right fun h => h.1.2.2.1 hn)
  · obtain ⟨_, w₀, hw₀, _⟩ := h2
    rw [Finset.sum_eq_single w₀]
    · split_ifs <;> norm_num
    · intro w _ hw
      refine ite_eq_right fun h => hw ?_
      have := h.1.2.2.2.2
      rw [hw₀] at this
      exact (Option.some.inj this).symm
    · exact fun h => absurd (Finset.mem_univ _) h
  · refine le_of_eq (Finset.sum_eq_zero fun w _ => ite_eq_right fun h => h2 ?_)
    exact ⟨h.1.2.2.2.1, w, h.1.2.2.2.2, h.2⟩

end State

/-! ## The torus -/

section Torus

variable {d N : ℕ} [NeZero N] {H L : ℕ}

omit [NeZero N] in
private lemma euclNorm_neg_lift (z : Torus d N) :
    euclNorm (torusLift (-z)) = euclNorm (torusLift z) := by
  unfold euclNorm torusLift
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Int.natAbs_eq_natAbs_iff.1 (ZMod.natAbs_valMinAbs_neg (z i)) with h | h <;> simp [h]

private lemma torusStep_neg (α : ℝ) (z : Torus d N) : torusStep α (-z) = torusStep α z := by
  have h0 : torusLift (-z) = 0 ↔ torusLift z = 0 := by
    simp only [funext_iff, torusLift, Pi.neg_apply, Pi.zero_apply, ZMod.valMinAbs_eq_zero,
      neg_eq_zero]
  unfold torusStep torusWeight weight
  simp only [h0, euclNorm_neg_lift]

private lemma torusStep_nonneg (α : ℝ) (z : Torus d N) : 0 ≤ torusStep α z := by
  have h : ∀ x : Torus d N, 0 ≤ torusWeight α x := by
    intro x
    unfold torusWeight weight
    split_ifs
    exacts [le_rfl, Real.rpow_nonneg (Real.sqrt_nonneg _) _]
  exact mul_nonneg (inv_nonneg.2 (Finset.sum_nonneg fun x _ => h x)) (h z)

open Classical in
/-- The nonzero points of the torus of norm at most `A`. -/
private noncomputable def ball (d N : ℕ) [NeZero N] (A : ℝ) : Finset (Torus d N) :=
  Finset.univ.filter fun z => z ≠ 0 ∧ euclNorm (torusLift z) ≤ A

private lemma card_ball (hd : 1 ≤ d) (hN : 6 * 2 ^ L + 1 ≤ N) :
    3 * 2 ^ L ≤ (ball d N (3 * 2 ^ L)).card := by
  classical
  set i₀ : Fin d := ⟨0, hd⟩
  let z : ℕ → Torus d N := fun k => Pi.single i₀ (k : ZMod N)
  have hz : ∀ k ∈ Finset.Icc 1 (3 * 2 ^ L), torusLift (z k) = Pi.single i₀ (k : ℤ) := by
    intro k hk
    have hk2 : k ≤ N / 2 := by
      have := (Finset.mem_Icc.1 hk).2
      omega
    funext i
    by_cases hi : i = i₀
    · subst hi
      simp [torusLift, z, ZMod.valMinAbs_natCast_of_le_half hk2]
    · simp [torusLift, z, hi]
  have hmaps : ∀ k ∈ Finset.Icc 1 (3 * 2 ^ L), z k ∈ ball d N (3 * 2 ^ L) := by
    intro k hk
    have h1 := (Finset.mem_Icc.1 hk).1
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => ?_, ?_⟩
    · have := congrFun (hz k hk) i₀
      rw [h] at this
      simp [torusLift] at this
      omega
    · have e : euclNorm (Pi.single i₀ (k : ℤ) : Site d) = k := by
        unfold euclNorm
        rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [hi])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp
      rw [hz k hk, e]
      exact_mod_cast (Finset.mem_Icc.1 hk).2
  have hinj : Set.InjOn z (Finset.Icc 1 (3 * 2 ^ L)) := by
    intro k hk k' hk' h
    have := congrArg (fun w => torusLift w i₀) h
    simp only [hz k hk, hz k' hk', Pi.single_eq_same] at this
    exact_mod_cast this
  simpa using Finset.card_le_card_of_injOn z hmaps hinj

private lemma countValued_moves (y : Torus d N) (i : ℕ) :
    CountValued fun ω : TorusEnv d N => torusMoves ω y i := by
  have hins : CountValued fun ω : TorusEnv d N => ω.2.1 y i := by
    have h : Measurable fun ω : TorusEnv d N => ω.2.1 y i :=
      (measurable_pi_apply i).comp ((measurable_pi_apply y).comp
        (measurable_fst.comp measurable_snd))
    exact .of_countable fun v => h (show MeasurableSet ({v} : Set (TorusInstr d N)) from trivial)
  have hmark : CountValued fun ω : TorusEnv d N => ω.2.2 y i := by
    have h : Measurable fun ω : TorusEnv d N => ω.2.2 y i :=
      (measurable_pi_apply i).comp ((measurable_pi_apply y).comp
        (measurable_snd.comp measurable_snd))
    exact .of_countable fun v => h (MeasurableSet.singleton v)
  refine (hins.prod hmark).of_eq fun ω ω' h => ?_
  simp only [Prod.mk.injEq] at h
  simp only [torusMoves, thin, ofSteps, h.1, h.2]

private lemma countValued_sleepers : CountValued fun ω : TorusEnv d N => ω.1 :=
  .of_countable fun v => measurable_fst (MeasurableSet.singleton v)

private lemma measurableSet_state (H : ℕ) (β : Torus d N → ℕ) (n : ℕ)
    (P : PState (Torus d N) → Prop) :
    MeasurableSet {ω : TorusEnv d N | P (stateSeq H (torusMoves ω) ω.1 β n)} :=
  (countValued_iterate countValued_moves H
    (countValued_sleepers.comp fun a => start a β) n).measurableSet P

private lemma measurableSet_kept (y w : Torus d N) :
    MeasurableSet {ω : TorusEnv d N | FirstKept (torusMoves ω) ω.1 y w} :=
  ((countValued_sleepers.comp fun a => a y).bind
    (g := fun b ω => visitAt (torusMoves ω) y 0 b) fun b =>
      countValued_visitAt countValued_moves y 0 b).measurableSet
    fun v => v.2.2.head? = some (some w)

open Classical in
/-- One moment and one triple: the first jump of the new site pays the step. -/
private lemma one_step (fresh : FreshVisitBound) {lam α r p c : ℝ} (hm : ModelOK d N lam α r p)
    (hH : 1 ≤ H) (β : Torus d N → ℕ) (n : ℕ) (R : Finset (Torus d N)) (x y w : Torus d N)
    (hc : 0 < c) (hp : 1 / 16 ≤ p)
    (hshift : w - x ∈ R → w ≠ y → c * torusStep α (y - x) ≤ torusStep α (y - w)) :
    ∫⁻ ω, (if Charged H L R x y w (stateSeq H (torusMoves ω) ω.1 β n)
          then ENNReal.ofReal (torusStep α (y - x)) else 0) ∂(torusLaw d N lam α r p)
      ≤ ENNReal.ofReal (16 * (1 + lam) / c)
        * ∫⁻ ω, (if Charged H L R x y w (stateSeq H (torusMoves ω) ω.1 β n)
              ∧ FirstKept (torusMoves ω) ω.1 y w then 1 else 0) ∂(torusLaw d N lam α r p) := by
  by_cases hmem : w - x ∈ R ∧ w ≠ y
  swap
  · have : ∀ σ, ¬ Charged H L R x y w σ := fun σ h => hmem (charged_mem h)
    simp [this]
  set F : PState (Torus d N) → ℝ≥0∞ := fun σ => if Charged H L R x y w σ then 1 else 0 with hF
  have h1 : (fun ω : TorusEnv d N => if Charged H L R x y w (stateSeq H (torusMoves ω) ω.1 β n)
        then ENNReal.ofReal (torusStep α (y - x)) else 0)
      = fun ω => ENNReal.ofReal (torusStep α (y - x))
          * F (stateSeq H (torusMoves ω) ω.1 β n) := by
    funext ω
    simp only [hF, mul_ite, mul_one, mul_zero]
  have h2 : (fun ω : TorusEnv d N => if Charged H L R x y w (stateSeq H (torusMoves ω) ω.1 β n)
        ∧ FirstKept (torusMoves ω) ω.1 y w then (1 : ℝ≥0∞) else 0)
      = fun ω => Set.indicator {ω | FirstKept (torusMoves ω) ω.1 y w}
          (fun ω => F (stateSeq H (torusMoves ω) ω.1 β n)) ω := by
    funext ω
    simp only [hF, Set.indicator_apply, Set.mem_ofPred_eq, ite_and]
    split_ifs <;> rfl
  have hlam : 0 < lam := hm.2.2.1
  have hreal : torusStep α (y - x)
      ≤ 16 * (1 + lam) / c * ((1 - sOf lam) * p * torusStep α (w - y)) := by
    have he : torusStep α (w - y) = torusStep α (y - w) := by rw [← torusStep_neg, neg_sub]
    have hs : 1 - sOf lam = 1 / (1 + lam) := by
      unfold sOf
      field_simp
      ring
    have hP := torusStep_nonneg α (y - w)
    calc torusStep α (y - x) ≤ torusStep α (y - w) / c :=
          (le_div_iff₀ hc).2 (by rw [mul_comm]; exact hshift hmem.1 hmem.2)
      _ ≤ 16 * p * torusStep α (y - w) / c :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_left hP (by linarith)) hc.le
      _ = _ := by
          rw [hs, he]
          field_simp
  rw [h1, h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hf := fresh d N lam α r p hm H hH β n y w F
    (fun σ b => if_congr (charged_bit R x y w σ b) rfl rfl)
    (fun σ hy => ite_eq_right (charged_unused hy))
  have hK : 0 ≤ 16 * (1 + lam) / c := by positivity
  refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hreal) le_rfl) ?_
  rw [ENNReal.ofReal_mul hK, mul_assoc, mul_comm (ENNReal.ofReal ((1 - sOf lam) * _ * _))]
  exact mul_le_mul' le_rfl hf

end Torus

private lemma ofReal_sum3 {X : Type*} [Fintype X] (f : X → X → X → ℝ) (h : ∀ x y w, 0 ≤ f x y w) :
    ENNReal.ofReal (∑ x, ∑ y, ∑ w, f x y w) = ∑ x, ∑ y, ∑ w, ENNReal.ofReal (f x y w) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun w _ => h x y w]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun y _ => Finset.sum_nonneg fun w _ => h x y w]
  exact Finset.sum_congr rfl fun y _ => ENNReal.ofReal_sum_of_nonneg fun w _ => h x y w

private lemma term_nonneg {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {H L : ℕ}
    (f : PState G → G → G → ℝ) (σ : PState G) (h : ∀ x y, 0 ≤ f σ x y) : 0 ≤ term H L f σ := by
  classical
  unfold term
  cases newSite H σ with
  | none => exact le_rfl
  | some y =>
    refine Finset.sum_nonneg fun x _ => ?_
    split_ifs
    exacts [le_rfl, h _ _]

private lemma farPairs_nonneg {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] (H L : ℕ)
    (K : G → ℝ) (hK : ∀ z, 0 ≤ K z) (σ : PState G) : 0 ≤ farPairs H L K σ := by
  classical
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  exacts [hK _, le_rfl]

open Classical in
theorem FarFirstAsmPiece_holds : FarFirstAsmPiece := by
  intro split near charge pickB fresh law _ link _ meas mass shift wtorus d hd lam hlam q L H
    hq hqL hLH
  have hH : 1 ≤ H := by omega
  have h2L : 2 ≤ 2 ^ L := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ L := Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨c, hc, hshift⟩ := shift d hd (3 * 2 ^ L) (by positivity)
  have hK' : 0 ≤ 16 * (1 + lam) / c := by positivity
  refine ⟨3 * 2 ^ L, 2 * (1 + 16 * (1 + lam) / c), 1 / 4, ?_, by positivity, by norm_num,
    fun α hα => ?_⟩
  · have : (2 : ℝ) ≤ 2 ^ L := by exact_mod_cast h2L
    linarith
  obtain ⟨N₁, hN₁⟩ := (wtorus mass d hd).1 α hα
  refine ⟨max N₁ (6 * 2 ^ L + 1), fun N _ hN hodd p hp r hr β => ?_⟩
  have hN2 : 6 * 2 ^ L + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hsum := (hN₁ N (le_trans (le_max_left _ _) hN) hodd).2.2
  have hN1 : 1 < N := by omega
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp.1
  have hm : ModelOK d N lam α r p := ⟨hd, hN1, hlam, hα.1, hr, hp0, hp.2⟩
  have : IsProbabilityMeasure (torusLaw d N lam α r p) :=
    (law d N lam α r p hd hN1 hlam hα.1 hr ⟨hp0, hp.2.le⟩).2
  set R := ball d N (3 * 2 ^ L) with hR
  have hrad : (radK (3 * 2 ^ L) : Torus d N → ℝ) = fun z => if z ∈ R then 1 else 0 := by
    funext z
    unfold radK
    exact if_congr (by simp [hR, ball]) rfl rfl
  have h0R : (0 : Torus d N) ∉ R := by simp [hR, ball]
  have hsymm : ∀ z ∈ R, -z ∈ R := by
    intro z hz
    simpa [hR, ball, euclNorm_neg_lift] using hz
  have hRc : 3 * 2 ^ L ≤ R.card := card_ball hd hN2
  have hP0 : ∀ z : Torus d N, 0 ≤ torusStep α z := torusStep_nonneg α
  have hrad0 : ∀ z : Torus d N, 0 ≤ radK (3 * 2 ^ L) z := by
    intro z
    rw [hrad]
    dsimp only
    split_ifs <;> norm_num
  set T : TorusEnv d N → ℝ := fun ω => farPairs H L (torusStep α) (proc H β ω) with hT
  set B : TorusEnv d N → ℝ := fun ω => farPairs H L (radK (3 * 2 ^ L)) (proc H β ω) with hB
  set σ : ℕ → TorusEnv d N → PState (Torus d N) := fun n ω =>
    stateSeq H (torusMoves ω) ω.1 β n with hσ
  set I : ℕ → Torus d N → Torus d N → Torus d N → TorusEnv d N → ℝ≥0∞ := fun n x y w ω =>
    if Charged H L R x y w (σ n ω) then ENNReal.ofReal (torusStep α (y - x)) else 0 with hI
  set J : ℕ → Torus d N → Torus d N → Torus d N → TorusEnv d N → ℝ≥0∞ := fun n x y w ω =>
    if Charged H L R x y w (σ n ω) ∧ FirstKept (torusMoves ω) ω.1 y w then 1 else 0 with hJ
  have key : ∀ᵐ ω ∂(torusLaw d N lam α r p),
      ENNReal.ofReal (T ω)
          ≤ 2 * (ENNReal.ofReal (B ω) + ∑' n, ∑ x, ∑ y, ∑ w, I n x y w ω) ∧
        ∑' n, ∑ x, ∑ y, ∑ w, J n x y w ω ≤ ENNReal.ofReal (B ω) := by
    filter_upwards [link d N lam α r p hm H hH β] with ω hω
    have hex : ∃ n, Done (σ n ω) := by
      by_contra h
      have e : proc H β ω = σ 0 ω := dite_eq_right h
      exact h ⟨0, e ▸ hω.1⟩
    have hproc : proc H β ω = σ (Nat.find hex) ω := dite_eq_left hex
    have hd₀ : Done (σ (Nat.find hex) ω) := Nat.find_spec hex
    generalize Nat.find hex = n₀ at hproc hd₀
    have hBe : B ω = farPairs H L (fun z => if z ∈ R then 1 else 0) (σ n₀ ω) := by
      simp only [hB, hproc, hrad]
    have hB0 : 0 ≤ B ω := farPairs_nonneg H L _ hrad0 _
    constructor
    · have h1 := split (Torus d N) H L (torusMoves ω) ω.1 β n₀ hH hd₀ (torusStep α)
        (torusStep_neg α)
      have h2 := moments_split (H := H) (L := L) R (torusStep α) (torusMoves ω) ω.1 β n₀
      have h3 := near (Torus d N) H L (torusMoves ω) ω.1 β n₀ hH hd₀ R h0R hsymm
        (torusStep α) hP0 hsum.le
      set M := moments H L (torusMoves ω) ω.1 β n₀
        fun τ x y => if Case2 L R τ x y then torusStep α (y - x) else 0 with hM
      have hf0 : ∀ (τ : PState (Torus d N)) (x y : Torus d N),
          0 ≤ if Case2 L R τ x y then torusStep α (y - x) else 0 := by
        intro τ x y
        split_ifs
        exacts [hP0 _, le_rfl]
      have hM0 : 0 ≤ M := by
        rw [hM, moments_eq]
        exact Finset.sum_nonneg fun n _ => term_nonneg _ _ (hf0 _)
      have hTM : T ω ≤ 2 * (B ω + M) := by
        have e : T ω = farPairs H L (torusStep α) (σ n₀ ω) := by simp only [hT, hproc]
        rw [e, hBe]
        simp only [hσ] at h1 h3 ⊢
        linarith
      have hMI : ENNReal.ofReal M ≤ ∑' n, ∑ x, ∑ y, ∑ w, I n x y w ω := by
        rw [hM, moments_eq,
          ENNReal.ofReal_sum_of_nonneg fun n _ => term_nonneg _ _ (hf0 _)]
        refine le_trans (Finset.sum_le_sum fun n _ => ?_)
          (ENNReal.sum_le_tsum (Finset.range n₀))
        refine le_trans (ENNReal.ofReal_le_ofReal (term_case2_le (torusMoves ω) ω.1 β n pickB hH
          R h0R hRc (torusStep α) hP0)) (le_of_eq ?_)
        rw [ofReal_sum3]
        · simp only [hI, hσ, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]
        · intro x y w
          split_ifs
          exacts [hP0 _, le_rfl]
      refine le_trans (ENNReal.ofReal_le_ofReal hTM) ?_
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add hB0 hM0, ENNReal.ofReal_ofNat]
      exact mul_le_mul' le_rfl (add_le_add le_rfl hMI)
    · refine ENNReal.tsum_le_of_sum_range_le fun m => ?_
      have hm' : Done (σ (max m n₀) ω) := by
        simp only [hσ] at hd₀ ⊢
        rwa [stateSeq_of_done _ _ _ hd₀ (le_max_right _ _)]
      have h4 := charge (Torus d N) H L (torusMoves ω) ω.1 β (max m n₀) hH hm' R h0R hsymm
      have e : stateSeq H (torusMoves ω) ω.1 β (max m n₀) = σ n₀ ω :=
        stateSeq_of_done _ _ _ hd₀ (le_max_right _ _)
      rw [e, ← hBe, moments_eq] at h4
      refine le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left m n₀))) ?_
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal h4)
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ => term_nonneg _ _ fun x y => by
        split_ifs <;> norm_num]
      refine Finset.sum_le_sum fun n _ => ?_
      refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal
        (charge_le_term (torusMoves ω) ω.1 R _))
      rw [ofReal_sum3]
      · simp only [hJ, hσ, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero, ENNReal.ofReal_one]
      · intro x y w
        split_ifs <;> norm_num
  have hTm : AEStronglyMeasurable T (torusLaw d N lam α r p) :=
    meas d N lam α r p hm H hH β (farPairs H L (torusStep α))
  have hBm : AEStronglyMeasurable B (torusLaw d N lam α r p) :=
    meas d N lam α r p hm H hH β (farPairs H L (radK (3 * 2 ^ L)))
  have hIm : ∀ n x y w, Measurable (I n x y w) := fun n x y w =>
    Measurable.ite (measurableSet_state H β n (Charged H L R x y w)) measurable_const
      measurable_const
  have hJm : ∀ n x y w, Measurable (J n x y w) := fun n x y w =>
    Measurable.ite ((measurableSet_state H β n (Charged H L R x y w)).inter
      (measurableSet_kept y w)) measurable_const measurable_const
  have hsum3 : ∀ f : ℕ → Torus d N → Torus d N → Torus d N → TorusEnv d N → ℝ≥0∞,
      (∀ n x y w, Measurable (f n x y w)) →
      ∫⁻ ω, ∑' n, ∑ x, ∑ y, ∑ w, f n x y w ω ∂(torusLaw d N lam α r p)
        = ∑' n, ∑ x, ∑ y, ∑ w, ∫⁻ ω, f n x y w ω ∂(torusLaw d N lam α r p) := by
    intro f hf
    rw [lintegral_tsum fun n => (Finset.measurable_fun_sum _ fun x _ =>
      Finset.measurable_fun_sum _ fun y _ =>
        Finset.measurable_fun_sum _ fun w _ => hf n x y w).aemeasurable]
    refine tsum_congr fun n => ?_
    rw [lintegral_finsetSum _ fun x _ => Finset.measurable_fun_sum _ fun y _ =>
      Finset.measurable_fun_sum _ fun w _ => hf n x y w]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lintegral_finsetSum _ fun y _ => Finset.measurable_fun_sum _ fun w _ => hf n x y w]
    exact Finset.sum_congr rfl fun y _ => lintegral_finsetSum _ fun w _ => hf n x y w
  have hIJ : ∫⁻ ω, ∑' n, ∑ x, ∑ y, ∑ w, I n x y w ω ∂(torusLaw d N lam α r p)
      ≤ ENNReal.ofReal (16 * (1 + lam) / c)
        * ∫⁻ ω, ENNReal.ofReal (B ω) ∂(torusLaw d N lam α r p) := by
    have hstep : ∀ n x y w, ∫⁻ ω, I n x y w ω ∂(torusLaw d N lam α r p)
        ≤ ENNReal.ofReal (16 * (1 + lam) / c)
          * ∫⁻ ω, J n x y w ω ∂(torusLaw d N lam α r p) := fun n x y w =>
      one_step fresh hm hH β n R x y w hc hp.1 fun hmem hne =>
        (hshift α hα).2 N x y w (by
          rw [hR] at hmem
          exact (Finset.mem_filter.1 hmem).2.2) hne
    rw [hsum3 I hIm]
    refine le_trans (ENNReal.tsum_le_tsum fun n => Finset.sum_le_sum fun x _ =>
      Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun w _ => hstep n x y w) ?_
    simp only [← Finset.mul_sum, ENNReal.tsum_mul_left]
    rw [← hsum3 J hJm]
    exact mul_le_mul' le_rfl (lintegral_mono_ae (key.mono fun _ h => h.2))
  have hint : ∫⁻ ω, ENNReal.ofReal (T ω) ∂(torusLaw d N lam α r p)
      ≤ ENNReal.ofReal (2 * (1 + 16 * (1 + lam) / c))
        * ∫⁻ ω, ENNReal.ofReal (B ω) ∂(torusLaw d N lam α r p) := by
    refine le_trans (lintegral_mono_ae (key.mono fun _ h => h.1)) ?_
    rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left' hBm.aemeasurable.ennreal_ofReal,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add zero_le_one hK',
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat, mul_assoc, add_mul, one_mul]
    exact mul_le_mul' le_rfl (add_le_add le_rfl hIJ)
  have hBfin : ∫⁻ ω, ENNReal.ofReal (B ω) ∂(torusLaw d N lam α r p) ≠ ⊤ := by
    have hle : ∀ ω, B ω ≤ ∑ _x : Torus d N, ∑ _y : Torus d N, (1 : ℝ) := by
      intro ω
      refine le_trans (Finset.sum_le_univ_sum_of_nonneg fun x =>
        Finset.sum_nonneg fun y _ => ?_) (Finset.sum_le_sum fun x _ => ?_)
      · split_ifs
        exacts [hrad0 _, le_rfl]
      refine le_trans (Finset.sum_le_univ_sum_of_nonneg fun y => ?_)
        (Finset.sum_le_sum fun y _ => ?_)
      all_goals
        split_ifs
      all_goals
        first
          | exact hrad0 _
          | exact le_rfl
          | exact zero_le_one
          | (rw [hrad]; dsimp only; split_ifs <;> norm_num)
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hle ω))
    simp [ENNReal.mul_eq_top]
  unfold bSum
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω => farPairs_nonneg H L _ hP0 (proc H β ω)) hTm,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω => farPairs_nonneg H L _ hrad0 (proc H β ω)) hBm,
    ← ENNReal.toReal_ofReal (show 0 ≤ 2 * (1 + 16 * (1 + lam) / c) by positivity),
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin) hint

end Forest
end ArwLongrange
