/-
The end statements of Step 1 on the torus, from those on a finite network, the statements on the
walk, the law of the environment and the bridge. Every input is a hypothesis.
-/
import LongRange.StageBStepOneEndRoot
import LongRange.WalkShells

open ArwMonotonicity MeasureTheory

namespace ArwLongrange.StageB

variable {d N : ℕ} [NeZero N]

private lemma torusWeight_nonneg' (α : ℝ) (x : Torus d N) : 0 ≤ torusWeight α x := by
  have _ := ‹NeZero N›
  unfold torusWeight weight
  split_ifs
  exacts [le_rfl, Real.rpow_nonneg (Real.sqrt_nonneg _) _]

private lemma torusStep_nonneg' (α : ℝ) (x : Torus d N) : 0 ≤ torusStep α x :=
  mul_nonneg (inv_nonneg.2 (Finset.sum_nonneg fun x _ => torusWeight_nonneg' α x))
    (torusWeight_nonneg' α x)

private lemma torusStep_le {α : ℝ} (hα : 0 < α) (x : Torus d N) :
    torusStep α x ≤ torusEps d N α :=
  mul_le_of_le_one_right (inv_nonneg.2 (Finset.sum_nonneg fun x _ => torusWeight_nonneg' α x))
    (WalkShells.weight_le_one hα _)

private lemma torusStep_neg' (α : ℝ) (z : Torus d N) : torusStep α (-z) = torusStep α z := by
  have h0 : torusLift (-z) = 0 ↔ torusLift z = 0 := by
    simp only [funext_iff, torusLift, Pi.neg_apply, Pi.zero_apply, ZMod.valMinAbs_eq_zero,
      neg_eq_zero]
  have h1 : euclNorm (torusLift (-z)) = euclNorm (torusLift z) := by
    unfold euclNorm torusLift
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Int.natAbs_eq_natAbs_iff.1 (ZMod.natAbs_valMinAbs_neg (z i)) with h | h <;> simp [h]
  unfold torusStep torusWeight weight
  simp only [h0, h1]

theorem TorusStepFacts_of (hwm : WalkMassPiece) (hwt : WalkTorusPiece)
    (hchain : Release.ChainPiece) : TorusStepFacts := by
  intro d hd α hα
  obtain ⟨N₀, h⟩ := ((hwt hwm d hd).1) α hα
  refine ⟨max N₀ 3, fun N _ hN hodd => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h N ((le_max_left _ _).trans hN) hodd
  refine ⟨lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hN), h1, h2,
    fun x y => torusStep_nonneg' α _, fun x => ?_, fun x y => ?_, fun x y => torusStep_le hα.1 _,
    fun p lam hp hp1 hlam => hchain d N lam α p hlam hp.le hp1 h3⟩
  · exact (Equiv.sum_comp (Equiv.subRight x) (fun z => torusStep α z)).trans h3
  · change torusStep α (y - x) = torusStep α (x - y)
    rw [← torusStep_neg' α (y - x), neg_sub]

theorem FirstErrorTorus_of (hwm : WalkMassPiece) (hfacts : TorusStepFacts)
    (hfe : StepOne.FirstError.{0}) : FirstErrorTorus := by
  intro d hd lam hlam D
  obtain ⟨c, C, hc, hcC, hC⟩ := (hwm d hd).2
  have hC0 : 0 < C := hc.trans_le hcC
  set s := lam / (1 + lam) with hs
  have hs0 : 0 < s := div_pos hlam (by linarith)
  have hs1 : s < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hmu : 0 < StepOne.muOf s := lt_min hs0 (sub_pos.2 hs1)
  have hkap : (0 : ℝ) ≤ StepOne.kappa s := zero_le_one.trans (le_max_left _ _)
  set K := s * StepOne.kappa s ^ (2 ^ D - 1) * (16 / StepOne.muOf s) ^ D with hK
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hs0.le (pow_nonneg hkap _))
    (pow_nonneg (div_nonneg (by norm_num) hmu.le) _)
  set M := ((2 ^ D - 1 : ℕ) : ℝ) * K with hM
  have hM0 : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) hK0
  have hden : 0 < 4 * C * (M + 1) := by positivity
  refine ⟨min (1 / 4) (s / (4 * C * (M + 1))), lt_min (by norm_num) (div_pos hs0 hden),
    fun α hα => ?_⟩
  have hα4 : α ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨hα.1, hα.2.trans (min_le_left _ _)⟩
  obtain ⟨N₀, h⟩ := hfacts d hd α hα4
  refine ⟨N₀, fun N _ hN hodd p hp j η => ?_⟩
  obtain ⟨_, _, heps, h0, h1, _, hle, hadm⟩ := h N hN hodd
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
  have := hfe (Torus d N) _ p lam (torusEps d N α) D j h0 h1 hp0 hp.2 hlam
    (hadm p lam hp0 hp.2 hlam) hle η
  obtain ⟨hZ, hlow, hup⟩ := this
  refine ⟨hZ, le_trans (mul_le_mul_of_nonneg_right ?_ hZ) hlow, hup⟩
  change s / 2 ≤ s - ((2 ^ D - 1 : ℕ) : ℝ) * StepOne.cOne s p D * torusEps d N α
  have hcOne : StepOne.cOne s p D ≤ K := by
    unfold StepOne.cOne
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hs0.le (pow_nonneg hkap _))
    refine pow_le_pow_left₀ (inv_nonneg.2 (mul_nonneg hp0.le hmu.le)) ?_ D
    rw [mul_inv, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hmu.le)
    rw [inv_le_comm₀ hp0 (by norm_num)]
    simpa [one_div] using hp.1
  have heps0 : 0 ≤ torusEps d N α :=
    inv_nonneg.2 (Finset.sum_nonneg fun x _ => torusWeight_nonneg' α x)
  have hepsle : torusEps d N α ≤ 2 * C * α := by
    have := (hC α hα4).2.1
    linarith
  have hαs : α * (4 * C * (M + 1)) ≤ s :=
    (le_div_iff₀ hden).1 (hα.2.trans (min_le_right _ _))
  have hmain : ((2 ^ D - 1 : ℕ) : ℝ) * StepOne.cOne s p D * torusEps d N α ≤ M * (2 * C * α) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hcOne (Nat.cast_nonneg _)) hepsle heps0 hM0
  have : M * (2 * C * α) ≤ s / 2 := by
    have h2 : (0 : ℝ) ≤ 2 * C * α := by have := hα.1; positivity
    nlinarith
  linarith

theorem LateNearbyTorus_of (hfacts : TorusStepFacts) (hnear : StepOne.LateNearby.{0})
    (hfe : StepOne.FirstError.{0}) : LateNearbyTorus := by
  intro d hd lam hlam D α hα
  obtain ⟨N₀, h⟩ := hfacts d hd α hα
  refine ⟨N₀, fun N _ hN hodd p hp j η => ?_⟩
  obtain ⟨_, _, _, h0, h1, hsymm, hle, hadm⟩ := h N hN hodd
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
  have hZ := (hfe (Torus d N) _ p lam (torusEps d N α) D j h0 h1 hp0 hp.2 hlam
    (hadm p lam hp0 hp.2 hlam) hle η).1
  refine le_trans (hnear (Torus d N) _ p lam D j h0 h1 hsymm hp0 hp.2 hlam
    (hadm p lam hp0 hp.2 hlam) η) (mul_le_mul_of_nonneg_right ?_ hZ)
  have h1s : 1 - lam / (1 + lam) = (1 + lam)⁻¹ := by
    have : (1 : ℝ) + lam ≠ 0 := by linarith
    field_simp
    ring
  have : 1 / ((1 - lam / (1 + lam)) * p) ≤ 16 * (1 + lam) := by
    rw [h1s, one_div, mul_inv, inv_inv, mul_comm (16 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [inv_le_comm₀ hp0 (by norm_num)]
    simpa [one_div] using hp.1
  linarith

private lemma sum_patWeight {V : Type} [Fintype V] [DecidableEq V] (r : ℝ) :
    ∑ a : V → Bool, patWeight r a = 1 := by
  unfold patWeight
  rw [← Fintype.prod_sum (fun (_ : V) (b : Bool) => if b then r else 1 - r)]
  simp

private lemma pow_eq_convPow (α : ℝ) (l : ℕ) (y j : Torus d N) :
    (Matrix.of (fun x y : Torus d N => torusStep α (y - x)) ^ l) y j =
      convPow (fun z : Torus d N => torusStep α z) l (j - y) := by
  induction l generalizing y with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    simp only [convPow, sub_eq_zero, eq_comm]
  | succ l ih =>
    rw [pow_succ', Matrix.mul_apply]
    change _ = ∑' w, torusStep α w * convPow (fun z : Torus d N => torusStep α z) l (j - y - w)
    rw [tsum_fintype, ← Equiv.sum_comp (Equiv.subRight y)
        (fun w => torusStep α w * convPow (fun z : Torus d N => torusStep α z) l (j - y - w))]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ih]
    simp only [Equiv.subRight_apply, Matrix.of_apply, sub_sub_sub_cancel_right]

/-- The mean of the probability of a visit, with the site held, is at most the probability that
the site is reached. -/
private lemma sum_visAt_le_reachProb (hspec : StepOne.StabSpecAt.{0})
    (huniq : StepOne.StabUniqueAt.{0}) (hmass : StepOne.StabMassAt.{0}) (hbr : BridgeEnd)
    (hlaw : TorusLawPiece) {lam α r p : ℝ} (hd : 1 ≤ d) (hN : 1 < N) (hlam : 0 < lam)
    (hα : 0 < α) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hsum : ∑ x : Torus d N, torusStep α x = 1) (hadm : Admissible (torusChain d N α p lam))
    (β : Torus d N → ℕ) (j : Torus d N) :
    ∑ a : Torus d N → Bool, patWeight r a *
        StepOne.visAt (torusChain d N α p lam) (fun _ => 1) j (initConf β a) ≤
      reachProb d N lam α r p β {j} := by
  have hθ : ∀ i : Torus d N, 1 ≤ (fun _ : Torus d N => 1) i := fun _ => le_rfl
  have hvis : ∀ η, StepOne.visAt (torusChain d N α p lam) (fun _ => 1) j η =
      1 - StepOne.stabAt (torusChain d N α p lam) (fun _ => 1) (Finset.univ.erase j)
        (noneActive {j}) η := by
    intro η
    have h := StepOne.stabAt_lin hspec huniq hadm hθ (W := Finset.univ.erase j) 1 1
      (fun ζ => if 0 < actives (ζ j) then (1 : ℝ) else 0) (noneActive {j}) η
    have e : (fun ζ : Conf (Torus d N) => 1 * (if 0 < actives (ζ j) then (1 : ℝ) else 0) +
        1 * noneActive {j} ζ) = fun _ => 1 := by
      funext ζ
      unfold noneActive
      simp only [Finset.mem_singleton, forall_eq]
      rcases Nat.eq_zero_or_pos (actives (ζ j)) with hz | hz
      · simp [hz]
      · simp [hz, hz.ne']
    rw [e, hmass _ _ hadm _ hθ, one_mul, one_mul] at h
    unfold StepOne.visAt
    linarith
  have hb := (hbr d N lam α r p hlam hr.1 hr.2 hp.1 hp.2 hsum β).1 {j}
  rw [Finset.sdiff_singleton_eq_erase] at hb
  have := (hlaw d N lam α r p hd hN hlam hα hr ⟨hp.1, hp.2.le⟩).2
  have hu : (1 : ℝ) ≤ reachProb d N lam α r p β {j} +
      (torusLaw d N lam α r p).real
        {ω | ∀ v ∈ ({j} : Finset (Torus d N)),
          v ∉ visitedSites (fun _ => 1) (torusMoves ω) (initConf β ω.1)} := by
    refine le_trans ?_ (add_le_add le_rfl le_rfl |>.trans' (measureReal_union_le _ _))
    rw [← probReal_univ (μ := torusLaw d N lam α r p)]
    refine le_of_eq (congrArg _ (Set.eq_univ_of_forall fun ω => ?_).symm)
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq]
    exact em _
  rw [hb] at hu
  unfold patMean at hu
  simp only [hvis, mul_sub, mul_one, Finset.sum_sub_distrib, sum_patWeight]
  linarith

theorem LateSumSmall_of (hwm : WalkMassPiece) (hwt : WalkTorusPiece) (hfacts : TorusStepFacts)
    (hlate : StepOne.LateSmall.{0}) (hfe : StepOne.FirstError.{0})
    (hspec : StepOne.StabSpecAt.{0}) (huniq : StepOne.StabUniqueAt.{0})
    (hmass : StepOne.StabMassAt.{0}) (hbr : BridgeEnd) (hlaw : TorusLawPiece) :
    LateSumSmall := by
  intro d hd lam hlam q hq
  obtain ⟨C, hC0, hC⟩ := (hwt hwm d hd).2 q hq
  refine ⟨C, hC0, fun α hα => ?_⟩
  obtain ⟨N₁, h1⟩ := hfacts d hd α hα
  obtain ⟨N₂, h2⟩ := (hwt hwm d hd).1 α hα
  refine ⟨max N₁ N₂, fun N _ hN hodd r hr β => ?_⟩
  obtain ⟨hN1, heps1, heps2, h0, hrow, _, hle, hadm⟩ := h1 N ((le_max_left _ _).trans hN) hodd
  have hsum := (h2 N ((le_max_right _ _).trans hN) hodd).2.2
  have hw : ∀ a : Torus d N → Bool, 0 ≤ patWeight r a := fun a => by
    unfold patWeight
    refine Finset.prod_nonneg fun x _ => ?_
    split
    exacts [hr.1, sub_nonneg.2 hr.2]
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ => mul_nonneg (hw a) ?_
    exact (hfe (Torus d N) _ p lam (torusEps d N α) (2 * q) j h0 hrow hp0 hp.2 hlam
      (hadm p lam hp0 hp.2 hlam) hle _).1
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
  have hp1 : p < 1 := lt_of_le_of_lt hp.2 (by norm_num)
  have hadm' := hadm p lam hp0 hp1 hlam
  have heps : 0 ≤ eps d α :=
    inv_nonneg.2 (tsum_nonneg fun x => by
      unfold weight
      split_ifs
      exacts [le_rfl, Real.rpow_nonneg (Real.sqrt_nonneg _) _])
  have hB0 : 0 ≤ C * torusEps d N α ^ q :=
    mul_nonneg hC0.le (pow_nonneg (heps.trans heps1) _)
  have hpow : ∀ y j : Torus d N,
      (Matrix.of (fun x y : Torus d N => torusStep α (y - x)) ^ q) y j ≤
        C * torusEps d N α ^ q := by
    intro y j
    rw [pow_eq_convPow]
    exact ((hC α hα N hodd heps2).1 _).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ heps heps1 q) hC0.le)
  unfold reachMean Release.bigZsum Release.bigZ
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_visAt_le_reachProb hspec huniq hmass hbr
    hlaw hd hN1 hlam hα.1 hr ⟨hp0.le, hp1⟩ hsum hadm' β j) hB0)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (hlate (Torus d N) _ p lam _ (2 * q) q j h0 hrow hp0 hp.2 hlam hadm' (by omega)
      (fun y => hpow y j) _) (hw a)

end ArwLongrange.StageB
