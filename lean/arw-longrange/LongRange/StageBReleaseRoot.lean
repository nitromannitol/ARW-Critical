/-
The root of the release expansion: `ReleaseBlock` follows from the rows. No row is proved here.

* `slotBound_of_pieces`: the bounds of line 215 and `eq:many` from the rows on the step.
* `releaseBlock_of_ends`: the two ends from the identities and errors, the bounds, the coefficients
  and the three statements on the first and the second release. The coefficients of the sets
  through two given sites split into those after at most two releases (`PairPiece`) and those after
  three or more (`SlotBound`); no decay of the convolution powers in the displacement enters.
* `releaseBlock_of_pieces`: the same with those three statements from their rows.
-/
import LongRange.StageBReleasePair
import LongRange.StageBStepOneEndRoot
import LongRange.StepOne.StabMonoAt
import LongRange.StepOne.StabUniqueAt
import LongRange.StepOne.StabSpecAt
import LongRange.StepOne.ValMono

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

theorem slotBound_of_pieces (hGrow : GrowPiece) (hCycle : CyclePiece) (hRow : StepRowPiece)
    (hStepDom : StepDomPiece) (hFirst : FirstDomPiece) (hAsm : SlotAsmPiece)
    (hQueue : TreeQueuePiece) (hFubini : TreeFubiniPiece) (hReads : TreeReadsPiece)
    (hNoHit : TreeNoHitPiece) (hCube : CubeCoefPiece) (hMono : CubeMonoPiece)
    (hSupport : SupportPiece) : SlotBound := by
  have hStep : StepBound := hRow hQueue hFubini hReads hNoHit hCube hMono
  exact hAsm hGrow (hStepDom hGrow hStep) (hFirst hGrow hCycle hStep) hSupport

/-! ## Sums over terms -/

section Sums

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The terms `(S, A, ∅)` with `A` in a family of sets through `j` and `x` are terms through `j`
and `x`. -/
lemma sum_through (g : Term V → ℝ) (hg : ∀ τ, 0 ≤ g τ) (𝒜 : Finset (Finset V)) (j x : V)
    (h : ∀ A ∈ 𝒜, j ∈ A ∧ x ∈ A) :
    ∑ A ∈ 𝒜, ∑ S : Finset V, g (S, A, ∅) ≤
      ∑ τ : Term V, if Has τ j ∧ Has τ x then g τ else 0 := by
  have hinj : Set.InjOn (fun y : Finset V × Finset V => ((y.2, y.1, ∅) : Term V))
      (𝒜 ×ˢ (Finset.univ : Finset (Finset V)) : Finset (Finset V × Finset V)) := by
    rintro ⟨A, S⟩ - ⟨A', S'⟩ - he
    simp only [Prod.mk.injEq] at he ⊢
    exact ⟨he.2.1, he.1⟩
  rw [← Finset.sum_product' 𝒜 Finset.univ (fun A S => g (S, A, ∅)), ← Finset.sum_filter,
    ← Finset.sum_image (f := g) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun τ _ _ => hg τ
  intro τ hτ
  obtain ⟨⟨A, S⟩, hy, rfl⟩ := Finset.mem_image.1 hτ
  have hA := h A (Finset.mem_product.1 hy).1
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (Or.inl hA.1), Or.inr (Or.inl hA.2)⟩

lemma sum_mu_zero (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (f : Term V → ℝ) :
    ∑ τ : Term V, mu P s p r D 0 τ * f τ = ∑ v : V, f (∅, ∅, {v}) := by
  have hinj : Set.InjOn (fun v : V => ((∅, ∅, {v}) : Term V)) (Finset.univ : Finset V) := by
    intro a _ b _ h
    simpa using h
  have hf : (Finset.univ.filter fun τ : Term V => ∃ v : V, τ = (∅, ∅, {v})) =
      Finset.univ.image fun v : V => ((∅, ∅, {v}) : Term V) := by
    ext τ
    simp [eq_comm]
  simp only [mu, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, hf, Finset.sum_image hinj]

/-- One release step splits the mean of the values into what is kept, the error and the mean of
the values after it. -/
lemma sum_mu_step (P : V → V → ℝ) (p lam r : ℝ) (D : ℕ) (β : V → ℕ) (a : ℕ) :
    ∑ τ : Term V, mu P (sOf lam) p r D a τ * dval (StepOne.chain P p lam) r β τ =
      (∑ τ : Term V, mu P (sOf lam) p r D a τ * kept (StepOne.chain P p lam) r β τ) +
        (∑ τ : Term V, mu P (sOf lam) p r D a τ * err P p lam r D β τ) +
        ∑ τ : Term V, mu P (sOf lam) p r D (a + 1) τ * dval (StepOne.chain P p lam) r β τ := by
  have hnext : ∑ τ : Term V, mu P (sOf lam) p r D (a + 1) τ *
        dval (StepOne.chain P p lam) r β τ =
      ∑ τ : Term V, mu P (sOf lam) p r D a τ *
        ∑ τ' : Term V, step P (sOf lam) p r D τ τ' * dval (StepOne.chain P p lam) r β τ' := by
    simp only [mu, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [hnext, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  unfold err
  ring

lemma sum_mu_kept (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (N : Data V) (β : V → ℕ) (a : ℕ) :
    ∑ τ : Term V, mu P s p r D a τ * kept N r β τ =
      ∑ F : Finset V, (∑ S : Finset V, mu P s p r D a (S, F, ∅)) * reach N r β F := by
  simp only [Fintype.sum_prod_type, kept, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun F _ => (Finset.sum_mul _ _ _).symm

lemma coef_eq_zero (hSupport : SupportPiece) (q : ℕ) (P : V → V → ℝ) (s p r : ℝ) (D : ℕ)
    (A : Finset V) (hA : A = ∅ ∨ q ≤ A.card) : coef q P s p r D A = 0 := by
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun S _ => ?_
  rw [Finset.mem_Ico] at ha
  by_contra h
  obtain ⟨hFS, -, hS, hne, -⟩ := hSupport V P s p r D a (S, A, ∅) h
  rcases hA with rfl | hq
  · exact Finset.not_nonempty_empty (hne ha.1)
  · have := Finset.card_le_card hFS
    simp only at this hS
    omega

end Sums

lemma patWeight_nonneg' {V : Type} [Fintype V] {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (a : V → Bool) : 0 ≤ patWeight r a :=
  Finset.prod_nonneg fun x _ => by
    split
    exacts [hr.1, sub_nonneg.2 hr.2]

lemma bigZ_nonneg {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℝ} {p lam r : ℝ}
    (hnet : Net P p lam) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (D : ℕ) (β : V → ℕ) (j x : V) :
    0 ≤ bigZ P p lam D r β j ∅ x := by
  obtain ⟨h0, -, -, hN⟩ := hnet
  have hs0 : 0 ≤ lam / (1 + lam) := div_nonneg hlam.le (by linarith)
  have hs1 : lam / (1 + lam) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  refine Finset.sum_nonneg fun a _ => mul_nonneg (patWeight_nonneg' hr a) ?_
  rw [StepOne.zHeld_empty]
  have hθ : ∀ i : V, 1 ≤ StepOne.two ({j} : Finset V) i := StepOne.two_pos _
  have hg : ∀ (b : V → Bool) (l : List (V × ℕ)),
      0 ≤ StepOne.gAt (StepOne.chain P p lam) (fun _ => 1) P x b l :=
    StepOne.gAt_nonneg StepOne.StabMonoAt_holds StepOne.StabUniqueAt_holds
      StepOne.StabSpecAt_holds h0 hN x
  refine le_of_eq_of_le (StepOne.stabAt_zero StepOne.StabSpecAt_holds
    StepOne.StabUniqueAt_holds hN hθ (initConf β a)).symm
    (StepOne.StabMonoAt_holds V _ hN _ hθ _ _ _ (fun ζ => ?_) _)
  split
  · refine mul_nonneg (mul_nonneg (sub_nonneg.2 hs1) hp.1) ?_
    exact (StepOne.ValMono_holds V P _ p D h0 hs0 hs1 hp.1 hp.2 StepOne.wAll StepOne.wAll _ _
      (fun _ _ => ⟨by simp [StepOne.wAll], le_rfl⟩) (fun b l => ⟨hg b l, le_rfl⟩) _ _ _).1
  · exact le_rfl

/-! ## The two ends -/

theorem releaseBlock_of_ends
    (hChain : ChainPiece) (hSub : SubPiece) (hReach : ReachPiece)
    (hErrT : FirstErrorTorus) (hLateT : LateNearbyTorus) (hSumT : LateSumSmall)
    (hHeld : StepOne.HeldLe.{0})
    (hInterp : InterpPiece) (hRelOne : RelOnePiece) (hRelGain : RelGainPiece)
    (hRule : RuleThreePiece) (hErr : ErrPiece) (hFirstErr : FirstErrPiece) (hDBound : DBoundPiece)
    (hSupport : SupportPiece) (hKernel : KernelPiece) (hSlot : SlotBound) (hPoly : PolyPiece)
    (hStep : StepBound) (hGrow : GrowPiece)
    (hCoef : FirstCoefPiece) (hPair : PairPiece) (hAlone : FirstReleasePiece) :
    ReleaseBlock := by
  intro hBridge hMass hTorus
  refine ⟨?_, hAlone hBridge hMass hTorus⟩
  intro d hd lam hlam q hq C₀ hC₀
  have hs0 : 0 < sOf lam := div_pos hlam (by linarith)
  obtain ⟨c, hc, hker⟩ := hKernel hMass hTorus d hd
  obtain ⟨KE, hKE, herr⟩ := hErr hInterp hRelOne hRelGain hRule hHeld lam hlam q
  obtain ⟨CS, εS, hCS, hεS, hslot⟩ := hSlot lam hlam q (by omega) c hc
  obtain ⟨deg, B, εP, hεP, hpoly⟩ := hPoly hSupport hStep hGrow lam hlam q (by omega) c hc
  obtain ⟨αF, hαF, hF⟩ := hErrT d hd lam hlam (2 * q)
  obtain ⟨CL, hCL, hL⟩ := hSumT d hd lam hlam q (by omega)
  obtain ⟨C1, α1, hC1, hα1, h1⟩ := hCoef d hd lam hlam q hq
  obtain ⟨CP, αP, hCP, hαP, hP2⟩ := hPair d hd lam hlam q hq C₀ hC₀
  set Kmid : ℝ := q * KE * CS * (18 + 16 * lam) with hKmid
  have hKmid0 : 0 ≤ Kmid := by positivity
  set ε₀ : ℝ := min (min εS εP) (min 1 (sOf lam / (4 * (Kmid + 1)))) with hε₀def
  have hε₀ : 0 < ε₀ :=
    lt_min (lt_min hεS hεP) (lt_min one_pos (div_pos hs0 (by positivity)))
  obtain ⟨αK, hαK, hαK4, hK⟩ := hker ε₀ hε₀
  have hC : 0 < C1 + q * CS + CS + CL + CP + 2 := by positivity
  refine ⟨sOf lam / 4, C1 + q * CS + CS + CL + CP + 2, min αK (min αF (min α1 αP)), B, q, deg,
    by positivity, hC, lt_min hαK (lt_min hαF (lt_min hα1 hαP)), fun α hα => ?_⟩
  set C : ℝ := C1 + q * CS + CS + CL + CP + 2 with hCdef
  have hqCS : (0 : ℝ) ≤ q * CS := by positivity
  have hαK' : α ∈ Set.Ioc (0 : ℝ) αK := ⟨hα.1, hα.2.trans (min_le_left _ _)⟩
  have hαF' : α ∈ Set.Ioc (0 : ℝ) αF :=
    ⟨hα.1, hα.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hα1' : α ∈ Set.Ioc (0 : ℝ) α1 :=
    ⟨hα.1, hα.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hαP' : α ∈ Set.Ioc (0 : ℝ) αP :=
    ⟨hα.1, hα.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hα4 : α ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨hα.1, hαK'.2.trans hαK4⟩
  obtain ⟨NK, hNK⟩ := hK α hαK'
  obtain ⟨NF, hNF⟩ := hF α hαF'
  obtain ⟨Nn, hNn⟩ := hLateT d hd lam hlam (2 * q) α hα4
  obtain ⟨Ns, hNs⟩ := hL α hα4
  obtain ⟨N1, hN1⟩ := h1 α hα1'
  obtain ⟨N2, hN2⟩ := hP2 α hαP'
  refine ⟨max NK (max NF (max Nn (max Ns (max N1 N2)))), fun N _ hN hodd => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hNK', hNF', hNn', hNs', hN1', hN2'⟩ := hN
  obtain ⟨hεle, hsum, hKer, hadm⟩ := hNK N hNK' hodd
  set P : Torus d N → Torus d N → ℝ := fun x y => torusStep α (y - x) with hPdef
  set ε : ℝ := torusEps d N α with hεdef
  have hε0 : 0 ≤ ε := (hKer.nonneg 0 0).trans (hKer.le 0 0)
  have hεS' : ε ≤ εS := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεP' : ε ≤ εP := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε1 : ε ≤ 1 := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεK : Kmid * ε ≤ sOf lam / 4 := by
    have h : ε ≤ sOf lam / (4 * (Kmid + 1)) :=
      hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨γ0, hcoef, hinv, hB⟩ := hpoly (Torus d N) P ε hKer hεP'
  have hzero : ∀ p r : ℝ, polyTwo (0 : ℕ → ℕ → ℝ) deg p r = 0 := by
    intro p r
    simp [polyTwo]
  set γ : Finset (Torus d N) → ℕ → ℕ → ℝ :=
    fun A => if 2 ≤ A.card ∧ A.card ≤ q then γ0 A else 0 with hγ
  have hγcoef : ∀ (A : Finset (Torus d N)), 2 ≤ A.card → ∀ p r : ℝ,
      polyTwo (γ A) deg p r = coef q P (sOf lam) p r (2 * q) A := by
    intro A hA p r
    by_cases h : A.card ≤ q
    · simp only [hγ, ite_eq_left (And.intro hA h), ← hcoef]
    · rw [coef_eq_zero hSupport q P _ p r _ A (Or.inr (by omega))]
      simp only [hγ, ite_eq_right (fun h' : 2 ≤ A.card ∧ A.card ≤ q => h h'.2), hzero]
  refine ⟨γ0 {0}, γ, ?_, ?_, ?_, fun p hp r hr hrs => ?_⟩
  · intro A z i j
    have hcard : (A.image (· + z)).card = A.card :=
      Finset.card_image_of_injective _ (add_left_injective z)
    simp only [hγ, hcard]
    split
    · exact hinv A z i j
    · rfl
  · intro A i j h
    simp only [hγ] at h
    split at h
    · assumption
    · exact absurd rfl h
  · intro v
    refine le_trans (Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => ?_) (hB v)
    simp only [hγ]
    split
    · exact le_rfl
    · simp
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
  have hp1 : p < 1 := hp.2
  have hpI : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  have hnet : Net P p lam := ⟨hKer.nonneg, hKer.sum, hKer.symm, hadm p lam hp0 hp1 hlam⟩
  have hS := hslot (Torus d N) P ε p r hKer hεS' hpI hr hrs
  have hmu : ∀ (a : ℕ) (j x : Torus d N) (𝒜 : Finset (Finset (Torus d N))),
      (∀ A ∈ 𝒜, j ∈ A ∧ x ∈ A) →
      ∑ A ∈ 𝒜, ∑ S : Finset (Torus d N), |mu P (sOf lam) p r (2 * q) a (S, A, ∅)| ≤
        ∑ τ : Term (Torus d N),
          if Has τ j ∧ Has τ x then |mu P (sOf lam) p r (2 * q) a τ| else 0 :=
    fun a j x 𝒜 h =>
      sum_through (fun τ => |mu P (sOf lam) p r (2 * q) a τ|) (fun _ => abs_nonneg _) 𝒜 j x h
  refine ⟨?_, fun β hβ => ?_, fun hrs2 v w hvw => ?_⟩
  · -- the scalar `A_0`
    have h01 := hN1 N hN1' hodd p hp r hr hrs
    have htail : ∀ a ∈ Finset.Ico 2 q,
        |∑ S : Finset (Torus d N), mu P (sOf lam) p r (2 * q) a (S, {0}, ∅)| ≤ CS * ε ^ 3 := by
      intro a ha
      rw [Finset.mem_Ico] at ha
      have h := hmu a 0 0 {{0}} (by simp)
      simp only [Finset.sum_singleton, and_self] at h
      refine (Finset.abs_sum_le_sum_abs _ _).trans (h.trans ?_)
      refine (((hS a (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).1 0).2 ha.1).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0 hε1 (by omega)) hCS.le
    have hsplit : polyTwo (γ0 {0}) deg p r =
        (∑ S : Finset (Torus d N), mu P (sOf lam) p r (2 * q) 1 (S, {0}, ∅)) +
          ∑ a ∈ Finset.Ico 2 q,
            ∑ S : Finset (Torus d N), mu P (sOf lam) p r (2 * q) a (S, {0}, ∅) := by
      rw [← hcoef]
      exact Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    have hrest : |∑ a ∈ Finset.Ico 2 q,
        ∑ S : Finset (Torus d N), mu P (sOf lam) p r (2 * q) a (S, {0}, ∅)|
          ≤ q * (CS * ε ^ 3) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum htail).trans ?_)
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le q 2) (by positivity)
    rw [hsplit, add_sub_right_comm]
    refine (abs_add_le _ _).trans ((add_le_add h01 hrest).trans ?_)
    have : (C1 + q * CS) * ε ^ 3 ≤ C * ε ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · -- the expansion of the excess
    refine ⟨bigZsum P p lam (2 * q) r β, ((hNs N hNs' hodd r hr β).1 p hp), ?_⟩
    intro T X
    set Z : ℝ := bigZsum P p lam (2 * q) r β with hZdef
    set Nw : Data (Torus d N) := StepOne.chain P p lam with hNw
    have hmodel := releaseModelEnd_of_pieces hChain hSub hReach hBridge d N lam α r p hlam
      hr.1 hr.2 hp0.le hp1 hsum β
    have hZ0 : 0 ≤ Z := (hNs N hNs' hodd r hr β).1 p hp
    have hbz : ∀ j x : Torus d N, 0 ≤ bigZ P p lam (2 * q) r β j ∅ x :=
      fun j x => bigZ_nonneg hnet hpI hlam hr _ β j x
    have hreach : ∀ A, reach Nw r β A = reachProb d N lam α r p β A := hmodel.2
    have hreach0 : ∀ A, 0 ≤ reachProb d N lam α r p β A := fun A => MeasureTheory.measureReal_nonneg
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun v _ => hreach0 _
    set M : ℕ → ℝ := fun a => ∑ τ : Term (Torus d N),
      mu P (sOf lam) p r (2 * q) a τ * dval Nw r β τ with hM
    set K : ℕ → ℝ := fun a => ∑ τ : Term (Torus d N),
      mu P (sOf lam) p r (2 * q) a τ * kept Nw r β τ with hKdef
    set E : ℕ → ℝ := fun a => ∑ τ : Term (Torus d N),
      mu P (sOf lam) p r (2 * q) a τ * err P p lam r (2 * q) β τ with hE
    have hunroll : ∀ n, M 0 = (∑ a ∈ Finset.range n, K a) + (∑ a ∈ Finset.range n, E a) + M n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h : M n = K n + E n + M (n + 1) := sum_mu_step P p lam r (2 * q) β n
        rw [ih, h, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
    have hM0 : M 0 = excess d N lam α r p β := by
      rw [hmodel.1]
      exact sum_mu_zero P (sOf lam) p r (2 * q) (dval Nw r β)
    have hK0 : K 0 = 0 := by
      refine (sum_mu_zero P (sOf lam) p r (2 * q) (kept Nw r β)).trans
        (Finset.sum_eq_zero fun v _ => ?_)
      simp [kept]
    have hKsum : ∑ a ∈ Finset.range q, K a =
        polyTwo (γ0 {0}) deg p r * T +
          ∑ A : Finset (Torus d N), polyTwo (γ A) deg p r * reachProb d N lam α r p β A := by
      rw [Finset.sum_range_eq_add_Ico K (by omega : 0 < q), hK0, zero_add]
      have hA : ∑ a ∈ Finset.Ico 1 q, K a =
          ∑ A : Finset (Torus d N),
            coef q P (sOf lam) p r (2 * q) A * reachProb d N lam α r p β A := by
        simp only [hKdef, sum_mu_kept, hreach]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun A _ => by rw [coef, Finset.sum_mul]
      have hsing : (Finset.univ.filter fun A : Finset (Torus d N) => A.card = 1) =
          Finset.univ.image fun v : Torus d N => {v} := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.card_eq_one]
        exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩
      have hT : polyTwo (γ0 {0}) deg p r * T =
          ∑ A : Finset (Torus d N),
            if A.card = 1 then polyTwo (γ0 {0}) deg p r * reachProb d N lam α r p β A else 0 := by
        rw [← Finset.sum_filter, hsing,
          Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h), ← Finset.mul_sum]
        rfl
      rw [hA, hT, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases h1 : A.card = 1
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
        have hv : γ0 {v} = γ0 {0} := by
          funext i j
          have h := hinv {0} v i j
          rwa [Finset.image_singleton, zero_add] at h
        have hγv : γ {v} = 0 := by simp [hγ]
        rw [ite_eq_left h1, hγv, hzero, hcoef, hv]
        ring
      rw [ite_eq_right h1, zero_add]
      by_cases h0 : A.card = 0
      · have hγ0 : γ A = 0 := by simp [hγ, h0]
        rw [coef_eq_zero hSupport q P _ p r _ A (Or.inl (Finset.card_eq_zero.1 h0)), hγ0, hzero]
      rw [hγcoef A (by omega)]
    have hX : X = E 0 + (∑ a ∈ Finset.Ico 1 q, E a) + M q := by
      have h := hunroll q
      rw [hM0, hKsum, Finset.sum_range_eq_add_Ico E (by omega : 0 < q)] at h
      show excess d N lam α r p β - polyTwo (γ0 {0}) deg p r * T
        - ∑ A : Finset (Torus d N), polyTwo (γ A) deg p r * reachProb d N lam α r p β A = _
      rw [h]
      ring
    have hfirst : sOf lam / 2 * Z ≤ E 0 ∧ E 0 ≤ Z := by
      have he : E 0 = ∑ v, err P p lam r (2 * q) β (∅, ∅, {v}) :=
        sum_mu_zero P (sOf lam) p r (2 * q) (err P p lam r (2 * q) β)
      have hv : ∀ v, sOf lam / 2 * bigZ P p lam (2 * q) r β v ∅ v
            ≤ err P p lam r (2 * q) β (∅, ∅, {v}) ∧
          err P p lam r (2 * q) β (∅, ∅, {v}) ≤ bigZ P p lam (2 * q) r β v ∅ v := by
        intro v
        rw [hFirstErr hInterp lam hlam (2 * q) (Torus d N) P p r β hnet hp0 hp1 hr v]
        constructor
        · rw [bigZ, Finset.mul_sum]
          refine Finset.sum_le_sum fun a _ => ?_
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hNF N hNF' hodd p hp v (initConf β a)).2.1
            (patWeight_nonneg' hr a)
        · exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (hNF N hNF' hodd p hp v (initConf β a)).2.2 (patWeight_nonneg' hr a)
      rw [he, hZdef, bigZsum, Finset.mul_sum]
      exact ⟨Finset.sum_le_sum fun v _ => (hv v).1, Finset.sum_le_sum fun v _ => (hv v).2⟩
    have hnear : ∀ j : Torus d N,
        ∑ x ∈ Finset.univ.erase j, P j x * bigZ P p lam (2 * q) r β j ∅ x
          ≤ (1 + 16 * (1 + lam)) * bigZ P p lam (2 * q) r β j ∅ j := by
      intro j
      simp only [bigZ, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun a _ => ?_
      have h := mul_le_mul_of_nonneg_left (hNn N hNn' hodd p hp j (initConf β a))
        (patWeight_nonneg' hr a)
      rw [Finset.mul_sum, mul_left_comm] at h
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h
      simp only [hPdef]
      ring
    have hmid : ∀ a ∈ Finset.Ico 1 q, |E a| ≤ KE * CS * (18 + 16 * lam) * ε * Z := by
      intro a ha
      rw [Finset.mem_Ico] at ha
      set m : Term (Torus d N) → ℝ := fun τ => |mu P (sOf lam) p r (2 * q) a τ| with hm
      have hstep1 : |E a| ≤ ∑ τ : Term (Torus d N), m τ *
          (KE * ∑ j, ∑ x, if Has τ j ∧ Has τ x then bigZ P p lam (2 * q) r β j ∅ x else 0) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
        rw [abs_mul]
        by_cases h0 : mu P (sOf lam) p r (2 * q) a τ = 0
        · simp [hm, h0]
        obtain ⟨hFS, hdisj, hScard, -, hCcard⟩ :=
          hSupport (Torus d N) P (sOf lam) p r (2 * q) a τ h0
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact herr (Torus d N) P p r β hnet hp hr τ.1 τ.2.1 τ.2.2 hFS hdisj (by omega)
          (hCcard.trans (by gcongr; exact ha.2.le))
      have hswap : ∑ τ : Term (Torus d N), m τ *
            (KE * ∑ j, ∑ x, if Has τ j ∧ Has τ x then bigZ P p lam (2 * q) r β j ∅ x else 0) =
          KE * ∑ j, ∑ x, bigZ P p lam (2 * q) r β j ∅ x *
            ∑ τ : Term (Torus d N), if Has τ j ∧ Has τ x then m τ else 0 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun τ _ => ?_
        split <;> ring
      have hrow : ∀ j : Torus d N, ∑ x, bigZ P p lam (2 * q) r β j ∅ x *
            (∑ τ : Term (Torus d N), if Has τ j ∧ Has τ x then m τ else 0) ≤
          CS * ε ^ a * ((18 + 16 * lam) * bigZ P p lam (2 * q) r β j ∅ j) := by
        intro j
        have hSa := hS a (Finset.mem_Icc.2 ⟨ha.1, ha.2.le⟩)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hdiag : bigZ P p lam (2 * q) r β j ∅ j *
              (∑ τ : Term (Torus d N), if Has τ j ∧ Has τ j then m τ else 0) ≤
            CS * ε ^ a * bigZ P p lam (2 * q) r β j ∅ j := by
          rw [mul_comm (CS * ε ^ a)]
          simp only [and_self]
          exact mul_le_mul_of_nonneg_left (hSa.1 j).1 (hbz j j)
        have hoff : ∑ x ∈ Finset.univ.erase j, bigZ P p lam (2 * q) r β j ∅ x *
              (∑ τ : Term (Torus d N), if Has τ j ∧ Has τ x then m τ else 0) ≤
            CS * ε ^ a * ((1 + 16 * (1 + lam)) * bigZ P p lam (2 * q) r β j ∅ j) := by
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (hnear j) (by positivity))
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x hx => ?_
          have hjx : j ≠ x := (Finset.ne_of_mem_erase hx).symm
          refine (mul_le_mul_of_nonneg_left (hSa.2 j x hjx).1 (hbz j x)).trans (le_of_eq ?_)
          ring
        refine (add_le_add hdiag hoff).trans (le_of_eq ?_)
        ring
      refine hstep1.trans (hswap.le.trans ?_)
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hrow j) hKE.le).trans ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hZs : ∑ j, bigZ P p lam (2 * q) r β j ∅ j = Z := rfl
      rw [hZs]
      have hpow : ε ^ a ≤ ε := by
        simpa using pow_le_pow_of_le_one hε0 hε1 ha.1
      have h18 : (0 : ℝ) ≤ 18 + 16 * lam := by linarith
      calc KE * (CS * ε ^ a * ((18 + 16 * lam) * Z))
          = KE * CS * (18 + 16 * lam) * Z * ε ^ a := by ring
        _ ≤ KE * CS * (18 + 16 * lam) * Z * ε :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = KE * CS * (18 + 16 * lam) * ε * Z := by ring
    have hmidsum : |∑ a ∈ Finset.Ico 1 q, E a| ≤ Kmid * ε * Z := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hmid).trans ?_)
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have h18 : (0 : ℝ) ≤ 18 + 16 * lam := by linarith
      have h0 : 0 ≤ KE * CS * (18 + 16 * lam) * ε * Z := by positivity
      refine (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le q 1 : ((q - 1 : ℕ) : ℝ) ≤ q) h0).trans (le_of_eq ?_)
      rw [hKmid]
      ring
    have hlast : |M q| ≤ CS * ε ^ q * T := by
      set m : Term (Torus d N) → ℝ := fun τ => |mu P (sOf lam) p r (2 * q) q τ| with hm
      have hstep1 : |M q| ≤ ∑ τ : Term (Torus d N),
          m τ * ∑ j, if Has τ j then reachProb d N lam α r p β {j} else 0 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
        rw [abs_mul]
        by_cases h0 : mu P (sOf lam) p r (2 * q) q τ = 0
        · simp [hm, h0]
        obtain ⟨hFS, hdisj, -, hne, -⟩ :=
          hSupport (Torus d N) P (sOf lam) p r (2 * q) q τ h0
        obtain ⟨j, hj⟩ := hne (by omega)
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h := hDBound (Torus d N) P p lam r β hnet hp0 hp1 hlam hr τ.1 τ.2.1 τ.2.2 hFS
          hdisj j hj
        rw [hreach] at h
        refine h.trans (le_trans (le_of_eq ?_) (Finset.single_le_sum
          (f := fun j => if Has τ j then reachProb d N lam α r p β {j} else 0)
          (fun i _ => by split; exacts [hreach0 _, le_rfl]) (Finset.mem_univ j)))
        rw [ite_eq_left (show Has τ j from Or.inr (Or.inl hj))]
      have hswap : ∑ τ : Term (Torus d N),
            m τ * (∑ j, if Has τ j then reachProb d N lam α r p β {j} else 0) =
          ∑ j, reachProb d N lam α r p β {j} *
            ∑ τ : Term (Torus d N), if Has τ j then m τ else 0 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun τ _ => ?_
        split <;> ring
      refine hstep1.trans (hswap.le.trans ?_)
      rw [show T = ∑ j, reachProb d N lam α r p β {j} from rfl, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_comm (CS * ε ^ q)]
      exact mul_le_mul_of_nonneg_left (((hS q (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)).1 j).1)
        (hreach0 _)
    have hCSC : CS * ε ^ q * T ≤ C * ε ^ q * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hT0
    have hKZ : Kmid * ε * Z ≤ sOf lam / 4 * Z := mul_le_mul_of_nonneg_right hεK hZ0
    have hmid' := abs_le.1 hmidsum
    have hlast' := abs_le.1 hlast
    refine ⟨?_, ?_, fun hp8 => ?_⟩
    · rw [hX]
      linarith [hfirst.1, hmid'.1, hlast'.1]
    · rw [hX]
      have hs1 : sOf lam ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      have h2 : (1 + sOf lam / 4) * Z ≤ C * Z :=
        mul_le_mul_of_nonneg_right (by linarith) hZ0
      linarith [hfirst.2, hmid'.2, hlast'.2]
    · refine ((hNs N hNs' hodd r hr β).2 p ⟨hp.1, hp8⟩).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hT0
  · -- the sets through two given sites
    have h2 := hN2 N hN2' hodd p hp r hr hrs2 v w hvw
    have hPvw : torusStep α (v - w) = P v w := by
      rw [hKer.symm v w]
    set 𝒜 := Finset.univ.filter (fun A : Finset (Torus d N) => v ∈ A ∧ w ∈ A) with h𝒜
    set t : Finset (Torus d N) → ℝ :=
      fun A => if A = {v, w} then 2 * bStar lam p r * torusStep α (v - w) ^ 3 else 0 with ht
    have hbound : ∑ A ∈ 𝒜, |polyTwo (γ A) deg p r - t A| ≤
        (∑ A ∈ 𝒜, |coef 3 P (sOf lam) p r (2 * q) A - t A|) +
          ∑ a ∈ Finset.Ico 3 q, ∑ A ∈ 𝒜,
            ∑ S : Finset (Torus d N), |mu P (sOf lam) p r (2 * q) a (S, A, ∅)| := by
      rw [Finset.sum_comm (s := Finset.Ico 3 q), ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun A hA => ?_
      have hvA : v ∈ A ∧ w ∈ A := (Finset.mem_filter.1 hA).2
      have h2c : 2 ≤ A.card := Finset.one_lt_card.2 ⟨v, hvA.1, w, hvA.2, hvw⟩
      have hsplit : coef q P (sOf lam) p r (2 * q) A = coef 3 P (sOf lam) p r (2 * q) A +
          ∑ a ∈ Finset.Ico 3 q,
            ∑ S : Finset (Torus d N), mu P (sOf lam) p r (2 * q) a (S, A, ∅) :=
        (Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 3) (by omega : 3 ≤ q)).symm
      rw [hγcoef A h2c, hsplit, add_sub_right_comm]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
    have hpair : ∑ A ∈ 𝒜, |coef 3 P (sOf lam) p r (2 * q) A - t A| ≤
        CP * ε ^ 2 * P v w * (P v w + ε ^ 2) := by
      rw [← hPvw]
      convert h2 using 6
    have htail : ∑ a ∈ Finset.Ico 3 q, ∑ A ∈ 𝒜,
          ∑ S : Finset (Torus d N), |mu P (sOf lam) p r (2 * q) a (S, A, ∅)| ≤
        q * (CS * ε ^ 2 * P v w * (P v w + ε ^ 2)) := by
      have hPP : 0 ≤ P v w * (P v w + ε ^ 2) :=
        mul_nonneg (hKer.nonneg _ _) (add_nonneg (hKer.nonneg _ _) (sq_nonneg _))
      have ha : ∀ a ∈ Finset.Ico 3 q, ∑ A ∈ 𝒜,
            ∑ S : Finset (Torus d N), |mu P (sOf lam) p r (2 * q) a (S, A, ∅)| ≤
          CS * ε ^ 2 * P v w * (P v w + ε ^ 2) := by
        intro a ha
        rw [Finset.mem_Ico] at ha
        refine (hmu a v w 𝒜 (fun A hA => (Finset.mem_filter.1 hA).2)).trans ?_
        refine (((hS a (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).2 v w hvw).2 (by omega)).trans ?_
        have h : CS * ε ^ (a - 1) ≤ CS * ε ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0 hε1 (by omega)) hCS.le
        have h' := mul_le_mul_of_nonneg_right h hPP
        simpa only [mul_assoc] using h'
      refine (Finset.sum_le_sum ha).trans ?_
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have h0 : 0 ≤ CS * ε ^ 2 * P v w * (P v w + ε ^ 2) := by
        rw [mul_assoc (CS * ε ^ 2)]
        exact mul_nonneg (by positivity) hPP
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le q 3) h0
    have hgoal : ∑ A ∈ 𝒜, |polyTwo (γ A) deg p r - t A| ≤
        C * ε ^ 2 * P v w * (P v w + ε ^ 2) := by
      refine hbound.trans ((add_le_add hpair htail).trans ?_)
      have h0 : 0 ≤ ε ^ 2 * (P v w * (P v w + ε ^ 2)) :=
        mul_nonneg (sq_nonneg _)
          (mul_nonneg (hKer.nonneg _ _) (add_nonneg (hKer.nonneg _ _) (sq_nonneg _)))
      have h := mul_le_mul_of_nonneg_right (show CP + q * CS ≤ C by linarith) h0
      nlinarith [h]
    rw [hPvw]
    simp only [ht, hPvw] at hgoal
    convert hgoal using 6

/-- **`ReleaseBlock` from the rows.** -/
theorem releaseBlock_of_pieces
    -- the objects on the torus
    (hChain : ChainPiece) (hSub : SubPiece) (hReach : ReachPiece)
    -- the first release error
    (hErrT : FirstErrorTorus) (hLateT : LateNearbyTorus) (hSumT : LateSumSmall)
    (hHeld : StepOne.HeldLe.{0})
    -- identities and errors
    (hInterp : InterpPiece) (hRelOne : RelOnePiece) (hRelGain : RelGainPiece)
    (hRule : RuleThreePiece) (hErr : ErrPiece) (hFirstErr : FirstErrPiece) (hDBound : DBoundPiece)
    -- the coefficients
    (hSupport : SupportPiece) (hKernel : KernelPiece) (hGrow : GrowPiece) (hCycle : CyclePiece)
    (hRow : StepRowPiece) (hStepDom : StepDomPiece) (hFirst : FirstDomPiece)
    (hAsm : SlotAsmPiece) (hPoly : PolyPiece)
    -- the release as a tree
    (hQueue : TreeQueuePiece) (hFubini : TreeFubiniPiece) (hReads : TreeReadsPiece)
    (hNoHit : TreeNoHitPiece) (hCube : CubeCoefPiece) (hMono : CubeMonoPiece)
    -- the first and the second release
    (hCoefAsm : FirstCoefAsmPiece) (hFacts : FirstFactsPiece) (hOne : LevelOnePiece)
    (hPath : FirstPathPiece) (hMean : MeanLeadPiece) (hPathOne : PathOnePiece)
    (hPathTwo : PathTwoPiece) (hSup : Sup3TorusPiece) (hPairAsm : PairAsmPiece)
    (hSecond : SecondFactsPiece) (hTwo : LevelTwoPiece) (hLead : SecondLeadPiece)
    (hZero : SecondZeroPiece) (hSite : SitePiece) (hAloneAsm : FirstReleaseAsmPiece)
    (hLowAsm : LowAsmPiece) (hLowPath : LowPathPiece) : ReleaseBlock :=
  releaseBlock_of_ends hChain hSub hReach hErrT hLateT hSumT hHeld hInterp hRelOne hRelGain
    hRule hErr hFirstErr hDBound hSupport hKernel
    (slotBound_of_pieces hGrow hCycle hRow hStepDom hFirst hAsm hQueue hFubini hReads hNoHit
      hCube hMono hSupport)
    hPoly (hRow hQueue hFubini hReads hNoHit hCube hMono) hGrow
    (firstCoef_of_rows hCoefAsm hFacts hOne hQueue hFubini hCube hReads hPath hMean hPathOne
      hPathTwo hKernel hSup)
    (pair_of_rows hPairAsm hFacts hSecond hOne hTwo hQueue hFubini hCube hReads hPath hMean
      hPathOne hPathTwo hLead hZero hSite hKernel hSup)
    (firstRelease_of_rows hAloneAsm hLowAsm hFacts hOne hQueue hFubini hCube hReads hPath hMean
      hPathOne hPathTwo hLowPath hSite hKernel hSup hInterp hRelOne hFirstErr hDBound hRule
      StepOne.StabMonoAt_holds hHeld hErrT hLateT
      (releaseModelEnd_of_pieces hChain hSub hReach))

end Release
end StageB
end ArwLongrange
