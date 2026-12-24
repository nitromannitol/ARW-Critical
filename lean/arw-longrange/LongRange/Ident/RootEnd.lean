/-
The second and third clause of the identification, from the tree alone (lines 301-304 of the
text): `r_h` to second order, and two lookbacks give nearly the same `r_h`.

On `[1/16, 1/8]` the killing is strong and `A_h = 1 / 𝒯_h` is read off the tree. `LaurentPiece`
says that `A_h` is close to a Laurent polynomial on `[1/16, 1]`, and `InterpolatePiece` carries a
bound from the small interval to `p = 1`. There the derivative in `r` gives the root.
-/
import LongRange.StageBIdent
import LongRange.Tree.BranchReal
import LongRange.Tree.OperatorPiece
import LongRange.Ident.InterpolatePiece

open Polynomial ArwMonotonicity

namespace ArwLongrange
namespace StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ}

/-! ## The tree at strong killing -/

private lemma visits_zero (P : G → ℝ) (s r p : ℝ) (l : List ℕ) :
    visits P s r p l (fun _ => (0 : ℝ)) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    funext t
    have h0 : ∀ o : Option Bool,
        oldSum r o (fun a _ => emitSum s p a fun _ _ => (0 : ℝ)) = 0 := by
      intro o; cases o <;> simp [oldSum, emitSum]
    simp [visits, visit, ih, h0]

private lemma series_zero (P : G → ℝ) (s r p : ℝ) (j : ℕ) :
    nu (h := h) P s r p ((meanOp P s r p)^[j] fun _ => 0) = 0 := by
  have hM : meanOp P s r p (fun _ : TState G h => (0 : ℝ)) = fun _ => 0 := by
    funext t; simp [meanOp, visits_zero]
  rw [Function.iterate_fixed hM]
  simp [nu, rootMean, visits_zero, oldSum, emitSum]

private lemma sol_of_ne {P : G → ℝ} {s r p : ℝ} (hne : branchA P s r p h ≠ 0) :
    ∃ V : TState G h → ℝ, IsSol P s r p (fun _ => 0) 1 V (-branchA P s r p h) := by
  unfold branchA at hne ⊢
  split_ifs at hne ⊢ with H
  · exact ⟨H.choose.1, by rw [neg_neg]; exact H.choose_spec⟩
  · exact absurd rfl hne

private lemma sOf_bounds {lam : ℝ} (hlam : 0 < lam) : 0 < sOf lam ∧ sOf lam < 1 := by
  unfold sOf
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

/-- At strong killing `A_h = 1 / 𝒯_h`, and `𝒯_h ≥ 1` is the series of the new visits. -/
private lemma strong (hOp : OperatorPiece) (hSys : SystemPiece) (hExp : ExpansionPiece)
    (hSK : StrongKillingPiece) (hNew : TreeNewPiece) (h : ℕ) (hh : 1 ≤ h) (lam : ℝ)
    (hlam : 0 < lam) : ∃ δ₀ ρ : ℝ, 0 < δ₀ ∧ 0 < ρ ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r p : ℝ, |r - sOf lam| ≤ ρ → p ∈ Set.Icc (1 / 16 : ℝ) (1 / 8) →
        ∃ T : ℝ, 1 ≤ T ∧ HasSum (fun m => newDepthMean P (sOf lam) r p h m) T ∧
          branchA P (sOf lam) r p h = 1 / T := by
  obtain ⟨δe, ρe, Ce, hδe, hρe, hCe, He⟩ := hExp h hh lam hlam
  obtain ⟨δk, ρk, hδk, hρk, Hk⟩ := hSK h hh lam hlam
  obtain ⟨δr, ρr, hδr, hρr, Hr⟩ := branchA_ofReal hOp hSys h hh lam hlam
  refine ⟨min δe (min δk (min δr (1 / (2 * Ce)))), min ρe (min ρk (min ρr (1 / 2))),
    lt_min hδe (lt_min hδk (lt_min hδr (by positivity))),
    lt_min hρe (lt_min hρk (lt_min hρr (by norm_num))), ?_⟩
  intro G _ _ P δ hP hδ r p hr hp
  simp only [le_min_iff] at hδ hr
  obtain ⟨hδ1, hδ2, hδ3, hδ4⟩ := hδ
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hr
  have hp1 : p ∈ Set.Icc (1 / 16 : ℝ) 1 := ⟨hp.1, hp.2.trans (by norm_num)⟩
  have hne : branchA P (sOf lam) r p h ≠ 0 := by
    intro h0
    have hnear : NearPar lam ρe (r : ℂ) (p : ℂ) := by
      refine ⟨?_, p, hp1, by simpa using hρe.le⟩
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hr1
    have H := (He G P δ hP hδ1 (r : ℂ) (p : ℂ) hnear).1
    rw [Hr G P δ hP hδ3 r p hr3 hp1, h0] at H
    have hb : 1 - bOf lam (r : ℂ) (p : ℂ) = ((1 - p * (uOf lam + r) : ℝ) : ℂ) := by
      simp [bOf]
    rw [Complex.ofReal_zero, zero_sub, norm_neg, hb, Complex.norm_real, Real.norm_eq_abs] at H
    have hCδ : Ce * δ ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hδ4 hCe.le
      rwa [show Ce * (1 / (2 * Ce)) = 1 / 2 by field_simp] at this
    have hu : uOf lam + r = 1 + (r - sOf lam) := by unfold uOf; ring
    have hr5 := abs_le.1 hr4
    have h1 : p * (uOf lam + r) ≤ 1 / 8 * (3 / 2) := by
      rw [hu]
      exact mul_le_mul hp.2 (by linarith [hr5.2]) (by linarith [hr5.1]) (by norm_num)
    have h2 := le_abs_self (1 - p * (uOf lam + r))
    linarith
  obtain ⟨V, hV⟩ := sol_of_ne hne
  obtain ⟨hsum, h1, hid⟩ := Hk G P δ hP hδ2 r p hr2 hp
  have H := (hid (fun _ => 0) 1 V _ ⟨0, fun _ => by simp⟩ hV).2
  simp only [series_zero, tsum_zero, zero_sub, neg_mul, neg_neg] at H
  refine ⟨_, h1, ?_, ?_⟩
  · have e : (fun m => newDepthMean P (sOf lam) r p h m) = fun j => nu P (sOf lam) r p
        ((meanOp P (sOf lam) r p)^[j] (Ffun (G := G) (h := h))) :=
      funext fun j => (hNew G P δ hP ℝ (sOf lam) r p h hh j).symm
    rw [e]; exact hsum.hasSum
  · rw [eq_div_iff (by linarith)]; exact H.symm

/-! ## `A_h` near a Laurent polynomial, and its slope at `p = 1` -/

private lemma laurent (hOp : OperatorPiece) (hSys : SystemPiece) (hLaur : LaurentPiece) (h : ℕ)
    (hh : 1 ≤ h) (lam : ℝ) (hlam : 0 < lam) : ∃ δ₀ ρ C : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ 0 < C ∧
    ∀ j : ℕ, 1 ≤ j → ∃ N : ℕ,
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r : ℝ, |r - sOf lam| ≤ ρ → ∃ Q : ℝ[X], Q.natDegree ≤ 2 * N ∧
        ∀ p ∈ Set.Icc (1 / 16 : ℝ) 1,
          |branchA P (sOf lam) r p h - Q.eval p / p ^ N| ≤ (C * δ) ^ j := by
  obtain ⟨δl, ρl, Cl, hδl, hρl, hCl, Hl⟩ := hLaur h hh lam hlam 0
  obtain ⟨δs, ρs, Cs, hδs, hρs, -, Hs⟩ := hSys h hh lam hlam
  obtain ⟨δr, ρr, hδr, hρr, Hr⟩ := branchA_ofReal hOp hSys h hh lam hlam
  refine ⟨min δl (min δs δr), min ρl (min ρs ρr), Cl, lt_min hδl (lt_min hδs hδr),
    lt_min hρl (lt_min hρs hρr), hCl, fun j hj => ?_⟩
  obtain ⟨N, HN⟩ := Hl j hj
  refine ⟨N, fun G _ _ P δ hP hδ r hr => ?_⟩
  simp only [le_min_iff] at hδ hr
  obtain ⟨hδ1, hδ2, hδ3⟩ := hδ
  obtain ⟨hr1, hr2, hr3⟩ := hr
  have hrC : ‖(r : ℂ) - sOf lam‖ = |r - sOf lam| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨Vk, ak, H⟩ := HN G P δ hP hδ1 (r : ℂ) (hrC.le.trans hr1) (fun _ _ => 0) (fun _ => 1) 1
    (fun _ _ => by simp) (fun _ => by simp)
  refine ⟨-∑ k ∈ Finset.Icc (-(N : ℤ)) N, C (ak k).re * X ^ (k + N).toNat, ?_, fun p hp => ?_⟩
  · rw [natDegree_neg]
    refine natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_C_mul_X_pow_le _ _).trans ?_
    rw [Finset.mem_Icc] at hk
    omega
  have hnear : ∀ ρ' : ℝ, 0 ≤ ρ' → |r - sOf lam| ≤ ρ' → NearPar lam ρ' (r : ℂ) (p : ℂ) :=
    fun ρ' h0 h1 => ⟨hrC.le.trans h1, p, hp, by simpa using h0⟩
  obtain ⟨V, a, hS, -, -, huniq⟩ := Hs G P δ hP hδ2 (r : ℂ) p (hnear ρs hρs.le hr2)
    (fun _ => 0) 1 0 (fun _ => by simp)
  have hA : ((branchA P (sOf lam) r p h : ℝ) : ℂ) = -a := by
    rw [← Hr G P δ hP hδ3 r p hr3 hp, branchA_eq_of_unique hS huniq]
  have hap := (H p (hnear ρl hρl.le hr1) V a (by simpa using hS)).2
  rw [mul_one] at hap
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 16) hp.1).ne'
  have heval : (-∑ k ∈ Finset.Icc (-(N : ℤ)) N, C (ak k).re * X ^ (k + N).toNat).eval p / p ^ N
      = -∑ k ∈ Finset.Icc (-(N : ℤ)) N, (ak k).re * p ^ k := by
    rw [eval_neg, eval_finsetSum, neg_div, Finset.sum_div]
    refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
    rw [Finset.mem_Icc] at hk
    rw [eval_mul, eval_C, eval_pow, eval_X, mul_div_assoc]
    refine congrArg _ ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ hp0, zpow_natCast,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hp0)]
  have hre : (∑ k ∈ Finset.Icc (-(N : ℤ)) N, ak k * (p : ℂ) ^ k).re
      = ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (ak k).re * p ^ k := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_zpow, Complex.re_mul_ofReal]
  have ha : branchA P (sOf lam) r p h = -a.re := by
    have := congrArg Complex.re hA
    simpa using this
  have h1 := (Complex.abs_re_le_norm _).trans hap
  rw [Complex.sub_re, hre] at h1
  rw [heval, sub_neg_eq_add, ha, ← abs_neg]
  convert h1 using 2
  ring

private lemma slope (hDer : DerivativePiece) (h : ℕ) (hh : 1 ≤ h) (lam : ℝ) (hlam : 0 < lam) :
    ∃ δ₀ ρ C : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r r' : ℝ, |r - sOf lam| ≤ ρ → |r' - sOf lam| ≤ ρ →
        |branchA P (sOf lam) r' 1 h - branchA P (sOf lam) r 1 h + (r' - r)|
          ≤ C * δ * |r' - r| := by
  obtain ⟨δ₀, ρ, C, hδ₀, hρ, hC, H⟩ := hDer h hh lam hlam
  refine ⟨δ₀, ρ, C, hδ₀, hρ, hC, fun G _ _ P δ hP hδ r r' hr hr' => ?_⟩
  have hmem : ∀ x : ℝ, |x - sOf lam| ≤ ρ → x ∈ Set.Icc (sOf lam - ρ) (sOf lam + ρ) := by
    intro x hx
    rw [abs_le] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hD : ∀ x ∈ Set.Icc (sOf lam - ρ) (sOf lam + ρ), ∃ D : ℝ,
      HasDerivAt (fun y : ℝ => branchA P (sOf lam) y 1 h + y) D x ∧ ‖D‖ ≤ C * δ := by
    intro x hx
    have hx' : |x - sOf lam| ≤ ρ := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨D, hd, hb⟩ := (H G P δ hP hδ x 1 hx' ⟨by norm_num, le_rfl⟩).2
    exact ⟨D + 1, hd.add (hasDerivAt_id x), hb⟩
  have key := (convex_Icc (sOf lam - ρ) (sOf lam + ρ)).norm_image_sub_le_of_norm_deriv_le
    (f := fun y : ℝ => branchA P (sOf lam) y 1 h + y) (C := C * δ)
    (fun x hx => (hD x hx).choose_spec.1.differentiableAt)
    (fun x hx => by
      obtain ⟨D, hd, hb⟩ := hD x hx
      rw [hd.deriv]; exact hb)
    (hmem r hr) (hmem r' hr')
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at key
  convert key using 2
  ring

/-! ## The walk on the lattice -/

private lemma walk (hWM : WalkMassPiece) (d : ℕ) (hd : 1 ≤ d) (e : ℝ) (he : 0 < e) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀, α ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧
      0 < eps d α ∧ eps d α ≤ e ∧ IsStepLaw (fun x : Site d => stepP α x) (eps d α) ∧
      ∀ x : Site d, stepP α (-x) = stepP α x := by
  obtain ⟨-, c, C, hc, hcC, H⟩ := hWM d hd
  have hC : 0 < C := hc.trans_le hcC
  refine ⟨min (1 / 4) (e / C), lt_min (by norm_num) (div_pos he hC), fun α hα => ?_⟩
  have hα4 : α ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨hα.1, hα.2.trans (min_le_left _ _)⟩
  obtain ⟨h1, h2, h3, h4⟩ := H α hα4
  have h5 : C * α ≤ e := by
    have := mul_le_mul_of_nonneg_left (hα.2.trans (min_le_right _ _)) hC.le
    rwa [mul_div_cancel₀ _ hC.ne'] at this
  exact ⟨hα4, (mul_pos hc hα.1).trans_le h1, h2.trans h5,
    ⟨fun x => (h3 x).1, h4, fun x => (h3 x).2.1⟩, fun x => (h3 x).2.2⟩

private lemma convPow_two_zero {d : ℕ} (α : ℝ) :
    convPow (fun x : Site d => stepP α x) 2 0 = returnTwo d α := by
  have h1 : ∀ x : Site d, convPow (fun z : Site d => stepP α z) 1 x = stepP α x := by
    intro x
    change ∑' y : Site d, stepP α y * (if x - y = 0 then (1 : ℝ) else 0) = stepP α x
    rw [tsum_eq_single x]
    · simp
    · intro y hy
      rw [ite_eq_right (sub_ne_zero.2 (Ne.symm hy)), mul_zero]
  change ∑' y : Site d, stepP α y * convPow (fun z : Site d => stepP α z) 1 (0 - y) = _
  simp only [h1, zero_sub, returnTwo]

/-! ## `r_h` to second order -/

private lemma secondOrder (hOp : OperatorPiece) (hSys : SystemPiece) (hLaur : LaurentPiece)
    (hExp : ExpansionPiece) (hDer : DerivativePiece) (hSK : StrongKillingPiece)
    (hCrit : CritPiece) (hNew : TreeNewPiece) (hSec : TreeSecondPiece) (hWM : WalkMassPiece)
    (hWB : WalkBoundPiece) : SecondOrderRoot := by
  intro d hd lam hlam h hh4
  have hh : 1 ≤ h := by omega
  obtain ⟨δt, ρt, hδt, hρt, Ht⟩ := strong hOp hSys hExp hSK hNew h hh lam hlam
  obtain ⟨δn, ρn, Cn, hδn, hρn, hCn, Hn⟩ := laurent hOp hSys hLaur h hh lam hlam
  obtain ⟨δm, ρm, Cm, hδm, hρm, hCm, Hm⟩ := slope hDer h hh lam hlam
  obtain ⟨C2, hC2, H2⟩ := hSec lam hlam
  obtain ⟨α1, C1, hα1, hC1, H1⟩ := hCrit d hd lam hlam h hh
  obtain ⟨C3, hC3, H3⟩ := hWB hWM d hd 3 (by norm_num)
  obtain ⟨C4, hC4, H4⟩ := hWB hWM d hd 2 (by norm_num)
  obtain ⟨N, HN⟩ := Hn 3 (by norm_num)
  obtain ⟨Ci, hCi, HI⟩ := Forest.InterpolatePiece_holds (2 * N + 3) N
  obtain ⟨hs0, hs1⟩ := sOf_bounds hlam
  set s := sOf lam with hs
  set u := uOf lam with hu
  have hu01 : 0 < u ∧ u < 1 := by
    have : u = 1 - s := rfl
    exact ⟨by linarith, by linarith⟩
  set ρ := min ρt (min ρn ρm) with hρ
  have hρ0 : 0 < ρ := lt_min hρt (lt_min hρn hρm)
  set e := min 1 (min δt (min δn (min δm (min (1 / C3) (min (ρ / C1) (1 / (2 * Cm)))))))
    with he
  have he0 : 0 < e := lt_min one_pos (lt_min hδt (lt_min hδn (lt_min hδm
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  obtain ⟨α2, hα2, HW⟩ := walk hWM d hd e he0
  set K := C2 * (C3 + C4) + Cn ^ 3 with hK
  have hK0 : 0 < K := by positivity
  set B := Ci * K + 1 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨2 * Cm * (C4 + B) + B, min α1 α2, by positivity, lt_min hα1 hα2, fun α hα => ?_⟩
  obtain ⟨hα4, hε0, hεe, hP, hsym⟩ := HW α ⟨hα.1, hα.2.trans (min_le_right _ _)⟩
  obtain ⟨hr1, hr0⟩ := H1 α ⟨hα.1, hα.2.trans (min_le_left _ _)⟩
  set ε := eps d α with hε
  set rh := rCrit d lam α h with hrh
  set P : Site d → ℝ := fun x => stepP α x with hPdef
  set π := convPow P 2 0 with hπ
  simp only [he, le_min_iff] at hεe
  obtain ⟨hε1, hεt, hεn, hεm, hε3, hερ, hεC⟩ := hεe
  have hρle : ρ ≤ ρt ∧ ρ ≤ ρn ∧ ρ ≤ ρm := by
    simp only [hρ]
    exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hss : |s - s| ≤ ρ := by rw [sub_self, abs_zero]; exact hρ0.le
  have hrρ : |rh - s| ≤ ρ := by
    refine hr1.trans ?_
    have := mul_le_mul_of_nonneg_left hερ hC1.le
    rwa [mul_div_cancel₀ _ hC1.ne'] at this
  have hπ0 : 0 ≤ π := ((H4 α hα4).2.2.1 0).1
  have hπ4 : π ≤ C4 * ε ^ 2 := ((H4 α hα4).2.2.1 0).2
  have hκ : ∀ x, convPow P 3 x ≤ C3 * ε ^ 3 := fun x => ((H3 α hα4).2.2.1 x).2
  have hκ1 : C3 * ε ^ 3 ≤ 1 := by
    have h1 : C3 * ε ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hε3 hC3.le
      rwa [mul_div_cancel₀ _ hC3.ne'] at this
    have h2 : ε ^ 3 ≤ ε := by
      simpa using pow_le_pow_of_le_one hε0.le hε1 (show 1 ≤ 3 by norm_num)
    exact (mul_le_mul_of_nonneg_left h2 hC3.le).trans h1
  have hP0 : P 0 = 0 := by simp [hPdef, stepP, weight]
  obtain ⟨Q, hQ, hQa⟩ := HN (Site d) P ε hP hεn s (hss.trans hρle.2.1)
  set R : ℝ[X] := (1 - X) * (1 + C ((1 + s * u) * π) * X ^ 2) + C (s * u * π) * X ^ 3 with hR
  have hRd : R.natDegree ≤ 3 := by
    rw [hR]
    compute_degree
  have hdeg : (Q - R * X ^ N).natDegree ≤ 2 * N + 3 := by
    refine (natDegree_sub_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans ?_))
    rw [natDegree_X_pow]
    omega
  have hReval : ∀ p : ℝ, R.eval p
      = (1 - p) * (1 + (1 + s * u) * p ^ 2 * π) + s * u * p ^ 3 * π := by
    intro p
    simp only [hR, eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C, eval_pow]
    ring
  have hF := HI (fun p => branchA P s s p h - R.eval p) (Q - R * X ^ N) (K * ε ^ 3) hdeg
    (by positivity) (fun p hp => by
      have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 16) hp.1).ne'
      have e1 : branchA P s s p h - R.eval p - (Q - R * X ^ N).eval p / p ^ N
          = branchA P s s p h - Q.eval p / p ^ N := by
        rw [eval_sub, eval_mul, eval_pow, eval_X, sub_div,
          mul_div_cancel_right₀ _ (pow_ne_zero _ hp0)]
        ring
      rw [e1]
      refine (hQa p hp).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hK]
      exact le_add_of_nonneg_left (by positivity)) (fun p hp => by
      obtain ⟨T, -, hT, hA⟩ := Ht (Site d) P ε hP hεt s p (hss.trans hρle.1) hp
      have H := H2 (Site d) P ε (C3 * ε ^ 3) hP hsym hP0 hκ hε1 hκ1 h (by omega) p hp T hT
      rw [hA, hReval]
      refine H.trans ?_
      have h1 : π * ε ≤ C4 * ε ^ 3 := by
        refine (mul_le_mul_of_nonneg_right hπ4 hε0.le).trans_eq (by ring)
      calc C2 * (C3 * ε ^ 3 + π * ε) ≤ C2 * (C3 * ε ^ 3 + C4 * ε ^ 3) := by gcongr
        _ = C2 * (C3 + C4) * ε ^ 3 := by ring
        _ ≤ K * ε ^ 3 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hK]
          exact le_add_of_nonneg_right (by positivity))
  have hA1 : |branchA P s s 1 h - s * u * π| ≤ B * ε ^ 3 := by
    have e1 : R.eval 1 = s * u * π := by rw [hReval]; ring
    rw [e1] at hF
    refine hF.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by rw [hB]; linarith) (by positivity)
  have hsl := Hm (Site d) P ε hP hεm s rh (hss.trans hρle.2.2) (hrρ.trans hρle.2.2)
  rw [hr0, zero_sub, neg_add_eq_sub] at hsl
  have hhalf : Cm * ε ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hεC hCm.le
    rwa [show Cm * (1 / (2 * Cm)) = 1 / 2 by field_simp] at this
  have hsu : s * u ≤ 1 := by nlinarith [hs0, hs1, hu01.1, hu01.2]
  have hsuπ : 0 ≤ s * u * π := mul_nonneg (mul_nonneg hs0.le hu01.1.le) hπ0
  have hA2 : |branchA P s s 1 h| ≤ (C4 + B) * ε ^ 2 := by
    have h1 : s * u * π ≤ C4 * ε ^ 2 := (mul_le_of_le_one_left hπ0 hsu).trans hπ4
    have h2 : B * ε ^ 3 ≤ B * ε ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0.le hε1 (by norm_num)) hB0.le
    have h3 := abs_sub_abs_le_abs_sub (branchA P s s 1 h) (s * u * π)
    rw [abs_of_nonneg hsuπ] at h3
    rw [add_mul]
    linarith
  have hdiff : |rh - s| ≤ 2 * ((C4 + B) * ε ^ 2) := by
    have h1 := abs_sub_abs_le_abs_sub (rh - s) (branchA P s s 1 h)
    have h2 := mul_le_mul_of_nonneg_right hhalf (abs_nonneg (rh - s))
    linarith
  have h1 : |rh - s - branchA P s s 1 h| ≤ 2 * Cm * (C4 + B) * ε ^ 3 := by
    refine hsl.trans ((mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by ring))
  rw [← convPow_two_zero]
  change |rh - (s + s * u * π)| ≤ _
  have h2 := abs_sub_le (rh - s) (branchA P s s 1 h) (s * u * π)
  rw [show rh - (s + s * u * π) = rh - s - s * u * π by ring, add_mul]
  linarith

/-! ## Two lookbacks -/

private lemma inv_close {T T' : ℝ} (hT : 1 ≤ T) (hT' : 1 ≤ T') : |1 / T - 1 / T'| ≤ |T - T'| := by
  rw [div_sub_div _ _ (by linarith) (by linarith), abs_div, one_mul, mul_one, abs_sub_comm]
  refine div_le_self (abs_nonneg _) ?_
  rw [abs_of_nonneg (by positivity)]
  exact one_le_mul_of_one_le_of_one_le hT hT'

private lemma depth (hOp : OperatorPiece) (hSys : SystemPiece) (hLaur : LaurentPiece)
    (hExp : ExpansionPiece) (hDer : DerivativePiece) (hSK : StrongKillingPiece)
    (hCrit : CritPiece) (hNew : TreeNewPiece) (hWin : WindowPiece) (hWM : WalkMassPiece)
    (hWB : WalkBoundPiece) : DepthEnd := by
  intro d hd lam hlam q h h' hq hqh hqh'
  have hh : 1 ≤ h := by omega
  have hh' : 1 ≤ h' := by omega
  obtain ⟨δt, ρt, hδt, hρt, Ht⟩ := strong hOp hSys hExp hSK hNew h hh lam hlam
  obtain ⟨δu, ρu, hδu, hρu, Hu⟩ := strong hOp hSys hExp hSK hNew h' hh' lam hlam
  obtain ⟨δn, ρn, Cn, hδn, hρn, hCn, Hn⟩ := laurent hOp hSys hLaur h hh lam hlam
  obtain ⟨δo, ρo, Co, hδo, hρo, hCo, Ho⟩ := laurent hOp hSys hLaur h' hh' lam hlam
  obtain ⟨δm, ρm, Cm, hδm, hρm, hCm, Hm⟩ := slope hDer h' hh' lam hlam
  obtain ⟨α1, C1, hα1, hC1, H1⟩ := hCrit d hd lam hlam h hh
  obtain ⟨α3, C3, hα3, hC3, H3⟩ := hCrit d hd lam hlam h' hh'
  obtain ⟨Cw, hCw, Hw⟩ := hWB hWM d hd (min h h' + 1) (by omega)
  obtain ⟨N, HN⟩ := Hn q (by omega)
  obtain ⟨M, HM⟩ := Ho q (by omega)
  obtain ⟨Ci, hCi, HI⟩ := Forest.InterpolatePiece_holds (2 * (N + M)) (N + M)
  obtain ⟨hs0, hs1⟩ := sOf_bounds hlam
  set s := sOf lam with hs
  set ρ := min ρt (min ρu (min ρn (min ρo (min ρm (min s (1 - s)))))) with hρ
  have hρ0 : 0 < ρ := lt_min hρt (lt_min hρu (lt_min hρn (lt_min hρo
    (lt_min hρm (lt_min hs0 (by linarith))))))
  set e := min 1 (min δt (min δu (min δn (min δo (min δm (min (ρ / C1) (min (ρ / C3)
    (1 / (2 * Cm))))))))) with he
  have he0 : 0 < e := lt_min one_pos (lt_min hδt (lt_min hδu (lt_min hδn (lt_min hδo
    (lt_min hδm (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))))
  obtain ⟨α2, hα2, HW⟩ := walk hWM d hd e he0
  set K := 6 * Cw + Cn ^ q + Co ^ q with hK
  have hK0 : 0 < K := by positivity
  refine ⟨2 * (Ci * K) + 1, min α1 (min α3 α2), by positivity,
    lt_min hα1 (lt_min hα3 hα2), fun α hα => ?_⟩
  have hα' := hα.2
  simp only [le_min_iff] at hα'
  obtain ⟨hα4, hε0, hεe, hP, -⟩ := HW α ⟨hα.1, hα'.2.2⟩
  obtain ⟨hr1, hr0⟩ := H1 α ⟨hα.1, hα'.1⟩
  obtain ⟨hr3, hr2⟩ := H3 α ⟨hα.1, hα'.2.1⟩
  set ε := eps d α with hε
  set rh := rCrit d lam α h with hrh
  set rk := rCrit d lam α h' with hrk
  set P : Site d → ℝ := fun x => stepP α x with hPdef
  simp only [he, le_min_iff] at hεe
  obtain ⟨hε1, hεt, hεu, hεn, hεo, hεm, hε1ρ, hε3ρ, hεC⟩ := hεe
  have hρle : ρ ≤ ρt ∧ ρ ≤ ρu ∧ ρ ≤ ρn ∧ ρ ≤ ρo ∧ ρ ≤ ρm ∧ ρ ≤ s ∧ ρ ≤ 1 - s := by
    have := le_of_eq hρ
    simpa only [le_min_iff] using this
  obtain ⟨hρt', hρu', hρn', hρo', hρm', hρs, hρ1s⟩ := hρle
  have hrρ : |rh - s| ≤ ρ := by
    refine hr1.trans ?_
    have := mul_le_mul_of_nonneg_left hε1ρ hC1.le
    rwa [mul_div_cancel₀ _ hC1.ne'] at this
  have hkρ : |rk - s| ≤ ρ := by
    refine hr3.trans ?_
    have := mul_le_mul_of_nonneg_left hε3ρ hC3.le
    rwa [mul_div_cancel₀ _ hC3.ne'] at this
  have hrI : rh ∈ Set.Icc (0 : ℝ) 1 := by
    have := abs_le.1 hrρ
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
  have hκ : ∀ x, convPow P (min h h' + 1) x ≤ Cw * ε ^ (q + 1) := fun x =>
    ((Hw α hα4).2.2.1 x).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0.le hε1 (by omega)) hCw.le)
  have hwin : ∀ p ∈ Set.Icc (1 / 16 : ℝ) (1 / 8),
      |branchA P s rh p h - branchA P s rh p h'| ≤ 6 * (Cw * ε ^ (q + 1)) := by
    intro p hp
    obtain ⟨T, hT1, hT, hA⟩ := Ht (Site d) P ε hP hεt rh p (hrρ.trans hρt') hp
    obtain ⟨U, hU1, hU, hB⟩ := Hu (Site d) P ε hP hεu rh p (hrρ.trans hρu') hp
    have hp8 : p ∈ Set.Icc (0 : ℝ) (1 / 8) := ⟨le_trans (by norm_num) hp.1, hp.2⟩
    rw [hA, hB]
    refine (inv_close hT1 hU1).trans ?_
    refine le_of_tendsto' (hT.tendsto_sum_nat.sub hU.tendsto_sum_nat).abs fun n => ?_
    rcases le_total h h' with hle | hle
    · rw [min_eq_left hle] at hκ
      exact (hWin (Site d) P ε hP h h' _ hle hκ s hsI rh hrI p hp8 n).1
    · rw [min_eq_right hle] at hκ
      rw [abs_sub_comm]
      exact (hWin (Site d) P ε hP h' h _ hle hκ s hsI rh hrI p hp8 n).1
  obtain ⟨Q, hQ, hQa⟩ := HN (Site d) P ε hP hεn rh (hrρ.trans hρn')
  obtain ⟨Q', hQ', hQa'⟩ := HM (Site d) P ε hP hεo rh (hrρ.trans hρo')
  have hdeg : (Q * X ^ M - Q' * X ^ N).natDegree ≤ 2 * (N + M) := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_)
      (natDegree_mul_le.trans ?_)) <;> rw [natDegree_X_pow] <;> omega
  have hF := HI (fun p => branchA P s rh p h - branchA P s rh p h') (Q * X ^ M - Q' * X ^ N)
    (K * ε ^ q) hdeg (by positivity) (fun p hp => by
      have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 16) hp.1).ne'
      have e1 : (Q * X ^ M - Q' * X ^ N).eval p / p ^ (N + M)
          = Q.eval p / p ^ N - Q'.eval p / p ^ M := by
        simp only [eval_sub, eval_mul, eval_pow, eval_X]
        rw [sub_div, pow_add, mul_div_mul_right _ _ (pow_ne_zero _ hp0),
          mul_comm (p ^ N), mul_div_mul_right _ _ (pow_ne_zero _ hp0)]
      rw [e1, show ∀ a b c d' : ℝ, a - b - (c - d') = a - c - (b - d') from fun _ _ _ _ => by ring]
      refine (abs_sub _ _).trans ((add_le_add (hQa p hp) (hQa' p hp)).trans ?_)
      rw [mul_pow, mul_pow, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hK]
      linarith) (fun p hp => by
      refine (hwin p hp).trans ?_
      have h1 : ε ^ (q + 1) ≤ ε ^ q := pow_le_pow_of_le_one hε0.le hε1 (by omega)
      calc 6 * (Cw * ε ^ (q + 1)) ≤ 6 * Cw * ε ^ q := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ K * ε ^ q := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hK, add_assoc]
          exact le_add_of_nonneg_right (by positivity))
  rw [hr0, zero_sub, abs_neg] at hF
  have hsl := Hm (Site d) P ε hP hεm rh rk (hrρ.trans hρm') (hkρ.trans hρm')
  rw [hr2, zero_sub, neg_add_eq_sub] at hsl
  have hhalf : Cm * ε ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hεC hCm.le
    rwa [show Cm * (1 / (2 * Cm)) = 1 / 2 by field_simp] at this
  have h1 := abs_sub_abs_le_abs_sub (rk - rh) (branchA P s rh 1 h')
  have h2 := mul_le_mul_of_nonneg_right hhalf (abs_nonneg (rk - rh))
  have h3 : 0 ≤ ε ^ q := by positivity
  rw [add_mul, one_mul, mul_assoc, mul_assoc]
  linarith

/-- **The second and third clause of the identification.** -/
theorem RootEnd_holds : RootEnd := by
  intro hAug hAh hNew hWin hSec hWM hWB
  obtain ⟨hSys, hLaur⟩ := hAug
  obtain ⟨hExp, hDer, -, hSK, -, hCrit⟩ := hAh
  exact ⟨secondOrder OperatorPiece_holds hSys hLaur hExp hDer hSK hCrit hNew hSec hWM hWB,
    depth OperatorPiece_holds hSys hLaur hExp hDer hSK hCrit hNew hWin hWM hWB⟩

end StageB
end ArwLongrange
