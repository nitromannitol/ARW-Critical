/-
The error of one release step for a term without centred bits (rules (2) and (3), lines 213-215):
one gain, the chain of gains over the deletion orders, and inclusion and exclusion for rule (3).
-/
import LongRange.Release.ErrTools
import LongRange.StageBReleasePoly

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The gain function does not read the bit of the released site. -/
private lemma phiGain_unread (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (E F : Finset V) (j : V)
    (x : V → Bool) (b : Bool) (hF : F ⊆ E.erase j) :
    phiGain P s p r D E j F (Function.update x j b) = phiGain P s p r D E j F x := by
  have hj : j ∉ E.erase j := Finset.notMem_erase j E
  unfold phiGain
  rw [phiRel_update P s p r D _ F j _ x b hF hj]
  refine congrArg₂ (· - ·) rfl (Finset.prod_congr rfl fun i hi => ?_)
  rw [Function.update_of_ne (ne_of_mem_of_not_mem (hF hi) hj)]

/-- One gain: the difference of the two values is the sum of the gain terms up to the error of the
two-point bound. -/
private lemma gain_one (hI : InterpPiece) (hG : RelGainPiece) (lam : ℝ) (hlam : 0 < lam) (q : ℕ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p r : ℝ) (β : V → ℕ),
      Net P p lam → p ∈ Set.Ico (1 / 16 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (E F : Finset V) (j : V), j ∈ E → F ⊆ E.erase j → E.card < q →
        |bigD (StepOne.chain P p lam) r β (E.erase j) F ∅ - bigD (StepOne.chain P p lam) r β E F ∅ -
            ∑ τ' : Term V, gain P (sOf lam) p r (2 * q) E j F τ' *
              dval (StepOne.chain P p lam) r β τ'|
          ≤ K * ∑ x ∈ insert j F, bigZ P p lam (2 * q) r β j (E.erase j) x := by
  obtain ⟨K, hK, h⟩ := hG lam hlam q
  refine ⟨K, hK, fun V _ _ P p r β hnet hp hr E F j hj hF hE => ?_⟩
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
  have e := hI V P p lam r β hnet hp0 hp.2 hlam hr (E.erase j) j (Finset.notMem_erase j E)
    (phiGain P (sOf lam) p r (2 * q) E j F)
    (fun x b => phiGain_unread P (sOf lam) p r (2 * q) E F j x b hF)
  have b := h V P p r β hnet hp hr E F j hj hF hE
  rw [e] at b
  exact b

/-- The chain of gains: `gamma` is the average over the deletion orders, so a bound on each single
gain bounds it by the number of deleted sites. -/
private lemma gamma_bound (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (v : Term V → ℝ)
    (Q : Finset V → ℝ) (F S : Finset V) (M : ℝ)
    (h : ∀ (E : Finset V) (j : V), F ⊆ E → E ⊆ S → j ∈ E → j ∉ F →
      |Q (E.erase j) - Q E - ∑ τ' : Term V, gain P s p r D E j F τ' * v τ'| ≤ M) :
    ∀ (n : ℕ) (E : Finset V), (E \ F).card = n → F ⊆ E → E ⊆ S →
      |Q F - Q E - ∑ τ' : Term V, gamma P s p r D E F τ' * v τ'| ≤ (n : ℝ) * M := by
  intro n
  induction n with
  | zero =>
    intro E hn hFE _
    have he : E = F := Finset.Subset.antisymm
      (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn)) hFE
    subst he
    simp [gamma, gammaN]
  | succ n ih =>
    intro E hn hFE hES
    have hcard : ∀ j ∈ E \ F, (E.erase j \ F).card = n := by
      intro j hj
      rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hj, hn, Nat.add_sub_cancel]
    have hg : ∀ τ', gamma P s p r D E F τ' = ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ E \ F,
        (gain P s p r D E j F τ' + gamma P s p r D (E.erase j) F τ') := by
      intro τ'
      unfold gamma
      rw [hn, gammaN, hn]
      exact congrArg _ (Finset.sum_congr rfl fun j hj => by rw [hcard j hj])
    have hsum : ∑ τ' : Term V, gamma P s p r D E F τ' * v τ' =
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ E \ F,
          (∑ τ' : Term V, gain P s p r D E j F τ' * v τ' +
            ∑ τ' : Term V, gamma P s p r D (E.erase j) F τ' * v τ') := by
      simp only [hg, mul_assoc, Finset.sum_mul, add_mul]
      rw [← Finset.mul_sum, Finset.sum_comm]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => Finset.sum_add_distrib)
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hav : Q F - Q E - ∑ τ' : Term V, gamma P s p r D E F τ' * v τ' =
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ E \ F,
          ((Q F - Q (E.erase j) - ∑ τ' : Term V, gamma P s p r D (E.erase j) F τ' * v τ') +
            (Q (E.erase j) - Q E - ∑ τ' : Term V, gain P s p r D E j F τ' * v τ')) := by
      have hc : Q F - Q E = ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ _j ∈ E \ F, (Q F - Q E) := by
        rw [Finset.sum_const, hn, nsmul_eq_mul, inv_mul_cancel_left₀ hpos.ne']
      rw [hsum]
      conv_lhs => rw [hc]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
    rw [hav, abs_mul, abs_of_pos (inv_pos.2 hpos), inv_mul_le_iff₀ hpos]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (((n + 1 : ℕ) : ℝ) * M) fun j hj => ?_).trans
      (by rw [hn, nsmul_eq_mul])
    obtain ⟨hjE, hjF⟩ := Finset.mem_sdiff.1 hj
    have h1 := ih (E.erase j) (hcard j hj)
      (fun i hi => Finset.mem_erase.2 ⟨ne_of_mem_of_not_mem hi hjF, hFE hi⟩)
      ((Finset.erase_subset _ _).trans hES)
    have h2 := h E j hFE hES hjE hjF
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    push_cast
    ring

/-- Rule (3) for every set of flags, the empty one included. -/
private lemma ruleThree_all (h3 : RuleThreePiece) (P : V → V → ℝ) (p lam r : ℝ) (β : V → ℕ)
    (hnet : Net P p lam) (hp0 : 0 < p) (hp1 : p < 1) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (F : Finset V) :
    bigD (StepOne.chain P p lam) r β F F ∅ = reach (StepOne.chain P p lam) r β F +
      ∑ E ∈ F.powerset, ∑ E' ∈ E.ssubsets.erase ∅, (-1 : ℝ) ^ (E.card + E'.card) *
        (bigD (StepOne.chain P p lam) r β E' E' ∅ - bigD (StepOne.chain P p lam) r β E E' ∅) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · have h2 : StepOne.two (∅ : Finset V) = fun _ => 1 := by
      funext i
      simp [StepOne.two]
    have ho : obs r (∅ : Finset V) ∅ = noneActive ∅ := by
      funext ζ
      simp [obs, noneActive]
    have he : (∅ : Finset V).ssubsets = ∅ := by
      ext E
      simp [Finset.mem_ssubsets]
    simp [bigD, reach, h2, ho, he]
  · exact h3 V P p lam r β hnet hp0 hp1 hlam hr F hne

/-- The error of one chain of gains. -/
private noncomputable def eGap (P : V → V → ℝ) (p lam r : ℝ) (D : ℕ) (β : V → ℕ)
    (E F : Finset V) : ℝ :=
  bigD (StepOne.chain P p lam) r β F F ∅ - bigD (StepOne.chain P p lam) r β E F ∅ -
    ∑ τ' : Term V, gamma P (sOf lam) p r D E F τ' * dval (StepOne.chain P p lam) r β τ'

/-- The error of a term without centred bits is made of the errors of the chains. -/
private lemma err_eq (h3 : RuleThreePiece) (P : V → V → ℝ) (p lam r : ℝ) (D : ℕ) (β : V → ℕ)
    (hnet : Net P p lam) (hp0 : 0 < p) (hp1 : p < 1) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (S F : Finset V) :
    err P p lam r D β (S, F, ∅) =
      -eGap P p lam r D β S F +
        ∑ E ∈ F.powerset, ∑ E' ∈ E.ssubsets.erase ∅,
          (-1 : ℝ) ^ (E.card + E'.card) * eGap P p lam r D β E E' := by
  have hs : ∑ τ' : Term V, step P (sOf lam) p r D (S, F, ∅) τ' *
        dval (StepOne.chain P p lam) r β τ' =
      -(∑ τ' : Term V, gamma P (sOf lam) p r D S F τ' * dval (StepOne.chain P p lam) r β τ') +
        ∑ E ∈ F.powerset, ∑ E' ∈ E.ssubsets.erase ∅, (-1 : ℝ) ^ (E.card + E'.card) *
          ∑ τ' : Term V, gamma P (sOf lam) p r D E E' τ' *
            dval (StepOne.chain P p lam) r β τ' := by
    simp only [step, ite_true, add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun E _ => Finset.sum_comm
  have h := ruleThree_all h3 P p lam r β hnet hp0 hp1 hlam hr F
  unfold err
  rw [hs]
  simp only [eGap, kept, dval, ite_true, mul_sub, Finset.sum_sub_distrib] at h ⊢
  linear_combination h

/-- No centred bit: rules (2) and (3). -/
theorem ErrHeldPiece_holds : ErrHeldPiece := by
  intro hn hd hsite hI hG h3 hH lam hlam q
  obtain ⟨K, hK, hone⟩ := gain_one hI hG lam hlam q
  obtain ⟨c, hc, hdrop⟩ := hd hH lam hlam q
  refine ⟨(4 ^ q + 1) * (q + 1) * (K * c), by positivity, ?_⟩
  intro V _ _ P p r β hnet hp hr S F hFS hS
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
  have hp' : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp.2.le⟩
  set W : ℝ := ∑ j, ∑ x,
    if Has (S, F, ∅) j ∧ Has (S, F, ∅) x then bigZ P p lam (2 * q) r β j ∅ x else 0 with hW
  have hz : ∀ j x, 0 ≤ bigZ P p lam (2 * q) r β j ∅ x := fun j x =>
    hn V P p lam r hnet hp' hlam hr _ β j x
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun x _ => by
    split
    exacts [hz j x, le_rfl]
  have hgap : ∀ E F' : Finset V, F' ⊆ E → E ⊆ S →
      |eGap P p lam r (2 * q) β E F'| ≤ q * (K * c * W) := by
    intro E F' hFE hES
    have hstep : ∀ (A : Finset V) (j : V), F' ⊆ A → A ⊆ S → j ∈ A → j ∉ F' →
        |bigD (StepOne.chain P p lam) r β (A.erase j) F' ∅ -
            bigD (StepOne.chain P p lam) r β A F' ∅ -
            ∑ τ' : Term V, gain P (sOf lam) p r (2 * q) A j F' τ' *
              dval (StepOne.chain P p lam) r β τ'| ≤ K * c * W := by
      intro A j hFA hAS hj hjF
      have hFA' : F' ⊆ A.erase j := fun i hi =>
        Finset.mem_erase.2 ⟨ne_of_mem_of_not_mem hi hjF, hFA hi⟩
      have hAq : A.card < q := (Finset.card_le_card hAS).trans_lt hS
      refine (hone V P p r β hnet hp hr A F' j hj hFA' hAq).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hK.le
      have h1 : ∑ x ∈ insert j F', bigZ P p lam (2 * q) r β j (A.erase j) x ≤
          c * ∑ x ∈ insert j F', bigZ P p lam (2 * q) r β j ∅ x := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ => hdrop V P p r β hnet hp hr (A.erase j) j x
          (Finset.notMem_erase j A) ((Finset.card_erase_le).trans_lt hAq)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
      have h2 := hsite V (fun j x => bigZ P p lam (2 * q) r β j ∅ x) hz (S, F, ∅) {j}
        (insert j F') (fun i hi => by
          rw [Finset.mem_singleton.1 hi]
          exact Or.inl (hAS hj))
        (fun x hx => by
          rcases Finset.mem_insert.1 hx with rfl | hx
          exacts [Or.inl (hAS hj), Or.inl (hAS (hFA hx))])
      simpa [Finset.sum_singleton, hW] using h2
    refine (gamma_bound P (sOf lam) p r (2 * q) (dval (StepOne.chain P p lam) r β)
      (fun A => bigD (StepOne.chain P p lam) r β A F' ∅) F' S (K * c * W) hstep _ E rfl hFE
      hES).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg hK.le hc.le) hW0)
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans
      ((Finset.card_le_card hES).trans hS.le)
  set M : ℝ := q * (K * c * W) with hM
  have hM0 : 0 ≤ M := by positivity
  have hpow : ∀ A : Finset V, A ⊆ S → (A.powerset.card : ℝ) ≤ 2 ^ q := by
    intro A hA
    rw [Finset.card_powerset]
    exact_mod_cast Nat.pow_le_pow_right two_pos ((Finset.card_le_card hA).trans hS.le)
  have hin : ∀ E ∈ F.powerset, |∑ E' ∈ E.ssubsets.erase ∅,
      (-1 : ℝ) ^ (E.card + E'.card) * eGap P p lam r (2 * q) β E E'| ≤ 2 ^ q * M := by
    intro E hE
    have hES : E ⊆ S := (Finset.mem_powerset.1 hE).trans hFS
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsub : E.ssubsets.erase ∅ ⊆ E.powerset := fun E' hE' =>
      Finset.mem_powerset.2 (Finset.mem_ssubsets.1 (Finset.mem_of_mem_erase hE')).subset
    refine (Finset.sum_le_card_nsmul _ _ M fun E' hE' => ?_).trans ?_
    · rw [abs_mul, abs_neg_one_pow, one_mul]
      exact hgap E E' (Finset.mem_powerset.1 (hsub hE')) hES
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (hpow E hES)) hM0
      exact_mod_cast Finset.card_le_card hsub
  have hout : |∑ E ∈ F.powerset, ∑ E' ∈ E.ssubsets.erase ∅,
      (-1 : ℝ) ^ (E.card + E'.card) * eGap P p lam r (2 * q) β E E'| ≤ 4 ^ q * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ hin).trans ?_
    have h4 : (4 : ℝ) ^ q = 2 ^ q * 2 ^ q := by
      rw [← mul_pow]
      norm_num
    rw [nsmul_eq_mul, h4, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hpow F hFS) (by positivity)
  rw [err_eq h3 P p lam r (2 * q) β hnet hp0 hp.2 hlam hr S F]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add (hgap S F hFS subset_rfl) hout).trans ?_
  have hfin : (4 ^ q + 1) * (q + 1) * (K * c) * W = M + 4 ^ q * M + (4 ^ q + 1) * (K * c * W) := by
    rw [hM]
    ring
  rw [hfin]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg hK.le hc.le) hW0))

end Release
end StageB
end ArwLongrange

#print axioms ArwLongrange.StageB.Release.ErrHeldPiece_holds
