/-
Step 1 of the proposition on the exploration, claim (b) after the release of one particle: linearity
of `val` in the end value, then the two halves and the rerouting bound.
-/
import LongRange.StepOne.VisHyp
import LongRange.StepOne.ValMono
import LongRange.StepOne.Half
import LongRange.StepOne.Reroute

open ArwMonotonicity

namespace ArwLongrange.StepOne

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- `val` is linear in the end value. -/
private lemma val_lin (P : V → V → ℝ) (s p c : ℝ) (D : ℕ) (w : V → Bool → ℝ)
    (g g' : (V → Bool) → List (V × ℕ) → ℝ) (n : ℕ) : ∀ a q,
    val P s p D w (fun a q => c * g a q - g' a q) n a q =
      c * val P s p D w g n a q - val P s p D w g' n a q := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro a q
    simp only [val]
    split
    · rfl
    · simp only [ih, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun i _ => ?_
      ring

theorem HalfReroute_holds : HalfReroute.{u} := by
  have hH : Half.{u} := Half_holds
  have hR : Reroute.{u} := Reroute_holds
  intro V _ _ P p lam δ D j hP h1 hp hp1 hlam hN hδ a ha
  simp only
  set s := lam / (1 + lam) with hs
  set g := gAt (chain P p lam) (fun _ => 1) P j with hg
  set h : (V → Bool) → List (V × ℕ) → ℝ :=
    fun a q => landing P (heldAsleep (chain P p lam) j) q (ofPattern a) with hh
  have hyp : Hyp P s p j g := VisHyp_holds V P p lam j hP h1 hp hp1 hlam hN
  have hs0 := hyp.s_pos.le
  have hw : ∀ (y : V) (b : Bool), 0 ≤ wAll y b ∧ wAll y b ≤ wAll y b :=
    fun _ _ => ⟨zero_le_one, le_rfl⟩
  have mono : ∀ g₁ g₂ : (V → Bool) → List (V × ℕ) → ℝ,
      (∀ a q, 0 ≤ g₁ a q ∧ g₁ a q ≤ g₂ a q) →
      0 ≤ val P s p D wAll g₁ (2 ^ D - 1) a [(j, 1)] ∧
      val P s p D wAll g₁ (2 ^ D - 1) a [(j, 1)] ≤
        val P s p D wAll g₂ (2 ^ D - 1) a [(j, 1)] :=
    fun g₁ g₂ h12 => ValMono_holds V P s p D hP hs0 hyp.s_lt.le hp.le hp1.le wAll wAll g₁ g₂ hw h12
      _ _ _
  have hlin : val P s p D wAll (fun a q => h a q - end1 j g a q) (2 ^ D - 1) a [(j, 1)] =
      val P s p D wAll h (2 ^ D - 1) a [(j, 1)] -
        val P s p D wAll (end1 j g) (2 ^ D - 1) a [(j, 1)] := by
    simpa only [one_mul] using val_lin P s p 1 D wAll h (end1 j g) (2 ^ D - 1) a [(j, 1)]
  have hsg : s * val P s p D wAll g (2 ^ D - 1) a [(j, 1)] ≤
      val P s p D wAll h (2 ^ D - 1) a [(j, 1)] := by
    have hle := (mono (fun a q => s * g a q) h (fun a q =>
      ⟨mul_nonneg hs0 (hyp.g_nonneg a q), (hH V P p lam j hP h1 hp hp1 hlam hN a q).1⟩)).2
    have e := val_lin P s p s D wAll g (fun _ _ => 0) (2 ^ D - 1) a [(j, 1)]
    have e0 := val_lin P s p 0 D wAll g (fun _ _ => 0) (2 ^ D - 1) a [(j, 1)]
    simp only [sub_zero, zero_mul, zero_sub] at e e0
    rw [e] at hle
    linarith
  have h0 : val P s p D wAll (end0 j g) (2 ^ D - 1) a [(j, 1)] ≤
      val P s p D wAll g (2 ^ D - 1) a [(j, 1)] := by
    refine (mono (end0 j g) g fun a q => ?_).2
    unfold end0
    split
    exacts [⟨le_rfl, hyp.g_nonneg a q⟩, ⟨hyp.g_nonneg a q, le_rfl⟩]
  have hδ0 : 0 ≤ δ := (hP j j).trans (hδ j j)
  have hC : 0 ≤ ((2 ^ D - 1 : ℕ) : ℝ) * cOne s p D * δ := by
    have hk : 0 ≤ kappa s := zero_le_one.trans (le_max_left _ _)
    have hm : 0 ≤ muOf s := le_min hs0 (sub_nonneg.2 hyp.s_lt.le)
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) hδ0
    exact mul_nonneg (mul_nonneg hs0 (pow_nonneg hk _))
      (pow_nonneg (inv_nonneg.2 (mul_nonneg hp.le hm)) _)
  have hr := hR V P s p δ D j g hyp hδ a ha
  have := mul_le_mul_of_nonneg_left h0 hC
  rw [hlin, sub_mul]
  linarith

end ArwLongrange.StepOne
