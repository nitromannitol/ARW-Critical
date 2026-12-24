/-
The residual of large diameter: split the displacement of a far pair at a large radius.  Below it
`ε^2 P^2 ≤ C ε P^3`, above it `ε^2 P^2` is a small multiple of `ε^3 P`; then the first two far
bounds give `ε^3 B(P) ≤ C B(P^3)`.
-/
import LongRange.StageBFar
import LongRange.Model.TorusLawPiece
import LongRange.Model.WalkConv

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB

namespace Residual

lemma farPairs_le {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] (H L : ℕ)
    {K K₁ K₂ : G → ℝ} {a b : ℝ} (h : ∀ z, z ≠ 0 → K z ≤ a * K₁ z + b * K₂ z) (σ : PState G) :
    farPairs H L K σ ≤ a * farPairs H L K₁ σ + b * farPairs H L K₂ σ := by
  simp only [farPairs, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  split_ifs with hxy
  · exact h _ (sub_ne_zero.2 hxy.1)
  · simp

lemma farPairs_nonneg {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] (H L : ℕ)
    {K : G → ℝ} (h : ∀ z, 0 ≤ K z) (σ : PState G) : 0 ≤ farPairs H L K σ := by
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact h _
  · exact le_rfl

lemma integrable_farPairs (meas : MeasurablePiece) {d N : ℕ} [NeZero N] {lam α r p : ℝ}
    (hok : ModelOK d N lam α r p) {H : ℕ} (hH : 1 ≤ H) (L : ℕ) (β : Torus d N → ℕ)
    (K : Torus d N → ℝ) :
    Integrable (fun ω => farPairs H L K (proc H β ω)) (torusLaw d N lam α r p) := by
  obtain ⟨hd, hN, hlam, hα, hr, hp⟩ := id hok
  have hprob := (TorusLawPiece_holds d N lam α r p hd hN hlam hα hr ⟨hp.1, hp.2.le⟩).2
  refine Integrable.of_bound (meas d N lam α r p hok H hH β (farPairs H L K))
    (∑ x : Torus d N, ∑ y : Torus d N, ‖K (x - y)‖) (ae_of_all _ fun ω => ?_)
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ => norm_nonneg _).trans <| Finset.sum_le_sum fun x _ => ?_
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ => norm_nonneg _).trans <| Finset.sum_le_sum fun y _ => ?_
  split_ifs
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

lemma bSum_le (meas : MeasurablePiece) {d N : ℕ} [NeZero N] {lam α r p : ℝ}
    (hok : ModelOK d N lam α r p) {H : ℕ} (hH : 1 ≤ H) (L : ℕ) (β : Torus d N → ℕ)
    {K K₁ K₂ : Torus d N → ℝ} {a b : ℝ} (h : ∀ z, z ≠ 0 → K z ≤ a * K₁ z + b * K₂ z) :
    bSum d N lam α r p H L β K
      ≤ a * bSum d N lam α r p H L β K₁ + b * bSum d N lam α r p H L β K₂ := by
  have h₁ := (integrable_farPairs meas hok hH L β K₁).const_mul a
  have h₂ := (integrable_farPairs meas hok hH L β K₂).const_mul b
  unfold bSum
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h₁ h₂]
  exact integral_mono (integrable_farPairs meas hok hH L β K) (h₁.add h₂)
    fun ω => farPairs_le H L h _

/-- The split of `P^2` at the radius `δ⁻¹`. -/
lemma sq_le {d N : ℕ} [NeZero N] (hd : 1 ≤ d) {α δ : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (hε : 0 < torusEps d N α) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {z : Torus d N} (hz : z ≠ 0) :
    torusStep α z ^ 2
      ≤ (δ⁻¹ ^ (-((d : ℝ) + 1)) * torusEps d N α)⁻¹ * torusStep α z ^ 3
        + torusEps d N α * δ * torusStep α z := by
  set ε := torusEps d N α with hεdef
  set c : ℝ := δ⁻¹ ^ (-((d : ℝ) + 1)) with hc
  have hm1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
  have hc0 : 0 < c := Real.rpow_pos_of_pos (inv_pos.2 hδ) _
  have hP : 0 ≤ torusStep α z := mul_nonneg hε.le (WalkConv.weight_nn _ _)
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hx : torusLift z ≠ 0 := fun e => hz <| funext fun i =>
    (ZMod.valMinAbs_eq_zero _).1 (congrFun e i)
  have h1 : 1 ≤ euclNorm (torusLift z) := WalkConv.one_le_norm _ hx
  have hw : torusWeight α z = euclNorm (torusLift z) ^ (-((d : ℝ) + α)) := by
    rw [torusWeight, weight, ite_eq_right hx]
  have t1 : 0 ≤ (c * ε)⁻¹ * torusStep α z ^ 3 :=
    mul_nonneg (inv_nonneg.2 (mul_nonneg hc0.le hε.le)) (pow_nonneg hP 3)
  have t2 : 0 ≤ ε * δ * torusStep α z := mul_nonneg (mul_nonneg hε.le hδ.le) hP
  rcases le_or_gt (euclNorm (torusLift z)) δ⁻¹ with hle | hgt
  · have h2 : c ≤ torusWeight α z := by
      rw [hw]
      calc c ≤ δ⁻¹ ^ (-((d : ℝ) + α)) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (by linarith [hα.2])
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by linarith) hle (by linarith [hα.1])
    have h3 : c * ε ≤ torusStep α z := by
      rw [torusStep, ← hεdef, mul_comm c]
      exact mul_le_mul_of_nonneg_left h2 hε.le
    refine le_trans ?_ (le_add_of_nonneg_right t2)
    rw [inv_mul_eq_div, le_div_iff₀ (mul_pos hc0 hε), pow_succ (torusStep α z) 2]
    exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  · have h2 : torusWeight α z ≤ δ := by
      rw [hw]
      calc euclNorm (torusLift z) ^ (-((d : ℝ) + α))
          ≤ euclNorm (torusLift z) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hα.1])
        _ = (euclNorm (torusLift z))⁻¹ := Real.rpow_neg_one _
        _ ≤ δ := inv_le_of_inv_le₀ hδ hgt.le
    refine le_trans ?_ (le_add_of_nonneg_left t1)
    rw [sq]
    refine mul_le_mul_of_nonneg_right ?_ hP
    rw [torusStep, ← hεdef]
    exact mul_le_mul_of_nonneg_left h2 hε.le

end Residual

open Residual in
theorem ResidualPiece_holds : ResidualPiece := by
  intro meas mass torus first middle d hd lam hlam q L H hq hL hH η hη
  have hH1 : 1 ≤ H := by omega
  obtain ⟨A, C₁, α₁, -, hC₁, hα₁, h1⟩ := first d hd lam hlam q L H hq hL hH
  obtain ⟨C₂, α₂, hC₂, hα₂, h2⟩ := middle d hd lam hlam A H L hH1
  obtain ⟨c₀, C₀, hc₀, hcC, hm⟩ := (mass d hd).2
  have hC₀ : 0 < C₀ := hc₀.trans_le hcC
  set C := C₁ * C₂ with hCdef
  have hC : 0 < C := mul_pos hC₁ hC₂
  set δ : ℝ := min 1 (η / (3 * C)) with hδdef
  have hδ : 0 < δ := lt_min one_pos (div_pos hη (by positivity))
  set c : ℝ := δ⁻¹ ^ (-((d : ℝ) + 1)) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos (inv_pos.2 hδ) _
  have hs : 0 < c⁻¹ + C := add_pos (inv_pos.2 hc0) hC
  refine ⟨min (min α₁ α₂) (min (1 / 4) (η / (4 * C₀ * (c⁻¹ + C)))),
    lt_min (lt_min hα₁ hα₂) (lt_min (by norm_num) (div_pos hη (by positivity))), fun α hα => ?_⟩
  have ha1 : α ∈ Set.Ioc 0 α₁ := ⟨hα.1, hα.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have ha2 : α ∈ Set.Ioc 0 α₂ := ⟨hα.1, hα.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have ha4 : α ∈ Set.Ioc (0 : ℝ) (1 / 4) :=
    ⟨hα.1, hα.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have haη : α ≤ η / (4 * C₀ * (c⁻¹ + C)) :=
    hα.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N₁, hN₁⟩ := h1 α ha1
  obtain ⟨N₂, hN₂⟩ := h2 α ha2
  obtain ⟨N₃, hN₃⟩ := (torus mass d hd).1 α ha4
  refine ⟨max (max N₁ N₂) (max N₃ 2), fun N _ hN hodd p hp r hr β => ?_⟩
  rw [max_le_iff, max_le_iff, max_le_iff] at hN
  obtain ⟨⟨hN1', hN2'⟩, hN3', hN4⟩ := hN
  have hok : ModelOK d N lam α r p :=
    ⟨hd, by omega, hlam, hα.1, hr, le_trans (by norm_num) hp.1, hp.2⟩
  obtain ⟨hlow, hup, -⟩ := hN₃ N hN3' hodd
  set ε := torusEps d N α with hεdef
  have hε : 0 < ε := ((mul_pos hc₀ hα.1).trans_le (hm α ha4).1).trans_le hlow
  -- `ε` is small
  have hsmall : ε * (c⁻¹ + C) ≤ η / 2 := by
    have h3 : ε ≤ 2 * (C₀ * α) := hup.trans (by linarith [(hm α ha4).2.1])
    have h4 := (le_div_iff₀ (show 0 < 4 * C₀ * (c⁻¹ + C) by positivity)).1 haη
    nlinarith [mul_le_mul_of_nonneg_right h3 hs.le]
  have hδC : δ * C ≤ η / 3 := by
    have h3 := (le_div_iff₀ (show 0 < 3 * C by positivity)).1 (min_le_right (1 : ℝ) (η / (3 * C)))
    rw [← hδdef] at h3
    linarith
  set B₁ := bSum d N lam α r p H L β (torusStep α) with hB₁
  set B₂ := bSum d N lam α r p H L β (fun x => torusStep α x ^ 2) with hB₂
  set B₃ := bSum d N lam α r p H L β (fun x => torusStep α x ^ 3) with hB₃
  have hB₃0 : 0 ≤ B₃ := integral_nonneg fun ω =>
    farPairs_nonneg H L (fun z => pow_nonneg (mul_nonneg hε.le (WalkConv.weight_nn _ _)) 3) _
  have hfar : ε ^ 3 * B₁ ≤ C * B₃ := by
    have h3 := (hN₁ N hN1' hodd p hp r hr β).trans
      (mul_le_mul_of_nonneg_left (hN₂ N hN2' hodd p hp r hr β) hC₁.le)
    rw [← hB₁, ← hB₃, ← hεdef] at h3
    refine (mul_le_mul_of_nonneg_left h3 (pow_nonneg hε.le 3)).trans_eq ?_
    rw [hCdef, inv_pow]
    field_simp
  have hsq : B₂ ≤ (c * ε)⁻¹ * B₃ + ε * δ * B₁ :=
    bSum_le meas hok hH1 L β fun z hz =>
      sq_le hd ha4 hε hδ (min_le_left _ _) hz
  have e1 : ε ^ 2 * B₂ ≤ ε * c⁻¹ * B₃ + δ * (ε ^ 3 * B₁) := by
    refine (mul_le_mul_of_nonneg_left hsq (sq_nonneg ε)).trans_eq ?_
    rw [mul_inv]
    field_simp
  have e2 : δ * (ε ^ 3 * B₁) ≤ δ * C * B₃ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hfar hδ.le
  have e3 : ε ^ 4 * B₁ ≤ ε * C * B₃ := by
    rw [pow_succ' ε 3, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hfar hε.le
  have e4 : (ε * (c⁻¹ + C) + δ * C) * B₃ ≤ η * B₃ :=
    mul_le_mul_of_nonneg_right (by linarith) hB₃0
  linarith

end Forest
end ArwLongrange
