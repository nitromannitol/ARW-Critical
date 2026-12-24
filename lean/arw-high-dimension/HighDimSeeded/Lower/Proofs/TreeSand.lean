/-
The two-sided bound, passed from the torus to the tree with full history (one arrival, strong
killing).
-/
import HighDimSeeded.Lower.Cuts.Calib
import HighDimSeeded.Lower.Proofs.Shared.AccLaw

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology

namespace ArwHighDim.Seeded.Lower.LowerCut

private lemma Tsum_nonneg' {d n : ℕ} (lam r p : ℝ) (α : Torus d n →₀ ℕ) :
    0 ≤ Tsum lam r p α := by
  refine Finset.sum_nonneg fun v _ => integral_nonneg fun κ => ?_
  refine mul_nonneg (Finset.prod_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    ?_
  rw [Finset.prod_empty]
  exact zero_le_one

private lemma Zbar_nonneg' {d n : ℕ} (lam r p : ℝ) (α : Torus d n →₀ ℕ) (b₀ : ℕ) :
    0 ≤ Zbar lam r p α b₀ :=
  Finset.sum_nonneg fun _ _ => measureReal_nonneg

private lemma Qfar_nonneg' {d n : ℕ} (lam r p : ℝ) (α : Torus d n →₀ ℕ) (H ℓ t : ℕ) :
    0 ≤ Qfar lam r p α H ℓ t :=
  integral_nonneg fun _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (walkT_pow_nonneg ℓ x y) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

/-- The two sides of the sandwich and the two rare events give one absolute bound. -/
private lemma sandwich_abs {U A T Z w b c C τ CZ CF B Q : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hb : |b| ≤ B) (hQ : 0 ≤ Q) (hT : 0 ≤ T) (hZ0 : 0 ≤ Z)
    (hw0 : 0 ≤ w) (hZ : Z ≤ CZ * Q * T) (hw : w ≤ CF * Q * T)
    (hlo : A * T + (b - C * τ) * τ ^ 3 * w + c * Z - C * Q * T ≤ U)
    (hup : U ≤ A * T + (b + C * τ) * τ ^ 3 * w + C * Z + C * Q * T) :
    |U - A * T| ≤ ((B + C) * |CF| + C * |CZ| + C) * Q * T := by
  have hQT : 0 ≤ Q * T := mul_nonneg hQ hT
  have hB : 0 ≤ B := (abs_nonneg b).trans hb
  have hw' : w ≤ |CF| * (Q * T) := by
    rw [mul_assoc] at hw
    exact hw.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hQT)
  have hZ' : Z ≤ |CZ| * (Q * T) := by
    rw [mul_assoc] at hZ
    exact hZ.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hQT)
  have h3 : τ ^ 3 ≤ 1 := pow_le_one₀ hτ0 hτ1
  have h30 : 0 ≤ τ ^ 3 := pow_nonneg hτ0 3
  have hCτ : C * τ ≤ C := by nlinarith
  have hCτ0 : 0 ≤ C * τ := mul_nonneg hC.le hτ0
  have key (x : ℝ) (hx : |x| ≤ B + C) : |x * τ ^ 3 * w| ≤ (B + C) * (|CF| * (Q * T)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg h30, abs_of_nonneg hw0]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) h3).trans hx) hw' hw0 (by linarith)
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have k1 := (abs_le.1 (key (b - C * τ) (abs_le.2 ⟨by linarith, by linarith⟩))).1
  have k2 := (abs_le.1 (key (b + C * τ) (abs_le.2 ⟨by linarith, by linarith⟩))).2
  have hCZ : C * Z ≤ C * (|CZ| * (Q * T)) := mul_le_mul_of_nonneg_left hZ' hC.le
  have hcZ : 0 ≤ c * Z := mul_nonneg hc.le hZ0
  have hCZ0 : 0 ≤ C * (|CZ| * (Q * T)) := mul_nonneg hC.le (mul_nonneg (abs_nonneg _) hQT)
  rw [abs_le]
  constructor <;> nlinarith

/-- o.486-492: for `p < 1/8` the identity holds on the tree with full history. -/
theorem TreeSandStmt_holds : TreeSandStmt := by
  intro cons lim zbar far lam hlam q L₀ hq A₀ N Δ hsand z p hz hp hp8
  obtain ⟨C, c, hC, hc, dS, hS⟩ := hsand.2 p hp
  obtain ⟨CZ, dZ, hZ⟩ := zbar lam hlam q (2 * q) (by omega) le_rfl p hp hp8
  obtain ⟨CF, dF, hF⟩ := far lam hlam q L₀ hq p hp hp8
  obtain ⟨δ, hδ, dL, hL⟩ := lim lam hlam p hp hp8
  have hs : sOf lam = lam / (1 + lam) := rfl
  have hs0 : 0 < sOf lam := by rw [hs]; positivity
  have hs1 : sOf lam < 1 := by rw [hs, div_lt_one (by positivity)]; linarith
  set m := min (min (sOf lam) (1 - sOf lam)) δ with hm
  have hm0 : 0 < m := lt_min (lt_min hs0 (by linarith)) hδ
  refine ⟨(|bCoef lam p z| + C) * |CF| + C * |CZ| + C,
    max (max dS dZ) (max dF (max dL (⌈1 / m⌉₊ + 1))), fun d hd => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨⟨hdS, hdZ⟩, hdF, hdL, hdm⟩ := hd
  intro τ r
  have hd0 : 0 < d := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hτ : τ = 1 / (2 * (d : ℝ)) := rfl
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hτ1 : τ ≤ 1 := by
    rw [hτ, div_le_one (by positivity)]
    linarith
  have h2τ : 2 * τ ≤ m := by
    have h1 : 1 / m ≤ (d : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈1 / m⌉₊ ≤ d by omega))
    have e : 2 * τ = 1 / (d : ℝ) := by
      rw [hτ]
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hm0] at h1
    linarith
  have hzτ : |z * τ| ≤ m := by
    rw [abs_mul, abs_of_nonneg hτ0]
    exact (mul_le_mul_of_nonneg_right hz hτ0).trans h2τ
  obtain ⟨hz1, hz2⟩ := abs_le.1 hzτ
  have m1 : m ≤ sOf lam := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : m ≤ 1 - sOf lam := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : m ≤ δ := min_le_right _ _
  have hr : r = sOf lam + z * τ := rfl
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := ⟨by rw [hr]; linarith, by rw [hr]; linarith⟩
  have hrδ : r ∈ Set.Icc (sOf lam - δ) (sOf lam + δ) :=
    ⟨by rw [hr]; linarith, by rw [hr]; linarith⟩
  obtain ⟨hT, hJ⟩ := hL d hdL r hrδ
  obtain ⟨nS, hS'⟩ := hS d hdS
  obtain ⟨nZ, hZ'⟩ := hZ d hdZ
  obtain ⟨nF, hF'⟩ := hF d hdF
  set A := ev A₀ r p τ + ev N z p τ / ev Δ z p τ with hA
  set K := (|bCoef lam p z| + C) * |CF| + C * |CZ| + C with hK
  refine le_of_tendsto_of_tendsto (((hJ.const_mul (1 - p)).const_sub 1).sub
    (hT.const_mul A)).abs (hT.const_mul (K * τ ^ q)) ?_
  filter_upwards [eventually_ge_atTop (max nS (max nZ nF))] with n hn
  simp only [max_le_iff] at hn
  obtain ⟨hnS, hnZ, hnF⟩ := hn
  have h := hS' n hnS z p hz ⟨le_rfl, by linarith⟩ (Finsupp.single (0 : Torus d n) 1)
  have hz' := hZ' n hnZ z hz (Finsupp.single (0 : Torus d n) 1)
  have hf := hF' n hnF z hz (0 : Torus d n)
  have hcons := (cons d n lam r p hd0 hlam hr01 ⟨hp.le, by linarith⟩
    (Finsupp.single (0 : Torus d n) 1)).2
  have h1 : sizeT (Finsupp.single (0 : Torus d n) 1) = 1 := by simp [sizeT]
  rw [h1, Nat.cast_one] at hcons
  dsimp only at h hz' hf
  obtain ⟨hlo, hup⟩ := h
  rw [← eq_sub_of_add_eq hcons]
  exact sandwich_abs hC hc hτ0 hτ1 le_rfl (pow_nonneg hτ0 q) (Tsum_nonneg' _ _ _ _)
    (Zbar_nonneg' _ _ _ _ _) (mul_nonneg (by positivity) (Qfar_nonneg' _ _ _ _ _ _ _)) hz' hf
    hlo hup

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.TreeSandStmt_holds
