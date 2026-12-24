/-
The power-law step law on a large odd torus: its normalizing constant lies in `[ε, 2ε]`, and its
convolution powers obey the bounds of the lattice with constants which do not depend on the side.
-/
import LongRange.Model.WalkConv

open ArwMonotonicity
open scoped ENNReal

namespace ArwLongrange

variable {d N : ℕ} [NeZero N]

open WalkConv

private lemma torusLift_injective : Function.Injective (torusLift : Torus d N → Site d) :=
  have _ := ‹NeZero N›
  fun _ _ h => funext fun i => ZMod.injective_valMinAbs (congrFun h i)

private lemma torusLift_zero : torusLift (0 : Torus d N) = 0 :=
  have _ := ‹NeZero N›
  funext fun _ => ZMod.valMinAbs_zero _

private lemma torusLift_ne (x : Torus d N) (hx : x ≠ 0) : torusLift x ≠ 0 := fun h =>
  hx (torusLift_injective (h.trans torusLift_zero.symm))

private lemma torusNorm_add (a b : Torus d N) :
    euclNorm (torusLift (a + b)) ≤ euclNorm (torusLift a) + euclNorm (torusLift b) := by
  have _ := ‹NeZero N›
  refine le_trans ?_ (euclNorm_add _ _)
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => sq_le_sq.2 ?_)
  have h := ZMod.natAbs_valMinAbs_add_le (a i) (b i)
  have h' : |(a i + b i).valMinAbs| ≤ |(a i).valMinAbs + (b i).valMinAbs| := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast h
  exact_mod_cast h'

/-- The sum of the weights over the torus is a partial sum of the lattice sum. -/
private lemma torus_sum_le {β : ℝ} (hs : Summable fun x : Site d => weight β x) :
    ∑ x : Torus d N, torusWeight β x ≤ ∑' x : Site d, weight β x := by
  have h := hs.sum_le_tsum ((Finset.univ : Finset (Torus d N)).map ⟨_, torusLift_injective⟩)
    fun x _ => weight_nn β x
  rwa [Finset.sum_map] at h

/-- A finite set of lattice sites is counted by every torus of large side. -/
private lemma sum_le_torus (β : ℝ) (u : Finset (Site d)) : ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N],
    N₀ ≤ N → ∑ y ∈ u, weight β y ≤ ∑ x : Torus d N, torusWeight β x := by
  refine ⟨2 * (u.sup fun y => Finset.univ.sup fun i => (y i).natAbs) + 1, fun N _ hN => ?_⟩
  have hlift : ∀ y ∈ u, torusLift (fun i => (y i : ZMod N)) = y := fun y hy => by
    funext i
    refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
    have h1 : (y i).natAbs ≤ u.sup fun y => Finset.univ.sup fun i => (y i).natAbs :=
      (Finset.le_sup (f := fun i => (y i).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun y : Site d => Finset.univ.sup fun i => (y i).natAbs) hy)
    constructor <;> omega
  have h : ∑ y ∈ u, weight β y = ∑ x ∈ u.image (fun y i => (y i : ZMod N)), torusWeight β x := by
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun y hy => by rw [torusWeight, hlift y hy]
    · intro a ha b hb hab
      rw [← hlift a ha, ← hlift b hb]
      exact congrArg torusLift hab
  rw [h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => weight_nn _ _

/-- Lines 95 and 97 on the torus. -/
theorem WalkTorusPiece_holds : WalkTorusPiece := by
  intro hM d hd
  obtain ⟨hsw, c, C, hc, hcC, hα⟩ := hM d hd
  constructor
  · intro α hαI
    have hε : 0 < eps d α := (mul_pos hc hαI.1).trans_le (hα α hαI).1
    set T : ℝ := ∑' x : Site d, weight α x with hT
    have hT0 : 0 < T := inv_pos.1 hε
    have hev : ∀ᶠ u : Finset (Site d) in Filter.atTop, T / 2 < ∑ y ∈ u, weight α y :=
      (hsw α hαI.1).hasSum.eventually_const_lt (by linarith)
    obtain ⟨u, hu⟩ := hev.exists
    obtain ⟨N₀, hN₀⟩ := sum_le_torus α u
    refine ⟨N₀, fun N _ hN _ => ?_⟩
    have h1 : T / 2 ≤ ∑ x : Torus d N, torusWeight α x := hu.le.trans (hN₀ N hN)
    have h2 : ∑ x : Torus d N, torusWeight α x ≤ T := torus_sum_le (hsw α hαI.1)
    have h3 : 0 < ∑ x : Torus d N, torusWeight α x := (half_pos hT0).trans_le h1
    refine ⟨inv_anti₀ h3 h2, ?_, ?_⟩
    · calc torusEps d N α ≤ (T / 2)⁻¹ := inv_anti₀ (half_pos hT0) h1
        _ = 2 * eps d α := by rw [inv_div, eps, ← hT, div_eq_mul_inv]
    · simp only [torusStep]
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ h3.ne'
  intro l hl
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  set S : ℝ := ∑' x : Site d, weight ((d : ℝ) / m) x with hSdef
  have hS : 0 ≤ S := tsum_nonneg (weight_nn _)
  set L : ℝ := ((m + 1 : ℕ) : ℝ) with hL
  have hLpos : 0 < L := by rw [hL]; positivity
  have hA : 0 ≤ L * (2 ^ (m + 1) * S ^ m) :=
    mul_nonneg hLpos.le (mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg hS m))
  have hB : 0 < L * L ^ ((d : ℝ) + 1 / 4) := mul_pos hLpos (Real.rpow_pos_of_pos hLpos _)
  refine ⟨L * (2 ^ (m + 1) * S ^ m) + L * L ^ ((d : ℝ) + 1 / 4), by linarith,
    fun α hαI N _ _ h2ε => ?_⟩
  have hε : 0 ≤ eps d α := inv_nonneg.2 (tsum_nonneg (weight_nn _))
  have hw : ∀ (β : ℝ) (x : Torus d N), 0 ≤ torusWeight β x := fun β x => weight_nn _ _
  have hK : 0 ≤ torusEps d N α := inv_nonneg.2 (Finset.sum_nonneg fun x _ => hw _ x)
  have h0 : ∀ x : Torus d N, 0 ≤ torusStep α x := fun x => mul_nonneg hK (hw _ x)
  have hsm : Summable fun x : Torus d N => torusStep α x := Summable.of_finite
  have h1 : ∑' x : Torus d N, torusStep α x ≤ 1 := by
    rw [tsum_fintype]
    simp only [torusStep]
    rw [← Finset.mul_sum]
    exact inv_mul_le_one
  have hsumS : 0 < m → ∑' x : Torus d N, ENNReal.ofReal (torusWeight ((d : ℝ) / m) x) ≤
      ENNReal.ofReal S := fun hm => by
    have hpos : (0 : ℝ) < (d : ℝ) / m := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      have : (0 : ℝ) < m := by exact_mod_cast hm
      positivity
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun x _ => hw _ x]
    exact ENNReal.ofReal_le_ofReal (torus_sum_le (hsw _ hpos))
  have hb := WalkConv.bounds d (fun x : Torus d N => euclNorm (torusLift x))
    (by rw [torusLift_zero, euclNorm_zero]) (fun x hx => one_le_norm _ (torusLift_ne x hx))
    torusNorm_add (fun β x => torusWeight β x)
    (fun β => by rw [torusWeight, torusLift_zero, weight_zero])
    (fun β x hx => weight_ne β _ (torusLift_ne x hx)) (fun x : Torus d N => torusStep α x)
    (torusEps d N α) α hK hαI.1 hαI.2 (fun _ => rfl) hsm h1 m S hS hsumS
  refine ⟨fun x => ⟨WalkConv.conv_nonneg _ h0 hsm h1 _ _, ?_⟩, fun x hx => ?_⟩
  · refine (hb.1 x).trans ?_
    rw [← hL]
    have h2 : torusEps d N α ^ (m + 1) ≤ 2 ^ (m + 1) * eps d α ^ (m + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hK h2ε _
    calc L * (torusEps d N α ^ (m + 1) * S ^ m)
        ≤ L * (2 ^ (m + 1) * eps d α ^ (m + 1) * S ^ m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (pow_nonneg hS m)) hLpos.le
      _ = L * (2 ^ (m + 1) * S ^ m) * eps d α ^ (m + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (pow_nonneg hε _)
  · exact (hb.2 x hx).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (h0 x))

end ArwLongrange
