/-
The steps of `le:miss` (l.640-646): the statements from which `PieceMiss` of Inner.lean follows.
`S` is the walk on `V`, `A0` the set of the sites of `V` in the box of radius `K0 L`, `w` the reward
on the jumps into `i`, `v` the reward `L^{-2}` on the jumps from the cube `B + y`, `h` the drive and
`t = c0 / loss d L` in `pr:penalty`.

`MissArrivals`, `MissMean`: the arrivals at `i` are the jumps into `i` and their mean.
`MissRestrict`: the Green function of the walk killed outside `A0`, and its exit probability.
`MissRewardV`, `MissRewardW`: the mean total rewards of a walk for `v` and for `w`.
`MissLast`: the last term of `pr:penalty`.
`pieceMiss_of_cuts`: they give `PieceMiss` (the set of zero arrivals, and the choice of the
constants `K0`, `c0`, `C_e` in this order).

Line numbers are lines of lower.tex.
-/
import Hyperuniformity.PenaltySteps
import Hyperuniformity.LatticeSums

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical

open ArwMonotonicity ArwDensity ArwStacks

namespace ArwLower

open Sys

/-- The reward `1` on every jump into `i`. -/
noncomputable def intoReward (d : ℕ) (V : Finset (Site d)) (i : V) : V → Fin d × Bool → ℝ≥0 :=
  fun k a => if a ∈ marksInto d V (i : Site d) k then 1 else 0

/-- Almost surely the arrivals under a drive `h ≥ 0` are `h` and the counted jumps into the site. -/
def MissArrivals : Prop :=
  SharedUsed → RestUsed → ∀ (d : ℕ) [NeZero d] (lam : ℝ), 0 < lam →
    ∀ (V : Finset (Site d)) (h : V → ℤ), 0 ≤ h → ∀ᵐ ω ∂gridLaw d V lam,
      (∀ k a, 0 ≤ outCount ω ((gridNet d V).zL ω h) k a) ∧
      ∀ j : V, (gridNet d V).zL ω h j
        = h j + ∑ k : V, ∑ a ∈ marksInto d V (j : Site d) k,
            outCount ω ((gridNet d V).zL ω h) k a

/-- The mean number of arrivals at a site other than the far site. -/
def MissMean : Prop :=
  SharedUsed → RestUsed → ∀ (d : ℕ) [NeZero d] (lam : ℝ), 0 < lam →
    ∀ (V : Finset (Site d)) (i : V) (L : ℕ), (i : Site d) ≠ far d L → ∀ k : ℕ,
      Integrable (fun ω => ((gridNet d V).zL ω (drive d L V k) i : ℝ)) (gridLaw d V lam) ∧
      ∫ ω, ((gridNet d V).zL ω (drive d L V k) i : ℝ) ∂gridLaw d V lam
        = (k : ℝ) * greenAt d V (far d L) i

/-- The Green function of the walk restricted to a set of sites of `V`, bounded uniformly in the
two sets, and the probability to leave that set. -/
def MissRestrict : Prop :=
  GreenFree → ∀ (d : ℕ) [NeZero d], 3 ≤ d → ∃ C : ℝ, 0 < C ∧
    ∀ (V : Finset (Site d)) (U : Finset V),
      (∀ a b : U, 0 ≤ ((gridNet d V).restrict U).green a b ∧
        ((gridNet d V).restrict U).green a b
          ≤ C * (1 + (supNorm ((a.1 : Site d) - (b.1 : Site d)) : ℝ)) ^ ((2 : ℤ) - d)) ∧
      ∀ x : U,
        ∑ j : U, ((gridNet d V).restrict U).green x j * ∑ k ∈ Uᶜ, (gridNet d V).P j.1 k ≤ 1

/-- The mean total reward `q_j` for `v`: bounded everywhere, small far from the cube. -/
def MissRewardV : Prop :=
  GreenFree → LatticeSums → ∀ (d : ℕ) [NeZero d], 3 ≤ d → ∀ (lam : ℝ) (hlam : 0 < lam),
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L → ∀ y ∈ cube d L, ∀ (V : Finset (Site d)) (j : V),
      (gridSys d V lam hlam).walkReward (cubeReward d L V y) j ≤ C ∧
      ∀ K : ℕ, 4 ≤ K → (j : Site d) ∉ box d (K * L) →
        (gridSys d V lam hlam).walkReward (cubeReward d L V y) j ≤ C * (K : ℝ) ^ ((2 : ℤ) - d)

/-- The mean total reward for `w` is at most the Green function at `i`. -/
def MissRewardW : Prop :=
  ∀ (d : ℕ) [NeZero d] (lam : ℝ) (hlam : 0 < lam) (V : Finset (Site d)) (i j : V),
    0 ≤ (gridSys d V lam hlam).walkReward (intoReward d V i) j ∧
      (gridSys d V lam hlam).walkReward (intoReward d V i) j ≤ greenAt d V j i

/-- The last term of `pr:penalty` is of order `loss d L`. -/
def MissLast : Prop :=
  GreenFree → LatticeSums → ∀ (d : ℕ) [NeZero d], 3 ≤ d → ∀ (lam : ℝ) (hlam : 0 < lam) (K : ℕ),
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L → ∀ y ∈ cube d L, ∀ (V : Finset (Site d)) (U : Finset V),
      (∀ j ∈ U, (j : Site d) ∈ box d (K * L)) → ∀ i : U, ((i.1 : V) : Site d) ∈ cube d L →
        ∑ j : U, ((gridSys d V lam hlam).net.restrict U).green i j
            * (1 - (gridSys d V lam hlam).s j.1)
            * (gridSys d V lam hlam).walkReward (intoReward d V i.1) j.1
            * (gridSys d V lam hlam).walkReward (cubeReward d L V y) j.1
          ≤ C * loss d L

private lemma far_supNorm {d L : ℕ} (hd : 3 ≤ d) {i : Site d} (hi : i ∈ cube d L) :
    L ≤ supNorm (far d L - i) := by
  have h := (Finset.mem_Icc.1 hi).2 ⟨0, by omega⟩
  refine le_trans ?_ (Finset.le_sup (f := fun k => ((far d L - i) k).natAbs)
    (Finset.mem_univ (⟨0, by omega⟩ : Fin d)))
  simp only [far, Pi.sub_apply, ite_true] at h ⊢
  omega

private lemma cube_subset_box {d L K : ℕ} (hK : 1 ≤ K) {i : Site d} (hi : i ∈ cube d L) :
    i ∈ box d (K * L) := by
  have hKL : L ≤ K * L := Nat.le_mul_of_pos_left L hK
  refine Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 ?_
  have h1 := (Finset.mem_Icc.1 hi).1 k
  have h2 := (Finset.mem_Icc.1 hi).2 k
  simp only at h1 h2
  omega

private lemma P_nonneg' {V : Type} [Fintype V] [DecidableEq V] {A : V → Type} [∀ i, Fintype (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] (net : Net V A) (i j : V) :
    0 ≤ net.P i j := by
  simp only [Net.P, Matrix.of_apply]
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs
  exacts [ENNReal.toReal_nonneg, le_rfl]

private lemma middle_le {V : Type} [Fintype V] [DecidableEq V] {A : V → Type}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A) (U : Finset V) (x : U) (q : V → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hG : ∀ a b : U, 0 ≤ (net.restrict U).green a b)
    (hex : ∑ j : U, (net.restrict U).green x j * ∑ k ∈ Uᶜ, net.P j.1 k ≤ 1)
    (hq : ∀ k ∉ U, q k ≤ B) :
    ∑ j : U, (net.restrict U).green x j * ∑ k ∈ Uᶜ, net.P j.1 k * q k ≤ B := by
  have h1 : ∀ j : U, ∑ k ∈ Uᶜ, net.P j.1 k * q k ≤ (∑ k ∈ Uᶜ, net.P j.1 k) * B := by
    intro j
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (hq k (Finset.mem_compl.1 hk)) (P_nonneg' _ _ _)
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h1 j) (hG x j)).trans ?_
  simp only [← mul_assoc, ← Finset.sum_mul]
  exact mul_le_of_le_one_left hB hex

/-- `pr:penalty` with each of its three terms at most `ε / 3`. -/
private lemma penalty_le (pp : PrPenalty) (S : Sys) (w v : ∀ k, S.A k → ℝ≥0) (A0 : Finset S.V)
    (x : A0) (h : S.V → ℕ) (t : ℝ≥0) {ε Cv B : ℝ} (hε : 0 < ε) (hCv : 0 < Cv) (hB : 0 ≤ B)
    (hBε : B ≤ ε / 3) (hG : ∀ a b : A0, 0 ≤ (S.net.restrict A0).green a b)
    (hex : ∑ j : A0, (S.net.restrict A0).green x j * ∑ k ∈ A0ᶜ, S.net.P j.1 k ≤ 1)
    (hq : S.walkReward v x.1 ≤ Cv) (hfar : ∀ k ∉ A0, S.walkReward v k ≤ B)
    (hlast : (t : ℝ) * ∑ j : A0, (S.net.restrict A0).green x j * (1 - S.s j.1)
        * S.walkReward w j.1 * S.walkReward v j.1 ≤ ε / 3)
    (hint : ∫⁻ ω, ENNReal.ofReal (Real.exp (-(t : ℝ) * (S.reward w ω (S.arrivals h ω)).toReal))
        ∂S.law ≤ ENNReal.ofReal (ε / (3 * Cv))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(t : ℝ) * (S.reward w ω (S.arrivals h ω)).toReal))
        * S.addReward v x.1 (S.after h ω) ∂S.law ≤ ENNReal.ofReal ε := by
  refine (pp S w v A0 x h t).trans ?_
  have h3 : ENNReal.ofReal ε
      = ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [h3]
  refine add_le_add (add_le_add ?_ (ENNReal.ofReal_le_ofReal ?_))
    (ENNReal.ofReal_le_ofReal hlast)
  · refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hq) hint).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hCv.le]
    congr 1
    field_simp
  · exact (middle_le S.net A0 x (S.walkReward v) hB hG hex hfar).trans hBε

private lemma green_inst {W : Type} {B : W → Type} [∀ i, Fintype (B i)]
    [∀ i, MeasurableSpace (B i)] [∀ i, MeasurableSingletonClass (B i)] (net : Net W B)
    (f₁ f₂ : Fintype W) (d₁ d₂ : DecidableEq W) (x y : W) :
    (letI := f₁; letI := d₁; net.green x y) = (letI := f₂; letI := d₂; net.green x y) := by
  obtain rfl := Subsingleton.elim f₁ f₂
  obtain rfl := Subsingleton.elim d₁ d₂
  rfl

/-- `le:miss` (l.640-646) from these statements. -/
theorem pieceMiss_of_cuts (arr : MissArrivals) (mean : MissMean) (res : MissRestrict)
    (rv : MissRewardV) (last : MissLast) : PieceMiss := by
  intro sh re free sums tb pp d _ hd lam hlam ε hε
  obtain ⟨_, -, hR⟩ := res free d hd
  obtain ⟨Cv, hCv, hV⟩ := rv free sums d hd lam hlam
  obtain ⟨cT, CT, hcT, -, hT⟩ := tb d hd lam hlam
  obtain ⟨_, Cg, -, hCg, hfree, hle, -⟩ := free d hd
  set K0 : ℕ := max 4 ⌈3 * Cv / ε⌉₊ with hK0
  have hK4 : 4 ≤ K0 := le_max_left _ _
  have hKpos : (0 : ℝ) < K0 := by exact_mod_cast (show 0 < K0 by omega)
  have hmid : Cv * (K0 : ℝ) ^ ((2 : ℤ) - d) ≤ ε / 3 := by
    have h1 : (K0 : ℝ) ^ ((2 : ℤ) - d) ≤ (K0 : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by exact_mod_cast (show 1 ≤ K0 by omega)) (by omega)
    have h2 : 3 * Cv / ε ≤ K0 :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 ⌈3 * Cv / ε⌉₊)
    rw [zpow_neg_one] at h1
    refine (mul_le_mul_of_nonneg_left h1 hCv.le).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hKpos]
    rw [div_le_iff₀ hε] at h2
    nlinarith
  obtain ⟨CL, hCL, hL'⟩ := last free sums d hd lam hlam K0
  set c0 : ℝ := min (1 / 2) (ε / (3 * CL)) with hc0
  have hc0pos : 0 < c0 := lt_min (by norm_num) (div_pos hε (by positivity))
  have hc0last : c0 * CL ≤ ε / 3 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hCL.le).trans (le_of_eq ?_)
    field_simp
  set α : ℝ := cT * c0 * Real.exp (-CT * c0) with hα
  have hαpos : 0 < α := mul_pos (mul_pos hcT hc0pos) (Real.exp_pos _)
  set Ce : ℝ := 3 * Cv / (α * ε) + 1 with hCe
  have hCepos : 0 < Ce := by positivity
  have hfirst : Cv * Real.exp (-(α * Ce)) ≤ ε / 3 := by
    have h1 : α * Ce ≤ Real.exp (α * Ce) := by
      have := Real.add_one_le_exp (α * Ce)
      linarith
    have h2 : α * Ce = 3 * Cv / ε + α := by
      rw [hCe]
      field_simp
    have h3 : 3 * Cv / ε ≤ Real.exp (α * Ce) := by linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hε] at h3
    linarith
  refine ⟨Ce, Cg * (Ce + 1), hCepos, by positivity, fun L hL => ?_⟩
  obtain ⟨V1, hV1⟩ := hT L hL
  refine ⟨V1 ∪ box d (K0 * L), fun V hVsub i hi => ?_⟩
  intro k h
  have hb : 1 ≤ loss d L := Sums.one_le_loss d hL
  have hbpos : 0 < loss d L := by linarith
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hsup := far_supNorm hd hi
  have hfar : (i : Site d) ≠ far d L := by
    intro e
    rw [e, sub_self] at hsup
    have h0 : supNorm (0 : Site d) = 0 :=
      Nat.le_zero.1 (Finset.sup_le fun _ _ => le_of_eq (by simp))
    omega
  have hG : greenAt d V (far d L) i ≤ Cg * (L : ℝ) ^ ((2 : ℤ) - d) := by
    refine (hle V _ _).trans ((hfree _ _).2.trans (mul_le_mul_of_nonneg_left ?_ hCg.le))
    have h1 : (L : ℝ) ≤ 1 + (supNorm (far d L - (i : Site d)) : ℝ) := by
      have : (L : ℝ) ≤ (supNorm (far d L - (i : Site d)) : ℝ) := by exact_mod_cast hsup
      linarith
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (2 : ℤ) - d = -(m : ℤ) := ⟨d - 2, by omega⟩
    rw [hm, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hLpos m) (pow_le_pow_left₀ hLpos.le h1 m)
  have hpow : (L : ℝ) ^ (d - 2) * (L : ℝ) ^ ((2 : ℤ) - d) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hLpos.ne',
      show ((d - 2 : ℕ) : ℤ) + ((2 : ℤ) - d) = 0 by omega, zpow_zero]
  have hsmall : (L : ℝ) ^ ((2 : ℤ) - d) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by exact_mod_cast (show 1 ≤ L by omega)) (by omega)
  have hkG : (k : ℝ) * greenAt d V (far d L) i ≤ Cg * (Ce + 1) * loss d L := by
    have hk : (k : ℝ) ≤ Ce * (L : ℝ) ^ (d - 2) * loss d L + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    refine (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_right hk (mul_nonneg hCg.le (by positivity))).trans ?_
    have e : (Ce * (L : ℝ) ^ (d - 2) * loss d L + 1) * (Cg * (L : ℝ) ^ ((2 : ℤ) - d))
        = Cg * (Ce * loss d L * ((L : ℝ) ^ (d - 2) * (L : ℝ) ^ ((2 : ℤ) - d))
          + (L : ℝ) ^ ((2 : ℤ) - d)) := by ring
    rw [e, hpow, mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hCg.le
  refine ⟨fun y hy => ?_, ?_, hkG⟩
  swap
  · exact (mean sh re d lam hlam V i L hfar k).2.trans_le hkG
  set S : Sys := gridSys d V lam hlam
  set A0 : Finset V := Finset.univ.filter fun j => (j : Site d) ∈ box d (K0 * L) with hA0
  have hiA : i ∈ A0 :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, cube_subset_box (by omega) hi⟩
  set x : A0 := ⟨i, hiA⟩ with hx
  set h' : V → ℕ := fun j => if (j : Site d) = far d L then k else 0 with hh'
  set t : ℝ≥0 := ⟨c0 / loss d L, by positivity⟩ with ht
  have htc : (t : ℝ) = c0 / loss d L := rfl
  have hdrive : S.int h' = h := by
    funext j
    show ((h' j : ℕ) : ℤ) = drive d L V k j
    simp only [hh', drive, Nat.cast_ite, Nat.cast_zero]
  have hh0 : (0 : V → ℤ) ≤ h := by
    intro j
    show (0 : ℤ) ≤ if (j : Site d) = far d L then (k : ℤ) else 0
    split_ifs <;> simp
  set z : Env (fun _ : V => Fin d × Bool) → ℤ := fun ω => (gridNet d V).zL ω h i with hz
  have hdamp : ∀ᵐ ω ∂gridLaw d V lam,
      ENNReal.ofReal (Real.exp (-(t : ℝ)
          * (S.reward (intoReward d V i) ω (S.arrivals h' ω)).toReal))
        = ENNReal.ofReal (Real.exp (-(t : ℝ) * (z ω : ℝ))) := by
    filter_upwards [arr sh re d lam hlam V h hh0] with ω ⟨hpos, hsum⟩
    have e : z ω = ∑ k : V, ∑ a ∈ marksInto d V (i : Site d) k,
        outCount ω ((gridNet d V).zL ω h) k a := by
      have h0 : h i = 0 := by
        show (if (i : Site d) = far d L then (k : ℤ) else 0) = 0
        rw [ite_eq_right hfar]
      show (gridNet d V).zL ω h i = _
      rw [hsum i, h0, zero_add]
      rfl
    have hz0 : 0 ≤ z ω := e ▸ Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun a _ => hpos k a
    have hr : S.reward (intoReward d V i) ω (S.arrivals h' ω) = ((z ω).toNat : ℝ≥0∞) := by
      have hn : (z ω).toNat = ∑ k : V, ∑ a ∈ marksInto d V (i : Site d) k,
          (outCount ω ((gridNet d V).zL ω h) k a).toNat := by
        rw [← Int.toNat_natCast (∑ k : V, ∑ a ∈ marksInto d V (i : Site d) k,
          (outCount ω ((gridNet d V).zL ω h) k a).toNat), e]
        push_cast
        refine congrArg Int.toNat (Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun a _ => ?_)
        exact (Int.toNat_of_nonneg (hpos k a)).symm
      rw [hn, Nat.cast_sum]
      unfold Sys.reward Sys.arrivals
      rw [hdrive]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.cast_sum]
      show ∑ a : Fin d × Bool, ((intoReward d V i k a : ℝ≥0) : ℝ≥0∞)
        * ((outCount ω ((gridNet d V).zL ω h) k a).toNat : ℝ≥0∞) = _
      simp only [intoReward, apply_ite ENNReal.ofNNReal, ENNReal.coe_one, ENNReal.coe_zero,
        ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hz1 : (((z ω).toNat : ℝ≥0∞)).toReal = (z ω : ℝ) := by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast Int.toNat_of_nonneg hz0
    rw [hr, hz1]
  have hint : ∫⁻ ω, ENNReal.ofReal (Real.exp (-(t : ℝ)
        * (S.reward (intoReward d V i) ω (S.arrivals h' ω)).toReal)) ∂gridLaw d V lam
      ≤ ENNReal.ofReal (Real.exp (-(α * Ce))) := by
    refine (lintegral_congr_ae hdamp).trans_le ?_
    have htpos : (0 : ℝ) < t := htc ▸ div_pos hc0pos hbpos
    have htle : (t : ℝ) ≤ 1 / 2 :=
      htc ▸ (div_le_self hc0pos.le hb).trans (min_le_left _ _)
    refine (hV1 V (Finset.union_subset_left hVsub) i hi k t htpos htle).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have htb : (t : ℝ) * loss d L = c0 := by rw [htc, div_mul_cancel₀ _ hbpos.ne']
    have hk : Ce * (L : ℝ) ^ (d - 2) * loss d L ≤ k := Nat.le_ceil _
    have h1 : Ce * c0 ≤ (k : ℝ) * t * (L : ℝ) ^ ((2 : ℤ) - d) := by
      have e : Ce * c0 = (Ce * (L : ℝ) ^ (d - 2) * loss d L) * t * (L : ℝ) ^ ((2 : ℤ) - d) := by
        rw [← htb]
        linear_combination (-(Ce * (t : ℝ) * loss d L)) * hpow
      rw [e]
      gcongr
    rw [show -CT * (t : ℝ) * loss d L = -CT * c0 by rw [← htb]; ring]
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg hcT.le (Real.exp_pos (-CT * c0)).le)
    rw [hα]
    nlinarith [h2]
  have hmeas : MeasurableSet
      {ω : Env (fun _ : V => Fin d × Bool) | (gridNet d V).zL ω h i = 0} := by
    have hm : Measurable fun ω => (gridNet d V).zL ω h :=
      (sh.1 S (iidBits S.s)).1.2.2.2.1 h
    exact (measurable_pi_apply i).comp hm (measurableSet_singleton 0)
  have hleft : ∫⁻ ω in {ω | (gridNet d V).zL ω h i = 0},
        gridReward d V (cubeReward d L V y) ((gridNet d V).U h ω)
          ((gridNet d V).zL ((gridNet d V).U h ω) (Pi.single i 1)) ∂gridLaw d V lam
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-(t : ℝ)
            * (S.reward (intoReward d V i) ω (S.arrivals h' ω)).toReal))
          * S.addReward (cubeReward d L V y) i (S.after h' ω) ∂gridLaw d V lam := by
    refine le_trans (lintegral_mono_ae ?_) (setLIntegral_le_lintegral _ _)
    filter_upwards [ae_restrict_of_ae hdamp, ae_restrict_mem hmeas] with ω h1 h2
    have h3 : z ω = 0 := h2
    rw [h1, h3, Int.cast_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    have hu : S.int (S.unit i) = Pi.single (M := fun _ : V => ℤ) i 1 := by
      refine funext fun j : V => ?_
      show (((Pi.single (M := fun _ : V => ℕ) i 1) j : ℕ) : ℤ)
        = Pi.single (M := fun _ : V => ℤ) i 1 j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    refine le_of_eq ?_
    unfold Sys.addReward Sys.after Sys.arrivals
    rw [hdrive]
    erw [hu]
    rfl
  refine hleft.trans (penalty_le pp (gridSys d V lam hlam) (intoReward d V i)
    (cubeReward d L V y) A0 x h' t (B := Cv * (K0 : ℝ) ^ ((2 : ℤ) - d)) hε hCv (by positivity)
    hmid (fun a b => ((hR V A0).1 a b).1) ((hR V A0).2 x) (hV L hL y hy V i).1
    (fun k hk => (hV L hL y hy V k).2 K0 hK4 fun hmem =>
      hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem⟩)) ?_ (hint.trans ?_))
  · have h1 := hL' L hL y hy V A0 (fun j hj => (Finset.mem_filter.1 hj).2) x hi
    have h2 : (t : ℝ) * (CL * loss d L) ≤ ε / 3 := by
      refine (le_of_eq ?_).trans hc0last
      rw [htc]
      field_simp
    -- the two sums differ only in the instances on the sites of `A0`
    refine le_trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h1) t.coe_nonneg) h2
    refine Finset.sum_congr (Finset.ext fun a => iff_of_true (@Finset.mem_univ _ (_) a)
      (@Finset.mem_univ _ (_) a)) fun j _ => ?_
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ rfl) rfl) rfl
    exact green_inst _ _ _ _ _ _ _
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity)]
    linarith

end ArwLower
