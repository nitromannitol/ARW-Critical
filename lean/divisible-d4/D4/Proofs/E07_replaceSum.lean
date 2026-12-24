/-
`γ_N(ψ)` against the sum over cubes: the comparison on each cube (E06), summed, with
the weight frozen at the cube corner.
-/
import D4.Pieces.Evolution
import Sandpile.Support.Kernel

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

private lemma E07_replaceSum_mem (M : ℕ) (q x : Z4) :
    x ∈ cube M q ↔ ∀ i, (M : ℤ) * q i ≤ x i ∧ x i < (M : ℤ) * q i + M := by
  simp [cube, Fintype.mem_piFinset]

private lemma E07_replaceSum_self (M : ℕ) (hM : 1 ≤ M) (x : Z4) :
    x ∈ cube M fun i => x i / (M : ℤ) := by
  rw [E07_replaceSum_mem]
  intro i
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have h1 := Int.emod_nonneg (x i) hM'.ne'
  have h2 := Int.emod_lt_of_pos (x i) hM'
  have h3 := Int.emod_def (x i) (M : ℤ)
  constructor <;> linarith

private lemma E07_replaceSum_div (M : ℕ) (hM : 1 ≤ M) (q x : Z4) (hx : x ∈ cube M q) :
    (fun i => x i / (M : ℤ)) = q := by
  funext i
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  obtain ⟨h1, h2⟩ := (E07_replaceSum_mem M q x).1 hx i
  have a : x i / (M : ℤ) < q i + 1 := (Int.ediv_lt_iff_lt_mul hM').2 (by linarith)
  have b : q i ≤ x i / (M : ℤ) := (Int.le_ediv_iff_mul_le hM').2 (by linarith)
  omega

/-- Finitely many cubes carry the test at a given time. -/
private lemma E07_replaceSum_finite (M : ℕ) (hM : 1 ≤ M) (N : ℝ) (hN : 1 ≤ N)
    (ψ : ℝ × E4 → ℝ) (hψs : HasCompactSupport ψ) :
    ∃ F : Finset Z4, ∀ (t : ℝ) (x : Z4), ψ (t, N⁻¹ • toE x) ≠ 0 →
      (fun i => x i / (M : ℤ)) ∈ F := by
  obtain ⟨R, hR⟩ := (hψs.isCompact.image (continuous_norm.comp continuous_snd)).bddAbove
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = ⌈N * R⌉ + 1 := ⟨_, rfl⟩
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-K) K, fun t x hx => ?_⟩
  have hnorm : ‖N⁻¹ • toE x‖ ≤ R :=
    hR ⟨(t, N⁻¹ • toE x), subset_tsupport ψ hx, rfl⟩
  have hN0 : 0 < N := by linarith
  rw [Fintype.mem_piFinset]
  intro i
  have hi : |(x i : ℝ)| ≤ N * R := by
    have h := (PiLp.norm_apply_le (N⁻¹ • toE x) i).trans hnorm
    have e : (N⁻¹ • toE x) i = N⁻¹ * (x i : ℝ) := rfl
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hN0),
      inv_mul_le_iff₀ hN0] at h
    exact h
  have hiK : |x i| ≤ K - 1 := by
    have : ((|x i| : ℤ) : ℝ) ≤ (⌈N * R⌉ : ℝ) := by
      rw [Int.cast_abs]
      exact hi.trans (Int.le_ceil _)
    have : |x i| ≤ ⌈N * R⌉ := by exact_mod_cast this
    omega
  obtain ⟨hl, hu⟩ := abs_le.1 hiK
  have hmem := (E07_replaceSum_mem M _ x).1 (E07_replaceSum_self M hM x) i
  have hM' : (1 : ℤ) ≤ M := by exact_mod_cast hM
  rw [Finset.mem_Icc]
  generalize x i / (M : ℤ) = m at hmem ⊢
  obtain ⟨h1, h2⟩ := hmem
  rcases le_or_gt 0 m with hm | hm
  · have : m ≤ (M : ℤ) * m := le_mul_of_one_le_left hm hM'
    omega
  · have : (M : ℤ) * (m + 1) ≤ 1 * (m + 1) :=
      mul_le_mul_of_nonpos_right hM' (by omega)
    have e : (M : ℤ) * (m + 1) = (M : ℤ) * m + M := by ring
    omega

theorem E07_replaceSum_holds (h1 : E01_duhamel) (h2 : E06_finiteCompare) : E07_replaceSum := by
  classical
  intro Ω n b L A C h ω N δ M J fN f Bz ψ hN hM hb hfN hf hBz hC hψ hψs H d'
  have hH : ∀ x, 0 ≤ H x ∧ H x ≤ C := by
    intro x
    refine ⟨?_, hC x⟩
    change 0 ≤ payoff n b (A + fN x) h ω x
    unfold payoff
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  obtain ⟨-, hrho, -, hprop⟩ := h1 H C hH
  have hle : ∀ j x, rho H j x ≤ H x := fun j x =>
    antitone_nat_of_succ_le (f := fun k => rho H k x) (fun k => (hrho k x).2) (Nat.zero_le j)
  have hBs : ∀ j x, 0 ≤ Bsum N δ (rho H) j x := by
    intro j x
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact tsum_nonneg fun y => mul_nonneg (Sandpile.heatKernel_nonneg _ _ _) (hrho _ y).1
    · exact le_rfl
  have hloc : ∀ (j : ℕ) (q : Z4),
      |∑ x ∈ cube M q, rho H j x - total (cube M q) (payoff n b
          (d' ((j : ℝ) / N ^ 2, N⁻¹ • toE fun i => (M : ℤ) * q i)) h ω)|
        ≤ ∑ x ∈ cube M q, (if Ev n b L h ω x then
            |eerr N δ M H j x|
              + |Bsum N δ (rho H) j x - Bz ((j : ℝ) / N ^ 2) (N⁻¹ • toE (corner M x))|
              + |fN x - f (N⁻¹ • toE (corner M x))| else 0) := by
    intro j q
    obtain ⟨z, hz⟩ : ∃ z : E4, z = N⁻¹ • toE fun i => (M : ℤ) * q i := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (j : ℝ) / N ^ 2 := ⟨_, rfl⟩
    rw [← hz, ← ht]
    have hcorner : ∀ x ∈ cube M q, N⁻¹ • toE (corner M x) = z := by
      intro x hx
      have e := E07_replaceSum_div M hM q x hx
      have : corner M x = fun i => (M : ℤ) * q i := by
        funext i
        unfold corner
        rw [congrFun e i]
      rw [this, hz]
    have hE := h2 Ω (cube M q) ((cube M q).filter fun x => Ev n b L h ω x) n b L h ω
      (fun x => A + fN x) (fun _ => d' (t, z)) (fun x => Bsum N δ (rho H) j x)
      (fun x => eerr N δ M H j x) (rho H j) (Finset.filter_subset _ _)
      (fun x hx => by simp [Finset.mem_filter, hx]) (fun x _ => (hrho j x).1)
      (by
        intro x hx hxE
        have hEv : ¬ Ev n b L h ω x := fun hEv => hxE (Finset.mem_filter.2 ⟨hx, hEv⟩)
        have h0 : H x = 0 := by
          change payoff n b (A + fN x) h ω x = 0
          unfold payoff
          split_ifs with hB
          · refine max_eq_right ?_
            have : ¬ mlat n - L ≤ h n x ω := fun h' => hEv ⟨hB, h'⟩
            have := hfN x
            linarith
          · rfl
        exact le_antisymm (h0 ▸ hle j x) (hrho j x).1)
      (fun x _ => hBs j x) (fun x _ => hfN x)
      (fun x _ => by
        change A + f z - Bz t z ≤ L
        have := hf z
        have := hBz t z
        linarith)
      (by
        intro x hx
        have hQ : cubeOf M x = cube M q := by
          unfold cubeOf
          rw [E07_replaceSum_div M hM q x hx]
        change H x ≤ Bsum N δ (rho H) j x + greenOn (cube M q) (rho H j) x + eerr N δ M H j x
        unfold eerr
        rw [hQ]
        have := (hprop j x).1
        linarith)
      (by
        intro x hx
        have hQ : cubeOf M x = cube M q := by
          unfold cubeOf
          rw [E07_replaceSum_div M hM q x hx]
        have e : Bsum N δ (rho H) j x + greenOn (cube M q) (rho H j) x + eerr N δ M H j x
            = Sval H j x := by
          unfold eerr
          rw [hQ]
          ring
        change rho H j x * (Bsum N δ (rho H) j x + greenOn (cube M q) (rho H j) x
          + eerr N δ M H j x - H x) = 0
        rw [e]
        exact (hprop j x).2.2)
    refine hE.trans ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun x hx => ?_
    split_ifs
    · rw [hcorner x hx, add_assoc]
      refine add_le_add le_rfl ?_
      have e : A + fN x - Bsum N δ (rho H) j x - d' (t, z)
          = (fN x - f z) - (Bsum N δ (rho H) j x - Bz t z) := by
        change A + fN x - Bsum N δ (rho H) j x - (A + f z - Bz t z) = _
        ring
      rw [e, add_comm |Bsum N δ (rho H) j x - Bz t z|]
      exact abs_sub _ _
    · exact le_rfl
  obtain ⟨F, hF⟩ := E07_replaceSum_finite M hM N hN ψ hψs
  have hdisj : (F : Set Z4).PairwiseDisjoint (cube M) := by
    intro q _ q' _ hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    exact (E07_replaceSum_div M hM q x hx).symm.trans (E07_replaceSum_div M hM q' x hx')
  have hout : ∀ (t : ℝ) (q : Z4), q ∉ F → ∀ x ∈ cube M q, ψ (t, N⁻¹ • toE x) = 0 := by
    intro t q hq x hx
    by_contra hne
    exact hq (E07_replaceSum_div M hM q x hx ▸ hF t x hne)
  have hcor : ∀ (t : ℝ) (q : Z4), q ∉ F → ψ (t, N⁻¹ • toE fun i => (M : ℤ) * q i) = 0 := by
    intro t q hq
    refine hout t q hq _ ((E07_replaceSum_mem M q _).2 fun i => ⟨le_rfl, ?_⟩)
    have : (0 : ℤ) < M := by exact_mod_cast hM
    exact lt_add_of_pos_right _ this
  have hnot : ∀ x : Z4, x ∉ F.biUnion (cube M) → (fun i => x i / (M : ℤ)) ∉ F := by
    intro x hx hq
    exact hx (Finset.mem_biUnion.2 ⟨_, hq, E07_replaceSum_self M hM x⟩)
  have hj : ∀ j : ℕ,
      |(∑' x : Z4, rho H j x * ψ ((j : ℝ) / N ^ 2, N⁻¹ • toE x))
          - ∑' q : Z4, total (cube M q) (payoff n b
              (d' ((j : ℝ) / N ^ 2, N⁻¹ • toE fun i => (M : ℤ) * q i)) h ω)
              * ψ ((j : ℝ) / N ^ 2, N⁻¹ • toE fun i => (M : ℤ) * q i)|
        ≤ ∑' x : Z4, (|ψ ((j : ℝ) / N ^ 2, N⁻¹ • toE (corner M x))| *
              (if Ev n b L h ω x then
                |eerr N δ M H j x|
                  + |Bsum N δ (rho H) j x - Bz ((j : ℝ) / N ^ 2) (N⁻¹ • toE (corner M x))|
                  + |fN x - f (N⁻¹ • toE (corner M x))| else 0)
            + rho H j x * |ψ ((j : ℝ) / N ^ 2, N⁻¹ • toE x)
                - ψ ((j : ℝ) / N ^ 2, N⁻¹ • toE (corner M x))|) := by
    intro j
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (j : ℝ) / N ^ 2 := ⟨_, rfl⟩
    rw [← ht]
    have e1 : (∑' x : Z4, rho H j x * ψ (t, N⁻¹ • toE x))
        = ∑ q ∈ F, ∑ x ∈ cube M q, rho H j x * ψ (t, N⁻¹ • toE x) := by
      rw [← Finset.sum_biUnion hdisj]
      refine tsum_eq_sum fun x hx => ?_
      rw [hout t _ (hnot x hx) x (E07_replaceSum_self M hM x), mul_zero]
    have e2 : (∑' q : Z4, total (cube M q) (payoff n b
          (d' (t, N⁻¹ • toE fun i => (M : ℤ) * q i)) h ω)
          * ψ (t, N⁻¹ • toE fun i => (M : ℤ) * q i))
        = ∑ q ∈ F, total (cube M q) (payoff n b
            (d' (t, N⁻¹ • toE fun i => (M : ℤ) * q i)) h ω)
            * ψ (t, N⁻¹ • toE fun i => (M : ℤ) * q i) :=
      tsum_eq_sum fun q hq => by rw [hcor t q hq, mul_zero]
    rw [e1, e2, ← Finset.sum_sub_distrib]
    rw [tsum_eq_sum (s := F.biUnion (cube M)) (fun x hx => by
      have a : ψ (t, N⁻¹ • toE (corner M x)) = 0 := hcor t _ (hnot x hx)
      rw [a, hout t _ (hnot x hx) x (E07_replaceSum_self M hM x), abs_zero, zero_mul,
        sub_zero, abs_zero, mul_zero, add_zero]), Finset.sum_biUnion hdisj]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    obtain ⟨z, hz⟩ : ∃ z : E4, z = N⁻¹ • toE fun i => (M : ℤ) * q i := ⟨_, rfl⟩
    have hcorner : ∀ x ∈ cube M q, N⁻¹ • toE (corner M x) = z := by
      intro x hx
      have e := E07_replaceSum_div M hM q x hx
      have : corner M x = fun i => (M : ℤ) * q i := by
        funext i
        unfold corner
        rw [congrFun e i]
      rw [this, hz]
    have hq := hloc j q
    rw [← ht, ← hz] at hq
    rw [← hz]
    obtain ⟨T, hT⟩ : ∃ T : ℝ, T = total (cube M q) (payoff n b (d' (t, z)) h ω) := ⟨_, rfl⟩
    rw [← hT] at hq ⊢
    have split : (∑ x ∈ cube M q, rho H j x * ψ (t, N⁻¹ • toE x)) - T * ψ (t, z)
        = ψ (t, z) * ((∑ x ∈ cube M q, rho H j x) - T)
          + ∑ x ∈ cube M q, rho H j x * (ψ (t, N⁻¹ • toE x) - ψ (t, z)) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul]
      ring
    rw [split]
    refine (abs_add_le _ _).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left hq (abs_nonneg _)).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hcorner x hx]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
      rw [abs_mul, abs_of_nonneg (hrho j x).1, hcorner x hx]
  simp only [gammaPair, repSum]
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (pow_nonneg (by linarith : (0 : ℝ) ≤ N) 4))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (pow_nonneg (by linarith : (0 : ℝ) ≤ N) 4))
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hj j)

end D4
