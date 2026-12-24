-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
import D4.Pieces.Evolution
import D4.Pieces.Heat

/-!
E08 (eq:sourceapprox, l.1290-1304).  The level `d` is bracketed between rational
levels `i/m` with piecewise linear weights; `C_Q` is 1-Lipschitz in the demand,
so the error is at most twice the mesh times the mass of `H^{L+1}`.  At a fixed
rational level the sum over times and cubes is a Riemann sum in time of the block
pairings, which converge by hypothesis.
-/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### Piecewise linear partition of unity -/

private theorem E08_hat_sum (a c : ℤ) (u : ℝ) (ha : (a : ℝ) ≤ u) (hc : u ≤ c) :
    ∑ i ∈ Finset.Icc a c, max 0 (1 - |u - (i : ℝ)|) = 1 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊u⌋ := ⟨_, rfl⟩
  have hmu : (m : ℝ) ≤ u := hm ▸ Int.floor_le u
  have hum : u < (m : ℝ) + 1 := hm ▸ Int.lt_floor_add_one u
  have ham : a ≤ m := hm ▸ Int.le_floor.2 ha
  have hmc : m ≤ c := by
    have : (m : ℝ) ≤ c := hmu.trans hc
    exact_mod_cast this
  have key : ∀ i : ℤ, i ∉ ({m, m + 1} : Finset ℤ) → max 0 (1 - |u - (i : ℝ)|) = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    apply max_eq_left
    have : i ≤ m - 1 ∨ m + 2 ≤ i := by omega
    rcases this with h | h
    · have : (i : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (m : ℝ) + 2 ≤ i := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]; linarith
  have out : ∀ i ∈ ({m, m + 1} : Finset ℤ), i ∉ Finset.Icc a c →
      max 0 (1 - |u - (i : ℝ)|) = 0 := by
    intro i hi hic
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_Icc] at hic
    have h1 : i = m + 1 := by omega
    have h2 : m = c := by omega
    have h3 : u = (m : ℝ) := le_antisymm (by rw [h2]; exact hc) hmu
    have h4 : u - (i : ℝ) = -1 := by rw [h1, h3]; push_cast; ring
    rw [h4]; norm_num
  calc ∑ i ∈ Finset.Icc a c, max 0 (1 - |u - (i : ℝ)|)
      = ∑ i ∈ Finset.Icc a c ∪ {m, m + 1}, max 0 (1 - |u - (i : ℝ)|) :=
        Finset.sum_subset Finset.subset_union_left
          (fun i hi hic => out i ((Finset.mem_union.1 hi).resolve_left hic) hic)
    _ = ∑ i ∈ ({m, m + 1} : Finset ℤ), max 0 (1 - |u - (i : ℝ)|) :=
        (Finset.sum_subset Finset.subset_union_right (fun i _ hi => key i hi)).symm
    _ = 1 := by
        rw [Finset.sum_pair (by omega)]
        have e1 : max 0 (1 - |u - (m : ℝ)|) = 1 - (u - m) := by
          rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
        have e2 : max 0 (1 - |u - ((m + 1 : ℤ) : ℝ)|) = u - m := by
          push_cast
          rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
          ring
        rw [e1, e2]; ring

/-! ### Cubes and boxes -/

private theorem E08_coord (x : Z4) (i : Fin 4) : |(x i : ℝ)| ≤ ‖toE x‖ := by
  simpa [toE, Real.norm_eq_abs] using PiLp.norm_apply_le (toE x) i

private theorem E08_mem_cube {M : ℕ} {q x : Z4} :
    x ∈ cube M q ↔ ∀ i, (M : ℤ) * q i ≤ x i ∧ x i < (M : ℤ) * q i + M := by
  simp [cube, Fintype.mem_piFinset]

private theorem E08_quot {M : ℕ} (hM : 1 ≤ M) {q x : Z4} (hx : x ∈ cube M q) :
    (fun i => x i / (M : ℤ)) = q := by
  funext i
  have h := E08_mem_cube.1 hx i
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have h1 : q i ≤ x i / (M : ℤ) :=
    (Int.le_ediv_iff_mul_le hM').2 (by linarith [h.1, mul_comm (q i) (M : ℤ)])
  have h2 : x i / (M : ℤ) < q i + 1 := (Int.ediv_lt_iff_lt_mul hM').2 (by nlinarith [h.2])
  omega

private theorem E08_mem_self {M : ℕ} (hM : 1 ≤ M) (x : Z4) :
    x ∈ cube M fun i => x i / (M : ℤ) := by
  rw [E08_mem_cube]
  intro i
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have h1 := Int.mul_ediv_add_emod (x i) M
  have h2 := Int.emod_nonneg (x i) hM'.ne'
  have h3 := Int.emod_lt_of_pos (x i) hM'
  constructor <;> linarith

private theorem E08_near {M : ℕ} {q x : Z4} (hx : x ∈ cube M q) :
    ‖toE x - toE (fun i => (M : ℤ) * q i)‖ ≤ 2 * M := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  have : ∀ i, ‖(toE x - toE fun i => (M : ℤ) * q i) i‖ ^ 2 ≤ (M : ℝ) ^ 2 := by
    intro i
    have h := E08_mem_cube.1 hx i
    have h1 : (M : ℝ) * (q i : ℝ) ≤ (x i : ℝ) := by exact_mod_cast h.1
    have h2 : (x i : ℝ) ≤ (M : ℝ) * (q i : ℝ) + M := by exact_mod_cast h.2.le
    have e : (toE x - toE fun i => (M : ℤ) * q i) i = (x i : ℝ) - (M : ℝ) * (q i : ℝ) := by
      simp [toE]
    rw [e, Real.norm_eq_abs, sq_abs]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  refine (Finset.sum_le_sum fun i _ => this i).trans ?_
  simp
  nlinarith

private def E08_box (B : ℕ) : Finset Z4 := Fintype.piFinset fun _ => Finset.Icc (-(B : ℤ)) B

private theorem E08_mem_box {B : ℕ} {q : Z4} (h : ∀ i, |(q i : ℝ)| ≤ B) : q ∈ E08_box B := by
  rw [E08_box, Fintype.mem_piFinset]
  intro i
  have : |q i| ≤ (B : ℤ) := by exact_mod_cast h i
  rw [Finset.mem_Icc]; exact abs_le.1 this

private theorem E08_box_of_point {M B : ℕ} (hM : 1 ≤ M) {q x : Z4} (hx : x ∈ cube M q)
    (hB : ‖toE x‖ ≤ B) : q ∈ E08_box B := by
  refine E08_mem_box fun i => ?_
  have hq : x i / (M : ℤ) = q i := congrFun (E08_quot hM hx) i
  have h1 : |q i| ≤ |x i| := by
    rw [← hq]; exact Int.abs_ediv_le_abs _ _
  have h2 : |(q i : ℝ)| ≤ |(x i : ℝ)| := by exact_mod_cast h1
  exact h2.trans ((E08_coord x i).trans hB)

private theorem E08_box_of_corner {M B : ℕ} (hM : 1 ≤ M) {q : Z4}
    (hB : ‖toE (fun i => (M : ℤ) * q i)‖ ≤ B) : q ∈ E08_box B := by
  refine E08_mem_box fun i => ?_
  refine le_trans ?_ ((E08_coord (fun i => (M : ℤ) * q i) i).trans hB)
  push_cast
  rw [abs_mul, Nat.abs_cast]
  exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hM)

private theorem E08_tsum_cubes {M B : ℕ} (hM : 1 ≤ M) (f : Z4 → ℝ)
    (hf : ∀ x, (B : ℝ) < ‖toE x‖ → f x = 0) :
    ∑' x, f x = ∑ q ∈ E08_box B, ∑ x ∈ cube M q, f x := by
  have hd : ((E08_box B : Finset Z4) : Set Z4).PairwiseDisjoint (cube M) := by
    intro q _ q' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact hne ((E08_quot hM hx).symm.trans (E08_quot hM hx'))
  rw [← Finset.sum_biUnion hd]
  refine tsum_eq_sum fun x hx => hf x ?_
  by_contra h
  rw [not_lt] at h
  exact hx (Finset.mem_biUnion.2
    ⟨_, E08_box_of_point hM (E08_mem_self hM x) h, E08_mem_self hM x⟩)

/-! ### Cutoffs, charges and payoffs -/

private noncomputable def E08_cut (ρ : ℝ) (z : E4) : ℝ := max 0 (min 1 (ρ + 1 - ‖z‖))

private theorem E08_cut_continuous (ρ : ℝ) : Continuous (E08_cut ρ) := by
  unfold E08_cut; fun_prop

private theorem E08_cut_nonneg (ρ : ℝ) (z : E4) : 0 ≤ E08_cut ρ z := le_max_left _ _

private theorem E08_cut_le_one (ρ : ℝ) (z : E4) : E08_cut ρ z ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem E08_cut_one {ρ : ℝ} {z : E4} (h : ‖z‖ ≤ ρ) : E08_cut ρ z = 1 := by
  unfold E08_cut
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem E08_cut_zero {ρ : ℝ} {z : E4} (h : ρ + 1 ≤ ‖z‖) : E08_cut ρ z = 0 := by
  unfold E08_cut
  exact max_eq_left (le_trans (min_le_right _ _) (by linarith))

private theorem E08_cut_support (ρ : ℝ) : HasCompactSupport (E08_cut ρ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (ρ + 1)) fun z hz => ?_
  rw [mem_closedBall_zero_iff, not_le] at hz
  exact E08_cut_zero hz.le

private theorem E08_charge_nonneg (Q : Finset Z4) (H : Z4 → ℝ) (x : Z4) : 0 ≤ charge Q H x := by
  unfold charge
  split_ifs with h
  · by_cases hx : x ∈ Q
    · exact (h.choose_spec.2 x hx).1
    · rw [h.choose_spec.1 x hx]
  · simp

variable {Ω : Type}

private theorem E08_payoff_nonneg (n b d : ℝ) (h : ℝ → Z4 → Ω → ℝ) (ω : Ω) (x : Z4) :
    0 ≤ payoff n b d h ω x := by
  unfold payoff
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

private theorem E08_payoff_mono (n b : ℝ) {d d' : ℝ} (hd : d ≤ d') (h : ℝ → Z4 → Ω → ℝ)
    (ω : Ω) (x : Z4) : payoff n b d h ω x ≤ payoff n b d' h ω x := by
  unfold payoff
  split_ifs
  · exact max_le_max (by linarith) le_rfl
  · exact le_rfl

private theorem E08_payoff_diff (n b L : ℝ) {v r : ℝ} (hv : v ≤ L) (hr : r ≤ L + 1 / 2)
    (h : ℝ → Z4 → Ω → ℝ) (ω : Ω) (x : Z4) :
    |payoff n b v h ω x - payoff n b r h ω x| ≤ 2 * |v - r| * payoff n b (L + 1) h ω x := by
  unfold payoff
  split_ifs with hB
  · set u := h n x ω - mlat n with hu
    by_cases hc : u + L + 1 / 2 ≤ 0
    · rw [max_eq_right (by linarith : u + v ≤ 0), max_eq_right (by linarith : u + r ≤ 0),
        sub_self, abs_zero]
      exact mul_nonneg (by positivity) (le_max_right _ _)
    · have h1 : 1 / 2 ≤ max (u + (L + 1)) 0 := le_trans (by linarith) (le_max_left _ _)
      have h2 : |max (u + v) 0 - max (u + r) 0| ≤ |v - r| := by
        have := abs_max_sub_max_le_abs (u + v) (u + r) 0
        rwa [add_sub_add_left_eq_sub] at this
      refine h2.trans ?_
      nlinarith [abs_nonneg (v - r)]
  · simp

/-- A step function of mesh `N⁻²` integrates to the Riemann sum. -/
private theorem E08_step (N : ℝ) (hN : 0 < N) (a : ℕ → ℝ) (m : ℕ) :
    IntegrableOn (fun s : ℝ => a ⌊s * N ^ 2⌋₊) (Set.Ico 0 ((m : ℝ) / N ^ 2)) ∧
      ∫ s in Set.Ico 0 ((m : ℝ) / N ^ 2), a ⌊s * N ^ 2⌋₊
        = (N ^ 2)⁻¹ * ∑ j ∈ Finset.range m, a j := by
  have hN2 : (0 : ℝ) < N ^ 2 := by positivity
  induction m with
  | zero => simp
  | succ m ih =>
    have h0 : (0 : ℝ) ≤ (m : ℝ) / N ^ 2 := by positivity
    have h1 : (m : ℝ) / N ^ 2 ≤ ((m + 1 : ℕ) : ℝ) / N ^ 2 := by
      gcongr; exact Nat.le_succ m
    have hc : Set.EqOn (fun s : ℝ => a ⌊s * N ^ 2⌋₊) (fun _ => a m)
        (Set.Ico ((m : ℝ) / N ^ 2) (((m + 1 : ℕ) : ℝ) / N ^ 2)) := by
      intro s hs
      have hs1 : (m : ℝ) ≤ s * N ^ 2 := (div_le_iff₀ hN2).1 hs.1
      have hs2 : s * N ^ 2 < ((m + 1 : ℕ) : ℝ) := (lt_div_iff₀ hN2).1 hs.2
      have : ⌊s * N ^ 2⌋₊ = m := by
        rw [Nat.floor_eq_iff (le_trans (by positivity) hs1)]
        exact ⟨hs1, by exact_mod_cast hs2⟩
      simp only [this]
    have hi : IntegrableOn (fun s : ℝ => a ⌊s * N ^ 2⌋₊)
        (Set.Ico ((m : ℝ) / N ^ 2) (((m + 1 : ℕ) : ℝ) / N ^ 2)) :=
      (integrableOn_const (by simp)).congr_fun hc.symm measurableSet_Ico
    rw [← Set.Ico_union_Ico_eq_Ico h0 h1]
    refine ⟨ih.1.union hi, ?_⟩
    rw [setIntegral_union (Set.Ico_disjoint_Ico_same) measurableSet_Ico ih.1 hi, ih.2,
      setIntegral_congr_fun measurableSet_Ico hc, setIntegral_const,
      Real.volume_real_Ico_of_le h1, Finset.sum_range_succ, smul_eq_mul]
    push_cast
    field_simp
    ring

/-! ### The theorem -/

theorem E08_sourceApprox_holds (h1 : C03_total) : E08_sourceApprox := by
  intro Ω Nk n hNk hN1 M hM b L T hT h ω J hJc _hJm _hJ0 μ hμ hblock homega d hd hdL ψ hψc hψs
  have := hμ
  have hNpos : ∀ k, 0 < Nk k := fun k => lt_of_lt_of_le one_pos (hN1 k)
  -- the level, extended to all times
  set d' : ℝ × E4 → ℝ := fun p => d (max 0 (min p.1 T), p.2) with hd'
  have hmem : ∀ p : ℝ × E4, (max 0 (min p.1 T), p.2) ∈ Set.Icc 0 T ×ˢ (Set.univ : Set E4) :=
    fun p => ⟨⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩, trivial⟩
  have hd'c : Continuous d' := hd.comp_continuous (by fun_prop) hmem
  have hd'L : ∀ p, d' p ≤ L := fun p => hdL _ (hmem p)
  have hd'eq : ∀ s ∈ Set.Icc 0 T, ∀ z : E4, d (s, z) = d' (s, z) := by
    intro s hs z
    simp only [hd', min_eq_left hs.2, max_eq_right hs.1]
  -- the support of the test
  obtain ⟨R0, hR0⟩ := hψs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R, hRdef⟩ : ∃ R, R = max R0 0 := ⟨_, rfl⟩
  have hR00 : 0 ≤ R := hRdef ▸ le_max_right _ _
  have hR : ∀ t z, R < ‖z‖ → ψ (t, z) = 0 := by
    intro t z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have := hR0 hm
    rw [mem_closedBall_zero_iff] at this
    exact absurd ((norm_snd_le (t, z)).trans (this.trans (hRdef ▸ le_max_left _ _)))
      (not_le.2 hz)
  -- notation
  set B : ℕ → ℕ := fun k => ⌈Nk k * (R + 4)⌉₊ with hBdef
  set zc : ℕ → Z4 → E4 := fun k q => (Nk k)⁻¹ • toE (fun i => (M : ℤ) * q i) with hzc
  set W : ℕ → ℝ → Z4 → ℝ := fun k r q => total (cube M q) (payoff (n k) b r (h k) ω) with hW
  have hW0 : ∀ k r q, 0 ≤ W k r q := fun k r q =>
    Finset.sum_nonneg fun x _ => E08_charge_nonneg _ _ _
  have hnorm : ∀ k (y : Z4), ‖(Nk k)⁻¹ • toE y‖ = ‖toE y‖ / Nk k := by
    intro k y
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hNpos k).le, div_eq_inv_mul]
  have hfar : ∀ k (y : Z4), (B k : ℝ) < ‖toE y‖ → R + 4 < ‖(Nk k)⁻¹ • toE y‖ := by
    intro k y hy
    rw [hnorm, lt_div_iff₀ (hNpos k), mul_comm]
    exact lt_of_le_of_lt (Nat.le_ceil _) hy
  have hnear : ∀ k q, ∀ x ∈ cube M q, ‖(Nk k)⁻¹ • toE x - zc k q‖ ≤ 2 * M / Nk k := by
    intro k q x hx
    rw [hzc]
    simp only
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg (hNpos k).le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (E08_near hx) (hNpos k).le
  have hsmall : ∀ k, 2 * (M : ℝ) ≤ Nk k → 2 * (M : ℝ) / Nk k ≤ 1 := fun k hk =>
    (div_le_one (hNpos k)).2 hk
  have hbp : ∀ k (H : Z4 → ℝ) (φ : E4 → ℝ), (∀ z, R + 4 < ‖z‖ → φ z = 0) →
      blockPairing (Nk k) M H φ = (Nk k ^ 2)⁻¹ *
        ∑ q ∈ E08_box (B k), ∑ x ∈ cube M q, charge (cube M q) H x * φ ((Nk k)⁻¹ • toE x) := by
    intro k H φ hφ
    unfold blockPairing
    rw [E08_tsum_cubes (B := B k) hM]
    · refine congrArg ((Nk k ^ 2)⁻¹ * ·)
        (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x hx => ?_)
      have : cubeOf M x = cube M q := by
        unfold cubeOf; rw [E08_quot hM hx]
      rw [this]
    · intro x hx
      rw [hφ _ (hfar k x hx), mul_zero]
  obtain ⟨q0, hq0a, hq0b⟩ := exists_rat_btwn (show L + 1 / 2 < L + 1 by linarith)
  set φ0 : E4 → ℝ := E08_cut (R + 1) with hφ0
  set φ1 : E4 → ℝ := E08_cut (R + 3) with hφ1
  have hφ1far : ∀ z : E4, R + 4 < ‖z‖ → φ1 z = 0 := fun z hz =>
    E08_cut_zero (by linarith)
  -- the mass of the charges at the top level
  obtain ⟨C1, hC10, hC1⟩ : ∃ C1, 0 ≤ C1 ∧
      ∀ k, blockPairing (Nk k) M (payoff (n k) b q0 (h k) ω) φ1 ≤ C1 := by
    obtain ⟨C, hC⟩ := (hblock q0 hq0b.le φ1 (E08_cut_continuous _)
      (E08_cut_support _)).bddAbove_range
    exact ⟨max C 0, le_max_right _ _, fun k => (hC ⟨k, rfl⟩).trans (le_max_left _ _)⟩
  have hmass : ∀ k, 2 * (M : ℝ) ≤ Nk k → ∀ r : ℝ, r ≤ q0 →
      (Nk k ^ 2)⁻¹ * ∑ q ∈ E08_box (B k), W k r q * φ0 (zc k q) ≤ C1 := by
    intro k hk r hr
    refine le_trans ?_ (hC1 k)
    rw [hbp k _ φ1 hφ1far]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => ?_) (by positivity)
    have hmono : W k r q ≤ W k q0 q :=
      (h1 (cube M q)).2.1 _ _ fun x _ => E08_payoff_mono _ _ hr _ _ _
    refine (mul_le_mul_of_nonneg_right hmono (E08_cut_nonneg _ _)).trans ?_
    have e : W k q0 q * φ0 (zc k q) = ∑ x ∈ cube M q,
        charge (cube M q) (payoff (n k) b q0 (h k) ω) x * φ0 (zc k q) :=
      Finset.sum_mul _ _ _
    rw [e]
    refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (E08_charge_nonneg _ _ _)
    by_cases hz : ‖zc k q‖ < R + 2
    · have : ‖(Nk k)⁻¹ • toE x‖ ≤ R + 3 := by
        have h2 := norm_le_norm_add_norm_sub' ((Nk k)⁻¹ • toE x) (zc k q)
        linarith [hnear k q x hx, hsmall k hk]
      rw [hφ1, E08_cut_one this]
      exact E08_cut_le_one _ _
    · rw [hφ0, E08_cut_zero (by linarith [not_lt.1 hz])]
      exact E08_cut_nonneg _ _
  -- a fixed rational level
  have key : ∀ r : ℚ, (r : ℝ) ≤ q0 → ∀ Φ : ℝ × E4 → ℝ, Continuous Φ → HasCompactSupport Φ →
      (∀ t z, R < ‖z‖ → Φ (t, z) = 0) →
      Tendsto (fun k => (Nk k ^ 4)⁻¹ * ∑ j ∈ Finset.range (⌊T * Nk k ^ 2⌋₊ + 1),
          ∑ q ∈ E08_box (B k), W k r q * Φ ((j : ℝ) / Nk k ^ 2, zc k q)) atTop
        (𝓝 (Real.exp (2 * (r : ℝ)) * J (b + r) *
          ∫ p in Set.Icc 0 T ×ˢ Set.univ, Φ p ∂timeSpace μ)) := by
    intro r hr Φ hΦ hΦs hΦR
    obtain ⟨g, hg⟩ : ∃ g, g = Real.exp (2 * (r : ℝ)) * J (b + r) := ⟨_, rfl⟩
    rw [← hg]
    obtain ⟨S, hS⟩ := hΦs.exists_bound_of_continuous hΦ
    have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS (0, 0))
    have huc := Metric.uniformContinuous_iff.1 (hΦs.uniformContinuous_of_continuous hΦ)
    set G : ℕ → ℝ → ℝ := fun k s =>
      (Nk k ^ 2)⁻¹ * ∑ q ∈ E08_box (B k), W k r q * Φ (s, zc k q) with hG
    have hcmp : ∀ k, 2 * (M : ℝ) ≤ Nk k → ∀ (u v : Z4 → ℝ) (ε : ℝ), 0 ≤ ε →
        (∀ q, ∀ x ∈ cube M q, ∀ c : ℝ, c = u q → |c - v x| ≤ ε * φ0 (zc k q)) →
        |(Nk k ^ 2)⁻¹ * ∑ q ∈ E08_box (B k), ∑ x ∈ cube M q,
            charge (cube M q) (payoff (n k) b r (h k) ω) x * u q -
          (Nk k ^ 2)⁻¹ * ∑ q ∈ E08_box (B k), ∑ x ∈ cube M q,
            charge (cube M q) (payoff (n k) b r (h k) ω) x * v x| ≤ ε * C1 := by
      intro k hk u v ε hε huv
      have hN2 : (0 : ℝ) ≤ (Nk k ^ 2)⁻¹ := by positivity
      rw [← mul_sub, abs_mul, abs_of_nonneg hN2, ← Finset.sum_sub_distrib]
      refine le_trans (mul_le_mul_of_nonneg_left (c := ∑ q ∈ E08_box (B k),
        ε * (W k r q * φ0 (zc k q))) ?_ hN2) ?_
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
        have e : ε * (W k r q * φ0 (zc k q)) = ∑ x ∈ cube M q,
            charge (cube M q) (payoff (n k) b r (h k) ω) x * (ε * φ0 (zc k q)) := by
          rw [← Finset.sum_mul]
          show ε * (W k r q * φ0 (zc k q)) = W k r q * (ε * φ0 (zc k q))
          ring
        rw [e, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (E08_charge_nonneg _ _ _)]
        exact mul_le_mul_of_nonneg_left (huv q x hx _ rfl) (E08_charge_nonneg _ _ _)
      · rw [← Finset.mul_sum, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hmass k hk r hr) hε
    have hGsum : ∀ k s, G k s = (Nk k ^ 2)⁻¹ * ∑ q ∈ E08_box (B k), ∑ x ∈ cube M q,
        charge (cube M q) (payoff (n k) b r (h k) ω) x * Φ (s, zc k q) := by
      intro k s
      exact congrArg ((Nk k ^ 2)⁻¹ * ·)
        (Finset.sum_congr rfl fun q _ => Finset.sum_mul _ _ _)
    have hbd : ∀ k, 2 * (M : ℝ) ≤ Nk k → ∀ s, |G k s| ≤ S * C1 := by
      intro k hk s
      have := hcmp k hk (fun q => Φ (s, zc k q)) (fun _ => 0) S hS0 (by
        intro q x _ c hc
        rw [hc, sub_zero]
        by_cases hz : ‖zc k q‖ ≤ R + 1
        · rw [hφ0, E08_cut_one hz, mul_one]
          exact hS _
        · rw [hΦR _ _ (by linarith [not_le.1 hz]), abs_zero]
          exact mul_nonneg hS0 (E08_cut_nonneg _ _))
      simpa [hGsum] using this
    have hlim : ∀ s : ℝ, 0 ≤ s → Tendsto (fun k => G k ((⌊s * Nk k ^ 2⌋₊ : ℝ) / Nk k ^ 2))
        atTop (𝓝 (g * ∫ z, Φ (s, z) ∂μ)) := by
      intro s hs
      have hbl : Tendsto (fun k => blockPairing (Nk k) M (payoff (n k) b r (h k) ω)
          (fun z => Φ (s, z))) atTop (𝓝 (g * ∫ z, Φ (s, z) ∂μ)) := by
        rw [hg]
        refine hblock r (hr.trans hq0b.le) _ (hΦ.comp (by fun_prop)) ?_
        refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) R) fun z hz => ?_
        rw [mem_closedBall_zero_iff, not_le] at hz
        exact hΦR _ _ hz
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨η, hη⟩ : ∃ η, η = ε / (3 * (C1 + 1)) := ⟨_, rfl⟩
      have hη0 : 0 < η := by rw [hη]; positivity
      have hηC : η * C1 < ε / 3 := by
        have : η * (C1 + 1) = ε / 3 := by
          rw [hη]; field_simp
        nlinarith
      obtain ⟨δ, hδ, huc'⟩ := huc η hη0
      have hM2 : Tendsto (fun k => 2 * (M : ℝ) / Nk k) atTop (𝓝 0) :=
        Tendsto.div_atTop tendsto_const_nhds hNk
      have hN2 : Tendsto (fun k => (Nk k ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hNk)
      filter_upwards [hNk.eventually_ge_atTop (2 * (M : ℝ)), hM2.eventually_lt_const hδ,
        hN2.eventually_lt_const hδ, Metric.tendsto_nhds.1 hbl (ε / 3) (by positivity)]
        with k hk hk1 hk2 hk3
      have hNk2 : (0 : ℝ) < Nk k ^ 2 := pow_pos (hNpos k) 2
      set t : ℝ := (⌊s * Nk k ^ 2⌋₊ : ℝ) / Nk k ^ 2 with ht
      have hts : |t - s| < δ := by
        have h2 : (⌊s * Nk k ^ 2⌋₊ : ℝ) ≤ s * Nk k ^ 2 := Nat.floor_le (by positivity)
        have h3 : s * Nk k ^ 2 < (⌊s * Nk k ^ 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h4 : t ≤ s := (div_le_iff₀ hNk2).2 h2
        have h5 : s - t < (Nk k ^ 2)⁻¹ := by
          have e : s - t = (s * Nk k ^ 2 - (⌊s * Nk k ^ 2⌋₊ : ℝ)) * (Nk k ^ 2)⁻¹ := by
            rw [ht, sub_mul, mul_inv_cancel_right₀ hNk2.ne', ← div_eq_mul_inv]
          rw [e]
          exact mul_lt_of_lt_one_left (inv_pos.2 hNk2) (by linarith)
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        exact h5.trans hk2
      have hA : |G k t - G k s| ≤ η * C1 := by
        have e : (∑ q ∈ E08_box (B k), ∑ x ∈ cube M q,
              charge (cube M q) (payoff (n k) b r (h k) ω) x
                * Φ (s, zc k (fun i => x i / (M : ℤ))))
            = ∑ q ∈ E08_box (B k), ∑ x ∈ cube M q,
              charge (cube M q) (payoff (n k) b r (h k) ω) x * Φ (s, zc k q) :=
          Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x hx => by
            rw [E08_quot hM hx]
        have h6 := hcmp k hk (fun q => Φ (t, zc k q))
          (fun x => Φ (s, zc k (fun i => x i / (M : ℤ)))) η hη0.le (by
            intro q x hx c hc
            rw [hc, E08_quot hM hx]
            by_cases hz : ‖zc k q‖ ≤ R + 1
            · rw [hφ0, E08_cut_one hz, mul_one, ← Real.dist_eq]
              refine (huc' ?_).le
              rw [Prod.dist_eq, dist_self]
              exact max_lt (by rwa [Real.dist_eq]) hδ
            · rw [hΦR _ _ (by linarith [not_le.1 hz]), hΦR _ _ (by linarith [not_le.1 hz]),
                sub_self, abs_zero]
              exact mul_nonneg hη0.le (E08_cut_nonneg _ _))
        rw [e] at h6
        rw [hGsum, hGsum]
        exact h6
      have hBc : |G k s - blockPairing (Nk k) M (payoff (n k) b r (h k) ω)
          (fun z => Φ (s, z))| ≤ η * C1 := by
        rw [hGsum, hbp k _ _ (fun z hz => hΦR s z (by linarith))]
        refine hcmp k hk (fun q => Φ (s, zc k q)) (fun x => Φ (s, (Nk k)⁻¹ • toE x)) η hη0.le ?_
        intro q x hx c hc
        rw [hc]
        have hdist := hnear k q x hx
        by_cases hz : ‖zc k q‖ ≤ R + 1
        · rw [hφ0, E08_cut_one hz, mul_one, ← Real.dist_eq]
          refine (huc' ?_).le
          rw [Prod.dist_eq, dist_self]
          refine max_lt hδ ?_
          rw [dist_eq_norm, norm_sub_rev]
          exact lt_of_le_of_lt hdist hk1
        · have h2 := norm_le_norm_add_norm_sub' (zc k q) ((Nk k)⁻¹ • toE x)
          rw [norm_sub_rev] at h2
          have h3 : R < ‖(Nk k)⁻¹ • toE x‖ := by
            linarith [hsmall k hk, not_le.1 hz]
          rw [hΦR _ _ (by linarith [not_le.1 hz]), hΦR _ _ h3, sub_self, abs_zero]
          exact mul_nonneg hη0.le (E08_cut_nonneg _ _)
      rw [Real.dist_eq] at hk3 ⊢
      have t1 := abs_sub_le (G k t) (G k s) (g * ∫ z, Φ (s, z) ∂μ)
      have t2 := abs_sub_le (G k s)
        (blockPairing (Nk k) M (payoff (n k) b r (h k) ω) (fun z => Φ (s, z)))
        (g * ∫ z, Φ (s, z) ∂μ)
      linarith
    -- the Riemann sum in time
    set m : ℕ → ℕ := fun k => ⌊T * Nk k ^ 2⌋₊ + 1 with hm
    set F : ℕ → ℝ → ℝ := fun k => (Set.Ico 0 ((m k : ℝ) / Nk k ^ 2)).indicator
      (fun s => G k ((⌊s * Nk k ^ 2⌋₊ : ℝ) / Nk k ^ 2)) with hF
    have hsum : ∀ k, (Nk k ^ 4)⁻¹ * ∑ j ∈ Finset.range (m k),
        ∑ q ∈ E08_box (B k), W k r q * Φ ((j : ℝ) / Nk k ^ 2, zc k q) = ∫ s, F k s := by
      intro k
      simp only [hF]
      rw [integral_indicator measurableSet_Ico,
        (E08_step (Nk k) (hNpos k) (fun j => G k ((j : ℝ) / Nk k ^ 2)) (m k)).2]
      simp only [hG]
      rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, ← pow_add]
    have hmT : ∀ k, T < (m k : ℝ) / Nk k ^ 2 ∧ (m k : ℝ) / Nk k ^ 2 ≤ T + (Nk k ^ 2)⁻¹ := by
      intro k
      have hNk2 : (0 : ℝ) < Nk k ^ 2 := pow_pos (hNpos k) 2
      have h2 : (⌊T * Nk k ^ 2⌋₊ : ℝ) ≤ T * Nk k ^ 2 := Nat.floor_le (by positivity)
      have h3 : T * Nk k ^ 2 < (⌊T * Nk k ^ 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hmk : (m k : ℝ) = (⌊T * Nk k ^ 2⌋₊ : ℝ) + 1 := by simp [hm]
      rw [hmk]
      constructor
      · rw [lt_div_iff₀ hNk2]; exact h3
      · rw [div_le_iff₀ hNk2, add_mul, inv_mul_cancel₀ hNk2.ne']; linarith
    have hDCT : Tendsto (fun k => ∫ s, F k s) atTop
        (𝓝 (∫ s, (Set.Icc 0 T).indicator (fun s => g * ∫ z, Φ (s, z) ∂μ) s)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        ((Set.Icc 0 (T + 1)).indicator fun _ => S * C1) ?_ ?_ ?_ ?_
      · refine Eventually.of_forall fun k => ?_
        refine (Measurable.indicator ?_ measurableSet_Ico).aestronglyMeasurable
        exact (measurable_from_nat (f := fun j : ℕ => G k ((j : ℝ) / Nk k ^ 2))).comp
          (Nat.measurable_floor.comp (measurable_id.mul_const _))
      · filter_upwards [hNk.eventually_ge_atTop (2 * (M : ℝ))] with k hk
        refine Eventually.of_forall fun s => ?_
        simp only [hF]
        by_cases hs : s ∈ Set.Ico 0 ((m k : ℝ) / Nk k ^ 2)
        · have hs' : s ∈ Set.Icc 0 (T + 1) := by
            refine ⟨hs.1, hs.2.le.trans ((hmT k).2.trans ?_)⟩
            have : (Nk k ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (hN1 k))
            linarith
          rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs', Real.norm_eq_abs]
          exact hbd k hk _
        · rw [Set.indicator_of_notMem hs, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => mul_nonneg hS0 hC10) _
      · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
      · refine Eventually.of_forall fun s => ?_
        by_cases hs : s ∈ Set.Icc 0 T
        · rw [Set.indicator_of_mem hs]
          refine (hlim s hs.1).congr fun k => ?_
          simp only [hF]
          rw [Set.indicator_of_mem]
          exact ⟨hs.1, lt_of_le_of_lt hs.2 (hmT k).1⟩
        · rw [Set.indicator_of_notMem hs]
          refine tendsto_const_nhds.congr' ?_
          have hN2 : Tendsto (fun k => T + (Nk k ^ 2)⁻¹) atTop (𝓝 (T + 0)) :=
            tendsto_const_nhds.add
              (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hNk))
          rw [add_zero] at hN2
          by_cases hs0 : 0 ≤ s
          · have hsT : T < s := lt_of_not_ge fun h' => hs ⟨hs0, h'⟩
            filter_upwards [hN2.eventually_lt_const hsT] with k hk
            simp only [hF]
            rw [Set.indicator_of_notMem]
            exact fun h' => absurd (h'.2.trans_le ((hmT k).2)) (not_lt.2 hk.le)
          · refine Eventually.of_forall fun k => ?_
            simp only [hF]
            rw [Set.indicator_of_notMem]
            exact fun h' => hs0 h'.1
    have hres : (timeSpace μ).restrict (Set.Icc 0 T ×ˢ Set.univ)
        = (volume.restrict (Set.Icc 0 T)).prod μ := by
      unfold timeSpace
      rw [← Measure.prod_restrict, Measure.restrict_univ,
        Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_left.2 Set.Icc_subset_Ici_self]
    have hlimit : ∫ s, (Set.Icc 0 T).indicator (fun s => g * ∫ z, Φ (s, z) ∂μ) s
        = g * ∫ p in Set.Icc 0 T ×ˢ Set.univ, Φ p ∂timeSpace μ := by
      rw [integral_indicator measurableSet_Icc, integral_const_mul, hres,
        integral_prod _ (hΦ.integrable_of_hasCompactSupport hΦs)]
    rw [hlimit] at hDCT
    exact hDCT.congr fun k => (hsum k).symm
  -- the sum of the statement as a finite sum
  have hrep : ∀ k, repSum (Nk k) M ⌊T * Nk k ^ 2⌋₊ d (n k) b (h k) ω ψ
      = (Nk k ^ 4)⁻¹ * ∑ j ∈ Finset.range (⌊T * Nk k ^ 2⌋₊ + 1), ∑ q ∈ E08_box (B k),
          W k (d' ((j : ℝ) / Nk k ^ 2, zc k q)) q * ψ ((j : ℝ) / Nk k ^ 2, zc k q) := by
    intro k
    unfold repSum
    refine congrArg ((Nk k ^ 4)⁻¹ * ·) (Finset.sum_congr rfl fun j hj => ?_)
    have hNk2 : (0 : ℝ) < Nk k ^ 2 := pow_pos (hNpos k) 2
    have htj : (j : ℝ) / Nk k ^ 2 ∈ Set.Icc 0 T := by
      refine ⟨by positivity, (div_le_iff₀ hNk2).2 ?_⟩
      have h2 : j ≤ ⌊T * Nk k ^ 2⌋₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      exact le_trans (by exact_mod_cast h2) (Nat.floor_le (by positivity))
    show ∑' q : Z4, total (cube M q)
          (payoff (n k) b (d ((j : ℝ) / Nk k ^ 2, zc k q)) (h k) ω)
          * ψ ((j : ℝ) / Nk k ^ 2, zc k q) = _
    rw [tsum_eq_sum (s := E08_box (B k))]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [hd'eq _ htj]
    · intro q hq
      have h2 : (B k : ℝ) < ‖toE (fun i => (M : ℤ) * q i)‖ :=
        lt_of_not_ge fun h' => hq (E08_box_of_corner hM h')
      have h3 := hfar k _ h2
      have h4 : R < ‖zc k q‖ := by simp only [hzc]; linarith
      rw [hR _ _ h4, mul_zero]
  have hgoal : ∫ q in Set.Icc 0 T ×ˢ Set.univ,
        ψ q * (Real.exp (2 * d q) * J (b + d q)) ∂timeSpace μ
      = ∫ q in Set.Icc 0 T ×ˢ Set.univ,
        ψ q * (Real.exp (2 * d' q) * J (b + d' q)) ∂timeSpace μ := by
    refine setIntegral_congr_fun (measurableSet_Icc.prod MeasurableSet.univ) fun p hp => ?_
    have : d p = d' p := hd'eq p.1 hp.1 p.2
    simp only [this]
  rw [hgoal]
  refine Tendsto.congr (fun k => (hrep k).symm) ?_
  -- bounds
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun v => Real.exp (2 * v) * J (b + v) := ⟨_, rfl⟩
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hgv : ∀ v, Real.exp (2 * v) * J (b + v) = g v := fun v => by rw [hg]
  simp only [hgv]
  obtain ⟨Sψ, hSψ⟩ := hψs.exists_bound_of_continuous hψc
  have hSψ0 : 0 ≤ Sψ := (norm_nonneg _).trans (hSψ (0, 0))
  obtain ⟨D0, hD0L, hD0⟩ : ∃ D0, D0 ≤ L ∧ ∀ p, ψ p ≠ 0 → D0 ≤ d' p := by
    obtain ⟨c, hc⟩ := hψs.isCompact.bddBelow_image hd'c.continuousOn
    exact ⟨min c L, min_le_right _ _, fun p hp =>
      (min_le_left _ _).trans (hc ⟨p, subset_tsupport _ hp, rfl⟩)⟩
  obtain ⟨C2, hC20, hC2⟩ : ∃ C2, 0 ≤ C2 ∧
      ∀ k, omegaPair (Nk k) (payoff (n k) b (L + 1) (h k) ω) φ1 ≤ C2 := by
    obtain ⟨C, hC⟩ := homega φ1 (E08_cut_continuous _) (E08_cut_support _)
    exact ⟨max C 0, le_max_right _ _, fun k =>
      (le_abs_self _).trans ((hC k).trans (le_max_left _ _))⟩
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ p in Set.Icc 0 T ×ˢ Set.univ, |ψ p| ∂timeSpace μ := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := hI ▸ integral_nonneg fun _ => abs_nonneg _
  have hres : (timeSpace μ).restrict (Set.Icc 0 T ×ˢ Set.univ)
      = (volume.restrict (Set.Icc 0 T)).prod μ := by
    unfold timeSpace
    rw [← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.2 Set.Icc_subset_Ici_self]
  have hint : ∀ f : ℝ × E4 → ℝ, Continuous f → HasCompactSupport f →
      Integrable f ((timeSpace μ).restrict (Set.Icc 0 T ×ˢ Set.univ)) := by
    intro f hf hfs
    rw [hres]
    exact hf.integrable_of_hasCompactSupport hfs
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- the mesh of the levels
  obtain ⟨η, hη⟩ : ∃ η, η = ε / (3 * (I + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηI : η * I < ε / 3 := by
    have : η * (I + 1) = ε / 3 := by rw [hη]; field_simp
    nlinarith
  obtain ⟨δ, hδ, hguc⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_Icc (a := D0 - 1) (b := L + 1)).uniformContinuousOn_of_continuous
      hgc.continuousOn) η hη0
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * Sψ * (T + 1) * C2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨m, hm2, hmδ, hmK⟩ : ∃ m : ℕ, 2 ≤ m ∧ (m : ℝ)⁻¹ ≤ δ ∧ K * (m : ℝ)⁻¹ < ε / 3 := by
    have h0 : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun m : ℕ => K * (m : ℝ)⁻¹) atTop (𝓝 (K * 0)) := h0.const_mul K
    rw [mul_zero] at h2
    obtain ⟨m, hm⟩ := ((eventually_ge_atTop 2).and ((h0.eventually_le_const hδ).and
      (h2.eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity)))).exists
    exact ⟨m, hm.1, hm.2.1, hm.2.2⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmhalf : (m : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos (by exact_mod_cast hm2)
  set ι : Finset ℤ := Finset.Icc ⌊D0 * m⌋ ⌈L * m⌉ with hι
  set θ : ℤ → ℝ → ℝ := fun i v => max 0 (1 - |v * m - i|) with hθ
  set lv : ℤ → ℚ := fun i => (i : ℚ) / m with hlv
  have hlvR : ∀ i, (lv i : ℝ) = (i : ℝ) / m := fun i => by simp [hlv]
  have hlvtop : ∀ i ∈ ι, (lv i : ℝ) ≤ L + 1 / 2 := by
    intro i hi
    rw [hlvR, div_le_iff₀ hm0]
    have h2 : (i : ℝ) ≤ (⌈L * m⌉ : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hi).2
    have h3 := Int.ceil_lt_add_one (L * m)
    have h4 : 1 ≤ 1 / 2 * (m : ℝ) := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith
    nlinarith
  have hθ0 : ∀ i v, 0 ≤ θ i v := fun i v => le_max_left _ _
  have hθ1 : ∀ p, ψ p ≠ 0 → ∑ i ∈ ι, θ i (d' p) = 1 := by
    intro p hp
    refine E08_hat_sum _ _ _ ?_ ?_
    · exact (Int.floor_le _).trans (mul_le_mul_of_nonneg_right (hD0 p hp) hm0.le)
    · exact (mul_le_mul_of_nonneg_right (hd'L p) hm0.le).trans (Int.le_ceil _)
  have hθnear : ∀ i v, θ i v ≠ 0 → |v - lv i| ≤ (m : ℝ)⁻¹ := by
    intro i v hne
    have h2 : |v * m - i| < 1 := by
      by_contra h'
      exact hne (max_eq_left (by linarith [not_lt.1 h']))
    have e : v - lv i = (v * m - i) * (m : ℝ)⁻¹ := by
      rw [hlvR]; field_simp
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hm0)]
    exact mul_le_of_le_one_left (inv_nonneg.2 hm0.le) h2.le
  set Φ : ℤ → ℝ × E4 → ℝ := fun i p => θ i (d' p) * ψ p with hΦ
  have hΦc : ∀ i, Continuous (Φ i) := fun i => by
    simp only [hΦ, hθ]; fun_prop
  have hΦs : ∀ i, HasCompactSupport (Φ i) := fun i => hψs.mul_left
  have hΦR : ∀ i t z, R < ‖z‖ → Φ i (t, z) = 0 := fun i t z hz => by
    simp only [hΦ, hR t z hz, mul_zero]
  set A : ℕ → ℤ → ℝ := fun k i => (Nk k ^ 4)⁻¹ *
    ∑ j ∈ Finset.range (⌊T * Nk k ^ 2⌋₊ + 1), ∑ q ∈ E08_box (B k),
      W k (lv i) q * Φ i ((j : ℝ) / Nk k ^ 2, zc k q) with hA
  have hAlim : Tendsto (fun k => ∑ i ∈ ι, A k i) atTop (𝓝 (∑ i ∈ ι,
      g (lv i) * ∫ p in Set.Icc 0 T ×ˢ Set.univ, Φ i p ∂timeSpace μ)) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    have := key (lv i) ((hlvtop i hi).trans hq0a.le) (Φ i) (hΦc i) (hΦs i) (hΦR i)
    rwa [hgv] at this
  -- the error in the limit
  have hlimerr : |(∑ i ∈ ι, g (lv i) * ∫ p in Set.Icc 0 T ×ˢ Set.univ, Φ i p ∂timeSpace μ)
      - ∫ p in Set.Icc 0 T ×ˢ Set.univ, ψ p * g (d' p) ∂timeSpace μ| ≤ η * I := by
    have hf1 : ∀ i ∈ ι, Integrable (fun p => g (lv i) * Φ i p)
        ((timeSpace μ).restrict (Set.Icc 0 T ×ˢ Set.univ)) := fun i _ =>
      (hint _ (hΦc i) (hΦs i)).const_mul _
    have hf2 : Integrable (fun p => ψ p * g (d' p))
        ((timeSpace μ).restrict (Set.Icc 0 T ×ˢ Set.univ)) :=
      hint _ (hψc.mul (hgc.comp hd'c)) hψs.mul_right
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ hf1, ← integral_sub (integrable_finsetSum _ hf1) hf2,
      hI, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hint _ hψc hψs).abs.const_mul η)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    by_cases hp : ψ p = 0
    · simp [hΦ, hp]
    have e : ∑ i ∈ ι, g (lv i) * Φ i p - ψ p * g (d' p)
        = ∑ i ∈ ι, θ i (d' p) * (g (lv i) - g (d' p)) * ψ p := by
      have e2 : ψ p * g (d' p) = ∑ i ∈ ι, θ i (d' p) * g (d' p) * ψ p := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, hθ1 p hp]; ring
      rw [e2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [hΦ]; ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have e3 : η * |ψ p| = ∑ i ∈ ι, θ i (d' p) * (η * |ψ p|) := by
      rw [← Finset.sum_mul, hθ1 p hp, one_mul]
    rw [e3]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hθ0 _ _), mul_assoc]
    by_cases hz : θ i (d' p) = 0
    · simp [hz]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (hθ0 _ _)
    have h2 := hθnear i (d' p) hz
    have h3 := hD0 p hp
    have h4 := hd'L p
    have h5 := abs_le.1 (h2.trans hmhalf)
    rw [← Real.dist_eq]
    refine hguc _ ⟨by linarith [h5.2], by linarith [hlvtop i hi]⟩ _
      ⟨by linarith, by linarith⟩ ?_
    rw [Real.dist_eq, abs_sub_comm]
    exact h2.trans hmδ
  filter_upwards [hNk.eventually_ge_atTop (2 * (M : ℝ)),
    Metric.tendsto_nhds.1 hAlim (ε / 3) (by positivity)] with k hk hk2
  -- the error from the levels
  have hlevel : |(Nk k ^ 4)⁻¹ * ∑ j ∈ Finset.range (⌊T * Nk k ^ 2⌋₊ + 1), ∑ q ∈ E08_box (B k),
        W k (d' ((j : ℝ) / Nk k ^ 2, zc k q)) q * ψ ((j : ℝ) / Nk k ^ 2, zc k q)
      - ∑ i ∈ ι, A k i| ≤ K * (m : ℝ)⁻¹ := by
    have hNk2 : (0 : ℝ) < Nk k ^ 2 := pow_pos (hNpos k) 2
    have hN4 : (0 : ℝ) ≤ (Nk k ^ 4)⁻¹ := by positivity
    obtain ⟨V, hV⟩ : ∃ V, V = ∑ q ∈ E08_box (B k), ∑ x ∈ cube M q,
        payoff (n k) b (L + 1) (h k) ω x * φ1 ((Nk k)⁻¹ • toE x) := ⟨_, rfl⟩
    have hV0 : 0 ≤ V := hV ▸ Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun x _ =>
      mul_nonneg (E08_payoff_nonneg _ _ _ _ _ _) (E08_cut_nonneg _ _)
    have hVC : V ≤ C2 * Nk k ^ 2 := by
      have h2 := hC2 k
      unfold omegaPair at h2
      rw [E08_tsum_cubes (B := B k) hM _ (fun x hx => by
        rw [hφ1far _ (hfar k x hx), mul_zero]), ← hV, inv_mul_le_iff₀ hNk2] at h2
      linarith
    have esum : ∑ i ∈ ι, A k i = (Nk k ^ 4)⁻¹ *
        ∑ j ∈ Finset.range (⌊T * Nk k ^ 2⌋₊ + 1), ∑ q ∈ E08_box (B k),
          ∑ i ∈ ι, W k (lv i) q * Φ i ((j : ℝ) / Nk k ^ 2, zc k q) := by
      simp only [hA]
      rw [← Finset.mul_sum, Finset.sum_comm]
      exact congrArg ((Nk k ^ 4)⁻¹ * ·) (Finset.sum_congr rfl fun j _ => Finset.sum_comm)
    rw [esum, ← mul_sub, abs_mul, abs_of_nonneg hN4, ← Finset.sum_sub_distrib]
    have hinner : ∀ j : ℕ, |∑ q ∈ E08_box (B k),
          W k (d' ((j : ℝ) / Nk k ^ 2, zc k q)) q * ψ ((j : ℝ) / Nk k ^ 2, zc k q)
        - ∑ q ∈ E08_box (B k), ∑ i ∈ ι, W k (lv i) q * Φ i ((j : ℝ) / Nk k ^ 2, zc k q)|
        ≤ 2 * (m : ℝ)⁻¹ * Sψ * V := by
      intro j
      rw [← Finset.sum_sub_distrib, hV, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      obtain ⟨p, hp⟩ : ∃ p : ℝ × E4, p = ((j : ℝ) / Nk k ^ 2, zc k q) := ⟨_, rfl⟩
      rw [← hp]
      have hrhs0 : 0 ≤ 2 * (m : ℝ)⁻¹ * Sψ * ∑ x ∈ cube M q,
          payoff (n k) b (L + 1) (h k) ω x * φ1 ((Nk k)⁻¹ • toE x) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
          mul_nonneg (E08_payoff_nonneg _ _ _ _ _ _) (E08_cut_nonneg _ _))
      by_cases hψ0 : ψ p = 0
      · simpa [hΦ, hψ0] using hrhs0
      have hzq : ‖zc k q‖ ≤ R := by
        refine le_of_not_gt fun h' => hψ0 ?_
        rw [hp]; exact hR _ _ h'
      have hφx : ∀ x ∈ cube M q, φ1 ((Nk k)⁻¹ • toE x) = 1 := by
        intro x hx
        refine E08_cut_one ?_
        have h2 := norm_le_norm_add_norm_sub' ((Nk k)⁻¹ • toE x) (zc k q)
        linarith [hnear k q x hx, hsmall k hk]
      have hsum1 : ∑ x ∈ cube M q, payoff (n k) b (L + 1) (h k) ω x * φ1 ((Nk k)⁻¹ • toE x)
          = ∑ x ∈ cube M q, payoff (n k) b (L + 1) (h k) ω x :=
        Finset.sum_congr rfl fun x hx => by rw [hφx x hx, mul_one]
      rw [hsum1]
      have hsp : 0 ≤ ∑ x ∈ cube M q, payoff (n k) b (L + 1) (h k) ω x :=
        Finset.sum_nonneg fun x _ => E08_payoff_nonneg _ _ _ _ _ _
      have e : W k (d' p) q * ψ p - ∑ i ∈ ι, W k (lv i) q * Φ i p
          = ∑ i ∈ ι, θ i (d' p) * (W k (d' p) q - W k (lv i) q) * ψ p := by
        have e2 : W k (d' p) q * ψ p = ∑ i ∈ ι, θ i (d' p) * W k (d' p) q * ψ p := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, hθ1 p hψ0, one_mul]
        rw [e2, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [hΦ]; ring
      rw [e]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have e3 : 2 * (m : ℝ)⁻¹ * Sψ * ∑ x ∈ cube M q, payoff (n k) b (L + 1) (h k) ω x
          = ∑ i ∈ ι, θ i (d' p) * (2 * (m : ℝ)⁻¹ * Sψ *
              ∑ x ∈ cube M q, payoff (n k) b (L + 1) (h k) ω x) := by
        rw [← Finset.sum_mul, hθ1 p hψ0, one_mul]
      rw [e3]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hθ0 _ _), mul_assoc]
      by_cases hz : θ i (d' p) = 0
      · simp [hz]
      refine mul_le_mul_of_nonneg_left ?_ (hθ0 _ _)
      have hW2 : |W k (d' p) q - W k (lv i) q|
          ≤ 2 * (m : ℝ)⁻¹ * ∑ x ∈ cube M q, payoff (n k) b (L + 1) (h k) ω x := by
        refine ((h1 (cube M q)).2.2.2 _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        refine (E08_payoff_diff (n k) b L (hd'L p) (hlvtop i hi) (h k) ω x).trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hθnear i (d' p) hz) two_pos.le)
          (E08_payoff_nonneg _ _ _ _ _ _)
      have hψb : |ψ p| ≤ Sψ := hSψ p
      calc |W k (d' p) q - W k (lv i) q| * |ψ p|
          ≤ (2 * (m : ℝ)⁻¹ * ∑ x ∈ cube M q, payoff (n k) b (L + 1) (h k) ω x) * Sψ :=
            mul_le_mul hW2 hψb (abs_nonneg _) (mul_nonneg (by positivity) hsp)
        _ = _ := by ring
    refine le_trans (mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hinner j)) hN4) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcount : ((⌊T * Nk k ^ 2⌋₊ + 1 : ℕ) : ℝ) ≤ (T + 1) * Nk k ^ 2 := by
      have h2 : (⌊T * Nk k ^ 2⌋₊ : ℝ) ≤ T * Nk k ^ 2 := Nat.floor_le (by positivity)
      have h3 : 1 ≤ Nk k ^ 2 := one_le_pow₀ (hN1 k)
      push_cast; nlinarith
    have hm' : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.2 hm0.le
    have h4 : ((⌊T * Nk k ^ 2⌋₊ + 1 : ℕ) : ℝ) * (2 * (m : ℝ)⁻¹ * Sψ * V)
        ≤ ((T + 1) * Nk k ^ 2) * (2 * (m : ℝ)⁻¹ * Sψ * (C2 * Nk k ^ 2)) :=
      mul_le_mul hcount (mul_le_mul_of_nonneg_left hVC (by positivity))
        (mul_nonneg (by positivity) hV0) (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_left h4 hN4) (le_of_eq ?_)
    have hNne : Nk k ≠ 0 := (hNpos k).ne'
    rw [hK]; field_simp
  rw [Real.dist_eq] at hk2 ⊢
  obtain ⟨X, hX⟩ : ∃ X, X = (Nk k ^ 4)⁻¹ * ∑ j ∈ Finset.range (⌊T * Nk k ^ 2⌋₊ + 1),
      ∑ q ∈ E08_box (B k),
        W k (d' ((j : ℝ) / Nk k ^ 2, zc k q)) q * ψ ((j : ℝ) / Nk k ^ 2, zc k q) := ⟨_, rfl⟩
  rw [← hX] at hlevel ⊢
  have t1 := abs_sub_le X (∑ i ∈ ι, A k i)
    (∫ p in Set.Icc 0 T ×ˢ Set.univ, ψ p * g (d' p) ∂timeSpace μ)
  have t2 := abs_sub_le (∑ i ∈ ι, A k i)
    (∑ i ∈ ι, g (lv i) * ∫ p in Set.Icc 0 T ×ˢ Set.univ, Φ i p ∂timeSpace μ)
    (∫ p in Set.Icc 0 T ×ˢ Set.univ, ψ p * g (d' p) ∂timeSpace μ)
  linarith

end D4
