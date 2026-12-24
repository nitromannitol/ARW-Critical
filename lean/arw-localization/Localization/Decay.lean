/-
`p:decay` (`localization.tex` l.602-634): the walk sum from a site at distance at least `N/8`
is stretched exponentially small in `N`.

`surv n i μ` is the mean mass of the state after `n` steps of the walk from `i`, the walk being
killed outside `V`. Over `2 d L^2 + 2` steps it loses a fixed proportion, unless it is already
small: a state below the Poisson law with mass `b` is `b` times a tilted state, so `Force` gives a
site `j` where the loss is at least of order `b / L^3`, and `Hit` gives the walk to `j`. One point
differs from the text: `Q_j 1 ≤ 1`, so the loss is bounded without the factor `1 / s`.
-/
import Localization.Pieces

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity Filter
open scoped NNReal ENNReal Classical Topology

namespace ArwLocalization

section Walk

variable (d : ℕ) (lam : ℝ) (V : Finset (Site d))

/-- The mean mass after `n` steps of the walk from `i` killed outside `V`. -/
private noncomputable def surv : ℕ → Site d → Fn d V → ℝ
  | 0, i, μ => if i ∈ V then μ (fun _ => 1) else 0
  | n + 1, i, μ =>
    if h : i ∈ V then
      (∑ e : Fin d × Bool, surv n (nbr i e) (mOp d lam V ⟨i, h⟩ μ)) / (2 * d)
    else 0

private lemma avg_le (hd : 1 ≤ d) {f : Fin d × Bool → ℝ} {c : ℝ} (h : ∀ e, f e ≤ c) :
    (∑ e, f e) / (2 * d) ≤ c := by
  have h2 : (0 : ℝ) < 2 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [div_le_iff₀ h2]
  refine (Finset.sum_le_sum fun e _ => h e).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul]
  push_cast
  ring

private lemma avg_mono {f g : Fin d × Bool → ℝ} (h : ∀ e, f e ≤ g e) :
    (∑ e, f e) / (2 * d) ≤ (∑ e, g e) / (2 * d) :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ => h e) (by positivity)

private lemma prod_le_one {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 :=
  (mul_le_of_le_one_left hy0 hx).trans hy

private lemma surv_out (n : ℕ) {i : Site d} (hi : i ∉ V) (μ : Fn d V) :
    surv d lam V n i μ = 0 := by
  cases n <;> simp [surv, hi]

private lemma mOp_le (hd : 1 ≤ d) (hlam : 0 < lam) {μ : Fn d V}
    (hμ : InCone (net d lam V) Finset.univ μ) (i : V) {g : Conf V → ℝ}
    (hg : NonnegOn Finset.univ g) : mOp d lam V i μ g ≤ μ g := by
  have hr : ReadsOn Finset.univ g := fun η ζ h => by
    rw [funext fun i => h i (Finset.mem_univ i)]
  have h1 := hμ.proj i (Finset.mem_univ i) g hr hg
  have h2 := (sleepProb_pos (gridAdmissible d hd lam hlam V) i).le
  exact sub_le_self _ (mul_nonneg h2 h1)

private lemma proj_one_le (hd : 1 ≤ d) (hlam : 0 < lam) (j : V) (ω : Conf V) :
    proj (net d lam V) Finset.univ ∅ j (fun _ => 1) ω ≤ 1 := by
  have hN : Admissible (net d lam V) := gridAdmissible d hd lam hlam V
  have h0 : ∀ ζ, 0 ≤ avoid (net d lam V) (Finset.univ.erase j) (insert j ∅) (fun _ => 1) ζ := by
    intro ζ
    refine stab_nonneg hN (fun _ _ => ?_) ζ
    split <;> norm_num
  have h1 : ∀ ζ, avoid (net d lam V) (Finset.univ.erase j) (insert j ∅) (fun _ => 1) ζ ≤ 1 := by
    intro ζ
    refine (stab_mono_mass hN (g := fun _ => 1) (fun _ _ _ => ?_) le_rfl).trans_eq
      (stab_const hN 1 ζ)
    split <;> norm_num
  unfold proj
  split
  · exact h1 ω
  split
  · have hs0 := sleepProb_pos hN j
    have hs1 := sleepProb_lt_one hN j
    refine le_trans (mul_nonpos_of_nonpos_of_nonneg ?_ ?_) zero_le_one
    · exact neg_nonpos.2 (div_nonneg (by linarith) hs0.le)
    · unfold sendOut
      exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hN.nonneg _ _) (h0 _))
        (mul_nonneg (sink_nonneg hN j) (h0 _))
  · exact zero_le_one

variable (hd : 1 ≤ d) (hlam : 0 < lam) (hCF : ConeFacts)
include hd hlam hCF

private lemma mOp_cone {μ : Fn d V} (hμ : InCone (net d lam V) Finset.univ μ) (i : V) :
    InCone (net d lam V) Finset.univ (mOp d lam V i μ) :=
  (hCF d lam hd hlam V μ hμ i).2

private lemma surv_nonneg (n : ℕ) (i : Site d) (μ : Fn d V)
    (hμ : InCone (net d lam V) Finset.univ μ) : 0 ≤ surv d lam V n i μ := by
  induction n generalizing i μ with
  | zero =>
    simp only [surv]
    split
    · exact hμ.nonneg _ fun _ _ => zero_le_one
    · exact le_rfl
  | succ n ih =>
    simp only [surv]
    split
    · exact div_nonneg (Finset.sum_nonneg fun e _ =>
        ih _ _ (mOp_cone d lam V hd hlam hCF hμ _)) (by positivity)
    · exact le_rfl

private lemma surv_le_mass (n : ℕ) (i : Site d) (μ : Fn d V)
    (hμ : InCone (net d lam V) Finset.univ μ) : surv d lam V n i μ ≤ μ (fun _ => 1) := by
  have h0 : ∀ ν : Fn d V, InCone (net d lam V) Finset.univ ν → 0 ≤ ν (fun _ => 1) :=
    fun ν hν => hν.nonneg _ fun _ _ => zero_le_one
  induction n generalizing i μ with
  | zero =>
    simp only [surv]
    split
    · exact le_rfl
    · exact h0 μ hμ
  | succ n ih =>
    simp only [surv]
    split
    · refine avg_le d hd fun e => ?_
      exact (ih _ _ (mOp_cone d lam V hd hlam hCF hμ _)).trans
        (mOp_le d lam V hd hlam hμ _ fun _ _ => zero_le_one)
    · exact h0 μ hμ

private lemma surv_succ_le (n : ℕ) (i : Site d) (μ : Fn d V)
    (hμ : InCone (net d lam V) Finset.univ μ) :
    surv d lam V (n + 1) i μ ≤ surv d lam V n i μ := by
  induction n generalizing i μ with
  | zero =>
    by_cases hi : i ∈ V
    · rw [show surv d lam V 0 i μ = μ (fun _ => 1) by rw [surv, ite_eq_left hi],
        surv, dite_eq_left hi]
      refine avg_le d hd fun e => ?_
      exact (surv_le_mass d lam V hd hlam hCF _ _ _
        (mOp_cone d lam V hd hlam hCF hμ _)).trans
        (mOp_le d lam V hd hlam hμ _ fun _ _ => zero_le_one)
    · simp [surv_out d lam V _ hi]
  | succ n ih =>
    by_cases hi : i ∈ V
    · rw [surv, dite_eq_left hi]
      conv_rhs => rw [surv, dite_eq_left hi]
      exact avg_mono d fun e => ih _ _ (mOp_cone d lam V hd hlam hCF hμ _)
    · simp [surv_out d lam V _ hi]

private lemma surv_anti {m n : ℕ} (h : m ≤ n) (i : Site d) (μ : Fn d V)
    (hμ : InCone (net d lam V) Finset.univ μ) : surv d lam V n i μ ≤ surv d lam V m i μ := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (surv_succ_le d lam V hd hlam hCF n i μ hμ).trans ih

/-- The walk from `y` reaches `j` within `m` steps with probability `hitP`, and then the mean
mass is at most `b - δ`. -/
private lemma surv_hit {ν : Fn d V} {j : Site d} {δ : ℝ} (hδ : 0 ≤ δ)
    (hδb : δ ≤ ν (fun _ => 1))
    (hstep : ∀ ρ : Fn d V, InCone (net d lam V) Finset.univ ρ →
      (∀ g, NonnegOn Finset.univ g → ρ g ≤ ν g) →
        surv d lam V 1 j ρ ≤ ν (fun _ => 1) - δ)
    (m : ℕ) (y : Site d) (ρ : Fn d V) (hρ : InCone (net d lam V) Finset.univ ρ)
    (hρν : ∀ g, NonnegOn Finset.univ g → ρ g ≤ ν g) :
    surv d lam V (m + 1) y ρ ≤ ν (fun _ => 1) - δ * hitP d j m y := by
  have hmass : ∀ ρ : Fn d V, (∀ g, NonnegOn Finset.univ g → ρ g ≤ ν g) →
      ρ (fun _ => 1) ≤ ν (fun _ => 1) := fun ρ h => h _ fun _ _ => zero_le_one
  have hnext : ∀ (ρ : Fn d V), InCone (net d lam V) Finset.univ ρ →
      (∀ g, NonnegOn Finset.univ g → ρ g ≤ ν g) → ∀ (i : V) (g : Conf V → ℝ),
        NonnegOn Finset.univ g → mOp d lam V i ρ g ≤ ν g :=
    fun ρ hρ h i g hg => (mOp_le d lam V hd hlam hρ i hg).trans (h g hg)
  induction m generalizing y ρ with
  | zero =>
    by_cases hy : y = j
    · subst hy
      simpa [hitP] using hstep ρ hρ hρν
    · simpa [hitP, hy] using
        (surv_le_mass d lam V hd hlam hCF _ y ρ hρ).trans (hmass ρ hρν)
  | succ m ih =>
    by_cases hy : y = j
    · subst hy
      have hanti : surv d lam V (m + 1 + 1) y ρ ≤ surv d lam V 1 y ρ :=
        surv_anti d lam V hd hlam hCF (by omega) y ρ hρ
      simpa [hitP] using hanti.trans (hstep ρ hρ hρν)
    · by_cases hyV : y ∈ V
      · have h2 : (0 : ℝ) < 2 * d := by
          have : (1 : ℝ) ≤ d := by exact_mod_cast hd
          linarith
        rw [surv, dite_eq_left hyV, hitP, ite_eq_right hy]
        refine (avg_mono d (g := fun e => ν (fun _ => 1) - δ * hitP d j m (nbr y e))
          fun e => ?_).trans (le_of_eq ?_)
        · exact ih _ _ (mOp_cone d lam V hd hlam hCF hρ _) (hnext ρ hρ hρν _)
        · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
          have : (d : ℝ) ≠ 0 := by
            have : (1 : ℝ) ≤ d := by exact_mod_cast hd
            positivity
          push_cast
          field_simp
      · rw [surv_out d lam V _ hyV]
        have h1 : ∀ (n : ℕ) (x : Site d), hitP d j n x ≤ 1 := by
          intro n
          induction n with
          | zero =>
            intro x
            rw [hitP]
            split <;> norm_num
          | succ n ih =>
            intro x
            rw [hitP]
            split
            · exact le_rfl
            · exact avg_le d hd fun e => ih _
        nlinarith [h1 (m + 1) y]

/-- A state below `μ0`. -/
private def Below (ν μ0 : Fn d V) : Prop := ∀ g, NonnegOn Finset.univ g → ν g ≤ μ0 g

omit hCF in
private lemma below_mOp {μ0 ν : Fn d V} (hν : InCone (net d lam V) Finset.univ ν)
    (h : Below d V ν μ0) (i : V) : Below d V (mOp d lam V i ν) μ0 :=
  fun g hg => (mOp_le d lam V hd hlam hν i hg).trans (h g hg)

/-- Blocks of length `T` can be iterated. -/
private lemma surv_iterate {μ0 : Fn d V} (hμ0 : InCone (net d lam V) Finset.univ μ0)
    (hmass : μ0 (fun _ => 1) = 1) {T : ℕ} {η a : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ha : 0 ≤ a)
    (hblock : ∀ (y : Site d) (ν : Fn d V), InCone (net d lam V) Finset.univ ν →
      Below d V ν μ0 → surv d lam V T y ν ≤ (1 - η) * ν (fun _ => 1) + η * a)
    (k : ℕ) (y : Site d) :
    surv d lam V (k * T) y μ0 ≤ a + (1 - η) ^ k := by
  have h1 : ∀ (n : ℕ) (y : Site d) (ν : Fn d V), InCone (net d lam V) Finset.univ ν →
      Below d V ν μ0 → surv d lam V (n + T) y ν ≤ (1 - η) * surv d lam V n y ν + η * a := by
    intro n
    induction n with
    | zero =>
      intro y ν hν hb
      rw [Nat.zero_add]
      by_cases hy : y ∈ V
      · simpa [surv, hy] using hblock y ν hν hb
      · rw [surv_out d lam V _ hy, surv_out d lam V _ hy, mul_zero, zero_add]
        exact mul_nonneg hη0 ha
    | succ n ih =>
      intro y ν hν hb
      by_cases hy : y ∈ V
      · rw [Nat.add_right_comm, surv, dite_eq_left hy]
        conv_rhs => rw [surv, dite_eq_left hy]
        refine (avg_mono d (g := fun e => (1 - η) * surv d lam V n (nbr y e)
          (mOp d lam V ⟨y, hy⟩ ν) + η * a) fun e => ?_).trans (le_of_eq ?_)
        · exact ih _ _ (mOp_cone d lam V hd hlam hCF hν _) (below_mOp d lam V hd hlam hν hb _)
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
          have : (d : ℝ) ≠ 0 := by
            have : (1 : ℝ) ≤ d := by exact_mod_cast hd
            positivity
          push_cast
          field_simp
      · rw [surv_out d lam V _ hy, surv_out d lam V _ hy, mul_zero, zero_add]
        exact mul_nonneg hη0 ha
  induction k with
  | zero =>
    rw [Nat.zero_mul, pow_zero]
    refine (surv_le_mass d lam V hd hlam hCF _ _ _ hμ0).trans ?_
    linarith
  | succ k ih =>
    rw [Nat.succ_mul]
    refine (h1 _ y μ0 hμ0 fun _ _ => le_rfl).trans ?_
    have h2 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hη1)
    rw [pow_succ']
    linarith

/-- One block: the walk from `y` runs `2 d L^2 + 2` steps. -/
private lemma surv_block {μ0 : Fn d V} {L : ℕ} {a c K : ℝ} (hL : 1 ≤ L)
    (ha0 : 0 < a) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hK : 0 ≤ K)
    (hhit : ∀ x j : Site d, j ∈ ballAt d x L →
      c * (L : ℝ) ^ (-K) ≤ hitP d j (2 * d * L ^ 2 + 1) x)
    (hforce : ∀ y : Site d, ballAt d y L ⊆ V → ∀ ξ, Tilted d lam V a μ0 ξ →
      ∃ j : V, (j : Site d) ∈ ballAt d y L ∧ ((L : ℝ) ^ 3)⁻¹ ≤ qMass d lam V j ξ)
    (y : Site d) (ν : Fn d V) (hν : InCone (net d lam V) Finset.univ ν) (hb : Below d V ν μ0) :
    surv d lam V (2 * d * L ^ 2 + 2) y ν
      ≤ (1 - sP lam * c * (L : ℝ) ^ (-K) * ((L : ℝ) ^ 3)⁻¹) * ν (fun _ => 1)
        + sP lam * c * (L : ℝ) ^ (-K) * ((L : ℝ) ^ 3)⁻¹ * a := by
  have hs0 : 0 < sP lam := by unfold sP; positivity
  have hs1 : sP lam ≤ 1 := by
    unfold sP
    rw [div_le_one (by linarith)]
    linarith
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hK1 : (L : ℝ) ^ (-K) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hK0 : 0 ≤ (L : ℝ) ^ (-K) := Real.rpow_nonneg (by linarith) _
  have h30 : 0 ≤ ((L : ℝ) ^ 3)⁻¹ := by positivity
  have h31 : ((L : ℝ) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  set p := c * (L : ℝ) ^ (-K) with hp
  have hp0 : 0 ≤ p := mul_nonneg hc hK0
  have hp1 : p ≤ 1 := prod_le_one hc1 hK0 hK1
  set t := ((L : ℝ) ^ 3)⁻¹ with ht
  set η := sP lam * c * (L : ℝ) ^ (-K) * t with hη
  have hηp : η = sP lam * p * t := by rw [hη, hp]; ring
  have hη0 : 0 ≤ η := by rw [hηp]; exact mul_nonneg (mul_nonneg hs0.le hp0) h30
  have hη1 : η ≤ 1 := by
    rw [hηp]
    exact prod_le_one (prod_le_one hs1 hp0 hp1) h30 h31
  set b := ν (fun _ => 1) with hbdef
  have hb0 : 0 ≤ b := hν.nonneg _ fun _ _ => zero_le_one
  have hle : surv d lam V (2 * d * L ^ 2 + 2) y ν ≤ b :=
    surv_le_mass d lam V hd hlam hCF _ _ _ hν
  rcases lt_or_ge b a with hba | hab
  · have := mul_le_mul_of_nonneg_left hba.le hη0
    linarith
  suffices h : surv d lam V (2 * d * L ^ 2 + 2) y ν ≤ (1 - η) * b by
    have := mul_nonneg hη0 ha0.le
    linarith
  have hbpos : 0 < b := ha0.trans_le hab
  -- the loss `δ` at a site `j` of the ball
  have key : ∀ (j : Site d) (δ : ℝ), j ∈ ballAt d y L → b * t * sP lam ≤ δ → δ ≤ b →
      (∀ ρ : Fn d V, InCone (net d lam V) Finset.univ ρ → Below d V ρ ν →
        surv d lam V 1 j ρ ≤ b - δ) →
      surv d lam V (2 * d * L ^ 2 + 2) y ν ≤ (1 - η) * b := by
    intro j δ hj hδ hδb hstep
    have hδ0 : 0 ≤ δ := le_trans (mul_nonneg (mul_nonneg hb0 h30) hs0.le) hδ
    have h := surv_hit d lam V hd hlam hCF hδ0 hδb hstep (2 * d * L ^ 2 + 1) y ν hν
      fun _ _ => le_rfl
    have h2 : b * t * sP lam * p ≤ δ * hitP d j (2 * d * L ^ 2 + 1) y :=
      mul_le_mul hδ (hhit y j hj) hp0 hδ0
    have h3 : (1 - η) * b = b - b * t * sP lam * p := by rw [hηp]; ring
    rw [h3]
    exact h.trans (by linarith)
  by_cases hball : ballAt d y L ⊆ V
  · set ξ : Fn d V := fun g => b⁻¹ * ν g with hξ
    have hbi : 0 ≤ b⁻¹ := inv_nonneg.2 hb0
    have hTl : Tilted d lam V a μ0 ξ := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · exact (b⁻¹ • hν.lin.mk' ν).isLinear
      · exact fun g hg => mul_nonneg hbi (hν.nonneg g hg)
      · exact fun i hi g hr hg => mul_nonneg hbi (hν.proj i hi g hr hg)
      · exact inv_mul_cancel₀ hbpos.ne'
      · intro g hg
        exact mul_le_mul ((inv_le_inv₀ hbpos ha0).2 hab) (hb g hg) (hν.nonneg g hg)
          (inv_nonneg.2 ha0.le)
    obtain ⟨j, hj, hq⟩ := hforce y hball ξ hTl
    have hq' : b * t ≤ qMass d lam V j ν := by
      have h := mul_le_mul_of_nonneg_left hq hb0
      have e : b * qMass d lam V j ξ = qMass d lam V j ν := by
        change b * (b⁻¹ * qMass d lam V j ν) = _
        rw [mul_inv_cancel_left₀ hbpos.ne']
      rwa [e] at h
    have hQ := (hCF d lam hd hlam V ν hν j).1 (fun _ => 1) (fun _ _ _ => rfl)
      fun _ _ => zero_le_one
    have hq0 : 0 ≤ qMass d lam V j ν := hQ.1
    have hqb : qMass d lam V j ν ≤ b := hQ.2
    refine key j (sP lam * qMass d lam V j ν) hj ?_ ?_ fun ρ hρ hρν => ?_
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hq' hs0.le
    · exact (mul_le_of_le_one_left hq0 hs1).trans hqb
    · have hjV : (j : Site d) ∈ V := j.2
      rw [surv, dite_eq_left hjV]
      refine avg_le d hd fun e => ?_
      refine (surv_le_mass d lam V hd hlam hCF _ _ _
        (mOp_cone d lam V hd hlam hCF hρ _)).trans ?_
      set g : Conf V → ℝ := fun η => 1 - sP lam * proj (net d lam V) Finset.univ ∅ j
        (fun _ => 1) η with hg
      have hgn : NonnegOn Finset.univ g := by
        intro ω _
        have := proj_one_le d lam V hd hlam j ω
        have := mul_le_of_le_one_right hs0.le this
        simp only [hg]
        linarith
      have hsplit : ∀ μ : Fn d V, InCone (net d lam V) Finset.univ μ →
          μ g = μ (fun _ => 1) - sP lam * qMass d lam V j μ := by
        intro μ hμ
        have := (hμ.lin.mk' μ).map_sub (fun _ => 1)
          (sP lam • proj (net d lam V) Finset.univ ∅ j (fun _ => 1))
        rw [map_smul] at this
        exact this
      have h1 := hρν g hgn
      rw [hsplit ρ hρ, hsplit ν hν] at h1
      exact h1
  · obtain ⟨j, hj, hjV⟩ := Finset.not_subset.1 hball
    refine key j b hj ?_ le_rfl fun ρ _ _ => ?_
    · rw [mul_assoc]
      exact mul_le_of_le_one_right hb0 (prod_le_one h31 hs0.le hs1)
    · rw [surv_out d lam V _ hjV, sub_self]

end Walk

section Barrier

variable (d N : ℕ) (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) (hCF : ConeFacts)

/-- `d ((N + 1)^2 - y₀^2)`: it falls by one in the mean at each step. -/
private noncomputable def barr (y : Site d) : ℝ :=
  d * (((N : ℝ) + 1) ^ 2 - (y ⟨0, hd⟩ : ℝ) ^ 2)

private lemma mem_box_abs {y : Site d} (hy : y ∈ box d N) (k : Fin d) : |y k| ≤ (N : ℤ) := by
  have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hy k)
  exact abs_le.2 this

private lemma abs_step (b : Bool) : |(if b then (1 : ℤ) else -1)| = 1 := by
  cases b <;> simp

private lemma abs_nbr (y : Site d) (e : Fin d × Bool) (k : Fin d) :
    |nbr y e k| ≤ |y k| + 1 := by
  unfold nbr
  by_cases h : k = e.1
  · subst h
    rw [Function.update_self]
    exact (abs_add_le _ _).trans_eq (by rw [abs_step])
  · rw [Function.update_of_ne h]
    omega

private lemma abs_nbr_sub (y x : Site d) (e : Fin d × Bool) (k : Fin d) :
    |y k - x k| - 1 ≤ |nbr y e k - x k| := by
  unfold nbr
  by_cases h : k = e.1
  · subst h
    rw [Function.update_self]
    have h1 := abs_sub_abs_le_abs_sub (y e.1 - x e.1)
      ((y e.1 + if e.2 then 1 else -1) - x e.1)
    have h2 : y e.1 - x e.1 - ((y e.1 + if e.2 then 1 else -1) - x e.1)
        = -(if e.2 then (1 : ℤ) else -1) := by ring
    rw [h2, abs_neg, abs_step] at h1
    omega
  · rw [Function.update_of_ne h]
    omega

private lemma barr_le (y : Site d) : barr d N hd y ≤ d * ((N : ℝ) + 1) ^ 2 := by
  unfold barr
  have := sq_nonneg (y ⟨0, hd⟩ : ℝ)
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)

private lemma barr_nonneg {y : Site d} (h : |y ⟨0, hd⟩| ≤ (N : ℤ) + 1) : 0 ≤ barr d N hd y := by
  unfold barr
  have h1 : |(y ⟨0, hd⟩ : ℝ)| ≤ (N : ℝ) + 1 := by exact_mod_cast h
  have h2 := sq_le_sq' (neg_le_of_abs_le h1) (le_of_abs_le h1)
  exact mul_nonneg (Nat.cast_nonneg d) (by linarith)

private lemma barr_mean (y : Site d) :
    (∑ e : Fin d × Bool, barr d N hd (nbr y e)) / (2 * d) = barr d N hd y - 1 := by
  have hdR : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  have h1 : ∀ k : Fin d, barr d N hd (nbr y (k, true)) + barr d N hd (nbr y (k, false))
      = 2 * barr d N hd y - if k = ⟨0, hd⟩ then 2 * (d : ℝ) else 0 := by
    intro k
    unfold barr nbr
    by_cases h : k = ⟨0, hd⟩
    · subst h
      simp only [Function.update_self, ite_true, Bool.false_eq_true, ite_false]
      push_cast
      ring
    · simp only [Function.update_of_ne (Ne.symm h), ite_eq_right h]
      ring
  have h2 : ∑ e : Fin d × Bool, barr d N hd (nbr y e)
      = (d : ℝ) * (2 * barr d N hd y) - 2 * d := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, h1]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]
  rw [h2]
  field_simp

include hd hlam hCF

private lemma walkH_barr (x : box d N) (n : ℕ) (y : Site d) (μ : Fn d (box d N))
    (hμ : InCone (net d lam (box d N)) Finset.univ μ) :
    walkH d lam (box d N) x n y μ
      ≤ (if y ∈ box d N then barr d N hd y else 0) * μ (fun _ => 1) := by
  have h0 : ∀ ν : Fn d (box d N), InCone (net d lam (box d N)) Finset.univ ν →
      0 ≤ ν (fun _ => 1) := fun ν hν => hν.nonneg _ fun _ _ => zero_le_one
  have hbox : ∀ y ∈ box d N, 0 ≤ barr d N hd y := fun y hy =>
    barr_nonneg d N hd ((mem_box_abs d N hy _).trans (by omega))
  have hif : ∀ y, 0 ≤ (if y ∈ box d N then barr d N hd y else 0) := by
    intro y
    split
    · exact hbox y ‹_›
    · exact le_rfl
  induction n generalizing y μ with
  | zero => exact mul_nonneg (hif y) (h0 μ hμ)
  | succ n ih =>
    by_cases hy : y ∈ box d N
    swap
    · rw [walkH, dite_eq_right hy]
      exact mul_nonneg (hif y) (h0 μ hμ)
    have hc := mOp_cone d lam (box d N) hd hlam hCF hμ ⟨y, hy⟩
    set ν := mOp d lam (box d N) ⟨y, hy⟩ μ with hν
    have hm : ν (fun _ => 1) ≤ μ (fun _ => 1) :=
      mOp_le d lam (box d N) hd hlam hμ _ fun _ _ => zero_le_one
    have hsum : (∑ e : Fin d × Bool, walkH d lam (box d N) x n (nbr y e) ν) / (2 * d)
        ≤ (barr d N hd y - 1) * ν (fun _ => 1) := by
      refine (avg_mono d (g := fun e => barr d N hd (nbr y e) * ν (fun _ => 1))
        fun e => ?_).trans (le_of_eq ?_)
      · refine (ih _ _ hc).trans (mul_le_mul_of_nonneg_right ?_ (h0 ν hc))
        split
        · exact le_rfl
        · refine barr_nonneg d N hd ((abs_nbr d y e _).trans ?_)
          have := mem_box_abs d N hy ⟨0, hd⟩
          omega
      · rw [← Finset.sum_mul, mul_div_right_comm, barr_mean]
    have h1 : (if y = (x : Site d) then ν (fun _ => 1) else 0) ≤ ν (fun _ => 1) := by
      split
      · exact le_rfl
      · exact h0 ν hc
    rw [walkH, dite_eq_left hy, ite_eq_left hy]
    refine (add_le_add h1 hsum).trans ?_
    refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hm (hbox y hy))

/-- Before time `m` the walk cannot reach a site at distance `m`. -/
private lemma walkH_surv (x : box d N) (m : ℕ) (y : Site d) (μ : Fn d (box d N))
    (hμ : InCone (net d lam (box d N)) Finset.univ μ)
    (hm : ∃ k, (m : ℤ) ≤ |y k - (x : Site d) k|) (n : ℕ) :
    walkH d lam (box d N) x n y μ
      ≤ d * ((N : ℝ) + 1) ^ 2 * surv d lam (box d N) m y μ := by
  have hD : (0 : ℝ) ≤ d * ((N : ℝ) + 1) ^ 2 := by positivity
  induction m generalizing y μ n with
  | zero =>
    refine (walkH_barr d N lam hd hlam hCF x n y μ hμ).trans ?_
    rw [surv]
    split
    · exact mul_le_mul_of_nonneg_right (barr_le d N hd y) (hμ.nonneg _ fun _ _ => zero_le_one)
    · simp
  | succ m ih =>
    have h0 := mul_nonneg hD (surv_nonneg d lam (box d N) hd hlam hCF (m + 1) y μ hμ)
    cases n with
    | zero => exact h0
    | succ n =>
      by_cases hy : y ∈ box d N
      swap
      · rw [walkH, dite_eq_right hy]
        exact h0
      obtain ⟨k, hk⟩ := hm
      have hyx : y ≠ (x : Site d) := by
        rintro rfl
        simp only [sub_self, abs_zero] at hk
        omega
      rw [walkH, dite_eq_left hy, ite_eq_right hyx, zero_add, surv, dite_eq_left hy,
        ← mul_div_assoc, Finset.mul_sum]
      refine avg_mono d fun e => ih _ _ (mOp_cone d lam _ hd hlam hCF hμ _) ⟨k, ?_⟩ n
      have := abs_nbr_sub d y x e k
      omega

end Barrier

/-- The conditions on `N` hold for large `N`. -/
private lemma large_N {γ C0 : ℝ} (hγ : 0 < γ) (r1 : ℕ) (M : ℕ) :
    ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N → M ≤ N ∧ r1 ≤ ⌊(N : ℝ) ^ γ⌋₊ ∧ 1 ≤ (N : ℝ) ^ γ ∧
      C0 * Real.log (2 * N) ≤ ⌊(N : ℝ) ^ γ⌋₊ := by
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  have hlog := (((isLittleO_log_rpow_atTop hγ).bound
    (c := 1 / (4 * (|C0| + 1))) (by positivity)).natCast_atTop)
  have h := (eventually_ge_atTop M).and ((eventually_ge_atTop 1).and
    ((hpow.eventually_ge_atTop (max (max 2 (r1 + 1)) (4 * |C0| * Real.log 2))).and hlog))
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 h
  refine ⟨N1, fun N hN => ?_⟩
  obtain ⟨hM, h1, hP, hl⟩ := hN1 N hN
  set P := (N : ℝ) ^ γ with hPdef
  have hP2 : (2 : ℝ) ≤ P := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP
  have hPr : (r1 : ℝ) + 1 ≤ P := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP
  have hPl : 4 * |C0| * Real.log 2 ≤ P := le_trans (le_max_right _ _) hP
  have hfl : P < ⌊P⌋₊ + 1 := Nat.lt_floor_add_one P
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast h1
  refine ⟨hM, Nat.le_floor (by linarith), by linarith, ?_⟩
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hNR
  rw [Real.norm_of_nonneg hlN, Real.norm_of_nonneg (by positivity)] at hl
  have h2 : Real.log (2 * N) = Real.log 2 + Real.log N :=
    Real.log_mul two_ne_zero (by positivity)
  have h3 : |C0| * Real.log N ≤ P / 4 := by
    refine (mul_le_mul_of_nonneg_left hl (abs_nonneg C0)).trans ?_
    have h4 : |C0| / (|C0| + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have e : |C0| * (1 / (4 * (|C0| + 1)) * P) = |C0| / (|C0| + 1) * (P / 4) := by
      field_simp
    rw [e]
    exact mul_le_of_le_one_left (by positivity) h4
  have h5 : C0 * Real.log (2 * N) ≤ |C0| * Real.log (2 * N) := by
    refine mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg ?_)
    linarith
  rw [h2] at h5 ⊢
  rw [mul_add |C0|] at h5
  have h6 : |C0| * Real.log 2 ≤ P / 4 := by linarith
  linarith

/-- A power is beaten by a stretched exponential. -/
private lemma pow_mul_exp_le {t b : ℝ} (ht : 0 ≤ t) (hb : 0 < b) (m : ℕ) :
    t ^ m * Real.exp (-(b * t)) ≤ m.factorial / b ^ m := by
  have h := Real.pow_div_factorial_le_exp (b * t) (mul_nonneg hb.le ht) m
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

/-- `a*` and `(1 - η)^k` are stretched exponentially small in `N`, with `γ (d+2) (K+5) = 1/2`. -/
private lemma decay_estimate {d N r L T : ℕ} (hd : 1 ≤ d) {K c s c0 γ : ℝ} (hK : 0 ≤ K)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hs0 : 0 < s) (hs1 : s ≤ 1) (hc : 0 < c0)
    (hγ : γ = 1 / (2 * (d + 2) * (K + 5))) (hNd : 1024 * d ^ 2 ≤ N) (hN : 1 ≤ N)
    (hP1 : 1 ≤ (N : ℝ) ^ γ) (hr : r = ⌊(N : ℝ) ^ γ⌋₊) (hL : L = r ^ (d + 2))
    (hT : T = 2 * d * L ^ 2 + 2) :
    Real.exp (-c0 * Real.sqrt r)
        + (1 - s * c * (L : ℝ) ^ (-K) * ((L : ℝ) ^ 3)⁻¹) ^ (N / 8 / T)
      ≤ 2 * Real.exp (-(min (c0 / 2) (s * c / (64 * d))) * (N : ℝ) ^ (γ / 2)) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hγ1 : γ ≤ 1 := by
    rw [hγ, div_le_one (by positivity)]
    nlinarith
  have hr0 : 1 ≤ r := by
    rw [hr]
    exact Nat.le_floor (by simpa using hP1)
  have hrP : (r : ℝ) ≤ (N : ℝ) ^ γ := by
    rw [hr]
    exact Nat.floor_le (by positivity)
  have hPr : (N : ℝ) ^ γ < r + 1 := by
    rw [hr]
    exact Nat.lt_floor_add_one _
  have hL1 : 1 ≤ L := by
    rw [hL]
    exact Nat.one_le_pow _ _ hr0
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hLr : (L : ℝ) = (r : ℝ) ^ (d + 2) := by rw [hL, Nat.cast_pow]
  have hTR : (T : ℝ) = 2 * d * (L : ℝ) ^ 2 + 2 := by
    rw [hT, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hT0 : 0 < T := by omega
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = min (c0 / 2) (s * c / (64 * d)) := ⟨_, rfl⟩
  rw [← hc2]
  have hc20 : 0 < c2 := hc2 ▸ lt_min (by positivity) (by positivity)
  obtain ⟨η, hη⟩ : ∃ η, η = s * c * (L : ℝ) ^ (-K) * ((L : ℝ) ^ 3)⁻¹ := ⟨_, rfl⟩
  rw [← hη]
  have hη1 : η ≤ 1 := by
    rw [hη]
    exact prod_le_one (prod_le_one (prod_le_one hs1 hc0.le hc1)
      (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_le_one_of_one_le_of_nonpos hLR (by linarith))) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hLR))
  obtain ⟨k, hk⟩ : ∃ k, k = N / 8 / T := ⟨_, rfl⟩
  rw [← hk]
  have hNN : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = N := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  -- `L^(K + 5)` is at most `√N`
  have hLN : (L : ℝ) ^ (K + 5) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have e : (L : ℝ) ^ (K + 5) = (r : ℝ) ^ (((d : ℝ) + 2) * (K + 5)) := by
      rw [Real.rpow_mul (Nat.cast_nonneg _), hLr, ← Real.rpow_natCast (r : ℝ) (d + 2),
        Nat.cast_add, Nat.cast_ofNat]
    rw [e]
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hrP (by positivity)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    rw [hγ]
    field_simp
  have hL2 : (L : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    refine le_trans ?_ hLN
    rw [← Real.rpow_natCast (L : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hLR (by rw [Nat.cast_ofNat]; linarith)
  have hTL : (T : ℝ) ≤ 4 * d * (L : ℝ) ^ 2 := by
    have h2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hLR
    rw [hTR]
    nlinarith [mul_le_mul hdR h2 zero_le_one (Nat.cast_nonneg d)]
  have hk1 : 1 ≤ k := by
    rw [hk, Nat.one_le_div_iff hT0, Nat.le_div_iff_mul_le (by norm_num)]
    have hsq : (32 * d : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      refine Real.le_sqrt_of_sq_le ?_
      have h2 : ((1024 * d ^ 2 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 hNd
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h2
      linarith
    have h3 : (T : ℝ) * 8 ≤ N := by
      have h4 := mul_le_mul_of_nonneg_left hL2 (show (0 : ℝ) ≤ 32 * d by positivity)
      have h5 := mul_le_mul_of_nonneg_right hsq
        (Real.rpow_nonneg (Nat.cast_nonneg N) (1 / 2))
      linarith
    exact (Nat.cast_le (α := ℝ)).1 (by rw [Nat.cast_mul, Nat.cast_ofNat]; exact h3)
  have hNk : (N : ℝ) ≤ 16 * T * k := by
    have h2 : N / 8 < T * (k + 1) := hk ▸ Nat.lt_mul_div_succ _ hT0
    have h3 : N < 8 * (T * (k + 1)) := by omega
    have h4 : T * (k + 1) ≤ T * (2 * k) := Nat.mul_le_mul_left _ (by omega)
    have h5 : N ≤ 16 * T * k := by
      have : 8 * (T * (2 * k)) = 16 * T * k := by ring
      omega
    have h6 := (Nat.cast_le (α := ℝ)).2 h5
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at h6
  have hβ1 : γ / 2 ≤ 1 / 2 := by linarith
  have hηk : c2 * (N : ℝ) ^ (γ / 2) ≤ η * k := by
    have hLK : 0 < (L : ℝ) ^ (K + 5) := Real.rpow_pos_of_pos (by linarith) _
    have e : η = s * c * (L : ℝ) ^ 2 / (L : ℝ) ^ (K + 5) := by
      rw [hη, Real.rpow_add (by linarith), Real.rpow_neg (Nat.cast_nonneg _),
        show (L : ℝ) ^ (5 : ℝ) = (L : ℝ) ^ 5 by exact_mod_cast Real.rpow_natCast (L : ℝ) 5]
      have : (L : ℝ) ≠ 0 := by positivity
      have : (L : ℝ) ^ K ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
      field_simp
    have h2 : (N : ℝ) ≤ 64 * d * (L : ℝ) ^ 2 * k := by
      refine hNk.trans ?_
      have := mul_le_mul_of_nonneg_right hTL (Nat.cast_nonneg (α := ℝ) k)
      linarith
    have h3 : (N : ℝ) ^ (1 / 2 : ℝ) * (L : ℝ) ^ (K + 5) ≤ 64 * d * (L : ℝ) ^ 2 * k := by
      have := mul_le_mul_of_nonneg_left hLN (Real.rpow_nonneg (Nat.cast_nonneg N) (1 / 2))
      linarith
    have h4 : (N : ℝ) ^ (γ / 2) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hNR hβ1
    calc c2 * (N : ℝ) ^ (γ / 2) ≤ s * c / (64 * d) * (N : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul (hc2 ▸ min_le_right _ _) h4 (by positivity) (by positivity)
      _ ≤ η * k := by
          rw [e, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hLK]
          have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hs0.le hc0.le)
          linarith
  have h2 : (1 - η) ^ k ≤ Real.exp (-c2 * (N : ℝ) ^ (γ / 2)) := by
    refine (pow_le_pow_left₀ (sub_nonneg.2 hη1) (Real.one_sub_le_exp_neg η) k).trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (-c0 * Real.sqrt r) ≤ Real.exp (-c2 * (N : ℝ) ^ (γ / 2)) := by
    refine Real.exp_le_exp.2 ?_
    have h4 : (N : ℝ) ^ (γ / 2) / 2 ≤ Real.sqrt r := by
      refine Real.le_sqrt_of_sq_le ?_
      have e : ((N : ℝ) ^ (γ / 2)) ^ 2 = (N : ℝ) ^ γ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_ofNat,
          div_mul_cancel₀ γ two_ne_zero]
      have h6 : (1 : ℝ) ≤ r := by exact_mod_cast hr0
      rw [div_pow, e]
      linarith
    have h5 : c2 * (N : ℝ) ^ (γ / 2) ≤ c0 / 2 * (N : ℝ) ^ (γ / 2) :=
      mul_le_mul_of_nonneg_right (hc2 ▸ min_le_left _ _) (by positivity)
    have h6 := mul_le_mul_of_nonneg_left h4 hc.le
    linarith
  linarith

/-- The factor `d (N+1)^2` of the walk is absorbed by half of the exponent. -/
private lemma absorb {d N : ℕ} (hN : 1 ≤ N) {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    d * ((N : ℝ) + 1) ^ 2 * (2 * Real.exp (-c * (N : ℝ) ^ β))
      ≤ 8 * d * (⌈2 / β⌉₊.factorial / (c / 2) ^ ⌈2 / β⌉₊)
        * Real.exp (-(c / 2) * (N : ℝ) ^ β) := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈2 / β⌉₊ := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨t, ht⟩ : ∃ t, t = (N : ℝ) ^ β := ⟨_, rfl⟩
  rw [← ht]
  have ht1 : 1 ≤ t := ht ▸ Real.one_le_rpow hNR hβ.le
  have hN2 : (N : ℝ) ^ 2 ≤ t ^ m := by
    have h4 : (N : ℝ) ^ 2 = t ^ (2 / β) := by
      rw [ht, ← Real.rpow_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hβ.ne']
      exact (Real.rpow_natCast _ 2).symm
    rw [h4, ← Real.rpow_natCast t m]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (hm ▸ Nat.le_ceil _)
  have e : Real.exp (-c * t) = Real.exp (-(c / 2 * t)) * Real.exp (-(c / 2) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h5 := pow_mul_exp_le (zero_le_one.trans ht1) (half_pos hc) m
  have h6 : ((N : ℝ) + 1) ^ 2 ≤ 4 * t ^ m := by nlinarith
  have h7 : ((N : ℝ) + 1) ^ 2 * Real.exp (-(c / 2 * t)) ≤ 4 * (m.factorial / (c / 2) ^ m) := by
    refine (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h5 (by norm_num)
  have h8 := mul_le_mul_of_nonneg_left h7
    (show (0 : ℝ) ≤ 2 * d * Real.exp (-(c / 2) * t) by positivity)
  rw [e]
  linarith

/-- The bound of `p:decay` for one `lam` and `p`, from the statement of `Force` for them. -/
private lemma decay_bound {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) (hCF : ConeFacts)
    (hPois : PoissonCone) {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (hH : ∀ (L : ℕ), 1 ≤ L → ∀ x j : Site d, j ∈ ballAt d x L →
      c * (L : ℝ) ^ (-K) ≤ hitP d j (2 * d * L ^ 2 + 1) x)
    (hc1 : c ≤ 1) {p : ℝ≥0} {C0 c0 γ : ℝ} (hc0 : 0 < c0) {r1 : ℕ}
    (hγ : γ = 1 / (2 * (d + 2) * (K + 5)))
    (hF : ∀ (N r : ℕ), 1 ≤ N → r1 ≤ r → C0 * Real.log (2 * N) ≤ r →
      ∀ z : Site d, ballAt d z (r ^ (d + 2)) ⊆ box d N →
        ∀ q : box d N → ℝ≥0, (∀ v, q v ≤ p) → ∀ a : ℝ, Real.exp (-c0 * Real.sqrt r) ≤ a →
          ∀ ξ, Tilted d lam (box d N) a (muP d lam (box d N) q) ξ →
            ∃ j : box d N, (j : Site d) ∈ ballAt d z (r ^ (d + 2)) ∧
              (((r ^ (d + 2) : ℕ) : ℝ) ^ 3)⁻¹ ≤ qMass d lam (box d N) j ξ) :
    ∃ C c' : ℝ, 0 < c' ∧ ∀ (N : ℕ), 1 ≤ N → ∀ q : box d N → ℝ≥0, (∀ v, q v ≤ p) →
      ∀ i x : box d N, (∃ k, (N : ℤ) ≤ 8 * |(i : Site d) k - (x : Site d) k|) →
        hJumps d lam (box d N) i x (muP d lam (box d N) q)
          ≤ C * Real.exp (-c' * (N : ℝ) ^ (γ / 2)) := by
  have hd1 : 1 ≤ d := by omega
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hβ0 : 0 < γ / 2 := half_pos hγ0
  have hs0 : 0 < sP lam := by unfold sP; positivity
  have hs1 : sP lam ≤ 1 := by
    unfold sP
    rw [div_le_one (by linarith)]
    linarith
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = min (c0 / 2) (sP lam * c / (64 * d)) := ⟨_, rfl⟩
  have hc20 : 0 < c2 := hc2 ▸ lt_min (by positivity) (by positivity)
  obtain ⟨N1, hN1⟩ := large_N (C0 := C0) hγ0 r1 (1024 * d ^ 2)
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = 8 * d * (⌈2 / (γ / 2)⌉₊.factorial
      / (c2 / 2) ^ ⌈2 / (γ / 2)⌉₊) := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = d * ((N1 : ℝ) + 1) ^ 2
      * Real.exp (c2 / 2 * (N1 : ℝ) ^ (γ / 2)) := ⟨_, rfl⟩
  refine ⟨max C1 C2, c2 / 2, half_pos hc20, fun N hN q hq i x hix => ?_⟩
  obtain ⟨μ0, hμ0⟩ : ∃ μ0, μ0 = muP d lam (box d N) q := ⟨_, rfl⟩
  rw [← hμ0]
  have hP := hPois d lam hd1 hlam (box d N) q
  rw [← hμ0] at hP
  obtain ⟨hcone, hmass⟩ := hP
  obtain ⟨k0, hk0⟩ := hix
  have hfar : ∃ k, ((N / 8 : ℕ) : ℤ) ≤ |(i : Site d) k - (x : Site d) k| := ⟨k0, by omega⟩
  unfold hJumps
  refine ciSup_le fun n => ?_
  have hD : (0 : ℝ) ≤ d * ((N : ℝ) + 1) ^ 2 := by positivity
  have hw := walkH_surv d N lam hd1 hlam hCF x (N / 8) i μ0 hcone hfar n
  rcases le_or_gt N1 N with hbig | hsmall
  swap
  · have h1 := surv_le_mass d lam (box d N) hd1 hlam hCF (N / 8) i μ0 hcone
    rw [hmass] at h1
    have h2 : (N : ℝ) ≤ N1 := Nat.cast_le.2 hsmall.le
    have h3 : (N : ℝ) ^ (γ / 2) ≤ (N1 : ℝ) ^ (γ / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) h2 hβ0.le
    have h4 : d * ((N : ℝ) + 1) ^ 2 ≤ C2 * Real.exp (-(c2 / 2) * (N : ℝ) ^ (γ / 2)) := by
      rw [hC2, mul_assoc, ← Real.exp_add]
      have h5 : d * ((N : ℝ) + 1) ^ 2 ≤ d * ((N1 : ℝ) + 1) ^ 2 := by gcongr
      refine h5.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_))
      have := mul_le_mul_of_nonneg_left h3 (half_pos hc20).le
      linarith
    refine hw.trans ((mul_le_of_le_one_right hD h1).trans (h4.trans ?_))
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  obtain ⟨hNd, hr1, hP1, hlog⟩ := hN1 N hbig
  obtain ⟨r, hr⟩ : ∃ r, r = ⌊(N : ℝ) ^ γ⌋₊ := ⟨_, rfl⟩
  rw [← hr] at hr1 hlog
  obtain ⟨L, hL⟩ : ∃ L, L = r ^ (d + 2) := ⟨_, rfl⟩
  have hr0 : 1 ≤ r := by
    rw [hr]
    exact Nat.le_floor (by simpa using hP1)
  have hL1 : 1 ≤ L := hL ▸ Nat.one_le_pow _ _ hr0
  have hLR : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1
  obtain ⟨a, ha⟩ : ∃ a, a = Real.exp (-c0 * Real.sqrt r) := ⟨_, rfl⟩
  have hforce : ∀ y : Site d, ballAt d y L ⊆ box d N → ∀ ξ, Tilted d lam (box d N) a μ0 ξ →
      ∃ j : box d N, (j : Site d) ∈ ballAt d y L ∧
        ((L : ℝ) ^ 3)⁻¹ ≤ qMass d lam (box d N) j ξ := by
    intro y hy ξ hξ
    subst hL hμ0
    exact hF N r hN hr1 hlog y hy q hq a ha.ge ξ hξ
  have hblock := surv_block d lam (box d N) hd1 hlam hCF hL1 (ha ▸ Real.exp_pos _) hc.le hc1 hK
    (hH L hL1) hforce
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * d * L ^ 2 + 2 := ⟨_, rfl⟩
  rw [← hT] at hblock
  obtain ⟨η, hη⟩ : ∃ η, η = sP lam * c * (L : ℝ) ^ (-K) * ((L : ℝ) ^ 3)⁻¹ := ⟨_, rfl⟩
  rw [← hη] at hblock
  have hη0 : 0 ≤ η := by
    rw [hη]
    exact mul_nonneg (mul_nonneg (mul_nonneg hs0.le hc.le)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg _) _))
  have hη1 : η ≤ 1 := by
    rw [hη]
    exact prod_le_one (prod_le_one (prod_le_one hs1 hc.le hc1)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_le_one_of_one_le_of_nonpos hLR (neg_nonpos.2 hK)))
      (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg _) _))
      (inv_le_one_of_one_le₀ (one_le_pow₀ hLR))
  have h1 : surv d lam (box d N) (N / 8) i μ0 ≤ a + (1 - η) ^ (N / 8 / T) :=
    (surv_anti d lam (box d N) hd1 hlam hCF (Nat.div_mul_le_self _ _) _ _ hcone).trans
      (surv_iterate d lam (box d N) hd1 hlam hCF hcone hmass hη0 hη1
        (ha ▸ (Real.exp_pos _).le) hblock (N / 8 / T) i)
  have h2 := decay_estimate hd hK hc hc1 hs0 hs1 hc0 hγ hNd hN hP1 hr hL hT
  rw [← ha, ← hη, ← hc2] at h2
  refine hw.trans ((mul_le_mul_of_nonneg_left (h1.trans h2) hD).trans
    ((absorb hN hβ0 hc20).trans ?_))
  rw [← hC1]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- `p:decay`. -/
theorem Decay_holds : Decay := by
  intro hForce hHit hGain hHarm hCF hAdd hPois hRec hLoss _ hBef hAft hTot hDT hSp d hd
  obtain ⟨c, K, hc, hH⟩ := hHit d hd
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hc'0 : 0 < min c 1 := lt_min hc one_pos
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 1 / (2 * (d + 2) * (max K 0 + 5)) := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  refine ⟨γ / 2, half_pos hγ0, fun lam hlam p hp => ?_⟩
  obtain ⟨C0, c0, hc0, r1, hF⟩ := hForce hGain hHarm hAdd hCF hRec hLoss hBef hAft hTot hDT hSp
    d lam hd hlam p hp
  refine decay_bound hd hlam hCF hPois hc'0 hK0 (fun L hL x j hj => ?_) (min_le_right _ _)
    hc0 hγ hF
  refine le_trans ?_ (hH L hL x j hj)
  have hLR : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  exact mul_le_mul (min_le_left _ _)
    (Real.rpow_le_rpow_of_exponent_le hLR (neg_le_neg (le_max_left _ _)))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc.le

end ArwLocalization
