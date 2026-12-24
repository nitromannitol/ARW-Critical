/- `eq:combined` (lines 286-289): the near sets of used sites are the local rewards of `c_A`, the
far pairs give `b_* B(P^3)`, the other far terms are the residual, and `A_* = A_0 + a_f`. -/
import LongRange.Forest.CombineCore
import LongRange.Forest.ResidualPiece
import LongRange.Forest.Shared

open MeasureTheory ArwMonotonicity ArwDensity Polynomial
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB

namespace Combine

lemma near_comm {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {H L : ℕ}
    {σ : PState G} {x y : G} (h : Near H L σ x y) : Near H L σ y x := by
  obtain ⟨e, he, i, hi, j, hj, h1, h2, h3⟩ := h
  exact ⟨e, he, j, hj, i, hi, h2, h1, (vdist_comm j i).le.trans h3⟩

/-- **`eq:pair` summed**: `∑ c_A Q(A)` is the mean of the local rewards and of the far sets. -/
lemma sum_reach (link : LinkBound) (meas : MeasurablePiece) (split : SplitSetsPiece)
    {d N : ℕ} [NeZero N] {lam α r p : ℝ} (hok : ModelOK d N lam α r p) {H : ℕ} (hH : 1 ≤ H)
    (L : ℕ) (β : Torus d N → ℕ) (c : Finset (Torus d N) → ℝ)
    (hc1 : ∀ (A : Finset (Torus d N)) (z : Torus d N), c (A.image (· + z)) = c A)
    (hc2 : ∀ A : Finset (Torus d N), A.card < 2 → c A = 0) :
    Integrable (fun ω => localSum H L c (proc H β ω)) (torusLaw d N lam α r p) ∧
      Integrable (fun ω => farSets H L c (proc H β ω)) (torusLaw d N lam α r p) ∧
      ∑ A : Finset (Torus d N), c A * reachProb d N lam α r p β A
        = (∫ ω, localSum H L c (proc H β ω) ∂(torusLaw d N lam α r p))
          + ∫ ω, farSets H L c (proc H β ω) ∂(torusLaw d N lam α r p) := by
  classical
  obtain ⟨hd, hN, hlam, hα, hr, hp⟩ := id hok
  have hprob := (TorusLawPiece_holds d N lam α r p hd hN hlam hα hr ⟨hp.1, hp.2.le⟩).2
  have hm := fun F => meas d N lam α r p hok H hH β F
  have hfar : Integrable (fun ω => farSets H L c (proc H β ω)) (torusLaw d N lam α r p) := by
    refine Integrable.of_bound (hm (farSets H L c)) (∑ A : Finset (Torus d N), ‖c A‖)
      (ae_of_all _ fun ω => ?_)
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun _ _ _ => norm_nonneg _).trans <|
        Finset.sum_le_sum fun A _ => ?_
    split_ifs
    exacts [le_rfl, by simp]
  have hQ : ∀ A : Finset (Torus d N), Integrable
      (fun ω => if A ⊆ (proc H β ω).used then c A else 0) (torusLaw d N lam α r p) := by
    intro A
    refine Integrable.of_bound (hm fun σ => if A ⊆ σ.used then c A else 0) ‖c A‖
      (ae_of_all _ fun ω => ?_)
    split_ifs
    exacts [le_rfl, by simp]
  have hae := link d N lam α r p hok H hH β
  have hreach : ∀ A : Finset (Torus d N), c A * reachProb d N lam α r p β A
      = ∫ ω, (if A ⊆ (proc H β ω).used then c A else 0) ∂(torusLaw d N lam α r p) := by
    intro A
    set T : Set (TorusEnv d N) := {ω | A ⊆ (proc H β ω).used} with hTdef
    have hT : NullMeasurableSet T (torusLaw d N lam α r p) := by
      have h1 := (hm fun σ => if A ⊆ σ.used then (1 : ℝ) else 0).aemeasurable.nullMeasurable
        (measurableSet_singleton (1 : ℝ))
      have e : T = (fun ω => if A ⊆ (proc H β ω).used then (1 : ℝ) else 0) ⁻¹' {1} := by
        ext ω
        simp [hTdef]
      rw [e]; exact h1
    have hST : reachProb d N lam α r p β A = (torusLaw d N lam α r p).real T := by
      refine measureReal_congr ?_
      filter_upwards [hae] with ω h
      refine propext (show (∀ v ∈ A, v ∈ visitedSites (fun _ => 1) (torusMoves ω)
        (initConf β ω.1)) ↔ A ⊆ (proc H β ω).used from ?_)
      rw [h.2.2]
      rfl
    have e : (fun ω => if A ⊆ (proc H β ω).used then c A else 0)
        = T.indicator fun _ => c A := by
      funext ω
      simp [Set.indicator_apply, hTdef]
    rw [hST, e, integral_indicator₀ hT, setIntegral_const, smul_eq_mul, mul_comm]
  have hpow : ∀ U : Finset (Torus d N),
      ∑ A : Finset (Torus d N), (if A ⊆ U then c A else 0) = ∑ A ∈ U.powerset, c A := by
    intro U
    rw [← Finset.sum_filter]
    congr 1
    ext A
    simp
  have hsum : Integrable (fun ω => ∑ A ∈ (proc H β ω).used.powerset, c A)
      (torusLaw d N lam α r p) :=
    (integrable_finsetSum Finset.univ fun A _ => hQ A).congr
      (ae_of_all _ fun ω => hpow _)
  have hsplit : ∀ᵐ ω ∂(torusLaw d N lam α r p), ∑ A ∈ (proc H β ω).used.powerset, c A
      = localSum H L c (proc H β ω) + farSets H L c (proc H β ω) := by
    filter_upwards [hae] with ω h
    exact split d N lam α r p hok H L hH β c hc1 hc2 ω h.1
  have hloc : Integrable (fun ω => localSum H L c (proc H β ω)) (torusLaw d N lam α r p) := by
    refine (hsum.sub hfar).congr ?_
    filter_upwards [hsplit] with ω h
    simp only [Pi.sub_apply]
    rw [h, add_sub_cancel_right]
  refine ⟨hloc, hfar, ?_⟩
  rw [← integral_add hloc hfar, ← integral_congr_ae hsplit,
    Finset.sum_congr rfl fun A _ => hreach A, ← integral_finsetSum _ fun A _ => hQ A]
  exact integral_congr_ae (ae_of_all _ fun ω => hpow _)

/-- The step on a large odd torus, from the facts on it, when `ε` has to be below `τ`. -/
lemma torus_small (mass : WalkMassPiece) {d : ℕ} (hd : 1 ≤ d) {Cw α₁ : ℝ} (hα₁ : 0 < α₁)
    (hα₁' : α₁ ≤ 1 / 4) {D : ℕ}
    (h : ∀ α ∈ Set.Ioc (0 : ℝ) α₁, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
      1 < N ∧ 0 < torusEps d N α ∧ eps d α ≤ torusEps d N α ∧ torusEps d N α ≤ 2 * eps d α ∧
      StepOK (fun x : Torus d N => torusStep α x) (torusEps d N α) Cw D ∧
      IsStepLaw (fun x : Torus d N => torusStep α x) (torusEps d N α))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      Odd N → 1 < N ∧ 0 < torusEps d N α ∧ torusEps d N α ≤ τ ∧
        IsStepLaw (fun x : Torus d N => torusStep α x) (torusEps d N α) ∧
        ∀ x : Torus d N, torusStep α (-x) = torusStep α x := by
  obtain ⟨c₀, C₀, hc₀, hcC, hm⟩ := (mass d hd).2
  have hC₀ : 0 < C₀ := hc₀.trans_le hcC
  refine ⟨min α₁ (τ / (2 * C₀)), lt_min hα₁ (div_pos hτ (by positivity)), fun α hα => ?_⟩
  have ha : α ∈ Set.Ioc 0 α₁ := ⟨hα.1, hα.2.trans (min_le_left _ _)⟩
  obtain ⟨N₀, hN₀⟩ := h α ha
  refine ⟨N₀, fun N _ hN hodd => ?_⟩
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := hN₀ N hN hodd
  refine ⟨h1, h2, ?_, h6, h5.2.2.1⟩
  have h7 := (hm α ⟨hα.1, ha.2.trans hα₁'⟩).2.1
  have h8 := (le_div_iff₀ (show 0 < 2 * C₀ by positivity)).1 (hα.2.trans (min_le_right _ _))
  linarith

/-- The bounds of the release expansion hold up to `p = 1`, by continuity. -/
lemma release_top {d N : ℕ} [NeZero N] {P : Torus d N → ℝ} (a : ℕ → ℕ → ℝ)
    (γ : Finset (Torus d N) → ℕ → ℕ → ℝ) {deg : ℕ} {lam r ε CR : ℝ}
    (h : ∀ p ∈ Set.Ico (1 / 16 : ℝ) 1, |polyTwo a deg p r - aZero lam p r P| ≤ CR * ε ^ 3 ∧
      ∀ v w : Torus d N, v ≠ w → ∑ A ∈ Finset.univ.filter (fun A => v ∈ A ∧ w ∈ A),
          |polyTwo (γ A) deg p r
            - (if A = {v, w} then 2 * bStar lam p r * P (v - w) ^ 3 else 0)|
        ≤ CR * ε ^ 2 * P (v - w) * (P (v - w) + ε ^ 2)) :
    ∀ p ∈ Set.Icc (1 / 16 : ℝ) 1, |polyTwo a deg p r - aZero lam p r P| ≤ CR * ε ^ 3 ∧
      ∀ v w : Torus d N, v ≠ w → ∑ A ∈ Finset.univ.filter (fun A => v ∈ A ∧ w ∈ A),
          |polyTwo (γ A) deg p r
            - (if A = {v, w} then 2 * bStar lam p r * P (v - w) ^ 3 else 0)|
        ≤ CR * ε ^ 2 * P (v - w) * (P (v - w) + ε ^ 2) := by
  intro p hp
  constructor
  · refine le_of_Ico ((continuous_polyTwo a deg r).sub ?_).abs continuous_const
      (fun p hp => (h p hp).1) p hp
    unfold aZero; fun_prop
  · intro v w hvw
    refine le_of_Ico (f := fun p => ∑ A ∈ Finset.univ.filter (fun A => v ∈ A ∧ w ∈ A),
        |polyTwo (γ A) deg p r
          - (if A = {v, w} then 2 * bStar lam p r * P (v - w) ^ 3 else 0)|)
      (g := fun _ => CR * ε ^ 2 * P (v - w) * (P (v - w) + ε ^ 2)) ?_ continuous_const
      (fun p hp => (h p hp).2 v w hvw) p hp
    refine continuous_finsetSum _ fun A _ => ((continuous_polyTwo (γ A) deg r).sub ?_).abs
    split_ifs
    · unfold bStar; fun_prop
    · exact continuous_const

/-- The sum over the sets with two sites bounds each coefficient. -/
lemma coeff_facts {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {P : G → ℝ}
    {b ε CR : ℝ} {c : Finset G → ℝ} (hP0 : ∀ z, 0 ≤ P z) (hPε : ∀ z, P z ≤ ε) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hCR : 0 ≤ CR) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (htr : ∀ (A : Finset G) (z : G), c (A.image (· + z)) = c A)
    (hpair : ∀ v w : G, v ≠ w → ∑ A ∈ Finset.univ.filter (fun A => v ∈ A ∧ w ∈ A),
        |c A - (if A = {v, w} then 2 * b * P (v - w) ^ 3 else 0)|
      ≤ CR * ε ^ 2 * P (v - w) * (P (v - w) + ε ^ 2)) :
    CoeffOK c P b ε (2 * CR) ∧ ∀ A : Finset G, 2 ≤ A.card → |c A| ≤ (2 + 2 * CR) * ε ^ 3 := by
  have herr : ∀ z, CR * ε ^ 2 * P z * (P z + ε ^ 2) ≤ 2 * CR * ε ^ 4 := by
    intro z
    have h1 : P z * (P z + ε ^ 2) ≤ ε * (2 * ε) :=
      mul_le_mul (hPε z) (by nlinarith [hPε z, mul_le_mul_of_nonneg_left hε1 hε])
        (add_nonneg (hP0 z) (sq_nonneg _)) hε
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hCR (sq_nonneg ε))
    nlinarith only [h2]
  have hok : CoeffOK c P b ε (2 * CR) := by
    refine ⟨htr, fun x y hxy => ?_, fun A hA => ?_⟩
    · have h1 := (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_filter.2
        ⟨Finset.mem_univ ({x, y} : Finset G), by simp, by simp⟩)).trans (hpair x y hxy)
      rw [ite_eq_left rfl] at h1
      exact h1.trans (herr _)
    · obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.1 (show 1 < A.card by omega)
      have h1 := (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_filter.2
        ⟨Finset.mem_univ A, hv, hw⟩)).trans (hpair v w hvw)
      have hne : A ≠ {v, w} := fun e => by
        have := Finset.card_le_two (a := v) (b := w)
        rw [← e] at this
        omega
      rw [ite_eq_right hne, sub_zero] at h1
      exact h1.trans (herr _)
  refine ⟨hok, fun A hA => ?_⟩
  have h43 : 2 * CR * ε ^ 4 ≤ 2 * CR * ε ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε hε1 (by norm_num)) (by positivity)
  have h3 : (0 : ℝ) ≤ ε ^ 3 := pow_nonneg hε 3
  rcases eq_or_lt_of_le hA with h2 | h3'
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h2.symm
    have h4 : 2 * b * P (x - y) ^ 3 ≤ 2 * ε ^ 3 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ (hP0 _) (hPε _) 3) (pow_nonneg (hP0 _) 3)
        (by norm_num)
    have h5 : 0 ≤ 2 * b * P (x - y) ^ 3 := mul_nonneg (by linarith) (pow_nonneg (hP0 _) 3)
    have h6 := abs_le.1 (hok.2.1 x y hxy)
    rw [abs_le]
    constructor <;> nlinarith only [h6.1, h6.2, h4, h5, h43, h3]
  · have h1 := hok.2.2 A h3'
    nlinarith only [h1, h43, h3]

/-- The scalar of the linear system with the reward is close to a Laurent polynomial. -/
lemma laurent_af {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {P : G → ℝ}
    {H L deg Nq : ℕ} {lam r ρ E BR : ℝ} (γ : Finset G → ℕ → ℕ → ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hγB : ∀ v : G, ∑ A ∈ Finset.univ.filter (fun A => v ∈ A),
      ∑ i ∈ Finset.range (deg + 1), ∑ j ∈ Finset.range (deg + 1), |γ A i j| ≤ BR)
    (hρ : 0 < ρ) (hrρ : |r - sOf lam| ≤ ρ)
    (HL : ∀ (f : ℕ → TState G H → ℂ) (c : ℕ → ℂ) (B : ℝ), (∀ i, Bdd B (f i)) → (∀ i, ‖c i‖ ≤ B) →
      ∃ ak : ℤ → ℂ, ∀ p : ℂ, NearPar lam ρ (r : ℂ) p → ∀ V a,
        IsSol P (sOf lam) (r : ℂ) p (fun t => ∑ i ∈ Finset.range (deg + 1), f i t * p ^ i)
          (∑ i ∈ Finset.range (deg + 1), c i * p ^ i) V a →
        ‖a - ∑ k ∈ Finset.Icc (-(Nq : ℤ)) Nq, ak k * p ^ k‖ ≤ E * B)
    (f : ℝ → ℝ) (hsol : ∀ p ∈ Set.Icc (1 / 16 : ℝ) 1, ∃ (V : TState G H → ℝ) (M : ℝ),
      Sol P (sOf lam) r p (reward (fun A => polyTwo (γ A) deg p r) L) 0 V (f p) ∧
        ∀ t, |V t| ≤ M) :
    ∃ b : ℤ → ℝ, ∀ p ∈ Set.Icc (1 / 16 : ℝ) 1,
      |f p - ∑ k ∈ Finset.Icc (-(Nq : ℤ)) Nq, b k * p ^ k| ≤ E * (2 ^ (2 ^ H) * max BR 1) := by
  set B1 : ℝ := 2 ^ (2 ^ H) * max BR 1 with hB1def
  have hB1 : 0 < B1 := mul_pos (by positivity) (lt_max_of_lt_right one_pos)
  set g : ℕ → TState G H → ℂ := fun i t =>
    if i ∈ Finset.range (deg + 1) then (reward (coefAt γ deg r i) L t : ℂ) else 0 with hgdef
  have hg : ∀ i, Bdd B1 (g i) := by
    intro i t
    rw [hgdef]
    dsimp only
    split_ifs with hi
    · rw [Complex.norm_real, Real.norm_eq_abs]
      refine abs_reward_le (le_trans zero_le_one (le_max_right _ _)) (fun A hA => ?_) t
      exact (abs_coefAt_le hr hγB (Finset.card_pos.1 (by omega)) hi).trans (le_max_left _ _)
    · rw [norm_zero]; exact hB1.le
  have hrL : ‖(r : ℂ) - (sOf lam : ℂ)‖ ≤ ρ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hrρ
  obtain ⟨ak, hk⟩ := HL g (fun _ => 0) B1 hg (fun _ => by simpa using hB1.le)
  refine ⟨fun k => (ak k).re, fun p hp => ?_⟩
  have hnear : NearPar lam ρ (r : ℂ) (p : ℂ) := ⟨hrL, p, hp, by simpa using hρ.le⟩
  have hdata : (fun t => ∑ i ∈ Finset.range (deg + 1), g i t * (p : ℂ) ^ i)
      = fun t => (reward (fun A => polyTwo (γ A) deg p r) L t : ℂ) := by
    funext t
    have e : (fun A => polyTwo (γ A) deg p r)
        = fun A => ∑ i ∈ Finset.range (deg + 1), coefAt γ deg r i A * p ^ i :=
      funext fun A => polyTwo_eq _ _ _ _
    rw [e, reward_sum (coefAt γ deg r) (fun i => p ^ i) t, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [hgdef, ite_eq_left hi, Complex.ofReal_mul, Complex.ofReal_pow]
  obtain ⟨V, M, hV, hVb⟩ := hsol p hp
  have hS := isSol_cast hV hVb
  rw [← hdata, Complex.ofReal_zero] at hS
  have hc0 : (∑ i ∈ Finset.range (deg + 1), (0 : ℂ) * (p : ℂ) ^ i) = 0 := by simp
  rw [← hc0] at hS
  exact abs_sub_re_le _ ak (hk p hnear _ _ hS)

/-- The far sets give `b B(P^3)`, up to the residual. -/
lemma far_bound (meas : MeasurablePiece) {d N : ℕ} [NeZero N] {lam α r p : ℝ}
    (hok : ModelOK d N lam α r p) {H : ℕ} (hH1 : 1 ≤ H) (L : ℕ) (β : Torus d N → ℕ)
    (c : Finset (Torus d N) → ℝ) {b CR ε η : ℝ} (hCR : 0 ≤ CR)
    (hsymm : ∀ x : Torus d N, torusStep α (-x) = torusStep α x)
    (hpair : ∀ v w : Torus d N, v ≠ w → ∑ A ∈ Finset.univ.filter (fun A => v ∈ A ∧ w ∈ A),
        |c A - (if A = {v, w} then 2 * b * torusStep α (v - w) ^ 3 else 0)|
      ≤ CR * ε ^ 2 * torusStep α (v - w) * (torusStep α (v - w) + ε ^ 2))
    (hfarI : Integrable (fun ω => farSets H L c (proc H β ω)) (torusLaw d N lam α r p))
    (hR : ε ^ 2 * bSum d N lam α r p H L β (fun x => torusStep α x ^ 2)
        + ε ^ 4 * bSum d N lam α r p H L β (torusStep α)
      ≤ η * bSum d N lam α r p H L β (fun x => torusStep α x ^ 3)) :
    |(∫ ω, farSets H L c (proc H β ω) ∂(torusLaw d N lam α r p))
        - b * bSum d N lam α r p H L β (fun x => torusStep α x ^ 3)|
      ≤ CR * η * bSum d N lam α r p H L β (fun x => torusStep α x ^ 3) := by
  set P : Torus d N → ℝ := torusStep α with hPdef
  have hI := fun K => Residual.integrable_farPairs meas hok hH1 L β K
  have hpt : ∀ ω, |farSets H L c (proc H β ω)
      - b * farPairs H L (fun x => P x ^ 3) (proc H β ω)|
      ≤ CR * ε ^ 2 * farPairs H L (fun x => P x ^ 2) (proc H β ω)
        + CR * ε ^ 4 * farPairs H L P (proc H β ω) := by
    intro ω
    classical
    have h := far_sets_le (proc H β ω).used
      (fun x y => x ≠ y ∧ ¬ Near H L (proc H β ω) x y) (fun _ _ h => h.1) c b
      (fun z => P z ^ 3) (fun z => CR * ε ^ 2 * P z * (P z + ε ^ 2))
      (fun z => by simp only [hsymm z]) (fun x y h => ⟨h.1.symm, fun h' => h.2 (near_comm h')⟩)
      hpair
    have e : (∑ x ∈ (proc H β ω).used, ∑ y ∈ (proc H β ω).used,
          if x ≠ y ∧ ¬ Near H L (proc H β ω) x y then
            CR * ε ^ 2 * P (x - y) * (P (x - y) + ε ^ 2) else 0)
        = CR * ε ^ 2 * farPairs H L (fun x => P x ^ 2) (proc H β ω)
          + CR * ε ^ 4 * farPairs H L P (proc H β ω) := by
      simp only [farPairs, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [e] at h
    unfold farSets farPairs at *
    convert h
  have h1 := (hI fun x => P x ^ 2).const_mul (CR * ε ^ 2)
  have h2 := (hI P).const_mul (CR * ε ^ 4)
  have h3 := (hI fun x => P x ^ 3).const_mul b
  have h4 := mul_le_mul_of_nonneg_left hR hCR
  unfold bSum at h4 ⊢
  rw [← integral_const_mul, ← integral_sub hfarI h3]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (hfarI.sub h3).abs (h1.add h2) hpt).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
  linarith only [h4]

/-- The two bounds of `eq:combined` from the three parts of the excess. -/
lemma end_bounds {Y M F Z E B b b₀ e cR CR CLo CF C : ℝ} (hZ : 0 ≤ Z) (hE : 0 ≤ E)
    (hB : 0 ≤ B) (hcR : 0 ≤ cR) (hCR : 0 ≤ CR) (hb : b₀ ≤ b) (hb1 : b ≤ 1) (hb₀1 : b₀ ≤ 1)
    (he : e ≤ b₀ / 2) (hlow : cR * Z - CR * E ≤ Y) (hup : Y ≤ CR * Z + CR * E)
    (hM : |M| ≤ e * B + CLo * E) (hF : |F - b * B| ≤ b₀ / 2 * B)
    (hC1 : CR + CLo ≤ C) (hC2 : CR * CR + CR + CLo + 3 * CF ≤ C) :
    -(C * E) ≤ Y + M + F ∧ (Z ≤ CR * E → B ≤ CF * E → Y + M + F ≤ C * E) := by
  have hM' := abs_le.1 hM
  have hF' := abs_le.1 hF
  have heB : e * B ≤ b₀ / 2 * B := mul_le_mul_of_nonneg_right he hB
  have hbB : b₀ * B ≤ b * B := mul_le_mul_of_nonneg_right hb hB
  refine ⟨?_, fun hZs hBs => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hC1 hE
    have h2 := mul_nonneg hcR hZ
    nlinarith only [h1, h2, hlow, hM'.1, hF'.1, heB, hbB]
  · have hZ' := mul_le_mul_of_nonneg_left hZs hCR
    have h5 : (e + b + b₀ / 2) * B ≤ 3 * B :=
      mul_le_mul_of_nonneg_right (by linarith only [he, hb1, hb₀1]) hB
    have h6 := mul_le_mul_of_nonneg_right hC2 hE
    nlinarith only [h5, h6, hup, hZ', hM'.2, hF'.2, hBs]

/-- **`eq:combined`**, from the facts on the step of the torus. -/
theorem combine_of (facts : TorusStepFacts) : CombinePiece := by
  intro link _ meas split mass torus _ _ _ single loc resid hrank haug release d hd lam hlam q hq C₀ hC₀
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * q + 5 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = 4 * q + 13 := ⟨_, rfl⟩
  have hqL : 2 * q + 4 < L := by omega
  have hLH : 2 * L + 2 < H := by omega
  have hH1 : 1 ≤ H := by omega
  have hs0 : 0 < sOf lam := div_pos hlam (by linarith only [hlam])
  have hs1 : sOf lam ≤ 1 := (div_le_one (by linarith only [hlam])).2 (by linarith)
  have hu0 : 0 < uOf lam := by
    have : sOf lam < 1 := (div_lt_one (by linarith only [hlam])).2 (by linarith)
    unfold uOf; linarith only [this]
  have hu1 : uOf lam ≤ 1 := by unfold uOf; linarith only [hs0]
  obtain ⟨cR, CR, αR, BR, card, deg, hcR, hCR, hαR, HR⟩ := release d hd lam hlam q hq C₀ hC₀
  obtain ⟨δS, ρS, CS, hδS, hρS, hCS, HS⟩ := real_system hrank.1 haug.1 H hH1 lam hlam
  obtain ⟨δL, ρL, CL, hδL, hρL, hCL, HLa⟩ := haug.2 H hH1 lam hlam deg
  obtain ⟨Nq, HLa⟩ := HLa q (by omega)
  obtain ⟨CLo, αLo, hCLo, hαLo, HLo⟩ := loc d hd lam hlam q L H hq hqL hLH (2 * CR) CS
  set b₀ : ℝ := sOf lam * (sOf lam / 2) * uOf lam ^ 2 * (1 / 16) ^ 3 with hb₀def
  have hb₀ : 0 < b₀ := by
    have := pow_pos hu0 2
    positivity
  have hb₀1 : b₀ ≤ 1 := by
    refine (mul_le_of_le_one_left (by norm_num)
        ((mul_le_of_le_one_left (sq_nonneg _)
        ((mul_le_of_le_one_left (by linarith only [hs0])
        hs1).trans (by linarith only [hs0, hs1]))).trans (pow_le_one₀ hu0.le hu1))).trans (by norm_num)
  obtain ⟨αρ, hαρ, Hρ⟩ := resid d hd lam hlam q L H hq hqL hLH (b₀ / (2 * CR)) (by positivity)
  obtain ⟨CF, αF, hCF, hαF, HF⟩ := single d hd lam hlam q L H hq hqL hLH
  obtain ⟨τ, hτ, t1, tS, tL, tρS, tρL, t2, ts, tb⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ ≤ δS ∧
      τ ≤ δL ∧ τ ≤ ρS / C₀ ∧ τ ≤ ρL / C₀ ∧ τ ≤ 2 / C₀ ∧ τ ≤ sOf lam / (2 * C₀) ∧
      τ ≤ b₀ / (2 * CLo) := by
    refine ⟨min 1 (min δS (min δL (min (ρS / C₀) (min (ρL / C₀) (min (2 / C₀)
      (min (sOf lam / (2 * C₀)) (b₀ / (2 * CLo)))))))), ?_, ?_⟩
    · simp only [lt_min_iff]
      exact ⟨one_pos, hδS, hδL, by positivity, by positivity, by positivity, by positivity,
        by positivity⟩
    · simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨Cw, α₁, -, hα₁, hα₁', HT⟩ := facts mass torus d hd 1
  obtain ⟨αT, hαT, HT⟩ := torus_small mass hd hα₁ hα₁' HT hτ
  set B1 : ℝ := 2 ^ (2 ^ H) * max BR 1 with hB1def
  set K1 : ℝ := 2 ^ (2 ^ H) * (2 + 2 * CR) with hK1def
  have hB1 : 0 < B1 := mul_pos (by positivity) (lt_max_of_lt_right one_pos)
  have hK1 : 0 < K1 := mul_pos (by positivity) (by positivity)
  set C : ℝ := CR + CLo + CR * CR + 3 * CF + CS * K1 + CL ^ q * B1 with hCdef
  obtain ⟨n1, n2, n3⟩ : 0 ≤ CR * CR ∧ 0 ≤ CS * K1 ∧ 0 ≤ CL ^ q * B1 :=
    ⟨by positivity, by positivity, by positivity⟩
  have hC : 0 < C := by linarith only [hCdef, hCR, hCLo, hCF, n1, n2, n3]
  refine ⟨C, min αR (min αT (min αLo (min αρ αF))), 2 * Nq + deg, hC,
    by simp only [lt_min_iff]; exact ⟨hαR, hαT, hαLo, hαρ, hαF⟩, fun α hα => ?_⟩
  obtain ⟨aR, aT, aLo, aρ, aF⟩ := by simpa only [Set.mem_Ioc, le_min_iff] using hα.2
  obtain ⟨NR, HR⟩ := HR α ⟨hα.1, aR⟩
  obtain ⟨NT, HT⟩ := HT α ⟨hα.1, aT⟩
  obtain ⟨NLo, HLo⟩ := HLo α ⟨hα.1, aLo⟩
  obtain ⟨Nρ, Hρ⟩ := Hρ α ⟨hα.1, aρ⟩
  obtain ⟨NF, HF⟩ := HF α ⟨hα.1, aF⟩
  refine ⟨max NR (max NT (max NLo (max Nρ NF))), fun N _ hN hodd r hr hrs => ?_⟩
  obtain ⟨hNR, hNT, hNLo, hNρ, hNF⟩ := by simpa only [max_le_iff] using hN
  obtain ⟨h1N, hε, hετ, hstep, hsymm⟩ := HT N hNT hodd
  obtain ⟨a, γ, hγt, hγc, hγB, HRp⟩ := HR N hNR hodd
  set ε := torusEps d N α with hεdef
  set P : Torus d N → ℝ := torusStep α with hPdef
  have hε1 : ε ≤ 1 := hετ.trans t1
  have hsmall : ∀ x : ℝ, ε ≤ x / C₀ → C₀ * ε ^ 2 ≤ x := by
    intro x hx
    rw [le_div_iff₀ hC₀] at hx
    nlinarith only [hx, mul_le_mul_of_nonneg_left hε1 (mul_nonneg hC₀.le hε.le)]
  have hrρS : |r - sOf lam| ≤ ρS := hrs.trans (hsmall _ (hετ.trans tρS))
  have hrρL : |r - sOf lam| ≤ ρL := hrs.trans (hsmall _ (hετ.trans tρL))
  have hr2ε : |r - sOf lam| ≤ 2 * ε := by
    refine hrs.trans ?_
    have h1 := (le_div_iff₀ hC₀).1 (hετ.trans t2)
    calc C₀ * ε ^ 2 = ε * C₀ * ε := by ring
      _ ≤ 2 * ε := mul_le_mul_of_nonneg_right h1 hε.le
  have hrhalf : sOf lam / 2 ≤ r := by
    have h1 : C₀ * ε ^ 2 ≤ sOf lam / 2 := hsmall _ <| by
      rw [div_div]; exact hετ.trans ts
    have h2 := (abs_le.1 (hrs.trans h1)).1
    linarith only [h2]
  obtain ⟨hP0, hPε⟩ : (∀ z, 0 ≤ P z) ∧ ∀ z, P z ≤ ε := ⟨hstep.1, hstep.2.2⟩
  set cp : ℝ → Finset (Torus d N) → ℝ := fun p A => polyTwo (γ A) deg p r with hcpdef
  have htop : ∀ p ∈ Set.Icc (1 / 16 : ℝ) 1, |polyTwo a deg p r - aZero lam p r P| ≤ CR * ε ^ 3 ∧
      ∀ v w : Torus d N, v ≠ w → ∑ A ∈ Finset.univ.filter (fun A => v ∈ A ∧ w ∈ A),
          |cp p A - (if A = {v, w} then 2 * bStar lam p r * P (v - w) ^ 3 else 0)|
        ≤ CR * ε ^ 2 * P (v - w) * (P (v - w) + ε ^ 2) :=
    release_top a γ fun p hp =>
      ⟨(HRp p hp r hr hr2ε).1, fun v w hvw => (HRp p hp r hr hr2ε).2.2 hrs v w hvw⟩
  have hbstar : ∀ p ∈ Set.Icc (1 / 16 : ℝ) 1, b₀ ≤ bStar lam p r ∧ bStar lam p r ≤ 1 := by
    intro p hp
    have hp0 : (0 : ℝ) ≤ p := le_trans (by norm_num) hp.1
    have hr0 := hr.1
    constructor
    · unfold bStar
      rw [hb₀def]
      gcongr
      exact hp.1
    · unfold bStar
      exact (mul_le_of_le_one_left (pow_nonneg hp0 3)
        ((mul_le_of_le_one_left (sq_nonneg _)
        ((mul_le_of_le_one_left hr0
        hs1).trans hr.2)).trans (pow_le_one₀ hu0.le hu1))).trans (pow_le_one₀ hp0 hp.2)
  have hfacts := fun p (hp : p ∈ Set.Icc (1 / 16 : ℝ) 1) =>
    coeff_facts (c := cp p) hP0 hPε hε.le hε1 hCR.le (le_trans hb₀.le (hbstar p hp).1)
      (hbstar p hp).2 (fun A z => by simp only [hcpdef, polyTwo, hγt A z]) (htop p hp).2
  have hcoeff := fun p hp => (hfacts p hp).1
  have hzero : ∀ p, ∀ A : Finset (Torus d N), A.card < 2 → cp p A = 0 := by
    intro p A hA
    have h0 : ∀ i j, γ A i j = 0 := fun i j => by
      by_contra h
      have := (hγc A i j h).1
      omega
    simp [hcpdef, polyTwo, h0]
  have hrew : ∀ p ∈ Set.Icc (1 / 16 : ℝ) 1, ∀ t : TState (Torus d N) H,
      |reward (cp p) L t| ≤ K1 * ε ^ 3 := by
    intro p hp t
    refine (abs_reward_le (mul_nonneg (by positivity) (pow_nonneg hε.le 3)) (hfacts p hp).2 t).trans_eq ?_
    rw [hK1def]; ring
  -- the linear system with the reward
  have hsys := fun p (hp : p ∈ Set.Icc (1 / 16 : ℝ) 1) =>
    HS (Torus d N) P ε hstep (hετ.trans tS) r p hr hrρS hp
  have hex : ∀ p ∈ Set.Icc (1 / 16 : ℝ) 1, ∃ (V : TState (Torus d N) H → ℝ) (af : ℝ),
      Sol P (sOf lam) r p (reward (cp p) L) 0 V af ∧ (∀ t, |V t| ≤ CS * (K1 * ε ^ 3)) ∧
        |af| ≤ CS * (K1 * ε ^ 3) := by
    intro p hp
    obtain ⟨V, af, h1, h2, h3, -⟩ := hsys p hp (reward (cp p) L) 0 (K1 * ε ^ 3) (hrew p hp)
      (by rw [abs_zero]; exact mul_nonneg hK1.le (pow_nonneg hε.le 3))
    exact ⟨V, af, h1, h2, h3⟩
  choose V af hsol hVb hab using hex
  set f : ℝ → ℝ := fun p => if h : p ∈ Set.Icc (1 / 16 : ℝ) 1 then af p h else 0 with hfdef
  have hf : ∀ p (hp : p ∈ Set.Icc (1 / 16 : ℝ) 1), f p = af p hp := fun p hp => dite_eq_left hp
  -- its Laurent approximation
  have HL : ∀ (f : ℕ → TState (Torus d N) H → ℂ) (c : ℕ → ℂ) (B : ℝ),
      (∀ i, Bdd B (f i)) → (∀ i, ‖c i‖ ≤ B) →
      ∃ ak : ℤ → ℂ, ∀ z : ℂ, NearPar lam ρL (r : ℂ) z → ∀ W w,
        IsSol P (sOf lam) (r : ℂ) z (fun t => ∑ i ∈ Finset.range (deg + 1), f i t * z ^ i)
          (∑ i ∈ Finset.range (deg + 1), c i * z ^ i) W w →
        ‖w - ∑ k ∈ Finset.Icc (-(Nq : ℤ)) Nq, ak k * z ^ k‖ ≤ (CL * ε) ^ q * B := by
    intro g c B h1 h2
    have hrL : ‖(r : ℂ) - (sOf lam : ℂ)‖ ≤ ρL := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hrρL
    obtain ⟨Vk, ak, hk⟩ := HLa (Torus d N) P ε hstep (hετ.trans tL) (r : ℂ) hrL g c B h1 h2
    exact ⟨ak, fun z hz W w h => (hk z hz W w h).2⟩
  have hlau : ∃ b : ℤ → ℝ, ∀ p ∈ Set.Icc (1 / 16 : ℝ) 1,
      |f p - ∑ k ∈ Finset.Icc (-(Nq : ℤ)) Nq, b k * p ^ k| ≤ (CL * ε) ^ q * B1 :=
    laurent_af (L := L) γ hr hγB hρL hrρL HL f
      fun p hp => ⟨V p hp, _, by rw [hf p hp]; exact hsol p hp, hVb p hp⟩
  obtain ⟨b, hb⟩ := hlau
  obtain ⟨Q, hQd, hQ⟩ := laurent_poly Nq deg
    (fun i => ∑ j ∈ Finset.range (deg + 1), a i j * r ^ j) b
  refine ⟨fun p => polyTwo a deg p r + f p, ⟨Q, Nq, hQd, by omega, fun p hp => ?_⟩,
    fun p hp => ?_, fun p hp β hβ => ?_⟩
  · have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num) hp.1).ne'
    rw [hQ p hp0, ← polyTwo_eq, add_sub_add_left_eq_sub]
    refine (hb p hp).trans ?_
    rw [mul_pow, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [hCdef, hCR, hCLo, hCF, n1, n2]) (pow_nonneg hε.le q)
  · have e : polyTwo a deg p r + f p - aZero lam p r P
        = (polyTwo a deg p r - aZero lam p r P) + f p := by ring
    rw [e, hf p hp]
    refine (abs_add_le _ _).trans ((add_le_add (htop p hp).1 (hab p hp)).trans ?_)
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hCdef, hCLo, hCF, n1, n3]) (pow_nonneg hε.le 3)
  -- the two bounds
  have hp' : p ∈ Set.Icc (1 / 16 : ℝ) 1 := ⟨hp.1, hp.2.le⟩
  have hok : ModelOK d N lam α r p :=
    ⟨hd, h1N, hlam, hα.1, hr, le_trans (by norm_num) hp.1, hp.2⟩
  obtain ⟨Z, hZ0, hlow, hup, hZs⟩ := (HRp p hp r hr hr2ε).2.1 β hβ
  have hloc := (HLo N hNLo hodd p hp r hr (cp p) (V p hp') (af p hp') (hcoeff p hp')
    (linearOK_of (hsys p hp')) (hsol p hp')).2 β
  obtain ⟨-, hfarI, hQsum⟩ := sum_reach link meas split hok hH1 L β (cp p) (hcoeff p hp').1
    (hzero p)
  dsimp only
  rw [hf p hp']
  set T := reachMean d N lam α r p β with hTdef
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  set B3 := bSum d N lam α r p H L β (fun x => P x ^ 3) with hB3def
  have hB3 : 0 ≤ B3 := integral_nonneg fun ω =>
    Residual.farPairs_nonneg H L (fun z => pow_nonneg (hP0 z) 3) _
  have hfar : |(∫ ω, farSets H L (cp p) (proc H β ω) ∂(torusLaw d N lam α r p))
      - bStar lam p r * B3| ≤ b₀ / 2 * B3 := by
    have e : CR * (b₀ / (2 * CR)) = b₀ / 2 := by field_simp
    rw [← e]
    exact far_bound meas hok hH1 L β (cp p) hCR.le hsymm (htop p hp').2 hfarI
      (Hρ N hNρ hodd p hp r hr β)
  have hεb : CLo * ε ≤ b₀ / 2 := by
    have h1 := (le_div_iff₀ (show 0 < 2 * CLo by positivity)).1 (hετ.trans tb)
    linarith only [h1]
  have eX : excess d N lam α r p β - (polyTwo a deg p r + af p hp') * T
      = (excess d N lam α r p β - polyTwo a deg p r * T
          - ∑ A : Finset (Torus d N), polyTwo (γ A) deg p r * reachProb d N lam α r p β A)
        + ((∫ ω, localSum H L (cp p) (proc H β ω) ∂(torusLaw d N lam α r p)) - af p hp' * T)
        + ∫ ω, farSets H L (cp p) (proc H β ω) ∂(torusLaw d N lam α r p) := by
    have e : (∑ A : Finset (Torus d N), polyTwo (γ A) deg p r * reachProb d N lam α r p β A)
        = (∫ ω, localSum H L (cp p) (proc H β ω) ∂(torusLaw d N lam α r p))
          + ∫ ω, farSets H L (cp p) (proc H β ω) ∂(torusLaw d N lam α r p) := hQsum
    rw [e]; ring
  have hM : |(∫ ω, localSum H L (cp p) (proc H β ω) ∂(torusLaw d N lam α r p)) - af p hp' * T|
      ≤ CLo * ε * B3 + CLo * (ε ^ q * T) := by
    rw [← mul_assoc CLo]; exact hloc
  have key := end_bounds (C := C) (CF := CF) hZ0 (mul_nonneg (pow_nonneg hε.le q) hT) hB3 hcR.le
    hCR.le (hbstar p hp').1 (hbstar p hp').2 hb₀1 hεb
    (le_of_eq_of_le (by ring) hlow) (le_of_le_of_eq hup (by ring)) hM hfar (by linarith only [hCdef, hCF, n1, n2, n3])
    (by linarith only [hCdef, n2, n3])
  rw [eX]
  refine ⟨by rw [mul_assoc]; exact key.1, fun hβ1 hp8 => ?_⟩
  rw [mul_assoc C]
  refine key.2 (le_of_le_of_eq (hZs hp8) (by ring)) ?_
  have h1 := Residual.bSum_le meas hok hH1 L β (K := fun x => P x ^ 3) (K₁ := P) (K₂ := P)
    (a := 1) (b := 0) fun z _ => by
      have := pow_le_of_le_one (hP0 z) ((hPε z).trans hε1) (n := 3) (by norm_num)
      linarith only [this]
  have h2 := HF N hNF hodd p ⟨hp.1, hp8⟩ r hr
  have h3 : 0 ≤ kZero d N lam α r p H β := by
    refine integral_nonneg fun ω => List.sum_nonneg fun x hx => ?_
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
    positivity
  subst hβ1
  rw [one_mul, zero_mul, add_zero] at h1
  rw [hB3def, ← mul_assoc]
  exact h1.trans (le_trans (le_add_of_nonneg_right h3) h2)

end Combine

/-- **`eq:combined`** from the pieces on the forest. -/
theorem CombinePiece_holds : CombinePiece := Combine.combine_of TorusStepFacts_holds

end Forest
end ArwLongrange
