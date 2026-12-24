/-
`ord:eq:poisson`: the system `(1 - M) V + a F = f`, `ν V = 0` has a solution which is rational and
regular at `τ = 0`.

The solution is given by the adjugate of the bordered matrix. At `τ = 0` this matrix is
invertible because `M ^ h = W ν`, `ν F = 1` and all entries of `M`, `ν` and `F` are nonnegative.
-/
import HighDimSeeded.Lower.Pieces2
import HighDimSeeded.Proofs.RationalNonneg

set_option autoImplicit false

open Filter Matrix ArwMonotonicity ArwDensity ArwThreshold
open scoped Topology

namespace ArwHighDim.Seeded.Lower

/-! ### The bordered matrix -/

/-- The matrix of `(V, a) ↦ ((1 - M) V + a F, ν V)`. -/
private def Poisson_bordered {R S : Type*} [CommRing R] [DecidableEq S] (M : Matrix S S R)
    (F ν : S → R) : Matrix (S ⊕ Unit) (S ⊕ Unit) R :=
  fromBlocks (1 - M) (of fun t _ => F t) (of fun _ t => ν t) 0

private lemma Poisson_bordered_mulVec {R S : Type*} [CommRing R] [Fintype S] [DecidableEq S]
    (M : Matrix S S R) (F ν : S → R) (x : S ⊕ Unit → R) :
    Poisson_bordered M F ν *ᵥ x = Sum.elim
      (fun t => x (.inl t) - (M *ᵥ fun t' => x (.inl t')) t + F t * x (.inr ()))
      (fun _ => ν ⬝ᵥ fun t => x (.inl t)) := by
  rw [Poisson_bordered, fromBlocks_mulVec]
  congr 1
  · funext t
    rw [sub_mulVec, one_mulVec]
    simp [mulVec, dotProduct, Function.comp_def]
  · funext u
    simp [mulVec, dotProduct, Function.comp_def]

/-- If `M ^ h` has rank one with left factor `ν`, and `ν F = 1`, the bordered matrix is
invertible. -/
private lemma Poisson_det_ne_zero {S : Type*} [Fintype S] [DecidableEq S] (M : Matrix S S ℝ)
    (F ν w : S → ℝ) (h : ℕ) (hh : 1 ≤ h) (hpow : M ^ h = vecMulVec w ν) (hνF : ν ⬝ᵥ F = 1)
    (hM : ∀ t t', 0 ≤ M t t') (hF : ∀ t, 0 ≤ F t) (hν : ∀ t, 0 ≤ ν t) :
    (Poisson_bordered M F ν).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx0, hx⟩ := exists_mulVec_eq_zero_iff.2 hdet
  rw [Poisson_bordered_mulVec] at hx
  set V : S → ℝ := fun t => x (.inl t) with hVdef
  set a : ℝ := x (.inr ()) with hadef
  have hνV : ν ⬝ᵥ V = 0 := congr_fun hx (.inr ())
  have hstep : V = M *ᵥ V - a • F := by
    funext t
    have h1 : V t - (M *ᵥ V) t + F t * a = 0 := congr_fun hx (.inl t)
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination h1
  have hiter : ∀ n : ℕ, V = M ^ n *ᵥ V - a • ∑ j ∈ Finset.range n, M ^ j *ᵥ F := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : M ^ n *ᵥ V = M ^ (n + 1) *ᵥ V - a • (M ^ n *ᵥ F) := by
        conv_lhs => rw [hstep]
        rw [mulVec_sub, mulVec_smul, mulVec_mulVec, ← pow_succ]
      conv_lhs => rw [ih, e]
      rw [Finset.sum_range_succ, smul_add]
      abel
  have hzero : M ^ h *ᵥ V = 0 := by
    rw [hpow, vecMulVec_mulVec, hνV]
    simp
  have hV : V = -(a • ∑ j ∈ Finset.range h, M ^ j *ᵥ F) := by
    conv_lhs => rw [hiter h, hzero, zero_sub]
  have hpos : ∀ j : ℕ, ∀ t, 0 ≤ (M ^ j *ᵥ F) t := by
    intro j
    induction j with
    | zero => simpa using hF
    | succ j ih =>
      intro t
      rw [pow_succ', ← mulVec_mulVec]
      exact Finset.sum_nonneg fun t' _ => mul_nonneg (hM t t') (ih t')
  have hsum : 0 < ∑ j ∈ Finset.range h, ν ⬝ᵥ (M ^ j *ᵥ F) := by
    refine Finset.sum_pos' (fun j _ => Finset.sum_nonneg fun t _ => mul_nonneg (hν t) (hpos j t))
      ⟨0, Finset.mem_range.2 hh, ?_⟩
    rw [pow_zero, one_mulVec, hνF]
    exact one_pos
  have ha : a = 0 := by
    have h1 := hνV
    rw [hV, dotProduct_neg, dotProduct_smul, dotProduct_sum, smul_eq_mul, neg_eq_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_right hsum.ne'
  apply hx0
  funext i
  cases i with
  | inl t =>
    have := congr_fun hV t
    rw [ha, zero_smul, neg_zero] at this
    exact this
  | inr u => exact ha

/-! ### Nonnegativity at `τ = 0` -/

private lemma Poisson_nonneg_zero (P : MvPolynomial (Fin 3) ℝ) (r p : ℝ) (d₀ : ℕ)
    (hP : ∀ d : ℕ, d₀ ≤ d → 0 ≤ ev P r p (tauOf d)) : 0 ≤ ev P r p 0 := by
  have htau : Tendsto tauOf atTop (𝓝 0) := by
    have h1 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
    rw [mul_zero] at h1
    refine h1.congr fun d => ?_
    unfold tauOf
    rw [one_div, one_div, mul_inv]
  have hcont : Continuous fun τ => ev P r p τ := by
    refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [continuous_const, continuous_const, continuous_id]
  exact ge_of_tendsto ((hcont.tendsto 0).comp htau)
    ((eventually_ge_atTop d₀).mono fun d hd => hP d hd)

/-! ### The solution -/

theorem PoissonPiece_holds : PoissonPiece := by
  intro hrank lam hlam h hh f
  set B := Poisson_bordered (stateMat lam h)
    (fun t : State h => MvPolynomial.C (stateFirst t)) (stateInit lam h false) with hB
  set sol : State h ⊕ Unit → MvPolynomial (Fin 3) ℝ := B.adjugate *ᵥ Sum.elim f 0 with hsol
  have hmul : B *ᵥ sol = B.det • Sum.elim f 0 := by
    rw [hsol, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  -- evaluation commutes with the construction
  have hmap : ∀ r p τ : ℝ, B.map (MvPolynomial.eval ![r, p, τ])
      = Poisson_bordered (matAt lam h r p τ) stateFirst (initAt lam h false r p τ) := by
    intro r p τ
    ext i j
    rcases i with t | u <;> rcases j with t' | u'
    · by_cases htt : t = t' <;>
        simp [hB, Poisson_bordered, matAt, ev, htt]
    · simp [hB, Poisson_bordered]
    · simp [hB, Poisson_bordered, initAt, ev]
    · simp [hB, Poisson_bordered]
  have hdet : ∀ r p τ : ℝ, ev B.det r p τ
      = (Poisson_bordered (matAt lam h r p τ) stateFirst (initAt lam h false r p τ)).det := by
    intro r p τ
    rw [ev, RingHom.map_det, RingHom.mapMatrix_apply, hmap]
  refine ⟨sol (.inr ()), B.det, fun t => sol (.inl t), fun p hp => ?_, fun r p τ hΔ => ?_⟩
  · have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
      unfold sOf
      exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
    have hnn := fun d (hd : 2 ^ (h + 1) ≤ d) =>
      RationalNonnegStmt_holds lam hlam h hh d hd (sOf lam) hs p hp
    obtain ⟨hpow, -, -, -, hνF⟩ := hrank lam hlam h hh (sOf lam) p
    rw [hdet]
    refine Poisson_det_ne_zero _ _ _ stateWidth h hh hpow hνF (fun t t' => ?_) (fun t => ?_)
      (fun t => ?_)
    · exact Poisson_nonneg_zero _ _ _ (2 ^ (h + 1)) fun d hd => (hnn d hd).1 t t'
    · unfold stateFirst
      split <;> norm_num
    · exact Poisson_nonneg_zero _ _ _ (2 ^ (h + 1)) fun d hd => (hnn d hd).2 t
  · intro a V
    have heq : Poisson_bordered (matAt lam h r p τ) stateFirst (initAt lam h false r p τ)
        *ᵥ (fun i => ev (sol i) r p τ / ev B.det r p τ)
          = fun i => ev (Sum.elim f 0 i) r p τ := by
      funext i
      have h1 := congr_arg (MvPolynomial.eval ![r, p, τ]) (congr_fun hmul i)
      rw [RingHom.map_mulVec, hmap, Pi.smul_apply, smul_eq_mul, map_mul] at h1
      have e : (fun i => ev (sol i) r p τ / ev B.det r p τ)
          = (ev B.det r p τ)⁻¹ • (MvPolynomial.eval ![r, p, τ] ∘ sol) := by
        funext j
        rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
        rfl
      rw [e, mulVec_smul, Pi.smul_apply, h1, smul_eq_mul]
      exact inv_mul_cancel_left₀ hΔ _
    rw [Poisson_bordered_mulVec] at heq
    refine ⟨fun t => ?_, ?_⟩
    · have h1 := congr_fun heq (.inl t)
      simp only [Sum.elim_inl] at h1
      rw [mul_comm a]
      exact h1
    · have h1 := congr_fun heq (.inr ())
      exact h1.trans (by simp [ev])

end ArwHighDim.Seeded.Lower
