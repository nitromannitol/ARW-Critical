import LongRange.Seed.ProjectPairFresh

/-!
# The law of the two child columns, up to `O(δ)` (lines 150-153)
-/

open MeasureTheory ArwMonotonicity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB
namespace ProjectPair

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {𝕜 : Type} [RCLike 𝕜]
  {P : G → ℝ} {δ s : ℝ} {r p : 𝕜}

lemma rootAvg_two (s : ℝ) (r p c : 𝕜) :
    rootAvg s r p (fun _ k => if (k : ℕ) = 2 then c else 0)
      = r * (1 - (s : 𝕜)) * p ^ 2 * c := by
  simp [rootAvg, oldSum, emitSum, bern, binw, Fin.sum_univ_three]
  ring

lemma rootAvg_sub (s : ℝ) (r p : 𝕜) (f g : Bool → Fin 3 → 𝕜) :
    rootAvg s r p (fun b k => f b k - g b k) = rootAvg s r p f - rootAvg s r p g :=
  cellVal_sub s r p none (G := ℤ) (fun c => f c.bit c.kids) (fun c => g c.bit c.kids) 0

/-- Looking back costs `O(δ)` in `ν`. -/
lemma nu_sub_fresh {s r p : ℝ} (hP : IsStepLaw P δ) (H : Small s r p) (f : TState G h → ℝ)
    {B : ℝ} (hf : Bdd B f) :
    |nu P s r p f - RankMean.freshNu P s r p f|
      ≤ 4320 * ((2 ^ h : ℕ) * (2 ^ h : ℕ) * δ * (2 * (4320 ^ (2 ^ h) * B))) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf fun _ => blank)
  have hδ : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
  set n := 2 ^ h with hn
  set l := List.range' 2 (n - 2) with hl
  have len : l.length ≤ n := by simp [l]
  have hm : ∀ m ∈ l, m ≤ n := fun m hm => by
    simp only [l, List.mem_range'_1] at hm
    omega
  have key : ∀ b k, ‖visits P s r p l (fun T => f fun i => T i) (RankMean.rootState b k)
      - freshVisits P s r p l (fun T => f fun i => T i) (RankMean.rootState b k)‖
        ≤ n * n * δ * (2 * (4320 ^ n * B)) := fun b k => by
    refine (visits_sub_fresh hP H n l hm (fun _ => hf _) _).trans ?_
    have a : (l.length : ℝ) ≤ n := by exact_mod_cast len
    have c : (4320 : ℝ) ^ l.length ≤ 4320 ^ n := pow_le_pow_right₀ (by norm_num) len
    gcongr
  have e : nu P s r p f - RankMean.freshNu P s r p f = rootAvg s r p fun b k =>
      visits P s r p l (fun T => f fun i => T i) (RankMean.rootState b k)
        - freshVisits P s r p l (fun T => f fun i => T i) (RankMean.rootState b k) := by
    rw [rootAvg_sub]
    rfl
  rw [e, ← Real.norm_eq_abs]
  exact norm_rootAvg H key

lemma nu_pairW (h : ℕ) (hh : 1 ≤ h) : ∃ C : ℝ, 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Set.Icc (0 : ℝ) 1,
        |nu (h := h) P s r p (pairOp (h := h) P s r p Wfun Wfun)
            - r * (1 - s) * p ^ 2 * nu P s r p (Wfun (G := G) (h := h)) ^ 2| ≤ C * δ := by
  set n := 2 ^ h with hn
  set A : ℝ := 2 ^ (h + 1) with hA
  set K : ℝ := 4320 ^ n with hK
  set E : ℝ := n * (2 * n) * (2 * (K * (A * A))) with hE
  set E' : ℝ := n * n * (2 * (K * A)) with hE'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.two_pow_pos h
  have hA0 : 0 < A := by positivity
  have hK0 : 0 < K := by positivity
  refine ⟨4320 * (n * n * (2 * (K * (K * (A * A))))) + 4320 * (K * E)
      + (4320 * E') * (2 * (4320 * (K * A))), by positivity, ?_⟩
  intro G _ _ P δ hP s hs r hr p hp
  have hδ : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
  have H : Small s r p := by
    refine ⟨hs, ?_, ?_⟩ <;> rw [Real.norm_eq_abs, abs_le]
    exacts [⟨by linarith [hr.1], by linarith [hr.2]⟩, ⟨by linarith [hp.1], by linarith [hp.2]⟩]
  have hW : Bdd A (Wfun (𝕜 := ℝ) (G := G) (h := h)) := fun t => by
    have := frontier_le_two_pow t
    rw [Wfun, Real.norm_natCast, hA, pow_succ]
    exact_mod_cast this
  set F : (ℕ → TCell G) → ℝ := fun T => if ((T 1).kids : ℕ) = 2 then
    Wfun (childState h T 0) * Wfun (childState h T 1) else 0 with hF
  have hFb : ∀ T, ‖F T‖ ≤ A * A := by
    intro T
    simp only [F]
    split_ifs
    · rw [norm_mul]
      exact mul_le_mul (hW _) (hW _) (norm_nonneg _) hA0.le
    · rw [norm_zero]
      positivity
  set top := List.range' n n with htop
  set low := List.range' 2 (n - 2) with hlow
  have lenT : top.length = n := by simp [top]
  have lenL : low.length ≤ n := by simp [low]
  have h2n : 2 ≤ n := Nat.le_self_pow (by omega) 2
  -- the pair operator, against the same without lookback
  set Bf : TState G h → ℝ := fun t => freshVisits P s r p top F t.tree with hBf
  have BfB : Bdd (K * (A * A)) Bf := fun t => by
    have := norm_freshVisits hP H top hFb t.tree
    rwa [lenT] at this
  have PfB : Bdd (K * (A * A)) (pairOp (h := h) P s r p Wfun Wfun) := fun t => by
    have := norm_visits hP H top hFb t.tree
    rwa [lenT] at this
  have PB : ∀ t : TState G h, ‖pairOp (h := h) P s r p Wfun Wfun t - Bf t‖ ≤ E * δ := by
    intro t
    have hm : ∀ m ∈ top, m ≤ 2 * n := fun m hm => by
      simp only [top, List.mem_range'_1] at hm
      omega
    have := visits_sub_fresh hP H (2 * n) top hm hFb t.tree
    rw [lenT] at this
    refine this.trans_eq ?_
    rw [hE]
    push_cast
    ring
  have eB : RankMean.freshNu P s r p Bf
      = r * (1 - s) * p ^ 2 * RankMean.freshNu P s r p (Wfun (G := G) (h := h)) ^ 2 := by
    have hl : List.range' 2 (2 ^ (h + 1) - 2) = low ++ top := by
      have := List.range'_append_1 (s := 2) (m := n - 2) (n := n)
      rw [show 2 + (n - 2) = n by omega] at this
      rw [this]
      congr 1
      rw [pow_succ]
      omega
    have e : ∀ b k, freshVisits P s r p low (fun T => Bf fun i => T i) (RankMean.rootState b k)
        = if (k : ℕ) = 2 then RankMean.freshNu P s r p (Wfun (G := G) (h := h)) ^ 2 else 0 := by
      intro b k
      rw [← freshVisits_pairW hP hh b k, hl, freshVisits_append]
      refine freshVisits_congr _ _ fun T hT => ?_
      refine congrArg (freshVisits P s r p top F) (funext (g := T) fun i => ?_)
      rw [TState.tree]
      split_ifs with hi
      · rfl
      have h1 : i ∉ low := by
        simp only [low, List.mem_range'_1]
        omega
      rw [hT i h1, RankMean.rootState, Function.update_of_ne (by omega)]
    have two := rootAvg_two (𝕜 := ℝ) s r p (RankMean.freshNu P s r p (Wfun (G := G) (h := h)) ^ 2)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at two
    rw [← two, RankMean.freshNu]
    exact congrArg _ (funext₂ e)
  have h1 := nu_sub_fresh hP H _ PfB
  have h2 : |RankMean.freshNu P s r p (pairOp (h := h) P s r p Wfun Wfun) - RankMean.freshNu P s r p Bf|
      ≤ 4320 * (K * (E * δ)) := by
    have d : ∀ b k, ‖freshVisits P s r p low
          (fun T => pairOp (h := h) P s r p Wfun Wfun fun i => T i) (RankMean.rootState b k)
        - freshVisits P s r p low (fun T => Bf fun i => T i) (RankMean.rootState b k)‖
          ≤ K * (E * δ) := fun b k => by
      have hsub := freshVisits_sub hP H low
        (g := fun T => pairOp (h := h) P s r p Wfun Wfun fun i => T i)
        (g' := fun T => Bf fun i => T i) (fun _ => PfB _) (fun _ => BfB _)
      rw [← congrFun hsub]
      refine (norm_freshVisits hP H _ (fun _ => PB _) _).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) lenL) (by positivity)
    have e : RankMean.freshNu P s r p (pairOp (h := h) P s r p Wfun Wfun) - RankMean.freshNu P s r p Bf
        = rootAvg s r p fun b k => freshVisits P s r p low
            (fun T => pairOp (h := h) P s r p Wfun Wfun fun i => T i) (RankMean.rootState b k)
          - freshVisits P s r p low (fun T => Bf fun i => T i) (RankMean.rootState b k) := by
      rw [rootAvg_sub]
      rfl
    rw [e, ← Real.norm_eq_abs]
    exact norm_rootAvg H d
  have h3 := nu_sub_fresh hP H _ hW
  -- the square
  set a := nu P s r p (Wfun (G := G) (h := h)) with ha
  set a' := RankMean.freshNu P s r p (Wfun (G := G) (h := h)) with ha'
  set c : ℝ := r * (1 - s) * p ^ 2 with hc
  have c0 : 0 ≤ c := by
    have := sub_nonneg.2 hs.2
    have := hr.1
    positivity
  have c1 : c ≤ 1 := by
    have x : r * (1 - s) ≤ 1 := by nlinarith [hs.1, hs.2, hr.1, hr.2]
    exact (mul_le_mul x (pow_le_one₀ hp.1 hp.2) (sq_nonneg p) zero_le_one).trans_eq (one_mul 1)
  have aM : |a'| ≤ 4320 * (K * A) := by
    refine norm_rootAvg H fun b k => ?_
    refine (norm_freshVisits hP H low (fun _ => hW _) _).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) lenL) hA0.le
  have aM' : |a| ≤ 4320 * (K * A) := by
    refine norm_rootAvg H fun b k => ?_
    refine (norm_visits hP H low (fun _ => hW _) _).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) lenL) hA0.le
  have h4 : |c * a' ^ 2 - c * a ^ 2| ≤ (4320 * (E' * δ)) * (2 * (4320 * (K * A))) := by
    have e : c * a' ^ 2 - c * a ^ 2 = c * ((a' - a) * (a' + a)) := by ring
    have d : |a' - a| ≤ 4320 * (E' * δ) := by
      rw [abs_sub_comm]
      refine h3.trans_eq ?_
      rw [hE']
      ring
    rw [e, abs_mul c, abs_mul (a' - a), abs_of_nonneg c0]
    refine (mul_le_of_le_one_left (by positivity) c1).trans ?_
    exact mul_le_mul d ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by positivity)
  rw [eB] at h2
  have t1 := abs_sub_le (nu P s r p (pairOp (h := h) P s r p Wfun Wfun))
    (RankMean.freshNu P s r p (pairOp (h := h) P s r p Wfun Wfun)) (c * a ^ 2)
  have t2 := abs_sub_le (RankMean.freshNu P s r p (pairOp (h := h) P s r p Wfun Wfun))
    (c * a' ^ 2) (c * a ^ 2)
  refine t1.trans ((add_le_add h1 (t2.trans (add_le_add h2 h4))).trans_eq ?_)
  ring

end ProjectPair
end StageB
end ArwLongrange
