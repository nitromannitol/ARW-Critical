/-
Lemma 12, the long jumps: it is rare that the exploration of level one processes `K` sites with
fewer than `m_1` long jumps among the first `K - 1`.
-/
import LongRange.LevelOne

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short
namespace LevelOneCountProof

open LevelOne

variable {d : ℕ}

/-- The number of long jumps among the first `n` of a list of categories. -/
def longs (n : ℕ) (l : List (Fin 3)) : ℕ := (l.take n).count 1

/-- The potential: `2^(-c) β^j`, with `c` the long jumps so far among the first `n` and `j` the
number of these jumps not yet made. -/
noncomputable def pot (n : ℕ) (β : ℝ) (s : MState d) : ℝ :=
  if s.root then (1 / 2 : ℝ) ^ longs n (s.out.map Prod.snd) * β ^ (n - s.out.length)
  else β ^ n

/-- The factor which the jumps made at one site contribute, when `j` jumps are still counted. -/
noncomputable def factor (j : ℕ) (β : ℝ) (l : List (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) ^ longs j l * β ^ (j - l.length)

lemma factor_nonneg {β : ℝ} (hβ : 0 ≤ β) (j : ℕ) (l : List (Fin 3)) : 0 ≤ factor j β l :=
  mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hβ _)

lemma pot_nonneg {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (s : MState d) : 0 ≤ pot n β s := by
  unfold pot
  split_ifs
  · exact mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hβ _)
  · exact pow_nonneg hβ _

/-- The means of the factor are `β^j`: each counted jump is long with a fresh coin. -/
lemma sum_factor {s ω : ℝ} (C : Measure (Fin 3)) [IsProbabilityMeasure C]
    (hC : C.real {1} = ω) (j : ℕ) :
    (s * factor j (1 - ω / 2) [] + (1 - s) * ∑ c, C.real {c} * factor j (1 - ω / 2) [c]
        = (1 - ω / 2) ^ j) ∧
    ∑ c, C.real {c} * (s * factor j (1 - ω / 2) [c]
          + (1 - s) * ∑ c', C.real {c'} * factor j (1 - ω / 2) [c, c'])
        = (1 - ω / 2) ^ j := by
  have h1 : C.real {0} + C.real {1} + C.real {2} = 1 := by
    rw [← Fin.sum_univ_three (fun c => C.real {c}), sum_measureReal_singleton, Finset.coe_univ,
      probReal_univ]
  have h2 : C.real {2} = 1 - C.real {0} - ω := by rw [← hC]; linarith
  rcases j with - | - | j <;>
    simp only [factor, longs, Fin.sum_univ_three, List.take_zero, List.take_succ_cons,
      List.take_nil, List.count_cons, List.count_nil, List.length_cons, List.length_nil,
      show ((0 : Fin 3) == 1) = false from rfl, show ((2 : Fin 3) == 1) = false from rfl,
      show ((1 : Fin 3) == 1) = true from rfl, Bool.false_eq_true, ↓reduceIte, h2, hC,
      Nat.add_zero, Nat.zero_add, Nat.zero_sub, Nat.sub_zero, pow_zero, pow_one, Nat.reduceAdd,
      Nat.reduceSubDiff, Nat.add_sub_cancel, Nat.sub_self] <;>
    constructor <;> ring

/-- The potential after a site has been read. -/
lemma pot_append (n : ℕ) (β : ℝ) (x : Site d) (γ : Bool) (k : Key) (l : List (Site d))
    (q : List (Site d × ℕ)) (used : Finset (Site d × ℕ)) (out : List ((Site d × ℕ) × Fin 3)) :
    pot n β (⟨true, l, q, used, none, out ++ emitK x γ k⟩ : MState d)
      = (1 / 2 : ℝ) ^ longs n (out.map Prod.snd)
        * factor (n - out.length) β (catsOf γ k) := by
  have hlen : (emitK x γ k).length = (catsOf γ k).length := by
    rw [← map_snd_emitK x γ k, List.length_map]
  have h1 : longs n ((out ++ emitK x γ k).map Prod.snd)
      = longs n (out.map Prod.snd) + longs (n - out.length) (catsOf γ k) := by
    rw [longs, List.map_append, List.take_append, List.count_append, map_snd_emitK,
      List.length_map]
    rfl
  have h2 : n - (out ++ emitK x γ k).length = n - out.length - (catsOf γ k).length := by
    rw [List.length_append, hlen]
    omega
  simp only [pot, ↓reduceIte, h1, h2, factor, pow_add, mul_assoc]

/-- The bound `2^(m-1) β^(K-1) ≤ e^(-Θ/16)`. -/
lemma numeric {K m : ℕ} {ω Θ : ℝ} (hK : 2 ≤ K) (hω : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hm : m = ⌈(K : ℝ) * ω / 4⌉₊) (hΘ : Θ ≤ K * ω) :
    2 ^ (m - 1) * (1 - ω / 2) ^ (K - 1) ≤ Real.exp (-(Θ / 16)) := by
  have hKω : 0 ≤ (K : ℝ) * ω := mul_nonneg (Nat.cast_nonneg _) hω
  have hm1 : (((m - 1 : ℕ)) : ℝ) ≤ K * ω / 4 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h]
      simp only [Nat.zero_sub, Nat.cast_zero]
      positivity
    · have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ K * ω / 4 by positivity)
      rw [← hm] at this
      rw [Nat.cast_sub h, Nat.cast_one]
      linarith
  have hβ : (1 - ω / 2) ^ (K - 1) ≤ Real.exp (-(ω / 2) * ((K - 1 : ℕ) : ℝ)) := by
    rw [mul_comm, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by linarith) ?_ _
    have := Real.add_one_le_exp (-(ω / 2))
    linarith
  have h2 : (2 : ℝ) ^ (m - 1) = Real.exp (((m - 1 : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h2]
  refine le_trans (mul_le_mul_of_nonneg_left hβ (Real.exp_pos _).le) ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hlog : Real.log 2 ≤ 7 / 10 := le_trans Real.log_two_lt_d9.le (by norm_num)
  have h3 : ((m - 1 : ℕ) : ℝ) * Real.log 2 ≤ K * ω / 4 * (7 / 10) :=
    mul_le_mul hm1 hlog (Real.log_nonneg (by norm_num)) (by positivity)
  have h4 : (K : ℝ) / 2 ≤ ((K - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have h5 : ω / 2 * ((K : ℝ) / 2) ≤ ω / 2 * ((K - 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left h4 (by linarith)
  linarith

end LevelOneCountProof

open MarkLaws LevelOne LevelOneCountProof in
theorem LevelOneCountPiece_holds : LevelOneCountPiece := by
  intro hS hP d lam c₀ C₀ α hset e sc
  have hlam : 0 < lam := hset.2.1
  have h : Probs d lam sc := probs_of_split hS hset
  have H := hS d lam c₀ C₀ α hset 1 le_rfl
  obtain ⟨_, _, _, _, _, _, _, _, hw, hpw, _, _, _, _, hΘ⟩ := H
  change 0 ≤ omegaN d sc 1 at hw
  change pN d sc 1 + omegaN d sc 1 < 1 at hpw
  change bigTheta d lam c₀ α * (2 : ℝ) ^ ((((1 : ℕ) : ℝ) - 1) / 2)
    ≤ (kn sc 1 : ℝ) * omegaN d sc 1 at hΘ
  obtain ⟨hK2, _, _⟩ := bigK_facts hset
  change 2 ≤ sc.K at hK2
  have hexp : Real.exp (-(bigTheta d lam c₀ α / 16)) ≤ 3 * aOf lam / 8 :=
    hset.2.2.2.2.2.2.2.2.2.2.2.1
  have hs0 := sOf_nonneg hlam
  have hs1 := sOf_lt_one hlam
  obtain ⟨hr0, hr1⟩ := rOf_mem hlam
  have := h.catP 0
  have := h.vP 0
  have := h.coinR
  have := h.marks
  set ω := omegaN d sc 1 with hω
  set β := 1 - ω / 2 with hβ
  set n := sc.K - 1 with hn
  have hp0 : 0 ≤ pN d sc 1 := measureReal_nonneg
  have hω1 : ω ≤ 1 := by linarith
  have hβ0 : 0 ≤ β := by
    rw [hβ]
    linarith
  have hC : (catLaw d sc 1).real {1} = ω := (cat_real hw hpw.le).2.1
  -- the mean over the instructions of a site
  have hcats : ∀ (j : ℕ) (γ : Bool),
      ∫⁻ w, ENNReal.ofReal (factor j β (catsOf γ (keyOf w)))
          ∂Measure.infinitePi (fun _ : ℕ => (coin (sOf lam)).prod (catLaw d sc 1))
        = ENNReal.ofReal (β ^ j) := by
    intro j γ
    rw [lintegral_cats hs0 hs1 (catLaw d sc 1) γ (factor j β) (factor_nonneg hβ0 j)]
    have hsum := sum_factor (s := sOf lam) (catLaw d sc 1) hC j
    congr 1
    cases γ
    · simpa only [Bool.false_eq_true, ↓reduceIte] using hsum.1
    · simpa only [↓reduceIte] using hsum.2
  have hsite : ∀ j : ℕ, ∫⁻ v, ENNReal.ofReal (factor j β (catsOf v.1 (keyOf v.2)))
      ∂siteLaw d lam sc = ENNReal.ofReal (β ^ j) := by
    intro j
    rw [lintegral_site hr0 hr1 hs0 hs1
      (fun γ k => ENNReal.ofReal (factor j β (catsOf γ k))), hcats, hcats, ← add_mul,
      ← ENNReal.ofReal_add hr0 (sub_nonneg.2 hr1), add_sub_cancel, ENNReal.ofReal_one, one_mul]
  have hentr : ∫⁻ v, ENNReal.ofReal (factor n β (catsOf false (keyOf v.2))) ∂siteLaw d lam sc
      = ENNReal.ofReal (β ^ n) := by
    rw [lintegral_entrance hr0 hr1 hs0 hs1
      (fun k => ENNReal.ofReal (factor n β (catsOf false k))), hcats]
  -- the potential does not increase
  have hΦ : ∀ (s : MState d) i, next e sc.K s = some i →
      ∫⁻ v, ENNReal.ofReal (pot n β (move s i v)) ∂coordLaw d lam sc i
        ≤ ENNReal.ofReal (pot n β s) := by
    intro s i hi
    have hask : ask e sc.K s = some i := (Option.filter_eq_some_iff.1 hi).1
    unfold ask at hask
    by_cases hroot : s.root = true
    swap
    · rw [ite_eq_right hroot, Option.some.injEq] at hask
      subst hask
      have hs : pot n β s = β ^ n := by rw [pot, ite_eq_right hroot]
      rw [hs, ← hentr]
      refine le_of_eq (lintegral_congr fun v => ?_)
      change ENNReal.ofReal (pot n β (siteK s e (v : SiteVal).1 (keyOf (v : SiteVal).2))) = _
      have := pot_append n β e false (keyOf (v : SiteVal).2) (e :: s.done)
        (locals (emitK e false (keyOf (v : SiteVal).2))) s.used []
      rw [List.nil_append] at this
      rw [siteK, ite_eq_right hroot, this]
      simp [longs]
    rw [ite_eq_left hroot] at hask
    cases hpend : s.pend with
    | some x =>
      rw [hpend] at hask
      simp only [Option.some.injEq] at hask
      subst hask
      have hs : pot n β s
          = (1 / 2 : ℝ) ^ longs n (s.out.map Prod.snd) * β ^ (n - s.out.length) := by
        rw [pot, ite_eq_left hroot]
      have h12 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ longs n (s.out.map Prod.snd) := pow_nonneg (by norm_num) _
      rw [hs, ENNReal.ofReal_mul h12, ← hsite, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      change _ ≤ ∫⁻ v, _ ∂siteLaw d lam sc
      refine le_of_eq (lintegral_congr fun v => ?_)
      change ENNReal.ofReal (pot n β (siteK s x (v : SiteVal).1 (keyOf (v : SiteVal).2))) = _
      rw [siteK, ite_eq_left hroot, pot_append, ENNReal.ofReal_mul h12]
    | none =>
      rw [hpend] at hask
      simp only at hask
      split_ifs at hask with hK
      obtain ⟨q, _, rfl⟩ := Option.map_eq_some_iff.1 hask
      change ∫⁻ _ : Site d, ENNReal.ofReal (pot n β s) ∂vLaw d sc 1 ≤ _
      rw [lintegral_const, measure_univ, mul_one]
  -- the final state
  set m₁ := mOut d sc 1 with hm₁
  have hA : ∀ ξ ∈ Short1 sc e, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m₁ - 1))
      ≤ ENNReal.ofReal (pot n β ((LevelOne.run e sc.K (coords ξ))^[4 * sc.K + 3] LevelOne.init)) := by
    intro ξ hξ
    obtain ⟨hfull, hfew⟩ := hξ
    obtain ⟨m, hm, hR, hI, _⟩ := sim sc (by omega) ξ e
    have hdone : m.done.length = sc.K := by rw [← hR.done, hfull]
    have hout : n ≤ m.out.length := by
      have := hI.reached
      have := hI.popped
      omega
    have hcount : longs n (m.out.map Prod.snd) = (long1 sc ξ (run1 sc ξ e)).length := by
      rw [longs, long1, hR.out, ← hn, ← List.map_take, ← List.map_take,
        ← List.countP_eq_length_filter, List.count_eq_countP, List.countP_map, List.countP_map]
      refine List.countP_congr fun p hp => ?_
      simp [hR.cats p (List.mem_of_mem_take hp)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hm, pot, ite_eq_left hR.root, Nat.sub_eq_zero_of_le hout, pow_zero, mul_one, hcount]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    change (long1 sc ξ (run1 sc ξ e)).length < m₁ at hfew
    omega
  have key := marks_le hP h e sc.K (4 * sc.K + 3) (fun s => ENNReal.ofReal (pot n β s))
    hΦ _ _ hA
  have hinit : pot n β (LevelOne.init : MState d) = β ^ n := by simp [pot, LevelOne.init]
  rw [hinit] at key
  have hreal : (1 / 2 : ℝ) ^ (m₁ - 1) * (marksLaw d lam sc).real (Short1 sc e) ≤ β ^ n := by
    have := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hβ0 n) key
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by norm_num) _)] at this
  have hbound : (marksLaw d lam sc).real (Short1 sc e) ≤ 2 ^ (m₁ - 1) * β ^ n := by
    have := mul_le_mul_of_nonneg_left hreal (show (0 : ℝ) ≤ 2 ^ (m₁ - 1) by positivity)
    rwa [← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, one_mul] at this
  have hΘ' : bigTheta d lam c₀ α ≤ (sc.K : ℝ) * ω := by
    have e1 : (kn sc 1 : ℝ) = sc.K := by simp [kn]
    rw [e1] at hΘ
    simpa using hΘ
  have hm₁' : m₁ = ⌈(sc.K : ℝ) * ω / 4⌉₊ := by
    rw [hm₁, hω]
    rfl
  exact hbound.trans ((numeric hK2 hw hω1 hm₁' hΘ').trans hexp)

end Short
end ArwLongrange
