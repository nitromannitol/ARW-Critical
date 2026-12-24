/-
The new scales along the record lengths. After dropping the finitely many levels where the record
exponent exceeds `1/40` or `Q_1 < 1`, the scales `Q*` have the record norm `d_N` as unit and
satisfy the scale hypotheses with exponents `9/20`, `11/20`, `κ = 1` and units `qOf dsize`.
The supremum in `Q*` is then finite by the bound `d_k ≤ Q_k`; the convergence of `Q*_m / d_N`
follows from that of `d_k / d_N` and compactness; the moment bound holds because the norm `d_m`
is attained, by measurability of the responses. All three premises are used.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Lengths.Statements
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Lengths

-- The next three lemmas are copied from the project module `Lengths.UnitFunStmt`.
private lemma contF : Continuous fun x : ℝ => min (x ^ (9 / 20 : ℝ)) (x ^ (11 / 20 : ℝ)) :=
  (Real.continuous_rpow_const (by norm_num)).min (Real.continuous_rpow_const (by norm_num))

private lemma pfun_self {s : ℝ} (hs : 0 < s) : Pfun s s = 1 := by
  simp [Pfun, div_self hs.ne']
/-- The profile is supermultiplicative: `P (s, t) P (t, r) ≤ P (s, r)`. -/
private lemma pfun_mul_le {s t r : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    Pfun s t * Pfun t r ≤ Pfun s r := by
  have hx : 0 ≤ s / t := (div_pos hs ht).le
  have hy : 0 ≤ t / r := (div_pos ht hr).le
  have hxy : s / r = s / t * (t / r) := by
    rw [div_mul_div_comm, mul_comm s t, mul_div_mul_left _ _ ht.ne']
  have hm : 0 ≤ min ((t / r) ^ (9 / 20 : ℝ)) ((t / r) ^ (11 / 20 : ℝ)) :=
    le_min (Real.rpow_nonneg hy _) (Real.rpow_nonneg hy _)
  unfold Pfun
  rw [hxy, Real.mul_rpow hx hy, Real.mul_rpow hx hy]
  exact le_min (mul_le_mul (min_le_left _ _) (min_le_left _ _) hm (Real.rpow_nonneg hx _))
    (mul_le_mul (min_le_right _ _) (min_le_right _ _) hm (Real.rpow_nonneg hx _))

private lemma pfun_nonneg {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) : 0 ≤ Pfun s r :=
  le_min (Real.rpow_nonneg (div_nonneg hs hr) _) (Real.rpow_nonneg (div_nonneg hs hr) _)
private lemma pfun_lo {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : Pfun s t = (s / t) ^ (11 / 20 : ℝ) :=
  min_eq_right (Real.rpow_le_rpow_of_exponent_ge (div_pos hs (hs.trans_le hst))
    ((div_le_one₀ (hs.trans_le hst)).2 hst) (by norm_num))
private lemma pfun_hi {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : Pfun t s = (t / s) ^ (9 / 20 : ℝ) :=
  min_eq_left (Real.rpow_le_rpow_of_exponent_le ((one_le_div₀ hs).2 hst) (by norm_num))

private lemma pfun_ratio {k m r : ℝ} (hk : 0 < k) (hkm : k ≤ m) (hr : 0 < r) :
    (k / m) ^ (11 / 20 : ℝ) * Pfun m r ≤ Pfun k r ∧
      Pfun k r ≤ (k / m) ^ (9 / 20 : ℝ) * Pfun m r := by
  have hm := hk.trans_le hkm
  refine ⟨by rw [← pfun_lo hk hkm]; exact pfun_mul_le hk hm hr, ?_⟩
  have h := pfun_mul_le hm hk hr
  rw [pfun_hi hk hkm] at h
  have e : (k / m) ^ (9 / 20 : ℝ) * (m / k) ^ (9 / 20 : ℝ) = 1 := by
    rw [← Real.mul_rpow (div_pos hk hm).le (div_pos hm hk).le, div_mul_div_comm, mul_comm k m,
      div_self (mul_pos hm hk).ne', Real.one_rpow]
  calc Pfun k r = (k / m) ^ (9 / 20 : ℝ) * ((m / k) ^ (9 / 20 : ℝ) * Pfun k r) := by
        rw [← mul_assoc, e, one_mul]
    _ ≤ (k / m) ^ (9 / 20 : ℝ) * Pfun m r :=
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (div_pos hk hm).le _)

private lemma pq {dz q : ℝ → ℝ} (U : UnitFn dz q) {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    Pfun l r * dz r ≤ q l := by
  have hq := U.pos r hr
  have hql := U.pos l hl
  refine (mul_le_mul_of_nonneg_left (U.dz_le r hr) (pfun_nonneg hl.le hr.le)).trans ?_
  rcases le_total r l with h | h
  · have h1 := (U.ratio r l hr h).2
    rw [div_le_iff₀ hql] at h1
    calc Pfun l r * q r ≤ (l / r) ^ (9 / 20 : ℝ) * ((r / l) ^ (9 / 20 : ℝ) * q l) :=
          mul_le_mul (min_le_left _ _) h1 hq.le (Real.rpow_nonneg (div_pos hl hr).le _)
      _ = q l := by
          rw [← mul_assoc, ← Real.mul_rpow (div_pos hl hr).le (div_pos hr hl).le,
            div_mul_div_comm, mul_comm l r, div_self (mul_pos hr hl).ne', Real.one_rpow,
            one_mul]
  · have h1 := (U.ratio l r hl h).1
    rw [le_div_iff₀ hq] at h1
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hq.le).trans h1

private lemma root_le {y A c : ℝ} (hy : 0 < y) (hA : 0 < A) (hc : 0 < c)
    (h : c ≤ A * y ^ (1 / 40 : ℝ)) : (c / A) ^ (40 : ℝ) ≤ y := by
  have h1 : c / A ≤ y ^ (1 / 40 : ℝ) := by rw [div_le_iff₀ hA, mul_comm]; exact h
  calc (c / A) ^ (40 : ℝ) ≤ (y ^ (1 / 40 : ℝ)) ^ (40 : ℝ) :=
        Real.rpow_le_rpow (div_pos hc hA).le h1 (by norm_num)
    _ = y := by rw [← Real.rpow_mul hy.le]; norm_num

private lemma dNorm_nonneg (lam : Model) (n : ℕ) : 0 ≤ dNorm lam n :=
  Real.iSup_nonneg fun _ => Real.sInf_nonneg fun _ hv => hv.1.le
private lemma unit_eq (𝓜 : Set Model) {lam : Model} {ε : ℕ → ℝ} {S : Scales} (hR : RecordScales 𝓜 lam ε S) (J : ℕ) :
    S.unit J = dNorm lam (S.n J) := by
  have hN : (S.n J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hR.n_pos J; omega)
  rw [Scales.unit, hR.Q_eq, div_self hN, Real.one_rpow, mul_one]

private lemma tail_real {s y e : ℝ} (hs : 0 ≤ s) (hy : 0 < y) (he : e ≤ 1 / 40) :
    (y ≤ 1 → Pfun s y * y ^ (1 / 2 - e) ≤ s ^ (9 / 20 : ℝ) * y ^ (1 / 40 : ℝ)) ∧
    (1 ≤ y → Pfun s y * y ^ (1 / 2 + e) ≤ s ^ (11 / 20 : ℝ) * y ^ (-(1 / 40) : ℝ)) := by
  refine ⟨fun hy1 => ?_, fun hy1 => ?_⟩
  · calc Pfun s y * y ^ (1 / 2 - e) ≤ (s / y) ^ (9 / 20 : ℝ) * y ^ (1 / 2 - e) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hy.le _)
      _ = s ^ (9 / 20 : ℝ) * y ^ (1 / 2 - e - 9 / 20) := by
          rw [Real.div_rpow hs hy.le, Real.rpow_sub hy (1 / 2 - e) (9 / 20)]; ring
      _ ≤ s ^ (9 / 20 : ℝ) * y ^ (1 / 40 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith))
            (Real.rpow_nonneg hs _)
  · calc Pfun s y * y ^ (1 / 2 + e) ≤ (s / y) ^ (11 / 20 : ℝ) * y ^ (1 / 2 + e) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hy.le _)
      _ = s ^ (11 / 20 : ℝ) * y ^ (1 / 2 + e - 11 / 20) := by
          rw [Real.div_rpow hs hy.le, Real.rpow_sub hy (1 / 2 + e) (11 / 20)]; ring
      _ ≤ s ^ (11 / 20 : ℝ) * y ^ (-(1 / 40) : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith))
            (Real.rpow_nonneg hs _)

/-- The tail estimate at a level with exponent at most `1/40`, from `d_k ≤ Q_k`. -/
private lemma tail (𝓜 : Set Model) {lam : Model} {ε : ℕ → ℝ} {S : Scales} (hR : RecordScales 𝓜 lam ε S) {J : ℕ}
    (he : ε J ≤ 1 / 40) (m k : ℕ) (hk : 1 ≤ k) :
    Pfun m k * dNorm lam k ≤ dNorm lam (S.n J) * (if k ≤ S.n J then
      ((m : ℝ) / S.n J) ^ (9 / 20 : ℝ) * ((k : ℝ) / S.n J) ^ (1 / 40 : ℝ) else
      ((m : ℝ) / S.n J) ^ (11 / 20 : ℝ) * ((k : ℝ) / S.n J) ^ (-(1 / 40) : ℝ)) := by
  have hN : (0 : ℝ) < S.n J := Nat.cast_pos.2 (hR.n_pos J)
  have hs : (0 : ℝ) ≤ (m : ℝ) / S.n J := by positivity
  have hy : (0 : ℝ) < (k : ℝ) / S.n J := div_pos (Nat.cast_pos.2 hk) hN
  have hP : Pfun m k = Pfun ((m : ℝ) / S.n J) ((k : ℝ) / S.n J) := by
    simp only [Pfun, div_div_div_cancel_right₀ hN.ne']
  have h1 : Pfun m k * dNorm lam k ≤ Pfun m k * S.Q J k :=
    mul_le_mul_of_nonneg_left (hR.d_le J k hk)
      (pfun_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg k))
  refine h1.trans ?_
  rw [hR.Q_eq, hP, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hR.d_pos J).le
  split_ifs with h
  · exact (tail_real hs hy he).1 (div_le_one_of_le₀ (Nat.cast_le.2 h) hN.le)
  · exact (tail_real hs hy he).2 ((one_le_div₀ hN).2 (Nat.cast_le.2 (not_le.1 h).le))

private lemma bdd (𝓜 : Set Model) {lam : Model} {ε : ℕ → ℝ} {S : Scales} (hR : RecordScales 𝓜 lam ε S) {J : ℕ}
    (he : ε J ≤ 1 / 40) (m : ℕ) :
    BddAbove ((fun k : ℕ => Pfun m k * dNorm lam k) '' Ici 1) := by
  refine ⟨dNorm lam (S.n J) * (((m : ℝ) / S.n J) ^ (9 / 20 : ℝ) +
    ((m : ℝ) / S.n J) ^ (11 / 20 : ℝ)), ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  have hk' : 1 ≤ k := hk
  have hN : (0 : ℝ) < S.n J := Nat.cast_pos.2 (hR.n_pos J)
  have hy : (0 : ℝ) < (k : ℝ) / S.n J := div_pos (Nat.cast_pos.2 hk') hN
  have ha : 0 ≤ ((m : ℝ) / S.n J) ^ (9 / 20 : ℝ) := by positivity
  have hb : 0 ≤ ((m : ℝ) / S.n J) ^ (11 / 20 : ℝ) := by positivity
  have hc : 0 ≤ ((k : ℝ) / S.n J) ^ (1 / 40 : ℝ) := by positivity
  have hc' : 0 ≤ ((k : ℝ) / S.n J) ^ (-(1 / 40) : ℝ) := by positivity
  refine (tail 𝓜 hR he m k hk').trans (mul_le_mul_of_nonneg_left ?_ (hR.d_pos J).le)
  split_ifs with h
  · have := Real.rpow_le_one hy.le (div_le_one_of_le₀ (Nat.cast_le.2 h) hN.le)
      (by norm_num : (0 : ℝ) ≤ 1 / 40)
    nlinarith
  · have := Real.rpow_le_one_of_one_le_of_nonpos
      ((one_le_div₀ hN).2 (Nat.cast_le.2 (not_le.1 h).le)) (by norm_num : (-(1 / 40) : ℝ) ≤ 0)
    nlinarith

private lemma first_le (𝓜 : Set Model) {lam : Model} {ε : ℕ → ℝ} {S : Scales} (hR : RecordScales 𝓜 lam ε S) {J : ℕ}
    (he : ε J ≤ 1 / 40) (hQ : 1 ≤ S.Q J 1) (m : ℕ) :
    Real.sqrt (S.Q J 1) * (m : ℝ) ^ (9 / 20 : ℝ)
      ≤ dNorm lam (S.n J) * ((m : ℝ) / S.n J) ^ (9 / 20 : ℝ) / Real.sqrt (S.Q J 1) := by
  have hN1 : (1 : ℝ) ≤ S.n J := Nat.one_le_cast.2 (hR.n_pos J)
  have hN : (0 : ℝ) < S.n J := by linarith
  have hsq : 0 < Real.sqrt (S.Q J 1) := Real.sqrt_pos.2 (by linarith)
  have h1 : (1 / (S.n J : ℝ)) ^ (1 / 2 - ε J) ≤ 1 / (S.n J : ℝ) ^ (9 / 20 : ℝ) := by
    rw [Real.div_rpow zero_le_one hN.le, Real.one_rpow]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hN _)
      (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  have hQ1 : S.Q J 1 = dNorm lam (S.n J) * (1 / (S.n J : ℝ)) ^ (1 / 2 - ε J) := by
    rw [hR.Q_eq, ite_eq_left (hR.n_pos J), Nat.cast_one]
  rw [le_div_iff₀ hsq, mul_right_comm, Real.mul_self_sqrt (by linarith), hQ1,
    Real.div_rpow (Nat.cast_nonneg m) hN.le]
  calc dNorm lam (S.n J) * (1 / (S.n J : ℝ)) ^ (1 / 2 - ε J) * (m : ℝ) ^ (9 / 20 : ℝ)
      ≤ dNorm lam (S.n J) * (1 / (S.n J : ℝ) ^ (9 / 20 : ℝ)) * (m : ℝ) ^ (9 / 20 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (hR.d_pos J).le)
          (Real.rpow_nonneg (Nat.cast_nonneg m) _)
    _ = dNorm lam (S.n J) * ((m : ℝ) ^ (9 / 20 : ℝ) / (S.n J : ℝ) ^ (9 / 20 : ℝ)) := by ring

/-- At the record length the new scale is the record norm: `Q*_N = d_N`. -/
private lemma starN (𝓜 : Set Model) {lam : Model} {ε : ℕ → ℝ} {S : Scales} (hR : RecordScales 𝓜 lam ε S) {J : ℕ}
    (he : ε J ≤ 1 / 40) (hQ : 1 ≤ S.Q J 1) : qStar lam S J (S.n J) = dNorm lam (S.n J) := by
  have hN : (0 : ℝ) < S.n J := Nat.cast_pos.2 (hR.n_pos J)
  have hd := hR.d_pos J
  have hT : sSup ((fun k : ℕ => Pfun (S.n J) k * dNorm lam k) '' Ici 1)
      = dNorm lam (S.n J) := by
    refine le_antisymm (csSup_le (nonempty_Ici.image _) ?_) ?_
    · rintro _ ⟨k, hk, rfl⟩
      have hk' : 1 ≤ k := hk
      refine (tail 𝓜 hR he _ k hk').trans ?_
      rw [div_self hN.ne', Real.one_rpow, Real.one_rpow, one_mul, one_mul]
      have hy : (0 : ℝ) < (k : ℝ) / S.n J := div_pos (Nat.cast_pos.2 hk') hN
      refine mul_le_of_le_one_right hd.le ?_
      split_ifs with h
      · exact Real.rpow_le_one hy.le (div_le_one_of_le₀ (Nat.cast_le.2 h) hN.le) (by norm_num)
      · exact Real.rpow_le_one_of_one_le_of_nonpos
          ((one_le_div₀ hN).2 (Nat.cast_le.2 (not_le.1 h).le)) (by norm_num)
    · have h : Pfun (S.n J) (S.n J) * dNorm lam (S.n J) ≤ _ :=
        le_csSup (bdd 𝓜 hR he (S.n J)) (mem_image_of_mem _ (hR.n_pos J))
      rwa [pfun_self hN, one_mul] at h
  have h1 := first_le 𝓜 hR he hQ (S.n J)
  rw [div_self hN.ne', Real.one_rpow, mul_one] at h1
  rw [qStar, hT]
  exact max_eq_right (h1.trans (div_le_self hd.le (Real.one_le_sqrt.2 hQ)))

private lemma qpos {lam : Model} {S : Scales} {J m : ℕ} (hQ : 1 ≤ S.Q J 1) (hm : 1 ≤ m) :
    0 < qStar lam S J m :=
  lt_of_lt_of_le (mul_pos (Real.sqrt_pos.2 (by linarith))
    (Real.rpow_pos_of_pos (Nat.cast_pos.2 hm) _)) (le_max_left _ _)

private lemma geD (𝓜 : Set Model) {lam : Model} {ε : ℕ → ℝ} {S : Scales} (hR : RecordScales 𝓜 lam ε S) {J : ℕ}
    (he : ε J ≤ 1 / 40) {m : ℕ} (hm : 1 ≤ m) : dNorm lam m ≤ qStar lam S J m := by
  have h : Pfun m m * dNorm lam m ≤ sSup ((fun k : ℕ => Pfun m k * dNorm lam k) '' Ici 1) :=
    le_csSup (bdd 𝓜 hR he m) (mem_image_of_mem _ hm)
  rw [pfun_self (Nat.cast_pos.2 hm), one_mul] at h
  exact h.trans (le_max_right _ _)

/-- The ratio bounds of `Q*`, inherited from those of `P` and of `m ^ (9/20)`. -/
private lemma ratioQ (𝓜 : Set Model) {lam : Model} {ε : ℕ → ℝ} {S : Scales} (hR : RecordScales 𝓜 lam ε S) {J : ℕ}
    (he : ε J ≤ 1 / 40) (hQ : 1 ≤ S.Q J 1) {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ((k : ℝ) / m) ^ (11 / 20 : ℝ) ≤ qStar lam S J k / qStar lam S J m ∧
      qStar lam S J k / qStar lam S J m ≤ ((k : ℝ) / m) ^ (9 / 20 : ℝ) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hkm' : (k : ℝ) ≤ m := Nat.cast_le.2 hkm
  have hm0 : (0 : ℝ) < m := hk0.trans_le hkm'
  have hx : 0 < (k : ℝ) / m := div_pos hk0 hm0
  have hc11 : 0 < ((k : ℝ) / m) ^ (11 / 20 : ℝ) := Real.rpow_pos_of_pos hx _
  have hc9 : 0 < ((k : ℝ) / m) ^ (9 / 20 : ℝ) := Real.rpow_pos_of_pos hx _
  have hc : ((k : ℝ) / m) ^ (11 / 20 : ℝ) ≤ ((k : ℝ) / m) ^ (9 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hx ((div_le_one₀ hm0).2 hkm') (by norm_num)
  have hpos : 0 < qStar lam S J m := qpos hQ (hk.trans hkm)
  have hA : Real.sqrt (S.Q J 1) * (k : ℝ) ^ (9 / 20 : ℝ)
      = ((k : ℝ) / m) ^ (9 / 20 : ℝ) * (Real.sqrt (S.Q J 1) * (m : ℝ) ^ (9 / 20 : ℝ)) := by
    rw [Real.div_rpow hk0.le hm0.le, div_mul_eq_mul_div,
      eq_div_iff (Real.rpow_pos_of_pos hm0 _).ne']
    ring
  have h1 : ((k : ℝ) / m) ^ (11 / 20 : ℝ) * sSup ((fun r : ℕ => Pfun m r * dNorm lam r) '' Ici 1)
      ≤ sSup ((fun r : ℕ => Pfun k r * dNorm lam r) '' Ici 1) := by
    rw [← le_div_iff₀' hc11]
    refine csSup_le (nonempty_Ici.image _) ?_
    rintro _ ⟨r, hr, rfl⟩
    have hr' : 0 < r := hr
    dsimp only
    rw [le_div_iff₀' hc11, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (pfun_ratio hk0 hkm' (Nat.cast_pos.2 hr')).1
      (dNorm_nonneg lam r)).trans (le_csSup (bdd 𝓜 hR he k) (mem_image_of_mem _ hr))
  have h2 : sSup ((fun r : ℕ => Pfun k r * dNorm lam r) '' Ici 1)
      ≤ ((k : ℝ) / m) ^ (9 / 20 : ℝ) *
        sSup ((fun r : ℕ => Pfun m r * dNorm lam r) '' Ici 1) := by
    refine csSup_le (nonempty_Ici.image _) ?_
    rintro _ ⟨r, hr, rfl⟩
    have hr' : 0 < r := hr
    calc Pfun k r * dNorm lam r ≤ ((k : ℝ) / m) ^ (9 / 20 : ℝ) * Pfun m r * dNorm lam r :=
          mul_le_mul_of_nonneg_right (pfun_ratio hk0 hkm' (Nat.cast_pos.2 hr')).2
            (dNorm_nonneg lam r)
      _ = ((k : ℝ) / m) ^ (9 / 20 : ℝ) * (Pfun m r * dNorm lam r) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_csSup (bdd 𝓜 hR he m) (mem_image_of_mem _ hr))
          hc9.le
  have hq : qStar lam S J k ≤ ((k : ℝ) / m) ^ (9 / 20 : ℝ) * qStar lam S J m := by
    unfold qStar; rw [hA, mul_max_of_nonneg _ _ hc9.le]; exact max_le_max le_rfl h2
  have hq' : ((k : ℝ) / m) ^ (11 / 20 : ℝ) * qStar lam S J m ≤ qStar lam S J k := by
    unfold qStar; rw [hA, mul_max_of_nonneg _ _ hc11.le]
    exact max_le_max (mul_le_mul_of_nonneg_right hc (by positivity)) h1
  exact ⟨(le_div_iff₀ hpos).2 hq', (div_le_iff₀ hpos).2 hq⟩

/-- The exponential moment at any `v ≥ d_m`, by monotone convergence. -/
private lemma moment_le (𝓜 : Set Model) {lam : Model} {S : Scales} (hS : ScaleHyp 𝓜 lam (3 / 8) (5 / 8) 1 Real.sqrt S)
    (hmeas : ∀ (θ : ℝ) (m : ℕ), Measurable fun ω => errZero lam θ ω m) {m : ℕ} (hm : 1 ≤ m)
    {v : ℝ} (hv : dNorm lam m ≤ v) (hv0 : 0 < v) (θ : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (errZero lam θ ω m / v)) ∂lawLeft lam ≤ 2 := by
  have hX : ∀ ω, 0 ≤ errZero lam θ ω m := fun ω => le_max_of_le_left (abs_nonneg _)
  have hQ := hS.pos 0 m hm
  have hbdd : BddAbove (Set.range fun θ' : ℝ =>
      normExp (lawLeft lam) fun ω => errZero lam θ' ω m) := ⟨S.Q 0 m, by
    rintro _ ⟨θ', rfl⟩; exact csInf_le ⟨0, fun _ hw => hw.1.le⟩ ⟨hQ, hS.moment 0 m hm θ'⟩⟩
  have hle := (le_ciSup hbdd θ).trans hv
  have hstep : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (Real.exp (errZero lam θ ω m /
      (v + 1 / ((n : ℝ) + 1)))) ∂lawLeft lam ≤ 2 := fun n => by
    have hlt : normExp (lawLeft lam) (fun ω => errZero lam θ ω m) < v + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨w, ⟨hw0, hw⟩, hwlt⟩ := exists_lt_of_csInf_lt (s := {w : ℝ | 0 < w ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (errZero lam θ ω m / w)) ∂lawLeft lam ≤ 2})
      ⟨S.Q 0 m, hQ, hS.moment 0 m hm θ⟩ hlt
    refine le_trans (lintegral_mono fun ω => ?_) hw
    exact ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (div_le_div_of_nonneg_left (hX ω) hw0 hwlt.le))
  have hlim : ∀ ω, Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (errZero lam θ ω m /
      (v + 1 / ((n : ℝ) + 1))))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (errZero lam θ ω m / v)))) := fun ω => by
    have h1 : Tendsto (fun n : ℕ => v + 1 / ((n : ℝ) + 1)) atTop (𝓝 v) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ENNReal.tendsto_ofReal
      ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.div h1 hv0.ne'))
  have hmono : Monotone fun n : ℕ => fun ω =>
      ENNReal.ofReal (Real.exp (errZero lam θ ω m / (v + 1 / ((n : ℝ) + 1)))) :=
      fun n n' hnn' ω => by
    have : (n : ℝ) ≤ n' := Nat.cast_le.2 hnn'
    have h0 : (0 : ℝ) < 1 / ((n' : ℝ) + 1) := by positivity
    refine ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (div_le_div_of_nonneg_left (hX ω) (by linarith) ?_))
    gcongr
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (errZero lam θ ω m / v)) ∂lawLeft lam
      = ∫⁻ ω, ⨆ n : ℕ, ENNReal.ofReal (Real.exp (errZero lam θ ω m /
          (v + 1 / ((n : ℝ) + 1)))) ∂lawLeft lam :=
        lintegral_congr fun ω => (iSup_eq_of_tendsto (fun _ _ h => hmono h ω) (hlim ω)).symm
    _ = ⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal (Real.exp (errZero lam θ ω m /
          (v + 1 / ((n : ℝ) + 1)))) ∂lawLeft lam :=
        lintegral_iSup (fun _ => ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp ((hmeas θ m).div_const _))) hmono
    _ ≤ 2 := iSup_le hstep

/-- A sequence of lengths along a subsequence, with ratios tending to `r`, extends to all. -/
private lemma fill {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {k : ℕ → ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hk : Tendsto (fun i => (k i : ℝ) / N (σ i)) atTop (𝓝 r)) :
    ∃ m : ℕ → ℕ, (∀ i, m (σ i) = k i) ∧ Tendsto (fun j => (m j : ℝ) / N j) atTop (𝓝 r) := by
  classical
  let m : ℕ → ℕ := fun j => if h : ∃ i, σ i = j then k (Nat.find h) else ⌈r * N j⌉₊
  have hm : ∀ i, m (σ i) = k i := fun i => by
    have h : ∃ i', σ i' = σ i := ⟨i, rfl⟩
    rw [show m (σ i) = k (Nat.find h) from dite_eq_left h, hσ.injective (Nat.find_spec h)]
  have hc : Tendsto (fun j => (⌈r * N j⌉₊ : ℝ) / N j) atTop (𝓝 r) :=
    (tendsto_nat_ceil_mul_div_atTop hr).comp (tendsto_natCast_atTop_atTop.comp hN)
  refine ⟨m, hm, ?_⟩
  rw [Metric.tendsto_atTop] at hk hc ⊢
  intro e he
  obtain ⟨I, hI⟩ := hk e he
  obtain ⟨J, hJ⟩ := hc e he
  refine ⟨max (σ I) J, fun j hj => ?_⟩
  by_cases h : ∃ i, σ i = j
  · obtain ⟨i, rfl⟩ := h
    rw [hm i]; exact hI i (hσ.le_iff_le.1 (le_of_max_le_left hj))
  · rw [show m j = ⌈r * N j⌉₊ from dite_eq_right h]; exact hJ j (le_of_max_le_right hj)

/-- Along a subsequence of levels, `P (m, k) d_k / d_N → P (l, r) dsize r`. -/
private lemma prodConv {Ω : Type} [MeasurableSpace Ω] {lam : Model} {S : Scales} {φ : ℕ → ℕ}
    {P : Measure Ω} {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {dz : ℝ → ℝ}
    (hd : IsDsize lam S φ P F G dz) (hN : Tendsto (fun j => S.n (φ j)) atTop atTop)
    (hN1 : ∀ j, 1 ≤ S.n j) {σ : ℕ → ℕ} (hσ : StrictMono σ) {m k : ℕ → ℕ} {l r : ℝ}
    (hr : 0 < r) (hm : Tendsto (fun i => (m i : ℝ) / S.n (φ (σ i))) atTop (𝓝 l))
    (hk : Tendsto (fun i => (k i : ℝ) / S.n (φ (σ i))) atTop (𝓝 r)) :
    Tendsto (fun i => Pfun (m i) (k i) * dNorm lam (k i) / S.unit (φ (σ i))) atTop
      (𝓝 (Pfun l r * dz r)) := by
  have h1 : Tendsto (fun i => Pfun (m i) (k i)) atTop (𝓝 (Pfun l r)) := by
    refine ((contF.tendsto (l / r)).comp (hm.div hk hr.ne')).congr fun i => ?_
    have hN0 : (S.n (φ (σ i)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (by have := hN1 (φ (σ i)); omega)
    simp only [Function.comp_apply, Pi.div_apply, Pfun, div_div_div_cancel_right₀ hN0]
  obtain ⟨m', hm', hmt⟩ := fill (N := fun j => S.n (φ j)) hN hσ hr.le hk
  have h2 := (hd.conv m' r hr hmt).comp hσ.tendsto_atTop
  simp only [Function.comp_def, hm'] at h2
  simpa only [mul_div_assoc] using h1.mul h2

/-- The convergence field of the new scales: `Q*_m / d_N → q l` when `m / N → l > 0`. -/
private lemma convQ (𝓜 : Set Model) {Ω : Type} [MeasurableSpace Ω] {lam : Model} {ε : ℕ → ℝ} {S : Scales}
    (hR : RecordScales 𝓜 lam ε S) {φ : ℕ → ℕ} (hφ : StrictMono φ) {P : Measure Ω}
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {dz : ℝ → ℝ} (hd : IsDsize lam S φ P F G dz)
    (U : UnitFn dz (qOf dz)) {ρ : ℕ → ℕ} (hρ : StrictMono ρ)
    (hlev : ∀ i, ε (φ (ρ i)) ≤ 1 / 40 ∧ 1 ≤ S.Q (φ (ρ i)) 1) (m : ℕ → ℕ) {l : ℝ} (hl : 0 < l)
    (hm : Tendsto (fun j => (m j : ℝ) / S.n (φ (ρ j))) atTop (𝓝 l)) :
    Tendsto (fun j => qStar lam S (φ (ρ j)) (m j) / S.unit (φ (ρ j))) atTop
      (𝓝 (qOf dz l)) := by
  have hNt : Tendsto (fun j => S.n (φ j)) atTop atTop := hR.n_top.comp hφ.tendsto_atTop
  have hu : ∀ j, 0 < S.unit j := fun j => by rw [unit_eq 𝓜 hR]; exact hR.d_pos j
  have hql : 0 < qOf dz l := U.pos l hl
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · -- Lower bound: the supremum defining `q l` is attained at some `r0`.
    obtain ⟨r0, hr0, hdr0, hq0⟩ := U.attain l hl
    have hk : Tendsto (fun j => (⌈r0 * S.n (φ (ρ j))⌉₊ : ℝ) / S.n (φ (ρ j))) atTop (𝓝 r0) :=
      (tendsto_nat_ceil_mul_div_atTop hr0.le).comp
        (tendsto_natCast_atTop_atTop.comp (hNt.comp hρ.tendsto_atTop))
    have hlim := prodConv (σ := ρ) (m := m) (k := fun j => ⌈r0 * S.n (φ (ρ j))⌉₊)
      hd hNt hR.n_pos hρ hr0 hm hk
    rw [hdr0, ← hq0] at hlim
    filter_upwards [hlim.eventually (lt_mem_nhds hc)] with j hj
    have hk1 : 1 ≤ ⌈r0 * S.n (φ (ρ j))⌉₊ :=
      Nat.ceil_pos.2 (mul_pos hr0 (Nat.cast_pos.2 (hR.n_pos _)))
    refine hj.trans_le (div_le_div_of_nonneg_right ?_ (hu _).le)
    exact (le_csSup (bdd 𝓜 hR (hlev j).1 (m j)) (mem_image_of_mem _ hk1)).trans (le_max_right _ _)
  · -- Upper bound.
    obtain ⟨c', hc1, hc2⟩ := exists_between hc
    have hc0 : 0 < c' := hql.trans hc1
    have hQt : Tendsto (fun j => S.Q (φ (ρ j)) 1) atTop atTop :=
      hR.low_top.comp (hφ.comp hρ).tendsto_atTop
    have ht : Tendsto (fun j => ((m j : ℝ) / S.n (φ (ρ j))) ^ (9 / 20 : ℝ) *
        (Real.sqrt (S.Q (φ (ρ j)) 1))⁻¹) atTop (𝓝 (l ^ (9 / 20 : ℝ) * 0)) :=
      (hm.rpow_const (Or.inr (by norm_num))).mul
        (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hQt))
    rw [mul_zero] at ht
    -- The products stay below `c'`, by compactness of the window and the tail estimate.
    have hsec : ∀ᶠ j in atTop, ∀ k : ℕ, 1 ≤ k →
        Pfun (m j) k * dNorm lam k / S.unit (φ (ρ j)) < c' := by
      by_contra hne
      have hm2 : ∀ᶠ j in atTop, (m j : ℝ) / S.n (φ (ρ j)) ≤ 2 * l :=
        hm.eventually (ge_mem_nhds (by linarith))
      obtain ⟨σ, hσ, hbad⟩ :=
        extraction_of_frequently_atTop ((not_eventually.1 hne).and_eventually hm2)
      have hbad' : ∀ i, ∃ k : ℕ, 1 ≤ k ∧
          c' ≤ Pfun (m (σ i)) k * dNorm lam k / S.unit (φ (ρ (σ i))) := fun i => by
        have h := (hbad i).1; push Not at h; exact h
      choose k hk1 hkc using hbad'
      obtain ⟨A, hAe⟩ : ∃ A : ℝ, A = max ((2 * l) ^ (9 / 20 : ℝ)) ((2 * l) ^ (11 / 20 : ℝ)) :=
        ⟨_, rfl⟩
      have hA9 : (2 * l) ^ (9 / 20 : ℝ) ≤ A := hAe ▸ le_max_left _ _
      have hA11 : (2 * l) ^ (11 / 20 : ℝ) ≤ A := hAe ▸ le_max_right _ _
      have hA : 0 < A := (Real.rpow_pos_of_pos (by linarith) _).trans_le hA9
      have hδ : 0 < (c' / A) ^ (40 : ℝ) := Real.rpow_pos_of_pos (div_pos hc0 hA) _
      have hwin : ∀ i, (k i : ℝ) / S.n (φ (ρ (σ i))) ∈
          Icc (min ((c' / A) ^ (40 : ℝ)) 1) (max ((c' / A) ^ (40 : ℝ))⁻¹ 1) := by
        intro i
        have hN : (0 : ℝ) < S.n (φ (ρ (σ i))) := Nat.cast_pos.2 (hR.n_pos _)
        have hy : (0 : ℝ) < (k i : ℝ) / S.n (φ (ρ (σ i))) :=
          div_pos (Nat.cast_pos.2 (hk1 i)) hN
        have hs0 : (0 : ℝ) ≤ (m (σ i) : ℝ) / S.n (φ (ρ (σ i))) := by positivity
        have hs2 := (hbad i).2
        have h1 := (le_div_iff₀ (hu _)).1 (hkc i)
        have ht := tail 𝓜 hR (hlev (σ i)).1 (m (σ i)) (k i) (hk1 i)
        rw [← unit_eq 𝓜 hR (φ (ρ (σ i)))] at ht
        have h2 := le_of_mul_le_mul_right (h1.trans (ht.trans_eq (mul_comm _ _))) (hu _)
        split_ifs at h2 with hkN
        · have h3 : c' ≤ A * ((k i : ℝ) / S.n (φ (ρ (σ i)))) ^ (1 / 40 : ℝ) :=
            h2.trans (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow hs0 hs2
              (by norm_num)).trans hA9) (by positivity))
          exact ⟨(min_le_left _ _).trans (root_le hy hA hc0 h3),
            (div_le_one_of_le₀ (Nat.cast_le.2 hkN) hN.le).trans (le_max_right _ _)⟩
        · have h3 : c' ≤ A * ((k i : ℝ) / S.n (φ (ρ (σ i))))⁻¹ ^ (1 / 40 : ℝ) := by
            rw [Real.inv_rpow hy.le, ← Real.rpow_neg hy.le]
            exact h2.trans (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow hs0 hs2
              (by norm_num)).trans hA11) (by positivity))
          exact ⟨(min_le_right _ _).trans
              ((one_le_div₀ hN).2 (Nat.cast_le.2 (not_le.1 hkN).le)),
            ((le_inv_comm₀ hδ hy).1 (root_le (inv_pos.2 hy) hA hc0 h3)).trans
              (le_max_left _ _)⟩
      obtain ⟨r, hrI, τ, hτ, hlim⟩ := isCompact_Icc.tendsto_subseq hwin
      have hr : 0 < r := (lt_min hδ one_pos).trans_le hrI.1
      have hP := prodConv (σ := fun i => ρ (σ (τ i))) (m := fun i => m (σ (τ i)))
        (k := fun i => k (τ i)) hd hNt hR.n_pos (hρ.comp (hσ.comp hτ)) hr
        (hm.comp (hσ.comp hτ).tendsto_atTop) hlim
      have hge : c' ≤ Pfun l r * dz r := ge_of_tendsto' hP fun i => hkc (τ i)
      linarith [pq U hl hr]
    filter_upwards [ht.eventually (gt_mem_nhds (hql.trans hc)), hsec] with j h1 h2
    rw [div_lt_iff₀ (hu _), qStar, max_lt_iff]
    constructor
    · calc Real.sqrt (S.Q (φ (ρ j)) 1) * (m j : ℝ) ^ (9 / 20 : ℝ)
          ≤ dNorm lam (S.n (φ (ρ j))) * ((m j : ℝ) / S.n (φ (ρ j))) ^ (9 / 20 : ℝ) /
              Real.sqrt (S.Q (φ (ρ j)) 1) := first_le 𝓜 hR (hlev j).1 (hlev j).2 (m j)
        _ = ((m j : ℝ) / S.n (φ (ρ j))) ^ (9 / 20 : ℝ) * (Real.sqrt (S.Q (φ (ρ j)) 1))⁻¹ *
              S.unit (φ (ρ j)) := by rw [unit_eq 𝓜 hR]; ring
        _ < c * S.unit (φ (ρ j)) := mul_lt_mul_of_pos_right h1 (hu _)
    · refine lt_of_le_of_lt (csSup_le (nonempty_Ici.image _) ?_)
        (mul_lt_mul_of_pos_right hc2 (hu _))
      rintro _ ⟨k, hk, rfl⟩
      exact (div_le_iff₀ (hu _)).1 (h2 k hk).le

/-- After finitely many levels, the new scales have the record unit and the scale hypotheses. -/
theorem NewScalesPiece_holds (𝓜 : Set Model) : NewScalesPiece 𝓜 := by
  unfold NewScalesPiece NewScalesStmt ForRec
  intro hRS hU hsh lam ε S hR φ hφ _ _ _ _ _ _ _ _ dz hd
  have U := hU dz hd.cont hd.nonneg hd.one hd.le_sqrt
  have hmeas : ∀ (θ : ℝ) (m : ℕ), Measurable fun ω => errZero lam θ ω m := fun θ m => by
    have h := (hsh lam hR.lam_mem).1 θ 0 m 0 0
    exact (continuous_abs.measurable.comp h.fst).max (continuous_abs.measurable.comp h.snd)
  have hev : ∀ᶠ j in atTop, ε (φ j) ≤ 1 / 40 ∧ 1 ≤ S.Q (φ j) 1 :=
    ((hR.eps_zero.comp hφ.tendsto_atTop).eventually (ge_mem_nhds (by norm_num))).and
      ((hR.low_top.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop 1))
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hev
  have hlev : ∀ i, ε (φ (i + j₀)) ≤ 1 / 40 ∧ 1 ≤ S.Q (φ (i + j₀)) 1 :=
    fun i => hj₀ _ (Nat.le_add_left _ _)
  have hρ : StrictMono fun i : ℕ => i + j₀ := fun _ _ h => Nat.add_lt_add_right h _
  have hunit : ∀ j, (newScales lam S fun i => φ (i + j₀)).unit j = S.unit (φ (j + j₀)) :=
    fun j => by rw [unit_eq 𝓜 hR]; exact (starN 𝓜) hR (hlev j).1 (hlev j).2
  refine ⟨j₀, hunit, ?_⟩
  exact {
    lam_mem := hR.lam_mem, b_pos := by norm_num, b_le := by norm_num, B_lt := by norm_num
    pos := fun j m hm => qpos (hlev j).2 hm
    ratio := fun j k m hk hkm => ratioQ 𝓜 hR (hlev j).1 (hlev j).2 hk hkm
    moment := fun j m hm θ =>
      moment_le 𝓜 (hRS lam ε S hR) hmeas hm (geD 𝓜 hR (hlev j).1 hm) (qpos (hlev j).2 hm) θ
    n_top := hR.n_top.comp (hφ.comp hρ).tendsto_atTop
    low_top := by
      refine tendsto_atTop_mono (fun j => ?_)
        (Real.tendsto_sqrt_atTop.comp (hR.low_top.comp (hφ.comp hρ).tendsto_atTop))
      refine le_trans (le_of_eq ?_) (le_max_left _ _)
      simp
    conv := fun m l hl hm => by
      refine (convQ 𝓜 hR hφ hd U hρ hlev m hl hm).congr fun j => ?_
      show _ = qStar lam S (φ (j + j₀)) (m j) / (newScales lam S fun i => φ (i + j₀)).unit j
      rw [hunit j]
    norm := by
      refine tendsto_const_nhds.congr fun j => ?_
      show (1 : ℝ) = normExp (lawLeft lam)
          (fun ω => errZero lam (S.θ (φ (j + j₀))) ω (S.n (φ (j + j₀)))) /
        (newScales lam S fun i => φ (i + j₀)).unit j
      rw [hunit, hR.attained, unit_eq 𝓜 hR, div_self (hR.d_pos _).ne'] }

end ArwHyper.Lengths
