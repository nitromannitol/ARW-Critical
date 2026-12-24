/-
The two numerical bounds of the splitting: the local part has almost all the mass, and the number
of particles times the weight of the long jumps grows with the level.
-/
import LongRange.SplitBase

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short
namespace Split

variable {d : ℕ} {lam c₀ C₀ α : ℝ}

lemma one_sub_p (hS : Setting d lam c₀ C₀ α) (n : ℕ) (hn : 1 ≤ n) :
    1 - pN d (scaleOf d lam c₀ α) n ≤ gOf lam / 8 := by
  set sc := scaleOf d lam c₀ α with hsc
  have := step_prob hS
  have hε0 := eps_pos hS
  have hc0 : 0 < c₀ := hS.2.2.1.1
  have hC0 : 0 < C₀ := one_pos.trans_le hS.2.2.1.2.2.1
  have hα0 : 0 < α := hS.2.2.2.1.1
  have hCeps : C₀ * (1 + 1 / c₀) * eps d α ^ (1 / 2 : ℝ) ≤ gOf lam / 8 := hS.2.2.2.2.2.2.1
  obtain ⟨-, -, -, hlb1, hlbα⟩ := lamBox_facts hS
  obtain ⟨-, -, -, hctlo, -, hct1, hrhoct, -⟩ := scale_facts hS n
  set ε := eps d α with hε
  set lb : ℕ := lamBox d α with hlb
  set rs : ℝ := max 1 (rho d (n - 1)) with hrs
  set ct : ℝ := cut d sc n with hct
  set A : ℕ → Set (Site d) := fun m => {y | rho d m < euclNorm y} with hA
  set T : ℕ → ℝ := fun m => tailMass d α (rho d m) with hT
  have hT0 : ∀ m, 0 < T m := tail_pos hS
  have hTlo : ∀ m, 1 ≤ m → c₀ * rho d m ^ (-α) ≤ T m := fun m hm =>
    (tail_bounds hS _ (one_le_rho d m hm)).1
  have htail : ∀ ρ : ℝ, 1 ≤ ρ → c₀ * ρ ^ (-α) ≤ tailMass d α ρ ∧ tailMass d α ρ ≤ C₀ * ρ ^ (-α) :=
    tail_bounds hS
  have : IsProbabilityMeasure (dLaw d sc (n - 1)) := d_prob hS _
  -- the local part
  set loc : Set (Site d) := locSet d sc n with hloc
  set D : Measure (Site d) := dLaw d sc (n - 1) with hD
  have : IsProbabilityMeasure D := d_prob hS _
  set p : ℝ := pN d sc n with hp
  have hpD : p = D.real loc := rfl
  have h1p : 1 - p = D.real locᶜ := by
    rw [measureReal_compl .of_discrete, probReal_univ, hpD]
  have h1pT : 1 - p = (stepLaw d α).real {y | ct < euclNorm y} / T (n - 1) := by
    rw [h1p]
    show (cond (stepLaw d α) (A (n - 1))).real locᶜ = _
    have e : A (n - 1) ∩ locᶜ = {y | ct < euclNorm y} := by
      ext y
      show (rho d (n - 1) < euclNorm y ∧ ¬ euclNorm y ≤ ct) ↔ ct < euclNorm y
      rw [not_le]
      exact ⟨fun h => h.2, fun h => ⟨lt_of_le_of_lt hrhoct h, h⟩⟩
    rw [cond_real, e, inv_mul_eq_div]
    rfl
  have h1pg : 1 - p ≤ gOf lam / 8 := by
    refine le_trans ?_ hCeps
    have htc := (htail ct hct1).2
    have hsq : 0 ≤ ε ^ (1 / 2 : ℝ) := Real.rpow_nonneg hε0.le _
    have hlbpos : (0 : ℝ) < lb := one_pos.trans_le hlb1
    have e : C₀ * (1 + 1 / c₀) * ε ^ (1 / 2 : ℝ)
        = C₀ * ε ^ (1 / 2 : ℝ) + C₀ / c₀ * ε ^ (1 / 2 : ℝ) := by ring
    rw [h1pT, e]
    rcases eq_or_lt_of_le hn with h | h
    · have hn0 : n - 1 = 0 := by omega
      have hT00 : T 0 = 1 := by
        have h1 : (stepLaw d α).real (A 0)ᶜ = 0 := by
          have h2 : (A 0)ᶜ ⊆ {0} := fun y hy => by
            have hy' : euclNorm y ≤ 0 := by
              have := not_lt.1 (show ¬ rho d 0 < euclNorm y from hy)
              rwa [rho_zero] at this
            funext i
            have := (coord y i).trans hy'
            exact_mod_cast abs_nonpos_iff.1 this
          have h3 : (stepLaw d α).real {0} = 0 := by
            rw [step_real hS]
            simp [stepP, weight]
          exact le_antisymm (h3 ▸ measureReal_mono h2) measureReal_nonneg
        rw [measureReal_compl .of_discrete, probReal_univ, sub_eq_zero] at h1
        exact h1.symm
      have hrs' : rs = 1 := by rw [hrs, hn0, rho_zero, max_eq_left zero_le_one]
      rw [hrs', one_mul] at hctlo
      rw [hn0, hT00, div_one]
      refine htc.trans (le_add_of_le_of_nonneg ?_ (mul_nonneg (div_nonneg hC0.le hc0.le) hsq))
      exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos hlbpos hctlo
        (neg_nonpos.2 hα0.le)).trans hlbα) hC0.le
    · have hn1 : 1 ≤ n - 1 := by omega
      set ρ := rho d (n - 1) with hρ
      have hρ1 : 1 ≤ ρ := one_le_rho d _ hn1
      have hρ0 : 0 < ρ := one_pos.trans_le hρ1
      have hrs' : rs = ρ := max_eq_right hρ1
      rw [hrs'] at hctlo
      refine le_add_of_nonneg_of_le (mul_nonneg hC0.le hsq) ?_
      rw [div_le_iff₀ (hT0 _)]
      have h1 : ct ^ (-α) ≤ ρ ^ (-α) * ε ^ (1 / 2 : ℝ) := by
        refine (Real.rpow_le_rpow_of_nonpos (mul_pos hρ0 hlbpos) hctlo
          (neg_nonpos.2 hα0.le)).trans ?_
        rw [Real.mul_rpow hρ0.le hlbpos.le]
        exact mul_le_mul_of_nonneg_left hlbα (Real.rpow_nonneg hρ0.le _)
      refine htc.trans ((mul_le_mul_of_nonneg_left h1 hC0.le).trans ?_)
      have h2 := mul_le_mul_of_nonneg_left (hTlo _ hn1)
        (mul_nonneg (div_nonneg hC0.le hc0.le) hsq)
      refine le_trans (le_of_eq ?_) h2
      rw [← hρ]
      field_simp
  exact h1pg

lemma theta_bound (hS : Setting d lam c₀ C₀ α) (n : ℕ) (hn : 1 ≤ n) :
    bigTheta d lam c₀ α * (2 : ℝ) ^ (((n : ℝ) - 1) / 2)
      ≤ (kn (scaleOf d lam c₀ α) n : ℝ) * omegaN d (scaleOf d lam c₀ α) n := by
  set sc := scaleOf d lam c₀ α with hsc
  have hε0 := eps_pos hS
  have hα0 : 0 < α := hS.2.2.2.1.1
  have hd : 1 ≤ d := hS.1
  have hc0 : 0 < c₀ := hS.2.2.1.1
  have hepsα : 1 / 2 ≤ eps d α ^ α := hS.2.2.2.2.2.2.2.1
  have hαd : α * (1 + 2 / (d : ℝ)) ≤ 1 / 2 := hS.2.2.2.2.2.2.2.2.1
  have h102 : 1 / 2 ≤ (102 : ℝ) ^ (-α) * (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (-(α / d)) :=
    hS.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, hKlo, hKhi, hη0⟩ := K_facts hS
  obtain ⟨hlblo, hlbhi, hx1, hlb1, -⟩ := lamBox_facts hS
  obtain ⟨-, hMhi, hM200, -, -, -, -, hKn2⟩ := scale_facts hS n
  set ε := eps d α with hε
  set η := etaOf lam c₀ with hη
  set lb : ℕ := lamBox d α with hlb
  set rs : ℝ := max 1 (rho d (n - 1)) with hrs
  have hrs1 : 1 ≤ rs := le_max_left _ _
  set Kn : ℝ := (kn sc n : ℝ) with hKn
  have hKnval : Kn = 2 ^ (n - 1) * (sc.K : ℝ) := by
    rw [hKn, kn]
    push_cast
    ring
  set M : ℕ := side d sc n with hM
  have hM0 : (0 : ℝ) < M := by linarith
  set om : ℝ := omegaN d sc n with hom
  have homdef : om = kappaOf d c₀ * (M : ℝ) ^ (-α) * rho d n ^ (-α) := rfl
  have hB1 : (1 : ℝ) ≤ 1 + Real.sqrt d := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hκ0 : 0 < kappaOf d c₀ := by
    have : (0 : ℝ) < 1 + Real.sqrt d := one_pos.trans_le hB1
    rw [kappaOf]
    positivity
  have hρn0 : 0 < rho d n := one_pos.trans_le (one_le_rho d n hn)
  have hKωdef : Kn * om = 2 ^ (n - 1) * (sc.K : ℝ) * kappaOf d c₀
      * ((M : ℝ) ^ α * rho d n ^ α)⁻¹ := by
    rw [homdef, hKnval, mul_inv, Real.rpow_neg hM0.le, Real.rpow_neg hρn0.le]
    ring
  set t : ℝ := (2 : ℝ) ^ (((n : ℝ) - 1) / 2) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos two_pos _
  have hm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have h2t : (2 : ℝ) ^ (n - 1) = t * t := by
    rw [ht, ← Real.rpow_add two_pos, ← Real.rpow_natCast, hm]
    congr 1
    ring
  have hMα : (M : ℝ) ^ α * rho d n ^ α ≤ 4 * (ε ^ (1 / 2 : ℝ))⁻¹ * t := by
    set m : ℝ := (n : ℝ) - 1 with hmdef
    have hm0 : 0 ≤ m := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hrsle : rs ≤ (2 : ℝ) ^ (m / d) := by
      refine max_le (Real.one_le_rpow one_le_two (by positivity)) ?_
      rw [rho]
      split_ifs
      · exact Real.rpow_nonneg zero_le_two _
      · rw [hm]
    have hρval : rho d n = (2 : ℝ) ^ (m / d) * (2 : ℝ) ^ (1 / (d : ℝ)) := by
      rw [rho, ite_eq_right (by omega), ← Real.rpow_add two_pos, hmdef]
      congr 1
      ring
    have hMle : (M : ℝ) ≤ 102 * (2 ^ m * (1 / ε) * 2 ^ (m / d)
        * (2 * ε ^ (-(1 / (2 * α))))) := by
      refine hMhi.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have h1 : Kn ≤ 2 ^ m * (1 / ε) := by
        rw [hKnval, ← Real.rpow_natCast, hm]
        exact mul_le_mul_of_nonneg_left hKhi (Real.rpow_nonneg zero_le_two _)
      have h2 : Kn * rs ≤ 2 ^ m * (1 / ε) * 2 ^ (m / d) :=
        mul_le_mul h1 hrsle (by linarith) (mul_nonneg (Real.rpow_nonneg zero_le_two _)
          (div_nonneg zero_le_one hε0.le))
      exact mul_le_mul h2 hlbhi (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
          (div_nonneg zero_le_one hε0.le)) (Real.rpow_nonneg zero_le_two _))
    have hMα1 := Real.rpow_le_rpow hM0.le hMle hα0.le
    have hεinv : 0 < ε ^ (-(1 / (2 * α))) := one_pos.trans_le hx1
    have h2m : (0 : ℝ) < 2 ^ m := Real.rpow_pos_of_pos two_pos _
    have h2md : (0 : ℝ) < 2 ^ (m / d) := Real.rpow_pos_of_pos two_pos _
    have h1ε : (0 : ℝ) < 1 / ε := div_pos one_pos hε0
    have hexpand : (102 * (2 ^ m * (1 / ε) * 2 ^ (m / d) * (2 * ε ^ (-(1 / (2 * α)))))) ^ α
        = 102 ^ α * ((2 ^ m) ^ α * (1 / ε) ^ α * (2 ^ (m / d)) ^ α
          * (2 ^ α * (ε ^ (-(1 / (2 * α)))) ^ α)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow zero_le_two hεinv.le]
    have hεα : (1 / ε) ^ α ≤ 2 := by
      rw [one_div, Real.inv_rpow hε0.le]
      have := inv_anti₀ (show (0 : ℝ) < 1 / 2 by norm_num) hepsα
      refine this.trans_eq (by norm_num)
    have hεhalf : (ε ^ (-(1 / (2 * α)))) ^ α = (ε ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_mul hε0.le, ← Real.rpow_neg hε0.le]
      congr 1
      field_simp
    have h102' : (102 : ℝ) ^ α * 2 ^ α * (2 : ℝ) ^ (α / d) ≤ 2 := by
      have h1 : 0 < (102 : ℝ) ^ α * 2 ^ α * (2 : ℝ) ^ (α / d) :=
        mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_pos_of_pos two_pos _)) (Real.rpow_pos_of_pos two_pos _)
      have h2 : (102 : ℝ) ^ (-α) * 2 ^ (-α) * (2 : ℝ) ^ (-(α / d))
          = ((102 : ℝ) ^ α * 2 ^ α * (2 : ℝ) ^ (α / d))⁻¹ := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 102), Real.rpow_neg zero_le_two,
          Real.rpow_neg zero_le_two, mul_inv, mul_inv]
      rw [h2] at h102
      have := inv_anti₀ (show (0 : ℝ) < 1 / 2 by norm_num) h102
      rw [inv_inv] at this
      refine this.trans_eq (by norm_num)
    have hρα : rho d n ^ α = (2 ^ (m / d)) ^ α * (2 : ℝ) ^ (α / d) := by
      rw [hρval, Real.mul_rpow h2md.le (Real.rpow_nonneg zero_le_two _),
        ← Real.rpow_mul zero_le_two (1 / (d : ℝ)), one_div_mul_eq_div]
    have hpow : (2 ^ m) ^ α * (2 ^ (m / d)) ^ α * (2 ^ (m / d)) ^ α ≤ t := by
      rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos, ht]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have e : m * α + m / d * α + m / d * α = m * (α * (1 + 2 / (d : ℝ))) := by ring
      rw [e]
      refine (mul_le_mul_of_nonneg_left hαd hm0).trans_eq ?_
      ring
    rw [hexpand, hεhalf] at hMα1
    refine (mul_le_mul_of_nonneg_right hMα1 (Real.rpow_nonneg hρn0.le _)).trans ?_
    rw [hρα]
    set X := (ε ^ (1 / 2 : ℝ))⁻¹ with hX
    have hX0 : 0 ≤ X := inv_nonneg.2 (Real.rpow_nonneg hε0.le _)
    have e : 102 ^ α * ((2 ^ m) ^ α * (1 / ε) ^ α * (2 ^ (m / d)) ^ α * (2 ^ α * X))
          * ((2 ^ (m / d)) ^ α * (2 : ℝ) ^ (α / d))
        = ((102 : ℝ) ^ α * 2 ^ α * (2 : ℝ) ^ (α / d)) * (1 / ε) ^ α * X
          * ((2 ^ m) ^ α * (2 ^ (m / d)) ^ α * (2 ^ (m / d)) ^ α) := by ring
    rw [e]
    have h4 : (4 : ℝ) * X * t = 2 * 2 * X * t := by ring
    rw [h4]
    refine mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul h102' hεα (Real.rpow_nonneg h1ε.le _) zero_le_two) hX0) hpow ?_
      (mul_nonneg (by norm_num) hX0)
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h2m.le _) (Real.rpow_nonneg h2md.le _))
      (Real.rpow_nonneg h2md.le _)
  show bigTheta d lam c₀ α * t ≤ Kn * om
  rw [hKωdef, bigTheta, ← hε, ← hη, h2t]
  set q : ℝ := ε ^ (1 / 2 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hε0 _
  have hqq : q * q = ε := by
    rw [hq, ← Real.rpow_add hε0]
    norm_num
  have hqn : ε ^ (-(1 / 2 : ℝ)) = q⁻¹ := by rw [Real.rpow_neg hε0.le]
  have hMpos : 0 < (M : ℝ) ^ α * rho d n ^ α :=
    mul_pos (Real.rpow_pos_of_pos hM0 _) (Real.rpow_pos_of_pos hρn0 _)
  have h1 : (4 * q⁻¹ * t)⁻¹ ≤ ((M : ℝ) ^ α * rho d n ^ α)⁻¹ := inv_anti₀ hMpos hMα
  have h2 : t * t * (η / (2 * ε)) * kappaOf d c₀ * (4 * q⁻¹ * t)⁻¹
      ≤ t * t * (sc.K : ℝ) * kappaOf d c₀ * ((M : ℝ) ^ α * rho d n ^ α)⁻¹ := by
    refine mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hKlo (mul_nonneg ht0.le ht0.le)) hκ0.le) h1 ?_ ?_
    · exact inv_nonneg.2 (mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.2 hq0.le)) ht0.le)
    · exact mul_nonneg (mul_nonneg (mul_nonneg ht0.le ht0.le) (Nat.cast_nonneg _)) hκ0.le
  refine le_trans ?_ h2
  have e : t * t * (η / (2 * ε)) * kappaOf d c₀ * (4 * q⁻¹ * t)⁻¹
      = 2 * (kappaOf d c₀ * η * q⁻¹ / 16 * t) := by
    rw [← hqq]
    field_simp
    ring
  rw [e, hqn]
  have h3 : 0 ≤ kappaOf d c₀ * η * q⁻¹ / 16 * t :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hκ0.le hη0.le) (inv_nonneg.2 hq0.le))
      (by norm_num)) ht0.le
  linarith

end Split
end Short
end ArwLongrange
