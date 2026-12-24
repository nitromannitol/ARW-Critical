import LongRange.Seed.ProjectRows

/-!
# The projection of `eq:q` against the leading row (lines 150-153)
-/

open MeasureTheory ArwMonotonicity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

set_option maxHeartbeats 800000 in
theorem ProjectStep_holds : ProjectStep := by
  intro _ hOrd hEq hSmall h hh lam hlam C₀ η hC₀ hη
  set s := sOf lam with hs
  have s0 : 0 < s := by
    rw [hs, sOf]
    positivity
  have s1 : s < 1 := by
    rw [hs, sOf, div_lt_one (by positivity)]
    linarith
  have sm : s ∈ Set.Icc (0 : ℝ) 1 := ⟨s0.le, s1.le⟩
  obtain ⟨Cp, hCp, psub⟩ := ProjectAsm.pairOp_sub h
  set N : ℝ := 2 ^ h * 2 with hN
  have N0 : 0 < N := by positivity
  -- the total mass of `l`, and the constants of the two bounds
  set L : ℝ := 4 * 125 ^ (2 ^ h) + C₀ with hL
  have L0 : 0 < L := by positivity
  set C₁ : ℝ := 4 * C₀ * N + 2 * (N + C₀) with hC₁
  have C10 : 0 < C₁ := by positivity
  set C₂ : ℝ := 2 * C₀ * (N + 2 * Cp * C₁ ^ 2) with hC₂
  have C20 : 0 < C₂ := by positivity
  set η₂ : ℝ := min (η / 32) (1 / 2) with hη₂
  have η20 : 0 < η₂ := lt_min (by positivity) (by norm_num)
  set η₁ : ℝ := min (min (1 / L) (1 / (4 * C₀ * Cp)))
    (min (η / (8 * L * N)) (η / (8 * L * Cp * (1 + L * N) * C₂))) with hη₁
  have η10 : 0 < η₁ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  obtain ⟨δa, ρa, za, hδa, hρa, hza, small⟩ := hSmall h hh lam hlam η₁ η10
  obtain ⟨δb, ρb, hδb, hρb, nuW⟩ := ProjectPair.nuW_near h hh lam hlam η₂ η20
  obtain ⟨δc, ρc, hδc, hρc, nuP⟩ := ProjectPair.nu_pairW_near h hh lam hlam η₂ η20
  set δ₀ : ℝ := min (min δa (min δb δc)) (min (min 1 (η / (8 * C₀ * N)))
    (min (η / (8 * C₀ * Cp * N ^ 2)) (η / (8 * L * Cp * (1 + L * N) * C₀ * C₁)))) with hδ₀
  set ρ : ℝ := min (min ρa (min ρb ρc)) (min (min s (1 - s)) (1 / 2)) with hρ
  set z₀ : ℝ := min (min za 1) (min (1 / N) (η / (8 * L * N ^ 2))) with hz₀
  have δ00 : 0 < δ₀ := lt_min (lt_min hδa (lt_min hδb hδc))
    (lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity)))
  have ρ0 : 0 < ρ := lt_min (lt_min hρa (lt_min hρb hρc))
    (lt_min (lt_min s0 (by linarith)) (by norm_num))
  have z00 : 0 < z₀ := lt_min (lt_min hza one_pos) (lt_min (by positivity) (by positivity))
  refine ⟨δ₀, ρ, z₀, C₁ + C₂, δ00, ρ0, z00, by positivity, ?_⟩
  intro G _ _ P δ hP hδ r p hr hp γ V l H z hz
  have δ0 : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
  -- the smallness of the parameters
  have d1 := hδ.trans (min_le_left _ _)
  have d2 := hδ.trans (min_le_right _ _)
  have da : δ ≤ δa := d1.trans (min_le_left _ _)
  have db : δ ≤ δb := d1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have dc : δ ≤ δc := d1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have d3 : δ ≤ 1 := d2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have d4 : δ ≤ η / (8 * C₀ * N) := d2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have d5 : δ ≤ η / (8 * C₀ * Cp * N ^ 2) :=
    d2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d6 : δ ≤ η / (8 * L * Cp * (1 + L * N) * C₀ * C₁) :=
    d2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ra : ρ ≤ ρa := (min_le_left _ _).trans (min_le_left _ _)
  have rb : ρ ≤ ρb := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have rc : ρ ≤ ρc := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have rd : ρ ≤ s := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have re : ρ ≤ 1 - s := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have rf : ρ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have r01 : r ∈ Set.Icc (0 : ℝ) 1 := by
    have := abs_le.1 hr
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have p01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  have za' : z ≤ za := hz.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have z1 : z ≤ 1 := hz.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have zN : z ≤ 1 / N := hz.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have zη : z ≤ η / (8 * L * N ^ 2) := hz.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have z0 : 0 ≤ z := hz.1
  have e1 : η₁ ≤ 1 / L := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : η₁ ≤ 1 / (4 * C₀ * Cp) := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : η₁ ≤ η / (8 * L * N) := (min_le_right _ _).trans (min_le_left _ _)
  have e4 : η₁ ≤ η / (8 * L * Cp * (1 + L * N) * C₂) :=
    (min_le_right _ _).trans (min_le_right _ _)
  -- `q = q_z`
  set q := qz P s r p z with hq
  have eq := fun t => (hEq hOrd h hh G P δ hP s sm r r01 p p01 t).1 z z0
  have q0 : ∀ t, 0 ≤ q t := fun t => (eq t).1
  have q1 : ∀ t, q t ≤ 1 := fun t => (eq t).2.1
  have qsm : ∀ t, q t ≤ η₁ := small G P δ hP da r p (hr.trans ra)
    ⟨by linarith [hp.1], hp.2⟩ z ⟨z0, za'⟩
  set m : ℝ := ⨆ t, q t with hm
  have : Nonempty (TState G h) := ⟨fun _ => blank⟩
  have qm : ∀ t, q t ≤ m := fun t =>
    le_ciSup (f := q) ⟨1, by rintro _ ⟨x, rfl⟩; exact q1 x⟩ t
  have m0 : 0 ≤ m := (q0 fun _ => blank).trans (qm _)
  have mη : m ≤ η₁ := ciSup_le qsm
  have qB : Bdd m q := fun t => by
    rw [Real.norm_of_nonneg (q0 t)]
    exact qm t
  -- bounds for `W` and `V`
  have WN : ∀ t : TState G h, (frontier t : ℝ) ≤ N := fun t => by
    rw [hN]
    exact_mod_cast frontier_le_two_pow t
  have Wb : Bdd N (Wfun (𝕜 := ℝ) (G := G) (h := h)) := fun t =>
    (Real.norm_natCast _).trans_le (WN t)
  have VN : ∀ t, V t ≤ N + C₀ := fun t => by
    have h1 := (abs_le.1 (H.V_near t)).2
    have h2 := mul_le_mul_of_nonneg_left d3 hC₀.le
    have h3 : (Wfun t : ℝ) ≤ N := WN t
    linarith only [h1, h2, h3]
  have Vb : Bdd (N + C₀) V := fun t => by
    rw [Real.norm_of_nonneg (H.V_nonneg t)]
    exact VN t
  -- the total mass
  have b12 : (1 / 2 : ℝ) ≤ nu P s r p (Wfun (G := G) (h := h)) ∧
      |nu P s r p (Wfun (G := G) (h := h)) - 1| ≤ η₂ := by
    have h1 := nuW G P δ hP db r p (hr.trans rb) ⟨by linarith [hp.1], hp.2⟩
    have h2 := (abs_le.1 h1).1
    have h3 : η₂ ≤ 1 / 2 := min_le_right _ _
    exact ⟨by linarith only [h2, h3], h1⟩
  have b0 : 0 < nu P s r p (Wfun (G := G) (h := h)) := lt_of_lt_of_le (by norm_num) b12.1
  have row : ∀ (f : TState G h → ℝ) (B : ℝ), Bdd B f → |rowSum l f| ≤ L * B :=
    ProjectAsm.row_mass hP sm r01 p01 hh H hC₀.le d3 b12.1
  have lin := fun (f g : TState G h → ℝ) (B B' : ℝ) (hf : Bdd B f) (hg : Bdd B' g) (c : ℝ) =>
    ProjectAsm.rowSum_lin H.l_summable H.l_nonneg hf hg c
  set v := rowSum l q with hv
  have v0 : 0 ≤ v := tsum_nonneg fun t => mul_nonneg (H.l_nonneg t) (q0 t)
  have vm : v ≤ L * m := (le_abs_self _).trans (row q m qB)
  have v1 : v ≤ 1 := by
    refine vm.trans ((mul_le_mul_of_nonneg_left (mη.trans e1) L0.le).trans_eq ?_)
    field_simp
  -- `q = M q - B(q, q) + E`
  set B := pairOp (h := h) P s r p q q with hB
  set X : TState G h → ℝ := fun t => meanOp P s r p q t - B t with hX
  have X01 : ∀ t, 0 ≤ X t ∧ X t ≤ 1 := fun t => by
    have := (hOrd h hh G P δ hP s sm r r01 p p01 q (fun _ => 1) q0 q1 fun _ => le_rfl).1 t
    exact ⟨this.1, this.2.1.trans this.2.2⟩
  set E : TState G h → ℝ := fun t => (1 - Real.exp (-(z * frontier t))) * (1 - X t) with hE
  have qE : ∀ t, q t = X t + E t := fun t =>
    (eq t).2.2.1.trans (by simp only [stepZ, hE, hX, hB]; ring)
  have lW : |rowSum l (Wfun (G := G) (h := h)) - 1| ≤ η / 8 := by
    have := H.l_near _ N Wb
    rw [← hs, div_self b0.ne'] at this
    refine this.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left d4 hC₀.le) N0.le).trans_eq ?_)
    field_simp
  obtain ⟨Eb, lE⟩ : Bdd (z * N) E ∧ |rowSum l E - z| ≤ η / 2 * z :=
    ProjectAsm.row_E H.l_summable H.l_nonneg WN N0.le z0 ((le_div_iff₀ N0).1 zN) m0 hη.le L0.le
      (fun t => (X01 t).1) (fun t => (X01 t).2) (fun t => (qE t).symm.trans_le (qm t)) row lW
      ((mul_le_mul_of_nonneg_left zη (by positivity)).trans_eq (by field_simp))
      ((mul_le_mul_of_nonneg_left (mη.trans e3) (by positivity)).trans_eq (by field_simp))
  have Bb : ∀ t, |B t| ≤ Cp * m * m :=
    ProjectAsm.pair_le hP sm r01 p01 (psub G P δ hP s sm r r01 p p01) qB
  have BB : Bdd (Cp * m * m) B := Bb
  -- `w = q - v V`
  set w : TState G h → ℝ := fun t => -v * V t + q t with hw
  have wA : Bdd (‖-v‖ * (N + C₀) + m) w := fun t =>
    (norm_add_le _ _).trans (add_le_add
      (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (Vb t) (norm_nonneg _)) (qB t))
  have lw : rowSum l w = 0 := by
    rw [hw, lin V q _ _ Vb qB (-v), H.unit, ← hv]
    ring
  set g : TState G h → ℝ := fun t => -1 * B t + E t with hg
  have gB : Bdd (z * N + Cp * m * m) g := fun t => by
    refine (norm_add_le _ _).trans ?_
    rw [neg_one_mul, norm_neg, add_comm]
    exact add_le_add (Eb t) (Bb t)
  have heq : ∀ t, w t - meanOp P s r p w t = g t + (γ - 1) * v * V t := fun t => by
    have e : meanOp P s r p w t = -v * (γ * V t) + meanOp P s r p q t := by
      rw [← H.right t]
      exact ProjectAsm.meanOp_lin hP sm r01 p01 (B := max (N + C₀) m)
        (fun y => (Vb y).trans (le_max_left _ _)) (fun y => (qB y).trans (le_max_right _ _)) (-v) t
    have h1 := qE t
    simp only [hX] at h1
    rw [e]
    simp only [hw, hg]
    linear_combination h1
  have Mw := ProjectAsm.meanOp_bdd hP sm r01 p01 wA
  have lg : rowSum l g + (γ - 1) * v = 0 := by
    have h1 : rowSum l (fun t => -1 * meanOp P s r p w t + w t) = 0 := by
      rw [lin _ w _ _ Mw wA (-1), H.left w _ wA, lw]
      ring
    have h2 : (fun t => -1 * meanOp P s r p w t + w t)
        = fun t => ((γ - 1) * v) * V t + g t := funext fun t => by
      linear_combination heq t
    rw [h2, lin V g _ _ Vb gB, H.unit] at h1
    linear_combination h1
  have wb : ∀ t, |w t| ≤ 2 * C₀ * (z * N + Cp * m * m) :=
    ProjectAsm.invert hP sm r01 p01 H wA lw gB heq lg
  -- the size of `q` and of `w`
  have h4 : 4 * C₀ * Cp * m ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (mη.trans e2) (by positivity)).trans_eq ?_
    field_simp
  obtain ⟨mC, wC⟩ := ProjectAsm.row_size (V := V) (q := q) hC₁ hC₂ hC₀.le hCp.le N0.le z0 z1
    v0 m0 (fun _ hK => ciSup_le hK) VN (fun t => by
      have := wb t
      simp only [hw] at this
      rwa [neg_mul, neg_add_eq_sub] at this) h4
  have zv : 0 ≤ z + v ^ 2 := by positivity
  -- the row of `B(q, q)`
  have lB : |rowSum l B - s * (1 - s) * v ^ 2| ≤ η / 2 * (z + v ^ 2) :=
    ProjectAsm.row_B hP sm r01 p01 H (psub G P δ hP s sm r r01 p p01) hC₀.le hCp.le N0.le L0.le
      hη.le z0 z1 v0 v1 m0 δ0 C10.le Wb qB vm wC mC row
      (nuP G P δ hP dc r p (hr.trans rc) ⟨by linarith [hp.1], hp.2⟩) b12.1 b12.2
      (min_le_left _ _) (min_le_right _ _)
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d5 hC₀.le)
        (by positivity)).trans_eq (by field_simp))
      ((mul_le_mul_of_nonneg_left (mη.trans e4) (by positivity)).trans_eq (by field_simp))
      ((mul_le_mul_of_nonneg_left d6 (by positivity)).trans_eq (by field_simp))
  -- the four conclusions
  refine ⟨v0, fun t => ?_, fun t => ?_, ?_⟩
  · exact (wC t).trans (mul_le_mul_of_nonneg_right (by linarith) zv)
  · refine (qm t).trans (mC.trans ?_)
    rw [add_comm z]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · have eg : rowSum l g = -rowSum l B + rowSum l E := by
      rw [hg, lin B E _ _ BB Eb (-1), neg_one_mul]
    have eu : uOf lam = 1 - s := rfl
    rw [eu]
    rw [eg] at lg
    have h1 := abs_le.1 lE
    have h2 := abs_le.1 lB
    have h3 := mul_nonneg hη.le (sq_nonneg v)
    have h4 := mul_nonneg hη.le z0
    exact abs_le.2 ⟨by linarith only [h1.1, h2.2, h3, h4, lg], by linarith only [h1.2, h2.1, h3, h4, lg]⟩

end StageB
end ArwLongrange
