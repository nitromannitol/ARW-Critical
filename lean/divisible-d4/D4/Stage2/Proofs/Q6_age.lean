/-
Q6, second part (l.1859-1874): `D = S_j Y - A_k S_{j-k-1} Y` is small in `L²`.  In place of
Hölder between the first and the fourth moment of `D ≥ 0`: `D² ≤ (2 D + s³ D⁴) / (3 s)`.
-/
import D4.Stage2.Large
import D4.Proofs.Shared.SvalRec
import D4.Proofs.Shared.WalkKernel
import Sandpile.Support.HeightLower
import Sandpile.Support.Kernel
import LatticeProb.Gauss.BrownianCont

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### The walk -/

private lemma Q6_age_pow_zero (f : Z4 → ℝ) (x : Z4) : walkPow 0 f x = f x := by
  unfold walkPow
  rw [tsum_eq_single x]
  · simp [E04_zero]
  · intro y hy
    simp [E04_zero, Ne.symm hy]

private lemma Q6_age_pow_succ (i : ℕ) (f : Z4 → ℝ) (x : Z4) :
    walkPow (i + 1) f x = LatticeProb.walkOp (walkPow i f) x := by
  have s : ∀ u : Z4, Summable fun y => pk i u y * f y := fun u => E04_summable i u f
  have e : ∀ y, pk (i + 1) x y * f y = (∑ c : Fin 4, (pk i (x + Pi.single c 1) y * f y
      + pk i (x - Pi.single c 1) y * f y)) / (2 * ((4 : ℕ) : ℝ)) := by
    intro y
    rw [E04_step, div_mul_eq_mul_div, Finset.sum_mul]
    simp only [add_mul]
  unfold walkPow LatticeProb.walkOp LatticeProb.nbrSum LatticeProb.unit
  simp only [e]
  rw [tsum_div_const, Summable.tsum_finsetSum fun c _ => (s _).add (s _)]
  congr 1
  exact Finset.sum_congr rfl fun c _ => (s _).tsum_add (s _)

private lemma Q6_age_op_mono {f g : Z4 → ℝ} (hfg : ∀ y, f y ≤ g y) (x : Z4) :
    LatticeProb.walkOp f x ≤ LatticeProb.walkOp g x := by
  unfold LatticeProb.walkOp LatticeProb.nbrSum
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun c _ => add_le_add (hfg _) (hfg _)) (by positivity)

private lemma Q6_age_op_const (c : ℝ) (x : Z4) :
    LatticeProb.walkOp (fun _ : Z4 => c) x = c := by
  unfold LatticeProb.walkOp LatticeProb.nbrSum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private lemma Q6_age_sval_mono (H : Z4 → ℝ) : ∀ (n : ℕ) (x : Z4),
    Sval H n x ≤ Sval H (n + 1) x := by
  intro n
  induction n with
  | zero =>
      intro x
      rw [shared_sval_zero, shared_sval_succ]
      exact le_max_left _ _
  | succ n ih =>
      intro x
      rw [shared_sval_succ H n, shared_sval_succ H (n + 1)]
      exact max_le_max le_rfl (Q6_age_op_mono ih x)

private lemma Q6_age_sval_pow (H : Z4 → ℝ) (r : ℕ) :
    ∀ (i : ℕ) (x : Z4), walkPow i (Sval H r) x ≤ Sval H (r + i) x := by
  intro i
  induction i with
  | zero => intro x; rw [Q6_age_pow_zero, add_zero]
  | succ i ih =>
      intro x
      rw [Q6_age_pow_succ, ← add_assoc, shared_sval_succ]
      exact (Q6_age_op_mono ih x).trans (le_max_right _ _)

private lemma Q6_age_sval_pair (H : Z4 → ℝ) (r k : ℕ) (x : Z4) :
    walkPair k (Sval H r) x ≤ Sval H (r + k + 1) x := by
  have h1 := Q6_age_sval_pow H r k x
  have h2 := Q6_age_sval_pow H r (k + 1) x
  have h3 := Q6_age_sval_mono H (r + k) x
  rw [← add_assoc] at h2
  unfold walkPair
  linarith

/-- The second moment of the walk. -/
private lemma Q6_age_sqdist (x0 : Z4) : ∀ (i : ℕ) (x : Z4),
    walkPow i (fun y => ‖toE (y - x0)‖ ^ 2) x = ‖toE (x - x0)‖ ^ 2 + i := by
  intro i
  induction i with
  | zero => intro x; simp [Q6_age_pow_zero]
  | succ i ih =>
      intro x
      rw [Q6_age_pow_succ, show walkPow i (fun y => ‖toE (y - x0)‖ ^ 2)
        = fun y => ‖toE (y - x0)‖ ^ 2 + i from funext ih]
      have pair : ∀ c : Fin 4, ‖toE (x + Pi.single c 1 - x0)‖ ^ 2 + i
          + (‖toE (x - Pi.single c 1 - x0)‖ ^ 2 + i)
            = 2 * (‖toE (x - x0)‖ ^ 2 + i + 1) := by
        intro c
        have e1 : toE (x + Pi.single c 1 - x0) = toE (x - x0) + EuclideanSpace.single c 1 := by
          ext m
          by_cases h : m = c <;> simp [toE, h]
          all_goals ring
        have e2 : toE (x - Pi.single c 1 - x0) = toE (x - x0) - EuclideanSpace.single c 1 := by
          ext m
          by_cases h : m = c <;> simp [toE, h]
          all_goals ring
        have p := parallelogram_law_with_norm ℝ (toE (x - x0)) (EuclideanSpace.single c (1 : ℝ))
        rw [PiLp.norm_single, norm_one] at p
        rw [e1, e2]
        linear_combination p
      unfold LatticeProb.walkOp LatticeProb.nbrSum LatticeProb.unit
      rw [Finset.sum_congr rfl fun c _ => pair c, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

/-! ### `A_k` as a finite weighted sum -/

private noncomputable def Q6_age_w (k : ℕ) (x z : Z4) : ℝ := (pk k x z + pk (k + 1) x z) / 2

private lemma Q6_age_w_nonneg (k : ℕ) (x z : Z4) : 0 ≤ Q6_age_w k x z :=
  div_nonneg (add_nonneg (E04_pk_nonneg _ _ _) (E04_pk_nonneg _ _ _)) zero_le_two

private lemma Q6_age_pair_sum (k : ℕ) (f : Z4 → ℝ) (x : Z4) :
    walkPair k f x = ∑ z ∈ Sandpile.boxFinset x (k + 1), Q6_age_w k x z * f z := by
  have out : ∀ i ≤ k + 1, ∀ z ∉ Sandpile.boxFinset x (k + 1), pk i x z * f z = 0 := by
    intro i hi z hz
    have : pk i x z = 0 := by
      by_contra h
      exact hz (Sandpile.mem_boxFinset
        (le_trans (Sandpile.heatKernel_support i x h) (by exact_mod_cast hi)))
    rw [this, zero_mul]
  unfold walkPair walkPow Q6_age_w
  rw [tsum_eq_sum (out k (Nat.le_succ k)), tsum_eq_sum (out (k + 1) le_rfl),
    ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun z _ => by ring

private lemma Q6_age_w_sum (k : ℕ) (x : Z4) :
    ∑ z ∈ Sandpile.boxFinset x (k + 1), Q6_age_w k x z = 1 := by
  have one : ∀ (i : ℕ) (y : Z4), walkPow i (fun _ => (1 : ℝ)) y = 1 := by
    intro i
    induction i with
    | zero => intro y; rw [Q6_age_pow_zero]
    | succ i ih =>
        intro y
        rw [Q6_age_pow_succ, show walkPow i (fun _ => (1 : ℝ)) = fun _ => 1 from funext ih,
          Q6_age_op_const]
  have h := Q6_age_pair_sum k (fun _ => 1) x
  simp only [mul_one] at h
  rw [← h, walkPair, one, one]
  norm_num

private lemma Q6_age_w_sq (k : ℕ) (x : Z4) :
    ∑ z ∈ Sandpile.boxFinset x (k + 1), Q6_age_w k x z * ‖toE (z - x)‖ ^ 2 ≤ k + 1 := by
  rw [← Q6_age_pair_sum k (fun z => ‖toE (z - x)‖ ^ 2) x, walkPair, Q6_age_sqdist,
    Q6_age_sqdist]
  have : toE (x - x) = 0 := by
    ext m
    simp [toE]
  rw [this, norm_zero]
  push_cast
  linarith

/-! ### Moments -/

/-- The fourth moment of a centred Gaussian variable. -/
private lemma Q6_age_gauss4 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Ω → ℝ} (hG : HasGaussianLaw G P) (h0 : ∫ ω, G ω ∂P = 0) :
    ∫ ω, G ω ^ 4 ∂P ≤ LatticeProb.gaussFourth.toReal * (∫ ω, G ω ^ 2 ∂P) ^ 2 := by
  have hm : AEMeasurable G P := hG.aemeasurable
  have v0 : 0 ≤ ∫ ω, G ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have law : P.map G = gaussianReal 0 (∫ ω, G ω ^ 2 ∂P).toNNReal := by
    have := hG.isGaussian_map
    have m0 : ∫ y, id y ∂(P.map G) = 0 := by
      rw [integral_map hm (by fun_prop)]
      exact h0
    have v1 : Var[id; P.map G] = ∫ ω, G ω ^ 2 ∂P := by
      rw [variance_id_map hm, variance_of_integral_eq_zero hm h0]
    refine (IsGaussian.eq_gaussianReal (P.map G) this).trans ?_
    rw [m0, v1]
  have l : ∫⁻ ω, ENNReal.ofReal (G ω ^ 4) ∂P
      = ENNReal.ofReal (∫ ω, G ω ^ 2 ∂P) ^ (2 : ℝ) * LatticeProb.gaussFourth := by
    have e : ∀ t : ℝ, ENNReal.ofReal (t ^ 4) = ‖t‖ₑ ^ (4 : ℝ) := by
      intro t
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        (show Even 4 by decide).pow_abs]
    simp only [e]
    rw [← lintegral_map' (f := fun t : ℝ => ‖t‖ₑ ^ (4 : ℝ)) (by fun_prop) hm, law,
      LatticeProb.lintegral_enorm_rpow_gaussianReal]
    rfl
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun ω => G ω ^ 4)
    (Eventually.of_forall fun ω => by positivity)
    ((hm.pow_const 4).aestronglyMeasurable), l, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal v0, Real.rpow_two, mul_comm]

private lemma Q6_age_int4 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : MemLp f 4 P) : Integrable (fun ω => f ω ^ 4) P := by
  have h := hf.integrable_norm_pow (p := 4) (by norm_num)
  simpa only [Real.norm_eq_abs, (show Even 4 by decide).pow_abs] using h

private lemma Q6_age_three (a b c : ℝ) : (a - b + c) ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  have h1 : (a - b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a + b), sq_nonneg (a - c), sq_nonneg (b + c)]
  have h2 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a ^ 2 - c ^ 2), sq_nonneg (b ^ 2 - c ^ 2)]
  have h3 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith

/-! ### The increments of the mean odometer -/

private lemma Q6_age_secant {q p r j : ℕ} (hqp : q ≤ p) (hpr : p ≤ r) (hrj : r ≤ j) :
    ((p - q : ℕ) : ℝ) * (Sandpile.meanOdometer (massesLaw nuStar) j
        - Sandpile.meanOdometer (massesLaw nuStar) r)
      ≤ ((j - r : ℕ) : ℝ) * (Sandpile.meanOdometer (massesLaw nuStar) p
        - Sandpile.meanOdometer (massesLaw nuStar) q) := by
  set u : ℕ → ℝ := fun t => Sandpile.meanOdometer (massesLaw nuStar) t with hu
  show ((p - q : ℕ) : ℝ) * (u j - u r) ≤ ((j - r : ℕ) : ℝ) * (u p - u q)
  have hint : Integrable id (gaussianReal 0 (nuStar ^ 2).toNNReal) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have anti : Antitone fun t => u (t + 1) - u t := by
    refine antitone_nat_of_succ_le fun t => ?_
    exact Sandpile.meanOdometer_concave (d := 4) (by norm_num)
      (gaussianReal 0 (nuStar ^ 2).toNNReal) hint integral_id_gaussianReal hint.pos_part t
  have tel : ∀ a b : ℕ, a ≤ b → ∑ t ∈ Finset.Ico a b, (u (t + 1) - u t) = u b - u a := by
    intro a b hab
    rw [Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub, Finset.sum_range_sub]
    ring
  have upper : u j - u r ≤ ((j - r : ℕ) : ℝ) * (u (p + 1) - u p) := by
    rw [← tel r j hrj, ← Nat.card_Ico, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun t ht => anti (hpr.trans (Finset.mem_Ico.1 ht).1)
  have lower : ((p - q : ℕ) : ℝ) * (u (p + 1) - u p) ≤ u p - u q := by
    rw [← tel q p hqp, ← Nat.card_Ico, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun t ht => anti (Finset.mem_Ico.1 ht).2.le
  calc ((p - q : ℕ) : ℝ) * (u j - u r)
      ≤ ((p - q : ℕ) : ℝ) * (((j - r : ℕ) : ℝ) * (u (p + 1) - u p)) :=
        mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg _)
    _ = ((j - r : ℕ) : ℝ) * (((p - q : ℕ) : ℝ) * (u (p + 1) - u p)) := by ring
    _ ≤ ((j - r : ℕ) : ℝ) * (u p - u q) := mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg _)

/-! ### The estimate -/

theorem Q6_age_holds (sup : Q6_sup) (st : Q4_stationary) (pin : Q6_pinned)
    (s15 : S15_representation) (l03 : L03_moments) : Q6_age := by
  intro χ hχ
  obtain ⟨Cs, hsup⟩ := sup χ hχ
  obtain ⟨Cp, hpin⟩ := pin χ hχ
  obtain ⟨Ca, ha⟩ := l03 χ hχ (1 / 2) 1 (by norm_num) one_pos
  obtain ⟨Cb, hb⟩ := l03 χ hχ (1 / 4) 1 (by norm_num) one_pos
  have hsqrt : Tendsto (fun j : ℕ => Real.sqrt j) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  set g4 := LatticeProb.gaussFourth.toReal with hg4
  have g40 : 0 ≤ g4 := ENNReal.toReal_nonneg
  set C1 : ℝ := 16 * (|Ca| + |Cb|) with hC1
  set C4 : ℝ := 27 * (|Cs| + |Cs| + g4 * |Cp| ^ 2) with hC4
  have C10 : 0 ≤ C1 := by positivity
  have C40 : 0 ≤ C4 := by positivity
  refine ⟨1 + C1 + C4, ?_⟩
  filter_upwards [hsup, hsqrt.eventually ha, hsqrt.eventually hb, eventually_ge_atTop 16]
    with j hjs hja hjb hj16
  intro Ω _ P _ h Fl hin k hk hkj x D
  have hjr : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hN : 1 ≤ Real.sqrt j := Real.one_le_sqrt.2 (by exact_mod_cast (show 1 ≤ j by omega))
  have hN2 : Real.sqrt j ^ 2 = j := Real.sq_sqrt hjr.le
  set N := Real.sqrt j with hNdef
  set m := mlat (Vsc χ N) with hm
  set r := j - k - 1 with hr
  have hjr1 : r + k + 1 = j := by omega
  set s := Sandpile.boxFinset x (k + 1) with hs
  set w : Z4 → ℝ := Q6_age_w k x with hw
  have w0 : ∀ z, 0 ≤ w z := Q6_age_w_nonneg k x
  have w1 : ∑ z ∈ s, w z = 1 := Q6_age_w_sum k x
  set S : ℕ → Z4 → Ω → ℝ := fun i z ω => Sval (YN χ N h Fl ω) i z with hS
  -- the variables `B_i(z)`
  have hB : ∀ i, j / 2 ≤ i → i ≤ j → ∀ z : Z4,
      MemLp (fun ω => S i z ω - Fl z ω - m) 4 P ∧
      ∫ ω, (S i z ω - Fl z ω - m) ^ 4 ∂P ≤ |Cs| := by
    intro i h1 h2 z
    have h0 := hjs Ω P h Fl hin i h1 h2
    have id := (st χ hχ N hN Ω P h Fl hin z i).comp (u := fun t : ℝ => t - m)
      (measurable_id.sub_const m)
    refine ⟨id.memLp_iff.2 h0.1, ?_⟩
    have e := (id.comp (u := fun t : ℝ => t ^ 4) (measurable_id.pow_const 4)).integral_eq
    exact (e.trans_le h0.2).trans (le_abs_self _)
  have hFm : ∀ z : Z4, HasGaussianLaw (Fl z) P := fun z =>
    hin.gaussian.hasGaussianLaw_eval (Sum.inr z)
  have hSint : ∀ i, j / 2 ≤ i → i ≤ j → ∀ z : Z4, Integrable (S i z) P ∧
      ∫ ω, S i z ω ∂P = Sandpile.meanOdometer (massesLaw nuStar) i := by
    intro i h1 h2 z
    have iB : ∀ y, Integrable (fun ω => S i y ω - Fl y ω - m) P := fun y =>
      (hB i h1 h2 y).1.integrable (by norm_num)
    have iF : ∀ y, Integrable (Fl y) P := fun y => (hFm y).integrable
    have iS : ∀ y, Integrable (S i y) P := fun y =>
      (((iB y).add (iF y)).add (integrable_const m)).congr
        (Eventually.of_forall fun ω => by simp only [Pi.add_apply]; ring)
    refine ⟨iS z, ?_⟩
    have e1 : ∫ ω, S i z ω ∂P = ∫ ω, S i 0 ω ∂P := by
      have e := (st χ hχ N hN Ω P h Fl hin z i).integral_eq
      rw [integral_sub (iS z) (iF z), hin.centred_F, sub_zero] at e
      exact e
    have hstar : 0 < nuStar := by unfold nuStar; positivity
    have e2 := ((s15 χ hχ N hN Ω P h Fl hin nuStar hstar i).comp
      (measurable_pi_apply 0)).integral_eq
    simp only [Function.comp_def, div_self hstar.ne', one_mul] at e2
    have ih : Integrable (h (Vsc χ N) 0) P :=
      (hin.gaussian.hasGaussianLaw_eval (Sum.inl (Vsc χ N, 0))).integrable
    have iY : Integrable (fun ω => YN χ N h Fl ω 0) P := ih.add (iF 0)
    have eY : ∫ ω, YN χ N h Fl ω 0 ∂P = 0 := by
      unfold YN
      rw [integral_add ih (iF 0), hin.centred_h, hin.centred_F, add_zero]
    have e3 : ∫ ω, (S i 0 ω - YN χ N h Fl ω 0) ∂P = ∫ ω, S i 0 ω ∂P := by
      rw [integral_sub (iS 0) iY, eY, sub_zero]
    rw [e1, ← e3]
    exact e2.symm
  have hrj : j / 2 ≤ r := by omega
  have hrj' : r ≤ j := by omega
  have hjj : j / 2 ≤ j := Nat.div_le_self _ _
  -- the three parts of `D`
  set U : Ω → ℝ := fun ω => S j x ω - Fl x ω - m with hU
  set V : Ω → ℝ := fun ω => ∑ z ∈ s, w z * (S r z ω - Fl z ω - m) with hV
  set G : Ω → ℝ := fun ω => ∑ z ∈ s, w z * (Fl x ω - Fl z ω) with hG
  have eD : ∀ ω, D ω = S j x ω - ∑ z ∈ s, w z * S r z ω := by
    intro ω
    show S j x ω - walkPair k (Sval (YN χ N h Fl ω) r) x = _
    rw [Q6_age_pair_sum]
  have split : ∀ ω, D ω = U ω - V ω + G ω := by
    intro ω
    have e : ∑ z ∈ s, w z * (S r z ω - Fl z ω - m) - ∑ z ∈ s, w z * (Fl x ω - Fl z ω)
        = (∑ z ∈ s, w z * S r z ω) - Fl x ω - m := by
      rw [← Finset.sum_sub_distrib]
      have : ∀ z ∈ s, w z * (S r z ω - Fl z ω - m) - w z * (Fl x ω - Fl z ω)
          = w z * S r z ω - w z * (Fl x ω + m) := fun z _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_mul, w1]
      ring
    rw [eD]
    simp only [hU, hV, hG]
    linarith
  have D0 : ∀ ω, 0 ≤ D ω := by
    intro ω
    have h1 := Q6_age_sval_pair (YN χ N h Fl ω) r k x
    rw [hjr1] at h1
    exact sub_nonneg.2 h1
  have mU : MemLp U 4 P := (hB j hjj le_rfl x).1
  have mV : MemLp V 4 P :=
    memLp_finsetSum s fun z _ => (hB r hrj hrj' z).1.const_mul _
  have gG : HasGaussianLaw G P := by
    classical
    have hp : IsGaussianProcess (fun _ : Unit => G) P := by
      refine hin.gaussian.of_isGaussianProcess fun _ => ?_
      set I : Finset ((ℝ × Z4) ⊕ Z4) := (insert x s).image Sum.inr with hI
      have mx : Sum.inr x ∈ I := Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
      have mz : ∀ z ∈ s, Sum.inr z ∈ I := fun z hz =>
        Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hz)
      refine ⟨I, ∑ z ∈ s.attach, w z.1 •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨Sum.inr x, mx⟩
          - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ)
            ⟨Sum.inr z.1, mz z.1 z.2⟩), fun ω => ?_⟩
      simp only [FunLike.coe_sum, Finset.sum_apply]
      exact (Finset.sum_attach s fun z => w z * (Fl x ω - Fl z ω)).symm
    exact hp.hasGaussianLaw_eval ()
  have mG : MemLp G 4 P := gG.memLp (by norm_num)
  have mD : MemLp D 4 P :=
    ((mU.sub mV).add mG).ae_eq (Eventually.of_forall fun ω => (split ω).symm)
  have iD : Integrable D P := mD.integrable (by norm_num)
  have iD2 : Integrable (fun ω => D ω ^ 2) P := (mD.mono_exponent (by norm_num)).integrable_sq
  have iD4 := Q6_age_int4 mD
  refine ⟨mD.mono_exponent (by norm_num), ?_⟩
  -- the fourth moment
  have vU : ∫ ω, U ω ^ 4 ∂P ≤ |Cs| := (hB j hjj le_rfl x).2
  have vV : ∫ ω, V ω ^ 4 ∂P ≤ |Cs| := by
    have iz : ∀ z ∈ s, Integrable (fun ω => w z * (S r z ω - Fl z ω - m) ^ 4) P := fun z _ =>
      (Q6_age_int4 (hB r hrj hrj' z).1).const_mul _
    refine (integral_mono (Q6_age_int4 mV) (integrable_finsetSum s iz) fun ω =>
      Real.pow_arith_mean_le_arith_mean_pow_of_even s w _ (fun z _ => w0 z) w1
        (show Even 4 by decide)).trans ?_
    rw [integral_finsetSum s iz]
    refine (Finset.sum_le_sum fun z _ => ?_).trans_eq (by rw [← Finset.sum_mul, w1, one_mul])
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hB r hrj hrj' z).2 (w0 z)
  have vG2 : ∫ ω, G ω ^ 2 ∂P ≤ |Cp| := by
    have iz : ∀ z ∈ s, Integrable (fun ω => w z * (Fl x ω - Fl z ω) ^ 2) P := fun z _ =>
      (hpin N hN Ω P h Fl hin x z).1.integrable_sq.const_mul _
    refine (integral_mono (mG.mono_exponent (by norm_num)).integrable_sq
      (integrable_finsetSum s iz) fun ω =>
      Real.pow_arith_mean_le_arith_mean_pow_of_even s w _ (fun z _ => w0 z) w1
        even_two).trans ?_
    rw [integral_finsetSum s iz]
    have hz : ∀ z ∈ s, ∫ ω, w z * (Fl x ω - Fl z ω) ^ 2 ∂P
        ≤ |Cp| / N ^ 2 * (w z * ‖toE (z - x)‖ ^ 2) := by
      intro z _
      have e : ‖toE x - toE z‖ = ‖toE (z - x)‖ := by
        rw [norm_sub_rev]
        congr 1
        ext i
        simp [toE]
      have h1 := (hpin N hN Ω P h Fl hin x z).2
      rw [e] at h1
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (h1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self Cp) (sq_nonneg _)) (sq_nonneg _)))
        (w0 z)).trans_eq (by ring)
    refine (Finset.sum_le_sum hz).trans ?_
    rw [← Finset.mul_sum, hN2]
    have hsq : ∑ z ∈ s, w z * ‖toE (z - x)‖ ^ 2 ≤ j := by
      refine (Q6_age_w_sq k x).trans ?_
      exact_mod_cast (show k + 1 ≤ j by omega)
    refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq ?_
    field_simp
  have vG : ∫ ω, G ω ^ 4 ∂P ≤ g4 * |Cp| ^ 2 := by
    have g0 : ∫ ω, G ω ∂P = 0 := by
      have iz : ∀ z ∈ s, Integrable (fun ω => w z * (Fl x ω - Fl z ω)) P := fun z _ =>
        ((hFm x).integrable.sub (hFm z).integrable).const_mul _
      simp only [hG]
      rw [integral_finsetSum s iz]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [integral_const_mul, integral_sub (hFm x).integrable (hFm z).integrable,
        hin.centred_F, hin.centred_F, sub_zero, mul_zero]
    refine (Q6_age_gauss4 gG g0).trans (mul_le_mul_of_nonneg_left ?_ g40)
    exact pow_le_pow_left₀ (integral_nonneg fun ω => sq_nonneg _) vG2 2
  have v4 : ∫ ω, D ω ^ 4 ∂P ≤ C4 := by
    have iU := Q6_age_int4 mU
    have iV := Q6_age_int4 mV
    have iG := Q6_age_int4 mG
    have i12 : Integrable (fun ω => U ω ^ 4 + V ω ^ 4) P := iU.add iV
    have i123 : Integrable (fun ω => U ω ^ 4 + V ω ^ 4 + G ω ^ 4) P := i12.add iG
    refine (integral_mono iD4 (i123.const_mul 27) fun ω => ?_).trans ?_
    · show D ω ^ 4 ≤ 27 * (U ω ^ 4 + V ω ^ 4 + G ω ^ 4)
      rw [split]
      exact Q6_age_three _ _ _
    · rw [integral_const_mul, integral_add i12 iG, integral_add iU iV, hC4]
      linarith
  -- the first moment
  have v1 : ∫ ω, D ω ∂P ≤ C1 * ((k : ℝ) / j) := by
    have iz : ∀ z ∈ s, Integrable (fun ω => w z * S r z ω) P := fun z _ =>
      (hSint r hrj hrj' z).1.const_mul _
    have eq : ∫ ω, D ω ∂P = Sandpile.meanOdometer (massesLaw nuStar) j
        - Sandpile.meanOdometer (massesLaw nuStar) r := by
      simp only [eD]
      rw [integral_sub (hSint j hjj le_rfl x).1 (integrable_finsetSum s iz),
        (hSint j hjj le_rfl x).2, integral_finsetSum s iz]
      congr 1
      have : ∀ z ∈ s, ∫ ω, w z * S r z ω ∂P
          = w z * Sandpile.meanOdometer (massesLaw nuStar) r := fun z _ => by
        rw [integral_const_mul, (hSint r hrj hrj' z).2]
      rw [Finset.sum_congr rfl this, ← Finset.sum_mul, w1, one_mul]
    have f2 : ⌊(1 / 2 : ℝ) * N ^ 2⌋₊ = j / 2 := by
      rw [hN2, one_div_mul_eq_div]
      exact_mod_cast Nat.floor_div_eq_div (K := ℝ) j 2
    have f4 : ⌊(1 / 4 : ℝ) * N ^ 2⌋₊ = j / 4 := by
      rw [hN2, one_div_mul_eq_div]
      exact_mod_cast Nat.floor_div_eq_div (K := ℝ) j 4
    have a2 := hja.2
    have a4 := hjb.2
    rw [f2] at a2
    rw [f4] at a4
    have sec := Q6_age_secant (q := j / 4) (p := j / 2) (r := r) (j := j) (by omega) hrj hrj'
    set u : ℕ → ℝ := fun t => Sandpile.meanOdometer (massesLaw nuStar) t with hu
    have hd : u (j / 2) - u (j / 4) ≤ |Ca| + |Cb| := by
      have p1 := (le_abs_self _).trans (a2.trans (le_abs_self Ca))
      have p2 := (neg_le_abs _).trans (a4.trans (le_abs_self Cb))
      simp only [hu]
      linarith
    have e1 : ((j - r : ℕ) : ℝ) = k + 1 := by
      rw [show j - r = k + 1 by omega]
      push_cast
      ring
    have e2 : (j : ℝ) ≤ 8 * ((j / 2 - j / 4 : ℕ) : ℝ) := by
      exact_mod_cast (show j ≤ 8 * (j / 2 - j / 4) by omega)
    rw [eq]
    change u j - u r ≤ C1 * ((k : ℝ) / j)
    change ((j / 2 - j / 4 : ℕ) : ℝ) * (u j - u r)
      ≤ ((j - r : ℕ) : ℝ) * (u (j / 2) - u (j / 4)) at sec
    have pos : (0 : ℝ) < ((j / 2 - j / 4 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < j / 2 - j / 4 by omega)
    have key : ((j / 2 - j / 4 : ℕ) : ℝ) * (u j - u r) ≤ (2 * k) * (|Ca| + |Cb|) := by
      refine sec.trans ?_
      rw [e1]
      refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    rw [← mul_div_assoc, le_div_iff₀ hjr]
    rcases le_total (u j - u r) 0 with hneg | hpos
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg hjr.le).trans (by positivity)
    · refine (mul_le_mul_of_nonneg_left e2 hpos).trans ?_
      rw [hC1]
      linear_combination (8 : ℝ) * key
  -- interpolation
  set t : ℝ := ((k : ℝ) / j) ^ (1 / 3 : ℝ) with ht
  have t0 : 0 < t := Real.rpow_pos_of_pos (div_pos hk0 hjr) _
  have t3 : t ^ 3 = (k : ℝ) / j := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hk0 hjr).le]
    norm_num
  have point : ∀ ω, D ω ^ 2 ≤ (2 * D ω + t ^ 3 * D ω ^ 4) / (3 * t) := by
    intro ω
    rw [le_div_iff₀ (by positivity)]
    have h1 : 0 ≤ (t * D ω - 1) ^ 2 * (t * D ω + 2) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg t0.le (D0 ω)) zero_le_two)
    have h2 := mul_nonneg (D0 ω) h1
    nlinarith
  have i2 : Integrable (fun ω => 2 * D ω) P := iD.const_mul 2
  have i4 : Integrable (fun ω => t ^ 3 * D ω ^ 4) P := iD4.const_mul _
  have isum : Integrable (fun ω => 2 * D ω + t ^ 3 * D ω ^ 4) P := i2.add i4
  refine (integral_mono iD2 (isum.div_const (3 * t)) point).trans ?_
  rw [integral_div, integral_add i2 i4, integral_const_mul, integral_const_mul,
    div_le_iff₀ (by positivity)]
  rw [← t3] at v1
  have h4 := mul_le_mul_of_nonneg_left v4 (pow_nonneg t0.le 3)
  have big : 2 * C1 + C4 ≤ 3 * (1 + C1 + C4) ^ 2 := by nlinarith [mul_nonneg C10 C40]
  have h5 := mul_le_mul_of_nonneg_right big (pow_nonneg t0.le 3)
  linear_combination 2 * v1 + h4 + h5

end D4

#print axioms D4.Q6_age_holds
