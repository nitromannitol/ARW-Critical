/-
The shell lemma (l.151-193): `shell_holds : ShellPiece`, the few visits to the shell, from the run,
least action and the rate. One instruction at a time does not raise the mean of the potential
`e^{s #(reached shell sites)} g(position of the trial)`, zero once the ball of radius `m` is left.
-/
import ArwExcursions.Root

open MeasureTheory ArwMonotonicity ArwDensity ArwPoint
open scoped Topology NNReal ENNReal

namespace ArwExcursions.Shell

open Classical

/-! ### The state of the run -/

/-- The configuration, the sites reached so far, and the trial that is running: its start and the
position of its particle. -/
structure State (d : ℕ) where
  conf : Site d → Option ℕ
  W : Finset (Site d)
  trial : Option (Site d × Site d)

variable (d : ℕ) (lam m t s : ℝ)

/-- The running trial, if it is one that can go on: it started in the shell, and the site of its
particle has been reached and holds an active particle. -/
noncomputable def cur (a : State d) : Option (Site d × Site d) :=
  a.trial.filter fun p => decide (p.1 ∈ shell d lam m t ∧ p.2 ∈ a.W ∧ 0 < actives (a.conf p.2))

/-- The site toppled next: that of the trial, else any site with an active particle. -/
noncomputable def pick (a : State d) : Option (Site d) :=
  match cur d lam m t a with
  | some p => some p.2
  | none => if h : ∃ z, 0 < actives (a.conf z) then some h.choose else none

/-- The state after the instruction `i`. -/
noncomputable def next (a : State d) (i : Instr d) : State d :=
  match pick d lam m t a with
  | none => a
  | some z =>
    match i with
    | none => ⟨useInstr d z none a.conf, a.W, none⟩
    | some p => ⟨useInstr d z (some p) a.conf, insert (nbr z p) a.W,
        match cur d lam m t a with
        | some c => some (c.1, nbr z p)
        | none =>
          if nbr z p ∉ a.W ∧ nbr z p ∈ shell d lam m t then some (nbr z p, nbr z p) else none⟩

/-- The initial state: `n` active particles at the origin. -/
noncomputable def init (n : ℕ) : State d :=
  ⟨fun x => some ((Pi.single 0 n : Site d → ℕ) x),
    if n = 0 then ∅ else {0}, none⟩

/-! ### The potential -/

/-- `u = x / |x|`. -/
noncomputable def dirOf (x : Site d) : E d := ‖toE d x‖⁻¹ • toE d x

/-- `G = q / (1 - (1-q) e^s)`, with `q = lam / (1 + lam)`. -/
noncomputable def bigG : ℝ :=
  lam / (1 + lam) / (1 - (1 - lam / (1 + lam)) * Real.exp s)

/-- `g(v) = G (1 - exp(a (w - h - 1)))`, where `w = u · v`. -/
noncomputable def gval (a h w : ℝ) : ℝ := bigG lam s * (1 - Real.exp (a * (w - h - 1)))

/-- `u · (y - x)`. -/
noncomputable def proj (x y : Site d) : ℝ := ∑ i, dirOf d x i * ((y i : ℝ) - (x i : ℝ))

/-- The factor of a running trial. -/
noncomputable def factor (x y : Site d) : ℝ :=
  gval lam s (rateRoot d lam (dirOf d x)) (t * bRate d lam (dirOf d x)) (proj d x y)

/-- The number of reached sites of the shell. -/
noncomputable def nShell (a : State d) : ℕ := (a.W.filter fun x => x ∈ shell d lam m t).card

/-- The potential `Φ`; zero once a reached site is outside the ball of radius `m`. -/
noncomputable def pot (a : State d) : ℝ≥0∞ :=
  if ∀ w ∈ a.W, ‖toE d w‖ ≤ m then
    ENNReal.ofReal (Real.exp (s * nShell d lam m t a) *
      match cur d lam m t a with
      | some c => factor d lam t s c.1 c.2
      | none => 1)
  else 0

/-! ### The three inequalities of step 3 -/

/-- The denominator of `G` stays away from zero, and `e^s ≤ 1 + 2 s`. -/
lemma denom_ge (hlam : 0 < lam) (hs0 : 0 ≤ s) (hs : s ≤ lam / (1 + lam) / 4) :
    lam / (1 + lam) / 2 ≤ 1 - (1 - lam / (1 + lam)) * Real.exp s ∧ Real.exp s ≤ 1 + 2 * s := by
  set q := lam / (1 + lam) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one (by positivity)]; linarith
  have hs1 : s ≤ 1 := by linarith
  have he : Real.exp s ≤ 1 + 2 * s := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := s) (by rw [abs_of_nonneg hs0]; exact hs1)
    have h' := (abs_le.1 h).2
    nlinarith
  refine ⟨?_, he⟩
  have h1 : (1 - q) * Real.exp s ≤ (1 - q) * (1 + q / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

lemma one_le_bigG (hlam : 0 < lam) (hs0 : 0 ≤ s) (hs : s ≤ lam / (1 + lam) / 4) :
    1 ≤ bigG lam s := by
  have h := (denom_ge lam s hlam hs0 hs).1
  have hq0 : 0 < lam / (1 + lam) := by positivity
  have hq1 : lam / (1 + lam) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h1 : 1 - lam / (1 + lam) ≤ (1 - lam / (1 + lam)) * Real.exp s :=
    le_mul_of_one_le_right (by linarith) (Real.one_le_exp hs0)
  unfold bigG
  rw [one_le_div (by linarith)]
  linarith

/-- `e^s G ≤ 1 + 4 s / q`. -/
lemma exp_mul_bigG_le (hlam : 0 < lam) (hs0 : 0 ≤ s) (hs : s ≤ lam / (1 + lam) / 4) :
    Real.exp s * bigG lam s ≤ 1 + 4 * s / (lam / (1 + lam)) := by
  obtain ⟨h, he⟩ := denom_ge lam s hlam hs0 hs
  unfold bigG
  set q := lam / (1 + lam) with hq
  have hq0 : 0 < q := by positivity
  set D := 1 - (1 - q) * Real.exp s with hD
  have hD0 : 0 < D := by linarith
  rw [← mul_div_assoc, div_le_iff₀ hD0]
  have h2 : 2 * s ≤ 4 * s / q * D := by
    have : 4 * s / q * (q / 2) = 2 * s := by field_simp; ring
    rw [← this]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have e : Real.exp s * q = D + (Real.exp s - 1) := by rw [hD]; ring
  rw [e, add_mul, one_mul]
  linarith

/-- Inside `w ≤ h + 1` the function `g` is nonnegative. -/
lemma gval_nonneg (hlam : 0 < lam) (hs0 : 0 ≤ s) (hs : s ≤ lam / (1 + lam) / 4) {a h w : ℝ}
    (ha : 0 ≤ a) (hw : w ≤ h + 1) : 0 ≤ gval lam s a h w := by
  have hG := one_le_bigG lam s hlam hs0 hs
  have : Real.exp (a * (w - h - 1)) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos ha (by linarith))
  exact mul_nonneg (by linarith) (by linarith)

/-- A new site of the shell which starts a trial: `e^s g(0) ≤ 1`. -/
lemma exp_mul_gval_le_one (hlam : 0 < lam) {t amax a h : ℝ} (ht : 0 ≤ t) (ha : 0 < a)
    (ha' : a ≤ amax) (hah : a * h = t)
    (hs : s = lam / (1 + lam) * Real.exp (-amax) / 4 * Real.exp (-t)) :
    Real.exp s * gval lam s a h 0 ≤ 1 := by
  have hq0 : 0 < lam / (1 + lam) := by positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hsle : s ≤ lam / (1 + lam) / 4 := by
    have h1 : Real.exp (-amax) * Real.exp (-t) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.2 (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (by positivity : 0 < lam / (1 + lam) / 4))
    rw [hs]; linarith
  have hG := one_le_bigG lam s hlam hs0 hsle
  have hG' := exp_mul_bigG_le lam s hlam hs0 hsle
  have h4 : 4 * s / (lam / (1 + lam)) = Real.exp (-amax) * Real.exp (-t) := by
    rw [div_eq_iff hq0.ne', hs]; ring
  have he : Real.exp (-amax) * Real.exp (-t) ≤ Real.exp (a * (0 - h - 1)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : a * (0 - h - 1) = -(a * h) - a := by ring
    rw [this, hah]; linarith
  have h1 : 1 ≤ Real.exp s * bigG lam s :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp hs0) hG
  have h2 := mul_le_mul h1 he (by positivity) (by linarith : 0 ≤ Real.exp s * bigG lam s)
  unfold gval
  nlinarith

/-- One jump: `q + (1-q) e^s (mean of g over the neighbours) ≤ g`. -/
lemma gval_step (hd : 1 ≤ d) (hlam : 0 < lam) (hs0 : 0 ≤ s) (hs : s ≤ lam / (1 + lam) / 4)
    (u : E d) (a h w : ℝ) (hC : 1 + lam ≤ (∑ i, Real.cosh (a * u i)) / d) :
    lam / (1 + lam) + ∑ p : Fin d × Bool, 1 / ((1 + lam) * (2 * d)) *
        (Real.exp s * gval lam s a h (w + u p.1 * if p.2 then 1 else -1))
      ≤ gval lam s a h w := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hl1 : (0 : ℝ) < 1 + lam := by linarith
  have hG := one_le_bigG lam s hlam hs0 hs
  have hq : lam / (1 + lam) = bigG lam s * (1 - (1 - lam / (1 + lam)) * Real.exp s) := by
    have h' := (denom_ge lam s hlam hs0 hs).1
    have : 0 < lam / (1 + lam) := by positivity
    unfold bigG
    rw [div_mul_cancel₀]
    exact ne_of_gt (by linarith)
  have h1q : 1 - lam / (1 + lam) = 1 / (1 + lam) := by
    rw [one_sub_div hl1.ne', add_sub_cancel_right]
  set G := bigG lam s with hGdef
  set Ev := Real.exp (a * (w - h - 1)) with hEv
  have hsum : ∑ p : Fin d × Bool, Real.exp (a * (w + (u p.1 * if p.2 then 1 else -1) - h - 1))
      = Ev * (2 * ∑ i, Real.cosh (a * u i)) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    have e1 : a * (w + u i * 1 - h - 1) = a * (w - h - 1) + a * u i := by ring
    have e2 : a * (w + u i * -1 - h - 1) = a * (w - h - 1) + -(a * u i) := by ring
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [e1, e2, Real.exp_add, Real.exp_add, Real.cosh_eq, hEv]
    ring
  have hcard : ∑ _p : Fin d × Bool, (1 : ℝ) = 2 * d := by
    simp [mul_comm]
  have hlhs : ∑ p : Fin d × Bool, 1 / ((1 + lam) * (2 * d)) *
        (Real.exp s * gval lam s a h (w + u p.1 * if p.2 then 1 else -1))
      = 1 / ((1 + lam) * (2 * d)) * Real.exp s * G *
          (2 * d - Ev * (2 * ∑ i, Real.cosh (a * u i))) := by
    have e : 2 * (d : ℝ) - Ev * (2 * ∑ i, Real.cosh (a * u i))
        = ∑ p : Fin d × Bool, (1 - Real.exp (a * (w + (u p.1 * if p.2 then 1 else -1) - h - 1))) := by
      rw [Finset.sum_sub_distrib, hsum, hcard]
    rw [e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [gval, ← hGdef]
    ring
  have hC' : (1 + lam) * d ≤ ∑ i, Real.cosh (a * u i) := (le_div_iff₀ hd0).1 hC
  have hmono : 1 / ((1 + lam) * (2 * d)) * Real.exp s * G *
        (2 * d - Ev * (2 * ∑ i, Real.cosh (a * u i)))
      ≤ 1 / ((1 + lam) * (2 * d)) * Real.exp s * G * (2 * d - Ev * (2 * ((1 + lam) * d))) := by
    apply mul_le_mul_of_nonneg_left
    · have := mul_le_mul_of_nonneg_left hC' (by positivity : (0 : ℝ) ≤ Ev * 2)
      nlinarith
    · have : 0 ≤ G := by linarith
      positivity
  have hfin : 1 / ((1 + lam) * (2 * d)) * Real.exp s * G * (2 * d - Ev * (2 * ((1 + lam) * d)))
      = (1 - lam / (1 + lam)) * Real.exp s * G - Real.exp s * G * Ev := by
    rw [h1q]
    field_simp
    try ring
  have hge : G * Ev ≤ Real.exp s * G * Ev := by
    have : 0 ≤ G * Ev := mul_nonneg (by linarith) (Real.exp_pos _).le
    rw [mul_assoc]
    exact le_mul_of_one_le_left this (Real.one_le_exp hs0)
  have hg : gval lam s a h w = G - G * Ev := by
    simp only [gval, ← hGdef, ← hEv]; ring
  rw [hlhs, hg]
  linear_combination hmono + hge + hfin + hq

/-! ### Geometry of the trial -/

lemma norm_dirOf {x : Site d} (hx : x ≠ 0) : ‖dirOf d x‖ = 1 := by
  have h : toE d x ≠ 0 := by
    intro h
    apply hx
    funext i
    have := congrArg (fun v : E d => v i) h
    simpa [toE] using this
  rw [dirOf, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

lemma proj_le (x y : Site d) (hx : x ≠ 0) : proj d x y ≤ ‖toE d y‖ - ‖toE d x‖ := by
  have h1 : proj d x y = inner ℝ (dirOf d x) (toE d y - toE d x) := by
    simp [proj, PiLp.inner_apply, toE, mul_comm]
  have h2 : inner ℝ (dirOf d x) (toE d x) = ‖toE d x‖ := by
    rw [dirOf, real_inner_smul_left, real_inner_self_eq_norm_mul_norm]
    rcases eq_or_ne ‖toE d x‖ 0 with h | h
    · simp [h]
    · rw [inv_mul_cancel_left₀ h]
  have h3 := real_inner_le_norm (dirOf d x) (toE d y)
  rw [norm_dirOf d hx, one_mul] at h3
  rw [h1, inner_sub_right, h2]
  linarith

lemma proj_nbr (x y : Site d) (p : Fin d × Bool) :
    proj d x (nbr y p) = proj d x y + dirOf d x p.1 * (if p.2 then 1 else -1) := by
  have h : ∀ i, dirOf d x i * (((nbr y p) i : ℝ) - (x i : ℝ))
      = dirOf d x i * ((y i : ℝ) - (x i : ℝ))
        + if i = p.1 then dirOf d x p.1 * (if p.2 then 1 else -1) else 0 := by
    intro i
    by_cases hi : i = p.1
    · subst hi
      rw [ite_eq_left rfl, nbr, Function.update_self]
      split_ifs <;> push_cast <;> ring
    · rw [ite_eq_right hi, nbr, Function.update_of_ne hi, add_zero]
  unfold proj
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-! ### The run -/

lemma cur_eq_some {a : State d} {c : Site d × Site d} (h : cur d lam m t a = some c) :
    a.trial = some c ∧ c.1 ∈ shell d lam m t ∧ c.2 ∈ a.W ∧ 0 < actives (a.conf c.2) := by
  unfold cur at h
  rw [Option.filter_eq_some_iff] at h
  exact ⟨h.1, of_decide_eq_true h.2⟩

lemma cur_of (a : State d) (c : Site d × Site d) (h : a.trial = some c)
    (h1 : c.1 ∈ shell d lam m t) (h2 : c.2 ∈ a.W) (h3 : 0 < actives (a.conf c.2)) :
    cur d lam m t a = some c := by
  unfold cur
  rw [Option.filter_eq_some_iff]
  exact ⟨h, decide_eq_true ⟨h1, h2, h3⟩⟩

lemma cur_of_trial_none (a : State d) (h : a.trial = none) : cur d lam m t a = none := by
  simp [cur, h]

lemma pick_active {a : State d} {z : Site d} (h : pick d lam m t a = some z) :
    0 < actives (a.conf z) := by
  unfold pick at h
  split at h
  · next c hc =>
    obtain rfl := Option.some.inj h
    exact (cur_eq_some d lam m t hc).2.2.2
  · split_ifs at h with he
    obtain rfl := Option.some.inj h
    exact he.choose_spec

lemma no_active_of_pick_none {a : State d} (h : pick d lam m t a = none) (x : Site d) :
    actives (a.conf x) = 0 := by
  unfold pick at h
  split at h
  · simp at h
  · split_ifs at h with he
    by_contra hx
    exact he ⟨x, Nat.pos_of_ne_zero hx⟩

lemma next_conf {a : State d} {z : Site d} (h : pick d lam m t a = some z) (i : Instr d) :
    (next d lam m t a i).conf = useInstr d z i a.conf := by
  unfold next
  rw [h]
  cases i <;> rfl

lemma next_none {a : State d} {z : Site d} (h : pick d lam m t a = some z) :
    next d lam m t a none = ⟨useInstr d z none a.conf, a.W, none⟩ := by
  unfold next; rw [h]

lemma next_some_W {a : State d} {z : Site d} (h : pick d lam m t a = some z) (p : Fin d × Bool) :
    (next d lam m t a (some p)).W = insert (nbr z p) a.W := by
  unfold next; rw [h]

lemma next_some_trial {a : State d} {z : Site d} (h : pick d lam m t a = some z)
    (p : Fin d × Bool) :
    (next d lam m t a (some p)).trial =
      match cur d lam m t a with
      | some c => some (c.1, nbr z p)
      | none =>
        if nbr z p ∉ a.W ∧ nbr z p ∈ shell d lam m t then some (nbr z p, nbr z p) else none := by
  unfold next; rw [h]

lemma actives_useInstr_target (z : Site d) (p : Fin d × Bool) (η : Site d → Option ℕ) :
    0 < actives (useInstr d z (some p) η (nbr z p)) := by
  simp only [useInstr, Function.update_self]
  generalize Function.update η z (some (actives (η z) - 1)) (nbr z p) = o
  cases o <;> simp [arrive, actives]

lemma lintegral_instrLaw (f : Instr d → ℝ≥0∞) :
    ∫⁻ i, f i ∂instrLaw d lam = ENNReal.ofReal (lam / (1 + lam)) * f none
      + ∑ p : Fin d × Bool, ENNReal.ofReal (1 / ((1 + lam) * (2 * d))) * f (some p) := by
  unfold instrLaw
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_finsetSum_measure,
    lintegral_dirac' _ measurable_from_top]
  simp only [lintegral_smul_measure, lintegral_dirac' _ (measurable_from_top (f := f)),
    smul_eq_mul]

/-! ### The steps -/

/-- Step 3: one instruction does not raise the mean of `Φ`. -/
lemma stepMean_le (hd : 1 ≤ d) (hlam : 0 < lam) (ht : 0 ≤ t)
    {amax : ℝ} (hroot : ∀ u : E d, ‖u‖ = 1 → 0 < rateRoot d lam u ∧ rateRoot d lam u ≤ amax ∧
      1 + lam ≤ (∑ i, Real.cosh (rateRoot d lam u * u i)) / d)
    (hs : s = lam / (1 + lam) * Real.exp (-amax) / 4 * Real.exp (-t))
    (hs0 : 0 ≤ s) (hsle : s ≤ lam / (1 + lam) / 4) (a : State d) :
    stepMean d lam (pick d lam m t) (next d lam m t) (pot d lam m t s) a ≤ pot d lam m t s a := by
  unfold stepMean
  rcases hz : pick d lam m t a with _ | z
  · exact le_rfl
  dsimp only
  by_cases hW : ∀ w ∈ a.W, ‖toE d w‖ ≤ m
  swap
  · have h0 : ∀ i, pot d lam m t s (next d lam m t a i) = 0 := by
      intro i
      unfold pot
      rw [ite_eq_right]
      intro h
      refine hW fun w hw => h w ?_
      rcases i with _ | p
      · rw [next_none d lam m t hz]; exact hw
      · rw [next_some_W d lam m t hz]; exact Finset.mem_insert_of_mem hw
    simp [h0]
  rw [lintegral_instrLaw]
  set N := nShell d lam m t a with hN
  set Ex := Real.exp (s * N) with hEx
  have hEx0 : 0 < Ex := Real.exp_pos _
  have hq0 : 0 < lam / (1 + lam) := by positivity
  have hw0 : 0 ≤ 1 / ((1 + lam) * (2 * d)) := by positivity
  have hnone : pot d lam m t s (next d lam m t a none) = ENNReal.ofReal Ex := by
    rw [next_none d lam m t hz]
    unfold pot
    rw [cur_of_trial_none d lam m t ⟨useInstr d z none a.conf, a.W, none⟩ rfl]
    dsimp only
    rw [ite_eq_left hW, mul_one]
    rfl
  have hcount : ∀ p : Fin d × Bool,
      nShell d lam m t (next d lam m t a (some p)) ≤ N + 1 ∧
      (nbr z p ∈ a.W ∨ nbr z p ∉ shell d lam m t →
        nShell d lam m t (next d lam m t a (some p)) = N) := by
    intro p
    classical
    unfold nShell at hN ⊢
    rw [next_some_W d lam m t hz, hN, Finset.filter_insert]
    split_ifs with h
    · refine ⟨Finset.card_insert_le _ _, fun h' => ?_⟩
      rcases h' with h' | h'
      · rw [Finset.insert_eq_of_mem (Finset.mem_filter.2 ⟨h', h⟩)]
      · exact absurd h h'
    · exact ⟨Nat.le_succ _, fun _ => rfl⟩
  have hexp : Real.exp (s * ((N : ℝ) + 1)) = Ex * Real.exp s := by
    rw [hEx, ← Real.exp_add]; ring_nf
  have hmono : ∀ k : ℕ, k ≤ N + 1 → Real.exp (s * k) ≤ Ex * Real.exp s := by
    intro k hk
    rw [← hexp]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hs0)
  rcases hc : cur d lam m t a with _ | c
  · -- no trial is running
    have hpa : pot d lam m t s a = ENNReal.ofReal Ex := by
      unfold pot
      rw [ite_eq_left hW, hc]
      simp only [mul_one]
      rfl
    have hsome : ∀ p, pot d lam m t s (next d lam m t a (some p)) ≤ ENNReal.ofReal Ex := by
      intro p
      unfold pot
      split_ifs with hW'
      swap
      · exact zero_le
      apply ENNReal.ofReal_le_ofReal
      have htr := next_some_trial d lam m t hz p
      rw [hc] at htr
      dsimp only at htr
      split_ifs at htr with hnew
      · have hx0 : nbr z p ≠ 0 := hnew.2.1
        have hcur : cur d lam m t (next d lam m t a (some p)) = some (nbr z p, nbr z p) := by
          refine cur_of d lam m t _ _ htr hnew.2 ?_ ?_
          · rw [next_some_W d lam m t hz]; exact Finset.mem_insert_self _ _
          · rw [next_conf d lam m t hz]; exact actives_useInstr_target d z p _
        rw [hcur]
        dsimp only
        obtain ⟨hapos, hale, -⟩ := hroot _ (norm_dirOf d hx0)
        have hproj : proj d (nbr z p) (nbr z p) = 0 := by simp [proj]
        have h1 : Real.exp s * factor d lam t s (nbr z p) (nbr z p) ≤ 1 := by
          unfold factor
          rw [hproj]
          refine exp_mul_gval_le_one lam s hlam ht hapos hale ?_ hs
          rw [bRate, mul_left_comm, mul_inv_cancel₀ hapos.ne', mul_one]
        have h2 : 0 ≤ factor d lam t s (nbr z p) (nbr z p) := by
          unfold factor
          rw [hproj]
          refine gval_nonneg lam s hlam hs0 hsle hapos.le ?_
          have : 0 ≤ t * bRate d lam (dirOf d (nbr z p)) :=
            mul_nonneg ht (inv_nonneg.2 hapos.le)
          linarith
        calc _ ≤ (Ex * Real.exp s) * factor d lam t s (nbr z p) (nbr z p) :=
              mul_le_mul_of_nonneg_right (hmono _ (hcount p).1) h2
          _ = Ex * (Real.exp s * factor d lam t s (nbr z p) (nbr z p)) := by ring
          _ ≤ Ex := mul_le_of_le_one_right hEx0.le h1
      · rw [cur_of_trial_none d lam m t _ htr]
        dsimp only
        rw [mul_one, (hcount p).2]
        rcases not_and_or.1 hnew with h | h
        · exact Or.inl (not_not.1 h)
        · exact Or.inr h
    rw [hpa, hnone]
    have hsum : ∑ p : Fin d × Bool, ENNReal.ofReal (1 / ((1 + lam) * (2 * d)))
        * pot d lam m t s (next d lam m t a (some p))
        ≤ ∑ _p : Fin d × Bool, ENNReal.ofReal (1 / ((1 + lam) * (2 * d)) * Ex) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [ENNReal.ofReal_mul hw0]
      exact mul_le_mul_right (hsome p) _
    refine (add_le_add le_rfl hsum).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hq0.le,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hw0 hEx0.le),
      ← ENNReal.ofReal_add (mul_nonneg hq0.le hEx0.le)
        (Finset.sum_nonneg fun _ _ => mul_nonneg hw0 hEx0.le)]
    congr 1
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hl1 : (1 + lam) ≠ 0 := by positivity
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast
    field_simp
    try ring
  · -- a trial is running
    obtain ⟨htrial, hx, hyW, -⟩ := cur_eq_some d lam m t hc
    have hzc : z = c.2 := by
      unfold pick at hz
      rw [hc] at hz
      exact (Option.some.inj hz).symm
    have hx0 : c.1 ≠ 0 := hx.1
    obtain ⟨hapos, -, hC⟩ := hroot _ (norm_dirOf d hx0)
    set u := dirOf d c.1 with hu
    set av := rateRoot d lam u with hav
    set h := t * bRate d lam u with hh
    set w := proj d c.1 z with hw
    have hwh : w ≤ h := by
      have h1 : w ≤ ‖toE d z‖ - ‖toE d c.1‖ := proj_le d c.1 z hx0
      have h2 : ‖toE d z‖ ≤ m := hW z (by rw [hzc]; exact hyW)
      have h3 : m - h ≤ ‖toE d c.1‖ := hx.2.1
      linarith
    have hpa : pot d lam m t s a = ENNReal.ofReal (Ex * gval lam s av h w) := by
      unfold pot
      rw [ite_eq_left hW, hc]
      dsimp only
      rw [← hzc]
      rfl
    have hu1 : ∀ i, |u i| ≤ 1 := by
      intro i
      have h1 : ‖u‖ = 1 := norm_dirOf d hx0
      have h2 : ‖u i‖ ≤ ‖u‖ := PiLp.norm_apply_le u i
      rwa [h1, Real.norm_eq_abs] at h2
    set g : Fin d × Bool → ℝ := fun p => gval lam s av h (w + u p.1 * if p.2 then 1 else -1)
      with hg
    have hg0 : ∀ p, 0 ≤ g p := by
      intro p
      refine gval_nonneg lam s hlam hs0 hsle hapos.le ?_
      have h1 : u p.1 * (if p.2 then (1 : ℝ) else -1) ≤ 1 := by
        have := abs_le.1 (hu1 p.1)
        split_ifs <;> linarith [this.1, this.2]
      linarith
    have hsome : ∀ p, pot d lam m t s (next d lam m t a (some p))
        ≤ ENNReal.ofReal (Ex * (Real.exp s * g p)) := by
      intro p
      unfold pot
      split_ifs with hW'
      swap
      · exact zero_le
      apply ENNReal.ofReal_le_ofReal
      have htr := next_some_trial d lam m t hz p
      rw [hc] at htr
      dsimp only at htr
      have hcur : cur d lam m t (next d lam m t a (some p)) = some (c.1, nbr z p) := by
        refine cur_of d lam m t _ _ htr hx ?_ ?_
        · rw [next_some_W d lam m t hz]; exact Finset.mem_insert_self _ _
        · rw [next_conf d lam m t hz]; exact actives_useInstr_target d z p _
      rw [hcur]
      dsimp only
      have hf : factor d lam t s c.1 (nbr z p) = g p :=
        congrArg (gval lam s av h) (proj_nbr d c.1 z p)
      rw [hf, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hmono _ (hcount p).1) (hg0 p)
    rw [hpa, hnone]
    have hterm : ∀ p, 0 ≤ 1 / ((1 + lam) * (2 * d)) * (Ex * (Real.exp s * g p)) := fun p =>
      mul_nonneg hw0 (mul_nonneg hEx0.le (mul_nonneg (Real.exp_pos _).le (hg0 p)))
    have hsum : ∑ p : Fin d × Bool, ENNReal.ofReal (1 / ((1 + lam) * (2 * d)))
        * pot d lam m t s (next d lam m t a (some p))
        ≤ ∑ p : Fin d × Bool,
          ENNReal.ofReal (1 / ((1 + lam) * (2 * d)) * (Ex * (Real.exp s * g p))) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [ENNReal.ofReal_mul hw0]
      exact mul_le_mul_right (hsome p) _
    refine (add_le_add le_rfl hsum).trans ?_
    rw [← ENNReal.ofReal_mul hq0.le,
      ← ENNReal.ofReal_sum_of_nonneg (fun p _ => hterm p),
      ← ENNReal.ofReal_add (mul_nonneg hq0.le hEx0.le) (Finset.sum_nonneg fun p _ => hterm p)]
    apply ENNReal.ofReal_le_ofReal
    have hstep := gval_step d lam s hd hlam hs0 hsle u av h w hC
    have e : lam / (1 + lam) * Ex + ∑ p : Fin d × Bool,
          1 / ((1 + lam) * (2 * d)) * (Ex * (Real.exp s * g p))
        = Ex * (lam / (1 + lam) + ∑ p : Fin d × Bool,
          1 / ((1 + lam) * (2 * d)) * (Real.exp s * g p)) := by
      rw [mul_add, Finset.mul_sum]
      exact congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun p _ => by ring)
    rw [e]
    exact mul_le_mul_of_nonneg_left hstep hEx0.le

/-- Step 4: the mean of `Φ` after `k` steps is at most one. -/
lemma lintegral_pot_le (hrun : RunStatement) (hd : 1 ≤ d) (hlam : 0 < lam) (n k : ℕ)
    (h : ∀ a, stepMean d lam (pick d lam m t) (next d lam m t) (pot d lam m t s) a
      ≤ pot d lam m t s a) :
    ∫⁻ ins, pot d lam m t s
        (runState d (pick d lam m t) (next d lam m t) (init d n) ins k).1 ∂instrMeasure d lam
      ≤ 1 := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (instrMeasure d lam) := by
    unfold instrMeasure; infer_instance
  induction k with
  | zero =>
    have h0 : pot d lam m t s (init d n) ≤ 1 := by
      classical
      have hc : nShell d lam m t (init d n) = 0 := by
        unfold nShell
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hS
        refine hS.1 ?_
        simp only [init] at hx
        split_ifs at hx
        · simp at hx
        · simpa using hx
      unfold pot
      split_ifs
      · rw [cur_of_trial_none d lam m t (init d n) rfl, hc]
        simp
      · exact zero_le
    simp only [runState]
    rw [lintegral_const, measure_univ, mul_one]
    exact h0
  | succ k ih =>
    rw [(hrun d lam hd hlam _ (pick d lam m t) (next d lam m t) (init d n)
      (pot d lam m t s) k).2]
    exact (lintegral_mono fun ins => h _).trans ih

/-- The reached sites are those with an active particle or an instruction used. -/
lemma run_inv (n : ℕ) (ins : Site d → ℕ → Instr d) (k : ℕ) :
    let S := runState d (pick d lam m t) (next d lam m t) (init d n) ins k
    (∀ x, 0 < actives (S.1.conf x) → x ∈ S.1.W) ∧ (∀ x, S.2 x ≠ 0 → x ∈ S.1.W) ∧
      ∀ x ∈ S.1.W, S.2 x ≠ 0 ∨ 0 < actives (S.1.conf x) := by
  induction k with
  | zero =>
    have h : ∀ x, x ∈ (init d n).W ↔ 0 < actives ((init d n).conf x) := by
      intro x
      simp only [init, actives, Option.getD_some]
      by_cases hn : n = 0
      · subst hn; simp
      · rw [ite_eq_right hn, Finset.mem_singleton]
        by_cases hx : x = 0
        · subst hx; simp [Nat.pos_of_ne_zero hn]
        · simp [hx]
    exact ⟨fun x hx => (h x).2 hx, fun x hx => absurd rfl hx, fun x hx => Or.inr ((h x).1 hx)⟩
  | succ k ih =>
    simp only [runState]
    set S := runState d (pick d lam m t) (next d lam m t) (init d n) ins k with hS
    obtain ⟨h1, h2, h3⟩ := ih
    rcases hz : pick d lam m t S.1 with _ | z
    · exact ⟨h1, h2, h3⟩
    dsimp only
    have hza := pick_active d lam m t hz
    have hzW : z ∈ S.1.W := h1 z hza
    have hupd : ∀ x, x ≠ z → Function.update S.2 z (S.2 z + 1) x = S.2 x :=
      fun x hx => Function.update_of_ne hx _ _
    have hupz : Function.update S.2 z (S.2 z + 1) z ≠ 0 := by
      rw [Function.update_self]; omega
    rw [next_conf d lam m t hz]
    rcases hi : ins z (S.2 z) with _ | p
    · rw [next_none d lam m t hz]
      have hother : ∀ x, x ≠ z → useInstr d z none S.1.conf x = S.1.conf x :=
        fun x hx => Function.update_of_ne hx _ _
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
      · by_cases h : x = z
        · exact h ▸ hzW
        · rw [hother x h] at hx; exact h1 x hx
      · by_cases h : x = z
        · exact h ▸ hzW
        · rw [hupd x h] at hx; exact h2 x hx
      · by_cases h : x = z
        · exact Or.inl (h ▸ hupz)
        · rw [hupd x h, hother x h]; exact h3 x hx
    · rw [next_some_W d lam m t hz]
      have hother : ∀ x, x ≠ z → x ≠ nbr z p → useInstr d z (some p) S.1.conf x = S.1.conf x := by
        intro x hx hx'
        simp only [useInstr]
        rw [Function.update_of_ne hx', Function.update_of_ne hx]
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
      · rw [Finset.mem_insert]
        by_cases h : x = z
        · exact Or.inr (h ▸ hzW)
        by_cases h' : x = nbr z p
        · exact Or.inl h'
        rw [hother x h h'] at hx; exact Or.inr (h1 x hx)
      · rw [Finset.mem_insert]
        by_cases h : x = z
        · exact Or.inr (h ▸ hzW)
        · rw [hupd x h] at hx; exact Or.inr (h2 x hx)
      · by_cases h : x = z
        · exact Or.inl (h ▸ hupz)
        by_cases h' : x = nbr z p
        · rw [h']; exact Or.inr (actives_useInstr_target d z p _)
        rw [hupd x h, hother x h h']
        exact h3 x ((Finset.mem_insert.1 hx).resolve_left h')

/-- Step 5: once the run is long enough, `Φ` is at least `e^{sk}` on the event. -/
lemma pot_eventually (hlink : RunLinkStatement) (hleast : LeastActionStatement)
    (hs : 0 ≤ s) (n k : ℕ) (ins : Site d → ℕ → Instr d)
    (hfin : (visited d n ins).Finite) (hodo : ∀ x, odometer d (source d n ins) x ≠ ⊤)
    (hrad : outRad d (visited d n ins) ≤ m)
    (hk : k ≤ (visited d n ins ∩ shell d lam m t).ncard) :
    ∃ N : ℕ, ∀ j, N ≤ j → ENNReal.ofReal (Real.exp (s * k)) ≤
      pot d lam m t s (runState d (pick d lam m t) (next d lam m t) (init d n) ins j).1 := by
  classical
  refine ⟨∑ x ∈ hfin.toFinset, (odometer d (source d n ins) x).toNat + 1, fun j hj => ?_⟩
  obtain ⟨l, -, hlen, hleg, hrl, hstab⟩ := hlink d _ (pick d lam m t) (next d lam m t)
    (init d n) State.conf (Pi.single 0 n) rfl
    (fun a x h => pick_active d lam m t h) (fun a x i h => next_conf d lam m t h i) ins j
  set S := runState d (pick d lam m t) (next d lam m t) (init d n) ins j with hS
  have hlegal : Legal d l.toFinset (source d n ins) l :=
    hleg l.toFinset fun x hx => List.mem_toFinset.2 hx
  have hcount : ∀ x, (l.count x : ℕ∞) ≤ odometer d (source d n ins) x := by
    intro x
    refine le_trans ?_ (le_iSup (fun V => odoV d V (source d n ins) x) l.toFinset)
    exact le_iSup₂ (f := fun (l' : List (Site d)) (_ : Legal d l.toFinset (source d n ins) l') =>
      (l'.count x : ℕ∞)) l hlegal
  have hlength : l.length ≤ ∑ x ∈ hfin.toFinset, (odometer d (source d n ins) x).toNat := by
    have hsub : l.toFinset ⊆ hfin.toFinset := by
      intro x hx
      rw [Set.Finite.mem_toFinset]
      intro h0
      have h1 := hcount x
      rw [h0, nonpos_iff_eq_zero, Nat.cast_eq_zero, List.count_eq_zero] at h1
      exact h1 (List.mem_toFinset.1 hx)
    rw [← List.sum_toFinset_count_eq_length]
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) (Finset.sum_le_sum_of_subset hsub)
    have := ENat.toNat_le_toNat (hcount x) (hodo x)
    simpa using this
  have hstop : pick d lam m t S.1 = none := by
    by_contra h
    have := hlen h
    omega
  have hna : ∀ x, actives (S.1.conf x) = 0 := no_active_of_pick_none d lam m t hstop
  have hstable : ∀ x, actives ((runList d (source d n ins) l).1 x) = 0 :=
    hstab (fun a h x => no_active_of_pick_none d lam m t h x) hstop
  have hodol : ∀ x, odometer d (source d n ins) x = l.count x :=
    hleast d _ l.toFinset l hlegal hstable
  have hS2 : ∀ x, S.2 x = l.count x := by
    intro x
    have h := congrArg (fun z => z.2 x) hrl
    exact h.symm.trans (runList_snd _ l x)
  have hvis : ∀ x, x ∈ S.1.W ↔ x ∈ visited d n ins := by
    intro x
    have hx : x ∈ visited d n ins ↔ S.2 x ≠ 0 := by
      show odometer d (source d n ins) x ≠ 0 ↔ _
      simp [hodol x, hS2 x]
    obtain ⟨-, h2, h3⟩ := run_inv d lam m t n ins j
    rw [hx]
    refine ⟨fun h => ?_, fun h => h2 x h⟩
    rcases h3 x h with h' | h'
    · exact h'
    · have h0 := hna x
      have h'' : 0 < actives (S.1.conf x) := h'
      omega
  have hcur : cur d lam m t S.1 = none := by
    rcases hc : cur d lam m t S.1 with _ | c
    · rfl
    · have h1 := (cur_eq_some d lam m t hc).2.2.2
      have h2 := hna c.2
      omega
  have hball : ∀ w ∈ S.1.W, ‖toE d w‖ ≤ m := by
    intro w hw
    refine le_trans ?_ hrad
    exact le_csSup (hfin.image _).bddAbove ⟨w, (hvis w).1 hw, rfl⟩
  have hkc : k ≤ nShell d lam m t S.1 := by
    refine hk.trans (le_of_eq ?_)
    unfold nShell
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [hvis x]
  unfold pot
  rw [ite_eq_left hball, hcur]
  dsimp only
  rw [mul_one]
  exact ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast hkc) hs))

end ArwExcursions.Shell

namespace ArwExcursions

open Shell

/-- Lemma `shell`. -/
theorem shell_holds : ShellPiece := by
  intro hrun hlink hstab hleast hroot d lam hd hlam
  obtain ⟨amax, hroot'⟩ := (hroot d lam hd hlam).1
  have hq : 0 < lam / (1 + lam) := by positivity
  refine ⟨lam / (1 + lam) * Real.exp (-amax) / 4, by positivity, fun n m t ht k => ?_⟩
  set s := lam / (1 + lam) * Real.exp (-amax) / 4 * Real.exp (-t) with hs
  have hs0 : 0 ≤ s := by positivity
  set B := {ins | (visited d n ins).Finite ∧ outRad d (visited d n ins) ≤ m ∧
    k ≤ (visited d n ins ∩ shell d lam m t).ncard} with hB
  set F : ℕ → (Site d → ℕ → Instr d) → ℝ≥0∞ := fun j ins => pot d lam m t s
    (runState d (pick d lam m t) (next d lam m t) (init d n) ins j).1 with hF
  have hFm : ∀ j, Measurable (F j) := fun j =>
    (hrun d lam hd hlam _ (pick d lam m t) (next d lam m t) (init d n) (pot d lam m t s) j).1
  have hsle : s ≤ lam / (1 + lam) / 4 := by
    have hamax : 0 ≤ amax := by
      have hu : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ = 1 := by simp
      exact le_trans (hroot' _ hu).1.le (hroot' _ hu).2.1
    have h1 : Real.exp (-amax) * Real.exp (-t) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.2 (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (by positivity : 0 < lam / (1 + lam) / 4))
    rw [hs]; linarith
  have hstep := stepMean_le d lam m t s hd hlam ht hroot' hs hs0 hsle
  have hint : ∫⁻ ins, Filter.liminf (fun j => F j ins) Filter.atTop ∂instrMeasure d lam ≤ 1 := by
    refine (lintegral_liminf_le hFm).trans ?_
    refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun j => ?_)
    exact lintegral_pot_le d lam m t s hrun hd hlam n j hstep
  have hsub : B ≤ᵐ[instrMeasure d lam]
      {ins | ENNReal.ofReal (Real.exp (s * k)) ≤ Filter.liminf (fun j => F j ins) Filter.atTop} := by
    filter_upwards [hstab d lam hd hlam n] with ins hst hin
    obtain ⟨N, hN⟩ := pot_eventually d lam m t s hlink hleast hs0 n k ins hst.1 hst.2.1
      hin.2.1 hin.2.2
    exact Filter.le_liminf_of_le (by isBoundedDefault)
      (Filter.eventually_atTop.2 ⟨N, hN⟩)
  have hmarkov := mul_meas_ge_le_lintegral (μ := instrMeasure d lam)
    (Measurable.liminf hFm) (ENNReal.ofReal (Real.exp (s * k)))
  have h1 : ENNReal.ofReal (Real.exp (s * k)) * instrMeasure d lam B ≤ 1 :=
    ((mul_le_mul_right (measure_mono_ae hsub) _).trans hmarkov).trans hint
  have hpos : 0 < Real.exp (s * k) := Real.exp_pos _
  have e : -(lam / (1 + lam) * Real.exp (-amax) / 4) * k * Real.exp (-t) = -(s * k) := by
    rw [hs]; ring
  rw [e, Real.exp_neg, ENNReal.ofReal_inv_of_pos hpos, ← one_div,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hpos).ne') (Or.inl ENNReal.ofReal_ne_top),
    mul_comm]
  exact h1

end ArwExcursions
