import D4.Proofs.Shared.S14_coupling_Law
import D4.Proofs.Shared.S14_coupling_Rec

/-!
# Continuous fields rebuilt from the grid data, and uniform convergence
-/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### The continuum fields -/

/-- The point of `ℝ^5` with time `l` and space `x`. -/
def S14_coupling_pt (x : E4) (l : ℝ) : Fin 5 → ℝ := Fin.cons l (WithLp.ofLp x)

/-- The point of `E4` given by the last four coordinates. -/
def S14_coupling_sp (u : Fin 5 → ℝ) : E4 := WithLp.toLp 2 (Fin.tail u)

lemma S14_coupling_sp_cont : Continuous S14_coupling_sp :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_apply (Fin.succ i))

lemma S14_coupling_sp_pt (x : E4) (l : ℝ) : S14_coupling_sp (S14_coupling_pt x l) = x := by
  unfold S14_coupling_sp S14_coupling_pt
  rw [Fin.tail_cons, WithLp.toLp_ofLp]

lemma S14_coupling_pt_cont : Continuous fun p : ℝ × E4 => S14_coupling_pt p.2 p.1 := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  · exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)

lemma S14_coupling_UC_zero : S14_coupling_UC 0 := fun R n =>
  ⟨0, iSup_le fun p => by simp⟩

/-- The data from which the continuum fields are rebuilt. -/
def S14_coupling_good (y : S14_coupling_I → ℝ) : Prop :=
  (∀ b, S14_coupling_UC fun d => y (b, d)) ∧ y (true, 0) = 0

open Classical in
noncomputable def S14_coupling_fix (y : S14_coupling_I → ℝ) : S14_coupling_I → ℝ :=
  if S14_coupling_good y then y else 0

lemma S14_coupling_good_fix (y : S14_coupling_I → ℝ) :
    S14_coupling_good (S14_coupling_fix y) := by
  unfold S14_coupling_fix
  split
  · assumption
  · exact ⟨fun _ => S14_coupling_UC_zero, rfl⟩

lemma S14_coupling_fix_of {y : S14_coupling_I → ℝ} (h : S14_coupling_good y) :
    S14_coupling_fix y = y := by
  classical
  exact ite_eq_left h

lemma S14_coupling_measurable_row (b : Bool) :
    Measurable fun (y : S14_coupling_I → ℝ) (d : Fin 5 → ℚ) => y (b, d) :=
  Measurable.of_eval fun d => measurable_pi_apply (b, d)

lemma S14_coupling_measurableSet_good : MeasurableSet {y | S14_coupling_good y} := by
  have e : {y | S14_coupling_good y}
      = (⋂ b : Bool, {y | S14_coupling_UC fun d => y (b, d)}) ∩ {y | y (true, 0) = 0} := by
    ext y
    simp [S14_coupling_good]
  rw [e]
  exact (MeasurableSet.iInter fun b =>
    S14_coupling_measurableSet_UC (S14_coupling_measurable_row b)).inter
    (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)

lemma S14_coupling_measurable_fix : Measurable S14_coupling_fix := by
  classical
  exact Measurable.ite S14_coupling_measurableSet_good measurable_id measurable_const

/-- The rebuilt scale field. -/
noncomputable def S14_coupling_X (y : S14_coupling_I → ℝ) (l : ℝ≥0) (x : E4) : ℝ :=
  S14_coupling_ext (fun d => S14_coupling_fix y (false, d)) (S14_coupling_pt x l)

/-- The rebuilt pinned field. -/
noncomputable def S14_coupling_F (y : S14_coupling_I → ℝ) (x : E4) : ℝ :=
  S14_coupling_ext (fun d => S14_coupling_fix y (true, d)) (S14_coupling_pt x 0)

lemma S14_coupling_measurable_X (l : ℝ≥0) (x : E4) :
    Measurable fun y => S14_coupling_X y l x :=
  S14_coupling_measurable_ext
    ((S14_coupling_measurable_row false).comp S14_coupling_measurable_fix)
    (fun y => (S14_coupling_good_fix y).1 false) _

lemma S14_coupling_measurable_F (x : E4) : Measurable fun y => S14_coupling_F y x :=
  S14_coupling_measurable_ext
    ((S14_coupling_measurable_row true).comp S14_coupling_measurable_fix)
    (fun y => (S14_coupling_good_fix y).1 true) _

lemma S14_coupling_cont_X (y : S14_coupling_I → ℝ) :
    Continuous fun p : ℝ≥0 × E4 => S14_coupling_X y p.1 p.2 :=
  (S14_coupling_ext_cont ((S14_coupling_good_fix y).1 false)).comp
    (S14_coupling_pt_cont.comp
      ((NNReal.continuous_coe.comp continuous_fst).prodMk continuous_snd))

lemma S14_coupling_cont_F (y : S14_coupling_I → ℝ) : Continuous fun x => S14_coupling_F y x :=
  (S14_coupling_ext_cont ((S14_coupling_good_fix y).1 true)).comp
    (S14_coupling_pt_cont.comp (continuous_const.prodMk continuous_id))

lemma S14_coupling_F_zero (y : S14_coupling_I → ℝ) : S14_coupling_F y 0 = 0 := by
  have g := S14_coupling_good_fix y
  have e : S14_coupling_pt 0 0 = fun i => (((0 : Fin 5 → ℚ) i : ℚ) : ℝ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [S14_coupling_pt]
    · simp [S14_coupling_pt]
  unfold S14_coupling_F
  rw [e, S14_coupling_ext_rat (g.1 true)]
  exact g.2

/-- The grid data of continuous fields are good, and they rebuild the fields. -/
lemma S14_coupling_rebuild {Ω : Type} {X : ℝ≥0 → E4 → Ω → ℝ} {F : E4 → Ω → ℝ} (ω : Ω)
    (cX : Continuous fun p : ℝ≥0 × E4 => X p.1 p.2 ω) (cF : Continuous fun x => F x ω)
    (F0 : F 0 ω = 0) :
    S14_coupling_good (S14_coupling_Zc X F ω) ∧
      (∀ l x, S14_coupling_X (S14_coupling_Zc X F ω) l x = X l x ω) ∧
      (∀ x, S14_coupling_F (S14_coupling_Zc X F ω) x = F x ω) := by
  set f : (Fin 5 → ℝ) → ℝ := fun u => X (Real.toNNReal (u 0)) (S14_coupling_sp u) ω with hf
  set g : (Fin 5 → ℝ) → ℝ := fun u => F (S14_coupling_sp u) ω with hg
  have fc : Continuous f := cX.comp
    ((continuous_real_toNNReal.comp (continuous_apply 0)).prodMk S14_coupling_sp_cont)
  have gc : Continuous g := cF.comp S14_coupling_sp_cont
  have sp : ∀ d : Fin 5 → ℚ, S14_coupling_sp (fun i => (d i : ℝ)) = S14_coupling_ptR (Fin.tail d) :=
    fun d => rfl
  have ef : (fun d => S14_coupling_Zc X F ω (false, d)) = fun d => f fun i => (d i : ℝ) := by
    funext d
    simp only [hf, sp]
    rfl
  have eg : (fun d => S14_coupling_Zc X F ω (true, d)) = fun d => g fun i => (d i : ℝ) := by
    funext d
    simp only [hg, sp]
    rfl
  have good : S14_coupling_good (S14_coupling_Zc X F ω) := by
    refine ⟨fun b => ?_, ?_⟩
    · cases b
      · rw [ef]; exact (S14_coupling_UC_of_cont fc).1
      · rw [eg]; exact (S14_coupling_UC_of_cont gc).1
    · have : S14_coupling_ptR (Fin.tail (0 : Fin 5 → ℚ)) = 0 := by
        ext i
        simp [S14_coupling_ptR, Fin.tail]
      change F (S14_coupling_ptR (Fin.tail (0 : Fin 5 → ℚ))) ω = 0
      rw [this]
      exact F0
  refine ⟨good, fun l x => ?_, fun x => ?_⟩
  · unfold S14_coupling_X
    rw [S14_coupling_fix_of good, ef, (S14_coupling_UC_of_cont fc).2]
    simp only [hf, S14_coupling_sp_pt]
    simp [S14_coupling_pt]
  · unfold S14_coupling_F
    rw [S14_coupling_fix_of good, eg, (S14_coupling_UC_of_cont gc).2]
    simp only [hg, S14_coupling_sp_pt]

/-! ### The lattice fields -/

lemma S14_coupling_exists_zx {N : ℝ} (hN : 0 < N) (x : Z4) :
    ∃ z : Fin 4 → ℚ, cell N (S14_coupling_ptR z) = x := by
  have h : ∀ i, ∃ q : ℚ, (x i : ℝ) / N < q ∧ (q : ℝ) < ((x i : ℝ) + 1) / N := fun i =>
    exists_rat_btwn (div_lt_div_of_pos_right (lt_add_one _) hN)
  choose z h1 h2 using h
  refine ⟨z, funext fun i => ?_⟩
  change ⌊N * (z i : ℝ)⌋ = x i
  rw [Int.floor_eq_iff]
  have a := (div_lt_iff₀ hN).1 (h1 i)
  have b := (lt_div_iff₀ hN).1 (h2 i)
  constructor
  · linarith
  · linarith

open Classical in
noncomputable def S14_coupling_zx (N : ℝ) (x : Z4) : Fin 4 → ℚ :=
  if h : ∃ z : Fin 4 → ℚ, cell N (S14_coupling_ptR z) = x then h.choose else 0

lemma S14_coupling_zx_spec {N : ℝ} (hN : 0 < N) (x : Z4) :
    cell N (S14_coupling_ptR (S14_coupling_zx N x)) = x := by
  have h := S14_coupling_exists_zx hN x
  unfold S14_coupling_zx
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The data of `h` at the site `x`. -/
noncomputable def S14_coupling_row (N : ℝ) (y : S14_coupling_I → ℝ) (x : Z4) :
    (Fin 5 → ℚ) → ℝ :=
  fun d => y (false, Fin.cons (d 0) (S14_coupling_zx N x))

/-- The data from which the lattice fields are rebuilt. -/
def S14_coupling_lgood (N : ℝ) (y : S14_coupling_I → ℝ) : Prop :=
  (∀ x, S14_coupling_UC (S14_coupling_row N y x)) ∧
    y (true, Fin.cons 0 (S14_coupling_zx N 0)) = 0

open Classical in
noncomputable def S14_coupling_lfix (N : ℝ) (y : S14_coupling_I → ℝ) : S14_coupling_I → ℝ :=
  if S14_coupling_lgood N y then y else 0

lemma S14_coupling_lgood_fix (N : ℝ) (y : S14_coupling_I → ℝ) :
    S14_coupling_lgood N (S14_coupling_lfix N y) := by
  unfold S14_coupling_lfix
  split
  · assumption
  · exact ⟨fun _ => S14_coupling_UC_zero, rfl⟩

lemma S14_coupling_lfix_of {N : ℝ} {y : S14_coupling_I → ℝ} (h : S14_coupling_lgood N y) :
    S14_coupling_lfix N y = y := by
  classical
  exact ite_eq_left h

lemma S14_coupling_measurable_lrow (N : ℝ) (x : Z4) :
    Measurable fun y => S14_coupling_row N y x :=
  Measurable.of_eval fun _ => measurable_pi_apply _

lemma S14_coupling_measurable_lfix (N : ℝ) : Measurable (S14_coupling_lfix N) := by
  classical
  refine Measurable.ite ?_ measurable_id measurable_const
  have e : {y | S14_coupling_lgood N y}
      = (⋂ x : Z4, {y | S14_coupling_UC (S14_coupling_row N y x)})
        ∩ {y | y (true, Fin.cons 0 (S14_coupling_zx N 0)) = 0} := by
    ext y
    simp [S14_coupling_lgood]
  rw [e]
  exact (MeasurableSet.iInter fun x =>
    S14_coupling_measurableSet_UC (S14_coupling_measurable_lrow N x)).inter
    (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)

/-- The rebuilt lattice field `h`. -/
noncomputable def S14_coupling_h (χ : ℝ → ℝ) (N : ℝ) (y : S14_coupling_I → ℝ) (s : ℝ) (x : Z4) :
    ℝ :=
  S14_coupling_ext (S14_coupling_row N (S14_coupling_lfix N y) x)
    (Fin.cons (max 0 (min s (Vsc χ N))) 0)

/-- The rebuilt lattice field `F_N`. -/
noncomputable def S14_coupling_Fl (N : ℝ) (y : S14_coupling_I → ℝ) (x : Z4) : ℝ :=
  S14_coupling_lfix N y (true, Fin.cons 0 (S14_coupling_zx N x))

lemma S14_coupling_measurable_h (χ : ℝ → ℝ) (N s : ℝ) (x : Z4) :
    Measurable fun y => S14_coupling_h χ N y s x :=
  S14_coupling_measurable_ext
    ((S14_coupling_measurable_lrow N x).comp (S14_coupling_measurable_lfix N))
    (fun y => (S14_coupling_lgood_fix N y).1 x) _

lemma S14_coupling_measurable_Fl (N : ℝ) (x : Z4) :
    Measurable fun y => S14_coupling_Fl N y x :=
  (measurable_pi_apply _).comp (S14_coupling_measurable_lfix N)

lemma S14_coupling_cont_h (χ : ℝ → ℝ) (N : ℝ) (y : S14_coupling_I → ℝ) (x : Z4) :
    Continuous fun s => S14_coupling_h χ N y s x := by
  refine (S14_coupling_ext_cont ((S14_coupling_lgood_fix N y).1 x)).comp ?_
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const.max (continuous_id.min continuous_const)
  · exact continuous_const

lemma S14_coupling_clamp_h (χ : ℝ → ℝ) (N : ℝ) (y : S14_coupling_I → ℝ) (s : ℝ) (x : Z4) :
    S14_coupling_h χ N y s x = S14_coupling_h χ N y (max 0 (min s (Vsc χ N))) x := by
  have e : max 0 (min (max 0 (min s (Vsc χ N))) (Vsc χ N)) = max 0 (min s (Vsc χ N)) := by
    rcases le_total (Vsc χ N) 0 with h | h
    · have a : ∀ t : ℝ, max 0 (min t (Vsc χ N)) = 0 := fun t =>
        max_eq_left ((min_le_right _ _).trans h)
      rw [a, a]
    · rw [min_eq_left (max_le h (min_le_right _ _)),
        max_eq_right (le_max_left _ _)]
  unfold S14_coupling_h
  rw [e]

lemma S14_coupling_Fl_zero (N : ℝ) (y : S14_coupling_I → ℝ) : S14_coupling_Fl N y 0 = 0 :=
  (S14_coupling_lgood_fix N y).2

/-- The grid data of lattice fields are good, and they rebuild the fields. -/
lemma S14_coupling_lrebuild {Ω : Type} {χ : ℝ → ℝ} {N : ℝ} (hN : 0 < N) {h : ℝ → Z4 → Ω → ℝ}
    {Fl : Z4 → Ω → ℝ} (ω : Ω) (ch : ∀ x, Continuous fun s => h s x ω)
    (clamp : ∀ s x, h s x ω = h (max 0 (min s (Vsc χ N))) x ω) (F0 : Fl 0 ω = 0) :
    S14_coupling_lgood N (S14_coupling_Z N h Fl ω) ∧
      (∀ s x, S14_coupling_h χ N (S14_coupling_Z N h Fl ω) s x = h s x ω) ∧
      (∀ x, S14_coupling_Fl N (S14_coupling_Z N h Fl ω) x = Fl x ω) := by
  set f : Z4 → (Fin 5 → ℝ) → ℝ := fun x u => h (u 0) x ω with hf
  have fc : ∀ x, Continuous (f x) := fun x => (ch x).comp (continuous_apply 0)
  have er : ∀ x, S14_coupling_row N (S14_coupling_Z N h Fl ω) x
      = fun d => f x fun i => (d i : ℝ) := by
    intro x
    funext d
    change h ((Fin.cons (d 0) (S14_coupling_zx N x) : Fin 5 → ℚ) 0)
      (cell N (S14_coupling_ptR (Fin.tail (Fin.cons (α :=
          fun _ : Fin 5 => ℚ) (d 0) (S14_coupling_zx N x))))) ω = _
    rw [Fin.tail_cons, S14_coupling_zx_spec hN, Fin.cons_zero]
  have eF : ∀ x, S14_coupling_Z N h Fl ω (true, Fin.cons 0 (S14_coupling_zx N x)) = Fl x ω := by
    intro x
    change Fl (cell N (S14_coupling_ptR (Fin.tail (Fin.cons (α :=
        fun _ : Fin 5 => ℚ) 0 (S14_coupling_zx N x))))) ω = _
    rw [Fin.tail_cons, S14_coupling_zx_spec hN]
  have good : S14_coupling_lgood N (S14_coupling_Z N h Fl ω) :=
    ⟨fun x => by rw [er]; exact (S14_coupling_UC_of_cont (fc x)).1, (eF 0).trans F0⟩
  refine ⟨good, fun s x => ?_, fun x => ?_⟩
  · unfold S14_coupling_h
    rw [S14_coupling_lfix_of good, er, (S14_coupling_UC_of_cont (fc x)).2]
    simp only [hf, Fin.cons_zero]
    exact (clamp s x).symm
  · unfold S14_coupling_Fl
    rw [S14_coupling_lfix_of good]
    exact eF x

/-! ### Uniform convergence -/

/-- Rationals converging to `(t, a)` whose space part lies in the cell of `a`. -/
lemma S14_coupling_seq {N : ℝ} (hN : 0 < N) (t : ℝ) (a : E4) :
    ∃ d : ℕ → Fin 5 → ℚ, (∀ i, Tendsto (fun m => (d m i : ℝ)) atTop (𝓝 (S14_coupling_pt a t i))) ∧
      (∀ m, cell N (S14_coupling_ptR (Fin.tail (d m))) = cell N a) ∧
      ∀ m i, |(d m i : ℝ)| ≤ |S14_coupling_pt a t i| + 1 := by
  set u := S14_coupling_pt a t with hu
  set up : Fin 5 → ℕ → ℝ := Fin.cons (fun m => u 0 + 1 / (m + 1))
    (fun j m => min (((⌊N * a j⌋ : ℝ) + 1) / N) (a j + 1 / (m + 1))) with hup
  have us : ∀ j : Fin 4, u j.succ = a j := fun j => by simp [hu, S14_coupling_pt]
  have pos : ∀ m : ℕ, (0 : ℝ) < 1 / (m + 1) := fun m => by positivity
  have le1 : ∀ m : ℕ, (1 : ℝ) / (m + 1) ≤ 1 := fun m => by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have lt : ∀ i m, u i < up i m := by
    intro i m
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [hup, Fin.cons_zero]; linarith [pos m]
    · simp only [hup, Fin.cons_succ]
      rw [us]
      refine lt_min ?_ (by linarith [pos m])
      rw [lt_div_iff₀ hN, mul_comm]
      exact Int.lt_floor_add_one _
  have le : ∀ i m, up i m ≤ u i + 1 / (m + 1) := by
    intro i m
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [hup, Fin.cons_zero, le_refl]
    · simp only [hup, Fin.cons_succ]
      rw [us]
      exact min_le_right _ _
  have ex : ∀ m i, ∃ q : ℚ, u i < q ∧ (q : ℝ) < up i m := fun m i => exists_rat_btwn (lt i m)
  choose d h1 h2 using ex
  have lim : ∀ i, Tendsto (fun m => (d m i : ℝ)) atTop (𝓝 (u i)) := by
    intro i
    have h0 : Tendsto (fun m : ℕ => u i + 1 / ((m : ℝ) + 1)) atTop (𝓝 (u i)) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (u i)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun m => (h1 m i).le) (fun m => (h2 m i).le.trans (le i m))
  refine ⟨d, lim, fun m => funext fun j => ?_, fun m i => ?_⟩
  · change ⌊N * (d m j.succ : ℝ)⌋ = ⌊N * a j⌋
    rw [Int.floor_eq_iff]
    have l := h1 m j.succ
    rw [us] at l
    have r := h2 m j.succ
    simp only [hup, Fin.cons_succ] at r
    have r' := (lt_div_iff₀ hN).1 (r.trans_le (min_le_left _ _))
    constructor
    · exact (Int.floor_le _).trans (mul_le_mul_of_nonneg_left l.le hN.le)
    · linarith
  · have l := (h1 m i).le
    have r := (h2 m i).le.trans (le i m)
    have := le1 m
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [neg_abs_le (u i)]
    · linarith [le_abs_self (u i)]

/-- Uniform convergence on the grid gives uniform convergence of the step fields. -/
lemma S14_coupling_det {N : ℕ → ℝ} (Npos : ∀ n, 0 < N n) {h : ℕ → ℝ → Z4 → ℝ}
    (hc : ∀ n x, Continuous fun s => h n s x) {Fl : ℕ → Z4 → ℝ} {X : ℝ≥0 → E4 → ℝ}
    (Xc : Continuous fun p : ℝ≥0 × E4 => X p.1 p.2) {F : E4 → ℝ} (Fc : Continuous F)
    (hu : ∀ (R : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ d : Fin 5 → ℚ, (∀ i, |(d i : ℝ)| ≤ R) →
      |h n (d 0) (cell (N n) (S14_coupling_ptR (Fin.tail d)))
        - X (Real.toNNReal (d 0)) (S14_coupling_ptR (Fin.tail d))| ≤ ε)
    (Fu : ∀ (R : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ d : Fin 5 → ℚ, (∀ i, |(d i : ℝ)| ≤ R) →
      |Fl n (cell (N n) (S14_coupling_ptR (Fin.tail d))) - F (S14_coupling_ptR (Fin.tail d))| ≤ ε) :
    (∀ S R : ℝ, TendstoUniformlyOn
      (fun n (p : ℝ × E4) => h n p.1 (cell (N n) p.2)) (fun p => X p.1.toNNReal p.2) atTop
      (Set.Icc 0 S ×ˢ Metric.closedBall 0 R)) ∧
    ∀ R : ℝ, TendstoUniformlyOn (fun n x => Fl n (cell (N n) x)) F atTop
      (Metric.closedBall 0 R) := by
  -- the box that contains the approximating points
  have box : ∀ (S R : ℝ) (t : ℝ) (a : E4), |t| ≤ S → ‖a‖ ≤ R → ∀ (d : Fin 5 → ℚ),
      (∀ i, |(d i : ℝ)| ≤ |S14_coupling_pt a t i| + 1) →
      ∀ i, |(d i : ℝ)| ≤ (⌈max S R⌉₊ + 1 : ℕ) := by
    intro S R t a ht ha d hd i
    have c := Nat.le_ceil (max S R)
    push_cast
    refine (hd i).trans (add_le_add_left ?_ 1)
    refine le_trans ?_ c
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [S14_coupling_pt, Fin.cons_zero]
      exact ht.trans (le_max_left _ _)
    · simp only [S14_coupling_pt, Fin.cons_succ]
      have := PiLp.norm_apply_le a j
      rw [Real.norm_eq_abs] at this
      exact this.trans (ha.trans (le_max_right _ _))
  have splim : ∀ (t : ℝ) (a : E4) (d : ℕ → Fin 5 → ℚ),
      (∀ i, Tendsto (fun m => (d m i : ℝ)) atTop (𝓝 (S14_coupling_pt a t i))) →
      Tendsto (fun m => S14_coupling_ptR (Fin.tail (d m))) atTop (𝓝 a) := by
    intro t a d hd
    have := (S14_coupling_sp_cont.tendsto (S14_coupling_pt a t)).comp (tendsto_pi_nhds.2 hd)
    rw [S14_coupling_sp_pt] at this
    exact this
  constructor
  · intro S R
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [hu (⌈max S R⌉₊ + 1) (ε / 2) (half_pos hε)] with n hn
    rintro ⟨t, a⟩ ⟨ht, ha⟩
    rw [mem_closedBall_zero_iff] at ha
    have tS : |t| ≤ S := by rw [abs_of_nonneg ht.1]; exact ht.2
    obtain ⟨d, lim, cl, bd⟩ := S14_coupling_seq (Npos n) t a
    have l0 : Tendsto (fun m => (d m 0 : ℝ)) atTop (𝓝 t) := by
      simpa [S14_coupling_pt] using lim 0
    have lh : Tendsto (fun m => h n (d m 0) (cell (N n) a)) atTop (𝓝 (h n t (cell (N n) a))) :=
      ((hc n _).tendsto t).comp l0
    have lX : Tendsto (fun m => X (Real.toNNReal (d m 0)) (S14_coupling_ptR (Fin.tail (d m))))
        atTop (𝓝 (X t.toNNReal a)) :=
      (Xc.tendsto (t.toNNReal, a)).comp
        (((continuous_real_toNNReal.tendsto t).comp l0).prodMk_nhds (splim t a d lim))
    have le : |h n t (cell (N n) a) - X t.toNNReal a| ≤ ε / 2 := by
      refine le_of_tendsto' (lh.sub lX).abs fun m => ?_
      have := hn (d m) (box S R t a tS ha (d m) (bd m))
      rwa [cl m] at this
    change dist (X t.toNNReal a) (h n t (cell (N n) a)) < ε
    rw [dist_comm, Real.dist_eq]
    exact le.trans_lt (half_lt_self hε)
  · intro R
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Fu (⌈max 0 R⌉₊ + 1) (ε / 2) (half_pos hε)] with n hn
    intro a ha
    rw [mem_closedBall_zero_iff] at ha
    obtain ⟨d, lim, cl, bd⟩ := S14_coupling_seq (Npos n) 0 a
    have lF : Tendsto (fun m => F (S14_coupling_ptR (Fin.tail (d m)))) atTop (𝓝 (F a)) :=
      (Fc.tendsto a).comp (splim 0 a d lim)
    have le : |Fl n (cell (N n) a) - F a| ≤ ε / 2 := by
      refine le_of_tendsto' (tendsto_const_nhds.sub lF).abs fun m => ?_
      have := hn (d m) (box 0 R 0 a (by simp) ha (d m) (bd m))
      rwa [cl m] at this
    rw [dist_comm, Real.dist_eq]
    exact le.trans_lt (half_lt_self hε)

end D4
