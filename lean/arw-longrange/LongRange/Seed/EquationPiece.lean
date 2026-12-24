/-
`q_z` takes values in `[0, 1]`, solves `eq:q`, and tends to `q_0` as `z → 0`. The right side of
`eq:q` is increasing in `q` and in `z`, so the iterations from `0` and from `1` converge to
solutions; for `z > 0` the two limits agree. The limit of `q_z` at `0+` solves the equation at
`z = 0` and lies above `q_0`, the largest solution there.

Text: line 146.
-/
import LongRange.Seed.EquationUnique

open Filter
open scoped Topology

namespace ArwLongrange
namespace StageB
namespace EquationAux

open TorusLimit OrderAux

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {P : G → ℝ} {δ s r p : ℝ}

private def Unit01 (q : TState G h → ℝ) : Prop := ∀ t, q t ∈ Set.Icc (0 : ℝ) 1

/-- The facts on `M q - B(q, q)` which the iteration uses. -/
private def Monotone01 (P : G → ℝ) (s r p : ℝ) (h : ℕ) : Prop :=
  ∀ f g : TState G h → ℝ, Unit01 f → Unit01 g → (∀ t, f t ≤ g t) → ∀ t,
    0 ≤ meanOp P s r p f t - pairOp P s r p f f t ∧
    meanOp P s r p f t - pairOp P s r p f f t ≤ meanOp P s r p g t - pairOp P s r p g g t ∧
    meanOp P s r p g t - pairOp P s r p g g t ≤ 1

private lemma step_mem (M : Monotone01 P s r p h) {z : ℝ} (hz : 0 ≤ z) {q : TState G h → ℝ}
    (hq : Unit01 q) : Unit01 (stepZ P s r p z q) := fun t => by
  have m := M q q hq hq (fun _ => le_rfl) t
  have e0 := (Real.exp_pos (-(z * frontier t))).le
  have e1 : Real.exp (-(z * frontier t)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hz (Nat.cast_nonneg _)))
  unfold stepZ
  refine ⟨add_nonneg (sub_nonneg.2 e1) (mul_nonneg e0 m.1), ?_⟩
  have := mul_le_of_le_one_right e0 m.2.2
  linarith

private lemma step_mono (M : Monotone01 P s r p h) {z z' : ℝ} (_ : 0 ≤ z) (hzz : z ≤ z')
    {f g : TState G h → ℝ} (hf : Unit01 f) (hg : Unit01 g) (hfg : ∀ t, f t ≤ g t)
    (t : TState G h) : stepZ P s r p z f t ≤ stepZ P s r p z' g t := by
  have m := M f g hf hg hfg t
  have e : Real.exp (-(z' * frontier t)) ≤ Real.exp (-(z * frontier t)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hzz (Nat.cast_nonneg _)))
  have e0 := (Real.exp_pos (-(z * frontier t))).le
  have h1 := mul_le_mul_of_nonneg_left m.2.1 e0
  have h2 := mul_le_mul_of_nonneg_right e (sub_nonneg.2 m.2.2)
  unfold stepZ
  linarith

private lemma step_tendsto (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) {z : ℕ → ℝ} {z₀ : ℝ}
    (hz : Tendsto z atTop (𝓝 z₀)) {g : ℕ → TState G h → ℝ} {g₀ : TState G h → ℝ}
    (hg : ∀ n, Unit01 (g n)) (hl : ∀ t, Tendsto (fun n => g n t) atTop (𝓝 (g₀ t)))
    (t : TState G h) :
    Tendsto (fun n => stepZ P s r p (z n) (g n) t) atTop (𝓝 (stepZ P s r p z₀ g₀ t)) := by
  have bg : ∀ n u, ‖g n u‖ ≤ 1 := fun n u =>
    (Real.norm_of_nonneg (hg n u).1).trans_le (hg n u).2
  have mean : Tendsto (fun n => meanOp P s r p (g n) t) atTop (𝓝 (meanOp P s r p g₀ t)) := by
    refine tendsto_visits_same (B := 2) hP hs hr hp _ (g := fun n => kidSum (g n))
      (g₀ := kidSum g₀) (fun n T => ?_) (fun T => ?_) _
    · exact (norm_kidSum_le (𝕜 := ℝ) (bg n) T).trans_eq one_add_one_eq_two
    · refine tendsto_finsetSum _ fun j _ => ?_
      split_ifs
      · exact hl _
      · exact tendsto_const_nhds
  have pair : Tendsto (fun n => pairOp P s r p (g n) (g n) t) atTop
      (𝓝 (pairOp P s r p g₀ g₀ t)) := by
    refine tendsto_visits_same (B := 1) hP hs hr hp _ (g := fun n => pairKid (g n))
      (g₀ := pairKid g₀) (fun n T => ?_) (fun T => ?_) _
    · exact (kids_order (fun u => (hg n u).1) (fun _ => le_rfl) (fun u => (hg n u).2) T).2.1
    · unfold pairKid
      split_ifs
      · exact (hl _).mul (hl _)
      · exact tendsto_const_nhds
  have e := Real.continuous_exp.continuousAt.tendsto.comp (hz.mul_const (frontier t : ℝ)).neg
  exact (tendsto_const_nhds.sub e).add (e.mul (mean.sub pair))

/-- The limit of the iteration from `0`. -/
private noncomputable def low (P : G → ℝ) (s r p z : ℝ) (t : TState G h) : ℝ :=
  ⨆ n : ℕ, (stepZ P s r p z)^[n] (fun _ => (0 : ℝ)) t

/-- The limit of the iteration from `1`. -/
private noncomputable def high (P : G → ℝ) (s r p z : ℝ) (t : TState G h) : ℝ :=
  ⨅ n : ℕ, (stepZ P s r p z)^[n] (fun _ => (1 : ℝ)) t

private lemma iter_mem (M : Monotone01 P s r p h) {z : ℝ} (hz : 0 ≤ z) {q : TState G h → ℝ}
    (hq : Unit01 q) (n : ℕ) : Unit01 ((stepZ P s r p z)^[n] q) := by
  induction n with
  | zero => exact hq
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_mem M hz ih

private lemma iter_mono (M : Monotone01 P s r p h) {z z' : ℝ} (hz : 0 ≤ z) (hzz : z ≤ z')
    {f g : TState G h → ℝ} (hf : Unit01 f) (hg : Unit01 g) (hfg : ∀ t, f t ≤ g t) (n : ℕ)
    (t : TState G h) : (stepZ P s r p z)^[n] f t ≤ (stepZ P s r p z')^[n] g t := by
  induction n generalizing t with
  | zero => exact hfg t
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step_mono M hz hzz (iter_mem M hz hf n) (iter_mem M (hz.trans hzz) hg n) ih t

omit [AddCommGroup G] [DecidableEq G] in
private lemma zero01 : Unit01 (fun _ : TState G h => (0 : ℝ)) := fun _ => ⟨le_rfl, zero_le_one⟩

omit [AddCommGroup G] [DecidableEq G] in
private lemma one01 : Unit01 (fun _ : TState G h => (1 : ℝ)) := fun _ => ⟨zero_le_one, le_rfl⟩

private lemma low_spec (M : Monotone01 P s r p h) (hP : IsStepLaw P δ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {z : ℝ} (hz : 0 ≤ z) :
    Unit01 (low (h := h) P s r p z) ∧
      ∀ t : TState G h, low P s r p z t = stepZ P s r p z (low P s r p z) t := by
  have mem := iter_mem M hz (zero01 (G := G) (h := h))
  have bdd : ∀ t : TState G h, BddAbove (Set.range fun n =>
      (stepZ P s r p z)^[n] (fun _ => (0 : ℝ)) t) := fun t =>
    ⟨1, Set.forall_mem_range.2 fun n => (mem n t).2⟩
  have mono : ∀ t : TState G h, Monotone fun n =>
      (stepZ P s r p z)^[n] (fun _ => (0 : ℝ)) t := fun t =>
    monotone_nat_of_le_succ fun n => by
      rw [Function.iterate_succ_apply]
      exact iter_mono M hz le_rfl zero01 (step_mem M hz zero01)
        (fun u => (step_mem M hz zero01 u).1) n t
  have lim : ∀ t : TState G h, Tendsto (fun n => (stepZ P s r p z)^[n] (fun _ => (0 : ℝ)) t)
      atTop (𝓝 (low P s r p z t)) := fun t => tendsto_atTop_ciSup (mono t) (bdd t)
  refine ⟨fun t => ⟨le_ciSup_of_le (bdd t) 0 le_rfl, ciSup_le fun n => (mem n t).2⟩,
    fun t => ?_⟩
  refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (lim t)) ?_
  simp only [Function.iterate_succ_apply']
  exact step_tendsto hP hs hr hp tendsto_const_nhds mem lim t

private lemma high_mem (M : Monotone01 P s r p h) {z : ℝ} (hz : 0 ≤ z) :
    Unit01 (high (h := h) P s r p z) := fun t => by
  have mem := iter_mem M hz (one01 (G := G) (h := h))
  have bdd : BddBelow (Set.range fun n => (stepZ P s r p z)^[n] (fun _ => (1 : ℝ)) t) :=
    ⟨0, Set.forall_mem_range.2 fun n => (mem n t).1⟩
  exact ⟨le_ciInf fun n => (mem n t).1, ciInf_le_of_le bdd 0 le_rfl⟩

private lemma high_fixed (M : Monotone01 P s r p h) (hP : IsStepLaw P δ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {z : ℝ} (hz : 0 ≤ z) (t : TState G h) :
    high P s r p z t = stepZ P s r p z (high P s r p z) t := by
  have mem := iter_mem M hz (one01 (G := G) (h := h))
  have lim : ∀ t : TState G h, Tendsto (fun n => (stepZ P s r p z)^[n] (fun _ => (1 : ℝ)) t)
      atTop (𝓝 (high P s r p z t)) := fun t => by
    refine tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => ?_)
      ⟨0, Set.forall_mem_range.2 fun n => (mem n t).1⟩
    rw [Function.iterate_succ_apply]
    exact iter_mono M hz le_rfl (step_mem M hz one01) one01
      (fun u => (step_mem M hz one01 u).2) n t
  refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (lim t)) ?_
  simp only [Function.iterate_succ_apply']
  exact step_tendsto hP hs hr hp tendsto_const_nhds mem lim t

/-- A solution lies below the limit of the iteration from `1`. -/
private lemma le_high (M : Monotone01 P s r p h) {z : ℝ} (hz : 0 ≤ z) {q : TState G h → ℝ}
    (hq : Unit01 q) (eq : ∀ t, q t = stepZ P s r p z q t) (t : TState G h) :
    q t ≤ high P s r p z t := by
  refine le_ciInf fun n => ?_
  have e : (stepZ P s r p z)^[n] q = q :=
    Function.iterate_fixed (funext fun u => (eq u).symm) n
  have := iter_mono M hz le_rfl hq one01 (fun u => (hq u).2) n t
  rwa [e] at this

end EquationAux

open EquationAux

theorem EquationPiece_holds : EquationPiece := by
  intro hO h hh G _ _ P δ hP s hs r hr p hp t
  have M : Monotone01 P s r p h := fun f g hf hg hfg =>
    (hO h hh G P δ hP s hs r hr p hp f g (fun u => (hf u).1) hfg fun u => (hg u).2).1
  have lo := fun z (hz : 0 ≤ z) => low_spec M hP hs hr hp hz
  have q0 : ∀ u : TState G h, qz P s r p 0 u = high P s r p 0 u := fun u => ite_eq_left rfl
  have qpos : ∀ z : ℝ, 0 < z → ∀ u : TState G h, qz P s r p z u = low P s r p z u :=
    fun z hz u => ite_eq_right hz.ne'
  have above : ∀ z : ℝ, 0 < z → ∀ u : TState G h, high P s r p 0 u ≤ low P s r p z u := by
    intro z hz u
    have e : high P s r p z u = low P s r p z u :=
      solution_unique hh hP hs hr hp hz (high_mem M hz.le) (lo z hz.le).1
        (high_fixed M hP hs hr hp hz.le) (lo z hz.le).2 u
    rw [← e]
    exact ciInf_mono ⟨0, Set.forall_mem_range.2 fun n => (iter_mem M le_rfl one01 n u).1⟩
      fun n => iter_mono M le_rfl hz.le one01 one01 (fun _ => le_rfl) n u
  refine ⟨fun z hz => ?_, ?_⟩
  · rcases eq_or_lt_of_le hz with rfl | hz'
    · have e : qz P s r p 0 = high (h := h) P s r p 0 := funext q0
      rw [e]
      exact ⟨(high_mem M le_rfl t).1, (high_mem M le_rfl t).2,
        high_fixed M hP hs hr hp le_rfl t, le_rfl⟩
    · have e : qz P s r p z = low (h := h) P s r p z := funext (qpos z hz')
      rw [e, q0]
      exact ⟨((lo z hz).1 t).1, ((lo z hz).1 t).2, (lo z hz).2 t, above z hz' t⟩
  -- the limit at `0+`, first along `1 / (n + 1)`
  set w : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hw
  have w0 : ∀ n, 0 < w n := fun n => Nat.one_div_pos_of_nat
  have wlim : Tendsto w atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have mono : ∀ z z' : ℝ, 0 ≤ z → z ≤ z' → ∀ u : TState G h,
      low P s r p z u ≤ low P s r p z' u := fun z z' hz hzz u =>
    ciSup_mono ⟨1, Set.forall_mem_range.2 fun n => (iter_mem M (hz.trans hzz) zero01 n u).2⟩
      fun n => iter_mono M hz hzz zero01 zero01 (fun _ => le_rfl) n u
  set q : TState G h → ℝ := fun u => ⨅ n, low P s r p (w n) u with hq
  have bdd : ∀ u : TState G h, BddBelow (Set.range fun n => low P s r p (w n) u) := fun u =>
    ⟨0, Set.forall_mem_range.2 fun n => ((lo _ (w0 n).le).1 u).1⟩
  have lim : ∀ u : TState G h, Tendsto (fun n => low P s r p (w n) u) atTop (𝓝 (q u)) :=
    fun u => tendsto_atTop_ciInf (fun n m hnm =>
      mono _ _ (w0 m).le (Nat.one_div_le_one_div hnm) u) (bdd u)
  have qm : Unit01 q := fun u => ⟨le_ciInf fun n => ((lo _ (w0 n).le).1 u).1,
    ciInf_le_of_le (bdd u) 0 ((lo _ (w0 0).le).1 u).2⟩
  have qfix : ∀ u, q u = stepZ P s r p 0 q u := fun u => by
    refine tendsto_nhds_unique (lim u) ?_
    have := step_tendsto hP hs hr hp wlim (fun n => (lo _ (w0 n).le).1) lim u
    exact this.congr fun n => ((lo _ (w0 n).le).2 u).symm
  have qe : q t = high P s r p 0 t :=
    le_antisymm (le_high M le_rfl qm qfix t) (le_ciInf fun n => above _ (w0 n) t)
  rw [q0]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · refine eventually_nhdsWithin_of_forall fun z (hz : 0 < z) => ?_
    rw [qpos z hz]
    exact ha.trans_le (above z hz t)
  · rw [← qe] at ha
    obtain ⟨n, hn⟩ := ((lim t).eventually (gt_mem_nhds ha)).exists
    filter_upwards [Ioo_mem_nhdsGT (w0 n)] with z hz
    rw [qpos z hz.1]
    exact (mono z (w n) hz.1.le hz.2.le t).trans_lt hn

end StageB
end ArwLongrange
