/-
The visits of independent killed walks, in the form used for directions at the sites of `ℤ^d`: they
are the odometer of the walk system, they have exponential moments, and a variable with such moments
is near its mean.
-/
import StoredChipsThreshold.Claims
import PairedD1.Density.WalkMgf1
import ArwDensity.OdoVMeas

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology Matrix
open ArwMonotonicity ArwDensity ArwStacks ArwPoint
open StoredChips (Rule)

namespace HeightStacks.Threshold

variable {d : ℕ}

/-! ### The visits are the odometer -/

/-- A rule with two heights which changes the height at every arrival. -/
private noncomputable def turnRule : Rule where
  B := 1
  one_le := le_rfl
  K h := PMF.pure h.rev
  jump h k hk := by
    rw [PMF.pure_apply] at hk
    split at hk
    · rename_i e
      subst e
      revert h
      decide
    · exact absurd rfl hk
  irreducible h k := by
    have step : ∀ a : Fin (1 + 1), (PMF.pure a.rev : PMF (Fin (1 + 1))) a.rev ≠ 0 := fun a => by
      simp
    by_cases e : k = h
    · rw [e]
    · have : k = h.rev := by
        revert h k
        decide
      rw [this]
      exact Relation.ReflTransGen.single (step h)

/-- Without sleep instructions every site holds a number of active particles. -/
private lemma run_isSome (ω : Stacks d) (hω : ∀ x k, ω.2 x k ≠ none) (l : List (Site d))
    (x : Site d) : ∃ n, (runList d ω l).1 x = some n := by
  induction l using List.reverseRecOn generalizing x with
  | nil => exact ⟨_, rfl⟩
  | append_singleton l a ih =>
    rw [runList_snoc]
    change ∃ n, useInstr d a (ω.2 a ((runList d ω l).2 a)) (runList d ω l).1 x = some n
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (hω a ((runList d ω l).2 a))
    rw [hp]
    have harr : ∀ o : Option ℕ, ∃ n, arrive o = some n := fun o => by cases o <;> exact ⟨_, rfl⟩
    simp only [useInstr]
    rw [Function.update_apply]
    split_ifs with h1
    · exact harr _
    · rw [Function.update_apply]
      split_ifs
      · exact ⟨_, rfl⟩
      · exact ih x

/-- After a legal list the particles at `x` and the jumps made there add up to the starts at `x` and
the arrivals. -/
private lemma actives_add_count (Q : Finset (Site d)) (h : Site d → ℕ) (e : DirSt d)
    (l : List (Site d)) (hl : Legal d Q (h, fun y k => some (e y k)) l) (x : Site d) :
    actives ((runList d (h, fun y k => some (e y k)) l).1 x) + l.count x
      = h x + deliver Q e (fun y => l.count y) x := by
  set ω : Stacks d := (h, fun y k => some (e y k)) with hωdef
  have hω : ∀ x k, ω.2 x k ≠ none := fun _ _ => by simp [hωdef]
  obtain ⟨n, hn⟩ := run_isSome ω hω l x
  have h1 := count_add_jumpsOut Q ω l hl x
  have hout : jumpsOut d ω x (l.count x) = l.count x := by
    unfold jumpsOut
    rw [Finset.filter_true_of_mem fun j _ => hω x j, Finset.card_range]
  have hsent : ∀ y, jumpsTo d ω y x (l.count y) = sentTo e y x (l.count y) := fun y => by
    simp only [jumpsTo, sentTo, hωdef, Option.some.injEq, exists_eq_left']
  have hsum : ∑ y ∈ Finset.univ.image (nbr x), sentTo e y x (l.count y)
      = deliver Q e (fun y => l.count y) x := by
    unfold deliver
    rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := Finset.univ.image (nbr x)) (s₂ := Q)),
      Finset.sum_subset (Finset.inter_subset_right (s₁ := Finset.univ.image (nbr x)) (s₂ := Q))]
    · intro y _ hy
      unfold sentTo
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ hk
      refine hy (Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨((e y k).1, !(e y k).2),
        Finset.mem_univ _, ?_⟩, by assumption⟩)
      rw [← hk, nbr_back]
    · intro y hy hn'
      have : y ∉ Q := fun hQ => hn' (Finset.mem_inter.2 ⟨hy, hQ⟩)
      rw [List.count_eq_zero.2 fun hm => this (legal_mem hl y hm)]
      simp [sentTo]
  rw [hn, hout, Finset.sum_congr rfl fun y _ => hsent y, hsum] at h1
  rw [hn]
  exact h1

/-- Without storage a list is legal for the sites exactly when it is legal for the walks. -/
private lemma legalList_iff (R : Rule) (Q : Finset (Site d)) (h : Site d → ℕ) (e : DirSt d)
    (l : List (Site d)) :
    LegalList Q h e (fun _ _ => (0 : Fin (R.B + 1))) l
      ↔ Legal d Q (h, fun y k => some (e y k)) l := by
  have need : ∀ n, needed (fun _ => (0 : Fin (R.B + 1))) n = n := fun n => by simp [needed]
  have key : ∀ (k : ℕ) (hk : k < l.length),
      (∀ (j : ℕ) (hj : j < k), l[j]'(hj.trans hk) ∈ Q ∧ 0 < actives
        ((runList d (h, fun y k => some (e y k)) (l.take j)).1 (l[j]'(hj.trans hk)))) →
      ((l.take k).count l[k]
          < needed (fun _ => (0 : Fin (R.B + 1)))
            (h l[k] + deliver Q e (fun y => (l.take k).count y) l[k])
        ↔ 0 < actives ((runList d (h, fun y k => some (e y k)) (l.take k)).1 l[k])) := by
    intro k hk before
    have hl : Legal d Q (h, fun y k => some (e y k)) (l.take k) := by
      intro j hj
      have hjk : j < k := lt_of_lt_of_le hj (List.length_take_le _ _)
      rw [List.getElem_take, List.take_take, min_eq_left hjk.le]
      exact before j hjk
    have := actives_add_count Q h e _ hl l[k]
    rw [need]
    omega
  constructor
  · intro hL k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      exact ⟨(hL k hk).1, (key k hk fun j hj => ih j hj (hj.trans hk)).1 (hL k hk).2⟩
  · intro hL k hk
    exact ⟨(hL k hk).1, (key k hk fun j hj => hL j (hj.trans hk)).2 (hL k hk).2⟩

/-- The visits of the walks are the odometer of the system without sleep instructions. -/
theorem walkVisits_eq_walkOdo (h8 : LegalListSupremum) [NeZero d] (Q : Finset (Site d))
    (h : Site d → ℕ)
    (e : DirSt d) (x : Site d) : walkVisits Q h e x = walkOdo d Q h e x := by
  have hreq : required Q h e (fun _ => store 0)
      = required Q h e (fun _ _ => (0 : Fin (turnRule.B + 1))) := by
    have h1 : needed (store 0) = needed (fun _ => (0 : Fin (turnRule.B + 1))) := by
      funext n
      simp [needed, store]
    funext u y
    unfold required
    rw [h1]
  have hj : walkVisits Q h e = jumps Q h e (fun _ _ => (0 : Fin (turnRule.B + 1))) := by
    unfold walkVisits jumps
    rw [hreq]
  rw [hj, (h8 turnRule d Q h e _).1 x]
  exact iSup_congr fun l => iSup_congr_Prop (legalList_iff turnRule Q h e l) fun _ => rfl

/-! ### The law and the mean -/

theorem dirLaw_eq_arrowMeasure [NeZero d] : dirLaw d = arrowMeasure d := by
  have h : (PMF.uniformOfFintype (Fin d × Bool)).toMeasure = arrowLaw d := by
    refine Measure.ext_of_singleton fun p => ?_
    have hd : (0 : ℝ) < 2 * (d : ℝ) := by
      have : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
      positivity
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p), arrowLaw,
      Measure.finsetSum_apply, Finset.sum_eq_single p]
    · rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton p), smul_eq_mul,
        mul_one, PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, one_div, ENNReal.ofReal_inv_of_pos hd]
      congr 1
      rw [show (2 : ℝ) * (d : ℝ) = ((d * 2 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
    · intro q _ hq
      rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton p),
        Set.indicator_of_notMem (by simpa using hq), smul_zero]
    · exact fun hp => absurd (Finset.mem_univ p) hp
  unfold dirLaw arrowMeasure
  simp only [h]

theorem gpot_eq_meanVisits (Q : Finset (Site d)) (h : Site d → ℕ) {x : Site d} (hx : x ∈ Q) :
    gpot Q (fun y => (h y : ℝ)) x = meanVisits d Q h ⟨x, hx⟩ := by
  rw [gpot, ext0, dite_eq_left hx]
  rfl

theorem measurable_visits [NeZero d] (Q : Finset (Site d)) (h : Site d → ℕ) (x : Site d) :
    Measurable fun a : Site d → ℕ → Fin d × Bool => ((walkOdo d Q h a x).toNat : ℝ) := by
  have hst : Measurable fun a : Site d → ℕ → Fin d × Bool =>
      ((h, fun y k => some (a y k)) : Stacks d) :=
    measurable_const.prodMk (Measurable.of_eval fun y => Measurable.of_eval fun k =>
      (measurable_of_finite fun p : Fin d × Bool => (some p : Instr d)).comp
        ((measurable_pi_apply k).comp (measurable_pi_apply y)))
  exact (measurable_of_countable fun n : ℕ∞ => (n.toNat : ℝ)).comp
    ((odoVMeas_holds d Q x).comp hst)

/-! ### Exponential moments and the tail -/

/-- Markov's inequality for an exponential moment. -/
private lemma meas_le_exp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → ℝ)
    (hN : Measurable N) (θ s K : ℝ)
    (hK : ∫⁻ a, ENNReal.ofReal (Real.exp (θ * N a)) ∂μ ≤ ENNReal.ofReal (Real.exp K)) :
    μ {a | s ≤ θ * N a} ≤ ENNReal.ofReal (Real.exp (K - s)) := by
  have hf : Measurable fun a => ENNReal.ofReal (Real.exp (θ * N a)) :=
    (Real.measurable_exp.comp (hN.const_mul θ)).ennreal_ofReal
  have h1 := (mul_meas_ge_le_lintegral₀ (μ := μ) hf.aemeasurable
    (ENNReal.ofReal (Real.exp s))).trans hK
  have h2 : {a | s ≤ θ * N a}
      ⊆ {a | ENNReal.ofReal (Real.exp s) ≤ ENNReal.ofReal (Real.exp (θ * N a))} :=
    fun a ha => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ha)
  have h3 := (mul_le_mul_right (measure_mono h2) _).trans h1
  have h4 := mul_le_mul_right h3 (ENNReal.ofReal (Real.exp (-s)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, ENNReal.ofReal_one, one_mul] at h4
  rwa [show K - s = -s + K by ring]

/-- The exponent of the exponential moments for a small argument. -/
lemma exponent_le (g k s : ℝ) (hg : 1 ≤ g) (hk : |k| ≤ g) (hs : |s| ≤ 1 / (4 * g)) :
    k * (Real.exp s - 1) < 1 ∧
      (Real.exp s - 1) / (1 - k * (Real.exp s - 1)) ≤ s + 9 * g * s ^ 2 := by
  have hg0 : 0 < g := lt_of_lt_of_le one_pos hg
  have hs4 : 4 * g * |s| ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hs
    linarith
  have hs1 : |s| ≤ 1 := by
    have : |s| * 1 ≤ |s| * (4 * g) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s)
    linarith
  set x := Real.exp s - 1 with hx
  have hx2 : |x| ≤ 2 * |s| := Real.abs_exp_sub_one_le hs1
  have hxs : x ≤ s + s ^ 2 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hs1)).2
    rw [hx]
    linarith
  have hkx : |k * x| ≤ 1 / 2 := by
    rw [abs_mul]
    refine (mul_le_mul hk hx2 (abs_nonneg _) hg0.le).trans ?_
    linarith
  have h1 : k * x ≤ 1 / 2 := (le_abs_self _).trans hkx
  refine ⟨by linarith, ?_⟩
  have h2 : (0 : ℝ) < 1 - k * x := by linarith
  have h3 : k * x ^ 2 ≤ 4 * g * s ^ 2 := by
    have h4 : x ^ 2 ≤ (2 * |s|) ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) hx2 2
    rw [mul_pow, sq_abs] at h4
    refine (mul_le_mul_of_nonneg_right ((le_abs_self k).trans hk) (sq_nonneg x)).trans ?_
    refine (mul_le_mul_of_nonneg_left h4 hg0.le).trans (le_of_eq ?_)
    ring
  have h5 : x / (1 - k * x) = x + k * x ^ 2 / (1 - k * x) := by
    rw [div_eq_iff h2.ne', add_mul, div_mul_cancel₀ _ h2.ne']
    ring
  have h6 : k * x ^ 2 / (1 - k * x) ≤ 8 * g * s ^ 2 := by
    rw [div_le_iff₀ h2]
    have h7 : 8 * g * s ^ 2 * (1 / 2) ≤ 8 * g * s ^ 2 * (1 - k * x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h8 : s ^ 2 ≤ g * s ^ 2 := le_mul_of_one_le_left (sq_nonneg s) hg
  rw [h5]
  linarith

/-- The visits of the walks to `x` are finite, with exponential moments given by their mean and any
bound `g ≥ 1` for the Green function at `x`. -/
theorem walk_mgf [NeZero d] (Q : Finset (Site d)) (h : Site d → ℕ) (x : Q) (g : ℝ) (hg : 1 ≤ g)
    (hG0 : 0 ≤ greenAt d Q x x) (hG : greenAt d Q x x ≤ g) (hw : 0 ≤ meanVisits d Q h x) :
    (∀ᵐ a ∂arrowMeasure d, walkOdo d Q h a x ≠ ⊤) ∧
      ∀ θ : ℝ, |θ| ≤ 1 / (4 * g) →
        ∫⁻ a, ENNReal.ofReal (Real.exp (θ * ((walkOdo d Q h a x).toNat : ℝ))) ∂arrowMeasure d
          ≤ ENNReal.ofReal (Real.exp ((θ + 25 * g * θ ^ 2) * meanVisits d Q h x)) := by
  refine ⟨(walkMgf_anyDim Q h x 0 (by simp)).1, fun θ hθ => ?_⟩
  have h1 := exponent_le g (greenAt d Q x x - 1) θ hg
    (abs_le.2 ⟨by linarith, by linarith⟩) hθ
  refine (walkMgf_anyDim Q h x θ h1.1).2.trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hw)))
  have : 0 ≤ g * θ ^ 2 := mul_nonneg (le_trans zero_le_one hg) (sq_nonneg θ)
  linarith [h1.2]

/-- A variable with the exponential moments of `walk_mgf` is near `w`. -/
theorem tail_of_mgf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → ℝ)
    (hN : Measurable N) (g w s : ℝ) (hg : 1 ≤ g) (hw : 0 ≤ w) (hs : 0 < s)
    (hm : ∀ θ : ℝ, |θ| ≤ 1 / (4 * g) → ∫⁻ a, ENNReal.ofReal (Real.exp (θ * N a)) ∂μ
      ≤ ENNReal.ofReal (Real.exp ((θ + 25 * g * θ ^ 2) * w))) :
    μ {a | s < |N a - w|} ≤ ENNReal.ofReal (2 * Real.exp (-(s ^ 2 / (100 * g * (w + s))))) := by
  have hg0 : 0 < g := lt_of_lt_of_le one_pos hg
  have hws : 0 < w + s := by linarith
  set t := s / (50 * g * (w + s)) with ht
  have ht0 : 0 < t := by positivity
  have htg : |t| ≤ 1 / (4 * g) := by
    rw [abs_of_pos ht0, ht, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ g * w := mul_nonneg hg0.le hw
    have : 0 ≤ g * s := mul_nonneg hg0.le hs.le
    nlinarith
  have hE : s ^ 2 / (100 * g * (w + s)) = t * s / 2 := by
    rw [ht]
    field_simp
    ring
  have h50 : 25 * g * t ^ 2 * (w + s) = t * s / 2 := by
    rw [ht]
    field_simp
    ring
  have hex : 25 * g * t ^ 2 * w - t * s ≤ -(t * s / 2) := by
    have : 25 * g * t ^ 2 * w ≤ 25 * g * t ^ 2 * (w + s) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hup : μ {a | t * (w + s) ≤ t * N a} ≤ ENNReal.ofReal (Real.exp (-(t * s / 2))) := by
    refine (meas_le_exp μ N hN t _ _ (hm t htg)).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_trans (le_of_eq ?_) hex)))
    ring
  have hlo : μ {a | -t * (w - s) ≤ -t * N a} ≤ ENNReal.ofReal (Real.exp (-(t * s / 2))) := by
    refine (meas_le_exp μ N hN (-t) _ _ (hm (-t) (by rwa [abs_neg]))).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_trans (le_of_eq ?_) hex)))
    ring
  have hsub : {a | s < |N a - w|}
      ⊆ {a | t * (w + s) ≤ t * N a} ∪ {a | -t * (w - s) ≤ -t * N a} := by
    intro a ha
    rcases lt_abs.1 (show s < |N a - w| from ha) with h | h
    · exact Or.inl (mul_le_mul_of_nonneg_left (by linarith) ht0.le)
    · have := mul_le_mul_of_nonneg_left (show N a ≤ w - s by linarith) ht0.le
      exact Or.inr (show -t * (w - s) ≤ -t * N a by linarith)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hup hlo).trans ?_))
  rw [hE, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

end HeightStacks.Threshold
