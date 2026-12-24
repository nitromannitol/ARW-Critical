import HyperuniformD1.Main
import HyperuniformD1.Wired.Main
import HyperuniformD1Audit.Vocabulary

/-!
The statements of `Challenge.lean`, proved by the library.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace HyperuniformD1Audit

open ArwMonotonicity (Site Adj)

/-! ### The chain on an interval of `ℤ` is the chain on an interval of `ℤ^1` -/

/-- The sites `a, a + 1, ..., a + n - 1` of `ℤ^1`. -/
def site (a : ℤ) (n : ℕ) : Fin n ↪ Site 1 :=
  ⟨fun j _ => a + j, fun i j h => by
    have := congrFun h 0
    exact Fin.ext (by dsimp only at this; omega)⟩

/-- The same sites as a finite set. -/
def interval (a : ℤ) (n : ℕ) : Finset (Site 1) := Finset.univ.map (site a n)

lemma site_mem (a : ℤ) (n : ℕ) (j : Fin n) : site a n j ∈ interval a n :=
  Finset.mem_map_of_mem _ (Finset.mem_univ j)

/-- The sites of the interval are numbered by `Fin n`. -/
noncomputable def number (a : ℤ) (n : ℕ) : Fin n ≃ interval a n :=
  Equiv.ofBijective (fun j => ⟨site a n j, site_mem a n j⟩)
    ⟨fun _ _ h => (site a n).injective (congrArg Subtype.val h), fun v => by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.1 v.2
      exact ⟨j, Subtype.ext hj⟩⟩

lemma number_val (a : ℤ) (n : ℕ) (j : Fin n) : ((number a n j : interval a n) : Site 1) =
    site a n j := rfl

lemma adj_site (a : ℤ) (n : ℕ) (i j : Fin n) :
    Adj (site a n i) (site a n j) ↔ (j : ℤ) = i - 1 ∨ (j : ℤ) = i + 1 := by
  have h : site a n i (0 : Fin 1) - site a n j (0 : Fin 1) = (i : ℤ) - j := by
    change (a + (i : ℤ)) - (a + (j : ℤ)) = _
    omega
  unfold Adj
  rw [Fin.sum_univ_one, h, Int.natAbs_eq_iff]
  omega

lemma move_sum {a : ℤ} {n : ℕ} (η : ArwMonotonicity.Conf (interval a n)) (f : Conf n → ℝ)
    (i : Fin n) (c : ℤ) :
    (∑ j : Fin n, (if (j : ℤ) = c then (1 : ℝ) else 0) *
        f (ArwMonotonicity.jump η (number a n i) (number a n j) ∘ number a n))
      + (1 - ∑ j : Fin n, (if (j : ℤ) = c then (1 : ℝ) else 0)) *
        f (ArwMonotonicity.leave η (number a n i) ∘ number a n)
      = f (move (η ∘ number a n) i c) := by
  have hleave : ArwMonotonicity.leave η (number a n i) ∘ number a n =
      Function.update (η ∘ number a n) i (some (actives ((η ∘ number a n) i) - 1)) := by
    unfold ArwMonotonicity.leave
    rw [Function.update_comp_equiv, Equiv.symm_apply_apply]
    rfl
  by_cases h : ∃ j : Fin n, (j : ℤ) = c
  · obtain ⟨j, hj⟩ := h
    have hiff : ∀ k : Fin n, (k : ℤ) = c ↔ k = j := fun k =>
      ⟨fun hk => Fin.ext (by omega), fun hk => hk ▸ hj⟩
    have hjump : ArwMonotonicity.jump η (number a n i) (number a n j) ∘ number a n =
        move (η ∘ number a n) i c := by
      unfold ArwMonotonicity.jump
      rw [Function.update_comp_equiv, Equiv.symm_apply_apply, hleave]
      funext k
      have hv : ArwMonotonicity.leave η (number a n i) (number a n j) =
          Function.update (η ∘ number a n) i (some (actives ((η ∘ number a n) i) - 1)) j :=
        congrFun hleave j
      rw [hv]
      unfold move
      by_cases hk : k = j
      · subst hk
        rw [ite_eq_left hj, Function.update_self]
        rfl
      · rw [ite_eq_right (mt (hiff k).1 hk), Function.update_of_ne hk]
    simp only [hiff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      sub_self, add_zero, hjump]
  · have h0 : ∀ k : Fin n, ¬(k : ℤ) = c := fun k hk => h ⟨k, hk⟩
    have hm : move (η ∘ number a n) i c =
        ArwMonotonicity.leave η (number a n i) ∘ number a n := by
      rw [hleave]
      funext k
      exact ite_eq_right (h0 k)
    simp only [h0, ite_false, zero_mul, Finset.sum_const_zero, zero_add, sub_zero, one_mul, hm]

lemma step_eq {a : ℤ} {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (f : Conf n → ℝ)
    (η : ArwMonotonicity.Conf (interval a n)) :
    ArwMonotonicity.step (ArwMonotonicity.grid 1 lam (interval a n))
        (fun ζ => f (ζ ∘ number a n)) η = step lam f (η ∘ number a n) := by
  have hst : ArwMonotonicity.Stable η ↔ ∀ i, actives ((η ∘ number a n) i) = 0 :=
    (number a n).forall_congr_right.symm
  have h1 : (1 : ℝ) + lam ≠ 0 := by positivity
  unfold ArwMonotonicity.step step
  by_cases h : ArwMonotonicity.Stable η
  · rw [ite_eq_left h, ite_eq_left (hst.1 h)]
  rw [ite_eq_right h, ite_eq_right (mt hst.2 h), ← Equiv.sum_comp (number a n)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrate : ArwMonotonicity.rate (ArwMonotonicity.grid 1 lam (interval a n)) η (number a n i)
      / (∑ k, ArwMonotonicity.rate (ArwMonotonicity.grid 1 lam (interval a n)) η k)
      = (actives ((η ∘ number a n) i) : ℝ)
        / ∑ k, (actives ((η ∘ number a n) k) : ℝ) := by
    rw [← Equiv.sum_comp (number a n)]
    change (1 + lam) * (actives ((η ∘ number a n) i) : ℝ)
        / (∑ k, (1 + lam) * (actives ((η ∘ number a n) k) : ℝ)) = _
    rw [← Finset.mul_sum, mul_div_mul_left _ _ h1]
  have hsleep : ArwMonotonicity.attempt η (number a n i) ∘ number a n =
      Function.update (η ∘ number a n) i (sleepTry ((η ∘ number a n) i)) := by
    unfold ArwMonotonicity.attempt
    rw [Function.update_comp_equiv, Equiv.symm_apply_apply]
    congr 1
    change ArwMonotonicity.sleepTry (η (number a n i)) = sleepTry (η (number a n i))
    rcases η (number a n i) with _ | (_ | _ | k) <;> simp [ArwMonotonicity.sleepTry, sleepTry]
  have hP : ∀ j : Fin n, (ArwMonotonicity.grid 1 lam (interval a n)).P (number a n i)
      (number a n j) = ((if (j : ℤ) = i - 1 then (1 : ℝ) else 0)
        + (if (j : ℤ) = i + 1 then 1 else 0)) / 2 := by
    intro j
    change (if Adj (site a n i) (site a n j) then 1 / (2 * ((1 : ℕ) : ℝ)) else 0) = _
    simp only [adj_site]
    by_cases hl : (j : ℤ) = i - 1
    · have hr : ¬(j : ℤ) = i + 1 := by omega
      simp [hl, show ¬(i : ℤ) - 1 = i + 1 by omega]
    · by_cases hr : (j : ℤ) = i + 1
      · simp [hr, show ¬(i : ℤ) + 1 = i - 1 by omega]
      · simp [hl, hr]
  have hjumps : (∑ j, (ArwMonotonicity.grid 1 lam (interval a n)).P (number a n i) j
          * f (ArwMonotonicity.jump η (number a n i) j ∘ number a n))
        + (1 - ∑ j, (ArwMonotonicity.grid 1 lam (interval a n)).P (number a n i) j)
          * f (ArwMonotonicity.leave η (number a n i) ∘ number a n)
      = (f (move (η ∘ number a n) i ((i : ℤ) - 1))
        + f (move (η ∘ number a n) i ((i : ℤ) + 1))) / 2 := by
    rw [← move_sum η f i ((i : ℤ) - 1), ← move_sum η f i ((i : ℤ) + 1),
      ← Equiv.sum_comp (number a n), ← Equiv.sum_comp (number a n)
        ((ArwMonotonicity.grid 1 lam (interval a n)).P (number a n i))]
    simp only [hP, add_div, add_mul, Finset.sum_add_distrib, div_mul_eq_mul_div,
      ← Finset.sum_div]
    ring
  have hlam' : (ArwMonotonicity.grid 1 lam (interval a n)).lam (number a n i) = lam := rfl
  have h2 : 1 - lam / (1 + lam) = 1 / (1 + lam) := by
    rw [eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]
    ring
  beta_reduce
  rw [hrate, hlam', h2, hsleep, hjumps]

lemma iterate_eq {a : ℤ} {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (f : Conf n → ℝ) (t : ℕ) :
    (ArwMonotonicity.step (ArwMonotonicity.grid 1 lam (interval a n)))^[t]
        (fun ζ => f (ζ ∘ number a n))
      = fun η => (step lam)^[t] f (η ∘ number a n) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext η
    exact step_eq hlam _ η

lemma law_eq (a : ℤ) {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (x : interval a n → Bool) :
    ArwMonotonicity.wired 1 lam (interval a n) x = law lam n (x ∘ number a n) := by
  unfold ArwMonotonicity.wired ArwMonotonicity.law ArwMonotonicity.lawFrom law
  refine iSup_congr fun t => ?_
  have hind : (fun ζ : ArwMonotonicity.Conf (interval a n) =>
        if ArwMonotonicity.Stable ζ ∧ ArwMonotonicity.pattern ζ = x then (1 : ℝ) else 0)
      = fun ζ => (fun η : Conf n =>
          if ∀ i, η i = (if (x ∘ number a n) i then none else some 0) then (1 : ℝ) else 0)
            (ζ ∘ number a n) := by
    funext ζ
    refine if_congr ?_ rfl rfl
    have key : (∀ v : Option ℕ, ∀ b : Bool,
        v = (if b then none else some 0) ↔ v.getD 0 = 0 ∧ v.isNone = b) := by
      rintro (_ | _ | k) (_ | _) <;> simp
    rw [show (∀ i, (ζ ∘ number a n) i = (if (x ∘ number a n) i then none else some 0)) ↔
        ∀ v, ζ v = (if x v then none else some 0) from
      (number a n).forall_congr_right (q := fun v => ζ v = (if x v then none else some 0))]
    simp only [key, forall_and, funext_iff]
    rfl
  rw [hind]
  exact congrFun (iterate_eq hlam (fun η : Conf n =>
    if ∀ i, η i = (if (x ∘ number a n) i then none else some 0) then (1 : ℝ) else 0) t) _

/-! ### Windows -/

/-- The pattern on `ℤ` read from a pattern on `ℤ^1`. -/
def line (ω : Site 1 → Bool) : ℤ → Bool := fun z => ω fun _ => z

lemma measurable_line : Measurable line :=
  measurable_pi_iff.2 fun z => measurable_pi_apply (fun _ : Fin 1 => z)

lemma measurableSet_window (x : ℤ) {k : ℕ} (σ : Fin k → Bool) :
    MeasurableSet {ω : ℤ → Bool | ∀ i : Fin k, ω (x + i) = σ i} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_singleton (σ i)).preimage (measurable_pi_apply (x + (i : ℤ)))

lemma windowProb_eq {lam : ℝ} (hlam : 0 < lam) (x : ℤ) {k : ℕ} (σ : Fin k → Bool) (N : ℕ)
    (hl : -(N : ℤ) ≤ x) (hr : x + k ≤ N) :
    windowProb lam N x σ = ArwDensity.cylP 1 (interval (-N) (2 * N + 1)) (interval x k)
      (ArwMonotonicity.wired 1 lam (interval (-N) (2 * N + 1)))
      (σ ∘ (number x k).symm) := by
  unfold windowProb ArwDensity.cylP
  symm
  refine Finset.sum_equiv ((number (-N) (2 * N + 1)).symm.arrowCongr (Equiv.refl Bool))
    (fun z => ?_) (fun z _ => law_eq _ hlam z)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hmem : ∀ (i : Fin k) (j : Fin (2 * N + 1)), (j : ℤ) - N = x + i →
      site (-N) (2 * N + 1) j = site x k i := fun i j h => by
    funext _
    change -(N : ℤ) + j = x + i
    omega
  have hex : ∀ i : Fin k, ∃ j : Fin (2 * N + 1), (j : ℤ) - N = x + i := fun i => by
    have := i.2
    exact ⟨⟨(x + i + N).toNat, by omega⟩, by dsimp only; omega⟩
  have hval : ∀ (i : Fin k) (j : Fin (2 * N + 1)), (j : ℤ) - N = x + i →
      (if h : site x k i ∈ interval (-N) (2 * N + 1) then z ⟨_, h⟩ else false)
        = z (number (-N) (2 * N + 1) j) := fun i j h => by
    have hm : site x k i ∈ interval (-N) (2 * N + 1) := hmem i j h ▸ site_mem _ _ j
    rw [dite_eq_left hm]
    exact congrArg z (Subtype.ext (hmem i j h).symm)
  rw [← (number x k).forall_congr_right]
  simp only [number_val, Function.comp_apply, Equiv.symm_apply_apply]
  constructor
  · intro h i j hij
    exact (hval i j hij).symm.trans (h i)
  · intro h i
    obtain ⟨j, hj⟩ := hex i
    exact (hval i j hj).trans (h i j hj)

lemma tendsto_interval :
    Tendsto (fun N : ℕ => interval (-N) (2 * N + 1)) atTop atTop := by
  have hmem : ∀ (N : ℕ) (v : Site 1), v ∈ interval (-N) (2 * N + 1) ↔
      -(N : ℤ) ≤ v 0 ∧ v 0 ≤ N := by
    intro N v
    unfold interval
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j, _, rfl⟩
      have := j.2
      change -(N : ℤ) ≤ -(N : ℤ) + j ∧ -(N : ℤ) + j ≤ N
      omega
    · intro h
      refine ⟨⟨(v 0 + N).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
      funext i
      rw [Subsingleton.elim i 0]
      change -(N : ℤ) + ((v 0 + N).toNat : ℤ) = v 0
      omega
  refine tendsto_atTop_finset_of_monotone (fun M N h v hv => ?_) fun v => ?_
  · rw [hmem] at hv ⊢
    omega
  · exact ⟨(v 0).natAbs, (hmem _ _).2 (by omega)⟩

/-- A wired limit of the library, read on `ℤ`, is a limit in the sense of the challenge. -/
lemma isWiredLimit_line {lam : ℝ} (hlam : 0 < lam) (ν : Measure (Site 1 → Bool))
    (hν : ArwDensity.IsWiredLimit 1 lam ν) : IsWiredLimit lam (ν.map line) := by
  have := hν.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_line.aemeasurable).2 inferInstance,
    fun x k σ => ?_⟩
  have hreal : (ν.map line).real {ω | ∀ i : Fin k, ω (x + i) = σ i}
      = ν.real {ω | ∀ w : interval x k, ω w = (σ ∘ (number x k).symm) w} := by
    rw [map_measureReal_apply measurable_line (measurableSet_window x σ)]
    congr 1
    ext ω
    change (∀ i : Fin k, ω (site x k i) = σ i) ↔ _
    rw [Set.mem_ofPred_eq, ← (number x k).forall_congr_right]
    simp only [number_val, Function.comp_apply, Equiv.symm_apply_apply]
  rw [hreal]
  refine Tendsto.congr' ?_ ((hν.2.2 (interval x k) (σ ∘ (number x k).symm)).comp
    tendsto_interval)
  filter_upwards [eventually_ge_atTop (x.natAbs + k)] with N hN
  exact (windowProb_eq hlam x σ N (by omega) (by omega)).symm

/-- A limit is determined by the probabilities of the windows. -/
lemma limit_unique {lam : ℝ} {μ μ' : Measure (ℤ → Bool)} (h : IsWiredLimit lam μ)
    (h' : IsWiredLimit lam μ') : μ = μ' := by
  have := h.1
  have := h'.1
  refine IsProjectiveLimit.unique (P := fun I : Finset ℤ => μ.map I.restrict)
    (fun I => rfl) (fun I => ?_)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ z ∈ I, z.natAbs ≤ m :=
    ⟨I.sup Int.natAbs, fun z hz => Finset.le_sup (f := Int.natAbs) hz⟩
  let r : (ℤ → Bool) → (Fin (2 * m + 1) → Bool) := fun ω i => ω (-m + i)
  have hr : Measurable r := measurable_pi_iff.2 fun i => measurable_pi_apply (-(m : ℤ) + i)
  have hrr : μ'.map r = μ.map r := by
    refine Measure.ext_of_singleton fun σ => ?_
    have hset : r ⁻¹' {σ} = {ω | ∀ i : Fin (2 * m + 1), ω (-m + i) = σ i} := by
      ext ω
      exact funext_iff
    rw [Measure.map_apply hr (measurableSet_singleton σ),
      Measure.map_apply hr (measurableSet_singleton σ), hset,
      ← measureReal_eq_measureReal_iff]
    exact tendsto_nhds_unique (h'.2 _ _ σ) (h.2 _ _ σ)
  let g : (Fin (2 * m + 1) → Bool) → (I → Bool) := fun σ z =>
    σ ⟨((z : ℤ) + m).toNat, by have := hm z z.2; omega⟩
  have hg : Measurable g := measurable_of_finite g
  have hfac : I.restrict = g ∘ r := by
    funext ω z
    have := hm z z.2
    change ω z = ω (-m + (((z : ℤ) + m).toNat : ℤ))
    congr 1
    omega
  change μ'.map I.restrict = μ.map I.restrict
  rw [hfac, ← Measure.map_map hg hr, ← Measure.map_map hg hr, hrr]

/-! ### The variance -/

lemma count_line (n : ℕ) (ω : Site 1 → Bool) :
    count n (line ω) = ArwHyper.countZ (ArwHyper.seg 1 n) ω := by
  have hI : Finset.Icc (1 : ℤ) n = Finset.Ico (1 : ℤ) (1 + n) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  unfold count ArwHyper.countZ ArwHyper.seg
  rw [Finset.filter_map, Finset.card_map, hI]
  rfl

lemma measurable_count (n : ℕ) : Measurable (count n) := by
  have : count n = fun ω => ∑ z ∈ Finset.Icc (1 : ℤ) n, if ω z = true then (1 : ℝ) else 0 := by
    funext ω
    rw [Finset.sum_boole]
    rfl
  rw [this]
  exact Finset.measurable_sum _ fun z _ => Measurable.ite
    ((measurableSet_singleton true).preimage (measurable_pi_apply z))
      measurable_const measurable_const

lemma variance_line {lam : ℝ} (ν : Measure (Site 1 → Bool))
    (hν : ArwDensity.IsWiredLimit 1 lam ν) (n : ℕ) :
    variance (count n) (ν.map line) = ArwHyper.varZ ν (ArwHyper.seg 0 n) := by
  let shift : (Site 1 → Bool) → (Site 1 → Bool) := fun ω y => ω (y + fun _ => 1)
  have hs : Measurable shift :=
    measurable_pi_iff.2 fun y => measurable_pi_apply (y + fun _ => 1)
  let X : (Site 1 → Bool) → ℝ := fun ω => ArwHyper.countZ (ArwHyper.seg 0 n) ω
  have hX1 : count n ∘ line = X ∘ shift := by
    funext ω
    have hI : Finset.Icc (1 : ℤ) n = (Finset.Ico (0 : ℤ) (0 + n)).map (addRightEmbedding 1) := by
      rw [Finset.map_add_right_Ico]
      ext z
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    change count n (line ω) = (ArwHyper.countZ (ArwHyper.seg 0 n) (shift ω) : ℝ)
    unfold count ArwHyper.countZ ArwHyper.seg
    rw [hI, Finset.filter_map, Finset.filter_map, Finset.card_map, Finset.card_map]
    rfl
  have hXm : Measurable X := by
    have : X = fun ω => ∑ v ∈ ArwHyper.seg 0 n, if ω v = true then (1 : ℝ) else 0 := by
      funext ω
      rw [Finset.sum_boole]
      rfl
    rw [this]
    exact Finset.measurable_sum _ fun v _ => Measurable.ite
      ((measurableSet_singleton true).preimage (measurable_pi_apply v))
      measurable_const measurable_const
  rw [variance_map (measurable_count n).aemeasurable measurable_line.aemeasurable, hX1,
    ← variance_map hXm.aemeasurable hs.aemeasurable, hν.2.1 (fun _ => 1),
    variance_eq_integral hXm.aemeasurable]
  rfl

/-- The challenge follows from the statement of the library. -/
theorem of_hyperuniform (H : ArwHyper.Hyperuniform) (lam : ℝ) (hlam : 0 < lam)
    (μ : Measure (ℤ → Bool)) (hμ : IsWiredLimit lam μ) :
    Tendsto (fun n : ℕ => variance (count n) μ / n) atTop (𝓝 0) := by
  obtain ⟨ν, hν⟩ := ArwDensity.exists_isWiredLimit (d := 1) le_rfl hlam
  rw [limit_unique hμ (isWiredLimit_line hlam ν hν)]
  simp only [variance_line ν hν]
  exact H lam hlam ν hν

/-- The power bound of the challenge follows from the statement of the library. -/
theorem of_fluctuations (H : ArwHyper.Fluctuations) (lam : ℝ) (hlam : 0 < lam) :
    ∃ β C : ℝ, 0 < β ∧ β < 1 / 2 ∧ ∀ μ : Measure (ℤ → Bool), IsWiredLimit lam μ →
      ∀ n : ℕ, 1 ≤ n → variance (count n) μ ≤ C * (n : ℝ) ^ (2 * β) := by
  obtain ⟨β, _, C, h0, h1, _, _, _, _, hz⟩ := H lam hlam
  refine ⟨β, C, h0, h1, fun μ hμ n hn => ?_⟩
  obtain ⟨ν, hν⟩ := ArwDensity.exists_isWiredLimit (d := 1) le_rfl hlam
  rw [limit_unique hμ (isWiredLimit_line hlam ν hν), variance_line ν hν n]
  exact hz ν hν 0 n hn

/-- The limit exists, so the theorems below are not about nothing. -/
theorem exists_wiredLimit :
  ∀ lam : ℝ, 0 < lam → ∃ μ : Measure (ℤ → Bool), IsWiredLimit lam μ := by
  intro lam hlam
  obtain ⟨ν, hν⟩ := ArwDensity.exists_isWiredLimit (d := 1) le_rfl hlam
  exact ⟨_, isWiredLimit_line hlam ν hν⟩

/-- The variance of the number of particles in `{1, ..., n}` grows slower than `n`. -/
theorem hyperuniform :
  ∀ lam : ℝ, 0 < lam → ∀ μ : Measure (ℤ → Bool), IsWiredLimit lam μ →
    Tendsto (fun n : ℕ => variance (count n) μ / n) atTop (𝓝 0) := by
  exact of_hyperuniform ArwHyper.hyperuniform_closed

/-- The variance of the number of particles in `{1, ..., n}` is at most a constant times
`n ^ (2 * β)`, where `2 * β < 1`. -/
theorem variance_le_rpow :
  ∀ lam : ℝ, 0 < lam → ∃ β C : ℝ, 0 < β ∧ β < 1 / 2 ∧
    ∀ μ : Measure (ℤ → Bool), IsWiredLimit lam μ → ∀ n : ℕ, 1 ≤ n →
      variance (count n) μ ≤ C * (n : ℝ) ^ (2 * β) := by
  exact of_fluctuations ArwHyper.Wired.fluctuations_closed

end HyperuniformD1Audit
