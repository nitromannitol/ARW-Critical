/-
T1, l.656-663, first part: the restricted count and the law it is taken under.

The restricted count is read as the supremum of `r ^ (marked jumps of z)` over the `z ≥ 0` which are
supersolutions. It depends only on the bits at index zero and the stacks at positive indices, it
decreases when sleepers are added at index zero, and it is almost surely the value at the least
solution. The bits at index zero are stationary and independent of the stacks at positive indices.
-/
import Hyperuniformity.PenaltySteps
import ArwStacks.LeastSolves
import ArwStacks.AllMeasurable

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

open ArwMonotonicity ArwDensity ArwStacks

namespace ArwLower

namespace Restricted

/-! ### The future of the stacks and an environment made from bits at zero and a future -/

variable (S : Sys)

/-- The stacks at positive indices. -/
abbrev Fut := (∀ i : S.V, ℕ → S.A i) × (S.V → ℕ → Bool)

def fut (ω : Env S.A) : Fut S :=
  (fun i k => ω.1 i (k + 1), fun i k => ω.2 i (k + 1))

private noncomputable def letter0 (i : S.V) : S.A i := (S.net.p i).support_nonempty.some

noncomputable def glue (p : (S.V → Bool) × Fut S) : Env S.A :=
  (fun i k => if 0 < k then p.2.1 i (k.toNat - 1) else letter0 S i,
    fun i k => if k = 0 then p.1 i else if 0 < k then p.2.2 i (k.toNat - 1) else false)

lemma measurable_fut : Measurable (fut S) := by
  unfold fut
  fun_prop

lemma measurable_glue : Measurable (glue S) := by
  refine Measurable.prodMk ?_ ?_
  · refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
    by_cases hk : 0 < k
    · simp only [hk, ite_true]
      fun_prop
    · simp only [hk, ite_false]
      exact measurable_const
  · refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
    by_cases h0 : k = 0
    · simp only [h0, ite_true]
      fun_prop
    by_cases hk : 0 < k
    · simp only [h0, hk, ite_true, ite_false]
      fun_prop
    · simp only [h0, hk, ite_false]
      exact measurable_const

/-! ### The restricted count -/

/-- The supremum of `r ^ (marked jumps of z)` over the supersolutions `z ≥ 0`. -/
noncomputable def supPow (mark : ∀ i, Finset (S.A i)) (h : S.V → ℤ) (r : ℝ≥0∞)
    (ω : Env S.A) : ℝ≥0∞ :=
  ⨆ z : S.V → ℕ, if h ≤ S.net.H ω (fun i => (z i : ℤ)) then
    r ^ (Net.marked mark ω fun i => (z i : ℤ)).toNat else 0

private lemma measurable_marked (mark : ∀ i, Finset (S.A i)) (z : S.V → ℤ) :
    Measurable fun ω : Env S.A => Net.marked mark ω z := by
  refine Finset.measurable_sum Finset.univ fun k _ => Finset.measurable_sum (mark k) fun a _ => ?_
  have h1 : Measurable fun p : Env S.A × ℤ => ArwStacks.count (p.1.1 k) {a} p.2 :=
    measurable_from_prod_countable_left fun l =>
      AllMeas.measurable_count (fun ω : Env S.A => ω.1 k) (fun j => by fun_prop) {a}
        (Set.toFinite _).measurableSet l
  have h2 : Measurable fun ω : Env S.A => dL ω.2 z k :=
    (measurable_pi_apply k).comp (AllMeas.measurable_dL z)
  exact Measurable.comp (g := fun p : Env S.A × ℤ => ArwStacks.count (p.1.1 k) {a} p.2)
    (f := fun ω => (ω, dL ω.2 z k)) h1 (measurable_id.prodMk h2)

lemma measurable_supPow (mark : ∀ i, Finset (S.A i)) (h : S.V → ℤ) (r : ℝ≥0∞) :
    Measurable (supPow S mark h r) := by
  refine Measurable.iSup fun z => Measurable.ite ?_ ?_ measurable_const
  · simp only [Pi.le_def, Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => measurableSet_le measurable_const ?_
    change Measurable fun ω : Env S.A =>
      (z j : ℤ) - S.net.arr ω.1 (dL ω.2 fun i => (z i : ℤ)) j
    exact measurable_const.sub
      (AllMeas.measurable_arrDep S.net _ (AllMeas.measurable_dL _) j)
  · exact (measurable_of_countable fun m : ℤ => r ^ m.toNat).comp (measurable_marked S mark _)

private lemma dL_apply (b : Bits S.V) (z : S.V → ℤ) (i : S.V) :
    dL b z i = z i - (if b i (z i) then 1 else 0) + (if b i 0 then 1 else 0) := by
  simp only [dL, dep, bit, Pi.sub_apply, Pi.zero_apply]
  omega

lemma dL_nat_nonneg (b : Bits S.V) (z : S.V → ℕ) (i : S.V) :
    0 ≤ dL b (fun k => (z k : ℤ)) i := by
  rw [dL_apply]
  rcases Nat.eq_zero_or_pos (z i) with h | h
  · simp [h]
  · split_ifs <;> omega

/-- More sleepers at index zero give more jumps. -/
private lemma dL_le (b b' : Bits S.V) (hpos : ∀ i k, 0 < k → b i k = b' i k)
    (h0 : ∀ i, b i 0 ≤ b' i 0) (z : S.V → ℕ) :
    dL b (fun k => (z k : ℤ)) ≤ dL b' (fun k => (z k : ℤ)) := by
  intro i
  rw [dL_apply, dL_apply]
  rcases Nat.eq_zero_or_pos (z i) with h | h
  · simp [h]
  · rw [hpos i (z i) (by exact_mod_cast h)]
    have := h0 i
    revert this
    cases b i 0 <;> cases b' i 0 <;> simp

lemma supPow_anti (mark : ∀ i, Finset (S.A i)) (h : S.V → ℤ) {r : ℝ≥0∞} (hr : r ≤ 1)
    (ω ω' : Env S.A) (hd : ∀ i k, 0 < k → ω.1 i k = ω'.1 i k)
    (hpos : ∀ i k, 0 < k → ω.2 i k = ω'.2 i k) (h0 : ∀ i, ω.2 i 0 ≤ ω'.2 i 0) :
    supPow S mark h r ω' ≤ supPow S mark h r ω := by
  refine iSup_mono fun z => ?_
  have hdL := dL_le S ω.2 ω'.2 hpos h0 z
  have hc : ∀ (i : S.V) (T : Set (S.A i)) (l : ℤ), 0 ≤ l →
      ArwStacks.count (ω'.1 i) T l = ArwStacks.count (ω.1 i) T l := by
    intro i T l hl
    unfold ArwStacks.count
    rw [Finset.Ioc_eq_empty (not_lt.2 hl), Finset.sum_empty, Finset.sum_empty]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [hd i k (Finset.mem_Ioc.1 hk).1]
  split_ifs with h' h''
  · refine pow_le_pow_of_le_one (zero_le) hr (Int.toNat_le_toNat ?_)
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun a _ => ?_
    unfold outCount
    rw [hc k _ _ (dL_nat_nonneg S _ z k)]
    exact Least.count_mono _ _ (hdL k)
  · refine absurd (fun j => (h' j).trans ?_) h''
    change (z j : ℤ) - _ ≤ (z j : ℤ) - _
    refine sub_le_sub_left ?_ _
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hc i _ _ (dL_nat_nonneg S _ z i)]
    exact Least.count_mono _ _ (hdL i)
  · exact zero_le
  · exact le_rfl

lemma supPow_glue (mark : ∀ i, Finset (S.A i)) (h : S.V → ℤ) {r : ℝ≥0∞} (hr : r ≤ 1)
    (ω : Env S.A) : supPow S mark h r ω = supPow S mark h r (glue S (bits0 ω, fut S ω)) := by
  have hd : ∀ i (k : ℤ), 0 < k → ω.1 i k = (glue S (bits0 ω, fut S ω)).1 i k := by
    intro i k hk
    have e : ((k.toNat - 1 : ℕ) : ℤ) + 1 = k := by omega
    simp only [glue, fut, ite_eq_left hk, e]
  have hpos : ∀ i (k : ℤ), 0 < k → ω.2 i k = (glue S (bits0 ω, fut S ω)).2 i k := by
    intro i k hk
    have e : ((k.toNat - 1 : ℕ) : ℤ) + 1 = k := by omega
    simp only [glue, fut, ite_eq_right hk.ne', ite_eq_left hk, e]
  have h0 : ∀ i, (glue S (bits0 ω, fut S ω)).2 i 0 = ω.2 i 0 := fun i => by
    simp [glue, bits0]
  exact le_antisymm
    (supPow_anti S mark h hr _ ω (fun i k hk => (hd i k hk).symm)
      (fun i k hk => (hpos i k hk).symm) fun i => (h0 i).le)
    (supPow_anti S mark h hr ω _ hd hpos fun i => (h0 i).ge)

/-! ### Almost surely the restricted count is that of the least solution -/

lemma ae_solution (sh : SharedUsed) (re : RestUsed) (h : S.V → ℤ) (hh : 0 ≤ h) :
    ∀ᵐ ω ∂S.law, IsLeast {z | h ≤ S.net.H ω z} (S.net.zL ω h) ∧ 0 ≤ S.net.zL ω h := by
  obtain ⟨am, -, -, -, le, -⟩ := sh.1 S (iidBits S.s)
  have hst : Stationary (iidBits S.s) := by
    have := sh.1 S (iidBits S.s)
    exact (this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 S.s)
  have hle := le hst S.transient
  have hG : ∀ᵐ ω ∂S.law, ω ∈ S.net.Gev := ae_cond_mem am.2.1
  have hac : S.law ≪ S.net.law (iidBits S.s) := cond_absolutelyContinuous
  filter_upwards [hac.ae_le hle, hG] with ω hω hg
  have hex := (hω h).2.2
  have hz : IsLeast {z | h ≤ S.net.H ω z} (S.net.zL ω h) := by
    unfold Net.zL least
    rw [dite_eq_left hex]
    exact hex.choose_spec
  refine ⟨hz, ?_⟩
  exact ((re S (iidBits S.s)).2.1 ω hg).2 (hh.trans hz.1)

lemma supPow_eq (mark : ∀ i, Finset (S.A i)) (h : S.V → ℤ) {r : ℝ≥0∞} (hr : r ≤ 1)
    (ω : Env S.A) (hz : IsLeast {z | h ≤ S.net.H ω z} (S.net.zL ω h)) (h0 : 0 ≤ S.net.zL ω h) :
    supPow S mark h r ω = r ^ (Net.marked mark ω (S.net.zL ω h)).toNat := by
  have hcast : (fun i => (((S.net.zL ω h i).toNat : ℕ) : ℤ)) = S.net.zL ω h :=
    funext fun i => Int.toNat_of_nonneg (h0 i)
  refine le_antisymm (iSup_le fun z => ?_) ?_
  · split_ifs with hs
    · refine pow_le_pow_of_le_one (zero_le) hr (Int.toNat_le_toNat ?_)
      refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun a _ => ?_
      refine Least.count_mono _ _ ?_
      have hle : S.net.zL ω h ≤ fun i => (z i : ℤ) := hz.2 hs
      rw [dL_apply, dL_apply]
      have h1 : S.net.zL ω h k ≤ (z k : ℤ) := hle k
      have h2 : 0 ≤ S.net.zL ω h k := h0 k
      rcases h1.eq_or_lt with e | e
      · rw [e]
      · split_ifs <;> omega
    · exact zero_le
  · refine le_iSup_of_le (fun i => (S.net.zL ω h i).toNat) ?_
    rw [hcast, ite_eq_left (show h ≤ S.net.H ω (S.net.zL ω h) from hz.1)]

/-! ### The bits at zero are independent of the future -/

lemma lintegral_split (re : RestUsed) (tz : TimeZeroLaw)
    (F : (S.V → Bool) × Fut S → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (bits0 ω, fut S ω) ∂S.law
      = ∑ x, S.net.stat (iidBits S.s) {x}
          * ∫⁻ ω, F (x, fut S ω) ∂S.net.law (iidBits S.s) := by
  obtain ⟨hind, hmap⟩ := (re S (iidBits S.s)).1 S.transient S.s
  have hb : Measurable (bits0 : Env S.A → S.V → Bool) := by
    unfold bits0
    fun_prop
  have hind' : IndepFun (bits0 : Env S.A → S.V → Bool) (fut S) S.law := by
    have h := hind.comp (φ := id) (ψ := fun p (i : S.V) => p.2 i 0) measurable_id (by fun_prop)
    have e : ((fun p : (∀ i, ℕ → S.A i) × (S.V → ℕ → Bool) => fun i : S.V => p.2 i 0) ∘
        fun ω : Env S.A => (fun i (k : ℕ) => ω.1 i (-(k : ℤ)), fun i (k : ℕ) => ω.2 i (-(k : ℤ))))
          = bits0 := by
      funext ω i
      simp [bits0]
    rw [e] at h
    exact h.symm
  have : IsFiniteMeasure S.law := by
    unfold Sys.law Net.lawG
    infer_instance
  have hpair := (indepFun_iff_map_prod_eq_prod_map_map hb.aemeasurable
    (measurable_fut S).aemeasurable).1 hind'
  rw [← lintegral_map hF (hb.prodMk (measurable_fut S)), hpair,
    lintegral_prod _ hF.aemeasurable, lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hm : Measure.map (fut S) S.law = Measure.map (fut S) (S.net.law (iidBits S.s)) := hmap
  rw [tz S, mul_comm, hm]
  exact congrArg _ (lintegral_map (hF.comp measurable_prodMk_left) (measurable_fut S))

end Restricted

end ArwLower
