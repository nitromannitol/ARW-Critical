/-
Tools for `e:local`: the input cut to a finite set, the number of jumps in a finite set and in
`ℤ^d`, and two inequalities.
-/
import Localization.Pieces
import Spread.P3
import Spread.P4
import ArwPoint.StabCongr
import ArwDensity.OdoVMeas

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped NNReal ENNReal Classical

namespace ArwLocalization.Local

variable {d : ℕ}

/-! ### The cut input -/

/-- No particle outside `W`. -/
def cut (W : Finset (Site d)) (ω : Stacks d) : Stacks d :=
  (fun x => if x ∈ W then ω.1 x else 0, ω.2)

lemma measurable_cut (W : Finset (Site d)) : Measurable (cut W) := by
  refine Measurable.prodMk (Measurable.of_eval fun x => ?_) measurable_snd
  by_cases hx : x ∈ W <;> simp only [hx, ite_true, ite_false] <;> fun_prop

private lemma poisson_zero : poissonMeasure 0 = Measure.dirac 0 := by
  refine Measure.ext_of_singleton fun n => ?_
  rw [poissonMeasure_singleton]
  rcases n with _ | n <;> simp

/-- The cut input has Poisson counts in `W` and none outside. -/
lemma map_cut (lam : ℝ) [IsProbabilityMeasure (instrLaw d lam)] (p : ℝ≥0) (W : Finset (Site d)) :
    (stackMeasure d lam p).map (cut W) = stackP d lam (fun y => if y ∈ W then p else 0) := by
  have hf : ∀ x : Site d, Measurable fun n : ℕ => if x ∈ W then n else 0 :=
    fun _ => measurable_of_countable _
  have h1 : (Measure.infinitePi fun _ : Site d => poissonMeasure p).map
        (fun h x => if x ∈ W then h x else 0)
      = Measure.infinitePi fun x : Site d => poissonMeasure (if x ∈ W then p else 0) := by
    rw [Measure.infinitePi_map_pi (fun _ : Site d => poissonMeasure p)
      (f := fun x n => if x ∈ W then n else 0) hf]
    congr 1
    funext x
    by_cases hx : x ∈ W
    · simp [hx]
    · simp [hx, poisson_zero, Measure.map_const]
  unfold stackMeasure stackP
  rw [← h1]
  conv_rhs => rw [← Measure.map_id (μ := Measure.infinitePi fun _ : Site d =>
    Measure.infinitePi fun _ : ℕ => instrLaw d lam)]
  have hm : Measurable fun (h : Site d → ℕ) (x : Site d) => if x ∈ W then h x else 0 :=
    Measurable.of_eval fun x => (hf x).comp (measurable_pi_apply x)
  exact (Measure.map_prod_map _ _ hm measurable_id).symm

/-- `u_V` depends only on the counts in `V`. -/
lemma uV_cut (V : Finset (Site d)) (ω : Stacks d) {x : Site d} :
    uV d V (cut V ω) x = uV d V ω x := by
  have ho : odoV d V (cut V ω) x = odoV d V ω x :=
    ArwPoint.odoV_congr_on V (cut V ω) ω (fun y hy => ⟨by simp [cut, hy], rfl⟩) x
  unfold uV ArwSpread.jumpsV
  rw [ho]
  rfl

/-! ### Jumps -/

private lemma measurable_jumpsOut (x : Site d) (k : ℕ) :
    Measurable fun ω : Stacks d => jumpsOut d ω x k := by
  have e : (fun ω : Stacks d => jumpsOut d ω x k)
      = fun ω => ∑ j ∈ Finset.range k, if ω.2 x j = none then 0 else 1 := by
    funext ω
    rw [jumpsOut, Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ => by simp [ite_not]
  rw [e]
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  have h : Measurable fun ω : Stacks d => ω.2 x j := by fun_prop
  exact (measurable_from_top (f := fun m : Instr d => if m = none then 0 else 1)).comp h

private lemma measurable_cap (x : Site d) (o : Stacks d → ℕ∞) (ho : Measurable o) :
    Measurable fun ω =>
      if o ω = ⊤ then (⊤ : ℕ∞) else (jumpsOut d ω x (o ω).toNat : ℕ∞) := by
  have h : Measurable fun q : Stacks d × ℕ∞ =>
      if q.2 = ⊤ then (⊤ : ℕ∞) else (jumpsOut d q.1 x q.2.toNat : ℕ∞) := by
    refine measurable_from_prod_countable_left fun k => ?_
    by_cases hk : k = ⊤
    · simp [hk]
    · simp only [hk, ite_false]
      exact (measurable_from_top (f := fun n : ℕ => (n : ℕ∞))).comp (measurable_jumpsOut x _)
  exact h.comp (measurable_id.prodMk ho)

lemma measurable_jumpsV (V : Finset (Site d)) (x : Site d) :
    Measurable fun ω => ArwSpread.jumpsV d V ω x :=
  measurable_cap x _ (odoVMeas_holds d V x)

lemma measurable_odometer (x : Site d) : Measurable fun ω : Stacks d => odometer d ω x := by
  have hle : ∀ a : ℕ∞, MeasurableSet {ω : Stacks d | odometer d ω x ≤ a} := by
    intro a
    simp only [odometer, iSup_le_iff, Set.ofPred_forall]
    exact MeasurableSet.iInter fun V =>
      odoVMeas_holds d V x (MeasurableSet.of_discrete (s := Set.Iic a))
  refine measurable_to_countable' fun c => ?_
  have e : (fun ω : Stacks d => odometer d ω x) ⁻¹' {c} =
      {ω | odometer d ω x ≤ c} \ ⋃ (b : ℕ∞) (_ : b < c), {ω | odometer d ω x ≤ b} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_iUnion, not_exists, not_le]
    exact ⟨fun h => ⟨h.le, fun b hb => h ▸ hb⟩,
      fun h => le_antisymm h.1 (not_lt.1 fun hc => lt_irrefl _ (h.2 _ hc))⟩
  rw [e]
  exact MeasurableSet.diff (hle c) (MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ => hle b)

lemma measurable_jumpsInf (x : Site d) : Measurable fun ω => ArwSpread.jumpsInf d ω x :=
  measurable_cap x _ (measurable_odometer x)

lemma measurable_uV (V : Finset (Site d)) (x : Site d) : Measurable fun ω => uV d V ω x :=
  (measurable_from_top (f := fun n : ℕ∞ => (n.toNat : ℝ))).comp (measurable_jumpsV V x)

lemma measurable_uInf (x : Site d) : Measurable fun ω => uInf d ω x :=
  (measurable_from_top (f := fun n : ℕ∞ => (n.toNat : ℝ))).comp (measurable_jumpsInf x)

private lemma cap_mono (ω : Stacks d) (x : Site d) {u v : ℕ∞} (h : u ≤ v) :
    (if u = ⊤ then ⊤ else (jumpsOut d ω x u.toNat : ℕ∞))
      ≤ if v = ⊤ then ⊤ else (jumpsOut d ω x v.toNat : ℕ∞) := by
  by_cases hv : v = ⊤
  · simp [hv]
  rw [ite_eq_right hv, ite_eq_right (ne_top_of_le_ne_top hv h)]
  exact_mod_cast Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.range_subset_range.2 (ENat.toNat_le_toNat h hv)))

lemma jumpsV_le_jumpsInf (V : Finset (Site d)) (ω : Stacks d) (x : Site d) :
    ArwSpread.jumpsV d V ω x ≤ ArwSpread.jumpsInf d ω x :=
  cap_mono ω x (le_iSup (fun W => odoV d W ω x) V)

lemma uV_le_uInf (V : Finset (Site d)) {ω : Stacks d} {x : Site d}
    (h : ArwSpread.jumpsInf d ω x ≠ ⊤) : uV d V ω x ≤ uInf d ω x := by
  unfold uV uInf
  exact_mod_cast ENat.toNat_le_toNat (jumpsV_le_jumpsInf V ω x) h

/-- `u_V` grows with the domain and with the input. -/
lemma uV_mono {V W : Finset (Site d)} (hVW : V ⊆ W) (h h' : Site d → ℕ)
    (ins : Site d → ℕ → Instr d) (hh : ∀ y ∈ V, h y ≤ h' y) {x : Site d}
    (ht : ArwSpread.jumpsInf d (h', ins) x ≠ ⊤) :
    uV d V (h, ins) x ≤ uV d W (h', ins) x := by
  unfold uV
  exact_mod_cast ENat.toNat_le_toNat (ArwSpread.JumpsMono_holds d V W h h' ins hVW hh x).2
    (ne_top_of_le_ne_top ht (jumpsV_le_jumpsInf W _ x))

/-- If `ℤ^d` uses no instruction outside `W`, then `V` needs no more than `W`. -/
lemma odoV_le_of_vanish (V W : Finset (Site d)) (ω : Stacks d)
    (h : ∀ y ∉ W, odometer d ω y = 0) (x : Site d) : odoV d V ω x ≤ odoV d W ω x := by
  refine iSup₂_le fun l hl => le_iSup₂_of_le l (fun k hk => ⟨?_, (hl k hk).2⟩) le_rfl
  by_contra hmem
  have h1 : ((l.count l[k] : ℕ) : ℕ∞) ≤ odometer d ω l[k] :=
    le_iSup_of_le V (le_iSup₂ (f := fun m (_ : Legal d V ω m) => ((m.count l[k] : ℕ) : ℕ∞)) l hl)
  rw [h _ hmem, nonpos_iff_eq_zero, Nat.cast_eq_zero, List.count_eq_zero] at h1
  exact h1 (List.getElem_mem hk)

/-- A finite set of sites lies in all large boxes. -/
lemma subset_box (V : Finset (Site d)) : ∃ n : ℕ, ∀ m, n ≤ m → V ⊆ box d m := by
  refine ⟨V.sup fun x => Finset.univ.sup fun k => (x k).natAbs, fun m hm x hx => ?_⟩
  refine Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 ?_
  have h : (x k).natAbs ≤ m :=
    ((Finset.le_sup (f := fun k => (x k).natAbs) (Finset.mem_univ k)).trans
      (Finset.le_sup (f := fun x : Site d => Finset.univ.sup fun k => (x k).natAbs) hx)).trans hm
  omega

/-- A finite odometer is reached in all large boxes. -/
lemma eventually_uV_eq (ω : Stacks d) (x : Site d) (h : ArwSpread.jumpsInf d ω x ≠ ⊤) :
    ∃ n : ℕ, ∀ m, n ≤ m → uV d (box d m) ω x = uInf d ω x := by
  have ht : odometer d ω x ≠ ⊤ := fun e => h (by simp [ArwSpread.jumpsInf, e])
  obtain ⟨V, hV⟩ : ∃ V, odoV d V ω x = odometer d ω x := by
    obtain ⟨V, hV⟩ := ENat.exists_eq_iSup_of_lt_top (f := fun W => odoV d W ω x)
      (lt_top_iff_ne_top.2 ht)
    exact ⟨V, hV⟩
  obtain ⟨n, hn⟩ := subset_box V
  refine ⟨n, fun m hm => ?_⟩
  have e : odoV d (box d m) ω x = odometer d ω x := by
    refine le_antisymm (le_iSup (fun W => odoV d W ω x) _) (hV ▸ ?_)
    exact (ArwSpread.JumpsMono_holds d V (box d m) ω.1 ω.1 ω.2 (hn m hm) (fun _ _ => le_rfl) x).1
  unfold uV uInf ArwSpread.jumpsV ArwSpread.jumpsInf
  rw [e]

/-! ### Two inequalities -/

/-- Cauchy--Schwarz on an event. -/
lemma integral_indicator_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (u : Ω → ℝ) (hu0 : ∀ ω, 0 ≤ u ω) (hu2 : MemLp u 2 μ)
    (B : Set Ω) (hB : MeasurableSet B) :
    ∫ ω, B.indicator u ω ∂μ ≤ Real.sqrt (∫ ω, u ω ^ 2 ∂μ) * Real.sqrt (μ.real B) := by
  have h1 : MemLp (B.indicator fun _ => (1 : ℝ)) 2 μ := (memLp_const 1).indicator hB
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (p := 2) (q := 2) (f := u)
    (g := B.indicator fun _ => (1 : ℝ)) Real.HolderConjugate.two_two (ae_of_all _ hu0)
    (ae_of_all _ fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    (by simpa using hu2) (by simpa using h1)
  have e1 : (fun ω => u ω * B.indicator (fun _ => (1 : ℝ)) ω) = B.indicator u := by
    funext ω
    by_cases hω : ω ∈ B <;> simp [hω]
  have e2 : (fun ω => B.indicator (fun _ => (1 : ℝ)) ω ^ (2 : ℝ))
      = B.indicator fun _ => (1 : ℝ) := by
    funext ω
    by_cases hω : ω ∈ B <;> simp [hω]
  rw [e1, e2, integral_indicator_const _ hB] at h
  simpa [Real.sqrt_eq_rpow] using h

/-- Hölder: the `L^2` norm from the first and the fourth moment. -/
lemma eLpNorm_two_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (D u : Ω → ℝ)
    (hD : Measurable D) (hD0 : ∀ᵐ ω ∂μ, 0 ≤ D ω)
    (hDu : ∀ᵐ ω ∂μ, D ω ≤ u ω) :
    eLpNorm D 2 μ ≤ (∫⁻ ω, ENNReal.ofReal (D ω) ∂μ) ^ (1 / 3 : ℝ)
      * (∫⁻ ω, ENNReal.ofReal (u ω) ^ 4 ∂μ) ^ (1 / 6 : ℝ) := by
  set f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (D ω) with hf
  have hfm : Measurable f := hD.ennreal_ofReal
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (f := fun ω => f ω ^ (2 / 3 : ℝ))
    (g := fun ω => f ω ^ (4 / 3 : ℝ)) (hfm.pow_const _).aemeasurable
    (hfm.pow_const _).aemeasurable
  have e1 : ∀ ω, f ω ^ (2 / 3 : ℝ) * f ω ^ (4 / 3 : ℝ) = f ω ^ (2 : ℝ) := by
    intro ω
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e2 : ∀ ω, (f ω ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = f ω := by
    intro ω
    rw [← ENNReal.rpow_mul]
    norm_num
  have e3 : ∀ ω, (f ω ^ (4 / 3 : ℝ)) ^ (3 : ℝ) = f ω ^ 4 := by
    intro ω
    rw [← ENNReal.rpow_mul, show (4 / 3 : ℝ) * 3 = ((4 : ℕ) : ℝ) by norm_num,
      ENNReal.rpow_natCast]
  simp only [Pi.mul_apply, e1, e2, e3] at h
  have h4 : ∫⁻ ω, f ω ^ 4 ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (u ω) ^ 4 ∂μ := by
    refine lintegral_mono_ae (hDu.mono fun ω hω => ?_)
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hω) 4
  have e4 : ∫⁻ ω, ‖D ω‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ ω, f ω ^ (2 : ℝ) ∂μ :=
    lintegral_congr_ae (hD0.mono fun ω hω => by
      simp only [hf, Real.enorm_eq_ofReal hω])
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hD.aestronglyMeasurable, ENNReal.toReal_ofNat, e4]
  calc (∫⁻ ω, f ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
      ≤ ((∫⁻ ω, f ω ∂μ) ^ (1 / (3 / 2) : ℝ)
          * (∫⁻ ω, f ω ^ 4 ∂μ) ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
    _ = (∫⁻ ω, f ω ∂μ) ^ (1 / 3 : ℝ) * (∫⁻ ω, f ω ^ 4 ∂μ) ^ (1 / 6 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num
    _ ≤ _ := by gcongr

end ArwLocalization.Local
