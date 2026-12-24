import StoredChips.Network
import ArwStacks.MeanJumps
import StoredChips.LeastSolutions
import StoredChips.InverseEquation
import StoredChips.TerminalLawSourceFree
import StoredChips.FreshDirections
import StoredChips.SelectionProb
import StoredChips.OrdinaryTranslate
import StoredChips.OrdinaryAction

/-
Taken from `lean/arw-stacks/ArwStacks/MeanJumps.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
The mean number of jumps under the law conditioned on no cycle.

For a nonnegative source the zero-bit equation is solved by routing along the arrows with positive
index, whose expectation is the Green matrix applied to the source.
-/

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ENNReal Topology

open ArwStacks

namespace HeightStacks

universe u v

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

namespace Mean

variable (net : Net V A)

/-! ### Measurability -/

/-! ### Expectations -/

/-- The expectation of a least solution whose source is independent of the positive directions. -/
lemma integral_sol {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (htr : net.Transient) (μ : Measure (Env Ht A)) [IsProbabilityMeasure μ]
    (src : S → V → ℤ) (hsrc : ∀ τ, 0 ≤ src τ) (σ : Env Ht A → S) (q : Env Ht A → V → ℤ)
    (hσ : Measurable σ)
    (hind : IndepFun (fun (ω : Env Ht A) i (k : ℕ) => ω.1 i (k + 1)) σ μ)
    (hmap : Measure.map (fun (ω : Env Ht A) i (k : ℕ) => ω.1 i (k + 1)) μ
      = Measure.map (fun (e : Dirs A) i (k : ℕ) => e i (k + 1)) net.dirLaw)
    (hq : ∀ᵐ ω ∂μ, 0 ≤ q ω ∧
      IsLeast {x | net.Super0 ω.1 (src (σ ω)) x} (q ω)) (i : V) :
    Integrable (fun ω => (q ω i : ℝ)) μ ∧
      ∫ ω, (q ω i : ℝ) ∂μ = ∑ τ, μ.real {ω | σ ω = τ} * ∑ j, net.green j i * src τ j := by
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  -- the iterates as functions of the positive directions alone
  let fill : (∀ i, ℕ → A i) → Dirs A := fun f i x =>
    f i (x - 1).toNat
  let fut : Env Ht A → ∀ i, ℕ → A i := fun ω i k => ω.1 i (k + 1)
  let futd : Dirs A → ∀ i, ℕ → A i := fun e i k => e i (k + 1)
  have hfut : Measurable fut := Measurable.of_eval fun i => Measurable.of_eval fun k =>
    (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
  have hfutd : Measurable futd := Measurable.of_eval fun i => Measurable.of_eval fun k =>
    (measurable_pi_apply _).comp (measurable_pi_apply i)
  have hfill : Measurable fill := Measurable.of_eval fun i => Measurable.of_eval fun x =>
    (measurable_pi_apply _).comp (measurable_pi_apply i)
  have hcount : ∀ (e e' : Dirs A), (∀ i (x : ℤ), 1 ≤ x → e i x = e' i x) → ∀ s : V → ℤ, 0 ≤ s →
      ∀ n, ArwStacks.Mean.iter net e s n = ArwStacks.Mean.iter net e' s n := by
    intro e e' h s hs n
    induction n with
    | zero => rfl
    | succ n ih =>
      funext j
      simp only [ArwStacks.Mean.iter, Net.arr, ← ih]
      refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
      have h0 : 0 ≤ ArwStacks.Mean.iter net e s n l := ArwStacks.Mean.iter_nonneg net e hs n l
      unfold count
      rw [Finset.Ioc_eq_empty (a := ArwStacks.Mean.iter net e s n l) (b := 0) (by omega), Finset.sum_empty,
        Finset.sum_empty]
      refine congrArg (· - 0) (Finset.sum_congr rfl fun x hx => ?_)
      rw [h l x (by have := (Finset.mem_Ioc.1 hx).1; omega)]
  have hfe : ∀ (e : Dirs A) (s : V → ℤ), 0 ≤ s → ∀ n, ArwStacks.Mean.iter net (fill (futd e)) s n = ArwStacks.Mean.iter net e s n := by
    intro e s hs n
    refine hcount _ _ (fun l x hx => ?_) s hs n
    have h : (((x - 1).toNat : ℕ) : ℤ) + 1 = x := by omega
    simp only [fill, futd, h]
  let F : S → ℕ → (∀ i, ℕ → A i) → ℝ := fun τ n f => (ArwStacks.Mean.iter net (fill f) (src τ) n i : ℝ)
  have hF : ∀ τ n, Measurable (F τ n) := fun τ n =>
    (measurable_of_countable (fun t : ℤ => (t : ℝ))).comp
      ((measurable_pi_apply i).comp ((ArwStacks.Mean.meas_iter net (src τ) n).comp hfill))
  have hFb : ∀ τ n f, ‖F τ n f‖ ≤ (ArwStacks.Mean.bd (src τ) n : ℝ) := by
    intro τ n f
    have h0 : 0 ≤ ArwStacks.Mean.iter net (fill f) (src τ) n i := ArwStacks.Mean.iter_nonneg net _ (hsrc τ) n i
    have h1 : ArwStacks.Mean.iter net (fill f) (src τ) n i ≤ ArwStacks.Mean.bd (src τ) n := ArwStacks.Mean.iter_le_bd net _ (hsrc τ) n i
    simp only [F]
    rw [Real.norm_of_nonneg (by exact_mod_cast h0)]
    exact_mod_cast h1
  have hFi : ∀ τ n, Integrable (fun ω => F τ n (fut ω)) μ := fun τ n =>
    Integrable.of_bound ((hF τ n).comp hfut).aestronglyMeasurable _
      (ae_of_all _ fun ω => hFb τ n _)
  have hSm : ∀ τ, MeasurableSet {ω | σ ω = τ} := fun τ => hσ (measurableSet_singleton τ)
  have hsplit : ∀ (G : S → Env Ht A → ℝ), (fun ω => G (σ ω) ω)
      = fun ω => ∑ τ, {ω | σ ω = τ}.indicator (G τ) ω := by
    intro G
    funext ω
    rw [Finset.sum_eq_single (σ ω)]
    · rw [Set.indicator_of_mem (show ω ∈ {x | σ x = σ ω} from rfl)]
    · exact fun τ _ h => Set.indicator_of_notMem (fun h' => h h'.symm) _
    · exact fun h => absurd (Finset.mem_univ _) h
  -- the integral of one iterate
  have hn : ∀ n, Integrable (fun ω => F (σ ω) n (fut ω)) μ ∧
      ∫ ω, F (σ ω) n (fut ω) ∂μ
        = ∑ τ, μ.real {ω | σ ω = τ} * ∫ e, (ArwStacks.Mean.iter net e (src τ) n i : ℝ) ∂net.dirLaw := by
    intro n
    rw [hsplit fun τ ω => F τ n (fut ω)]
    refine ⟨integrable_finsetSum _ fun τ _ => (hFi τ n).indicator (hSm τ), ?_⟩
    rw [integral_finsetSum _ fun τ _ => (hFi τ n).indicator (hSm τ)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have h1 : {ω | σ ω = τ}.indicator (fun ω => F τ n (fut ω))
        = fun ω => F τ n (fut ω) * ({τ} : Set S).indicator (fun _ => (1 : ℝ)) (σ ω) := by
      funext ω
      by_cases h : σ ω = τ <;> simp [h]
    have h2 : IndepFun (fun ω => F τ n (fut ω))
        (fun ω => ({τ} : Set S).indicator (fun _ => (1 : ℝ)) (σ ω)) μ :=
      hind.comp (hF τ n) (measurable_of_finite (({τ} : Set S).indicator fun _ => (1 : ℝ)))
    have h3 : (fun ω => ({τ} : Set S).indicator (fun _ => (1 : ℝ)) (σ ω))
        = {ω | σ ω = τ}.indicator fun _ => (1 : ℝ) := by
      funext ω
      by_cases h : σ ω = τ <;> simp [h]
    have h4 : ∫ ω, F τ n (fut ω) ∂μ = ∫ e, (ArwStacks.Mean.iter net e (src τ) n i : ℝ) ∂net.dirLaw := by
      rw [← integral_map hfut.aemeasurable (hF τ n).aestronglyMeasurable, hmap,
        integral_map hfutd.aemeasurable (hF τ n).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun e => ?_)
      simp only [F, hfe e (src τ) (hsrc τ) n]
    rw [h1, h2.integral_fun_mul_eq_mul_integral (hFi τ n).aestronglyMeasurable
      (by rw [h3]; exact ((integrable_const 1).indicator (hSm τ)).aestronglyMeasurable), h3,
      integral_indicator_const _ (hSm τ), smul_eq_mul, mul_one, h4, mul_comm]
  -- the limit
  have hev : ∀ᵐ ω ∂μ, (∀ᶠ n in atTop, F (σ ω) n (fut ω) = (q ω i : ℝ)) ∧
      ∀ n, F (σ ω) n (fut ω) ≤ (q ω i : ℝ) := by
    filter_upwards [hq] with ω h
    have he : ∀ n, F (σ ω) n (fut ω) = (ArwStacks.Mean.iter net ω.1 (src (σ ω)) n i : ℝ) := by
      intro n
      simp only [F]
      exact congrArg (fun x : V → ℤ => (x i : ℝ)) (hfe ω.1 (src (σ ω)) (hsrc _) n)
    have hE := ArwStacks.Mean.eventually_iter_eq net ω.1 (hsrc (σ ω)) h.1 h.2
    refine ⟨hE.mono fun n hn => by rw [he, hn], fun n => ?_⟩
    rw [he]
    obtain ⟨m, hm, hnm⟩ := (hE.and (eventually_ge_atTop n)).exists
    have h1 : ArwStacks.Mean.iter net ω.1 (src (σ ω)) n i ≤ q ω i :=
      (ArwStacks.Mean.iter_mono net ω.1 (hsrc (σ ω)) hnm i).trans_eq (congrFun hm i)
    exact_mod_cast h1
  have hmono : ∀ᵐ ω ∂μ, Monotone fun n => F (σ ω) n (fut ω) := ae_of_all _ fun ω a b hab => by
    have h1 : ArwStacks.Mean.iter net (fill (fut ω)) (src (σ ω)) a i ≤ ArwStacks.Mean.iter net (fill (fut ω)) (src (σ ω)) b i :=
      ArwStacks.Mean.iter_mono net _ (hsrc _) hab i
    change F (σ ω) a (fut ω) ≤ F (σ ω) b (fut ω)
    simp only [F]
    exact_mod_cast h1
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => F (σ ω) n (fut ω)) atTop (𝓝 (q ω i : ℝ)) := by
    filter_upwards [hev] with ω h
    exact tendsto_const_nhds.congr' (h.1.mono fun n hn => hn.symm)
  have hL : Tendsto (fun n => ∫ ω, F (σ ω) n (fut ω) ∂μ) atTop
      (𝓝 (∑ τ, μ.real {ω | σ ω = τ} * ∑ j, net.green j i * src τ j)) := by
    simp only [fun n => (hn n).2]
    exact tendsto_finsetSum _ fun τ _ => (ArwStacks.Mean.tendsto_int_iter net htr (hsrc τ) i).const_mul _
  have hqm : AEStronglyMeasurable (fun ω => (q ω i : ℝ)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hn n).1.aestronglyMeasurable) hlim
  have hqi : Integrable (fun ω => (q ω i : ℝ)) μ := by
    refine ⟨hqm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    swap
    · filter_upwards [hq] with ω h
      have h1 : 0 ≤ q ω i := h.1 i
      change (0 : ℝ) ≤ (q ω i : ℝ)
      exact_mod_cast h1
    have hmct : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (F (σ ω) n (fut ω)) ∂μ) atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal (q ω i : ℝ) ∂μ)) := by
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun n => (hn n).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal) ?_ ?_
      · filter_upwards [hmono] with ω h a b hab
        exact ENNReal.ofReal_le_ofReal (h hab)
      · filter_upwards [hlim] with ω h
        exact ENNReal.tendsto_ofReal h
    have h2 : ∀ n, ∫⁻ ω, ENNReal.ofReal (F (σ ω) n (fut ω)) ∂μ
        = ENNReal.ofReal (∫ ω, F (σ ω) n (fut ω) ∂μ) := fun n =>
      (ofReal_integral_eq_lintegral_ofReal (hn n).1 (ae_of_all _ fun ω => by
        have h1 : 0 ≤ ArwStacks.Mean.iter net (fill (fut ω)) (src (σ ω)) n i := ArwStacks.Mean.iter_nonneg net _ (hsrc _) n i
        change (0 : ℝ) ≤ F (σ ω) n (fut ω)
        simp only [F]
        exact_mod_cast h1)).symm
    simp only [h2] at hmct
    rw [tendsto_nhds_unique hmct (ENNReal.tendsto_ofReal hL)]
    exact ENNReal.ofReal_lt_top
  refine ⟨hqi, ?_⟩
  have h1 := integral_tendsto_of_tendsto_of_monotone (fun n => (hn n).1) hqi hmono hlim
  exact tendsto_nhds_unique h1 hL

omit [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
/-- The mean height at one site, from the law of the vector of states. -/
lemma sum_heights (μ : Measure (Env Ht A)) [IsProbabilityMeasure μ] (σ : Env Ht A → V → Ht)
    (hσ : Measurable σ) (j : V) :
    ∑ τ : V → Ht, μ.real {ω | σ ω = τ} * (((hgt (τ j) : ℕ) : ℤ) : ℝ)
      = ∫ ω, (hgt (σ ω j) : ℝ) ∂μ := by
  rw [← integral_map (f := fun τ : V → Ht => (hgt (τ j) : ℝ)) hσ.aemeasurable
    (measurable_of_finite _).aestronglyMeasurable, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_measureReal_apply hσ (measurableSet_singleton τ), smul_eq_mul, Int.cast_natCast]
  rfl

end Mean

open Mean in
theorem MeanJumps_holds {net : Net V A} {ν : Measure (Bits Ht V)} : MeanJumps net ν := by
  intro hstat htr t i
  have := hstat.prob
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (net.law ν) := by unfold Net.law; infer_instance
  have hmeas : AllMeasurable Ht net := AllMeasurable_holds net
  obtain ⟨hFm, hGm, hzm, -, hqm, -⟩ := id hmeas
  have hsel : SelectionProb net ν := SelectionProb_holds
  obtain ⟨hdet, hFv⟩ := hsel hstat htr
  have hF0 : net.law ν (net.Fev (Ht := Ht)) ≠ 0 := by
    rw [hFv.1]
    exact (ENNReal.ofReal_pos.2 hdet).ne'
  have hPhi := Bij.measure_inter_preimage_Phi (net := net) (ν := ν) CountCocycle_holds
    (ShiftsPreserve_holds (net := net) (ν := ν)) hmeas hstat htr 0
  have hFG : net.law ν (net.Fev (Ht := Ht)) = net.law ν (net.Gev (Ht := Ht)) := hFv.1.trans hFv.2.symm
  have hG0 : net.law ν (net.Gev (Ht := Ht)) ≠ 0 := hFG ▸ hF0
  have hPF : IsProbabilityMeasure (net.lawF ν) := cond_isProbabilityMeasure hF0
  have hPG : IsProbabilityMeasure (net.lawG ν) := cond_isProbabilityMeasure hG0
  have hmap : Measure.map (net.Phi 0) (net.lawF ν) = net.lawG ν := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply hPhi.1 hB]
    unfold Net.lawF Net.lawG
    rw [cond_apply hFm, cond_apply hGm, hPhi.2 B hB, hFG]
  have hfresh := FreshDirections_holds (net := net) (ν := ν) hsel hmeas hstat htr
  have hdir : Measure.map (fun (ω : Env Ht A) i (k : ℕ) => ω.1 i (k + 1)) (net.law ν)
      = Measure.map (fun (e : Dirs A) i (k : ℕ) => e i (k + 1)) net.dirLaw := by
    have hfutd : Measurable fun (e : Dirs A) i (k : ℕ) => e i (k + 1) :=
      Measurable.of_eval fun i => Measurable.of_eval fun k =>
        (measurable_pi_apply _).comp (measurable_pi_apply i)
    have h : (fun (ω : Env Ht A) i (k : ℕ) => ω.1 i (k + 1))
        = (fun (e : Dirs A) i (k : ℕ) => e i (k + 1)) ∘ Prod.fst := rfl
    rw [h, ← Measure.map_map hfutd measurable_fst]
    unfold Net.law
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  -- the jumps at source zero
  have hinv := InverseEquation_holds (net := net) (ν := ν) hstat htr
  have hyneg : ∀ᵐ ω ∂net.lawF ν, ∀ j, net.ysol ω 0 j ≤ 0 := by
    have hex : ∀ᵐ ω ∂net.lawF ν, ∃ z, IsLeast {z | net.Super ω 0 z} z := by
      refine (cond_absolutelyContinuous).ae_le ?_
      filter_upwards [LeastExists_holds net ν hstat htr] with ω h
      exact (h 0).1
    filter_upwards [hex] with ω ⟨z, hz⟩ j
    have hsup : net.Super ω 0 0 := by
      intro l
      have h : dep ω.2 0 ≤ 0 := fun m => by
        simp only [dep, bit, Pi.sub_apply, Pi.zero_apply]
        omega
      have := (Least.arr_mono net ω.1 h l).trans_eq (congrFun (ArwStacks.Mean.arr_zero net ω.1) l)
      simpa using this
    have hz0 : net.zsol ω 0 = z := by
      have hex' : ∃ x, IsLeast {x | net.Super ω 0 x} x := ⟨z, hz⟩
      unfold Net.zsol least
      rw [dite_eq_left hex']
      exact hex'.choose_spec.unique hz
    have h1 : z j ≤ 0 := hz.2 hsup j
    simp only [Net.ysol, hz0, dep, bit, Pi.sub_apply]
    omega
  let H : Env Ht A → V → ℤ := fun ω => net.qsol ω.1 (fun j => (hgt (ω.2 j 0) : ℤ))
  have hHm : Measurable H := by
    have h1 : Measurable fun p : (V → ℤ) × Env Ht A => net.qsol p.2.1 p.1 :=
      measurable_from_prod_countable_right fun s => (hqm s).comp measurable_fst
    have h2 : Measurable fun ω : Env Ht A => fun j => (hgt (ω.2 j 0) : ℤ) := by
      refine Measurable.of_eval fun j => ?_
      exact (measurable_of_finite fun c : Ht => (hgt c : ℤ)).comp
        ((measurable_pi_apply (0 : ℤ)).comp
          ((comap_measurable Seq.val).comp ((measurable_pi_apply j).comp measurable_snd)))
    exact h1.comp (h2.prodMk measurable_id)
  have hbit : ∀ ω : Env Ht A, (fun j => (hgt ((net.Phi 0 ω).2 j 0) : ℤ))
      = bit ω.2 (net.zsol ω 0) - 0 := by
    intro ω
    funext j
    simp [Net.Phi, shift, shiftBits, bit, move_apply]
  have hHF : ∀ᵐ ω ∂net.lawF ν, H (net.Phi 0 ω) = -(net.ysol ω 0) ∧
      0 ≤ -(net.ysol ω 0) ∧ IsLeast {x | net.Super0 (net.Phi 0 ω).1
        (fun j => (hgt ((net.Phi 0 ω).2 j 0) : ℤ)) x} (-(net.ysol ω 0)) := by
    filter_upwards [hinv, hyneg] with ω h hneg
    have hl := h 0
    rw [← hbit ω] at hl
    refine ⟨Ord.qsol_eq net hl, fun j => ?_, hl⟩
    simp only [Pi.zero_apply, Pi.neg_apply]
    have := hneg j
    omega
  have hHG : ∀ᵐ ω ∂net.lawG ν, 0 ≤ H ω ∧
      IsLeast {x | net.Super0 ω.1 (fun j => (hgt (ω.2 j 0) : ℤ)) x} (H ω) := by
    have h1 : ∀ᵐ ω ∂net.lawG ν,
        ∃ q, IsLeast {x | net.Super0 ω.1 (fun j => (hgt (ω.2 j 0) : ℤ)) x} q := by
      refine cond_absolutelyContinuous.ae_le ?_
      filter_upwards [LeastExists_holds net ν hstat htr] with ω h
      exact (h _).2.1
    have h2 : ∀ᵐ ω ∂net.lawG ν, 0 ≤ H ω := by
      rw [← hmap]
      refine (ae_map_iff hPhi.1.aemeasurable
        (hHm (MeasurableSet.of_discrete (s := {x : V → ℤ | 0 ≤ x})))).2 ?_
      filter_upwards [hHF] with ω h
      rw [h.1]
      exact h.2.1
    filter_upwards [h1, h2] with ω ⟨q, hq⟩ h
    have hH : H ω = q := Ord.qsol_eq net hq
    exact ⟨h, by rwa [hH]⟩
  have hind : IndepFun (fun (ω : Env Ht A) i (k : ℕ) => ω.1 i (k + 1)) (fun ω j => ω.2 j 0)
      (net.lawG ν) := by
    have h := (hfresh (net.Gev (Ht := Ht)) (by simp)).1
    have hg : Measurable fun p : (∀ i, ℕ → A i) × Bits Ht V => fun j => p.2 j 0 :=
      Measurable.of_eval fun j => (measurable_pi_apply (0 : ℤ)).comp
        ((comap_measurable Seq.val).comp ((measurable_pi_apply j).comp measurable_snd))
    exact h.comp measurable_id hg
  have hσm : Measurable fun (ω : Env Ht A) j => ω.2 j 0 :=
    Measurable.of_eval fun j => (measurable_pi_apply (0 : ℤ)).comp
      ((comap_measurable Seq.val).comp ((measurable_pi_apply j).comp measurable_snd))
  have hG : ∀ i, Integrable (fun ω => (H ω i : ℝ)) (net.lawG ν) ∧
      ∫ ω, (H ω i : ℝ) ∂net.lawG ν
        = ∑ j, net.green j i * ∫ ω, (hgt (ω.2 j 0) : ℝ) ∂net.lawG ν := by
    intro i
    have h := integral_sol net htr (net.lawG ν) (fun (τ : V → Ht) j => (hgt (τ j) : ℤ))
      (fun τ j => by exact Int.natCast_nonneg _)
      (fun ω j => ω.2 j 0) H hσm hind (((hfresh (net.Gev (Ht := Ht)) (by simp)).2).trans hdir) hHG i
    refine ⟨h.1, h.2.trans ?_⟩
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sum_heights (net.lawG ν) (fun ω j => ω.2 j 0) hσm j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
  have hstatj : ∀ j, ∫ ω, (hgt (ω.2 j 0) : ℝ) ∂net.lawG ν
      = ∫ x, bitReal (x j) ∂net.stat ν := by
    intro j
    have hbm : Measurable fun ω : Env Ht A => (hgt (ω.2 j 0) : ℝ) :=
      (measurable_of_finite fun c : Ht => (hgt c : ℝ)).comp ((measurable_pi_apply j).comp hσm)
    have hem : Measurable fun ω : Env Ht A => net.eta ω 0 := by
      have h : Measurable fun p : (V → ℤ) × Env Ht A => fun l => p.2.2 l (p.1 l) := by
        refine measurable_from_prod_countable_right fun z => Measurable.of_eval fun l => ?_
        exact (measurable_pi_apply (z l)).comp
          ((comap_measurable Seq.val).comp ((measurable_pi_apply l).comp measurable_snd))
      exact h.comp ((hzm 0).prodMk measurable_id)
    have h1 : Measure.map (fun ω => net.eta ω 0) (net.lawF ν) = net.stat ν :=
      TerminalLawSourceFree_holds (net := net) (ν := ν) (ShiftBijection_holds (net := net) (ν := ν) CountCocycle_holds
        (ShiftsPreserve_holds (net := net) (ν := ν)) hmeas) hmeas hstat htr 0
    have hxm : Measurable fun x : V → Ht => bitReal (x j) := measurable_of_finite _
    rw [← hmap, ← h1, integral_map hPhi.1.aemeasurable hbm.aestronglyMeasurable,
      integral_map hem.aemeasurable hxm.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [Net.Phi, Net.eta, shift, shiftBits, bitReal, move_apply]
  have h0 : ∀ i, Integrable (fun ω => (net.ysol ω 0 i : ℝ)) (net.lawF ν) ∧
      ∫ ω, (net.ysol ω 0 i : ℝ) ∂net.lawF ν
        = -∑ j, net.green j i * ∫ x, bitReal (x j) ∂net.stat ν := by
    intro i
    have hcm : Measurable fun x : V → ℤ => (x i : ℝ) := measurable_of_countable _
    have hae : (fun ω => (net.ysol ω 0 i : ℝ)) =ᵐ[net.lawF ν]
        fun ω => -(H (net.Phi 0 ω) i : ℝ) := by
      filter_upwards [hHF] with ω h
      rw [h.1]
      simp
    have hHi : Integrable (fun ω => (H (net.Phi 0 ω) i : ℝ)) (net.lawF ν) := by
      have h := (hG i).1
      rw [← hmap] at h
      exact h.comp_measurable hPhi.1
    refine ⟨hHi.neg.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_neg]
    have h1 : ∫ ω, (H (net.Phi 0 ω) i : ℝ) ∂net.lawF ν = ∫ ω, (H ω i : ℝ) ∂net.lawG ν := by
      rw [← hmap, integral_map (f := fun ω => (H ω i : ℝ)) hPhi.1.aemeasurable
        (hcm.comp hHm).aestronglyMeasurable]
    rw [h1, (hG i).2]
    simp only [hstatj]
  -- adding ordinary particles
  have hstep : ∀ (s v : V → ℤ), 0 ≤ v →
      (Integrable (fun ω => (net.ysol ω (s + v) i : ℝ)) (net.lawF ν)
        ↔ Integrable (fun ω => (net.ysol ω s i : ℝ)) (net.lawF ν)) ∧
      (Integrable (fun ω => (net.ysol ω s i : ℝ)) (net.lawF ν) →
        ∫ ω, (net.ysol ω (s + v) i : ℝ) ∂net.lawF ν
          = ∑ j, net.green j i * (v j : ℝ) + ∫ ω, (net.ysol ω s i : ℝ) ∂net.lawF ν) := by
    intro s v hv
    have hex : ∀ᵐ ω ∂net.law ν, ∀ t : V → ℤ, (∃ z, IsLeast {z | net.Super ω t z} z) ∧
        (∃ q, IsLeast {q | net.Super0 ω.1 t q} q) := by
      filter_upwards [LeastExists_holds net ν hstat htr] with ω h t
      exact ⟨(h t).1, (h t).2.1⟩
    have hexF : ∀ᵐ ω ∂net.lawF ν, ∀ t : V → ℤ, (∃ z, IsLeast {z | net.Super ω t z} z) ∧
        (∃ q, IsLeast {q | net.Super0 ω.1 t q} q) := cond_absolutelyContinuous.ae_le hex
    have hact := OrdinaryAction_holds (net := net) (ν := ν) hstat htr v
    set R : Env Ht A → Env Ht A := fun ω => shift (net.qsol ω.1 v) (net.qsol ω.1 v) ω with hRdef
    have hR : Measurable R := by
      have h1 : Measurable fun p : (V → ℤ) × Env Ht A => shift p.1 p.1 p.2 :=
        measurable_from_prod_countable_right fun q =>
          ((ShiftsPreserve_holds net ν hstat).1 q q).measurable
      exact h1.comp (((hqm v).comp measurable_fst).prodMk measurable_id)
    have hRp : MeasurePreserving R (net.lawF ν) (net.lawF ν) := ⟨hR, hact⟩
    have hRex : ∀ᵐ ω ∂net.lawF ν, ∃ z, IsLeast {z | net.Super (R ω) s z} z := by
      have h : ∀ᵐ ω ∂net.lawF ν, ∀ t : V → ℤ, (∃ z, IsLeast {z | net.Super ω t z} z) ∧
          (∃ q, IsLeast {q | net.Super0 ω.1 t q} q) := hexF
      filter_upwards [hRp.quasiMeasurePreserving.ae h] with ω hω
      exact (hω s).1
    have ha : ∀ᵐ ω ∂net.lawF ν, 0 ≤ net.qsol ω.1 v ∧
        IsLeast {x | net.Super0 ω.1 v x} (net.qsol ω.1 v) := by
      filter_upwards [hexF, ae_cond_mem hFm] with ω h hF
      obtain ⟨q, hq⟩ := (h v).2
      have hq' := Ord.qsol_eq net hq
      rw [hq']
      refine ⟨?_, hq⟩
      have h00 : IsLeast {x | net.Super0 ω.1 0 x} 0 := by
        refine (ZeroBitTest_holds net ω.1 0 0 fun j => ?_).2 hF
        rw [ArwStacks.Mean.arr_zero]
        simp
      refine h00.2 fun j => ?_
      have h1 := hq.1 j
      have h2 := hv j
      simp only [Pi.zero_apply] at h2 ⊢
      omega
    have hsum : ∀ᵐ ω ∂net.lawF ν, (net.ysol ω (s + v) i : ℝ)
        = (net.qsol ω.1 v i : ℝ) + (net.ysol (R ω) s i : ℝ) := by
      filter_upwards [ha, hRex] with ω h ⟨z, hz⟩
      have := (OrdinaryTranslate_holds (net := net) ω v s _ z h.2 hz).2
      rw [this]
      simp [Net.R, hRdef]
    have haG : Integrable (fun ω => (net.qsol ω.1 v i : ℝ)) (net.lawF ν) ∧
        ∫ ω, (net.qsol ω.1 v i : ℝ) ∂net.lawF ν = ∑ j, net.green j i * (v j : ℝ) := by
      have h := integral_sol net htr (net.lawF ν) (fun _ : Unit => v) (fun _ => hv)
        (fun _ => ()) (fun ω => net.qsol ω.1 v) measurable_const (indepFun_const_right _ _)
        (((hfresh (net.Fev (Ht := Ht)) (by simp)).2).trans hdir) ha i
      refine ⟨h.1, h.2.trans ?_⟩
      simp
    have hcomp : Integrable (fun ω => (net.ysol (R ω) s i : ℝ)) (net.lawF ν)
        ↔ Integrable (fun ω => (net.ysol ω s i : ℝ)) (net.lawF ν) := by
      have hys : AEStronglyMeasurable (fun ω => (net.ysol ω s i : ℝ)) (net.lawF ν) := by
        have h : Measurable fun p : (V → ℤ) × Env Ht A => (dep p.2.2 p.1 i : ℝ) := by
          refine measurable_from_prod_countable_right fun z => ?_
          have hb : Measurable fun ω : Env Ht A => ω.2 i (z i) :=
            (measurable_pi_apply (z i)).comp
              ((comap_measurable Seq.val).comp ((measurable_pi_apply i).comp measurable_snd))
          exact (measurable_of_finite fun c : Ht => (((z i - (hgt c : ℤ) : ℤ)) : ℝ)).comp hb
        exact (h.comp ((hzm s).prodMk measurable_id)).aestronglyMeasurable
      exact hRp.integrable_comp hys
    refine ⟨?_, fun h => ?_⟩
    · rw [integrable_congr hsum, ← hcomp]
      exact ⟨fun h => (h.sub haG.1).congr (ae_of_all _ fun ω => by simp),
        fun h => haG.1.add h⟩
    · have h' := hcomp.2 h
      rw [integral_congr_ae hsum, integral_add haG.1 h', haG.2]
      congr 1
      have hys := h.aestronglyMeasurable
      rw [← hRp.map_eq] at hys
      conv_rhs => rw [← hRp.map_eq]
      exact (integral_map hR.aemeasurable hys).symm
  set v1 : V → ℤ := fun j => ((-t j).toNat : ℤ) with hv1
  set v2 : V → ℤ := fun j => ((t j).toNat : ℤ) with hv2
  have hv10 : 0 ≤ v1 := fun j => Int.natCast_nonneg _
  have hv20 : 0 ≤ v2 := fun j => Int.natCast_nonneg _
  have ht : t + v1 = 0 + v2 := by
    funext j
    simp only [hv1, hv2, Pi.add_apply, Pi.zero_apply]
    omega
  have h2i : Integrable (fun ω => (net.ysol ω (0 + v2) i : ℝ)) (net.lawF ν) :=
    (hstep 0 v2 hv20).1.2 (h0 i).1
  have hti : Integrable (fun ω => (net.ysol ω t i : ℝ)) (net.lawF ν) :=
    (hstep t v1 hv10).1.1 (ht ▸ h2i)
  refine ⟨hti, ?_⟩
  have e1 := (hstep t v1 hv10).2 hti
  have e2 := (hstep 0 v2 hv20).2 (h0 i).1
  rw [ht, e2, (h0 i).2] at e1
  have h3 : ∑ j, net.green j i * ((t j : ℝ) - ∫ x, bitReal (x j) ∂net.stat ν)
      = ∑ j, net.green j i * (v2 j : ℝ) - ∑ j, net.green j i * (v1 j : ℝ)
        - ∑ j, net.green j i * ∫ x, bitReal (x j) ∂net.stat ν := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (t j : ℝ) = (v2 j : ℝ) - (v1 j : ℝ) := by
      have h : t j = v2 j - v1 j := by
        simp only [hv1, hv2]
        omega
      exact_mod_cast h
    rw [this]
    ring
  rw [h3]
  linarith

end HeightStacks
