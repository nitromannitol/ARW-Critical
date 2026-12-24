/-
The mean count of a letter at a least ordinary solution.

If the source is independent of the letters of positive index, each letter is independent of the
event that it is used, so it takes its share of the jumps (Wald's identity and a limit).
-/
import ArwStacks.RestCut
import ArwStacks.MeanJumps

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity

namespace ArwStacks

namespace Rest

universe u v

section Run

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

private lemma letter_indep (net : Net V A) (i : V) (a : A i) {k : ℤ} (hk : 1 ≤ k) {s : V → ℤ}
    (hs : 0 ≤ s) (n : ℕ) :
    net.dirLaw.real ({e | k ≤ Mean.iter net e s n i} ∩ {e | e i k = a})
      = net.dirLaw.real {e | k ≤ Mean.iter net e s n i} * (net.p i a).toReal := by
  have hindep : iIndepFun (fun (q : V × ℤ) (d : Dirs A) => d q.1 q.2) net.dirLaw := by
    have h : iIndepFun (fun (q : (_ : V) × ℤ) (d : Dirs A) => d q.1 q.2) net.dirLaw :=
      iIndepFun_uncurry_infinitePi (X := fun _ _ x => x) (fun i _ => (net.p i).toMeasure)
        (fun _ _ => measurable_id)
    exact h.precomp (g := fun q : V × ℤ => (⟨q.1, q.2⟩ : (_ : V) × ℤ))
      (fun a b hab => by
        obtain ⟨h1, h2⟩ := Sigma.mk.inj hab
        exact Prod.ext h1 (eq_of_heq h2))
  have hle : ∀ q : V × ℤ, MeasurableSpace.comap (fun e : Dirs A => e q.1 q.2) inferInstance
      ≤ (inferInstance : MeasurableSpace (Dirs A)) := fun q =>
    (Mean.meas_letter q.1 q.2).comap_le
  rw [iIndepFun_iff_iIndep] at hindep
  have h2 := indep_iSup_of_disjoint hle hindep
    (S := ({(i, k)}ᶜ : Set (V × ℤ))) (T := {(i, k)}) disjoint_compl_left
  have hE : {e : Dirs A | k ≤ Mean.iter net e s n i} = {e | k ≤ Mean.iterC net i k e s n i} := by
    ext e
    exact (Mean.le_iterC_iff net i hk e hs n).symm
  have h3 := (Indep_iff _ _ _).1 h2 {e : Dirs A | k ≤ Mean.iterC net i k e s n i}
    {e : Dirs A | e i k = a}
    ((measurable_pi_apply i).comp (Mean.meas_iterC net i hk hs n) (MeasurableSet.of_discrete
      (s := {t : ℤ | k ≤ t})))
    (by
      refine le_iSup₂_of_le (f := fun q (_ : q ∈ ({(i, k)} : Set (V × ℤ))) =>
        MeasurableSpace.comap (fun e : Dirs A => e q.1 q.2) inferInstance) (i, k) rfl le_rfl _ ?_
      exact ⟨{a}, measurableSet_singleton a, rfl⟩)
  have h4 : net.dirLaw {e : Dirs A | e i k = a} = net.p i a := by
    have hmp : MeasurePreserving (fun e : Dirs A => e i k) net.dirLaw (net.p i).toMeasure :=
      (measurePreserving_eval_infinitePi (fun _ : ℤ => (net.p i).toMeasure) k).comp
        (measurePreserving_eval_infinitePi
          (fun i => Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure) i)
    exact (hmp.measure_preimage (measurableSet_singleton a).nullMeasurableSet).trans
      (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a))
  rw [hE, measureReal_def, measureReal_def, h3, ENNReal.toReal_mul, h4]

private lemma count_agree {α : Type*} {w w' : ℤ → α} (h : ∀ x : ℤ, 1 ≤ x → w x = w' x)
    (S : Set α) {l : ℤ} (hl : 0 ≤ l) : count w S l = count w' S l := by
  unfold count
  rw [Finset.Ioc_eq_empty (a := l) (b := 0) (by omega), Finset.sum_empty, Finset.sum_empty]
  refine congrArg (· - 0) (Finset.sum_congr rfl fun x hx => ?_)
  rw [h x (by have := (Finset.mem_Ioc.1 hx).1; omega)]

private lemma iter_agree (net : Net V A) {e e' : Dirs A}
    (h : ∀ i (x : ℤ), 1 ≤ x → e i x = e' i x) {s : V → ℤ} (hs : 0 ≤ s) (n : ℕ) :
    Mean.iter net e s n = Mean.iter net e' s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext j
    simp only [Mean.iter, Net.arr, ← ih]
    exact congrArg _ (Finset.sum_congr rfl fun l _ =>
      count_agree (h l) _ (Mean.iter_nonneg net e hs n l))

private lemma count_sum {α : Type*} (w : ℤ → α) (S : Set α) {x M : ℤ} (hx : 0 ≤ x) (hxM : x ≤ M) :
    (count w S x : ℝ) = ∑ k ∈ Finset.Ioc 0 M, if k ≤ x ∧ w k ∈ S then 1 else 0 := by
  rw [Mean.sum_Ioc_ite hx hxM]
  unfold count
  rw [Finset.Ioc_eq_empty (a := x) (b := 0) (by omega), Finset.sum_empty, sub_zero]
  push_cast
  rfl

private lemma count_nonneg {α : Type*} (w : ℤ → α) (S : Set α) {x : ℤ} (hx : 0 ≤ x) :
    (0 : ℝ) ≤ count w S x := by
  rw [count_sum w S hx le_rfl]
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num

private lemma mean_count_iter (net : Net V A) (i : V) (a : A i) {s : V → ℤ} (hs : 0 ≤ s)
    (n : ℕ) :
    Measurable (fun e : Dirs A => (count (e i) {a} (Mean.iter net e s n i) : ℝ)) ∧
      ∫ e, (count (e i) {a} (Mean.iter net e s n i) : ℝ) ∂net.dirLaw
        = (net.p i a).toReal * ∫ e, (Mean.iter net e s n i : ℝ) ∂net.dirLaw := by
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  set x : Dirs A → ℤ := fun e => Mean.iter net e s n i with hxdef
  have hxm : Measurable x := (measurable_pi_apply i).comp (Mean.meas_iter net s n)
  have hb : ∀ e, 0 ≤ x e ∧ x e ≤ Mean.bd s n := fun e =>
    ⟨Mean.iter_nonneg net e hs n i, Mean.iter_le_bd net e hs n i⟩
  have hE : ∀ k : ℤ, MeasurableSet {e | k ≤ x e} := fun k =>
    hxm (MeasurableSet.of_discrete (s := {t : ℤ | k ≤ t}))
  have hL : ∀ k : ℤ, MeasurableSet {e : Dirs A | e i k = a} := fun k =>
    Mean.meas_letter i k (measurableSet_singleton a)
  have hint : ∀ t : Set (Dirs A), MeasurableSet t →
      Integrable (t.indicator fun _ => (1 : ℝ)) net.dirLaw := fun t ht =>
    (integrable_const 1).indicator ht
  have hx : (fun e => (x e : ℝ)) = fun e => ∑ k ∈ Finset.Ioc 0 (Mean.bd s n),
      {e | k ≤ x e}.indicator (fun _ => (1 : ℝ)) e := by
    funext e
    have h := Mean.sum_Ioc_ite (hb e).1 (hb e).2 (fun _ => True)
    simp only [and_true, ite_true, Finset.sum_const, Int.card_Ioc, sub_zero, nsmul_eq_mul,
      mul_one] at h
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [h]
    exact_mod_cast (Int.toNat_of_nonneg (hb e).1).symm
  have hc : (fun e : Dirs A => (count (e i) {a} (x e) : ℝ)) = fun e => ∑ k ∈ Finset.Ioc 0 (Mean.bd s n),
      ({e | k ≤ x e} ∩ {e : Dirs A | e i k = a}).indicator (fun _ => (1 : ℝ)) e := by
    funext e
    rw [count_sum (e i) {a} (hb e).1 (hb e).2]
    simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · change Measurable fun e : Dirs A => (count (e i) {a} (x e) : ℝ)
    rw [hc]
    exact Finset.measurable_sum _ fun k _ => measurable_const.indicator ((hE k).inter (hL k))
  change ∫ e, (count (e i) {a} (x e) : ℝ) ∂net.dirLaw
    = (net.p i a).toReal * ∫ e, (x e : ℝ) ∂net.dirLaw
  rw [hc, hx, integral_finsetSum _ fun k _ => hint _ ((hE k).inter (hL k)),
    integral_finsetSum _ fun k _ => hint _ (hE k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integral_indicator_const _ ((hE k).inter (hL k)), integral_indicator_const _ (hE k),
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, mul_comm (net.p i a).toReal]
  exact letter_indep net i a (by have := (Finset.mem_Ioc.1 hk).1; omega) hs n

/-- At a least solution whose source is independent of the positive directions, each letter takes
its share of the jumps. -/
lemma letter_integral_count (net : Net V A) (htr : net.Transient) (μ : Measure (Env A))
    [IsProbabilityMeasure μ] (src : (V → Bool) → V → ℤ) (hsrc : ∀ τ, 0 ≤ src τ)
    (σ : Env A → V → Bool) (q : Env A → V → ℤ) (hσ : Measurable σ)
    (hind : IndepFun (fun (ω : Env A) i (k : ℕ) => ω.1 i (k + 1)) σ μ)
    (hmap : Measure.map (fun (ω : Env A) i (k : ℕ) => ω.1 i (k + 1)) μ
      = Measure.map (fun (e : Dirs A) i (k : ℕ) => e i (k + 1)) net.dirLaw)
    (hq : ∀ᵐ ω ∂μ, 0 ≤ q ω ∧ IsLeast {x | net.Super0 ω.1 (src (σ ω)) x} (q ω))
    (i : V) (a : A i) :
    Integrable (fun ω => (count (ω.1 i) {a} (q ω i) : ℝ)) μ ∧
      ∫ ω, (count (ω.1 i) {a} (q ω i) : ℝ) ∂μ
        = (net.p i a).toReal * ∫ ω, (q ω i : ℝ) ∂μ := by
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  obtain ⟨hqi, hqv⟩ := Mean.integral_sol net htr μ src hsrc σ q hσ hind hmap hq i
  let fill : (∀ i, ℕ → A i) → Dirs A := fun f i x => f i (x - 1).toNat
  let fut : Env A → ∀ i, ℕ → A i := fun ω i k => ω.1 i (k + 1)
  let futd : Dirs A → ∀ i, ℕ → A i := fun e i k => e i (k + 1)
  have hfut : Measurable fut := Measurable.of_eval fun i => Measurable.of_eval fun k =>
    (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
  have hfutd : Measurable futd := Measurable.of_eval fun i => Measurable.of_eval fun k =>
    (measurable_pi_apply _).comp (measurable_pi_apply i)
  have hfill : Measurable fill := Measurable.of_eval fun i => Measurable.of_eval fun x =>
    (measurable_pi_apply _).comp (measurable_pi_apply i)
  have hpos : ∀ (e : Dirs A) i (x : ℤ), 1 ≤ x → fill (futd e) i x = e i x := by
    intro e l x hx
    have h : (((x - 1).toNat : ℕ) : ℤ) + 1 = x := by omega
    simp only [fill, futd, h]
  let c : (V → Bool) → ℕ → Dirs A → ℝ := fun τ n e =>
    (count (e i) {a} (Mean.iter net e (src τ) n i) : ℝ)
  have hfc : ∀ τ n (e : Dirs A), c τ n (fill (futd e)) = c τ n e := by
    intro τ n e
    simp only [c]
    rw [iter_agree net (hpos e) (hsrc τ) n,
      count_agree (hpos e i) {a} (Mean.iter_nonneg net e (hsrc τ) n i)]
  let F : (V → Bool) → ℕ → (∀ i, ℕ → A i) → ℝ := fun τ n f => c τ n (fill f)
  have hF : ∀ τ n, Measurable (F τ n) := fun τ n =>
    (mean_count_iter net i a (hsrc τ) n).1.comp hfill
  have hFb : ∀ τ n f, ‖F τ n f‖ ≤ (Mean.bd (src τ) n : ℝ) := by
    intro τ n f
    have h0 := Mean.iter_nonneg net (fill f) (hsrc τ) n i
    have h1 : count (fill f i) {a} (Mean.iter net (fill f) (src τ) n i) ≤ Mean.bd (src τ) n :=
      (Mean.count_le _ _ h0).trans (Mean.iter_le_bd net _ (hsrc τ) n i)
    simp only [F, c]
    rw [Real.norm_of_nonneg (count_nonneg _ _ h0)]
    exact_mod_cast h1
  have hFi : ∀ τ n, Integrable (fun ω => F τ n (fut ω)) μ := fun τ n =>
    Integrable.of_bound ((hF τ n).comp hfut).aestronglyMeasurable _
      (ae_of_all _ fun ω => hFb τ n _)
  have hSm : ∀ τ, MeasurableSet {ω | σ ω = τ} := fun τ => hσ (measurableSet_singleton τ)
  have hsplit : ∀ n, (fun ω => F (σ ω) n (fut ω))
      = fun ω => ∑ τ, {ω | σ ω = τ}.indicator (fun ω => F τ n (fut ω)) ω := by
    intro n
    funext ω
    rw [Finset.sum_eq_single (σ ω)]
    · rw [Set.indicator_of_mem (show ω ∈ {x | σ x = σ ω} from rfl)]
    · exact fun τ _ h => Set.indicator_of_notMem (fun h' => h h'.symm) _
    · exact fun h => absurd (Finset.mem_univ _) h
  have hn : ∀ n, Integrable (fun ω => F (σ ω) n (fut ω)) μ ∧
      ∫ ω, F (σ ω) n (fut ω) ∂μ = (net.p i a).toReal
        * ∑ τ, μ.real {ω | σ ω = τ} * ∫ e, (Mean.iter net e (src τ) n i : ℝ) ∂net.dirLaw := by
    intro n
    rw [hsplit n]
    refine ⟨integrable_finsetSum _ fun τ _ => (hFi τ n).indicator (hSm τ), ?_⟩
    rw [integral_finsetSum _ fun τ _ => (hFi τ n).indicator (hSm τ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have h1 : {ω | σ ω = τ}.indicator (fun ω => F τ n (fut ω))
        = fun ω => F τ n (fut ω) * ({τ} : Set (V → Bool)).indicator (fun _ => (1 : ℝ)) (σ ω) := by
      funext ω
      by_cases h : σ ω = τ <;> simp [h]
    have h2 : IndepFun (fun ω => F τ n (fut ω))
        (fun ω => ({τ} : Set (V → Bool)).indicator (fun _ => (1 : ℝ)) (σ ω)) μ :=
      hind.comp (hF τ n)
        (measurable_of_finite (({τ} : Set (V → Bool)).indicator fun _ => (1 : ℝ)))
    have h3 : (fun ω => ({τ} : Set (V → Bool)).indicator (fun _ => (1 : ℝ)) (σ ω))
        = {ω | σ ω = τ}.indicator fun _ => (1 : ℝ) := by
      funext ω
      by_cases h : σ ω = τ <;> simp [h]
    have h4 : ∫ ω, F τ n (fut ω) ∂μ = ∫ e, c τ n e ∂net.dirLaw := by
      rw [← integral_map hfut.aemeasurable (hF τ n).aestronglyMeasurable, hmap,
        integral_map hfutd.aemeasurable (hF τ n).aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun e => hfc τ n e)
    rw [h1, h2.integral_fun_mul_eq_mul_integral (hFi τ n).aestronglyMeasurable
      (by rw [h3]; exact ((integrable_const 1).indicator (hSm τ)).aestronglyMeasurable), h3,
      integral_indicator_const _ (hSm τ), smul_eq_mul, mul_one, h4]
    simp only [c, (mean_count_iter net i a (hsrc τ) n).2]
    ring
  have hev : ∀ᵐ ω ∂μ, (∀ᶠ n in atTop, F (σ ω) n (fut ω) = (count (ω.1 i) {a} (q ω i) : ℝ)) ∧
      ∀ n, ‖F (σ ω) n (fut ω)‖ ≤ (q ω i : ℝ) := by
    filter_upwards [hq] with ω h
    have he : ∀ n, F (σ ω) n (fut ω) = c (σ ω) n ω.1 := fun n => hfc (σ ω) n ω.1
    have hE := Mean.eventually_iter_eq net ω.1 (hsrc (σ ω)) h.1 h.2
    refine ⟨hE.mono fun n hn => by simp only [he, c, hn], fun n => ?_⟩
    obtain ⟨m, hm, hnm⟩ := (hE.and (eventually_ge_atTop n)).exists
    have h0 := Mean.iter_nonneg net ω.1 (hsrc (σ ω)) n i
    have h1 : count (ω.1 i) {a} (Mean.iter net ω.1 (src (σ ω)) n i) ≤ q ω i :=
      (Mean.count_le _ _ h0).trans
        ((Mean.iter_mono net ω.1 (hsrc (σ ω)) hnm i).trans_eq (congrFun hm i))
    simp only [he, c]
    rw [Real.norm_of_nonneg (count_nonneg _ _ h0)]
    exact_mod_cast h1
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => F (σ ω) n (fut ω)) atTop
      (𝓝 (count (ω.1 i) {a} (q ω i) : ℝ)) := by
    filter_upwards [hev] with ω h
    exact tendsto_const_nhds.congr' (h.1.mono fun n hn => hn.symm)
  have hmeas : AEStronglyMeasurable (fun ω => (count (ω.1 i) {a} (q ω i) : ℝ)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hn n).1.aestronglyMeasurable) hlim
  have hb : ∀ n, ∀ᵐ ω ∂μ, ‖F (σ ω) n (fut ω)‖ ≤ (q ω i : ℝ) := fun n =>
    hev.mono fun ω h => h.2 n
  refine ⟨hqi.mono' hmeas ?_, ?_⟩
  · filter_upwards [hev] with ω h
    obtain ⟨n, hn⟩ := h.1.exists
    rw [← hn]
    exact h.2 n
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence _
    (fun n => (hn n).1.aestronglyMeasurable) hqi hb hlim) ?_
  simp only [fun n => (hn n).2]
  rw [hqv]
  exact (tendsto_finsetSum _ fun τ _ =>
    (Mean.tendsto_int_iter net htr (hsrc τ) i).const_mul _).const_mul _

end Run

end Rest

end ArwStacks
