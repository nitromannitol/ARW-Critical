/-
The Markov property of the driven exploration: after any number `N` of moves, the draws from the
index "number of topplings so far" on are fresh.
-/
import HighDimSeeded.Lower.Cuts.Local
import HighDimSeeded.Proofs.PointBound

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-! ## Independent sequences: the values after a stopping index are fresh -/

section Splice

variable {β : Type*} [MeasurableSpace β]

/-- The first `c` values of `g`, then `g'`. -/
private def spl (c : ℕ) (g g' : ℕ → β) : ℕ → β := fun i => if i < c then g i else g' (i - c)

private lemma meas_shift (c : (ℕ → β) → ℕ) (hc : Measurable c) :
    Measurable fun g : ℕ → β => fun i => g (c g + i) := by
  refine Measurable.of_eval fun i => ?_
  have h : Measurable fun q : (ℕ → β) × ℕ => q.1 (q.2 + i) :=
    measurable_from_prod_countable_left fun m => measurable_pi_apply (m + i)
  exact h.comp (measurable_id.prodMk hc)

private lemma meas_spl (c : (ℕ → β) → ℕ) (hc : Measurable c) :
    Measurable fun q : (ℕ → β) × (ℕ → β) => spl (c q.1) q.1 q.2 := by
  refine Measurable.of_eval fun i => ?_
  refine Measurable.ite (measurableSet_lt measurable_const (hc.comp measurable_fst))
    ((measurable_pi_apply i).comp measurable_fst) ?_
  have h : Measurable fun q : (ℕ → β) × ℕ => q.1 (i - q.2) :=
    measurable_from_prod_countable_left fun m => measurable_pi_apply (i - m)
  exact h.comp (measurable_snd.prodMk (hc.comp measurable_fst))

private lemma map_spl (ν : Measure β) [IsProbabilityMeasure ν] (c : (ℕ → β) → ℕ)
    (hc : Measurable c) (hstop : ∀ g g₁, (∀ i < c g, g₁ i = g i) → c g₁ = c g) :
    ((Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ => ν)).map
      (fun q => spl (c q.1) q.1 q.2) = Measure.infinitePi fun _ : ℕ => ν := by
  have : Nonempty β := nonempty_of_isProbabilityMeasure ν
  set μ := Measure.infinitePi fun _ : ℕ => ν with hμ
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (meas_spl c hc) (.pi s.countable_toSet fun i _ => ht i)]
  set A : ℕ → Set (ℕ → β) := fun m => c ⁻¹' {m} ∩ Set.pi ↑(s.filter (· < m)) t with hA
  set B : ℕ → Set (ℕ → β) := fun m =>
    Set.pi ↑((s.filter (m ≤ ·)).image (· - m)) (fun j => t (j + m)) with hB
  set C : ℕ → Set (ℕ → β) := fun m => Set.pi ↑(s.filter (m ≤ ·)) t with hC
  have hAm m : MeasurableSet (A m) :=
    (hc (measurableSet_singleton m)).inter (.pi (Finset.countable_toSet _) fun i _ => ht i)
  have hBm m : MeasurableSet (B m) := .pi (Finset.countable_toSet _) fun j _ => ht _
  have hCm m : MeasurableSet (C m) := .pi (Finset.countable_toSet _) fun j _ => ht _
  have h1 : (fun q : (ℕ → β) × (ℕ → β) => spl (c q.1) q.1 q.2) ⁻¹' Set.pi ↑s t
      = ⋃ m, A m ×ˢ B m := by
    ext q
    simp only [hA, hB, Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_inter_iff,
      Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_filter, Finset.mem_image]
    constructor
    · intro h
      refine ⟨c q.1, ⟨rfl, fun i hi => ?_⟩, fun j hj => ?_⟩
      · have := h i hi.1
        rwa [spl, ite_eq_left hi.2] at this
      · obtain ⟨i, ⟨hi, hle⟩, rfl⟩ := hj
        have := h i hi
        rw [spl, ite_eq_right (not_lt.2 hle)] at this
        rwa [Nat.sub_add_cancel hle]
    · rintro ⟨m, ⟨rfl, h2⟩, h3⟩ i hi
      unfold spl
      split_ifs with hlt
      · exact h2 i ⟨hi, hlt⟩
      · have hle := not_lt.1 hlt
        have := h3 (i - c q.1) ⟨i, ⟨hi, hle⟩, rfl⟩
        rwa [Nat.sub_add_cancel hle] at this
  have h2 : Set.pi ↑s t = ⋃ m, A m ∩ C m := by
    ext g
    simp only [hA, hC, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_pi, Finset.mem_coe, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨c g, ⟨rfl, fun i hi => h i hi.1⟩, fun i hi => h i hi.1⟩
    · rintro ⟨m, ⟨_, h3⟩, h4⟩ i hi
      rcases lt_or_ge i m with h | h
      · exact h3 i ⟨hi, h⟩
      · exact h4 i ⟨hi, h⟩
  have hBC m : μ (B m) = μ (C m) := by
    rw [hμ, hB, hC]
    dsimp only
    rw [Measure.infinitePi_pi _ fun j _ => ht _, Measure.infinitePi_pi _ fun j _ => ht _,
      Finset.prod_image]
    · exact Finset.prod_congr rfl fun i hi => by
        rw [Nat.sub_add_cancel (Finset.mem_filter.1 hi).2]
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      dsimp only at hab
      omega
  have hind m : μ (A m ∩ C m) = μ (A m) * μ (C m) := by
    set T := s.filter (m ≤ ·) with hT
    have hdis : Disjoint (Finset.range m) T := by
      rw [Finset.disjoint_left]
      intro i hi hiT
      rw [Finset.mem_range] at hi
      rw [hT, Finset.mem_filter] at hiT
      omega
    have hI := (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => ν)
      (X := fun _ x => x) (fun _ => measurable_id)).indepFun_finset (Finset.range m) T hdis
      (fun i => measurable_pi_apply i)
    let ext : (Finset.range m → β) → ℕ → β := fun x i =>
      if h : i ∈ Finset.range m then x ⟨i, h⟩ else Classical.arbitrary β
    have hext : Measurable ext := by
      refine Measurable.of_eval fun i => ?_
      by_cases h : i ∈ Finset.range m
      · simp only [ext, dite_eq_left h]
        exact measurable_pi_apply _
      · simp only [ext, dite_eq_right h]
        exact measurable_const
    set A' : Set (Finset.range m → β) :=
      (fun x => c (ext x)) ⁻¹' {m} ∩ {x | ∀ i : Finset.range m, i.1 ∈ s → x i ∈ t i.1} with hA'
    have hA'm : MeasurableSet A' := by
      refine ((hc.comp hext) (measurableSet_singleton m)).inter ?_
      simp only [Set.ofPred_forall]
      exact .iInter fun i => .iInter fun _ => (measurable_pi_apply i) (ht _)
    have e1 : A m = (fun g (i : Finset.range m) => g i.1) ⁻¹' A' := by
      ext g
      have hag : ∀ i < m, ext (fun j => g j.1) i = g i := fun i hi => by
        simp only [ext, dite_eq_left (Finset.mem_range.2 hi)]
      have hcm : c (ext fun j => g j.1) = m ↔ c g = m := by
        constructor
        · intro h
          rw [hstop (ext fun j => g j.1) g fun i hi => (hag i (h ▸ hi)).symm]
          exact h
        · intro h
          rw [hstop g _ fun i hi => hag i (h ▸ hi)]
          exact h
      simp only [hA, hA', Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_pi,
        Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq, hcm]
      refine and_congr_right fun _ => ⟨fun h i hi => h i.1 ⟨hi, Finset.mem_range.1 i.2⟩,
        fun h i hi => h ⟨i, Finset.mem_range.2 hi.2⟩ hi.1⟩
    have e2 : C m = (fun g (i : T) => g i.1) ⁻¹' Set.univ.pi (fun i : T => t i.1) := by
      ext g
      simp only [hC, ← hT, Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
      exact ⟨fun h i _ => h i.1 i.2, fun h i hi => h ⟨i, hi⟩ (Set.mem_univ _)⟩
    rw [e1, e2]
    exact hI.measure_inter_preimage_eq_mul _ _ hA'm (.univ_pi fun i => ht _)
  have hd1 : Pairwise (Function.onFun Disjoint fun m => A m ×ˢ B m) := by
    intro a b hab
    refine Set.disjoint_left.2 fun q ha hb => hab ?_
    exact ha.1.1.symm.trans hb.1.1
  have hd2 : Pairwise (Function.onFun Disjoint fun m => A m ∩ C m) := by
    intro a b hab
    refine Set.disjoint_left.2 fun q ha hb => hab ?_
    exact ha.1.1.symm.trans hb.1.1
  rw [h1, measure_iUnion hd1 fun m => (hAm m).prod (hBm m),
    ← Measure.infinitePi_pi (fun _ : ℕ => ν) (fun i _ => ht i), ← hμ, h2,
    measure_iUnion hd2 fun m => (hAm m).inter (hCm m)]
  exact tsum_congr fun m => by rw [Measure.prod_prod, hBC, hind]

private lemma lintegral_fresh (ν : Measure β) [IsProbabilityMeasure ν] (c : (ℕ → β) → ℕ)
    (hc : Measurable c) (hstop : ∀ g g₁, (∀ i < c g, g₁ i = g i) → c g₁ = c g)
    (Φ : (ℕ → β) → (ℕ → β) → ℝ≥0∞) (hΦ : Measurable (Function.uncurry Φ))
    (hpast : ∀ g g₁ g', (∀ i < c g, g₁ i = g i) → Φ g₁ g' = Φ g g') :
    ∫⁻ g, Φ g (fun i => g (c g + i)) ∂(Measure.infinitePi fun _ : ℕ => ν)
      = ∫⁻ g, ∫⁻ g', Φ g g' ∂(Measure.infinitePi fun _ : ℕ => ν)
          ∂(Measure.infinitePi fun _ : ℕ => ν) := by
  have hF : Measurable fun g => Φ g (fun i => g (c g + i)) :=
    hΦ.comp (measurable_id.prodMk (meas_shift c hc))
  conv_lhs => rw [← map_spl ν c hc hstop]
  rw [lintegral_map hF (meas_spl c hc), lintegral_prod]
  swap
  · exact (hF.comp (meas_spl c hc)).aemeasurable
  refine lintegral_congr fun g => lintegral_congr fun g' => ?_
  have h1 : ∀ i < c g, spl (c g) g g' i = g i := fun i hi => ite_eq_left hi
  have h2 : c (spl (c g) g g') = c g := hstop g _ h1
  have h3 : (fun i => spl (c g) g g' (c (spl (c g) g g') + i)) = g' := by
    funext i
    rw [h2]
    simp [spl]
  show Φ (spl (c g) g g') (fun i => spl (c g) g g' (c (spl (c g) g g') + i)) = Φ g g'
  rw [h3]
  exact hpast g _ g' h1

end Splice

/-! ## The driven exploration -/

/-- The law of one draw. -/
noncomputable def drwOne (d : ℕ) (lam r p : ℝ) : Measure (Drw d) :=
  (coin r).prod
    ((coin (sOf lam)).prod (Measure.pi fun _ : Fin 2 =>
      (((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e).prod (coin01 p)))

lemma isProb_drwOne {lam r : ℝ} (p : ℝ) (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (drwOne d lam r p) := by
  have hc : ∀ q : ℝ, q ∈ Set.Icc (0 : ℝ) 1 → IsProbabilityMeasure (coin q) := by
    intro q hq
    have : coin01 q = coin q := by rw [coin01, min_eq_left hq.2, max_eq_right hq.1]
    rw [← this]
    infer_instance
  have h1 := hc r hr
  have h2 := hc (sOf lam) ⟨div_nonneg hlam.le (by linarith),
    (div_le_one (by linarith)).2 (by linarith)⟩
  have h3 : IsProbabilityMeasure
      (((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e) :=
    ArwHighDim.Seeded.PointBound.unif_prob hd
  unfold drwOne
  infer_instance

lemma drwLaw_eq (lam r p : ℝ) :
    drwLaw d lam r p = Measure.infinitePi fun _ : ℕ => drwOne d lam r p := rfl

/-- The state after `N` moves. -/
noncomputable def stateN (α : Torus d n →₀ ℕ) (H N : ℕ) (g : ℕ → Drw d) :
    Exp d n × List (Rec d n) :=
  (dstep g H)^[N] (dstart α)

/-- The number of draws used so far. -/
def usedN (P : Exp d n × List (Rec d n)) : ℕ := ∑ x, P.1.cnt x

lemma stateN_succ (α : Torus d n →₀ ℕ) (H N : ℕ) (g : ℕ → Drw d) :
    stateN α H (N + 1) g = dstep g H (stateN α H N g) :=
  Function.iterate_succ_apply' _ _ _

/-- A move reads at most the draw at the number used. -/
lemma dstep_congr (g g' : ℕ → Drw d) (H : ℕ) (P : Exp d n × List (Rec d n))
    (h : g' (usedN P) = g (usedN P)) : dstep g' H P = dstep g H P := by
  have : ∀ y, dout g' P.1 y = dout g P.1 y := fun y => by
    unfold dout
    rw [show g' (∑ x, P.1.cnt x) = g (∑ x, P.1.cnt x) from h]
  unfold dstep
  simp only [this]

/-- A move uses one draw, or does not depend on the draws. -/
lemma dstep_used (g : ℕ → Drw d) (H : ℕ) (P : Exp d n × List (Rec d n)) :
    usedN (dstep g H P) = usedN P + 1 ∨
      (usedN (dstep g H P) = usedN P ∧ ∀ g', dstep g' H P = dstep g H P) := by
  classical
  have hsum (y : Torus d n) :
      ∑ x, Function.update P.1.cnt y (P.1.cnt y + 1) x = (∑ x, P.1.cnt x) + 1 := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ y),
      ← Finset.add_sum_erase _ P.1.cnt (Finset.mem_univ y), Finset.sdiff_singleton_eq_erase]
    omega
  rcases hq : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
  · refine Or.inr ⟨?_, fun g' => ?_⟩
    · simp only [dstep, hq]
      split_ifs <;> rfl
    · simp only [dstep, hq]
  · by_cases hf : P.1.forest = true
    · by_cases ha : P.1.accepts H y w
      · left
        simp only [dstep, hq, ite_eq_left hf, ite_eq_left ha, usedN]
        exact hsum y
      · refine Or.inr ⟨?_, fun g' => ?_⟩
        · simp only [dstep, hq, ite_eq_left hf, ite_eq_right ha, usedN]
        · simp only [dstep, hq, ite_eq_left hf, ite_eq_right ha]
    · left
      simp only [dstep, hq, ite_eq_right hf, usedN]
      exact hsum y

lemma usedN_le (α : Torus d n →₀ ℕ) (H N : ℕ) (g : ℕ → Drw d) : usedN (stateN α H N g) ≤ N := by
  induction N with
  | zero => simp [stateN, dstart, Exp.start, usedN]
  | succ N ih =>
    rw [stateN_succ]
    rcases dstep_used g H (stateN α H N g) with h | ⟨h, _⟩ <;> omega

lemma usedN_mono (α : Torus d n →₀ ℕ) (H : ℕ) (g : ℕ → Drw d) :
    Monotone fun N => usedN (stateN α H N g) := by
  refine monotone_nat_of_le_succ fun N => ?_
  rw [stateN_succ]
  rcases dstep_used g H (stateN α H N g) with h | ⟨h, _⟩ <;> omega

/-- The run up to `N` moves reads only the draws below the number used. -/
theorem dstep_adapted (α : Torus d n →₀ ℕ) (H N : ℕ) (g g₁ : ℕ → Drw d)
    (h : ∀ i < usedN (stateN α H N g), g₁ i = g i) : ∀ m ≤ N, stateN α H m g₁ = stateN α H m g := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [stateN_succ, stateN_succ, ih (by omega)]
    rcases dstep_used g H (stateN α H m g) with h1 | ⟨_, h2⟩
    · refine dstep_congr _ _ _ _ (h _ ?_)
      have := usedN_mono α H g hm
      simp only [stateN_succ α H m] at this
      omega
    · exact h2 g₁

/-- Every function of the state after `N` moves is measurable in the draws. -/
lemma measurable_stateN {γ : Type*} [MeasurableSpace γ] (α : Torus d n →₀ ℕ) (H N : ℕ)
    (f : Exp d n × List (Rec d n) → γ) : Measurable fun g => f (stateN α H N g) := by
  rcases isEmpty_or_nonempty (Drw d) with h | ⟨⟨D₀⟩⟩
  · have : IsEmpty (ℕ → Drw d) := ⟨fun g => h.elim (g 0)⟩
    exact measurable_of_empty _
  let ext : (Fin N → Drw d) → ℕ → Drw d := fun x i => if h : i < N then x ⟨i, h⟩ else D₀
  have hr : Measurable fun (g : ℕ → Drw d) (i : Fin N) => g i :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have e : (fun g => f (stateN α H N g))
      = (fun x => f (stateN α H N (ext x))) ∘ fun g (i : Fin N) => g i := by
    funext g
    refine congrArg f (dstep_adapted α H N g (ext fun i => g i) (fun i hi => ?_) N le_rfl).symm
    have : i < N := lt_of_lt_of_le hi (usedN_le α H N g)
    simp only [ext, dite_eq_left this]
  rw [e]
  exact (Measurable.of_discrete).comp hr

/-- The draws from the number used on have the law of the draws and are independent of the run. -/
theorem dstep_fresh (lam r p : ℝ) (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (α : Torus d n →₀ ℕ) (H N : ℕ) (Φ : (ℕ → Drw d) → (ℕ → Drw d) → ℝ≥0∞)
    (hΦ : Measurable (Function.uncurry Φ))
    (hpast : ∀ g g₁ g', (∀ i < usedN (stateN α H N g), g₁ i = g i) → Φ g₁ g' = Φ g g') :
    ∫⁻ g, Φ g (fun i => g (usedN (stateN α H N g) + i)) ∂drwLaw d lam r p
      = ∫⁻ g, ∫⁻ g', Φ g g' ∂drwLaw d lam r p ∂drwLaw d lam r p := by
  have := isProb_drwOne p hd hlam hr
  rw [drwLaw_eq]
  refine lintegral_fresh (drwOne d lam r p) (fun g => usedN (stateN α H N g))
    (measurable_stateN α H N usedN) (fun g g₁ h => ?_) Φ hΦ hpast
  rw [dstep_adapted α H N g g₁ h N le_rfl]

/-- One more move takes one fresh draw. -/
theorem lintegral_dstep (lam r p : ℝ) (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (α : Torus d n →₀ ℕ) (H N : ℕ) (F : Exp d n × List (Rec d n) → ℝ≥0∞) :
    ∫⁻ g, F (stateN α H (N + 1) g) ∂drwLaw d lam r p
      = ∫⁻ g, ∫⁻ D, F (dstep (fun _ => D) H (stateN α H N g)) ∂drwOne d lam r p
          ∂drwLaw d lam r p := by
  have := isProb_drwOne p hd hlam hr
  have key : ∀ g : ℕ → Drw d, stateN α H (N + 1) g
      = dstep (fun _ => g (usedN (stateN α H N g) + 0)) H (stateN α H N g) := by
    intro g
    rw [stateN_succ, Nat.add_zero]
    exact dstep_congr (fun _ => g (usedN (stateN α H N g))) g H (stateN α H N g) rfl
  obtain ⟨G, hGdef⟩ : ∃ G : (ℕ → Drw d) → Drw d → ℝ≥0∞,
      G = fun g D => F (dstep (fun _ => D) H (stateN α H N g)) := ⟨_, rfl⟩
  have hG : Measurable (Function.uncurry G) := by
    rw [hGdef]
    exact measurable_from_prod_countable_left fun D =>
      measurable_stateN α H N fun P => F (dstep (fun _ => D) H P)
  have h := dstep_fresh lam r p hd hlam hr α H N (fun g g' => G g (g' 0))
    (hG.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)))
    (fun g g₁ g' h => by
      simp only [hGdef]
      rw [dstep_adapted α H N g g₁ h N le_rfl])
  have e1 : ∀ g : ℕ → Drw d, F (stateN α H (N + 1) g)
      = G g (g (usedN (stateN α H N g) + 0)) := fun g => by
    rw [hGdef]
    exact congrArg F (key g)
  have e2 : ∀ g : ℕ → Drw d, ∫⁻ g', G g (g' 0) ∂drwLaw d lam r p
      = ∫⁻ D, G g D ∂drwOne d lam r p := fun g => by
    conv_rhs => rw [← Measure.infinitePi_map_eval (fun _ : ℕ => drwOne d lam r p) 0]
    rw [lintegral_map .of_discrete (measurable_pi_apply 0)]
    rfl
  rw [lintegral_congr e1, h, lintegral_congr e2, hGdef]

end ArwHighDim.Seeded.Lower.LowerCut
