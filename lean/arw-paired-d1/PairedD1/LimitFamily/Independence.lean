/-
Line 931: the limiting maps on disjoint intervals are independent. At each level the
quantities of one interval use only the rows of its own sites, and independence passes to the
almost sure limit.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.LimitFamily.Basics
import PairedD1.LimitFamily.DiscreteMeasurable

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The rows of disjoint sets of sites are independent under a product law. -/
private lemma L7a_rows {β : Type} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν]
    {k : ℕ} (B : Fin k → Set ℤ) (hB : ∀ i i' : Fin k, ∀ s : ℤ, s ∈ B i → s ∈ B i' → i = i') :
    iIndepFun (fun (i : Fin k) (a : ℤ → β) (s : B i) => a s)
      (Measure.infinitePi fun _ : ℤ => ν) := by
  have hf : Function.Injective fun p : (i : Fin k) × B i => (p.2 : ℤ) := by
    rintro ⟨i, s, hs⟩ ⟨i', s', hs'⟩ h
    change s = s' at h
    subst h
    obtain rfl := hB i i' s hs hs'
    rfl
  have h1 : ∀ i : Fin k, (Measure.infinitePi fun _ : ℤ => ν).map (fun a (s : B i) => a s)
      = Measure.infinitePi fun _ : B i => ν := fun i =>
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => ν) Subtype.val_injective
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
  simp only [h1]
  rw [← Measure.infinitePi_map_piCurry (fun (i : Fin k) (_ : B i) => ν),
    ← Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => ν) hf,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- A product of products is the product of the two products, for factors that depend on the
index. -/
private lemma L7a_split {γ : Type*} [Fintype γ] {α β : γ → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSpace (β i)] (μ : ∀ i, Measure (α i)) (ν : ∀ i, Measure (β i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    (Measure.pi fun i => (μ i).prod (ν i)).map
        (fun f => ((fun i => (f i).1), fun i => (f i).2))
      = (Measure.pi μ).prod (Measure.pi ν) := by
  have hf : Measurable fun f : ∀ i, α i × β i => ((fun i => (f i).1), fun i => (f i).2) :=
    (Measurable.of_eval fun i => (measurable_pi_apply i).fst).prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply i).snd)
  refine (Measure.prod_eq_generateFrom generateFrom_pi generateFrom_pi isPiSystem_pi isPiSystem_pi
    (Measure.FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn)
    (Measure.FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn) ?_).symm
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  rw [Measure.map_apply hf ((MeasurableSet.univ_pi fun i => hs i (Set.mem_univ i)).prod
    (MeasurableSet.univ_pi fun i => ht i (Set.mem_univ i)))]
  rw [show (fun f : ∀ i, α i × β i => ((fun i => (f i).1), fun i => (f i).2)) ⁻¹'
        (Set.univ.pi s ×ˢ Set.univ.pi t) = Set.univ.pi fun i => s i ×ˢ t i from
      Set.ext fun _ =>
        ⟨fun h i _ => ⟨h.1 i (Set.mem_univ i), h.2 i (Set.mem_univ i)⟩,
          fun h => ⟨fun i _ => (h i (Set.mem_univ i)).1, fun i _ => (h i (Set.mem_univ i)).2⟩⟩]
  simp only [Measure.pi_pi, Measure.prod_prod, Finset.prod_mul_distrib]

/-- The same for both families of stacks. -/
private lemma L7a_env (lam : Model) {k : ℕ} (B : Fin k → Set ℤ)
    (hB : ∀ i i' : Fin k, ∀ s : ℤ, s ∈ B i → s ∈ B i' → i = i') :
    iIndepFun (fun (i : Fin k) (ω : LineEnv) =>
      ((fun s : B i => ω.1 s), (fun s : B i => ω.2 s))) (lawLeft lam) := by
  set μ₁ : Measure (ℤ → ℤ → Bool) :=
    Measure.infinitePi fun _ : ℤ => Measure.infinitePi fun k : ℤ => (arrowPMF k).toMeasure with h₁
  set μ₂ : Measure (ℤ → ℤ → Bool) :=
    Measure.infinitePi fun _ : ℤ => lam.bits with h₂
  have := lam.prob
  have hlaw : lawLeft lam = μ₁.prod μ₂ := rfl
  have i1 : iIndepFun (fun (i : Fin k) (a : ℤ → ℤ → Bool) (s : B i) => a s) μ₁ :=
    L7a_rows _ B hB
  have i2 : iIndepFun (fun (i : Fin k) (a : ℤ → ℤ → Bool) (s : B i) => a s) μ₂ :=
    L7a_rows _ B hB
  have : IsProbabilityMeasure μ₁ := by rw [h₁]; infer_instance
  have : IsProbabilityMeasure μ₂ := by rw [h₂]; infer_instance
  have hr : ∀ i : Fin k, Measurable fun (a : ℤ → ℤ → Bool) (s : B i) => a s := fun i =>
    Measurable.of_eval fun s => measurable_pi_apply _
  have hR : Measurable fun (a : ℤ → ℤ → Bool) (i : Fin k) (s : B i) => a s :=
    Measurable.of_eval hr
  have hp : ∀ i : Fin k, IsProbabilityMeasure (μ₁.map fun a (s : B i) => a s) := fun i =>
    inferInstance
  have hq : ∀ i : Fin k, IsProbabilityMeasure (μ₂.map fun a (s : B i) => a s) := fun i =>
    inferInstance
  have hm : ∀ i : Fin k, Measurable fun ω : LineEnv =>
      ((fun s : B i => ω.1 s), (fun s : B i => ω.2 s)) := fun i =>
    ((hr i).comp measurable_fst).prodMk ((hr i).comp measurable_snd)
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).aemeasurable, hlaw]
  have h1 : ∀ i : Fin k, (μ₁.prod μ₂).map (fun ω : LineEnv =>
        ((fun s : B i => ω.1 s), (fun s : B i => ω.2 s)))
      = (μ₁.map fun a (s : B i) => a s).prod (μ₂.map fun a (s : B i) => a s) := fun i =>
    (Measure.map_prod_map μ₁ μ₂ (hr i) (hr i)).symm
  simp only [h1]
  have e := L7a_split (fun i : Fin k => μ₁.map fun a (s : B i) => a s)
    (fun i : Fin k => μ₂.map fun a (s : B i) => a s)
  have hf : Measurable fun f : ∀ i : Fin k, (B i → ℤ → Bool) × (B i → ℤ → Bool) =>
      ((fun i => (f i).1), fun i => (f i).2) :=
    (Measurable.of_eval fun i => (measurable_pi_apply i).fst).prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply i).snd)
  have hg : Measurable fun p : (∀ i : Fin k, B i → ℤ → Bool) × (∀ i : Fin k, B i → ℤ → Bool) =>
      fun i => (p.1 i, p.2 i) :=
    Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  have e' : (Measure.pi fun i : Fin k =>
        (μ₁.map fun a (s : B i) => a s).prod (μ₂.map fun a (s : B i) => a s))
      = ((Measure.pi fun i : Fin k => μ₁.map fun a (s : B i) => a s).prod
          (Measure.pi fun i : Fin k => μ₂.map fun a (s : B i) => a s)).map
        fun p i => (p.1 i, p.2 i) := by
    rw [← e, Measure.map_map hg hf]
    exact Measure.map_id.symm
  rw [e', ← (iIndepFun_iff_map_fun_eq_pi_map fun i => (hr i).aemeasurable).1 i1,
    ← (iIndepFun_iff_map_fun_eq_pi_map fun i => (hr i).aemeasurable).1 i2,
    Measure.map_prod_map μ₁ μ₂ hR hR,
    Measure.map_map hg (hR.prodMap hR)]
  rfl

/-- The responses of an interval use only the rows of its sites. -/
private lemma L7a_resp (lam : Model) (θ : ℝ) (ω ω' : LineEnv) (u : ℤ) (m : ℕ)
    (h : ∀ t : ℤ, u < t → t ≤ u + m → ω.1 t = ω'.1 t ∧ ω.2 t = ω'.2 t) (a c : ℤ) :
    resp lam θ ω u m a c = resp lam θ ω' u m a c := by
  unfold resp
  split_ifs with hm
  swap
  · rfl
  have hr : restr u m ω = restr u m ω' := by
    unfold restr
    refine Prod.ext ?_ ?_
    · funext i k
      have hi := i.2
      exact congrFun (h (u + 1 + i.1) (by omega) (by omega)).1 k
    · funext i k
      have hi := i.2
      exact congrFun (h (u + 1 + i.1) (by omega) (by omega)).2 k
  have hs : sol lam θ ω u m a c = sol lam θ ω' u m a c := by
    unfold sol
    rw [hr]
  rw [hs, (h (u + 1) (by omega) (by omega)).1, (h (u + m) (by omega) (by omega)).1]

/-- Independence passes to almost sure limits. -/
private lemma L7a_lim {ι : Type} [Fintype ι] [DecidableEq ι] {E : ι → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasurableSpace (E i)]
    [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)] [∀ i, CompleteSpace (E i)]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → (i : ι) → Ω → E i) (Y : (i : ι) → Ω → E i) (hX : ∀ n i, Measurable (X n i))
    (hY : ∀ i, Measurable (Y i))
    (hlim : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n => X n i ω) atTop (𝓝 (Y i ω)))
    (h : ∀ n, iIndepFun (X n) P) : iIndepFun Y P := by
  have cf : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
      [BorelSpace F] [SecondCountableTopology F] (V : ℕ → Ω → F) (W : Ω → F),
      (∀ n, Measurable (V n)) → Measurable W →
      (∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 (W ω))) → ∀ L : StrongDual ℝ F,
      Tendsto (fun n => charFunDual (P.map (V n)) L) atTop (𝓝 (charFunDual (P.map W) L)) := by
    intro F _ _ _ _ _ V W hV hW hVW L
    have hc : Continuous fun v : F => Complex.exp (L v * Complex.I) := by fun_prop
    have e : ∀ U : Ω → F, Measurable U →
        charFunDual (P.map U) L = ∫ ω, Complex.exp (L (U ω) * Complex.I) ∂P := by
      intro U hU
      rw [charFunDual_apply, integral_map hU.aemeasurable hc.aestronglyMeasurable]
    rw [e W hW]
    simp only [fun n => e (V n) (hV n)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hc.measurable.comp (hV n)).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun ω => (Complex.norm_exp_ofReal_mul_I _).le) ?_
    filter_upwards [hVW] with ω hω
    exact (hc.tendsto _).comp hω
  rw [iIndepFun_iff_charFunDual_pi fun i => (hY i).aemeasurable]
  intro L
  have h1 := cf ((i : ι) → E i) (fun n ω i => X n i ω) (fun ω i => Y i ω)
    (fun n => Measurable.of_eval (hX n)) (Measurable.of_eval hY)
    (by
      filter_upwards [hlim] with ω hω
      exact tendsto_pi_nhds.2 hω) L
  have h2 := tendsto_finsetProd Finset.univ fun i (_ : i ∈ Finset.univ) =>
    cf (E i) (fun n => X n i) (Y i) (fun n => hX n i) (hY i)
      (by
        filter_upwards [hlim] with ω hω
        exact hω i) (L.comp (ContinuousLinearMap.single ℝ E i))
  exact tendsto_nhds_unique h1 (h2.congr fun n =>
    ((iIndepFun_iff_charFunDual_pi fun i => (hX n i).aemeasurable).1 (h n) L).symm)

theorem L7a_holds (𝓜 : Set Model) : L7a 𝓜 := by
  intro sh lam b B κ q S hS φ hφ r k p hp
  have hlam := hS.lam_mem
  let K : Fin k → Type := fun i =>
    {s : ℚ × ℚ // p i.castSucc ≤ s.1 ∧ s.1 < s.2 ∧ s.2 ≤ p i.succ}
  let code : (i : Fin k) → K i × ℚ × ℚ × Bool → Coord := fun _ z =>
    vc z.1.1.1 z.1.1.2 z.2.1 z.2.2.1 z.2.2.2
  -- at each level the blocks of the copies are independent
  have hlevel : ∀ j, iIndepFun (fun (i : Fin k) (ω : r.Ω) (z : K i × ℚ × ℚ × Bool) =>
      r.Yd j ω (code i z)) r.P := by
    intro j
    let B' : Fin k → Set ℤ := fun i =>
      Set.Ioc ⌊(S.n (φ j) : ℚ) * p i.castSucc⌋ ⌊(S.n (φ j) : ℚ) * p i.succ⌋
    have hmono : ∀ z w : ℚ, z ≤ w → ⌊(S.n (φ j) : ℚ) * z⌋ ≤ ⌊(S.n (φ j) : ℚ) * w⌋ :=
      fun z w h => Int.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
    have hdisj : ∀ i i' : Fin k, ∀ s : ℤ, s ∈ B' i → s ∈ B' i' → i = i' := by
      have key : ∀ i i' : Fin k, i < i' → ∀ s : ℤ, s ∈ B' i → s ∈ B' i' → False := by
        intro i i' hii s hs hs'
        have h1 : i.succ ≤ i'.castSucc := Fin.succ_le_castSucc_iff.2 hii
        have h2 := hmono _ _ (hp.monotone h1)
        have h3 := hs.2
        have h4 := hs'.1
        omega
      intro i i' s hs hs'
      rcases lt_trichotomy i i' with h | h | h
      · exact (key i i' h s hs hs').elim
      · exact h
      · exact (key i' i h s hs' hs).elim
    let ext : (i : Fin k) → (B' i → ℤ → Bool) × (B' i → ℤ → Bool) → LineEnv := fun i v =>
      (fun s => if h : s ∈ B' i then v.1 ⟨s, h⟩ else fun _ => false,
        fun s => if h : s ∈ B' i then v.2 ⟨s, h⟩ else fun _ => false)
    have hext : ∀ i, Measurable (ext i) := by
      intro i
      refine Measurable.prodMk (Measurable.of_eval fun s => ?_) (Measurable.of_eval fun s => ?_)
      · by_cases h : s ∈ B' i
        · simp only [dite_eq_left h]
          exact (measurable_pi_apply _).comp measurable_fst
        · simp only [dite_eq_right h]
          exact measurable_const
      · by_cases h : s ∈ B' i
        · simp only [dite_eq_left h]
          exact (measurable_pi_apply _).comp measurable_snd
        · simp only [dite_eq_right h]
          exact measurable_const
    -- the quantities of one block, as functions of the environment
    let F : (i : Fin k) → LineEnv → K i × ℚ × ℚ × Bool → ℝ := fun i ω z =>
      pick z.2.2.2 (discAt lam (S.θ (φ j)) S (φ j) z.1.1.1 z.1.1.2
        ⌊S.inUnit (φ j) * z.2.1⌋ ⌊S.inUnit (φ j) * z.2.2.1⌋ ω)
    have hF : ∀ i, Measurable (F i) := by
      intro i
      refine Measurable.of_eval fun z => ?_
      have hr := (sh lam hlam).1 (S.θ (φ j)) ⌊(S.n (φ j) : ℚ) * z.1.1.1⌋
        (⌊(S.n (φ j) : ℚ) * z.1.1.2⌋ - ⌊(S.n (φ j) : ℚ) * z.1.1.1⌋).toNat
        ⌊S.inUnit (φ j) * z.2.1⌋ ⌊S.inUnit (φ j) * z.2.2.1⌋
      cases hz : z.2.2.2
      · simp only [F, hz]
        exact hr.fst.div_const _
      · simp only [F, hz]
        exact hr.snd.div_const _
    have hFext : ∀ i ω, F i (ext i ((fun s : B' i => ω.1 s), (fun s : B' i => ω.2 s)))
        = F i ω := by
      intro i ω
      funext z
      obtain ⟨h1, h2, h3⟩ := z.1.2
      have e1 := hmono _ _ h1
      have e2 := hmono _ _ h2.le
      have e3 := hmono _ _ h3
      refine congrArg (pick z.2.2.2) ?_
      have := L7a_resp lam (S.θ (φ j))
        (ext i ((fun s : B' i => ω.1 s), (fun s : B' i => ω.2 s))) ω
        ⌊(S.n (φ j) : ℚ) * z.1.1.1⌋
        (⌊(S.n (φ j) : ℚ) * z.1.1.2⌋ - ⌊(S.n (φ j) : ℚ) * z.1.1.1⌋).toNat
        (fun t ht1 ht2 => by
          have ht : t ∈ B' i := ⟨by omega, by omega⟩
          simp only [ext, dite_eq_left ht, and_self])
        ⌊S.inUnit (φ j) * z.2.1⌋ ⌊S.inUnit (φ j) * z.2.2.1⌋
      unfold discAt
      simp only [this]
    have hind : iIndepFun F (lawLeft lam) := by
      have h := (L7a_env lam B' hdisj).comp (fun i => F i ∘ ext i)
        fun i => (hF i).comp (hext i)
      have e : (fun i => (F i ∘ ext i) ∘ fun ω : LineEnv =>
          ((fun s : B' i => ω.1 s), (fun s : B' i => ω.2 s))) = F := by
        funext i ω
        exact hFext i ω
      rwa [e] at h
    have hcoord : AEMeasurable (fun ω => coord lam S (φ j) ω) (lawLeft lam) := by
      exact (L5a_holds 𝓜 sh lam S hlam (φ j)).aemeasurable
    have htrans : ∀ (β : Type) [MeasurableSpace β] (g : (Coord → ℝ) → β), Measurable g →
        r.P.map (g ∘ r.Yd j) = (lawLeft lam).map (g ∘ fun ω => coord lam S (φ j) ω) := by
      intro β _ g hg
      rw [← Measure.map_map hg (r.meas_d j), r.law j,
        AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hcoord]
    have hcode : ∀ i ω z, coord lam S (φ j) ω (code i z) = F i ω z := by
      intro i ω z
      exact ite_eq_left z.1.2.2.1
    have hg : ∀ i, Measurable fun (Y : Coord → ℝ) (z : K i × ℚ × ℚ × Bool) => Y (code i z) :=
      fun i => Measurable.of_eval fun z => measurable_pi_apply _
    have hV : ∀ i, Measurable fun (ω : r.Ω) (z : K i × ℚ × ℚ × Bool) => r.Yd j ω (code i z) :=
      fun i => (hg i).comp (r.meas_d j)
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hV i).aemeasurable]
    have h1 : ∀ i, r.P.map (fun ω z => r.Yd j ω (code i z)) = (lawLeft lam).map (F i) := by
      intro i
      refine (htrans _ _ (hg i)).trans ?_
      congr 1
      funext ω z
      exact hcode i ω z
    have h2 : r.P.map (fun ω i z => r.Yd j ω (code i z))
        = (lawLeft lam).map (fun ω i => F i ω) := by
      refine (htrans _ _ (Measurable.of_eval hg)).trans ?_
      congr 1
      funext ω i z
      exact hcode i ω z
    simp only [h1]
    rw [h2]
    exact (iIndepFun_iff_map_fun_eq_pi_map fun i => (hF i).aemeasurable).1 hind
  -- the limit
  have hY : iIndepFun (fun (i : Fin k) (ω : r.Ω) (z : K i × ℚ × ℚ × Bool) =>
      r.Y ω (code i z)) r.P := by
    refine iIndepFun.iIndepFun_process (fun i z => measurable_coordY r _) fun I J => ?_
    refine L7a_lim (E := fun i : I => J i → ℝ)
      (fun n i ω z => r.Yd n ω (code i z.1)) (fun i ω z => r.Y ω (code i z.1))
      (fun n i => Measurable.of_eval fun z => (measurable_pi_apply _).comp (r.meas_d n))
      (fun i => Measurable.of_eval fun z => measurable_coordY r _) ?_ fun n => ?_
    · filter_upwards [r.conv] with ω hω i
      exact tendsto_pi_nhds.2 fun z => tendsto_pi_nhds.1 hω _
    · exact ((hlevel n).precomp (g := fun i : I => (i : Fin k)) Subtype.val_injective).comp
        (fun i (v : K i × ℚ × ℚ × Bool → ℝ) (z : J i) => v z.1)
        fun i => Measurable.of_eval fun z => measurable_pi_apply _
  let Ψ : (i : Fin k) → (K i × ℚ × ℚ × Bool → ℝ) → K i → ℝ → ℝ → ℝ × ℝ := fun _ v s a c =>
    (ext2 (fun a' c' => v (s, a', c', false)) a c, ext2 (fun a' c' => v (s, a', c', true)) a c)
  have hΨ : ∀ i, Measurable (Ψ i) := by
    intro i
    refine Measurable.of_eval fun s => Measurable.of_eval fun a => Measurable.of_eval fun c => ?_
    exact Measurable.prodMk (Measurable.limsup fun n => measurable_pi_apply _)
      (Measurable.limsup fun n => measurable_pi_apply _)
  exact hY.comp Ψ hΨ

#print axioms L7a_holds

end ArwHyper
