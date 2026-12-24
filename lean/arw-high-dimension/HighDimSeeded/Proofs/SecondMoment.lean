import HighDimSeeded.UpperPieces
import HighDimSeeded.Proofs.TreeChain

/-! The second moment of the number of vertices in a generation of the tree (Lemma P), from the
branching tree of states and the eigenvector of the mean matrix. -/

open Matrix MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace SecondMoment

open TreeChain

variable {m : ℕ} {off : State m → Option (State m) × Option (State m) → ℝ}

/-! ## Independence in the branching tree -/

/-- The offspring of the vertex `p` are independent of anything read from other vertices. -/
lemma split (hoff : IsOff off) (p : ℕ) (S : Finset ℕ) (hp : p ∉ S)
    {β : Type*} [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (Z : (ℕ → State m → Off (State m)) → β)
    (hZ : ∀ ξ ξ', (∀ j ∈ S, ξ j = ξ' j) → Z ξ = Z ξ')
    (Φ : β → (State m → Off (State m)) → ℝ≥0∞) :
    ∫⁻ ξ, Φ (Z ξ) (ξ p) ∂gwLaw off = ∫⁻ ξ, ∫⁻ y, Φ (Z ξ) y ∂vLaw off ∂gwLaw off := by
  classical
  have := isProbabilityMeasure_child hoff
  have : IsProbabilityMeasure (vLaw off) := by unfold vLaw; infer_instance
  have := BranchLaplace.isProbabilityMeasure_gwLaw hoff
  have hYm : Measurable fun ξ : ℕ → State m → Off (State m) => ξ p := measurable_pi_apply _
  let φ : (S → State m → Off (State m)) → β := fun v =>
    Z fun j => if hj : j ∈ S then v ⟨j, hj⟩ else fun _ => (none, none)
  have e : φ ∘ (fun ξ (i : S) => ξ i) = Z := by
    funext ξ
    exact hZ _ _ fun j hj => dite_eq_left hj
  have hZm : Measurable Z := by
    rw [← e]
    exact (measurable_of_countable φ).comp (Measurable.of_eval fun i => measurable_pi_apply _)
  have hind : IndepFun Z (fun ξ => ξ p) (gwLaw off) := by
    have hI : iIndepFun (fun (i : ℕ) (ξ : ℕ → State m → Off (State m)) => ξ i) (gwLaw off) :=
      iIndepFun_infinitePi (P := fun _ : ℕ => vLaw off) (X := fun _ x => x)
        fun _ => measurable_id
    have h2 := hI.indepFun_finset S {p} (Finset.disjoint_singleton_right.2 hp)
      fun i => measurable_pi_apply i
    have h3 := h2.comp (φ := φ)
      (ψ := fun w : ({p} : Finset ℕ) → State m → Off (State m) =>
        w ⟨p, Finset.mem_singleton_self p⟩)
      (measurable_of_countable _) (measurable_of_countable _)
    rw [e] at h3
    exact h3
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hYm.aemeasurable).1 hind
  have hΦ : Measurable fun z : β × (State m → Off (State m)) => Φ z.1 z.2 :=
    measurable_of_countable _
  have hν : (gwLaw off).map (fun ξ => ξ p) = vLaw off := by
    rw [gwLaw_eq]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => vLaw off) p).map_eq
  calc ∫⁻ ξ, Φ (Z ξ) (ξ p) ∂gwLaw off
      = ∫⁻ z, Φ z.1 z.2 ∂(gwLaw off).map (fun ξ => (Z ξ, ξ p)) :=
        (lintegral_map hΦ (hZm.prodMk hYm)).symm
    _ = ∫⁻ x, ∫⁻ y, Φ x y ∂vLaw off ∂(gwLaw off).map Z := by
        rw [hmap, hν, lintegral_prod _ hΦ.aemeasurable]
    _ = _ := lintegral_map (measurable_of_countable _) hZm

/-- A vertex of generation at most `n` only reads the offspring of the generations below `n`. -/
lemma gwType_ancestors (t : State m) (ξ ξ' : ℕ → State m → Off (State m)) (n k : ℕ)
    (hk : k < 2 ^ (n + 1) - 1) (h : ∀ j < 2 ^ n - 1, ξ j = ξ' j) :
    gwType t ξ k = gwType t ξ' k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by simpa using hk
    simp only [gwType]
  | succ n ih =>
    cases k with
    | zero => simp only [gwType]
    | succ k =>
      have h1 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [pow_succ']
      have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
      have hp : parent (k + 1) < 2 ^ (n + 1) - 1 := by unfold parent; omega
      rw [gwType, gwType, ih _ hp fun j hj => h j (by omega), h _ hp]

/-- The expectation over the offspring of one state. -/
lemma lintegral_coord (hoff : IsOff off) (s : State m) (g : Off (State m) → ℝ≥0∞) :
    ∫⁻ y, g (y s) ∂vLaw off = ∑ c, ENNReal.ofReal (off s c) * g c := by
  have := isProbabilityMeasure_child hoff
  have h1 := (measurePreserving_eval (fun t : State m => ∑ c : Option (State m) × Option (State m),
    ENNReal.ofReal (off t c) • Measure.dirac (α := Off (State m)) c) s).lintegral_comp
    (f := g) (measurable_of_countable _)
  unfold vLaw
  rw [h1, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lintegral_smul_measure, smul_eq_mul]
  congr 1
  exact lintegral_dirac' (α := Off (State m)) c (measurable_of_countable _)

/-! ## One generation -/

/-- The value of `f` at a vertex, as a real number. -/
def rv (f : State m → ℝ) (o : Option (State m)) : ℝ := o.elim 0 f

/-- The second moment of the sum of `f` over the two children. -/
noncomputable def qf (off : State m → Option (State m) × Option (State m) → ℝ)
    (f : State m → ℝ) (s : State m) : ℝ :=
  ∑ c, off s c * (rv f c.1 + rv f c.2) ^ 2

/-- The second moment of the sum of `f` over the generation `n`. -/
noncomputable def sm (off : State m → Option (State m) × Option (State m) → ℝ) (t : State m)
    (f : State m → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ξ, (∑ k ∈ genSet n, val (fun s => ENNReal.ofReal (f s)) (gwType t ξ k)) ^ 2 ∂gwLaw off

lemma rv_nonneg {f : State m → ℝ} (hf : ∀ s, 0 ≤ f s) (o : Option (State m)) : 0 ≤ rv f o := by
  cases o with
  | none => exact le_rfl
  | some s => exact hf s

lemma val_ofReal (f : State m → ℝ) (o : Option (State m)) :
    val (fun s => ENNReal.ofReal (f s)) o = ENNReal.ofReal (rv f o) := by
  cases o with
  | none => simp [val, rv]
  | some s => rfl

lemma mulVec_eq_children (M : Matrix (State m) (State m) ℝ)
    (hM : ∀ t t', M t t' = ∑ c, off t c *
      ((if c.1 = some t' then 1 else 0) + (if c.2 = some t' then 1 else 0)))
    (f : State m → ℝ) (s : State m) :
    (M *ᵥ f) s = ∑ c, off s c * (rv f c.1 + rv f c.2) := by
  classical
  have hv : ∀ o : Option (State m), rv f o = ∑ t', (if o = some t' then 1 else 0) * f t' := by
    intro o
    cases o with
    | none => simp [rv]
    | some a => simp [rv, ite_mul]
  simp only [mulVec, dotProduct, hM, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hv c.1, hv c.2, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t' _ => by ring

/-- One generation of the recursion for the second moment. -/
lemma sm_succ (hoff : IsOff off) (M : Matrix (State m) (State m) ℝ)
    (hM : ∀ t t', M t t' = ∑ c, off t c *
      ((if c.1 = some t' then 1 else 0) + (if c.2 = some t' then 1 else 0)))
    (t : State m) (f : State m → ℝ) (hf : ∀ s, 0 ≤ f s) (n : ℕ) :
    sm off t f (n + 1)
      ≤ sm off t (M *ᵥ f) n + ENNReal.ofReal ((M ^ n *ᵥ qf off f) t) := by
  classical
  have := BranchLaplace.isProbabilityMeasure_gwLaw hoff
  set g : State m → ℝ≥0∞ := fun s => ENNReal.ofReal (f s) with hg
  set G : Option (State m) → ℝ≥0∞ := val (fun s => ENNReal.ofReal ((M *ᵥ f) s)) with hG
  set Q : Option (State m) → ℝ≥0∞ := val (fun s => ENNReal.ofReal (qf off f s)) with hQ
  set Y : Option (State m) → (State m → Off (State m)) → ℝ≥0∞ := fun o y =>
    o.elim 0 fun s => val g (y s).1 + val g (y s).2 with hY
  have hq0 : ∀ s, 0 ≤ qf off f s := fun s =>
    Finset.sum_nonneg fun c _ => mul_nonneg (hoff.1 _ _) (sq_nonneg _)
  -- the two conditional moments
  have hY1 : ∀ o, ∫⁻ y, Y o y ∂vLaw off = G o := by
    intro o
    cases o with
    | none => simp [hY, hG, val]
    | some s =>
      have h1 := lintegral_coord hoff s fun c => val g c.1 + val g c.2
      refine h1.trans ?_
      change _ = ENNReal.ofReal ((M *ᵥ f) s)
      rw [mulVec_eq_children M hM, ENNReal.ofReal_sum_of_nonneg fun c _ =>
        mul_nonneg (hoff.1 _ _) (add_nonneg (rv_nonneg hf _) (rv_nonneg hf _))]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ENNReal.ofReal_mul (hoff.1 _ _),
        ENNReal.ofReal_add (rv_nonneg hf _) (rv_nonneg hf _), hg, val_ofReal, val_ofReal]
  have hY2 : ∀ o, ∫⁻ y, Y o y * Y o y ∂vLaw off = Q o := by
    intro o
    cases o with
    | none => simp [hY, hQ, val]
    | some s =>
      have h1 := lintegral_coord hoff s fun c =>
        (val g c.1 + val g c.2) * (val g c.1 + val g c.2)
      refine h1.trans ?_
      change _ = ENNReal.ofReal (qf off f s)
      unfold qf
      rw [ENNReal.ofReal_sum_of_nonneg fun c _ => mul_nonneg (hoff.1 _ _) (sq_nonneg _)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ENNReal.ofReal_mul (hoff.1 _ _),
        ENNReal.ofReal_pow (add_nonneg (rv_nonneg hf _) (rv_nonneg hf _)),
        ENNReal.ofReal_add (rv_nonneg hf _) (rv_nonneg hf _), hg, val_ofReal, val_ofReal, sq]
  -- measurability
  have hsm : ∀ k, Measurable fun ξ : ℕ → State m → Off (State m) => gwType t ξ k := fun k =>
    BranchLaplace.measurable_gwType t k
  have hYm : ∀ p, Measurable fun ξ : ℕ → State m → Off (State m) => Y (gwType t ξ p) (ξ p) :=
    fun p => (measurable_of_countable fun z : Option (State m) × (State m → Off (State m)) =>
      Y z.1 z.2).comp ((hsm p).prodMk (measurable_pi_apply p))
  have hGm : ∀ p, Measurable fun ξ : ℕ → State m → Off (State m) => G (gwType t ξ p) :=
    fun p => (measurable_of_countable G).comp (hsm p)
  -- the pairs of parents
  have hself : ∀ p, ∫⁻ ξ, Y (gwType t ξ p) (ξ p) * Y (gwType t ξ p) (ξ p) ∂gwLaw off
      = ∫⁻ ξ, Q (gwType t ξ p) ∂gwLaw off := by
    intro p
    have h1 := split hoff p (Finset.range p) (by simp) (fun ξ => gwType t ξ p)
      (fun ξ ξ' h => gwType_agree t p ξ ξ' fun j hj => h j (Finset.mem_range.2 hj))
      fun o y => Y o y * Y o y
    rw [h1]
    exact lintegral_congr fun ξ => hY2 _
  have hpair : ∀ p ∈ genSet n, ∀ q ∈ genSet n, p < q →
      ∫⁻ ξ, Y (gwType t ξ p) (ξ p) * Y (gwType t ξ q) (ξ q) ∂gwLaw off
        = ∫⁻ ξ, G (gwType t ξ p) * G (gwType t ξ q) ∂gwLaw off := by
    intro p hp q hq hpq
    rw [genSet, Finset.mem_Ico] at hp hq
    have h1 := split hoff q (Finset.range q) (by simp)
      (fun ξ => (gwType t ξ p, ξ p, gwType t ξ q))
      (fun ξ ξ' h => by
        have h' : ∀ j < q, ξ j = ξ' j := fun j hj => h j (Finset.mem_range.2 hj)
        rw [gwType_agree t p ξ ξ' fun j hj => h' j (hj.trans hpq), h' p hpq,
          gwType_agree t q ξ ξ' h'])
      fun z y => Y z.1 z.2.1 * Y z.2.2 y
    have h2 := split hoff p (Finset.range (2 ^ n - 1))
      (by rw [Finset.mem_range]; omega) (fun ξ => (gwType t ξ p, gwType t ξ q))
      (fun ξ ξ' h => by
        have h' : ∀ j < 2 ^ n - 1, ξ j = ξ' j := fun j hj => h j (Finset.mem_range.2 hj)
        rw [gwType_ancestors t ξ ξ' n p hp.2 h', gwType_ancestors t ξ ξ' n q hq.2 h'])
      fun z y => Y z.1 y * G z.2
    rw [h1]
    have h3 : ∀ ξ : ℕ → State m → Off (State m),
        ∫⁻ y, Y (gwType t ξ p) (ξ p) * Y (gwType t ξ q) y ∂vLaw off
          = Y (gwType t ξ p) (ξ p) * G (gwType t ξ q) := fun ξ => by
      rw [lintegral_const_mul _ (measurable_of_countable _), hY1]
    rw [lintegral_congr h3, h2]
    refine lintegral_congr fun ξ => ?_
    rw [lintegral_mul_const _ (measurable_of_countable _), hY1]
  have hle : ∀ p ∈ genSet n, ∀ q ∈ genSet n,
      ∫⁻ ξ, Y (gwType t ξ p) (ξ p) * Y (gwType t ξ q) (ξ q) ∂gwLaw off
        ≤ (∫⁻ ξ, G (gwType t ξ p) * G (gwType t ξ q) ∂gwLaw off)
          + if p = q then ∫⁻ ξ, Q (gwType t ξ p) ∂gwLaw off else 0 := by
    intro p hp q hq
    rcases lt_trichotomy p q with h | rfl | h
    · exact (hpair p hp q hq h).le.trans le_self_add
    · rw [ite_eq_left rfl, hself]
      exact le_add_self
    · have h1 := hpair q hq p hp h
      simp only [mul_comm (Y (gwType t _ q) _), mul_comm (G (gwType t _ q))] at h1
      exact h1.le.trans le_self_add
  -- assembly
  have hchild : ∀ ξ : ℕ → State m → Off (State m),
      ∑ k ∈ genSet (n + 1), val g (gwType t ξ k)
        = ∑ p ∈ genSet n, Y (gwType t ξ p) (ξ p) := by
    intro ξ
    rw [sum_genSet_succ]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show 2 * p + 1 = 2 * p + 1 + 0 by ring, gwType_child t ξ p 0 two_pos,
      show 2 * p + 2 = 2 * p + 1 + 1 by ring, gwType_child t ξ p 1 one_lt_two]
    simp only [hY]
    cases gwType t ξ p <;> simp [val]
  have hsq : ∀ (F : ℕ → (ℕ → State m → Off (State m)) → ℝ≥0∞), (∀ p, Measurable (F p)) →
      ∫⁻ ξ, (∑ p ∈ genSet n, F p ξ) ^ 2 ∂gwLaw off
        = ∑ p ∈ genSet n, ∑ q ∈ genSet n, ∫⁻ ξ, F p ξ * F q ξ ∂gwLaw off := by
    intro F hF
    have hm : ∀ p q, Measurable fun ξ => F p ξ * F q ξ := fun p q => (hF p).mul (hF q)
    simp only [sq, Finset.sum_mul_sum]
    rw [lintegral_finsetSum (genSet n) (f := fun p ξ => ∑ q ∈ genSet n, F p ξ * F q ξ)
      fun p _ => Finset.measurable_sum _ fun q _ => hm p q]
    exact Finset.sum_congr rfl fun p _ =>
      lintegral_finsetSum (genSet n) (f := fun q ξ => F p ξ * F q ξ) fun q _ => hm p q
  have hrest : ∫⁻ ξ, ∑ p ∈ genSet n, Q (gwType t ξ p) ∂gwLaw off
      = ENNReal.ofReal ((M ^ n *ᵥ qf off f) t) :=
    lintegral_genSum hoff M hM t n _ hq0
  unfold sm
  rw [lintegral_congr fun ξ => by rw [hchild ξ], hsq _ hYm, ← hrest, ← hG, hsq _ hGm,
    lintegral_finsetSum (genSet n) (f := fun p ξ => Q (gwType t ξ p))
      fun p _ => (measurable_of_countable Q).comp (hsm p), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  refine (Finset.sum_le_sum fun q hq => hle p hp q hq).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hp]

/-! ## The second moment from a bound on the means -/

lemma mulVec_le {M : Matrix (State m) (State m) ℝ} (hM : ∀ s s', 0 ≤ M s s')
    {f g : State m → ℝ} (h : ∀ s, f s ≤ g s) (s : State m) : (M *ᵥ f) s ≤ (M *ᵥ g) s :=
  Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (h s') (hM _ _)

lemma pow_mulVec_le {M : Matrix (State m) (State m) ℝ} (hM : ∀ s s', 0 ≤ M s s') (n : ℕ)
    {f g : State m → ℝ} (h : ∀ s, f s ≤ g s) (s : State m) :
    (M ^ n *ᵥ f) s ≤ (M ^ n *ᵥ g) s := by
  induction n generalizing s with
  | zero => simpa only [pow_zero, one_mulVec] using h s
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, ← mulVec_mulVec]
    exact mulVec_le hM ih s

lemma pow_mulVec_nonneg {M : Matrix (State m) (State m) ℝ} (hM : ∀ s s', 0 ≤ M s s') (n : ℕ)
    {f : State m → ℝ} (h : ∀ s, 0 ≤ f s) (s : State m) : 0 ≤ (M ^ n *ᵥ f) s := by
  have h1 := pow_mulVec_le hM n (f := 0) (g := f) h s
  simpa only [mulVec_zero, Pi.zero_apply] using h1

/-- If the means are at most `C γ^n`, the second moment is at most `C² (2 n + 1) γ^{2 n}`. -/
lemma sm_le (hoff : IsOff off) (M : Matrix (State m) (State m) ℝ)
    (hM : ∀ t t', M t t' = ∑ c, off t c *
      ((if c.1 = some t' then 1 else 0) + (if c.2 = some t' then 1 else 0)))
    (t : State m) {C γ : ℝ} (hC : 0 ≤ C) (hγ : 1 ≤ γ)
    (hmean : ∀ k s, (M ^ k *ᵥ (fun _ => (1 : ℝ))) s ≤ C * γ ^ k) (n k : ℕ) :
    sm off t (M ^ k *ᵥ fun _ => 1) n
      ≤ ENNReal.ofReal (C ^ 2 * (2 * n + 1) * γ ^ (2 * (n + k))) := by
  classical
  have := BranchLaplace.isProbabilityMeasure_gwLaw hoff
  have hM0 : ∀ s s', 0 ≤ M s s' := fun s s' => by
    rw [hM]
    refine Finset.sum_nonneg fun c _ => mul_nonneg (hoff.1 _ _) ?_
    split_ifs <;> norm_num
  have hf0 : ∀ k s, 0 ≤ (M ^ k *ᵥ (fun _ => (1 : ℝ))) s := fun k s =>
    pow_mulVec_nonneg hM0 k (fun _ => zero_le_one) s
  have hsucc : ∀ k, M *ᵥ (M ^ k *ᵥ fun _ => (1 : ℝ)) = M ^ (k + 1) *ᵥ fun _ => 1 := fun k => by
    rw [mulVec_mulVec, ← pow_succ']
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  induction n generalizing k with
  | zero =>
    have h0 : genSet 0 = {0} := by decide
    unfold sm
    simp only [h0, Finset.sum_singleton, gwType, val, Option.elim_some, lintegral_const,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_pow (hf0 k t)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := pow_le_pow_left₀ (hf0 k t) (hmean k t) 2
    rw [mul_pow, ← pow_mul, mul_comm k 2] at h1
    simpa using h1
  | succ n ih =>
    set f := M ^ k *ᵥ fun _ => (1 : ℝ) with hf
    have hq : ∀ s, qf off f s ≤ (2 * C * γ ^ k) * (M ^ (k + 1) *ᵥ fun _ => (1 : ℝ)) s := by
      intro s
      have hb : ∀ o, rv f o ≤ C * γ ^ k := fun o => by
        cases o with
        | none => exact mul_nonneg hC (pow_nonneg hγ0 _)
        | some a => exact hmean k a
      rw [← hsucc, ← hf, mulVec_eq_children M hM, Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      have h1 := rv_nonneg (hf0 k) c.1
      have h2 := rv_nonneg (hf0 k) c.2
      have h3 : (rv f c.1 + rv f c.2) ^ 2 ≤ (2 * C * γ ^ k) * (rv f c.1 + rv f c.2) := by
        rw [sq]
        refine mul_le_mul_of_nonneg_right ?_ (add_nonneg h1 h2)
        linarith only [hb c.1, hb c.2]
      calc off s c * (rv f c.1 + rv f c.2) ^ 2
          ≤ off s c * ((2 * C * γ ^ k) * (rv f c.1 + rv f c.2)) :=
            mul_le_mul_of_nonneg_left h3 (hoff.1 _ _)
        _ = _ := by ring
    have hrest : (M ^ n *ᵥ qf off f) t ≤ 2 * C ^ 2 * γ ^ (n + 2 * k + 1) := by
      have h1 := pow_mulVec_le hM0 n (f := qf off f)
        (g := (2 * C * γ ^ k) • (M ^ (k + 1) *ᵥ fun _ => (1 : ℝ))) hq t
      rw [mulVec_smul, mulVec_mulVec, ← pow_add, Pi.smul_apply, smul_eq_mul] at h1
      refine h1.trans ?_
      refine (mul_le_mul_of_nonneg_left (hmean (n + (k + 1)) t)
        (mul_nonneg (mul_nonneg zero_le_two hC) (pow_nonneg hγ0 _))).trans_eq ?_
      ring
    have h0 : 0 ≤ (M ^ n *ᵥ qf off f) t := pow_mulVec_nonneg hM0 n (fun s =>
      Finset.sum_nonneg fun c _ => mul_nonneg (hoff.1 _ _) (sq_nonneg _)) t
    have h1 := ih (k + 1)
    rw [← hsucc, ← hf] at h1
    refine (sm_succ hoff M hM t f (hf0 k) n).trans ?_
    refine (add_le_add h1 le_rfl).trans ?_
    have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
    rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hC2 (by positivity)) (pow_nonneg hγ0 _)) h0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : γ ^ (n + 2 * k + 1) ≤ γ ^ (2 * (n + 1 + k)) := pow_le_pow_right₀ hγ (by omega)
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two hC2)
    rw [show n + (k + 1) = n + 1 + k by ring]
    push_cast
    linarith only [hrest, h3]

/-! ## The means -/

/-- A state with no vertex in the generations `j` and above. -/
def Depth (j : ℕ) (t : State m) : Prop := ∀ k : Fin (2 ^ m - 1), j ≤ gen k.val → t.1 k = none

/-- With no pending jump, a nonzero entry of the mean matrix leads to a state of smaller depth. -/
lemma child_of_width_zero {lam r τ : ℝ} {h : ℕ} (hh : 1 ≤ h) {t t' : State h}
    (ht : stateWidth t = 0) (hne : matAt lam h r 1 τ t t' ≠ 0) :
    ∃ w : Fin 2, (ofState t.1 (w.val + 1)).isSome = true ∧
      canon (ofState t.1) (subIx w.val) = t'.1 := by
  have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpos : 0 < 2 ^ (h - 1) := Nat.two_pow_pos _
  have hpend := pending_frontier_false (by omega) ht
  by_contra hcon
  refine hne ?_
  show ev (stateMat lam h t t') r 1 τ = 0
  unfold stateMat
  rw [explore_of_not_pending lam _ _ _ hpend]
  unfold ev
  rw [map_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [ite_eq_right (fun c => hcon ⟨w, c⟩), map_zero]

lemma gen_subIx (w : Fin 2) (j : ℕ) : gen (subIx w.val j) = gen j + 1 := by
  have h1 := (gen_eq_iff_two_pow j (gen j)).1 rfl
  have h2 : 2 ^ (gen j + 1) = 2 * 2 ^ gen j := by rw [pow_succ']
  have h3 : 2 ^ (gen j + 1 + 1) = 4 * 2 ^ gen j := by rw [pow_succ', h2]; ring
  have h4 : 1 * 2 ^ gen j ≤ (w.val + 1) * 2 ^ gen j := Nat.mul_le_mul_right _ (by omega)
  have h5 : (w.val + 1) * 2 ^ gen j ≤ 2 * 2 ^ gen j := Nat.mul_le_mul_right _ (by omega)
  rw [gen_eq_iff_two_pow]
  unfold subIx
  omega

lemma depth_child {h j : ℕ} {t t' : State h} (ht : Depth (j + 1) t) (w : Fin 2)
    (hc : canon (ofState t.1) (subIx w.val) = t'.1) : Depth j t' := by
  intro k hk
  have h0 : ofState t.1 (subIx w.val k.val) = none := by
    unfold ofState
    split_ifs with h1
    · exact ht ⟨_, h1⟩ (by simp only [gen_subIx]; omega)
    · rfl
  rw [← hc]
  unfold canon
  rw [h0, Option.map_none]

/-- With no pending jump, a state of depth `j` has no descendants after `j` generations. -/
lemma mean_zero {lam r τ : ℝ} {h : ℕ} (hh : 1 ≤ h) (j : ℕ) (hj : 1 ≤ j) (hjh : j ≤ h)
    (t : State h) (hd : Depth j t) (ht : stateWidth t = 0) :
    (matAt lam h r 1 τ ^ j *ᵥ fun _ => (1 : ℝ)) t = 0 := by
  induction j, hj using Nat.le_induction generalizing t with
  | base =>
    rw [pow_one]
    refine Finset.sum_eq_zero fun t' _ => mul_eq_zero_of_left ?_ _
    by_contra hne
    obtain ⟨w, hw, -⟩ := child_of_width_zero hh ht hne
    have hg : gen (w.val + 1) = 1 := by
      rw [gen_eq_iff_two_pow]
      omega
    have h0 : ofState t.1 (w.val + 1) = none := by
      unfold ofState
      split_ifs with h1
      · exact hd ⟨_, h1⟩ hg.ge
      · rfl
    rw [h0] at hw
    exact Bool.false_ne_true hw
  | succ j hj ih =>
    rw [pow_succ', ← mulVec_mulVec]
    refine Finset.sum_eq_zero fun t' _ => ?_
    by_cases hne : matAt lam h r 1 τ t t' = 0
    · exact mul_eq_zero_of_left hne _
    obtain ⟨w, -, hc⟩ := child_of_width_zero hh ht hne
    have hd' := depth_child hd w hc
    have hw' : stateWidth t' = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with hk
      · rw [hd' k (by omega), Option.elim_none]
      · rfl
    refine mul_eq_zero_of_right _ (ih (by omega) t' hd' hw')

/-- The means of the generations are at most a constant times `γ^n`. -/
lemma mean_le {lam r τ γ : ℝ} {h : ℕ} (hh : 1 ≤ h)
    {off : State h → Option (State h) × Option (State h) → ℝ} (hoff : IsOff off)
    (hM : ∀ t t', matAt lam h r 1 τ t t' = ∑ c, off t c *
      ((if c.1 = some t' then 1 else 0) + (if c.2 = some t' then 1 else 0)))
    (V : State h → ℝ) (hV : matAt lam h r 1 τ *ᵥ V = γ • V)
    (hVW : ∀ t, stateWidth t / 2 ≤ V t ∧ V t ≤ 2 * stateWidth t) (hγ : 1 ≤ γ)
    (n : ℕ) (s : State h) :
    (matAt lam h r 1 τ ^ n *ᵥ fun _ => (1 : ℝ)) s
      ≤ (2 ^ h + 2 ^ (h + 2) * ∑ t : State h, stateWidth t) * γ ^ n := by
  classical
  set M := matAt lam h r 1 τ with hMdef
  set B := ∑ t : State h, stateWidth t with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun t _ => stateWidth_nonneg t
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  have hM0 : ∀ s s', 0 ≤ M s s' := fun s s' => by
    rw [hM]
    refine Finset.sum_nonneg fun c _ => mul_nonneg (hoff.1 _ _) ?_
    split_ifs <;> norm_num
  have htwo : ∀ k s, (M ^ k *ᵥ fun _ => (1 : ℝ)) s ≤ 2 ^ k := by
    have hrow : ∀ s, (M *ᵥ fun _ => (1 : ℝ)) s ≤ 2 := fun s => by
      rw [mulVec_eq_children M hM]
      have h1 : ∀ o : Option (State h), rv (fun _ => (1 : ℝ)) o ≤ 1 := fun o => by
        cases o <;> simp [rv]
      calc ∑ c, off s c * (rv (fun _ => (1 : ℝ)) c.1 + rv (fun _ => (1 : ℝ)) c.2)
          ≤ ∑ c, off s c * 2 := Finset.sum_le_sum fun c _ =>
            mul_le_mul_of_nonneg_left (by linarith only [h1 c.1, h1 c.2]) (hoff.1 _ _)
        _ = 2 := by rw [← Finset.sum_mul, hoff.2, one_mul]
    intro k
    induction k with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      rw [pow_succ, ← mulVec_mulVec]
      have h1 := pow_mulVec_le hM0 k (g := (2 : ℝ) • fun _ => (1 : ℝ))
        (fun s => by simpa using hrow s) s
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul] at h1
      rw [pow_succ']
      exact h1.trans (mul_le_mul_of_nonneg_left (ih s) zero_le_two)
  have hV0 : ∀ t, 0 ≤ V t := fun t =>
    le_trans (div_nonneg (stateWidth_nonneg t) zero_le_two) (hVW t).1
  have hpowV : ∀ k, M ^ k *ᵥ V = γ ^ k • V := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, hV, mulVec_smul, ih, smul_smul, ← pow_succ']
  have hh1 : ∀ s, (M ^ h *ᵥ fun _ => (1 : ℝ)) s ≤ 2 ^ (h + 1) * V s := by
    intro s
    by_cases hs : stateWidth s = 0
    · have hd : Depth h s := fun k hk => by
        have h1 := (gen_eq_iff_two_pow k.val (gen k.val)).1 rfl
        have h2 : 2 ^ h ≤ 2 ^ gen k.val := Nat.pow_le_pow_right two_pos hk
        have h3 := k.isLt
        omega
      rw [mean_zero hh h hh le_rfl s hd hs]
      exact mul_nonneg (pow_nonneg zero_le_two _) (hV0 s)
    · have h1 : 1 / 2 ≤ V s :=
        le_trans (div_le_div_of_nonneg_right (one_le_stateWidth s hs) zero_le_two) (hVW s).1
      refine (htwo h s).trans ?_
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (zero_le_two (α := ℝ)) (h + 1))
      rw [pow_succ] at h2 ⊢
      linarith only [h2]
  have h1γ : (1 : ℝ) ≤ γ ^ n := one_le_pow₀ hγ
  have h2h : (0 : ℝ) ≤ 2 ^ h := pow_nonneg zero_le_two _
  have h2h2 : (0 : ℝ) ≤ 2 ^ (h + 2) * B := mul_nonneg (pow_nonneg zero_le_two _) hB0
  rcases lt_or_ge n h with hn | hn
  · refine (htwo n s).trans ?_
    have h1 : (2 : ℝ) ^ n ≤ 2 ^ h := pow_le_pow_right₀ one_le_two hn.le
    refine h1.trans (le_trans ?_ (le_mul_of_one_le_right (add_nonneg h2h h2h2) h1γ))
    exact le_add_of_nonneg_right h2h2
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 := pow_mulVec_le hM0 k (g := (2 : ℝ) ^ (h + 1) • V)
      (fun s => by simpa only [Pi.smul_apply, smul_eq_mul] using hh1 s) s
    rw [mulVec_smul, hpowV, mulVec_mulVec, ← pow_add, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul] at h1
    refine h1.trans ?_
    have h2 : V s ≤ 2 * B := (hVW s).2.trans <| mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun t _ => stateWidth_nonneg t) (Finset.mem_univ s)) zero_le_two
    have h3 : γ ^ k ≤ γ ^ (k + h) := pow_le_pow_right₀ hγ (Nat.le_add_right _ _)
    have h4 : γ ^ k * V s ≤ γ ^ (k + h) * (2 * B) :=
      mul_le_mul h3 h2 (hV0 s) (pow_nonneg hγ0 _)
    have h5 := mul_le_mul_of_nonneg_left h4 (pow_nonneg (zero_le_two (α := ℝ)) (h + 1))
    refine h5.trans ?_
    have h6 : (2 : ℝ) ^ (h + 1) * (γ ^ (k + h) * (2 * B)) = 2 ^ (h + 2) * B * γ ^ (k + h) := by
      rw [pow_succ (2 : ℝ) (h + 1)]
      ring
    rw [h6]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h2h) (pow_nonneg hγ0 _)

end SecondMoment

open SecondMoment TreeChain in
theorem SecondMomentStmt_holds : SecondMomentStmt := by
  classical
  intro hT _ hVS lam hlam h hh
  have hh1 : 1 ≤ h := le_trans (by norm_num) hh
  have hs : 0 < sOf lam ∧ sOf lam < 1 := by
    unfold sOf
    exact ⟨div_pos hlam (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  set C : ℝ := 2 ^ h + 2 ^ (h + 2) * ∑ t : State h, stateWidth t with hC
  have hC0 : 0 ≤ C := add_nonneg (pow_nonneg zero_le_two _) <| mul_nonneg
    (pow_nonneg zero_le_two _) (Finset.sum_nonneg fun t _ => stateWidth_nonneg t)
  refine ⟨2 * C ^ 2, min (sOf lam) (1 - sOf lam), 2 ^ (h + 1),
    lt_min hs.1 (sub_pos.2 hs.2), ?_⟩
  intro d hd r hr γ V hP hγ n
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := abs_le.1 hr
    have h2 := min_le_left (sOf lam) (1 - sOf lam)
    have h3 := min_le_right (sOf lam) (1 - sOf lam)
    constructor
    · linarith only [h1.1, h2]
    · linarith only [h1.2, h3]
  obtain ⟨hoff, hM, hmap⟩ := hT lam hlam h hh1 d hd r hr01 1 ⟨zero_le_one, le_rfl⟩ false
  obtain ⟨-, hV, hVW, -⟩ := hP
  set off := offAt lam h r 1 (tauOf d) with hoffdef
  set ν := initAt lam h false r 1 (tauOf d) with hνdef
  set μ := marksLaw d lam r 1 with hμ
  have : IsProbabilityMeasure μ := by rw [hμ]; unfold marksLaw; infer_instance
  have := BranchLaplace.isProbabilityMeasure_gwLaw hoff
  set one : State h → ℝ≥0∞ := fun _ => ENNReal.ofReal 1 with hone
  set Φ : (ℕ → Option (State h)) → ℝ≥0∞ := fun x => (∑ k ∈ genSet n, val one (x k)) ^ 2 with hΦ
  have hΦm : Measurable Φ := (Finset.measurable_sum _ fun k _ =>
    (measurable_of_countable (val one)).comp (measurable_pi_apply k)).pow_const 2
  have hVm : Measurable fun (ω : Marks d) (k : ℕ) => vstate false h ω k :=
    Measurable.of_eval fun k => BranchLaplace.measurable_vstate false h d k
  have hGm : ∀ t : State h, Measurable fun (ξ : ℕ → State h → Off (State h)) (k : ℕ) =>
      gwType t ξ k := fun t => Measurable.of_eval fun k => BranchLaplace.measurable_gwType t k
  have hcard : ∀ ω : Marks d, (((genSet n).filter fun k => Alive false h ω k).card : ℝ≥0∞)
      = ∑ k ∈ genSet n, val one (vstate false h ω k) := by
    intro ω
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := (hVS d false h ω k hh1 hd).1
    split_ifs with ha
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (h1.2 ha)
      simp [ht, val, hone]
    · rw [Option.not_isSome_iff_eq_none.1 (mt h1.1 ha)]
      simp [val]
  have htotal : ∑ t : State h, ENNReal.ofReal (ν t) = 1 := by
    have h1 := congrArg (fun κ : Measure (ℕ → Option (State h)) => κ Set.univ) hmap
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul] at h1
    rw [Measure.map_apply hVm MeasurableSet.univ, Set.preimage_univ, measure_univ] at h1
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) h1.symm
    rw [Measure.map_apply (hGm t) MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]
  have hmean : ∀ k s, (matAt lam h r 1 (tauOf d) ^ k *ᵥ fun _ => (1 : ℝ)) s ≤ C * γ ^ k :=
    fun k s => mean_le hh1 hoff hM V hV hVW hγ k s
  set K : ℝ≥0∞ := ENNReal.ofReal (C ^ 2 * (2 * n + 1) * γ ^ (2 * n)) with hK
  have htree : ∀ t : State h, ∫⁻ ξ, Φ (fun k => gwType t ξ k) ∂gwLaw off ≤ K := by
    intro t
    have h1 := sm_le hoff _ hM t hC0 hγ hmean n 0
    rw [pow_zero, one_mulVec, add_zero] at h1
    exact h1
  calc ∫⁻ ω, (((genSet n).filter fun k => Alive false h ω k).card : ℝ≥0∞) ^ 2 ∂μ
      = ∫⁻ ω, Φ (fun k => vstate false h ω k) ∂μ := lintegral_congr fun ω => by rw [hcard]
    _ = ∫⁻ x, Φ x ∂μ.map (fun ω k => vstate false h ω k) := (lintegral_map hΦm hVm).symm
    _ = ∑ t : State h, ENNReal.ofReal (ν t) * ∫⁻ ξ, Φ (fun k => gwType t ξ k) ∂gwLaw off := by
        rw [hmap, lintegral_finsetSum_measure]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [lintegral_smul_measure, lintegral_map hΦm (hGm t), smul_eq_mul]
    _ ≤ ∑ t : State h, ENNReal.ofReal (ν t) * K :=
        Finset.sum_le_sum fun t _ => mul_le_mul_right (htree t) _
    _ = K := by rw [← Finset.sum_mul, htotal, one_mul]
    _ ≤ ENNReal.ofReal (2 * C ^ 2 * (n + 1) * γ ^ (2 * n)) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
          (pow_nonneg (zero_le_one.trans hγ) _))
        have h1 := sq_nonneg C
        linarith only [h1]

end ArwHighDim.Seeded
