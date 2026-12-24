/-
`pol:lem:couple`, the bound for a bad pair (l.156-160): a union bound over the ranks of the two
vertices. For one vertex `c` the `h / 2` steps below `c` on the chosen path are independent of all
other marks, and a sum of `h / 2` steps hits a given point with probability at most `C d^{-h/4}`.
-/
import HighDimSeeded.TailPieces
import HighDimSeeded.Proofs.MeasTree

set_option autoImplicit false

namespace ArwHighDim.Seeded

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

variable {d : ℕ}

private instance (lam r p : ℝ) : IsProbabilityMeasure (marksLaw d lam r p) := by
  unfold marksLaw; infer_instance

/-! ## What the model reads -/

private lemma parent_lt {k : ℕ} (hk : k ≠ 0) : parent k < k := by unfold parent; omega

private lemma pos_succ (ω : Marks d) (k : ℕ) :
    pos ω (k + 1) = pos ω (parent (k + 1)) + (ω (k + 1)).1 := by
  rw [pos]

private lemma pos_congr (ω ω' : Marks d) (k : ℕ) (hω : ∀ v ≤ k, ω v = ω' v) :
    pos ω k = pos ω' k :=
  (agree_pos_data false 0 ω ω' k hω).1

private lemma data_congr (seed : Bool) (h : ℕ∞) (k : ℕ) (ω ω' : Marks d)
    (hω : ∀ v ≤ k, ω v = ω' v) : data seed h ω k = data seed h ω' k :=
  (agree_pos_data seed h ω ω' k hω).2

private lemma alive_congr (seed : Bool) (h : ℕ∞) (k : ℕ) (ω ω' : Marks d)
    (hω : ∀ v ≤ k, ω v = ω' v) : Alive seed h ω k ↔ Alive seed h ω' k := by
  unfold Alive
  rw [data_congr seed h k ω ω' hω]

private lemma rankA_congr (seed : Bool) (h : ℕ∞) (k : ℕ) (ω ω' : Marks d)
    (hω : ∀ v < k, ω v = ω' v) : rankA seed h ω k = rankA seed h ω' k := by
  classical
  unfold rankA
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  exact alive_congr seed h j ω ω' fun v hv => hω v (lt_of_le_of_lt hv (Finset.mem_range.1 hj))

private lemma rankA_lt (seed : Bool) (h : ℕ∞) (ω : Marks d) {j k : ℕ} (hj : Alive seed h ω j)
    (hjk : j < k) : rankA seed h ω j < rankA seed h ω k := by
  classical
  unfold rankA
  refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · rw [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨hx.1.trans hjk, hx.2⟩
  · have : j ∈ (Finset.range j).filter fun i => Alive seed h ω i :=
      hsub (Finset.mem_filter.2 ⟨Finset.mem_range.2 hjk, hj⟩)
    simp at this

private lemma rankA_inj (seed : Bool) (h : ℕ∞) (ω : Marks d) {j k : ℕ} (hj : Alive seed h ω j)
    (hk : Alive seed h ω k) (e : rankA seed h ω j = rankA seed h ω k) : j = k := by
  rcases lt_trichotomy j k with hl | hl | hl
  · exact absurd e (rankA_lt seed h ω hj hl).ne
  · exact hl
  · exact absurd e (rankA_lt seed h ω hk hl).ne'

/-! ## The heap numbering -/

private lemma gen_le_iff (k g : ℕ) : gen k ≤ g ↔ k < 2 ^ (g + 1) - 1 := by
  have h := Nat.log2_lt (n := k + 1) (k := g + 1) (by omega)
  unfold gen
  omega

private lemma gen_descIx (c t x : ℕ) (hx : x < 2 ^ t) : gen (descIx c t x) = gen c + t := by
  have ht : 0 < 2 ^ t := by positivity
  have h1 : descIx c t x + 1 = (c + 1) * 2 ^ t + x := by
    unfold descIx
    have : 0 < (c + 1) * 2 ^ t := by positivity
    omega
  have hlo : 2 ^ gen c ≤ c + 1 := Nat.log2_self_le (by omega)
  have hhi : c + 1 < 2 ^ (gen c + 1) := Nat.lt_log2_self
  unfold gen at hlo hhi ⊢
  rw [h1, Nat.log2_eq_iff (by positivity)]
  constructor
  · rw [pow_add]
    exact le_add_right (Nat.mul_le_mul_right _ hlo)
  · have : (c + 1 + 1) * 2 ^ t ≤ 2 ^ (Nat.log2 (c + 1) + 1) * 2 ^ t :=
      Nat.mul_le_mul_right _ hhi
    rw [show Nat.log2 (c + 1) + t + 1 = Nat.log2 (c + 1) + 1 + t by omega, pow_add]
    rw [add_mul, one_mul] at this
    omega

private lemma descIx_inj (c c' t t' x x' : ℕ) (hg : gen c = gen c') (hx : x < 2 ^ t)
    (hx' : x' < 2 ^ t') (e : descIx c t x = descIx c' t' x') : t = t' ∧ c = c' := by
  have ht : t = t' := by
    have := congrArg gen e
    rw [gen_descIx c t x hx, gen_descIx c' t' x' hx'] at this
    omega
  subst ht
  refine ⟨rfl, ?_⟩
  have h1 : ∀ c : ℕ, descIx c t x + 1 = (c + 1) * 2 ^ t + x := by
    intro c
    unfold descIx
    have : 0 < (c + 1) * 2 ^ t := by positivity
    omega
  have h1' : descIx c' t x' + 1 = (c' + 1) * 2 ^ t + x' := by
    unfold descIx
    have : 0 < (c' + 1) * 2 ^ t := by positivity
    omega
  have h2 : (c + 1) * 2 ^ t + x = (c' + 1) * 2 ^ t + x' := by rw [← h1, ← h1', e]
  have h3 := congrArg (· / 2 ^ t) h2
  simp only [Nat.mul_comm _ (2 ^ t), Nat.mul_add_div (Nat.two_pow_pos t),
    Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hx'] at h3
  omega

/-- The `i`-th vertex below `c` on the path to `descIx c n w`. -/
private def pth (c n w : ℕ) (i : Fin n) : ℕ := descIx c (i.val + 1) (w / 2 ^ (n - 1 - i.val))

private lemma pth_lt_pow {n w : ℕ} (hw : w < 2 ^ n) (i : Fin n) :
    w / 2 ^ (n - 1 - i.val) < 2 ^ (i.val + 1) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  have : i.val + 1 + (n - 1 - i.val) = n := by omega
  rwa [this]

private lemma gen_pth (c n w : ℕ) (hw : w < 2 ^ n) (i : Fin n) :
    gen (pth c n w i) = gen c + (i.val + 1) := gen_descIx _ _ _ (pth_lt_pow hw i)

private lemma pth_inj (c n w : ℕ) (hw : w < 2 ^ n) : Function.Injective (pth c n w) := by
  intro i j e
  have := congrArg gen e
  rw [gen_pth c n w hw, gen_pth c n w hw] at this
  exact Fin.ext (by omega)

private lemma pos_descIx (ω : Marks d) (c n w : ℕ) (hw : w < 2 ^ n) :
    pos ω (descIx c n w) = pos ω c + ∑ i : Fin n, (ω (pth c n w i)).1 := by
  induction n generalizing w with
  | zero =>
    have h0 : w = 0 := by simpa using hw
    have : descIx c 0 w = c := by unfold descIx; omega
    simp [this]
  | succ n ih =>
    have ha : 0 < (c + 1) * 2 ^ n := by positivity
    have e1 : (c + 1) * 2 ^ (n + 1) = 2 * ((c + 1) * 2 ^ n) := by rw [pow_succ]; ring
    obtain ⟨k, hk⟩ : ∃ k, descIx c (n + 1) w = k + 1 := by
      refine ⟨descIx c (n + 1) w - 1, ?_⟩
      unfold descIx
      omega
    have hpar : parent (k + 1) = descIx c n (w / 2) := by
      rw [← hk]
      unfold parent descIx
      omega
    have hw2 : w / 2 < 2 ^ n := by rw [pow_succ] at hw; omega
    have hlast : pth c (n + 1) w (Fin.last n) = k + 1 := by
      rw [← hk]
      simp [pth]
    have hcast : ∀ i : Fin n, pth c (n + 1) w i.castSucc = pth c n (w / 2) i := by
      intro i
      unfold pth
      rw [Fin.val_castSucc, Nat.div_div_eq_div_mul, ← pow_succ']
      congr 3
      omega
    rw [hk, pos_succ, hpar, ih _ hw2, Fin.sum_univ_castSucc, hlast]
    simp only [hcast, add_assoc]

/-! ## Independence -/

private lemma meas_of_dep (Q : Finset ℕ) (A : Set (Marks d))
    (hA : ∀ ω ω' : Marks d, (∀ v ∈ Q, ω v = ω' v) → (ω ∈ A ↔ ω' ∈ A)) : MeasurableSet A := by
  have e : A = (fun (ω : Marks d) (v : Q) => ω v.1) ⁻¹' ((fun ω (v : Q) => ω v.1) '' A) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro ω ⟨ω', h', e⟩
    exact (hA ω' ω fun v hv => congrFun e ⟨v, hv⟩).1 h'
  rw [e]
  exact (Measurable.of_eval fun v : Q => measurable_pi_apply v.1)
    (Set.to_countable _).measurableSet

private lemma indep_bound (lam r : ℝ) (Q P : Finset ℕ) (hQP : Disjoint Q P) (A : Set (Marks d))
    (hA : ∀ ω ω' : Marks d, (∀ v ∈ Q, ω v = ω' v) → (ω ∈ A ↔ ω' ∈ A)) (X : Marks d → Site d)
    (hX : ∀ ω ω' : Marks d, (∀ v ∈ Q, ω v = ω' v) → X ω = X ω') (S : (P → Mark d) → Site d)
    (b : ℝ≥0∞) (hb : ∀ x, marksLaw d lam r 1 {ω | S (fun v => ω v.1) = x} ≤ b) :
    marksLaw d lam r 1 {ω | ω ∈ A ∧ S (fun v => ω v.1) = X ω} ≤ b * marksLaw d lam r 1 A := by
  set μ := marksLaw d lam r 1 with hμ
  set rQ : Marks d → (Q → Mark d) := fun ω v => ω v.1 with hrQ
  set rP : Marks d → (P → Mark d) := fun ω v => ω v.1 with hrP
  have hmQ : Measurable rQ := Measurable.of_eval fun v : Q => measurable_pi_apply v.1
  have hind : IndepFun rQ rP μ := by
    have h0 : iIndepFun (fun (i : ℕ) (ω : Marks d) => ω i) μ := by
      rw [hμ]
      exact iIndepFun_infinitePi (P := fun _ : ℕ => markLaw d lam r 1)
        (X := fun _ x => x) fun _ => measurable_id
    exact h0.indepFun_finset Q P hQP fun i => measurable_pi_apply i
  set ext : (Q → Mark d) → Marks d := fun q v =>
    if hv : v ∈ Q then q ⟨v, hv⟩ else (0, false, false, false) with hext
  have hag : ∀ ω q, rQ ω = q → ∀ v ∈ Q, ω v = ext q v := by
    intro ω q e v hv
    simp only [hext, dite_eq_left hv, ← e, hrQ]
  set G : Set (Q → Mark d) := {q | ext q ∈ A} with hG
  have hAG : rQ ⁻¹' G = A := by
    ext ω
    exact (hA ω (ext (rQ ω)) (hag ω _ rfl)).symm
  have hsum : ∑' q : G, μ (rQ ⁻¹' {q.1}) = μ A := by
    rw [← hAG]
    exact tsum_measure_preimage_singleton (Set.to_countable G)
      fun y _ => hmQ (measurableSet_singleton y)
  have hsub : {ω | ω ∈ A ∧ S (fun v => ω v.1) = X ω} ⊆
      ⋃ q : G, rQ ⁻¹' {q.1} ∩ rP ⁻¹' {p | S p = X (ext q.1)} := by
    rintro ω ⟨h1, h2⟩
    have h3 : rQ ω ∈ G := by rw [← hAG] at h1; exact h1
    refine Set.mem_iUnion.2 ⟨⟨rQ ω, h3⟩, rfl, ?_⟩
    exact h2.trans (hX _ _ (hag ω _ rfl))
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [← hsum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun q => ?_
  rw [hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
    (Set.to_countable _).measurableSet, mul_comm]
  exact mul_le_mul_left (hb _) _

/-- The steps at distinct vertices are independent steps. -/
private lemma law_steps (lam r : ℝ) (n : ℕ) (f : Fin n → ℕ) (hf : Function.Injective f) :
    (marksLaw d lam r 1).map (fun ω i => (ω (f i)).1) = Measure.pi fun _ : Fin n => stepLaw d := by
  have h0 : iIndepFun (fun (i : ℕ) (ω : Marks d) => (ω i).1) (marksLaw d lam r 1) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => markLaw d lam r 1)
      (X := fun _ x => x.1) fun _ => measurable_fst
  have h2 : iIndepFun (fun (i : Fin n) (ω : Marks d) => (ω (f i)).1) (marksLaw d lam r 1) :=
    h0.precomp hf
  have h1 : (marksLaw d lam r 1).map (fun ω i => (ω (f i)).1) =
      Measure.pi fun i => (marksLaw d lam r 1).map fun ω => (ω (f i)).1 :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i =>
      ((measurable_fst.comp (measurable_pi_apply (f i))).aemeasurable)).1 h2
  rw [h1]
  congr 1
  funext i
  have : (fun ω : Marks d => (ω (f i)).1) = Prod.fst ∘ fun ω : Marks d => ω (f i) := rfl
  rw [this, ← Measure.map_map measurable_fst (measurable_pi_apply (f i))]
  unfold marksLaw
  rw [Measure.infinitePi_map_eval]
  unfold markLaw
  rw [Measure.map_fst_prod, measure_univ, one_smul]

/-! ## One vertex `c` -/

private lemma one_vertex (lam r : ℝ) (seed : Bool) (h : ℕ∞) (c n w : ℕ) (hw : w < 2 ^ n) (i : ℕ)
    (T : Finset ℕ) (cond : ℕ → Marks d → Prop) (tgt : ℕ → ℕ)
    (hcond : ∀ t ∈ T, ∀ ω ω' : Marks d, (∀ v < 2 ^ (gen c + 1) - 1, ω v = ω' v) →
      (cond t ω ↔ cond t ω'))
    (huniq : ∀ ω, ∀ t ∈ T, ∀ t' ∈ T, cond t ω → cond t' ω → t = t')
    (htgt : ∀ t ∈ T, ∀ ω ω' : Marks d,
      (∀ v < 2 ^ (gen c + n + 1) - 1, v ∉ Finset.univ.image (pth c n w) → ω v = ω' v) →
        pos ω (tgt t) = pos ω' (tgt t))
    (b : ℝ≥0∞) (hb : ∀ x : Site d, marksLaw d lam r 1 {ω | ∑ j, (ω (pth c n w j)).1 = x} ≤ b) :
    marksLaw d lam r 1 {ω | (Alive seed h ω c ∧ rankA seed h ω c = i) ∧
        ∃ t ∈ T, cond t ω ∧ pos ω (tgt t) = pos ω (descIx c n w)} ≤
      b * marksLaw d lam r 1 {ω | Alive seed h ω c ∧ rankA seed h ω c = i} := by
  classical
  set P : Finset ℕ := Finset.univ.image (pth c n w) with hP
  set Q : Finset ℕ := Finset.range (2 ^ (gen c + n + 1) - 1) \ P with hQ
  have hlow : ∀ ω ω' : Marks d, (∀ v ∈ Q, ω v = ω' v) →
      ∀ v < 2 ^ (gen c + 1) - 1, ω v = ω' v := by
    intro ω ω' hω v hv
    have hg : gen v ≤ gen c := (gen_le_iff _ _).2 hv
    refine hω v (Finset.mem_sdiff.2 ⟨Finset.mem_range.2 ((gen_le_iff _ _).1 (by omega)), ?_⟩)
    intro hm
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hm
    rw [← hj, gen_pth c n w hw] at hg
    omega
  have hcM : c < 2 ^ (gen c + 1) - 1 := (gen_le_iff _ _).1 le_rfl
  set A : Set (Marks d) :=
    {ω | (Alive seed h ω c ∧ rankA seed h ω c = i) ∧ ∃ t ∈ T, cond t ω} with hAdef
  set X : Marks d → Site d :=
    fun ω => ∑ t ∈ T, if cond t ω then pos ω (tgt t) - pos ω c else 0 with hXdef
  have hrank : ∀ ω ω' : Marks d, (∀ v ∈ Q, ω v = ω' v) →
      ((Alive seed h ω c ∧ rankA seed h ω c = i) ↔
        (Alive seed h ω' c ∧ rankA seed h ω' c = i)) := by
    intro ω ω' hω
    have hl := hlow ω ω' hω
    rw [alive_congr seed h c ω ω' fun v hv => hl v (lt_of_le_of_lt hv hcM),
      rankA_congr seed h c ω ω' fun v hv => hl v (hv.trans hcM)]
  have hA : ∀ ω ω' : Marks d, (∀ v ∈ Q, ω v = ω' v) → (ω ∈ A ↔ ω' ∈ A) := by
    intro ω ω' hω
    exact and_congr (hrank ω ω' hω)
      (exists_congr fun t => and_congr_right fun ht => hcond t ht ω ω' (hlow ω ω' hω))
  have hX : ∀ ω ω' : Marks d, (∀ v ∈ Q, ω v = ω' v) → X ω = X ω' := by
    intro ω ω' hω
    refine Finset.sum_congr rfl fun t ht => ?_
    have h1 : pos ω (tgt t) = pos ω' (tgt t) := htgt t ht ω ω' fun v hv hvP =>
      hω v (Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hv, hvP⟩)
    have h2 : pos ω c = pos ω' c :=
      pos_congr _ _ _ fun v hv => hlow ω ω' hω v (lt_of_le_of_lt hv hcM)
    simp only [propext (hcond t ht ω ω' (hlow ω ω' hω)), h1, h2]
  set S : (P → Mark d) → Site d :=
    fun p => ∑ j, (p ⟨pth c n w j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩).1 with hS
  have hsub : {ω : Marks d | (Alive seed h ω c ∧ rankA seed h ω c = i) ∧
        ∃ t ∈ T, cond t ω ∧ pos ω (tgt t) = pos ω (descIx c n w)} ⊆
      {ω | ω ∈ A ∧ S (fun v => ω v.1) = X ω} := by
    rintro ω ⟨h1, t, ht, h2, h3⟩
    refine ⟨⟨h1, t, ht, h2⟩, ?_⟩
    have hXt : X ω = pos ω (tgt t) - pos ω c := by
      simp only [hXdef]
      rw [Finset.sum_eq_single_of_mem t ht, ite_eq_left h2]
      intro t' ht' hne
      exact ite_eq_right fun h' => hne (huniq ω t' ht' t ht h' h2)
    rw [hXt, h3, pos_descIx ω c n w hw, add_sub_cancel_left]
  refine (measure_mono hsub).trans ((indep_bound lam r Q P Finset.sdiff_disjoint A hA X hX S b
    hb).trans ?_)
  exact mul_le_mul_right (measure_mono fun ω hω => hω.1) b

/-- The vertices `c` of one rank exclude each other. -/
private lemma sum_vertex (lam r : ℝ) (seed : Bool) (h : ℕ∞) (i : ℕ) (E : ℕ → Set (Marks d))
    (b : ℝ≥0∞)
    (hE : ∀ c, marksLaw d lam r 1 (E c) ≤
      b * marksLaw d lam r 1 {ω | Alive seed h ω c ∧ rankA seed h ω c = i}) :
    marksLaw d lam r 1 (⋃ c, E c) ≤ b := by
  set R : ℕ → Set (Marks d) := fun c => {ω | Alive seed h ω c ∧ rankA seed h ω c = i} with hR
  have hm : ∀ c, MeasurableSet (R c) := by
    intro c
    refine meas_of_dep (Finset.range (c + 1)) _ fun ω ω' hω => ?_
    have hv : ∀ v ≤ c, ω v = ω' v := fun v hv => hω v (Finset.mem_range.2 (by omega))
    simp only [hR, Set.mem_ofPred_eq]
    rw [alive_congr seed h c ω ω' hv, rankA_congr seed h c ω ω' fun v h' => hv v h'.le]
  have hdis : Pairwise (Function.onFun Disjoint R) := by
    intro c c' hne
    exact Set.disjoint_left.2 fun ω h1 h2 =>
      hne (rankA_inj seed h ω h1.1 h2.1 (h1.2.trans h2.2.symm))
  have h1 : ∑' c, marksLaw d lam r 1 (R c) ≤ 1 := by
    rw [← measure_iUnion hdis hm]
    exact prob_le_one
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hE).trans ?_)
  rw [ENNReal.tsum_mul_left]
  exact (mul_le_mul_right h1 b).trans_eq (mul_one b)

private lemma sum_le_card (μ : Measure (Marks d)) (m : ℕ) (E : ℕ → Set (Marks d)) (b : ℝ≥0∞)
    (hE : ∀ i < m, μ (E i) ≤ b) : μ (⋃ i ∈ Finset.range m, E i) ≤ m * b := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ b fun i hi => hE i (Finset.mem_range.1 hi)).trans_eq ?_
  rw [Finset.card_range, nsmul_eq_mul]

/-! ## The union bound -/

private lemma bad_le (lam r : ℝ) (seed : Bool) (h N : ℕ) (h2 : 2 ∣ h) (hcov : CutCoverStmt)
    (b : ℝ≥0∞)
    (hb : ∀ c, ∀ w < 2 ^ (h / 2), ∀ x : Site d,
      marksLaw d lam r 1 {ω | ∑ j, (ω (pth c (h / 2) w j)).1 = x} ≤ b) :
    marksLaw d lam r 1 {ω | BadPair seed h N ω} ≤ (N ^ 2 * 2 ^ (h + 1) : ℕ) * b := by
  classical
  set n := h / 2 with hn
  set μ := marksLaw d lam r 1 with hμ
  set R : ℕ → ℕ → Marks d → Prop :=
    fun c i ω => Alive seed h ω c ∧ rankA seed h ω c = i with hR
  set E1 : ℕ → ℕ → ℕ → ℕ → Set (Marks d) := fun i w i' c =>
    {ω | R c i ω ∧ ∃ t ∈ Finset.range (2 ^ (gen c + 1) - 1),
      R t i' ω ∧ pos ω t = pos ω (descIx c n w)} with hE1
  set E2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Set (Marks d) := fun i w i' m w' c =>
    {ω | R c i ω ∧ ∃ t ∈ (Finset.range (2 ^ (gen c + 1) - 1)).filter
        (fun t => t ≠ c ∧ gen t = gen c),
      R t i' ω ∧ pos ω (descIx t m w') = pos ω (descIx c n w)} with hE2
  have hsub : {ω : Marks d | BadPair seed h N ω} ⊆
      ⋃ i ∈ Finset.range N, ⋃ w ∈ Finset.range (2 ^ n),
        (⋃ i' ∈ Finset.range N, ⋃ c, E1 i w i' c) ∪
          (⋃ i' ∈ Finset.range N, ⋃ m ∈ Finset.range (n + 1), ⋃ w' ∈ Finset.range (2 ^ m),
            ⋃ c, E2 i w i' m w' c) := by
    intro ω hω
    obtain ⟨c, hc, hcN, w, hw, hcase⟩ := hcov d seed h N ω h2 hω
    rw [← hn] at hw hcase
    simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range, exists_prop]
    refine ⟨_, hcN, w, hw, ?_⟩
    rcases hcase with ⟨j, hj, hjN, hg, hp⟩ | ⟨c', hne, hg, hc', hc'N, m, hm, w', hw', hp⟩
    · refine Or.inl ⟨_, hjN, c, ⟨hc, rfl⟩, j, ?_, ⟨hj, rfl⟩, hp⟩
      exact Finset.mem_range.2 ((gen_le_iff _ _).1 hg)
    · refine Or.inr ⟨_, hc'N, m, by omega, w', hw', c, ⟨hc, rfl⟩, c', ?_, ⟨hc', rfl⟩, hp⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 ((gen_le_iff _ _).1 hg.le), hne, hg⟩
  have hRc : ∀ (t i' c : ℕ), t < 2 ^ (gen c + 1) - 1 →
      ∀ ω ω' : Marks d, (∀ v < 2 ^ (gen c + 1) - 1, ω v = ω' v) → (R t i' ω ↔ R t i' ω') := by
    intro t i' c ht ω ω' hω
    simp only [hR]
    rw [alive_congr seed h t ω ω' fun v hv => hω v (lt_of_le_of_lt hv ht),
      rankA_congr seed h t ω ω' fun v hv => hω v (hv.trans ht)]
  have hRu : ∀ (ω : Marks d) (i' t t' : ℕ), R t i' ω → R t' i' ω → t = t' :=
    fun ω i' t t' h1 h2 => rankA_inj seed h ω h1.1 h2.1 (h1.2.trans h2.2.symm)
  have b1 : ∀ i i', ∀ w < 2 ^ n, μ (⋃ c, E1 i w i' c) ≤ b := by
    intro i i' w hw
    refine sum_vertex lam r seed h i _ b fun c => ?_
    refine one_vertex lam r seed h c n w hw i _ (fun t ω => R t i' ω) (fun t => t)
      (fun t ht => hRc t i' c (Finset.mem_range.1 ht))
      (fun ω t _ t' _ h1 h2 => hRu ω i' t t' h1 h2) (fun t ht ω ω' hω => ?_) b (hb c w hw)
    have hg : gen t ≤ gen c := (gen_le_iff _ _).2 (Finset.mem_range.1 ht)
    refine pos_congr _ _ _ fun v hv => ?_
    have hgv : gen v ≤ gen c := by
      have h1 := (gen_le_iff t (gen c)).1 hg
      exact (gen_le_iff _ _).2 (by omega)
    refine hω v ((gen_le_iff _ _).1 (by omega)) fun hm => ?_
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hm
    rw [← hj, gen_pth c n w hw] at hgv
    omega
  have b2 : ∀ i i', ∀ w < 2 ^ n, ∀ m < n + 1, ∀ w' < 2 ^ m, μ (⋃ c, E2 i w i' m w' c) ≤ b := by
    intro i i' w hw m hm w' hw'
    refine sum_vertex lam r seed h i _ b fun c => ?_
    refine one_vertex lam r seed h c n w hw i _ (fun t ω => R t i' ω) (fun t => descIx t m w')
      (fun t ht => hRc t i' c (Finset.mem_range.1 (Finset.mem_filter.1 ht).1))
      (fun ω t _ t' _ h1 h2 => hRu ω i' t t' h1 h2) (fun t ht ω ω' hω => ?_) b (hb c w hw)
    obtain ⟨-, hne, hg⟩ := Finset.mem_filter.1 ht
    rw [pos_descIx ω t m w' hw', pos_descIx ω' t m w' hw']
    congr 1
    · refine pos_congr _ _ _ fun v hv => ?_
      have hgv : gen v ≤ gen c := by
        have h1 := (gen_le_iff t (gen c)).1 hg.le
        exact (gen_le_iff _ _).2 (by omega)
      refine hω v ((gen_le_iff _ _).1 (by omega)) fun hmem => ?_
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hmem
      rw [← hj, gen_pth c n w hw] at hgv
      omega
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hgj := gen_pth t m w' hw' j
      have := j.isLt
      rw [hω (pth t m w' j) ((gen_le_iff _ _).1 (by omega)) fun hmem => ?_]
      obtain ⟨j', -, hj'⟩ := Finset.mem_image.1 hmem
      exact hne (descIx_inj t c _ _ _ _ hg (pth_lt_pow hw' j) (pth_lt_pow hw j') hj'.symm).2
  refine (measure_mono hsub).trans ?_
  have hsum : ∑ m ∈ Finset.range (n + 1), 2 ^ m + 1 = 2 ^ (n + 1) := by
    have : ∀ k : ℕ, ∑ m ∈ Finset.range k, 2 ^ m + 1 = 2 ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
    exact this _
  have hin : ∀ i < N, ∀ w < 2 ^ n,
      μ ((⋃ i' ∈ Finset.range N, ⋃ c, E1 i w i' c) ∪
          (⋃ i' ∈ Finset.range N, ⋃ m ∈ Finset.range (n + 1), ⋃ w' ∈ Finset.range (2 ^ m),
            ⋃ c, E2 i w i' m w' c)) ≤ (N * 2 ^ (n + 1) : ℕ) * b := by
    intro i _ w hw
    have c1 : μ (⋃ i' ∈ Finset.range N, ⋃ c, E1 i w i' c) ≤ N * b :=
      sum_le_card μ N _ b fun i' _ => b1 i i' w hw
    have c2 : μ (⋃ i' ∈ Finset.range N, ⋃ m ∈ Finset.range (n + 1),
        ⋃ w' ∈ Finset.range (2 ^ m), ⋃ c, E2 i w i' m w' c) ≤
          N * ((∑ m ∈ Finset.range (n + 1), 2 ^ m : ℕ) * b) := by
      refine sum_le_card μ N _ _ fun i' _ => (measure_biUnion_finset_le _ _).trans ?_
      rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun m hm => ?_
      exact sum_le_card μ (2 ^ m) _ b fun w' hw' => b2 i i' w hw m (Finset.mem_range.1 hm) w' hw'
    refine (measure_union_le _ _).trans ((add_le_add c1 c2).trans_eq ?_)
    rw [← hsum]
    push_cast
    ring
  refine (sum_le_card μ N _ _ fun i hi => sum_le_card μ (2 ^ n) _ _ (hin i hi)).trans_eq ?_
  have e : h + 1 = n + (n + 1) := by omega
  rw [e, pow_add 2 n]
  push_cast
  ring

theorem CutProbStmt_holds : CutProbStmt := by
  intro hpoint hcov lam _ k h _ h4 hh
  obtain ⟨C, hC, hpt⟩ := hpoint (h / 4)
  set e : ℕ := 2 * Bk k + (2 * k + 1) with he
  filter_upwards [eventually_ge_atTop (⌈C * 2 ^ (h + 1) * 2 ^ e⌉₊), eventually_ge_atTop 1]
    with d hd hd1 r seed
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  set β : ℝ := C / (d : ℝ) ^ (h / 4) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hb : ∀ c, ∀ w < 2 ^ (h / 2), ∀ x : Site d,
      marksLaw d lam r 1 {ω | ∑ j, (ω (pth c (h / 2) w j)).1 = x} ≤ ENNReal.ofReal β := by
    intro c w hw x
    have hmap := law_steps (d := d) lam r (h / 2) (pth c (h / 2) w) (pth_inj c (h / 2) w hw)
    have hm : Measurable fun (ω : Marks d) (j : Fin (h / 2)) => (ω (pth c (h / 2) w j)).1 :=
      Measurable.of_eval fun j => measurable_fst.comp (measurable_pi_apply _)
    have hset : marksLaw d lam r 1 {ω | ∑ j, (ω (pth c (h / 2) w j)).1 = x} =
        (Measure.pi fun _ : Fin (h / 2) => stepLaw d) {s | ∑ j, s j = x} := by
      rw [← hmap, Measure.map_apply hm (Set.to_countable _).measurableSet]
      rfl
    rw [hset, ← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hpt d hd1 (h / 2) (by omega) x)
  have hbad := bad_le lam r seed h ((2 * d) ^ Bk k) (by omega) hcov _ hb
  have hfin : ((((2 * d) ^ Bk k) ^ 2 * 2 ^ (h + 1) : ℕ) : ℝ) * β ≤ tauOf d ^ (2 * k + 1) := by
    have h1 : C * 2 ^ (h + 1) * 2 ^ e ≤ (d : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hd)
    have h3 : (d : ℝ) ^ (e + 1) ≤ (d : ℝ) ^ (h / 4) := by
      refine pow_le_pow_right₀ (by exact_mod_cast hd1) ?_
      simp only [he, Bk]
      omega
    have hBk : ((((2 * d) ^ Bk k) ^ 2 * 2 ^ (h + 1) : ℕ) : ℝ) * (2 * d : ℝ) ^ (2 * k + 1) =
        2 ^ (h + 1) * 2 ^ e * (d : ℝ) ^ e := by
      push_cast
      rw [← pow_mul, mul_comm (Bk k) 2, mul_right_comm, ← pow_add, ← he, mul_pow]
      ring
    have h4' : (0 : ℝ) < (2 * d : ℝ) ^ (2 * k + 1) := by positivity
    have h5 : tauOf d ^ (2 * k + 1) = 1 / (2 * d : ℝ) ^ (2 * k + 1) := by
      unfold tauOf
      rw [div_pow, one_pow]
    rw [h5, le_div_iff₀ h4', mul_right_comm, hBk, hβ, mul_div_assoc', div_le_one (by positivity)]
    calc 2 ^ (h + 1) * 2 ^ e * (d : ℝ) ^ e * C = (C * 2 ^ (h + 1) * 2 ^ e) * (d : ℝ) ^ e := by
          ring
      _ ≤ (d : ℝ) * (d : ℝ) ^ e := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (d : ℝ) ^ (e + 1) := (pow_succ' _ _).symm
      _ ≤ (d : ℝ) ^ (h / 4) := h3
  have hτ : 0 ≤ tauOf d ^ (2 * k + 1) := by unfold tauOf; positivity
  refine ENNReal.toReal_le_of_le_ofReal hτ (hbad.trans ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hfin

end ArwHighDim.Seeded
