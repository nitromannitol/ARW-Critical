/-
Facts on the branching tree of finitely many types read in the heap: generations, the two subtrees
of the root, types, measurability, the offspring law of one type and the splitting of the law of
the tree at its root.
-/
import HighDimSeeded.TailPieces

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

namespace GWTree

theorem gen_bounds (k : ℕ) : 2 ^ gen k ≤ k + 1 ∧ k + 1 < 2 ^ (gen k + 1) :=
  (Nat.log2_eq_iff (Nat.succ_ne_zero k)).1 rfl

theorem gen_eq (k n : ℕ) (h1 : 2 ^ n ≤ k + 1) (h2 : k + 1 < 2 ^ (n + 1)) : gen k = n :=
  (Nat.log2_eq_iff (Nat.succ_ne_zero k)).2 ⟨h1, h2⟩

theorem gen_child (p c : ℕ) (hc : c < 2) : gen (2 * p + 1 + c) = gen p + 1 := by
  have hb := gen_bounds p
  have h1 : 2 ^ (gen p + 1) = 2 * 2 ^ gen p := by rw [pow_succ]; ring
  have h2 : 2 ^ (gen p + 1 + 1) = 2 * 2 ^ (gen p + 1) := by rw [pow_succ]; ring
  exact gen_eq _ _ (by omega) (by omega)

theorem gen_subIx (w j : ℕ) (hw : w < 2) : gen (subIx w j) = gen j + 1 := by
  have hb := gen_bounds j
  have h1 : 2 ^ (gen j + 1) = 2 * 2 ^ gen j := by rw [pow_succ]; ring
  have h2 : 2 ^ (gen j + 1 + 1) = 2 * 2 ^ (gen j + 1) := by rw [pow_succ]; ring
  unfold subIx
  interval_cases w <;> exact gen_eq _ _ (by omega) (by omega)

theorem subIx_zero (w : ℕ) : subIx w 0 = w + 1 := by
  have : gen 0 = 0 := gen_eq 0 0 (by norm_num) (by norm_num)
  simp [subIx, this]

theorem subIx_child (w p c : ℕ) (hc : c < 2) :
    subIx w (2 * p + 1 + c) = 2 * subIx w p + 1 + c := by
  unfold subIx
  rw [gen_child p c hc, pow_succ]
  ring

theorem subIx_inj (w : ℕ) (hw : w < 2) : Function.Injective (subIx w) := by
  intro a b h
  have hg : gen a = gen b := by
    have := congrArg gen h
    rw [gen_subIx w a hw, gen_subIx w b hw] at this
    omega
  unfold subIx at h
  rw [hg] at h
  omega

theorem subIx_ne (j j' : ℕ) : subIx 0 j ≠ subIx 1 j' := by
  intro h
  have hg : gen j = gen j' := by
    have := congrArg gen h
    rw [gen_subIx 0 j (by omega), gen_subIx 1 j' (by omega)] at this
    omega
  have hb := gen_bounds j
  have hb' := gen_bounds j'
  have h1 : 2 ^ (gen j' + 1) = 2 * 2 ^ gen j' := by rw [pow_succ]; ring
  unfold subIx at h
  rw [hg] at h hb
  omega

theorem subIx_ne_zero (w j : ℕ) : subIx w j ≠ 0 := by
  unfold subIx
  have : 0 < (w + 1) * 2 ^ gen j := by positivity
  omega

/-- A vertex of the heap is the root or lies in one of the two subtrees. -/
def splitFun : Unit ⊕ (ℕ ⊕ ℕ) → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (subIx 0) (subIx 1))

theorem splitFun_injective : Function.Injective splitFun := by
  rintro (⟨⟩ | a | a) (⟨⟩ | b | b) h <;> simp only [splitFun, Sum.elim_inl, Sum.elim_inr] at h
  · rfl
  · exact (subIx_ne_zero 0 b h.symm).elim
  · exact (subIx_ne_zero 1 b h.symm).elim
  · exact (subIx_ne_zero 0 a h).elim
  · rw [subIx_inj 0 (by omega) h]
  · exact (subIx_ne a b h).elim
  · exact (subIx_ne_zero 1 a h).elim
  · exact (subIx_ne b a h.symm).elim
  · rw [subIx_inj 1 (by omega) h]

theorem splitFun_surjective : Function.Surjective splitFun := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨Sum.inl (), rfl⟩
  have hb := gen_bounds k
  obtain ⟨n, hn⟩ : ∃ n, gen k = n + 1 := by
    refine Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero fun h0 => ?_)
    rw [h0] at hb
    norm_num at hb
    omega
  rw [hn] at hb
  have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have h2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [pow_succ]; ring
  rcases lt_or_ge (k + 1) (3 * 2 ^ n) with h | h
  · refine ⟨Sum.inr (Sum.inl (k - 2 ^ n)), ?_⟩
    have hg : gen (k - 2 ^ n) = n := gen_eq _ _ (by omega) (by omega)
    simp only [splitFun, Sum.elim_inr, Sum.elim_inl, subIx, hg]
    omega
  · refine ⟨Sum.inr (Sum.inr (k - 2 * 2 ^ n)), ?_⟩
    have hg : gen (k - 2 * 2 ^ n) = n := gen_eq _ _ (by omega) (by omega)
    simp only [splitFun, Sum.elim_inr, subIx, hg]
    omega

noncomputable def splitEquiv : Unit ⊕ (ℕ ⊕ ℕ) ≃ ℕ :=
  Equiv.ofBijective splitFun ⟨splitFun_injective, splitFun_surjective⟩

theorem splitEquiv_apply (x : Unit ⊕ (ℕ ⊕ ℕ)) : splitEquiv x = splitFun x := rfl

/-! ## The types along the tree -/

theorem gwType_of_ne_zero {S : Type} (t : S) (ξ : ℕ → S → Off S) (k : ℕ) (hk : k ≠ 0) :
    gwType t ξ k = (gwType t ξ (parent k)).bind fun u =>
      if childNo k = 0 then (ξ (parent k) u).1 else (ξ (parent k) u).2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [gwType]

theorem gwType_zero {S : Type} (t : S) (ξ : ℕ → S → Off S) : gwType t ξ 0 = some t := by
  rw [gwType]

/-- The type of the child `w` of the root. -/
def childOf {S : Type} (w : ℕ) (c : Off S) : Option S := if w = 0 then c.1 else c.2

theorem gwType_subIx {S : Type} (t : S) (ξ : ℕ → S → Off S) (w : ℕ) (hw : w < 2) (j : ℕ) :
    gwType t ξ (subIx w j) =
      (childOf w (ξ 0 t)).bind fun s => gwType s (fun i => ξ (subIx w i)) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hp : parent (w + 1) = 0 := by unfold parent; omega
      have hc : childNo (w + 1) = w := by unfold childNo; omega
      rw [subIx_zero, gwType_of_ne_zero t ξ (w + 1) (by omega), hp, hc, gwType_zero]
      simp only [Option.bind_some, gwType_zero, Option.bind_fun_some]
      rfl
    · obtain ⟨p, c, hc, rfl⟩ : ∃ p c, c < 2 ∧ j = 2 * p + 1 + c :=
        ⟨parent j, childNo j, Nat.mod_lt _ two_pos, by unfold parent childNo; omega⟩
      have hp : ∀ q, parent (2 * q + 1 + c) = q := fun q => by unfold parent; omega
      have hn : ∀ q, childNo (2 * q + 1 + c) = c := fun q => by unfold childNo; omega
      rw [subIx_child w p c hc, gwType_of_ne_zero t ξ _ (by omega), hp, hn,
        ih p (by omega), Option.bind_assoc]
      congr 1
      funext s
      rw [gwType_of_ne_zero s _ (2 * p + 1 + c) (by omega), hp, hn]

/-! ## Measurability -/

instance (S : Type) [Finite S] : Finite (Off S) :=
  inferInstanceAs (Finite (Option S × Option S))

instance (S : Type) : MeasurableSingletonClass (Off S) := ⟨fun _ => trivial⟩

theorem measurable_gwType {S : Type} [Finite S] [MeasurableSpace (Option S)]
    [MeasurableSingletonClass (Option S)] (t : S) (k : ℕ) :
    Measurable fun ξ : ℕ → S → Off S => gwType t ξ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [gwType_zero]
      exact measurable_const
    · have hk0 : k ≠ 0 := by omega
      simp only [gwType_of_ne_zero t _ k hk0]
      have hlt : parent k < k := by unfold parent; omega
      have hg : Measurable fun p : Option S × (S → Off S) =>
          p.1.bind fun u => if childNo k = 0 then (p.2 u).1 else (p.2 u).2 :=
        measurable_of_countable _
      exact hg.comp ((ih _ hlt).prodMk (measurable_pi_apply (parent k)))

theorem measurable_gwType_comp {S : Type} [Finite S] {β : Type} [MeasurableSpace β] (t : S)
    (k : ℕ) (g : Option S → β) : Measurable fun ξ : ℕ → S → Off S => g (gwType t ξ k) := by
  let : MeasurableSpace (Option S) := ⊤
  have : MeasurableSingletonClass (Option S) := ⟨fun _ => trivial⟩
  exact (measurable_of_countable g).comp (measurable_gwType t k)

/-! ## The law splits at the root -/

/-- The law of the offspring of one type. -/
noncomputable def offOne {S : Type} [Fintype S] [DecidableEq S]
    (off : S → Option S × Option S → ℝ) (t : S) : Measure (Off S) :=
  ∑ c : Option S × Option S, ENNReal.ofReal (off t c) • Measure.dirac (α := Off S) c

theorem isProb_offOne {S : Type} [Fintype S] [DecidableEq S]
    {off : S → Option S × Option S → ℝ} (hoff : IsOff off) (t : S) :
    IsProbabilityMeasure (offOne off t) := by
  constructor
  unfold offOne
  rw [Measure.finsetSum_apply]
  have h1 : ∀ c : Option S × Option S,
      (ENNReal.ofReal (off t c) • Measure.dirac (α := Off S) c) Set.univ
        = ENNReal.ofReal (off t c) := fun c => by
    have h : Measure.dirac (α := Off S) c Set.univ = 1 :=
      Measure.dirac_apply_of_mem (Set.mem_univ _)
    exact (congrArg (ENNReal.ofReal (off t c) * ·) h).trans (mul_one _)
  refine (Finset.sum_congr rfl fun c _ => h1 c).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => hoff.1 t c), hoff.2 t, ENNReal.ofReal_one]

/-- Gluing a root and two trees. -/
noncomputable def glue {S : Type} (p : (S → Off S) × (ℕ → S → Off S) × (ℕ → S → Off S)) :
    ℕ → S → Off S :=
  fun k => Sum.elim (fun _ => p.1) (Sum.elim p.2.1 p.2.2) (splitEquiv.symm k)

theorem glue_splitFun {S : Type} (p : (S → Off S) × (ℕ → S → Off S) × (ℕ → S → Off S))
    (x : Unit ⊕ (ℕ ⊕ ℕ)) :
    glue p (splitFun x) = Sum.elim (fun _ => p.1) (Sum.elim p.2.1 p.2.2) x := by
  unfold glue
  rw [← splitEquiv_apply, Equiv.symm_apply_apply]

theorem glue_zero {S : Type} (p : (S → Off S) × (ℕ → S → Off S) × (ℕ → S → Off S)) :
    glue p 0 = p.1 := glue_splitFun p (Sum.inl ())

theorem glue_left {S : Type} (p : (S → Off S) × (ℕ → S → Off S) × (ℕ → S → Off S)) :
    (fun i => glue p (subIx 0 i)) = p.2.1 :=
  funext fun i => glue_splitFun p (Sum.inr (Sum.inl i))

theorem glue_right {S : Type} (p : (S → Off S) × (ℕ → S → Off S) × (ℕ → S → Off S)) :
    (fun i => glue p (subIx 1 i)) = p.2.2 :=
  funext fun i => glue_splitFun p (Sum.inr (Sum.inr i))

theorem measurable_glue {S : Type} : Measurable (glue (S := S)) := by
  refine Measurable.of_eval fun k => ?_
  unfold glue
  rcases splitEquiv.symm k with ⟨⟩ | i | i
  · exact measurable_fst
  · exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  · exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)

theorem map_glue {S : Type} (μ : Measure (S → Off S)) [IsProbabilityMeasure μ] :
    (μ.prod ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => μ))).map
      glue = Measure.infinitePi fun _ : ℕ => μ := by
  classical
  refine Measure.eq_infinitePi _ fun s T hT => ?_
  rw [Measure.map_apply measurable_glue (.pi s.countable_toSet fun i _ => hT i)]
  let u : Finset (Unit ⊕ (ℕ ⊕ ℕ)) := s.map splitEquiv.symm.toEmbedding
  have hu : ∀ x, x ∈ u ↔ splitFun x ∈ s := fun x => by
    simp only [u, Finset.mem_map_equiv, Equiv.symm_symm, splitEquiv_apply]
  have hpre : glue ⁻¹' ((s : Set ℕ).pi T) =
      {a : S → Off S | ∀ x ∈ u.toLeft, a ∈ T (splitFun (Sum.inl x))} ×ˢ
        (((u.toRight.toLeft : Set ℕ).pi fun i => T (splitFun (Sum.inr (Sum.inl i)))) ×ˢ
          ((u.toRight.toRight : Set ℕ).pi fun i => T (splitFun (Sum.inr (Sum.inr i))))) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_ofPred_eq,
      Finset.mem_toLeft, Finset.mem_toRight, hu]
    constructor
    · intro h
      refine ⟨fun x hx => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · have := h _ hx
        rwa [glue_splitFun] at this
      · have := h _ hi
        rwa [glue_splitFun] at this
      · have := h _ hi
        rwa [glue_splitFun] at this
    · rintro ⟨h0, h1, h2⟩ k hk
      obtain ⟨x, rfl⟩ := splitFun_surjective k
      rw [glue_splitFun]
      rcases x with x | i | i
      · exact h0 x hk
      · exact h1 i hk
      · exact h2 i hk
  have hroot : μ {a : S → Off S | ∀ x ∈ u.toLeft, a ∈ T (splitFun (Sum.inl x))} =
      ∏ x ∈ u.toLeft, μ (T (splitFun (Sum.inl x))) := by
    rcases Finset.eq_empty_or_nonempty u.toLeft with h | ⟨x, hx⟩
    · simp [h]
    · have h : u.toLeft = {()} := by
        ext y
        simp only [Finset.mem_singleton, iff_true]
        exact hx
      rw [h, Finset.prod_singleton]
      congr 1
      ext a
      exact ⟨fun H => H () (Finset.mem_singleton_self _), fun H _ _ => H⟩
  have hprod : ∏ i ∈ s, μ (T i) = ∏ x ∈ u, μ (T (splitFun x)) := by
    simp only [u, Finset.prod_map, Equiv.coe_toEmbedding, ← splitEquiv_apply,
      Equiv.apply_symm_apply]
  rw [hpre, Measure.prod_prod, Measure.prod_prod, hroot,
    Measure.infinitePi_pi _ (fun i _ => hT _), Measure.infinitePi_pi _ (fun i _ => hT _), hprod,
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight,
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight u.toRight]

/-! ## Generations of the tree -/

theorem mem_genSet (k n : ℕ) : k ∈ genSet n ↔ gen k = n := by
  have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have h2 : 0 < 2 ^ n := by positivity
  unfold genSet
  rw [Finset.mem_Ico]
  constructor
  · intro h
    exact gen_eq _ _ (by omega) (by omega)
  · rintro rfl
    have hb := gen_bounds k
    omega

theorem genSet_succ (n : ℕ) :
    genSet (n + 1) = (genSet n).image (subIx 0) ∪ (genSet n).image (subIx 1) := by
  ext k
  simp only [Finset.mem_union, Finset.mem_image, mem_genSet]
  constructor
  · intro hk
    obtain ⟨(_ | j | j), rfl⟩ := splitFun_surjective k
    · simp only [splitFun, Sum.elim_inl] at hk
      rw [gen_eq 0 0 (by norm_num) (by norm_num)] at hk
      omega
    · simp only [splitFun, Sum.elim_inr, Sum.elim_inl] at hk ⊢
      rw [gen_subIx 0 j (by omega)] at hk
      exact Or.inl ⟨j, by omega, rfl⟩
    · simp only [splitFun, Sum.elim_inr] at hk ⊢
      rw [gen_subIx 1 j (by omega)] at hk
      exact Or.inr ⟨j, by omega, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · rw [gen_subIx 0 j (by omega), hj]
    · rw [gen_subIx 1 j (by omega), hj]

end GWTree

end ArwHighDim.Seeded
