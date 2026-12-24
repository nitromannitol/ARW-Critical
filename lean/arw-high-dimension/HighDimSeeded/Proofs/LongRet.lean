/-
Returns along paths of length at least six (l.263).

A first release which does not come back through at most three sites gives, on the tree of the
walk from the state with the particle held, either a return of generation at least six, or a return
of generation four disturbed by a vertex off its path: that vertex has a step of its own, so the
coincidence of positions costs one more power of `1 / D`.
-/
import HighDimSeeded.Proofs.Shared.Parity
import HighDimSeeded.Proofs.Shared.RetReduce
import HighDimSeeded.Proofs.Shared.Index
import HighDimSeeded.Proofs.Shared.OExplore
import ArwPoint.CapStab

set_option autoImplicit false

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwThreshold ArwPoint
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace LongRet

open Index (gen_zero parent_le below_self below_le below_child below_trans below_zero alive_below)
open OExplore (nbr_zero_injective)

variable {d : ℕ}

private instance (lam r p : ℝ) : IsProbabilityMeasure (marksLaw d lam r p) := by
  unfold marksLaw
  infer_instance

/-! ## The binary tree -/

private lemma lt_of_gen_four {k : ℕ} (h : gen k = 4) : k < 31 := by
  have h5 : Nat.log2 (k + 1) < 5 := by unfold gen at h; omega
  rw [Nat.log2_lt (by omega)] at h5
  omega

/-! ## Positions -/

private lemma pos_succ (ω : Marks d) {k : ℕ} (hk : k ≠ 0) :
    pos ω k = pos ω (parent k) + (ω k).1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [pos]

private lemma pos_zero (ω : Marks d) : pos ω 0 = 0 := by rw [pos]

/-- Changing the mark of `j` moves only the vertices below `j`. -/
private lemma pos_update (ω : Marks d) (j : ℕ) (m : Mark d) :
    ∀ k, ¬Below j k → pos (Function.update ω j m) k = pos ω k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro h
    by_cases hk : k = 0
    · rw [hk, pos_zero, pos_zero]
    have hjk : k ≠ j := fun e => h (e ▸ below_self k)
    rw [pos_succ _ hk, pos_succ ω hk, Function.update_of_ne hjk,
      ih (parent k) (by unfold parent; omega) fun hb => h (below_child hk hb)]

private lemma measurable_pos : ∀ k, Measurable fun ω : Marks d => pos ω k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k = 0
    · simp only [hk, pos_zero]; exact measurable_const
    simp only [pos_succ _ hk]
    exact (ih (parent k) (by unfold parent; omega)).add
      (measurable_fst.comp (measurable_pi_apply k))

/-! ## The law of the steps -/

private lemma stepLaw_singleton (hd : 0 < d) (x : Site d) :
    stepLaw d {x} ≤ ENNReal.ofReal (tauOf d) := by
  have h2 : (0 : ℝ) < 2 * d := by positivity
  have e : ENNReal.ofReal (tauOf d) = ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [tauOf, one_div, ENNReal.ofReal_inv_of_pos h2, ← ENNReal.ofReal_natCast]
    push_cast
    rfl
  rw [e, stepLaw, ite_eq_left hd, Measure.smul_apply, smul_eq_mul]
  refine mul_le_of_le_one_right zero_le ?_
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.dirac_apply' _ (measurableSet_singleton x)]
  classical
  simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
  rw [Finset.sum_boole]
  have : (Finset.univ.filter fun e : Fin d × Bool => nbr (0 : Site d) e = x).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => nbr_zero_injective ?_
    rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2]
  exact_mod_cast this

private lemma ae_step (hd : 0 < d) : ∀ᵐ x ∂stepLaw d, x ∈ Set.range (nbr (0 : Site d)) := by
  have hS : MeasurableSet (Set.range (nbr (0 : Site d))) := (Set.countable_range _).measurableSet
  rw [ae_iff]
  change stepLaw d (Set.range (nbr (0 : Site d)))ᶜ = 0
  rw [stepLaw, ite_eq_left hd, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  simp [Measure.dirac_apply' _ hS.compl]

private lemma ae_unit (hd : 0 < d) (lam r p : ℝ) :
    ∀ᵐ ω ∂marksLaw d lam r p, ∀ n, (ω n).1 ∈ Set.range (nbr (0 : Site d)) := by
  rw [ae_all_iff]
  intro n
  have h : ∀ᵐ m ∂markLaw d lam r p, m.1 ∈ Set.range (nbr (0 : Site d)) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_step hd)
  have e : (marksLaw d lam r p).map (fun ω => ω n) = markLaw d lam r p :=
    Measure.infinitePi_map_eval _ n
  rw [← e] at h
  exact ae_of_ae_map (measurable_pi_apply n).aemeasurable h

/-- Redrawing one coordinate of an i.i.d. family does not change its law. -/
private lemma map_update_prod {α : Type} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (j : ℕ) :
    ((Measure.infinitePi fun _ : ℕ => ν).prod ν).map (fun z => Function.update z.1 j z.2)
      = Measure.infinitePi fun _ : ℕ => ν := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hm : Measurable fun z : (ℕ → α) × α => Function.update z.1 j z.2 := measurable_update'
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  by_cases hj : j ∈ s
  · have e : (fun z : (ℕ → α) × α => Function.update z.1 j z.2) ⁻¹' Set.pi s t
        = Set.pi (s.erase j : Set ℕ) t ×ˢ t j := by
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, ?_⟩
        · simpa [Function.update_of_ne hi.1] using h i hi.2
        · simpa using h j hj
      · rintro ⟨h1, h2⟩ i hi
        by_cases hij : i = j
        · subst hij; simpa using h2
        · rw [Function.update_of_ne hij]; exact h1 i ⟨hij, hi⟩
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i,
      Finset.prod_erase_mul s (fun i => ν (t i)) hj]
  · have e : (fun z : (ℕ → α) × α => Function.update z.1 j z.2) ⁻¹' Set.pi s t
        = Set.pi (s : Set ℕ) t ×ˢ Set.univ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
        and_true]
      refine forall₂_congr fun i hi => ?_
      rw [Function.update_of_ne fun h : i = j => hj (h ▸ hi)]
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i, measure_univ, mul_one]

/-- A vertex off the paths to `k` and `i` meets `i` with probability at most `1 / D`. -/
private lemma cross_bound (hd : 0 < d) (lam r p : ℝ) {i j k : ℕ} (hj : j ≠ 0)
    (hk : ¬Below j k) (hi : ¬Below j i) :
    marksLaw d lam r p {ω | pos ω k = 0 ∧ pos ω j = pos ω i}
      ≤ ENNReal.ofReal (tauOf d) * marksLaw d lam r p {ω | pos ω k = 0} := by
  set F : Set (Marks d) := {ω | pos ω k = 0 ∧ pos ω j = pos ω i} with hF
  have hA : MeasurableSet {ω : Marks d | pos ω k = 0} :=
    measurable_pos k (measurableSet_singleton 0)
  have hFm : MeasurableSet F :=
    hA.inter (measurableSet_eq_fun (measurable_pos j) (measurable_pos i))
  have hm : Measurable fun z : Marks d × Mark d => Function.update z.1 j z.2 := measurable_update'
  have e : marksLaw d lam r p F = ((marksLaw d lam r p).prod (markLaw d lam r p))
      ((fun z => Function.update z.1 j z.2) ⁻¹' F) := by
    rw [← Measure.map_apply hm hFm]
    unfold marksLaw
    rw [map_update_prod]
  have hpj : ¬Below j (parent j) := by
    intro h
    have h1 := below_le h
    unfold parent at h1
    omega
  rw [e, Measure.prod_apply (hm hFm), ← lintegral_indicator_const hA]
  refine lintegral_mono fun ω => ?_
  have hsub : Prod.mk ω ⁻¹' ((fun z : Marks d × Mark d => Function.update z.1 j z.2) ⁻¹' F)
      ⊆ {m | pos ω k = 0 ∧ m.1 = pos ω i - pos ω (parent j)} := by
    intro m hm'
    simp only [Set.mem_preimage, hF, Set.mem_ofPred_eq] at hm'
    rw [pos_update ω j m k hk, pos_update ω j m i hi, pos_succ _ hj,
      pos_update ω j m (parent j) hpj, Function.update_self] at hm'
    exact ⟨hm'.1, eq_sub_of_add_eq' hm'.2⟩
  refine (measure_mono hsub).trans ?_
  by_cases h0 : pos ω k = 0
  · rw [Set.indicator_of_mem (show ω ∈ {ω : Marks d | pos ω k = 0} from h0)]
    have e2 : {m : Mark d | pos ω k = 0 ∧ m.1 = pos ω i - pos ω (parent j)}
        = {pos ω i - pos ω (parent j)} ×ˢ Set.univ := by
      ext m
      simp [h0]
    rw [e2, markLaw, Measure.prod_prod, measure_univ, mul_one]
    exact stepLaw_singleton hd _
  · simp [h0]

/-- A vertex of generation four is at the start with probability `O(D^{-2})`. -/
private lemma four_bound (hPB : PointBoundStmt) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 0 < d → ∀ lam r p : ℝ, ∀ k, gen k = 4 →
      marksLaw d lam r p {ω | pos ω k = 0} ≤ ENNReal.ofReal (C * tauOf d ^ 2) := by
  obtain ⟨C, hC, h⟩ := hPB 2
  refine ⟨4 * C, by positivity, fun d hd lam r p k hk => ?_⟩
  let g : Fin 4 → ℕ := fun m => parent^[m.val] k
  have hg : Function.Injective g := by
    intro a b hab
    have h1 := congrArg gen hab
    simp only [g] at h1
    rw [Index.gen_iterate _ _, Index.gen_iterate _ _] at h1
    exact Fin.ext (by omega)
  have hind : iIndepFun (fun (n : ℕ) (ω : Marks d) => (ω n).1) (marksLaw d lam r p) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => markLaw d lam r p)
      (X := fun _ (m : Mark d) => m.1) fun _ => measurable_fst
  have hmeas : ∀ n : ℕ, Measurable fun ω : Marks d => (ω n).1 := fun n =>
    measurable_fst.comp (measurable_pi_apply n)
  have hlaw : (marksLaw d lam r p).map (fun ω (m : Fin 4) => (ω (g m)).1)
      = Measure.pi fun _ : Fin 4 => stepLaw d := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun m => (hmeas (g m)).aemeasurable).1
      (hind.precomp hg)]
    congr 1
    funext m
    have e1 : (marksLaw d lam r p).map (fun ω => ω (g m)) = markLaw d lam r p :=
      Measure.infinitePi_map_eval _ _
    have e2 : (markLaw d lam r p).map Prod.fst = stepLaw d := by
      rw [markLaw, Measure.map_fst_prod, measure_univ, one_smul]
    rw [← e2, ← e1, Measure.map_map measurable_fst (measurable_pi_apply _)]
    rfl
  have hsum : ∀ ω : Marks d, pos ω k = ∑ m : Fin 4, (ω (g m)).1 := by
    intro ω
    have hne : ∀ m, m < 4 → parent^[m] k ≠ 0 := by
      intro m hm e
      have h1 := Index.gen_iterate m k
      rw [e, gen_zero] at h1
      omega
    have h4 : parent^[4] k = 0 := Index.gen_eq_zero.1 (by rw [Index.gen_iterate 4 k, hk])
    have step : ∀ m, m < 4 → pos ω (parent^[m] k)
        = pos ω (parent^[m + 1] k) + (ω (parent^[m] k)).1 := by
      intro m hm
      rw [Function.iterate_succ_apply']
      exact pos_succ ω (hne m hm)
    have s0 := step 0 (by omega)
    have s1 := step 1 (by omega)
    have s2 := step 2 (by omega)
    have s3 := step 3 (by omega)
    rw [h4, pos_zero] at s3
    rw [Fin.sum_univ_four]
    change pos ω (parent^[0] k) = (ω (parent^[0] k)).1 + (ω (parent^[1] k)).1
      + (ω (parent^[2] k)).1 + (ω (parent^[3] k)).1
    rw [s0, s1, s2, s3]
    abel
  have hb := h d hd 4 (by norm_num) 0
  have hE : MeasurableSet {e : Fin 4 → Site d | ∑ i, e i = 0} :=
    (Set.to_countable _).measurableSet
  have hpre : {ω : Marks d | pos ω k = 0}
      = (fun ω (m : Fin 4) => (ω (g m)).1) ⁻¹' {e | ∑ i, e i = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hsum]
  rw [hpre, ← Measure.map_apply (Measurable.of_eval fun m => hmeas (g m)) hE, hlaw,
    ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (hb.trans (le_of_eq ?_))
  unfold tauOf
  have : (d : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- A return of generation four with a vertex off its path at the position of an ancestor. -/
private def Cross (ω : Marks d) : Prop :=
  ∃ k j i : ℕ, gen k = 4 ∧ j < k ∧ j ≠ 0 ∧ ¬Below j k ∧ Below i k ∧ pos ω k = 0 ∧
    pos ω j = pos ω i

private lemma measurableSet_cross : MeasurableSet {ω : Marks d | Cross ω} := by
  unfold Cross
  simp only [Set.ofPred_exists]
  refine .iUnion fun k => .iUnion fun j => .iUnion fun i => ?_
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ?_))))
  exact (measurable_pos k (measurableSet_singleton 0)).inter
    (measurableSet_eq_fun (measurable_pos j) (measurable_pos i))

private lemma cross_total (hPB : PointBoundStmt) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 0 < d → ∀ lam r p : ℝ,
      marksLaw d lam r p {ω | Cross ω} ≤ ENNReal.ofReal (C * tauOf d ^ 3) := by
  obtain ⟨C, hC, h4⟩ := four_bound hPB
  refine ⟨31 * 31 * 31 * C, by positivity, fun d hd lam r p => ?_⟩
  have ht : 0 ≤ tauOf d := by unfold tauOf; positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 31 := ⟨31, rfl⟩
  let T : Finset (ℕ × ℕ × ℕ) := ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter
    fun t => gen t.1 = 4 ∧ t.2.1 ≠ 0 ∧ ¬Below t.2.1 t.1 ∧ Below t.2.2 t.1)
  have hsub : {ω : Marks d | Cross ω}
      ⊆ ⋃ t ∈ T, {ω | pos ω t.1 = 0 ∧ pos ω t.2.1 = pos ω t.2.2} := by
    rintro ω ⟨k, j, i, hk, hjk, hj, hnb, hib, h0, he⟩
    have hk31 := lt_of_gen_four hk
    have hik := below_le hib
    refine Set.mem_iUnion₂.2 ⟨(k, j, i), ?_, h0, he⟩
    refine Finset.mem_filter.2 ⟨?_, hk, hj, hnb, hib⟩
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  have hterm : ∀ t ∈ T, marksLaw d lam r p {ω | pos ω t.1 = 0 ∧ pos ω t.2.1 = pos ω t.2.2}
      ≤ ENNReal.ofReal (C * tauOf d ^ 3) := by
    intro t ht'
    obtain ⟨-, hk, hj, hnb, hib⟩ := Finset.mem_filter.1 ht'
    refine (cross_bound hd lam r p hj hnb fun h => hnb (below_trans h hib)).trans ?_
    refine (mul_le_mul_right (h4 d hd lam r p _ hk) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul ht]
    congr 1
    ring
  have hcard : T.card ≤ N * N * N := by
    refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
    simp only [Finset.card_product, Finset.card_range, mul_assoc]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_left (Nat.cast_le.2 hcard) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [hN]
  push_cast
  ring

/-! ## The tree of the walk -/

/-- Without a sleeper at the root, the root has one child. -/
private lemma not_alive_two {ω : Marks d} (h0 : (ω 0).2.2.1 = false) : ¬Alive false ⊤ ω 2 := by
  intro h
  unfold Alive at h
  rw [data] at h
  simp only [show (2 : ℕ) ≠ 0 by omega, dite_false, Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 := h.2
  have hc : childNo 2 = 1 := rfl
  have hp : parent 2 = 0 := rfl
  have hold : (data false ⊤ ω 0).2 = false := by
    rw [data]
    dsimp only
    split_ifs with hn hs
    · obtain ⟨x, hx⟩ := hn
      obtain ⟨y, -, -⟩ := Finset.mem_map.1 hx
      exact absurd y.2 (by simp)
    all_goals first | rfl | exact h0
  rw [hc, hp, hold] at h2
  simp at h2

private lemma walkMarks_root (κ : KEnv d) (ω' : Marks d) :
    (walkMarks false κ ω' 0).2.2.1 = κ.1.1 0 := by
  simp [walkMarks, walkStep, show List.range 1 = [0] from rfl]

/-- A return which needs more than three sites is long, or is disturbed off its path. -/
private lemma long_or_cross (hseen : ReturnSeenGoal) (hvia : ReturnViaGoal) (hd : 0 < d)
    (v : Site d) (η : Site d → Option ℕ)
    (ξ : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) (ω' : Marks d) (hη : HeldState v η)
    (hinf : ∀ x, {i | ξ.1 x i ≠ none}.Infinite)
    (hunit : ∀ n, (walkMarks false (envFrom η v ξ) ω' n).1 ∈ Set.range (nbr (0 : Site d)))
    (hret : ∃ S : Set (Site d), RetFrom η ξ v S)
    (hshort : ¬∃ S : Finset (Site d), S.card ≤ 3 ∧ v ∉ S ∧ RetFrom η ξ v S) :
    (∃ k, 2 * 3 ≤ gen k ∧ Alive false ⊤ (walkMarks false (envFrom η v ξ) ω') k ∧
      pos (walkMarks false (envFrom η v ξ) ω') k = 0) ∨
      Cross (walkMarks false (envFrom η v ξ) ω') := by
  classical
  set ω := walkMarks false (envFrom η v ξ) ω' with hω
  obtain ⟨S, hS⟩ := hret
  have hex : ∃ k, k ≠ 0 ∧ Alive false ⊤ ω k ∧ pos ω k = 0 :=
    hseen d v η ξ ω' hd hη hinf S hS
  obtain ⟨hk0, hka, hkp⟩ := Nat.find_spec hex
  have hmin : ∀ i, i < Nat.find hex → i ≠ 0 → Alive false ⊤ ω i → pos ω i ≠ 0 :=
    fun i hi h0 ha hp => Nat.find_min hex hi ⟨h0, ha, hp⟩
  generalize Nat.find hex = k at hk0 hka hkp hmin
  by_cases h6 : 2 * 3 ≤ gen k
  · exact Or.inl ⟨k, h6, hka, hkp⟩
  by_cases hX : Cross ω
  · exact Or.inr hX
  exfalso
  have hg0 : gen k ≠ 0 := fun h => hk0 (Index.gen_eq_zero.1 h)
  have hroot : (ω 0).2.2.1 = false := by
    rw [hω, walkMarks_root]
    simp [envFrom, hη.1]
  have heven : (gen k : ZMod 2) = 0 := by
    rw [← Parity.sum_pos_eq_gen hunit k, hkp]
    simp
  have h24 : gen k = 2 ∨ gen k = 4 := by
    rw [ZMod.natCast_eq_zero_iff_even, Nat.even_iff] at heven
    omega
  have hvh : ∀ i j, Below i k → i ≠ k → j < k → Alive false ⊤ ω j → pos ω j = pos ω i →
      Below j k := by
    intro i j hib hik hjk hja hpos
    by_contra hnb
    have hj0 : j ≠ 0 := fun h => hnb (h ▸ below_zero k)
    have hik' : i < k := lt_of_le_of_ne (below_le hib) hik
    have hia := alive_below hka hib
    have hi0 : i ≠ 0 := by
      intro h
      rw [h, pos_zero] at hpos
      exact hmin j hjk hj0 hja hpos
    rcases h24 with h2 | h4
    · have hgi : gen i = 1 := by
        have h1 : gen i ≠ 0 := fun h => hi0 (Index.gen_eq_zero.1 h)
        have h2' : gen i ≠ gen k := by
          intro h
          have e := hib.2
          rw [h, Nat.sub_self] at e
          exact hik e.symm
        have := hib.1
        omega
      have hi12 : i = 1 ∨ i = 2 := by
        have h1 := Index.gen_parent_add_one hi0
        have h3 : parent i = 0 := Index.gen_eq_zero.1 (by omega)
        unfold parent at h3
        omega
      have hi1 : i = 1 := by
        rcases hi12 with h | h
        · exact h
        · exact absurd (h ▸ hia) (not_alive_two hroot)
      have hgj : (gen j : ZMod 2) = 1 := by
        rw [← Parity.sum_pos_eq_gen hunit j, hpos, Parity.sum_pos_eq_gen hunit i, hgi, Nat.cast_one]
      rw [ZMod.natCast_eq_one_iff_odd, Nat.odd_iff] at hgj
      have hjg : gen j ≤ gen k := by
        unfold gen
        rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
        exact Nat.log_mono_right (by omega)
      have hj1 : gen j = 1 := by omega
      have hj12 : j = 1 ∨ j = 2 := by
        have h1 := Index.gen_parent_add_one hj0
        have h3 : parent j = 0 := Index.gen_eq_zero.1 (by omega)
        unfold parent at h3
        omega
      rcases hj12 with h | h
      · exact hnb (by rw [h, ← hi1]; exact hib)
      · exact not_alive_two hroot (h ▸ hja)
    · exact hX ⟨k, j, i, h4, hjk, hj0, hnb, hib, hkp, hpos⟩
  have hR := hvia d v η ξ ω' hd hη hinf k hk0 hka hkp hvh
  set A : Finset ℕ := (Finset.range k).filter fun i => Below i k ∧ i ≠ 0 with hA
  refine hshort ⟨A.image fun i => v + pos ω i, ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    have hle : A.card ≤ (Finset.Ico 1 (gen k)).card := by
      refine Finset.card_le_card_of_injOn gen (fun i hi => ?_) fun a ha b hb hab => ?_
      · obtain ⟨hik, hib, hi0⟩ := Finset.mem_filter.1 hi
        have h1 : gen i ≠ 0 := fun h => hi0 (Index.gen_eq_zero.1 h)
        have h2 : gen i ≠ gen k := by
          intro h
          have e := hib.2
          rw [h, Nat.sub_self] at e
          exact (Finset.mem_range.1 hik).ne e.symm
        have := hib.1
        exact Finset.mem_coe.2 (Finset.mem_Ico.2 (by omega))
      · have h1 := (Finset.mem_filter.1 ha).2.1.2
        have h2 := (Finset.mem_filter.1 hb).2.1.2
        rw [← h1, ← h2, hab]
    rw [Nat.card_Ico] at hle
    omega
  · rw [Finset.mem_image]
    rintro ⟨i, hi, e⟩
    obtain ⟨hik, hib, hi0⟩ := Finset.mem_filter.1 hi
    exact hmin i (Finset.mem_range.1 hik) hi0 (alive_below hka hib) (by simpa using e)
  · have e : (A.image fun i => v + pos ω i : Set (Site d))
        = (fun i => v + pos ω i) '' {i | Below i k ∧ i ≠ k ∧ i ≠ 0} := by
      rw [Finset.coe_image]
      congr 1
      ext i
      simp only [hA, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1.ne, h3⟩
      · rintro ⟨h2, h1, h3⟩; exact ⟨lt_of_le_of_ne (below_le h2) h1, h2, h3⟩
    rw [e]
    exact hR

/-! ## Fresh stacks -/

private lemma ae_jumps (hd : 0 < d) {lam : ℝ} (hlam : 0 < lam) (p : ℝ) :
    ∀ᵐ ξ ∂stackLaw d lam p, ∀ x, {i | ξ.1 x i ≠ none}.Infinite := by
  have h : ∀ᵐ s ∂instrMeasure d lam, ∀ x, {j | s x j ≠ none}.Infinite :=
    ae_infinite_jumps (Nat.succ_le_of_lt hd) hlam
  have : IsProbabilityMeasure (instrLaw d lam) :=
    isProbabilityMeasure_instrLaw d lam (Nat.succ_le_of_lt hd) hlam
  have : IsProbabilityMeasure (instrMeasure d lam) := by
    unfold instrMeasure
    infer_instance
  exact Measure.quasiMeasurePreserving_fst.ae h

/-- From any state with `v` held, a return which needs more than three sites has probability
`O(D^{-3})`. -/
private lemma fresh_bound (hPB : PointBoundStmt) (hRF : ReturnFacts) (p : ℝ) (hp0 : 0 < p)
    (hp8 : p < 1 / 8) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (lam : ℝ), 0 < d → 0 < lam →
      ∀ (v : Site d) (η : Site d → Option ℕ), HeldState v η →
        stackLaw d lam p {ξ | (∃ S : Set (Site d), RetFrom η ξ v S) ∧
            ¬∃ S : Finset (Site d), S.card ≤ 3 ∧ v ∉ S ∧ RetFrom η ξ v S}
          ≤ ENNReal.ofReal (C * tauOf d ^ 3) := by
  obtain ⟨hseen, hvia, hlawG, hlong⟩ := hRF
  obtain ⟨C3, h3⟩ := hlong p hp0 hp8 3
  obtain ⟨C4, hC4, h4⟩ := cross_total hPB
  refine ⟨max C3 0 + C4, by positivity, fun d lam hd hlam v η hη => ?_⟩
  have ht : 0 ≤ tauOf d := by unfold tauOf; positivity
  have : IsProbabilityMeasure (instrLaw d lam) :=
    isProbabilityMeasure_instrLaw d lam (Nat.succ_le_of_lt hd) hlam
  have : IsProbabilityMeasure (stackLaw d lam p) := by unfold stackLaw; infer_instance
  set A : Set ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) :=
    {ξ | (∃ S : Set (Site d), RetFrom η ξ v S) ∧
      ¬∃ S : Finset (Site d), S.card ≤ 3 ∧ v ∉ S ∧ RetFrom η ξ v S} with hA
  set μ := (stackLaw d lam p).prod (marksLaw d lam 0 p) with hμ
  obtain ⟨hm, he⟩ := hlawG d lam p hd hlam ⟨hp0.le, by linarith⟩ v η
  set f := fun z : ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) × Marks d =>
    skel (walkMarks false (envFrom η v z.1) z.2) with hf
  have hpos : ∀ (ω : Marks d) k, pos (unskel (skel ω)) k = pos ω k := by
    intro ω k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k = 0
      · rw [hk, pos_zero, pos_zero]
      rw [pos_succ _ hk, pos_succ ω hk, ih (parent k) (by unfold parent; omega)]
      rfl
  have hskel : Measurable (skel : Marks d → ℕ → Site d × Bool) :=
    Measurable.of_eval fun k => (measurable_fst.comp (measurable_pi_apply k)).prodMk
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply k))))
  have hunskel : Measurable (unskel : (ℕ → Site d × Bool) → Marks d) :=
    Measurable.of_eval fun k => (measurable_fst.comp (measurable_pi_apply k)).prodMk
      (measurable_const.prodMk
        (measurable_const.prodMk (measurable_snd.comp (measurable_pi_apply k))))
  -- events of the steps may be computed on the marks
  have transfer : ∀ E : Set (ℕ → Site d × Bool), MeasurableSet E →
      μ (f ⁻¹' E) ≤ marksLaw d lam 0 p (skel ⁻¹' E) := by
    intro E hE
    refine (Measure.le_map_apply hm E).trans (le_of_eq ?_)
    rw [he, Measure.map_apply hskel hE]
  set U : Set (ℕ → Site d × Bool) := {σ | ∀ n, (σ n).1 ∈ Set.range (nbr (0 : Site d))} with hU
  have hUm : MeasurableSet U := by
    rw [hU, Set.ofPred_forall]
    exact .iInter fun n => (measurable_fst.comp (measurable_pi_apply n))
      (Set.countable_range (nbr (0 : Site d))).measurableSet
  set X : Set (ℕ → Site d × Bool) := {σ | Cross (unskel σ)} with hX
  have hXm : MeasurableSet X := hunskel measurableSet_cross
  have hcross : ∀ ω : Marks d, Cross (unskel (skel ω)) ↔ Cross ω := by
    intro ω
    simp only [Cross, hpos]
  have hU0 : μ (f ⁻¹' Uᶜ) = 0 := by
    refine le_antisymm ((transfer _ hUm.compl).trans (le_of_eq ?_)) zero_le
    exact ae_iff.1 (ae_unit hd lam 0 p)
  have hX4 : μ (f ⁻¹' X) ≤ ENNReal.ofReal (C4 * tauOf d ^ 3) := by
    refine (transfer X hXm).trans (le_of_eq_of_le ?_ (h4 d hd lam 0 p))
    congr 1
    ext ω
    exact hcross ω
  have hJ0 : μ {z | ¬∀ x, {i | z.1.1 x i ≠ none}.Infinite} = 0 :=
    ae_iff.1 (Measure.quasiMeasurePreserving_fst.ae (ae_jumps hd hlam p))
  have hL := h3 d lam hd hlam v η
  have hsub : A ×ˢ (Set.univ : Set (Marks d))
      ⊆ {z | ¬∀ x, {i | z.1.1 x i ≠ none}.Infinite} ∪ f ⁻¹' Uᶜ ∪
        {z | ∃ k, 2 * 3 ≤ gen k ∧ Alive false ⊤ (walkMarks false (envFrom η v z.1) z.2) k ∧
          pos (walkMarks false (envFrom η v z.1) z.2) k = 0} ∪ f ⁻¹' X := by
    rintro ⟨ξ, ω'⟩ ⟨⟨hret, hshort⟩, -⟩
    by_cases hinf : ∀ x, {i | ξ.1 x i ≠ none}.Infinite
    swap
    · exact Or.inl (Or.inl (Or.inl hinf))
    by_cases hunit : f (ξ, ω') ∈ U
    swap
    · exact Or.inl (Or.inl (Or.inr hunit))
    rcases long_or_cross hseen hvia hd v η ξ ω' hη hinf hunit hret hshort with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr ((hcross _).2 h)
  have e : stackLaw d lam p A = μ (A ×ˢ Set.univ) := by
    rw [hμ, Measure.prod_prod, measure_univ, mul_one]
  rw [e]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add hJ0.le hU0.le)) hL)) hX4).trans ?_
  rw [zero_add, zero_add, add_mul, ENNReal.ofReal_add (mul_nonneg (le_max_right _ _)
    (pow_nonneg ht 3)) (mul_nonneg hC4 (pow_nonneg ht 3))]
  exact add_le_add (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht 3))) le_rfl

/-! ## The visited sites -/

/-- The list of the weak stabilization gives the weak state, and is legal. -/
private lemma weak_list (hLeast : LeastWStmt) (v : Site d) (κ : KEnv d) :
    holdK nbr Set.univ {v} (δ₀ d) κ = runListK nbr (δ₀ d) κ (relList v κ 0) ∧
      LegalK nbr (δ₀ d) κ (relList v κ 0) := by
  classical
  rw [show relList v κ 0 = relExt {v} κ [] from rfl]
  unfold relExt
  split
  · rename_i h
    obtain ⟨hl, hs⟩ := h.choose_spec
    rw [List.nil_append]
    constructor
    · refine (hLeast (Site d) d nbr Set.univ {v} (δ₀ d) κ h.choose ?_ ?_).2.1
      · intro k hk
        exact ⟨Set.mem_univ _, by simpa using hl k hk⟩
      · intro x _
        simpa using hs x
    · intro k hk
      exact lt_of_le_of_lt (Nat.zero_le _) (by simpa using hl k hk)
  · rename_i h
    refine ⟨?_, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    unfold holdK
    rw [dite_eq_right]
    rintro ⟨l, hl, hs⟩
    refine h ⟨l, fun k hk => ?_, fun x => ?_⟩
    · simpa using (hl k hk).2
    · simpa using hs x (Set.mem_univ _)

/-- The sites held after the weak stabilization number at most `E R` on average. -/
private lemma sum_held (hLeast : LeastWStmt) (hMeas : MeasWStmt) (lam r p C : ℝ)
    (hR : ∫⁻ κ, ((RK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞) ∂lawK d lam r p ≤ ENNReal.ofReal C)
    (hC : 0 ≤ C) (F : Finset (Site d)) :
    ∑ v ∈ F, (lawK d lam r p).real {κ | Held v 0 κ} ≤ C := by
  classical
  have hm : ∀ v : Site d, MeasurableSet {κ : KEnv d | Held v 0 κ} := by
    intro v
    have e : {κ : KEnv d | Held v 0 κ}
        = ⋃ o ∈ {o : Option ℕ | 0 < actives o},
          {κ | (holdK nbr Set.univ {v} (δ₀ d) κ).1 v = o} := by
      ext κ
      simp only [Held, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, ← (weak_list hLeast v κ).1]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨o, ho, e⟩ => e ▸ ho⟩
    rw [e]
    exact .biUnion (Set.to_countable _) fun o _ =>
      ((hMeas (Site d) d nbr Set.univ {v} (δ₀ d)).2 v).2.1 o
  have hpt : ∀ κ : KEnv d, ∑ v ∈ F, {κ : KEnv d | Held v 0 κ}.indicator (fun _ => (1 : ℝ≥0∞)) κ
      ≤ ((RK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞) := by
    intro κ
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_boole]
    have h1 : ((F.filter fun v => Held v 0 κ).card : ℕ∞) ≤ RK nbr (δ₀ d) κ := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      refine Set.encard_le_encard fun v hv => ?_
      have h := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
      exact ⟨relList v κ 0, (weak_list hLeast v κ).2, h⟩
    exact_mod_cast ENat.toENNReal_le.2 h1
  have h : ∑ v ∈ F, lawK d lam r p {κ | Held v 0 κ} ≤ ENNReal.ofReal C := by
    calc ∑ v ∈ F, lawK d lam r p {κ | Held v 0 κ}
        = ∑ v ∈ F, ∫⁻ κ, {κ : KEnv d | Held v 0 κ}.indicator (fun _ => (1 : ℝ≥0∞)) κ
            ∂lawK d lam r p := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [lintegral_indicator_const (hm v), one_mul]
      _ = ∫⁻ κ, ∑ v ∈ F, {κ : KEnv d | Held v 0 κ}.indicator (fun _ => (1 : ℝ≥0∞)) κ
            ∂lawK d lam r p :=
          (lintegral_finsetSum F fun v _ => measurable_const.indicator (hm v)).symm
      _ ≤ _ := (lintegral_mono hpt).trans hR
  have hfin : ∀ v ∈ F, lawK d lam r p {κ | Held v 0 κ} ≠ ⊤ := fun v _ =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (fun _ _ => zero_le) ‹v ∈ F›).trans h)
  unfold Measure.real
  rw [← ENNReal.toReal_sum hfin]
  exact ENNReal.toReal_le_of_le_ofReal hC h

end LongRet

open LongRet

theorem LongRetStmt_holds : LongRetStmt := by
  intro hC _ hPB hW hLeast hMeas hF hRF lam hlam p hp0 hp8
  obtain ⟨Cc, ρ, d₀, hρ, hC'⟩ := hC lam hlam p hp0 hp8
  obtain ⟨Cw, hw⟩ := hW lam hlam p hp0 hp8 1
  obtain ⟨Cr, hCr, hfr⟩ := fresh_bound hPB hRF p hp0 hp8
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by positivity)]
    linarith
  refine ⟨Cr * max Cw 0, min ρ (min (sOf lam) (1 - sOf lam)), max d₀ 1,
    lt_min hρ (lt_min hs0 (by linarith)), fun d hd r hr => ?_⟩
  have hd0 : 0 < d := by omega
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := abs_le.1 (hr.trans (min_le_right _ _))
    have h2 := min_le_left (sOf lam) (1 - sOf lam)
    have h3 := min_le_right (sOf lam) (1 - sOf lam)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  obtain ⟨hfin, hR⟩ := hw d r hd0 hr01
  simp only [pow_one] at hR
  have hheld := sum_held hLeast hMeas lam r p (max Cw 0)
    (hR.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) (le_max_right _ _)
  have ht : 0 ≤ tauOf d := by unfold tauOf; positivity
  have hc : 0 ≤ Cr * tauOf d ^ 3 := mul_nonneg hCr (pow_nonneg ht 3)
  have : IsProbabilityMeasure (instrLaw d lam) :=
    isProbabilityMeasure_instrLaw d lam hd0 hlam
  have : IsProbabilityMeasure (coin r) := by
    have e : coin r = coin01 r := by
      unfold coin01
      rw [min_eq_left hr01.2, max_eq_right hr01.1]
    rw [e]
    infer_instance
  have : IsProbabilityMeasure (lawK d lam r p) := by
    unfold lawK lawKV
    infer_instance
  have : IsProbabilityMeasure (stackLaw d lam p) := by unfold stackLaw; infer_instance
  have hv : ∀ v : Site d, (lawK d lam r p).real {κ | Held v 1 κ ∧ ¬ShortRet v κ}
      ≤ Cr * tauOf d ^ 3 * pRel d lam r p v 0 := by
    intro v
    set E : Set ((Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool))) :=
      {z | RetFrom z.1 z.2 v Set.univ ∧
        ¬∃ S : Finset (Site d), S.card ≤ 3 ∧ v ∉ S ∧ RetFrom z.1 z.2 v S} with hE
    have hEm : letI : MeasurableSpace (Option ℕ) := ⊤
        MeasurableSet E := by
      let _ : MeasurableSpace (Option ℕ) := ⊤
      refine (RetReduce.measurableSet_retFrom v _).inter (MeasurableSet.compl ?_)
      have e : {z : (Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) |
            ∃ S : Finset (Site d), S.card ≤ 3 ∧ v ∉ S ∧ RetFrom z.1 z.2 v S}
          = ⋃ (S : Finset (Site d)) (_ : S.card ≤ 3 ∧ v ∉ S),
              {z | RetFrom z.1 z.2 v S} := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, and_assoc]
      refine (congrArg MeasurableSet e).mpr ?_
      exact .iUnion fun S => .iUnion fun _ => RetReduce.measurableSet_retFrom v _
    have hstacks : ∀ η, HeldState v η →
        (stackLaw d lam p).real {ξ | (η, ξ) ∈ E} ≤ Cr * tauOf d ^ 3 := by
      intro η hη
      refine ENNReal.toReal_le_of_le_ofReal hc ((measure_mono fun ξ hξ => ?_).trans
        (hfr d lam hd0 hlam v η hη))
      exact ⟨⟨_, hξ.1⟩, hξ.2⟩
    refine le_trans ?_ (RetReduce.real_held_fresh_le hF hd0 hlam hr01 hp hfin v 0 E hEm _ hc
      hstacks)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hfin] with κ hκ
    rintro ⟨h1, hs⟩
    obtain ⟨h0, hret⟩ := RetReduce.retFrom_of_held_succ hκ h1
    refine ⟨h0, hret, fun ⟨S, hcard, hvS, hS⟩ => hs ?_⟩
    exact ⟨h0, S, hcard, hvS, (RetReduce.retAt_iff hκ v 0 S).2 hS⟩
  have hsum : Summable fun v => pRel d lam r p v 0 :=
    (hC' d ((le_max_left _ _).trans hd) r (hr.trans (min_le_left _ _))).1
  have htot : ∑' v, pRel d lam r p v 0 ≤ max Cw 0 := hsum.tsum_le_of_sum_le hheld
  have hL : Summable fun v => (lawK d lam r p).real {κ | Held v 1 κ ∧ ¬ShortRet v κ} :=
    .of_nonneg_of_le (fun _ => measureReal_nonneg) hv (hsum.mul_left _)
  refine (hL.tsum_le_tsum hv (hsum.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left htot hc).trans (le_of_eq (by ring))

end ArwHighDim.Seeded
