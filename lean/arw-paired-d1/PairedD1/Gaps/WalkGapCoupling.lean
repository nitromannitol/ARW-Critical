import PairedD1.Gaps.Statements
import PairedD1.FirstBound.Pinned
import ArwStacks.PopCompare
import ArwStacks.LeastSolves

/-
Lines 1088 to 1091: the shared gap lists. At one site the stacks are cut into the blocks from one
left jump to the next; a block is the list of its bits. The blocks are independent and identically
distributed, so copies which take the blocks near disjoint centres from the given stacks, and all
other blocks from independent stacks, are independent with the law of the given stacks. The centres
at a site are fixed by the sites before it.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

open LeastAE

local instance GapCouplingPiece_ms : MeasurableSpace (List Bool) := ⊤

local instance GapCouplingPiece_dms : DiscreteMeasurableSpace (List Bool) := ⟨fun _ => trivial⟩

/-- The law `P^L` of the walk at sleep rate `lam`. -/
noncomputable def GapCouplingPiece_law (lam : ℝ) : Measure LineEnv :=
  (Measure.infinitePi fun _ : ℤ => Measure.infinitePi fun k : ℤ => (arrowPMF k).toMeasure).prod
    (Measure.infinitePi fun _ : ℤ => walkRow lam)

/-! ### The left jumps at one site -/

/-- The stacks of both kinds at one site. -/
abbrev GapCouplingPiece_X : Type := (ℤ → Bool) × (ℤ → Bool)

/-- Every signed number of left jumps is reached at a left jump, and there is one at zero. -/
def GapCouplingPiece_Good (e : GapCouplingPiece_X) : Prop :=
  e.1 0 = false ∧ ∀ δ : ℤ, ∃ q : ℤ, e.1 q = false ∧ count e.1 {false} q = δ

lemma GapCouplingPiece_count_lt (e : ℤ → Bool) {a b : ℤ} (hab : a < b) (hb : e b = false) :
    count e {false} a < count e {false} b := by
  have h1 := Compare.count_succ e {false} (b - 1)
  rw [sub_add_cancel] at h1
  rw [ite_eq_left (show e b ∈ ({false} : Set Bool) from hb)] at h1
  have h2 := Least.count_mono e {false} (show a ≤ b - 1 by omega)
  omega

lemma GapCouplingPiece_unique (e : ℤ → Bool) {q q' : ℤ} (h : e q = false) (h' : e q' = false)
    (hc : count e {false} q = count e {false} q') : q = q' := by
  rcases lt_trichotomy q q' with hlt | heq | hgt
  · have := GapCouplingPiece_count_lt e hlt h'
    omega
  · exact heq
  · have := GapCouplingPiece_count_lt e hgt h
    omega

lemma GapCouplingPiece_leftIdx_eq {e : ℤ → Bool} {δ q : ℤ} (h : e q = false)
    (hc : count e {false} q = δ) : leftIdx e δ = q := by
  have hq : ∃ q : ℤ, e q = false ∧ count e {false} q = δ := ⟨q, h, hc⟩
  unfold leftIdx
  rw [dite_eq_left hq]
  exact GapCouplingPiece_unique e hq.choose_spec.1 h (hq.choose_spec.2.trans hc.symm)

lemma GapCouplingPiece_spec {e : GapCouplingPiece_X} (he : GapCouplingPiece_Good e) (δ : ℤ) :
    e.1 (leftIdx e.1 δ) = false ∧ count e.1 {false} (leftIdx e.1 δ) = δ := by
  obtain ⟨q, h, hc⟩ := he.2 δ
  rw [GapCouplingPiece_leftIdx_eq h hc]
  exact ⟨h, hc⟩

lemma GapCouplingPiece_zero {e : GapCouplingPiece_X} (he : GapCouplingPiece_Good e) :
    leftIdx e.1 0 = 0 :=
  GapCouplingPiece_leftIdx_eq he.1 (by simp [count])

lemma GapCouplingPiece_strictMono {e : GapCouplingPiece_X} (he : GapCouplingPiece_Good e) :
    StrictMono (leftIdx e.1) := by
  intro a b hab
  by_contra h
  have h1 := Least.count_mono e.1 {false} (not_lt.1 h)
  rw [(GapCouplingPiece_spec he a).2, (GapCouplingPiece_spec he b).2] at h1
  omega

lemma GapCouplingPiece_between {e : GapCouplingPiece_X} (he : GapCouplingPiece_Good e) {m k : ℤ}
    (h1 : leftIdx e.1 m < k) (h2 : k < leftIdx e.1 (m + 1)) : e.1 k = true := by
  by_contra h
  have hk : e.1 k = false := by simpa using h
  have a := GapCouplingPiece_count_lt e.1 h1 hk
  have b := GapCouplingPiece_count_lt e.1 h2 (GapCouplingPiece_spec he (m + 1)).1
  rw [(GapCouplingPiece_spec he m).2] at a
  rw [(GapCouplingPiece_spec he (m + 1)).2] at b
  omega

lemma GapCouplingPiece_meas_count (q : ℤ) : Measurable fun e : ℤ → Bool => count e {false} q := by
  unfold count
  refine Measurable.sub (Finset.measurable_sum _ fun k _ => ?_)
    (Finset.measurable_sum _ fun k _ => ?_) <;>
  exact Measurable.ite (measurable_pi_apply (X := fun _ : ℤ => Bool) k
    (measurableSet_singleton false)) measurable_const measurable_const

lemma GapCouplingPiece_meas_leftIdx (δ : ℤ) : Measurable fun e : ℤ → Bool => leftIdx e δ := by
  have hg : ∀ q : ℤ, MeasurableSet {e : ℤ → Bool | e q = false ∧ count e {false} q = δ} :=
    fun q => (measurable_pi_apply (X := fun _ : ℤ => Bool) q (measurableSet_singleton false)).inter
      (GapCouplingPiece_meas_count q (measurableSet_singleton δ))
  refine measurable_to_countable' fun q => ?_
  have h : (fun e : ℤ → Bool => leftIdx e δ) ⁻¹' {q}
      = {e | e q = false ∧ count e {false} q = δ} ∪
        ((⋃ q : ℤ, {e | e q = false ∧ count e {false} q = δ})ᶜ ∩ {_e | q = 0}) := by
    ext e
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    by_cases hq : ∃ q : ℤ, e q = false ∧ count e {false} q = δ
    · obtain ⟨q0, h0, hc⟩ := hq
      rw [GapCouplingPiece_leftIdx_eq h0 hc]
      constructor
      · rintro rfl
        exact Or.inl ⟨h0, hc⟩
      · rintro (⟨h, hc'⟩ | ⟨hn, -⟩)
        · exact GapCouplingPiece_unique e h0 h (hc.trans hc'.symm)
        · exact absurd ⟨q0, h0, hc⟩ hn
    · have h0 : leftIdx e δ = 0 := by
        unfold leftIdx
        rw [dite_eq_right hq]
      rw [h0]
      constructor
      · rintro rfl
        exact Or.inr ⟨hq, rfl⟩
      · rintro (h | ⟨-, h⟩)
        · exact absurd ⟨q, h⟩ hq
        · exact h.symm
  rw [h]
  exact (hg q).union ((MeasurableSet.iUnion hg).compl.inter (MeasurableSet.const _))

/-! ### Blocks -/

/-- The bits from the `m`-th left jump up to the next one. -/
noncomputable def GapCouplingPiece_enc (e : GapCouplingPiece_X) (m : ℤ) : List Bool :=
  List.ofFn fun t : Fin (leftIdx e.1 (m + 1) - leftIdx e.1 m).toNat =>
    e.2 (leftIdx e.1 m + (t : ℕ))

/-- Where the `m`-th block starts, when the blocks `g` are laid one after the other. -/
def GapCouplingPiece_start (g : ℤ → List Bool) (m : ℤ) : ℤ :=
  (∑ t ∈ Finset.Ico 0 m, ((g t).length : ℤ)) - ∑ t ∈ Finset.Ico m 0, ((g t).length : ℤ)

/-- The stacks with the blocks `g`. -/
noncomputable def GapCouplingPiece_dec (g : ℤ → List Bool) : GapCouplingPiece_X :=
  (fun k => open Classical in decide (¬ ∃ m, GapCouplingPiece_start g m = k),
   fun k => open Classical in decide (∃ m, GapCouplingPiece_start g m ≤ k ∧
      (g m)[(k - GapCouplingPiece_start g m).toNat]? = some true))

lemma GapCouplingPiece_start_zero (g : ℤ → List Bool) : GapCouplingPiece_start g 0 = 0 := by
  simp [GapCouplingPiece_start]

lemma GapCouplingPiece_start_succ (g : ℤ → List Bool) (m : ℤ) :
    GapCouplingPiece_start g (m + 1) = GapCouplingPiece_start g m + (g m).length := by
  unfold GapCouplingPiece_start
  rcases le_or_gt 0 m with h | h
  · have e : Finset.Ico (0 : ℤ) (m + 1) = insert m (Finset.Ico 0 m) := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [e, Finset.sum_insert (by simp), Finset.Ico_eq_empty (by omega : ¬ m + 1 < 0),
      Finset.Ico_eq_empty (by omega : ¬ m < 0)]
    simp only [Finset.sum_empty]
    ring
  · have e : Finset.Ico m (0 : ℤ) = insert m (Finset.Ico (m + 1) 0) := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [e, Finset.sum_insert (by simp), Finset.Ico_eq_empty (by omega : ¬ (0 : ℤ) < m + 1),
      Finset.Ico_eq_empty (by omega : ¬ (0 : ℤ) < m)]
    simp only [Finset.sum_empty]
    ring

lemma GapCouplingPiece_start_mono (g : ℤ → List Bool) (hg : ∀ m, g m ≠ []) :
    StrictMono (GapCouplingPiece_start g) := by
  refine strictMono_int_of_lt_succ fun m => ?_
  rw [GapCouplingPiece_start_succ]
  have := List.length_pos_iff.2 (hg m)
  omega

/-- A strictly increasing function on the integers which vanishes at zero cuts them into
blocks. -/
lemma GapCouplingPiece_cover {S : ℤ → ℤ} (hS : StrictMono S) (h0 : S 0 = 0) (k : ℤ) :
    ∃ m, S m ≤ k ∧ k < S (m + 1) := by
  have hstep : ∀ a b : ℤ, a ≤ b → b - a ≤ S b - S a := by
    intro a b hab
    refine Int.leInduction (motive := fun b _ => b - a ≤ S b - S a) (by omega) ?_ b hab
    intro n _ ih
    have := hS (show n < n + 1 by omega)
    omega
  have hbdd : ∃ b : ℤ, ∀ z : ℤ, S z ≤ k → z ≤ b := by
    refine ⟨max k 0, fun z hz => ?_⟩
    rcases le_or_gt 0 z with h | h
    · have := hstep 0 z h
      omega
    · omega
  have hne : ∃ z : ℤ, S z ≤ k := by
    refine ⟨min k 0, ?_⟩
    have := hstep (min k 0) 0 (by omega)
    omega
  obtain ⟨m, hm, hmax⟩ := Int.exists_greatest_of_bdd (P := fun z => S z ≤ k) hbdd hne
  refine ⟨m, hm, ?_⟩
  by_contra h
  have := hmax (m + 1) (by omega)
  omega

/-- The values of the stacks with the blocks `g` inside one block. -/
lemma GapCouplingPiece_dec_vals (g : ℤ → List Bool) (hg : ∀ m, g m ≠ []) (m : ℤ) :
    (GapCouplingPiece_dec g).1 (GapCouplingPiece_start g m) = false ∧
      (∀ k, GapCouplingPiece_start g m < k → k < GapCouplingPiece_start g (m + 1) →
        (GapCouplingPiece_dec g).1 k = true) ∧
      ∀ (t : ℕ) (ht : t < (g m).length),
        (GapCouplingPiece_dec g).2 (GapCouplingPiece_start g m + t) = (g m)[t] := by
  have hS := GapCouplingPiece_start_mono g hg
  refine ⟨?_, fun k h1 h2 => ?_, fun t ht => ?_⟩
  · simp [GapCouplingPiece_dec]
  · simp only [GapCouplingPiece_dec, decide_eq_true_eq]
    rintro ⟨m', rfl⟩
    have a := hS.lt_iff_lt.1 h1
    have b := hS.lt_iff_lt.1 h2
    omega
  · have hsucc := GapCouplingPiece_start_succ g m
    have key : (∃ m', GapCouplingPiece_start g m' ≤ GapCouplingPiece_start g m + t ∧
        (g m')[(GapCouplingPiece_start g m + t - GapCouplingPiece_start g m').toNat]? = some true)
        ↔ (g m)[t] = true := by
      constructor
      · rintro ⟨m', hle, hget⟩
        have hm : m' = m := by
          rcases lt_trichotomy m' m with h | h | h
          · have h1 := hS.monotone (show m' + 1 ≤ m by omega)
            rw [GapCouplingPiece_start_succ] at h1
            rw [List.getElem?_eq_none (by omega)] at hget
            simp at hget
          · exact h
          · have h1 := hS.monotone (show m + 1 ≤ m' by omega)
            omega
        subst hm
        rw [add_sub_cancel_left, Int.toNat_natCast, List.getElem?_eq_getElem ht] at hget
        simpa using hget
      · intro h
        refine ⟨m, by omega, ?_⟩
        rw [add_sub_cancel_left, Int.toNat_natCast, List.getElem?_eq_getElem ht, h]
    simp only [GapCouplingPiece_dec, key]
    cases (g m)[t] <;> simp

/-- Stacks with the right values block by block are the stacks with these blocks. -/
lemma GapCouplingPiece_dec_eq (g : ℤ → List Bool) (hg : ∀ m, g m ≠ []) (a : GapCouplingPiece_X)
    (h1 : ∀ m, a.1 (GapCouplingPiece_start g m) = false)
    (h2 : ∀ m k, GapCouplingPiece_start g m < k → k < GapCouplingPiece_start g (m + 1) →
      a.1 k = true)
    (h3 : ∀ m (t : ℕ) (ht : t < (g m).length),
      a.2 (GapCouplingPiece_start g m + t) = (g m)[t]) :
    GapCouplingPiece_dec g = a := by
  have key : ∀ k, (GapCouplingPiece_dec g).1 k = a.1 k ∧
      (GapCouplingPiece_dec g).2 k = a.2 k := by
    intro k
    obtain ⟨m, hm, hm'⟩ := GapCouplingPiece_cover (GapCouplingPiece_start_mono g hg)
      (GapCouplingPiece_start_zero g) k
    have hv := GapCouplingPiece_dec_vals g hg m
    constructor
    · rcases hm.eq_or_lt with h | h
      · rw [← h, hv.1, h1]
      · rw [hv.2.1 k h hm', h2 m k h hm']
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = GapCouplingPiece_start g m + t :=
        ⟨(k - GapCouplingPiece_start g m).toNat, by omega⟩
      have ht : t < (g m).length := by
        rw [GapCouplingPiece_start_succ] at hm'
        omega
      rw [hv.2.2 t ht, h3 m t ht]
  exact Prod.ext (funext fun k => (key k).1) (funext fun k => (key k).2)

/-- The blocks near zero fix the stacks near zero. -/
lemma GapCouplingPiece_window (g g' : ℤ → List Bool) (hg : ∀ m, g m ≠ []) (hg' : ∀ m, g' m ≠ [])
    (r : ℕ) (h : ∀ m : ℤ, -(r : ℤ) ≤ m → m ≤ r → g m = g' m) (k : ℤ)
    (h1 : GapCouplingPiece_start g' (-(r : ℤ)) ≤ k)
    (h2 : k < GapCouplingPiece_start g' ((r : ℤ) + 1)) :
    (GapCouplingPiece_dec g).1 k = (GapCouplingPiece_dec g').1 k ∧
      (GapCouplingPiece_dec g).2 k = (GapCouplingPiece_dec g').2 k := by
  have hst : ∀ m : ℤ, -(r : ℤ) ≤ m → m ≤ r + 1 →
      GapCouplingPiece_start g m = GapCouplingPiece_start g' m := by
    intro m hm hm'
    unfold GapCouplingPiece_start
    congr 1 <;> refine Finset.sum_congr rfl fun t ht => ?_ <;> rw [Finset.mem_Ico] at ht <;>
      rw [h t (by omega) (by omega)]
  have hS := GapCouplingPiece_start_mono g' hg'
  obtain ⟨m, hm, hm'⟩ := GapCouplingPiece_cover hS (GapCouplingPiece_start_zero g') k
  have a : -(r : ℤ) < m + 1 := hS.lt_iff_lt.1 (lt_of_le_of_lt h1 hm')
  have b : m < (r : ℤ) + 1 := hS.lt_iff_lt.1 (lt_of_le_of_lt hm h2)
  have e0 : GapCouplingPiece_start g m = GapCouplingPiece_start g' m :=
    hst m (by omega) (by omega)
  have e1 : GapCouplingPiece_start g (m + 1) = GapCouplingPiece_start g' (m + 1) :=
    hst (m + 1) (by omega) (by omega)
  have em : g m = g' m := h m (by omega) (by omega)
  have hv := GapCouplingPiece_dec_vals g hg m
  have hv' := GapCouplingPiece_dec_vals g' hg' m
  constructor
  · rcases hm.eq_or_lt with c | c
    · rw [← c, hv'.1, ← e0, hv.1]
    · rw [hv'.2.1 k c hm', hv.2.1 k (by omega) (by omega)]
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = GapCouplingPiece_start g' m + t :=
      ⟨(k - GapCouplingPiece_start g' m).toNat, by omega⟩
    have ht : t < (g' m).length := by
      rw [GapCouplingPiece_start_succ] at hm'
      omega
    have ht2 : t < (g m).length := by rw [em]; exact ht
    rw [hv'.2.2 t ht, ← e0, hv.2.2 t ht2]
    exact List.getElem_of_eq em ht2

/-! ### The blocks of the given stacks -/

lemma GapCouplingPiece_length {e : GapCouplingPiece_X} (he : GapCouplingPiece_Good e) (m : ℤ) :
    ((GapCouplingPiece_enc e m).length : ℤ) = leftIdx e.1 (m + 1) - leftIdx e.1 m := by
  have := GapCouplingPiece_strictMono he (show m < m + 1 by omega)
  simp only [GapCouplingPiece_enc, List.length_ofFn]
  omega

lemma GapCouplingPiece_enc_ne {e : GapCouplingPiece_X} (he : GapCouplingPiece_Good e) (m : ℤ) :
    GapCouplingPiece_enc e m ≠ [] := by
  have h1 := GapCouplingPiece_length he m
  have h2 := GapCouplingPiece_strictMono he (show m < m + 1 by omega)
  intro h
  rw [h] at h1
  simp at h1
  omega

/-- The stacks seen from the `δ`-th left jump are the stacks with the blocks seen from `δ`. -/
lemma GapCouplingPiece_dec_shift {e : GapCouplingPiece_X} (he : GapCouplingPiece_Good e) (δ : ℤ) :
    (∀ m, GapCouplingPiece_start (fun m => GapCouplingPiece_enc e (δ + m)) m
        = leftIdx e.1 (δ + m) - leftIdx e.1 δ) ∧
      GapCouplingPiece_dec (fun m => GapCouplingPiece_enc e (δ + m))
        = (fun k => e.1 (leftIdx e.1 δ + k), fun k => e.2 (leftIdx e.1 δ + k)) := by
  have hst : ∀ m, GapCouplingPiece_start (fun m => GapCouplingPiece_enc e (δ + m)) m
      = leftIdx e.1 (δ + m) - leftIdx e.1 δ := by
    intro m
    induction m using Int.induction_on with
    | zero => rw [GapCouplingPiece_start_zero, add_zero, sub_self]
    | succ n ih =>
      rw [GapCouplingPiece_start_succ, ih, GapCouplingPiece_length he, add_assoc]
      ring
    | pred n ih =>
      have h1 := GapCouplingPiece_start_succ (fun m => GapCouplingPiece_enc e (δ + m))
        (-(n : ℤ) - 1)
      rw [sub_add_cancel, ih, GapCouplingPiece_length he] at h1
      have h2 : δ + (-(n : ℤ) - 1) + 1 = δ + -(n : ℤ) := by ring
      rw [h2] at h1
      omega
  refine ⟨hst, GapCouplingPiece_dec_eq _ (fun m => GapCouplingPiece_enc_ne he _) _ ?_ ?_ ?_⟩
  · intro m
    have h : leftIdx e.1 δ + (leftIdx e.1 (δ + m) - leftIdx e.1 δ) = leftIdx e.1 (δ + m) := by ring
    simp only [hst, h]
    exact (GapCouplingPiece_spec he _).1
  · intro m k h1 h2
    rw [hst] at h1 h2
    rw [← add_assoc] at h2
    exact GapCouplingPiece_between he (m := δ + m) (by omega) (by omega)
  · intro m t ht
    rw [hst]
    simp only [GapCouplingPiece_enc, List.getElem_ofFn]
    exact congrArg _ (by ring)

lemma GapCouplingPiece_dec_enc {e : GapCouplingPiece_X} (he : GapCouplingPiece_Good e) :
    GapCouplingPiece_dec (GapCouplingPiece_enc e) = e := by
  have h := (GapCouplingPiece_dec_shift he 0).2
  simp only [zero_add, GapCouplingPiece_zero he] at h
  exact h

/-! ### Measurability of the blocks -/

lemma GapCouplingPiece_meas_enc (m : ℤ) :
    Measurable fun e : GapCouplingPiece_X => GapCouplingPiece_enc e m := by
  have h : Measurable fun p : (ℤ × ℤ) × (ℤ → Bool) =>
      List.ofFn fun t : Fin (p.1.2 - p.1.1).toNat => p.2 (p.1.1 + (t : ℕ)) := by
    refine measurable_from_prod_countable_right fun d => ?_
    have h1 : Measurable fun (s : ℤ → Bool) (t : Fin (d.2 - d.1).toNat) => s (d.1 + (t : ℕ)) :=
      measurable_pi_iff.2 fun _ => measurable_pi_apply _
    exact (measurable_of_finite fun v : Fin (d.2 - d.1).toNat → Bool => List.ofFn v).comp h1
  exact h.comp ((((GapCouplingPiece_meas_leftIdx m).comp measurable_fst).prodMk
    ((GapCouplingPiece_meas_leftIdx (m + 1)).comp measurable_fst)).prodMk measurable_snd)

lemma GapCouplingPiece_meas_start (m : ℤ) :
    Measurable fun g : ℤ → List Bool => GapCouplingPiece_start g m := by
  have h : ∀ t : ℤ, Measurable fun g : ℤ → List Bool => ((g t).length : ℤ) := fun t =>
    (measurable_from_top (f := fun l : List Bool => (l.length : ℤ))).comp (measurable_pi_apply t)
  unfold GapCouplingPiece_start
  exact (Finset.measurable_sum _ fun t _ => h t).sub (Finset.measurable_sum _ fun t _ => h t)

lemma GapCouplingPiece_meas_dec : Measurable GapCouplingPiece_dec := by
  classical
  have hdec : ∀ (p : (ℤ → List Bool) → Prop) [DecidablePred p], MeasurableSet {g | p g} →
      Measurable fun g => decide (p g) := by
    intro p _ hp
    refine measurable_to_bool ?_
    have e : (fun g => decide (p g)) ⁻¹' {true} = {g | p g} := by
      ext g
      simp
    rw [e]
    exact hp
  refine Measurable.prodMk (measurable_pi_iff.2 fun k => hdec _ ?_)
    (measurable_pi_iff.2 fun k => hdec _ ?_)
  · have e : {g : ℤ → List Bool | ¬ ∃ m, GapCouplingPiece_start g m = k}
        = (⋃ m, (fun g => GapCouplingPiece_start g m) ⁻¹' {k})ᶜ := by
      ext g
      simp
    rw [e]
    exact (MeasurableSet.iUnion fun m =>
      GapCouplingPiece_meas_start m (measurableSet_singleton k)).compl
  · have e : {g : ℤ → List Bool | ∃ m, GapCouplingPiece_start g m ≤ k ∧
          (g m)[(k - GapCouplingPiece_start g m).toNat]? = some true}
        = ⋃ m, ⋃ s : ℤ, ((fun g => GapCouplingPiece_start g m) ⁻¹' {s} ∩ {_g | s ≤ k} ∩
            (fun g : ℤ → List Bool => g m) ⁻¹' {l | l[(k - s).toNat]? = some true}) := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨m, h1, h2⟩
        exact ⟨m, _, ⟨rfl, h1⟩, h2⟩
      · rintro ⟨m, s, ⟨rfl, h1⟩, h2⟩
        exact ⟨m, h1, h2⟩
    rw [e]
    refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun s => ?_
    exact ((GapCouplingPiece_meas_start m (measurableSet_singleton s)).inter
      (MeasurableSet.const _)).inter (measurable_pi_apply m (MeasurableSet.of_discrete))

/-! ### The law of the blocks -/

/-- The bits at one site. -/
noncomputable def GapCouplingPiece_bit (lam : ℝ) : Measure (ℤ → Bool) :=
  Measure.infinitePi fun _ : ℤ => (coin (lam / (1 + lam))).toMeasure

instance (lam : ℝ) : IsProbabilityMeasure (GapCouplingPiece_bit lam) := by
  unfold GapCouplingPiece_bit
  infer_instance

/-- The stacks at one site under `P^L`. -/
noncomputable def GapCouplingPiece_site (lam : ℝ) : Measure GapCouplingPiece_X :=
  pinSite.prod (GapCouplingPiece_bit lam)

instance (lam : ℝ) : IsProbabilityMeasure (GapCouplingPiece_site lam) := by
  unfold GapCouplingPiece_site
  infer_instance

/-- The law of one block. -/
noncomputable def GapCouplingPiece_blk (lam : ℝ) : Measure (List Bool) :=
  (GapCouplingPiece_site lam).map fun e => GapCouplingPiece_enc e 0

instance (lam : ℝ) : IsProbabilityMeasure (GapCouplingPiece_blk lam) :=
  (Measure.isProbabilityMeasure_map_iff (GapCouplingPiece_meas_enc 0).aemeasurable).2
    inferInstance

lemma GapCouplingPiece_ae_good (lam : ℝ) :
    ∀ᵐ e ∂GapCouplingPiece_site lam, GapCouplingPiece_Good e := by
  unfold GapCouplingPiece_site GapCouplingPiece_Good
  exact measurePreserving_fst.quasiMeasurePreserving.ae P1_Pinned.ae_site

lemma GapCouplingPiece_half (b : Bool) : (coin (1 / 2)).toMeasure {b} = 2⁻¹ := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  have h : min (ENNReal.ofReal (1 / 2)) 1 = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    exact min_eq_left (ENNReal.inv_le_one.2 (by norm_num))
  unfold coin
  rw [PMF.ofFintype_apply]
  cases b
  · simp only [Bool.cond_false, h, ENNReal.one_sub_inv_two]
  · simp only [Bool.cond_true, h]

lemma GapCouplingPiece_arrow_of_ne {k : ℤ} (hk : k ≠ 0) (b : Bool) :
    (arrowPMF k).toMeasure {b} = 2⁻¹ := by
  have : arrowPMF k = coin (1 / 2) := by unfold arrowPMF; rw [ite_eq_right hk]
  rw [this, GapCouplingPiece_half]

lemma GapCouplingPiece_arrow_zero : (arrowPMF 0).toMeasure {false} = 1 := by
  have : arrowPMF 0 = PMF.pure false := by unfold arrowPMF; rw [ite_eq_left rfl]
  rw [this, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton false), PMF.pure_apply,
    ite_eq_left rfl]

/-- The product of the weights over one block. -/
lemma GapCouplingPiece_prod_block (h : Bool → ℝ≥0∞) (B : ℤ → Bool) (l : List Bool) (s : ℤ)
    (hB : ∀ (t : ℕ) (ht : t < l.length), B (s + t) = l[t]) :
    ∏ k ∈ Finset.Ico s (s + l.length), h (B k) = (l.map h).prod := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih =>
    have e : Finset.Ico s (s + (x :: l).length) = insert s (Finset.Ico (s + 1) (s + 1 + l.length)) := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_insert, List.length_cons]
      push_cast
      omega
    have h0 : B s = x := by
      have := hB 0 (by simp)
      simpa using this
    rw [e, Finset.prod_insert (by simp), ih (s + 1) (fun t ht => ?_), List.map_cons,
      List.prod_cons, h0]
    have := hB (t + 1) (by simpa using ht)
    rw [List.getElem_cons_succ] at this
    rw [← this]
    exact congrArg _ (by push_cast; ring)

/-- A product over consecutive blocks. -/
lemma GapCouplingPiece_prod_blocks (F : ℤ → ℝ≥0∞) (S : ℤ → ℤ) (hS : Monotone S) (a b : ℤ)
    (hab : a ≤ b) :
    ∏ k ∈ Finset.Ico (S a) (S b), F k
      = ∏ m ∈ Finset.Ico a b, ∏ k ∈ Finset.Ico (S m) (S (m + 1)), F k := by
  refine Int.leInduction (motive := fun b _ => ∏ k ∈ Finset.Ico (S a) (S b), F k
      = ∏ m ∈ Finset.Ico a b, ∏ k ∈ Finset.Ico (S m) (S (m + 1)), F k) (by simp) ?_ b hab
  intro n hn ih
  have e : Finset.Ico a (n + 1) = insert n (Finset.Ico a n) := by
    ext t
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have h1 := hS hn
  have h2 := hS (show n ≤ n + 1 by omega)
  have e2 : Finset.Ico (S a) (S (n + 1)) = Finset.Ico (S a) (S n) ∪ Finset.Ico (S n) (S (n + 1)) :=
    (Finset.Ico_union_Ico_eq_Ico h1 h2).symm
  rw [e, Finset.prod_insert (by simp), e2,
    Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive _ _ _), ih, mul_comm]

/-- The weight of one block. -/
noncomputable def GapCouplingPiece_wt (lam : ℝ) (l : List Bool) : ℝ≥0∞ :=
  (l.map fun x => 2⁻¹ * (coin (lam / (1 + lam))).toMeasure {x}).prod

/-- The probability of given blocks on a window. -/
lemma GapCouplingPiece_cyl (lam : ℝ) (g : ℤ → List Bool) (hg : ∀ m, g m ≠ []) (M : ℕ) :
    GapCouplingPiece_site lam
        {e | ∀ m ∈ Finset.Ico (-(M : ℤ)) (M + 1), GapCouplingPiece_enc e m = g m}
      = ∏ m ∈ Finset.Ico (-(M : ℤ)) (M + 1), GapCouplingPiece_wt lam (g m) := by
  set S := GapCouplingPiece_start g with hSdef
  have hS : StrictMono S := GapCouplingPiece_start_mono g hg
  have hS0 : S 0 = 0 := GapCouplingPiece_start_zero g
  have hsucc : ∀ m, S (m + 1) = S m + (g m).length := GapCouplingPiece_start_succ g
  set A := (GapCouplingPiece_dec g).1 with hA
  set B := (GapCouplingPiece_dec g).2 with hB
  have hv := GapCouplingPiece_dec_vals g hg
  set lo := S (-(M : ℤ)) with hlo
  set hi := S ((M : ℤ) + 1) with hhi
  have hlo0 : lo ≤ 0 := by
    rw [← hS0, hlo]
    exact hS.monotone (by omega)
  have hhi0 : 0 < hi := by
    rw [← hS0, hhi]
    exact hS (by omega)
  -- the blocks on the window are the values on an interval
  have hae : ({e | ∀ m ∈ Finset.Ico (-(M : ℤ)) (M + 1), GapCouplingPiece_enc e m = g m} : Set _)
      =ᵐ[GapCouplingPiece_site lam]
        ((Finset.Icc lo hi : Set ℤ).pi fun k => {A k}) ×ˢ
          ((Finset.Ico lo hi : Set ℤ).pi fun k => {B k}) := by
    filter_upwards [GapCouplingPiece_ae_good lam] with e he
    refine propext ?_
    change (∀ m ∈ Finset.Ico (-(M : ℤ)) (M + 1), GapCouplingPiece_enc e m = g m) ↔
      e ∈ ((Finset.Icc lo hi : Set ℤ).pi fun k => {A k}) ×ˢ
          ((Finset.Ico lo hi : Set ℤ).pi fun k => {B k})
    have hLS : (∀ m : ℤ, -(M : ℤ) ≤ m → m ≤ M →
        leftIdx e.1 (m + 1) - leftIdx e.1 m = S (m + 1) - S m) →
        ∀ m : ℤ, -(M : ℤ) ≤ m → m ≤ M + 1 → leftIdx e.1 m = S m := by
      intro hd m
      induction m using Int.induction_on with
      | zero => intro _ _; rw [GapCouplingPiece_zero he, hS0]
      | succ n ih =>
        intro h1 h2
        have h3 := ih (by omega) (by omega)
        have h4 := hd n (by omega) (by omega)
        omega
      | pred n ih =>
        intro h1 h2
        have h3 := ih (by omega) (by omega)
        have h4 := hd (-(n : ℤ) - 1) h1 (by omega)
        rw [sub_add_cancel] at h4
        omega
    have hcov : ∀ k, lo ≤ k → k < hi → ∃ m : ℤ, -(M : ℤ) ≤ m ∧ m ≤ M ∧ S m ≤ k ∧
        k < S (m + 1) := by
      intro k h1 h2
      obtain ⟨m, hm, hm'⟩ := GapCouplingPiece_cover hS hS0 k
      have a : -(M : ℤ) < m + 1 := hS.lt_iff_lt.1 (lt_of_le_of_lt h1 hm')
      have b : m < (M : ℤ) + 1 := hS.lt_iff_lt.1 (lt_of_le_of_lt hm h2)
      exact ⟨m, by omega, by omega, hm, hm'⟩
    constructor
    · intro h
      have hL := hLS fun m h1 h2 => by
        have h3 := h m (Finset.mem_Ico.2 ⟨h1, by omega⟩)
        rw [← GapCouplingPiece_length he, h3, hsucc]
        ring
      refine Set.mem_prod.2 ⟨fun k hk => ?_, fun k hk => ?_⟩
      · rw [Finset.coe_Icc, Set.mem_Icc] at hk
        rw [Set.mem_singleton_iff]
        rcases hk.2.eq_or_lt with c | c
        · rw [c, hA, hhi, (hv _).1, ← hhi]
          rw [hhi, ← hL ((M : ℤ) + 1) (by omega) le_rfl]
          exact (GapCouplingPiece_spec he _).1
        · obtain ⟨m, hm1, hm2, hm, hm'⟩ := hcov k hk.1 c
          rcases hm.eq_or_lt with d | d
          · rw [← d, hA, (hv _).1, ← hL m hm1 (by omega)]
            exact (GapCouplingPiece_spec he _).1
          · rw [hA, (hv m).2.1 k d hm']
            exact GapCouplingPiece_between he (m := m) (by rw [hL m hm1 (by omega)]; exact d)
              (by rw [hL (m + 1) (by omega) (by omega)]; exact hm')
      · rw [Finset.coe_Ico, Set.mem_Ico] at hk
        rw [Set.mem_singleton_iff]
        obtain ⟨m, hm1, hm2, hm, hm'⟩ := hcov k hk.1 hk.2
        obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = S m + t := ⟨(k - S m).toNat, by omega⟩
        have ht : t < (g m).length := by
          rw [hsucc] at hm'
          omega
        have h3 := h m (Finset.mem_Ico.2 ⟨hm1, by omega⟩)
        rw [hB, (hv m).2.2 t ht, ← hL m hm1 (by omega)]
        have ht' : t < (GapCouplingPiece_enc e m).length := by rw [h3]; exact ht
        have h4 := List.getElem_of_eq h3 ht'
        rw [← h4]
        simp only [GapCouplingPiece_enc, List.getElem_ofFn]
    · intro h
      obtain ⟨ha, hb⟩ := Set.mem_prod.1 h
      have hAe : ∀ k, lo ≤ k → k ≤ hi → e.1 k = A k := fun k h1 h2 => by
        have := ha k (by rw [Finset.coe_Icc]; exact ⟨h1, h2⟩)
        simpa using this
      have hBe : ∀ k, lo ≤ k → k < hi → e.2 k = B k := fun k h1 h2 => by
        have := hb k (by rw [Finset.coe_Ico]; exact ⟨h1, h2⟩)
        simpa using this
      have hrange : ∀ m : ℤ, -(M : ℤ) ≤ m → m ≤ M + 1 → lo ≤ S m ∧ S m ≤ hi := fun m h1 h2 =>
        ⟨hS.monotone h1, hS.monotone h2⟩
      -- one block further is one left jump further
      have hstep : ∀ m : ℤ, -(M : ℤ) ≤ m → m ≤ M →
          e.1 (S (m + 1)) = false ∧
            count e.1 {false} (S (m + 1)) = count e.1 {false} (S m) + 1 := by
        intro m h1 h2
        have r1 := hrange m h1 (by omega)
        have r2 := hrange (m + 1) (by omega) (by omega)
        have hlt : S m < S (m + 1) := hS (by omega)
        have hf : e.1 (S (m + 1)) = false := by
          rw [hAe _ r2.1 r2.2, hA, (hv _).1]
        refine ⟨hf, ?_⟩
        have hmid : ∀ k, S m ≤ k → k < S (m + 1) →
            count e.1 {false} k = count e.1 {false} (S m) := by
          intro k hk
          refine Int.leInduction (motive := fun k _ => k < S (m + 1) →
            count e.1 {false} k = count e.1 {false} (S m)) (fun _ => rfl) ?_ k hk
          intro n hn ih hn'
          have htrue : e.1 (n + 1) = true := by
            have c1 := r1.1
            have c2 := r2.2
            rw [hAe (n + 1) (by omega) (by omega), hA]
            exact (hv m).2.1 (n + 1) (show S m < n + 1 by omega) hn'
          rw [Compare.count_succ, ih (by omega), ite_eq_right (by simp [htrue]), add_zero]
        have h3 := Compare.count_succ e.1 {false} (S (m + 1) - 1)
        rw [sub_add_cancel] at h3
        rw [h3, ite_eq_left (show e.1 (S (m + 1)) ∈ ({false} : Set Bool) from hf),
          hmid _ (by omega) (by omega)]
      have hcount : ∀ m : ℤ, -(M : ℤ) ≤ m → m ≤ M + 1 →
          e.1 (S m) = false ∧ count e.1 {false} (S m) = m := by
        intro m
        induction m using Int.induction_on with
        | zero =>
          intro _ _
          rw [hS0]
          exact ⟨he.1, by simp [count]⟩
        | succ n ih =>
          intro h1 h2
          have h3 := ih (by omega) (by omega)
          have h4 := hstep n (by omega) (by omega)
          exact ⟨h4.1, by rw [h4.2, h3.2]⟩
        | pred n ih =>
          intro h1 h2
          have h3 := ih (by omega) (by omega)
          have h4 := hstep (-(n : ℤ) - 1) h1 (by omega)
          rw [sub_add_cancel] at h4
          have r := hrange (-(n : ℤ) - 1) h1 h2
          refine ⟨by rw [hAe _ r.1 r.2, hA, (hv _).1], ?_⟩
          have h5 := h4.2
          rw [h3.2] at h5
          omega
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hL : ∀ m : ℤ, -(M : ℤ) ≤ m → m ≤ M + 1 → leftIdx e.1 m = S m := fun m h1 h2 =>
        GapCouplingPiece_leftIdx_eq (hcount m h1 h2).1 (hcount m h1 h2).2
      have h0 := hL m hm.1 (by omega)
      have h1 := hL (m + 1) (by omega) (by omega)
      have hlen : (GapCouplingPiece_enc e m).length = (g m).length := by
        have h2 := GapCouplingPiece_length he m
        rw [h0, h1, hsucc] at h2
        omega
      refine List.ext_getElem hlen fun t ht ht' => ?_
      have r1 := hrange m hm.1 (by omega)
      have r2 := hrange (m + 1) (by omega) (by omega)
      have h3 := hsucc m
      simp only [GapCouplingPiece_enc, List.getElem_ofFn, h0, Fin.val_cast]
      rw [hBe (S m + t) (by omega) (by omega), hB]
      exact (hv m).2.2 t ht'
  rw [measure_congr hae]
  unfold GapCouplingPiece_site
  rw [Measure.prod_prod]
  have ha : pinSite ((Finset.Icc lo hi : Set ℤ).pi fun k => {A k})
      = ∏ k ∈ Finset.Icc lo hi, (arrowPMF k).toMeasure {A k} := by
    unfold pinSite
    rw [Measure.infinitePi_pi _ fun k _ => measurableSet_singleton _]
  have hb : GapCouplingPiece_bit lam ((Finset.Ico lo hi : Set ℤ).pi fun k => {B k})
      = ∏ k ∈ Finset.Ico lo hi, (coin (lam / (1 + lam))).toMeasure {B k} := by
    unfold GapCouplingPiece_bit
    rw [Measure.infinitePi_pi _ fun k _ => measurableSet_singleton _]
  rw [ha, hb]
  -- the arrow at zero costs nothing and the closing left jump costs one half
  have harr : ∏ k ∈ Finset.Icc lo hi, (arrowPMF k).toMeasure {A k}
      = ∏ _k ∈ Finset.Ico lo hi, (2⁻¹ : ℝ≥0∞) := by
    have h0mem : (0 : ℤ) ∈ Finset.Ico lo hi := Finset.mem_Ico.2 ⟨hlo0, hhi0⟩
    have hA0 : A 0 = false := by
      rw [hA, ← hS0]
      exact (hv 0).1
    have hlohi : lo ≤ hi := by omega
    have e : Finset.Icc lo hi = insert hi (Finset.Ico lo hi) :=
      (Finset.Ico_insert_right hlohi).symm
    rw [e, Finset.prod_insert (by simp), GapCouplingPiece_arrow_of_ne (by omega),
      ← Finset.mul_prod_erase _ _ h0mem, hA0, GapCouplingPiece_arrow_zero, one_mul,
      ← Finset.mul_prod_erase (Finset.Ico lo hi) (fun _ => (2⁻¹ : ℝ≥0∞)) h0mem]
    refine congrArg _ (Finset.prod_congr rfl fun k hk => ?_)
    exact GapCouplingPiece_arrow_of_ne (Finset.ne_of_mem_erase hk) _
  rw [harr, ← Finset.prod_mul_distrib, hlo, hhi,
    GapCouplingPiece_prod_blocks _ S hS.monotone _ _ (by omega)]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [hsucc]
  unfold GapCouplingPiece_wt
  exact GapCouplingPiece_prod_block (fun x => 2⁻¹ * (coin (lam / (1 + lam))).toMeasure {x}) B
    (g m) (S m) fun t ht => (hv m).2.2 t ht

lemma GapCouplingPiece_blk_nil (lam : ℝ) : GapCouplingPiece_blk lam {[]} = 0 := by
  unfold GapCouplingPiece_blk
  rw [Measure.map_apply (GapCouplingPiece_meas_enc 0) (MeasurableSet.of_discrete)]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [GapCouplingPiece_ae_good lam] with e he h
  exact GapCouplingPiece_enc_ne he 0 h

lemma GapCouplingPiece_blk_wt (lam : ℝ) (l : List Bool) (hl : l ≠ []) :
    GapCouplingPiece_blk lam {l} = GapCouplingPiece_wt lam l := by
  have h := GapCouplingPiece_cyl lam (fun _ => l) (fun _ => hl) 0
  have e : Finset.Ico (-((0 : ℕ) : ℤ)) (((0 : ℕ) : ℤ) + 1) = {0} := by
    ext t
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [e, Finset.prod_singleton] at h
  rw [← h]
  unfold GapCouplingPiece_blk
  rw [Measure.map_apply (GapCouplingPiece_meas_enc 0) (MeasurableSet.of_discrete)]
  refine congrArg _ (Set.ext fun x => ?_)
  simp

/-- The blocks are independent and identically distributed. -/
lemma GapCouplingPiece_law_enc (lam : ℝ) :
    (GapCouplingPiece_site lam).map (fun e m => GapCouplingPiece_enc e m)
      = Measure.infinitePi fun _ : ℤ => GapCouplingPiece_blk lam := by
  have hm : Measurable fun (e : GapCouplingPiece_X) (m : ℤ) => GapCouplingPiece_enc e m :=
    measurable_pi_iff.2 GapCouplingPiece_meas_enc
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  obtain ⟨M, hM⟩ : ∃ M : ℕ, s ⊆ Finset.Ico (-(M : ℤ)) (M + 1) := by
    refine ⟨s.sup Int.natAbs, fun x hx => ?_⟩
    have := Finset.le_sup (f := Int.natAbs) hx
    rw [Finset.mem_Ico]
    omega
  set J := Finset.Ico (-(M : ℤ)) (M + 1) with hJ
  have hmJ : Measurable fun (e : GapCouplingPiece_X) (m : J) => GapCouplingPiece_enc e m :=
    measurable_pi_iff.2 fun m => GapCouplingPiece_meas_enc m
  have hmarg : (GapCouplingPiece_site lam).map (fun e (m : J) => GapCouplingPiece_enc e m)
      = Measure.pi fun _ : J => GapCouplingPiece_blk lam := by
    refine Measure.ext_of_singleton fun c => ?_
    rw [Measure.map_apply hmJ (measurableSet_singleton c), Measure.pi_singleton]
    by_cases hc : ∃ m : J, c m = []
    · obtain ⟨m, hmc⟩ := hc
      rw [Finset.prod_eq_zero (Finset.mem_univ m) (by rw [hmc, GapCouplingPiece_blk_nil])]
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [GapCouplingPiece_ae_good lam] with e he h
      have := congrFun h m
      rw [hmc] at this
      exact GapCouplingPiece_enc_ne he _ this
    · push Not at hc
      obtain ⟨g, hg⟩ : ∃ g : ℤ → List Bool, g = fun m => if h : m ∈ J then c ⟨m, h⟩ else [true] :=
        ⟨_, rfl⟩
      have hgne : ∀ m, g m ≠ [] := by
        intro m
        rw [hg]
        by_cases h : m ∈ J
        · simp only [dite_eq_left h]; exact hc _
        · simp only [dite_eq_right h]; exact List.cons_ne_nil _ _
      have hgc : ∀ m : J, g m = c m := fun m => by
        rw [hg]
        simp only [dite_eq_left m.2, Subtype.coe_eta]
      have e1 : (fun e (m : J) => GapCouplingPiece_enc e m) ⁻¹' {c}
          = {e | ∀ m ∈ Finset.Ico (-(M : ℤ)) (M + 1), GapCouplingPiece_enc e m = g m} := by
        ext e
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · intro h m hm'
          rw [hgc ⟨m, hm'⟩]
          exact congrFun h ⟨m, hm'⟩
        · intro h
          funext m
          rw [← hgc m]
          exact h m m.2
      rw [e1, GapCouplingPiece_cyl lam g hgne M, ← hJ, ← Finset.prod_coe_sort J]
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [hgc, GapCouplingPiece_blk_wt lam _ (hc m)]
  classical
  have e2 : (s : Set ℤ).pi t
      = (fun (g : ℤ → List Bool) (m : J) => g m) ⁻¹'
          (Set.univ.pi fun m : J => if (m : ℤ) ∈ s then t m else Set.univ) := by
    ext g
    simp only [Set.mem_pi, Set.mem_preimage, Set.mem_univ, true_implies, Finset.mem_coe]
    constructor
    · intro h m
      split_ifs with hm'
      · exact h _ hm'
      · exact Set.mem_univ _
    · intro h i hi
      have := h ⟨i, hM hi⟩
      rwa [ite_eq_left hi] at this
  have hr : Measurable fun (g : ℤ → List Bool) (m : J) => g m :=
    measurable_pi_iff.2 fun m => measurable_pi_apply _
  have hmeas : MeasurableSet
      (Set.univ.pi fun m : J => if (m : ℤ) ∈ s then t m else Set.univ) := by
    exact MeasurableSet.of_discrete
  rw [e2, ← Measure.map_apply hr hmeas, Measure.map_map hr hm]
  change (GapCouplingPiece_site lam).map (fun e (m : J) => GapCouplingPiece_enc e m) _ = _
  rw [hmarg, Measure.pi_pi,
    Finset.prod_coe_sort J fun m => GapCouplingPiece_blk lam (if m ∈ s then t m else Set.univ)]
  rw [← Finset.prod_subset hM fun x _ hx => by rw [ite_eq_right hx, measure_univ]]
  exact Finset.prod_congr rfl fun x hx => by rw [ite_eq_left hx]

/-- Independent blocks give stacks with the law of one site. -/
lemma GapCouplingPiece_law_dec (lam : ℝ) :
    MeasurePreserving GapCouplingPiece_dec
      (Measure.infinitePi fun _ : ℤ => GapCouplingPiece_blk lam) (GapCouplingPiece_site lam) := by
  have hm : Measurable fun (e : GapCouplingPiece_X) (m : ℤ) => GapCouplingPiece_enc e m :=
    measurable_pi_iff.2 GapCouplingPiece_meas_enc
  refine ⟨GapCouplingPiece_meas_dec, ?_⟩
  rw [← GapCouplingPiece_law_enc, Measure.map_map GapCouplingPiece_meas_dec hm]
  have h : (GapCouplingPiece_dec ∘ fun e m => GapCouplingPiece_enc e m)
      =ᵐ[GapCouplingPiece_site lam] id := by
    filter_upwards [GapCouplingPiece_ae_good lam] with e he
    exact GapCouplingPiece_dec_enc he
  rw [Measure.map_congr h, Measure.map_id]

/-! ### The copies at one site -/

/-- The ranges of indices are disjoint. -/
def GapCouplingPiece_Disj {K : ℕ} (r : Fin K → ℕ) (δ : Fin K → ℤ) : Prop :=
  ∀ j j', j ≠ j' → (r j : ℤ) + r j' < |δ j - δ j'|

/-- The copies at one site: `y none` are the given stacks, `y (some j)` are fresh ones. -/
noncomputable def GapCouplingPiece_Phi {K : ℕ} (r : Fin K → ℕ) (δ : Fin K → ℤ)
    (y : Option (Fin K) → GapCouplingPiece_X) : Fin K → GapCouplingPiece_X :=
  open Classical in
  if GapCouplingPiece_Disj r δ then fun j => GapCouplingPiece_dec fun m =>
    if -(r j : ℤ) ≤ m ∧ m ≤ r j then GapCouplingPiece_enc (y none) (δ j + m)
    else GapCouplingPiece_enc (y (some j)) m
  else fun j => y (some j)

lemma GapCouplingPiece_meas_Phi {K : ℕ} (r : Fin K → ℕ) :
    Measurable fun p : (Fin K → ℤ) × (Option (Fin K) → GapCouplingPiece_X) =>
      GapCouplingPiece_Phi r p.1 p.2 := by
  refine measurable_from_prod_countable_right fun δ => ?_
  unfold GapCouplingPiece_Phi
  by_cases h : GapCouplingPiece_Disj r δ
  · simp only [ite_eq_left h]
    refine measurable_pi_iff.2 fun j => GapCouplingPiece_meas_dec.comp
      (measurable_pi_iff.2 fun m => ?_)
    have hpick : ∀ (o : Option (Fin K)) (i : ℤ),
        Measurable fun y : Option (Fin K) → GapCouplingPiece_X => GapCouplingPiece_enc (y o) i :=
      fun o i => Measurable.comp (g := fun e => GapCouplingPiece_enc e i)
        (f := fun y : Option (Fin K) → GapCouplingPiece_X => y o)
        (GapCouplingPiece_meas_enc i) (measurable_pi_apply o)
    split_ifs
    · exact hpick none _
    · exact hpick (some j) m
  · simp only [ite_eq_right h]
    exact measurable_pi_iff.2 fun j => measurable_pi_apply _

lemma GapCouplingPiece_Phi_law {K : ℕ} (lam : ℝ) (r : Fin K → ℕ) (δ : Fin K → ℤ) :
    MeasurePreserving (GapCouplingPiece_Phi r δ)
      (Measure.infinitePi fun _ : Option (Fin K) => GapCouplingPiece_site lam)
      (Measure.infinitePi fun _ : Fin K => GapCouplingPiece_site lam) := by
  have hm : Measurable (GapCouplingPiece_Phi r δ) :=
    Measurable.comp
      (g := fun p : (Fin K → ℤ) × (Option (Fin K) → GapCouplingPiece_X) =>
        GapCouplingPiece_Phi r p.1 p.2)
      (f := fun y => (δ, y)) (GapCouplingPiece_meas_Phi r)
      (measurable_const.prodMk measurable_id)
  refine ⟨hm, ?_⟩
  by_cases h : GapCouplingPiece_Disj r δ
  swap
  · have e : GapCouplingPiece_Phi r δ = fun y j => y (some j) := by
      funext y
      unfold GapCouplingPiece_Phi
      rw [ite_eq_right h]
    rw [e]
    exact Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : Option (Fin K) => GapCouplingPiece_site lam) (Option.some_injective _)
  set ν := GapCouplingPiece_blk lam with hν
  -- the blocks of the given and of the fresh stacks are one independent family
  have h1 : (Measure.infinitePi fun _ : Option (Fin K) => GapCouplingPiece_site lam).map
        (fun y o m => GapCouplingPiece_enc (y o) m)
      = Measure.infinitePi fun _ : Option (Fin K) => Measure.infinitePi fun _ : ℤ => ν := by
    have := Measure.infinitePi_map_pi
      (μ := fun _ : Option (Fin K) => GapCouplingPiece_site lam)
      (f := fun _ (e : GapCouplingPiece_X) m => GapCouplingPiece_enc e m)
      (fun _ => measurable_pi_iff.2 GapCouplingPiece_meas_enc)
    rw [this]
    exact congrArg _ (funext fun _ => GapCouplingPiece_law_enc lam)
  have h2 : (Measure.infinitePi fun _ : Option (Fin K) => Measure.infinitePi fun _ : ℤ => ν).map
        (MeasurableEquiv.curry (Option (Fin K)) ℤ (List Bool)).symm
      = Measure.infinitePi fun _ : Option (Fin K) × ℤ => ν :=
    Measure.infinitePi_map_curry_symm (fun (_ : Option (Fin K)) (_ : ℤ) => ν)
  set φ : Fin K × ℤ → Option (Fin K) × ℤ := fun p =>
    if -(r p.1 : ℤ) ≤ p.2 ∧ p.2 ≤ r p.1 then (none, δ p.1 + p.2) else (some p.1, p.2) with hφ
  have hinj : Function.Injective φ := by
    rintro ⟨j, m⟩ ⟨j', m'⟩ he
    simp only [hφ] at he
    split_ifs at he with a b b
    · have he2 : δ j + m = δ j' + m' := (Prod.mk.injEq _ _ _ _ ▸ he).2
      by_cases hj : j = j'
      · subst hj
        rw [Prod.mk.injEq]
        exact ⟨rfl, by omega⟩
      · have h3 := h j j' hj
        have h4 : |δ j - δ j'| ≤ (r j : ℤ) + r j' := abs_le.2 ⟨by omega, by omega⟩
        omega
    · exact absurd (Prod.mk.injEq _ _ _ _ ▸ he).1 (by simp)
    · exact absurd (Prod.mk.injEq _ _ _ _ ▸ he).1 (by simp)
    · rw [Prod.mk.injEq, Option.some.injEq] at he
      rw [Prod.mk.injEq]
      exact he
  have h3 := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Option (Fin K) × ℤ => ν) hinj
  have h4 : (Measure.infinitePi fun _ : Fin K × ℤ => ν).map
        (MeasurableEquiv.curry (Fin K) ℤ (List Bool))
      = Measure.infinitePi fun _ : Fin K => Measure.infinitePi fun _ : ℤ => ν :=
    Measure.infinitePi_map_curry (fun (_ : Fin K) (_ : ℤ) => ν)
  have h5 : (Measure.infinitePi fun _ : Fin K => Measure.infinitePi fun _ : ℤ => ν).map
        (fun g j => GapCouplingPiece_dec (g j))
      = Measure.infinitePi fun _ : Fin K => GapCouplingPiece_site lam := by
    have := Measure.infinitePi_map_pi
      (μ := fun _ : Fin K => Measure.infinitePi fun _ : ℤ => ν)
      (f := fun _ => GapCouplingPiece_dec) (fun _ => GapCouplingPiece_meas_dec)
    rw [this]
    exact congrArg _ (funext fun _ => (GapCouplingPiece_law_dec lam).map_eq)
  have m1 : Measurable fun (y : Option (Fin K) → GapCouplingPiece_X) o m =>
      GapCouplingPiece_enc (y o) m :=
    measurable_pi_iff.2 fun o => measurable_pi_iff.2 fun m =>
      (GapCouplingPiece_meas_enc m).comp (measurable_pi_apply o)
  have m2 := (MeasurableEquiv.curry (Option (Fin K)) ℤ (List Bool)).symm.measurable
  have m3 : Measurable fun (g : Option (Fin K) × ℤ → List Bool) (p : Fin K × ℤ) => g (φ p) :=
    measurable_pi_iff.2 fun p => measurable_pi_apply _
  have m4 := (MeasurableEquiv.curry (Fin K) ℤ (List Bool)).measurable
  have m5 : Measurable fun (g : Fin K → ℤ → List Bool) j => GapCouplingPiece_dec (g j) :=
    measurable_pi_iff.2 fun j => GapCouplingPiece_meas_dec.comp (measurable_pi_apply j)
  have e : GapCouplingPiece_Phi r δ
      = (fun (g : Fin K → ℤ → List Bool) j => GapCouplingPiece_dec (g j)) ∘
        (MeasurableEquiv.curry (Fin K) ℤ (List Bool)) ∘
        (fun (g : Option (Fin K) × ℤ → List Bool) (p : Fin K × ℤ) => g (φ p)) ∘
        (MeasurableEquiv.curry (Option (Fin K)) ℤ (List Bool)).symm ∘
        (fun (y : Option (Fin K) → GapCouplingPiece_X) o m => GapCouplingPiece_enc (y o) m) := by
    funext y j
    unfold GapCouplingPiece_Phi
    rw [ite_eq_left h]
    refine congrArg GapCouplingPiece_dec (funext fun m => ?_)
    change _ = Function.uncurry (fun o m => GapCouplingPiece_enc (y o) m) (φ (j, m))
    simp only [hφ]
    split_ifs <;> rfl
  rw [e, ← Measure.map_map m5 (m4.comp (m3.comp (m2.comp m1))),
    ← Measure.map_map m4 (m3.comp (m2.comp m1)), ← Measure.map_map m3 (m2.comp m1),
    ← Measure.map_map m2 m1, h1, h2, h3, h4, h5]

/-! ### Sites one after the other -/

/-- Drawing one coordinate afresh keeps a product law. -/
lemma GapCouplingPiece_resample {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (s0 : ℤ) :
    MeasurePreserving (fun p : (ℤ → X) × X => Function.update p.1 s0 p.2)
      ((Measure.infinitePi fun _ : ℤ => μ).prod μ) (Measure.infinitePi fun _ : ℤ => μ) := by
  have hm : Measurable fun p : (ℤ → X) × X => Function.update p.1 s0 p.2 := by
    refine measurable_pi_iff.2 fun s => ?_
    by_cases h : s = s0
    · subst h
      simp only [Function.update_self]
      exact measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply s).comp measurable_fst
  refine ⟨hm, Measure.eq_infinitePi _ fun S t ht => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi S.countable_toSet fun s _ => ht s)]
  by_cases h : s0 ∈ S
  · have e : (fun p : (ℤ → X) × X => Function.update p.1 s0 p.2) ⁻¹' ((S : Set ℤ).pi t)
        = ((S.erase s0 : Finset ℤ) : Set ℤ).pi t ×ˢ t s0 := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.coe_erase, Set.mem_sdiff,
        Finset.mem_coe, Set.mem_singleton_iff]
      constructor
      · intro H
        refine ⟨fun s hs => ?_, ?_⟩
        · have := H s hs.1
          rwa [Function.update_of_ne hs.2] at this
        · have := H s0 h
          rwa [Function.update_self] at this
      · intro H s hs
        by_cases hss : s = s0
        · subst hss
          rw [Function.update_self]
          exact H.2
        · rw [Function.update_of_ne hss]
          exact H.1 s ⟨hs, hss⟩
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun s _ => ht s,
      Finset.prod_erase_mul S (fun s => μ (t s)) h]
  · have e : (fun p : (ℤ → X) × X => Function.update p.1 s0 p.2) ⁻¹' ((S : Set ℤ).pi t)
        = (S : Set ℤ).pi t ×ˢ Set.univ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Set.mem_univ, and_true,
        Finset.mem_coe]
      refine forall₂_congr fun s hs => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hs h)]
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun s _ => ht s, measure_univ, mul_one]

/-- Coordinates transformed one by one, each in a way fixed by the coordinates below it, by maps
which carry `μ` to `ν`: the images are independent with the law `ν`. -/
lemma GapCouplingPiece_adapted {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure V) [IsProbabilityMeasure ν]
    (Ψ : ℤ → (ℤ → X) → X → V)
    (hΨ : ∀ x, Measurable fun p : (ℤ → X) × X => Ψ x p.1 p.2)
    (hmp : ∀ x w, MeasurePreserving (Ψ x w) μ ν)
    (hpre : ∀ x (w w' : ℤ → X), (∀ t < x, w t = w' t) → Ψ x w = Ψ x w') :
    MeasurePreserving (fun (w : ℤ → X) x => Ψ x w (w x)) (Measure.infinitePi fun _ : ℤ => μ)
      (Measure.infinitePi fun _ : ℤ => ν) := by
  have hone : ∀ x, Measurable fun w : ℤ → X => Ψ x w (w x) := fun x =>
    (hΨ x).comp (measurable_id.prodMk (measurable_pi_apply x))
  have hm : Measurable fun (w : ℤ → X) x => Ψ x w (w x) := measurable_pi_iff.2 hone
  refine ⟨hm, Measure.eq_infinitePi _ fun S t ht => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi S.countable_toSet fun s _ => ht s)]
  have key : ∀ S : Finset ℤ, (Measure.infinitePi fun _ : ℤ => μ)
      {w | ∀ x ∈ S, Ψ x w (w x) ∈ t x} = ∏ x ∈ S, ν (t x) := by
    intro S
    induction S using Finset.induction_on_max with
    | empty => simp
    | insert a s hlt ih =>
      have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
      set P := Measure.infinitePi fun _ : ℤ => μ with hP
      set E : Set (ℤ → X) := {w | ∀ x ∈ s, Ψ x w (w x) ∈ t x} with hE
      have hEm : MeasurableSet E := by
        have e : E = ⋂ x ∈ s, (fun w : ℤ → X => Ψ x w (w x)) ⁻¹' t x := by
          ext w
          simp [hE]
        rw [e]
        exact s.measurableSet_biInter fun x _ => hone x (ht x)
      have hF : MeasurableSet {w : ℤ → X | ∀ x ∈ insert a s, Ψ x w (w x) ∈ t x} := by
        have e : {w : ℤ → X | ∀ x ∈ insert a s, Ψ x w (w x) ∈ t x}
            = ⋂ x ∈ insert a s, (fun w : ℤ → X => Ψ x w (w x)) ⁻¹' t x := by
          ext w
          simp
        rw [e]
        exact (insert a s).measurableSet_biInter fun x _ => hone x (ht x)
      have hR := GapCouplingPiece_resample μ a
      set G : Set ((ℤ → X) × X) := {p | p.1 ∈ E ∧ Ψ a p.1 p.2 ∈ t a} with hG
      have hGm : MeasurableSet G := (measurable_fst hEm).inter (hΨ a (ht a))
      have hpreG : (fun p : (ℤ → X) × X => Function.update p.1 a p.2) ⁻¹'
          {w : ℤ → X | ∀ x ∈ insert a s, Ψ x w (w x) ∈ t x} = G := by
        ext ⟨w, y⟩
        have h1 : Ψ a (Function.update w a y) = Ψ a w :=
          hpre a _ _ fun u hu => Function.update_of_ne (ne_of_lt hu) _ _
        have h2 : ∀ x ∈ s, Ψ x (Function.update w a y) (Function.update w a y x)
            = Ψ x w (w x) := by
          intro x hx
          have h3 : Ψ x (Function.update w a y) = Ψ x w :=
            hpre x _ _ fun u hu =>
              Function.update_of_ne (ne_of_lt (lt_trans hu (hlt x hx))) _ _
          rw [h3, Function.update_of_ne (ne_of_lt (hlt x hx))]
        simp only [hG, hE, Set.mem_preimage, Set.mem_ofPred_eq, Finset.forall_mem_insert,
          Function.update_self, h1]
        rw [and_comm]
        exact and_congr_left' (forall₂_congr fun x hx => by rw [h2 x hx])
      rw [← hR.measure_preimage hF.nullMeasurableSet, hpreG, Measure.prod_apply hGm]
      have hsec : ∀ w : ℤ → X, μ (Prod.mk w ⁻¹' G)
          = E.indicator (fun _ => ν (t a)) w := by
        intro w
        by_cases hw : w ∈ E
        · have e : Prod.mk w ⁻¹' G = Ψ a w ⁻¹' t a := by
            ext y
            simp [hG, hw]
          rw [e, Set.indicator_of_mem hw]
          exact (hmp a w).measure_preimage (ht a).nullMeasurableSet
        · have e : Prod.mk w ⁻¹' G = ∅ := by
            ext y
            simp [hG, hw]
          rw [e, Set.indicator_of_notMem hw, measure_empty]
      rw [lintegral_congr hsec, lintegral_indicator_const hEm, ih, Finset.prod_insert ha]
  have e : (fun (w : ℤ → X) x => Ψ x w (w x)) ⁻¹' ((S : Set ℤ).pi t)
      = {w | ∀ x ∈ S, Ψ x w (w x) ∈ t x} := by
    ext w
    simp [Set.mem_pi]
  rw [e, key S]

/-! ### From sites to environments -/

/-- The environment with the given stacks at every site. -/
def GapCouplingPiece_env (a : ℤ → GapCouplingPiece_X) : LineEnv :=
  (fun x => (a x).1, fun x => (a x).2)

lemma GapCouplingPiece_meas_env : Measurable GapCouplingPiece_env :=
  Measurable.prodMk (measurable_pi_iff.2 fun x => measurable_fst.comp (measurable_pi_apply x))
    (measurable_pi_iff.2 fun x => measurable_snd.comp (measurable_pi_apply x))

lemma GapCouplingPiece_env_law (lam : ℝ) :
    (Measure.infinitePi fun _ : ℤ => GapCouplingPiece_site lam).map GapCouplingPiece_env
      = GapCouplingPiece_law lam := by
  have hz : Measurable fun (ω : LineEnv) (x : ℤ) => ((ω.1 x, ω.2 x) : GapCouplingPiece_X) :=
    measurable_pi_iff.2 fun x => Measurable.prodMk
      ((measurable_pi_apply x).comp measurable_fst) ((measurable_pi_apply x).comp measurable_snd)
  have hlaw : GapCouplingPiece_law lam = (Measure.infinitePi fun _ : ℤ => pinSite).prod
      (Measure.infinitePi fun _ : ℤ => GapCouplingPiece_bit lam) := rfl
  have h : (GapCouplingPiece_law lam).map (fun (ω : LineEnv) (x : ℤ) => ((ω.1 x, ω.2 x) : GapCouplingPiece_X))
      = Measure.infinitePi fun _ : ℤ => GapCouplingPiece_site lam := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    rw [Measure.map_apply hz (MeasurableSet.pi s.countable_toSet fun x _ => ht x), hlaw]
    have r1 : Measurable fun (a : ℤ → ℤ → Bool) (x : s) => a x :=
      measurable_pi_iff.2 fun x => measurable_pi_apply _
    have hrest : MeasurePreserving
        (Prod.map (fun (a : ℤ → ℤ → Bool) (x : s) => a x) (fun (a : ℤ → ℤ → Bool) (x : s) => a x))
        ((Measure.infinitePi fun _ : ℤ => pinSite).prod
          (Measure.infinitePi fun _ : ℤ => GapCouplingPiece_bit lam))
        ((Measure.pi fun _ : s => pinSite).prod
          (Measure.pi fun _ : s => GapCouplingPiece_bit lam)) := by
      refine MeasurePreserving.prod ⟨r1, ?_⟩ ⟨r1, ?_⟩
      · exact Measure.infinitePi_map_restrict (μ := fun _ : ℤ => pinSite) (I := s)
      · exact Measure.infinitePi_map_restrict (μ := fun _ : ℤ => GapCouplingPiece_bit lam) (I := s)
    have hfin := (measurePreserving_arrowProdEquivProdArrow (ℤ → Bool) (ℤ → Bool) s
      (fun _ => pinSite) (fun _ => GapCouplingPiece_bit lam)).symm
    have hcomp := hfin.comp hrest
    have hbox : MeasurableSet (Set.univ.pi fun x : s => t x) :=
      MeasurableSet.univ_pi fun x => ht _
    have e : (fun (ω : LineEnv) (x : ℤ) => ((ω.1 x, ω.2 x) : GapCouplingPiece_X)) ⁻¹'
          ((s : Set ℤ).pi t)
        = ((MeasurableEquiv.arrowProdEquivProdArrow (ℤ → Bool) (ℤ → Bool) s).symm ∘
            Prod.map (fun (a : ℤ → ℤ → Bool) (x : s) => a x)
              (fun (a : ℤ → ℤ → Bool) (x : s) => a x)) ⁻¹' (Set.univ.pi fun x : s => t x) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe,
        Subtype.forall]
      rfl
    rw [e, hcomp.measure_preimage hbox.nullMeasurableSet, Measure.pi_pi]
    exact Finset.prod_coe_sort s fun x => GapCouplingPiece_site lam (t x)
  rw [← h, Measure.map_map GapCouplingPiece_meas_env hz]
  have e : (GapCouplingPiece_env ∘ fun (ω : LineEnv) (x : ℤ) =>
      ((ω.1 x, ω.2 x) : GapCouplingPiece_X)) = id := rfl
  rw [e, Measure.map_id]

/-! ### The coupling -/

set_option maxHeartbeats 1600000 in
lemma GapCouplingPiece_walk (lam : ℝ) :
    ∀ (n K : ℕ) (δ : Fin K → ℕ → LineEnv → ℤ),
    (∀ j i, Measurable (δ j i)) →
    (∀ (j : Fin K) (i : ℕ) (ω ω' : LineEnv),
      (∀ x : ℤ, 1 ≤ x → x ≤ i → ω.1 x = ω'.1 x ∧ ω.2 x = ω'.2 x) → δ j i ω = δ j i ω') →
    ∀ r : Fin K → ℕ,
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (μ : Measure Ω') (ω₀ : Ω' → LineEnv)
      (W : Fin K → Ω' → LineEnv), IsProbabilityMeasure μ ∧ Measurable ω₀ ∧
      (∀ j, Measurable (W j)) ∧ μ.map ω₀ = GapCouplingPiece_law lam ∧ (∀ j, μ.map (W j) = GapCouplingPiece_law lam) ∧
      iIndepFun W μ ∧
      ∀ᵐ w ∂μ, ∀ i < n,
        (∀ j j', j ≠ j' → (r j : ℤ) + r j' < |δ j i (ω₀ w) - δ j' i (ω₀ w)|) →
        ∀ j,
          let e := readFrom (ω₀ w) (i + 1) (leftIdx ((ω₀ w).1 (i + 1)) (δ j i (ω₀ w)))
          ∀ k : ℤ, leftIdx e.1 (-(r j : ℤ)) ≤ k → k < leftIdx e.1 ((r j : ℤ) + 1) →
            (W j w).1 (i + 1) k = e.1 k ∧ (W j w).2 (i + 1) k = e.2 k := by
  intro n K δ hδm hδa r
  classical
  set σ := GapCouplingPiece_site lam with hσ
  set μH : Measure (Option (Fin K) → GapCouplingPiece_X) :=
    Measure.infinitePi fun _ : Option (Fin K) => σ with hμH
  set ν : Measure (Fin K → GapCouplingPiece_X) := Measure.infinitePi fun _ : Fin K => σ with hν
  set μ := Measure.infinitePi fun _ : ℤ => μH with hμ
  set ω₀ : (ℤ → Option (Fin K) → GapCouplingPiece_X) → LineEnv :=
    fun w => GapCouplingPiece_env fun x => w x none with hω₀
  set Ψ : ℤ → (ℤ → Option (Fin K) → GapCouplingPiece_X) →
      (Option (Fin K) → GapCouplingPiece_X) → Fin K → GapCouplingPiece_X := fun x w y =>
    if 1 ≤ x ∧ x ≤ n then GapCouplingPiece_Phi r (fun j => δ j (x - 1).toNat (ω₀ w)) y
    else fun j => y (some j) with hΨ
  set W : Fin K → (ℤ → Option (Fin K) → GapCouplingPiece_X) → LineEnv :=
    fun j w => GapCouplingPiece_env fun x => Ψ x w (w x) j with hW
  have hω₀m : Measurable ω₀ := GapCouplingPiece_meas_env.comp
    (measurable_pi_iff.2 fun x => (measurable_pi_apply none).comp (measurable_pi_apply x))
  have hΨm : ∀ x, Measurable fun p : (ℤ → Option (Fin K) → GapCouplingPiece_X) ×
      (Option (Fin K) → GapCouplingPiece_X) => Ψ x p.1 p.2 := by
    intro x
    simp only [hΨ]
    split_ifs
    · have hD : Measurable fun p : (ℤ → Option (Fin K) → GapCouplingPiece_X) ×
          (Option (Fin K) → GapCouplingPiece_X) => fun j => δ j (x - 1).toNat (ω₀ p.1) :=
        measurable_pi_iff.2 fun j => (hδm j (x - 1).toNat).comp (hω₀m.comp measurable_fst)
      exact Measurable.comp
        (g := fun q : (Fin K → ℤ) × (Option (Fin K) → GapCouplingPiece_X) =>
          GapCouplingPiece_Phi r q.1 q.2)
        (GapCouplingPiece_meas_Phi r) (hD.prodMk measurable_snd)
    · exact measurable_pi_iff.2 fun j => (measurable_pi_apply _).comp measurable_snd
  have hΨmp : ∀ x w, MeasurePreserving (Ψ x w) μH ν := by
    intro x w
    simp only [hΨ]
    split_ifs
    · exact GapCouplingPiece_Phi_law lam r _
    · have hm : Measurable fun (y : Option (Fin K) → GapCouplingPiece_X) (j : Fin K) =>
          y (some j) := measurable_pi_iff.2 fun j => measurable_pi_apply _
      exact ⟨hm, Measure.map_infinitePi_infinitePi_of_inj
        (P := fun _ : Option (Fin K) => σ) (Option.some_injective _)⟩
  have hΨpre : ∀ x (w w' : ℤ → Option (Fin K) → GapCouplingPiece_X), (∀ t < x, w t = w' t) →
      Ψ x w = Ψ x w' := by
    intro x w w' h
    simp only [hΨ]
    by_cases hx : 1 ≤ x ∧ x ≤ n
    · have e : ∀ j, δ j (x - 1).toNat (ω₀ w) = δ j (x - 1).toNat (ω₀ w') := by
        intro j
        refine hδa j _ _ _ fun z hz hz' => ?_
        have h1 : w z = w' z := h z (by omega)
        simp only [hω₀, GapCouplingPiece_env, h1, and_self]
      simp only [ite_eq_left hx, e]
    · simp only [ite_eq_right hx]
  have hall : MeasurePreserving (fun w x => Ψ x w (w x)) μ
      (Measure.infinitePi fun _ : ℤ => ν) :=
    GapCouplingPiece_adapted μH ν Ψ hΨm hΨmp hΨpre
  have hWm : ∀ j, Measurable (W j) := fun j => GapCouplingPiece_meas_env.comp
    (measurable_pi_iff.2 fun x =>
      (measurable_pi_apply j).comp ((measurable_pi_apply x).comp hall.measurable))
  -- the copies are independent environments
  have hjoint : μ.map (fun w j => W j w) = Measure.infinitePi fun _ : Fin K => GapCouplingPiece_law lam := by
    have m2 := (MeasurableEquiv.curry ℤ (Fin K) GapCouplingPiece_X).symm.measurable
    have m3 : Measurable fun (g : ℤ × Fin K → GapCouplingPiece_X) (p : Fin K × ℤ) => g p.swap :=
      measurable_pi_iff.2 fun p => measurable_pi_apply _
    have m4 := (MeasurableEquiv.curry (Fin K) ℤ GapCouplingPiece_X).measurable
    have m5 : Measurable fun (g : Fin K → ℤ → GapCouplingPiece_X) j =>
        GapCouplingPiece_env (g j) :=
      measurable_pi_iff.2 fun j => GapCouplingPiece_meas_env.comp (measurable_pi_apply j)
    have h2 : (Measure.infinitePi fun _ : ℤ => ν).map
          (MeasurableEquiv.curry ℤ (Fin K) GapCouplingPiece_X).symm
        = Measure.infinitePi fun _ : ℤ × Fin K => σ :=
      Measure.infinitePi_map_curry_symm (fun (_ : ℤ) (_ : Fin K) => σ)
    have h3 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ × Fin K => σ)
      (f := (Prod.swap : Fin K × ℤ → ℤ × Fin K)) Prod.swap_injective
    have h4 : (Measure.infinitePi fun _ : Fin K × ℤ => σ).map
          (MeasurableEquiv.curry (Fin K) ℤ GapCouplingPiece_X)
        = Measure.infinitePi fun _ : Fin K => Measure.infinitePi fun _ : ℤ => σ :=
      Measure.infinitePi_map_curry (fun (_ : Fin K) (_ : ℤ) => σ)
    have h5 : (Measure.infinitePi fun _ : Fin K => Measure.infinitePi fun _ : ℤ => σ).map
          (fun g j => GapCouplingPiece_env (g j))
        = Measure.infinitePi fun _ : Fin K => GapCouplingPiece_law lam := by
      have := Measure.infinitePi_map_pi
        (μ := fun _ : Fin K => Measure.infinitePi fun _ : ℤ => σ)
        (f := fun _ => GapCouplingPiece_env) (fun _ => GapCouplingPiece_meas_env)
      rw [this]
      exact congrArg _ (funext fun _ => GapCouplingPiece_env_law lam)
    have e : (fun w j => W j w)
        = (fun (g : Fin K → ℤ → GapCouplingPiece_X) j => GapCouplingPiece_env (g j)) ∘
          (MeasurableEquiv.curry (Fin K) ℤ GapCouplingPiece_X) ∘
          (fun (g : ℤ × Fin K → GapCouplingPiece_X) (p : Fin K × ℤ) => g p.swap) ∘
          (MeasurableEquiv.curry ℤ (Fin K) GapCouplingPiece_X).symm ∘
          (fun w x => Ψ x w (w x)) := rfl
    have m1 := hall.measurable
    rw [e, ← Measure.map_map m5 (m4.comp (m3.comp (m2.comp m1))),
      ← Measure.map_map m4 (m3.comp (m2.comp m1)), ← Measure.map_map m3 (m2.comp m1),
      ← Measure.map_map m2 m1, hall.map_eq, h2, h3, h4, h5]
  have hmarg : ∀ j, μ.map (W j) = GapCouplingPiece_law lam := by
    intro j
    have hj : Measurable fun w j => W j w := measurable_pi_iff.2 hWm
    have e : W j = (fun g : Fin K → LineEnv => g j) ∘ fun w j => W j w := rfl
    have : IsProbabilityMeasure (GapCouplingPiece_law lam) := by
      rw [← GapCouplingPiece_env_law lam]
      exact (Measure.isProbabilityMeasure_map_iff GapCouplingPiece_meas_env.aemeasurable).2
        inferInstance
    rw [e, ← Measure.map_map (measurable_pi_apply j) hj, hjoint]
    exact (measurePreserving_eval_infinitePi (fun _ : Fin K => GapCouplingPiece_law lam) j).map_eq
  have hω₀law : μ.map ω₀ = GapCouplingPiece_law lam := by
    have hfst : Measurable fun (w : ℤ → Option (Fin K) → GapCouplingPiece_X) x => w x none :=
      measurable_pi_iff.2 fun x => (measurable_pi_apply none).comp (measurable_pi_apply x)
    have e : ω₀ = GapCouplingPiece_env ∘ fun w x => w x none := rfl
    rw [e, ← Measure.map_map GapCouplingPiece_meas_env hfst]
    have h1 := Measure.infinitePi_map_pi (μ := fun _ : ℤ => μH)
      (f := fun _ (y : Option (Fin K) → GapCouplingPiece_X) => y none)
      (fun _ => measurable_pi_apply none)
    rw [h1]
    have h2 : (fun _ : ℤ => μH.map fun y => y none) = fun _ : ℤ => σ :=
      funext fun _ => (measurePreserving_eval_infinitePi (fun _ : Option (Fin K) => σ) none).map_eq
    rw [h2]
    exact GapCouplingPiece_env_law lam
  refine ⟨_, inferInstance, μ, ω₀, W, inferInstance, hω₀m, hWm, hω₀law, hmarg, ?_, ?_⟩
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map hWm, hjoint]
    exact congrArg _ (funext fun j => (hmarg j).symm)
  have hgood : ∀ᵐ w ∂μ, ∀ (x : ℤ) (o : Option (Fin K)), GapCouplingPiece_Good (w x o) := by
    refine ae_all_iff.2 fun x => ae_all_iff.2 fun o => ?_
    have h := (measurePreserving_eval_infinitePi (fun _ : Option (Fin K) => σ) o).comp
      (measurePreserving_eval_infinitePi (fun _ : ℤ => μH) x)
    exact h.quasiMeasurePreserving.ae (GapCouplingPiece_ae_good lam)
  filter_upwards [hgood] with w hw
  intro i hi hdisj j
  set D : Fin K → ℤ := fun j => δ j i (ω₀ w) with hD
  have hx : (1 : ℤ) ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ n := by omega
  have hidx : ((i : ℤ) + 1 - 1).toNat = i := by omega
  set e := w ((i : ℤ) + 1) none with he
  have hg : GapCouplingPiece_Good e := hw _ _
  have hf : GapCouplingPiece_Good (w ((i : ℤ) + 1) (some j)) := hw _ _
  have hsite : Ψ ((i : ℤ) + 1) w (w ((i : ℤ) + 1)) j
      = GapCouplingPiece_dec fun m =>
          if -(r j : ℤ) ≤ m ∧ m ≤ r j then GapCouplingPiece_enc e (D j + m)
          else GapCouplingPiece_enc (w ((i : ℤ) + 1) (some j)) m := by
    have hd : GapCouplingPiece_Disj r D := hdisj
    simp only [hΨ, ite_eq_left hx, hidx]
    unfold GapCouplingPiece_Phi
    rw [ite_eq_left hd]
  intro e' k hk1 hk2
  obtain ⟨hst, hdec⟩ := GapCouplingPiece_dec_shift hg (D j)
  have he' : e' = GapCouplingPiece_dec (fun m => GapCouplingPiece_enc e (D j + m)) := by
    rw [hdec]
    rfl
  have hgood' : GapCouplingPiece_Good e' := by
    have h0 : leftIdx e.1 (D j + 0) - leftIdx e.1 (D j) = 0 := by rw [add_zero, sub_self]
    refine ⟨?_, fun d => ?_⟩
    · change e.1 (leftIdx e.1 (D j) + 0) = false
      rw [add_zero]
      exact (GapCouplingPiece_spec hg _).1
    · refine ⟨leftIdx e.1 (D j + d) - leftIdx e.1 (D j), ?_, ?_⟩
      · change e.1 (leftIdx e.1 (D j) + (leftIdx e.1 (D j + d) - leftIdx e.1 (D j))) = false
        rw [add_sub_cancel]
        exact (GapCouplingPiece_spec hg _).1
      · change count (fun k => e.1 (leftIdx e.1 (D j) + k)) {false}
          (leftIdx e.1 (D j + d) - leftIdx e.1 (D j)) = d
        have h1 := Compare.count_shift e.1 {false} (-(leftIdx e.1 (D j)))
          (leftIdx e.1 (D j + d) - leftIdx e.1 (D j))
        have e1 : (fun l => e.1 (l - -(leftIdx e.1 (D j))))
            = fun k => e.1 (leftIdx e.1 (D j) + k) := by
          funext l
          rw [sub_neg_eq_add, add_comm]
        rw [e1, sub_neg_eq_add, neg_neg, sub_add_cancel] at h1
        rw [h1, (GapCouplingPiece_spec hg _).2, (GapCouplingPiece_spec hg _).2]
        ring
  have hleft : ∀ m, leftIdx e'.1 m
      = GapCouplingPiece_start (fun m => GapCouplingPiece_enc e (D j + m)) m := by
    intro m
    have h := GapCouplingPiece_dec_vals _ (fun m => GapCouplingPiece_enc_ne hg (D j + m)) m
    refine GapCouplingPiece_leftIdx_eq (by rw [he']; exact h.1) ?_
    have h1 : e'.1 (GapCouplingPiece_start (fun m => GapCouplingPiece_enc e (D j + m)) m) = false := by
      rw [he']
      exact h.1
    rw [hst] at h1 ⊢
    change count (fun k => e.1 (leftIdx e.1 (D j) + k)) {false}
      (leftIdx e.1 (D j + m) - leftIdx e.1 (D j)) = m
    have h2 := Compare.count_shift e.1 {false} (-(leftIdx e.1 (D j)))
      (leftIdx e.1 (D j + m) - leftIdx e.1 (D j))
    have e1 : (fun l => e.1 (l - -(leftIdx e.1 (D j))))
        = fun k => e.1 (leftIdx e.1 (D j) + k) := by
      funext l
      rw [sub_neg_eq_add, add_comm]
    rw [e1, sub_neg_eq_add, neg_neg, sub_add_cancel] at h2
    rw [h2, (GapCouplingPiece_spec hg _).2, (GapCouplingPiece_spec hg _).2]
    ring
  rw [hleft] at hk1 hk2
  have hwin := GapCouplingPiece_window
    (fun m => if -(r j : ℤ) ≤ m ∧ m ≤ r j then GapCouplingPiece_enc e (D j + m)
      else GapCouplingPiece_enc (w ((i : ℤ) + 1) (some j)) m)
    (fun m => GapCouplingPiece_enc e (D j + m))
    (fun m => by
      split_ifs
      · exact GapCouplingPiece_enc_ne hg _
      · exact GapCouplingPiece_enc_ne hf _)
    (fun m => GapCouplingPiece_enc_ne hg _) (r j)
    (fun m h1 h2 => ite_eq_left ⟨h1, h2⟩) k hk1 hk2
  rw [← hsite, ← he'] at hwin
  exact hwin

end ArwHyper.Paths

namespace ArwPaired

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwHyper

theorem WalkGapCoupling_holds : WalkGapCoupling := by
  intro M hM n K δ hδm hδa r
  obtain ⟨lam, _, hb, _⟩ := hM
  have e : lawLeft M = ArwHyper.Paths.GapCouplingPiece_law lam := by
    unfold lawLeft ArwHyper.Paths.GapCouplingPiece_law Model.all
    rw [hb]
  rw [e]
  exact ArwHyper.Paths.GapCouplingPiece_walk lam n K δ hδm hδa r

end ArwPaired
