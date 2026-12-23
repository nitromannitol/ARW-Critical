/-
Adding particles without bits preserves the law conditioned on no cycle.

As for the shift by the least solution, the event is cut according to the value of the solution `q`,
and the images of the pieces under the shift by `q` are disjoint and fill the event of no cycle up to
a null set.
-/
import ArwStacks.OrdinaryTranslate
import ArwStacks.LeastExists
import ArwStacks.ZeroBitTest
import ArwStacks.ShiftsPreserve
import ArwStacks.AllMeasurable

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

namespace Ord

variable (net : Net V A)

omit [Fintype V] [DecidableEq V] [(i : V) → Fintype (A i)]
  [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma shift_shift (m n m' n' : V → ℤ) (ω : Env A) :
    shift m n (shift m' n' ω) = shift (m' + m) (n' + n) ω := by
  refine Prod.ext ?_ ?_ <;> funext i k <;> simp [shift, shiftBits, add_assoc]

lemma shift_cancel (q : V → ℤ) (ω' : Env A) : shift q q (shift (-q) (-q) ω') = ω' := by
  rw [shift_shift, neg_add_cancel]
  refine Prod.ext ?_ ?_ <;> funext i k <;> simp [shift, shiftBits]

omit [DecidableEq V] [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma qsol_eq {e : Dirs A} {s q : V → ℤ} (h : IsLeast {x | net.Super0 e s x} q) :
    net.qsol e s = q := by
  have hex : ∃ x, IsLeast {x | net.Super0 e s x} x := ⟨q, h⟩
  unfold Net.qsol least
  rw [dite_eq_left hex]
  exact hex.choose_spec.unique h

/-- Least solutions for the zero-bit equation exist, after every shift. -/
def GoodZ (ω : Env A) : Prop :=
  ∀ s : V → ℤ, ∃ q, IsLeast {x | net.Super0 ω.1 s x} q

/-- The data before the shift by `q` have no cycle and solution `q`. -/
def Dset (s q : V → ℤ) : Set (Env A) :=
  {ω' | shift (-q) (-q) ω' ∈ net.Fev ∧ net.qsol (shift (-q) (-q) ω').1 s = q}

/-- Equations before and after the shift. -/
lemma sol_neg (s q : V → ℤ) (ω' : Env A)
    (h : ∀ j, s j + net.arr (shift (-q) (-q) ω').1 q j = q j) (j : V) :
    (-q) j = (-s) j + net.arr ω'.1 (-q) j := by
  have h1 := congrFun (arr_add net (shift (-q) (-q) ω').1 q (-q)) j
  have h2 : (fun i k => (shift (-q) (-q) ω').1 i (q i + k)) = ω'.1 := by
    conv_rhs => rw [← shift_cancel q ω']
    rfl
  rw [add_neg_cancel, h2] at h1
  have h0 : net.arr (shift (-q) (-q) ω').1 0 j = 0 := by simp [Net.arr, count]
  rw [h0, Pi.add_apply] at h1
  have := h j
  simp only [Pi.neg_apply]
  omega

/-- On `D(q)` the data have no cycle and `-q` is the least solution for the source `-s`. -/
lemma of_mem_Dset (s q : V → ℤ) (ω' : Env A) (hg : ∀ m n, GoodZ net (shift m n ω'))
    (h : ω' ∈ Dset net s q) : ω' ∈ net.Fev ∧ IsLeast {x | net.Super0 ω'.1 (-s) x} (-q) := by
  obtain ⟨hF, hq⟩ := h
  set ω := shift (-q) (-q) ω' with hω
  obtain ⟨q0, hq0⟩ := hg (-q) (-q) s
  rw [← hω] at hq0
  have hlq : IsLeast {x | net.Super0 ω.1 s x} q := by
    have : q0 = q := (qsol_eq net hq0).symm.trans hq
    exact this ▸ hq0
  have hsol := (LeastSolves_holds net ω s q).2.1 hlq
  have hac := (ZeroBitTest_holds net ω.1 s q fun j => (hsol j).symm).1 hlq
  have hsol' := sol_neg net s q ω' hsol
  refine ⟨?_, (ZeroBitTest_holds net ω'.1 _ _ hsol').2 ?_⟩
  · change net.Acyclic fun i => ω'.1 i 0
    have h5 : (fun i => ω'.1 i 0) = fun i => ω.1 i (q i) := by
      funext i
      simp [hω, shift]
    rw [h5]
    exact hac
  · have h5 : (fun i => ω'.1 i ((-q) i)) = fun i => ω.1 i 0 := by
      funext i
      simp [hω, shift]
    rw [h5]
    exact hF

/-- Data without a cycle lie in one of the sets `D(q)`. -/
lemma mem_iUnion_Dset (s : V → ℤ) (ω' : Env A) (hg : GoodZ net ω') (hF : ω' ∈ net.Fev) :
    ∃ q, ω' ∈ Dset net s q := by
  obtain ⟨p, hp⟩ := hg (-s)
  have hsolp := (LeastSolves_holds net ω' (-s) p).2.1 hp
  have hac := (ZeroBitTest_holds net ω'.1 (-s) p fun j => (hsolp j).symm).1 hp
  refine ⟨-p, ?_⟩
  unfold Dset
  rw [Set.mem_ofPred_eq, neg_neg]
  set ω := shift p p ω' with hω
  have hsol : ∀ j, s j + net.arr ω.1 (-p) j = (-p) j := by
    intro j
    have h1 := congrFun (arr_add net ω'.1 p (-p)) j
    have h2 : (fun i k => ω'.1 i (p i + k)) = ω.1 := rfl
    rw [add_neg_cancel, h2] at h1
    have h0 : net.arr ω'.1 0 j = 0 := by simp [Net.arr, count]
    rw [h0, Pi.add_apply] at h1
    have := hsolp j
    simp only [Pi.neg_apply] at this ⊢
    omega
  have hFω : ω ∈ net.Fev := by
    change net.Acyclic fun i => ω.1 i 0
    have h5 : (fun i => ω.1 i 0) = fun i => ω'.1 i (p i) := by
      funext i
      simp [hω, shift]
    rw [h5]
    exact hac
  refine ⟨hFω, qsol_eq net ((ZeroBitTest_holds net ω.1 s (-p) fun j => (hsol j).symm).2 ?_)⟩
  have h5 : (fun i => ω.1 i ((-p) i)) = fun i => ω'.1 i 0 := by
    funext i
    simp [hω, shift]
  rw [h5]
  exact hF

end Ord

open ArwStacks.Ord in
theorem OrdinaryAction_holds {net : Net V A} {ν : Measure (Bits V)} : OrdinaryAction net ν := by
  intro hstat htr s
  have := hstat.prob
  set μ := net.law ν with hμ
  have hS : ∀ m n : V → ℤ, MeasurePreserving (shift m n : Env A → Env A) μ μ :=
    (ShiftsPreserve_holds net ν hstat).1
  obtain ⟨hFm, -, -, -, hqm, -⟩ := (AllMeasurable_holds (net := net))
  have hgood : ∀ᵐ ω ∂μ, ∀ m n : V → ℤ, GoodZ net (shift m n ω) := by
    have h : ∀ᵐ ω ∂μ, GoodZ net ω := by
      filter_upwards [LeastExists_holds net ν hstat htr] with ω hω t
      exact (hω t).2.1
    exact ae_all_iff.2 fun m => ae_all_iff.2 fun n => (hS m n).quasiMeasurePreserving.ae h
  set R : Env A → Env A := fun ω => shift (net.qsol ω.1 s) (net.qsol ω.1 s) ω with hRdef
  have hq : Measurable fun ω : Env A => net.qsol ω.1 s := (hqm s).comp measurable_fst
  have hR : Measurable R := by
    have hF : Measurable fun p : (V → ℤ) × Env A => shift p.1 p.1 p.2 :=
      measurable_from_prod_countable_right fun q => (hS q q).measurable
    exact hF.comp (hq.prodMk measurable_id)
  have key : ∀ B : Set (Env A), MeasurableSet B → μ (net.Fev ∩ R ⁻¹' B) = μ (net.Fev ∩ B) := by
    intro B hB
    let piece : (V → ℤ) → Set (Env A) := fun q => net.Fev ∩ {ω | net.qsol ω.1 s = q} ∩ R ⁻¹' B
    have hpm : ∀ q, MeasurableSet (piece q) := fun q =>
      (hFm.inter (hq (measurableSet_singleton q))).inter (hR hB)
    have himg : ∀ q : V → ℤ, shift (-q) (-q) ⁻¹' piece q = Dset net s q ∩ B := by
      intro q
      ext ω'
      have hP : net.qsol (shift (-q) (-q) ω').1 s = q → R (shift (-q) (-q) ω') = ω' := by
        intro h1
        simp only [hRdef, h1, shift_cancel]
      constructor
      · rintro ⟨⟨h0, h1⟩, h2⟩
        exact ⟨⟨h0, h1⟩, (hP h1) ▸ h2⟩
      · rintro ⟨⟨h0, h1⟩, h2⟩
        exact ⟨⟨h0, h1⟩, show R _ ∈ B by rw [hP h1]; exact h2⟩
    have hL : net.Fev ∩ R ⁻¹' B = ⋃ q, piece q := by
      ext ω
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨h0, h1⟩
        exact ⟨net.qsol ω.1 s, ⟨h0, rfl⟩, h1⟩
      · rintro ⟨q, ⟨h0, _⟩, h1⟩
        exact ⟨h0, h1⟩
    have hdisj : Pairwise (Function.onFun Disjoint piece) := by
      intro q q' hqq
      exact Set.disjoint_left.2 fun ω h h' => hqq (h.1.2.symm.trans h'.1.2)
    have hDm : ∀ q : V → ℤ, MeasurableSet (Dset net s q ∩ B) := fun q =>
      himg q ▸ (hS _ _).measurable (hpm q)
    have hdisj' : Pairwise (Function.onFun (AEDisjoint μ) fun q : V → ℤ => Dset net s q ∩ B) := by
      intro q q' hqq
      refine measure_mono_null (fun ω' h => ?_) (ae_iff.1 hgood)
      intro hg
      have h1 := of_mem_Dset net s q ω' hg h.1.1
      have h2 := of_mem_Dset net s q' ω' hg h.2.1
      exact hqq (neg_injective (h1.2.unique h2.2))
    have hU : (⋃ q : V → ℤ, Dset net s q ∩ B) =ᵐ[μ] (net.Fev ∩ B : Set _) := by
      filter_upwards [hgood] with ω' hg
      refine propext ?_
      change (ω' ∈ ⋃ q : V → ℤ, Dset net s q ∩ B) ↔ ω' ∈ net.Fev ∩ B
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨q, h1, h2⟩
        exact ⟨(of_mem_Dset net s q ω' hg h1).1, h2⟩
      · rintro ⟨h1, h2⟩
        have h0 : GoodZ net ω' := by
          have h00 : shift 0 0 ω' = ω' := by
            refine Prod.ext ?_ ?_ <;> funext i k <;> simp [shift, shiftBits]
          exact h00 ▸ hg 0 0
        obtain ⟨q, h⟩ := mem_iUnion_Dset net s ω' h0 h1
        exact ⟨q, h, h2⟩
    rw [hL, measure_iUnion hdisj hpm, ← measure_congr hU,
      measure_iUnion₀ hdisj' fun q => (hDm q).nullMeasurableSet]
    refine tsum_congr fun q => ?_
    rw [← himg q, (hS _ _).measure_preimage (hpm q).nullMeasurableSet]
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply hR hB]
  unfold Net.lawF
  rw [cond_apply hFm, cond_apply hFm, ← hμ, key B hB]

end ArwStacks
