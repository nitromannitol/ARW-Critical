/-
The shift by the least solution maps the law conditioned on no cycle to the law conditioned on
minimality.

The event that the shift by the least solution falls in a set `B` is cut according to the pair of
shifts `(y, z)`. On each piece the map is a fixed shift, which preserves the product law, and the
images of the pieces are disjoint and fill the event of minimality up to a null set.
-/
import ArwStacks.LeastExists
import ArwStacks.LeastSolves
import ArwStacks.ZeroBitTest

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

namespace Bij

variable (net : Net V A)

omit [Fintype V] [DecidableEq V] [(i : V) → Fintype (A i)]
  [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma shift_shift (m n m' n' : V → ℤ) (ω : Env A) :
    shift m n (shift m' n' ω) = shift (m' + m) (n' + n) ω := by
  refine Prod.ext ?_ ?_ <;> funext i k <;> simp [shift, shiftBits, add_assoc]

omit [Fintype V] [DecidableEq V] [(i : V) → Fintype (A i)]
  [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma shift_zero (ω : Env A) : shift 0 0 ω = ω := by
  refine Prod.ext ?_ ?_ <;> funext i k <;> simp [shift, shiftBits]

omit [DecidableEq V] [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma arr_zero (e : Dirs A) : net.arr e 0 = 0 := by
  funext j
  simp [Net.arr, count]

omit [DecidableEq V] [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma arr_add (hc : CountCocycle.{v}) (e : Dirs A) (y d : V → ℤ) :
    net.arr e (y + d) = net.arr e y + net.arr (fun i k => e i (y i + k)) d := by
  funext j
  simp only [Net.arr, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hc _ _ _ _

/-- A solution is the least supersolution exactly when the shifted data lie in the event of
minimality. Only the direction from that event needs that a least supersolution exists. -/
lemma mem_Gev_iff (hc : CountCocycle.{v}) (ω : Env A) (t z : V → ℤ)
    (hsol : ∀ j, t j + net.arr ω.1 (dep ω.2 z) j = z j) :
    (IsLeast {z | net.Super ω t z} z → shift (dep ω.2 z) z ω ∈ net.Gev) ∧
    ((∃ z0, IsLeast {z | net.Super ω t z} z0) → shift (dep ω.2 z) z ω ∈ net.Gev →
      IsLeast {z | net.Super ω t z} z) := by
  have key : ∀ w : V → ℕ, net.Super ω t (z - fun i => (w i : ℤ)) ↔
      ∀ j, (w j : ℤ) ≤ -net.arr (shift (dep ω.2 z) z ω).1
        (dep (shift (dep ω.2 z) z ω).2 (fun i => -(w i : ℤ))
          - dep (shift (dep ω.2 z) z ω).2 0) j := by
    intro w
    have hd : dep ω.2 (z - fun i => (w i : ℤ))
        = dep ω.2 z + (dep (shift (dep ω.2 z) z ω).2 (fun i => -(w i : ℤ))
          - dep (shift (dep ω.2 z) z ω).2 0) := by
      funext i
      simp only [dep, bit, shift, shiftBits, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, add_zero,
        ← sub_eq_add_neg]
      ring
    refine forall_congr' fun j => ?_
    rw [hd, arr_add net hc, Pi.add_apply, Pi.sub_apply]
    have := hsol j
    simp only [shift]
    omega
  constructor
  · intro hz w hw
    by_contra h
    push Not at h
    have h1 := hz.2 ((key w).2 h)
    refine hw (funext fun i => ?_)
    have := h1 i
    simp only [Pi.sub_apply, Pi.zero_apply] at this ⊢
    omega
  · rintro ⟨z0, hz0⟩ hG
    have hz : net.Super ω t z := fun j => (hsol j).le
    have hle : z0 ≤ z := hz0.2 hz
    set w : V → ℕ := fun i => (z i - z0 i).toNat with hw
    have hzw : (z - fun i => (w i : ℤ)) = z0 := by
      funext i
      simp only [hw, Pi.sub_apply, Int.toNat_of_nonneg (sub_nonneg.2 (hle i))]
      ring
    have h1 := (key w).1 (hzw ▸ hz0.1)
    have hw0 : w = 0 := by
      by_contra hne
      obtain ⟨j, hj⟩ := hG w hne
      exact absurd (h1 j) (not_le.2 hj)
    have : z = z0 := by
      rw [← hzw, hw0]
      funext i
      simp
    exact this ▸ hz0

/-- The least solutions exist. -/
def Good (ω : Env A) : Prop :=
  ∀ t : V → ℤ, (∃ z, IsLeast {z | net.Super ω t z} z) ∧
    (∃ q, IsLeast {q | net.Super0 ω.1 t q} q)

omit [DecidableEq V] [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma isLeast_zsol {ω : Env A} {t : V → ℤ} (h : ∃ z, IsLeast {z | net.Super ω t z} z) :
    IsLeast {z | net.Super ω t z} (net.zsol ω t) := by
  unfold Net.zsol least
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The data before the shift by `(y, z)` have no cycle and least solution `(z, y)`. -/
def Cset (t y z : V → ℤ) : Set (Env A) :=
  {ω' | shift (-y) (-z) ω' ∈ net.Fev ∧ net.zsol (shift (-y) (-z) ω') t = z ∧
    dep (shift (-y) (-z) ω').2 z = y}

lemma shift_cancel (y z : V → ℤ) (ω' : Env A) : shift y z (shift (-y) (-z) ω') = ω' := by
  rw [shift_shift, neg_add_cancel, neg_add_cancel, shift_zero]

/-- On a set `C(y, z)` the pair `(y, z)` is read off the data, and the data are minimal. -/
lemma of_mem_Cset (hc : CountCocycle.{v}) (t y z : V → ℤ) (ω' : Env A)
    (hg : ∀ m n, Good net (shift m n ω')) (h : ω' ∈ Cset net t y z) :
    ω' ∈ net.Gev ∧ z = y + bit ω'.2 0 ∧
      IsLeast {q | net.Super0 ω'.1 (bit ω'.2 0 - t) q} (-y) := by
  obtain ⟨hF, hz, hy⟩ := h
  set ω := shift (-y) (-z) ω' with hω
  have hω' : shift y z ω = ω' := shift_cancel y z ω'
  have hex := (hg (-y) (-z) t).1
  have hlz : IsLeast {z | net.Super ω t z} z := hz ▸ isLeast_zsol net hex
  have hsol := (LeastSolves_holds net ω t z).1 hlz
  have hbit : bit ω'.2 0 = bit ω.2 z := by
    rw [← hω']
    funext i
    simp [bit, shift, shiftBits]
  have hzy : z = y + bit ω'.2 0 := by
    rw [hbit, ← hy]
    simp [dep]
  refine ⟨?_, hzy, ?_⟩
  · have := (mem_Gev_iff net hc ω t z hsol).1 hlz
    rwa [hy, hω'] at this
  · have hsolq : ∀ j, (-y) j = (bit ω'.2 0 - t) j + net.arr ω'.1 (-y) j := by
      intro j
      have h1 := congrFun (arr_add net hc ω.1 y (-y)) j
      rw [add_neg_cancel, arr_zero] at h1
      have h2 : (fun i k => ω.1 i (y i + k)) = ω'.1 := by rw [← hω']; rfl
      rw [h2] at h1
      simp only [Pi.zero_apply, Pi.add_apply] at h1
      have h3 := hsol j
      rw [hy] at h3
      have h4 := congrFun hzy j
      simp only [Pi.add_apply] at h4
      simp only [Pi.neg_apply, Pi.sub_apply]
      omega
    refine (ZeroBitTest_holds net ω'.1 _ _ hsolq).2 ?_
    have h5 : (fun i => ω'.1 i ((-y) i)) = fun i => ω.1 i 0 := by
      rw [← hω']
      funext i
      simp [shift]
    rw [h5]
    exact hF

/-- Minimal data lie in one of the sets `C(y, z)`. -/
lemma mem_iUnion_Cset (hc : CountCocycle.{v}) (t : V → ℤ) (ω' : Env A)
    (hg : ∀ m n, Good net (shift m n ω')) (hG : ω' ∈ net.Gev) :
    ∃ y z, ω' ∈ Cset net t y z := by
  have h0 : Good net ω' := by simpa only [shift_zero] using hg 0 0
  obtain ⟨q, hq⟩ := (h0 (bit ω'.2 0 - t)).2
  have hsolq := (LeastSolves_holds net ω' (bit ω'.2 0 - t) q).2.1 hq
  have hac := (ZeroBitTest_holds net ω'.1 _ q fun j => (hsolq j).symm).1 hq
  refine ⟨-q, bit ω'.2 0 - q, ?_⟩
  have hm : shift (- -q) (-(bit ω'.2 0 - q)) ω' = shift q (q - bit ω'.2 0) ω' := by
    rw [neg_neg, neg_sub]
  set ω := shift q (q - bit ω'.2 0) ω' with hω
  have hF : ω ∈ net.Fev := by
    have h5 : (fun i => ω.1 i 0) = fun i => ω'.1 i (q i) := by
      funext i
      simp [hω, shift]
    change net.Acyclic fun i => ω.1 i 0
    rw [h5]
    exact hac
  have hbit : bit ω.2 (bit ω'.2 0 - q) = bit ω'.2 0 := by
    funext i
    simp [hω, bit, shift, shiftBits]
  have hdep : dep ω.2 (bit ω'.2 0 - q) = -q := by
    rw [dep, hbit]
    abel
  have hω' : shift (-q) (bit ω'.2 0 - q) ω = ω' := by
    rw [← hm]
    exact shift_cancel _ _ _
  have harr : ∀ j, net.arr ω.1 (-q) j = -net.arr ω'.1 q j := by
    intro j
    have h1 := congrFun (arr_add net hc ω'.1 q (-q)) j
    rw [add_neg_cancel, arr_zero] at h1
    have h2 : (fun i k => ω'.1 i (q i + k)) = ω.1 := rfl
    rw [h2] at h1
    simp only [Pi.zero_apply, Pi.add_apply] at h1
    omega
  have hsol : ∀ j, t j + net.arr ω.1 (dep ω.2 (bit ω'.2 0 - q)) j = (bit ω'.2 0 - q) j := by
    intro j
    rw [hdep, harr j]
    have := hsolq j
    simp only [Pi.sub_apply] at this ⊢
    omega
  have hex : ∃ z0, IsLeast {z | net.Super ω t z} z0 := (hg q (q - bit ω'.2 0) t).1
  have hlz := (mem_Gev_iff net hc ω t _ hsol).2 hex (by rw [hdep, hω']; exact hG)
  have hzsol : net.zsol ω t = bit ω'.2 0 - q := (isLeast_zsol net hex).unique hlz
  unfold Cset
  rw [Set.mem_ofPred_eq, hm]
  exact ⟨hF, hzsol, hdep⟩

omit [Fintype V] [DecidableEq V] [(i : V) → Fintype (A i)]
  [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma measurable_dep (z : V → ℤ) : Measurable fun ω : Env A => dep ω.2 z := by
  refine Measurable.of_eval fun i => ?_
  have h : Measurable fun ω : Env A => (if ω.2 i (z i) then (1 : ℤ) else 0) :=
    (measurable_of_countable fun b : Bool => if b then (1 : ℤ) else 0).comp
      (show Measurable fun ω : Env A => ω.2 i (z i) by fun_prop)
  exact measurable_const.sub h

/-- The map is measurable, and it carries the part of the product law on the event of no cycle to
the part on the event of minimality. -/
lemma measure_inter_preimage_Phi {net : Net V A} {ν : Measure (Bits V)} (hc : CountCocycle.{v})
    (hsp : ShiftsPreserve net ν) (hmeas : AllMeasurable net) (hstat : Stationary ν)
    (htr : net.Transient) (t : V → ℤ) :
    Measurable (net.Phi t) ∧ ∀ B : Set (Env A), MeasurableSet B →
      net.law ν (net.Fev ∩ net.Phi t ⁻¹' B) = net.law ν (net.Gev ∩ B) := by
  have := hstat.prob
  set μ := net.law ν with hμ
  have hS : ∀ m n : V → ℤ, MeasurePreserving (shift m n : Env A → Env A) μ μ := (hsp hstat).1
  obtain ⟨hFm, hGm, hzm, -⟩ := hmeas
  have hgood : ∀ᵐ ω ∂μ, ∀ m n : V → ℤ, Good net (shift m n ω) := by
    have h : ∀ᵐ ω ∂μ, Good net ω := by
      filter_upwards [LeastExists_holds net ν hstat htr] with ω hω t
      exact ⟨(hω t).1, (hω t).2.1⟩
    exact ae_all_iff.2 fun m => ae_all_iff.2 fun n => (hS m n).quasiMeasurePreserving.ae h
  -- the map is measurable
  have hym : Measurable fun ω : Env A => net.ysol ω t := by
    have hF : Measurable fun p : (V → ℤ) × Env A => dep p.2.2 p.1 :=
      measurable_from_prod_countable_right fun z => measurable_dep z
    exact hF.comp ((hzm t).prodMk measurable_id)
  have hPhi : Measurable (net.Phi t) := by
    have hF : Measurable fun p : ((V → ℤ) × (V → ℤ)) × Env A => shift p.1.1 p.1.2 p.2 :=
      measurable_from_prod_countable_right fun p => (hS p.1 p.2).measurable
    exact hF.comp ((hym.prodMk (hzm t)).prodMk measurable_id)
  refine ⟨hPhi, fun B hB => ?_⟩
  let piece : (V → ℤ) × (V → ℤ) → Set (Env A) := fun p =>
    net.Fev ∩ {ω | net.zsol ω t = p.2} ∩ {ω | dep ω.2 p.2 = p.1} ∩ net.Phi t ⁻¹' B
  have hpm : ∀ p, MeasurableSet (piece p) := fun p =>
    ((hFm.inter (hzm t (measurableSet_singleton p.2))).inter
      (measurable_dep p.2 (measurableSet_singleton p.1))).inter (hPhi hB)
  have himg : ∀ p : (V → ℤ) × (V → ℤ),
      shift (-p.1) (-p.2) ⁻¹' piece p = Cset net t p.1 p.2 ∩ B := by
    intro p
    ext ω'
    have hP : net.zsol (shift (-p.1) (-p.2) ω') t = p.2 →
        dep (shift (-p.1) (-p.2) ω').2 p.2 = p.1 →
        net.Phi t (shift (-p.1) (-p.2) ω') = ω' := by
      intro h1 h2
      rw [Net.Phi, Net.ysol, h1, h2, shift_cancel]
    constructor
    · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
      exact ⟨⟨h0, h1, h2⟩, (hP h1 h2) ▸ h3⟩
    · rintro ⟨⟨h0, h1, h2⟩, h3⟩
      exact ⟨⟨⟨h0, h1⟩, h2⟩, show net.Phi t _ ∈ B by rw [hP h1 h2]; exact h3⟩
  have hL : net.Fev ∩ net.Phi t ⁻¹' B = ⋃ p, piece p := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨(dep ω.2 (net.zsol ω t), net.zsol ω t), ⟨⟨h0, rfl⟩, rfl⟩, h1⟩
    · rintro ⟨p, ⟨⟨h0, _⟩, _⟩, h1⟩
      exact ⟨h0, h1⟩
  have hdisj : Pairwise (Function.onFun Disjoint piece) := by
    intro p p' hpp
    refine Set.disjoint_left.2 fun ω h h' => hpp ?_
    have h1 : p.2 = p'.2 := h.1.1.2.symm.trans h'.1.1.2
    have h2 : p.1 = p'.1 := h.1.2.symm.trans (h1 ▸ h'.1.2)
    exact Prod.ext h2 h1
  have hCm : ∀ p : (V → ℤ) × (V → ℤ), MeasurableSet (Cset net t p.1 p.2 ∩ B) := fun p =>
    himg p ▸ (hS _ _).measurable (hpm p)
  have hdisj' : Pairwise (Function.onFun (AEDisjoint μ) fun p : (V → ℤ) × (V → ℤ) =>
      Cset net t p.1 p.2 ∩ B) := by
    intro p p' hpp
    refine measure_mono_null (fun ω' h => ?_) (ae_iff.1 hgood)
    intro hg
    have h1 := of_mem_Cset net hc t p.1 p.2 ω' hg h.1.1
    have h2 := of_mem_Cset net hc t p'.1 p'.2 ω' hg h.2.1
    have h3 : p.1 = p'.1 := neg_injective (h1.2.2.unique h2.2.2)
    exact hpp (Prod.ext h3 (by rw [h1.2.1, h2.2.1, h3]))
  have hU : (⋃ p : (V → ℤ) × (V → ℤ), Cset net t p.1 p.2 ∩ B) =ᵐ[μ] (net.Gev ∩ B : Set _) := by
    filter_upwards [hgood] with ω' hg
    refine propext ?_
    change (ω' ∈ ⋃ p : (V → ℤ) × (V → ℤ), Cset net t p.1 p.2 ∩ B) ↔ ω' ∈ net.Gev ∩ B
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨p, h1, h2⟩
      exact ⟨(of_mem_Cset net hc t p.1 p.2 ω' hg h1).1, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨y, z, h⟩ := mem_iUnion_Cset net hc t ω' hg h1
      exact ⟨(y, z), h, h2⟩
  rw [hL, measure_iUnion hdisj hpm, ← measure_congr hU,
    measure_iUnion₀ hdisj' fun p => (hCm p).nullMeasurableSet]
  refine tsum_congr fun p => ?_
  rw [← himg p, (hS _ _).measure_preimage (hpm p).nullMeasurableSet]

end Bij

open Bij in
theorem ShiftBijection_holds {net : Net V A} {ν : Measure (Bits V)} (hc : CountCocycle.{v})
    (hsp : ShiftsPreserve net ν) (hmeas : AllMeasurable net) : ShiftBijection net ν := by
  intro hstat htr t
  obtain ⟨hPhi, key⟩ := measure_inter_preimage_Phi hc hsp hmeas hstat htr t
  have hFG : net.law ν net.Fev = net.law ν net.Gev := by
    simpa using key Set.univ MeasurableSet.univ
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply hPhi hB]
  unfold Net.lawF Net.lawG
  rw [cond_apply hmeas.1, cond_apply hmeas.2.1, key B hB, hFG]

end ArwStacks
