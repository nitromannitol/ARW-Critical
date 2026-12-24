/-
The mean state matrix of the truncated history on the torus: `IdealStmt`. The draws of the torus
exploration are read as the marks of the model on `Z^d`, up to the depth which the states of the
root and of its children see; then the laws of the states of the model apply.
-/
import HighDimSeeded.Lower.Cuts.Local
import HighDimSeeded.Lower.Proofs.Shared.FreshTree
import HighDimSeeded.Proofs.VStep
import HighDimSeeded.Proofs.VLaw
import HighDimSeeded.Proofs.StateTreeAsm

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Matrix

namespace ArwHighDim.Seeded.Lower.LowerCut

namespace Ideal

variable {d n : ℕ}

/-! ## The marks read from the draws -/

/-- The jump of the vertex `k`, stored in the draw of its parent. -/
def slot (g : ℕ → Drw d) (k : ℕ) : (Fin d × Bool) × Bool :=
  (g (parent k)).2.2 (Fin.ofNat 2 (childNo k))

/-- The marks. The root has no parent: its step and its retention come from `w`. -/
def markOf (g : ℕ → Drw d) (w : Site d × Bool) (k : ℕ) : Mark d :=
  if k = 0 then (w.1, (g 0).2.1, (g 0).1, w.2)
  else (nbr (0 : Site d) (slot g k).1, (g k).2.1, (g k).1, (slot g k).2)

lemma markOf_new (g : ℕ → Drw d) (w : Site d × Bool) (k : ℕ) :
    (markOf g w k).2.1 = (g k).2.1 := by
  unfold markOf; split_ifs with h
  · rw [h]
  · rfl

lemma markOf_old (g : ℕ → Drw d) (w : Site d × Bool) (k : ℕ) :
    (markOf g w k).2.2.1 = (g k).1 := by
  unfold markOf; split_ifs with h
  · rw [h]
  · rfl

lemma slot_child (g : ℕ → Drw d) (a : ℕ) (c : ℕ) (hc : c < 2) :
    slot g (2 * a + 1 + c) = (g a).2.2 ⟨c, hc⟩ := by
  have h1 : parent (2 * a + 1 + c) = a := by unfold parent; omega
  have h2 : childNo (2 * a + 1 + c) = c := by unfold childNo; omega
  have h3 : Fin.ofNat 2 c = ⟨c, hc⟩ := Fin.ext (Nat.mod_eq_of_lt hc)
  unfold slot; rw [h1, h2, h3]

/-! ## The law of the marks -/

lemma stepLaw_singleton (hd : 0 < d) (x : Site d) :
    stepLaw d {x} = PointBound.unif d (nbr (0 : Site d) ⁻¹' {x}) := by
  classical
  unfold stepLaw PointBound.unif
  rw [ite_eq_left hd]
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
  rw [Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (Set.to_countable _).measurableSet]
  rfl

lemma coin01_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : coin01 x = coin x := by
  rw [coin01, min_eq_left hx.2, max_eq_right hx.1]

lemma measurable_marks (N : ℕ) :
    Measurable fun (x : (ℕ → Drw d) × Site d × Bool) (k : Fin N) => markOf x.1 x.2 k.val := by
  refine Measurable.of_eval fun k => ?_
  have hg : ∀ j, Measurable fun x : (ℕ → Drw d) × Site d × Bool => x.1 j :=
    fun j => (measurable_pi_apply j).comp measurable_fst
  unfold markOf
  split_ifs
  · exact (measurable_fst.comp measurable_snd).prodMk ((hg 0).snd.fst.prodMk
      ((hg 0).fst.prodMk (measurable_snd.comp measurable_snd)))
  · have hs : Measurable fun x : (ℕ → Drw d) × Site d × Bool => slot x.1 k.val :=
      (measurable_pi_apply _).comp (hg _).snd.snd
    exact ((measurable_of_countable (nbr (0 : Site d))).comp hs.fst).prodMk
      ((hg _).snd.fst.prodMk ((hg _).fst.prodMk hs.snd))

/-- Finitely many marks read from the draws have the law of the model. -/
lemma map_marks (hd : 0 < d) {lam r p : ℝ} (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (m : ℕ) :
    ((drwLaw d lam r p).prod ((stepLaw d).prod (coin01 p))).map
        (fun x (k : Fin (2 * m + 1)) => markOf x.1 x.2 k.val)
      = (marksLaw d lam r p).map (fun ω (k : Fin (2 * m + 1)) => ω k.val) := by
  classical
  have hsm : sOf lam ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hlam.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  have hone : IsProbabilityMeasure (drwOne d lam r p) := isProb_drwOne p hd hlam hr
  have hU : IsProbabilityMeasure (PointBound.unif d) := PointBound.unif_prob hd
  have hU' : IsProbabilityMeasure
      (((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e) := hU
  have hcr : IsProbabilityMeasure (coin r) := coin01_eq hr ▸ inferInstance
  have hcs : IsProbabilityMeasure (coin (sOf lam)) := coin01_eq hsm ▸ inferInstance
  have hstep : IsProbabilityMeasure (stepLaw d) := by
    constructor
    unfold stepLaw
    rw [ite_eq_left hd]
    have := hU.measure_univ
    simpa [PointBound.unif] using this
  generalize hN : 2 * m + 1 = N
  have hmeasM := measurable_marks (d := d) N
  have hmeasR : Measurable fun (ω : Marks d) (k : Fin N) => ω k.val :=
    Measurable.of_eval fun k => measurable_pi_apply _
  refine Measure.ext_of_singleton fun z => ?_
  rw [Measure.map_apply hmeasM (measurableSet_singleton z),
    Measure.map_apply hmeasR (measurableSet_singleton z)]
  set zz : ℕ → Mark d := fun k => if h : k < N then z ⟨k, h⟩ else (0, false, false, false)
    with hzz
  have hz : ∀ k : Fin N, zz k.val = z k := fun k => by simp only [hzz, k.isLt, dite_true]
  set X : ℕ → ℝ≥0∞ := fun k => stepLaw d {(zz k).1} * coin01 p {(zz k).2.2.2} with hX
  set B : ℕ → ℝ≥0∞ := fun k => coin r {(zz k).2.2.1} * coin (sOf lam) {(zz k).2.1} with hB
  -- the side of the model
  have hR : marksLaw d lam r p ((fun (ω : Marks d) (k : Fin N) => ω k.val) ⁻¹' {z})
      = ∏ k ∈ Finset.range N, (X k * B k) := by
    have e : (fun (ω : Marks d) (k : Fin N) => ω k.val) ⁻¹' {z}
        = Set.pi (Finset.range N : Set ℕ) fun k => {zz k} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_pi,
        Finset.coe_range, Set.mem_Iio]
      exact ⟨fun h k hk => by rw [hz ⟨k, hk⟩, ← h ⟨k, hk⟩],
        fun h k => by rw [← hz k]; exact h k.val k.isLt⟩
    rw [e]
    unfold marksLaw
    rw [Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
    refine Finset.prod_congr rfl fun k _ => ?_
    have es : ({zz k} : Set (Mark d))
        = {(zz k).1} ×ˢ ({(zz k).2.1} ×ˢ ({(zz k).2.2.1} ×ˢ {(zz k).2.2.2})) := by
      simp only [Set.singleton_prod_singleton, Prod.mk.eta]
    rw [es]
    unfold markLaw
    rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, coin01_eq hsm, coin01_eq hr]
    simp only [hX, hB]
    ring
  -- the side of the draws
  set S : ℕ → Fin 2 → Set ((Fin d × Bool) × Bool) := fun j c =>
    if 2 * j + 1 + c.val < N then
      (nbr (0 : Site d) ⁻¹' {(zz (2 * j + 1 + c.val)).1}) ×ˢ {(zz (2 * j + 1 + c.val)).2.2.2}
    else Set.univ with hS
  set T : ℕ → Set (Drw d) := fun j =>
    {(zz j).2.2.1} ×ˢ ({(zz j).2.1} ×ˢ Set.pi Set.univ (S j)) with hT
  have hSm : ∀ j c, MeasurableSet (S j c) := fun j c => (Set.to_countable _).measurableSet
  have hTm : ∀ j, MeasurableSet (T j) := fun j => (Set.to_countable _).measurableSet
  have eL : (fun (x : (ℕ → Drw d) × Site d × Bool) (k : Fin N) => markOf x.1 x.2 k.val) ⁻¹' {z}
      = (Set.pi (Finset.range N : Set ℕ) T) ×ˢ {((zz 0).1, (zz 0).2.2.2)} := by
    ext ⟨g, w⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_prod, Set.mem_pi,
      Finset.coe_range, Set.mem_Iio]
    have h0N : 0 < N := by omega
    constructor
    · intro h
      have h' : ∀ k < N, markOf g w k = zz k := fun k hk => by rw [hz ⟨k, hk⟩]; exact h ⟨k, hk⟩
      refine ⟨fun j hj => ?_, ?_⟩
      · simp only [hT, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ_pi]
        refine ⟨?_, ?_, fun c => ?_⟩
        · rw [← h' j hj, markOf_old]
        · rw [← h' j hj, markOf_new]
        · simp only [hS]
          split_ifs with hc
          · have := h' _ hc
            unfold markOf at this
            rw [ite_eq_right (by omega), slot_child g j c.val c.isLt] at this
            simp only [Set.mem_prod, Set.mem_preimage, Set.mem_singleton_iff, ← this,
              Fin.eta, and_self]
          · trivial
      · have := h' 0 h0N
        unfold markOf at this
        rw [ite_eq_left rfl] at this
        rw [← this]
    · rintro ⟨h1, h2⟩ k
      rw [← hz k]
      have hk := k.isLt
      have hbits := h1 k.val hk
      simp only [hT, Set.mem_prod, Set.mem_singleton_iff] at hbits
      unfold markOf
      split_ifs with h0
      · rw [h0] at hbits ⊢
        rw [h2, hbits.1, hbits.2.1]
      · obtain ⟨a, c, hc, hkc⟩ : ∃ a c, c < 2 ∧ k.val = 2 * a + 1 + c :=
          ⟨(k.val - 1) / 2, (k.val - 1) % 2, Nat.mod_lt _ two_pos, by omega⟩
        have ha := h1 a (by omega)
        simp only [hT, Set.mem_prod, Set.mem_univ_pi] at ha
        have h3 := ha.2.2 ⟨c, hc⟩
        simp only [hS] at h3
        rw [ite_eq_left (show 2 * a + 1 + c < N by omega), ← hkc] at h3
        simp only [Set.mem_prod, Set.mem_preimage, Set.mem_singleton_iff] at h3
        have hs : slot g k.val = (g a).2.2 ⟨c, hc⟩ := by rw [hkc]; exact slot_child g a c hc
        rw [hs, h3.1, h3.2, hbits.1, hbits.2.1]
  have hL : ((drwLaw d lam r p).prod ((stepLaw d).prod (coin01 p)))
        ((fun (x : (ℕ → Drw d) × Site d × Bool) (k : Fin N) => markOf x.1 x.2 k.val) ⁻¹' {z})
      = (∏ j ∈ Finset.range N, (B j * ∏ c : Fin 2,
          (if 2 * j + 1 + c.val < N then X (2 * j + 1 + c.val) else 1))) * X 0 := by
    have hprob : IsProbabilityMeasure (drwLaw d lam r p) := by
      rw [drwLaw_eq]; infer_instance
    rw [eL, Measure.prod_prod]
    congr 1
    · rw [drwLaw_eq, Measure.infinitePi_pi _ fun j _ => hTm j]
      refine Finset.prod_congr rfl fun j _ => ?_
      unfold drwOne
      simp only [hT]
      rw [Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, hB, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun c _ => ?_
      simp only [hS]
      split_ifs with hc
      · rw [Measure.prod_prod, hX]
        simp only
        rw [stepLaw_singleton hd]
        rfl
      · exact (show IsProbabilityMeasure ((PointBound.unif d).prod
          (coin01 p)) by infer_instance).measure_univ
    · rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  have h1 : ∏ j ∈ Finset.range N, (∏ c : Fin 2,
        (if 2 * j + 1 + c.val < N then X (2 * j + 1 + c.val) else 1))
      = ∏ j ∈ Finset.range m, (X (2 * j + 1) * X (2 * j + 2)) := by
    refine ((Finset.prod_subset (Finset.range_mono (show m ≤ N by omega))
        fun j _ hj => ?_).symm).trans
      (Finset.prod_congr rfl fun j hj => ?_)
    · rw [Finset.mem_range] at hj
      rw [Fin.prod_univ_two, ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), one_mul]
    · rw [Finset.mem_range] at hj
      rw [Fin.prod_univ_two, ite_eq_left (by simp; omega), ite_eq_left (by simp; omega)]
      rfl
  have h2 : ∏ k ∈ Finset.range N, X k
      = X 0 * ∏ j ∈ Finset.range m, (X (2 * j + 1) * X (2 * j + 2)) := by
    rw [← hN, Init.prod_heap]
  rw [hL, hR, Finset.prod_mul_distrib (f := B), Finset.prod_mul_distrib (f := X), h1, h2]
  ring

/-! ## The exploration on the torus in the marks -/

section Run

variable (g : ℕ → Drw d) (w : Site d × Bool) (H : ℕ)

local notation "ω" => markOf g w

/-- Alive in the model with history `H`. -/
noncomputable def alive (a : ℕ) : Bool := (data false H (markOf g w) a).1

noncomputable def old (a : ℕ) : Bool := (data false H (markOf g w) a).2

/-- The jumps of a vertex. -/
noncomputable def jumps (a : ℕ) : List ((Fin d × Bool) × Bool) :=
  ((List.finRange 2).take (1 + (old g w H a).toNat - (g a).2.1.toNat)).map (g a).2.2

noncomputable def out (a : ℕ) : Out d := (old g w H a, (g a).2.1, jumps g w H a)

/-- The address of a vertex: its children numbered among the retained jumps. -/
noncomputable def adr : ℕ → List ℕ
  | 0 => []
  | k + 1 => adr (parent (k + 1)) ++ [rankO (out g w H (parent (k + 1))) (childNo (k + 1))]
  termination_by k => k
  decreasing_by unfold parent; omega

/-- The site of a vertex on the torus. -/
def castT (x : Site d) : Torus d n := fun i => (x i : ZMod (2 * n + 2))

noncomputable def rec_ (a : ℕ) : Rec d n := (castT (pos (markOf g w) a),
    (0, adr g w H a), out g w H a)

lemma adr_of_ne (a : ℕ) (ha : a ≠ 0) :
    adr g w H a = adr g w H (parent a) ++ [rankO (out g w H (parent a)) (childNo a)] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  rw [adr]

lemma alive_zero : alive g w H 0 = true := by
  unfold alive; rw [VLawAux.data_fst]; rfl

lemma jumps_get (a c : ℕ) (hc : c < 2) :
    (jumps g w H a)[c]? = if c < 1 + (old g w H a).toNat - (g a).2.1.toNat
      then some ((g a).2.2 ⟨c, hc⟩) else none := by
  unfold jumps
  rw [List.getElem?_map, List.getElem?_take]
  split_ifs
  · rw [List.getElem?_eq_getElem (by simpa using hc), List.getElem_finRange]
    rfl
  · rfl

lemma keptO_out (a c : ℕ) (hc : c < 2) :
    keptO (out g w H a) c = (decide (c < 1 + (old g w H a).toNat - (g a).2.1.toNat)
      && ((g a).2.2 ⟨c, hc⟩).2) := by
  unfold keptO out
  simp only [jumps_get g w H a c hc]
  split_ifs with h <;> simp [h]

lemma alive_child (a c : ℕ) (hc : c < 2) :
    alive g w H (2 * a + 1 + c) = (alive g w H a && keptO (out g w H a) c) := by
  have h1 : parent (2 * a + 1 + c) = a := by unfold parent; omega
  have h2 : childNo (2 * a + 1 + c) = c := by unfold childNo; omega
  have h3 : (ω (2 * a + 1 + c)).2.2.2 = ((g a).2.2 ⟨c, hc⟩).2 := by
    unfold markOf
    rw [ite_eq_right (by omega), slot_child g a c hc]
  have h4 : decide (c + (g a).2.1.toNat < 1 + (old g w H a).toNat)
      = decide (c < 1 + (old g w H a).toNat - (g a).2.1.toNat) := decide_eq_decide.2 (by omega)
  rw [keptO_out g w H a c hc]
  unfold alive
  rw [VLawAux.data_fst, dite_eq_right (by omega), h1, h2, h3, markOf_new]
  change (_ && _ && decide (c + (g a).2.1.toNat < 1 + (old g w H a).toNat)) = _
  rw [h4, Bool.and_assoc, Bool.and_comm ((g a).2.2 ⟨c, hc⟩).2]

lemma alive_par (a : ℕ) (ha : a ≠ 0) (h : alive g w H a = true) :
    alive g w H (parent a) = true ∧ keptO (out g w H (parent a)) (childNo a) = true := by
  obtain ⟨p, c, hc, hk, hp, hcn⟩ := VStep.eq_child a ha
  rw [hp, hcn]
  rw [hk, alive_child g w H p c hc, Bool.and_eq_true] at h
  exact h

lemma adr_inj : ∀ a b, alive g w H a = true → alive g w H b = true →
    adr g w H a = adr g w H b → a = b := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b ha hb h
    by_cases ha0 : a = 0
    · by_cases hb0 : b = 0
      · rw [ha0, hb0]
      · rw [ha0, adr_of_ne g w H b hb0, adr] at h
        exact absurd h.symm (by simp)
    by_cases hb0 : b = 0
    · rw [hb0, adr_of_ne g w H a ha0, adr] at h
      exact absurd h (by simp)
    rw [adr_of_ne g w H a ha0, adr_of_ne g w H b hb0] at h
    obtain ⟨hpre, hlast⟩ := List.append_inj' h rfl
    rw [List.cons.injEq] at hlast
    obtain ⟨pa, ca, hca, hka, hpa, hcna⟩ := VStep.eq_child a ha0
    obtain ⟨pb, cb, hcb, hkb, hpb, hcnb⟩ := VStep.eq_child b hb0
    have Ha := alive_par g w H a ha0 ha
    have Hb := alive_par g w H b hb0 hb
    rw [hpa, hcna] at Ha
    rw [hpb, hcnb] at Hb
    rw [hpa, hpb] at hpre
    have e : pa = pb := ih pa (by omega) pb Ha.1 Hb.1 hpre
    rw [hpa, hpb, hcna, hcnb, ← e] at hlast
    rw [← e] at Hb hkb
    have rank1 : ∀ o : Out d, keptO o 0 = true → rankO o 1 = 1 := by
      intro o ho
      unfold keptO at ho
      unfold rankO
      cases hl : o.2.2 with
      | nil => simp [hl] at ho
      | cons x l => simp [hl] at ho; simp [ho]
    have rank0 : ∀ o : Out d, rankO o 0 = 0 := fun o => by simp [rankO]
    have ec : ca = cb := by
      have hcases : (ca = cb) ∨ (ca = 0 ∧ cb = 1) ∨ (ca = 1 ∧ cb = 0) := by omega
      rcases hcases with e' | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact e'
      · rw [e1, e2, rank0, rank1 _ (e1 ▸ Ha.2)] at hlast
        exact absurd hlast.1 (by omega)
      · rw [e1, e2, rank0, rank1 _ (e2 ▸ Hb.2)] at hlast
        exact absurd hlast.1 (by omega)
    omega

/-- A position is within the generation of the origin. -/
lemma pos_bound (a : ℕ) (i : Fin d) : |pos ω a i| ≤ gen a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_cases ha : a = 0
    · rw [ha, pos]; simp
    obtain ⟨p, c, hc, hk, hp, -⟩ := VStep.eq_child a ha
    have hpos : pos ω a = pos ω p + (ω a).1 := by
      obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero ha
      rw [hk', pos, ← Nat.succ_eq_add_one, ← hk', hp]
    have hstep : |(ω a).1 i| ≤ 1 := by
      unfold markOf
      rw [ite_eq_right ha]
      simp only [nbr, Function.update_apply, Pi.zero_apply]
      split_ifs <;> simp
    have hg : gen a = gen p + 1 := by rw [hk]; exact VStep.gen_child p c hc
    rw [hpos, Pi.add_apply, hg]
    push_cast
    exact (abs_add_le _ _).trans (add_le_add (ih p (by omega)) hstep)

lemma castT_inj (hn : H ≤ n) (a b : ℕ) (ha : gen a ≤ H) (hb : gen b ≤ H) :
    (castT (pos ω a) : Torus d n) = castT (pos ω b) ↔ pos ω a = pos ω b := by
  refine ⟨fun h => funext fun i => ?_, fun h => by rw [h]⟩
  have h1 := congrFun h i
  simp only [castT] at h1
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  have h2 := abs_le.1 (pos_bound g w a i)
  have h3 := abs_le.1 (pos_bound g w b i)
  have h4 := Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.2 (by push_cast; omega))
  omega

lemma tstep_castT (x : Site d) (e : Fin d × Bool) :
    tstep (castT x : Torus d n) e = castT (x + nbr (0 : Site d) e) := by
  have h : x + nbr (0 : Site d) e = nbr x e := by
    funext i
    simp only [nbr, Pi.add_apply, Function.update_apply, Pi.zero_apply, zero_add]
    split_ifs with h <;> simp [h]
  rw [h]
  funext i
  simp only [tstep, castT, nbr, Function.update_apply]
  split_ifs <;> simp

lemma top_zero (a : ℕ) (ha : gen a ≤ H) : top (H : ℕ∞) a = 0 := by
  have : min (H : ℕ∞) (gen a : ℕ∞) = (gen a : ℕ∞) := min_eq_right (by exact_mod_cast ha)
  unfold top
  rw [this, ENat.toNat_natCast]
  exact VLawAux.iter_parent_self a

lemma below_zero (j : ℕ) : Below 0 j := by
  have h0 : gen 0 = 0 := VStep.gen_eq 0 0 (by norm_num) (by norm_num)
  exact ⟨by omega, by rw [h0, Nat.sub_zero]; exact VLawAux.iter_parent_self j⟩

/-- The records of the alive vertices below `m`. -/
noncomputable def L (m : ℕ) : List (ℕ × Rec d n) :=
  ((List.range m).filter fun a => alive g w H a).map fun a => (a, rec_ g w H a)

lemma find_one {q : ℕ → Bool} {l : List ℕ} {a : ℕ} (ha : a ∈ l) (hqa : q a = true)
    (hq : ∀ b ∈ l, q b = true → b = a) : l.find? q = some a := by
  cases h : l.find? q with
  | none => exact absurd hqa (List.find?_eq_none.1 h a ha)
  | some b => rw [hq b (List.mem_of_find?_eq_some h) (List.find?_some h)]

lemma last_range (q : ℕ → Bool) (m : ℕ) {β : Type*} (b : β) (f : ℕ → β) :
    (((List.range m).filter q).getLast?).elim b f
      = if h : ((Finset.range m).filter fun j => q j = true).Nonempty
        then f (((Finset.range m).filter fun j => q j = true).max' h) else b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hm : q m = true
    · have hne : ((Finset.range (m + 1)).filter fun j => q j = true).Nonempty :=
        ⟨m, by simp [hm]⟩
      have hmax : ((Finset.range (m + 1)).filter fun j => q j = true).max' hne = m := by
        refine le_antisymm (Finset.max'_le _ _ _ fun j hj => ?_)
          (Finset.le_max' _ _ (by simp [hm]))
        rw [Finset.mem_filter, Finset.mem_range] at hj
        omega
      rw [dite_eq_left hne, hmax, List.filter_singleton, hm]
      simp
    · have e : ((Finset.range (m + 1)).filter fun j => q j = true)
          = (Finset.range m).filter fun j => q j = true := by
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hm]
      rw [List.filter_singleton, Bool.eq_false_iff.2 hm]
      simp only [Bool.cond_false, List.append_nil, e]
      exact ih

/-- `freeStep` with the arrival read off. -/
lemma freeStep_eq (g : ℕ → Drw d) (P : List (ℕ × Rec d n)) (k : ℕ)
    (a : Option (Torus d n × Vtx))
    (h : (if k = 0 then some (0, (0, []))
      else (P.find? fun x => decide (x.1 = parent k)).bind fun x =>
        (x.2.2.2.2.2[childNo k]?).bind fun j =>
          if j.2 then some (tstep x.2.1 j.1, (0, x.2.2.1.2 ++ [rankO x.2.2.2 (childNo k)]))
          else none) = a) :
    freeStep g P k = match (generalizing := false) a with
      | none => P
      | some (y, v) =>
        let o : Bool := ((P.filter fun x => decide (x.2.1 = y)).getLast?).elim (g k).1
          fun x => x.2.2.2.2.1
        P ++ [(k, (y, v, (o, (g k).2.1,
          ((List.finRange 2).take (1 + o.toNat - (g k).2.1.toNat)).map (g k).2.2)))] := by
  subst h
  rfl

/-- One step of the free exploration. -/
lemma step_L (hn : H ≤ n) (m : ℕ) (hm : gen m ≤ H) :
    freeStep (n := n) g (L g w H m) m = L g w H (m + 1) := by
  have hL : L (n := n) g w H (m + 1)
      = L g w H m ++ (if alive g w H m = true then [(m, rec_ g w H m)] else []) := by
    unfold L
    rw [List.range_succ, List.filter_append, List.map_append]
    congr 1
    cases h : alive g w H m <;> simp [h]
  have hat' : (if m = 0 then some ((0 : Torus d n), ((0 : ℕ), ([] : List ℕ)))
      else ((L g w H m).find? fun x => decide (x.1 = parent m)).bind fun x =>
        (x.2.2.2.2.2[childNo m]?).bind fun j =>
          if j.2 then some (tstep x.2.1 j.1, (0, x.2.2.1.2 ++ [rankO x.2.2.2 (childNo m)]))
          else none)
      = if alive g w H m = true then some (castT (pos ω m), (0, adr g w H m)) else none := by
    by_cases h0 : m = 0
    · rw [ite_eq_left h0, h0, alive_zero, ite_eq_left rfl, pos, adr]
      congr 1
    obtain ⟨p, c, hc, hk, hp, hcn⟩ := VStep.eq_child m h0
    have hfind : ((L (n := n) g w H m).find? fun x => decide (x.1 = parent m))
        = if alive g w H p = true then some (p, rec_ g w H p) else none := by
      unfold L
      rw [List.find?_map, hp]
      split_ifs with ha
      · rw [find_one (a := p) (List.mem_filter.2 ⟨List.mem_range.2 (by omega), ha⟩)
          (by simp) (fun b _ h => by simpa using h)]
        rfl
      · rw [List.find?_eq_none.2 fun b hb => ?_]
        · rfl
        intro h
        have hbp : b = p := by simpa using h
        exact ha (hbp ▸ (List.mem_filter.1 hb).2)
    have hal : alive g w H m = (alive g w H p && keptO (out g w H p) c) := by
      rw [hk]; exact alive_child g w H p c hc
    rw [ite_eq_right h0, hfind, hal, hcn]
    cases hap : alive g w H p with
    | false => simp
    | true =>
      rw [ite_eq_left rfl, Bool.true_and, keptO_out g w H p c hc, Option.bind_some]
      change ((jumps g w H p)[c]?).bind (fun j => if j.2 = true then
        some (tstep (castT (pos ω p) : Torus d n) j.1,
          (0, adr g w H p ++ [rankO (out g w H p) c])) else none) = _
      rw [jumps_get g w H p c hc]
      by_cases hlt : c < 1 + (old g w H p).toNat - (g p).2.1.toNat
      swap
      · simp [hlt]
      rw [ite_eq_left hlt, Option.bind_some, decide_eq_true hlt, Bool.true_and]
      refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
      have hpos : pos ω m = pos ω p + nbr (0 : Site d) ((g p).2.2 ⟨c, hc⟩).1 := by
        obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have hs : (ω m).1 = nbr (0 : Site d) ((g p).2.2 ⟨c, hc⟩).1 := by
          unfold markOf
          rw [ite_eq_right h0, hk, slot_child g p c hc]
        rw [← hs, hk', pos, ← Nat.succ_eq_add_one, ← hk', hp]
      rw [tstep_castT, hpos, adr_of_ne g w H m h0, hp, hcn]
  rw [freeStep_eq g (L g w H m) m _ hat', hL]
  cases ha : alive g w H m with
  | false => simp
  | true =>
    have hold : (((L (n := n) g w H m).filter fun x =>
          decide (x.2.1 = castT (pos ω m))).getLast?).elim (g m).1 (fun x => x.2.2.2.2.1)
        = old g w H m := by
      unfold L
      rw [List.filter_map, List.filter_filter, List.getLast?_map, Option.elim_map]
      rw [last_range]
      unfold old
      rw [VLawAux.data_snd]
      have e : ((Finset.range m).filter fun j => (((fun x : ℕ × Rec d n =>
            decide (x.2.1 = castT (pos ω m))) ∘ fun a => (a, rec_ g w H a)) j
              && alive g w H j) = true) = VLawAux.prior false H ω m := by
        unfold VLawAux.prior
        refine Finset.filter_congr fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hgj : gen j ≤ H := by
          have h1 := (VStep.gen_lt_iff m (H + 1)).2 (by omega)
          have h2 := (VStep.gen_lt_iff j (H + 1)).1 (by omega)
          omega
        have hc := castT_inj (n := n) g w H hn j m hgj hm
        simp only [Function.comp_apply, rec_, Bool.and_eq_true, decide_eq_true_eq, hc,
          top_zero H m hm, below_zero j, true_and, alive]
        exact and_comm
      simp only [e]
      split_ifs with hp hs
      · simp only [Function.comp_apply, rec_, out, markOf_new]
      · simp at hs
      · exact (markOf_old g w m).symm
    rw [ite_eq_left rfl, ite_eq_left rfl]
    change L g w H m ++ [(m, (castT (pos ω m), ((0, adr g w H m),
      ((((L (n := n) g w H m).filter fun x =>
          decide (x.2.1 = castT (pos ω m))).getLast?).elim (g m).1 (fun x => x.2.2.2.2.1),
        (g m).2.1,
        ((List.finRange 2).take (1 + ((((L (n := n) g w H m).filter fun x =>
          decide (x.2.1 = castT (pos ω m))).getLast?).elim (g m).1 (fun x => x.2.2.2.2.1)).toNat
            - (g m).2.1.toNat)).map (g m).2.2))))] = _
    rw [hold]
    rfl

/-- The records of the alive vertices, in the order of the heap. -/
noncomputable def recs : List (Rec d n) :=
  ((List.range (2 ^ (H + 1) - 1)).filter fun a => alive g w H a).map (rec_ g w H)

lemma freeRecs_eq (hn : H ≤ n) : freeRecs (n := n) H g = recs g w H := by
  have key : ∀ m ≤ 2 ^ (H + 1) - 1,
      (List.range m).foldl (freeStep (n := n) g) [] = L g w H m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hg : gen m ≤ H := by
        have := (VStep.gen_lt_iff m (H + 1)).1 (by omega)
        omega
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      exact step_L g w H hn m hg
  unfold freeRecs recs
  rw [key _ le_rfl]
  unfold L
  rw [List.map_map]
  rfl

end Run

/-! ## The states of the root and of its children -/

section States

variable (g : ℕ → Drw d) (w : Site d × Bool) (H : ℕ)

local notation "ω" => markOf g w

/-- The direction by which a vertex is entered. -/
def inc (a : ℕ) : Option (Fin d × Bool) :=
  if a = 0 then none else some (slot g a).1

lemma gen_le_of_lt {a : ℕ} (ha : gen a ≤ H) : a < 2 ^ (H + 1) - 1 :=
  (VStep.gen_lt_iff a (H + 1)).2 (by omega)

lemma find_rec (a : ℕ) (ha : alive g w H a = true) (hg : gen a ≤ H) :
    ((recs (n := n) g w H).find? fun c => decide (c.2.1 = (0, adr g w H a)))
        = some (rec_ g w H a) := by
  unfold recs
  rw [List.find?_map, find_one (a := a)
    (List.mem_filter.2 ⟨List.mem_range.2 (gen_le_of_lt H hg), ha⟩) (by simp [rec_])]
  · rfl
  intro b hb h
  have h' : adr g w H b = adr g w H a := by simpa [rec_] using h
  exact adr_inj g w H b a (List.mem_filter.1 hb).2 ha h'

lemma childR_rec (a c : ℕ) (hc : c < 2) (ha : alive g w H a = true)
    (hg : gen (2 * a + 1 + c) ≤ H) :
    childR (recs (n := n) g w H) (rec_ g w H a) c = if alive g w H (2 * a + 1 + c) = true
      then some (rec_ g w H (2 * a + 1 + c)) else none := by
  have hal : alive g w H (2 * a + 1 + c) = keptO (out g w H a) c := by
    rw [alive_child g w H a c hc, ha, Bool.true_and]
  unfold childR
  change (if keptO (out g w H a) c = true then
    (recs (n := n) g w H).find?
        (fun x => decide (x.2.1 = (0, adr g w H a ++ [rankO (out g w H a) c]))) else none) = _
  rw [← hal]
  split_ifs with h
  swap
  · rfl
  have e : adr g w H (2 * a + 1 + c) = adr g w H a ++ [rankO (out g w H a) c] := by
    have h1 : parent (2 * a + 1 + c) = a := by unfold parent; omega
    have h2 : childNo (2 * a + 1 + c) = c := by unfold childNo; omega
    rw [adr_of_ne g w H _ (by omega), h1, h2]
  rw [← e]
  exact find_rec g w H _ h hg

lemma gen_sub_le (v k : ℕ) (hv : v < 3) : gen (VStep.sub v k) ≤ gen k + 1 := by
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
  · simp [VStep.sub]
  · have := VStep.gen_subIx 0 k two_pos
    simp only [subIx, zero_add] at this
    exact this.le
  · have := VStep.gen_subIx 1 k one_lt_two
    simp only [subIx] at this
    exact this.le

variable (v : ℕ) (hv : v < 3) (hav : alive g w H v = true)
include hv hav

lemma heapR_rec (k : ℕ) : k < 2 ^ H - 1 →
    heapR (recs (n := n) g w H) (rec_ g w H v) k = if alive g w H (VStep.sub v k) = true
      then some (rec_ g w H (VStep.sub v k), if k = 0 then none else inc g (VStep.sub v k))
      else none := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [VStep.sub_zero, ite_eq_left hav, ite_eq_left rfl, heapR]
    obtain ⟨p, c, hc, hkp, hp, hcn⟩ := VStep.eq_child k hk0
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hsub : VStep.sub v k = 2 * VStep.sub v p + 1 + c := by
      rw [hkp]; exact VStep.sub_child v p c hc
    have hpj : parent (j + 1) = p := by rw [← Nat.succ_eq_add_one, ← hj, hp]
    have hcj : childNo (j + 1) = c := by rw [← Nat.succ_eq_add_one, ← hj, hcn]
    have hs0 : VStep.sub v k ≠ 0 := by omega
    have hg : gen (VStep.sub v k) ≤ H := by
      have h1 := gen_sub_le v k hv
      have h2 := (VStep.gen_lt_iff k H).1 hk
      omega
    have e : heapR (recs (n := n) g w H) (rec_ g w H v) k =
        (heapR (recs (n := n) g w H) (rec_ g w H v) p).bind fun x =>
        (childR (recs (n := n) g w H) x.1 c).map fun y => (y, (x.1.2.2.2.2[c]?).map Prod.fst) := by
      rw [hj, Nat.succ_eq_add_one, heapR, hpj, hcj]
    rw [e, ih p (by omega) (by omega), ite_eq_right hk0]
    cases hap : alive g w H (VStep.sub v p) with
    | false =>
      rw [ite_eq_right (by simp), ite_eq_right]
      · rfl
      rw [hsub, alive_child g w H _ c hc, hap]
      simp
    | true =>
      rw [ite_eq_left rfl, Option.bind_some]
      change (childR (recs (n := n) g w H) (rec_ g w H (VStep.sub v p)) c).map
        (fun y => (y, ((jumps g w H (VStep.sub v p))[c]?).map Prod.fst)) = _
      rw [childR_rec g w H _ c hc hap (hsub ▸ hg), ← hsub]
      split_ifs with h
      swap
      · rfl
      have hkept : c < 1 + (old g w H (VStep.sub v p)).toNat - (g (VStep.sub v p)).2.1.toNat := by
        rw [hsub, alive_child g w H _ c hc, keptO_out g w H _ c hc] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.2.1
      have hslot : slot g (VStep.sub v k) = (g (VStep.sub v p)).2.2 ⟨c, hc⟩ := by
        rw [hsub]; exact slot_child g _ c hc
      rw [jumps_get g w H _ c hc, ite_eq_left hkept, Option.map_some, Option.map_some]
      unfold inc
      rw [ite_eq_right hs0, hslot]

omit hv hav in
lemma isFirstR_rec (hn : H ≤ n) (s : ℕ) (hs : alive g w H s = true) (hg : gen s ≤ H) :
    isFirstR (recs (n := n) g w H) (rec_ g w H s)
      = @decide (IsNew false H (markOf g w) s) (Classical.propDecidable _) := by
  classical
  unfold isFirstR
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  set q : ℕ → Bool := fun b => alive g w H b
    && decide ((rec_ (n := n) g w H b).1 = (rec_ (n := n) g w H s).1) with hq
  have hfind : ((recs (n := n) g w H).find? fun c => decide (c.1 = (rec_ (n := n) g w H s).1))
      = ((List.range (2 ^ (H + 1) - 1)).find? q).map (rec_ g w H) := by
    unfold recs
    rw [List.find?_map, List.find?_filter]
    congr 1
  have hqs : q s = true := by simp [hq, hs]
  have hsm : s ∈ List.range (2 ^ (H + 1) - 1) := List.mem_range.2 (gen_le_of_lt H hg)
  obtain ⟨b, hb⟩ : ∃ b, (List.range (2 ^ (H + 1) - 1)).find? q = some b := by
    cases h : (List.range (2 ^ (H + 1) - 1)).find? q with
    | none => exact absurd hqs (List.find?_eq_none.1 h s hsm)
    | some b => exact ⟨b, rfl⟩
  rw [hfind, hb]
  obtain ⟨hqb, hbm, hfirst⟩ := List.find?_range_eq_some.1 hb
  have hab : alive g w H b = true := by
    simp only [hq, Bool.and_eq_true] at hqb
    exact hqb.1
  have e1 : (Option.map (fun c => c.2.1) (Option.map (rec_ (n := n) g w H) (some b))
      = some (rec_ (n := n) g w H s).2.1) ↔ b = s := by
    simp only [Option.map_some, Option.some.injEq, rec_, Prod.mk.injEq, true_and]
    exact ⟨fun h => adr_inj g w H b s hab hs h, fun h => by rw [h]⟩
  rw [e1]
  have hgen : ∀ j < s, gen j ≤ H := by
    intro j hj
    have h1 := (VStep.gen_lt_iff s (H + 1)).2 (by omega : gen s < H + 1)
    have h2 := (VStep.gen_lt_iff j (H + 1)).1 (by omega)
    omega
  have hsite : ∀ j < s, ((rec_ (n := n) g w H j).1 = (rec_ (n := n) g w H s).1
      ↔ pos ω j = pos ω s) := fun j hj => castT_inj g w H hn j s (hgen j hj) hg
  constructor
  · intro h j hj haj _ hpos
    have := hfirst j (h ▸ hj)
    have hqj : q j = true := by
      simp only [hq, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨haj, (hsite j hj).2 hpos⟩
    rw [hqj] at this
    exact absurd this (by simp)
  · intro h
    have hbs : b ≤ s := by
      by_contra hc
      have := hfirst s (by omega)
      rw [hqs] at this
      exact absurd this (by simp)
    refine le_antisymm hbs (not_lt.1 fun hlt => ?_)
    simp only [hq, Bool.and_eq_true, decide_eq_true_eq] at hqb
    refine h b hlt hqb.1 ?_ ((hsite b hlt).1 hqb.2)
    rw [top_zero H s hg]
    exact below_zero b

omit hv hav in
/-- The number of an axis among those of `A` separates the axes. -/
lemma rank_inj (A : Finset (Fin d)) (hA : A.card < 2 ^ (H + 1)) (x y : Fin d) (hx : x ∈ A)
    (hy : y ∈ A) :
    Fin.ofNat (2 ^ (H + 1)) (A.filter (· < x)).card
      = Fin.ofNat (2 ^ (H + 1)) (A.filter (· < y)).card ↔ x = y := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have hlt : ∀ z ∈ A, (A.filter (· < z)).card < 2 ^ (H + 1) := fun z _ =>
    lt_of_le_of_lt (Finset.card_filter_le _ _) hA
  have hmono : ∀ z ∈ A, ∀ z', z < z' → (A.filter (· < z)).card < (A.filter (· < z')).card := by
    intro z hz z' hzz
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun a ha => ?_).2 ⟨z, ?_, ?_⟩)
    · rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.trans hzz⟩
    · exact Finset.mem_filter.2 ⟨hz, hzz⟩
    · simp
  have h' := congrArg Fin.val h
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (hlt x hx), Nat.mod_eq_of_lt (hlt y hy)] at h'
  rcases lt_trichotomy x y with hc | hc | hc
  · exact absurd h' (hmono x hx y hc).ne
  · exact hc
  · exact absurd h' (hmono y hy x hc).ne'

lemma stateR_rec (hn : H ≤ n) :
    stateR H (recs (n := n) g w H) (rec_ g w H v)
      = fun j : Fin (2 ^ H - 1) => vraw H false H (markOf g w) v j.val := by
  classical
  set A := axesR (recs (n := n) g w H) (rec_ (n := n) g w H v) H with hA
  have hAcard : A.card < 2 ^ (H + 1) := by
    have h1 : A.card ≤ 2 ^ H - 1 := by
      refine le_trans Finset.card_biUnion_le (le_trans (Finset.sum_le_sum fun k _ => ?_)
        (le_of_eq (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one])))
      cases ((heapR (recs (n := n) g w H) (rec_ (n := n) g w H v) k).bind fun x => x.2) with
      | none => simp
      | some e => simp
    have h2 : 2 ^ H ≤ 2 ^ (H + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ H)
    have h3 : 1 ≤ 2 ^ H := Nat.one_le_two_pow
    omega
  have hgs : ∀ k < 2 ^ H - 1, gen (VStep.sub v k) ≤ H := by
    intro k hk
    have h1 := gen_sub_le v k hv
    have h2 := (VStep.gen_lt_iff k H).1 hk
    omega
  set F := forestR H (recs (n := n) g w H) (rec_ (n := n) g w H v) with hF
  set st : ℕ → Step H := fun k =>
    stepR H A (if k = 0 then none else inc g (VStep.sub v k)) with hst
  have hFsome : ∀ k < 2 ^ H - 1, alive g w H (VStep.sub v k) = true →
      F k = some (st k, VStep.bits false H (markOf g w) (VStep.sub v k)) := by
    intro k hk ha
    have hg := hgs k hk
    simp only [hF, forestR, ite_eq_left hk, heapR_rec g w H v hv hav k hk, ite_eq_left ha,
      Option.map_some, ← hA, Option.some.injEq]
    set s := VStep.sub v k with hs
    have hkid : ∀ c < 2, (if gen k + 1 < H then
        (childR (recs (n := n) g w H) (rec_ (n := n) g w H s) c).isSome
        else keptO (out g w H s) c) = alive g w H (2 * s + 1 + c) := by
      intro c hc
      have hal : alive g w H (2 * s + 1 + c) = keptO (out g w H s) c := by
        rw [alive_child g w H s c hc, ha, Bool.true_and]
      split_ifs with h
      swap
      · exact hal.symm
      have hgc : gen (2 * s + 1 + c) ≤ H := by
        rw [VStep.gen_child s c hc]
        have := gen_sub_le v k hv
        rw [← hs] at this
        omega
      rw [childR_rec g w H s c hc ha hgc]
      cases alive g w H (2 * s + 1 + c) <;> rfl
    refine Prod.ext rfl ?_
    unfold VStep.bits
    refine Prod.ext rfl (Prod.ext (markOf_new g w s).symm (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · exact isFirstR_rec g w H hn s ha hg
    · refine (hkid 0 two_pos).trans ?_
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      rfl
    · refine (hkid 1 one_lt_two).trans ?_
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      rfl
  have hFnone : ∀ k < 2 ^ H - 1, ¬ alive g w H (VStep.sub v k) = true → F k = none := by
    intro k hk ha
    simp only [hF, forestR, ite_eq_left hk, heapR_rec g w H v hv hav k hk, ite_eq_right ha,
      Option.map_none]
  funext ⟨j, hj⟩
  change canon F id ⟨j, hj⟩ = vraw H false H ω v j
  unfold canon
  simp only [id_eq]
  by_cases haj : alive g w H (VStep.sub v j) = true
  swap
  · rw [hFnone j hj haj, VStep.vraw_of_not false H ω H v j fun h => haj h.2]
    rfl
  rw [hFsome j hj haj, Option.map_some]
  by_cases hj0 : j = 0
  · subst hj0
    have hm : 0 < 2 ^ H - 1 := hj
    rw [ite_eq_left rfl, VStep.vraw_root false H ω H v hm hav, VStep.sub_zero]
  rw [ite_eq_right hj0, VStep.vraw_of_pos false H ω H v j hj0 hj haj]
  set P := VStep.Present false H ω v with hP
  set Q := VStep.Same ω v with hQ
  have hsub0 : ∀ i, i ≠ 0 → VStep.sub v i ≠ 0 := by
    intro i hi
    unfold VStep.sub
    omega
  -- the step of a present vertex
  have hstp : ∀ i, i ≠ 0 → VStep.stp ω v i = nbr (0 : Site d) (slot g (VStep.sub v i)).1 := by
    intro i hi
    unfold VStep.stp markOf
    rw [ite_eq_right (hsub0 i hi)]
  have hax : ∀ i < 2 ^ H - 1, i ≠ 0 → alive g w H (VStep.sub v i) = true →
      (slot g (VStep.sub v i)).1.1 ∈ A := by
    intro i hi hi0 ha
    rw [hA]
    unfold axesR
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_range.2 hi, ?_⟩
    rw [heapR_rec g w H v hv hav i hi, ite_eq_left ha]
    simp [inc, hi0, hsub0 i hi0]
  have hst1 : ∀ i, i ≠ 0 → (st i).1
      = Fin.ofNat (2 ^ (H + 1)) (A.filter (· < (slot g (VStep.sub v i)).1.1)).card
      ∧ (st i).2 = (slot g (VStep.sub v i)).1.2 := by
    intro i hi
    simp [hst, hi, inc, hsub0 i hi, stepR]
  have hnbr : ∀ e e' : Fin d × Bool,
      (nbr (0 : Site d) e = nbr 0 e' ∨ nbr (0 : Site d) e = -nbr 0 e' ↔ e.1 = e'.1)
      ∧ (e.1 = e'.1 → (nbr (0 : Site d) e = nbr 0 e' ↔ e.2 = e'.2)) := by
    intro e e'
    have hn0 : ∀ x : Fin d × Bool, nbr (0 : Site d) x = Pi.single x.1 (if x.2 then 1 else -1) := by
      intro x
      funext i
      simp [nbr, Function.update_apply, Pi.single_apply]
    obtain ⟨a, b⟩ := e
    obtain ⟨a', b'⟩ := e'
    simp only [hn0]
    have hne : a ≠ a' → ∀ z z' : ℤ, z ≠ 0 → Pi.single (M := fun _ => ℤ) a z ≠ Pi.single a' z' := by
      intro h z z' hz he
      have := congrFun he a
      rw [Pi.single_eq_same, Pi.single_eq_of_ne h] at this
      exact hz this
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
    · by_contra hc
      rcases h with h | h
      · exact hne hc _ _ (by cases b <;> simp) h
      · rw [← Pi.single_neg] at h
        exact hne hc _ _ (by cases b <;> simp) h
    · subst h
      rw [← Pi.single_neg]
      cases b <;> cases b' <;> simp
    · subst h
      rw [(Pi.single_injective a).eq_iff]
      cases b <;> cases b' <;> simp
  have hsame : ∀ a b, a < 2 ^ H - 1 → b < 2 ^ H - 1 → P a → P b →
      ((st a).1 = (st b).1 ↔ Q a b) := by
    intro a b ha hb hPa hPb
    have haa : alive g w H (VStep.sub v a) = true := hPa.2
    have hab : alive g w H (VStep.sub v b) = true := hPb.2
    rw [(hst1 a hPa.1).1, (hst1 b hPb.1).1,
      rank_inj H A hAcard _ _ (hax a ha hPa.1 haa) (hax b hb hPb.1 hab)]
    change _ ↔ VStep.stp ω v a = VStep.stp ω v b ∨ VStep.stp ω v a = -VStep.stp ω v b
    rw [hstp a hPa.1, hstp b hPb.1, (hnbr _ _).1]
  have hPj : P j := ⟨hj0, haj⟩
  have hmates : ((Finset.range (j + 1)).filter fun i =>
        i ≠ 0 ∧ (F i).elim false (fun m => decide (m.step.1 = (st j).1)) = true)
      = VStep.mates P Q j := by
    unfold VStep.mates
    refine Finset.filter_congr fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hi' : i < 2 ^ H - 1 := by omega
    by_cases ha : alive g w H (VStep.sub v i) = true
    · rw [hFsome i hi' ha]
      simp only [Option.elim_some, Node.step]
      constructor
      · rintro ⟨h0, h⟩
        exact ⟨⟨h0, ha⟩, (hsame i j hi' hj ⟨h0, ha⟩ hPj).1 (of_decide_eq_true h)⟩
      · rintro ⟨h0, h⟩
        exact ⟨h0.1, decide_eq_true ((hsame i j hi' hj h0 hPj).2 h)⟩
    · rw [hFnone i hi' ha]
      simp only [Option.elim_none, Bool.false_eq_true, and_false, false_iff]
      exact fun h => ha h.1.2
  have hstj : Node.step (st j, VStep.bits false H ω (VStep.sub v j)) = st j := rfl
  simp only [hstj]
  have hi0 : (if hs : ((Finset.range (j + 1)).filter fun i =>
        i ≠ 0 ∧ (F i).elim false (fun m => decide (m.step.1 = (st j).1)) = true).Nonempty
      then ((Finset.range (j + 1)).filter fun i =>
        i ≠ 0 ∧ (F i).elim false (fun m => decide (m.step.1 = (st j).1)) = true).min' hs
      else j) = VStep.fst P Q j := by
    unfold VStep.fst
    simp only [hmates]
  rw [hi0]
  set i0 := VStep.fst P Q j with hi0d
  obtain ⟨hle, hlead, hrel⟩ := VStep.fst_spec (VStep.same_equiv ω v) hPj
  rw [← hQ, ← hi0d] at hlead hrel
  rw [← hi0d] at hle
  have hPi0 : P i0 := hlead.1
  have hi0lt : i0 < 2 ^ H - 1 := by omega
  have hai0 : alive g w H (VStep.sub v i0) = true := hPi0.2
  have hused : (((Finset.range i0).filter fun i => i ≠ 0).biUnion fun i =>
        (F i).elim ∅ (fun m => {m.step.1})).card = VStep.axno false H ω v j := by
    have e : (((Finset.range i0).filter fun i => i ≠ 0).biUnion fun i =>
          (F i).elim ∅ (fun m => {m.step.1}))
        = ((Finset.range i0).filter fun i => i ≠ 0 ∧ alive g w H (VStep.sub v i) = true).image
            fun i => (st i).1 := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨i, ⟨hi, h0⟩, hx⟩
        have hi' : i < 2 ^ H - 1 := by omega
        by_cases ha : alive g w H (VStep.sub v i) = true
        · rw [hFsome i hi' ha] at hx
          exact ⟨i, ⟨hi, h0, ha⟩, (Finset.mem_singleton.1 hx).symm⟩
        · rw [hFnone i hi' ha] at hx
          exact absurd hx (Finset.notMem_empty _)
      · rintro ⟨i, ⟨hi, h0, ha⟩, rfl⟩
        refine ⟨i, ⟨hi, h0⟩, ?_⟩
        rw [hFsome i (by omega) ha]
        exact Finset.mem_singleton_self _
    rw [e]
    unfold VStep.axno
    rw [← hP, ← hQ, ← hi0d]
    refine VStep.card_image_eq_numb (VStep.same_equiv ω v) _ i0 _ (fun i => ?_) fun a b ha hb => ?_
    · rw [Finset.mem_filter, Finset.mem_range]
      exact Iff.rfl
    · exact hsame a b (by omega) (by omega)
  have hsgn : (F i0).elim true (fun m => m.step.2) = (st i0).2 := by
    rw [hFsome i0 hi0lt hai0]
    rfl
  have hfsteq : (F i0).elim true (fun m => m.step.2) = (slot g (VStep.sub v i0)).1.2 := by
    rw [hsgn, (hst1 i0 hPi0.1).2]
  rw [hused, hfsteq]
  refine congrArg some (Prod.ext (Prod.ext rfl ?_) rfl)
  change decide ((slot g (VStep.sub v i0)).1.2 = (st j).2) = VStep.sgn false H ω v j
  unfold VStep.sgn
  rw [← hP, ← hQ, ← hi0d, (hst1 j hj0).2]
  refine decide_eq_decide.2 ?_
  have haxes : (slot g (VStep.sub v j)).1.1 = (slot g (VStep.sub v i0)).1.1 := by
    have h1 : VStep.stp ω v i0 = VStep.stp ω v j
        ∨ VStep.stp ω v i0 = -VStep.stp ω v j := hrel
    rw [hstp i0 hPi0.1, hstp j hj0, (hnbr _ _).1] at h1
    exact h1.symm
  rw [hstp j hj0, hstp i0 hPi0.1, (hnbr _ _).2 haxes]
  exact eq_comm

end States

/-! ## The two identities -/

/-- The value at a state which exists, else zero. -/
def vo {H : ℕ} (V : State H → ℝ) (o : Option (State H)) : ℝ := o.elim 0 V

section Sums

variable (g : ℕ → Drw d) (w : Site d × Bool) (H : ℕ) (V W : State H → ℝ)

local notation "ω" => markOf g w

lemma vR_stateR (hH : 1 ≤ H) (hd : 2 ^ (H + 1) ≤ d) (hn : H ≤ n) (v : ℕ) (hv : v < 3)
    (hav : alive g w H v = true) :
    vR V (stateR H (recs (n := n) g w H) (rec_ g w H v))
        = vo V (vstate false H (markOf g w) v) := by
  classical
  have h1 := (VStepStmt_holds d false H ω v hH hd).1
  have ha : Alive false (H : ℕ∞) ω v := hav
  have h2 := h1.2 ha
  rw [stateR_rec g w H v hv hav hn]
  unfold vstate at h2 ⊢
  dsimp only at h2 ⊢
  rw [ite_eq_left ha] at h2 ⊢
  unfold vR vo
  split_ifs with hs
  · rfl
  · rw [dite_eq_right hs] at h2
    simp at h2

lemma vstate_none (v : ℕ) (hav : ¬ alive g w H v = true) :
    vstate false H (markOf g w) v = none := by
  classical
  unfold vstate
  dsimp only
  rw [ite_eq_right (show ¬ Alive false (H : ℕ∞) ω v from hav)]

/-- A sum over the records is a sum over the alive vertices. -/
lemma sum_records (φ : Rec d n → ℝ) :
    ((recs (n := n) g w H).map φ).sum = ∑ a ∈ Finset.range (2 ^ (H + 1) - 1),
      if alive g w H a = true then φ (rec_ g w H a) else 0 := by
  have key : ∀ (l : List ℕ) (q : ℕ → Bool) (f : ℕ → ℝ),
      ((l.filter q).map f).sum = (l.map fun a => if q a = true then f a else 0).sum := by
    intro l q f
    induction l with
    | nil => rfl
    | cons x l ih =>
      cases hx : q x <;> simp [hx, ih]
  unfold recs
  rw [List.map_map, key]
  have e : ∀ (f : ℕ → ℝ) (m : ℕ), ((List.range m).map f).sum = ∑ a ∈ Finset.range m, f a := by
    intro f m
    induction m with
    | zero => rfl
    | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  rw [e]
  rfl

lemma adr_nil_iff (a : ℕ) : adr g w H a = [] ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, adr]⟩
  by_contra ha
  rw [adr_of_ne g w H a ha] at h
  simp at h

lemma sum_roots (φ : Rec d n → ℝ) :
    ((recs (n := n) g w H).map fun q => if q.2.1.2 = [] then
        φ q else 0).sum = φ (rec_ g w H 0) := by
  rw [sum_records g w H]
  have h0 : 0 < 2 ^ (H + 1) - 1 := by
    have : 2 ^ 1 ≤ 2 ^ (H + 1) := Nat.pow_le_pow_right two_pos (by omega)
    omega
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 h0)]
  · rw [ite_eq_left (alive_zero g w H),
      ite_eq_left (show (rec_ (n := n) g w H 0).2.1.2 = [] by simp [rec_, adr])]
  · intro a _ ha
    split_ifs with h1 h2
    · exact absurd ((adr_nil_iff g w H a).1 h2) ha
    · rfl
    · rfl

lemma rootSum_eq (hH : 1 ≤ H) (hd : 2 ^ (H + 1) ≤ d) (hn : H ≤ n) :
    rootSum H V (recs (n := n) g w H) = vo V (vstate false H (markOf g w) 0) := by
  unfold rootSum
  rw [sum_roots g w H, vR_stateR g w H V hH hd hn 0 (by omega) (alive_zero g w H)]

lemma childTerm_eq (hH : 1 ≤ H) (hd : 2 ^ (H + 1) ≤ d) (hn : H ≤ n) :
    childTerm H V W (recs (n := n) g w H) (rec_ g w H 0)
      = vo V (vstate false H (markOf g w) 1) + vo V (vstate false H (markOf g w) 2)
        - vo W (vstate false H (markOf g w) 0) := by
  unfold childTerm
  rw [vR_stateR g w H W hH hd hn 0 (by omega) (alive_zero g w H)]
  congr 1
  have key : ∀ (l : List (Rec d n)) (q : Rec d n → Bool) (f : Rec d n → ℝ),
      ((l.filter q).map f).sum = (l.map fun a => if q a = true then f a else 0).sum := by
    intro l q f
    induction l with
    | nil => rfl
    | cons x l ih =>
      cases hx : q x <;> simp [hx, ih]
  rw [key, sum_records g w H]
  have h3 : 3 ≤ 2 ^ (H + 1) - 1 := by
    have : 2 ^ 2 ≤ 2 ^ (H + 1) := Nat.pow_le_pow_right two_pos (by omega)
    omega
  have hchild : ∀ a, alive g w H a = true →
      (isChild (rec_ (n := n) g w H 0) (rec_ g w H a) = true ↔ a = 1 ∨ a = 2) := by
    intro a ha
    simp only [isChild, rec_, true_and, decide_eq_true_eq, adr]
    constructor
    · rintro ⟨h1, h2⟩
      have ha0 : a ≠ 0 := fun h => h1 ((adr_nil_iff g w H a).2 h)
      rw [adr_of_ne g w H a ha0, List.dropLast_concat, adr_nil_iff] at h2
      unfold parent at h2
      omega
    · intro h
      have ha0 : a ≠ 0 := by omega
      have hp : parent a = 0 := by unfold parent; omega
      rw [adr_of_ne g w H a ha0, List.dropLast_concat, hp]
      exact ⟨by simp, by rw [adr]⟩
  rw [← Finset.sum_subset (s₁ := {1, 2}) (s₂ := Finset.range (2 ^ (H + 1) - 1))]
  · rw [Finset.sum_pair (by norm_num)]
    have one : ∀ a, (a = 1 ∨ a = 2) → (if alive g w H a = true then
        (if isChild (rec_ (n := n) g w H 0) (rec_ g w H a) = true
          then vR V (stateR H (recs (n := n) g w H) (rec_ g w H a)) else 0) else 0)
        = vo V (vstate false H (markOf g w) a) := by
      intro a h12
      split_ifs with ha hc
      · exact vR_stateR g w H V hH hd hn a (by omega) ha
      · exact absurd ((hchild a ha).2 h12) hc
      · rw [vstate_none g w H a ha]; rfl
    rw [one 1 (Or.inl rfl), one 2 (Or.inr rfl)]
  · intro a ha
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [Finset.mem_range]
    omega
  · intro a _ ha
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    split_ifs with h1 h2
    · exact absurd ((hchild a h1).1 h2) ha
    · rfl
    · rfl

end Sums

/-! ## The laws of the states in the model -/

/-- The mean of a function of the states of the root and of its two children. -/
lemma integral_states {lam r p : ℝ} (hlam : 0 < lam) (H : ℕ) (hH : 1 ≤ H)
    (hd : 2 ^ (H + 1) ≤ d) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (Φ : Option (State H) → Option (State H) × Option (State H) → ℝ) :
    ∫ ω, Φ (vstate false H ω 0) (vstate false H ω 1, vstate false H ω 2)
        ∂marksLaw d lam r p
      = ∑ t : State H, initAt lam H false r p (tauOf d) t
          * ∑ c, offAt lam H r p (tauOf d) t c * Φ (some t) c := by
  classical
  have hμ : IsProbabilityMeasure (marksLaw d lam r p) := by unfold marksLaw; infer_instance
  set μ := marksLaw d lam r p with hμd
  set S : Marks d → Option (State H) × Option (State H) × Option (State H) :=
    fun ω => (vstate false H ω 0, vstate false H ω 1, vstate false H ω 2) with hS
  have hSm : Measurable S :=
    (BranchLaplace.measurable_vstate false H d 0).prodMk
      ((BranchLaplace.measurable_vstate false H d 1).prodMk
        (BranchLaplace.measurable_vstate false H d 2))
  have hfib : ∀ o (c : Option (State H) × Option (State H)),
      μ.real (S ⁻¹' {(o, c)}) = μ.real {ω | vstate false H ω 0 = o}
        * StateTree.q lam r p (tauOf d) o c := by
    intro o c
    set f : ℕ → Option (State H) := fun k => if k = 0 then o else if k = 1 then c.1 else c.2
      with hf
    have h := StateTree.E_succ (d := d) VLawStmt_holds lam hlam hH hd r hr p hp false 0 f
    have e1 : StateTree.E (d := d) false H (0 + 1) f = S ⁻¹' {(o, c)} := by
      ext ω
      simp only [StateTree.E, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, hS,
        Prod.ext_iff]
      constructor
      · intro h'
        exact ⟨h' 0 (by norm_num), h' 1 (by norm_num), h' 2 (by norm_num)⟩
      · rintro ⟨h0, h1, h2⟩ k hk
        have : k = 0 ∨ k = 1 ∨ k = 2 := by
          have : k < 3 := by simpa using hk
          omega
        rcases this with rfl | rfl | rfl
        · exact h0
        · exact h1
        · exact h2
    have e0 : StateTree.E (d := d) false H 0 f = {ω | vstate false H ω 0 = o} := by
      ext ω
      simp only [StateTree.E, Set.mem_ofPred_eq]
      constructor
      · intro h'
        exact h' 0 (by norm_num)
      · intro h' k hk
        have : k = 0 := by
          have : k < 1 := by simpa using hk
          omega
        subst this
        exact h'
    have e2 : genSet 0 = {0} := by decide
    rw [e1, e0, e2, Finset.prod_singleton] at h
    exact h
  have hnone : μ.real {ω | vstate false H ω 0 = none} = 0 := by
    have : {ω : Marks d | vstate false H ω 0 = none} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have h1 := (VStepStmt_holds d false H ω 0 hH hd).1.2 (by
        show (data false (H : ℕ∞) ω 0).1 = true
        rw [VLawAux.data_fst]; rfl)
      rw [h] at h1
      simp at h1
    rw [this, measureReal_empty]
  have hsome : ∀ t, μ.real {ω | vstate false H ω 0 = some t}
      = initAt lam H false r p (tauOf d) t := fun t =>
    InitLawStmt_holds lam hlam H hH d hd r hr p hp false t
  have hmap : ∫ ω, Φ (S ω).1 (S ω).2 ∂μ = ∫ x, Φ x.1 x.2 ∂μ.map S :=
    (integral_map (φ := S) (f := fun x => Φ x.1 x.2) hSm.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable).symm
  have : IsProbabilityMeasure (μ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hSm.aemeasurable).2 hμ
  change ∫ ω, Φ (S ω).1 (S ω).2 ∂μ = _
  rw [hmap, integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Fintype.sum_option]
  have hterm : ∀ o c, (μ.map S).real {(o, c)} • Φ o c
      = μ.real {ω | vstate false H ω 0 = o} * (StateTree.q lam r p (tauOf d) o c * Φ o c) := by
    intro o c
    rw [map_measureReal_apply hSm (measurableSet_singleton _), hfib, smul_eq_mul, mul_assoc]
  simp only [hterm, hnone, zero_mul, Finset.sum_const_zero, zero_add, hsome]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  rfl

/-- A mean over the draws of a function of the states is the same mean in the model. -/
lemma transfer {lam r p : ℝ} (hlam : 0 < lam) (H : ℕ) (hH : 1 ≤ H) (hd : 2 ^ (H + 1) ≤ d)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (Φ : Option (State H) → Option (State H) × Option (State H) → ℝ) (G : (ℕ → Drw d) → ℝ)
    (hG : ∀ g w, G g = Φ (vstate false H (markOf g w) 0)
      (vstate false H (markOf g w) 1, vstate false H (markOf g w) 2)) :
    ∫ g, G g ∂drwLaw d lam r p
      = ∫ ω, Φ (vstate false H ω 0) (vstate false H ω 1, vstate false H ω 2)
          ∂marksLaw d lam r p := by
  classical
  have hd0 : 0 < d := lt_of_lt_of_le (Nat.two_pow_pos _) hd
  set m := 2 ^ (H + 1) - 1 with hm
  set ext : (Fin (2 * m + 1) → Mark d) → Marks d := fun x k =>
    if h : k < 2 * m + 1 then x ⟨k, h⟩ else (0, false, false, false) with hext
  set Ψ : (Fin (2 * m + 1) → Mark d) → ℝ := fun x =>
    Φ (vstate false H (ext x) 0) (vstate false H (ext x) 1, vstate false H (ext x) 2) with hΨ
  have hΨe : ∀ ω : Marks d, Ψ (fun k => ω k.val)
      = Φ (vstate false H ω 0) (vstate false H ω 1, vstate false H ω 2) := by
    intro ω
    have h : ∀ k < 3, vstate false H (ext fun k => ω k.val) k = vstate false H ω k := by
      intro k hk
      refine StateTree.states_agree false hH 2 _ _ (fun i hi => ?_) k (by simpa using hk)
      have hlt : i < 2 * m + 1 := by
        have h1 : 2 ^ (2 + H) = 2 * 2 ^ (H + 1) := by rw [pow_add, pow_add]; ring
        have h2 : 1 ≤ 2 ^ (H + 1) := Nat.one_le_two_pow
        omega
      simp only [hext, hlt, dite_true]
    simp only [hΨ, h 0 (by omega), h 1 (by omega), h 2 (by omega)]
  have hstep : IsProbabilityMeasure (stepLaw d) := by
    constructor
    unfold stepLaw
    rw [ite_eq_left hd0]
    have := (PointBound.unif_prob hd0).measure_univ
    simpa [PointBound.unif] using this
  have hmeasM : Measurable fun (x : (ℕ → Drw d) × Site d × Bool) (k : Fin (2 * m + 1)) =>
      markOf x.1 x.2 k.val := measurable_marks _
  have hΨm : Measurable Ψ := measurable_of_countable _
  have hprob : IsProbabilityMeasure (drwLaw d lam r p) := by
    have := isProb_drwOne (d := d) p hd0 hlam hr
    rw [drwLaw_eq]; infer_instance
  calc ∫ g, G g ∂drwLaw d lam r p
      = ∫ x, G x.1 ∂(drwLaw d lam r p).prod ((stepLaw d).prod (coin01 p)) := by
        rw [integral_fun_fst, probReal_univ, one_smul]
    _ = ∫ x, Ψ (fun k => markOf x.1 x.2 k.val)
          ∂(drwLaw d lam r p).prod ((stepLaw d).prod (coin01 p)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        change G x.1 = Ψ fun k => markOf x.1 x.2 k.val
        rw [hΨe]
        exact hG x.1 x.2
    _ = ∫ y, Ψ y ∂((drwLaw d lam r p).prod ((stepLaw d).prod (coin01 p))).map
          (fun x k => markOf x.1 x.2 k.val) :=
        (integral_map hmeasM.aemeasurable hΨm.aestronglyMeasurable).symm
    _ = ∫ y, Ψ y ∂(marksLaw d lam r p).map (fun ω (k : Fin (2 * m + 1)) => ω k.val) := by
        rw [map_marks hd0 hlam hr m]
    _ = ∫ ω, Ψ (fun k => ω k.val) ∂marksLaw d lam r p :=
        integral_map (Measurable.of_eval fun k => measurable_pi_apply _).aemeasurable
          hΨm.aestronglyMeasurable
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall hΨe)

end Ideal

open _root_.ArwHighDim.Seeded.Lower.LowerCut.Ideal in
theorem IdealStmt_holds : IdealStmt := by
  intro lam hlam H hH
  refine ⟨2 ^ (H + 1), fun d hd => ⟨H, fun n hn => fun r p hr hp V => ?_⟩⟩
  have hd0 : 0 < d := lt_of_lt_of_le (Nat.two_pow_pos _) hd
  have hoff := StateTree.isOff_offAt (d := d) (h := H) hd (lam := lam) (r := r) (p := p)
    hlam hr hp
  set I := initAt lam H false r p (tauOf d) with hI
  set W := (matAt lam H r p (tauOf d)).mulVec V with hW
  constructor
  · rw [transfer hlam H hH hd hr (fun o _ => vo V o) _ fun g w => by
      rw [freeRecs_eq g w H hn]; exact rootSum_eq g w H V hH hd hn]
    rw [integral_states hlam H hH hd hr hp fun o _ => vo V o]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul, hoff.2 t, one_mul]
    rfl
  · rw [transfer hlam H hH hd hr (fun o c => vo V c.1 + vo V c.2 - vo W o) _ fun g w => by
      rw [freeRecs_eq g w H hn, sum_roots g w H]; exact childTerm_eq g w H V W hH hd hn]
    rw [integral_states hlam H hH hd hr hp fun o c => vo V c.1 + vo V c.2 - vo W o]
    refine Finset.sum_eq_zero fun t _ => ?_
    have key : ∑ c, offAt lam H r p (tauOf d) t c * (vo V c.1 + vo V c.2) = W t := by
      have h1 : ∀ o : Option (State H), vo V o = ∑ t', (if o = some t' then 1 else 0) * V t' := by
        intro o
        cases o with
        | none => simp [vo]
        | some s => simp [vo]
      rw [hW]
      simp only [Matrix.mulVec, dotProduct, StateTree.matAt_eq, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [h1 c.1, h1 c.2, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t' _ => ?_
      ring
    have : ∑ c, offAt lam H r p (tauOf d) t c * (vo V c.1 + vo V c.2 - vo W (some t)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hoff.2 t, one_mul, key]
      exact sub_self _
    rw [this, mul_zero]

end ArwHighDim.Seeded.Lower.LowerCut
