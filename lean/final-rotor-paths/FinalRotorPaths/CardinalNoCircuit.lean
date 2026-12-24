/-
Two steps of Proposition `prop:cardinal`: acyclic arrows on a finite lattice convex set extend to the plane, and the
difference `F` of the two currents has no directed circuit in the interior of the aggregate.

* `rowK4a_holds`: outside the set the arrow is a unit step with a positive component on the outward normal at a nearest
  point of the convex hull. Such a step goes strictly farther from the hull, so a path that has left the set never
  returns and never closes.
* `rowK4_of`: the sites where `x` and `i x` have fired form a finite lattice convex set, on which both lists of counts
  have acyclic arrows. Both extend; the planar observation on a rectangle writes both error fields as `±1/2` plus a
  gradient without a positive circuit, and `no_dirCircuit` applies to the difference.
-/
import FinalRotorPaths.RowsCardinal
import FinalRotorPaths.PathsAcyclic
import FinalRotors.PlanarObservation
import FinalRotors.J1Aux
import FinalRotors.J2Walk
import FinalRotors.S5

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit

/-! ### Arrows that lead away from a set -/

private lemma cnc_mono {u : Z2 → ℤ} {S T : Set Z2} (hST : S ⊆ T) (h : AcyclicOn u T) : AcyclicOn u S := fun x hx =>
  h x (Relation.TransGen.mono (fun _ _ h => ⟨hST h.1, hST h.2.1, h.2.2⟩) _ _ hx)

/-- If outside `K` every arrow of `u'` raises `φ` and does not enter `K`, a cycle of `u'` lies in `K`. -/
private lemma cnc_acyclic_of_escape {u u' : Z2 → ℤ} {K : Set Z2} (φ : Z2 → ℝ) (heq : Set.EqOn u' u K)
    (hac : AcyclicOn u K) (hout : ∀ x, x ∉ K → topSite u' x ∉ K ∧ φ x < φ (topSite u' x)) :
    AcyclicOn u' Set.univ := by
  have key : ∀ a b, Relation.TransGen
      (fun a b => a ∈ (Set.univ : Set Z2) ∧ b ∈ (Set.univ : Set Z2) ∧ b = topSite u' a) a b →
      (b ∈ K ∧ Relation.TransGen (fun a b => a ∈ K ∧ b ∈ K ∧ b = topSite u a) a b) ∨
        (b ∉ K ∧ (a ∉ K → φ a < φ b)) := by
    have same : ∀ a ∈ K, topSite u' a = topSite u a := by
      intro a ha
      unfold topSite
      rw [heq ha]
    intro a b hab
    induction hab with
    | @single b h =>
      obtain ⟨-, -, rfl⟩ := h
      by_cases ha : a ∈ K
      · by_cases hb : topSite u' a ∈ K
        · exact Or.inl ⟨hb, .single ⟨ha, hb, same a ha⟩⟩
        · exact Or.inr ⟨hb, fun h => absurd ha h⟩
      · exact Or.inr ⟨(hout a ha).1, fun _ => (hout a ha).2⟩
    | @tail b c _ h ih =>
      obtain ⟨-, -, rfl⟩ := h
      rcases ih with ⟨hb, hab⟩ | ⟨hb, hlt⟩
      · by_cases hc : topSite u' b ∈ K
        · exact Or.inl ⟨hc, hab.tail ⟨hb, hc, same b hb⟩⟩
        · refine Or.inr ⟨hc, fun ha => absurd ?_ ha⟩
          obtain ⟨c, ⟨h, -⟩, -⟩ := Relation.TransGen.head'_iff.1 hab
          exact h
      · exact Or.inr ⟨(hout b hb).1, fun ha => (hlt ha).trans (hout b hb).2⟩
  intro x hx
  rcases key x x hx with ⟨-, h⟩ | ⟨h, h'⟩
  · exact hac x h
  · exact lt_irrefl _ (h' h)

/-- A count whose top arrow is `d`. -/
private lemma cnc_topDir (d : Fin 4) : topDir ((![1, 0, 3, 2] : Fin 4 → ℤ) d) = d := by
  revert d
  decide

/-- A nonzero vector has a positive product with one of the four steps. -/
private lemma cnc_exists_step {n : ℂ} (hn : n ≠ 0) : ∃ d : Fin 4, 0 < inner ℝ (toC (step d)) n := by
  have e : ∀ d : Fin 4, inner ℝ (toC (step d)) n = n.re * (step d 0 : ℝ) + n.im * (step d 1 : ℝ) := by
    intro d
    rw [Complex.inner]
    simp [toC]
  rcases lt_trichotomy n.re 0 with h | h | h
  · exact ⟨2, by rw [e]; simpa [step] using h⟩
  · rcases lt_trichotomy n.im 0 with h' | h' | h'
    · exact ⟨3, by rw [e]; simpa [step] using h'⟩
    · exact absurd (Complex.ext h h') hn
    · exact ⟨1, by rw [e]; simpa [step] using h'⟩
  · exact ⟨0, by rw [e]; simpa [step] using h⟩

/-- From a point outside a compact convex set some unit step goes strictly farther from the set. -/
private lemma cnc_farther {H : Set ℂ} (hc : IsCompact H) (hconv : Convex ℝ H) (hne : H.Nonempty) {x : Z2}
    (hx : toC x ∉ H) : ∃ d : Fin 4, Metric.infDist (toC x) H < Metric.infDist (toC (x + step d)) H := by
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hconv (toC x)
  have hle := (norm_eq_iInf_iff_real_inner_le_zero hconv hv).1 hmin
  have hn : toC x - v ≠ 0 := fun h => hx (by rwa [sub_eq_zero.1 h])
  obtain ⟨d, hd⟩ := cnc_exists_step hn
  refine ⟨d, ?_⟩
  obtain ⟨w, hw, hdist⟩ := hc.exists_infDist_eq_dist hne (toC (x + step d))
  rw [hdist, dist_eq_norm]
  refine lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hv) ?_
  rw [dist_eq_norm]
  by_contra! hcon
  have h1 := real_inner_le_norm (toC (x + step d) - w) (toC x - v)
  have h2 : ‖toC (x + step d) - w‖ * ‖toC x - v‖ ≤ inner ℝ (toC x - v) (toC x - v) := by
    rw [real_inner_self_eq_norm_mul_norm]
    exact mul_le_mul_of_nonneg_right hcon (norm_nonneg _)
  have h3 : inner ℝ (toC (x + step d) - w) (toC x - v)
      = inner ℝ (toC x - v) (toC x - v) + inner ℝ (toC (step d)) (toC x - v)
        - inner ℝ (toC x - v) (w - v) := by
    rw [real_inner_comm (w - v) (toC x - v), ← inner_add_left, ← inner_sub_left, toC_add']
    congr 1
    ring
  have h4 := hle w hw
  linarith

/-- **K4a.** Acyclic arrows on a finite lattice convex set extend to acyclic arrows on the plane. -/
theorem rowK4a_holds : rowK4a := by
  classical
  intro u K hfin hconv hac
  rcases K.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => 0, fun x hx => absurd hx (Set.notMem_empty x),
      cnc_acyclic_of_escape (fun x => (x 1 : ℝ)) (fun x hx => absurd hx (Set.notMem_empty x)) hac
        fun x _ => ⟨Set.notMem_empty _, ?_⟩⟩
    have h : topSite (fun _ => 0) x 1 = x 1 + 1 := by
      have : topDir 0 = 1 := by decide
      simp [topSite, this, step]
    rw [h]
    push_cast
    linarith
  · set H : Set ℂ := convexHull ℝ (toC '' K)
    have hcomp : IsCompact H := (hfin.image toC).isCompact_convexHull ℝ
    have hHne : H.Nonempty := (hne.image toC).convexHull
    have hstep : ∀ x, ∃ d : Fin 4, x ∉ K →
        Metric.infDist (toC x) H < Metric.infDist (toC (x + step d)) H := by
      intro x
      by_cases hx : x ∈ K
      · exact ⟨0, fun h => absurd hx h⟩
      · obtain ⟨d, hd⟩ := cnc_farther hcomp (convex_convexHull ℝ _) hHne fun h => hx (hconv x h)
        exact ⟨d, fun _ => hd⟩
    choose d hd using hstep
    have heq : Set.EqOn (fun x => if x ∈ K then u x else (![1, 0, 3, 2] : Fin 4 → ℤ) (d x)) u K :=
      fun x hx => if_pos hx
    refine ⟨_, heq, cnc_acyclic_of_escape (fun x => Metric.infDist (toC x) H) heq hac fun x hx => ?_⟩
    have htop : topSite (fun x => if x ∈ K then u x else (![1, 0, 3, 2] : Fin 4 → ℤ) (d x)) x
        = x + step (d x) := by
      unfold topSite
      beta_reduce
      rw [if_neg hx, cnc_topDir]
    rw [htop]
    refine ⟨fun h => ?_, hd x hx⟩
    have h0 : Metric.infDist (toC (x + step (d x))) H = 0 :=
      Metric.infDist_zero_of_mem (subset_convexHull ℝ _ (Set.mem_image_of_mem toC h))
    have h1 := hd x hx
    rw [h0] at h1
    exact absurd Metric.infDist_nonneg (not_le.2 h1)

/-! ### The sites where both counts have acyclic arrows -/

private lemma cnc_convex_inter {S T : Set Z2} (hS : LatticeConvex S) (hT : LatticeConvex T) :
    LatticeConvex (S ∩ T) := fun z hz =>
  ⟨hS z (convexHull_mono (Set.image_mono Set.inter_subset_left) hz),
    hT z (convexHull_mono (Set.image_mono Set.inter_subset_right) hz)⟩

private lemma cnc_toC_mulI (x : Z2) : toC (mulI x) = Complex.I * toC x := by
  apply Complex.ext <;> simp [toC, mulI]

private lemma cnc_convex_mulI {S : Set Z2} (hS : LatticeConvex S) : LatticeConvex {x | mulI x ∈ S} := by
  intro z hz
  refine hS (mulI z) ?_
  have h := Set.mem_image_of_mem (LinearMap.mulLeft ℝ Complex.I) hz
  rw [LinearMap.image_convexHull] at h
  rw [cnc_toC_mulI]
  refine convexHull_mono ?_ h
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨mulI x, hx, cnc_toC_mulI x⟩

private lemma cnc_fired_finite {n : ℕ} {A : Set Z2} {u : Z2 → ℕ}
    (h : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u) : {x | 0 < u x}.Finite := by
  classical
  obtain ⟨l, -, -, -, rfl⟩ := h
  exact l.toFinset.finite_toSet.subset fun x hx => by
    simpa using List.count_pos_iff.1 hx

/-- The counts on two neighbours give the current between them. -/
private lemma cnc_field {u u' : Z2 → ℤ} {S B : Set Z2} (heq : Set.EqOn u' u S) (hSB : S ⊆ B)
    {η : Fin 2 → Z2 → ℝ} {g : Z2 → ℝ}
    (hg : ∀ i x, x ∈ B → x + unitStep i ∈ B → errField u' i x = η i x + (g (x + unitStep i) - g x))
    (i : Fin 2) {x : Z2} (hx : x ∈ S) (hy : x + unitStep i ∈ S) :
    (cur u i x : ℝ) = η i x + (g (x + unitStep i) - g x)
      - ((u (x + unitStep i) : ℝ) / 4 - (u x : ℝ) / 4) + (![1 / 2, -1 / 2] : Fin 2 → ℝ) i := by
  have h := hg i x (hSB hx) (hSB hy)
  unfold errField cur at h
  rw [heq hx, heq hy] at h
  unfold cur
  linarith

/-- **K4.** `F` has no directed circuit in the interior of the aggregate. -/
theorem rowK4_of (hF4 : rowF4) (hL1 : rowL1) (hK3 : rowK3) (hK4a : rowK4a) : rowK4 := by
  intro n A u hagg x₀ hcyc
  obtain ⟨hfired, hrot, hexc⟩ := hK3 n A u hagg
  obtain ⟨hanti, hflow, -⟩ := hL1 A u
  -- a simple closed path of positive steps
  obtain ⟨m, hm, x, inj, hr⟩ := SecondFlow.exists_simple_closed hcyc
  choose hxA _ d next hpos using hr
  -- the set where `x` and `i x` have fired
  set S : Set Z2 := {y | 0 < u y} ∩ {y | mulI y ∈ {z | 0 < u z}} with hS
  have hSconv : LatticeConvex S := cnc_convex_inter (hF4 n A u hagg) (cnc_convex_mulI (hF4 n A u hagg))
  have hSfin : S.Finite := (cnc_fired_finite hagg).subset Set.inter_subset_left
  have hxS : ∀ k, x k ∈ S := fun k =>
    ⟨(hfired _ (hxA k)).1, hrot _ (hxA k) (hexc _ (hxA k).1 (d k) (hpos k).ne')⟩
  -- both lists of counts extend with acyclic arrows
  obtain ⟨w, hwS, hw⟩ := hK4a (fun y => (u y : ℤ)) S hSfin hSconv
    (cnc_mono Set.inter_subset_left (AggregateAcyclic_holds n A u hagg))
  obtain ⟨w', hwS', hw'⟩ := hK4a (fun y => (rotCount A u y : ℤ)) S hSfin hSconv
    (cnc_mono Set.inter_subset_right (acyclicOn_rotCount_holds n A u hagg))
  -- a rectangle
  obtain ⟨p, hp⟩ := hSfin.bddBelow
  obtain ⟨q, hq⟩ := hSfin.bddAbove
  have hSB : S ⊆ Set.Icc p q := fun y hy => ⟨hp hy, hq hy⟩
  have hpq : p ≤ q := (hp (hxS 0)).trans (hq (hxS 0))
  obtain ⟨C, hC⟩ := planarObservation_holds
  obtain ⟨η, -, ⟨hη, ⟨g, hg⟩, hno, -⟩, -⟩ := hC p q w hpq (cnc_mono (Set.subset_univ _) hw)
  obtain ⟨η', -, ⟨hη', ⟨g', hg'⟩, hno', -⟩, -⟩ := hC p q w' hpq (cnc_mono (Set.subset_univ _) hw')
  have hnone := no_dirCircuit (S := S) (η := η') (η' := η)
    (F := fun i y => cur (fun z => (rotCount A u z : ℤ)) i y - cur (fun z => (u z : ℤ)) i y)
    (G := fun y => ((rotCount A u y : ℤ) : ℝ) / 4 - ((u y : ℤ) : ℝ) / 4 - g' y + g y)
    (by
      intro i y hy hy'
      have h1 := cnc_field hwS hSB hg i hy hy'
      have h2 := cnc_field hwS' hSB hg' i hy hy'
      beta_reduce at h1 h2 ⊢
      rw [Int.cast_sub, h1, h2]
      ring)
    (fun i y hy hy' => hη' i y (hSB hy) (hSB hy')) (fun i y hy hy' => hη i y (hSB hy) (hSB hy'))
    (fun ⟨k, l, hl, h⟩ => hno' ⟨k, l, fun i => hSB (hl i), h⟩)
    (fun ⟨k, l, hl, h⟩ => hno ⟨k, l, fun i => hSB (hl i), h⟩)
  -- a step back has the negative flow
  have hback : ∀ k, diffF A u (x (k + 1)) (d k + 2) = -diffF A u (x k) (d k) := by
    intro k
    rw [hanti, next k, add_assoc, step_add_two, add_neg_cancel, add_zero]
  -- the path has at least three steps
  have h3 : 3 ≤ m := by
    by_contra! hlt
    have hm0 := hm.out
    have two : (1 : ZMod m) + 1 = 0 := by
      have : m = 1 ∨ m = 2 := by omega
      rcases this with rfl | rfl <;> decide
    have hret : x (0 + 1 + 1) = x 0 := by rw [zero_add, two]
    have hd : d (0 + 1) = d 0 + 2 := by
      have h := next (0 + 1)
      rw [hret, next 0, add_assoc] at h
      have h' : step (d 0) + step (d (0 + 1)) = 0 := by
        have := h.symm
        rwa [add_eq_left] at this
      revert h'
      generalize d (0 + 1) = b
      generalize d 0 = a
      revert a b
      decide
    have h1 := hpos (0 + 1)
    rw [hd, hback] at h1
    have h2 := hpos 0
    omega
  obtain ⟨k0, ⟨l, lx, ld⟩ | ⟨l, lx, ld⟩⟩ := J2W.loop_of_closed h3 x d inj next
  · refine hnone ⟨m, l, fun k => lx k ▸ hxS _, Or.inl fun k => ?_⟩
    rw [hflow, lx, ld]
    exact hpos _
  · refine hnone ⟨m, l, fun k => lx k ▸ hxS _, Or.inr fun k => ?_⟩
    rw [hflow, lx, ld]
    have h := hback (k0 - k - 1)
    rw [sub_add_cancel] at h
    rw [h]
    have := hpos (k0 - k - 1)
    omega

end FinalRotors

#print axioms FinalRotors.rowK4a_holds
#print axioms FinalRotors.rowK4_of
