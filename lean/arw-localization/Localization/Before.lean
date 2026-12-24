/-
`e:before` (`localization.tex` l.550 and l.556): before the addition, the number of sleepers in
a cube of side `r` exceeds `(p + δ) r^d` with probability at most `C exp(-c √r)`.
The law `muP` of the final state is read on the instructions through `StackLaw`.
-/
import Localization.Pieces
import Localization.StackLaw
import Spread.P3
import Spread.P4
import ArwPoint.PoissonPot
import ArwPoint.Toppling

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal Classical Nat

namespace ArwLocalization

variable {d : ℕ}

/-! ### The cube and the sites next to it -/

/-- The sites outside the cube of side `r` next to one of its faces. -/
private def bd (z : Site d) (r : ℕ) : Finset (Site d) :=
  Finset.univ.biUnion fun i : Fin d => Fintype.piFinset fun j =>
    if j = i then {z i - 1, z i + r} else Finset.Ico (z j) (z j + r)

private lemma mem_cubeAt (z : Site d) (r : ℕ) (x : Site d) :
    x ∈ cubeAt d z r ↔ ∀ j, z j ≤ x j ∧ x j < z j + r := by
  simp only [cubeAt, ArwDensity.shift, ArwDensity.cube, Finset.mem_map_equiv,
    Fintype.mem_piFinset, Finset.mem_Ico]
  refine forall_congr' fun j => ?_
  have e : (Equiv.addRight z).symm x j = x j - z j := by
    simp [sub_eq_add_neg]
  rw [e]
  omega

private lemma card_cubeAt (z : Site d) (r : ℕ) : (cubeAt d z r).card = r ^ d := by
  simp [cubeAt, ArwDensity.shift, ArwDensity.cube, Fintype.card_piFinset]

private lemma card_bd (z : Site d) (r : ℕ) : (bd z r).card ≤ d * (2 * r ^ (d - 1)) := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ (2 * r ^ (d - 1))
    fun i _ => ?_).trans (by simp))
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
  refine Nat.mul_le_mul Finset.card_le_two (le_of_eq ?_)
  rw [Finset.prod_congr rfl (g := fun _ => r) fun j hj => ?_]
  · simp
  · rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
    simp

private lemma disjoint_bd (z : Site d) (r : ℕ) : Disjoint (cubeAt d z r) (bd z r) := by
  refine Finset.disjoint_left.2 fun x hx hb => ?_
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hb
  have h := Fintype.mem_piFinset.1 hi i
  rw [ite_eq_left rfl, Finset.mem_insert, Finset.mem_singleton] at h
  have := (mem_cubeAt z r x).1 hx i
  omega

private lemma nbr_mem (z : Site d) (r : ℕ) (x : Site d) (hx : x ∈ cubeAt d z r)
    (p : Fin d × Bool) : nbr x p ∈ cubeAt d z r ∨ nbr x p ∈ bd z r := by
  rw [mem_cubeAt] at hx
  have hne : ∀ j, j ≠ p.1 → nbr x p j = x j := fun j hj => by
    simp [ArwMonotonicity.nbr, Function.update_of_ne hj]
  have hi : nbr x p p.1 = x p.1 + if p.2 then 1 else -1 := by
    simp [ArwMonotonicity.nbr]
  by_cases h : z p.1 ≤ nbr x p p.1 ∧ nbr x p p.1 < z p.1 + r
  · refine .inl ((mem_cubeAt z r _).2 fun j => ?_)
    by_cases hj : j = p.1
    · rw [hj]; exact h
    · rw [hne j hj]; exact hx j
  · refine .inr (Finset.mem_biUnion.2 ⟨p.1, Finset.mem_univ _,
      Fintype.mem_piFinset.2 fun j => ?_⟩)
    by_cases hj : j = p.1
    · rw [hj, ite_eq_left rfl, Finset.mem_insert, Finset.mem_singleton]
      have := hx p.1
      split_ifs at hi <;> omega
    · rw [ite_eq_right hj, hne j hj, Finset.mem_Ico]
      exact hx j

/-! ### Conservation on a set of sites -/

/-- The particles left in `D` are at most those which started there plus the jumps of the sites
next to `D`. -/
private lemma conservation (V D B : Finset (Site d)) (ω : Stacks d) (l : List (Site d))
    (hl : Legal d V ω l) (hB : ∀ x ∈ D, ∀ p, nbr x p ∈ D ∨ nbr x p ∈ B) (hDB : Disjoint D B) :
    ∑ x ∈ D, count ((runList d ω l).1 x)
      ≤ ∑ x ∈ D, ω.1 x + ∑ y ∈ B, jumpsOut d ω y (l.count y) := by
  have h1 : ∀ x ∈ D, count ((runList d ω l).1 x) + jumpsOut d ω x (l.count x)
      ≤ ω.1 x + ∑ y ∈ D ∪ B, jumpsTo d ω y x (l.count y) := by
    intro x hx
    rw [count_add_jumpsOut V ω l hl x]
    refine Nat.add_le_add_left (Finset.sum_le_sum_of_subset fun y hy => ?_) _
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_union.2 (hB x hx p)
  have h2 : ∀ y, ∑ x ∈ D, jumpsTo d ω y x (l.count y) ≤ jumpsOut d ω y (l.count y) := by
    intro y
    unfold jumpsTo jumpsOut
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun j hj => ?_
      obtain ⟨x, -, hj⟩ := Finset.mem_biUnion.1 hj
      obtain ⟨hj, p, hp, -⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_filter.2 ⟨hj, by simp [hp]⟩
    · intro x _ x' _ hne
      refine Finset.disjoint_left.2 fun j hj hj' => hne ?_
      obtain ⟨-, p, hp, hx⟩ := Finset.mem_filter.1 hj
      obtain ⟨-, p', hp', hx'⟩ := Finset.mem_filter.1 hj'
      rw [← hx, ← hx', Option.some.inj (hp.symm.trans hp')]
  have h3 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm] at h3
  have h4 := Finset.sum_le_sum fun y (_ : y ∈ D ∪ B) => h2 y
  rw [Finset.sum_union hDB (f := fun y => jumpsOut d ω y (l.count y))] at h4
  omega

/-! ### Jumps: the finite set against `ℤ^d`, the input, and translations -/

private lemma cap_mono (ω : Stacks d) (x : Site d) {u v : ℕ∞} (h : u ≤ v) :
    (if u = ⊤ then ⊤ else (jumpsOut d ω x u.toNat : ℕ∞))
      ≤ if v = ⊤ then ⊤ else (jumpsOut d ω x v.toNat : ℕ∞) := by
  by_cases hv : v = ⊤
  · simp [hv]
  rw [ite_eq_right hv, ite_eq_right (ne_top_of_le_ne_top hv h)]
  exact_mod_cast Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.range_subset_range.2 (ENat.toNat_le_toNat h hv)))

private lemma jumpsV_le_jumpsInf (V : Finset (Site d)) (ω : Stacks d) (x : Site d) :
    ArwSpread.jumpsV d V ω x ≤ ArwSpread.jumpsInf d ω x :=
  cap_mono ω x (le_iSup (fun W => odoV d W ω x) V)

private lemma jumpsInf_mono (h h' : Site d → ℕ) (ins : Site d → ℕ → Instr d) (hh : h ≤ h')
    (x : Site d) : ArwSpread.jumpsInf d (h, ins) x ≤ ArwSpread.jumpsInf d (h', ins) x :=
  cap_mono (h, ins) x (iSup_mono fun V =>
    (ArwSpread.JumpsMono_holds d V V h h' ins subset_rfl (fun y _ => hh y) x).1)

private lemma jumpsInf_shift (z : Site d) (ω : Stacks d) (x : Site d) :
    ArwSpread.jumpsInf d (shiftStacks z ω) x = ArwSpread.jumpsInf d ω (x + z) := by
  have e : odometer d (shiftStacks z ω) x = odometer d ω (x + z) := by
    unfold odometer
    simp only [odoV_translate]
    exact Equiv.iSup_comp (g := fun W => odoV d W ω (x + z))
      (Equiv.finsetCongr (Equiv.addRight z))
  unfold ArwSpread.jumpsInf
  rw [e]
  rfl

/-! ### Raising the means of the input -/

/-- The sum of independent Poisson counts of means `q` and `q' - q` at every site has means
`q'`. -/
private lemma add_preserving (q q' : Site d → ℝ≥0) (h : ∀ x, q x ≤ q' x) :
    MeasurePreserving (fun ab : (Site d → ℕ) × (Site d → ℕ) => fun x => ab.1 x + ab.2 x)
      ((Measure.infinitePi fun x => poissonMeasure (q x)).prod
        (Measure.infinitePi fun x => poissonMeasure (q' x - q x)))
      (Measure.infinitePi fun x => poissonMeasure (q' x)) := by
  have hm : Measurable fun ab : (Site d → ℕ) × (Site d → ℕ) => fun x => ab.1 x + ab.2 x :=
    Measurable.of_eval fun x => by fun_prop
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have h0 : ∀ x, MeasurePreserving (fun n : ℕ × ℕ => n.1 + n.2)
      ((poissonMeasure (q x)).prod (poissonMeasure (q' x - q x))) (poissonMeasure (q' x)) := by
    intro x
    refine ⟨measurable_of_countable _, ?_⟩
    have hc := poissonMeasure_conv_poissonMeasure (q x) (q' x - q x)
    rw [add_tsub_cancel_of_le (h x)] at hc
    exact hc
  have hfin : MeasurePreserving (fun ab : (s → ℕ) × (s → ℕ) => fun x => ab.1 x + ab.2 x)
      ((Measure.pi fun x : s => poissonMeasure (q x)).prod
        (Measure.pi fun x : s => poissonMeasure (q' x - q x)))
      (Measure.pi fun x : s => poissonMeasure (q' x)) := by
    have h1 := measurePreserving_arrowProdEquivProdArrow ℕ ℕ s
      (fun x => poissonMeasure (q x)) (fun x => poissonMeasure (q' x - q x))
    have h2 := measurePreserving_pi
      (fun x : s => (poissonMeasure (q x)).prod (poissonMeasure (q' x - q x)))
      (fun x : s => poissonMeasure (q' x)) (fun x => h0 x)
    exact h2.comp (h1.symm _)
  have hS : MeasurableSet (Set.univ.pi fun x : s => t x) := .univ_pi fun x => ht x
  have eset : (fun ab : (Site d → ℕ) × (Site d → ℕ) => fun x => ab.1 x + ab.2 x) ⁻¹'
        ((s : Set (Site d)).pi t)
      = Prod.map s.restrict s.restrict ⁻¹'
        ((fun ab : (s → ℕ) × (s → ℕ) => fun x => ab.1 x + ab.2 x) ⁻¹'
          (Set.univ.pi fun x : s => t x)) := by
    ext ab
    simp [Set.mem_pi, Finset.restrict]
  have hr : Measurable (s.restrict (π := fun _ : Site d => ℕ)) := Finset.measurable_restrict _
  rw [Measure.map_apply hm (.pi s.countable_toSet fun x _ => ht x), eset,
    ← Measure.map_apply (hr.prodMap hr) (hfin.measurable hS),
    ← Measure.map_prod_map _ _ hr hr, Measure.infinitePi_map_restrict,
    Measure.infinitePi_map_restrict, hfin.measure_preimage hS.nullMeasurableSet, Measure.pi_pi]
  exact Finset.prod_coe_sort s fun x => poissonMeasure (q' x) (t x)

/-- An event which grows with the input is more likely when the means are larger. -/
private lemma stackP_mono (lam : ℝ) [IsProbabilityMeasure (instrLaw d lam)]
    (q q' : Site d → ℝ≥0) (h : ∀ x, q x ≤ q' x) (E : Set (Stacks d))
    (hE : ∀ (a b : Site d → ℕ) (ins), a ≤ b → (a, ins) ∈ E → (b, ins) ∈ E) :
    stackP d lam q E ≤ stackP d lam q' E := by
  set A := Measure.infinitePi fun x => poissonMeasure (q x) with hA
  set B := Measure.infinitePi fun x => poissonMeasure (q' x - q x) with hB
  set I := Measure.infinitePi fun _ : Site d =>
    Measure.infinitePi fun _ : ℕ => instrLaw d lam with hI
  have h1 := measurePreserving_prodAssoc A I B
  have h2 := (MeasurePreserving.id A).prod (Measure.measurePreserving_swap (μ := I) (ν := B))
  have h3 := (measurePreserving_prodAssoc A B I).symm _
  have h4 := (add_preserving q q' h).prod (MeasurePreserving.id I)
  have hf := h4.comp (h3.comp (h2.comp h1))
  set F := toMeasurable (stackP d lam q') E with hF
  calc stackP d lam q E = ((A.prod I).prod B) (E ×ˢ Set.univ) := by
        rw [Measure.prod_prod, measure_univ, mul_one]
        rfl
    _ ≤ ((A.prod I).prod B) (_ ⁻¹' F) := by
        refine measure_mono fun w hw => subset_toMeasurable _ E ?_
        exact hE w.1.1 (fun x => w.1.1 x + w.2 x) w.1.2 (fun x => Nat.le_add_right _ _) hw.1
    _ = stackP d lam q' F :=
        hf.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet
    _ = stackP d lam q' E := measure_toMeasurable _

/-! ### The two tails -/

/-- The counts in a finite set exceed their mean by `δ / 2` per site with exponentially small
probability. -/
private lemma input_tail (lam : ℝ) [IsProbabilityMeasure (instrLaw d lam)] (p : ℝ≥0) (δ θ : ℝ)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθp : p * θ ≤ δ / 4) (D : Finset (Site d)) :
    stackMeasure d lam p {ω | (p + δ / 2) * D.card < ∑ x ∈ D, (ω.1 x : ℝ)}
      ≤ ENNReal.ofReal (Real.exp (-(θ * δ / 4) * D.card)) := by
  have e : {ω : Stacks d | (p + δ / 2) * D.card < ∑ x ∈ D, (ω.1 x : ℝ)}
      = {ν : Site d → ℕ | (p + δ / 2) * D.card < ∑ x ∈ D, (ν x : ℝ)} ×ˢ Set.univ := by
    ext ω
    simp
  rw [e, stackMeasure, Measure.prod_prod, measure_univ, mul_one]
  have h := poisson_field_tail (ι := Site d) p D (fun _ => 1) θ (δ / 2 * D.card) D.card hθ
    (fun _ _ => by rwa [mul_one, abs_of_nonneg hθ]) (by simp)
  refine (measure_mono fun ν hν => ?_).trans (h.trans (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.2 ?_)))
  · have hs : ∑ x ∈ D, (1 : ℝ) * ((ν x : ℝ) - p) = ∑ x ∈ D, (ν x : ℝ) - p * D.card := by
      simp only [one_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (p : ℝ)]
    change δ / 2 * D.card ≤ _
    rw [hs]
    change (p + δ / 2) * D.card < ∑ x ∈ D, (ν x : ℝ) at hν
    nlinarith
  · have h0 : (0 : ℝ) ≤ D.card := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hθp hθ) h0]

private lemma pow_exp (c : ℝ) (hc : 0 < c) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, (r : ℝ) ^ n * Real.exp (-c * Real.sqrt r)
      ≤ C * Real.exp (-(c / 2) * Real.sqrt r) := by
  refine ⟨(2 * n)! * (2 / c) ^ (2 * n), by positivity, fun r => ?_⟩
  have hs := Real.sqrt_nonneg (r : ℝ)
  have h := Real.pow_div_factorial_le_exp (c / 2 * Real.sqrt r) (by positivity) (2 * n)
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  have e : (r : ℝ) ^ n = (2 / c) ^ (2 * n) * ((c / 2) ^ (2 * n) * Real.sqrt r ^ (2 * n)) := by
    rw [← mul_assoc, ← mul_pow, show 2 / c * (c / 2) = 1 by field_simp, one_pow, one_mul,
      pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  have e2 : Real.exp (-(c / 2) * Real.sqrt r)
      = Real.exp (c / 2 * Real.sqrt r) * Real.exp (-c * Real.sqrt r) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e, e2]
  have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (2 / c) ^ (2 * n))
  refine (mul_le_mul_of_nonneg_right this (Real.exp_nonneg _)).trans_eq (by ring)

/-! ### The theorem -/

theorem Before_holds (hS : StackLaw) : Before := by
  intro hsp d lam hd hlam p hp δ hδ
  obtain ⟨-, -, -, htail, -, -⟩ := hsp d lam hd hlam
  obtain ⟨C1, c1, hc1, htail⟩ := htail p hp
  have := isProbabilityMeasure_instrLaw d lam (by omega) hlam
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set a : ℝ := δ / (4 * d) with ha
  have ha0 : 0 < a := by positivity
  set c2 : ℝ := c1 * Real.sqrt a with hc2
  have hc20 : 0 < c2 := mul_pos hc1 (Real.sqrt_pos.2 ha0)
  obtain ⟨C2, hC20, hC2⟩ := pow_exp c2 hc20 (d - 1)
  set θ : ℝ := min 1 (δ / (4 * p + 4)) with hθ
  have hp0 : (0 : ℝ) ≤ p := p.coe_nonneg
  have hθ0 : 0 < θ := lt_min one_pos (by positivity)
  have hθp : p * θ ≤ δ / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hp0).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨1 + 2 * d * max C1 0 * C2, min (θ * δ / 4) (c2 / 2),
    lt_min (by positivity) (by positivity), fun V q hq z r hr hD => ?_⟩
  set Q : Site d → ℝ≥0 := fun x => if h : x ∈ V then q ⟨x, h⟩ else 0 with hQ
  have eq : (fun v : V => Q v) = q := by
    funext v
    simp [hQ]
  have hQp : ∀ x, Q x ≤ p := fun x => by
    simp only [hQ]
    split_ifs
    exacts [hq _, zero_le]
  obtain ⟨hae, hlaw⟩ := hS d lam (by omega) hlam V Q
  set g : Conf V → ℝ := fun η =>
    if (p + δ) * (r : ℝ) ^ d < occIn d V (cubeAt d z r) η then 1 else 0 with hg
  rw [← eq, (hlaw g).2]
  set P := stackP d lam Q with hP
  have : IsProbabilityMeasure P := by rw [hP]; unfold stackP; infer_instance
  set D := cubeAt d z r with hDdef
  have hcard : (D.card : ℝ) = (r : ℝ) ^ d := by rw [hDdef, card_cubeAt]; push_cast; rfl
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set k : ℕ := ⌈a * r⌉₊ with hk
  have hk1 : 1 ≤ k := Nat.ceil_pos.2 (by positivity)
  set A : Set (Stacks d) := {ω | (p + δ / 2) * D.card < ∑ x ∈ D, (ω.1 x : ℝ)} with hA
  set E : Site d → Set (Stacks d) := fun y => {ω | (k : ℕ∞) ≤ ArwSpread.jumpsInf d ω y} with hE
  set Bad := A ∪ ⋃ y ∈ bd z r, E y with hBad
  -- the event is contained in the two bad events
  have hsub : ∀ᵐ ω ∂P, g (finalConf d V ω) ≤ (toMeasurable P Bad).indicator 1 ω := by
    filter_upwards [hae] with ω ⟨l, hl, hs⟩
    by_cases hocc : (p + δ) * (r : ℝ) ^ d < occIn d V D (finalConf d V ω)
    swap
    · rw [hg]
      simp only [ite_eq_right hocc]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hmem : ω ∈ Bad := by
      have hcnt : ∀ x, finalOcc d V ω x = true → count ((runList d ω l).1 x) = 1 := by
        intro x hx
        unfold finalOcc at hx
        have h1 := (of_decide_eq_true hx).2
        unfold partCount at h1
        simp only [odoV_eq_count V ω l hl hs, ENat.toNat_natCast] at h1
        have h2 := count_add_jumpsOut V ω l hl x
        omega
      have hocc2 : occIn d V D (finalConf d V ω)
          ≤ ((∑ x ∈ D, count ((runList d ω l).1 x) : ℕ) : ℝ) := by
        unfold occIn
        rw [Nat.cast_le, Finset.card_eq_sum_ones]
        refine (Finset.sum_le_sum (g := fun x : V => count ((runList d ω l).1 (x : Site d)))
          fun x hx => ?_).trans ?_
        · have h1 := (Finset.mem_filter.1 hx).2.2
          have h2 : finalOcc d V ω x = true := by
            by_contra h3
            simp [finalConf, h3] at h1
          exact (hcnt x h2).ge
        · rw [← Finset.sum_image (s := Finset.univ.filter fun x : V =>
              (x : Site d) ∈ D ∧ finalConf d V ω x = none) (g := fun x : V => (x : Site d))
            (f := fun x => count ((runList d ω l).1 x))
            fun _ _ _ _ h => Subtype.ext h]
          refine Finset.sum_le_sum_of_subset fun x hx => ?_
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
          exact (Finset.mem_filter.1 hv).2.1
      have hcons := conservation V D (bd z r) ω l hl (fun x hx p => nbr_mem z r x hx p)
        (disjoint_bd z r)
      by_contra hbad
      rw [hBad, Set.mem_union, not_or] at hbad
      obtain ⟨hA', hE'⟩ := hbad
      have h1 : ∑ x ∈ D, (ω.1 x : ℝ) ≤ (p + δ / 2) * D.card := not_lt.1 hA'
      have h2 : ∀ y ∈ bd z r, (jumpsOut d ω y (l.count y) : ℝ) ≤ a * r := by
        intro y hy
        by_contra h3
        refine hE' (Set.mem_iUnion₂.2 ⟨y, hy, ?_⟩)
        have h4 : k ≤ jumpsOut d ω y (l.count y) := Nat.ceil_le.2 (not_le.1 h3).le
        have h5 : ArwSpread.jumpsV d V ω y = (jumpsOut d ω y (l.count y) : ℕ∞) := by
          unfold ArwSpread.jumpsV
          rw [odoV_eq_count V ω l hl hs, ite_eq_right (ENat.natCast_ne_top _), ENat.toNat_natCast]
        exact (Nat.cast_le.2 h4).trans (h5 ▸ jumpsV_le_jumpsInf V ω y)
      have h3 : ∑ y ∈ bd z r, (jumpsOut d ω y (l.count y) : ℝ) ≤ δ / 2 * D.card := by
        refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
        rw [nsmul_eq_mul, hcard]
        have h4 : ((bd z r).card : ℝ) ≤ d * (2 * (r : ℝ) ^ (d - 1)) := by
          exact_mod_cast card_bd z r
        refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq ?_
        have e : (r : ℝ) ^ d = (r : ℝ) ^ (d - 1) * r := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
        rw [e, ha]
        field_simp
        ring
      have h5 := hocc.trans_le (hocc2.trans (Nat.cast_le.2 hcons))
      push_cast at h5
      rw [← hcard] at h5
      linarith
    have h1 : g (finalConf d V ω) = 1 := by rw [hg]; exact ite_eq_left hocc
    rw [h1, Set.indicator_of_mem (subset_toMeasurable P Bad hmem)]
    rfl
  have hint : Integrable ((toMeasurable P Bad).indicator (1 : Stacks d → ℝ)) P :=
    (integrable_const 1).indicator (measurableSet_toMeasurable _ _)
  refine (integral_mono_ae (hlaw g).1 hint hsub).trans ?_
  rw [integral_indicator_one (measurableSet_toMeasurable _ _), measureReal_def,
    measure_toMeasurable]
  -- the two tails
  have hsq : Real.sqrt r ≤ (r : ℝ) ^ d := by
    refine le_trans ?_ (le_self_pow₀ hr1 (by omega : d ≠ 0))
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hAm : P A ≤ ENNReal.ofReal (Real.exp (-(θ * δ / 4) * Real.sqrt r)) := by
    refine (stackP_mono lam Q (fun _ => p) hQp A fun b b' ins hbb h => ?_).trans
      ((input_tail lam p δ θ hθ0.le (min_le_left _ _) hθp D).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
    · change (p + δ / 2) * D.card < ∑ x ∈ D, (b x : ℝ) at h
      change (p + δ / 2) * D.card < ∑ x ∈ D, (b' x : ℝ)
      exact h.trans_le (Finset.sum_le_sum fun x _ => Nat.cast_le.2 (hbb x))
    · rw [hcard]
      exact mul_le_mul_of_nonpos_left hsq (neg_nonpos.2 (by positivity))
  have hEm : ∀ y, P (E y) ≤ ENNReal.ofReal (max C1 0 * Real.exp (-c2 * Real.sqrt r)) := by
    intro y
    refine (stackP_mono lam Q (fun _ => p) hQp (E y) fun b b' ins hbb h =>
      h.trans (jumpsInf_mono b b' ins hbb y)).trans ?_
    have hsh := (ArwSpread.ShiftCov_holds.2 d lam p y (by omega) hlam)
    change stackMeasure d lam p (E y) ≤ _
    have h0 : stackMeasure d lam p (E y) ≤ stackMeasure d lam p (E 0) := by
      refine (measure_mono (t := shiftStacks y ⁻¹' toMeasurable (stackMeasure d lam p) (E 0))
        fun ω hω => subset_toMeasurable (stackMeasure d lam p) (E 0) ?_).trans_eq
        ((hsh.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet).trans
          (measure_toMeasurable _))
      change (k : ℕ∞) ≤ ArwSpread.jumpsInf d (shiftStacks y ω) 0
      rw [jumpsInf_shift, zero_add]
      exact hω
    refine h0.trans ((htail k hk1).trans (ENNReal.ofReal_le_ofReal ?_))
    refine (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (le_max_right _ _))
    have h1 : Real.sqrt a * Real.sqrt r ≤ Real.sqrt k := by
      rw [← Real.sqrt_mul ha0.le]
      exact Real.sqrt_le_sqrt (Nat.le_ceil _)
    rw [hc2]
    nlinarith [mul_le_mul_of_nonneg_left h1 hc1.le]
  have hsum : P Bad ≤ ENNReal.ofReal (Real.exp (-(θ * δ / 4) * Real.sqrt r)
      + (bd z r).card * (max C1 0 * Real.exp (-c2 * Real.sqrt r))) := by
    rw [ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul]
    exact (measure_union_le _ _).trans (add_le_add hAm
      ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun y _ => hEm y)))
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hsum).trans ?_
  set c := min (θ * δ / 4) (c2 / 2) with hc
  have hexp : ∀ b : ℝ, c ≤ b → Real.exp (-b * Real.sqrt r) ≤ Real.exp (-c * Real.sqrt r) :=
    fun b hb => Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (neg_le_neg hb) (Real.sqrt_nonneg _))
  have h1 : ((bd z r).card : ℝ) * (max C1 0 * Real.exp (-c2 * Real.sqrt r))
      ≤ 2 * d * max C1 0 * C2 * Real.exp (-c * Real.sqrt r) := by
    have h4 : ((bd z r).card : ℝ) ≤ d * (2 * (r : ℝ) ^ (d - 1)) := by
      exact_mod_cast card_bd z r
    refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_
    have h5 := mul_le_mul_of_nonneg_left ((hC2 r).trans
      (mul_le_mul_of_nonneg_left (hexp _ (min_le_right _ _)) hC20))
      (by positivity : (0 : ℝ) ≤ 2 * d * max C1 0)
    refine le_trans (le_of_eq (by ring)) (h5.trans_eq (by ring))
  rw [add_mul, one_mul]
  exact add_le_add (hexp _ (min_le_left _ _)) h1

end ArwLocalization
