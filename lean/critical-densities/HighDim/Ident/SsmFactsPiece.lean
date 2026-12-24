/-
The stochastic sandpile satisfies what the argument off the critical density uses of a model:
its lists are the direction lists themselves, the jump numbers and the occupation variables are
measurable, and the stabilization of a finite set reads the particle numbers only on that set.
-/
import HighDim.Ident.Pieces

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

namespace SsmFactsPiece

variable {d : ℕ}

private lemma prob [NeZero d] : IsProbabilityMeasure (arrowMeasure d) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have : IsProbabilityMeasure (arrowLaw d) := by
    refine ⟨?_⟩
    unfold arrowLaw
    rw [Measure.coe_finsetSum, Finset.sum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    congr 1
    push_cast
    field_simp
  unfold arrowMeasure
  infer_instance

/-- Toppling sites of `Q` keeps two states equal on `Q`. -/
private lemma foldl_agree (a : Site d → ℕ → Fin d × Bool) (Q : Finset (Site d))
    (l : List (Site d)) (hl : ∀ z ∈ l, z ∈ Q) :
    ∀ s s' : (Site d → ℕ) × (Site d → ℕ), (∀ y ∈ Q, s.1 y = s'.1 y) → s.2 = s'.2 →
      ∀ y ∈ Q, (l.foldl (sTopple d a) s).1 y = (l.foldl (sTopple d a) s').1 y := by
  induction l with
  | nil => exact fun s s' h1 _ => h1
  | cons x l ih =>
    intro s s' h1 h2
    rw [List.foldl_cons, List.foldl_cons]
    have hx : x ∈ Q := hl x List.mem_cons_self
    refine ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) _ _ (fun y hy => ?_) ?_
    · have h3 : ∀ z ∈ Q, Function.update s.1 x (s.1 x - 2) z
          = Function.update s'.1 x (s'.1 x - 2) z := by
        intro z hz
        by_cases hzx : z = x
        · subst hzx
          rw [Function.update_self, Function.update_self, h1 z hz]
        · rw [Function.update_of_ne hzx, Function.update_of_ne hzx, h1 z hz]
      have h4 : ∀ (f g : Site d → ℕ) (w : Site d), (∀ z ∈ Q, f z = g z) → ∀ z ∈ Q,
          Function.update f w (f w + 1) z = Function.update g w (g w + 1) z := by
        intro f g w hfg z hz
        by_cases hzw : z = w
        · subst hzw
          rw [Function.update_self, Function.update_self, hfg z hz]
        · rw [Function.update_of_ne hzw, Function.update_of_ne hzw, hfg z hz]
      simp only [sTopple, h2]
      exact h4 _ _ _ (h4 _ _ _ h3) y hy
    · simp only [sTopple, h2]

private lemma sOdoV_local (a : Site d → ℕ → Fin d × Bool) (Q : Finset (Site d))
    (h h' : Site d → ℕ) (hh : ∀ y ∈ Q, h y = h' y) (x : Site d) :
    sOdoV d Q (h, a) x = sOdoV d Q (h', a) x := by
  have key : ∀ (f g : Site d → ℕ), (∀ y ∈ Q, f y = g y) → ∀ l, SLegal d Q (f, a) l →
      SLegal d Q (g, a) l := by
    intro f g hfg l hl k hk
    obtain ⟨hm, h2⟩ := hl k hk
    refine ⟨hm, h2.trans_eq ?_⟩
    refine foldl_agree a Q (l.take k) (fun z hz => ?_) (f, fun _ => 0) (g, fun _ => 0) hfg rfl
      _ hm
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (List.mem_of_mem_take hz)
    exact (hl i hi).1
  unfold sOdoV
  exact iSup_congr fun l => iSup_congr_Prop
    ⟨key h h' hh l, key h' h (fun y hy => (hh y hy).symm) l⟩ fun _ => rfl

/-- Arrivals from a random number of jumps are measurable in the directions. -/
private lemma measurable_arrivals (u : (Site d → ℕ → Fin d × Bool) → Site d → ℕ)
    (hu : ∀ y, Measurable fun a => u a y) (F : Finset (Site d)) (x : Site d) :
    Measurable fun a => arrivals a (u a) F x := by
  unfold arrivals
  refine Finset.measurable_sum _ fun y _ => ?_
  have h : Measurable fun q : ℕ × (Site d → ℕ → Fin d × Bool) =>
      ((Finset.range q.1).filter fun k => nbr y (q.2 y k) = x).card := by
    refine measurable_from_prod_countable_right fun n => ?_
    simp only [Finset.card_filter]
    refine Finset.measurable_sum _ fun k _ => Measurable.ite ?_ measurable_const
      measurable_const
    have hj : Measurable fun a : Site d → ℕ → Fin d × Bool => a y k :=
      (measurable_pi_apply k).comp (measurable_pi_apply y)
    exact hj (MeasurableSet.of_discrete (s := {e : Fin d × Bool | nbr y e = x}))
  exact h.comp ((hu y).prodMk measurable_id)

end SsmFactsPiece

open SsmFactsPiece in
theorem SsmFactsPiece_holds : SsmFactsPiece := by
  intro hbasic d _ _
  have F := hbasic d
  have hm : ∀ (Q : Finset (Site d)) (h : Site d → ℕ) (x : Site d),
      Measurable fun a : Site d → ℕ → Fin d × Bool => sOdoV d Q (h, a) x :=
    fun Q h x => (F.meas Q x).comp (measurable_const.prodMk measurable_id)
  have hmn : ∀ (Q : Finset (Site d)) (h : Site d → ℕ) (x : Site d),
      Measurable fun a : Site d → ℕ → Fin d × Bool => (sOdoV d Q (h, a) x).toNat :=
    fun Q h x => (measurable_from_top (f := ENat.toNat)).comp (hm Q h x)
  refine ⟨prob, MeasurePreserving.id _, hm, fun Q h x => ?_, fun Q h h' ω hh x hx => ?_⟩
  · have hA := measurable_arrivals (fun a y => (sOdoV d Q (h, a) y).toNat)
      (fun y => hmn Q h y) (Finset.univ.image (nbr x)) x
    exact (Measurable.of_discrete
      (f := fun q : ℕ × ℕ => decide (x ∈ Q ∧ h x + q.1 - q.2 = 1))).comp
      (hA.prodMk (hmn Q h x))
  · have hs := sOdoV_local ω Q h h' hh
    refine ⟨hs x, ?_⟩
    have e : (fun y => (sOdoV d Q (h, ω) y).toNat) = fun y => (sOdoV d Q (h', ω) y).toNat :=
      funext fun y => by rw [hs y]
    change decide (x ∈ Q ∧ h x + arrivals ω (fun y => (sOdoV d Q (h, ω) y).toNat)
        (Finset.univ.image (nbr x)) x - (sOdoV d Q (h, ω) x).toNat = 1)
      = decide (x ∈ Q ∧ h' x + arrivals ω (fun y => (sOdoV d Q (h', ω) y).toNat)
        (Finset.univ.image (nbr x)) x - (sOdoV d Q (h', ω) x).toNat = 1)
    rw [e, hs x, hh x hx]

end ArwHighDim
