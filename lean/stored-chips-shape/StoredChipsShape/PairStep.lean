import StoredChipsShape.PairOccasion
import StoredChipsShape.SplitLaw

/-!
`PairStep` (S l.401). Given the first occasion of the pair, the particle goes to the other site
`o` with the probability `1/(2d)` at least, and the height of `o` after this arrival is `1` with the
probability `K(0, 1)`: neither the direction nor this height has been read before.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule)
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d : ℕ}

private lemma adj_comm' {x y : Site d} (h : Adj x y) : Adj y x := by
  unfold Adj at h ⊢
  rw [← h]
  exact Finset.sum_congr rfl fun k _ => by omega

/-- The event that the first occasion ends well is measurable. -/
theorem measurableSet_goodStep {R : Rule} {V : Finset (Site d)} {t : Site d → ℕ} {k : ℕ}
    {rk : Site d → ℕ} {i j : Site d} {w : List (Site d)} {a : Site d} (o : Site d)
    (hF : MeasurableSet {ω : DirSt d × HtSt R d | FirstAt k V t ω.1 ω.2 rk i j w a}) :
    MeasurableSet {ω : DirSt d × HtSt R d | FirstAt k V t ω.1 ω.2 rk i j w a ∧
      nbr a (ω.1 a (w.count a)) = o ∧
      (w.count o = k ∨ (ω.2 o (arrAfter V t ω.1 w o + 1) : ℕ) = 1)} := by
  have hfst : Measurable (Prod.fst : DirSt d × HtSt R d → DirSt d) := measurable_fst
  have hsnd : Measurable (Prod.snd : DirSt d × HtSt R d → HtSt R d) := measurable_snd
  have h1 : Measurable fun ω : DirSt d × HtSt R d => ω.1 a (w.count a) :=
    (measurable_pi_apply (w.count a)).comp ((measurable_pi_apply a).comp hfst)
  have h2 : Measurable fun ω : DirSt d × HtSt R d => arrAfter V t ω.1 w o + 1 :=
    ((measurable_deliver V hfst (measurable_const (a := fun y => w.count y)) o).const_add
      (t o)).add_const 1
  have h3 : Measurable fun ω : DirSt d × HtSt R d => ω.2 o (arrAfter V t ω.1 w o + 1) :=
    measurable_entry (f := fun ω : DirSt d × HtSt R d => ω.2 o)
      (n := fun ω => arrAfter V t ω.1 w o + 1) ((measurable_pi_apply o).comp hsnd) h2
  have h4 := h1 (MeasurableSet.of_discrete (s := {p : Fin d × Bool | nbr a p = o}))
  have h5 := h3 (MeasurableSet.of_discrete (s := {p : Fin (R.B + 1) | (p : ℕ) = 1}))
  have h6 := hF.inter (h4.inter ((MeasurableSet.const (w.count o = k)).union h5))
  exact h6

theorem pairStep_holds : ArrivalsAsStacks → RankedOrder → PairOccasion → PairStep := by
  intro h8 hB h12 R d _ k V t i hi j hj rk hadj hinj hlast w a o hao
  have hij : i ≠ j := Adj.ne_sites hadj
  obtain ⟨hmeas, hdet⟩ := hB R d k V t i hi j hj rk hij hinj hlast
  have hF := hmeas w a
  have hp : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  have hc : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by unfold chainLaw; infer_instance
  have hq : IsProbabilityMeasure (heightLaw R d fun _ => 0) := by unfold heightLaw; infer_instance
  have hdir : ∃ p, nbr a p = o := by
    rcases hao with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (Restrict.adj_iff _ _).1 hadj
    · exact (Restrict.adj_iff _ _).1 (adj_comm' hadj)
  have hz : ∀ᵐ b ∂heightLaw R d fun _ => 0, FromZero b := by
    have h1 : ∀ᵐ ω ∂(dirLaw d).prod (heightLaw R d fun _ => 0), FromZero ω.2 := (h8 R d).2.1
    obtain ⟨e, he⟩ := (Measure.ae_ae_of_ae_prod h1).exists
    exact he
  have h1Fin : ((1 : Fin (R.B + 1)) : ℕ) = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le R.one_le)
  have h0Fin : ((0 : Fin (R.B + 1)) : ℕ) = 0 := rfl
  obtain ⟨g, hg⟩ : ∃ g : DirSt d → ℝ≥0∞, g = fun e =>
      heightLaw R d (fun _ => 0) {b | FirstAt k V t e b rk i j w a} := ⟨_, rfl⟩
  have hge : ∀ e, g e = heightLaw R d (fun _ => 0) {b | FirstAt k V t e b rk i j w a} :=
    fun e => congrFun hg e
  have hgm : Measurable g := by
    rw [hg]
    exact measurable_measure_prodMk_left hF
  have hgr : ∀ e, g (usedDirs e fun x => w.count x) = g e := fun e => by
    rw [hge, hge]
    refine congrArg _ (Set.ext fun b => ?_)
    exact ((hdet e b).2.2.2 w a (usedDirs e fun x => w.count x) b
      (fun x _ n hn => ite_eq_left hn) fun x _ n _ => rfl).symm
  have hstep : ∀ e, R.K 0 1 * g e ≤ heightLaw R d (fun _ => 0) {b |
      FirstAt k V t e b rk i j w a ∧
        (w.count o = k ∨ (b o (arrAfter V t e w o + 1) : ℕ) = 1)} := by
    intro e
    by_cases hk : w.count o = k
    · refine (mul_le_mul' (PMF.coe_le_one (R.K 0) 1) le_rfl).trans ((one_mul _).le.trans ?_)
      rw [hge]
      exact measure_mono fun b hb => ⟨hb, Or.inl hk⟩
    obtain ⟨A, hA⟩ : ∃ A, A = arrAfter V t e w o := ⟨_, rfl⟩
    have hP : MeasurableSet {b : HtSt R d | FirstAt k V t e b rk i j w a} := by
      have h1 := (measurable_prodMk_left (x := e)) hF
      exact h1
    have hS : MeasurableSet {b : HtSt R d | FirstAt k V t e b rk i j w a ∧ b o A = 0} := by
      have h1 := (measurable_pi_apply (X := fun _ : Site d => ℕ → Fin (R.B + 1)) o)
        (measurableSet_at A 0)
      have h2 := hP.inter h1
      exact h2
    have h2 : g e
        ≤ heightLaw R d (fun _ => 0) {b | FirstAt k V t e b rk i j w a ∧ b o A = 0} := by
      rw [hge]
      refine measure_mono_ae ?_
      filter_upwards [hz] with b hb hf
      have h3 := ((h12 R d k V t i hi j hj rk hadj hinj hlast e b hb).2 w a o hao hf).2.2.1
      rw [← hA] at h3
      exact ⟨hf, Fin.ext (h3.trans h0Fin.symm)⟩
    have h3 := heightLaw_next R (fun _ => 0) o A 0 1 hS (fun b b' h4 h5 hb => by
      refine ⟨((hdet e b).2.2.2 w a e b' (fun _ _ _ _ => rfl) fun x _ n hn => ?_).1 hb.1,
        (h5 A le_rfl).trans hb.2⟩
      by_cases hx : x = o
      · subst hx
        exact h5 n (hn.trans hA.ge)
      · rw [h4 x hx]) fun b hb => hb.2
    refine (mul_le_mul' le_rfl h2).trans ((mul_comm _ _).le.trans (h3.symm.le.trans ?_))
    refine measure_mono fun b hb => ⟨hb.1.1, Or.inr ?_⟩
    rw [← hA, hb.2, h1Fin]
  have hconst : ENNReal.ofReal ((R.K 0 1).toReal / (2 * (d : ℝ)))
      = ((d * 2 : ℕ) : ℝ≥0∞)⁻¹ * R.K 0 1 := by
    have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    have h2 : (2 * (d : ℝ)) = ((d * 2 : ℕ) : ℝ) := by push_cast; ring
    rw [ENNReal.ofReal_div_of_pos (mul_pos two_pos hd),
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), h2, ENNReal.ofReal_natCast,
      div_eq_mul_inv, mul_comm (R.K 0 1)]
  have hleft : stackLaw R d (fun _ => 0) {ω | FirstAt k V t ω.1 ω.2 rk i j w a}
      = ∫⁻ e, g e ∂dirLaw d := by
    rw [hg]
    exact Measure.prod_apply hF
  have hright := Measure.prod_apply (μ := dirLaw d) (ν := heightLaw R d fun _ => 0)
    (measurableSet_goodStep o hF)
  change stackLaw R d (fun _ => 0) _ = _ at hright
  rw [hright, hleft, hconst, mul_assoc, ← lintegral_const_mul _ hgm]
  have hun := lintegral_unused (fun x => w.count x) a {p | nbr a p = o}
    (hgm.const_mul (R.K 0 1)) fun e => congrArg (fun z => R.K 0 1 * z) (hgr e)
  refine (mul_le_mul' (dir_prob hdir) le_rfl).trans (hun.symm.le.trans ?_)
  refine lintegral_mono fun e => ?_
  by_cases h : nbr a (e a (w.count a)) = o
  · refine (Set.indicator_le_self _ _ e).trans ((hstep e).trans (measure_mono fun b hb => ?_))
    exact ⟨hb.1, h, hb.2⟩
  · have h' : e ∉ {e : DirSt d | e a (w.count a) ∈ {p | nbr a p = o}} := h
    exact (Set.indicator_of_notMem h' _).le.trans zero_le

end HeightStacks.Shape
