import D4.Stage2.Large
import D4.Stage2.Proofs.Shared.Q4Field
import D4.Proofs.Shared.SvalRec

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

private lemma Q4_stationary_walkOp (g : Z4 → ℝ) (x y : Z4) (c : ℝ) :
    LatticeProb.walkOp (fun z => g (x + z) + c) y = LatticeProb.walkOp g (x + y) + c := by
  unfold LatticeProb.walkOp LatticeProb.nbrSum
  simp only [add_assoc, add_sub_assoc, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- `S_r` commutes with translations and constants. -/
private lemma Q4_stationary_shift (H : Z4 → ℝ) (x : Z4) (c : ℝ) (r : ℕ) :
    ∀ y : Z4, Sval (fun z => H (x + z) + c) r y = Sval H r (x + y) + c := by
  induction r with
  | zero => intro y; rw [shared_sval_zero, shared_sval_zero]
  | succ n ih =>
    intro y
    have e : Sval (fun z => H (x + z) + c) n = fun z => Sval H n (x + z) + c := funext ih
    rw [shared_sval_succ, shared_sval_succ, e, Q4_stationary_walkOp, max_add_add_right]

private lemma Q4_stationary_meas (r : ℕ) :
    ∀ y : Z4, Measurable fun H : Z4 → ℝ => Sval H r y := by
  induction r with
  | zero =>
    intro y
    simp only [shared_sval_zero]
    exact measurable_pi_apply y
  | succ n ih =>
    intro y
    simp only [shared_sval_succ]
    refine (measurable_pi_apply y).max ?_
    unfold LatticeProb.walkOp LatticeProb.nbrSum
    exact (Finset.measurable_sum _ fun i _ => (ih _).add (ih _)).div_const _

theorem Q4_stationary_holds (s03 : S03_origin) (s06 : S06_scalebounds) (s08 : S08_variance) :
    Q4_stationary := by
  intro χ hχ N hN Ω _ P _ h Fl hin x r
  have law : IdentDistrib (fun ω z => Q4_field χ N h Fl x z ω)
      (fun ω z => Q4_field χ N h Fl 0 z ω) P P :=
    Q4_identDistrib _ _ (Q4_field_gaussian hin x) (Q4_field_gaussian hin 0)
      (Q4_field_measurable hin x) (Q4_field_measurable hin 0) (Q4_field_mean hin x)
      (Q4_field_mean hin 0) fun z z' => by
        rw [Q4_field_cov s03 s06 s08 hχ hN hin, Q4_field_cov s03 s06 s08 hχ hN hin]
  have key := law.comp (Q4_stationary_meas r 0)
  have e1 : (fun ω => Sval (YN χ N h Fl ω) r x - Fl x ω)
      = (fun H : Z4 → ℝ => Sval H r 0) ∘ fun ω z => Q4_field χ N h Fl x z ω := by
    funext ω
    have : (fun z => Q4_field χ N h Fl x z ω)
        = fun z => YN χ N h Fl ω (x + z) + -Fl x ω := by
      funext z
      simp only [Q4_field, YN, sub_eq_add_neg]
    simp only [Function.comp_apply]
    rw [this, Q4_stationary_shift, add_zero, sub_eq_add_neg]
  have e2 : (fun ω => Sval (YN χ N h Fl ω) r 0)
      = (fun H : Z4 → ℝ => Sval H r 0) ∘ fun ω z => Q4_field χ N h Fl 0 z ω := by
    funext ω
    have : (fun z => Q4_field χ N h Fl 0 z ω) = YN χ N h Fl ω := by
      funext z
      simp only [Q4_field, YN, zero_add, hin.F_zero, sub_zero]
    simp only [Function.comp_apply]
    rw [this]
  rw [e1, e2]
  exact key

end D4

#print axioms D4.Q4_stationary_holds
