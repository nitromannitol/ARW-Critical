/-
The total charge is unchanged by taking the positive part, is monotone,
subadditive and Lipschitz in `ℓ¹`.
-/
import D4.Pieces.Heat
import D4.Proofs.Shared.Potential

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem C03_total_holds (h1 : C01_charge) : C03_total := by
  intro Q
  have hc : ∀ H, IsCharge Q H (charge Q H) := fun H => (h1 Q H).2.1
  have hnn : ∀ H, ∀ x ∈ Q, 0 ≤ charge Q H x := fun H x hx => ((hc H).2 x hx).1
  have hge : ∀ H, ∀ x ∈ Q, H x ≤ greenOn Q (charge Q H) x :=
    fun H x hx => ((hc H).2 x hx).2.1
  have heq : ∀ H, ∀ x ∈ Q, 0 < charge Q H x → greenOn Q (charge Q H) x = H x := by
    intro H x hx hpos
    rcases mul_eq_zero.1 ((hc H).2 x hx).2.2 with h | h
    · exact absurd h hpos.ne'
    · exact sub_eq_zero.1 h
  have hpos : ∀ H, total Q (fun x => max (H x) 0) = total Q H := by
    intro H
    have hsol : IsCharge Q (fun x => max (H x) 0) (charge Q H) := by
      refine ⟨(hc H).1, fun x hx => ⟨hnn H x hx,
        max_le (hge H x hx) (shared_pot_nonneg (hnn H) x), ?_⟩⟩
      rcases (hnn H x hx).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
      · have e := heq H x hx h0
        have : max (H x) 0 = H x := max_eq_left (e ▸ shared_pot_nonneg (hnn H) x)
        change charge Q H x * (greenOn Q (charge Q H) x - max (H x) 0) = 0
        rw [this, e, sub_self, mul_zero]
    rw [total, total, ← (h1 Q _).2.2 _ hsol]
  have hmono : ∀ H H', (∀ x ∈ Q, H x ≤ H' x) → total Q H ≤ total Q H' := by
    intro H H' h
    refine shared_pot_total_le h1 Q _ _ fun x _ => ?_
    refine shared_pot_le_of_superharmonic (hnn H) (shared_pot_nonneg (hnn H'))
      (shared_pot_superharmonic (hnn H')) (fun z hz hz0 => ?_) x
    rw [heq H z hz hz0]
    exact (h z hz).trans (hge H' z hz)
  have hsub : ∀ H H', total Q (fun x => max (H x) 0 + max (H' x) 0) ≤
      total Q H + total Q H' := by
    intro H H'
    have hs : ∀ y ∈ Q, 0 ≤ charge Q H y + charge Q H' y :=
      fun y hy => add_nonneg (hnn H y hy) (hnn H' y hy)
    rw [total, total, total, ← Finset.sum_add_distrib]
    refine shared_pot_total_le h1 Q _ _ fun x _ => ?_
    refine shared_pot_le_of_superharmonic (hnn _) (shared_pot_nonneg hs)
      (shared_pot_superharmonic hs) (fun z hz hz0 => ?_) x
    rw [heq _ z hz hz0, shared_pot_add]
    exact add_le_add (max_le (hge H z hz) (shared_pot_nonneg (hnn H) z))
      (max_le (hge H' z hz) (shared_pot_nonneg (hnn H') z))
  have hbound : ∀ D : Z4 → ℝ, (∀ x, 0 ≤ D x) → total Q D ≤ ∑ x ∈ Q, D x := by
    intro D hD
    refine Finset.sum_le_sum fun x hx => ?_
    rcases (hnn D x hx).eq_or_lt with h0 | h0
    · rw [← h0]; exact hD x
    · rw [← heq D x hx h0]
      calc charge Q D x ≤ greenM x x * charge Q D x :=
            le_mul_of_one_le_left h0.le (shared_green4_diag x)
        _ ≤ greenOn Q (charge Q D) x :=
            Finset.single_le_sum (f := fun y => greenM x y * charge Q D y)
              (fun y hy => mul_nonneg (shared_green4_nonneg _ _) (hnn D y hy)) hx
  have hlip : ∀ H H', total Q H - total Q H' ≤ ∑ x ∈ Q, |H x - H' x| := by
    intro H H'
    have h2 : total Q H ≤
        total Q (fun x => max (H' x) 0 + max (|H x - H' x|) 0) := by
      refine hmono _ _ fun x _ => ?_
      have := le_abs_self (H x - H' x)
      have := le_max_left (H' x) 0
      have := le_max_left (|H x - H' x|) 0
      linarith
    have h3 := hsub H' (fun x => |H x - H' x|)
    have h4 := hbound (fun x => |H x - H' x|) (fun x => abs_nonneg _)
    linarith
  refine ⟨hpos, hmono, hsub, fun H H' => abs_sub_le_iff.2 ⟨hlip H H', ?_⟩⟩
  simpa only [abs_sub_comm] using hlip H' H

end D4
