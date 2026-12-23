/-
The first difference of a function which is harmonic near a point, from the estimate of the
lattice library on a Euclidean ball.
-/
import ArwStacks.Green
import LatticeProb.Walk.HarmonicDifference.Estimate

open ArwMonotonicity ArwDensity

namespace ArwStacks

namespace Harm

variable {d : ℕ}

/-- The points within `R` of `x` in every coordinate. -/
def Near (x : Site d) (R : ℤ) (y : Site d) : Prop := ∀ k, |y k - x k| ≤ R

lemma Near.add {x y z : Site d} {a b : ℤ} (h : Near x a y) (h' : Near y b z) :
    Near x (a + b) z := fun k => by
  have := abs_sub_le (z k) (y k) (x k)
  have h1 := h k
  have h2 := h' k
  omega

lemma near_unit (y : Site d) (k : Fin d) : Near y 1 (y + Pi.single k 1) := fun l => by
  rw [Pi.add_apply, add_sub_cancel_left, Pi.single_apply]
  split <;> simp

lemma near_nbr (y : Site d) (p : Fin d × Bool) : Near y 1 (nbr y p) := fun l => by
  obtain ⟨k, s⟩ := p
  by_cases hl : l = k
  · subst hl
    cases s <;> simp [nbr]
  · simp [nbr, Function.update_of_ne hl]

lemma near_refl (y : Site d) {R : ℤ} (hR : 0 ≤ R) : Near y R y := fun k => by simpa using hR

lemma nbrSum_eq (f : Site d → ℝ) (x : Site d) :
    LatticeProb.nbrSum f x = ∑ p : Fin d × Bool, f (nbr x p) := by
  have hnbr : ∀ i : Fin d, nbr x (i, true) = x + LatticeProb.unit i
      ∧ nbr x (i, false) = x - LatticeProb.unit i := by
    intro i
    constructor
    all_goals
      funext k
      by_cases hk : k = i
      · subst hk
        simp [nbr, LatticeProb.unit, sub_eq_add_neg]
      · simp [nbr, LatticeProb.unit, hk, sub_eq_add_neg]
  unfold LatticeProb.nbrSum
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => by rw [Fintype.sum_bool, (hnbr i).1, (hnbr i).2]

/-- The first difference, from the estimate of the library on a ball. -/
lemma first_diff (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (f : Site d → ℝ)
    (y : Site d) (H : ℝ),
    (∀ z, Near y n z → f z = nbrAvg f z ∧ |f z| ≤ H ∧ ∀ p, |f (nbr z p)| ≤ H) →
      ∀ k : Fin d, |f (y + Pi.single k 1) - f y| ≤ C * H / n := by
  obtain ⟨C, hC, h⟩ := LatticeProb.HarmonicDifference.harmonic_difference d hd
  refine ⟨C, hC, fun n hn f y H hf k => ?_⟩
  have hball : ∀ z ∈ LatticeProb.HarmonicDifference.ball (d := d) n, Near y n (y + z) := by
    intro z hz l
    have hz' : ‖(WithLp.toLp 2 (fun j => ((z j : ℤ) : ℝ)) : EuclideanSpace ℝ (Fin d))
        - WithLp.toLp 2 (fun j => (((0 : Site d) j : ℤ) : ℝ))‖ < n := hz
    have h0 : (WithLp.toLp 2 (fun j => (((0 : Site d) j : ℤ) : ℝ)) :
        EuclideanSpace ℝ (Fin d)) = 0 := by
      ext j
      simp
    rw [h0, sub_zero] at hz'
    have h1 := (PiLp.norm_apply_le
      (WithLp.toLp 2 (fun j => ((z j : ℤ) : ℝ)) : EuclideanSpace ℝ (Fin d)) l).trans hz'.le
    rw [PiLp.toLp_apply, Real.norm_eq_abs] at h1
    rw [Pi.add_apply, add_sub_cancel_left]
    exact_mod_cast h1
  have hshift : ∀ z p, nbr (y + z) p = y + nbr z p := by
    intro z p
    funext l
    obtain ⟨m, s⟩ := p
    by_cases hl : l = m
    · subst hl
      simp [nbr, add_assoc]
    · simp [nbr, Function.update_of_ne hl]
  have h1 := h n hn (fun z => f (y + z)) H (fun z hz => by
      have hz' := (hf _ (hball z hz)).1
      have hd0 : (2 * (d : ℝ)) ≠ 0 := by
        have : 0 < d := hd
        positivity
      rw [nbrSum_eq]
      simp only [← hshift]
      unfold nbrAvg at hz'
      rw [eq_div_iff hd0] at hz'
      linarith)
    (fun z hz => by
      rcases hz with hz | ⟨-, w, hw, hadj⟩
      · exact (hf _ (hball z hz)).2.1
      · have hp : ∃ p, z = nbr w p := by
          obtain ⟨i, hi | hi⟩ := hadj
          · refine ⟨(i, false), ?_⟩
            rw [hi]
            funext l
            by_cases hl : l = i
            · subst hl
              simp [nbr, LatticeProb.unit]
            · simp [nbr, LatticeProb.unit, hl]
          · refine ⟨(i, true), ?_⟩
            rw [hi]
            funext l
            by_cases hl : l = i
            · subst hl
              simp [nbr, LatticeProb.unit]
            · simp [nbr, LatticeProb.unit, hl]
        obtain ⟨p, rfl⟩ := hp
        rw [← hshift]
        exact (hf _ (hball w hw)).2.2 p) k
  have hu : (LatticeProb.unit k : Site d) = Pi.single k 1 := rfl
  simpa only [hu, add_zero] using h1

end Harm

end ArwStacks
