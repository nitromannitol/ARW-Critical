/-
The harmonic extension of exterior data: it is the potential of the mean number of particles that
enter, it is the only one, it lies between the bounds of the data, and summed against the Green
function it gives the mean number of visits of the walks started inside and outside.
-/
import StoredChipsThreshold.Claims
import ArwStacks.Restriction
import ArwPoint.Toppling

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology Matrix
open ArwMonotonicity ArwDensity ArwStacks ArwStacks.Restrict

namespace HeightStacks.Threshold

variable {d : ℕ}

/-- The mean number that enters at a site of `Q` reads the neighbours of the site outside `Q`. -/
private lemma enterMean_eq (Q : Finset (Site d)) (f : Site d → ℝ) {x : Site d} (hx : x ∈ Q) :
    enterMean Q f x
      = (∑ a : Fin d × Bool, if nbr x a ∈ Q then 0 else f (nbr x a)) / (2 * (d : ℝ)) := by
  have hcard : ∀ y, (Finset.univ.filter fun a : Fin d × Bool => nbr y a = x).card
      = (Finset.univ.filter fun a : Fin d × Bool => nbr x a = y).card := by
    intro y
    refine Finset.card_bij' (fun a _ => (a.1, !a.2)) (fun a _ => (a.1, !a.2)) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_univ _, ha.2 ▸ ArwPoint.nbr_back y a⟩
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_univ _, ha.2 ▸ ArwPoint.nbr_back x a⟩
    · intro a _
      simp
    · intro a _
      simp
  unfold enterMean
  rw [← Finset.sum_div]
  congr 1
  have h1 : ∀ y, f y * ((Finset.univ.filter fun a : Fin d × Bool => nbr y a = x).card : ℝ)
      = ∑ a : Fin d × Bool, if nbr x a = y then f y else 0 := by
    intro y
    rw [hcard y, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]
  have hmem : nbr x a ∈ outerBd Q ↔ nbr x a ∉ Q := by
    unfold outerBd
    rw [Finset.mem_sdiff, and_iff_right]
    exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  by_cases h : nbr x a ∈ Q
  · rw [ite_eq_right (fun h' => hmem.1 h' h), ite_eq_left h]
  · rw [ite_eq_left (hmem.2 h), ite_eq_right h]

/-- `harm Q f` is a harmonic extension of `f`. -/
private lemma isHarmExt_harm [NeZero d] (Q : Finset (Site d)) (f : Site d → ℝ) :
    IsHarmExt Q f (harm Q f) := by
  refine ⟨fun x hx => by rw [harm, ite_eq_right hx], fun x hx => ?_⟩
  set g : Site d → ℝ := gpot Q (enterMean Q f) with hg
  have hg0 : ∀ y ∉ Q, g y = 0 := fun y hy => by rw [hg, gpot, ext0, dite_eq_right hy]
  have hgQ : (fun j : Q => g j) = pot d Q (fun i => enterMean Q f i) := by
    funext j
    rw [hg, gpot, ext0, dite_eq_left j.2]
  have h1 := pot_eq Q (fun i => enterMean Q f i) ⟨x, hx⟩
  rw [← hgQ, walk_mulVec Q g hg0] at h1
  have h2 : g x - nbrAvg g x = enterMean Q f x := h1
  have h3 : harm Q f x = g x := by rw [harm, ite_eq_left hx]
  rw [h3, show g x = nbrAvg g x + enterMean Q f x by linarith, enterMean_eq Q f hx, nbrAvg,
    nbrAvg, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : nbr x a ∈ Q
  · rw [ite_eq_left h, add_zero, harm, ite_eq_left h]
  · rw [ite_eq_right h, hg0 _ h, zero_add, harm, ite_eq_right h]

/-- The minimum principle: harmonic on `Q` and at least `lo` next to `Q`. -/
private lemma le_of_harm [NeZero d] (Q : Finset (Site d)) (h : Site d → ℝ) (lo : ℝ)
    (hh : ∀ x ∈ Q, h x = nbrAvg h x) (hbd : ∀ y ∈ outerBd Q, lo ≤ h y) :
    ∀ x ∈ Q, lo ≤ h x := by
  set w : Site d → ℝ := fun x => if x ∈ Q then h x - lo else 0 with hw
  have hw0 : ∀ y ∉ Q, w y = 0 := fun y hy => ite_eq_right hy
  have hsuper : ∀ i : Q, (walk d Q *ᵥ fun j : Q => w j) i ≤ w i := by
    intro i
    have hd : (0 : ℝ) < 2 * (d : ℝ) := by
      have : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
      positivity
    have hle : ∀ a : Fin d × Bool, w (nbr i a) ≤ h (nbr i a) - lo := by
      intro a
      by_cases hm : nbr (i : Site d) a ∈ Q
      · simp only [hw, ite_eq_left hm, le_refl]
      · have : nbr (i : Site d) a ∈ outerBd Q := by
          unfold outerBd
          exact Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2
            ⟨i, i.2, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩, hm⟩
        rw [hw0 _ hm]
        exact sub_nonneg.2 (hbd _ this)
    have havg : nbrAvg (fun y => h y - lo) i = h i - lo := by
      rw [hh i i.2, nbrAvg, nbrAvg, Finset.sum_sub_distrib, sub_div, Finset.sum_const,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      push_cast
      rw [mul_comm (d : ℝ) 2, mul_div_cancel_left₀ _ hd.ne']
    rw [walk_mulVec Q w hw0, show w i = h i - lo from ite_eq_left i.2, ← havg]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hle a) hd.le
  intro x hx
  have := nonneg_of_super Q (fun j : Q => w j) hsuper ⟨x, hx⟩
  simp only [hw, ite_eq_left hx] at this
  linarith

/-- The potential as a sum over the sites of the set. -/
private lemma gpot_eq_sum (Q : Finset (Site d)) (v : Site d → ℝ) {x : Site d} (hx : x ∈ Q) :
    gpot Q v x = ∑ y ∈ Q, greenAt d Q x y * v y := by
  rw [gpot, ext0, dite_eq_left hx, pot, Matrix.mulVec, dotProduct, ← Finset.sum_coe_sort Q]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [greenAt, dite_eq_left ⟨hx, j.2⟩]

theorem harmonicExtension_holds (killedWalkGreenBounds : KilledWalkGreenBounds) :
    HarmonicExtension := by
  intro d _ Q
  have hH := fun f => isHarmExt_harm Q f
  refine ⟨hH, ?_, ?_, ?_⟩
  · intro f g hg
    set w : Site d → ℝ := fun x => g x - harm Q f x with hw
    have hw0 : ∀ y ∉ Q, w y = 0 := fun y hy => by
      simp only [hw, hg.1 y hy, (hH f).1 y hy, sub_self]
    have h1 : walk d Q *ᵥ (fun j : Q => w j) = fun j : Q => w j := by
      funext i
      rw [walk_mulVec Q w hw0]
      simp only [hw]
      rw [hg.2 i i.2, (hH f).2 i i.2, nbrAvg, nbrAvg, nbrAvg, Finset.sum_sub_distrib, sub_div]
    have h2 := eq_zero_of_harm Q _ h1
    funext x
    by_cases hx : x ∈ Q
    · exact sub_eq_zero.1 (congrFun h2 ⟨x, hx⟩)
    · rw [hg.1 x hx, (hH f).1 x hx]
  · intro f lo hi hb x hx
    have hout : ∀ y ∈ outerBd Q, harm Q f y = f y := fun y hy =>
      (hH f).1 y (Finset.mem_sdiff.1 hy).2
    refine ⟨le_of_harm Q _ lo (hH f).2 (fun y hy => (hout y hy).symm ▸ (hb y hy).1) x hx, ?_⟩
    have := le_of_harm Q (fun y => -harm Q f y) (-hi) (fun z hz => by
      rw [(hH f).2 z hz, nbrAvg, nbrAvg, Finset.sum_neg_distrib, neg_div])
      (fun y hy => neg_le_neg ((hout y hy).symm ▸ (hb y hy).2)) x hx
    exact neg_le_neg_iff.1 this
  · intro f p x hx
    rw [harm, ite_eq_left hx, gpot_eq_sum Q _ hx, gpot_eq_sum Q _ hx, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [(killedWalkGreenBounds d).2.1 Q y x, Pi.one_apply]
    ring

end HeightStacks.Threshold
