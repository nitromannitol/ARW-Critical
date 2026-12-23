/-
The potential on a subset is the potential minus its harmonic extension.

The only fact about the walk which is used is that the powers of its matrix tend to `0`.
-/
import ArwStacks.Green
import ArwStacks.BNet

open MeasureTheory ProbabilityTheory Filter
open ArwMonotonicity ArwDensity
open scoped Topology Classical Matrix

namespace ArwStacks

namespace Restrict

variable {d : ℕ}

lemma walk_nonneg (V : Finset (Site d)) (i j : V) : 0 ≤ walk d V i j := by
  unfold walk
  rw [Matrix.of_apply]
  split <;> positivity

lemma walk_tendsto [NeZero d] (V : Finset (Site d)) :
    Tendsto (fun n : ℕ => walk d V ^ n) atTop (𝓝 0) := by
  have h := GridTransient_holds d V
  unfold Net.Transient at h
  rwa [GridNetWalk_holds d V] at h

/-- A function which is at least its average over the walk is nonnegative. -/
lemma nonneg_of_super [NeZero d] (V : Finset (Site d)) (u : V → ℝ)
    (h : ∀ i, (walk d V *ᵥ u) i ≤ u i) : ∀ i, 0 ≤ u i := by
  have hpow0 : ∀ n : ℕ, ∀ i j, 0 ≤ (walk d V ^ n) i j := by
    intro n
    induction n with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split <;> norm_num
    | succ n ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (walk_nonneg V l j)
  have hstep : ∀ n i, ((walk d V ^ n) *ᵥ u) i ≤ u i := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      refine le_trans ?_ (ih i)
      rw [pow_succ, ← Matrix.mulVec_mulVec]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hpow0 n i j)
  intro i
  have hlim : Tendsto (fun n : ℕ => ((walk d V ^ n) *ᵥ u) i) atTop (𝓝 (((0 : Matrix V V ℝ) *ᵥ u) i)) := by
    have hc : Continuous fun M : Matrix V V ℝ => (M *ᵥ u) i := by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun j _ => (continuous_id.matrix_elem i j).mul continuous_const
    exact (hc.tendsto 0).comp (walk_tendsto V)
  rw [Matrix.zero_mulVec, Pi.zero_apply] at hlim
  exact le_of_tendsto' hlim fun n => hstep n i

lemma eq_zero_of_harm [NeZero d] (V : Finset (Site d)) (u : V → ℝ)
    (h : walk d V *ᵥ u = u) : u = 0 := by
  funext i
  have h1 := nonneg_of_super V u (fun j => (congrFun h j).le) i
  have h2 := nonneg_of_super V (-u) (fun j => by
    rw [Matrix.mulVec_neg, h]) i
  rw [Pi.neg_apply] at h2
  rw [Pi.zero_apply]
  linarith

lemma det_ne_zero [NeZero d] (V : Finset (Site d)) : (1 - walk d V).det ≠ 0 := by
  intro h0
  obtain ⟨u, hu, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hu0
  exact hu (eq_zero_of_harm V u hu0.symm)

/-- `(I - P) G v = v`. -/
lemma pot_eq [NeZero d] (V : Finset (Site d)) (v : V → ℝ) (i : V) :
    pot d V v i - (walk d V *ᵥ pot d V v) i = v i := by
  have h : (1 - walk d V) *ᵥ pot d V v = v := by
    unfold pot greenMat
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_ne_zero V)),
      Matrix.one_mulVec]
  have h' := congrFun h i
  rwa [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at h'

private lemma nbr_injective {d : ℕ} (x : Site d) : Function.Injective (nbr x) := by
  rintro ⟨k, s⟩ ⟨l, u⟩ h
  have hk := congrFun h k
  by_cases hkl : k = l
  · subst hkl
    simp only [nbr, Function.update_self] at hk
    cases s <;> cases u <;> simp_all
  · simp only [nbr, Function.update_self, Function.update_of_ne hkl] at hk
    cases s <;> simp at hk

private lemma adj_nbr {d : ℕ} (x : Site d) (a : Fin d × Bool) : Adj x (nbr x a) := by
  obtain ⟨k, s⟩ := a
  unfold Adj
  rw [Finset.sum_eq_single k]
  · cases s <;> simp [nbr]
  · intro j _ hj
    simp [nbr, Function.update_of_ne hj]
  · simp

lemma adj_iff (x y : Site d) : Adj x y ↔ ∃ p : Fin d × Bool, nbr x p = y := by
  constructor
  · exact fun h => (exists_nbr_of_adj h).imp fun _ => Eq.symm
  · rintro ⟨p, rfl⟩
    exact adj_nbr _ _

/-- The walk matrix applied to the values on `V` of a function which vanishes off `V` is the
average over the neighbours. -/
lemma walk_mulVec (V : Finset (Site d)) (f : Site d → ℝ) (hf : ∀ x ∉ V, f x = 0) (i : V) :
    (walk d V *ᵥ fun j => f j) i = nbrAvg f i := by
  have h1 : (walk d V *ᵥ fun j => f j) i
      = (∑ y ∈ V, if Adj (i : Site d) y then f y else 0) / (2 * (d : ℝ)) := by
    rw [Finset.sum_div, ← Finset.sum_coe_sort V]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold walk
    simp only [Matrix.of_apply]
    split <;> ring
  have h2 : (∑ y ∈ V, if Adj (i : Site d) y then f y else 0)
      = ∑ p : Fin d × Bool, f (nbr (i : Site d) p) := by
    have h3 : ∑ p : Fin d × Bool, f (nbr (i : Site d) p)
        = ∑ y ∈ Finset.univ.image (nbr (i : Site d)), f y :=
      (Finset.sum_image fun a _ b _ h => nbr_injective _ h).symm
    rw [h3, ← Finset.sum_filter]
    have hsub : V.filter (fun y => Adj (i : Site d) y)
        ⊆ Finset.univ.image (nbr (i : Site d)) := by
      intro y hy
      obtain ⟨p, hp⟩ := (adj_iff _ _).1 (Finset.mem_filter.1 hy).2
      exact Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp⟩
    refine Finset.sum_subset hsub fun y hy hn => hf y fun hyV => hn ?_
    obtain ⟨p, -, hp⟩ := Finset.mem_image.1 hy
    exact Finset.mem_filter.2 ⟨hyV, (adj_iff _ _).2 ⟨p, hp⟩⟩
  rw [h1, h2]
  rfl

end Restrict

open Restrict in
/-- `Restriction`. -/
theorem Restriction_holds : Restriction := by
  intro d hd U A hAU v f vA
  have : NeZero d := ⟨by omega⟩
  have hd0 : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcard : (Fintype.card (Fin d × Bool) : ℝ) = 2 * (d : ℝ) := by
    simp [mul_comm]
  -- the two potentials, extended by zero
  have hf0 : ∀ x ∉ U, f x = 0 := fun x hx => dite_eq_right hx
  set g : Site d → ℝ := ext0 A (pot d A vA) with hg
  have hg0 : ∀ x ∉ A, g x = 0 := fun x hx => dite_eq_right hx
  have hfU : (fun j : U => f j) = pot d U v := funext fun j => dite_eq_left j.2
  have hgA : (fun j : A => g j) = pot d A vA := funext fun j => dite_eq_left j.2
  have hfv : ∀ x : A, f x - nbrAvg f x = vA x := by
    intro x
    have h1 := pot_eq U v ⟨x, hAU x.2⟩
    rw [← hfU, walk_mulVec U f hf0] at h1
    exact h1
  have hgv : ∀ x : A, g x - nbrAvg g x = vA x := by
    intro x
    have h1 := pot_eq A vA x
    rwa [← hgA, walk_mulVec A g hg0] at h1
  have hsub : ∀ (a b : Site d → ℝ) (x : Site d),
      nbrAvg (fun y => a y - b y) x = nbrAvg a x - nbrAvg b x := by
    intro a b x
    unfold nbrAvg
    rw [Finset.sum_sub_distrib, sub_div]
  have hex : IsHarmExt A f fun x => f x - g x := by
    refine ⟨fun x hx => by simp [hg0 x hx], fun x hx => ?_⟩
    rw [hsub]
    have h1 := hfv ⟨x, hx⟩
    have h2 := hgv ⟨x, hx⟩
    dsimp only at h1 h2 ⊢
    linarith
  have huniq : ∀ h, IsHarmExt A f h → ∀ x : A, pot d A vA x = f x - h x := by
    intro h hh x
    set k : Site d → ℝ := fun y => (f y - g y) - h y with hk
    have hk0 : ∀ y ∉ A, k y = 0 := by
      intro y hy
      simp only [hk, hg0 y hy, hh.1 y hy, sub_zero, sub_self]
    have hkA : walk d A *ᵥ (fun j : A => k j) = fun j : A => k j := by
      funext j
      rw [walk_mulVec A k hk0]
      have h1 : nbrAvg k j = nbrAvg (fun y => f y - g y) j - nbrAvg h j := hsub _ h _
      rw [h1, ← hex.2 j j.2, ← hh.2 j j.2]
    have h1 := congrFun (eq_zero_of_harm A _ hkA) x
    have h2 : g x = pot d A vA x := congrFun hgA x
    simp only [hk, Pi.zero_apply] at h1
    linarith
  refine ⟨⟨_, hex⟩, huniq, fun M hM x => ?_⟩
  set h : Site d → ℝ := fun y => f y - g y with hh
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM x)
  -- the maximum principle
  have hmax : ∀ (s : ℝ), |s| = 1 → ∀ j : A, 0 ≤ M - s * h j := by
    intro s hs
    refine nonneg_of_super A (fun j : A => M - s * h j) fun j => ?_
    set k : Site d → ℝ := fun y => if y ∈ A then M - s * h y else 0 with hk
    have hk0 : ∀ y ∉ A, k y = 0 := fun y hy => ite_eq_right hy
    have hkA : (fun j : A => M - s * h j) = fun j : A => k j :=
      funext fun j => (ite_eq_left j.2).symm
    rw [hkA, walk_mulVec A k hk0]
    have hle : ∀ y, k y ≤ M - s * h y := by
      intro y
      by_cases hy : y ∈ A
      · exact (ite_eq_left hy).le
      · rw [hk0 y hy]
        have h1 : h y = f y := hex.1 y hy
        have h2 : |s * h y| ≤ M := by
          rw [abs_mul, hs, one_mul, h1]
          exact hM y
        have := (abs_le.1 h2).2
        linarith
    have h1 : nbrAvg k j ≤ nbrAvg (fun y => M - s * h y) j := by
      unfold nbrAvg
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => hle _) hd0.le
    have h2 : nbrAvg (fun y => M - s * h y) j = M - s * h j := by
      have h3 : h j = nbrAvg h j := hex.2 j j.2
      rw [h3]
      unfold nbrAvg
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
        ← Finset.mul_sum, sub_div, mul_div_cancel_left₀ _ hd0.ne', mul_div_assoc]
    exact le_trans h1 h2.le
  have hhx : |h x| ≤ M := by
    have h1 := hmax 1 (by norm_num) x
    have h2 := hmax (-1) (by norm_num) x
    rw [abs_le]
    constructor <;> linarith
  rw [huniq h hex x, abs_sub_comm]
  calc |h x - f x| ≤ |h x| + |f x| := abs_sub _ _
    _ ≤ 2 * M := by linarith [hM x]

end ArwStacks
