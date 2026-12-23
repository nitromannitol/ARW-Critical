import Sphere.Geometry
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The main theorem in rank four

The main theorem is Sphere.counterexample. There are no hypotheses.
All data, including the graph and the source, are concrete.
-/

set_option autoImplicit false
noncomputable section
open Metric Topology Filter
namespace Sphere

lemma kind_card : Fintype.card Kind = 1729 := by
  let e : Kind ≃ Option ((I × Label) ⊕ (I × Label × I)) :=
    { toFun := fun k => match k with
      | .H => none
      | .A i a => some (.inl (i,a))
      | .B i a j => some (.inr (i,a,j))
      invFun := fun v => match v with
      | none => .H
      | some (.inl (i,a)) => .A i a
      | some (.inr (i,a,j)) => .B i a j
      left_inv := by intro k; cases k <;> rfl
      right_inv := by rintro (_|⟨i,a⟩|⟨i,a,j⟩) <;> rfl }
  rw [Fintype.card_congr e]
  simp

theorem exterior {c : ℝ} (hc : 0 < c) :
    IsPathConnected (closedBall (0:Space) c)ᶜ ∧
      ¬Bornology.IsBounded (closedBall (0:Space) c)ᶜ := by
  have mem (x : Space) : x ∈ (closedBall (0:Space) c)ᶜ ↔ c < ‖x‖ := by
    rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le]
  constructor
  · have hr : 1 < Module.rank ℝ Space := by
      rw [← Module.finrank_eq_rank]
      norm_num [Space]
    have h₁ := isPathConnected_sphere hr 0 zero_le_one
    have h₂ := (convex_Ioi (𝕜 := ℝ) c).isPathConnected Set.nonempty_Ioi
    let f (p : ℝ × Space) := p.1 • p.2
    have eq : f '' ((Set.Ioi c) ×ˢ (sphere (0:Space) 1)) = (closedBall (0:Space) c)ᶜ := by
      ext x
      rw [mem]
      constructor
      · rintro ⟨⟨r,y⟩,⟨hyr,hy⟩,rfl⟩
        change c < r at hyr
        change c < ‖r • y‖
        rw [norm_smul, Real.norm_of_nonneg (hc.trans hyr).le,
          mem_sphere_zero_iff_norm.mp hy, mul_one]
        exact hyr
      · intro h
        have hn := hc.trans h
        refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨h, ?_⟩, smul_inv_smul₀ hn.ne' x⟩
        change ‖x‖⁻¹ • x ∈ sphere (0:Space) 1
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hn.le,
          inv_mul_cancel₀ hn.ne']
    rw [← eq]
    exact (h₂.prod h₁).image (continuous_fst.smul continuous_snd)
  · intro hb
    obtain ⟨C,hC⟩ := hb.exists_norm_le
    obtain ⟨x,hx⟩ := exists_norm_eq Space (show 0 ≤ max C c + 1 by
      linarith [le_max_right C c])
    have h : c < ‖x‖ := by linarith [le_max_right C c]
    linarith [hC x ((mem x).mpr h), le_max_left C c]

/-- An explicit simple connected periodic graph. Port cardinalities count genuine
neighbors. The group X is Fin 4 → ℤ, acting by the shift of the cell coordinate. -/
structure GraphFacts : Prop where
  simple : ∀ v, ¬Adj v v
  distinct : ∀ v, Function.Injective (nbr v)
  undirected : ∀ v w, Adj v w → Adj w v
  localFinite : ∀ v, {w | Adj v w}.Finite
  paths : ∀ v w, Walk v w
  units : ∀ v, shift 0 v = v
  compose : ∀ x y v, shift x (shift y v) = shift (x+y) v
  equivariant : ∀ v w z, Adj (shift z v) (shift z w) ↔ Adj v w
  freeAction : ∀ z v, shift z v = v → z = 0
  fundamental : ∃ s : Finset V, ∀ v, ∃ w ∈ s, ∃ z, shift z w = v
  types : Fintype.card Kind = 1729

theorem graph_facts : GraphFacts :=
  ⟨irreflexive,nbr_inj,reverse,locally_finite,connected,shift_zero,shift_shift,periodic,
    free,cocompact,kind_card⟩

open scoped Classical in
/-- Degree-threshold legality and the one-chip-per-neighbor interpretation. -/
structure Dynamics : Prop where
  start : ∀ N v, chips N 0 v = if v = origin then (N:ℤ) else 0
  one : ∀ N u v w, chips N (boost u {v}) w = chips N u w +
    (if Adj v w then 1 else 0) - (if w = v then degree w else 0)
  final : ∀ N, ∃! u, Pile N u
  actual : ∀ N, Pile N (odom N)

theorem dynamics : Dynamics := ⟨no_counts,step_chips,pile_unique,odom_pile⟩

/-- With arbitrary fixed vertex offsets, the limit of the scaled toppled sets
is a closed ball with connected unbounded exterior. Its frontier is an analytic
regular level set, in particular a C² hypersurface. -/
theorem counterexample :
    GraphFacts ∧ Dynamics ∧ ∃ c : ℝ, 0 < c ∧ Sandwich c ∧
      (∀ o : Kind → Space,
        (∀ N, (toppled o N).Finite) ∧ (∀ᶠ N in atTop, (toppled o N).Nonempty) ∧
        Tendsto (fun N => hausdorffDist (toppled o N) (closedBall 0 c)) atTop (𝓝 0)) ∧
      (IsPathConnected (closedBall (0:Space) c)ᶜ ∧ ¬Bornology.IsBounded (closedBall (0:Space) c)ᶜ) ∧
      closedBall (0:Space) c = {x | normSq x ≤ c^2} ∧
      frontier (closedBall (0:Space) c) = {x | normSq x = c^2} ∧
      ContDiff ℝ 2 normSq ∧ AnalyticOnNhd ℝ normSq Set.univ ∧
      ∀ x ∈ frontier (closedBall (0:Space) c), Function.Surjective (fderiv ℝ normSq x) := by
  obtain ⟨c,hc,s⟩ := ball_limit
  exact ⟨graph_facts, dynamics, c, hc, s,
    fun o => ⟨toppled_finite o, eventual_nonempty hc s o, hausdorff hc s o⟩,
    exterior hc, smooth hc⟩

#print axioms Sphere.counterexample

end Sphere
