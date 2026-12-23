import Square.Dual
import Mathlib.Tactic.LinearCombination

/-!
At a point with two half-integral coordinates we will choose an extremal
maximizer. The local midpoint inequality then includes corner crossings.
-/

noncomputable section
namespace Square
open Filter Topology

def Near (y : ℝ) (k : ℤ) : Prop := |y - k| ≤ 1/2

lemma Near.best {y : ℝ} {k : ℤ} (hk : Near y k) (z : ℤ) :
    ((k:ℝ) - y)^2 ≤ ((z:ℝ) - y)^2 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hk
  rcases lt_trichotomy z k with h | h | h
  · have he : (z:ℝ) + 1 ≤ k := by exact_mod_cast (show z + 1 ≤ k by omega)
    nlinarith [mul_nonneg (show 0 ≤ (k:ℝ) - z by linarith)
      (show 0 ≤ 2*y-k-z by linarith)]
  · exact h ▸ le_rfl
  · have he : (k:ℝ) + 1 ≤ z := by exact_mod_cast (show k + 1 ≤ z by omega)
    nlinarith [mul_nonneg (show 0 ≤ (z:ℝ) - k by linarith)
      (show 0 ≤ (k:ℝ)+z-2*y by linarith)]

lemma active_base {y : Point} {k : Site} (h : Near y.1 k.1) (h' : Near y.2 k.2) :
    Active 0 y k := by
  intro x
  rw [term_dist, term_dist]
  simp [r2]
  linarith [h.best x.1,h'.best x.2]

def AxisSign (r : ℤ) : Prop := r = 1 ∨ r = -1

lemma step_sign (b : ℝ) : ∃ r, AxisSign r ∧ 0 ≤ (r:ℝ)*b := by
  rcases le_total 0 b with h | h
  · exact ⟨1, Or.inl rfl, by simpa⟩
  · exact ⟨-1, Or.inr rfl, by simpa⟩

lemma AxisSign.sq {r : ℤ} (hr : AxisSign r) : (r:ℝ)^2 = 1 := by
  rcases hr with rfl | rfl <;> norm_num

lemma AxisSign.near {r k : ℤ} {y : ℝ} (hr : AxisSign r)
    (h₁ : -(1/2) ≤ (r:ℝ) * (y - k)) (h₂ : (r:ℝ) * (y - k) ≤ 1/2) :
    Near y k := by
  apply abs_le.mpr
  rcases hr with rfl | rfl <;> norm_num at h₁ h₂ <;> constructor <;> linarith

def Bounds (x : ℤ) (y : ℝ) (r u v : ℤ) : Prop :=
  2 * (u:ℝ) ≤ 1 + 2 * (r:ℝ) * ((x:ℝ)-y) ∧
  2 * (v:ℝ) < 1 - 2 * (r:ℝ) * ((x:ℝ)-y)

lemma Bounds.sum {x r u v : ℤ} {y : ℝ} (h : Bounds x y r u v) :
    u + v ≤ 0 := by
  have hb : (u:ℝ) + v < 1 := by linarith [h.1,h.2]
  have hb' : u + v < 1 := by exact_mod_cast hb
  omega

/-- The active contact and the two nearest lattice coordinates on
opposite sides of a crossing in the direction b. -/
lemma axis_rule {x r u v : ℤ} {y b : ℝ}
    (hr : AxisSign r) (hb : 0 ≤ (r:ℝ)*b)
    (h : Bounds x y r u v) (hs : u + v = 0) :
    ∃ (k j : ℤ), Near y k ∧ Near y j ∧
      (j = k ∨ (j = k + r ∧ 2 * (u:ℝ) = 1 + 2 * (r:ℝ) * ((x:ℝ)-y))) ∧
      ∀ᶠ a : ℝ in 𝓝[>] 0, Near (y-a*b) k ∧ Near (y+a*b) j := by
  let k := x - r*u
  have he : (r:ℝ)*(y-k) = (r:ℝ)*(y-x) + u := by
    dsimp [k]
    push_cast
    linear_combination (u:ℝ) * hr.sq
  have hv : (u:ℝ)+v = 0 := by exact_mod_cast hs
  have h₁ : -(1/2) < (r:ℝ)*(y-k) := by linarith [h.2]
  have h₂ : (r:ℝ)*(y-k) ≤ 1/2 := by linarith [h.1]
  have hk := hr.near h₁.le h₂
  have ht : Tendsto (fun a : ℝ => a*((r:ℝ)*b)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun a : ℝ => a*((r:ℝ)*b)) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 ≤ a*((r:ℝ)*b) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact mul_nonneg (le_of_lt ha) hb
  have hsmall := ht.eventually
    (gt_mem_nhds (show (0:ℝ) < (r:ℝ)*(y-k)+1/2 by linarith))
  rcases h₂.eq_or_lt with h | h
  · have hj : (r:ℝ)*(y-↑(k+r)) = -1/2 := by
      push_cast
      linarith [hr.sq]
    refine ⟨k,k+r,hk,hr.near (by linarith) (by linarith),Or.inr ⟨rfl,by linarith⟩,?_⟩
    filter_upwards [hpos,hsmall] with a ha ha'
    change a * ((r:ℝ)*b) < _ at ha'
    exact ⟨hr.near (by linarith) (by linarith), hr.near (by linarith) (by linarith)⟩
  · refine ⟨k,k,hk,hk,Or.inl rfl,?_⟩
    filter_upwards [hpos,hsmall,ht.eventually
      (gt_mem_nhds (show (0:ℝ) < 1/2-(r:ℝ)*(y-k) by linarith))] with a ha ha' ha''
    change a * ((r:ℝ)*b) < _ at ha' ha''
    exact ⟨hr.near (by linarith) (by linarith),hr.near (by linarith) (by linarith)⟩

end Square

