import Sphere.Ball
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# The actual toppled sets and their limiting boundary
Use arbitrary fixed offsets for the finitely many vertex types. The mesh
and all offsets disappear under scaling. A defining function for the ball
is analytic and has surjective derivative at every point of its boundary.
-/

set_option autoImplicit false
noncomputable section
open Finset Metric Filter Topology
namespace Sphere

abbrev Space := EuclideanSpace ℝ (Fin 4)

def point (x : X) : Space := WithLp.toLp 2 (fun i => (x i : ℝ))
def place (o : Kind → Space) (N : ℕ) (v : V) : Space :=
  (root N)⁻¹ • (point v.1 + o v.2)

def odom (N : ℕ) : Field := (pile_exists N).choose
lemma odom_pile (N : ℕ) : Pile N (odom N) := (pile_exists N).choose_spec
def toppled (o : Kind → Space) (N : ℕ) : Set Space :=
  place o N '' {v | 0 < odom N v}

lemma toppled_finite (o : Kind → Space) (N : ℕ) : (toppled o N).Finite := by
  obtain ⟨s,h⟩ := (odom_pile N).legal.support
  apply Set.Finite.image
  apply s.finite_toSet.subset
  intro x hx
  change 0 < odom N x at hx
  by_contra he
  rw [h x he] at hx
  omega

@[simp] lemma norm_point (x : X) : ‖point x‖ = rad x := by
  simp [point, EuclideanSpace.norm_eq, Real.norm_eq_abs, rad, sq]

private lemma rounding (y : Space) : ∃ x, dist (point x) y ≤ 2 := by
  let x : X := fun i => ⌊y i⌋
  refine ⟨x,?_⟩
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by norm_num,?_⟩
  calc
    _ ≤ ∑ _i : Fin 4, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      change ((⌊y i⌋:ℤ) - y i : ℝ)^2 ≤ 1
      nlinarith [Int.floor_le (y i), Int.lt_floor_add_one (y i)]
    _ = _ := by norm_num

private lemma retract (x : Space) {r δ : ℝ} (h : ‖x‖ ≤ r+δ) (hr : 0 < r) (hd : 0 ≤ δ) :
    ∃ y : Space, ‖y‖ ≤ r ∧ dist x y ≤ δ := by
  by_cases hx : ‖x‖ ≤ r
  · exact ⟨x,hx,by simpa using hd⟩
  have hp : 0 < ‖x‖ := by linarith
  let a := r / ‖x‖
  have ha : 0 ≤ a := by unfold a; positivity
  have hu : a ≤ 1 := (div_le_one hp).mpr (le_of_not_ge hx)
  have he : a * ‖x‖ = r := div_mul_cancel₀ _ hp.ne'
  refine ⟨a • x, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg ha, he]
  · rw [dist_eq_norm, show x - a • x = (1-a) • x by rw [sub_smul,one_smul],
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu)]
    linarith

private lemma place_le (o : Kind → Space) (N : ℕ) (x : X) (k : Kind) :
    ‖place o N (x,k)‖ ≤ (rad x + ‖o k‖) / root N := by
  unfold place
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (root_nn _), div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (root_nn _))
  exact (norm_add_le (point x) (o k)).trans (by simp)

private lemma approximate (o : Kind → Space) (N : ℕ) (hN : 0 < root N)
    (k : Kind) (y : Space) :
    ∃ x : X, rad x ≤ root N * ‖y‖ + 2 ∧ dist y (place o N (x,k)) ≤ (2 + ‖o k‖) / root N := by
  obtain ⟨x,h⟩ := rounding (root N • y)
  refine ⟨x,?_,?_⟩
  · have le := norm_sub_norm_le (point x) (root N • y)
    rw [norm_point, norm_smul, Real.norm_of_nonneg hN.le] at le
    rw [dist_eq_norm] at h
    linarith
  · have hx : root N • place o N (x,k) = point x + o k := smul_inv_smul₀ hN.ne' _
    rw [le_div_iff₀ hN, mul_comm, dist_eq_norm, ← Real.norm_of_nonneg hN.le,
      ← norm_smul, smul_sub, hx]
    rw [dist_comm, dist_eq_norm] at h
    rw [← sub_sub]
    exact (norm_sub_le _ _).trans (add_le_add_left h _)

lemma eventual_nonempty {c : ℝ} (hc : 0 < c) (s : Sandwich c) (o : Kind → Space) :
    ∀ᶠ N in atTop, (toppled o N).Nonempty := by
  obtain ⟨N₀,h⟩ := s (c/2) (by linarith)
  apply eventually_atTop.mpr
  refine ⟨N₀+1, ?_⟩
  intro N hN
  have rt := root_pos (show 0 < N by omega)
  have e := (h N (by omega) _ (odom_pile N) 0 Kind.H).1 (by
    rw [rad_zero]
    exact mul_pos (by linarith) rt)
  exact ⟨_,(0,Kind.H),e,rfl⟩

theorem hausdorff {c : ℝ} (hc : 0 < c) (s : Sandwich c) (o : Kind → Space) :
    Tendsto (fun N => hausdorffDist (toppled o N) (closedBall 0 c)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := min (ε/4) (c/4)
  have hd : 0 < δ := lt_min (by linarith) (by linarith)
  have hc' : 0 < c - 2*δ := by linarith [show δ ≤ c/4 from min_le_right _ _]
  have he : 3*δ < ε := by linarith [show δ ≤ ε/4 from min_le_left _ _]
  obtain ⟨N₀,h⟩ := s δ hd
  obtain ⟨k,_,hk⟩ := univ.exists_max_image (fun i => ‖o i‖) ⟨Kind.H,mem_univ _⟩
  obtain ⟨N₁,h₁⟩ := root_big ((2+‖o k‖)/δ)
  refine ⟨N₀+N₁+1,?_⟩
  intro N hN
  have hp := root_pos (show 0 < N by omega)
  have hq := h N (by omega) _ (odom_pile N)
  have hs := (div_lt_iff₀ hd).mp (h₁ N (by omega))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]
  apply lt_of_le_of_lt _ he
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · rintro _ ⟨⟨x,j⟩,hx,rfl⟩
    have outer := (hq x j).2 hx
    have bd : ‖place o N (x,j)‖ ≤ c + 3*δ := by
      apply (place_le o N x j).trans
      rw [div_le_iff₀ hp]
      nlinarith [hk j (mem_univ j)]
    obtain ⟨y,hy,hxy⟩ := retract _ bd hc (by positivity)
    exact ⟨y,mem_closedBall_zero_iff.mpr hy,hxy⟩
  · intro y hy
    have hy' : ‖y‖ ≤ c-2*δ + 2*δ := by
      rw [sub_add_cancel]
      exact mem_closedBall_zero_iff.mp hy
    obtain ⟨z,hz,hyz⟩ := retract y hy' hc' (by positivity)
    obtain ⟨x,hx,hdx⟩ := approximate o N hp k z
    have inn : rad x < (c-δ)*root N := by
      nlinarith [norm_nonneg (o k), mul_le_mul_of_nonneg_left hz hp.le]
    have fire := (hq x k).1 inn
    refine ⟨_,⟨(x,k),fire,rfl⟩,?_⟩
    have hsmall : dist z (place o N (x,k)) < δ :=
      lt_of_le_of_lt hdx ((div_lt_iff₀ hp).mpr (by linarith))
    exact (dist_triangle y z (place o N (x,k))).trans (by linarith)

def normSq (x : Space) := ‖x‖^2

/-- Global regular level-set description of the frontier. -/
theorem smooth {c : ℝ} (hc : 0 < c) :
    closedBall (0:Space) c = {x | normSq x ≤ c^2} ∧
    frontier (closedBall (0:Space) c) = {x | normSq x = c^2} ∧
    ContDiff ℝ 2 normSq ∧ AnalyticOnNhd ℝ normSq Set.univ ∧
    ∀ x ∈ frontier (closedBall (0:Space) c), Function.Surjective (fderiv ℝ normSq x) := by
  rw [frontier_closedBall _ hc.ne']
  refine ⟨?_,?_,contDiff_norm_sq ℝ,(contDiff_norm_sq ℝ).analyticOnNhd,?_⟩
  · ext x
    rw [mem_closedBall_zero_iff]
    exact (sq_le_sq₀ (norm_nonneg x) hc.le).symm
  · ext x
    rw [mem_sphere_zero_iff_norm]
    change ‖x‖ = c ↔ ‖x‖^2 = c^2
    exact (sq_eq_sq₀ (norm_nonneg x) hc.le).symm
  · intro x hx y
    rw [mem_sphere_zero_iff_norm] at hx
    have l : fderiv ℝ normSq x x = 2*c^2 := by
      unfold normSq
      rw [fderiv_norm_sq_apply]
      simp [hx, two_mul]
    refine ⟨(y/(2*c^2)) • x,?_⟩
    rw [map_smul, l, smul_eq_mul, div_mul_cancel₀ _ (by positivity)]

end Sphere
