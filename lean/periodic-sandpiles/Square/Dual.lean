import Square.Basic
import Mathlib.Topology.Order.Lattice

/-! The Legendre transform used below is normalized for `2 g` against the squared Euclidean length. -/

noncomputable section
namespace Square
open Filter Topology

def Small (g : Height) : Prop :=
  ∃ (m C : ℝ), 0 < m ∧ ∀ x, 2 * (g x : ℝ) ≤ (1-m) * r2 (pt x) + C

def term (g : Height) (y : Point) (x : Site) : ℝ :=
  2 * (g x : ℝ) + 2 * dot (pt x) y - r2 (pt x)

def Active (g : Height) (y : Point) (x : Site) : Prop :=
  ∀ z, term g y z ≤ term g y x

def H (g : Height) (y : Point) : ℝ := sSup (Set.range (term g y))
def F (g : Height) (y : Point) : ℝ := H g y - H 0 y

lemma small_zero : Small 0 := by
  exact ⟨1,0,zero_lt_one,fun x => by simp⟩

lemma term_dist (g : Height) (y : Point) (x : Site) :
    term g y x = 2 * (g x : ℝ) - r2 (pt x - y) + r2 y := by
  simp [term,r2,dot]
  ring

variable {g : Height} {y : Point} {x : Site}

lemma Active.eq (ha : Active g y x) : H g y = term g y x := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨x,rfl⟩, ?_⟩
  rintro _ ⟨z,rfl⟩
  exact ha z

lemma Small.local_fin (hg : Small g) {R : ℝ} (_hR : 0 ≤ R) :
    ∃ s : Finset Site, (0 : Site) ∈ s ∧
      ∀ y, r2 y ≤ R → ∀ x, term g y 0 ≤ term g y x → x ∈ s := by
  obtain ⟨m,C,hm,hC⟩ := hg
  let N := (2*m*C + 4*R - 4*m*(g 0 : ℝ))/m^2
  refine ⟨insert 0 (finite_ball N).toFinset, Finset.mem_insert_self .., ?_⟩
  intro y hy x hx
  refine Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).mpr ?_)
  change r2 (pt x) ≤ N
  have hdot : 4*m*dot (pt x) y ≤ m^2 * r2 (pt x) + 4*r2 y := by
    unfold dot r2
    linarith [sq_nonneg (m*(pt x).1 - 2*y.1),sq_nonneg (m*(pt x).2 - 2*y.2)]
  have h0 : term g y 0 = 2 * (g 0 : ℝ) := by simp [term,dot,r2]
  rw [h0, term] at hx
  unfold N
  rw [le_div_iff₀ (by positivity)]
  linarith only [hdot,hy,mul_le_mul_of_nonneg_left (hC x) hm.le,
    mul_le_mul_of_nonneg_left hx hm.le]

lemma Small.active_fin (hg : Small g) (y : Point) :
    ∃ s : Finset Site, ∀ x, x ∈ s ↔ Active g y x := by
  classical
  obtain ⟨s,_,hs⟩ := hg.local_fin (r2_nn y)
  refine ⟨s.filter (Active g y),fun x => ?_⟩
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  exact fun hx => hs y le_rfl x (hx 0)

lemma Small.exists_active (hg : Small g) (y : Point) : ∃ x, Active g y x := by
  obtain ⟨s,h0,hs⟩ := hg.local_fin (r2_nn y)
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image s (term g y) ⟨0,h0⟩
  refine ⟨x, fun z => ?_⟩
  rcases le_total (term g y 0) (term g y z) with hz | hz
  · exact hx z (hs y le_rfl z hz)
  · exact hz.trans (hx 0 h0)

lemma Small.le_H (hg : Small g) (y : Point) (x : Site) : term g y x ≤ H g y := by
  obtain ⟨z,hz⟩ := hg.exists_active y
  rw [hz.eq]
  exact hz x

lemma Small.H_cont (hg : Small g) : Continuous (H g) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨s,h0,hs⟩ := hg.local_fin (show 0 ≤ r2 y + 1 by linarith [r2_nn y])
  have he : s.Nonempty := ⟨0,h0⟩
  have hc := ContinuousAt.finset_sup'_apply (x := y)
    (f := fun x z => term g z x) he (by intros; unfold term dot; fun_prop)
  apply hc.congr_of_eventuallyEq
  filter_upwards [r2_cont.continuousAt.eventually
    (gt_mem_nhds (show r2 y < r2 y + 1 by linarith))] with z hz
  change r2 z < r2 y + 1 at hz
  obtain ⟨x,hx⟩ := hg.exists_active z
  rw [hx.eq]
  exact le_antisymm (Finset.le_sup' (term g z) (hs z hz.le x (hx 0)))
    (Finset.sup'_le he _ (fun w _ => hx w))

lemma Small.F_cont (hg : Small g) : Continuous (F g) :=
  hg.H_cont.sub small_zero.H_cont

lemma active_zero (k : Site) : Active 0 (pt k) k := by
  intro z
  rw [term_dist, term_dist, sub_self]
  simp only [Pi.zero_apply, Int.cast_zero, show r2 0 = 0 by simp [r2]]
  linarith [r2_nn (pt z - pt k)]

lemma active_at_site (k : Site) (ha : Active g (pt k) x) :
    F g (pt k) = 2 * (g x : ℝ) - r2 (pt x - pt k) := by
  rw [F,ha.eq,(active_zero k).eq,term_dist,term_dist,sub_self]
  simp [r2]

lemma Small.lower (hg : Small g) (k x : Site) :
    2 * (g x : ℝ) - r2 (pt x - pt k) ≤ F g (pt k) := by
  obtain ⟨z,hz⟩ := hg.exists_active (pt k)
  rw [active_at_site k hz]
  have he := hz x
  rw [term_dist,term_dist] at he
  linarith

lemma Small.F_nonneg (hg : Small g) (h : ∀ z, 0 ≤ g z) (k : Site) :
    0 ≤ F g (pt k) := by
  apply le_trans _ (hg.lower k k)
  simp [r2,h k]

end Square

