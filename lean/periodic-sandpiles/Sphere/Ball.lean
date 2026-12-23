import Sphere.Limit
import Sphere.Lift

/-!
# The asymptotic ball theorem for every integer mass

The conclusions below concern every vertex that topples, including hubs
and partial groups right at the edge of the set.
-/

set_option autoImplicit false
noncomputable section
namespace Sphere

def Sandwich (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ u, Pile N u →
    ∀ x k, (rad x < (c-ε)*root N → 0 < u (x,k)) ∧
      (0 < u (x,k) → rad x < (c+ε)*root N)

theorem ball_limit : ∃ c : ℝ, 0 < c ∧ Sandwich c := by
  obtain ⟨r,hr,lim⟩ := rotor_limit
  let a := root 1728
  have ha : 0 < a := root_pos (by decide)
  let c := r / a
  have hc : 0 < c := div_pos hr ha
  refine ⟨c,hc,?_⟩
  intro ε hε
  let e := ε/2*a
  have he : 0 < e := by unfold e; positivity
  obtain ⟨n₀,h₀⟩ := lim e he
  obtain ⟨n₁,h₁⟩ := root_big ((r+e)/e)
  refine ⟨1728*(n₀+n₁+1),?_⟩
  intro N hN u p x k
  let n := N/1728
  have hsmall : 1728*n ≤ N := by unfold n; omega
  have hbig : N ≤ 1728*(n+1) := by unfold n; omega
  have hn : n₀+n₁+1 ≤ n := by unfold n; omega
  have lo : a * root n ≤ root N := by simpa only [root_mul] using root_mono hsmall
  have hi : root N ≤ a * (root n+1) := by
    have h := root_mono hbig
    rw [root_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (root_succ n) ha.le)
  have rt : r = c*a := (div_mul_cancel₀ r ha.ne').symm
  have ert : ε*a = 2*e := by unfold e; ring
  have gap := (div_lt_iff₀ he).mp (h₁ n (by omega))
  have negap : 0 < root N := root_pos (by omega)
  constructor
  · intro h
    obtain ⟨F,d⟩ := done_exists n
    have lt : rad x < (r-e)*root n := by
      have bound : c * root N ≤ r * (root n+1) := by
        rw [rt, mul_assoc]
        exact mul_le_mul_of_nonneg_left hi hc.le
      have bound' : 2*e*root n ≤ ε * root N := by
        rw [← ert, mul_assoc]
        exact mul_le_mul_of_nonneg_left lo hε.le
      nlinarith only [bound,bound',h,gap,he]
    have hq := (h₀ n (by omega) F d x).1 lt
    exact lt_of_lt_of_le (fire_inner x k hq) (d.pile.mono p hsmall _)
  · intro h
    obtain ⟨F,d⟩ := done_exists (n+1)
    have h' := lt_of_lt_of_le h (p.mono d.pile hbig _)
    rcases fire_outer d x k h' with eq|pos
    · rw [eq,rad_zero]
      exact mul_pos (add_pos hc hε) negap
    · have hh := (h₀ (n+1) (by omega) F d x).2 pos
      have bound := mul_le_mul_of_nonneg_left lo (add_pos hc hε).le
      have bound' := mul_le_mul_of_nonneg_left (root_succ n) (add_pos hr he).le
      have hb : (r+2*e)*root n ≤ (c+ε)*root N := by
        rw [rt, ← ert, ← add_mul, mul_assoc]
        exact bound
      nlinarith only [hh,bound',hb,gap]

theorem pile_unique (N : ℕ) : ∃! u, Pile N u := by
  obtain ⟨u,p⟩ := pile_exists N
  exact ⟨u,p,fun _ q => q.unique p⟩

end Sphere
