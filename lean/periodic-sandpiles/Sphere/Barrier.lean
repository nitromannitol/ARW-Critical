import Sphere.Potential

/-!
# Finite-domain comparison for the smoothed cycle count
The two radii depend on the smoothing scale. All additive errors below
are independent of the number of particles at fixed scale.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace Sphere

def phi (n : ℕ) (A a b R : ℝ) (x : X) :=
  A * (sq x + a) + n * radial a b x - 2*A*R^2

structure Scale (n : ℕ) (A b R : ℝ) : Prop where
  apos : 0 < A
  bpos : 0 < b
  large : 4 ≤ R
  cut : 4*b ≤ R^2
  balance : A * R^4 = n * b^2

variable {n : ℕ} {A b R : ℝ}

lemma phi_lap (n : ℕ) (A a b R : ℝ) (x : X) :
    lap (phi n A a b R) x = 8*A + n * lap (radial a b) x := by
  calc
    _ = A * lap sq x + n * lap (radial a b) x := by
      unfold lap phi
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro _ _
      ring
    _ = _ := by rw [lap_sq, mul_comm A]

lemma Scale.outside (p : Scale n A b R) (a : ℝ) (x : X) (h : b ≤ sq x + a) :
    phi n A a b R x * (sq x+a) = A * (sq x+a-R^2)^2 := by
  have hp := p.bpos.trans_le h
  unfold phi radial
  rw [cap_right h p.bpos, sub_mul, add_mul, mul_assoc (n:ℝ), div_mul_cancel₀ _ hp.ne']
  rw [← p.balance]
  ring

lemma Scale.inside (p : Scale n A b R) (a : ℝ) (x : X) (h : sq x+a ≤ b) :
    A*R^2 ≤ phi n A a b R x := by
  have hr := p.cut
  have ha := p.apos
  have hb := p.bpos
  have he := p.balance
  have h1 : A ≤ n := by
    apply le_of_mul_le_mul_right _ (pow_pos hb 2)
    rw [← he]
    apply mul_le_mul_of_nonneg_left _ ha.le
    rw [show R^4 = (R^2)^2 by ring]
    exact pow_le_pow_left₀ hb.le (by linarith) 2
  have h2 : A * (3*R^2) ≤ (n:ℝ)*b := by
    apply le_of_mul_le_mul_right _ hb
    rw [mul_assoc (n:ℝ), ← pow_two, ← he]
    rw [mul_assoc A]
    apply mul_le_mul_of_nonneg_left _ ha.le
    nlinarith only [mul_nonneg (sq_nonneg R) (show 0 ≤ R^2-3*b by linarith)]
  unfold phi radial
  rw [cap_left h]
  nlinarith only [h2, mul_nonneg ha.le hb.le,
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]

lemma Scale.nonneg (p : Scale n A b R) (a : ℝ) (x : X) : 0 ≤ phi n A a b R x := by
  rcases le_total (sq x+a) b with h|h
  · exact (mul_nonneg p.apos.le (sq_nonneg R)).trans (p.inside a x h)
  · apply nonneg_of_mul_nonneg_left _ (p.bpos.trans_le h)
    rw [p.outside a x h]
    exact mul_nonneg p.apos.le (sq_nonneg _)

lemma Scale.shell (p : Scale n A b R) {a : ℝ} (ha : -1 ≤ a) (ha' : a ≤ 2)
    (x : X) (hl : R-1 ≤ rad x) (hu : rad x ≤ R+1) : phi n A a b R x ≤ 18*A := by
  have hr := p.large
  have l := pow_le_pow_left₀ (by linarith : 0 ≤ R-1) hl 2
  have u := pow_le_pow_left₀ (rad_nn x) hu 2
  rw [rad_sq] at l u
  have hq : R^2 ≤ 2*(sq x+a) := by nlinarith
  have h : b ≤ sq x+a := by linarith [p.cut, p.bpos]
  have h₁ : sq x+a-R^2 ≤ 3*R := by nlinarith
  have h₂ : -(3*R) ≤ sq x+a-R^2 := by nlinarith
  have h₃ : (sq x+a-R^2)^2 ≤ (3*R)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  apply le_of_mul_le_mul_right _ (p.bpos.trans_le h)
  rw [p.outside a x h, mul_comm (18:ℝ) A, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) p.apos.le

lemma Scale.depth (p : Scale n A b R) (x : X) (hx : rad x ≤ R) :
    A * (R - rad x)^2 ≤ phi n A (-1) b R x := by
  rcases le_total (sq x + -1) b with h|h
  · exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hx) (by linarith [rad_nn x] : R-rad x ≤ R) 2)
      p.apos.le) (p.inside _ x h)
  · have key : R*(R - rad x) ≤ R^2 - (sq x + -1) := by
      nlinarith [rad_sq x, mul_nonneg (rad_nn x) (sub_nonneg.mpr hx)]
    have hh := pow_le_pow_left₀
      (mul_nonneg (by linarith [p.large] : 0 ≤ R) (sub_nonneg.mpr hx)) key 2
    have he : sq x + -1 ≤ R^2 := by
      nlinarith [pow_le_pow_left₀ (rad_nn x) hx 2, rad_sq x]
    apply le_of_mul_le_mul_right _ (p.bpos.trans_le h)
    rw [p.outside _ x h, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ p.apos.le
    nlinarith only [hh, mul_nonneg (sq_nonneg (R-rad x)) (sub_nonneg.mpr he)]

private lemma cmp {P : X → Prop} (hf : {x | P x}.Finite)
    (f g : X → ℝ) (C : ℝ) (inside : ∀ x, P x → lap g x < lap f x)
    (edge : ∀ x, P x → ∀ i, ¬ P (x+dir i) → f (x+dir i) - g (x+dir i) ≤ C)
    (x : X) (hx : P x) : f x - g x ≤ C := by
  have mem (y : X) : y ∈ hf.toFinset ↔ P y := hf.mem_toFinset
  obtain ⟨z,hz,hm⟩ := hf.toFinset.exists_max_image (fun y => f y - g y)
    ⟨x,(mem x).mpr hx⟩
  have hp := (mem z).mp hz
  have hi := inside z hp
  apply (hm x ((mem x).mpr hx)).trans
  by_contra! h
  apply hi.not_ge
  unfold lap
  apply sum_le_sum
  intro i _
  by_cases e : P (z+dir i)
  · linarith [hm _ ((mem _).mpr e)]
  · linarith [edge z hp i e]

def lowA (t : ℕ) := budget t + 2 * loss t
def highA (t : ℕ) := budget t - 2 * loss t

variable {F : Counts} {t : ℕ}

lemma Done.lower_phi (d : Done n F) (ht : 4 ≤ t)
    (p : Scale n (lowA t) (bLo t) R) (x : X) (hx : rad x < R) :
    lowA t * (R-rad x)^2 ≤ W t F x + 18 * lowA t := by
  have h := cmp (finite_ball R) (phi n (lowA t) (-1) (bLo t) R)
    (W t F) (18*lowA t) (by
      intro y _
      rw [phi_lap]
      apply lt_of_lt_of_le (d.W_le t y)
      have hm := mul_le_mul_of_nonneg_left (lap_lo ht y) (Nat.cast_nonneg (α := ℝ) n)
      unfold lowA source
      by_cases e : rad y ≤ t <;> simp only [e, if_true, if_false] at hm ⊢ <;> linarith) (by
      intro y hy i hn
      have hr : R ≤ rad (y+dir i) := le_of_not_gt hn
      have h₁ : R-1 ≤ rad (y+dir i) := by linarith
      have h₂ : rad (y+dir i) ≤ R+1 := by linarith [rad_step y i]
      exact (sub_le_self _ (d.W_nn _ _)).trans
        (p.shell le_rfl (by norm_num) _ h₁ h₂)) x hx
  linarith [p.depth x hx.le]

lemma Done.upper_phi (d : Done n F)
    (p : Scale n (highA t) (bHi t) R) {C : ℝ}
    (bd : ∀ y, ¬full t F y → W t F y ≤ C) (x : X) :
    W t F x ≤ phi n (highA t) 2 (bHi t) R x + C := by
  by_cases hx : full t F x
  · have h := cmp (full_finite d t) (W t F) (phi n (highA t) 2 (bHi t) R) C (by
      intro y hy
      rw [phi_lap]
      apply lt_of_le_of_lt _ (d.W_ge t y hy)
      have hm := mul_le_mul_of_nonneg_left (lap_hi t y) (Nat.cast_nonneg (α := ℝ) n)
      unfold highA source
      by_cases e : rad y ≤ t <;> simp only [e, if_true, if_false] at hm ⊢ <;> linarith) (by
      intro _ _ _ hn
      exact (sub_le_self _ (p.nonneg _ _)).trans (bd _ hn)) x hx
    linarith
  · linarith [bd x hx, p.nonneg 2 x]

lemma Done.outer (d : Done n F) (p : Scale n (highA t) (bHi t) R) {C : ℝ}
    (hc : 0 ≤ C) (bd : ∀ y, ¬full t F y → W t F y ≤ C) (x : X) (hx : 0 < F x) :
    rad x ≤ R + (1+2*(18*highA t+C)) := by
  have ha := p.apos
  by_cases hh : rad x < R
  · linarith
  let P (z : X) := 0 < F z ∧ R ≤ rad z
  have hf : {z | P z}.Finite := d.run.finite.subset fun _ h => h.1
  have mem (z : X) : z ∈ hf.toFinset ↔ P z := hf.mem_toFinset
  let f (z : X) := rad z + 2*(turns F z : ℝ)
  have mx := (mem x).mpr ⟨hx,le_of_not_gt hh⟩
  obtain ⟨z,hz,hm⟩ := hf.toFinset.exists_max_image f ⟨x,mx⟩
  obtain ⟨hp,hr⟩ := (mem z).mp hz
  have hu : rad z ≤ R+1 := by
    by_contra! e
    have hne : z ≠ 0 := by
      rintro rfl
      rw [rad_zero] at e
      linarith [p.large]
    obtain ⟨i,hi⟩ := d.growth z hp hne
    have hi' : (turns F z : ℝ) + 1 ≤ (turns F (z+dir i) : ℝ) := by
      exact_mod_cast (show turns F z + 1 ≤ turns F (z+dir i) by omega)
    have neigh := rad_step' z i
    have mp : P (z+dir i) := by
      refine ⟨?_,by linarith⟩
      have := d.run.turns_nn z
      unfold turns at hi this
      omega
    have h := hm _ ((mem _).mpr mp)
    unfold f at h
    linarith
  have hq := (d.turns_le t z).trans (d.upper_phi p bd z)
  have hs := p.shell (a := 2) (by norm_num) le_rfl z (by linarith) hu
  have hit := hm _ mx
  unfold f at hit
  linarith [Int.cast_nonneg (R := ℝ) (d.run.turns_nn x)]

/-- The additive constant depends only on the averaging radius. -/
theorem compare_radii (t : ℕ) (ht : 4 ≤ t) (hl : 0 < lowA t) (hu : 0 < highA t) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n F, Done n F → ∀ L R,
      Scale n (lowA t) (bLo t) L → Scale n (highA t) (bHi t) R →
      ∀ x, (rad x < L-D → 0 < turns F x) ∧ (0 < F x → rad x ≤ R+D) := by
  obtain ⟨C,hc,bd⟩ := small_window t
  let D := C / lowA t + 19 + (1+2*(18*highA t+C))
  have hp : 0 ≤ C/lowA t := by positivity
  have hd : 1 ≤ D := by unfold D; linarith
  refine ⟨D,by linarith,?_⟩
  intro n F d L R p q x
  constructor
  · intro h
    by_contra! hn
    have miss : ¬full t F x := by
      intro hey
      have := hey 0 (zero_mem t)
      rw [add_zero] at this
      omega
    have cmp := d.lower_phi ht p x (by linarith)
    have h0 := bd _ _ d x miss
    have h1 : C / lowA t < (L-rad x)^2 - 18 := by
      have h2 : C / lowA t + 19 < L-rad x := by unfold D at h; linarith
      nlinarith
    have := (div_lt_iff₀ hl).mp h1
    nlinarith
  · intro h
    have := d.outer q hc (bd _ _ d) x h
    unfold D
    linarith

end Sphere
