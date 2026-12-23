import Sphere.Barrier

/-!
# Collapse of the interval of possible radii
Only a lower bound on the lattice point count is needed for sphericity.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace Sphere

def root (n : ℕ) : ℝ := √(√(n:ℝ))

lemma root_nn (n : ℕ) : 0 ≤ root n := Real.sqrt_nonneg _

lemma root_pos {n : ℕ} (hn : 0 < n) : 0 < root n := by unfold root; positivity

@[simp] lemma root_pow (n : ℕ) : root n ^ 4 = n := by
  rw [show 4 = 2*2 by rfl, pow_mul, root, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]

lemma root_mono {m n : ℕ} (h : m ≤ n) : root m ≤ root n :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast h))

lemma root_mul (m n : ℕ) : root (m*n) = root m * root n := by
  simp only [root, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m),
    Real.sqrt_mul (Real.sqrt_nonneg _)]

lemma root_succ (n : ℕ) : root (n+1) ≤ root n + 1 := by
  have h := root_nn n
  apply (pow_le_pow_iff_left₀ (root_nn (n+1)) (by linarith) (by decide : 4 ≠ 0)).mp
  rw [root_pow]
  push_cast
  nlinarith [root_pow n, pow_nonneg h 3, sq_nonneg (root n)]

lemma root_big (M : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, M < root n := by
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (M^4)
  refine ⟨n₀, ?_⟩
  intro n hn
  apply lt_of_lt_of_le _ (root_mono hn)
  by_cases h : 0 ≤ M
  · apply (pow_lt_pow_iff_left₀ h (root_nn _) (by decide : 4 ≠ 0)).mp
    rwa [root_pow]
  · linarith [root_nn n₀]

def coef (A b : ℝ) := √(√(b^2/A))

lemma coef_pos {A b : ℝ} (h : 0 < A) (hp : 0 < b) : 0 < coef A b := by
  unfold coef
  positivity

lemma coef_eq {A : ℝ} (h : 0 < A) (b : ℝ) : (coef A b)^4 * A = b^2 := by
  rw [show 4 = 2*2 by rfl, pow_mul, coef, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), div_mul_cancel₀ _ h.ne']

lemma scale_big {A b : ℝ} (h : 0 < A) (hp : 0 < b) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Scale n A b (coef A b * root n) := by
  obtain ⟨n₀,hn₀⟩ := root_big ((4+4*b)/coef A b)
  refine ⟨n₀, ?_⟩
  intro n hn
  have he := (div_lt_iff₀ (coef_pos h hp)).mp (hn₀ n hn)
  rw [mul_comm (root n)] at he
  refine ⟨h,hp,by linarith,?_,?_⟩
  · nlinarith [sq_nonneg (coef A b * root n - 1)]
  · rw [mul_pow, root_pow, ← mul_assoc, mul_comm A, coef_eq h, mul_comm]

private lemma numeric {t : ℕ} (ht : 10 ≤ t) (hc : (t:ℝ)^4 ≤ (ball t).card) :
    0 < lowA t ∧ 0 < highA t ∧ bLo t ^ 2 ≤ lowA t ∧
    (t:ℝ) * lowA t ≤ (t+10:ℝ)*highA t ∧ (t:ℝ) * bHi t ≤ (t+10:ℝ)*bLo t := by
  have h : 10 ≤ (t:ℝ) := by exact_mod_cast ht
  have hd : loss t ≤ 216*(t:ℝ)^3 := by
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(t:ℝ)+1)
      (by linarith : 2*(t:ℝ)+1 ≤ 3*(t:ℝ)) 3
    unfold loss
    linarith
  have ht3 := mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg t) 3)
  have l : 200*(t:ℝ)^4 ≤ lowA t := by
    unfold lowA budget
    linarith [loss_pos t]
  have u : 100*(t:ℝ)^4 ≤ highA t := by
    unfold highA budget
    linarith [show 0 ≤ (t:ℝ)^3 by positivity]
  have th : 0 < (t:ℝ)^4 := pow_pos (by linarith) _
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · have he : bLo t ≤ (t:ℝ)^2 := by unfold bLo; linarith
    have he' := pow_le_pow_left₀ (bLo_pos (by omega : 4 ≤ t)).le he 2
    linarith
  · have he := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg t)
    unfold highA at u
    unfold lowA highA
    linarith
  · unfold bLo bHi
    nlinarith

private lemma ratio {L H b c r : ℝ} (hL : 0 < L) (hH : 0 < H)
    (hb : 0 < b) (hc : 0 < c) (hr : 1 ≤ r) (p : L ≤ r*H) (q : c ≤ r*b) :
    coef H c ≤ r * coef L b := by
  have hr' : 0 < r := by linarith
  have h₁ := coef_pos hL hb
  have h₂ := coef_pos hH hc
  apply (pow_le_pow_iff_left₀ h₂.le (by positivity) (by decide : 4 ≠ 0)).mp
  apply le_of_mul_le_mul_right _ hH
  rw [coef_eq hH, mul_pow]
  calc
    c^2 ≤ (r*b)^2 := pow_le_pow_left₀ hc.le q 2
    _ = r^2 * (coef L b)^4 * L := by rw [mul_assoc, coef_eq hL, mul_pow]
    _ ≤ r^2 * (coef L b)^4 * (r*H) := by gcongr
    _ = r^3 * (coef L b)^4 * H := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hH.le
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (by decide)) (by positivity)

def PairBound (l u : ℝ) : Prop :=
  0 < l ∧ 0 < u ∧ ∃ D : ℝ, 0 ≤ D ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ F, Done n F →
    ∀ x, (rad x < l * root n - D → 0 < turns F x) ∧ (0 < F x → rad x ≤ u * root n + D)

private lemma narrow (ε : ℝ) (hε : 0 < ε) : ∃ l u, PairBound l u ∧ u-l < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (10/ε+10)
  have hm' : 10 < (m:ℝ) := by linarith [show 0 < 10/ε by positivity]
  have hm1 : 10 < m := by exact_mod_cast hm'
  let t := 2*m
  have ht : 10 ≤ t := by unfold t; omega
  have ht' : (10:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0:ℝ) < t := by linarith
  have hc : (t:ℝ)^4 ≤ (ball t).card := by
    have h := card_le_card (cube_ball m)
    rw [card_cube] at h
    have h' : t^4 ≤ (ball t).card := (Nat.pow_le_pow_left (by unfold t; omega) 4).trans h
    exact_mod_cast h'
  obtain ⟨hl,hu,hl1,ha,hb⟩ := numeric ht hc
  have ht4 : 4 ≤ t := by omega
  have lp := bLo_pos ht4
  have up := bHi_pos t
  let l := coef (lowA t) (bLo t)
  let u := coef (highA t) (bHi t)
  have lpos := coef_pos hl lp
  have upos := coef_pos hu up
  refine ⟨l,u,⟨lpos,upos,?_⟩,?_⟩
  · obtain ⟨D,hD,comp⟩ := compare_radii t ht4 hl hu
    obtain ⟨n₁,hh⟩ := scale_big hl lp
    obtain ⟨n₂,hi⟩ := scale_big hu up
    refine ⟨D,hD,max n₁ n₂,?_⟩
    intro n hn F d
    exact comp n F d _ _ (hh n (by omega)) (hi n (by omega))
  · have hone : l ≤ 1 := by
      apply (pow_le_pow_iff_left₀ lpos.le zero_le_one (by decide : 4 ≠ 0)).mp
      apply le_of_mul_le_mul_right _ hl
      rw [coef_eq hl, one_pow, one_mul]
      exact hl1
    have factor : u ≤ ((t+10:ℝ)/t) * l := by
      apply ratio hl hu lp up
      · rw [le_div_iff₀ ht0]
        linarith
      · rw [div_mul_eq_mul_div, le_div_iff₀ ht0]
        linarith
      · rw [div_mul_eq_mul_div, le_div_iff₀ ht0]
        linarith
    have step : (10:ℝ)/t < ε := by
      rw [div_lt_iff₀ ht0, mul_comm, ← div_lt_iff₀ hε]
      unfold t
      push_cast
      linarith
    rw [show (t+10:ℝ)/t = 1+10/t by field_simp] at factor
    nlinarith [mul_nonneg (le_of_lt (by positivity : (0:ℝ) < 10/t)) (sub_nonneg.mpr hone)]

lemma radial_point {a : ℝ} (ha : 0 ≤ a) : ∃ x : X, a < rad x ∧ rad x ≤ a+1 := by
  let j := ⌊a⌋₊+1
  let x : X := fun i => if i = 0 then j else 0
  have eq : rad x = j := by
    simp [rad, sq, x, Real.sqrt_sq (Nat.cast_nonneg _)]
  refine ⟨x, ?_⟩
  rw [eq]
  unfold j
  push_cast
  exact ⟨Nat.lt_floor_add_one a,by linarith [Nat.floor_le ha]⟩

lemma PairBound.ordered {l u l' u' : ℝ} (p : PairBound l u) (q : PairBound l' u') :
    l ≤ u' := by
  obtain ⟨_,_,D,_,n₁,h₁⟩ := p
  obtain ⟨_,hu,E,hE,n₂,h₂⟩ := q
  by_contra! e
  obtain ⟨n₃,h₃⟩ := root_big ((1+D+E)/(l-u'))
  let n := n₁+n₂+n₃
  have gap := (div_lt_iff₀ (sub_pos.mpr e)).mp (h₃ n (by unfold n; omega))
  obtain ⟨F,d⟩ := done_exists n
  obtain ⟨x,hx,hy⟩ := radial_point (add_nonneg (mul_nonneg hu.le (root_nn n)) hE)
  have f := (h₁ n (by unfold n; omega) F d x).1 (by nlinarith)
  have hf : 0 < F x := by unfold turns at f; omega
  exact hx.not_ge ((h₂ n (by unfold n; omega) F d x).2 hf)

/-- The same positive constant works for all terminal legal runs. -/
theorem rotor_limit :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ F, Done n F →
      ∀ x, (rad x < (c-ε) * root n → 0 < turns F x) ∧
        (0 < F x → rad x < (c+ε)*root n) := by
  let S := {l | ∃ u, PairBound l u}
  obtain ⟨l₀,u₀,p₀,_⟩ := narrow 1 one_pos
  have h₀ : l₀ ∈ S := ⟨u₀,p₀⟩
  have upper {l u : ℝ} (p : PairBound l u) : u ∈ upperBounds S := by
    rintro _ ⟨_,q⟩
    exact q.ordered p
  let c := sSup S
  have lower (l : ℝ) (hl : l ∈ S) : l ≤ c := le_csSup ⟨u₀,upper p₀⟩ hl
  refine ⟨c,p₀.1.trans_le (lower _ h₀),?_⟩
  intro ε hε
  obtain ⟨l,u,p,w⟩ := narrow (ε/2) (by linarith)
  have a := lower l ⟨u,p⟩
  have b : c ≤ u := csSup_le ⟨_,h₀⟩ (upper p)
  obtain ⟨_,_,D,_,n₀,h⟩ := p
  obtain ⟨n₁,h₁⟩ := root_big (D/(ε/2))
  refine ⟨max n₀ n₁, ?_⟩
  intro n hn F d x
  have hx := h n (by omega) F d x
  have he := (div_lt_iff₀ (by linarith : (0:ℝ) < ε/2)).mp (h₁ n (by omega))
  have hn' := root_nn n
  constructor
  · intro hr
    apply hx.1
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : c-l ≤ ε/2) hn']
  · intro hp
    nlinarith [hx.2 hp, mul_le_mul_of_nonneg_right (by linarith : u-c ≤ ε/2) hn']

end Sphere
