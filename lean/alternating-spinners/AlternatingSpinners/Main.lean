import Mathlib

/-!
# Alternating spinner sandpiles

For HV and AB, the disk inclusions and annular upper bound cannot hold
together at large scales, even with arbitrary initial letters and finite
legal firing histories. The half-plane comparison uses even firing counts
and draws on N. Kalinin, arXiv:2611.38060, §2.
-/

set_option autoImplicit false
noncomputable section
namespace Alternating

inductive Menu where
  | HV
  | AB

/-- True means the first letter is H in HV or A in AB. -/
abbrev Phase := ℤ → ℤ → Bool
abbrev Counts := ℤ → ℤ → ℤ

def price : Menu → ℤ
  | .HV => 2
  | .AB => 4

/-- Number of uses of a given letter in an alternating prefix of length k. -/
def sent (first : Bool) (k : ℤ) : ℤ :=
  if first then (k + 1) / 2 else k / 2

def horizontal (p : Phase) (k : Counts) (x y : ℤ) : ℤ :=
  sent (p (x-1) y) (k (x-1) y) + sent (p (x+1) y) (k (x+1) y)

def vertical (p : Phase) (k : Counts) (x y : ℤ) : ℤ :=
  sent (p x (y-1)) (k x (y-1)) + sent (p x (y+1)) (k x (y+1))

def flip (p : Phase) : Phase := fun x y => !(p x y)

def incoming (m : Menu) (p : Phase) (k : Counts) (x y : ℤ) : ℤ :=
  match m with
  | .HV => horizontal p k x y + vertical (flip p) k x y
  | .AB => horizontal p k x y + vertical p k x y +
      horizontal (flip p) k x (y-1) + horizontal (flip p) k x (y+1)

def source (n : ℕ) (x y : ℤ) : ℤ :=
  if x = 0 ∧ y = 0 then (n : ℤ) else 0

def bump (k : Counts) (a b : ℤ) : Counts :=
  fun x y => k x y + if x = a ∧ y = b then 1 else 0

/-- Exactly the legal finite firing histories from n chips at the origin.
The cost per letter is fixed within each of these two menus. -/
inductive Reach (m : Menu) (p : Phase) (n : ℕ) : Counts → Prop where
  | start : Reach m p n (fun _ _ => 0)
  | fire (k : Counts) (x y : ℤ) (prev : Reach m p n k)
      (legal : price m * (k x y + 1) ≤ source n x y + incoming m p k x y) :
      Reach m p n (bump k x y)

def cap (X x : ℤ) : ℤ := (X - x) * (X - x + 1)

lemma cap_nonneg (X x : ℤ) : 0 ≤ cap X x := by
  unfold cap
  by_cases h : x ≤ X
  · exact mul_nonneg (by omega) (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

lemma cap_even (X x : ℤ) : ∃ a : ℤ, cap X x = 2*a := by
  let t := X - x
  change ∃ a : ℤ, t * (t + 1) = 2*a
  rcases (show t = 2*(t/2) ∨ t + 1 = 2*((t+1)/2) by omega) with h | h
  · exact ⟨(t/2)*(t+1), by rw [← mul_assoc, ← h]⟩
  · exact ⟨((t+1)/2)*t, by rw [← mul_assoc, ← h, mul_comm]⟩

lemma sent_bound (f : Bool) {k X x : ℤ} (hk : k ≤ cap X x) :
    2 * sent f k ≤ cap X x := by
  obtain ⟨a,ha⟩ := cap_even X x
  unfold sent
  split <;> omega

lemma horizontal_bound (p : Phase) {k : Counts} {j X x : ℤ}
    (h : ∀ i y : ℤ, j ≤ i → k i y ≤ cap X i) (hx : j < x) (y : ℤ) :
    horizontal p k x y ≤ cap X x + 1 := by
  have l := sent_bound (p (x-1) y) (h (x-1) y (by omega))
  have r := sent_bound (p (x+1) y) (h (x+1) y (by omega))
  have e : cap X (x-1) + cap X (x+1) = 2 * cap X x + 2 := by
    unfold cap
    ring
  unfold horizontal
  omega

lemma vertical_bound (p : Phase) {k : Counts} {j X x : ℤ}
    (h : ∀ i y : ℤ, j ≤ i → k i y ≤ cap X i) (hx : j < x) (y : ℤ) :
    vertical p k x y ≤ cap X x := by
  have l := sent_bound (p x (y-1)) (h x (y-1) hx.le)
  have r := sent_bound (p x (y+1)) (h x (y+1) hx.le)
  unfold vertical
  omega

lemma below_cost (m : Menu) (p : Phase) (n : ℕ) {k : Counts} {j X x : ℤ}
    (hj : 0 < j) (h : ∀ i y : ℤ, j ≤ i → k i y ≤ cap X i)
    (hx : j < x) (y : ℤ) :
    source n x y + incoming m p k x y < price m * (cap X x + 1) := by
  have hz : source n x y = 0 := by
    unfold source
    exact if_neg (by omega)
  have h₁ := horizontal_bound p h hx y
  have h₂ := vertical_bound (flip p) h hx y
  have h₃ := vertical_bound p h hx y
  have h₄ := horizontal_bound (flip p) h hx (y-1)
  have h₅ := horizontal_bound (flip p) h hx (y+1)
  rw [hz]
  cases m <;> simp only [incoming, price] <;> omega

/-- A bound on column j suffices to stop a legal history at column X. -/
theorem half_plane {m : Menu} {p : Phase} {n : ℕ} {k : Counts}
    (r : Reach m p n k) {j X : ℤ} (hj : 0 < j) :
    (∀ y : ℤ, k j y ≤ cap X j) → ∀ i y : ℤ, j ≤ i → k i y ≤ cap X i := by
  induction r with
  | start =>
      intro _ i y _
      exact cap_nonneg X i
  | fire k x y _ legal ih =>
      intro col
      have prev : ∀ b : ℤ, k j b ≤ cap X j := by
        intro b
        refine le_trans ?_ (col b)
        unfold bump
        split <;> omega
      have old := ih prev
      intro i b hi
      rcases hi.eq_or_lt with e | lt
      · subst i
        exact col b
      by_cases atSite : i = x ∧ b = y
      · obtain ⟨hix,hby⟩ := atSite
        subst x
        subst y
        have h1 := below_cost m p n hj old lt b
        have hp : 0 < price m := by cases m <;> decide
        have h2 : k i b + 1 < cap X i + 1 :=
          lt_of_mul_lt_mul_left (lt_of_le_of_lt legal h1) hp.le
        rw [show bump k i b i b = k i b + 1 by simp [bump]]
        omega
      · simpa only [bump, if_neg atSite, add_zero] using old i b lt.le

theorem column {m : Menu} {p : Phase} {n : ℕ} {k : Counts}
    (r : Reach m p n k) {j X : ℤ} (hj : 0 < j) (hX : j ≤ X)
    (hit : 0 < k X 0) : ∃ y : ℤ, cap X j < k j y := by
  by_contra! h
  have stop := half_plane r hj h X 0 hX
  simp [cap] at stop
  exact (not_lt_of_ge stop) hit

/-- The maximum stable height is also the coefficient of either pure
second derivative per full cycle, for HV and AB. -/
def weight : Menu → ℝ
  | .HV => 1
  | .AB => 3

/-- Euclidean radius at scale s. -/
def rad (s : ℝ) (x y : ℤ) : ℝ := √((x : ℝ)^2 + (y : ℝ)^2) / s

/-- The predicted firing profile as a function of Euclidean distance t.
R is the physical radius and g is density divided by weight.  In the proposed
theorem π R² ρ = 1.  We allow even an arbitrary positive radius. -/
def profile (R g t : ℝ) : ℝ :=
  if t < R then g * (R^2 * Real.log (R/t) + (t^2 - R^2)/2) else 0

/-- A sharp enough bound close to the edge. -/
lemma profile_bound {R g a t : ℝ} (hg : 0 < g) (ha : 0 < a) (haR : a < R)
    (hat : a ≤ t) : profile R g t ≤ g * R / a * (R-a)^2 := by
  have ht := ha.trans_le hat
  have hR := ha.trans haR
  unfold profile
  split
  next htR =>
    have hq : 1 ≤ R/t := (one_le_div ht).2 htR.le
    have hl := Real.self_le_sinh_iff.mpr (Real.log_nonneg hq)
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (div_pos hR ht), inv_div] at hl
    have he : R^2 * ((R/t - t/R)/2) + (t^2 - R^2)/2 =
        (R+t)/(2*t) * (R-t)^2 := by
      field_simp <;> ring
    have hsq : (R-t)^2 ≤ (R-a)^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr htR.le) (by linarith) 2
    have hc : (R+t)/(2*t) ≤ R/a := by
      apply (div_le_div_iff₀ (by positivity) ha).mpr
      nlinarith [mul_le_mul_of_nonneg_left hat hR.le,
        mul_le_mul_of_nonneg_right htR.le ha.le]
    calc
      _ ≤ g * (R^2 * ((R/t - t/R)/2) + (t^2 - R^2)/2) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hl (sq_nonneg R)) le_rfl) hg.le
      _ = g * ((R+t)/(2*t) * (R-t)^2) := by rw [he]
      _ ≤ g * (R/a * (R-a)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hc hsq
          (sq_nonneg _) (div_pos hR ha).le) hg.le
      _ = _ := by ring
  next => positivity

/-- Select fixed radii and a margin.  At scale s, use the columns just
above a*s and just below b*s. -/
lemma choose_gap {R g : ℝ} (hR : 0 < R) (hg : 0 < g) (hg1 : g < 1) :
    ∃ a b d ε : ℝ, 0 < a ∧ a < R ∧ 0 < d ∧ 0 < ε ∧
      a+d < b ∧ b < R-ε ∧ g * R / a * (R-a)^2 + ε < d^2 := by
  obtain ⟨a,ha₀,ha⟩ := exists_between (show g * R < R by nlinarith)
  have hap : 0 < a := (mul_pos hg hR).trans ha₀
  let C := g * R / a * (R-a)^2
  have hC : 0 ≤ C := by unfold C; positivity
  have hCl : C < (R-a)^2 := by
    exact mul_lt_of_lt_one_left (pow_pos (sub_pos.mpr ha) 2)
      ((div_lt_one hap).mpr ha₀)
  have hs : √C < R-a := by
    by_contra! h
    have he := pow_le_pow_left₀ (sub_pos.mpr ha).le h 2
    rw [Real.sq_sqrt hC] at he
    exact (not_le_of_gt hCl) he
  obtain ⟨d,hd₀,hd⟩ := exists_between hs
  have hdp := (Real.sqrt_nonneg C).trans_lt hd₀
  have hCd : C < d^2 := by
    have he := pow_lt_pow_left₀ hd₀ (Real.sqrt_nonneg C) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt hC] at he
  obtain ⟨b,hb₀,hb⟩ := exists_between (show a + d < R by linarith)
  obtain ⟨ε,hε,hε'⟩ := exists_between (lt_min (sub_pos.mpr hb) (sub_pos.mpr hCd))
  obtain ⟨hε₁,hε₂⟩ := lt_min_iff.mp hε'
  exact ⟨a,b,d,ε,hap,ha,hdp,hε,hb₀,by linarith,show C + ε < d^2 by linarith⟩

lemma rad_lower {s a : ℝ} (hs : 0 < s) {j : ℤ} (hj : a*s ≤ (j : ℝ)) (y : ℤ) :
    a ≤ rad s j y := by
  unfold rad
  apply (le_div_iff₀ hs).mpr
  apply hj.trans
  exact (le_abs_self _).trans (by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

lemma rad_axis (s : ℝ) {X : ℤ} (hx : 0 ≤ X) : rad s X 0 = (X : ℝ)/s := by
  have hx' : 0 ≤ (X : ℝ) := by exact_mod_cast hx
  simp [rad, Real.sqrt_sq hx']

/-- The only parts of the proposed asymptotics used at one scale.
The third clause is one-sided, only on an annulus of fixed inner radius a.
It follows from locally uniform convergence away from zero by testing at
the scaled lattice sites. -/
def Fits (k : Counts) (s R g a ε : ℝ) : Prop :=
  (∀ x y : ℤ, rad s x y < R - ε → 0 < k x y) ∧
  (∀ x y : ℤ, 0 < k x y → rad s x y ≤ R + ε) ∧
  (∀ x y : ℤ, a ≤ rad s x y → rad s x y ≤ R + ε →
    (k x y : ℝ) / s^2 ≤ profile R g (rad s x y) + ε)

lemma gap_columns {a b d s : ℝ} (ha : 0 < a) (hd : 0 < d) (hab : a+d < b)
    (hs : 2/(b-(a+d)) < s) :
    ∃ j X : ℤ, 0 < j ∧ j ≤ X ∧ a*s ≤ (j : ℝ) ∧ (X : ℝ) ≤ b*s ∧
      d^2 * s^2 ≤ (cap X j : ℝ) := by
  have hgap := sub_pos.mpr hab
  have hss := (div_lt_iff₀ hgap).mp hs
  have hsp : 0 < s := lt_trans (div_pos (by norm_num) hgap) hs
  let j : ℤ := ⌊a*s⌋ + 1
  let X : ℤ := ⌊b*s⌋
  have hj₁ : a*s < (j : ℝ) := by
    simpa only [j, Int.cast_add, Int.cast_one] using Int.lt_floor_add_one (a*s)
  have hj₂ : (j : ℝ) ≤ a*s+1 := by
    unfold j
    push_cast
    linarith [Int.floor_le (a*s)]
  have hX₁ : b*s < (X : ℝ)+1 := Int.lt_floor_add_one (b*s)
  have hX₂ : (X : ℝ) ≤ b*s := Int.floor_le (b*s)
  have hds : 0 < d*s := mul_pos hd hsp
  have hdiff : d*s ≤ (X : ℝ)-j := by linarith
  have hj : 0 < j := by exact_mod_cast ((mul_pos ha hsp).trans hj₁)
  have hjX : j ≤ X := by exact_mod_cast (show (j : ℝ) ≤ X by linarith)
  refine ⟨j,X,hj,hjX,hj₁.le,hX₂,?_⟩
  unfold cap
  push_cast
  rw [← mul_pow]
  nlinarith [pow_le_pow_left₀ hds.le hdiff 2]

/-- Uniform separation at every large scale.  Even arbitrary finite prefixes,
size-dependent phases and arbitrary input sizes cannot meet the three bounds. -/
theorem separation (m : Menu) (R ρ : ℝ) (hR : 0 < R) (hρ : 0 < ρ)
    (hρ₁ : ρ < weight m) :
    ∃ a ε S : ℝ, 0 < a ∧ a < R ∧ 0 < ε ∧ 0 < S ∧
      ∀ s : ℝ, S < s → ∀ (p : Phase) (n : ℕ) (k : Counts), Reach m p n k →
        ¬ Fits k s R (ρ / weight m) a ε := by
  let g := ρ / weight m
  have hw : 0 < weight m := hρ.trans hρ₁
  have hg : 0 < g := div_pos hρ hw
  have hg1 : g < 1 := (div_lt_one hw).mpr hρ₁
  obtain ⟨a,b,d,ε,ha,haR,hd,hε,hab,hb,hprof⟩ := choose_gap hR hg hg1
  have hS : 0 < 2/(b-(a+d)) := div_pos (by norm_num) (sub_pos.mpr hab)
  refine ⟨a,ε,2/(b-(a+d)),ha,haR,hε,hS,?_⟩
  intro s hs p n k r fit
  have hsp := hS.trans hs
  obtain ⟨j,X,hj,hjX,hja,hXb,hcap⟩ := gap_columns ha hd hab hs
  have haxis : rad s X 0 < R - ε := by
    rw [rad_axis s (hj.le.trans hjX)]
    exact lt_of_le_of_lt ((div_le_iff₀ hsp).mpr hXb) hb
  obtain ⟨y,hy⟩ := column r hj hjX (fit.1 X 0 haxis)
  have hypos := lt_of_le_of_lt (cap_nonneg X j) hy
  have hmin := rad_lower hsp hja y
  have hmax := fit.2.1 j y hypos
  have hupper := fit.2.2 j y hmin hmax
  have hsmall : (k j y : ℝ) / s^2 < d^2 :=
    lt_of_le_of_lt hupper (lt_of_le_of_lt
      (add_le_add (profile_bound hg ha haR hmin) le_rfl) hprof)
  have hy' : (cap X j : ℝ) < k j y := by exact_mod_cast hy
  exact (not_lt_of_ge (hcap.trans hy'.le)) ((div_lt_iff₀ (pow_pos hsp 2)).mp hsmall)

/-- A necessary consequence of the proposed point theorem, even along a
subsequence.  The quantifier over the phase field is inside the choice of
size.  In particular this is necessary both for prescribed phases and for
a successful sample of the stationary phases. -/
def Proposed (m : Menu) (R ρ : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → a < R → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∃ (p : Phase) (k : Counts), Reach m p n k ∧
      Fits k (√(n : ℝ)) R (ρ / weight m) a ε

theorem no_extension (m : Menu) :
    ¬ ∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧ ρ < weight m ∧ Proposed m R ρ := by
  rintro ⟨R,ρ,hR,hρ,hρ₁,claim⟩
  obtain ⟨a,ε,S,ha,haR,hε,hS,fail⟩ := separation m R ρ hR hρ hρ₁
  obtain ⟨N,hN⟩ := exists_nat_gt (S^2)
  obtain ⟨n,hn,p,k,r,fit⟩ := claim a ha haR ε hε N
  have hbig : S^2 < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hs : S < √(n : ℝ) := by
    by_contra! h
    have he := pow_le_pow_left₀ (Real.sqrt_nonneg (n : ℝ)) h 2
    rw [Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ))] at he
    exact (not_le_of_gt hbig) he
  exact fail _ hs p n k r fit

theorem HV :
    ¬ ∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧ ρ < 1 ∧ Proposed .HV R ρ :=
  no_extension .HV

theorem AB :
    ¬ ∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧ ρ < 3 ∧ Proposed .AB R ρ :=
  no_extension .AB

end Alternating
