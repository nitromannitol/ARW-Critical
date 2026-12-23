import Square.Cut
import Square.Boundary

/-!
A cone of aperture proportional to σ localizes the active sites of both pieces.
-/

noncomputable section
namespace Square

variable [D : Parameters] {g v : Height} {x k l o : Site} {d T : ℝ}

lemma Dom.small (h : Dom g v) (hg : Shape g) : Small v := by
  obtain ⟨m,C,hm,hC⟩ := hg.small
  refine ⟨min m 1,|C|,lt_min hm zero_lt_one,fun x => ?_⟩
  rcases le_max_iff.mp (h x).2 with he | he
  · have hv : (v x:ℝ) ≤ g x := by exact_mod_cast he
    linarith only [hv,hC x,le_abs_self C,
      mul_le_mul_of_nonneg_right (min_le_left m 1) (r2_nn (pt x))]
  · have hv : (v x:ℝ) ≤ 0 := by exact_mod_cast he
    linarith only [hv,abs_nonneg C,
      mul_le_mul_of_nonneg_right (min_le_right m 1) (r2_nn (pt x))]

lemma Dom.upper (h : Dom g v) (hg : Shape g) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x : Site,
      2*M * (v x:ℝ) ≤ s x ^2 + δ * (s x ^2 + (x.2:ℝ)^2) + C := by
  obtain ⟨C,hC⟩ := hg.bound δ hδ
  refine ⟨|C|,fun x => ?_⟩
  rcases le_max_iff.mp (h x).2 with he | he
  · have hv : (v x:ℝ) ≤ g x := by exact_mod_cast he
    linarith only [(abs_le.mp (hC x)).2,le_abs_self C,mul_le_mul_of_nonneg_left hv M_pos.le]
  · have hv : (v x:ℝ) ≤ 0 := by exact_mod_cast he
    exact le_trans (by linarith only [mul_nonpos_of_nonneg_of_nonpos M_pos.le hv] : 2*M * (v x:ℝ) ≤ 0) (by positivity)

lemma distance_cost (x : Site) (y : Point) :
    (1+σ)*(s x - S y)^2 + σ*((x.2:ℝ) - y.2)^2 ≤ M * r2 (pt x - y) := by
  have h := S_sq (pt x - y)
  rw [S_sub] at h
  change (s x - S y)^2 ≤ _ at h
  have hy : ((x.2:ℝ) - y.2)^2 ≤ r2 (pt x - y) := by
    simp [r2]
    exact sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_left h (by have := σ_pos; positivity : 0 ≤ 1+σ),
    mul_le_mul_of_nonneg_left hy σ_pos.le, mul_le_mul_of_nonneg_right σ_gap (r2_nn (pt x-y))]

lemma Dom.at_max (h : Dom g v) {y : Point} (hx : Active v y x) :
    -M/2 ≤ 2*M * (v x:ℝ) - M * r2 (pt x - y) := by
  let z : Site := (round y.1,round y.2)
  have hz := hx z
  rw [term_dist,term_dist] at hz
  have hb (r : ℝ) : ((round r:ℝ) - r)^2 ≤ (1/2:ℝ)^2 := by
    rw [sq_le_sq,abs_sub_comm,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact abs_sub_round r
  have hq : r2 (pt z - y) ≤ 1/2 := by
    simp [r2,z]
    linarith [hb y.1,hb y.2]
  have hv : 0 ≤ (v z:ℝ) := by exact_mod_cast (h z).1
  have he : -(1/2:ℝ) ≤ 2*(v x:ℝ) - r2 (pt x - y) := by linarith
  linarith only [mul_le_mul_of_nonneg_left he M_pos.le]

def Cone (T : ℝ) (y : Point) : Prop := T ≤ y.2 ∧ 20 * |S y| ≤ σ*y.2

lemma Cone.segment {a b : Point} (h : Cone T a) (h' : Cone T b)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) : Cone T (a+r • (b-a)) := by
  have he : S (a+r • (b-a)) = (1-r)*S a + r*S b := by
    simp [S]; ring
  have hm : (a+r • (b-a)).2 = (1-r)*a.2+r*b.2 := by
    simp; ring
  unfold Cone
  rw [he,hm]
  have h₀ : 0 ≤ 1-r := by linarith
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h.1 h₀, mul_le_mul_of_nonneg_left h'.1 hr.le]
  · have hsum := abs_add_le ((1-r)*S a) (r*S b)
    rw [abs_mul,abs_mul,abs_of_nonneg h₀,abs_of_pos hr] at hsum
    linarith only [hsum,mul_le_mul_of_nonneg_left h.2 h₀, mul_le_mul_of_nonneg_left h'.2 hr.le]

omit D in
lemma far_below {u t : ℝ} (ht : 0 ≤ t) (hu : 2*u ≤ t) :
    t^2/4 ≤ (u-t)^2 := by
  nlinarith [mul_nonneg (show 0 ≤ t-2*u by linarith) (show 0 ≤ 3*t-2*u by linarith)]

lemma central_estimate {u t X Y : ℝ} (ht : 0 ≤ t)
    (hu : 2*u ≤ t) (h : 20*|Y| ≤ σ*t) :
    X^2 + σ/32*(X^2+u^2) - ((1+σ)*(X-Y)^2+σ*(u-t)^2) ≤ -σ*t^2/10 := by
  have hp := σ_pos
  have hh := pow_le_pow_left₀ (show 0 ≤ 20*|Y| by positivity) h 2
  rw [mul_pow,sq_abs] at hh
  have hσ : (1+σ)^2 ≤ 2^2 := pow_le_pow_left₀ (by positivity) (by linarith [σ_le]) 2
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hh,mul_le_mul_of_nonneg_left (far_below ht hu) (sq_nonneg σ),
    sq_nonneg (σ*X-2*(1+σ)*Y),mul_le_mul_of_nonneg_right hσ (sq_nonneg Y),
    sq_nonneg (σ*X),mul_nonneg hp.le (sq_nonneg Y),sq_nonneg (σ*Y),
    sq_nonneg (σ*(u-2*t)),sq_nonneg (σ*t)]

def LocalCap [wt : Weights] (v : Height) (T : ℝ) : Prop :=
  ∀ y, Cone T y → ∀ x, Active v y x → 0 ≤ lap v x

def Localized (o : Site) (v : Height) (T : ℝ) : Prop :=
  ∀ y, Cone T y → ∀ x, Active v y x → o.2 < x.2

theorem Piece.localized [wt : Weights] (h : Piece g v o d) (hg : Shape g) :
    ∃ T : ℝ, Localized o v T := by
  have hp := σ_pos
  have hM := M_pos
  obtain ⟨C,hC⟩ := h.dom.upper hg (σ/32) (by positivity)
  let T := max (2*(o.2:ℝ)) (10*(|C|+M+1)/σ)
  refine ⟨T,fun y hy x hx => ?_⟩
  obtain ⟨ho,ht⟩ := max_le_iff.mp hy.1
  have he := hC x
  have hc := h.dom.at_max hx
  by_contra! hn
  have hu : (x.2:ℝ) ≤ o.2 := by exact_mod_cast hn
  have ht' : 0 ≤ y.2 := le_trans (by positivity) ht
  have hh := central_estimate ht' (by linarith : 2*(x.2:ℝ) ≤ y.2) hy.2 (X := s x)
  linarith only [he,hc,hh,distance_cost x y,(div_le_iff₀ hp).mp ht,le_abs_self C,
    hM,σ_le,mul_nonneg hp.le (sq_nonneg (y.2-1/2))]

lemma Piece.localCap [wt : Weights] (h : Piece g v o d) (hl : Localized o v T) : LocalCap v T :=
  fun y hy x hx => h.sub x (hl y hy x hx)

lemma cone_support [wt : Weights] (hs : Small v) (hc : LocalCap v T)
    (hk : Cone T (pt k)) (hx : Active v (pt k) x) (hl : Cone T (pt l)) :
    F v (pt k) + 2 * dot (pt x - pt k) (pt l - pt k) ≤ F v (pt l) :=
  support hs hx l (fun _ ht ht' => hc _ (hk.segment hl ht ht'))

end Square

