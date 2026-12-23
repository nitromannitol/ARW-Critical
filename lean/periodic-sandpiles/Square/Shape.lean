import Square.Dual
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
Write the nonzero quadratic form as (X + α Y)²/(2M). The inequality
1 + α² < M is exactly the condition that its positive eigenvalue is < 1.
-/

noncomputable section
namespace Square

class Parameters where
  slope : ℝ
  scale : ℝ
  gap : 1 + slope^2 < scale

variable [D : Parameters]

def α := D.slope
def M := D.scale
def K := 1 + α^2
def σ := min 1 ((M-K)/(K+1))

lemma K_lower : 1 ≤ K := le_add_of_nonneg_right (sq_nonneg _)
lemma K_pos : 0 < K := lt_of_lt_of_le zero_lt_one K_lower
lemma K_lt : K < M := D.gap
lemma M_pos : 0 < M := K_pos.trans K_lt
lemma σ_pos : 0 < σ := lt_min zero_lt_one (div_pos (sub_pos.mpr K_lt)
  (by have := K_pos; positivity))
lemma σ_le : σ ≤ 1 := min_le_left ..
lemma σ_gap : (1+σ)*K + σ ≤ M := by
  have h : σ ≤ (M-K)/(K+1) := min_le_right ..
  linarith [(le_div_iff₀ (by have := K_pos; positivity)).mp h]

def A : Sym := (-1/M, -α/M, -(α^2)/M)
def S (z : Point) : ℝ := z.1 + α*z.2
def s (z : Site) := S (pt z)
def tang (z : Site) : ℝ := z.2 - α*z.1

@[simp] lemma S_sub (z w : Point) : S (z - w) = S z - S w := by
  simp [S]; ring
@[simp] lemma s_neg (x : Site) : s (-x) = -s x := by simp [s,S]; ring
@[simp] lemma tang_neg (x : Site) : tang (-x) = -tang x := by simp [tang]; ring
@[simp] lemma tang_add (x y : Site) : tang (x+y) = tang x + tang y := by
  simp [tang]; ring
@[simp] lemma tang_sub (x y : Site) : tang (x-y) = tang x - tang y := by
  simp [tang]; ring

lemma tang_inj (hi : Irrational α) : Function.Injective tang := by
  intro x y h
  have hh : α * ↑(x.1-y.1) = ((x.2-y.2 : ℤ) : ℝ) := by
    push_cast
    unfold tang at h
    linarith
  have h₁ : x.1-y.1 = 0 := by
    by_contra hn
    exact (hi.mul_intCast hn).ne_int _ hh
  have h₂ : x.2-y.2 = 0 := by
    rw [h₁, Int.cast_zero, mul_zero] at hh
    exact_mod_cast hh.symm
  exact Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂)

/-- A point of the projected integer lattice strictly between two others. -/
lemma tang_between (hi : Irrational α) (p q : Site) (h : tang p < tang q) :
    ∃ m : Site, tang p < tang m ∧ tang m < tang q := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (tang q - tang p))
  have hd := sub_pos.mpr h
  have hp : 0 < n := by exact_mod_cast lt_trans (by positivity : (0:ℝ) < 1/(tang q-tang p)) hn
  obtain ⟨j,k,hk,_,he⟩ := Real.exists_int_int_abs_mul_sub_le α hp
  let b : Site := (k,j)
  have hn' : 1 / ((n:ℝ)+1) < tang q - tang p := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hd).mp hn]
  have hb : |tang b| < tang q - tang p := by
    change |(j:ℝ) - α*k| < _
    rw [abs_sub_comm,mul_comm α]
    exact he.trans_lt hn'
  have hne : tang b ≠ 0 := by
    intro ht
    have hz : b = 0 := tang_inj hi (ht.trans (by simp [tang]))
    have hk' : k = 0 := congrArg Prod.fst hz
    exact hk.ne' hk'
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨p-b,?_⟩
    rw [tang_sub]
    rw [abs_of_neg hneg] at hb
    constructor <;> linarith
  · refine ⟨p+b,?_⟩
    rw [tang_add]
    rw [abs_of_pos hpos] at hb
    constructor <;> linarith

lemma dot_s (p : Site) (z : Point) :
    dot (pt p) z = tang p * z.2 + p.1 * S z := by
  simp [dot,tang,S]; ring

lemma S_sq (z : Point) : S z ^ 2 ≤ K * r2 z := by
  unfold S K r2
  linarith only [sq_nonneg (α*z.1-z.2)]

lemma r2_upper (z : Point) : r2 z ≤ 2*K * ((S z)^2 + z.2^2) := by
  unfold S K r2
  linarith only [sq_nonneg (z.1+2*α*z.2),sq_nonneg z.2,
    sq_nonneg (α*(z.1+α*z.2))]

lemma Q_A (x : Site) : 2*M * Q A x = -s x ^2 := by
  have h := M_pos
  simp [Q,A,s,S]
  field_simp
  ring

def Shape (g : Height) : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
   ∀ x : Site, |2*M * (g x : ℝ) - s x ^2| ≤ ε * r2 (pt x) + C

lemma shape_iff (u : Height) : Shape (-u) ↔ Growth u A := by
  rw [growth_iff]
  have hp : 0 < 2*M := by have := M_pos; positivity
  have he (x : Site) :
      |2*M * ((-u) x : ℝ) - s x ^ 2| = 2*M * |(u x:ℝ) - Q A x| := by
    have h : 2*M * ((-u) x : ℝ) - s x ^2 = -(2*M) * ((u x:ℝ) - Q A x) := by
      simp only [Pi.neg_apply, Int.cast_neg]
      linarith only [Q_A x]
    rw [h,abs_mul,abs_neg,abs_of_pos hp]
  constructor
  · intro h ε hε
    obtain ⟨C,hC⟩ := h (2*M*ε) (mul_pos hp hε)
    refine ⟨C/(2*M),fun x => ?_⟩
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [he x,hC x,div_mul_cancel₀ C hp.ne']
  · intro h ε hε
    obtain ⟨C,hC⟩ := h (ε/(2*M)) (div_pos hε hp)
    refine ⟨2*M*C,fun x => ?_⟩
    rw [he]
    refine (mul_le_mul_of_nonneg_left (hC x) hp.le).trans ?_
    rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hp.ne']

lemma linear_error (m : Site) (k : ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ x : Site, |2*M * ((shift m x + k : ℤ):ℝ)| ≤ ε * r2 (pt x) + C := by
  let a : ℝ := M * m.1
  let b : ℝ := M * m.2
  refine ⟨(a^2+b^2)/ε + |2*M*(k:ℝ)|, fun x => ?_⟩
  have hd := div_mul_cancel₀ (a^2+b^2) hε.ne'
  have hu := mul_le_mul_of_nonneg_right (le_abs_self (2*M*(k:ℝ))) hε.le
  have hl := mul_le_mul_of_nonneg_right (neg_le_abs (2*M*(k:ℝ))) hε.le
  simp only [r2,pt_fst,pt_snd,shift,Int.cast_add,Int.cast_mul]
  apply (mul_le_mul_iff_left₀ hε).mp
  rw [← abs_of_pos hε, ← abs_mul, abs_of_pos hε]
  apply abs_le.mpr
  dsimp [a,b] at *
  constructor
  · linarith only [hd,hl,sq_nonneg (ε*(x.1:ℝ)+M*m.1),sq_nonneg (ε*(x.2:ℝ)+M*m.2)]
  · linarith only [hd,hu,sq_nonneg (ε*(x.1:ℝ)-M*m.1),sq_nonneg (ε*(x.2:ℝ)-M*m.2)]

variable {g : Height}

lemma Shape.tilt (h : Shape g) (m : Site) (k : ℤ) :
    Shape (fun x => g x - shift m x - k) := by
  intro ε hε
  obtain ⟨C,hC⟩ := h (ε/2) (by positivity)
  obtain ⟨B,hB⟩ := linear_error m k (ε/2) (by positivity)
  refine ⟨C+B,fun x => ?_⟩
  obtain ⟨hl,hu⟩ := abs_le.mp (hC x)
  obtain ⟨hl',hu'⟩ := abs_le.mp (hB x)
  push_cast at hl' hu' ⊢
  apply abs_le.mpr
  constructor <;> linarith

lemma Shape.flip (h : Shape g) : Shape (fun x => g (-x)) := by
  intro ε hε
  obtain ⟨C,hC⟩ := h ε hε
  exact ⟨C,fun x => by simpa using hC (-x)⟩

lemma Shape.bound (h : Shape g) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x : Site,
      |2*M * (g x:ℝ) - s x ^2| ≤ δ * (s x ^2 + (x.2:ℝ)^2) + C := by
  have hp : 0 < 2*K := by have := K_pos; positivity
  obtain ⟨C,hC⟩ := h (δ/(2*K)) (div_pos hδ hp)
  refine ⟨C,fun x => (hC x).trans ?_⟩
  have he := mul_le_mul_of_nonneg_left (r2_upper (pt x)) (div_pos hδ hp).le
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne'] at he
  exact add_le_add_left he C

lemma small_of_gap {E C : ℝ} (hE : E < M)
    (h : ∀ x, 2*M * (g x:ℝ) ≤ E * r2 (pt x) + C) : Small g := by
  refine ⟨(M-E)/M,C/M,div_pos (sub_pos.mpr hE) M_pos,fun x => ?_⟩
  apply (mul_le_mul_iff_right₀ M_pos).mp
  rw [mul_add,← mul_assoc M (1 - _),mul_sub,mul_div_cancel₀ _ M_pos.ne',mul_div_cancel₀ _ M_pos.ne']
  linarith only [h x]

lemma Shape.small (h : Shape g) : Small g := by
  obtain ⟨C,hC⟩ := h ((M-K)/2) (half_pos (sub_pos.mpr K_lt))
  refine small_of_gap (show (M+K)/2 < M by linarith [K_lt]) (C := C) (fun x => ?_)
  have he := S_sq (pt x)
  change s x ^ 2 ≤ _ at he
  linarith only [he,(abs_le.mp (hC x)).2]

end Square
