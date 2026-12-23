import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.FunProp
import Mathlib.Data.Finset.Max

/-!
# The square lattice at cap zero

We work with the four ordinary nearest neighbors. A symmetric real matrix
is represented by the triple of its upper triangular entries.
-/

noncomputable section
namespace Square

abbrev Site := ℤ × ℤ
abbrev Point := ℝ × ℝ
abbrev Height := Site → ℤ
abbrev Sym := ℝ × ℝ × ℝ

def pt (x : Site) : Point := (x.1, x.2)
def dot (x y : Point) : ℝ := x.1 * y.1 + x.2 * y.2
def r2 (x : Point) : ℝ := x.1 ^ 2 + x.2 ^ 2
def e₁ : Site := (1,0)
def e₂ : Site := (0,1)

/-- Opposite steps have the same weight at a site. The unit choice is
the usual square lattice. None of the local arguments need periodicity. -/
class Weights where
  a : Site → ℤ
  b : Site → ℤ
  ha : ∀ x, 0 < a x
  hb : ∀ x, 0 < b x

abbrev Weights.ones : Weights := ⟨fun _ => 1, fun _ => 1, fun _ => by decide, fun _ => by decide⟩

abbrev Weights.reverse (wt : Weights) : Weights :=
  ⟨fun x => wt.a (-x),fun x => wt.b (-x),fun x => wt.ha (-x),fun x => wt.hb (-x)⟩

def lap [wt : Weights] (g : Height) (x : Site) : ℤ :=
  wt.a x * (g (x + e₁) + g (x - e₁) - 2*g x) +
  wt.b x * (g (x + e₂) + g (x - e₂) - 2*g x)

def SubH [Weights] (g : Height) : Prop := ∀ x, 0 ≤ lap g x
def Capped [Weights] (g : Height) : Prop := ∀ x, lap g x ≤ 0

def Q (A : Sym) (x : Site) : ℝ :=
  (A.1 * (x.1 : ℝ)^2 + 2 * A.2.1 * x.1 * x.2 + A.2.2 * (x.2 : ℝ)^2) / 2

/-- Uniform little-oh error with respect to squared Euclidean distance. -/
def Growth (u : Height) (A : Sym) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x : Site, R ≤ r2 (pt x) →
    |(u x : ℝ) - Q A x| ≤ ε * r2 (pt x)

def Γ [Weights] : Set Sym := { A | ∃ u : Height, Capped u ∧ Growth u A }

def FiniteLowering [Weights] (u v : Height) : Prop :=
  Capped v ∧ (∀ x, v x ≤ u x) ∧ v ≠ u ∧ {x | v x ≠ u x}.Finite

def Physical [Weights] (u : Height) : Prop := Capped u ∧ ¬ ∃ v, FiniteLowering u v

@[simp] lemma pt_fst (x : Site) : (pt x).1 = x.1 := rfl
@[simp] lemma pt_snd (x : Site) : (pt x).2 = x.2 := rfl
@[simp] lemma pt_add (x y : Site) : pt (x + y) = pt x + pt y := by
  ext <;> simp
@[simp] lemma pt_sub (x y : Site) : pt (x - y) = pt x - pt y := by
  ext <;> simp
@[simp] lemma pt_neg (x : Site) : pt (-x) = -pt x := by ext <;> simp
@[simp] lemma pt_zero : pt 0 = 0 := by ext <;> simp
@[simp] lemma r2_neg (x : Point) : r2 (-x) = r2 x := by simp [r2]
lemma r2_nn (x : Point) : 0 ≤ r2 x := by unfold r2; positivity
@[fun_prop] lemma r2_cont : Continuous r2 := by unfold r2; fun_prop

def shift (m x : Site) : ℤ := m.1 * x.1 + m.2 * x.2

lemma lap_mono [wt : Weights] {f g : Height} {x : Site} (he : f x = g x)
    (h₁ : f (x+e₁) ≤ g (x+e₁)) (h₂ : f (x-e₁) ≤ g (x-e₁))
    (h₃ : f (x+e₂) ≤ g (x+e₂)) (h₄ : f (x-e₂) ≤ g (x-e₂)) :
    lap f x ≤ lap g x := by
  exact add_le_add (mul_le_mul_of_nonneg_left (by omega) (wt.ha x).le)
    (mul_le_mul_of_nonneg_left (by omega) (wt.hb x).le)

lemma lap_at_min [wt : Weights] {g : Height} {x : Site}
    (h₁ : g x ≤ g (x+e₁)) (h₂ : g x ≤ g (x-e₁))
    (h₃ : g x ≤ g (x+e₂)) (h₄ : g x ≤ g (x-e₂)) :
    0 ≤ lap g x := by
  exact add_nonneg (mul_nonneg (wt.ha x).le (by omega))
    (mul_nonneg (wt.hb x).le (by omega))

lemma lap_shift [Weights] (m : Site) (k : ℤ) (g : Height) (x : Site) :
    lap (fun y => g y - shift m y - k) x = lap g x := by
  simp [lap,shift,e₁,e₂]
  ring

lemma lap_neg [Weights] (g : Height) (x : Site) : lap (-g) x = -lap g x := by
  simp [lap]
  ring

lemma cap_neg [Weights] {g : Height} (hg : SubH g) : Capped (-g) := by
  intro x
  simpa [lap_neg] using hg x

lemma subH_neg [Weights] {g : Height} (hg : Capped g) : SubH (-g) := by
  intro x
  simpa [lap_neg] using hg x

lemma finite_ball (R : ℝ) : {x : Site | r2 (pt x) ≤ R}.Finite := by
  let N : ℤ := ⌈R + 1⌉
  have hN : R + 1 ≤ N := Int.le_ceil _
  refine ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset ?_
  intro x hx
  simp only [Set.mem_setOf_eq, r2, pt_fst, pt_snd] at hx
  have hb (a : ℤ) (h : (a : ℝ)^2 ≤ R) : a ∈ Set.Icc (-N) N := by
    have hp : (a : ℝ) ≤ N := by nlinarith [sq_nonneg ((a:ℝ)-1)]
    have hn : -(N : ℝ) ≤ a := by nlinarith [sq_nonneg ((a:ℝ)+1)]
    exact ⟨by exact_mod_cast hn, by exact_mod_cast hp⟩
  exact ⟨hb _ (by linarith [sq_nonneg (x.2 : ℝ)]),
         hb _ (by linarith [sq_nonneg (x.1 : ℝ)])⟩

/-- A global form of the error bound, used for the affine gauge changes. -/
lemma growth_iff (u : Height) (A : Sym) :
    Growth u A ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
      ∀ x : Site, |(u x : ℝ) - Q A x| ≤ ε * r2 (pt x) + C := by
  constructor
  · intro h ε hε
    obtain ⟨R, hR⟩ := h ε hε
    obtain ⟨C, hC⟩ := ((finite_ball R).image
      (fun x => |(u x : ℝ) - Q A x|)).bddAbove
    refine ⟨max C 0, fun x => ?_⟩
    rcases le_total R (r2 (pt x)) with h | h
    · exact (hR x h).trans (le_add_of_nonneg_right (le_max_right ..))
    · have hu : |(u x : ℝ) - Q A x| ≤ C := hC ⟨x,h,rfl⟩
      exact (hu.trans (le_max_left ..)).trans
        (le_add_of_nonneg_left (mul_nonneg hε.le (r2_nn _)))
  · intro h ε hε
    obtain ⟨C, hC⟩ := h (ε/2) (by linarith)
    refine ⟨2*C/ε, fun x hx => ?_⟩
    have hb := (div_le_iff₀ hε).mp hx
    linarith [hC x]

end Square

