import Mathlib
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

def weight : Menu → ℝ
  | .HV => 1
  | .AB => 3

/-- Euclidean radius at scale s. -/
def rad (s : ℝ) (x y : ℤ) : ℝ := √((x : ℝ)^2 + (y : ℝ)^2) / s

def profile (R g t : ℝ) : ℝ :=
  if t < R then g * (R^2 * Real.log (R/t) + (t^2 - R^2)/2) else 0

def Fits (k : Counts) (s R g a ε : ℝ) : Prop :=
  (∀ x y : ℤ, rad s x y < R - ε → 0 < k x y) ∧
  (∀ x y : ℤ, 0 < k x y → rad s x y ≤ R + ε) ∧
  (∀ x y : ℤ, a ≤ rad s x y → rad s x y ≤ R + ε →
    (k x y : ℝ) / s^2 ≤ profile R g (rad s x y) + ε)

def Proposed (m : Menu) (R ρ : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → a < R → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∃ (p : Phase) (k : Counts), Reach m p n k ∧
      Fits k (√(n : ℝ)) R (ρ / weight m) a ε

end Alternating
