/-
The odometer of the point source has the symmetries of the square and decreases with each
absolute coordinate, at every time.
-/
module

public import DimRed.Later.PointBasic

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

/-- The odometer at time `t` in coordinates. -/
private noncomputable def srcMonoV (n t : ℕ) (a b : ℤ) : ℤ := Sandpile.podo (source 2 n) t ![a, b]

private noncomputable def srcMonoSrc (n : ℕ) (a b : ℤ) : ℤ := source 2 n ![a, b]

private theorem srcMono_succ (n t : ℕ) (a b : ℤ) :
    srcMonoV n (t + 1) a b = srcMonoV n t a b
      + (if 4 ≤ srcMonoSrc n a b + (srcMonoV n t (a + 1) b + srcMonoV n t (a - 1) b
          + srcMonoV n t a (b + 1) + srcMonoV n t a (b - 1) - 4 * srcMonoV n t a b)
        then 1 else 0) := by
  unfold srcMonoV srcMonoSrc
  rw [Sandpile.podo_succ]
  unfold Sandpile.pconf
  rw [point_lap]
  norm_num

private theorem srcMono_src (n : ℕ) (a b : ℤ) :
    srcMonoSrc n a b = 2 + (n : ℤ) * (if a = 0 ∧ b = 0 then 1 else 0) := by
  unfold srcMonoSrc
  rw [point_source]
  unfold Sandpile.dirac
  have : (![a, b] : Site 2) = 0 ↔ a = 0 ∧ b = 0 := by
    constructor
    · intro h
      exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩
      funext i
      fin_cases i <;> rfl
  simp only [this]

private theorem srcMono_neg_left (n t : ℕ) : ∀ a b : ℤ, srcMonoV n t (-a) b = srcMonoV n t a b := by
  induction t with
  | zero => intro a b; rfl
  | succ t ih =>
    intro a b
    have h1 : srcMonoV n t (-a + 1) b = srcMonoV n t (a - 1) b := by
      rw [← ih (a - 1) b]; congr 1; ring
    have h2 : srcMonoV n t (-a - 1) b = srcMonoV n t (a + 1) b := by
      rw [← ih (a + 1) b]; congr 1; ring
    have h3 : srcMonoSrc n (-a) b = srcMonoSrc n a b := by
      simp only [srcMono_src, neg_eq_zero]
    rw [srcMono_succ, srcMono_succ, h1, h2, h3, ih a b, ih a (b + 1), ih a (b - 1),
      add_comm (srcMonoV n t (a - 1) b)]

private theorem srcMono_swap (n t : ℕ) : ∀ a b : ℤ, srcMonoV n t b a = srcMonoV n t a b := by
  induction t with
  | zero => intro a b; rfl
  | succ t ih =>
    intro a b
    have h3 : srcMonoSrc n b a = srcMonoSrc n a b := by
      simp only [srcMono_src, and_comm]
    have h : srcMonoV n t (b + 1) a + srcMonoV n t (b - 1) a + srcMonoV n t b (a + 1)
          + srcMonoV n t b (a - 1)
        = srcMonoV n t (a + 1) b + srcMonoV n t (a - 1) b + srcMonoV n t a (b + 1)
          + srcMonoV n t a (b - 1) := by
      rw [ih a (b + 1), ih a (b - 1), ih (a + 1) b, ih (a - 1) b]
      ring
    rw [srcMono_succ, srcMono_succ, h3, ih a b, h]

/-- The reflection in `a = c + 1/2`, for `c ≥ 0`. -/
private theorem srcMono_reflect (n t : ℕ) (c : ℤ) (hc : 0 ≤ c) :
    ∀ a b : ℤ, c + 1 ≤ a → srcMonoV n t a b ≤ srcMonoV n t (2 * c + 1 - a) b := by
  induction t with
  | zero => intro a b _; exact le_rfl
  | succ t ih =>
    intro a b ha
    rcases (ih a b ha).lt_or_eq with hlt | heq
    · rw [srcMono_succ n t a b, srcMono_succ n t (2 * c + 1 - a) b]
      split_ifs <;> omega
    · have hsrc : srcMonoSrc n a b ≤ srcMonoSrc n (2 * c + 1 - a) b := by
        have ha0 : ¬ (a = 0 ∧ b = 0) := by omega
        rw [srcMono_src, srcMono_src, ite_eq_right ha0, mul_zero, add_zero]
        have : (0 : ℤ) ≤ (n : ℤ) * (if 2 * c + 1 - a = 0 ∧ b = 0 then 1 else 0) :=
          mul_nonneg (Int.natCast_nonneg n) (by split <;> norm_num)
        omega
      have h1 : srcMonoV n t (a + 1) b ≤ srcMonoV n t (2 * c + 1 - a - 1) b := by
        have := ih (a + 1) b (by omega)
        rwa [show 2 * c + 1 - (a + 1) = 2 * c + 1 - a - 1 by ring] at this
      have h2 : srcMonoV n t (a - 1) b ≤ srcMonoV n t (2 * c + 1 - a + 1) b := by
        rcases eq_or_lt_of_le ha with h | h
        · rw [show a - 1 = 2 * c + 1 - a by omega, show 2 * c + 1 - a + 1 = a by omega]
          exact heq.symm.le
        · have := ih (a - 1) b (by omega)
          rwa [show 2 * c + 1 - (a - 1) = 2 * c + 1 - a + 1 by ring] at this
      have h3 := ih a (b + 1) ha
      have h4 := ih a (b - 1) ha
      rw [srcMono_succ n t a b, srcMono_succ n t (2 * c + 1 - a) b, ← heq]
      split_ifs <;> omega

private theorem srcMono_anti (n t : ℕ) (b : ℤ) {a a' : ℤ} (ha : 0 ≤ a) (h : a ≤ a') :
    srcMonoV n t a' b ≤ srcMonoV n t a b := by
  induction a', h using Int.leInduction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ ih
    have := srcMono_reflect n t k (ha.trans hk) (k + 1) b le_rfl
    rwa [show 2 * k + 1 - (k + 1) = k by ring] at this

private theorem srcMono_abs (n t : ℕ) (a b : ℤ) : srcMonoV n t |a| |b| = srcMonoV n t a b := by
  have h : ∀ a b : ℤ, srcMonoV n t |a| b = srcMonoV n t a b := by
    intro a b
    rcases abs_choice a with h | h <;> rw [h]
    exact srcMono_neg_left n t a b
  rw [h a |b|, srcMono_swap n t |b| a, h b a, srcMono_swap n t a b]

private theorem srcMono_le (n t : ℕ) {a b a' b' : ℤ} (ha : |a| ≤ |a'|) (hb : |b| ≤ |b'|) :
    srcMonoV n t a' b' ≤ srcMonoV n t a b := by
  rw [← srcMono_abs n t a b, ← srcMono_abs n t a' b']
  refine le_trans (srcMono_anti n t |b'| (abs_nonneg a) ha) ?_
  rw [srcMono_swap n t |b'| |a|, srcMono_swap n t |b| |a|]
  exact srcMono_anti n t |a| (abs_nonneg b) hb

theorem sourceMonotone_holds : SourceMonotone := by
  intro n t x y σ h
  have h0 := h 0
  have h1 := h 1
  have hx : x = ![x 0, x 1] := point_eta x
  have hy : y = ![y 0, y 1] := point_eta y
  have key : srcMonoV n t (y 0) (y 1) ≤ srcMonoV n t (x 0) (x 1) := by
    have hinj : σ 0 ≠ σ 1 := fun h => by
      have := σ.injective h
      exact absurd this (by decide)
    have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k => by fin_cases k <;> simp
    rcases two (σ 0) with e0 | e0 <;> rcases two (σ 1) with e1 | e1
    · exact absurd (e0.trans e1.symm) hinj
    · rw [e0] at h0
      rw [e1] at h1
      exact srcMono_le n t h0 h1
    · rw [e0] at h0
      rw [e1] at h1
      rw [← srcMono_swap n t (y 0) (y 1)]
      exact srcMono_le n t h0 h1
    · exact absurd (e0.trans e1.symm) hinj
  unfold srcMonoV at key
  rwa [← hx, ← hy] at key

end DimRed.Later
