import Square.Counterexample
import Square.Directions

/-!
The family of the main theorem, including boundary points on both sides of any
given parameter. The weights may be specialized to Weights.ones.
-/

noncomputable section
namespace Square

def Conclusion [wt : Weights] (B : Sym) : Prop :=
  B ∈ Γ ∧ B ∈ frontier Γ ∧
  (∀ z : Site, z ≠ 0 →
    Irrational (B.1*z.1 + B.2.1*z.2) ∨ Irrational (B.2.1*z.1 + B.2.2*z.2)) ∧
  (∀ u, Capped u → Growth u B → ∀ o : Site, ∀ N : ℤ, 1 ≤ N →
    ∃ v, FiniteLowering u v ∧ v o = u o - N) ∧
  ¬ ∃ u, Growth u B ∧ Physical u

theorem family [wt : Weights] (a c : ℝ) (ha : Irrational a) (hc : 1 + a^2 < c) :
    Conclusion (-1/c,-a/c,-(a^2)/c) := by
  letI : Parameters := ⟨a,c,hc⟩
  exact ⟨admitted,boundary,irrational_image ha,fun _ => prescribed_lowering ha,
    (counterexample ha).2⟩

/-- A nonzero vector spans a line through no nonzero integer point. -/
def FreeLine (n : Point) : Prop :=
  ∀ z : Site, n.1*z.2 = n.2*z.1 → z = 0

lemma FreeLine.slope {n : Point} (hn : FreeLine n) :
    n.1 ≠ 0 ∧ Irrational (n.2/n.1) := by
  have hx : n.1 ≠ 0 := by
    intro h
    have he := hn (0,1) (by simp [h])
    simp at he
  refine ⟨hx,?_⟩
  intro hr
  obtain ⟨q,hq⟩ := hr
  have he : (q.num:ℝ) / q.den = (q:ℝ) := by exact_mod_cast q.num_div_den
  have hd : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have h := (div_eq_div_iff hd hx).mp (he.trans hq)
  have hz := hn ((q.den:ℤ),q.num) (by push_cast; linarith)
  have hz' : (q.den:ℤ) = 0 := congrArg Prod.fst hz
  exact q.den_ne_zero (by exact_mod_cast hz')

/-- The main theorem: every unit vector with a free line, every strength between 0 and 1. -/
theorem unit_family [wt : Weights] (n : Point) (hn : FreeLine n) (hu : n.1^2 + n.2^2 = 1)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    Conclusion (rankOne n (-r)) := by
  obtain ⟨hx,hi⟩ := hn.slope
  obtain ⟨hc,he⟩ := normalization n hx hu r hr hr'
  rw [he]
  exact family _ _ hi hc

/-- A two-sided open rank-one segment in the boundary, centered at the example. -/
theorem segment [wt : Weights] (n : Point) (hu : n.1^2 + n.2^2 = 1)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
      rankOne n (-r) + rankOne n t ∈ frontier Γ := by
  refine ⟨min r (1-r),lt_min hr (by linarith),fun t ht => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht
  have he : rankOne n (-r) + rankOne n t = rankOne n (-(r-t)) := by
    ext <;> simp [rankOne] <;> ring
  rw [he]
  exact (all_unit_boundary n hu (r-t) (by linarith [le_abs_self t])
    (by linarith [neg_le_abs t])).2

/-- The whole segment around the concrete matrix, with w = (1,√2). -/
theorem explicit_segment [wt : Weights] (t : ℝ) (ht : |t| < 1/6) :
    Conclusion ((-1/6,-Real.sqrt 2/6,-1/3) + rankOne (1,Real.sqrt 2) t) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨hl,hu⟩ := abs_lt.mp ht
  have hc : 1 + Real.sqrt 2 ^ 2 < 1/(1/6-t) := by
    rw [hs,lt_div_iff₀ (by linarith)]
    linarith
  have he : (-1/6,-Real.sqrt 2/6,-1/3) + rankOne (1,Real.sqrt 2) t =
      (-1 / (1/(1/6-t)), -Real.sqrt 2 / (1/(1/6-t)), -(Real.sqrt 2 ^ 2) / (1/(1/6-t))) := by
    ext <;> simp [rankOne,hs] <;> ring
  rw [he]
  exact family _ _ irrational_sqrt_two hc

theorem explicit_example [wt : Weights] : Conclusion (-1/6,-Real.sqrt 2/6,-1/3) := by
  have h := explicit_segment 0 (by norm_num)
  rw [show rankOne (1,Real.sqrt 2) 0 = 0 by ext <;> simp [rankOne],add_zero] at h
  exact h

end Square
