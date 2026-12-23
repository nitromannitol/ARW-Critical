import Square.Shape

/-! A capped height with the required growth, without a recurrence condition. -/

noncomputable section
namespace Square

variable [D : Parameters]

def sheet (j : ℤ) (x : Site) : ℤ :=
  j * x.1 + round (α*j) * x.2 - round (M*j^2/2)

lemma sheet_error (j : ℤ) (x : Site) :
    |2*M*(sheet j x:ℝ) - s x ^2 + (s x - M*j)^2| ≤ M * |(x.2:ℝ)| + M := by
  let c := M*(j:ℝ)^2/2
  have he : 2*M*(sheet j x:ℝ) - s x ^2 + (s x - M*j)^2 =
      -(2*M) * (α*j - round (α*j)) * x.2 + 2*M * (c-round c) := by
    simp [sheet,s,S,c]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  have hp : 0 < 2*M := by have := M_pos; positivity
  have bound (a : ℝ) : (2*M) * |a - round a| ≤ M := by
    linarith only [mul_le_mul_of_nonneg_left (abs_sub_round a) hp.le]
  simp only [abs_mul,abs_neg,abs_of_pos hp]
  exact add_le_add (mul_le_mul_of_nonneg_right (bound _) (abs_nonneg _)) (bound _)

lemma has_best (x : Site) : ∃ j : ℤ, ∀ i : ℤ, sheet i x ≤ sheet j x := by
  have hb : ∃ b : ℤ, ∀ z : ℤ, (∃ j, sheet j x = z) → z ≤ b := by
    obtain ⟨b,hb⟩ := exists_int_gt ((s x ^2 + M*|(x.2:ℝ)|+M)/(2*M))
    refine ⟨b,?_⟩
    rintro _ ⟨j,rfl⟩
    have hp : 0 < 2*M := by have := M_pos; positivity
    have h : (sheet j x:ℝ) ≤ b := by
      apply (mul_le_mul_iff_right₀ hp).mp
      linarith only [(div_lt_iff₀ hp).mp hb,(abs_le.mp (sheet_error j x)).2,
        sq_nonneg (s x - M*j)]
    exact_mod_cast h
  obtain ⟨_, ⟨j, rfl⟩, h⟩ :=
    Int.exists_greatest_of_bdd hb ⟨sheet 0 x,0,rfl⟩
  exact ⟨j,fun i => h _ ⟨i,rfl⟩⟩

def W (x : Site) : ℤ := sheet (has_best x).choose x

lemma le_W (x : Site) (j : ℤ) : sheet j x ≤ W x := (has_best x).choose_spec j

lemma W_subH [wt : Weights] : SubH W := by
  intro x
  let j := (has_best x).choose
  have he : W x = sheet j x := rfl
  have hz : lap (sheet j) x = 0 := by
    simp [lap,sheet,e₁,e₂]
    ring
  exact hz.ge.trans (lap_mono he.symm (le_W _ j) (le_W _ j) (le_W _ j) (le_W _ j))

lemma W_error (x : Site) :
    |2*M*(W x:ℝ) - s x ^2| ≤ M * |(x.2:ℝ)| + M + (M/2)^2 := by
  apply abs_le.mpr
  constructor
  · let j := round (s x / M)
    have hn : |s x - M*j| ≤ M/2 := by
      have h : |s x/M-j| ≤ 1/2 := abs_sub_round _
      have h' := mul_le_mul_of_nonneg_left h M_pos.le
      rw [← abs_of_pos M_pos,← abs_mul,abs_of_pos M_pos,mul_sub,mul_div_cancel₀ _ M_pos.ne'] at h'
      linarith
    have hu : (s x - M*j)^2 ≤ (M/2)^2 := sq_le_sq.mpr (hn.trans (le_abs_self _))
    have hw : (sheet j x:ℝ) ≤ W x := by exact_mod_cast (le_W x j)
    linarith only [hu,(abs_le.mp (sheet_error j x)).1,mul_le_mul_of_nonneg_left hw M_pos.le]
  · let j := (has_best x).choose
    unfold W
    linarith only [(abs_le.mp (sheet_error j x)).2, sq_nonneg (s x - M*j),sq_nonneg (M/2)]

lemma W_shape : Shape W := by
  intro ε hε
  refine ⟨M+(M/2)^2+(M/2)^2/ε,fun x => (W_error x).trans ?_⟩
  have hq := sq_nonneg (ε*|(x.2:ℝ)|-M/2)
  have he : |(x.2:ℝ)|^2 = (x.2:ℝ)^2 := sq_abs _
  apply (mul_le_mul_iff_left₀ hε).mp
  simp only [r2,pt_fst,pt_snd]
  linarith only [hq,congrArg (fun b => ε^2*b) he, div_mul_cancel₀ ((M/2)^2) hε.ne',
    sq_nonneg (ε*(x.1:ℝ))]

theorem admitted [wt : Weights] : A ∈ Γ := by
  refine ⟨-W, cap_neg W_subH,(shape_iff _).mp ?_⟩
  simpa using W_shape

end Square

