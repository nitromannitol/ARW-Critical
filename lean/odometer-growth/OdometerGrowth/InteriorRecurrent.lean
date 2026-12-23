/-
In the case of quadratic growth the interior is recurrent for either boundary condition: every site at depth `ε n` has toppled, so it passes the burning test.
-/
import OdometerGrowth.SinkLeOpen
import OdometerGrowth.ToppledBurn

noncomputable section

open Filter

namespace OdometerGrowth

private theorem interiorRecurrent_boxFinite {d : ℕ} (r : ℝ) : (boxZ (d := d) r).Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin d => Set.Icc (-⌈r⌉) ⌈r⌉)
    fun _ => Set.finite_Icc _ _).subset fun x hx i _ => ?_
  have h : |x i| ≤ ⌈r⌉ := by
    have h' : ((|x i| : ℤ) : ℝ) ≤ (⌈r⌉ : ℝ) := by
      rw [Int.cast_abs]
      exact (hx i).trans (Int.le_ceil r)
    exact_mod_cast h'
  exact abs_le.1 h

/-- The box of radius `(1 - ε) n` lies at depth `ε n` in the box of radius `n`. -/
private theorem interiorRecurrent_boxDeep {d : ℕ} (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    boxZ (d := d) ((1 - ε) * n) ⊆ deep (boxZ (n : ℝ)) (ε * n) := by
  intro x hx
  have hεn : 0 ≤ ε * (n : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg n)
  refine ⟨fun i => (hx i).trans (by linarith), fun y hy => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, (n : ℝ) < |(y i : ℝ)| := by
    by_contra h
    exact hy fun i => le_of_not_gt fun hi => h ⟨i, hi⟩
  refine le_trans ?_ (dist_le_pi_dist x y i)
  rw [Int.dist_eq, abs_sub_comm]
  have h1 := abs_sub_abs_le_abs_sub (y i : ℝ) (x i : ℝ)
  have h2 := hx i
  linarith

theorem interiorRecurrent : InteriorRecurrent := by
  intro d hd η c hc hq
  have main : ∀ L ε : ℝ, 0 < L → 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ A : Set (Site d),
      A ⊆ boxZ (L * n) →
        BurnTest (sSink η A) (deep A (ε * n)) ∧ BurnTest (sOpen η A) (deep A (ε * n)) := by
    intro L ε hL hε
    filter_upwards [hq L ε hL hε, eventually_ge_atTop 1] with n hn hn1 A hA
    have hfin : A.Finite := (interiorRecurrent_boxFinite _).subset hA
    have hpos : ∀ z ∈ deep A (ε * n), 0 < wSink η A z := by
      intro z hz
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have : (0 : ℝ) < (wSink η A z : ℝ) := lt_of_lt_of_le (by positivity) (hn A hA z hz)
      exact_mod_cast this
    have hb := toppledBurn d hd η A (deep A (ε * n)) hfin fun z hz => hz.1
    exact ⟨hb.1 hpos, hb.2 fun z hz =>
      lt_of_lt_of_le (hpos z hz) (sinkLeOpen d (by omega) η A hfin z)⟩
  have mono : ∀ (s : Site d → ℤ) (A B : Set (Site d)), B ⊆ A → BurnTest s A → BurnTest s B :=
    fun _ _ _ hBA h D hD hDB => h D hD fun y hy => hBA (hDB y hy)
  refine ⟨fun ε hε _ => ?_, fun ε hε _ => ?_, main⟩
  · filter_upwards [main 1 ε one_pos hε] with n hn
    exact mono _ _ _ (interiorRecurrent_boxDeep ε hε n) (hn (boxZ (n : ℝ)) (by rw [one_mul])).1
  · filter_upwards [main 1 ε one_pos hε] with n hn
    exact mono _ _ _ (interiorRecurrent_boxDeep ε hε n) (hn (boxZ (n : ℝ)) (by rw [one_mul])).2

end OdometerGrowth

#print axioms OdometerGrowth.interiorRecurrent
