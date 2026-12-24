/-
`LinkExplorePiece`: the mean of a function of the processed vertices after `s + 1` steps of the
exploration with omitted steps is the mean, over the mark of the first word and the two steps of its
children, of the mean after `s` steps from the new state.
-/
import LongRange.Seed.LinkExploreDep

open MeasureTheory ArwMonotonicity ArwLongrange.TreeMark
open scoped ENNReal

namespace ArwLongrange
namespace StageB
namespace Link

variable {d h : ℕ} {K : Set (Site d)}

/-! ## Redrawing one step -/

variable {lam α r : ℝ}

/-- A mean over one mark, the step drawn separately. -/
lemma integral_mark_split (g : Good d lam α r) {F : Mark d → ℝ} {B : ℝ} (hB : ∀ u, ‖F u‖ ≤ B) :
    ∫ u, F u ∂mu d lam α r
      = ∫ y, (∫ u, F (u.1, u.2.1, y) ∂mu d lam α r) ∂stepLaw d α := by
  have e : ∀ y : Site d, ∫ u, F (u.1, u.2.1, y) ∂mu d lam α r
      = ∑ a : Bool, bern r a * ∑ b : Bool, bern (sOf lam) b * F (a, b, y) := by
    intro y
    rw [integral_mark g fun u => hB _]
    dsimp only
    rw [tsum_mul_right, g.P1.tsum_eq, one_mul]
  have hb : ∀ y : Site d, ‖∑ a : Bool, bern r a * ∑ b : Bool, bern (sOf lam) b * F (a, b, y)‖
      ≤ B := by
    intro y
    rw [← e y]
    have := g.prob
    simpa using norm_integral_le_of_norm_le_const (μ := mu d lam α r)
      (ae_of_all _ fun u => hB (u.1, u.2.1, y))
  simp only [e]
  rw [integral_mark g hB, integral_stepLaw g.P0 g.P1 hb]

lemma prob_markLaw (g : Good d lam α r) : IsProbabilityMeasure (markLaw d lam α r) := by
  have := g.prob
  rw [markLaw_eq]
  infer_instance

/-- The step at one word can be drawn first. -/
lemma resample_step (g : Good d lam α r) (c : List (Fin 2)) {G : (List (Fin 2) → Mark d) → ℝ}
    (hG : Measurable G) {B : ℝ} (hB : ∀ ω, ‖G ω‖ ≤ B) :
    ∫ ω, G ω ∂markLaw d lam α r
      = ∫ y, (∫ ω, G (Function.update ω c ((ω c).1, (ω c).2.1, y)) ∂markLaw d lam α r)
          ∂stepLaw d α := by
  have := g.prob
  have := prob_markLaw g
  have hm : ∀ y : Site d, Measurable fun ω : List (Fin 2) → Mark d =>
      Function.update ω c ((ω c).1, (ω c).2.1, y) := fun y =>
    measurable_update'.comp (measurable_id.prodMk
      ((measurable_pi_apply c).fst.prodMk
        ((measurable_pi_apply c).snd.fst.prodMk measurable_const)))
  have e1 : ∀ y : Site d,
      ∫ ω, G (Function.update ω c ((ω c).1, (ω c).2.1, y)) ∂markLaw d lam α r
        = ∫ u, (∫ ω, G (Function.update ω c (u.1, u.2.1, y)) ∂markLaw d lam α r)
            ∂mu d lam α r := by
    intro y
    rw [resample g c (G := fun ω => G (Function.update ω c ((ω c).1, (ω c).2.1, y)))
      (hG.comp (hm y)) fun ω => hB _]
    refine integral_congr_ae (ae_of_all _ fun u => integral_congr_ae (ae_of_all _ fun ω => ?_))
    simp only [Function.update_self, Function.update_idem]
  have hb : ∀ u : Mark d, ‖∫ ω, G (Function.update ω c u) ∂markLaw d lam α r‖ ≤ B := by
    intro u
    simpa using norm_integral_le_of_norm_le_const (μ := markLaw d lam α r)
      (ae_of_all _ fun ω => hB (Function.update ω c u))
  simp only [e1]
  rw [resample g c hG hB]
  exact integral_mark_split g hb

/-! ## One step -/

/-- **One step.** The mark of the first word `w` may be changed by `f` before it is read, which is
how the old bit of the root is set to `0`. No other waiting word is above or below `w`. -/
theorem integral_step (g : Good d lam α r) (f : Mark d → Mark d) (hf : Measurable f) (s : ℕ)
    (done : List (Visit d)) (w : List (Fin 2)) (x : Site d) (rest : List (List (Fin 2) × Site d))
    (hrest : ∀ q ∈ rest, ¬ q.1 <+: w ∧ ¬ w <+: q.1) {G : List (Visit d) → ℝ} {B : ℝ}
    (hB : ∀ l, ‖G l‖ ≤ B) :
    ∫ ω, G ((exploreKeep K h (Function.update ω w (f (ω w))))^[s + 1] (done, (w, x) :: rest)).1
        ∂markLaw d lam α r
      = ∫ u, (∫ y0, (∫ y1, (∫ ω, G ((exploreKeep K h ω)^[s]
          (nextState K h done w x rest (f u).1 (f u).2.1 ![y0, y1])).1 ∂markLaw d lam α r)
          ∂stepLaw d α) ∂stepLaw d α) ∂mu d lam α r := by
  have := g.prob
  have := prob_markLaw g
  set σ : Exploration d := (done, (w, x) :: rest) with hσ
  set H : (List (Fin 2) → Mark d) → (List (Fin 2) → Mark d) → ℝ :=
    fun _ ω => G ((exploreKeep K h ω)^[s + 1] σ).1 with hH
  have hHm : ∀ φ : (List (Fin 2) → Mark d) → (List (Fin 2) → Mark d), Measurable φ →
      Measurable fun ω => G ((exploreKeep K h (φ ω))^[s + 1] σ).1 := fun φ hφ =>
    (measurable_iterate (s + 1) σ fun τ => G τ.1).comp hφ
  have hupd : ∀ (c : List (Fin 2)) (y : Site d), Measurable fun ω : List (Fin 2) → Mark d =>
      Function.update ω c ((ω c).1, (ω c).2.1, y) := fun c y =>
    measurable_update'.comp (measurable_id.prodMk
      ((measurable_pi_apply c).fst.prodMk
        ((measurable_pi_apply c).snd.fst.prodMk measurable_const)))
  have hset : ∀ m : Mark d, Measurable fun ω : List (Fin 2) → Mark d => Function.update ω w m :=
    fun m => measurable_update'.comp (measurable_id.prodMk measurable_const)
  have hfirst : Measurable fun ω : List (Fin 2) → Mark d => Function.update ω w (f (ω w)) := by
    refine measurable_pi_iff.2 fun v => ?_
    by_cases hv : v = w
    · subst hv
      simp only [Function.update_self]
      exact hf.comp (measurable_pi_apply (X := fun _ : List (Fin 2) => Mark d) v)
    · simp only [Function.update_of_ne hv]
      exact measurable_pi_apply v
  rw [resample g w (G := fun ω => G ((exploreKeep K h (Function.update ω w (f (ω w))))^[s + 1] σ).1)
    (hHm _ hfirst) fun ω => hB _]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [Function.update_self, Function.update_idem]
  set c0 : List (Fin 2) := w ++ [0] with hc0
  set c1 : List (Fin 2) := w ++ [1] with hc1
  rw [resample_step g c0 (G := fun ω => G ((exploreKeep K h (Function.update ω w (f u)))^[s + 1] σ).1)
    (hHm _ (hset _)) fun ω => hB _]
  refine integral_congr_ae (ae_of_all _ fun y0 => ?_)
  dsimp only
  rw [resample_step g c1 (G := fun ω => G ((exploreKeep K h (Function.update
      (Function.update ω c0 ((ω c0).1, (ω c0).2.1, y0)) w (f u)))^[s + 1] σ).1)
    ((hHm _ (hset _)).comp (hupd c0 y0)) fun ω => hB _]
  refine integral_congr_ae (ae_of_all _ fun y1 => integral_congr_ae (ae_of_all _ fun ω => ?_))
  dsimp only
  set ω1 := Function.update ω c1 ((ω c1).1, (ω c1).2.1, y1) with hω1
  set ω2 := Function.update ω1 c0 ((ω1 c0).1, (ω1 c0).2.1, y0) with hω2
  set ω3 := Function.update ω2 w (f u) with hω3
  have h0w : c0 ≠ w := by simp [hc0]
  have h1w : c1 ≠ w := by simp [hc1]
  have h10 : c1 ≠ c0 := by simp [hc0, hc1]
  have hw3 : ω3 w = f u := by rw [hω3, Function.update_self]
  have hy3 : (fun i : Fin 2 => (ω3 (w ++ [i])).2.2) = ![y0, y1] := by
    funext i
    fin_cases i
    · show (ω3 c0).2.2 = y0
      rw [hω3, Function.update_of_ne h0w, hω2, Function.update_self]
    · show (ω3 c1).2.2 = y1
      rw [hω3, Function.update_of_ne h1w, hω2, Function.update_of_ne h10, hω1,
        Function.update_self]
  rw [Function.iterate_succ_apply, hσ, exploreKeep_eq_next, hw3, hy3]
  have hbits : ∀ u', u' ≠ w → (ω3 u').1 = (ω u').1 ∧ (ω3 u').2.1 = (ω u').2.1 := by
    intro u' hu
    rw [hω3, Function.update_of_ne hu, hω2]
    have e1 : ∀ v, (ω1 v).1 = (ω v).1 ∧ (ω1 v).2.1 = (ω v).2.1 := by
      intro v
      by_cases hv : v = c1
      · subst hv
        simp [hω1]
      · simp [hω1, Function.update_of_ne hv]
    by_cases hv : u' = c0
    · subst hv
      simpa using e1 c0
    · rw [Function.update_of_ne hv]
      exact e1 u'
  have hsteps : ∀ u', u' ≠ w → u' ≠ c0 → u' ≠ c1 → (ω3 u').2.2 = (ω u').2.2 := by
    intro u' hu hu0 hu1
    rw [hω3, Function.update_of_ne hu, hω2, Function.update_of_ne hu0, hω1,
      Function.update_of_ne hu1]
  have key : ∀ q ∈ (nextState K h done w x rest (f u).1 (f u).2.1 ![y0, y1]).2,
      ∀ u', q.1 <+: u' → u' ≠ w ∧ (u' ≠ q.1 → u' ≠ c0 ∧ u' ≠ c1) := by
    intro q hq u' hu'
    rcases List.mem_append.1 hq with hr | hc
    · obtain ⟨n1, n2⟩ := hrest q hr
      refine ⟨fun e => n1 (e ▸ hu'), fun _ => ?_⟩
      have key' : ∀ c : Fin 2, u' ≠ w ++ [c] := by
        intro c e
        rw [e] at hu'
        rcases List.prefix_concat_iff.1 hu' with h' | h'
        · exact n2 (h' ▸ List.prefix_append _ _)
        · exact n1 h'
      exact ⟨key' 0, key' 1⟩
    · obtain ⟨c, hqc⟩ := mem_kidsK hc
      rw [hqc] at hu' ⊢
      have hlen := hu'.length_le
      simp only [List.length_append, List.length_singleton] at hlen
      refine ⟨fun e => by rw [e] at hlen; omega, fun hne => ?_⟩
      have hlt : w.length + 1 < u'.length := by
        refine lt_of_le_of_ne hlen fun e => hne ?_
        exact (hu'.eq_of_length (by simpa using e)).symm
      exact ⟨fun e => by rw [e] at hlt; simp [hc0] at hlt,
        fun e => by rw [e] at hlt; simp [hc1] at hlt⟩
  rw [iterate_congr_under s _ (ω := ω3) (ω' := ω) (fun q hq u' hu' => hbits u' (key q hq u' hu').1)
    fun q hq u' hu' hne => hsteps u' (key q hq u' hu').1 ((key q hq u' hu').2 hne).1
      ((key q hq u' hu').2 hne).2]

end Link
end StageB
end ArwLongrange
