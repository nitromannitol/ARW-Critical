/-
The fields of `RowBase` hold for every limit family. All of them but `sepCont`, `q_pos` and
`q_small` are fields of the limit family or of `MapFamily`. Continuity from below in one input
follows from upper semicontinuity and from the positive increases being uniformly small.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Paths.Statements

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

/-- An upper semicontinuous function is continuous along a path from below at `c` if it cannot
increase much on the last piece of the path. -/
private lemma BasePiece_lim (H : ℝ × ℝ → ℝ) (husc : UpperSemicontinuous H) (γ : ℝ → ℝ × ℝ)
    (hγ : Continuous γ) (c : ℝ)
    (hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] c, H (γ c) - H (γ t) ≤ ε) :
    Tendsto (fun t => H (γ t)) (𝓝[<] c) (𝓝 (H (γ c))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ t in 𝓝 c, H (γ t) < H (γ c) + ε :=
    hγ.continuousAt.eventually (husc (γ c) (H (γ c) + ε) (lt_add_of_pos_right _ hε))
  filter_upwards [nhdsWithin_le_nhds h1, hlow (ε / 2) (half_pos hε)] with t ht1 ht2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Points just below `c` stay in a bounded set and are close to `c`. -/
private lemma BasePiece_near (a c δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[<] c, |t| ≤ |a| + |c| + 1 ∧ t ≤ c ∧ c - t ≤ δ := by
  have h : c - min δ 1 < c := sub_lt_self c (lt_min hδ one_pos)
  filter_upwards [Ioo_mem_nhdsLT h] with t ht
  have h1 := min_le_left δ 1
  have h2 := min_le_right δ 1
  have h3 := ht.1
  have h4 := ht.2
  refine ⟨?_, h4.le, by linarith⟩
  have h5 := le_abs_self c
  have h6 := neg_abs_le c
  have h7 := abs_nonneg a
  rw [abs_le]
  constructor <;> linarith

theorem BasePiece_holds (𝓜 : Set Model) : BasePiece 𝓜 := by
  intro hMap hQ lam b B κ q S hS φ _ Ω _ P _ F G R hL
  obtain ⟨hq1, hq⟩ := hQ lam b B κ q S hS
  refine
    { toMapFamily := hMap Ω P F G R lam κ q S φ hL
      q_pos := fun r hr => (hq r r hr le_rfl).1
      q_small := ⟨b, 1, hS.b_pos, fun r hr hr1 => ?_⟩
      opposite := hL.opposite
      smallRise := hL.smallRise
      sepCont := fun x y hxy => ?_
      contAt := hL.contAt
      cutCont := fun x w y hxw hwy a c => ?_
      shift := fun r k x y h a c => hL.shift r k fun i => ⟨x i, y i, h i, a i, c i⟩
      inputShift := hL.inputShift
      moment := hL.moment
      allMoments := hL.allMoments
      boxTail := hL.boxTail
      lengthOne := hL.lengthOne
      random := fun hκ => ?_ }
  · have h := (hq r 1 hr hr1).2.2
    rwa [hq1, div_one, div_one, ← one_mul (r ^ b)] at h
  · filter_upwards [hL.usc x y hxy, hL.smallRise x y hxy] with ω husc hrise a c
    have key : ∀ γ : ℝ → ℝ × ℝ, Continuous γ → ∀ d M : ℝ,
        (∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[<] d,
          |(γ t).1| ≤ M ∧ |(γ t).2| ≤ M ∧ |(γ d).1| ≤ M ∧ |(γ d).2| ≤ M ∧ γ t ≤ γ d ∧
            (γ d).1 - (γ t).1 ≤ δ ∧ (γ d).2 - (γ t).2 ≤ δ) →
        Tendsto (fun t => (F x y (γ t).1 (γ t).2 ω, G x y (γ t).1 (γ t).2 ω)) (𝓝[<] d)
          (𝓝 (F x y (γ d).1 (γ d).2 ω, G x y (γ d).1 (γ d).2 ω)) := by
      intro γ hγ d M hnear
      refine Tendsto.prodMk_nhds
        (BasePiece_lim (fun p => F x y p.1 p.2 ω) husc.1 γ hγ d fun ε hε => ?_)
        (BasePiece_lim (fun p => G x y p.1 p.2 ω) husc.2 γ hγ d fun ε hε => ?_)
      · obtain ⟨δ, hδ, h⟩ := hrise M ε hε
        filter_upwards [hnear δ hδ] with t ⟨h1, h2, h3, h4, h5, h6, h7⟩
        exact (h (γ t) (γ d) h1 h2 h3 h4 h5 h6 h7).1
      · obtain ⟨δ, hδ, h⟩ := hrise M ε hε
        filter_upwards [hnear δ hδ] with t ⟨h1, h2, h3, h4, h5, h6, h7⟩
        exact (h (γ t) (γ d) h1 h2 h3 h4 h5 h6 h7).2
    have hb : ∀ u v : ℝ, |u| ≤ |u| + |v| + 1 ∧ |v| ≤ |u| + |v| + 1 := fun u v =>
      ⟨by linarith [abs_nonneg v], by linarith [abs_nonneg u]⟩
    constructor
    · refine key (fun t => (a, t)) (continuous_const.prodMk continuous_id) c (|a| + |c| + 1)
        fun δ hδ => ?_
      filter_upwards [BasePiece_near a c δ hδ] with t ⟨h1, h2, h3⟩
      exact ⟨(hb a c).1, h1, (hb a c).1, (hb a c).2, Prod.mk_le_mk.2 ⟨le_rfl, h2⟩,
        by simpa using hδ.le, h3⟩
    · refine key (fun t => (t, c)) (continuous_id.prodMk continuous_const) a (|c| + |a| + 1)
        fun δ hδ => ?_
      filter_upwards [BasePiece_near c a δ hδ] with t ⟨h1, h2, h3⟩
      exact ⟨h1, (hb c a).1, (hb c a).2, (hb c a).1, Prod.mk_le_mk.2 ⟨h2, le_rfl⟩,
        h3, by simpa using hδ.le⟩
  · filter_upwards [hL.cut x w y hxw hwy a c] with ω h
    exact ⟨R x w y a c ω, h⟩
  · obtain ⟨e, he⟩ := hL.random hκ
    exact ⟨e.x, e.y, e.a, e.c, e.hxy, he⟩

end ArwHyper.Paths
