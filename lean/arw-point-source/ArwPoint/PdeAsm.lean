/-
The limit equation for every model, from the pieces: the limit odometer solves the equation with
the limit density, the density is `ρ` where the odometer is positive, and the equation gives the
density where the odometer vanishes.
-/
import ArwPoint.PiecesB

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace ArwPoint

private lemma isOpen_cube (d : ℕ) (A : ℝ) : IsOpen (openCube d A) := by
  have : openCube d A = ⋂ i, {x : E d | |x i| < A} := by
    ext x
    simp [openCube]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (PiLp.continuous_apply 2 _ i).abs continuous_const

private lemma isOpen_box {d : ℕ} (lo hi : Fin d → EReal) : IsOpen (limitBox lo hi) := by
  have : limitBox lo hi = ⋂ i, (fun x : E d => ((x i : ℝ) : EReal)) ⁻¹' Set.Ioo (lo i) (hi i) := by
    ext x
    simp [limitBox]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (continuous_coe_real_ereal.comp (PiLp.continuous_apply 2 _ i))

theorem PdeAsm_holds : PdeAsm := by
  intro hI hLB hTS hFO hWD hDP hER hZS d _ hd m A M p ρ hA hM hp
  obtain ⟨D, hDc, hDt, hDd⟩ := hTS d A hA
  refine ⟨D, hDc, hDt, hDd, fun C6 s hb h3 h4 h5 U hU hUc lo hi hF qs hqs ηb hηm hη01 hocc => ?_⟩
  intro Ω
  have hΩ : IsOpen Ω := (isOpen_cube d A).inter (isOpen_box lo hi)
  have hUb : ∀ x ∈ openCube d A, U x ∈ Set.Icc 0 M :=
    hLB hI d m A M hA (zero_le_one.trans hM) s hb.1 hb.2.1 hb.2.2.1 U fun x hx => hU.tendsto_at hx
  -- outside the limit box
  have out : ∀ x ∈ openCube d A, x ∉ Ω → U x = 0 := by
    intro x hx hxΩ
    obtain ⟨z, hz, hzt⟩ := hFO d A (fun k => (s.t k).V) s.R lo hi hb.1 hF x hx
      fun h => hxΩ ⟨hx, h⟩
    have hzero : ∀ k, s.U k (scaled (s.R k) (z k)) = 0 := by
      intro k
      unfold Seq.U
      rw [(hI d _ (s.R k) (hb.2.1 k)).2.1, (hb.2.2.1 k).vanish _ (hz k), Nat.cast_zero, zero_div]
    have hlim : Tendsto (fun k => s.U k (scaled (s.R k) (z k))) atTop (𝓝 (U x)) :=
      hU.tendsto_comp (hUc x hx) hx (tendsto_nhdsWithin_iff.2
        ⟨hzt, hzt.eventually_mem ((isOpen_cube d A).mem_nhds hx)⟩)
    simp only [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hstep := hWD d hd m A M p C6 hA hM s hb D hDt hDd h3 h4 U hU hUc hUb
  have hdist := hDP d hd m A M p hA hM hp s hb hstep U hU hUc lo hi hF qs hqs ηb hηm hη01 hocc
  have hrho : ∀ᵐ x : E d, x ∈ openCube d A → 0 < U x → ηb x = ρ := by
    filter_upwards [hER d hd m A M p ρ hA hM s hb h5 U hU hUc lo hi hF ηb hηm hη01 hocc]
      with x h hx h0
    by_cases hxb : x ∈ limitBox lo hi
    · exact h hx hxb h0
    · exact absurd (out x hx fun h' => hxb h'.2) h0.ne'
  refine ⟨out, hrho, hdist, fun φ h1 h2 hs => (hdist φ h1 h2 hs).trans ?_⟩
  -- on the zero set of the odometer the density is the source
  have hqs' : Measurable qs ∧ ∀ x, |qs x| ≤ 2 := by
    rcases hqs with ⟨-, h⟩ | ⟨lo', hi', -, h⟩
    · rw [h]
      exact ⟨measurable_const, fun _ => by simp⟩
    · rw [h]
      refine ⟨measurable_const.indicator (isOpen_box lo' hi').measurableSet, fun x => ?_⟩
      by_cases hx : x ∈ limitBox lo' hi' <;> simp [hx]
  set f : E d → ℝ := fun x => -(2 * d) * (p + qs x - ηb x) with hf
  have hfm : Measurable f := ((measurable_const.add hqs'.1).sub hηm).const_mul _
  have hfb : ∀ x, |f x| ≤ 2 * d * (p + 3) := by
    intro x
    have h1 := abs_le.1 (hqs'.2 x)
    have h2 := hη01 x
    simp only [hf, abs_mul, abs_neg, Nat.abs_cast, Nat.abs_ofNat]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (by positivity)
    · linarith [h1.1, h2.2]
    · linarith [h1.2, h2.1]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have heq : ∀ ψ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x, U x * Laplacian.laplacian ψ x = ∫ x, f x * ψ x := by
    intro ψ a b c
    have h := hdist ψ a b c
    simp only [hf, mul_assoc, integral_const_mul]
    rw [← h]
    field_simp
  have hzero := hZS d (by omega) Ω hΩ U f (hUc.mono Set.inter_subset_left) hfm ⟨_, hfb⟩ heq
  refine integral_congr_ae ?_
  filter_upwards [hrho, hzero] with x h1 h2
  by_cases hx : x ∈ tsupport φ
  · have hxΩ := hs hx
    split_ifs with h0
    · rw [h1 hxΩ.1 h0, mul_one]
    · have hU0 : U x = 0 := le_antisymm (not_lt.1 h0) (hUb x hxΩ.1).1
      have := h2 hxΩ hU0
      simp only [hf, mul_eq_zero, neg_eq_zero, two_ne_zero, hd0, false_or] at this
      rw [this]
      ring
  · simp [image_eq_zero_of_notMem_tsupport hx]

end ArwPoint
