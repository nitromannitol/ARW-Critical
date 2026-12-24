/-
Compactness of the rescaled odometers (`l:compact`, l.825-851) from the interpolation, the bounds of a
limit, the asymptotic equicontinuity and Arzelà-Ascoli.
-/
import ArwPoint.PiecesB

open Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology

namespace ArwPoint

variable {d : ℕ}

private lemma isOpen_cube (A : ℝ) : IsOpen (openCube d A) := by
  have h : openCube d A = ⋂ i, {x : E d | |x i| < A} := by
    ext x
    simp [openCube]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (PiLp.continuous_apply 2 _ i).abs continuous_const

/-- A scaled corner of the cell of `x` is within `d / R` of `x`. -/
private lemma norm_corner_sub_le (x : E d) {R : ℕ} (hR : 1 ≤ R) (σ : Fin d → Bool) :
    ‖scaled R (fun i => ⌊(R : ℝ) * x i⌋ + if σ i then 1 else 0) - x‖ ≤ (d : ℝ) / R := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hi : ∀ i : Fin d,
      ‖(scaled R (fun i => ⌊(R : ℝ) * x i⌋ + if σ i then 1 else 0) - x) i‖ ^ 2
        ≤ (1 / (R : ℝ)) ^ 2 := by
    intro i
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h1 := Int.floor_le ((R : ℝ) * x i)
    have h2 := Int.lt_floor_add_one ((R : ℝ) * x i)
    have h3 : (scaled R (fun i => ⌊(R : ℝ) * x i⌋ + if σ i then 1 else 0) - x) i
        = ((⌊(R : ℝ) * x i⌋ : ℝ) + (if σ i then 1 else 0) - (R : ℝ) * x i) / R := by
      simp only [scaled, PiLp.sub_apply]
      push_cast
      field_simp
    rw [h3, Real.norm_eq_abs, abs_div, abs_of_pos hR0]
    gcongr
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  calc _ ≤ ∑ _i : Fin d, (1 / (R : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => hi i
    _ = (d : ℝ) * (1 / (R : ℝ)) ^ 2 := by simp
    _ ≤ (d : ℝ) ^ 2 * (1 / (R : ℝ)) ^ 2 := by
      gcongr
      exact_mod_cast Nat.le_self_pow two_ne_zero d
    _ = ((d : ℝ) / R) ^ 2 := by ring

/-- On the open cube the rescaled odometer takes values in `[0, M]`. -/
private lemma U_mem (hI : InterpProps) {m : Model d} (s : Seq m) {A M : ℝ} (k : ℕ)
    (hR : 1 ≤ s.R k)
    (hst : Stabilizes m ⌈A * s.R k⌉₊ M (s.R k) (s.ν0 k) (s.ω k) (s.t k)) {x : E d}
    (hx : x ∈ openCube d A) : s.U k x ∈ Set.Icc 0 M := by
  have hR0 : (0 : ℝ) < s.R k := by exact_mod_cast hR
  have h := (hI d (fun z => ((s.t k).u z : ℝ)) (s.R k) hR).2.2 x 0 (M * (s.R k : ℝ) ^ 2) fun σ => by
    refine ⟨Nat.cast_nonneg _, hst.cap _ (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_)⟩
    have hN : A * s.R k ≤ (⌈A * s.R k⌉₊ : ℝ) := Nat.le_ceil _
    obtain ⟨h1, h2⟩ := abs_lt.1 (hx i)
    have h3 : -((⌈A * s.R k⌉₊ : ℕ) : ℤ) ≤ ⌊(s.R k : ℝ) * x i⌋ := by
      refine Int.le_floor.2 ?_
      push_cast
      nlinarith
    have h4 : ⌊(s.R k : ℝ) * x i⌋ < ((⌈A * s.R k⌉₊ : ℕ) : ℤ) := by
      refine Int.floor_lt.2 ?_
      push_cast
      nlinarith
    simp only [Pi.zero_apply]
    split_ifs <;> omega
  unfold Seq.U
  exact ⟨div_nonneg h.1 (by positivity), (div_le_iff₀ (by positivity)).2 h.2⟩

/-- The asymptotic equicontinuity of the odometers passes to their interpolations. -/
private lemma U_equicont (hI : InterpProps) (hEq : EquicontC) [NeZero d] (hd : 1 ≤ d) (m : Model d)
    {A M p : ℝ} (hA : 0 < A) (hM : 1 ≤ M) (hp : 0 ≤ p) (s : Seq m) (hs : s.Basic A M p)
    {Kc : Set (E d)} (hKc : IsCompact Kc) (hKO : Kc ⊆ openCube d A) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧
      ∀ᶠ k in atTop, ∀ x ∈ Kc, ∀ y ∈ Kc, ‖x - y‖ ≤ θ → |s.U k x - s.U k y| ≤ ε := by
  obtain ⟨r, hr, hrO⟩ := hKc.exists_cthickening_subset_open (isOpen_cube A) hKO
  obtain ⟨θ, hθ, hev⟩ := hEq d hd m A M p hA hM hp s hs _ (hKc.cthickening (r := r)) hrO
    (ε / 2) (by positivity)
  refine ⟨θ / 2, by positivity, ?_⟩
  have hlim : Tendsto (fun k => (d : ℝ) / s.R k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hs.1)
  filter_upwards [hev, hlim.eventually_le_const hr,
    hlim.eventually_le_const (show 0 < θ / 4 by positivity)] with k hk hkr hkθ
  intro x hx y hy hxy
  have hR := hs.2.1 k
  have hR0 : (0 : ℝ) < s.R k := by exact_mod_cast hR
  -- every corner of the cells of `x` and `y` is compared with one corner of the cell of `x`
  let c (z : E d) (σ : Fin d → Bool) : Site d :=
    fun i => ⌊(s.R k : ℝ) * z i⌋ + if σ i then 1 else 0
  have hc (z : E d) (σ) : ‖scaled (s.R k) (c z σ) - z‖ ≤ (d : ℝ) / s.R k :=
    norm_corner_sub_le z hR σ
  have hmem (z : E d) (hz : z ∈ Kc) (σ) : scaled (s.R k) (c z σ) ∈ Metric.cthickening r Kc :=
    Metric.mem_cthickening_of_dist_le _ z r Kc hz (by rw [dist_eq_norm]; exact (hc z σ).trans hkr)
  set c0 := c x fun _ => false
  have hnear (z : E d) (hz : z ∈ Kc) (hzx : ‖z - x‖ ≤ θ / 2) (σ) :
      ((s.t k).u (c z σ) : ℝ) ∈ Set.Icc (((s.t k).u c0 : ℝ) - ε / 2 * (s.R k : ℝ) ^ 2)
        (((s.t k).u c0 : ℝ) + ε / 2 * (s.R k : ℝ) ^ 2) := by
    have hdist : ‖scaled (s.R k) (c z σ) - scaled (s.R k) c0‖ ≤ θ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (scaled (s.R k) (c z σ)) z (scaled (s.R k) c0)
      have h2 := norm_sub_le_norm_sub_add_norm_sub z x (scaled (s.R k) c0)
      have h3 : ‖x - scaled (s.R k) c0‖ ≤ (d : ℝ) / s.R k := by
        rw [norm_sub_rev]; exact hc x _
      linarith [hc z σ]
    have h := abs_le.1 (hk _ _ (hmem z hz σ) (hmem x hx _) hdist)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hbox (z : E d) (hz : z ∈ Kc) (hzx : ‖z - x‖ ≤ θ / 2) :=
    (hI d (fun w => ((s.t k).u w : ℝ)) (s.R k) hR).2.2 z _ _ (hnear z hz hzx)
  have h1 := hbox x hx (by rw [sub_self, norm_zero]; positivity)
  have h2 := hbox y hy (by rw [norm_sub_rev]; exact hxy)
  unfold Seq.U
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (s.R k : ℝ) ^ 2),
    div_le_iff₀ (by positivity), abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem CompactAsm_holds : CompactAsm := by
  intro hI hLB hEq hAA d hd m A M p hA hM hp s hs φ hφ
  have : NeZero d := ⟨by omega⟩
  have hR1 := hs.2.1
  have hst := hs.2.2.1
  obtain ⟨ψ, hψ, U, hloc, hcont⟩ := hAA d (openCube d A) (isOpen_cube A) (fun k => s.U (φ k))
    (fun k => (hI d _ _ (hR1 _)).1.div_const _)
    (fun Kc _ hKO => ⟨M, Eventually.of_forall fun k x hx => by
      have h := U_mem hI s (φ k) (hR1 _) (hst _) (hKO hx)
      exact abs_le.2 ⟨by linarith [h.1], h.2⟩⟩)
    (fun Kc hKc hKO ε hε => by
      obtain ⟨θ, hθ, hev⟩ := U_equicont hI hEq hd m hA hM hp s hs hKc hKO hε
      exact ⟨θ, hθ, hφ.tendsto_atTop.eventually hev⟩)
  refine ⟨ψ, hψ, U, hloc, hcont, ?_, ?_⟩
  · exact hLB hI d m A M hA (by linarith)
      ⟨fun k => s.R (φ (ψ k)), fun k => s.ν0 (φ (ψ k)), fun k => s.ω (φ (ψ k)),
        fun k => s.t (φ (ψ k))⟩
      (hs.1.comp (hφ.comp hψ).tendsto_atTop) (fun _ => hR1 _) (fun _ => hst _) U
      fun x hx => hloc.tendsto_at hx
  · rintro x hx ⟨z, hz, hzx⟩
    have hg : Tendsto (fun k => scaled (s.R (φ (ψ k))) (z k)) atTop (𝓝[openCube d A] x) :=
      tendsto_nhdsWithin_iff.2 ⟨hzx, hzx.eventually ((isOpen_cube A).mem_nhds hx)⟩
    refine tendsto_nhds_unique (hloc.tendsto_comp (hcont x hx) hx hg)
      (tendsto_const_nhds.congr fun k => ?_)
    have h := (hI d (fun w => ((s.t (φ (ψ k))).u w : ℝ)) _ (hR1 (φ (ψ k)))).2.1 (z k)
    rw [(hst _).vanish _ (hz k), Nat.cast_zero] at h
    unfold Seq.U
    rw [h, zero_div]

end ArwPoint
