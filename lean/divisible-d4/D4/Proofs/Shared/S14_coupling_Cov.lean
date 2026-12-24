import D4.Proofs.Shared.S14_coupling_Gauss
import D4.Proofs.Shared.S14_coupling_Kernel

/-!
# Variances of increments of the lattice fields
-/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {χ : 𝓢(ℝ, ℝ)} {B C N : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ}

lemma S14_coupling_gh (H : IsLatticeInput χ N P h Fl) (s : ℝ) (x : Z4) :
    HasGaussianLaw (h s x) P := by
  have := S14_coupling_gsum H.gaussian (fun _ : Unit => Sum.inl (s, x)) (fun _ => 1)
  simpa using this

lemma S14_coupling_gF (H : IsLatticeInput χ N P h Fl) (x : Z4) :
    HasGaussianLaw (Fl x) P := by
  have := S14_coupling_gsum H.gaussian (fun _ : Unit => Sum.inr x) (fun _ => 1)
  simpa using this

/-- The time clamped to `[0, V N]`. -/
noncomputable def S14_coupling_cl (χ : 𝓢(ℝ, ℝ)) (N s : ℝ) : ℝ := max 0 (min s (Vsc χ N))

/-- `∫_N^∞ (K_t(0) - K_t(z)) dt/t`. -/
noncomputable def S14_coupling_T (χ : 𝓢(ℝ, ℝ)) (N : ℝ) (z : Z4) : ℝ :=
  ∫ t in Set.Ioi N, (Klat χ t 0 - Klat χ t z) / t

lemma S14_coupling_covF (K : S14_coupling_K χ B C) (hN : 1 ≤ N) (x y : Z4) :
    covF χ N x y = S14_coupling_T χ N x + S14_coupling_T χ N y - S14_coupling_T χ N (x - y) := by
  have i1 := (S14_coupling_tail K x hN).1
  have i2 := (S14_coupling_tail K y hN).1
  have i3 := (S14_coupling_tail K (x - y) hN).1
  have i12 : IntegrableOn (fun t => (Klat χ t 0 - Klat χ t x) / t
      + (Klat χ t 0 - Klat χ t y) / t) (Set.Ioi N) := i1.add i2
  unfold covF S14_coupling_T
  rw [← integral_add i1 i2, ← integral_sub i12 i3]
  congr 1
  funext t
  ring

lemma S14_coupling_incr_F (K : S14_coupling_K χ B C) (H : IsLatticeInput χ N P h Fl)
    (hN : 1 ≤ N) (x y : Z4) :
    ∫ ω, (Fl x ω - Fl y ω) ^ 2 ∂P = 2 * S14_coupling_T χ N (x - y) := by
  have mx := (S14_coupling_gF H x).memLp_two
  have my := (S14_coupling_gF H y).memLp_two
  have ixx : Integrable (fun ω => Fl x ω * Fl x ω) P := mx.integrable_mul mx
  have iyy : Integrable (fun ω => Fl y ω * Fl y ω) P := my.integrable_mul my
  have ixy : Integrable (fun ω => 2 * (Fl x ω * Fl y ω)) P := (mx.integrable_mul my).const_mul 2
  have i1 : Integrable (fun ω => Fl x ω * Fl x ω + Fl y ω * Fl y ω) P := ixx.add iyy
  have e : (fun ω => (Fl x ω - Fl y ω) ^ 2)
      = fun ω => (Fl x ω * Fl x ω + Fl y ω * Fl y ω) - 2 * (Fl x ω * Fl y ω) := by
    funext ω; ring
  rw [e, integral_sub i1 ixy, integral_add ixx iyy, integral_const_mul, H.cov_F, H.cov_F,
    H.cov_F, S14_coupling_covF K hN, S14_coupling_covF K hN, S14_coupling_covF K hN]
  have T0 : S14_coupling_T χ N 0 = 0 := by simp [S14_coupling_T]
  rw [sub_self, sub_self, T0]
  ring

lemma S14_coupling_sq_F (K : S14_coupling_K χ B C) (H : IsLatticeInput χ N P h Fl)
    (hN : 1 ≤ N) (x : Z4) : ∫ ω, Fl x ω ^ 2 ∂P = 2 * S14_coupling_T χ N x := by
  have := S14_coupling_incr_F K H hN x 0
  simpa [H.F_zero] using this

lemma S14_coupling_T_le (K : S14_coupling_K χ B C) (hN : 1 ≤ N) (z : Z4) :
    2 * S14_coupling_T χ N z ≤ C * ‖toE z‖ ^ 2 / N ^ 2 := by
  have h := (S14_coupling_tail K z hN).2.2
  have e : C * ‖toE z‖ ^ 2 / N ^ 2 = 2 * (C * ‖toE z‖ ^ 2 / (2 * N ^ 2)) := by ring
  rw [e]
  unfold S14_coupling_T
  linarith

lemma S14_coupling_clmem (K : S14_coupling_K χ B C) (hN : 0 ≤ N) (s : ℝ) :
    S14_coupling_cl χ N s ∈ Set.Icc 0 (Vsc χ N) :=
  ⟨le_max_left _ _, max_le (S14_coupling_tauV K hN).1 (min_le_right _ _)⟩

lemma S14_coupling_prod_h (K : S14_coupling_K χ B C) (H : IsLatticeInput χ N P h Fl)
    (hN : 0 ≤ N) (s r : ℝ) (x y : Z4) :
    ∫ ω, h s x ω * h r y ω ∂P
      = covH χ N (S14_coupling_cl χ N s) (S14_coupling_cl χ N r) x y := by
  rw [← H.cov_h _ (S14_coupling_clmem K hN s) _ (S14_coupling_clmem K hN r) x y]
  congr 1
  funext ω
  rw [H.clamp s, H.clamp r]
  rfl

/-- Variance of an increment of `h`. -/
lemma S14_coupling_incr_h (K : S14_coupling_K χ B C) (H : IsLatticeInput χ N P h Fl)
    (hN : 0 < N) (s r : ℝ) (x y : Z4) :
    ∫ ω, (h s x ω - h r y ω) ^ 2 ∂P
      = |S14_coupling_cl χ N s - S14_coupling_cl χ N r|
        + 2 * ∫ t in Set.Ioc (tau χ (Vsc χ N
            - min (S14_coupling_cl χ N s) (S14_coupling_cl χ N r))) N,
          (Klat χ t 0 - Klat χ t (x - y)) / t := by
  have ms := (S14_coupling_gh H s x).memLp_two
  have mr := (S14_coupling_gh H r y).memLp_two
  have iss : Integrable (fun ω => h s x ω * h s x ω) P := ms.integrable_mul ms
  have irr : Integrable (fun ω => h r y ω * h r y ω) P := mr.integrable_mul mr
  have isr : Integrable (fun ω => 2 * (h s x ω * h r y ω)) P := (ms.integrable_mul mr).const_mul 2
  have i1 : Integrable (fun ω => h s x ω * h s x ω + h r y ω * h r y ω) P := iss.add irr
  have e : (fun ω => (h s x ω - h r y ω) ^ 2)
      = fun ω => (h s x ω * h s x ω + h r y ω * h r y ω) - 2 * (h s x ω * h r y ω) := by
    funext ω; ring
  rw [e, integral_sub i1 isr, integral_add iss irr, integral_const_mul,
    S14_coupling_prod_h K H hN.le, S14_coupling_prod_h K H hN.le,
    S14_coupling_prod_h K H hN.le]
  have cs := S14_coupling_clmem K hN.le s
  have cr := S14_coupling_clmem K hN.le r
  set a := S14_coupling_cl χ N s
  set b := S14_coupling_cl χ N r
  -- the diagonal values
  have diag : ∀ c ∈ Set.Icc 0 (Vsc χ N),
      (0 ≤ tau χ (Vsc χ N - c) ∧ tau χ (Vsc χ N - c) ≤ N) ∧
      ∫ t in Set.Ioc (tau χ (Vsc χ N - c)) N, Klat χ t 0 / t = c := by
    intro c hc
    have h0 : 0 ≤ Vsc χ N - c := by linarith [hc.2]
    have t1 := K.tau _ h0
    have t2 : tau χ (Vsc χ N - c) ≤ N := S14_coupling_tau_le K h0 hN.le (by linarith [hc.1])
    refine ⟨⟨t1.1, t2⟩, ?_⟩
    rw [S14_coupling_int0 K t1.1 t2 hN, t1.2]
    ring
  have dd : ∀ c ∈ Set.Icc 0 (Vsc χ N), ∀ z : Z4, covH χ N c c z z = c := by
    intro c hc z
    unfold covH
    rw [min_self, sub_self]
    exact (diag c hc).2
  have mm : min a b ∈ Set.Icc 0 (Vsc χ N) :=
    ⟨le_min cs.1 cr.1, (min_le_left _ _).trans cs.2⟩
  obtain ⟨⟨m0, -⟩, mi⟩ := diag _ mm
  have j0 := S14_coupling_intK K 0 m0 hN
  have j1 := S14_coupling_intK K (x - y) m0 hN
  have split : ∫ t in Set.Ioc (tau χ (Vsc χ N - min a b)) N,
        (Klat χ t 0 - Klat χ t (x - y)) / t
      = min a b - covH χ N a b x y := by
    unfold covH
    have e2 : (fun t => (Klat χ t 0 - Klat χ t (x - y)) / t)
        = fun t => Klat χ t 0 / t - Klat χ t (x - y) / t := by funext t; ring
    rw [e2, integral_sub j0 j1, mi]
  rw [dd a cs x, dd b cr y, split]
  have : |a - b| = a + b - 2 * min a b := by
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right hab, abs_of_nonneg (by linarith)]; ring
  rw [this]
  ring

lemma S14_coupling_sq_h (K : S14_coupling_K χ B C) (H : IsLatticeInput χ N P h Fl)
    (hN : 0 < N) (s : ℝ) (x : Z4) :
    ∫ ω, h s x ω ^ 2 ∂P = S14_coupling_cl χ N s := by
  have e : (fun ω => h s x ω ^ 2) = fun ω => (h s x ω - h 0 x ω) ^ 2
      + 2 * (h s x ω * h 0 x ω) - h 0 x ω * h 0 x ω := by
    funext ω; ring
  have c0 : S14_coupling_cl χ N 0 = 0 := max_eq_left (min_le_left _ _)
  have ms := (S14_coupling_gh H s x).memLp_two
  have m0 := (S14_coupling_gh H 0 x).memLp_two
  have i1 : Integrable (fun ω => (h s x ω - h 0 x ω) ^ 2) P := (ms.sub m0).integrable_sq
  have i2 : Integrable (fun ω => 2 * (h s x ω * h 0 x ω)) P := (ms.integrable_mul m0).const_mul 2
  have i3 : Integrable (fun ω => h 0 x ω * h 0 x ω) P := m0.integrable_mul m0
  have i12 : Integrable (fun ω => (h s x ω - h 0 x ω) ^ 2 + 2 * (h s x ω * h 0 x ω)) P := i1.add i2
  rw [e, integral_sub i12 i3, integral_add i1 i2, integral_const_mul,
    S14_coupling_incr_h K H hN, S14_coupling_prod_h K H hN.le, S14_coupling_prod_h K H hN.le, c0]
  have cs := S14_coupling_clmem K hN.le s
  have hz : covH χ N 0 0 x x = 0 ∧ covH χ N (S14_coupling_cl χ N s) 0 x x = 0 := by
    have V0 := (S14_coupling_tauV K hN.le)
    constructor <;> unfold covH <;>
      simp only [min_self, min_eq_right cs.1, sub_zero, V0.2, Set.Ioc_self,
        Measure.restrict_empty, integral_zero_measure]
  rw [hz.1, hz.2]
  simp [abs_of_nonneg cs.1]

end D4
