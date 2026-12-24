/-
The balance identity of the killed model at a finite scale, and the step functions on the cells of
side `1 / R`.
-/
import ArwPoint.PiecesB
import ArwPoint.GreenBox
import ArwStacks.GreenBasic

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks InnerProductSpace
open scoped ENNReal Topology

namespace ArwPoint.KilledEqAux

variable {d : ℕ}

lemma nbox_isCube (L : ℕ) : IsCube (nbox (0 : Site d) L) :=
  ⟨fun _ => -(L : ℤ), 2 * L + 1, by omega, nbox_eq_shift L⟩

/-! ### The identity at finite scale -/

noncomputable def odoK (lam : ℝ) [NeZero d] (L n : ℕ) (ins : Site d → ℕ → Instr d)
    (x : Site d) : ℕ :=
  ((arwModel d lam).jumps (nbox (0 : Site d) L) (Pi.single 0 n) ins x).toNat

noncomputable def occK (lam : ℝ) [NeZero d] (L n : ℕ) (ins : Site d → ℕ → Instr d)
    (x : Site d) : ℝ :=
  if (arwModel d lam).occ (nbox (0 : Site d) L) (Pi.single 0 n) ins x then 1 else 0

lemma discrete_eq [NeZero d] (hbp : LapByParts) (htup : KilledTupleC) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (L R n : ℕ) (hL : 2 ≤ L) (hR : 1 ≤ R) (ins : Site d → ℕ → Instr d)
    (hfin : ∀ x, odoV d (nbox (0 : Site d) L) (Pi.single 0 n, ins) x ≠ ⊤) (φ : E d → ℝ)
    (hg : ∀ y ∉ nbox (0 : Site d) (L - 2), φ (scaled R y) = 0) :
    (∀ x ∉ nbox (0 : Site d) L, odoK lam L n ins x = 0) ∧
    ∑ x ∈ nbox (0 : Site d) L, (odoK lam L n ins x : ℝ) * lapR (fun y => φ (scaled R y)) x
      = n * φ (scaled R (0 : Site d))
        - ∑ x ∈ nbox (0 : Site d) L, occK lam L n ins x * φ (scaled R x)
        + (R : ℝ) ^ d
          * stepSum ((arwModel d lam).arrow ins) L R (odoK lam L n ins) φ := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hcap : ∀ x ∈ nbox (0 : Site d) (L + 1 + 1), (odoK lam L n ins x : ℝ)
      ≤ (∑ y ∈ nbox (0 : Site d) (L + 1 + 1), (odoK lam L n ins y : ℝ)) * (R : ℝ) ^ 2 := by
    intro x hx
    have h1 := Finset.single_le_sum (f := fun y => (odoK lam L n ins y : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hx
    have h2 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hR)
    exact h1.trans (le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) h2)
  have ht := htup d (by omega) lam hlam _ (nbox_isCube L) _ _ hfin (L + 1) R _ hcap
  have hv : ∀ x ∉ nbox (0 : Site d) L, odoK lam L n ins x = 0 := fun x hx =>
    ht.vanish x (by simpa using hx)
  refine ⟨hv, ?_⟩
  set V := nbox (0 : Site d) L with hVdef
  set g : Site d → ℝ := fun y => φ (scaled R y) with hgdef
  set u := odoK lam L n ins with hudef
  have hsub : V ⊆ nbox (0 : Site d) (L + 1) := fun x hx => by
    rw [hVdef, mem_nbox_zero] at hx
    rw [mem_nbox_zero]
    exact fun i => by have := hx i; omega
  have hsub2 : nbox (0 : Site d) (L - 2) ⊆ V := fun x hx => by
    rw [mem_nbox_zero] at hx
    rw [hVdef, mem_nbox_zero]
    exact fun i => by have := hx i; omega
  obtain ⟨h1, h2⟩ := hbp d (by omega) ((arwModel d lam).arrow ins) u (L + 1) (by omega) g
    (fun y hy => hg y fun h => hy (by
      rw [mem_nbox_zero] at h ⊢
      exact fun i => by have := h i; omega))
  have h4 : ∑ x ∈ V, (u x : ℝ) * lapR g x
      = ∑ x ∈ nbox (0 : Site d) (L + 1), (u x : ℝ) * lapR g x :=
    Finset.sum_subset hsub fun x _ hx => by rw [hv x hx, Nat.cast_zero, zero_mul]
  have h5 : ∑ x ∈ V, lap u x * g x = ∑ x ∈ nbox (0 : Site d) (L + 1), lap u x * g x :=
    Finset.sum_subset hsub fun x _ hx => by
      rw [show g x = 0 from hg x fun h => hx (hsub2 h), mul_zero]
  have h6 : ∀ x ∈ V, lap u x * g x
      = (((Pi.single 0 n : Site d → ℕ) x : ℕ) : ℝ) * g x - occK lam L n ins x * g x
        + divE ((arwModel d lam).arrow ins) u x * g x := by
    intro x hx
    have h := ht.balance x (by simpa [hVdef] using hx) (by simpa using hx)
    have h' : lap u x = (((Pi.single 0 n : Site d → ℕ) x : ℕ) : ℝ) - occK lam L n ins x
        + divE ((arwModel d lam).arrow ins) u x := by
      refine h.trans ?_
      simp only [input, Finset.notMem_empty, ite_false, add_zero]
      rfl
    rw [h']
    ring
  have h7 : ∑ x ∈ V, (((Pi.single 0 n : Site d → ℕ) x : ℕ) : ℝ) * g x = n * g 0 := by
    rw [Finset.sum_eq_single 0]
    · rw [Pi.single_eq_same]
    · intro x _ hx
      rw [Pi.single_eq_of_ne hx, Nat.cast_zero, zero_mul]
    · intro h
      exact absurd (by rw [hVdef, mem_nbox_zero]; exact fun i => by simp) h
  have h8 : ∑ x ∈ V, divE ((arwModel d lam).arrow ins) u x * g x
      = (R : ℝ) ^ d * stepSum ((arwModel d lam).arrow ins) L R u φ := by
    rw [Finset.sum_subset hsub fun x _ hx => by
      rw [show g x = 0 from hg x fun h => hx (hsub2 h), mul_zero], h2]
    unfold stepSum
    rw [mul_div_cancel₀ _ (pow_ne_zero d hR0.ne')]
    refine (Finset.sum_subset hsub fun x _ hx => Finset.sum_eq_zero fun e _ => ?_).symm
    rw [hv x hx]
    simp [disc]
  rw [h4, ← h1, ← h5, Finset.sum_congr rfl h6, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    h7, h8]

/-! ### Lattice cells -/

noncomputable def cell (R : ℕ) (x : E d) : Site d := fun i => ⌊(R : ℝ) * x i⌋

lemma cell_near (R : ℕ) (x : E d) (i : Fin d) :
    |(cell R x i : ℝ) - R * x i| ≤ 1 := by
  have h1 := Int.floor_le ((R : ℝ) * x i)
  have h2 := Int.sub_one_lt_floor ((R : ℝ) * x i)
  rw [abs_le]
  unfold cell
  constructor <;> linarith

lemma cell_integral {R : ℕ} (hR : 1 ≤ R) (V : Finset (Site d)) (F : Site d → ℝ)
    (hF : ∀ y ∉ V, F y = 0) :
    Integrable (fun x : E d => F (cell R x)) volume ∧
      ∫ x : E d, F (cell R x) = (∑ y ∈ V, F y) / (R : ℝ) ^ d := by
  classical
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set S : Site d → Set (E d) := fun y => WithLp.ofLp ⁻¹'
    Set.univ.pi fun i => Set.Ico ((y i : ℝ) / R) (((y i : ℝ) + 1) / R) with hS
  have hmem : ∀ (x : E d) y, x ∈ S y ↔ cell R x = y := by
    intro x y
    simp only [hS, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico, funext_iff, cell,
      Int.floor_eq_iff]
    refine forall_congr' fun i => and_congr ?_ ?_
    · rw [div_le_iff₀' hR0]
    · rw [lt_div_iff₀' hR0]
  have hbox : ∀ y : Site d, MeasurableSet
      (Set.univ.pi fun i => Set.Ico ((y i : ℝ) / R) (((y i : ℝ) + 1) / R)) := fun y =>
    MeasurableSet.univ_pi fun i => measurableSet_Ico
  have hvol : ∀ y, volume (S y) = ENNReal.ofReal ((1 / (R : ℝ)) ^ d) := by
    intro y
    refine ((PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (hbox y).nullMeasurableSet).trans ?_
    have h : ∀ i, ((y i : ℝ) + 1) / R - (y i : ℝ) / R = 1 / R := fun i => by ring
    simp only [Real.volume_pi_Ico, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity)]
  have hSm : ∀ y, MeasurableSet (S y) := fun y =>
    (hbox y).preimage (PiLp.volume_preserving_ofLp (Fin d)).measurable
  have hsum : (fun x : E d => F (cell R x))
      = fun x => ∑ y ∈ V, (S y).indicator (fun _ => F y) x := by
    funext x
    simp only [Set.indicator_apply, hmem]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact hF _ h
  have hint : ∀ y ∈ V, Integrable ((S y).indicator fun _ => F y) volume := fun y _ =>
    (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top)).integrable_indicator (hSm y)
  rw [hsum]
  refine ⟨integrable_finsetSum V hint, ?_⟩
  rw [integral_finsetSum V hint, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_indicator_const _ (hSm y), measureReal_def, hvol,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, one_div_pow]
  ring

lemma tendsto_cell (R : ℕ → ℕ) (hR : Tendsto R atTop atTop) (hR1 : ∀ k, 1 ≤ R k)
    (x : E d) : Tendsto (fun k => scaled (R k) (cell (R k) x)) atTop (𝓝 x) := by
  have h : Tendsto (fun k => fun i => (cell (R k) x i : ℝ) / R k) atTop (𝓝 (WithLp.ofLp x)) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have h0 : Tendsto (fun k => x i - ((R k : ℝ))⁻¹) atTop (𝓝 (x i - 0)) :=
      tendsto_const_nhds.sub (tendsto_natCast_atTop_atTop.comp hR).inv_tendsto_atTop
    rw [sub_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun k => ?_)
      (fun k => ?_)
    all_goals
      have hk : (0 : ℝ) < R k := by exact_mod_cast hR1 k
      simp only [cell]
    · rw [le_div_iff₀ hk, sub_mul, inv_mul_cancel₀ hk.ne']
      have := Int.sub_one_lt_floor ((R k : ℝ) * x i)
      linarith
    · rw [div_le_iff₀ hk]
      have := Int.floor_le ((R k : ℝ) * x i)
      linarith
  exact ((PiLp.continuous_toLp 2 _).tendsto _).comp h

/-! ### Limits of the sums -/

lemma integral_le_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ} {U : α → ℝ} {c : ℝ} (hF : ∀ k, Integrable (F k) μ) (hF0 : ∀ k x, 0 ≤ F k x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => F k x) atTop (𝓝 (U x)))
    (hc : ∀ᶠ k in atTop, ∫ x, F k x ∂μ ≤ c) : Integrable U μ ∧ ∫ x, U x ∂μ ≤ c := by
  have hm : AEStronglyMeasurable U μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hF k).1) hlim
  have h0 : ∀ᵐ x ∂μ, 0 ≤ U x := hlim.mono fun x hx => ge_of_tendsto' hx fun k => hF0 k x
  have hc0 : 0 ≤ c := by
    obtain ⟨k, hk⟩ := hc.exists
    exact (integral_nonneg (hF0 k)).trans hk
  have h : ∫⁻ x, ENNReal.ofReal (U x) ∂μ ≤ ENNReal.ofReal c := by
    have h1 : ∫⁻ x, ENNReal.ofReal (U x) ∂μ
        = ∫⁻ x, liminf (fun k => ENNReal.ofReal (F k x)) atTop ∂μ :=
      lintegral_congr_ae (hlim.mono fun x hx => (ENNReal.tendsto_ofReal hx).liminf_eq.symm)
    rw [h1]
    refine (lintegral_liminf_le' fun k => (hF k).1.aemeasurable.ennreal_ofReal).trans ?_
    refine liminf_le_of_frequently_le' (hc.mono fun k hk => ?_).frequently
    rw [← ofReal_integral_eq_lintegral_ofReal (hF k) (Eventually.of_forall (hF0 k))]
    exact ENNReal.ofReal_le_ofReal hk
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal h0).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
  exact ENNReal.toReal_le_of_le_ofReal hc0 h

end ArwPoint.KilledEqAux
