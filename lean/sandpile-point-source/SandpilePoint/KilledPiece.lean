/-
The convergence of the killed odometer of activated random walk on the woven instruction lists.
If the probabilities of a deviation from the profile did not decay exponentially, a diagonal
sequence would give deviating configurations which avoid all the exceptional events. A subsequence
of their rescaled odometers converges, the limit solves the singular equation, so it is the
profile: a contradiction with uniform convergence on the compact set.

The proof and its two private lemmas are copied from ArwPoint/KilledAsm.lean of arw-point-source
at commit ad3ed2e, with the law of the woven lists in place of the law of the instructions of
activated random walk.
-/
import SandpilePoint.Pieces
import ArwDensity.StackProb
import ArwStacks.BNet
import ArwStacks.LeastExists

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped Topology NNReal ENNReal Classical

namespace SandpilePoint

/-- The Green function of the walk killed outside a finite set is nonnegative. -/
private lemma greenAt_nonneg_of_finset (d : ℕ) [NeZero d] (V : Finset (Site d)) (x y : Site d) :
    0 ≤ greenAt d V x y := by
  unfold greenAt
  split_ifs with h
  · unfold greenMat
    rw [← GridNetWalk_holds d V]
    exact Least.green_nonneg _ (GridTransient_holds d V) _ _
  · exact le_rfl

/-- The integer `R = ⌊n^(1/d)⌋` satisfies `1 ≤ R` and `R^d ≤ n < (R+1)^d`. -/
private lemma root_bounds {d n : ℕ} (hd : d ≠ 0) (hn : 1 ≤ n) :
    let R := ⌊(n : ℝ) ^ ((d : ℝ)⁻¹)⌋₊
    1 ≤ R ∧ R ^ d ≤ n ∧ n < (R + 1) ^ d := by
  intro R
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpow : ((n : ℝ) ^ ((d : ℝ)⁻¹)) ^ d = n := Real.rpow_inv_natCast_pow hn0 hd
  have h0 : 0 ≤ (n : ℝ) ^ ((d : ℝ)⁻¹) := Real.rpow_nonneg hn0 _
  refine ⟨?_, ?_, ?_⟩
  · refine Nat.le_floor ?_
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  · have h1 : (R : ℝ) ^ d ≤ n := by
      calc (R : ℝ) ^ d ≤ ((n : ℝ) ^ ((d : ℝ)⁻¹)) ^ d :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le h0) d
        _ = n := hpow
    exact_mod_cast h1
  · have h1 : (n : ℝ) < ((R : ℝ) + 1) ^ d := by
      calc (n : ℝ) = ((n : ℝ) ^ ((d : ℝ)⁻¹)) ^ d := hpow.symm
        _ < ((R : ℝ) + 1) ^ d := pow_lt_pow_left₀ (Nat.lt_floor_add_one _) h0 hd
    exact_mod_cast h1

/-- Proposition `killed_conv` for activated random walk on the woven lists: the rescaled killed
odometer of the point source is uniformly close to the profile on compact sets away from the
origin, outside an event of exponentially small probability. -/
theorem KilledPiece_holds : KilledPiece := by
  intro hWF hGB hGS hGN hBF hTC hDE hKC hKE hSU d _ hd ρ hρ hρ0 hconc K hK Ks hKs h0 δ hδ
  have hd0 : d ≠ 0 := NeZero.ne d
  have hprob : IsProbabilityMeasure (wovenMeasure d) := (hWF d).1
  have hK4 : (4 : ℝ) < K := by
    have hcrit : 0 ≤ critRad d ρ :=
      Real.rpow_nonneg (mul_nonneg ENNReal.toReal_nonneg hρ0.le) _
    linarith
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  have hKpos : (0 : ℝ) < K := by linarith
  obtain ⟨D, hDc, hDt, hDd⟩ := hTC d K hKpos
  -- the sum of the global bound
  obtain ⟨⟨C, hC⟩, -, -⟩ := hGS d hd K hK1
  -- the exceptional events
  set B : Set (Site d → ℕ → Instr d) := {ins | ∃ R n : ℕ, ∃ x : Site d,
    odoV d (nbox (0 : Site d) (K * R)) (Pi.single 0 n, ins) x = ⊤} with hB
  have hB0 : wovenMeasure d B = 0 := by
    have h : ∀ᵐ ins ∂wovenMeasure d, ∀ R n : ℕ, ∀ x : Site d,
        odoV d (nbox (0 : Site d) (K * R)) (Pi.single 0 n, ins) x ≠ ⊤ := by
      rw [ae_all_iff]
      intro R
      rw [ae_all_iff]
      intro n
      filter_upwards [hBF d (by omega) (nbox (0 : Site d) (K * R)) (Pi.single 0 n)] with ins h
      exact h.2
    rw [ae_iff] at h
    refine measure_mono_null (fun ins hins => ?_) h
    obtain ⟨R, n, x, hx⟩ := hins
    exact fun hall => hall R n x hx
  obtain ⟨T', hT'e, hT'⟩ := hKC d hd K hK1 ρ hρ hρ0 hconc
  set G : ℕ → Set (Site d → ℕ → Instr d) := fun R => {ins | ∃ n : ℕ, n < (R + 1) ^ d ∧
    ∃ x ∈ nbox (0 : Site d) (K * R),
      ¬ (arwModel d 1).jumps (nbox (0 : Site d) (K * R)) (Pi.single 0 n) ins x
        ≤ (⌊2 * (n : ℝ) * greenAt d (nbox (0 : Site d) (K * R)) 0 x + (R : ℝ) ^ 2⌋₊ : ℕ∞)} with hG
  have hGe : ExpSmall (wovenMeasure d) G := hGB d hd K hK1
  have : Countable D := hDc.to_subtype
  set N : D × ℕ → ℕ → Set (Site d → ℕ → Instr d) := fun j R => {ins | ∃ n : ℕ, n < (R + 1) ^ d ∧
    let u := fun x =>
      ((arwModel d 1).jumps (nbox (0 : Site d) (K * R)) (Pi.single 0 n) ins x).toNat
    (∑ x ∈ nbox (0 : Site d) (K * R), (u x : ℝ)) ≤ C * (R : ℝ) ^ (d + 2) ∧
      1 / ((j.2 : ℝ) + 1) < |stepSum ((arwModel d 1).arrow ins) (K * R) R u j.1.1|} with hN
  have hNe : ∀ j, ExpSmall (wovenMeasure d) (N j) := fun j =>
    hGN d hd K hK1 j.1.1 (hDt _ j.1.2).1 (hDt _ j.1.2).2.1 C _ (by positivity)
  let F : Unit ⊕ (D × ℕ) ⊕ ℕ → ℕ → Set (Site d → ℕ → Instr d) :=
    Sum.elim (fun _ => G) (Sum.elim N T')
  have hFe : ∀ j, ExpSmall (wovenMeasure d) (F j) := by
    rintro (_ | j | i)
    exacts [hGe, hNe j, hT'e i]
  obtain ⟨e, he⟩ := exists_surjective_nat (Unit ⊕ (D × ℕ) ⊕ ℕ)
  -- the deviations
  let dev : ℕ → ℕ → (Site d → ℕ → Instr d) → Prop := fun R n ins => ∃ x ∈ Ks, δ <
    |interp (fun z =>
        (((arwModel d 1).jumps (nbox (0 : Site d) (K * R)) (Pi.single 0 n) ins z).toNat : ℝ)) R x
      / (R : ℝ) ^ 2 - profile d ρ x|
  let Ev : ℕ → Set (Site d → ℕ → Instr d) := fun R =>
    {ins | ins ∉ B ∧ ∃ n : ℕ, R ^ d ≤ n ∧ n < (R + 1) ^ d ∧ dev R n ins}
  have hEv : ExpSmall (wovenMeasure d) Ev := by
    by_contra hbad
    obtain ⟨R, hRm, hR1, ω, hωE, hωT⟩ :=
      hDE _ (wovenMeasure d) Ev (fun i => F (e i)) (fun i => hFe _) hbad
    have hav : ∀ j, ∀ᶠ k in atTop, ω k ∉ F j (R k) := by
      intro j
      obtain ⟨i, rfl⟩ := he j
      exact hωT i
    choose hnB n hn1 hn2 hdev using hωE
    have hRt : Tendsto R atTop atTop := hRm.tendsto_atTop
    obtain ⟨ψ, hψ, U, ηb, hlim⟩ :=
      hT' R n ω hRt hR1 hn2 (fun i => hav (.inr (.inr i)))
    have hfin : ∀ k x, odoV d (nbox (0 : Site d) (K * R k)) (Pi.single 0 (n k), ω k) x ≠ ⊤ :=
      fun k x h => hnB k ⟨R k, n k, x, h⟩
    have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
    have hglob : ∀ᶠ k in atTop, ∀ x ∈ nbox (0 : Site d) (K * R k),
        (arwModel d 1).jumps (nbox (0 : Site d) (K * R k)) (Pi.single 0 (n k)) (ω k) x
          ≤ (⌊2 * (n k : ℝ) * greenAt d (nbox (0 : Site d) (K * R k)) 0 x + (R k : ℝ) ^ 2⌋₊
              : ℕ∞) := by
      filter_upwards [hav (.inl ())] with k hk x hx
      by_contra h
      exact hk ⟨n k, hn2 k, x, hx, h⟩
    have hstep : ∀ φ ∈ D, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        |stepSum ((arwModel d 1).arrow (ω k)) (K * R k) (R k) (fun x =>
          ((arwModel d 1).jumps (nbox (0 : Site d) (K * R k)) (Pi.single 0 (n k)) (ω k) x).toNat)
          φ| ≤ ε := by
      intro φ hφ ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      filter_upwards [hglob, hav (.inr (.inl (⟨φ, hφ⟩, m)))] with k hk hkN
      have hsum : (∑ x ∈ nbox (0 : Site d) (K * R k),
          (((arwModel d 1).jumps (nbox (0 : Site d) (K * R k)) (Pi.single 0 (n k)) (ω k)
            x).toNat : ℝ)) ≤ C * (R k : ℝ) ^ (d + 2) := by
        refine le_trans (Finset.sum_le_sum fun x hx => ?_) (hC (R k) (n k) (hR1 k) (hn2 k))
        have hw : 0 ≤ 2 * (n k : ℝ) * greenAt d (nbox (0 : Site d) (K * R k)) 0 x
            + (R k : ℝ) ^ 2 := by
          have := greenAt_nonneg_of_finset d (nbox (0 : Site d) (K * R k)) 0 x
          positivity
        refine le_trans ?_ (Nat.floor_le hw)
        exact_mod_cast ENat.toNat_le_of_le_natCast (hk x hx)
      by_contra h
      exact hkN ⟨n k, hn2 k, hsum, hm.trans (not_le.1 h)⟩
    have heq := hKE d hd 1 one_pos K hK1 ρ hρ0 hρ.2 (fun k => R (ψ k)) (fun k => n (ψ k))
      (fun k => ω (ψ k)) U ηb (hRt.comp hψt) (fun k => hR1 _) (fun k => hn1 _) (fun k => hn2 _)
      (hψt.eventually hglob) D hDt hDd (fun φ hφ ε hε => hψt.eventually (hstep φ hφ ε hε)) hlim
      (fun k => hfin _)
    obtain ⟨hUc, hU0, hUout, hconv, -⟩ := hlim
    have hU : ∀ x : E d, x ≠ 0 → U x = profile d ρ x :=
      hSU d hd ρ hρ0 K hK U hUc hU0 hUout heq.1 heq.2
    have hsub : Ks ⊆ ({0}ᶜ : Set (E d)) := fun x hx h => h0 (h ▸ hx)
    have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKs).1
      (hconv.mono hsub)
    obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.1 hunif δ hδ).exists
    obtain ⟨x, hx, hbig⟩ := hdev (ψ k)
    have h := hk x hx
    rw [Real.dist_eq, abs_sub_comm, hU x (hsub hx)] at h
    exact lt_asymm hbig h
  obtain ⟨c, hc, C', hC'⟩ := hEv
  refine ⟨c, hc, C', fun n hn => ?_⟩
  intro R
  obtain ⟨hR1, hRn, hnR⟩ := root_bounds hd0 hn
  have hsub : {ins | dev R n ins} ⊆ Ev R ∪ B := by
    intro ins hins
    by_cases h : ins ∈ B
    · exact Or.inr h
    · exact Or.inl ⟨h, n, hRn, hnR, hins⟩
  have hle : wovenMeasure d {ins | dev R n ins} ≤ ENNReal.ofReal (C' * Real.exp (-c * R)) := by
    refine le_trans (measure_mono hsub) ?_
    refine le_trans (measure_union_le _ _) ?_
    rw [hB0, add_zero]
    exact hC' R hR1
  exact hle

end SandpilePoint
