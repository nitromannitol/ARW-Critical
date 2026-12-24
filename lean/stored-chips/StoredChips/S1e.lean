import StoredChips.Network
import StoredChips.S1

/-
Taken from `lean/arw-stacks/ArwStacks/S1e.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
`S1e`: the departures of the two sources are close on average. Their difference is not negative, by
monotonicity, and its mean under the conditioned law is read off from the mean of the departures;
Markov's inequality gives the bound. The other statements which are used are hypotheses.
-/

open MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity

open ArwStacks

namespace HeightStacks

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

/-- `S1e`. -/
theorem S1e_holds (ha : S1a)
    (hmean : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (ν : Measure (Bits Ht V)),
      MeanJumps (gridNet d V) ν)
    (hpop : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (ν : Measure (Bits Ht V)),
      PopLaw (gridNet d V) ν)
    (hleast : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (ν : Measure (Bits Ht V)),
      LeastExists (gridNet d V) ν)
    (hmono : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), LeastMonotone Ht (gridNet d V))
    (htr : GridTransient)
    (hmeas : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), AllMeasurable Ht (gridNet d V)) : S1e Ht := by
  intro d _ hd r hr z0 A hA ν hν ξ m k b hb
  have hνp : IsProbabilityMeasure ν := hν.prob
  set net := gridNet d A with hnet
  set tp : A → ℤ := src A ξ (m - k) with htp
  set tm : A → ℤ := src A ξ (m + k) with htm
  set F := net.lawF ν with hFdef
  have hdir : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have hlaw : IsProbabilityMeasure (net.law ν) := by unfold Net.law; infer_instance
  have hF : IsFiniteMeasure F := by rw [hFdef]; unfold Net.lawF; infer_instance
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hD : (0 : ℝ) < (r : ℝ) ^ (d + 2) := pow_pos hr0 _
  have hpm : Measurable (net.popped (Ht := Ht)) := (hmeas d A).2.2.2.2.2.2
  have hκm : Measurable fun ω : GridEnv Ht d A => net.kappa ω.1 :=
    (hmeas d A).2.2.2.2.2.1.comp measurable_fst
  -- the law of the popped environment
  have hp := hpop d A ν hν (htr d A)
  rw [← hnet, ← hFdef] at hp
  have hκprob : IsProbabilityMeasure (Measure.map (fun ω => net.kappa ω.1) (net.law ν)) :=
    (Measure.isProbabilityMeasure_map_iff hκm.aemeasurable).2 hlaw
  have hpopped : Measure.map (net.popped (Ht := Ht)) (net.law ν) = F := by
    have h1 := congrArg (Measure.map Prod.snd) hp
    rw [Measure.map_map measurable_snd (hκm.prodMk hpm), Measure.map_snd_prod, measure_univ,
      one_smul] at h1
    exact h1
  -- the difference of the departures
  set X : GridEnv Ht d A → ℝ := fun ω =>
    ∑ i, ((net.ysol ω tp i : ℝ) - (net.ysol ω tm i : ℝ)) with hX
  have hint : ∀ (t : A → ℤ) (i : A), Integrable (fun ω : GridEnv Ht d A => (net.ysol ω t i : ℝ)) F :=
    fun t i => (hmean d A ν hν (htr d A) t i).1
  have hXint : Integrable X F :=
    integrable_finsetSum _ fun i _ => (hint tp i).sub (hint tm i)
  have htmp : tm ≤ tp := by
    intro i
    change (hgt (ξ i) : ℤ) - ((m : ℤ) + k) * exits A i
      ≤ (hgt (ξ i) : ℤ) - ((m : ℤ) - k) * exits A i
    have : ((m : ℤ) - k) * exits A i ≤ ((m : ℤ) + k) * exits A i :=
      mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg _)
    omega
  have hX0 : 0 ≤ᵐ[F] X := by
    have hac : F ≪ net.law ν := cond_absolutelyContinuous
    refine hac.ae_le ((hleast d A ν hν (htr d A)).mono fun ω h => ?_)
    have h1 : IsLeast {x | net.Super ω tm x} (net.zsol ω tm) := by
      unfold Net.zsol least
      rw [dite_eq_left (h tm).1]
      exact (h tm).1.choose_spec
    have h2 : IsLeast {x | net.Super ω tp x} (net.zsol ω tp) := by
      unfold Net.zsol least
      rw [dite_eq_left (h tp).1]
      exact (h tp).1.choose_spec
    have hle := ((hmono d A ω tm tp _ _ htmp).1 h1 h2).2
    refine Finset.sum_nonneg fun i _ => sub_nonneg.2 ?_
    exact_mod_cast hle i
  -- its mean
  obtain ⟨hgreq, hsym, hexit⟩ := ha d A
  have hGsym : ∀ i j : A, net.green j i = net.green i j := by
    have hP : net.P.transpose = net.P := by
      ext i j
      exact hsym j i
    have hG : net.green.transpose = net.green := by
      unfold Net.green
      rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_one, hP]
    intro i j
    exact congrFun (congrFun hG i) j
  have hmeanX : ∫ ω, X ω ∂F = 4 * d * k * (Fintype.card A : ℝ) := by
    have hone : ∀ i : A, ∫ ω, ((net.ysol ω tp i : ℝ) - (net.ysol ω tm i : ℝ)) ∂F
        = 4 * d * k := by
      intro i
      rw [integral_sub (hint tp i) (hint tm i), (hmean d A ν hν (htr d A) tp i).2,
        (hmean d A ν hν (htr d A) tm i).2, ← Finset.sum_sub_distrib]
      have hj : ∀ j : A,
          net.green j i * ((tp j : ℝ) - ∫ x, bitReal (x j) ∂net.stat ν)
            - net.green j i * ((tm j : ℝ) - ∫ x, bitReal (x j) ∂net.stat ν)
          = (2 * k) * (greenMat d A i j * (exits A j : ℝ)) := by
        intro j
        rw [hGsym i j, show net.green i j = greenMat d A i j from congrFun (congrFun hgreq i) j,
          htp, htm]
        simp only [src]
        push_cast
        ring
      rw [Finset.sum_congr rfl fun j _ => hj j, ← Finset.mul_sum, hexit i]
      ring
    rw [hX, integral_finsetSum _ fun i _ => (show
        Integrable (fun ω : GridEnv Ht d A => (net.ysol ω tp i : ℝ) - (net.ysol ω tm i : ℝ)) F from
        (hint tp i).sub (hint tm i)),
      Finset.sum_congr rfl fun i _ => hone i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hcard : Fintype.card A = r ^ d := by
    rw [Fintype.card_coe, hA]
    simp [ArwDensity.shift, ArwDensity.cube]
  -- Markov
  set S : Set (GridEnv Ht d A) := {ω | b / 2 ≤ X ω / (r : ℝ) ^ (d + 2)} with hS
  have hSeq : S = {ω | b / 2 * (r : ℝ) ^ (d + 2) ≤ X ω} := by
    ext ω
    exact le_div_iff₀ hD
  have hbD : 0 < b / 2 * (r : ℝ) ^ (d + 2) := mul_pos (by positivity) hD
  have hFS : F S ≤ ENNReal.ofReal (8 * d * k / (b * (r : ℝ) ^ 2)) := by
    have hM := mul_meas_ge_le_integral_of_nonneg hX0 hXint (b / 2 * (r : ℝ) ^ (d + 2))
    rw [← hSeq, hmeanX, hcard] at hM
    have hreal : F.real S ≤ 8 * d * k / (b * (r : ℝ) ^ 2) := by
      have e : 8 * d * k / (b * (r : ℝ) ^ 2)
          = 4 * d * k * ((r ^ d : ℕ) : ℝ) / (b / 2 * (r : ℝ) ^ (d + 2)) := by
        push_cast
        rw [pow_add]
        field_simp
        ring
      rw [e, le_div_iff₀ hbD, mul_comm]
      exact hM
    rw [← ofReal_measureReal (measure_ne_top F S)]
    exact ENNReal.ofReal_le_ofReal hreal
  change net.law ν ((net.popped (Ht := Ht)) ⁻¹' S) ≤ _
  refine le_trans (Measure.le_map_apply hpm.aemeasurable S) ?_
  rw [hpopped]
  exact hFS

end HeightStacks
