import StoredChips.Network
import ArwStacks.InvCut
import StoredChips.DeletionSteps

/-
Taken from `lean/arw-stacks/ArwStacks/InvRoot.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
`le:inverse` from the five parts of `InvCut.lean`, and from the earlier statements
which these parts use.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Matrix

open ArwStacks

namespace HeightStacks

universe u v

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

theorem InverseEstimate_of (hexp : InvExplore.{u, v}) (htail : InvTail.{u, v})
    (hgreen : InvGreen.{u, v}) (hgood : InvSolves.{u, v}) (htr : InvTransfer.{u, v} Ht)
    (hzero : ∀ (W : Type u) [Fintype W] [DecidableEq W] (L : W → Type v) [∀ i, Fintype (L i)]
      (net : Net W L), ZeroBitTest net) : InverseEstimate.{u, v} Ht := by
  refine ⟨7, by norm_num, fun W _ _ L _ _ _ net ν hst htrans hsymm g hg hdiag t x B v hv => ?_⟩
  intro h Λ hh hΛ
  let w : W → ℤ := fun i => (hgt (x i) : ℤ) - t i
  have hw : ∀ i, h i = ∑ j, net.green i j * (w j : ℝ) := by
    intro i
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (w j : ℝ) = bitReal (x j) - (t j : ℝ) := by simp [w, bitReal]
    rw [this]
  rcases isEmpty_or_nonempty W with hW | ⟨⟨i₀⟩⟩
  · refine le_trans (le_of_eq ?_) zero_le
    refine measure_mono_null (t := ∅) (fun ω hω => ?_) measure_empty
    exact hω.2 fun i => (hW.false i).elim
  -- `B` is large
  have h7 : (7 : ℝ) ≤ Λ := by
    have h1 : (1 : ℝ) ≤ g * v := by
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ g * v := mul_le_mul hg hv zero_le_one (le_trans zero_le_one hg)
    have h2 := Real.sqrt_nonneg (B * g * v)
    simp only [Λ]
    linarith
  have hB : (28 : ℝ) ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  let M := ⌈4 * B⌉₊
  have hM : (M : ℝ) ≤ 5 * B := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * B by linarith)
    simp only [M]
    linarith
  obtain ⟨hmax, -, -, -, hfacts⟩ := hgreen W L net htrans hsymm
  obtain ⟨had, hrun⟩ := hexp W L net w M
  -- the variables whose sums are controlled
  let X : W ⊕ (Σ i, L i) → ∀ i, L i → ℝ :=
    Sum.elim (fun y => Inv.zinc net y) (fun c => Inv.qinc net c)
  have hq1 : ∀ c : Σ i, L i, (∀ i, ∑ a, (net.p i a).toReal * Inv.qinc net c i a = 0) ∧
      (∀ i a, |Inv.qinc net c i a| ≤ 1) ∧
      ∑ i, ∑ a, (net.p i a).toReal * Inv.qinc net c i a ^ 2 ≤ 1 := by
    intro c
    obtain ⟨j, b⟩ := c
    have hp1 : ∀ i, ∑ a, (net.p i a).toReal = 1 := by
      intro i
      rw [← ENNReal.toReal_sum fun a _ => (net.p i).apply_ne_top a, ← tsum_fintype
        (L := SummationFilter.unconditional _), PMF.tsum_coe, ENNReal.toReal_one]
    set p0 : ℝ := (net.p j b).toReal with hp0
    have hp00 : 0 ≤ p0 := ENNReal.toReal_nonneg
    have hp01 : p0 ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top ((net.p j).coe_le_one b)
      rwa [ENNReal.toReal_one] at this
    have hne : ∀ i, i ≠ j → ∀ a, Inv.qinc net ⟨j, b⟩ i a = 0 := by
      intro i hi a
      unfold Inv.qinc
      rw [ite_eq_right (fun h => hi (congrArg Sigma.fst h)), ite_eq_right hi, sub_zero]
    have heq : ∀ a, Inv.qinc net ⟨j, b⟩ j a = (if a = b then 1 else 0) - p0 := by
      intro a
      unfold Inv.qinc
      simp only [ite_true, Sigma.mk.inj_iff, heq_eq_eq, true_and, hp0]
    have hsum : ∀ F : L j → ℝ, ∑ a, (net.p j a).toReal * ((if a = b then 1 else 0) * F a)
        = p0 * F b := by
      intro F
      rw [Finset.sum_eq_single b]
      · rw [ite_eq_left rfl, one_mul]
      · intro a _ ha
        rw [ite_eq_right ha, zero_mul, mul_zero]
      · exact fun h => (h (Finset.mem_univ b)).elim
    have hmean : ∑ a, (net.p j a).toReal * Inv.qinc net ⟨j, b⟩ j a = 0 := by
      have e : ∀ a, (net.p j a).toReal * Inv.qinc net ⟨j, b⟩ j a
          = (net.p j a).toReal * ((if a = b then 1 else 0) * 1) - (net.p j a).toReal * p0 := by
        intro a
        rw [heq]
        ring
      rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_sub_distrib, hsum fun _ => 1,
        ← Finset.sum_mul, hp1]
      ring
    refine ⟨fun i => ?_, fun i a => ?_, ?_⟩
    · by_cases hi : i = j
      · subst hi
        exact hmean
      · exact Finset.sum_eq_zero fun a _ => by rw [hne i hi, mul_zero]
    · by_cases hi : i = j
      · subst hi
        rw [heq, abs_le]
        split <;> constructor <;> linarith
      · rw [hne i hi, abs_zero]
        exact zero_le_one
    · rw [Finset.sum_eq_single j]
      · have e : ∀ a, (net.p j a).toReal * Inv.qinc net ⟨j, b⟩ j a ^ 2
            = (net.p j a).toReal * ((if a = b then 1 else 0) * (1 - 2 * p0))
              + (net.p j a).toReal * p0 ^ 2 := by
          intro a
          rw [heq]
          split <;> ring
        rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib, hsum fun _ => 1 - 2 * p0,
          ← Finset.sum_mul, hp1]
        nlinarith
      · intro i _ hi
        exact Finset.sum_eq_zero fun a _ => by rw [hne i hi]; ring
      · exact fun h => (h (Finset.mem_univ j)).elim
  let Ev : W ⊕ (Σ i, L i) → Set (Inv.Fut L) := fun c =>
    {f | Λ < |Inv.tot (X c) f (Inv.stop net w M f)|}
  have hEv : ∀ c, Inv.futLaw net (Ev c) ≤ ENNReal.ofReal (2 * Real.exp (-v)) := by
    intro c
    have hX : (∀ i, ∑ a, (net.p i a).toReal * X c i a = 0) ∧ (∀ i a, |X c i a| ≤ g) ∧
        ∑ i, ∑ a, (net.p i a).toReal * X c i a ^ 2 ≤ 2 * g := by
      cases c with
      | inl y => exact hfacts g hg hdiag y
      | inr c =>
        obtain ⟨a1, a2, a3⟩ := hq1 c
        exact ⟨a1, fun i a => (a2 i a).trans hg, a3.trans (by linarith)⟩
    exact htail W L net _ had M _ (fun f n i => (hrun f).1 n i) (X c) g B v hg hv
      (by linarith) hM hX.1 hX.2.1 hX.2.2
  let Bad : Set (Inv.Fut L) := ⋃ c, Ev c
  -- the events are measurable
  have hrunm : ∀ n, Measurable fun f : Inv.Fut L => Inv.run (Inv.rule net w M) f n := by
    intro n
    have hdet : ∀ n (f f' : Inv.Fut L), (∀ i k, k < M → f i k = f' i k) →
        Inv.run (Inv.rule net w M) f n = Inv.run (Inv.rule net w M) f' n := by
      intro n f f' hf
      induction n with
      | zero => rfl
      | succ n ih =>
        have hs := had f f' (Inv.run (Inv.rule net w M) f n) fun i k hk =>
          hf i k (lt_of_lt_of_le hk ((hrun f).1 n i))
        simp only [Inv.run]
        rw [hs, ih]
    let π : Inv.Fut L → ∀ i, Fin M → L i := fun f i k => f i k
    have hπ : Measurable π :=
      Measurable.of_eval fun i => Measurable.of_eval fun k =>
        (measurable_pi_apply (k : ℕ)).comp (measurable_pi_apply i)
    have hne : ∀ i, Nonempty (L i) := fun i => ⟨(net.p i).support_nonempty.choose⟩
    let ρ : (∀ i, Fin M → L i) → Inv.Fut L := fun a i k =>
      if hk : k < M then a i ⟨k, hk⟩ else Classical.choice (hne i)
    have : (fun f => Inv.run (Inv.rule net w M) f n)
        = (fun a => Inv.run (Inv.rule net w M) (ρ a) n) ∘ π := by
      funext f
      refine hdet n f (ρ (π f)) fun i k hk => ?_
      simp only [ρ, π, dite_eq_left hk]
    rw [this]
    exact (measurable_of_finite _).comp hπ
  have hpick : ∀ (X : ∀ i, L i → ℝ) (S : Inv.Fut L → W → ℕ), Measurable S →
      Measurable fun f : Inv.Fut L => Inv.tot X f (S f) := by
    intro X S hS
    have h2 : Measurable fun p : (W → ℕ) × Inv.Fut L => Inv.tot X p.2 p.1 :=
      measurable_from_prod_countable_right fun r => by
        change Measurable fun f : Inv.Fut L => Inv.tot X f r
        unfold Inv.tot
        refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => ?_
        exact (measurable_of_finite (X i)).comp
          ((measurable_pi_apply k).comp (measurable_pi_apply i))
    exact h2.comp (hS.prodMk measurable_id)
  have hstop : Measurable (Inv.stop net w M) := hrunm (Fintype.card W * M)
  have htot : ∀ X : ∀ i, L i → ℝ,
      Measurable fun f : Inv.Fut L => Inv.tot X f (Inv.stop net w M f) :=
    fun X => hpick X _ hstop
  have hBad : MeasurableSet Bad :=
    MeasurableSet.iUnion fun c => measurableSet_lt measurable_const (htot _).abs
  have hBadle : Inv.futLaw net Bad
      ≤ ENNReal.ofReal
          (7 * ((Fintype.card W : ℝ) + ∑ i, (Fintype.card (L i) : ℝ)) * Real.exp (-v)) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun c _ => hEv c).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_sigma, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    have h0 : (0 : ℝ) ≤ (Fintype.card W : ℝ) + ∑ i, (Fintype.card (L i) : ℝ) := by positivity
    nlinarith [mul_nonneg h0 (Real.exp_pos (-v)).le]
  refine le_trans ?_ (mul_le_mul' hBadle le_rfl)
  refine htr W L net ν hst htrans t x h Λ Bad hBad fun e he => ?_
  have he' : ∀ c, |Inv.tot (X c) (Inv.fut e) (Inv.stop net w M (Inv.fut e))| ≤ Λ := by
    intro c
    refine not_lt.1 fun hc => he ?_
    exact Set.mem_iUnion.2 ⟨c, hc⟩
  have hg' := hgood W L net htrans hsymm w B Λ hB0 hΛ
    (fun i => show B / 2 ≤ ∑ j, net.green i j * (w j : ℝ) ∧ ∑ j, net.green i j * (w j : ℝ) ≤ 2 * B by
      rw [← hw i]; exact hh i) (Inv.fut e) fun y => he' (Sum.inl y)
  obtain ⟨hsol, hclose⟩ := hg'
  set r := Inv.stop net w M (Inv.fut e) with hr
  have hcount : ∀ (i : W) (S : Set (L i)),
      count (e i) S (r i) = ∑ k ∈ Finset.range (r i), if Inv.fut e i k ∈ S then 1 else 0 := by
    intro i S
    have h1 : ∀ n : ℕ, count (e i) S (n : ℤ)
        = ∑ k ∈ Finset.range n, if Inv.fut e i k ∈ S then 1 else 0 := by
      intro n
      unfold count
      rw [Finset.Ioc_eq_empty (show ¬ (n : ℤ) < 0 by omega), Finset.sum_empty, sub_zero]
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih, Nat.cast_succ,
          ← Finset.insert_Ioc_right_eq_Ioc_add_one (Int.natCast_nonneg n),
          Finset.sum_insert (by simp), add_comm]
        rfl
    exact h1 _
  have harr : ∀ j, net.arr e (fun i => (r i : ℤ)) j = Inv.arrF net (Inv.fut e) r j := by
    intro j
    unfold Net.arr Inv.arrF
    refine Finset.sum_congr rfl fun i _ => (hcount i _).trans (Finset.sum_congr rfl fun k _ => ?_)
    by_cases hk : net.head i (Inv.fut e i k) = some j <;> simp [hk]
  refine ⟨r, ?_, fun i => ?_, fun i a => ?_⟩
  · have heq : ∀ j, (r j : ℤ) = w j + net.arr e (fun i => (r i : ℤ)) j :=
      fun j => by rw [harr]; exact (hsol j).1.symm
    refine (hzero W L net e w _ heq).2 ?_
    have hac := ((hrun (Inv.fut e)).2).2.2 hsol
    have hlast : (fun i => e i ((r i : ℕ) : ℤ)) = fun i => Inv.fut e i (r i - 1) := by
      funext i
      have := (hsol i).2
      simp only [Inv.fut]
      congr 1
      omega
    rw [hlast]
    exact hac
  · rw [hw]
    exact hclose i
  · have h1 := he' (Sum.inr ⟨i, a⟩)
    have h2 : Inv.tot (Inv.qinc net ⟨i, a⟩) (Inv.fut e) r
        = (count (e i) {a} (r i) : ℝ) - (net.p i a).toReal * (r i : ℝ) := by
      rw [hcount i {a}]
      unfold Inv.tot
      rw [Finset.sum_eq_single i]
      · push_cast
        have e1 : ∀ k, Inv.qinc net ⟨i, a⟩ i (Inv.fut e i k)
            = (if Inv.fut e i k ∈ ({a} : Set (L i)) then (1 : ℝ) else 0) - (net.p i a).toReal := by
          intro k
          unfold Inv.qinc
          simp only [ite_true, Sigma.mk.inj_iff, heq_eq_eq, true_and, Set.mem_singleton_iff]
        rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_comm (r i : ℝ)]
      · intro j _ hj
        refine Finset.sum_eq_zero fun k _ => ?_
        unfold Inv.qinc
        rw [ite_eq_right (fun h => hj (congrArg Sigma.fst h)), ite_eq_right hj, sub_zero]
      · exact fun h => (h (Finset.mem_univ i)).elim
    rw [← h2]
    exact h1

end HeightStacks
