import StoredChipsThreshold.FreshUnread
import StoredChips.StackReadingLaw

/-!
The height chains cut at fixed times. At the time `n` the chain from `h` has the law `K^n(h, ·)`,
and given that height it goes on afresh from it (`chainLaw_cut`). The same for independent chains,
each cut at its own time (`heightLaw_cut`).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule)

namespace HeightStacks.Threshold

variable {d : ℕ}

/-! ### One chain at a fixed time -/

theorem measurableSet_at {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] (n : ℕ)
    (k : β) : MeasurableSet {s : ℕ → β | s n = k} := by
  have h := (measurable_pi_apply (X := fun _ : ℕ => β) n) (measurableSet_singleton k)
  exact h

theorem kPow_succ' (R : Rule) (n : ℕ) (h : Fin (R.B + 1)) :
    kPow R (n + 1) h = (R.K h).bind (kPow R n) := by
  induction n with
  | zero =>
    change (PMF.pure h).bind R.K = (R.K h).bind PMF.pure
    rw [PMF.pure_bind, PMF.bind_pure]
  | succ n ih =>
    change (kPow R (n + 1) h).bind R.K = (R.K h).bind fun j => (kPow R n j).bind R.K
    rw [ih, PMF.bind_bind]

theorem chainLaw_step (R : Rule) (h : Fin (R.B + 1)) {A : Set (ℕ → Fin (R.B + 1))}
    (hA : MeasurableSet A) :
    chainLaw R h A = ∑ j, R.K h j * chainLaw R j (consSeq h ⁻¹' A) := by
  have hm : Measurable (consSeq h : (ℕ → Fin (R.B + 1)) → ℕ → Fin (R.B + 1)) :=
    measurable_consSeq.comp (measurable_const.prodMk measurable_id)
  conv_lhs => rw [chainLaw_cons R h]
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, Measure.map_apply hm hA]

/-- The height at the time `n` has the law `K^n(h, ·)`, and the chain goes on from it afresh. -/
theorem chainLaw_cut (R : Rule) (n : ℕ) (h k : Fin (R.B + 1)) {A : Set (ℕ → Fin (R.B + 1))}
    (hA : MeasurableSet A) :
    chainLaw R h {s | s n = k ∧ (fun j => s (n + j)) ∈ A} = kPow R n h k * chainLaw R k A := by
  induction n generalizing h with
  | zero =>
    have hs : Measurable fun (b : ℕ → Fin (R.B + 1)) (j : ℕ) => b (0 + j) :=
      Measurable.of_eval fun j => measurable_pi_apply (0 + j)
    have h1 := DFunLike.congr_fun (chainMarkovProperty_holds R h 0 fun _ => k) A
    rw [Measure.map_apply hs hA, Measure.restrict_apply (hs hA), Measure.smul_apply,
      smul_eq_mul] at h1
    have h2 : chainLaw R h {b | ∀ j ≤ 0, b j = k} = kPow R 0 h k := by
      refine (chainLaw_initialCylinder h 0 fun _ => k).trans ?_
      by_cases hk : k = h <;> simp [kPow, PMF.pure_apply, hk]
    rw [← h2]
    refine (congrArg _ (Set.ext fun s => ?_)).trans h1
    refine ⟨fun hs => ⟨hs.2, fun j hj => ?_⟩, fun hs => ⟨hs.2 0 le_rfl, hs.1⟩⟩
    rw [Nat.le_zero.1 hj]
    exact hs.1
  | succ n ih =>
    have hm : MeasurableSet {s : ℕ → Fin (R.B + 1) |
        s (n + 1) = k ∧ (fun j => s (n + 1 + j)) ∈ A} := by
      have h1 : Measurable fun (s : ℕ → Fin (R.B + 1)) (j : ℕ) => s (n + 1 + j) :=
        Measurable.of_eval fun j => measurable_pi_apply (n + 1 + j)
      have h2 := (measurableSet_at (n + 1) k).inter (h1 hA)
      exact h2
    rw [chainLaw_step R h hm, kPow_succ', PMF.bind_apply, tsum_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← ih j]
    refine congrArg _ (congrArg _ (Set.ext fun s => ?_))
    have e : (fun i => consSeq h s (n + 1 + i)) = fun i => s (n + i) := funext fun i => by
      rw [Nat.add_right_comm]
      rfl
    change s n = k ∧ (fun i => consSeq h s (n + 1 + i)) ∈ A ↔ s n = k ∧ (fun i => s (n + i)) ∈ A
    rw [e]

theorem chainLaw_eval (R : Rule) (n : ℕ) (h k : Fin (R.B + 1)) :
    chainLaw R h {s | s n = k} = kPow R n h k := by
  have h1 := chainLaw_cut R n h k .univ
  rw [measure_univ, mul_one] at h1
  refine (congrArg _ (Set.ext fun s => ?_)).trans h1
  exact ⟨fun hs => ⟨hs, trivial⟩, fun hs => hs.1⟩

/-! ### All chains at fixed times -/

theorem heightLaw_eval (R : Rule) (x0 : Site d → Fin (R.B + 1)) (V : Finset (Site d))
    (a : Site d → ℕ) (y : Site d → Fin (R.B + 1)) :
    heightLaw R d x0 {b | ∀ x ∈ V, b x (a x) = y x} = ∏ x ∈ V, kPow R (a x) (x0 x) (y x) := by
  have h := Measure.infinitePi_pi (μ := fun x => chainLaw R (x0 x)) (s := V)
    (t := fun x => {s | s (a x) = y x})
    fun x _ => measurableSet_at (a x) (y x)
  exact h.trans (Finset.prod_congr rfl fun x _ => chainLaw_eval R _ _ _)

/-- Independent chains cut at the times `a x`, which are `0` outside `V`: on the event that the
heights there are `y`, the chains go on afresh from `y`. -/
theorem heightLaw_cut (R : Rule) (x0 : Site d → Fin (R.B + 1)) (V : Finset (Site d))
    (a : Site d → ℕ) (ha : ∀ x ∉ V, a x = 0) (y : Site d → Fin (R.B + 1)) {H : Set (HtSt R d)}
    (hH : MeasurableSet H) :
    heightLaw R d x0 {b | (∀ x ∈ V, b x (a x) = y x) ∧ after b a ∈ H}
      = (∏ x ∈ V, kPow R (a x) (x0 x) (y x))
        * heightLaw R d (fun x => if x ∈ V then y x else x0 x) H := by
  let S : Site d → Set (ℕ → Fin (R.B + 1)) := fun x => {s | x ∈ V → s (a x) = y x}
  have hS1 : ∀ x ∈ V, S x = {s | s (a x) = y x} := fun x hx =>
    Set.ext fun s => ⟨fun h => h hx, fun h _ => h⟩
  have hS0 : ∀ x ∉ V, S x = Set.univ := fun x hx =>
    Set.eq_univ_of_forall fun s h => absurd h hx
  have hS : ∀ x, MeasurableSet (S x) := fun x => by
    by_cases hx : x ∈ V
    · rw [hS1 x hx]
      exact measurableSet_at (a x) (y x)
    · rw [hS0 x hx]
      exact .univ
  have hf : ∀ x, Measurable fun (s : ℕ → Fin (R.B + 1)) (k : ℕ) => s (a x + k) := fun x =>
    Measurable.of_eval fun k => measurable_pi_apply (a x + k)
  have hone : ∀ x, ((chainLaw R (x0 x)).restrict (S x)).map (fun s k => s (a x + k))
      = chainLaw R (x0 x) (S x) • chainLaw R (if x ∈ V then y x else x0 x) := fun x => by
    by_cases hx : x ∈ V
    · rw [hS1 x hx, ite_eq_left hx]
      refine Measure.ext fun A hA => ?_
      rw [Measure.map_apply (hf x) hA, Measure.restrict_apply (hf x hA), Measure.smul_apply,
        smul_eq_mul, chainLaw_eval, ← chainLaw_cut R _ _ _ hA]
      exact congrArg _ (Set.inter_comm _ _)
    · rw [hS0 x hx, ite_eq_right hx, Measure.restrict_univ, measure_univ, one_smul, ha x hx]
      simp only [zero_add]
      exact Measure.map_id
  have hmap : Measurable fun (b : HtSt R d) (x : Site d) (k : ℕ) => b x (a x + k) :=
    Measurable.of_eval fun x => (hf x).comp (measurable_pi_apply x)
  have h := DFunLike.congr_fun (productCut_holds (Site d) (fun _ => ℕ → Fin (R.B + 1))
    (fun _ => ℕ → Fin (R.B + 1)) (fun x => chainLaw R (x0 x))
    (fun x => chainLaw R (if x ∈ V then y x else x0 x)) S (fun x s k => s (a x + k)) hS hf hone V
    hS0) H
  have hc : Measure.infinitePi (fun x => chainLaw R (x0 x)) (Set.pi (V : Set (Site d)) S)
      = ∏ x ∈ V, kPow R (a x) (x0 x) (y x) :=
    (Measure.infinitePi_pi _ fun x _ => hS x).trans
      (Finset.prod_congr rfl fun x hx => by rw [hS1 x hx, chainLaw_eval])
  rw [Measure.map_apply hmap hH, Measure.restrict_apply (hmap hH), Measure.smul_apply,
    smul_eq_mul, hc] at h
  refine (congrArg _ (Set.ext fun b => ?_)).trans h
  exact ⟨fun hb => ⟨hb.2, fun x _ hx => hb.1 x hx⟩, fun hb => ⟨fun x hx => hb.2 x hx hx, hb.1⟩⟩

end HeightStacks.Threshold
