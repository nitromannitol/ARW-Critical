/-
The mass of a product of the reverse operators (lower.tex, l.501-505): a column is the integral of
a function of the past, split by the bits at time zero; one operator is one reverse step.
-/
import Hyperuniformity.RevPast

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower

instance (S : Sys) : IsFiniteMeasure S.law := by
  unfold Sys.law Net.lawG
  infer_instance

/-! ### The reverse steps -/

/-- The last step of a list comes after the others. -/
lemma revRun_snoc (S : Sys) (mark : ∀ i, Finset (S.A i)) (i : S.V) (b : Bool) :
    ∀ (C : List S.V) (bs : List Bool) (ω : Env S.A), bs.length = C.length →
      S.revRun mark (C ++ [i]) (bs ++ [b]) ω
        = (S.net.undo i ((S.revRun mark C bs ω).1, b),
          (S.revRun mark C bs ω).2
            + S.net.undoCount mark i ((S.revRun mark C bs ω).1, b)) := by
  intro C
  induction C with
  | nil =>
    intro bs ω h
    obtain rfl : bs = [] := List.length_eq_zero_iff.1 h
    simp [Sys.revRun]
  | cons j C ih =>
    intro bs ω h
    cases bs with
    | nil => simp at h
    | cons c bs =>
      simp only [List.cons_append, Sys.revRun]
      rw [ih bs _ (by simpa using h)]
      simp only [add_assoc]

lemma measurable_revRun (S : Sys) (mark : ∀ i, Finset (S.A i)) :
    ∀ (C : List S.V) (bs : List Bool),
      Measurable (fun ω => (S.revRun mark C bs ω).1) ∧
        Measurable fun ω => (S.revRun mark C bs ω).2 := by
  intro C
  induction C with
  | nil =>
    intro bs
    simp only [Sys.revRun]
    exact ⟨measurable_id, measurable_const⟩
  | cons i C ih =>
    intro bs
    cases bs with
    | nil =>
      simp only [Sys.revRun]
      exact ⟨measurable_id, measurable_const⟩
    | cons b bs =>
      simp only [Sys.revRun]
      exact ⟨(ih bs).1.comp (measurable_undo i b),
        (measurable_undoCount mark i b).add ((ih bs).2.comp (measurable_undo i b))⟩

/-- The first coin of a list is independent of the others. -/
private lemma lintegral_coins_cons (S : Sys) (i : S.V) (l : List S.V)
    (F : (Fin (i :: l).length → Bool) → ℝ≥0∞) :
    ∫⁻ c, F c ∂S.coins (i :: l)
      = ∫⁻ c : Fin l.length → Bool,
          ∫⁻ b, F (Fin.cons b c) ∂(coin (1 - S.s i)).toMeasure ∂S.coins l := by
  have h1 : ∀ c : Fin (l.length + 1) → Bool, S.coins (i :: l) {c}
      = (coin (1 - S.s i)).toMeasure {c 0}
        * S.coins l {fun j : Fin l.length => c j.succ} := by
    intro c
    unfold Sys.coins
    rw [Measure.pi_singleton, Measure.pi_singleton]
    exact Fin.prod_univ_succ (n := l.length)
      fun k => (coin (1 - S.s ((i :: l).get k))).toMeasure {c k}
  rw [lintegral_fintype]
  simp only [lintegral_fintype]
  refine ((Fin.consEquiv fun _ : Fin (l.length + 1) => Bool).sum_comp
    fun c => F c * S.coins (i :: l) {c}).symm.trans ?_
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  change F (Fin.cons b c) * S.coins (i :: l) {Fin.cons b c} = _
  rw [h1, mul_assoc]
  simp only [Fin.cons_zero, Fin.cons_succ]

instance (S : Sys) (γ : List S.V) : IsProbabilityMeasure (S.coins γ) := by
  unfold Sys.coins
  infer_instance

/-! ### Columns -/

/-- The integrals of `f` over the states with given bits at time zero. -/
private noncomputable def col (S : Sys) (f : Env S.A → ℝ≥0∞) (ξ : S.V → Bool) : ℝ≥0∞ :=
  ∫⁻ ω in {ω | bits0 ω = ξ}, f ω ∂S.law

private lemma measurable_bits0 (S : Sys) : Measurable (bits0 : Env S.A → S.V → Bool) :=
  measurable_pi_iff.2 fun i =>
    (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_snd)

private lemma mass_col (S : Sys) (f : Env S.A → ℝ≥0∞) : S.mass (col S f) = ∫⁻ ω, f ω ∂S.law := by
  have hm : ∀ ξ : S.V → Bool, MeasurableSet {ω : Env S.A | bits0 ω = ξ} := fun ξ =>
    measurable_bits0 S (measurableSet_singleton ξ)
  have hd : Pairwise (Function.onFun Disjoint fun ξ : S.V → Bool =>
      {ω : Env S.A | bits0 ω = ξ}) := fun ξ η h =>
    Set.disjoint_left.2 fun ω (h1 : bits0 ω = ξ) (h2 : bits0 ω = η) => h (h1.symm.trans h2)
  have hu : ⋃ ξ : S.V → Bool, {ω : Env S.A | bits0 ω = ξ} = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun ω => ⟨bits0 ω, rfl⟩
  unfold Sys.mass col
  rw [← tsum_fintype (L := .unconditional _), ← lintegral_iUnion hm hd, hu, setLIntegral_univ]

/-- One reverse step, as a function of the environment before it. -/
private noncomputable def stepFun (S : Sys) (mark : ∀ i, Finset (S.A i)) (z : ℝ≥0∞) (i : S.V)
    (φ : (∀ i, ℕ → S.A i) × (S.V → ℕ → Bool) → ℝ≥0∞) (ω : Env S.A) : ℝ≥0∞ :=
  ∫⁻ b, z ^ (S.net.undoCount mark i (ω, b)).toNat * φ (past (S.net.undo i (ω, b)))
    ∂(coin (1 - S.s i)).toMeasure

private lemma measurable_stepInt (S : Sys) (mark : ∀ i, Finset (S.A i)) (z : ℝ≥0∞) (i : S.V)
    {φ : (∀ i, ℕ → S.A i) × (S.V → ℕ → Bool) → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable fun x : Env S.A × Bool =>
      z ^ (S.net.undoCount mark i x).toNat * φ (past (S.net.undo i x)) := by
  refine measurable_from_prod_countable_left fun b => ?_
  exact ((measurable_of_countable fun n : ℤ => z ^ n.toNat).comp
    (measurable_undoCount mark i b)).mul (hφ.comp (measurable_past.comp (measurable_undo i b)))

private lemma measurable_stepFun (S : Sys) (mark : ∀ i, Finset (S.A i)) (z : ℝ≥0∞) (i : S.V)
    {φ : (∀ i, ℕ → S.A i) × (S.V → ℕ → Bool) → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable (stepFun S mark z i φ) :=
  (measurable_stepInt S mark z i hφ).lintegral_prod_right'

/-- The operator `M_i(z)` carries the column of `φ` to the column of the reverse step (l.501). -/
private lemma Mop_col (un : UndoAll) (S : Sys) (mark : ∀ i, Finset (S.A i))
    (hmark : S.SinkMarks mark) (z : ℝ≥0∞) (i : S.V)
    {φ : (∀ i, ℕ → S.A i) × (S.V → ℕ → Bool) → ℝ≥0∞} (hφ : Measurable φ) :
    S.Mop mark z i (col S fun ω => φ (past ω)) = col S (stepFun S mark z i φ) := by
  have hstep := (un S.V S.A S.net S.transient S.zeroDiag S.s (fun i => ⟨S.s_pos i, S.s_lt i⟩)
    mark hmark i).2
  funext η
  set ρ := S.law.prod (coin (1 - S.s i)).toMeasure with hρ
  set F : Env S.A × Bool → ℝ≥0∞ := fun x =>
    z ^ (S.net.undoCount mark i x).toNat * φ (past (S.net.undo i x)) with hF
  set P : (S.V → Bool) × ℤ → Set (Env S.A × Bool) := fun q =>
    {x | bits0 (S.net.undo i x) = q.1 ∧ bits0 x.1 = η ∧ S.net.undoCount mark i x = q.2}
    with hP
  have hu : Measurable fun x : Env S.A × Bool => S.net.undo i x :=
    measurable_from_prod_countable_left fun b => measurable_undo i b
  have hc : Measurable fun x : Env S.A × Bool => S.net.undoCount mark i x :=
    measurable_from_prod_countable_left fun b => measurable_undoCount mark i b
  have h0 : Measurable fun x : Env S.A × Bool => bits0 x.1 :=
    (measurable_bits0 S).comp measurable_fst
  have hPm : ∀ q, MeasurableSet (P q) := fun q =>
    (((measurable_bits0 S).comp hu) (measurableSet_singleton q.1)).inter
      ((h0 (measurableSet_singleton η)).inter (hc (measurableSet_singleton q.2)))
  have hPd : Pairwise (Function.onFun Disjoint P) := by
    intro q q' hq
    refine Set.disjoint_left.2 fun x hx hx' => hq (Prod.ext ?_ ?_)
    · exact hx.1.symm.trans hx'.1
    · exact hx.2.2.symm.trans hx'.2.2
  have hPu : ⋃ q, P q = {x | bits0 x.1 = η} := by
    ext x
    simp only [Set.mem_iUnion, hP, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h⟩ => h.2.1, fun h => ⟨(_, _), rfl, h, rfl⟩⟩
  have hlhs : col S (stepFun S mark z i φ) η = ∫⁻ x in ⋃ q, P q, F x ∂ρ := by
    have e : ρ.restrict {x | bits0 x.1 = η}
        = (S.law.restrict {ω | bits0 ω = η}).prod (coin (1 - S.s i)).toMeasure := by
      have e1 : {x : Env S.A × Bool | bits0 x.1 = η}
          = {ω | bits0 ω = η} ×ˢ Set.univ := by
        ext x
        simp
      rw [e1, hρ, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hPu, e, lintegral_prod F (measurable_stepInt S mark z i hφ).aemeasurable]
    rfl
  -- one piece: the value of the count is `n`
  have hpiece : ∀ (ξ : S.V → Bool) (n : ℕ), ∫⁻ x in P (ξ, (n : ℤ)), F x ∂ρ
      = S.net.weight S.s mark i ξ (n : ℤ) η * z ^ n * col S (fun ω => φ (past ω)) ξ := by
    intro ξ n
    have hmap : Measure.map (fun x => past (S.net.undo i x)) (ρ.restrict (P (ξ, (n : ℤ))))
        = S.net.weight S.s mark i ξ (n : ℤ) η
          • Measure.map past (S.law.restrict {ω | bits0 ω = ξ}) := by
      have hpu : Measurable fun x : Env S.A × Bool => past (S.net.undo i x) :=
        measurable_past.comp hu
      refine Measure.ext fun E hE => ?_
      rw [Measure.smul_apply, Measure.map_apply hpu hE, Measure.map_apply measurable_past hE,
        Measure.restrict_apply (hpu hE), Measure.restrict_apply (measurable_past hE),
        smul_eq_mul, mul_comm]
      exact hstep E hE ξ η (n : ℤ)
    have h1 : ∫⁻ x in P (ξ, (n : ℤ)), F x ∂ρ
        = ∫⁻ x in P (ξ, (n : ℤ)), z ^ n * φ (past (S.net.undo i x)) ∂ρ := by
      refine setLIntegral_congr_fun (hPm _) fun x hx => ?_
      simp only [hF, hx.2.2, Int.toNat_natCast]
    have h2 : ∫⁻ x in P (ξ, (n : ℤ)), φ (past (S.net.undo i x)) ∂ρ
        = S.net.weight S.s mark i ξ (n : ℤ) η * col S (fun ω => φ (past ω)) ξ := by
      have h4 : Measurable fun x : Env S.A × Bool => past (S.net.undo i x) :=
        measurable_past.comp hu
      rw [← lintegral_map hφ h4, hmap, lintegral_smul_measure,
        lintegral_map hφ measurable_past, smul_eq_mul]
      rfl
    have h3 : Measurable fun x : Env S.A × Bool => φ (past (S.net.undo i x)) :=
      hφ.comp (measurable_past.comp hu)
    rw [h1, lintegral_const_mul _ h3, h2]
    ring
  -- the count is never negative
  have hneg : ∀ (ξ : S.V → Bool) (l : ℤ), l < 0 → ∫⁻ x in P (ξ, l), F x ∂ρ = 0 := by
    intro ξ l hl
    refine setLIntegral_measure_zero _ _ ?_
    have h1 : ∀ᵐ x ∂ρ, ∀ b, 0 ≤ S.net.undoCount mark i (x.1, b) := by
      rw [hρ]
      refine (Measure.quasiMeasurePreserving_fst
        (μ := S.law) (ν := (coin (1 - S.s i)).toMeasure)).ae (p := fun ω =>
          ∀ b, 0 ≤ S.net.undoCount mark i (ω, b)) ?_
      filter_upwards [ae_goodAt un i] with ω hω b
      exact hω.undoCount_nonneg b mark
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h1)
    intro hc'
    have h2 : 0 ≤ S.net.undoCount mark i x := hc' x.2
    have h3 : S.net.undoCount mark i x = l := hx.2.2
    omega
  have hsum : ∀ ξ : S.V → Bool, ∑' l : ℤ, ∫⁻ x in P (ξ, l), F x ∂ρ
      = (∑' n : ℕ, S.net.weight S.s mark i ξ (n : ℤ) η * z ^ n)
        * col S (fun ω => φ (past ω)) ξ := by
    intro ξ
    rw [← Function.Injective.tsum_eq (g := fun n : ℕ => (n : ℤ)) Nat.cast_injective,
      ← ENNReal.tsum_mul_right]
    · exact tsum_congr fun n => hpiece ξ n
    · intro l hl
      rcases lt_or_ge l 0 with h | h
      · exact absurd (hneg ξ l h) hl
      · exact ⟨l.toNat, Int.toNat_of_nonneg h⟩
  rw [hlhs, lintegral_iUnion hPm hPd, ENNReal.tsum_prod', tsum_fintype]
  exact Finset.sum_congr rfl fun ξ _ => (hsum ξ).symm

/-! ### The product along a path -/

private lemma mass_path (un : UndoAll) (S : Sys) (mark : ∀ i, Finset (S.A i))
    (hmark : S.SinkMarks mark) (z : ℝ≥0∞) (l : List S.V) :
    ∀ {φ : (∀ i, ℕ → S.A i) × (S.V → ℕ → Bool) → ℝ≥0∞}, Measurable φ →
    S.mass (S.Mpath mark z l (col S fun ω => φ (past ω)))
      = ∫⁻ ω, ∫⁻ c : Fin l.length → Bool,
          z ^ (S.revRun mark l.reverse (List.ofFn c).reverse ω).2.toNat
            * φ (past (S.revRun mark l.reverse (List.ofFn c).reverse ω).1)
          ∂S.coins l ∂S.law := by
  induction l with
  | nil =>
    intro φ hφ
    change S.mass (col S fun ω => φ (past ω)) = _
    rw [mass_col]
    refine lintegral_congr fun ω => ?_
    simp [Sys.revRun]
  | cons i l ih =>
    intro φ hφ
    have hψ : Measurable fun p => stepFun S mark z i φ (extEnv p) :=
      (measurable_stepFun S mark z i hφ).comp measurable_extEnv
    have hext : ∀ ω, GoodAt S i ω →
        stepFun S mark z i φ (extEnv (past ω)) = stepFun S mark z i φ ω := by
      intro ω hω
      refine lintegral_congr fun b => ?_
      have hp : past ω = past (extEnv (past ω)) := (past_extEnv ω).symm
      rw [← hω.undoCount_past hp b mark, ← hω.undo_past hp b]
    have hcol : col S (stepFun S mark z i φ)
        = col S fun ω => stepFun S mark z i φ (extEnv (past ω)) := by
      funext ξ
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [ae_goodAt un i] with ω hω
      exact (hext ω hω).symm
    change S.mass (S.Mpath mark z l (S.Mop mark z i (col S fun ω => φ (past ω)))) = _
    rw [Mop_col un S mark hmark z i hφ, hcol, ih hψ]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_good un (S := S) (fun _ => 0) (l.reverse ++ [i])] with ω hω
    rw [lintegral_coins_cons]
    refine lintegral_congr fun c => ?_
    have hlen : (List.ofFn c).reverse.length = l.reverse.length := by simp
    have hrun := hω.run mark [i] l.reverse _ ω hlen
    have hg : GoodAt S i (S.revRun mark l.reverse (List.ofFn c).reverse ω).1 := hrun.1.1
    rw [hext _ hg]
    unfold stepFun
    have hm : Measurable fun b : Bool => z ^ (S.net.undoCount mark i
        ((S.revRun mark l.reverse (List.ofFn c).reverse ω).1, b)).toNat
        * φ (past (S.net.undo i ((S.revRun mark l.reverse (List.ofFn c).reverse ω).1, b))) :=
      measurable_of_countable _
    rw [← lintegral_const_mul _ hm]
    refine lintegral_congr fun b => ?_
    have e : S.revRun mark (i :: l).reverse (List.ofFn (Fin.cons b c)).reverse ω
        = (S.net.undo i ((S.revRun mark l.reverse (List.ofFn c).reverse ω).1, b),
          (S.revRun mark l.reverse (List.ofFn c).reverse ω).2
            + S.net.undoCount mark i
              ((S.revRun mark l.reverse (List.ofFn c).reverse ω).1, b)) := by
      rw [List.reverse_cons, List.ofFn_cons, List.reverse_cons]
      exact revRun_snoc S mark i b _ _ ω hlen
    rw [e]
    dsimp only
    rw [Int.toNat_add hrun.2 (hg.undoCount_nonneg b mark), pow_add, mul_assoc]

/-! ### The column of the reverse addition -/

private lemma vec_col (rest : RestUsed) (S : Sys) (mark : ∀ i, Finset (S.A i))
    (z : ℝ≥0∞) (h : S.V → ℕ) :
    S.vec mark z h = col S fun ω => z ^ (S.backExits mark h (extEnv (past ω))).toNat := by
  funext ξ
  have hν : Stationary (iidBits S.s) := (BitLawsStationary_holds S.V).1 S.s
  have hfb : ForwardBackward S.net (iidBits S.s) := (rest S _).2.2.2.2.2.1
  have hzp := AllMeas.measurable_zL S.net (S.int h)
  have hzm := AllMeas.measurable_zL S.net (-(S.int h))
  set f1 : Env S.A → (S.V → Bool) × (∀ i, S.A i → ℤ) := fun ω =>
    (fun i => ω.2 i (S.net.zL ω (S.int h) i), outCount ω (S.net.zL ω (S.int h))) with hf1
  set f2 : Env S.A → (S.V → Bool) × (∀ i, S.A i → ℤ) := fun ω =>
    (fun i => ω.2 i 0, -(outCount ω (S.net.zL ω (-(S.int h))))) with hf2
  have hm1 : Measurable f1 :=
    Measurable.prodMk
      (measurable_pi_iff.2 fun i => measurable_bits_at ((measurable_pi_apply i).comp hzp) i)
      (measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun a =>
        measurable_outCount_at hzp k a)
  have hm2 : Measurable f2 :=
    Measurable.prodMk (measurable_bits0 S)
      (measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun a =>
        (measurable_of_countable fun n : ℤ => -n).comp (measurable_outCount_at hzm k a))
  set G : (S.V → Bool) × (∀ i, S.A i → ℤ) → ℝ≥0∞ := fun p =>
    if p.1 = ξ then z ^ (∑ k, ∑ a ∈ mark k, p.2 k a).toNat else 0 with hG
  have hGm : Measurable G := measurable_of_countable G
  have hmap : Measure.map f1 S.law = Measure.map f2 S.law := hfb hν S.transient (S.int h)
  have heq : ∫⁻ ω, G (f1 ω) ∂S.law = ∫⁻ ω, G (f2 ω) ∂S.law := by
    rw [← lintegral_map hGm hm1, ← lintegral_map hGm hm2, hmap]
  have h1 : S.vec mark z h ξ = ∫⁻ ω, G (f1 ω) ∂S.law := by
    have hm : MeasurableSet {ω : Env S.A | S.finalBits h ω = ξ} :=
      (measurable_fst.comp hm1) (measurableSet_singleton ξ)
    unfold Sys.vec
    rw [← lintegral_indicator hm]
    refine lintegral_congr fun ω => ?_
    rw [Set.indicator_apply]
    rfl
  have h2 : ∫⁻ ω, G (f2 ω) ∂S.law
      = col S (fun ω => z ^ (S.backExits mark h (extEnv (past ω))).toNat) ξ := by
    have hm : MeasurableSet {ω : Env S.A | bits0 ω = ξ} :=
      measurable_bits0 S (measurableSet_singleton ξ)
    unfold col
    rw [← lintegral_indicator hm]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_goodEnd (S := S) h] with ω hω
    have e : S.backExits mark h (extEnv (past ω)) = S.backExits mark h ω :=
      (hω.of_past (past_extEnv ω).symm mark).2
    have e2 : ∑ k, ∑ a ∈ mark k, (f2 ω).2 k a = S.backExits mark h ω := by
      simp only [hf2, Pi.neg_apply, Finset.sum_neg_distrib]
      rfl
    rw [Set.indicator_apply]
    simp only [hG, e2, e]
    rfl
  rw [h1, heq, h2]

/-- The mass of the product of the operators along `γ` (l.501-505). -/
theorem revMass_of (rest : RestUsed) (un : UndoAll) : RevMass := by
  intro S mark hmark z _ _ h γ
  set φ : (∀ i, ℕ → S.A i) × (S.V → ℕ → Bool) → ℝ≥0∞ := fun p =>
    z ^ (S.backExits mark h (extEnv p)).toNat with hφ
  have hback : Measurable fun ω : Env S.A => S.backExits mark h ω :=
    (measurable_of_countable fun n : ℤ => -n).comp
      (measurable_marked_at mark (AllMeas.measurable_zL S.net (-(S.int h))))
  have hφm : Measurable φ :=
    (measurable_of_countable fun n : ℤ => z ^ n.toNat).comp (hback.comp measurable_extEnv)
  have htot : Measurable fun x : Env S.A × (Fin γ.length → Bool) =>
      z ^ S.revTotal mark h γ x.2 x.1 := by
    refine measurable_from_prod_countable_left fun c => ?_
    have hr := measurable_revRun S mark γ.reverse (List.ofFn c).reverse
    exact (measurable_of_countable fun n : ℤ => z ^ n.toNat).comp
      (hr.2.add (hback.comp hr.1))
  rw [vec_col rest S mark z h, lintegral_prod _ htot.aemeasurable]
  refine (mass_path un S mark hmark z γ hφm).trans (lintegral_congr_ae ?_)
  filter_upwards [ae_good un (S := S) h γ.reverse] with ω hω
  refine lintegral_congr fun c => ?_
  have hlen : (List.ofFn c).reverse.length = γ.reverse.length := by simp
  have hrun := Good.run mark (S := S) (h := h) [] γ.reverse (List.ofFn c).reverse ω
    (by rwa [List.append_nil]) hlen
  have hend : GoodEnd S h (S.revRun mark γ.reverse (List.ofFn c).reverse ω).1 := hrun.1
  have e : S.backExits mark h
        (extEnv (past (S.revRun mark γ.reverse (List.ofFn c).reverse ω).1))
      = S.backExits mark h (S.revRun mark γ.reverse (List.ofFn c).reverse ω).1 :=
    (hend.of_past (past_extEnv _).symm mark).2
  simp only [hφ, e, Sys.revTotal]
  rw [Int.toNat_add hrun.2 (hend.backExits_nonneg mark), pow_add]

end ArwLower
