/-
The two proxies on the tree.  The fresh bit of a vertex, the retention bit of a child and the
proposed old bit of a new visit are each independent of what they multiply.  So on the tree
without revisits each vertex contributes `p (3 r s - r - 2 r^2)`; a revisit needs a repeated
axis, which `AxisRepGoal` with `q = 1` bounds by `O(1/d)`.
-/
import HighDimSeeded.UpperReturns
import HighDimSeeded.Proofs.MeasTree
import HighDimSeeded.Proofs.ReleaseFin

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace NbTreeMean

variable {d : ℕ}

open Classical in
private noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0

private lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by
  unfold ind; split_ifs <;> norm_num

private lemma ind_le_one (P : Prop) : ind P ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

private lemma abs_ind (P : Prop) : |ind P| ≤ 1 := by
  rw [abs_of_nonneg (ind_nonneg P)]; exact ind_le_one P

private def bit (b : Bool) : ℝ := (b.toNat : ℝ)

private noncomputable def wt (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q

private lemma abs_bit_sub (b : Bool) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : |bit b - r| ≤ 1 := by
  obtain ⟨h0, h1⟩ := hr
  rw [abs_le]
  cases b <;> simp [bit] <;> constructor <;> linarith

/-! ### One mark -/

private lemma bint {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (M : ℝ) (h : ∀ a, |f a| ≤ M) :
    Integrable f μ :=
  Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable M
    (ae_of_all _ fun a => by simpa only [Real.norm_eq_abs] using h a)

private lemma int_coin {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (f : Bool → ℝ) :
    ∫ b, f b ∂coin01 q = q * f true + (1 - q) * f false := by
  have e : coin01 q = ENNReal.ofReal q • Measure.dirac true
      + ENNReal.ofReal (1 - q) • Measure.dirac false := by
    unfold coin01 ArwThreshold.coin
    rw [min_eq_left h1, max_eq_right h0]
  rw [e, integral_add_measure (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)
    (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal (by linarith)]
  rfl

private lemma int_step (hd : 0 < d) (f : Site d → ℝ) :
    ∫ x, f x ∂stepLaw d = (2 * (d : ℝ))⁻¹ * ∑ e : Fin d × Bool, f (nbr 0 e) := by
  unfold stepLaw
  rw [ite_eq_left hd, integral_smul_measure, integral_finsetSum_measure
    (fun e _ => integrable_dirac enorm_lt_top)]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, ENNReal.toReal_mul, ENNReal.toReal_ofNat]

private lemma sOf_mem {lam : ℝ} (hlam : 0 < lam) : 0 ≤ sOf lam ∧ sOf lam ≤ 1 := by
  unfold sOf
  constructor
  · positivity
  · rw [div_le_one (by linarith)]; linarith

section Laws

variable {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
  (hp : p ∈ Set.Icc (0 : ℝ) 1)
include hd hlam hr hp

private lemma int_mark (φ : Mark d → ℝ) (M : ℝ) (hφ : ∀ m, |φ m| ≤ M) :
    ∫ m, φ m ∂markLaw d lam r p = (2 * (d : ℝ))⁻¹ * ∑ e : Fin d × Bool,
      ∑ b : Bool, wt (sOf lam) b * ∑ c : Bool, wt r c * ∑ x : Bool,
        wt p x * φ (nbr 0 e, b, c, x) := by
  unfold markLaw
  rw [integral_prod _ (bint _ φ M hφ), int_step hd]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  rw [integral_prod _ (bint _ _ M fun w => hφ (nbr 0 e, w)),
    int_coin (sOf_mem hlam).1 (sOf_mem hlam).2]
  have h : ∀ b, ∫ w, φ (nbr 0 e, b, w) ∂(coin01 r).prod (coin01 p)
      = ∑ c : Bool, wt r c * ∑ x : Bool, wt p x * φ (nbr 0 e, b, c, x) := by
    intro b
    rw [integral_prod _ (bint _ _ M fun w => hφ (nbr 0 e, b, w)), int_coin hr.1 hr.2,
      int_coin hp.1 hp.2, int_coin hp.1 hp.2]
    simp only [Fintype.sum_bool, wt, ite_true, Bool.false_eq_true, ite_false]
  rw [h, h]
  simp only [Fintype.sum_bool, wt, ite_true, Bool.false_eq_true, ite_false]

/-- A function which does not see the step. -/
private lemma int_mark_const (φ : Mark d → ℝ) (g : Bool → Bool → Bool → ℝ)
    (hφ : ∀ a b c x, φ (a, b, c, x) = g b c x) (M : ℝ) (hM : ∀ m, |φ m| ≤ M) :
    ∫ m, φ m ∂markLaw d lam r p = ∑ b : Bool, wt (sOf lam) b * ∑ c : Bool, wt r c *
      ∑ x : Bool, wt p x * g b c x := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [int_mark hd hlam hr hp φ M hM]
  simp only [hφ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

private lemma mark_fresh (G : Mark d → ℝ) (hG : ∀ m, |G m| ≤ 1)
    (hinv : ∀ a c x, G (a, true, c, x) = G (a, false, c, x)) (g : Bool → ℝ)
    (hg : ∀ b, |g b| ≤ 1) :
    ∫ m, G m * g m.2.1 ∂markLaw d lam r p
      = (sOf lam * g true + (1 - sOf lam) * g false) * ∫ m, G m ∂markLaw d lam r p := by
  have h1 : ∀ m : Mark d, |G m * g m.2.1| ≤ 1 := fun m => by
    rw [abs_mul]; exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (hG m)) (hg _)
  rw [int_mark hd hlam hr hp _ 1 h1, int_mark hd hlam hr hp G 1 hG, mul_left_comm]
  refine congrArg _ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Fintype.sum_bool, wt, ite_true, Bool.false_eq_true, ite_false, hinv]
  ring

private lemma mark_prop (G : Mark d → ℝ) (hG : ∀ m, |G m| ≤ 1)
    (hinv : ∀ a b x, G (a, b, true, x) = G (a, b, false, x)) (g : Bool → ℝ)
    (hg : ∀ b, |g b| ≤ 1) :
    ∫ m, G m * g m.2.2.1 ∂markLaw d lam r p
      = (r * g true + (1 - r) * g false) * ∫ m, G m ∂markLaw d lam r p := by
  have h1 : ∀ m : Mark d, |G m * g m.2.2.1| ≤ 1 := fun m => by
    rw [abs_mul]; exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (hG m)) (hg _)
  rw [int_mark hd hlam hr hp _ 1 h1, int_mark hd hlam hr hp G 1 hG, mul_left_comm]
  refine congrArg _ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Fintype.sum_bool, wt, ite_true, Bool.false_eq_true, ite_false, hinv]
  ring

end Laws

/-! ### The marks of the tree -/

private lemma mp_update (lam r p : ℝ) (k : ℕ) :
    MeasurePreserving (fun z : Marks d × Mark d => Function.update z.1 k z.2)
      ((marksLaw d lam r p).prod (markLaw d lam r p)) (marksLaw d lam r p) := by
  have hm : Measurable fun z : Marks d × Mark d => Function.update z.1 k z.2 := by
    refine Measurable.of_eval fun j => ?_
    by_cases h : j = k
    · subst h
      simp only [Function.update_self]
      exact measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hm, ?_⟩
  unfold marksLaw
  refine Measure.eq_infinitePi _ fun S t ht => ?_
  rw [Measure.map_apply hm (MeasurableSet.pi S.countable_toSet fun i _ => ht i)]
  by_cases hk : k ∈ S
  · have e : (fun z : Marks d × Mark d => Function.update z.1 k z.2) ⁻¹' Set.pi S t
        = Set.pi (S.erase k : Set ℕ) t ×ˢ t k := by
      ext ⟨ω, m⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_erase]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, ?_⟩
        · simpa only [Function.update_of_ne hi.1] using h i hi.2
        · simpa only [Function.update_self] using h k hk
      · rintro ⟨h1, h2⟩ i hi
        by_cases hik : i = k
        · subst hik; simpa only [Function.update_self] using h2
        · simpa only [Function.update_of_ne hik] using h1 i ⟨hik, hi⟩
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i),
      Finset.prod_erase_mul _ _ hk]
  · have e : (fun z : Marks d × Mark d => Function.update z.1 k z.2) ⁻¹' Set.pi S t
        = Set.pi (S : Set ℕ) t ×ˢ Set.univ := by
      ext ⟨ω, m⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Finset.mem_coe, Set.mem_univ,
        and_true]
      refine forall₂_congr fun i hi => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hk)]
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i), measure_univ, mul_one]

private lemma indep (lam r p : ℝ) (k : ℕ) (F : Marks d → ℝ) (hF : Measurable F)
    (hF1 : ∀ ω, |F ω| ≤ 1) (g : Mark d → ℝ) (hg : ∀ m, |g m| ≤ 1) (A : ℝ)
    (h : ∀ ω, ∫ m, F (Function.update ω k m) * g m ∂markLaw d lam r p
      = A * ∫ m, F (Function.update ω k m) ∂markLaw d lam r p) :
    ∫ ω, F ω * g (ω k) ∂marksLaw d lam r p = A * ∫ ω, F ω ∂marksLaw d lam r p := by
  have : IsProbabilityMeasure (marksLaw d lam r p) := by unfold marksLaw; infer_instance
  have mp := mp_update (d := d) lam r p k
  have key : ∀ f : Marks d → ℝ, Measurable f → (∀ ω, |f ω| ≤ 1) →
      ∫ ω, f ω ∂marksLaw d lam r p = ∫ ω, ∫ m, f (Function.update ω k m)
        ∂markLaw d lam r p ∂marksLaw d lam r p := by
    intro f hf hf1
    have hi : Integrable (fun z : Marks d × Mark d => f (Function.update z.1 k z.2))
        ((marksLaw d lam r p).prod (markLaw d lam r p)) :=
      Integrable.of_bound (hf.comp mp.measurable).aestronglyMeasurable 1
        (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hf1 _)
    rw [← integral_prod _ hi]
    conv_lhs => rw [← mp.map_eq]
    rw [integral_map mp.measurable.aemeasurable hf.aestronglyMeasurable]
  have hgm : Measurable fun ω : Marks d => g (ω k) :=
    (measurable_of_countable g).comp (measurable_pi_apply k)
  have h1 := key (fun ω => F ω * g (ω k)) (hF.mul hgm) fun ω => by
    rw [abs_mul]; exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (hF1 ω)) (hg _)
  simp only [Function.update_self] at h1
  rw [h1, key F hF hF1, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ h)

/-- `F` does not see the mark of `k`. -/
private lemma indep_all (lam r p : ℝ) (k : ℕ) (F : Marks d → ℝ) (hF : Measurable F)
    (hF1 : ∀ ω, |F ω| ≤ 1) (hinv : ∀ ω m, F (Function.update ω k m) = F ω)
    (g : Mark d → ℝ) (hg : ∀ m, |g m| ≤ 1) :
    ∫ ω, F ω * g (ω k) ∂marksLaw d lam r p
      = (∫ m, g m ∂markLaw d lam r p) * ∫ ω, F ω ∂marksLaw d lam r p := by
  refine indep lam r p k F hF hF1 g hg _ fun ω => ?_
  simp only [hinv, integral_const_mul, integral_const, probReal_univ, one_smul]
  ring

/-! ### The tree -/

private lemma parent_lt {k : ℕ} (hk : k ≠ 0) : parent k < k := by unfold parent; omega

private lemma alive_child (ω : Marks d) (k i c : ℕ) (hi : i < 2) (hc : c = 2 * k + 1 + i) :
    Alive false ⊤ ω c ↔ Alive false ⊤ ω k ∧ (ω c).2.2.2 = true ∧
      i + (ω k).2.1.toNat < 1 + (data false ⊤ ω k).2.toNat := by
  have hc0 : c ≠ 0 := by omega
  have hpc : parent c = k := by unfold parent; omega
  have hcn : childNo c = i := by unfold childNo; omega
  unfold Alive
  rw [data_eq false ⊤ ω c]
  simp only [hc0, ite_false, hpc, hcn, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private def Rev (ω : Marks d) (k : ℕ) : Prop :=
  ∃ j < k, Alive false ⊤ ω j ∧ pos ω j = pos ω k

private lemma data_congr (ω1 ω2 : Marks d) (k : ℕ) (hlt : ∀ j < k, ω1 j = ω2 j)
    (hs : (ω1 k).1 = (ω2 k).1) (hx : (ω1 k).2.2.2 = (ω2 k).2.2.2) :
    (Alive false ⊤ ω1 k ↔ Alive false ⊤ ω2 k) ∧ (Rev ω1 k ↔ Rev ω2 k) ∧
      ((ω1 k).2.2.1 = (ω2 k).2.2.1 → (data false ⊤ ω1 k).2 = (data false ⊤ ω2 k).2) := by
  have H : ∀ j < k, pos ω1 j = pos ω2 j ∧ data false ⊤ ω1 j = data false ⊤ ω2 j :=
    fun j hj => agree_pos_data false ⊤ ω1 ω2 j fun i hi => hlt i (by omega)
  have hpos : pos ω1 k = pos ω2 k := by
    cases k with
    | zero => rw [pos, pos]
    | succ n =>
      have h := parent_lt (Nat.succ_ne_zero n)
      rw [pos, pos, (H _ h).1, hs]
  have hP : ((Finset.range k).filter fun j => (data false ⊤ ω1 j).1 = true ∧
        Below (top ⊤ k) j ∧ pos ω1 j = pos ω1 k)
      = (Finset.range k).filter fun j => (data false ⊤ ω2 j).1 = true ∧
        Below (top ⊤ k) j ∧ pos ω2 j = pos ω2 k := by
    refine Finset.filter_congr fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [(H j hj).2, (H j hj).1, hpos]
  refine ⟨?_, ?_, fun hc => ?_⟩
  · unfold Alive
    rw [data_eq false ⊤ ω1 k, data_eq false ⊤ ω2 k]
    by_cases hk : k = 0
    · simp only [hk, ite_true]
    · have h := parent_lt hk
      simp only [hk, ite_false, (H _ h).2, hlt _ h, hx]
  · unfold Rev Alive
    refine exists_congr fun j => and_congr_right fun hj => ?_
    rw [(H j hj).2, (H j hj).1, hpos]
  · rw [data_eq false ⊤ ω1 k, data_eq false ⊤ ω2 k]
    dsimp only
    simp only [hP]
    split_ifs with h1 h2
    · have := Finset.max'_mem _ h1
      rw [Finset.mem_filter, Finset.mem_range] at this
      rw [hlt _ this.1]
    · simp_all
    · exact hc

private lemma old_of_new (ω : Marks d) (k : ℕ) (h : ¬ Rev ω k) :
    (data false ⊤ ω k).2 = (ω k).2.2.1 := by
  have he : ¬ ((Finset.range k).filter fun j => (data false ⊤ ω j).1 = true ∧
      Below (top ⊤ k) j ∧ pos ω j = pos ω k).Nonempty := by
    rintro ⟨j, hj⟩
    rw [Finset.mem_filter, Finset.mem_range] at hj
    exact h ⟨j, hj.1, hj.2.1, hj.2.2.2⟩
  rw [data_eq false ⊤ ω k]
  dsimp only
  rw [dite_eq_right he]
  simp

private lemma retained_parent (ω : Marks d) (k : ℕ) (h : Retained ω k) :
    Retained ω (parent k) := by
  intro m hm
  rw [← Function.iterate_succ_apply] at hm ⊢
  exact h _ hm

private lemma no_rev (ω : Marks d) (hstep : ∀ k, ∃ e : Fin d × Bool, (ω k).1 = nbr 0 e)
    (hax : axisReps ω = 0) (k : ℕ) (hk : Alive false ⊤ ω k) : ¬ Rev ω k := by
  rintro ⟨j, hjk, hj, hpos⟩
  have hk0 : k ≠ 0 := by omega
  have hRk := ReleaseFin.retained_of_alive ω false ⊤ k hk
  obtain ⟨e, he⟩ := hstep k
  have hek : (ω k).1 e.1 ≠ 0 := by
    rw [he]
    unfold nbr
    rw [Function.update_self]
    split_ifs <;> simp
  have hzero : ∀ l < k, Retained ω l → pos ω l e.1 = 0 := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro hlk hRl
      cases hl : l with
      | zero => rw [pos]; rfl
      | succ n =>
        subst hl
        have hpl := parent_lt (Nat.succ_ne_zero n)
        have hstep0 : (ω (n + 1)).1 e.1 = 0 := by
          by_contra hne
          rw [axisReps, Set.encard_eq_zero] at hax
          have : k ∈ ({k : ℕ | k ≠ 0 ∧ Retained ω k ∧ ∃ j < k, j ≠ 0 ∧ Retained ω j ∧
              ∃ i : Fin d, (ω j).1 i ≠ 0 ∧ (ω k).1 i ≠ 0}) :=
            ⟨hk0, hRk, n + 1, hlk, Nat.succ_ne_zero n, hRl, e.1, hne, hek⟩
          rw [hax] at this
          exact this
        rw [pos, Pi.add_apply, hstep0, add_zero]
        exact ih _ hpl (hpl.trans hlk) (retained_parent ω _ hRl)
  have h1 := hzero j hjk (ReleaseFin.retained_of_alive ω false ⊤ j hj)
  have h2 : pos ω k e.1 = (ω k).1 e.1 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hpl := parent_lt (Nat.succ_ne_zero n)
    rw [pos, Pi.add_apply, hzero _ hpl (retained_parent ω _ hRk), zero_add]
  rw [hpos, h2] at h1
  exact hek h1

private lemma ae_step (lam r p : ℝ) (hd : 0 < d) :
    ∀ᵐ ω ∂marksLaw d lam r p, ∀ k, ∃ e : Fin d × Bool, (ω k).1 = nbr 0 e := by
  refine ae_all_iff.2 fun k => ?_
  have h0 : markLaw d lam r p {m | ¬ ∃ e : Fin d × Bool, m.1 = nbr 0 e} = 0 := by
    have : {m : Mark d | ¬ ∃ e : Fin d × Bool, m.1 = nbr 0 e}
        = {x : Site d | ¬ ∃ e : Fin d × Bool, x = nbr 0 e} ×ˢ Set.univ := by
      ext m
      simp
    have hs : stepLaw d {x : Site d | ¬ ∃ e : Fin d × Bool, x = nbr 0 e} = 0 := by
      unfold stepLaw
      rw [ite_eq_left hd, Measure.smul_apply, Measure.finsetSum_apply,
        Finset.sum_eq_zero, smul_zero]
      intro e _
      rw [Measure.dirac_apply, Set.indicator_of_notMem]
      exact fun h => h ⟨e, rfl⟩
    rw [this, markLaw, Measure.prod_prod, hs, zero_mul]
  have h := measurePreserving_eval_infinitePi (fun _ : ℕ => markLaw d lam r p) k
  exact h.quasiMeasurePreserving.ae (ae_iff.2 h0)

/-! ### The functions of the marks -/

private noncomputable def B (b : Bool) (k : ℕ) (ω : Marks d) : ℝ :=
  ind (Alive false ⊤ ω k ∧ (data false ⊤ ω k).2 = b)

private noncomputable def al (k : ℕ) (ω : Marks d) : ℝ := ind (Alive false ⊤ ω k)

private lemma al_eq (k : ℕ) (ω : Marks d) : al k ω = B true k ω + B false k ω := by
  unfold al B ind
  cases h : (data false ⊤ ω k).2 <;> by_cases ha : Alive false ⊤ ω k <;> simp [ha]

private lemma agree_le (ω ω' : Marks d) (k : ℕ) (hω : ∀ j ≤ k, ω j = ω' j) :
    ∀ j ≤ k, pos ω j = pos ω' j ∧ data false ⊤ ω j = data false ⊤ ω' j :=
  fun j hj => agree_pos_data false ⊤ ω ω' j fun i hi => hω i (hi.trans hj)

private lemma meas_B (b : Bool) (k : ℕ) : Measurable (B b k : Marks d → ℝ) := by
  refine measurable_of_agree _ k fun ω ω' hω => ?_
  unfold B Alive
  rw [(agree_le ω ω' k hω k le_rfl).2]

private lemma meas_al (k : ℕ) : Measurable (al k : Marks d → ℝ) := by
  refine measurable_of_agree _ k fun ω ω' hω => ?_
  unfold al Alive
  rw [(agree_le ω ω' k hω k le_rfl).2]

private lemma meas_alRev (P : Prop → Prop) (k : ℕ) :
    Measurable fun ω : Marks d => ind (Alive false ⊤ ω k ∧ P (Rev ω k)) := by
  refine measurable_of_agree _ k fun ω ω' hω => ?_
  have h := data_congr ω ω' k (fun j hj => hω j hj.le) (by rw [hω k le_rfl])
    (by rw [hω k le_rfl])
  simp only [propext h.1, propext h.2.1]

private lemma B_later (b : Bool) (k c : ℕ) (hc : k < c) (ω : Marks d) (m : Mark d) :
    B b k (Function.update ω c m) = B b k ω := by
  unfold B Alive
  rw [(agree_le (Function.update ω c m) ω k
    (fun j hj => Function.update_of_ne (by omega) _ _) k le_rfl).2]

private lemma B_fresh (b : Bool) (k : ℕ) (ω : Marks d) (a : Site d) (c x : Bool) :
    B b k (Function.update ω k (a, true, c, x)) = B b k (Function.update ω k (a, false, c, x)) := by
  have h := data_congr (Function.update ω k (a, true, c, x))
    (Function.update ω k (a, false, c, x)) k
    (fun j hj => by rw [Function.update_of_ne hj.ne, Function.update_of_ne hj.ne])
    (by simp) (by simp)
  unfold B
  simp only [propext h.1, h.2.2 (by simp)]

private def gq (r : ℝ) (i t : ℕ) (f : Bool) : ℝ := if i + f.toNat < t then bit f - r else 0

private lemma abs_gq {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (i t : ℕ) (f : Bool) :
    |gq r i t f| ≤ 1 := by
  unfold gq
  split_ifs
  · exact abs_bit_sub f hr
  · simp

/-- The parent's term at the child `i` of `k`. -/
private noncomputable def par (r : ℝ) (i k : ℕ) (ω : Marks d) : ℝ :=
  al (2 * k + 1 + i) ω * (bit (ω k).2.1 - r)

open Classical in
private noncomputable def chi (r : ℝ) (k : ℕ) (ω : Marks d) : ℝ :=
  if (data false ⊤ ω k).2 = true ∧ Alive false ⊤ ω (2 * k + 1)
    then bit (ω (2 * k + 1)).2.1 - r else 0

private lemma par_eq (r : ℝ) (i k : ℕ) (hi : i < 2) (ω : Marks d) :
    par r i k ω = (B true k ω * gq r i 2 (ω k).2.1 + B false k ω * gq r i 1 (ω k).2.1)
      * bit (ω (2 * k + 1 + i)).2.2.2 := by
  unfold par al B ind gq
  rw [propext (alive_child ω k i _ hi rfl)]
  cases h : (data false ⊤ ω k).2 <;> by_cases ha : Alive false ⊤ ω k <;>
    cases hx : (ω (2 * k + 1 + i)).2.2.2 <;> simp [ha, bit]

private lemma chi_eq (r : ℝ) (k : ℕ) (ω : Marks d) :
    chi r k ω = B true k ω *
      (bit (ω (2 * k + 1)).2.2.2 * (bit (ω (2 * k + 1)).2.1 - r)) := by
  have h := alive_child ω k 0 (2 * k + 1) two_pos (by omega)
  unfold chi B ind
  by_cases hb : (data false ⊤ ω k).2 = true
  · have h2 : (ω k).2.1.toNat < 2 := by cases (ω k).2.1 <;> simp
    by_cases ha : Alive false ⊤ ω k
    · cases hx : (ω (2 * k + 1)).2.2.2 <;> simp [h, hb, ha, hx, bit, h2]
    · simp [h, ha]
  · simp [hb]

/-! ### The means -/

section Means

variable {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
  (hp : p ∈ Set.Icc (0 : ℝ) 1)
include hd hlam hr hp

omit hd hlam hr hp in
private lemma int_B (g : Mark d → ℝ) (hg : ∀ m, |g m| ≤ 1) (b : Bool) (k c : ℕ) (hc : k < c) :
    ∫ ω, B b k ω * g (ω c) ∂marksLaw d lam r p
      = (∫ m, g m ∂markLaw d lam r p) * ∫ ω, B b k ω ∂marksLaw d lam r p :=
  indep_all lam r p c (B b k) (meas_B b k) (fun _ => abs_ind _)
    (fun ω m => B_later b k c hc ω m) g hg

private lemma int_Bf (g : Bool → ℝ) (hg : ∀ f, |g f| ≤ 1) (b : Bool) (k : ℕ) :
    ∫ ω, B b k ω * g (ω k).2.1 ∂marksLaw d lam r p
      = (sOf lam * g true + (1 - sOf lam) * g false) * ∫ ω, B b k ω ∂marksLaw d lam r p :=
  indep lam r p k (B b k) (meas_B b k) (fun _ => abs_ind _) (fun m => g m.2.1)
    (fun _ => hg _) _ fun ω => mark_fresh hd hlam hr hp
      (fun m => B b k (Function.update ω k m)) (fun _ => abs_ind _)
      (fun a c x => B_fresh b k ω a c x) g hg

private lemma int_new (k : ℕ) :
    ∫ ω, ind (Alive false ⊤ ω k ∧ ¬ Rev ω k) * (bit (ω k).2.2.1 - r) ∂marksLaw d lam r p
      = 0 := by
  have hg : ∀ b, |bit b - r| ≤ 1 := fun b => abs_bit_sub b hr
  have h := indep (d := d) lam r p k (fun ω => ind (Alive false ⊤ ω k ∧ ¬ Rev ω k))
    (meas_alRev (fun q => ¬ q) k) (fun _ => abs_ind _) (fun m => bit m.2.2.1 - r)
    (fun _ => hg _) (r * (bit true - r) + (1 - r) * (bit false - r)) fun ω => by
      refine mark_prop hd hlam hr hp (fun m => ind (Alive false ⊤ (Function.update ω k m) k ∧
        ¬ Rev (Function.update ω k m) k)) (fun _ => abs_ind _) (fun a b x => ?_)
        (fun c => bit c - r) hg
      have h := data_congr (Function.update ω k (a, b, true, x))
        (Function.update ω k (a, b, false, x)) k
        (fun j hj => by rw [Function.update_of_ne hj.ne, Function.update_of_ne hj.ne])
        (by simp) (by simp)
      simp only [propext h.1, propext h.2.1]
  rw [h]
  have : r * (bit true - r) + (1 - r) * (bit false - r) = 0 := by
    simp only [bit, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero]
    ring
  rw [this, zero_mul]

/-- The old bit of a live vertex has mean `r` up to revisits. -/
private lemma abs_old (k : ℕ) :
    |(∫ ω, B true k ω ∂marksLaw d lam r p) - r * ∫ ω, al k ω ∂marksLaw d lam r p|
      ≤ ∫ ω, ind (Alive false ⊤ ω k ∧ Rev ω k) ∂marksLaw d lam r p := by
  have : IsProbabilityMeasure (marksLaw d lam r p) := by unfold marksLaw; infer_instance
  have hbd : ∀ f : Marks d → ℝ, Measurable f → (∀ ω, |f ω| ≤ 1) →
      Integrable f (marksLaw d lam r p) := fun f hf h1 =>
    Integrable.of_bound hf.aestronglyMeasurable 1
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using h1 ω)
  have hiB := hbd _ (meas_B (d := d) true k) (fun _ => abs_ind _)
  have hial := hbd _ (meas_al (d := d) k) (fun _ => abs_ind _)
  have hiR := hbd _ (meas_alRev (d := d) (fun q => q) k) (fun _ => abs_ind _)
  have hbit : Measurable fun ω : Marks d => bit (ω k).2.2.1 - r :=
    (measurable_of_countable fun m : Mark d => bit m.2.2.1 - r).comp (measurable_pi_apply k)
  have hiN : Integrable (fun ω : Marks d =>
      ind (Alive false ⊤ ω k ∧ ¬ Rev ω k) * (bit (ω k).2.2.1 - r)) (marksLaw d lam r p) :=
    hbd _ ((meas_alRev (fun q => ¬ q) k).mul hbit) fun ω => by
      rw [abs_mul]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (abs_ind _)) (abs_bit_sub _ hr)
  have h0 : (∫ ω, B true k ω ∂marksLaw d lam r p) - r * ∫ ω, al k ω ∂marksLaw d lam r p
      = ∫ ω, (B true k ω - r * al k ω
          - ind (Alive false ⊤ ω k ∧ ¬ Rev ω k) * (bit (ω k).2.2.1 - r))
          ∂marksLaw d lam r p := by
    have e1 := integral_sub (hiB.sub (hial.const_mul r)) hiN
    have e2 := integral_sub hiB (hial.const_mul r)
    simp only [Pi.sub_apply] at e1
    rw [e1, e2, integral_const_mul, int_new hd hlam hr hp k, sub_zero]
  rw [h0, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hiR (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  unfold B al ind
  by_cases ha : Alive false ⊤ ω k
  · by_cases hR : Rev ω k
    · simp only [ha, hR, true_and, and_true, not_true_eq_false, and_false, ite_true, ite_false,
        zero_mul, sub_zero, mul_one]
      cases h : (data false ⊤ ω k).2
      · simpa [abs_of_nonneg hr.1] using hr.2
      · simp only [ite_true]
        rw [abs_of_nonneg (by linarith [hr.2])]
        linarith [hr.1]
    · rw [old_of_new ω k hR]
      cases (ω k).2.2.1 <;> simp [ha, hR, bit]
  · simp [ha]

end Means

end NbTreeMean

open NbTreeMean

open scoped Classical in
theorem NbTreeMeanStmt_holds : NbTreeMeanStmt := by
  intro hsub haxis lam hlam p hp0 hp8
  obtain ⟨C1, h1⟩ := hsub lam hlam p hp0 hp8 1
  obtain ⟨C2, h2⟩ := haxis lam hlam p hp0 hp8 1 1
  refine ⟨2 * max C2 0, fun d r hd hr => ?_⟩
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  have : IsProbabilityMeasure (marksLaw d lam r p) := by unfold marksLaw; infer_instance
  set μ := marksLaw d lam r p with hμ
  set s := sOf lam with hs
  have hs01 := sOf_mem hlam
  rw [← hs] at hs01
  have hbd : ∀ f : Marks d → ℝ, Measurable f → (∀ ω, |f ω| ≤ 1) → Integrable f μ :=
    fun f hf h1 => Integrable.of_bound hf.aestronglyMeasurable 1
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using h1 ω)
  have hbitm : ∀ (j : ℕ) (g : Mark d → ℝ), Measurable fun ω : Marks d => g (ω j) :=
    fun j g => (measurable_of_countable g).comp (measurable_pi_apply j)
  -- the retention tree is finite in mean
  set R : ℕ → Marks d → ℝ≥0∞ := fun k ω => if Retained ω k then 1 else 0 with hR
  have hRm : ∀ k, Measurable (R k) := by
    intro k
    refine measurable_of_agree _ k fun ω ω' hω => ?_
    have hit : ∀ m : ℕ, parent^[m] k ≤ k := by
      intro m
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact le_trans (by unfold parent; omega) ih
    have : Retained ω k ↔ Retained ω' k := by
      unfold Retained
      exact forall_congr' fun m => by rw [hω _ (hit m)]
    simp only [hR, this]
  have hRsum : ∫⁻ ω, ∑' k, R k ω ∂μ ≠ ∞ := by
    have h := (h1 d r ⊤ hd hr).2
    simp only [pow_one] at h
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hRsum' : ∑' k, ∫⁻ ω, R k ω ∂μ ≠ ∞ := by
    rwa [lintegral_tsum fun k => (hRm k).aemeasurable] at hRsum
  have hRae : ∀ᵐ ω ∂μ, ∑' k, R k ω ≠ ∞ :=
    (ae_lt_top (Measurable.tsum hRm) hRsum).mono fun ω h => h.ne
  have hRtop : ∀ k ω, R k ω ≠ ∞ := fun k ω => by
    simp only [hR]; split_ifs <;> simp
  have hRreal : ∀ k (ω : Marks d), (R k ω).toReal = ind (Retained ω k) := by
    intro k ω
    simp only [hR, ind]
    split_ifs <;> simp
  have halR : ∀ k (ω : Marks d), al k ω ≤ ind (Retained ω k) := by
    intro k ω
    unfold al ind
    by_cases ha : Alive false ⊤ ω k
    · rw [ite_eq_left ha, ite_eq_left (ReleaseFin.retained_of_alive ω false ⊤ k ha)]
    · rw [ite_eq_right ha]; split_ifs <;> norm_num
  have hchild : ∀ i < 2, ∀ k (ω : Marks d), al (2 * k + 1 + i) ω ≤ al k ω := by
    intro i hi k ω
    unfold al ind
    by_cases ha : Alive false ⊤ ω (2 * k + 1 + i)
    · rw [ite_eq_left ha, ite_eq_left ((alive_child ω k i _ hi rfl).1 ha).1]
    · rw [ite_eq_right ha]; split_ifs <;> norm_num
  have hal0 : ∀ k (ω : Marks d), 0 ≤ al k ω := fun k ω => ind_nonneg _
  -- the three terms at `k`
  have hpar_le : ∀ i < 2, ∀ k (ω : Marks d), |par r i k ω| ≤ al k ω := by
    intro i hi k ω
    unfold par
    rw [abs_mul, abs_of_nonneg (hal0 _ _)]
    exact le_trans (mul_le_of_le_one_right (hal0 _ _) (abs_bit_sub _ hr)) (hchild i hi k ω)
  have hchi_le : ∀ k (ω : Marks d), |chi r k ω| ≤ al k ω := by
    intro k ω
    have h := hchild 0 two_pos k ω
    simp only [add_zero] at h
    refine le_trans ?_ h
    unfold chi al ind
    by_cases ha : (data false ⊤ ω k).2 = true ∧ Alive false ⊤ ω (2 * k + 1)
    · rw [ite_eq_left ha, ite_eq_left ha.2]; exact abs_bit_sub _ hr
    · rw [ite_eq_right ha, abs_zero]; split_ifs <;> norm_num
  have hpar_m : ∀ i k, Measurable (par r i k : Marks d → ℝ) := fun i k =>
    (meas_al _).mul (hbitm k fun m => bit m.2.1 - r)
  have hchi_m : ∀ k, Measurable (chi r k : Marks d → ℝ) := by
    intro k
    have e : (chi r k : Marks d → ℝ) = fun ω => B true k ω *
        (bit (ω (2 * k + 1)).2.2.2 * (bit (ω (2 * k + 1)).2.1 - r)) := funext (chi_eq r k)
    rw [e]
    exact (meas_B true k).mul (hbitm (2 * k + 1) fun m => bit m.2.2.2 * (bit m.2.1 - r))
  have hal1 : ∀ k (ω : Marks d), al k ω ≤ 1 := fun k ω => ind_le_one _
  have hpar_i : ∀ i < 2, ∀ k, Integrable (par r i k : Marks d → ℝ) μ := fun i hi k =>
    hbd _ (hpar_m i k) fun ω => le_trans (hpar_le i hi k ω) (hal1 _ _)
  have hchi_i : ∀ k, Integrable (chi r k : Marks d → ℝ) μ := fun k =>
    hbd _ (hchi_m k) fun ω => le_trans (hchi_le k ω) (hal1 _ _)
  have hal_i : ∀ k, Integrable (al k : Marks d → ℝ) μ := fun k =>
    hbd _ (meas_al k) fun _ => abs_ind _
  -- the means of the three terms
  have hbit1 : ∀ b : Bool, |bit b| ≤ 1 := fun b => by cases b <;> simp [bit]
  have hmean_par : ∀ i < 2, ∀ k, ∫ ω, par r i k ω ∂μ
      = p * ((s * gq r i 2 true + (1 - s) * gq r i 2 false) * (∫ ω, B true k ω ∂μ)
          + (s * gq r i 1 true + (1 - s) * gq r i 1 false) * ∫ ω, B false k ω ∂μ) := by
    intro i hi k
    set Q : Marks d → ℝ := fun ω =>
      B true k ω * gq r i 2 (ω k).2.1 + B false k ω * gq r i 1 (ω k).2.1 with hQ
    have hQm : Measurable Q :=
      ((meas_B true k).mul (hbitm k fun m => gq r i 2 m.2.1)).add
        ((meas_B false k).mul (hbitm k fun m => gq r i 1 m.2.1))
    have hQ1 : ∀ ω, |Q ω| ≤ 1 := by
      intro ω
      have a := abs_gq hr i 2 (ω k).2.1
      have b := abs_gq hr i 1 (ω k).2.1
      simp only [hQ, B, ind]
      cases h : (data false ⊤ ω k).2 <;> by_cases ha : Alive false ⊤ ω k <;> simp [ha, a, b]
    have hQc : ∀ ω m, Q (Function.update ω (2 * k + 1 + i) m) = Q ω := by
      intro ω m
      simp only [hQ, B_later _ k _ (by omega : k < 2 * k + 1 + i)]
      rw [Function.update_of_ne (by omega : k ≠ 2 * k + 1 + i)]
    have e : (par r i k : Marks d → ℝ) = fun ω => Q ω * bit (ω (2 * k + 1 + i)).2.2.2 :=
      funext (par_eq r i k hi)
    rw [e, hμ, indep_all lam r p _ Q hQm hQ1 hQc (fun m => bit m.2.2.2) (fun _ => hbit1 _),
      int_mark_const hd hlam hr hp (fun m => bit m.2.2.2) (fun _ _ x => bit x)
        (fun _ _ _ _ => rfl) 1 (fun _ => hbit1 _), ← hμ, ← hs]
    have hp' : ∑ b : Bool, wt s b * ∑ c : Bool, wt r c * ∑ x : Bool, wt p x * bit x = p := by
      simp only [Fintype.sum_bool, wt, bit, ite_true, Bool.false_eq_true, ite_false,
        Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero]
      ring
    rw [hp']
    refine congrArg _ ?_
    have hint : ∀ (b : Bool) (t : ℕ), Integrable (fun ω => B b k ω * gq r i t (ω k).2.1) μ :=
      fun b t => hbd _ ((meas_B b k).mul (hbitm k fun m => gq r i t m.2.1)) fun ω => by
        rw [abs_mul]
        exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (abs_ind _)) (abs_gq hr _ _ _)
    simp only [hQ]
    rw [integral_add (hint true 2) (hint false 1), hμ,
      int_Bf hd hlam hr hp _ (abs_gq hr i 2) true k,
      int_Bf hd hlam hr hp _ (abs_gq hr i 1) false k]
  have hmean_chi : ∀ k, ∫ ω, chi r k ω ∂μ = p * (s - r) * ∫ ω, B true k ω ∂μ := by
    intro k
    have hg : ∀ m : Mark d, |bit m.2.2.2 * (bit m.2.1 - r)| ≤ 1 := fun m => by
      rw [abs_mul]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (hbit1 _)) (abs_bit_sub _ hr)
    have e : (chi r k : Marks d → ℝ) = fun ω => B true k ω *
        (bit (ω (2 * k + 1)).2.2.2 * (bit (ω (2 * k + 1)).2.1 - r)) := funext (chi_eq r k)
    rw [e, hμ, int_B (fun m => bit m.2.2.2 * (bit m.2.1 - r)) hg true k
        (2 * k + 1) (by omega),
      int_mark_const hd hlam hr hp (fun m => bit m.2.2.2 * (bit m.2.1 - r))
        (fun b _ x => bit x * (bit b - r)) (fun _ _ _ _ => rfl) 1 hg, ← hs]
    refine congrArg (· * _) ?_
    simp only [Fintype.sum_bool, wt, bit, ite_true, Bool.false_eq_true, ite_false,
      Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero]
    ring
  set H : ℕ → Marks d → ℝ := fun k ω => par r 0 k ω + par r 1 k ω + chi r k ω with hH
  set c : ℝ := p * (r * s - r * (uOf lam + r) + r * (s - r)) with hc
  set e : ℕ → ℝ := fun k => ∫ ω, ind (Alive false ⊤ ω k ∧ Rev ω k) ∂μ with he
  have hdiff : ∀ k, |(∫ ω, H k ω ∂μ) - c * ∫ ω, al k ω ∂μ| ≤ 2 * e k := by
    intro k
    have hHk : ∫ ω, H k ω ∂μ = (∫ ω, par r 0 k ω ∂μ) + (∫ ω, par r 1 k ω ∂μ)
        + ∫ ω, chi r k ω ∂μ := by
      have a := integral_add ((hpar_i 0 two_pos k).add (hpar_i 1 one_lt_two k)) (hchi_i k)
      have b := integral_add (hpar_i 0 two_pos k) (hpar_i 1 one_lt_two k)
      simp only [Pi.add_apply] at a
      simp only [hH]
      rw [a, b]
    have hak : ∫ ω, al k ω ∂μ = (∫ ω, B true k ω ∂μ) + ∫ ω, B false k ω ∂μ := by
      have hiB : ∀ b, Integrable (B b k : Marks d → ℝ) μ := fun b =>
        hbd _ (meas_B b k) fun _ => abs_ind _
      rw [← integral_add (hiB true) (hiB false)]
      exact integral_congr_ae (ae_of_all _ (al_eq k))
    have hid : (∫ ω, H k ω ∂μ) - c * ∫ ω, al k ω ∂μ
        = 2 * p * (s - r) * ((∫ ω, B true k ω ∂μ) - r * ∫ ω, al k ω ∂μ) := by
      rw [hHk, hmean_par 0 two_pos, hmean_par 1 one_lt_two, hmean_chi, hak, hc]
      have hu : uOf lam = 1 - s := rfl
      rw [hu]
      simp only [gq, bit, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero,
        show (0 : ℕ) + 1 < 2 from by omega, show (0 : ℕ) + 0 < 2 from by omega,
        show ¬ (0 : ℕ) + 1 < 1 from by omega, show (0 : ℕ) + 0 < 1 from by omega,
        show ¬ (1 : ℕ) + 1 < 2 from by omega,
        show ¬ (1 : ℕ) + 1 < 1 from by omega,
        ite_true, ite_false]
      ring
    have hb := abs_old hd hlam hr hp (lam := lam) k
    rw [← hμ] at hb
    have hsr : |s - r| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hr.1, hr.2, hs01.1, hs01.2]
    have h2p : |2 * p * (s - r)| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * p)]
      calc 2 * p * |s - r| ≤ 2 * p * 1 := by
            exact mul_le_mul_of_nonneg_left hsr (by linarith)
        _ ≤ 2 := by linarith
    rw [hid, abs_mul]
    exact mul_le_mul h2p hb (abs_nonneg _) zero_le_two
  -- sums over the tree
  have hswap : ∀ (f : ℕ → Marks d → ℝ) (M : ℝ), 0 ≤ M → (∀ k, Measurable (f k)) →
      (∀ k ω, |f k ω| ≤ M * ind (Retained ω k)) →
      (∫ ω, ∑' k, f k ω ∂μ = ∑' k, ∫ ω, f k ω ∂μ) ∧ Summable fun k => ∫ ω, f k ω ∂μ := by
    intro f M hM hfm hf
    have hle : ∀ k, ∫⁻ ω, ‖f k ω‖ₑ ∂μ ≤ ENNReal.ofReal M * ∫⁻ ω, R k ω ∂μ := by
      intro k
      rw [← lintegral_const_mul _ (hRm k)]
      refine lintegral_mono fun ω => ?_
      rw [Real.enorm_eq_ofReal_abs]
      refine le_trans (ENNReal.ofReal_le_ofReal (hf k ω)) ?_
      rw [ENNReal.ofReal_mul hM, ← hRreal, ENNReal.ofReal_toReal (hRtop k ω)]
    have hfin : ∑' k, ∫⁻ ω, ‖f k ω‖ₑ ∂μ ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hRsum'
    refine ⟨integral_tsum (fun k => (hfm k).aestronglyMeasurable) hfin, ?_⟩
    refine Summable.of_norm_bounded (ENNReal.summable_toReal hfin) fun k => ?_
    refine le_trans (norm_integral_le_lintegral_norm _) (le_of_eq ?_)
    simp only [ofReal_norm]
  have hH_le : ∀ k (ω : Marks d), |H k ω| ≤ 3 * ind (Retained ω k) := by
    intro k ω
    have a := hpar_le 0 two_pos k ω
    have b := hpar_le 1 one_lt_two k ω
    have c' := hchi_le k ω
    have d' := halR k ω
    have t1 := abs_add_le (par r 0 k ω + par r 1 k ω) (chi r k ω)
    have t2 := abs_add_le (par r 0 k ω) (par r 1 k ω)
    simp only [hH]
    linarith
  have hHm : ∀ k, Measurable (H k) := fun k =>
    ((hpar_m 0 k).add (hpar_m 1 k)).add (hchi_m k)
  obtain ⟨hHint, hHsum⟩ := hswap H 3 (by norm_num) hHm hH_le
  obtain ⟨haint, hasum⟩ := hswap al 1 zero_le_one meas_al fun k ω => by
    rw [abs_of_nonneg (hal0 _ _), one_mul]; exact halR k ω
  -- the sum over the vertices is the sum of `H`
  have hae : ∀ᵐ ω ∂μ, (∑' k, if Alive false ⊤ ω k then treeNb r ω k else 0) = ∑' k, H k ω := by
    filter_upwards [hRae] with ω hω
    have hsR : Summable fun k => ind (Retained ω k) := by
      refine (ENNReal.summable_toReal hω).congr fun k => hRreal k ω
    have hs' : ∀ f : ℕ → ℝ, (∀ k, |f k| ≤ ind (Retained ω k)) → Summable f := fun f hf =>
      Summable.of_norm_bounded hsR fun k => by simpa only [Real.norm_eq_abs] using hf k
    set q : ℕ → ℝ := fun k => al k ω * (if k = 0 then 0 else bit (ω (parent k)).2.1 - r) with hq
    have hsq : Summable q := hs' q fun k => by
      simp only [hq]
      rw [abs_mul, abs_of_nonneg (hal0 _ _)]
      refine le_trans (mul_le_of_le_one_right (hal0 _ _) ?_) (halR k ω)
      split_ifs
      · simp
      · exact abs_bit_sub _ hr
    have hschi : Summable fun k => chi r k ω := hs' _ fun k => le_trans (hchi_le k ω) (halR k ω)
    have hspar : ∀ i < 2, Summable fun k => par r i k ω := fun i hi =>
      hs' _ fun k => le_trans (hpar_le i hi k ω) (halR k ω)
    have hsplit : ∀ k, (if Alive false ⊤ ω k then treeNb r ω k else 0) = q k + chi r k ω := by
      intro k
      have hchi0 : ¬ Alive false ⊤ ω k → chi r k ω = 0 := by
        intro ha
        have h := hchi_le k ω
        have : al k ω = 0 := by unfold al ind; rw [ite_eq_right ha]
        rw [this] at h
        exact abs_eq_zero.1 (le_antisymm h (abs_nonneg _))
      simp only [hq, al, ind]
      by_cases ha : Alive false ⊤ ω k
      · rw [ite_eq_left ha, ite_eq_left ha, one_mul]
        unfold treeNb chi bit
        rfl
      · rw [ite_eq_right ha, ite_eq_right ha, zero_mul, zero_add, hchi0 ha]
    have hodd : ∀ k, q (2 * k + 1) = par r 0 k ω := by
      intro k
      have hpk : parent (2 * k + 1) = k := by unfold parent; omega
      simp only [hq, par, add_zero, hpk, ite_eq_right (Nat.succ_ne_zero (2 * k))]
    have heven : ∀ k, q (2 * k + 1 + 1) = par r 1 k ω := by
      intro k
      have hpk : parent (2 * k + 1 + 1) = k := by unfold parent; omega
      simp only [hq, par, hpk, ite_eq_right (Nat.succ_ne_zero (2 * k + 1))]
    have hq0 : q 0 = 0 := by simp [hq]
    have hqsum : ∑' k, q k = (∑' k, par r 0 k ω) + ∑' k, par r 1 k ω := by
      have h := tsum_even_add_odd (f := fun n => q (n + 1))
        ((hspar 0 two_pos).congr fun k => (hodd k).symm)
        ((hspar 1 one_lt_two).congr fun k => (heven k).symm)
      rw [hsq.tsum_eq_zero_add, hq0, zero_add, ← h]
      simp only [hodd, heven]
    rw [tsum_congr hsplit, hsq.tsum_add hschi, hqsum]
    simp only [hH]
    rw [((hspar 0 two_pos).add (hspar 1 one_lt_two)).tsum_add hschi,
      (hspar 0 two_pos).tsum_add (hspar 1 one_lt_two)]
  have hV : (∫ ω, (∑' k, if Alive false ⊤ ω k then (1 : ℝ) else 0) ∂μ)
      = ∑' k, ∫ ω, al k ω ∂μ := by
    rw [← haint]
    refine integral_congr_ae (ae_of_all _ fun ω => tsum_congr fun k => ?_)
    unfold al ind
    congr
  rw [integral_congr_ae hae, hHint, hV]
  -- the revisits
  have hesum : Summable e ∧ ∑' k, e k ≤ max C2 0 * tauOf d := by
    set E : ℕ → Marks d → ℝ≥0∞ := fun k ω =>
      ENNReal.ofReal (ind (Alive false ⊤ ω k ∧ Rev ω k)) with hE
    have hEm : ∀ k, Measurable (E k) := fun k => (meas_alRev (fun q => q) k).ennreal_ofReal
    have hek : ∀ k, e k = (∫⁻ ω, E k ω ∂μ).toReal := fun k =>
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => ind_nonneg _)
        (meas_alRev (fun q => q) k).aestronglyMeasurable
    have hle : ∑' k, ∫⁻ ω, E k ω ∂μ ≤ ENNReal.ofReal (max C2 0 * tauOf d) := by
      rw [← lintegral_tsum fun k => (hEm k).aemeasurable]
      have h := h2 d r hd hr
      simp only [pow_one, Nat.cast_one] at h
      refine le_trans (lintegral_mono_ae ?_) (le_trans h (ENNReal.ofReal_le_ofReal ?_))
      · filter_upwards [ae_step lam r p hd] with ω hω
        by_cases hax : axisReps ω = 0
        · have : ∀ k, E k ω = 0 := fun k => by
            simp only [hE, ind]
            rw [ite_eq_right (fun h => no_rev ω hω hax k h.1 h.2), ENNReal.ofReal_zero]
          simp [this]
        · rw [ite_eq_left (Order.one_le_iff_ne_zero.2 hax), mul_one]
          unfold retSize
          refine ENNReal.tsum_le_tsum fun k => ?_
          simp only [hE, ind]
          by_cases ha : Alive false ⊤ ω k ∧ Rev ω k
          · rw [ite_eq_left ha, ite_eq_left (ReleaseFin.retained_of_alive ω false ⊤ k ha.1),
              ENNReal.ofReal_one]
          · rw [ite_eq_right ha, ENNReal.ofReal_zero]; exact zero_le
      · refine mul_le_mul_of_nonneg_right (le_max_left _ _) ?_
        unfold tauOf; positivity
    have hfin : ∑' k, ∫⁻ ω, E k ω ∂μ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    refine ⟨(ENNReal.summable_toReal hfin).congr fun k => (hek k).symm, ?_⟩
    rw [tsum_congr hek, ← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hfin)]
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (le_max_right _ _) ?_) hle
    unfold tauOf; positivity
  obtain ⟨hesm, hele⟩ := hesum
  have hca := hasum.mul_left c
  have hfinal : |(∑' k, ∫ ω, H k ω ∂μ) - c * ∑' k, ∫ ω, al k ω ∂μ| ≤ ∑' k, 2 * e k := by
    rw [← tsum_mul_left, ← hHsum.tsum_sub hca, ← Real.norm_eq_abs]
    exact tsum_of_norm_bounded (hesm.mul_left 2).hasSum fun k => by
      simpa only [Real.norm_eq_abs] using hdiff k
  refine le_trans hfinal ?_
  rw [tsum_mul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left hele zero_le_two

end ArwHighDim.Seeded
