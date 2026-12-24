import HighDimSeeded.Proofs.FullHistoryCouple

/-! The expected number of far pairs, weighted by the size of the retention tree. -/

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace FullHistoryPair

open FullHistory

variable {d : ℕ}

/-! ## The step law -/

lemma nbr_zero (e : Fin d × Bool) :
    nbr (0 : Site d) e = Pi.single e.1 (if e.2 = true then 1 else -1) := by
  unfold nbr
  rw [Pi.zero_apply, zero_add]
  rfl

lemma neg_nbr (e : Fin d × Bool) : -nbr (0 : Site d) e = nbr 0 (e.1, !e.2) := by
  rw [nbr_zero, nbr_zero, ← Pi.single_neg]
  cases e.2 <;> simp

lemma step_neg (d : ℕ) : (stepLaw d).map (fun x => -x) = stepLaw d := by
  have hm : Measurable fun x : Site d => -x := measurable_of_countable _
  unfold stepLaw
  split_ifs with h
  · rw [Measure.map_smul, Measure.map_finset_sum' hm.aemeasurable]
    congr 1
    simp only [Measure.map_dirac' hm, neg_nbr]
    exact Equiv.sum_comp ((Equiv.refl (Fin d)).prodCongr Equiv.boolNot)
      fun e => Measure.dirac (nbr (0 : Site d) e)
    exact hm.aemeasurable
  · rw [Measure.map_dirac' hm, neg_zero]

lemma ae_odd (h : 0 < d) : ∀ᵐ x ∂stepLaw d, Odd (∑ i, x i) := by
  have hbad (e : Fin d × Bool) : nbr (0 : Site d) e ∉ {x : Site d | ¬ Odd (∑ i, x i)} := by
    rw [Set.mem_ofPred_eq, not_not, nbr_zero, Fintype.sum_pi_single']
    cases e.2 <;> simp
  rw [ae_iff]
  unfold stepLaw
  rw [ite_eq_left h, Measure.smul_apply, Measure.finsetSum_apply,
    Finset.sum_eq_zero fun e _ => ?_, smul_zero]
  rw [Measure.dirac_apply, Set.indicator_of_notMem (hbad e)]

/-- A walk with an odd number of steps does not return. -/
lemma odd_return (h : 0 < d) {n : ℕ} (hn : Odd n) :
    (Measure.pi fun _ : Fin n => stepLaw d) {e | ∑ t, e t = 0} = 0 := by
  have h1 : ∀ᵐ e ∂Measure.pi fun _ : Fin n => stepLaw d, ∀ t, Odd (∑ i, e t i) :=
    ae_all_iff.2 fun t =>
      (measurePreserving_eval (fun _ : Fin n => stepLaw d) t).quasiMeasurePreserving.ae (ae_odd h)
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h1] with e he h0
  have h2 : ∑ t, ∑ i, e t i = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_apply, show ∑ t, e t = 0 from h0, Pi.zero_apply]
  have h3 := congrArg (fun a : ℤ => (a : ZMod 2)) h2
  simp only [Int.cast_sum (s := Finset.univ) fun t => ∑ i, e t i,
    fun t => ZMod.intCast_eq_one_iff_odd.2 (he t), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Int.cast_zero] at h3
  rw [ZMod.natCast_eq_zero_iff_even] at h3
  exact Nat.not_even_iff_odd.2 hn h3

/-! ## Positions -/

lemma pos_of_ne (ω : Marks d) {k : ℕ} (hk : k ≠ 0) :
    pos ω k = pos ω (parent k) + (ω k).1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [pos]

lemma pos_iterate (ω : Marks d) (k m : ℕ) (hm : m ≤ gen k) :
    pos ω k = pos ω (parent^[m] k) + ∑ t ∈ Finset.range m, (ω (parent^[t] k)).1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h0 : parent^[m] k ≠ 0 := by
      rw [Ne, ← gen_eq_zero, gen_iterate]
      omega
    rw [ih (by omega), pos_of_ne ω h0, Finset.sum_range_succ, Function.iterate_succ_apply']
    abel

lemma pos_congr {ω ω' : Marks d} (k : ℕ) (hω : ∀ j ≤ k, (ω j).1 = (ω' j).1) :
    pos ω k = pos ω' k := by
  rw [pos_iterate ω k (gen k) le_rfl, pos_iterate ω' k (gen k) le_rfl, Index.iterate_parent_gen, pos, pos]
  congr 1
  exact Finset.sum_congr rfl fun t _ => hω _ (Index.iterate_parent_le t k)

/-- Positions of a far pair agree with probability `O (d ^ (-(q+1)))`. -/
lemma far_return (point : PointBoundStmt) (q h : ℕ) (hqh : 2 * q ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (lam r p : ℝ), 0 < d → ∀ j k : ℕ,
      ¬ Below (top (h : ℕ∞) k) j →
        marksLaw d lam r p {ω | pos ω j = pos ω k}
          ≤ ENNReal.ofReal (C * tauOf d ^ (q + 1)) := by
  classical
  obtain ⟨C, hC, H⟩ := point (q + 1)
  refine ⟨C * 2 ^ (q + 1), by positivity, fun d lam r p hd j k hfar => ?_⟩
  have hex : ∃ m, Below (parent^[m] k) j := ⟨gen k, by rw [Index.iterate_parent_gen]; exact below_zero j⟩
  set m := Nat.find hex with hm
  have hB : Below (parent^[m] k) j := Nat.find_spec hex
  have hmk : m ≤ gen k := Nat.find_le (by rw [Index.iterate_parent_gen]; exact below_zero j)
  set m' := gen j - gen (parent^[m] k) with hm'
  have hm'j : m' ≤ gen j := Nat.sub_le _ _
  have hhm : h < m := by
    by_contra hle
    have ht : (min (h : ℕ∞) (gen k : ℕ∞)).toNat = min h (gen k) := by
      rw [show min (h : ℕ∞) (gen k : ℕ∞) = ((min h (gen k) : ℕ) : ℕ∞) from
        Nat.mono_cast.map_min.symm, ENat.toNat_natCast]
    have e : top (h : ℕ∞) k = parent^[min h (gen k) - m] (parent^[m] k) := by
      unfold top
      rw [ht, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_min (by omega) hmk)]
    exact hfar (e ▸ Index.below_iterate hB (by rw [gen_iterate]; omega))
  set φ : Fin m ⊕ Fin m' → ℕ :=
    Sum.elim (fun t => parent^[(t : ℕ)] k) fun t => parent^[(t : ℕ)] j with hφ
  have hcross (t : Fin m) (t' : Fin m') : parent^[(t : ℕ)] k ≠ parent^[(t' : ℕ)] j := by
    intro e
    have ht' := t'.2
    refine Nat.find_min hex t.2 ?_
    rw [e]
    refine ⟨by rw [gen_iterate]; omega, ?_⟩
    rw [gen_iterate, show gen j - (gen j - (t' : ℕ)) = (t' : ℕ) by omega]
  have hinj : Function.Injective φ := by
    rintro (t | t) (t' | t') e <;> simp only [hφ, Sum.elim_inl, Sum.elim_inr] at e
    · have := congrArg gen e
      rw [gen_iterate, gen_iterate] at this
      have := t.2
      have := t'.2
      exact congrArg _ (Fin.ext (by omega))
    · exact (hcross _ _ e).elim
    · exact (hcross _ _ e.symm).elim
    · have := congrArg gen e
      rw [gen_iterate, gen_iterate] at this
      have := t.2
      have := t'.2
      exact congrArg _ (Fin.ext (by omega))
  set g : Fin m ⊕ Fin m' → Site d → Site d :=
    Sum.elim (fun _ x => x) fun _ x => -x with hg
  have hgm (x : Fin m ⊕ Fin m') : Measurable (g x) := measurable_of_countable _
  set Y : Fin (m + m') → Marks d → Site d :=
    fun t ω => g (finSumFinEquiv.symm t) (ω (φ (finSumFinEquiv.symm t))).1 with hY
  have hYm (t : Fin (m + m')) : Measurable (Y t) :=
    (hgm _).comp (measurable_pi_apply (φ (finSumFinEquiv.symm t))).fst
  have hstep (v : ℕ) : (marksLaw d lam r p).map (fun ω => (ω v).1) = stepLaw d := by
    have h1 : MeasurePreserving (Function.eval v) (marksLaw d lam r p) (markLaw d lam r p) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => markLaw d lam r p) v
    have h2 : MeasurePreserving Prod.fst (markLaw d lam r p) (stepLaw d) := by
      unfold markLaw
      exact measurePreserving_fst
    exact (h2.comp h1).map_eq
  have hlaw (t : Fin (m + m')) : (marksLaw d lam r p).map (Y t) = stepLaw d := by
    have e : Y t = g (finSumFinEquiv.symm t) ∘ fun ω => (ω (φ (finSumFinEquiv.symm t))).1 := rfl
    rw [e, ← Measure.map_map (hgm _)
      (measurable_pi_apply (φ (finSumFinEquiv.symm t))).fst, hstep]
    rcases finSumFinEquiv.symm t with x | x
    · exact Measure.map_id
    · exact step_neg d
  have hind : iIndepFun Y (marksLaw d lam r p) := by
    have h0 : iIndepFun (fun (v : ℕ) (ω : Marks d) => (ω v).1) (marksLaw d lam r p) :=
      iIndepFun_infinitePi (P := fun _ : ℕ => markLaw d lam r p)
        (X := fun _ m => m.1) fun _ => measurable_fst
    exact (h0.precomp (hinj.comp finSumFinEquiv.symm.injective)).comp
      (fun t => g (finSumFinEquiv.symm t)) fun t => hgm _
  have : IsProbabilityMeasure (marksLaw d lam r p) := by unfold marksLaw; infer_instance
  have hmap : (marksLaw d lam r p).map (fun ω t => Y t ω)
      = Measure.pi fun _ : Fin (m + m') => stepLaw d := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun t => (hYm t).aemeasurable).1 hind]
    exact congrArg _ (funext hlaw)
  have hset : {ω : Marks d | pos ω j = pos ω k}
      = (fun ω t => Y t ω) ⁻¹' {e | ∑ t, e t = 0} := by
    ext ω
    have hk' := pos_iterate ω k m hmk
    have hj' := pos_iterate ω j m' hm'j
    rw [show parent^[m'] j = parent^[m] k from hB.2] at hj'
    have hsum : ∑ t, Y t ω = ∑ t ∈ Finset.range m, (ω (parent^[t] k)).1
        - ∑ t ∈ Finset.range m', (ω (parent^[t] j)).1 := by
      rw [hY, Equiv.sum_comp finSumFinEquiv.symm fun x => g x (ω (φ x)).1,
        Fintype.sum_sum_type]
      simp only [hg, hφ, Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib, ← sub_eq_add_neg]
      rw [Fin.sum_univ_eq_sum_range fun t => (ω (parent^[t] k)).1,
        Fin.sum_univ_eq_sum_range fun t => (ω (parent^[t] j)).1]
    change pos ω j = pos ω k ↔ ∑ t, Y t ω = 0
    rw [hsum, hj', hk', sub_eq_zero, add_right_inj]
    exact eq_comm
  rw [hset, ← Measure.map_apply (Measurable.of_eval hYm) (MeasurableSet.of_discrete), hmap]
  by_cases hn : 2 * (q + 1) ≤ m + m'
  · rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ((H d hd _ hn 0).trans_eq ?_)
    have : (d : ℝ) ≠ 0 := by positivity
    unfold tauOf
    rw [div_pow, one_pow, mul_pow]
    field_simp
  · rw [odd_return hd ⟨q, by omega⟩]
    exact zero_le

/-! ## Steps and retention bits are independent -/

lemma split (lam r p : ℝ) (s : Finset ℕ) (A : Set (s → Site d))
    (B : Set (s → Bool × Bool × Bool)) :
    marksLaw d lam r p {ω | (fun v : s => (ω v).1) ∈ A ∧ (fun v : s => (ω v).2) ∈ B}
      = marksLaw d lam r p {ω | (fun v : s => (ω v).1) ∈ A}
        * marksLaw d lam r p {ω | (fun v : s => (ω v).2) ∈ B} := by
  set ρ : Measure (Bool × Bool × Bool) :=
    (coin01 (sOf lam)).prod ((coin01 r).prod (coin01 p)) with hρ
  set F : Marks d → (s → Site d) × (s → Bool × Bool × Bool) :=
    fun ω => (fun v => (ω v).1, fun v => (ω v).2) with hF
  have hmap : MeasurePreserving F (marksLaw d lam r p)
      ((Measure.pi fun _ : s => stepLaw d).prod (Measure.pi fun _ : s => ρ)) := by
    have h1 : MeasurePreserving (s.restrict) (marksLaw d lam r p)
        (Measure.pi fun _ : s => markLaw d lam r p) :=
      ⟨Finset.measurable_restrict s,
        Measure.infinitePi_map_restrict (μ := fun _ : ℕ => markLaw d lam r p)⟩
    have h2 := measurePreserving_arrowProdEquivProdArrow (Site d) (Bool × Bool × Bool) s
      (fun _ => stepLaw d) fun _ => ρ
    exact h2.comp h1
  have key (A : Set (s → Site d)) (B : Set (s → Bool × Bool × Bool)) :
      marksLaw d lam r p (F ⁻¹' (A ×ˢ B))
        = (Measure.pi fun _ : s => stepLaw d) A * (Measure.pi fun _ : s => ρ) B := by
    rw [hmap.measure_preimage (MeasurableSet.of_discrete).nullMeasurableSet, Measure.prod_prod]
  have h1 : {ω : Marks d | (fun v : s => (ω v).1) ∈ A} = F ⁻¹' (A ×ˢ Set.univ) := by
    ext ω; simp [hF]
  have h2 : {ω : Marks d | (fun v : s => (ω v).2) ∈ B} = F ⁻¹' (Set.univ ×ˢ B) := by
    ext ω; simp [hF]
  have : IsProbabilityMeasure ρ := by rw [hρ]; infer_instance
  rw [h1, h2, key, key, measure_univ, measure_univ, mul_one, one_mul]
  exact key A B

lemma retained_pos (lam r p : ℝ) (i j k : ℕ) :
    marksLaw d lam r p
        {ω | (Retained ω i ∧ Retained ω j ∧ Retained ω k) ∧ pos ω j = pos ω k}
      = marksLaw d lam r p {ω | Retained ω i ∧ Retained ω j ∧ Retained ω k}
        * marksLaw d lam r p {ω | pos ω j = pos ω k} := by
  set s := Finset.range (i + j + k + 1) with hs
  have mem {v : ℕ} (hv : v ≤ i + j + k) : v ∈ s := Finset.mem_range.2 (by omega)
  set eS : (s → Site d) → Marks d :=
    fun a v => (if h : v ∈ s then a ⟨v, h⟩ else 0, false, false, false) with heS
  set eR : (s → Bool × Bool × Bool) → Marks d :=
    fun b v => (0, if h : v ∈ s then b ⟨v, h⟩ else (false, false, false)) with heR
  have hS (ω : Marks d) (x : ℕ) (hx : x ≤ i + j + k) :
      pos (eS fun v => (ω v).1) x = pos ω x := by
    refine pos_congr x fun v hv => ?_
    simp only [heS, dite_eq_left (mem (hv.trans hx))]
  have hR (ω : Marks d) (x : ℕ) (hx : x ≤ i + j + k) :
      Retained (eR fun v => (ω v).2) x ↔ Retained ω x := by
    refine retained_congr x fun v hv => ?_
    simp only [heR, dite_eq_left (mem (hv.trans hx))]
  have h1 : {ω : Marks d | pos ω j = pos ω k}
      = {ω | (fun v : s => (ω v).1) ∈ {a | pos (eS a) j = pos (eS a) k}} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hS ω j (by omega), hS ω k (by omega)]
  have h2 : {ω : Marks d | Retained ω i ∧ Retained ω j ∧ Retained ω k}
      = {ω | (fun v : s => (ω v).2) ∈
          {b | Retained (eR b) i ∧ Retained (eR b) j ∧ Retained (eR b) k}} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hR ω i (by omega), hR ω j (by omega), hR ω k (by omega)]
  have h3 : {ω : Marks d | (Retained ω i ∧ Retained ω j ∧ Retained ω k) ∧ pos ω j = pos ω k}
      = {ω | (fun v : s => (ω v).1) ∈ {a | pos (eS a) j = pos (eS a) k} ∧
          (fun v : s => (ω v).2) ∈
            {b | Retained (eR b) i ∧ Retained (eR b) j ∧ Retained (eR b) k}} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hS ω j (by omega), hS ω k (by omega), hR ω i (by omega), hR ω j (by omega),
      hR ω k (by omega), and_comm]
  rw [h3, split, ← h1, ← h2, mul_comm]

/-! ## Names that other files use -/

lemma below_iterate {a j s : ℕ} (hB : Below a j) (hs : s ≤ gen a) : Below (parent^[s] a) j :=
  Index.below_iterate hB hs

end FullHistoryPair

open FullHistory FullHistoryPair in
theorem FullHistoryPairStmt_holds : FullHistoryPairStmt := by
  classical
  intro point q h hqh
  obtain ⟨C, hC, H⟩ := far_return point q h hqh
  refine ⟨C, hC, fun d lam r p hd => ?_⟩
  set μ := marksLaw d lam r p with hμ
  set K := ENNReal.ofReal (C * tauOf d ^ (q + 1)) with hK
  set R : ℕ → Marks d → ℝ≥0∞ := fun i ω => if Retained ω i then 1 else 0 with hR
  set F : ℕ × ℕ → Marks d → ℝ≥0∞ :=
    fun z ω => if FarHit h ω z.1 z.2 then 1 else 0 with hF
  have hRm (i : ℕ) : Measurable (R i) := measurable_retained i
  have hFm (z : ℕ × ℕ) : Measurable (F z) := measurable_farHit h z.1 z.2
  have hposm (x : ℕ) : Measurable fun ω : Marks d => pos ω x :=
    BranchLaplace.measurable_of_agree _ x fun ω ω' hω =>
      FullHistoryPair.pos_congr x fun j hj => by rw [hω j hj]
  have hterm (i : ℕ) (z : ℕ × ℕ) :
      ∫⁻ ω, R i ω * F z ω ∂μ ≤ K * ∫⁻ ω, R i ω * (R z.1 ω * R z.2 ω) ∂μ := by
    obtain ⟨j, k⟩ := z
    by_cases hfar : j < k ∧ ¬ Below (top (h : ℕ∞) k) j
    swap
    · have e : (fun ω => R i ω * F (j, k) ω) = fun _ => 0 := by
        funext ω
        simp only [hF]
        rw [ite_eq_right fun hh : FarHit h ω j k => hfar ⟨hh.1, hh.2.2.2.1⟩, mul_zero]
      rw [e, lintegral_zero]
      exact zero_le
    set T : Set (Marks d) := {ω | Retained ω i ∧ Retained ω j ∧ Retained ω k} with hT
    set P : Set (Marks d) := {ω | pos ω j = pos ω k} with hP
    have hTm : MeasurableSet T :=
      (measurableSet_retained i).inter
        ((measurableSet_retained j).inter (measurableSet_retained k))
    have hPm : MeasurableSet P := measurableSet_eq_fun (hposm j) (hposm k)
    have h1 : ∀ ω, R i ω * F (j, k) ω ≤ (T ∩ P).indicator 1 ω := by
      intro ω
      by_cases hi : Retained ω i
      swap
      · simp [hR, hi]
      by_cases hf : FarHit h ω j k
      swap
      · simp [hF, hf]
      have : ω ∈ T ∩ P := ⟨⟨hi, hf.2.1, hf.2.2.1⟩, hf.2.2.2.2⟩
      simp [hR, hF, hi, hf, this]
    have h2 : (fun ω => R i ω * (R j ω * R k ω)) = T.indicator 1 := by
      funext ω
      by_cases h1 : Retained ω i <;> by_cases h2 : Retained ω j <;>
        by_cases h3 : Retained ω k <;> simp [hR, hT, h1, h2, h3]
    calc ∫⁻ ω, R i ω * F (j, k) ω ∂μ ≤ ∫⁻ ω, (T ∩ P).indicator 1 ω ∂μ := lintegral_mono h1
      _ = μ (T ∩ P) := lintegral_indicator_one (hTm.inter hPm)
      _ = μ T * μ P := retained_pos lam r p i j k
      _ ≤ μ T * K := mul_le_mul_right (H d lam r p hd j k hfar.2) _
      _ = K * ∫⁻ ω, R i ω * (R j ω * R k ω) ∂μ := by
        rw [h2, lintegral_indicator_one hTm, mul_comm]
  have hL (ω : Marks d) : retN ω * farN h ω = ∑' i, ∑' z, R i ω * F z ω := by
    change (∑' i, R i ω) * (∑' z, F z ω) = _
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun i => ENNReal.tsum_mul_left.symm
  have hC3 (ω : Marks d) : retN ω ^ 3 = ∑' i, ∑' z : ℕ × ℕ, R i ω * (R z.1 ω * R z.2 ω) := by
    have h2 : ∑' z : ℕ × ℕ, R z.1 ω * R z.2 ω = retN ω * retN ω := by
      change _ = (∑' i, R i ω) * (∑' i, R i ω)
      rw [ENNReal.tsum_prod (f := fun a b => R a ω * R b ω), ← ENNReal.tsum_mul_right]
      exact tsum_congr fun a => ENNReal.tsum_mul_left
    simp only [ENNReal.tsum_mul_left, h2]
    rw [ENNReal.tsum_mul_right, show ∑' i, R i ω = retN ω from rfl]
    ring
  have hsum (G : ℕ → ℕ × ℕ → Marks d → ℝ≥0∞) (hG : ∀ i z, Measurable (G i z)) :
      ∫⁻ ω, ∑' i, ∑' z, G i z ω ∂μ = ∑' i, ∑' z, ∫⁻ ω, G i z ω ∂μ := by
    rw [lintegral_tsum fun i => (Measurable.tsum (hG i)).aemeasurable]
    exact tsum_congr fun i => lintegral_tsum fun z => (hG i z).aemeasurable
  simp only [hL, hC3]
  rw [hsum (fun i z ω => R i ω * F z ω) fun i z => (hRm i).mul (hFm z),
    hsum (fun i z ω => R i ω * (R z.1 ω * R z.2 ω)) fun i z =>
      (hRm i).mul ((hRm z.1).mul (hRm z.2)), ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun z => hterm i z

end ArwHighDim.Seeded
