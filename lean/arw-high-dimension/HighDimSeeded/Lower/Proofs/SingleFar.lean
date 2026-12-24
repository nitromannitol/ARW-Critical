/-
One particle: two adjacent sites whose first vertices are further apart than `L` (o.422-460).
As long as no arrival is deferred, all accepted vertices lie in one tree, and such a pair of sites
is found at the last common ancestor of its first vertices: two walks of total length above `L`
end at adjacent sites. A first deferral gives two such walks of total length at least `2L+3`, and
it is rare enough to pay for the square of the number of topplings.
-/
import HighDimSeeded.Lower.Proofs.Shared.AccLaw
import HighDimSeeded.Lower.Proofs.LazyStmt
import HighDimSeeded.Lower.Proofs.Record
import HighDimSeeded.Lower.Proofs.Rows

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

open LowerCut

variable {d n : ℕ}

/-! ## One draw -/

/-- The retentions of the jumps in `s` of one draw are independent. -/
private lemma draw_kept {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : Finset (Fin 2)) :
    drwOne d lam r p {D | ∀ i ∈ s, (D.2.2 i).2 = true} = ENNReal.ofReal p ^ s.card := by
  classical
  have hc : ∀ q : ℝ, q ∈ Set.Icc (0 : ℝ) 1 → IsProbabilityMeasure (coin q) := by
    intro q hq
    have : coin01 q = coin q := by rw [coin01, min_eq_left hq.2, max_eq_right hq.1]
    rw [← this]
    infer_instance
  have h1 := hc r hr
  have h2 := hc (sOf lam) ⟨div_nonneg hlam.le (by linarith),
    (div_le_one (by linarith)).2 (by linarith)⟩
  have h3 : IsProbabilityMeasure
      (((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e) :=
    ArwHighDim.Seeded.PointBound.unif_prob hd
  have hone : coin01 p {true} = ENNReal.ofReal p := by
    rw [coin01, min_eq_left hp.2, max_eq_right hp.1]
    simp [coin]
  have e : {D : Drw d | ∀ i ∈ s, (D.2.2 i).2 = true}
      = Set.univ ×ˢ (Set.univ ×ˢ Set.pi Set.univ fun i : Fin 2 =>
          if i ∈ s then Set.univ ×ˢ {true} else Set.univ) := by
    ext D
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, Set.mem_pi,
      forall_const]
    refine forall_congr' fun i => ?_
    split_ifs with h <;> simp [h]
  rw [e, drwOne, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, measure_univ,
    measure_univ, one_mul, one_mul]
  have : ∀ i : Fin 2, ((((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e).prod
      (coin01 p)) (if i ∈ s then Set.univ ×ˢ {true} else Set.univ)
        = if i ∈ s then ENNReal.ofReal p else 1 := by
    intro i
    split_ifs
    · rw [Measure.prod_prod, measure_univ, one_mul, hone]
    · exact measure_univ
  rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

/-- The retained jumps of a toppling are among the retained ones of the two drawn jumps. -/
private lemma targets_le (D : Drw d) (E : Exp d n) (y z : Torus d n) :
    (LowerCut.targets z (dout (fun _ => D) E y)).length
      ≤ ([D.2.2 0, D.2.2 1].filter fun j => j.2).length := by
  unfold LowerCut.targets dout
  simp only [List.length_map]
  refine (List.Sublist.filter _ ?_).length_le
  exact (List.take_sublist _ (List.finRange 2)).map D.2.2

/-! ## The retention bound for a record -/

private noncomputable def Bw (j : ℕ) : ℝ≥0∞ := if j = 0 then 4⁻¹ else if j = 1 then 64⁻¹ else 0

private noncomputable def Fw (j : ℕ) : ℝ≥0∞ := if j = 0 then 5 / 8 else if j = 1 then 4⁻¹ else 0

private lemma slot_bound {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) (1 / 8)) (E : Exp d n) (y z : Torus d n) (j : ℕ) :
    drwOne d lam r p {D | j < (LowerCut.targets z (dout (fun _ => D) E y)).length} ≤ Bw j := by
  have hp1 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.trans (by norm_num)⟩
  have h8 : ENNReal.ofReal p ≤ 8⁻¹ := by
    refine (ENNReal.ofReal_le_ofReal hp.2).trans_eq ?_
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rcases j with _ | _ | j
  · have hsub : {D : Drw d | 0 < (LowerCut.targets z (dout (fun _ => D) E y)).length}
        ⊆ {D | ∀ i ∈ ({0} : Finset (Fin 2)), (D.2.2 i).2 = true}
          ∪ {D | ∀ i ∈ ({1} : Finset (Fin 2)), (D.2.2 i).2 = true} := by
      intro D hD
      have h := lt_of_lt_of_le hD (targets_le D E y z)
      simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq]
      cases h0 : (D.2.2 0).2 <;> cases h1 : (D.2.2 1).2 <;> simp [h0, h1] at h ⊢
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [draw_kept hd hlam hr hp1, draw_kept hd hlam hr hp1, Finset.card_singleton,
      Finset.card_singleton, pow_one]
    refine (add_le_add h8 h8).trans_eq ?_
    rw [Bw, ite_eq_left rfl, ← two_mul, show (8 : ℝ≥0∞) = 2 * 4 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  · have hsub : {D : Drw d | 0 + 1 < (LowerCut.targets z (dout (fun _ => D) E y)).length}
        ⊆ {D | ∀ i ∈ (Finset.univ : Finset (Fin 2)), (D.2.2 i).2 = true} := by
      intro D hD
      have h := lt_of_lt_of_le hD (targets_le D E y z)
      simp only [Set.mem_ofPred_eq, Finset.mem_univ, forall_const, Fin.forall_fin_two]
      cases h0 : (D.2.2 0).2 <;> cases h1 : (D.2.2 1).2 <;> simp [h0, h1] at h ⊢
    refine (measure_mono hsub).trans ?_
    rw [draw_kept hd hlam hr hp1, Finset.card_univ, Fintype.card_fin, sq]
    refine (mul_le_mul' h8 h8).trans_eq ?_
    rw [Bw, ite_eq_right (by omega), ite_eq_left rfl,
      ← ENNReal.mul_inv (Or.inr ENNReal.ofNat_ne_top) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  · have : {D : Drw d | j + 1 + 1 < (LowerCut.targets z (dout (fun _ => D) E y)).length} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun D hD => ?_
      have h := lt_of_lt_of_le hD ((targets_le D E y z).trans (List.length_filter_le _ _))
      simp at h
    rw [this, measure_empty]
    exact zero_le

private noncomputable def fac (l : List (Rec d n)) (b : List ℕ) (k : ℕ) : ℝ≥0∞ :=
  match rec? l (0, b.take k) with
  | none => Bw (b.getD k 0)
  | some c => if b.getD k 0 < (LowerCut.targets c.1 c.2.2).length then 1 else 0

private noncomputable def pot (l : List (Rec d n)) (b : List ℕ) : ℝ≥0∞ :=
  ∏ k ∈ Finset.range b.length, fac l b k

private lemma pot_nil (b : List ℕ) : pot ([] : List (Rec d n)) b = (b.map Bw).prod := by
  have e : pot ([] : List (Rec d n)) b = ∏ k ∈ Finset.range b.length, Bw (b.getD k 0) :=
    Finset.prod_congr rfl fun k _ => by simp [fac, rec?]
  rw [e]
  clear e
  induction b with
  | nil => simp
  | cons j b ih =>
    rw [List.length_cons, Finset.prod_range_succ', List.map_cons, List.prod_cons, mul_comm]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ih]

/-- A recorded address has potential one. -/
private lemma pot_rec {P : Exp d n × List (Rec d n)} (hL : Linked P)
    (hn : (P.2.map fun q => q.2.1).Nodup) (b : List ℕ) :
    ∀ c ∈ P.2, c.2.1 = (0, b) → pot P.2 b = 1 := by
  induction b using List.reverseRecOn with
  | nil => simp [pot]
  | append_singleton b j ih =>
    intro c hc e
    obtain ⟨q, hq, e1, e2⟩ := hL.recs c hc b j (by rw [e])
    have e0 : q.2.1 = (0, b) := by rw [e1, e]
    have hrq : rec? P.2 (0, b) = some q := e0 ▸ rec?_of_mem hn hq
    unfold pot
    rw [List.length_append, List.length_singleton, Finset.prod_range_succ]
    have hlast : fac P.2 (b ++ [j]) b.length = 1 := by
      have h1 : (b ++ [j]).take b.length = b := by simp
      have h2 : (b ++ [j]).getD b.length 0 = j := by simp [List.getD_eq_getElem?_getD]
      obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.1 e2
      simp only [fac, h1, h2, hrq, ite_eq_left hlt]
    have hrest : ∀ k ∈ Finset.range b.length, fac P.2 (b ++ [j]) k = fac P.2 b k := by
      intro k hk
      rw [Finset.mem_range] at hk
      have h1 : (b ++ [j]).take k = b.take k := List.take_append_of_le_length hk.le
      have h2 : (b ++ [j]).getD k 0 = b.getD k 0 := List.getD_append _ _ _ _ hk
      simp only [fac, h1, h2]
    rw [Finset.prod_congr rfl hrest, hlast, mul_one]
    exact ih q hq e0

/-- A move records nothing, or the head of the queue with its toppling. -/
private lemma rec_step (H : ℕ) (P : Exp d n × List (Rec d n)) :
    (∀ D : Drw d, (dstep (fun _ => D) H P).2 = P.2) ∨
      ∃ y w, ∀ D : Drw d,
        (dstep (fun _ => D) H P).2 = P.2 ++ [(y, w, dout (fun _ => D) P.1 y)] := by
  classical
  rcases hq : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
  · refine Or.inl fun D => ?_
    simp only [dstep, hq]
    split_ifs <;> rfl
  · by_cases hf : P.1.forest = true
    swap
    · refine Or.inl fun D => ?_
      simp only [dstep, hq, ite_eq_right hf]
    by_cases ha : P.1.accepts H y w
    · refine Or.inr ⟨y, w, fun D => ?_⟩
      simp only [dstep, hq, ite_eq_left hf, ite_eq_left ha]
    · refine Or.inl fun D => ?_
      simp only [dstep, hq, ite_eq_left hf, ite_eq_right ha]

private lemma pot_step {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) (1 / 8)) (H : ℕ) (P : Exp d n × List (Rec d n)) (b : List ℕ) :
    ∫⁻ D, pot (dstep (fun _ => D) H P).2 b ∂drwOne d lam r p ≤ pot P.2 b := by
  classical
  have := isProb_drwOne p hd hlam hr
  have hconst : (∀ D : Drw d, pot (dstep (fun _ => D) H P).2 b = pot P.2 b) →
      ∫⁻ D, pot (dstep (fun _ => D) H P).2 b ∂drwOne d lam r p ≤ pot P.2 b := by
    intro h
    rw [lintegral_congr h, lintegral_const, measure_univ, mul_one]
  rcases rec_step H P with h | ⟨y, w, h⟩
  · exact hconst fun D => by rw [h D]
  have hfac : ∀ (D : Drw d) (k : ℕ), (w = (0, b.take k) → rec? P.2 (0, b.take k) ≠ none → False)
      ∨ rec? P.2 (0, b.take k) ≠ none ∨ w ≠ (0, b.take k) →
      (w ≠ (0, b.take k) ∨ rec? P.2 (0, b.take k) ≠ none) →
      fac (dstep (fun _ => D) H P).2 b k = fac P.2 b k := by
    intro D k _ hk
    have : rec? (dstep (fun _ => D) H P).2 (0, b.take k) = rec? P.2 (0, b.take k) := by
      rw [h D, rec?_snoc]
      rcases hk with hk | hk
      · rw [ite_eq_right hk, Option.or_none]
      · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hk
        rw [hc, Option.some_or]
    unfold fac
    rw [this]
  by_cases hk : ∃ k ∈ Finset.range b.length, w = (0, b.take k) ∧ rec? P.2 (0, b.take k) = none
  swap
  · refine hconst fun D => Finset.prod_congr rfl fun k hk' => ?_
    have hc : w ≠ (0, b.take k) ∨ rec? P.2 (0, b.take k) ≠ none :=
      not_and_or.1 fun h => hk ⟨k, hk', h⟩
    exact hfac D k (Or.inr hc.symm) hc
  obtain ⟨k₀, hk₀, hw, hnone⟩ := hk
  set R := ∏ k ∈ (Finset.range b.length).erase k₀, fac P.2 b k with hR
  have hP : pot P.2 b = Bw (b.getD k₀ 0) * R := by
    unfold pot
    rw [← Finset.mul_prod_erase _ _ hk₀]
    congr 1
    simp only [fac, hnone]
  have hD : ∀ D : Drw d, pot (dstep (fun _ => D) H P).2 b
      = Set.indicator {D : Drw d | b.getD k₀ 0
          < (LowerCut.targets y (dout (fun _ => D) P.1 y)).length} 1 D * R := by
    intro D
    unfold pot
    rw [← Finset.mul_prod_erase _ _ hk₀]
    congr 1
    · have : rec? (dstep (fun _ => D) H P).2 (0, b.take k₀)
          = some (y, w, dout (fun _ => D) P.1 y) := by
        rw [h D, rec?_snoc, hnone, Option.none_or, ite_eq_left (show _ = _ from hw)]
      simp only [fac, this, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    · refine Finset.prod_congr rfl fun k hk => ?_
      obtain ⟨hne, hk⟩ := Finset.mem_erase.1 hk
      have hc : w ≠ (0, b.take k) := by
        intro e
        have h1 := congrArg List.length (Prod.mk.inj (hw.symm.trans e)).2
        rw [List.length_take, List.length_take] at h1
        rw [Finset.mem_range] at hk hk₀
        omega
      exact hfac D k (Or.inr (Or.inr hc)) (Or.inl hc)
  rw [lintegral_congr hD, hP, lintegral_mul_const'' _ (by
    exact (Measurable.of_discrete).aemeasurable),
    lintegral_indicator_one (Set.to_countable _).measurableSet]
  exact mul_le_mul_left (slot_bound hd hlam hr hp _ _ _ _) _

private lemma rec_le {lam r p : ℝ} (hR : RecordStmt) (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) (1 / 8)) (α : Torus d n →₀ ℕ) (H : ℕ)
    (hH : 1 ≤ H) (b : List ℕ) (N : ℕ) :
    drwLaw d lam r p {g | ∃ c ∈ (stateN α H N g).2, c.2.1 = (0, b)} ≤ (b.map Bw).prod := by
  classical
  have hν : IsProbabilityMeasure (drwLaw d lam r p) := by
    have := isProb_drwOne p hd hlam hr
    rw [drwLaw_eq]
    infer_instance
  have hpot : ∀ N, ∫⁻ g, pot (stateN α H N g).2 b ∂drwLaw d lam r p ≤ (b.map Bw).prod := by
    intro N
    induction N with
    | zero =>
      have : ∀ g : ℕ → Drw d, pot (stateN α H 0 g).2 b = (b.map Bw).prod := fun g => pot_nil b
      rw [lintegral_congr this, lintegral_const, measure_univ, mul_one]
    | succ N ih =>
      rw [lintegral_dstep lam r p hd hlam hr α H N fun P => pot P.2 b]
      exact (lintegral_mono fun g => pot_step hd hlam hr hp H _ b).trans ih
  refine le_trans ?_ (hpot N)
  rw [← lintegral_indicator_one (measurableSet_setOfPred.2
    (measurable_stateN α H N fun P => ∃ c ∈ P.2, c.2.1 = (0, b)))]
  refine lintegral_mono (Set.indicator_le fun g hg => ?_)
  obtain ⟨c, hc, e⟩ := hg
  rw [Pi.one_apply, pot_rec (linked_stateN α H N g) (closed_of_record hR α H hH g N).2.1 b c hc e]

/-! ## Sums over words -/

private lemma tsum_words (f : ℕ → ℝ≥0∞) (hf : ∀ j, 2 ≤ j → f j = 0) (q : ℝ≥0∞)
    (hq : f 0 + f 1 ≤ q) : ∑' a : List ℕ, (a.map f).prod ≤ (1 - q)⁻¹ := by
  classical
  refine ENNReal.summable.tsum_le_of_sum_le fun s => ?_
  set K := s.sup List.length
  have h1 : ∑ a ∈ s, (a.map f).prod ≤ ∑ a ∈ words K, (a.map f).prod := by
    refine Finset.sum_le_sum_of_ne_zero fun a ha h0 => ?_
    refine mem_words (Finset.le_sup (f := List.length) ha) fun i hi => ?_
    by_contra hc
    exact h0 (List.prod_eq_zero (List.mem_map.2 ⟨i, hi, hf i (by omega)⟩))
  have h2 : ∑ a ∈ words K, (a.map f).prod = ∑ k ∈ Finset.range (K + 1), (f 0 + f 1) ^ k := by
    have hinj : ∀ k : ℕ,
        Function.Injective fun w : Fin k → Fin 2 => List.ofFn fun i => (w i : ℕ) := by
      intro k u v h
      funext i
      exact Fin.ext (congrFun (List.ofFn_injective h) i)
    unfold words
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_image fun u _ v _ h => hinj k h]
      have : (f 0 + f 1) ^ k = (∑ j : Fin 2, f j) ^ k := by simp [Fin.sum_univ_two]
      rw [this, Fintype.sum_pow]
      exact Finset.sum_congr rfl fun w _ => by rw [List.map_ofFn, List.prod_ofFn]; rfl
    · intro k _ m _ hkm
      refine Finset.disjoint_left.2 fun a ha hb => hkm ?_
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨v, _, e⟩ := Finset.mem_image.1 hb
      simpa using (congrArg List.length e).symm
  rw [← ENNReal.tsum_geometric]
  refine h1.trans (h2.le.trans ((Finset.sum_le_sum fun k _ => ?_).trans (ENNReal.sum_le_tsum _)))
  exact pow_le_pow_left' hq k

private lemma Bw_sum : ∑' a : List ℕ, (a.map Bw).prod ≤ 2 := by
  refine (tsum_words Bw (fun j hj => ?_) 2⁻¹ ?_).trans_eq ?_
  · rw [Bw, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [Bw, Bw, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
    refine (ENNReal.toReal_le_toReal (by simp) (by simp)).1 ?_
    rw [ENNReal.toReal_add (by simp) (by simp)]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  · rw [ENNReal.one_sub_inv_two, inv_inv]

private lemma Fw_sum : ∑' a : List ℕ, (a.map Fw).prod ≤ 8 := by
  refine (tsum_words Fw (fun j hj => ?_) (ENNReal.ofReal (7 / 8)) ?_).trans_eq ?_
  · rw [Fw, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [Fw, Fw, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
    have h5 : (5 / 8 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by simp) (by simp)
    refine (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨h5, by simp⟩)
      ENNReal.ofReal_ne_top).1 ?_
    rw [ENNReal.toReal_add h5 (by simp), ENNReal.toReal_ofReal (by norm_num)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_ofNat 8]
    congr 1
    norm_num

private lemma Bw_Fw (b : List ℕ) : (b.map Bw).prod ^ 3 ≤ (b.map Fw).prod ^ 8 := by
  have h : ∀ j, Bw j ^ 3 ≤ Fw j ^ 8 := by
    intro j
    unfold Bw Fw
    split_ifs
    · have h5 : (5 / 8 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by simp) (by simp)
      refine (ENNReal.toReal_le_toReal (by simp) (ENNReal.pow_ne_top h5)).1 ?_
      simp only [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat]
      norm_num
    · refine (ENNReal.toReal_le_toReal (by simp) (by simp)).1 ?_
      simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    · simp
  induction b with
  | nil => simp
  | cons j b ih =>
    simp only [List.map_cons, List.prod_cons, mul_pow]
    exact mul_le_mul' (h j) ih

/-- The geometric mean of the three bounds. -/
private lemma mean3 {x A B₁ B₂ F₁ F₂ g : ℝ≥0∞} (h1 : x ≤ A * B₁) (h2 : x ≤ A * B₂)
    (h3 : x ≤ A * g ^ 4) (hF₁ : B₁ ^ 3 ≤ F₁ ^ 8) (hF₂ : B₂ ^ 3 ≤ F₂ ^ 8) :
    x ≤ A * (F₁ * F₂) * g := by
  refine (ENNReal.pow_le_pow_left_iff (n := 8) (by norm_num)).1 ?_
  calc x ^ 8 = x ^ 3 * x ^ 3 * x ^ 2 := by ring
    _ ≤ (A * B₁) ^ 3 * (A * B₂) ^ 3 * (A * g ^ 4) ^ 2 := by gcongr
    _ = A ^ 8 * (B₁ ^ 3 * B₂ ^ 3) * g ^ 8 := by ring
    _ ≤ A ^ 8 * (F₁ ^ 8 * F₂ ^ 8) * g ^ 8 := by gcongr
    _ = (A * (F₁ * F₂) * g) ^ 8 := by ring

/-! ## Two walks below a common ancestor -/

private noncomputable def ev (α : Torus d n →₀ ℕ) (H N m : ℕ) (a : List ℕ)
    (s : List ℕ × List ℕ) : Set (ℕ → Drw d) :=
  {g | Fork s.1 s.2 ∧ m ≤ s.1.length + s.2.length
    ∧ Pair (Finset.univ.image tvec) (stateN α H N g).1.acc (0, a) s}

private lemma ev_sum {lam r p : ℝ} (hR : RecordStmt) (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) (1 / 8)) (α : Torus d n →₀ ℕ) (H : ℕ)
    (hH : 1 ≤ H) (N m : ℕ) (g : ℝ≥0∞)
    (hwalk : ∀ k, m ≤ k → ENNReal.ofReal (hT (Finset.univ.image tvec) k (0 : Torus d n)) ≤ g ^ 4) :
    ∑' a : List ℕ, ∑' s : List ℕ × List ℕ, drwLaw d lam r p (ev α H N m a s) ≤ 128 * g := by
  have h1 : ∀ (a : List ℕ) (s : List ℕ × List ℕ), drwLaw d lam r p (ev α H N m a s)
      ≤ (a.map Bw).prod * ((s.1.map Fw).prod * (s.2.map Fw).prod) * g := by
    intro a s
    by_cases h : Fork s.1 s.2 ∧ m ≤ s.1.length + s.2.length
    swap
    · have : ev α H N m a s = ∅ :=
        Set.eq_empty_of_forall_notMem fun g' hg => h ⟨hg.1, hg.2.1⟩
      rw [this, measure_empty]
      exact zero_le
    have hsub : ev α H N m a s ⊆ {g' | ∃ c₁ ∈ (stateN α H N g').2, ∃ c₂ ∈ (stateN α H N g').2,
        c₁.2.1 = (0, a ++ s.1) ∧ c₂.2.1 = (0, a ++ s.2)
          ∧ c₂.1 - c₁.1 ∈ Finset.univ.image tvec} := by
      rintro g' ⟨_, _, y₁, y₂, m1, m2, hu⟩
      have hmem := (good_stateN hR α H hH g' N).2
      obtain ⟨c₁, hc1, e1⟩ := (hmem _).1 m1
      obtain ⟨c₂, hc2, e2⟩ := (hmem _).1 m2
      obtain ⟨a1, a2⟩ := Prod.mk.inj e1
      obtain ⟨b1, b2⟩ := Prod.mk.inj e2
      exact ⟨c₁, hc1, c₂, hc2, a2, b2, by rw [a1, b1]; exact hu⟩
    have hA : ∀ w : List ℕ, {g' : ℕ → Drw d | ∃ c ∈ (stateN α H N g').2, c.2.1 = (0, a ++ w)}
          ⊆ {g' | ∃ c ∈ (stateN α H N g').2, c.2.1 = (0, a ++ w)} →
        drwLaw d lam r p {g' | ∃ c ∈ (stateN α H N g').2, c.2.1 = (0, a ++ w)}
          ≤ (a.map Bw).prod * (w.map Bw).prod := by
      intro w _
      refine (rec_le hR hd hlam hr hp α H hH _ N).trans_eq ?_
      rw [List.map_append, List.prod_append]
    refine mean3 ?_ ?_ ?_ (Bw_Fw s.1) (Bw_Fw s.2)
    · refine (measure_mono (hsub.trans ?_)).trans (hA s.1 subset_rfl)
      rintro g' ⟨c₁, h₁, _, _, e₁, _⟩
      exact ⟨c₁, h₁, e₁⟩
    · refine (measure_mono (hsub.trans ?_)).trans (hA s.2 subset_rfl)
      rintro g' ⟨_, _, c₂, h₂, _, e₂, _⟩
      exact ⟨c₂, h₂, e₂⟩
    · refine (measure_mono hsub).trans ((path_bound hR (p := p) hd hlam hr α H hH
        (Finset.univ.image tvec) 0 a s.1 s.2 h.1 N).trans ?_)
      rw [mul_comm ((a.map Bw).prod)]
      exact mul_le_mul' (hwalk _ h.2) (rec_le hR hd hlam hr hp α H hH a N)
  refine (ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun s => h1 a s).trans ?_
  have h2 : ∑' s : List ℕ × List ℕ, (s.1.map Fw).prod * (s.2.map Fw).prod
      = (∑' w : List ℕ, (w.map Fw).prod) * ∑' w : List ℕ, (w.map Fw).prod := by
    rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
    exact tsum_congr fun w => by rw [← ENNReal.tsum_mul_left]
  simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, h2]
  refine (mul_le_mul_left (mul_le_mul' Bw_sum (mul_le_mul' Fw_sum Fw_sum)) g).trans_eq ?_
  norm_num

/-! ## The moves -/

private lemma sum_bump (c : Torus d n → ℕ) (y : Torus d n) :
    ∑ x, Function.update c y (c y + 1) x = (∑ x, c x) + 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ y),
    ← Finset.add_sum_erase _ c (Finset.mem_univ y), Finset.sdiff_singleton_eq_erase]
  ring

private lemma len_step (g : ℕ → Drw d) (H : ℕ) (P : Exp d n × List (Rec d n))
    (h : P.1.acc.length ≤ usedN P) : (dstep g H P).1.acc.length ≤ usedN (dstep g H P) := by
  classical
  unfold usedN at *
  rcases hq : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
  · simp only [dstep, hq]
    split_ifs <;> exact h
  · simp only [dstep, hq]
    split_ifs <;> simp only [sum_bump, List.length_append, List.length_singleton] <;> omega

private lemma len_le (α : Torus d n →₀ ℕ) (H N : ℕ) (g : ℕ → Drw d) :
    (stateN α H N g).1.acc.length ≤ usedN (stateN α H N g) := by
  induction N with
  | zero => simp [stateN, dstart, Exp.start]
  | succ N ih =>
    rw [stateN_succ]
    exact len_step _ _ _ ih

private lemma defer_le (g : ℕ → Drw d) (H : ℕ) (P : Exp d n × List (Rec d n)) :
    P.1.defer ≤ (dstep g H P).1.defer := by
  classical
  rcases hq : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
  · simp only [dstep, hq]
    split_ifs <;> exact le_rfl
  · simp only [dstep, hq]
    split_ifs <;> simp

/-- Without a deferral there is one tree. -/
private def OneTree (v : Torus d n) (E : Exp d n) : Prop :=
  E.dfr = [] ∧ (∀ q ∈ E.queue, q.2.1 = 0) ∧ (∀ q ∈ E.acc, q.2.1 = 0) ∧
    if E.forest then E.bdry = [] else E.queue = [] ∧ (E.bdry = [] ∨ E.bdry = [v] ∧ E.trees = 0)

private lemma oneTree_step (g : ℕ → Drw d) (H : ℕ) (v : Torus d n)
    (P : Exp d n × List (Rec d n)) (h : OneTree v P.1) (h' : (dstep g H P).1.defer = P.1.defer) :
    OneTree v (dstep g H P).1 := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases hq : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
  · by_cases hf : P.1.forest = true
    · rw [ite_eq_left hf] at h4
      simp only [dstep, hq, ite_eq_left hf]
      refine ⟨rfl, by simp [h1], h3, ?_⟩
      simp [h1, h4]
    rw [ite_eq_right hf] at h4
    by_cases hb : P.1.bdry = []
    · simp only [dstep, hq, ite_eq_right hf, ite_eq_left hb]
      refine ⟨h1, h2, h3, ?_⟩
      rw [ite_eq_right hf]
      exact h4
    obtain ⟨_, hb' | ⟨hbv, ht⟩⟩ := h4
    · exact absurd hb' hb
    have hdd : ([v] : List (Torus d n)).dedup = [v] :=
      List.dedup_eq_self.2 (List.nodup_singleton v)
    simp only [dstep, hq, ite_eq_right hf, ite_eq_right hb]
    refine ⟨?_, fun q hm => ?_, h3, ?_⟩
    · simp [hbv, hdd]
    · simp [hbv, hdd, ht] at hm
      rw [hm]
    · simp
  have hf : P.1.forest = true := by
    by_contra hf
    rw [ite_eq_right hf, hq] at h4
    exact List.cons_ne_nil _ _ h4.1
  rw [ite_eq_left hf] at h4
  have hw : w.1 = 0 := h2 (y, w) (by rw [hq]; exact List.mem_cons_self)
  by_cases ha : P.1.accepts H y w
  swap
  · simp [dstep, hq, hf, ha] at h'
  simp only [dstep, hq, ite_eq_left hf, ite_eq_left ha]
  refine ⟨h1, fun q hm => ?_, fun q hm => ?_, ?_⟩
  · rcases List.mem_append.1 hm with hm | hm
    · exact h2 q (by rw [hq]; exact List.mem_cons_of_mem _ hm)
    · obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.1 hm
      exact hw
  · rcases List.mem_append.1 hm with hm | hm
    · exact h3 q hm
    · obtain rfl := List.mem_singleton.1 hm
      exact hw
  · rw [ite_eq_left hf]
    exact h4

private lemma oneTree_stateN (v : Torus d n) (H N : ℕ) (g : ℕ → Drw d) :
    (stateN (Finsupp.single v 1) H N g).1.defer = 0 →
      OneTree v (stateN (Finsupp.single v 1) H N g).1 := by
  induction N with
  | zero =>
    intro _
    refine ⟨rfl, by simp [stateN, dstart, Exp.start], by simp [stateN, dstart, Exp.start], ?_⟩
    simp [stateN, dstart, Exp.start]
  | succ N ih =>
    rw [stateN_succ]
    intro h
    have := defer_le g H (stateN (Finsupp.single v 1) H N g)
    have h0 : (stateN (Finsupp.single v 1) H N g).1.defer = 0 := by omega
    exact oneTree_step _ _ _ _ (ih h0) (by omega)

private lemma pair_mono {U : Finset (Torus d n)} {l l' : List (Torus d n × Vtx)} (h : l <+: l')
    {u : Vtx} {s : List ℕ × List ℕ} (hp : Pair U l u s) : Pair U l' u s := by
  obtain ⟨y₁, y₂, m1, m2, hu⟩ := hp
  exact ⟨y₁, y₂, h.subset m1, h.subset m2, hu⟩

/-- A first deferral shows two long walks below a common ancestor which end next to each other. -/
private lemma defer_pair (hR : RecordStmt) (v : Torus d n) (H : ℕ) (hH : 1 ≤ H) (g : ℕ → Drw d)
    (N : ℕ) : (stateN (Finsupp.single v 1) H N g).1.defer ≠ 0 →
      ∃ a s, Fork s.1 s.2 ∧ H ≤ s.1.length + s.2.length ∧
        Pair (Finset.univ.image tvec) (stateN (Finsupp.single v 1) H N g).1.acc (0, a) s := by
  classical
  induction N with
  | zero => simp [stateN, dstart, Exp.start]
  | succ N ih =>
    intro hne
    set P := stateN (Finsupp.single v 1) H N g with hP
    have hpre : P.1.acc <+: (stateN (Finsupp.single v 1) H (N + 1) g).1.acc := by
      rw [stateN_succ]
      exact acc_prefix_dstep _ _ _
    by_cases h0 : P.1.defer = 0
    swap
    · obtain ⟨a, s, h1, h2, h3⟩ := ih h0
      exact ⟨a, s, h1, h2, pair_mono hpre h3⟩
    obtain ⟨_, _, hacc, h4⟩ := oneTree_stateN v H N g h0
    rw [← hP] at hacc h4
    rw [stateN_succ, ← hP] at hne
    rcases hq : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
    · refine absurd ?_ hne
      simp only [dstep, hq]
      split_ifs <;> exact h0
    have hf : P.1.forest = true := by
      by_contra hf
      rw [ite_eq_right hf, hq] at h4
      exact List.cons_ne_nil _ _ h4.1
    by_cases ha : P.1.accepts H y w
    · refine absurd ?_ hne
      simp only [dstep, hq, ite_eq_left hf, ite_eq_left ha]
      exact h0
    unfold Exp.accepts at ha
    push Not at ha
    obtain ⟨w', hw', hnp⟩ := ha
    have hw'0 : w'.1 = 0 := hacc (y, w') hw'
    have hw0 : w.1 = 0 := by
      obtain ⟨_, h2, _⟩ := oneTree_stateN v H N g h0
      rw [← hP] at h2
      exact h2 (y, w) (by rw [hq]; exact List.mem_cons_self)
    have hnp' : ¬ w.2.take (w.2.length - H) <+: w'.2 := hnp (by rw [hw'0, hw0])
    have hlen : H < w.2.length := by
      by_contra hc
      rw [Nat.sub_eq_zero_of_le (by omega), List.take_zero] at hnp'
      exact hnp' List.nil_prefix
    have hne2 : w.2 ≠ [] := List.ne_nil_of_length_pos (by omega)
    set b := w.2.dropLast with hb
    set j := w.2.getLast hne2 with hj
    have hwb : w.2 = b ++ [j] := (List.dropLast_append_getLast hne2).symm
    have hmemq : (y, (0, b ++ [j])) ∈ P.1.queue := by
      have : w = (0, b ++ [j]) := Prod.ext hw0 hwb
      rw [hq, ← this]
      exact List.mem_cons_self
    obtain ⟨c, hc, ec, hcj⟩ := (linked_stateN (Finsupp.single v 1) H N g).queue hf y 0 b j hmemq
    have hcacc : (c.1, c.2.1) ∈ P.1.acc :=
      ((good_stateN hR (Finsupp.single v 1) H hH g N).2 _).2 ⟨c, hc, rfl⟩
    have hadj : y - c.1 ∈ Finset.univ.image (tvec (d := d) (n := n)) := by
      obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 hcj
      have hm := List.getElem_mem h
      rw [e] at hm
      unfold LowerCut.targets at hm
      obtain ⟨jmp, _, e'⟩ := List.mem_map.1 hm
      rw [← e', tstep_eq_add, add_sub_cancel_left]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨a, w₁, w₂, e1, e2, hF, _⟩ := lcp b w'.2
    have hlen1 : H ≤ w₁.length := by
      by_contra hc'
      refine hnp' ?_
      have hbl : b.length = a.length + w₁.length := by rw [e1, List.length_append]
      have hwl : w.2.length = b.length + 1 := by rw [hwb, List.length_append]; rfl
      have hw2 : w.2 = a ++ (w₁ ++ [j]) := by rw [← List.append_assoc, ← e1, ← hwb]
      have h1 : w.2.take (w.2.length - H) = a.take (w.2.length - H) :=
        (congrArg (List.take (w.2.length - H)) hw2).trans
          (List.take_append_of_le_length (by omega))
      rw [h1, e2]
      exact (List.take_prefix _ _).trans (List.prefix_append _ _)
    refine ⟨a, (w₁, w₂), hF, by simp only; omega, pair_mono hpre ?_⟩
    refine ⟨c.1, y, ?_, ?_, hadj⟩
    · have : (0, a ++ w₁) = c.2.1 := by rw [ec, e1]
      simp only [this]
      exact hcacc
    · have : (0, a ++ w₂) = w' := by rw [← e2, ← hw'0]
      simp only [this]
      exact hw'

/-! ## The number of topplings -/

private noncomputable def topPot (P : Exp d n × List (Rec d n)) : ℝ≥0∞ :=
  ENNReal.ofReal (3 / 2) ^ usedN P
    * 2 ^ (P.1.queue.length + P.1.dfr.length + P.1.bdry.length)

private lemma two_pow_le {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) (1 / 8)) (E : Exp d n) (y z : Torus d n) :
    ∫⁻ D, 2 ^ (LowerCut.targets z (dout (fun _ => D) E y)).length ∂drwOne d lam r p
      ≤ ENNReal.ofReal (81 / 64) := by
  classical
  have := isProb_drwOne p hd hlam hr
  have hp1 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.trans (by norm_num)⟩
  set A : Finset (Fin 2) → Set (Drw d) := fun s => {D | ∀ i ∈ s, (D.2.2 i).2 = true} with hA
  have hm : ∀ S : Set (Drw d), MeasurableSet S := fun S => (Set.to_countable S).measurableSet
  have h1 : ∀ D : Drw d, (2 : ℝ≥0∞) ^ (LowerCut.targets z (dout (fun _ => D) E y)).length
      ≤ 1 + (A {0}).indicator 1 D + (A {1}).indicator 1 D + (A Finset.univ).indicator 1 D := by
    intro D
    refine (pow_le_pow_right' one_le_two (targets_le D E y z)).trans_eq ?_
    simp only [hA, Set.indicator_apply, Set.mem_ofPred_eq, Finset.mem_singleton,
      Finset.mem_univ, forall_const, Fin.forall_fin_two, Pi.one_apply]
    cases h0 : (D.2.2 0).2 <;> cases h1 : (D.2.2 1).2 <;> simp [h0, h1] <;> norm_num
  refine (lintegral_mono h1).trans ?_
  have hi : ∀ s : Finset (Fin 2), Measurable ((A s).indicator (1 : Drw d → ℝ≥0∞)) :=
    fun s => measurable_one.indicator (hm _)
  rw [lintegral_add_right _ (hi _), lintegral_add_right _ (hi _), lintegral_add_right _ (hi _),
    lintegral_const, measure_univ, mul_one]
  simp only [lintegral_indicator_one (hm _), hA, draw_kept hd hlam hr hp1,
    Finset.card_singleton, Finset.card_univ, Fintype.card_fin, pow_one]
  have h8 : ENNReal.ofReal p ≤ ENNReal.ofReal (1 / 8) := ENNReal.ofReal_le_ofReal hp.2
  refine (add_le_add (add_le_add (add_le_add le_rfl h8) h8) (pow_le_pow_left' h8 2)).trans_eq ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  congr 1
  norm_num

private lemma topPot_step {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) (1 / 8)) (H : ℕ) (P : Exp d n × List (Rec d n)) :
    ∫⁻ D, topPot (dstep (fun _ => D) H P) ∂drwOne d lam r p ≤ topPot P := by
  classical
  have := isProb_drwOne p hd hlam hr
  have hconst : (∀ D : Drw d, topPot (dstep (fun _ => D) H P) ≤ topPot P) →
      ∫⁻ D, topPot (dstep (fun _ => D) H P) ∂drwOne d lam r p ≤ topPot P := by
    intro h
    refine (lintegral_mono h).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  have htopple : ∀ (y : Torus d n) (k : ℕ),
      topPot P = ENNReal.ofReal (3 / 2) ^ usedN P * 2 ^ (k + 1) →
      (∀ D : Drw d, topPot (dstep (fun _ => D) H P) = ENNReal.ofReal (3 / 2) ^ usedN P * 2 ^ k
        * (ENNReal.ofReal (3 / 2) * 2 ^ (LowerCut.targets y (dout (fun _ => D) P.1 y)).length)) →
      ∫⁻ D, topPot (dstep (fun _ => D) H P) ∂drwOne d lam r p ≤ topPot P := by
    intro y k h0 h1
    rw [lintegral_congr h1, lintegral_const_mul _ Measurable.of_discrete,
      lintegral_const_mul _ Measurable.of_discrete, h0, pow_succ, ← mul_assoc]
    rw [mul_assoc (ENNReal.ofReal (3 / 2) ^ usedN P * 2 ^ k),
      mul_assoc (ENNReal.ofReal (3 / 2) ^ usedN P)]
    refine mul_le_mul_right (mul_le_mul_right
      ((mul_le_mul_right (two_pow_le hd hlam hr hp P.1 y y) _).trans ?_) _) _
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  rcases hq : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
  · refine hconst fun D => ?_
    by_cases hf : P.1.forest = true
    · exact le_of_eq (by simp [topPot, usedN, dstep, hq, hf, add_comm])
    by_cases hb : P.1.bdry = []
    · exact le_of_eq (by simp [dstep, hq, hf, hb])
    have hlen : P.1.bdry.dedup.length + (P.1.bdry.diff P.1.bdry.dedup).length
        = P.1.bdry.length := by
      have h1 : ((P.1.bdry.diff P.1.bdry.dedup : List (Torus d n)) : Multiset (Torus d n))
          = (P.1.bdry : Multiset (Torus d n)) - (P.1.bdry.dedup : Multiset (Torus d n)) :=
        (Multiset.coe_sub _ _).symm
      have h2 : (P.1.bdry.dedup : Multiset (Torus d n)) ≤ (P.1.bdry : Multiset (Torus d n)) :=
        (List.dedup_sublist _).subperm
      have h3 := congrArg Multiset.card h1
      rw [Multiset.card_sub h2, Multiset.coe_card, Multiset.coe_card, Multiset.coe_card] at h3
      have h4 := (List.dedup_sublist P.1.bdry).length_le
      omega
    simp only [topPot, usedN, dstep, hq, ite_eq_right hf, ite_eq_right hb, List.length_mapIdx,
      List.length_nil, zero_add]
    refine mul_le_mul_right (pow_le_pow_right₀ one_le_two ?_) _
    omega
  have h0 : topPot P = ENNReal.ofReal (3 / 2) ^ usedN P
      * 2 ^ (rest.length + P.1.dfr.length + P.1.bdry.length + 1) := by
    rw [topPot, hq, List.length_cons]
    congr 2
    omega
  by_cases hf : P.1.forest = true
  swap
  · refine htopple y _ h0 fun D => ?_
    have hsplit := List.length_eq_length_filter_add
      (l := LowerCut.targets y (dout (fun _ => D) P.1 y)) fun z => decide (P.1.used z)
    simp only [topPot, usedN, dstep, hq, ite_eq_right hf, sum_bump, List.length_append,
      List.length_map]
    rw [pow_succ, hsplit]
    simp only [pow_add]
    ring
  by_cases ha : P.1.accepts H y w
  · refine htopple y _ h0 fun D => ?_
    simp only [topPot, usedN, dstep, hq, ite_eq_left hf, ite_eq_left ha, sum_bump,
      List.length_append, List.length_mapIdx]
    rw [pow_succ]
    simp only [pow_add]
    ring
  · refine hconst fun D => le_of_eq ?_
    rw [h0]
    simp only [topPot, usedN, dstep, hq, ite_eq_left hf, ite_eq_right ha, List.length_append,
      List.length_singleton]
    congr 2
    omega

private lemma topPot_le {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) (1 / 8)) (v : Torus d n) (H N : ℕ) :
    ∫⁻ g, topPot (stateN (Finsupp.single v 1) H N g) ∂drwLaw d lam r p ≤ 2 := by
  have hν : IsProbabilityMeasure (drwLaw d lam r p) := by
    have := isProb_drwOne p hd hlam hr
    rw [drwLaw_eq]
    infer_instance
  induction N with
  | zero =>
    have : ∀ g : ℕ → Drw d, topPot (stateN (Finsupp.single v 1) H 0 g) = 2 := by
      intro g
      simp [topPot, usedN, stateN, dstart, Exp.start]
    rw [lintegral_congr this, lintegral_const, measure_univ, mul_one]
  | succ N ih =>
    rw [lintegral_dstep lam r p hd hlam hr _ H N topPot]
    exact (lintegral_mono fun g => topPot_step hd hlam hr hp H _).trans ih

private lemma pow4_le : ∃ M : ℕ, ∀ T : ℕ, (T : ℝ≥0∞) ^ 4 ≤ M * ENNReal.ofReal (3 / 2) ^ T := by
  obtain ⟨C, hC⟩ := (tendsto_pow_const_div_const_pow_of_one_lt 4
    (show (1 : ℝ) < 3 / 2 by norm_num)).bddAbove_range
  refine ⟨⌈C⌉₊, fun T => ?_⟩
  have h : (T : ℝ) ^ 4 ≤ ⌈C⌉₊ * (3 / 2) ^ T := by
    have h1 := hC ⟨T, rfl⟩
    rw [div_le_iff₀ (by positivity)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))
  have := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num)] at this

/-! ## The far pairs after `N` moves -/

open scoped Classical in
private noncomputable def farCount (L : ℕ) (l : List (Torus d n × Vtx)) : ℝ≥0∞ :=
  ∑ x : Torus d n, ∑ e : Fin d × Bool, if farL l L x (tstep x e) then 1 else 0

open scoped Classical in
private lemma farCount_le_sq (L : ℕ) (l : List (Torus d n × Vtx)) :
    farCount L l ≤ 2 * (l.length : ℝ≥0∞) ^ 2 := by
  set S : Finset (Torus d n) := (l.map Prod.fst).toFinset with hS
  have hSc : (S.card : ℝ≥0∞) ≤ l.length := by
    exact_mod_cast (List.toFinset_card_le _).trans_eq (List.length_map _)
  have hmem : ∀ x e, farL l L x (tstep x e) → x ∈ S ∧ tstep x e ∈ S := by
    rintro x e ⟨_, v, w, hv, hw, _⟩
    rw [hS, List.mem_toFinset, List.mem_toFinset]
    exact ⟨List.mem_map.2 ⟨_, first_mem hv, rfl⟩, List.mem_map.2 ⟨_, first_mem hw, rfl⟩⟩
  have h1 : ∀ x, (∑ e : Fin d × Bool, if farL l L x (tstep x e) then (1 : ℝ≥0∞) else 0)
      ≤ if x ∈ S then 2 * (S.card : ℝ≥0∞) else 0 := by
    intro x
    split_ifs with hx
    swap
    · exact (Finset.sum_eq_zero fun e _ => ite_eq_right fun h => hx (hmem x e h).1).le
    calc (∑ e : Fin d × Bool, if farL l L x (tstep x e) then (1 : ℝ≥0∞) else 0)
        ≤ ∑ e : Fin d × Bool, ∑ y ∈ S, if tstep x e = y then 1 else 0 := by
          refine Finset.sum_le_sum fun e _ => ?_
          split_ifs with h
          swap
          · exact zero_le
          rw [Finset.sum_ite_eq, ite_eq_left (hmem x e h).2]
      _ = ∑ y ∈ S, ∑ e : Fin d × Bool, if tstep x e = y then (1 : ℝ≥0∞) else 0 :=
          Finset.sum_comm
      _ ≤ ∑ _y ∈ S, (2 : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [Finset.sum_boole]
          exact_mod_cast bad_card x y
      _ = 2 * (S.card : ℝ≥0∞) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_left_comm, sq]
  exact mul_le_mul_right (mul_le_mul' hSc hSc) _

open scoped Classical in
/-- A finite list in one tree has no pair further apart than some bound. -/
private lemma farCount_le_pairs (l : List (Torus d n × Vtx))
    (hl : LowerCut.Good l)
    (h0 : ∀ q ∈ l, q.2.1 = 0) (L : ℕ) : ∃ T : ℕ,
      farCount L l ≤ 2 * PairSum (Finset.univ.image tvec) (pairs L T) l := by
  set T := 2 * (l.map fun q => q.2.2.length).sum with hT'
  refine ⟨T, le_trans ?_ (count_le l hl L T)⟩
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun e _ => ?_
  have hno : ¬ farL l T x (tstep x e) := by
    rintro ⟨_, v, w, hv, hw, ht⟩
    have mv := first_mem hv
    have mw := first_mem hw
    have hlv : v.2.length ≤ (l.map fun q => q.2.2.length).sum :=
      List.le_sum_of_mem (List.mem_map.2 ⟨_, mv, rfl⟩)
    have hlw : w.2.length ≤ (l.map fun q => q.2.2.length).sum :=
      List.le_sum_of_mem (List.mem_map.2 ⟨_, mw, rfl⟩)
    have htree : v.1 = w.1 := (h0 _ mv).trans (h0 _ mw).symm
    rw [distg, ite_eq_left htree] at ht
    simp only [Nat.cast_lt] at ht
    omega
  simp only [hno, not_false_eq_true, and_true, le_refl]

private lemma pairs_mono (L : ℕ) : Monotone fun T => pairs L T := by
  classical
  intro T T' h s hs
  have hw : words T ⊆ words T' :=
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (by omega))
  obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.1 hs
  obtain ⟨m1, m2⟩ := Finset.mem_product.1 h1
  exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hw m1, hw m2⟩, h2, h3, h4.trans h⟩

open scoped Classical in
private lemma farCount_int {lam r p : ℝ} (hR : RecordStmt) (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) (1 / 8)) (v : Torus d n) (H : ℕ)
    (hH : 1 ≤ H) (L q M N : ℕ) (g₁ g₂ : ℝ≥0∞)
    (hM : ∀ T : ℕ, (T : ℝ≥0∞) ^ 4 ≤ M * ENNReal.ofReal (3 / 2) ^ T)
    (hw1 : ∀ k, L + 1 ≤ k →
      ENNReal.ofReal (hT (Finset.univ.image tvec) k (0 : Torus d n)) ≤ g₁ ^ 4)
    (hw2 : ∀ k, H ≤ k →
      ENNReal.ofReal (hT (Finset.univ.image tvec) k (0 : Torus d n)) ≤ g₂ ^ 4) :
    ∫⁻ g, farCount L (stateN (Finsupp.single v 1) H N g).1.acc ∂drwLaw d lam r p
      ≤ 2 * (128 * g₁)
        + 2 * ((d : ℝ≥0∞) ^ q * (128 * g₂) + ((d : ℝ≥0∞) ^ q)⁻¹ * (M * 2)) := by
  set α := Finsupp.single v 1 with hα
  set ν := drwLaw d lam r p with hν
  set U : Finset (Torus d n) := Finset.univ.image tvec with hU
  set D : ℝ≥0∞ := (d : ℝ≥0∞) ^ q with hD
  have hD0 : D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hd.ne')
  have hDt : D ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top d)
  have hms : ∀ Q : Exp d n × List (Rec d n) → Prop, MeasurableSet {g | Q (stateN α H N g)} :=
    fun Q => measurableSet_setOfPred.2 (measurable_stateN α H N Q)
  -- the part without deferral
  set G : ℕ → (ℕ → Drw d) → ℝ≥0∞ := fun T g => ∑' u : Vtx, ∑ s ∈ pairs L T,
    if (stateN α H N g).1.defer = 0 ∧ Pair U (stateN α H N g).1.acc u s then 1 else 0 with hG
  have hGm : ∀ u s, Measurable fun g => if (stateN α H N g).1.defer = 0
      ∧ Pair U (stateN α H N g).1.acc u s then (1 : ℝ≥0∞) else 0 := fun u s =>
    Measurable.ite (hms fun P => P.1.defer = 0 ∧ Pair U P.1.acc u s) measurable_const
      measurable_const
  have hGmeas : ∀ T, Measurable (G T) := fun T =>
    Measurable.tsum fun u => Finset.measurable_sum _ fun s _ => hGm u s
  have hGmono : Monotone G := fun T T' h g => ENNReal.tsum_le_tsum fun u =>
    Finset.sum_le_sum_of_subset (pairs_mono L h)
  have hGint : ∀ T, ∫⁻ g, G T g ∂ν ≤ 128 * g₁ := by
    intro T
    have e : ∫⁻ g, G T g ∂ν = ∑' u : Vtx, ∑ s ∈ pairs L T,
        ν {g | (stateN α H N g).1.defer = 0 ∧ Pair U (stateN α H N g).1.acc u s} := by
      simp only [hG]
      rw [lintegral_tsum fun u => (Finset.measurable_sum _ fun s _ => hGm u s).aemeasurable]
      refine tsum_congr fun u => ?_
      rw [lintegral_finsetSum _ fun s _ => hGm u s]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← lintegral_indicator_one (hms fun P => P.1.defer = 0 ∧ Pair U P.1.acc u s)]
      exact lintegral_congr fun g => by simp [Set.indicator_apply]
    rw [e, ENNReal.tsum_prod']
    have hzero : ∀ t : ℕ, t ≠ 0 → (∑' a : List ℕ, ∑ s ∈ pairs L T,
        ν {g | (stateN α H N g).1.defer = 0 ∧ Pair U (stateN α H N g).1.acc (t, a) s}) = 0 := by
      intro t ht
      refine ENNReal.tsum_eq_zero.2 fun a => Finset.sum_eq_zero fun s _ => ?_
      have : {g | (stateN α H N g).1.defer = 0 ∧ Pair U (stateN α H N g).1.acc (t, a) s} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun g hg => ?_
        obtain ⟨h0, y₁, _, m1, _⟩ := hg
        exact ht ((oneTree_stateN v H N g h0).2.2.1 _ m1)
      rw [this, measure_empty]
    rw [tsum_eq_single 0 hzero]
    refine le_trans (ENNReal.tsum_le_tsum fun a => ?_)
      (ev_sum hR hd hlam hr hp α H hH N (L + 1) g₁ hw1)
    refine le_trans (Finset.sum_le_sum fun s hs => measure_mono ?_) (ENNReal.sum_le_tsum _)
    obtain ⟨_, hF, hlt, _⟩ := Finset.mem_filter.1 hs
    exact fun g hg => ⟨hF, hlt, hg.2⟩
  -- the deferral
  set E : Set (ℕ → Drw d) := {g | (stateN α H N g).1.defer ≠ 0} with hE
  have hEm : MeasurableSet E := hms fun P => P.1.defer ≠ 0
  have hEν : ν E ≤ 128 * g₂ := by
    have hsub : E ⊆ ⋃ i : List ℕ × (List ℕ × List ℕ), ev α H N H i.1 i.2 := by
      intro g hg
      obtain ⟨a, s, h⟩ := defer_pair hR v H hH g N hg
      exact Set.mem_iUnion.2 ⟨(a, s), h⟩
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    rw [ENNReal.tsum_prod']
    exact ev_sum hR hd hlam hr hp α H hH N H g₂ hw2
  -- the number of topplings
  have hT4 : ∫⁻ g, (usedN (stateN α H N g) : ℝ≥0∞) ^ 4 ∂ν ≤ M * 2 := by
    have h1 : ∀ g, (usedN (stateN α H N g) : ℝ≥0∞) ^ 4 ≤ M * topPot (stateN α H N g) := by
      intro g
      refine (hM _).trans (mul_le_mul_right ?_ _)
      exact le_mul_of_one_le_right' (one_le_pow₀ one_le_two)
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top M)]
    exact mul_le_mul_right (topPot_le hd hlam hr hp v H N) _
  have hpt : ∀ g, farCount L (stateN α H N g).1.acc
      ≤ 2 * (⨆ T, G T g)
        + 2 * (D * E.indicator 1 g + D⁻¹ * (usedN (stateN α H N g) : ℝ≥0∞) ^ 4) := by
    intro g
    by_cases h0 : (stateN α H N g).1.defer = 0
    · refine le_trans ?_ le_self_add
      obtain ⟨T, hT'⟩ := farCount_le_pairs (stateN α H N g).1.acc
        (good_stateN hR α H hH g N).1 (oneTree_stateN v H N g h0).2.2.1 L
      refine hT'.trans (mul_le_mul_right (le_trans (le_of_eq ?_) (le_iSup (fun T => G T g) T)) _)
      simp only [hG, PairSum, h0, true_and, hU]
    · refine le_trans ?_ le_add_self
      refine (farCount_le_sq L _).trans (mul_le_mul_right ?_ _)
      rw [Set.indicator_of_mem (show g ∈ E from h0), Pi.one_apply, mul_one]
      set t : ℝ≥0∞ := (usedN (stateN α H N g) : ℝ≥0∞) with ht
      have hlen : ((stateN α H N g).1.acc.length : ℝ≥0∞) ≤ t := by
        rw [ht]
        exact_mod_cast len_le α H N g
      refine (pow_le_pow_left' hlen 2).trans ?_
      rcases le_total (t ^ 2) D with h | h
      · exact h.trans le_self_add
      refine le_trans ?_ le_add_self
      calc t ^ 2 = t ^ 2 * D * D⁻¹ := (ENNReal.mul_inv_cancel_right hD0 hDt).symm
        _ ≤ t ^ 2 * t ^ 2 * D⁻¹ := by gcongr
        _ = D⁻¹ * t ^ 4 := by ring
  have hm4 : Measurable fun g => (usedN (stateN α H N g) : ℝ≥0∞) ^ 4 :=
    measurable_stateN α H N fun P => (usedN P : ℝ≥0∞) ^ 4
  have hind : Measurable (E.indicator (1 : (ℕ → Drw d) → ℝ≥0∞)) := measurable_one.indicator hEm
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (Measurable.const_mul (Measurable.iSup hGmeas) _),
    lintegral_const_mul _ (Measurable.iSup hGmeas), lintegral_iSup hGmeas hGmono,
    lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left (hind.const_mul _),
    lintegral_const_mul _ hind, lintegral_const_mul _ hm4, lintegral_indicator_one hEm]
  exact add_le_add (mul_le_mul_right (iSup_le hGint) _)
    (mul_le_mul_right (add_le_add (mul_le_mul_right hEν _) (mul_le_mul_right hT4 _)) _)

/-! ## The walk bound and the start -/

private lemma hT_mono (hd : 0 < d) (U : Finset (Torus d n)) (k : ℕ) (b : ℝ)
    (h : ∀ z, hT U k z ≤ b) : ∀ m, k ≤ m → ∀ z, hT U m z ≤ b := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    intro z
    change (∑ e : Fin d × Bool, hT U m (z + tvec e)) / (2 * (d : ℝ)) ≤ b
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rw [div_le_iff₀ (by positivity)]
    refine (Finset.sum_le_card_nsmul _ _ b fun e _ => ih _).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring

/-- After two moves the start is accepted. -/
private lemma start_mem (v : Torus d n) (H : ℕ) (g : ℕ → Drw d) (N : ℕ) (hN : 2 ≤ N) :
    (v, ((0, []) : Vtx)) ∈ (stateN (Finsupp.single v 1) H N g).1.acc := by
  classical
  induction N, hN using Nat.le_induction with
  | base =>
    have hs : (Finsupp.toMultiset (Finsupp.single v 1)).toList = [v] := by simp
    have hdd : ([v] : List (Torus d n)).dedup = [v] :=
      List.dedup_eq_self.2 (List.nodup_singleton v)
    set P := stateN (Finsupp.single v 1) H 1 g with hP
    have h1 : P.1.forest = true ∧ P.1.queue = [(v, ((0, []) : Vtx))] ∧ P.1.acc = [] := by
      have e : P = dstep g H (dstart (Finsupp.single v 1)) := rfl
      rw [e]
      simp [dstep, dstart, Exp.start, hdd]
    obtain ⟨hf, hq, ha⟩ := h1
    have hacc : P.1.accepts H v (0, []) := by
      intro w' hw'
      rw [ha] at hw'
      simp at hw'
    rw [stateN_succ, ← hP]
    simp only [dstep, hq, ite_eq_left hf, ite_eq_left hacc, ha, List.nil_append,
      List.mem_singleton]
  | succ N _ ih =>
    rw [stateN_succ]
    exact (acc_prefix_dstep _ _ _).subset ih

private lemma one_le_Tsum (hE : ExploStmt) (hL : LazyStmt) (hR : RecordStmt) {lam r p : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (v : Torus d n) : 1 ≤ Tsum lam r p (Finsupp.single v 1) := by
  classical
  set α := Finsupp.single v 1 with hα
  set μ := lawT d n lam r p with hμ
  have hprob : IsProbabilityMeasure μ := isProb_lawT hd hlam hr
  obtain ⟨M, hM⟩ := hE 1
  obtain ⟨haem, hint, hstab⟩ := explo_acc_law hE hL hR hd hlam hr hp α 1 le_rfl
  have hused : ∀ᵐ κ ∂μ, ∃ w, (v, w) ∈ (explo α 1 κ).acc := by
    set F : List (Torus d n × Vtx) → ℝ≥0∞ := fun l => if ∃ w, (v, w) ∈ l then 0 else 1 with hF
    have h0 : ∫⁻ κ, F (explo α 1 κ).acc ∂μ = 0 := by
      rw [hint F]
      refine (lintegral_congr_ae (hstab.mono fun g hg => ?_)).trans lintegral_zero
      obtain ⟨N, hN, h2⟩ := (hg.and (Filter.eventually_ge_atTop 2)).exists
      rw [← hN]
      exact ite_eq_left ⟨_, start_mem v 1 g N h2⟩
    refine ((lintegral_eq_zero_iff' (haem ℝ≥0∞ F)).1 h0).mono fun κ hκ => ?_
    by_contra hc
    have h1 : F (explo α 1 κ).acc = 1 := ite_eq_right hc
    exact one_ne_zero (h1.symm.trans hκ)
  have hQ : Qf lam r p α {v} = 1 := by
    have : Qf lam r p α {v} = ∫ _κ, (1 : ℝ) ∂μ := by
      unfold Qf Lf
      refine integral_congr_ae ((hused.and (hM d n lam r p hd hlam hr hp α)).mono fun κ hκ => ?_)
      have hv : κ ∈ visT α ∅ v := (hκ.2.2.1 v).1 hκ.1
      simp [ind, hv]
    rw [this]
    simp
  rw [← hQ]
  refine Finset.single_le_sum (f := fun x => Qf lam r p α {x}) (fun x _ => ?_) (Finset.mem_univ v)
  unfold Qf Lf
  refine integral_nonneg fun κ => ?_
  simp only [Finset.prod_singleton, Finset.prod_empty, mul_one, Pi.zero_apply, ind]
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- Two adjacent sites whose first vertices are further apart than `L`, from one particle. -/
theorem singleFarStmt_of (hE : ExploStmt) (hL : LazyStmt) (hR : RecordStmt) : SingleFarStmt := by
  intro lam hlam q L₀ hq p hp0 hp8
  classical
  set H := Hsize q L₀ with hHdef
  set L := Lsize q L₀ with hLdef
  have hLq : 8 * q + 10 ≤ L := by
    rw [hLdef]
    unfold Lsize
    have : 2 ≤ 2 ^ (L₀ + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (L₀ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 8 * q + 10 = 2 * (4 * q + 5) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ this
  have hHL : H = 2 * L + 3 := rfl
  have hH : 1 ≤ H := by omega
  obtain ⟨C₁, hC₁, hT1⟩ := hT_le (4 * q + 1)
  obtain ⟨C₂, hC₂, hT2⟩ := hT_le (8 * q + 1)
  obtain ⟨M, hM⟩ := pow4_le
  obtain ⟨d₁, h₁⟩ := shift_mem hlam
  set A₁ : ℝ := max 1 (2 * C₁) with hA₁
  set A₂ : ℝ := max 1 (2 * C₂) with hA₂
  set K : ℝ := 256 * A₁ + 256 * A₂ + 4 * M with hK
  have hA10 : 0 < A₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hA20 : 0 < A₂ := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨K * 2 ^ q, d₁, fun d hd => ?_⟩
  obtain ⟨hd0, hshift⟩ := h₁ d hd
  refine ⟨16 * q + 2, fun n hn z hz v => ?_⟩
  intro r α
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (hshift z hz)
  have hp : p ∈ Set.Icc (0 : ℝ) (1 / 8) := ⟨hp0.le, hp8.le⟩
  have hp' : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp0.le, hp8.trans (by norm_num)⟩
  set μ := lawT d n lam r p with hμ
  set U : Finset (Torus d n) := Finset.univ.image tvec with hU
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  set e : ℝ := (d : ℝ) ^ q with he
  have he0 : 0 < e := by positivity
  have hcard : (U.card : ℝ) ≤ 2 * d := by
    have : U.card ≤ 2 * d := Finset.card_image_le.trans (by simp [mul_comm])
    exact_mod_cast this
  have hwalk : ∀ (j c : ℕ) (C A : ℝ), 0 < C → 2 * C ≤ A → 1 ≤ A → 2 * (j + 1) ≤ n →
      (∀ z : Torus d n, hT U (2 * (j + 1)) z ≤ U.card * (C / (d : ℝ) ^ (j + 1))) →
      j = 4 * c → ∀ k, 2 * (j + 1) ≤ k →
        ENNReal.ofReal (hT U k (0 : Torus d n))
          ≤ ENNReal.ofReal (A / (d : ℝ) ^ c) ^ 4 := by
    intro j c C A hC hCA hA _ hb hj k hk
    have hA0 : 0 < A := lt_of_lt_of_le one_pos hA
    rw [← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((hT_mono hd0 U _ _ hb k hk 0).trans ?_)
    have h1 : (U.card : ℝ) * (C / (d : ℝ) ^ (j + 1)) ≤ (2 * C) / (d : ℝ) ^ j := by
      refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
      rw [pow_succ]
      field_simp
    have h2 : (A / (d : ℝ) ^ c) ^ 4 = A ^ 4 / (d : ℝ) ^ j := by
      rw [div_pow, ← pow_mul, hj, mul_comm c 4]
    rw [h2]
    refine h1.trans (div_le_div_of_nonneg_right (hCA.trans ?_) (by positivity))
    exact le_self_pow₀ hA (by norm_num)
  have hw1 : ∀ k, L + 1 ≤ k → ENNReal.ofReal (hT U k (0 : Torus d n))
      ≤ ENNReal.ofReal (A₁ / (d : ℝ) ^ q) ^ 4 := by
    intro k hk
    exact hwalk (4 * q) q C₁ A₁ hC₁ (le_max_right _ _) (le_max_left _ _) (by omega)
      (fun z => hT1 d n _ hd0 (by omega) (by omega) U z) rfl k (by omega)
  have hw2 : ∀ k, H ≤ k → ENNReal.ofReal (hT U k (0 : Torus d n))
      ≤ ENNReal.ofReal (A₂ / (d : ℝ) ^ (2 * q)) ^ 4 := by
    intro k hk
    exact hwalk (8 * q) (2 * q) C₂ A₂ hC₂ (le_max_right _ _) (le_max_left _ _) (by omega)
      (fun z => hT2 d n _ hd0 (by omega) (by omega) U z) (by ring) k (by omega)
  have hB : ∫⁻ κ, farCount L (explo α H κ).acc ∂μ ≤ ENNReal.ofReal (K / e) := by
    refine explo_le_of_drive hE hL hR hd0 hlam hr hp' α H hH (farCount L) _ fun N => ?_
    refine (farCount_int hR hd0 hlam hr hp v H hH L q M N _ _ hM hw1 hw2).trans_eq ?_
    have hDe : (d : ℝ≥0∞) ^ q = ENNReal.ofReal e := by
      rw [he, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
    have h2q : (d : ℝ) ^ (2 * q) = e * e := by rw [he, two_mul, pow_add]
    rw [hDe, h2q, ← he, ← ENNReal.ofReal_inv_of_pos he0, ← ENNReal.ofReal_natCast M,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_ofNat 128,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [hK]
    field_simp
    ring
  have hrow : ∀ (x : Torus d n) (g : Torus d n → ℝ),
      ∑ y, (walkT d n ^ 1) x y * g y = (∑ e : Fin d × Bool, g (tstep x e)) / (2 * d) := by
    intro x g
    rw [pow_one, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := tstep x) (fun _ _ => Finset.mem_univ _) (fun e => g (tstep x e)), Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => g y) fun e he => by rw [(Finset.mem_filter.1 he).2],
      Finset.sum_const, nsmul_eq_mul]
    unfold walkT
    ring
  have h2d : ∀ l : List (Torus d n × Vtx),
      ENNReal.ofReal (2 * d * farSum 1 L l) = farCount L l := by
    intro l
    have e1 : 2 * (d : ℝ) * farSum 1 L l
        = ∑ x : Torus d n, ∑ e : Fin d × Bool, if farL l L x (tstep x e) then 1 else 0 := by
      unfold farSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hrow x fun y => if farL l L x y then 1 else 0, mul_div_cancel₀ _ (by positivity)]
    rw [e1, farCount, ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun e _ => by
      split_ifs <;> norm_num]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun e _ => by split_ifs <;> norm_num]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  have hQ : 2 * d * Qfar lam r p α H 1 L ≤ K / e := by
    have hint := (integrable_farSum hE hL hR hd0 hlam hr hp' α H hH 1 L).const_mul (2 * (d : ℝ))
    have h0 : 0 ≤ᵐ[μ] fun κ => 2 * (d : ℝ) * farSum 1 L (explo α H κ).acc :=
      Filter.Eventually.of_forall fun κ => mul_nonneg (by positivity) (farSum_nonneg _ _ _)
    rw [Qfar_eq, ← integral_const_mul, ← hμ,
      integral_eq_lintegral_of_nonneg_ae h0 hint.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (by positivity) he0.le) ?_
    exact (lintegral_congr fun κ => h2d _).trans_le hB
  have hTs : 1 ≤ Tsum lam r p α := one_le_Tsum hE hL hR hd0 hlam hr hp' v
  have hK0 : 0 ≤ K := by positivity
  refine hQ.trans ?_
  have h1 : K / e = K * 2 ^ q * tauOf d ^ q := by
    unfold tauOf
    rw [he, div_pow, one_pow, mul_pow]
    field_simp
  have h2 : 0 ≤ K * 2 ^ q * tauOf d ^ q := h1 ▸ div_nonneg hK0 he0.le
  rw [h1]
  exact le_mul_of_one_le_right h2 hTs

theorem SingleFarStmt_holds : SingleFarStmt :=
  singleFarStmt_of LowerCut.ExploStmt_holds LowerCut.LazyStmt_holds LowerCut.RecordStmt_holds

end ArwHighDim.Seeded.Lower

#print axioms ArwHighDim.Seeded.Lower.SingleFarStmt_holds
