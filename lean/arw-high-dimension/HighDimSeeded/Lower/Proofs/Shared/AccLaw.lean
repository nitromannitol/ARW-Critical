/-
What several estimates of the lower half need about the accepted vertices of the exploration: their
structure, their mean number, the pairs of them below a common ancestor, and the sum behind the
quantity `Q_ℓ(k)`.
-/
import HighDimSeeded.Lower.Proofs.Shared.PathBound
import HighDimSeeded.Lower.Proofs.Shared.WalkPow

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-! ## The common ancestor of two addresses -/

lemma lcp (b c : List ℕ) : ∃ a w₁ w₂, b = a ++ w₁ ∧ c = a ++ w₂ ∧ Fork w₁ w₂ ∧
    ((List.range (b.length + 1)).filter fun k => decide (b.take k <+: c)).length
      = a.length + 1 := by
  induction b generalizing c with
  | nil => exact ⟨[], [], c, rfl, rfl, fun _ h => by simp at h, by simp⟩
  | cons i b ih =>
    have hsplit : ((List.range ((i :: b).length + 1)).filter
          fun k => decide ((i :: b).take k <+: c)).length
        = ((List.range (b.length + 1)).filter
          fun k => decide ((i :: b).take (k + 1) <+: c)).length + 1 := by
      rw [List.length_cons, List.range_succ_eq_map, List.filter_cons_of_pos (by simp),
        List.filter_map, List.length_cons, List.length_map]
      rfl
    by_cases h : ∃ c', c = i :: c'
    · obtain ⟨c', rfl⟩ := h
      obtain ⟨a, w₁, w₂, h1, h2, hF, hl⟩ := ih c'
      refine ⟨i :: a, w₁, w₂, by rw [h1, List.cons_append], by rw [h2, List.cons_append], hF, ?_⟩
      have : (fun k => decide ((i :: b).take (k + 1) <+: i :: c'))
          = fun k => decide (b.take k <+: c') := by
        funext k
        simp [List.cons_prefix_cons]
      rw [hsplit, this, hl, List.length_cons]
    · refine ⟨[], i :: b, c, rfl, rfl, fun x hx y hy e => h ?_, ?_⟩
      · cases c with
        | nil => simp at hy
        | cons j c' =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
          exact ⟨c', by rw [hy, ← e, ← hx]⟩
      · have : ((List.range (b.length + 1)).filter
            fun k => decide ((i :: b).take (k + 1) <+: c)) = [] := by
          refine List.filter_eq_nil_iff.2 fun k _ hk => h ?_
          rw [decide_eq_true_eq, List.take_succ_cons] at hk
          obtain ⟨t, ht⟩ := hk
          exact ⟨_, ht.symm⟩
        rw [hsplit, this]

/-! ## The words -/

/-- The slot words of length at most `L`. -/
def words (L : ℕ) : Finset (List ℕ) :=
  (Finset.range (L + 1)).biUnion fun k =>
    Finset.univ.image fun f : Fin k → Fin 2 => List.ofFn fun i => (f i : ℕ)

lemma mem_words {L : ℕ} {w : List ℕ} (hl : w.length ≤ L) (h : ∀ i ∈ w, i < 2) :
    w ∈ words L := by
  refine Finset.mem_biUnion.2 ⟨w.length, Finset.mem_range.2 (by omega), Finset.mem_image.2
    ⟨fun i => ⟨w[i], h _ (List.getElem_mem _)⟩, Finset.mem_univ _, ?_⟩⟩
  exact List.ofFn_getElem

open scoped Classical in
/-- The pairs of diverging words with total length in `(t, L]`. -/
noncomputable def pairs (t L : ℕ) : Finset (List ℕ × List ℕ) :=
  (words L ×ˢ words L).filter fun s =>
    Fork s.1 s.2 ∧ t < s.1.length + s.2.length ∧ s.1.length + s.2.length ≤ L

/-! ## The count -/

/-- The accepted vertices at `u ++ s.1` and `u ++ s.2` are at sites differing by one of `U`. -/
def Pair (U : Finset (Torus d n)) (l : List (Torus d n × Vtx)) (u : Vtx)
    (s : List ℕ × List ℕ) : Prop :=
  ∃ y₁ y₂, (y₁, (u.1, u.2 ++ s.1)) ∈ l ∧ (y₂, (u.1, u.2 ++ s.2)) ∈ l ∧ y₂ - y₁ ∈ U

open scoped Classical in
noncomputable def PairSum (U : Finset (Torus d n)) (S : Finset (List ℕ × List ℕ))
    (l : List (Torus d n × Vtx)) : ℝ≥0∞ :=
  ∑' u : Vtx, ∑ s ∈ S, if Pair U l u s then 1 else 0

def farL (l : List (Torus d n × Vtx)) (t : ℕ) (x y : Torus d n) : Prop :=
  x ≠ y ∧ ∃ v w, (l.find? fun q => decide (q.1 = x)).map Prod.snd = some v ∧
    (l.find? fun q => decide (q.1 = y)).map Prod.snd = some w ∧ (t : ℕ∞) < distg v w

lemma far_iff (E : Exp d n) (t : ℕ) (x y : Torus d n) : E.far t x y ↔ farL E.acc t x y :=
  Iff.rfl

lemma first_mem {l : List (Torus d n × Vtx)} {x : Torus d n} {v : Vtx}
    (h : (l.find? fun q => decide (q.1 = x)).map Prod.snd = some v) : (x, v) ∈ l := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
  have h1 := List.find?_some hq
  rw [decide_eq_true_eq] at h1
  rw [← h1]
  exact List.mem_of_find?_eq_some hq

/-- The addresses are distinct and the slots are `0` or `1`. -/
def Good (l : List (Torus d n × Vtx)) : Prop :=
  (l.map Prod.snd).Nodup ∧ ∀ q ∈ l, ∀ i ∈ q.2.2, i < 2

open scoped Classical in
/-- Each far pair of adjacent sites is found at the common ancestor of its first vertices. -/
lemma count_le (l : List (Torus d n × Vtx)) (hl : Good l) (t L : ℕ) :
    ∑ x : Torus d n, ∑ e : Fin d × Bool,
        (if farL l t x (tstep x e) ∧ ¬farL l L x (tstep x e) then (1 : ℝ≥0∞) else 0)
      ≤ 2 * PairSum (Finset.univ.image tvec) (pairs t L) l := by
  set U : Finset (Torus d n) := Finset.univ.image tvec with hU
  set R : Torus d n → Fin d × Bool → Vtx → List ℕ × List ℕ → Prop := fun x e u s =>
    (x, (u.1, u.2 ++ s.1)) ∈ l ∧ (tstep x e, (u.1, u.2 ++ s.2)) ∈ l with hR
  have h1 : ∀ x e, (if farL l t x (tstep x e) ∧ ¬farL l L x (tstep x e) then (1 : ℝ≥0∞) else 0)
      ≤ ∑' u : Vtx, ∑ s ∈ pairs t L, if R x e u s then 1 else 0 := by
    intro x e
    split_ifs with h
    swap
    · exact zero_le
    obtain ⟨⟨hne, v, w, hv, hw, ht⟩, hL⟩ := h
    have hLd : distg v w ≤ (L : ℕ∞) :=
      not_lt.1 fun hc => hL ⟨hne, v, w, hv, hw, hc⟩
    have htree : v.1 = w.1 := by
      by_contra hc
      rw [distg, ite_eq_right hc, top_le_iff] at hLd
      exact ENat.natCast_ne_top L hLd
    obtain ⟨a, w₁, w₂, e1, e2, hF, hc⟩ := lcp v.2 w.2
    have hdist : distg v w = ((w₁.length + w₂.length : ℕ) : ℕ∞) := by
      rw [distg, ite_eq_left htree]
      simp only [hc]
      congr 1
      rw [e1, e2, List.length_append, List.length_append]
      omega
    rw [hdist, Nat.cast_lt] at ht
    rw [hdist, Nat.cast_le] at hLd
    have m1 : (x, (v.1, a ++ w₁)) ∈ l := e1 ▸ first_mem hv
    have m2 : (tstep x e, (v.1, a ++ w₂)) ∈ l := by
      rw [htree, ← e2]
      exact first_mem hw
    have hs : (w₁, w₂) ∈ pairs t L := by
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, hF, ht, hLd⟩
      · exact mem_words (show w₁.length ≤ L by omega)
          fun i hi => hl.2 _ m1 i (List.mem_append_right _ hi)
      · exact mem_words (show w₂.length ≤ L by omega)
          fun i hi => hl.2 _ m2 i (List.mem_append_right _ hi)
    refine le_trans ?_ (ENNReal.le_tsum (v.1, a))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hs)
    rw [ite_eq_left (show R x e (v.1, a) (w₁, w₂) from ⟨m1, m2⟩)]
  have h2 : ∀ u s, (∑ x : Torus d n, ∑ e : Fin d × Bool, if R x e u s then (1 : ℝ≥0∞) else 0)
      ≤ 2 * if Pair U l u s then 1 else 0 := by
    intro u s
    by_cases h : ∃ x e, R x e u s
    swap
    · push Not at h
      rw [Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun e _ => ite_eq_right (h x e)]
      exact zero_le
    obtain ⟨x₀, e₀, hx, hy⟩ := h
    have hp : Pair U l u s := ⟨x₀, tstep x₀ e₀, hx, hy, by
      rw [hU, tstep_eq_add, add_sub_cancel_left]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have huniq : ∀ {y y' : Torus d n} {v : Vtx}, (y, v) ∈ l → (y', v) ∈ l → y = y' := by
      intro y y' v m m'
      exact (Prod.mk.inj (List.inj_on_of_nodup_map hl.1 m m' rfl)).1
    have h3 : ∀ x e, R x e u s → x = x₀ ∧ tstep x₀ e = tstep x₀ e₀ := by
      intro x e h
      have hxx := huniq h.1 hx
      subst hxx
      exact ⟨rfl, huniq h.2 hy⟩
    rw [ite_eq_left hp, mul_one, Finset.sum_eq_single x₀ (fun x _ hxx => Finset.sum_eq_zero
      fun e _ => ite_eq_right fun h => hxx (h3 x e h).1) (by simp)]
    calc (∑ e : Fin d × Bool, if R x₀ e u s then (1 : ℝ≥0∞) else 0)
        ≤ ∑ e : Fin d × Bool, if tstep x₀ e = tstep x₀ e₀ then 1 else 0 := by
          refine Finset.sum_le_sum fun e _ => ?_
          split_ifs with a b
          · exact le_rfl
          · exact absurd (h3 _ _ a).2 b
          all_goals exact zero_le
      _ ≤ 2 := by
          rw [Finset.sum_boole]
          exact_mod_cast bad_card x₀ (tstep x₀ e₀)
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun e _ => h1 x e).trans ?_
  have hswap : ∑ x : Torus d n, ∑ e : Fin d × Bool,
        ∑' u : Vtx, ∑ s ∈ pairs t L, (if R x e u s then (1 : ℝ≥0∞) else 0)
      = ∑' u : Vtx, ∑ s ∈ pairs t L, ∑ x : Torus d n, ∑ e : Fin d × Bool,
          if R x e u s then (1 : ℝ≥0∞) else 0 := by
    simp only [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine tsum_congr fun u => ?_
    rw [eq_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact Finset.sum_comm
  rw [hswap, PairSum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun u => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ => h2 u s

open scoped Classical in
lemma tsum_rec (l : List (Torus d n × Vtx)) (h : (l.map Prod.snd).Nodup) :
    ∑' u : Vtx, (if ∃ y, (y, u) ∈ l then (1 : ℝ≥0∞) else 0) = l.length := by
  have e : ∀ u : Vtx, (∃ y, (y, u) ∈ l) ↔ u ∈ (l.map Prod.snd).toFinset := by
    intro u
    simp
  rw [tsum_eq_sum (s := (l.map Prod.snd).toFinset) fun u hu => ite_eq_right fun h => hu ((e u).1 h),
    Finset.sum_congr rfl fun u hu => ite_eq_left ((e u).2 hu), Finset.sum_const,
    List.toFinset_card_of_nodup h, List.length_map, nsmul_eq_mul, mul_one]

lemma good_stateN (hR : RecordStmt) (α : Torus d n →₀ ℕ) (H : ℕ) (hH : 1 ≤ H)
    (g : ℕ → Drw d) (N : ℕ) : Good (stateN α H N g).1.acc ∧
      ∀ q, q ∈ (stateN α H N g).1.acc ↔ ∃ c ∈ (stateN α H N g).2, (c.1, c.2.1) = q := by
  obtain ⟨_, hn, ha⟩ := closed_of_record hR α H hH g N
  have hmem : ∀ q, q ∈ (stateN α H N g).1.acc
      ↔ ∃ c ∈ (stateN α H N g).2, (c.1, c.2.1) = q := by
    intro q
    rw [ha, List.mem_map]
  refine ⟨⟨?_, fun q hq => ?_⟩, hmem⟩
  · rw [ha, List.map_map]
    exact hn
  · obtain ⟨c, hc, rfl⟩ := (hmem q).1 hq
    exact (linked_stateN α H N g).slotR c hc

/-! ## The mean number of accepted vertices -/

lemma isProb_lawT {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (lawT d n lam r p) := by
  have hI : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have hA : IsProbabilityMeasure (coin r) := by
    have : coin01 r = coin r := by
      rw [coin01, min_eq_left hr.2, max_eq_right hr.1]
    rw [← this]
    infer_instance
  unfold lawT lawKV
  infer_instance

lemma Tsum_nonneg (lam r p : ℝ) (α : Torus d n →₀ ℕ) : 0 ≤ Tsum lam r p α :=
  Finset.sum_nonneg fun x _ => by
    unfold Qf Lf
    refine integral_nonneg fun κ => ?_
    simp only [Finset.prod_singleton, Finset.prod_empty, mul_one, Pi.zero_apply, ind]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

open scoped Classical in
/-- The mean number of accepted vertices is at most a constant times the mean number of visited
sites. -/
theorem acc_length_le (hE : ExploStmt) (hL : LazyStmt) (hR : RecordStmt) (H : ℕ) (hH : 1 ≤ H) :
    ∃ M : ℕ, ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
      p ∈ Set.Ico (0 : ℝ) 1 → ∀ α : Torus d n →₀ ℕ,
        ∫⁻ κ, ((explo α H κ).acc.length : ℝ≥0∞) ∂lawT d n lam r p
          ≤ ENNReal.ofReal (M * Tsum lam r p α) := by
  obtain ⟨M, hM⟩ := hE H
  refine ⟨M, fun d n lam r p hd0 hlam hr hp' α => ?_⟩
  set μ := lawT d n lam r p with hμ
  have hprob : IsProbabilityMeasure μ := isProb_lawT hd0 hlam hr
  obtain ⟨haem, _, _⟩ := explo_acc_law hE hL hR hd0 hlam hr hp' α H hH
  have hae := hM d n lam r p hd0 hlam hr hp' α
  have hused : ∀ x : Torus d n, NullMeasurableSet (visT α ∅ x) μ := by
    intro x
    have hm : NullMeasurableSet {κ | (explo α H κ).used x} μ := by
      have e : {κ | (explo α H κ).used x}
          = (fun κ => ∃ w, (x, w) ∈ (explo α H κ).acc) ⁻¹' {True} := by
        ext κ
        simp [Exp.used]
      rw [e]
      exact (haem Prop fun l => ∃ w, (x, w) ∈ l).nullMeasurable (measurableSet_singleton True)
    refine hm.congr (hae.mono fun κ hκ => ?_)
    exact propext (hκ.2.1 x)
  have hQ : ∀ x : Torus d n, Qf lam r p α {x} = μ.real (visT α ∅ x) := by
    intro x
    have : Qf lam r p α {x} = ∫ κ, (visT α ∅ x).indicator (fun _ => (1 : ℝ)) κ ∂μ := by
      unfold Qf Lf
      refine integral_congr_ae (Filter.Eventually.of_forall fun κ => ?_)
      simp [ind]
    rw [this, integral_indicator₀ (hused x)]
    simp
  have hTs : ENNReal.ofReal (M * Tsum lam r p α)
      = M * ∑ x : Torus d n, μ (visT α ∅ x) := by
    unfold Tsum
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun x _ => by rw [hQ]; exact measureReal_nonneg]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hQ, ofReal_measureReal]
  rw [hTs]
  have hpt : ∀ᵐ κ ∂μ, ((explo α H κ).acc.length : ℝ≥0∞)
      ≤ M * ∑ x : Torus d n, (visT α ∅ x).indicator 1 κ := by
    refine hae.mono fun κ hκ => ?_
    have hsum : (explo α H κ).acc.length
        = ∑ x : Torus d n, ((explo α H κ).acc.filter fun q => decide (q.1 = x)).length := by
      generalize (explo α H κ).acc = l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.filter_cons, List.length_cons, decide_eq_true_eq]
        rw [ih, show (∑ x : Torus d n, (if a.1 = x
            then a :: l.filter fun q => decide (q.1 = x)
            else l.filter fun q => decide (q.1 = x)).length)
          = ∑ x : Torus d n, ((l.filter fun q => decide (q.1 = x)).length
            + if a.1 = x then 1 else 0) from Finset.sum_congr rfl fun x _ => by
              split_ifs <;> simp, Finset.sum_add_distrib]
        simp
    rw [hsum, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : κ ∈ visT α ∅ x
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      exact_mod_cast hκ.2.2.2 x
    · have h0 : ((explo α H κ).acc.filter fun q => decide (q.1 = x)) = [] := by
        refine List.filter_eq_nil_iff.2 fun a ha e => hx ((hκ.2.1 x).1 ⟨a.2, ?_⟩)
        rw [decide_eq_true_eq] at e
        rw [← e]
        exact ha
      rw [h0]
      simp
  refine (lintegral_mono_ae hpt).trans_eq ?_
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top M)]
  congr 1
  refine (lintegral_finsetSum' Finset.univ fun x _ => ?_).trans
    (Finset.sum_congr rfl fun x _ => lintegral_indicator_one₀ (hused x))
  exact aemeasurable_const.indicator₀ (hused x)

/-! ## Pairs of vertices below a common ancestor -/

open scoped Classical in
/-- The mean number of pairs of accepted vertices at the ends of two diverging words, with sites
differing by an element of `U`: the walk bound `h₀` times the number of words times the mean number
of accepted vertices. -/
theorem pairSum_le (hE : ExploStmt) (hL : LazyStmt) (hR : RecordStmt) {lam r p : ℝ}
    (hd0 : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp' : p ∈ Set.Ico (0 : ℝ) 1)
    (α : Torus d n →₀ ℕ) (H : ℕ) (hH : 1 ≤ H) (M : ℕ)
    (hM : ∫⁻ κ, ((explo α H κ).acc.length : ℝ≥0∞) ∂lawT d n lam r p
      ≤ ENNReal.ofReal (M * Tsum lam r p α))
    (U : Finset (Torus d n)) (S : Finset (List ℕ × List ℕ)) (hS : ∀ s ∈ S, Fork s.1 s.2)
    (h₀ : ℝ≥0∞)
    (hwalk : ∀ s ∈ S, ENNReal.ofReal (hT U (s.1.length + s.2.length) 0) ≤ h₀) :
    ∫⁻ κ, PairSum U S (explo α H κ).acc ∂lawT d n lam r p
      ≤ S.card * h₀ * ENNReal.ofReal (M * Tsum lam r p α) := by
  set ν := drwLaw d lam r p with hν
  set B : ℝ≥0∞ := S.card * h₀ * ENNReal.ofReal (M * Tsum lam r p α) with hB
  have hPhiN : ∀ N, ∫⁻ g, PairSum U S (stateN α H N g).1.acc ∂ν ≤ B := by
    intro N
    have hm : ∀ (u : Vtx) (s : List ℕ × List ℕ),
        MeasurableSet {g : ℕ → Drw d | Pair U (stateN α H N g).1.acc u s} := fun u s =>
      measurableSet_setOfPred.2 (measurable_stateN α H N fun P => Pair U P.1.acc u s)
    have hm' : ∀ u : Vtx, MeasurableSet {g : ℕ → Drw d | ∃ y, (y, u) ∈ (stateN α H N g).1.acc} :=
      fun u => measurableSet_setOfPred.2
        (measurable_stateN α H N fun P => ∃ y, (y, u) ∈ P.1.acc)
    have hone : ∀ (P : (ℕ → Drw d) → Prop), MeasurableSet {g | P g} →
        ∫⁻ g, (if P g then (1 : ℝ≥0∞) else 0) ∂ν = ν {g | P g} := by
      intro P hP
      rw [← lintegral_indicator_one hP]
      exact lintegral_congr fun g => by simp [Set.indicator_apply]
    have hmi : ∀ (P : (ℕ → Drw d) → Prop), MeasurableSet {g | P g} →
        Measurable fun g => if P g then (1 : ℝ≥0∞) else 0 := fun P hP =>
      Measurable.ite hP measurable_const measurable_const
    have hpair : ∀ (u : Vtx), ∀ s ∈ S, ν {g | Pair U (stateN α H N g).1.acc u s}
        ≤ h₀ * ν {g | ∃ y, (y, u) ∈ (stateN α H N g).1.acc} := by
      intro u s hs
      have h := path_bound hR (p := p) hd0 hlam hr α H hH U u.1 u.2 s.1 s.2 (hS s hs) N
      have e1 : {g : ℕ → Drw d | Pair U (stateN α H N g).1.acc u s}
          = {g | ∃ c₁ ∈ (stateN α H N g).2, ∃ c₂ ∈ (stateN α H N g).2,
              c₁.2.1 = (u.1, u.2 ++ s.1) ∧ c₂.2.1 = (u.1, u.2 ++ s.2) ∧ c₂.1 - c₁.1 ∈ U} := by
        ext g
        have hmem := (good_stateN hR α H hH g N).2
        constructor
        · rintro ⟨y₁, y₂, m1, m2, hu⟩
          obtain ⟨c₁, h1, e1⟩ := (hmem _).1 m1
          obtain ⟨c₂, h2, e2⟩ := (hmem _).1 m2
          obtain ⟨a1, a2⟩ := Prod.mk.inj e1
          obtain ⟨b1, b2⟩ := Prod.mk.inj e2
          exact ⟨c₁, h1, c₂, h2, a2, b2, by rw [a1, b1]; exact hu⟩
        · rintro ⟨c₁, h1, c₂, h2, e1, e2, hu⟩
          exact ⟨c₁.1, c₂.1, (hmem _).2 ⟨c₁, h1, by rw [e1]⟩,
            (hmem _).2 ⟨c₂, h2, by rw [e2]⟩, hu⟩
      have e2 : {g : ℕ → Drw d | ∃ y, (y, u) ∈ (stateN α H N g).1.acc}
          = {g | ∃ c ∈ (stateN α H N g).2, c.2.1 = (u.1, u.2)} := by
        ext g
        have hmem := (good_stateN hR α H hH g N).2
        constructor
        · rintro ⟨y, m⟩
          obtain ⟨c, hc, e⟩ := (hmem _).1 m
          exact ⟨c, hc, (Prod.mk.inj e).2⟩
        · rintro ⟨c, hc, e⟩
          exact ⟨c.1, (hmem _).2 ⟨c, hc, by rw [e]⟩⟩
      rw [e1, e2]
      exact h.trans (mul_le_mul_left (hwalk s hs) _)
    have hlen' : ∑' u : Vtx, ν {g | ∃ y, (y, u) ∈ (stateN α H N g).1.acc}
        ≤ ENNReal.ofReal (M * Tsum lam r p α) := by
      have e : ∑' u : Vtx, ν {g | ∃ y, (y, u) ∈ (stateN α H N g).1.acc}
          = ∫⁻ g, ((stateN α H N g).1.acc.length : ℝ≥0∞) ∂ν := by
        rw [← tsum_congr fun u => hone _ (hm' u),
          ← lintegral_tsum fun u => (hmi _ (hm' u)).aemeasurable]
        refine lintegral_congr fun g => ?_
        convert tsum_rec _ (good_stateN hR α H hH g N).1.1
      rw [e]
      exact (drive_len_le hE hL hR hd0 hlam hr hp' α H hH N).trans hM
    unfold PairSum
    rw [lintegral_tsum fun u => (Finset.measurable_sum S fun s _ => hmi _ (hm u s)).aemeasurable]
    refine le_trans (ENNReal.tsum_le_tsum (g := fun u => S.card * h₀
      * ν {g | ∃ y, (y, u) ∈ (stateN α H N g).1.acc}) fun u => ?_) ?_
    · rw [lintegral_finsetSum S fun s _ => hmi _ (hm u s), mul_assoc, ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun s hs => ?_
      rw [hone _ (hm u s)]
      exact hpair u s hs
    · rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right hlen' _
  exact explo_le_of_drive hE hL hR hd0 hlam hr hp' α H hH (PairSum U S) B hPhiN

/-- Every accepted vertex has its own address and slots `0` or `1`, almost surely. -/
lemma ae_good (hE : ExploStmt) (hL : LazyStmt) (hR : RecordStmt) {lam r p : ℝ}
    (hd0 : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp' : p ∈ Set.Ico (0 : ℝ) 1)
    (α : Torus d n →₀ ℕ) (H : ℕ) (hH : 1 ≤ H) :
    ∀ᵐ κ ∂lawT d n lam r p, Good (explo α H κ).acc := by
  classical
  set μ := lawT d n lam r p with hμ
  obtain ⟨haem, _, _⟩ := explo_acc_law hE hL hR hd0 hlam hr hp' α H hH
  have h0 : ∫⁻ κ, (if Good (explo α H κ).acc then (0 : ℝ≥0∞) else 1) ∂μ ≤ 0 := by
    refine explo_le_of_drive hE hL hR hd0 hlam hr hp' α H hH
      (fun l => if Good l then 0 else 1) 0 fun N => ?_
    have : ∀ g, Good (stateN α H N g).1.acc := fun g => (good_stateN hR α H hH g N).1
    simp [this]
  have h1 := (lintegral_eq_zero_iff' (haem ℝ≥0∞ fun l => if Good l then 0 else 1)).1
    (le_antisymm h0 zero_le)
  refine h1.mono fun κ hκ => ?_
  by_contra hc
  simp [hc] at hκ

/-! ## The sum behind `Q_ℓ(k)` -/

open scoped Classical in
/-- The sum inside `Q_ℓ(k)`, as a function of the accepted vertices. -/
noncomputable def farSum (ℓ k : ℕ) (l : List (Torus d n × Vtx)) : ℝ :=
  ∑ x : Torus d n, ∑ y : Torus d n, (walkT d n ^ ℓ) x y * (if farL l k x y then 1 else 0)

lemma Qfar_eq (lam r p : ℝ) (α : Torus d n →₀ ℕ) (H ℓ k : ℕ) :
    Qfar lam r p α H ℓ k = ∫ κ, farSum ℓ k (explo α H κ).acc ∂lawT d n lam r p := by
  classical
  unfold Qfar farSum
  refine integral_congr_ae (Filter.Eventually.of_forall fun κ => ?_)
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1

lemma walkT_pow_nonneg (ℓ : ℕ) (x y : Torus d n) : 0 ≤ (walkT d n ^ ℓ) x y :=
  walk_nonneg x y ℓ

lemma farSum_nonneg (ℓ k : ℕ) (l : List (Torus d n × Vtx)) : 0 ≤ farSum ℓ k l :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (walkT_pow_nonneg ℓ x y) (by split_ifs <;> norm_num)

lemma integrable_farSum (hE : ExploStmt) (hL : LazyStmt) (hR : RecordStmt) {lam r p : ℝ}
    (hd0 : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp' : p ∈ Set.Ico (0 : ℝ) 1)
    (α : Torus d n →₀ ℕ) (H : ℕ) (hH : 1 ≤ H) (ℓ k : ℕ) :
    Integrable (fun κ => farSum ℓ k (explo α H κ).acc) (lawT d n lam r p) := by
  classical
  have := isProb_lawT (n := n) (p := p) hd0 hlam hr
  obtain ⟨haem, _, _⟩ := explo_acc_law hE hL hR hd0 hlam hr hp' α H hH
  refine Integrable.of_bound (haem ℝ (farSum ℓ k)).aestronglyMeasurable
    (∑ x : Torus d n, ∑ y : Torus d n, (walkT d n ^ ℓ) x y)
    (Filter.Eventually.of_forall fun κ => ?_)
  rw [Real.norm_of_nonneg (farSum_nonneg _ _ _)]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  refine mul_le_of_le_one_right (walkT_pow_nonneg ℓ x y) ?_
  split_ifs <;> norm_num

end ArwHighDim.Seeded.Lower.LowerCut
