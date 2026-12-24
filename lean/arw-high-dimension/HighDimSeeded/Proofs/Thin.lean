/-
Thinning: what some strategy achieves at a density, some strategy achieves at every larger one.

At the larger density `r` the strategy runs the given one on thinned marks: an extra coin keeps a
proposed old bit with probability `r' / r`. The thinned run emits a sub-list of the arrivals of the
real run; the other arrivals stay pending for ever. So every site visited by the thinned run is
visited by the real one. A strategy reads only the marks, so the extra coins are fixed at a good
value, by averaging.
-/
import HighDimSeeded.UpperPieces
import HighDimSeeded.Proofs.AdaptiveRead

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace Thin

variable {d : ℕ}

/-! ## The marked arrivals -/

/-- The sites of the marked arrivals. -/
def marked (p : List (Site d × Bool)) : List (Site d) := (p.filter (·.2)).map (·.1)

/-- The index of the `i`-th marked arrival. -/
def idx : List (Site d × Bool) → ℕ → Option ℕ
  | [], _ => none
  | (_, false) :: p, i => (idx p i).map Nat.succ
  | (_, true) :: _, 0 => some 0
  | (_, true) :: p, i + 1 => (idx p i).map Nat.succ

lemma marked_nil : marked ([] : List (Site d × Bool)) = [] := rfl

lemma marked_false (y : Site d) (p : List (Site d × Bool)) :
    marked ((y, false) :: p) = marked p := by
  simp [marked]

lemma marked_true (y : Site d) (p : List (Site d × Bool)) :
    marked ((y, true) :: p) = y :: marked p := by
  simp [marked]

lemma marked_append (p q : List (Site d × Bool)) : marked (p ++ q) = marked p ++ marked q := by
  simp [marked]

lemma idx_none (p : List (Site d × Bool)) : ∀ i, (marked p).length ≤ i → idx p i = none := by
  induction p with
  | nil => intro i _; rfl
  | cons z p ih =>
    obtain ⟨y, t⟩ := z
    intro i hi
    cases t
    · rw [marked_false] at hi
      simp [idx, ih i hi]
    · rw [marked_true, List.length_cons] at hi
      obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      simp [idx, ih i (by omega)]

lemma idx_some (p : List (Site d × Bool)) : ∀ i (hi : i < (marked p).length),
    ∃ j, ∃ hj : j < p.length, idx p i = some j ∧ p[j].1 = (marked p)[i] ∧
      marked (p.eraseIdx j) = (marked p).eraseIdx i := by
  induction p with
  | nil => intro i hi; exact absurd hi (by simp [marked_nil])
  | cons z p ih =>
    obtain ⟨y, t⟩ := z
    intro i hi
    cases t
    · have hi' : i < (marked p).length := by rwa [marked_false] at hi
      obtain ⟨j, hj, h1, h2, h3⟩ := ih i hi'
      refine ⟨j + 1, Nat.succ_lt_succ hj, by simp [idx, h1], ?_, ?_⟩
      · simp only [List.getElem_cons_succ, marked_false]
        exact h2
      · rw [List.eraseIdx_cons_succ, marked_false, marked_false, h3]
    · rcases i with _ | i
      · refine ⟨0, Nat.succ_pos _, rfl, ?_, ?_⟩
        · simp [marked_true]
        · simp [marked_true]
      · have hi' : i < (marked p).length := by
          rw [marked_true, List.length_cons] at hi
          omega
        obtain ⟨j, hj, h1, h2, h3⟩ := ih i hi'
        refine ⟨j + 1, Nat.succ_lt_succ hj, by simp [idx, h1], ?_, ?_⟩
        · simp only [List.getElem_cons_succ, marked_true]
          exact h2
        · rw [List.eraseIdx_cons_succ, marked_true, marked_true, List.eraseIdx_cons_succ, h3]

lemma map_fst_eraseIdx (p : List (Site d × Bool)) :
    ∀ j, (p.eraseIdx j).map Prod.fst = (p.map Prod.fst).eraseIdx j := by
  induction p with
  | nil => intro j; rfl
  | cons z p ih =>
    intro j
    rcases j with _ | j
    · rfl
    · simp [ih j]

/-! ## The two runs -/

/-- The mark with the proposed old bit kept only if the extra coin `t` is `true`. -/
def thin (m : XMark d) (t : Bool) : XMark d := (m.1, m.2.1, m.2.2.1, m.2.2.2 && t)

/-- The thinned marks so far, the state of the thinned run, and the pending arrivals of the real
run, those of the thinned run marked. -/
structure C (d : ℕ) where
  hist : List (XMark d)
  v : XState d
  p : List (Site d × Bool)

/-- The pending arrivals of the real run after one more mark. -/
def next (σ : Strategy d) (c : C d) (m : XMark d) (t : Bool) : List (Site d × Bool) :=
  match σ c.hist with
  | none => c.p
  | some i =>
    match idx c.p i with
    | none => c.p
    | some j =>
      if h : j < c.p.length then
        let y := c.p[j].1
        let a := (c.v.bits y).getD m.2.2.2
        let a' := (c.v.bits y).getD (m.2.2.2 && t)
        let b := m.2.2.1
        c.p.eraseIdx j ++ (if b && !a then [] else [(y + m.1, !(b && !a'))])
          ++ (if a && !b then [(y + m.2.1, a' && !b)] else [])
      else c.p

def cstep (σ : Strategy d) (θ : ℕ → Bool) (c : C d) (m : XMark d) : C d :=
  ⟨c.hist ++ [thin m (θ c.hist.length)],
    xstep c.v (σ c.hist) (thin m (θ c.hist.length)), next σ c m (θ c.hist.length)⟩

def cst (σ : Strategy d) (θ : ℕ → Bool) (s : XState d) (l : List (XMark d)) : C d :=
  l.foldl (cstep σ θ) ⟨[], s, s.pending.map (·, true)⟩

/-- The strategy of the real run, for fixed extra coins. -/
def σ' (σ : Strategy d) (θ : ℕ → Bool) (s : XState d) : Strategy d := fun l =>
  match σ (cst σ θ s l).hist with
  | none => none
  | some i => idx (cst σ θ s l).p i

/-- The thinned marks. -/
def V (ω : ℕ → XMark d) (θ : ℕ → Bool) : ℕ → XMark d := fun n => thin (ω n) (θ n)

lemma cst_snoc (σ : Strategy d) (θ : ℕ → Bool) (s : XState d) (ω : ℕ → XMark d) (k : ℕ) :
    cst σ θ s ((List.range (k + 1)).map ω)
      = cstep σ θ (cst σ θ s ((List.range k).map ω)) (ω k) := by
  simp [cst, List.range_succ, List.foldl_append]

structure Inv (σ : Strategy d) (θ : ℕ → Bool) (s : XState d) (ω : ℕ → XMark d) (k : ℕ) : Prop where
  hist : (cst σ θ s ((List.range k).map ω)).hist = (List.range k).map (V ω θ)
  virt : (cst σ θ s ((List.range k).map ω)).v = xrun s σ (V ω θ) k
  pend : (xrun s (σ' σ θ s) ω k).pending
    = (cst σ θ s ((List.range k).map ω)).p.map Prod.fst
  bits : (xrun s (σ' σ θ s) ω k).bits = (cst σ θ s ((List.range k).map ω)).v.bits
  sub : (cst σ θ s ((List.range k).map ω)).v.pending
    = marked (cst σ θ s ((List.range k).map ω)).p

lemma inv (σ : Strategy d) (θ : ℕ → Bool) (s : XState d) (ω : ℕ → XMark d) (k : ℕ) :
    Inv σ θ s ω k := by
  induction k with
  | zero =>
    refine ⟨rfl, rfl, ?_, rfl, ?_⟩
    · simp [xrun, cst, Function.comp_def]
    · simp [cst, marked, List.filter_map, Function.comp_def]
  | succ k ih =>
    obtain ⟨hh, hv, hp, hb, hs⟩ := ih
    set c := cst σ θ s ((List.range k).map ω) with hc
    set w := xrun s (σ' σ θ s) ω k with hw
    have hlen : c.hist.length = k := by rw [hh]; simp
    have hsucc : cst σ θ s ((List.range (k + 1)).map ω) = cstep σ θ c (ω k) := cst_snoc σ θ s ω k
    have hmark : thin (ω k) (θ c.hist.length) = V ω θ k := by rw [hlen]; rfl
    have hreal : xrun s (σ' σ θ s) ω (k + 1)
        = xstep w (σ' σ θ s ((List.range k).map ω)) (ω k) := rfl
    have hσ' : σ' σ θ s ((List.range k).map ω)
        = match σ c.hist with
          | none => none
          | some i => idx c.p i := rfl
    have hhist : (cstep σ θ c (ω k)).hist = (List.range (k + 1)).map (V ω θ) := by
      show c.hist ++ [thin (ω k) (θ c.hist.length)] = _
      rw [hmark, hh, List.range_succ, List.map_append]
      rfl
    have hvirt : (cstep σ θ c (ω k)).v = xrun s σ (V ω θ) (k + 1) := by
      show xstep c.v (σ c.hist) (thin (ω k) (θ c.hist.length)) = _
      rw [hmark, xrun, ← hh, ← hv]
    -- it remains to compare the two steps
    suffices h : (xstep w (σ' σ θ s ((List.range k).map ω)) (ω k)).pending
          = (cstep σ θ c (ω k)).p.map Prod.fst
        ∧ (xstep w (σ' σ θ s ((List.range k).map ω)) (ω k)).bits = (cstep σ θ c (ω k)).v.bits
        ∧ (cstep σ θ c (ω k)).v.pending = marked (cstep σ θ c (ω k)).p by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hsucc]; exact hhist
      · rw [hsucc]; exact hvirt
      · rw [hsucc, hreal]; exact h.1
      · rw [hsucc, hreal]; exact h.2.1
      · rw [hsucc]; exact h.2.2
    show _ = (next σ c (ω k) (θ c.hist.length)).map Prod.fst
      ∧ _ = (xstep c.v (σ c.hist) (thin (ω k) (θ c.hist.length))).bits
      ∧ (xstep c.v (σ c.hist) (thin (ω k) (θ c.hist.length))).pending
        = marked (next σ c (ω k) (θ c.hist.length))
    generalize θ c.hist.length = t
    rw [hσ']
    unfold next
    rcases σ c.hist with _ | i
    · exact ⟨hp, hb, hs⟩
    by_cases hi : i < c.v.pending.length
    swap
    · have hn : idx c.p i = none := idx_none _ _ (by rw [← hs]; exact not_lt.1 hi)
      have hx : xstep c.v (some i) (thin (ω k) t) = c.v := by simp [xstep, hi]
      simp only [hn, hx]
      exact ⟨hp, hb, hs⟩
    have hi' : i < (marked c.p).length := hs ▸ hi
    obtain ⟨j, hj, hidx, hy, he⟩ := idx_some c.p i hi'
    have hjw : j < w.pending.length := by rw [hp, List.length_map]; exact hj
    have hyw : w.pending[j] = c.p[j].1 := by simp [hp]
    have hyv : c.v.pending[i] = c.p[j].1 := by
      rw [hy]
      simp only [hs]
    have ha : (c.v.bits c.p[j].1).getD ((ω k).2.2.2 && t) = true →
        (c.v.bits c.p[j].1).getD (ω k).2.2.2 = true := by
      cases c.v.bits c.p[j].1 with
      | none => simp +contextual
      | some x => exact id
    simp only [hidx, dite_eq_left hj, xstep, thin, dite_eq_left hjw, dite_eq_left hi, hyw, hyv,
      hb]
    refine ⟨?_, trivial, ?_⟩
    · rw [hp, List.map_append, List.map_append, map_fst_eraseIdx]
      congr 1
      · congr 1
        split <;> rfl
      · split <;> rfl
    · rw [hs, marked_append, marked_append, he]
      generalize (c.v.bits c.p[j].1).getD ((ω k).2.2.2 && t) = a' at ha ⊢
      generalize (c.v.bits c.p[j].1).getD (ω k).2.2.2 = a at ha ⊢
      generalize (ω k).2.2.1 = b
      congr 1
      · congr 1
        cases a <;> cases a' <;> cases b <;> simp_all [marked]
      · cases a <;> cases a' <;> cases b <;> simp_all [marked]

/-- Survival of the thinned run implies survival of the real one. -/
lemma survives_of_thinned (σ : Strategy d) (θ : ℕ → Bool) (s : XState d) (ω : ℕ → XMark d)
    (h : XSurvives s σ (V ω θ)) : XSurvives s (σ' σ θ s) ω := by
  intro n
  obtain ⟨k, hk⟩ := h n
  refine ⟨k, hk.trans (Set.encard_le_encard ?_)⟩
  have I := inv σ θ s ω k
  rintro x (hx | hx)
  · left
    rw [I.bits, I.virt]
    exact hx
  · right
    rw [← I.virt, I.sub] at hx
    rw [I.pend]
    exact (List.filter_sublist.map Prod.fst).subset hx

/-! ## Measurability -/

lemma xrun_congr (s : XState d) (σ : Strategy d) {ξ ξ' : ℕ → XMark d} (k : ℕ)
    (h : ∀ i < k, ξ i = ξ' i) : xrun s σ ξ k = xrun s σ ξ' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hmap : (List.range k).map ξ = (List.range k).map ξ' :=
      List.map_congr_left fun i hi => h i ((List.mem_range.1 hi).trans (Nat.lt_succ_self k))
    rw [xrun, xrun, ih fun i hi => h i (hi.trans (Nat.lt_succ_self k)), hmap,
      h k (Nat.lt_succ_self k)]

lemma measurableSet_xrun (s : XState d) (σ : Strategy d) (k : ℕ) (Q : XState d → Prop) :
    MeasurableSet {ξ : ℕ → XMark d | Q (xrun s σ ξ k)} := by
  let F : (ℕ → XMark d) → (Fin k → XMark d) := fun ξ i => ξ i.val
  have hF : Measurable F := by fun_prop
  have : {ξ : ℕ → XMark d | Q (xrun s σ ξ k)}
      = F ⁻¹' (F '' {ξ : ℕ → XMark d | Q (xrun s σ ξ k)}) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro ξ ⟨ξ', h', he⟩
    have : xrun s σ ξ' k = xrun s σ ξ k :=
      xrun_congr s σ k fun i hi => congrFun he ⟨i, hi⟩
    show Q (xrun s σ ξ k)
    rw [← this]
    exact h'
  rw [this]
  exact hF (Set.to_countable _).measurableSet

lemma measurableSet_survives (s : XState d) (σ : Strategy d) :
    MeasurableSet {ξ : ℕ → XMark d | XSurvives s σ ξ} := by
  unfold XSurvives
  simp only [Set.ofPred_forall, Set.ofPred_exists]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k =>
    measurableSet_xrun s σ k fun x => (n : ℕ∞) ≤ (xvisited x).encard

/-! ## The law of the thinned marks -/

/-- The law of one mark of the exploration. -/
noncomputable def xm (d : ℕ) (lam r : ℝ) : Measure (XMark d) :=
  (stepLaw d).prod ((stepLaw d).prod ((coin01 (sOf lam)).prod (coin01 r)))

instance (d : ℕ) (lam r : ℝ) : IsProbabilityMeasure (xm d lam r) := by
  unfold xm; infer_instance

lemma coin01_true {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : coin01 x {true} = ENNReal.ofReal x := by
  unfold coin01 coin
  rw [min_eq_left hx.2, max_eq_right hx.1]
  simp

lemma and_preserving {r r' q : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hr' : r' ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (h : r * q = r') :
    MeasurePreserving (fun p : Bool × Bool => p.1 && p.2) ((coin01 r).prod (coin01 q))
      (coin01 r') := by
  have hm : Measurable fun p : Bool × Bool => p.1 && p.2 := measurable_of_countable _
  refine ⟨hm, ?_⟩
  have : IsProbabilityMeasure (((coin01 r).prod (coin01 q)).map fun p => p.1 && p.2) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have htrue : ((coin01 r).prod (coin01 q)).map (fun p => p.1 && p.2) {true}
      = coin01 r' {true} := by
    have hpre : (fun p : Bool × Bool => p.1 && p.2) ⁻¹' {true} = {true} ×ˢ {true} := by
      ext ⟨a, b⟩
      simp
    rw [Measure.map_apply hm (measurableSet_singleton _), hpre, Measure.prod_prod,
      coin01_true hr, coin01_true hq, coin01_true hr', ← ENNReal.ofReal_mul hr.1, h]
  refine Measure.ext_of_singleton fun b => ?_
  cases b
  · have hc : ({false} : Set Bool) = {true}ᶜ := by
      ext b
      cases b <;> simp
    rw [hc, prob_compl_eq_one_sub (measurableSet_singleton _),
      prob_compl_eq_one_sub (measurableSet_singleton _), htrue]
  · exact htrue

lemma thin_preserving (lam : ℝ) {r r' q : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hr' : r' ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (h : r * q = r') :
    MeasurePreserving (fun p : XMark d × Bool => thin p.1 p.2) ((xm d lam r).prod (coin01 q))
      (xm d lam r') := by
  set A := stepLaw d with hA
  set C := coin01 (sOf lam) with hC
  have h1 := measurePreserving_prodAssoc A (A.prod (C.prod (coin01 r))) (coin01 q)
  have h2 := (MeasurePreserving.id A).prod
    (measurePreserving_prodAssoc A (C.prod (coin01 r)) (coin01 q))
  have h3 := (MeasurePreserving.id A).prod ((MeasurePreserving.id A).prod
    (measurePreserving_prodAssoc C (coin01 r) (coin01 q)))
  have h4 := (MeasurePreserving.id A).prod ((MeasurePreserving.id A).prod
    ((MeasurePreserving.id C).prod (and_preserving hr hr' hq h)))
  exact h4.comp (h3.comp (h2.comp h1))

lemma prefix_preserving {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (N : ℕ) : MeasurePreserving (fun (x : ℕ → α) (i : Fin N) => x i.val)
      (Measure.infinitePi fun _ : ℕ => μ) (Measure.pi fun _ : Fin N => μ) := by
  have hm : Measurable fun (x : ℕ → α) (i : Fin N) => x i.val := by fun_prop
  refine ⟨hm, (Measure.pi_eq fun t ht => ?_).symm⟩
  set t' : ℕ → Set α := fun n => if h : n < N then t ⟨n, h⟩ else Set.univ with ht'
  have htt : ∀ i : Fin N, t' i.val = t i := fun i => by simp [ht', i.isLt]
  have hset : (fun (x : ℕ → α) (i : Fin N) => x i.val) ⁻¹' Set.pi Set.univ t
      = Set.pi (Finset.range N : Set ℕ) t' := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_range,
      Set.mem_Iio]
    constructor
    · intro hx n hn
      simpa [ht', hn] using hx ⟨n, hn⟩
    · intro hx i
      rw [← htt i]
      exact hx i.val i.isLt
  have ht'm : ∀ n, MeasurableSet (t' n) := fun n => by
    simp only [ht']
    split
    · exact ht _
    · exact MeasurableSet.univ
  rw [Measure.map_apply hm (MeasurableSet.univ_pi ht), hset,
    Measure.infinitePi_pi _ fun n _ => ht'm n, ← Fin.prod_univ_eq_prod_range (fun n => μ (t' n)) N]
  exact Finset.prod_congr rfl fun i _ => by rw [htt]

lemma law_V (lam : ℝ) {r r' q : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hr' : r' ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (h : r * q = r') :
    MeasurePreserving (fun z : (ℕ → XMark d) × (ℕ → Bool) => V z.1 z.2)
      ((xLaw d lam r).prod (Measure.infinitePi fun _ : ℕ => coin01 q)) (xLaw d lam r') := by
  have hm : Measurable fun z : (ℕ → XMark d) × (ℕ → Bool) => V z.1 z.2 := by
    refine Measurable.of_eval fun n => ?_
    have hn : Measurable fun z : (ℕ → XMark d) × (ℕ → Bool) => (z.1 n, z.2 n) := by fun_prop
    exact (measurable_of_countable fun p : XMark d × Bool => thin p.1 p.2).comp hn
  refine ⟨hm, ?_⟩
  show _ = Measure.infinitePi fun _ : ℕ => xm d lam r'
  have hx : xLaw d lam r = Measure.infinitePi fun _ : ℕ => xm d lam r := rfl
  refine eq_infinitePi_of_prefix (xm d lam r') _ fun N => ?_
  have h1 := (prefix_preserving (xm d lam r) N).prod (prefix_preserving (coin01 q) N)
  have h2 := (measurePreserving_arrowProdEquivProdArrow (XMark d) Bool (Fin N)
    (fun _ => xm d lam r) (fun _ => coin01 q)).symm
  have h3 := measurePreserving_pi (fun _ : Fin N => (xm d lam r).prod (coin01 q))
    (fun _ : Fin N => xm d lam r') fun _ => thin_preserving lam hr hr' hq h
  have h4 := h3.comp (h2.comp h1)
  have hr1 : Measurable fun (x : ℕ → XMark d) (i : Fin N) => x i.val := by fun_prop
  rw [Measure.map_map hr1 hm, hx]
  exact h4.map_eq

end Thin

open Thin in
theorem ThinStmt_holds : ThinStmt := by
  intro d lam r' r σ s _ _ hr'0 hle hr1
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr'0.trans hle, hr1⟩
  have hr' : r' ∈ Set.Icc (0 : ℝ) 1 := ⟨hr'0, hle.trans hr1⟩
  -- the probability of keeping a proposed old bit; `0` if `r = 0`
  have hq : r' / r ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hr'0 hr.1, div_le_one_of_le₀ hle hr.1⟩
  have hrq : r * (r' / r) = r' := by
    rcases eq_or_ne r 0 with h | h
    · have : r' = 0 := le_antisymm (h ▸ hle) hr'0
      simp [h, this]
    · exact mul_div_cancel₀ r' h
  set Θ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => coin01 (r' / r) with hΘ
  have hP : ∀ x : ℝ, IsProbabilityMeasure (xLaw d lam x) := fun x => by
    show IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => xm d lam x)
    infer_instance
  have := hP r
  have := hP r'
  have hV := law_V (d := d) lam hr hr' hq hrq
  set S := {ξ : ℕ → XMark d | XSurvives s σ ξ} with hS
  have hSm : MeasurableSet S := measurableSet_survives s σ
  have hpre := hSm.preimage hV.measurable
  have hint : xLaw d lam r' S
      = ∫⁻ θ, xLaw d lam r ((fun ω => (ω, θ)) ⁻¹'
          ((fun z : (ℕ → XMark d) × (ℕ → Bool) => V z.1 z.2) ⁻¹' S)) ∂Θ := by
    rw [← hV.measure_preimage hSm.nullMeasurableSet, Measure.prod_apply_symm hpre]
  have hfin : ∫⁻ θ, xLaw d lam r ((fun ω => (ω, θ)) ⁻¹'
      ((fun z : (ℕ → XMark d) × (ℕ → Bool) => V z.1 z.2) ⁻¹' S)) ∂Θ ≠ ⊤ := by
    rw [← hint]
    exact measure_ne_top _ _
  obtain ⟨θ, hθ⟩ := exists_lintegral_le hfin
  refine ⟨σ' σ θ s, ?_⟩
  unfold Measure.real
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [hint]
  exact hθ.trans (measure_mono fun ω hω => survives_of_thinned σ θ s ω hω)

end ArwHighDim.Seeded
