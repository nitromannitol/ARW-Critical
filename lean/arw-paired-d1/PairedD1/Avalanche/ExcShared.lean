/-
Walks made before the avalanche, used by `ExceptionPiece` and `BackPiece`: `t` walks from `v - 1`
use fresh directions of the sites of `[a, v - 1]`, their exits and departures balance, the unused
directions are fresh and independent of them, and a vector of departures read after theirs adds up.
-/
import PairedD1.Avalanche.Statements

open MeasureTheory ArwStacks ArwPoint
open scoped Topology ENNReal Classical

namespace ArwPaired.Xc

open ArwPaired.Av

instance fair_prob : IsProbabilityMeasure fair := by unfold fair; infer_instance

/-! ### Splicing two independent families of lists -/

theorem splice_meas (a : ℤ) : Measurable (fun p : Lists × Lists => splice a p.1 p.2) := by
  refine Measurable.of_eval fun y => ?_
  unfold splice
  split
  · exact (measurable_pi_apply y).comp measurable_fst
  · exact (measurable_pi_apply y).comp measurable_snd

theorem splice_law (a : ℤ) :
    Measure.map (fun p : Lists × Lists => splice a p.1 p.2) (fair.prod fair) = fair := by
  have hm := splice_meas a
  unfold fair
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hpre : (fun p : Lists × Lists => splice a p.1 p.2) ⁻¹' (Set.pi s t)
      = (Set.pi (s.filter (· < a) : Set ℤ) t) ×ˢ (Set.pi (s.filter (¬ · < a) : Set ℤ) t) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.coe_filter, Set.mem_ofPred_eq,
      Finset.mem_coe, splice]
    constructor
    · intro h
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · have := h y hy.1
        rwa [ite_eq_left hy.2] at this
      · have := h y hy.1
        rwa [ite_eq_right hy.2] at this
    · intro h y hy
      split_ifs with hya
      · exact h.1 y ⟨hy, hya⟩
      · exact h.2 y ⟨hy, hya⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun y _ => ht y), hpre,
    Measure.prod_prod, Measure.infinitePi_pi _ fun y _ => ht y,
    Measure.infinitePi_pi _ fun y _ => ht y, Finset.prod_filter_mul_prod_filter_not]

/-- Two events read on the two sides of `a` are independent. -/
theorem fair_indep (a : ℤ) (G P : Set Lists) (hG : MeasurableSet G) (hP : MeasurableSet P)
    (hGa : ∀ r r' : Lists, (∀ y, y < a → r y = r' y) → (r ∈ G ↔ r' ∈ G))
    (hPa : ∀ r r' : Lists, (∀ y, a ≤ y → r y = r' y) → (r ∈ P ↔ r' ∈ P)) :
    fair (G ∩ P) = fair G * fair P := by
  have hpre : (fun p : Lists × Lists => splice a p.1 p.2) ⁻¹' (G ∩ P) = G ×ˢ P := by
    ext p
    have h1 : splice a p.1 p.2 ∈ G ↔ p.1 ∈ G :=
      hGa _ _ fun y hy => by simp only [splice, ite_eq_left hy]
    have h2 : splice a p.1 p.2 ∈ P ↔ p.2 ∈ P :=
      hPa _ _ fun y hy => by simp only [splice, ite_eq_right (not_lt.mpr hy)]
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, h1, h2]
  conv_lhs => rw [← splice_law a]
  rw [Measure.map_apply (splice_meas a) (hG.inter hP), hpre, Measure.prod_prod]

/-! ### A walk reads only the sites inside its interval -/

theorem jump_congr {lo hi : ℤ} {l l' : Lists} (h : ∀ y, lo < y → y < hi → l y = l' y) :
    jump lo hi l = jump lo hi l' := by
  funext s
  unfold jump
  split_ifs with hs
  · rw [h s.1 hs.1 hs.2]
  · rfl

theorem walk_congr {lo hi : ℤ} {l l' : Lists} (h : ∀ y, lo < y → y < hi → l y = l' y)
    (s : ℤ × (ℤ → ℕ)) : Av.walk lo hi l s = Av.walk lo hi l' s := by
  unfold Av.walk outTimes
  rw [jump_congr h]

theorem walks_congr {lo : ℤ} {l l' : Lists} :
    ∀ (ws : List (ℤ × ℤ)), (∀ w ∈ ws, ∀ y, lo < y → y < w.2 → l y = l' y) →
      ∀ c : ℤ → ℕ, walks lo l ws c = walks lo l' ws c
  | [], _, c => rfl
  | w :: ws, h, c => by
    simp only [walks, walk_congr (h w List.mem_cons_self),
      walks_congr ws fun z hz => h z (List.mem_cons_of_mem _ hz)]

/-! ### Measurability -/

theorem meas_sInf {Ω : Type*} [MeasurableSpace Ω] (S : Ω → Set ℕ)
    (hQ : ∀ t, MeasurableSet {ω | t ∈ S ω}) : Measurable fun ω => sInf (S ω) := by
  refine measurable_to_countable' fun n => ?_
  have e : (fun ω => sInf (S ω)) ⁻¹' {n}
      = ({ω | n ∈ S ω} ∩ ⋂ m < n, {ω | m ∈ S ω}ᶜ) ∪ ({_ω | n = 0} ∩ ⋂ m, {ω | m ∈ S ω}ᶜ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · intro h
      by_cases hne : (S ω).Nonempty
      · left
        subst h
        exact ⟨Nat.sInf_mem hne, fun m hm => Nat.notMem_of_lt_sInf hm⟩
      · right
        rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne, Nat.sInf_empty] at h
        exact ⟨h.symm, fun m => by rw [hne]; exact Set.notMem_empty m⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine le_antisymm (Nat.sInf_le h1) ?_
        by_contra hlt
        exact h2 _ (not_le.mp hlt) (Nat.sInf_mem ⟨n, h1⟩)
      · rw [h1, Nat.sInf_eq_zero]
        exact Or.inr (Set.eq_empty_iff_forall_notMem.mpr h2)
  rw [e]
  exact ((hQ n).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    (hQ m).compl)).union ((MeasurableSet.const _).inter
      (MeasurableSet.iInter fun m => (hQ m).compl))

theorem meas_jump (lo hi : ℤ) :
    Measurable fun p : Lists × (ℤ × (ℤ → ℕ)) => jump lo hi p.1 p.2 := by
  have hc : Measurable fun p : Lists × (ℤ × (ℤ → ℕ)) => p.2.2 p.2.1 := by
    have h : Measurable fun q : (ℤ → ℕ) × ℤ => q.1 q.2 :=
      measurable_from_prod_countable_left fun y => measurable_pi_apply y
    exact h.comp ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.comp measurable_snd))
  have hb : Measurable fun p : Lists × (ℤ × (ℤ → ℕ)) => p.1 p.2.1 (p.2.2 p.2.1) := by
    have h : Measurable fun q : Lists × (ℤ × ℕ) => q.1 q.2.1 q.2.2 :=
      measurable_from_prod_countable_left fun i =>
        (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)
    exact h.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hc))
  unfold jump
  refine Measurable.ite ?_ ?_ measurable_snd
  · exact (measurable_fst.comp measurable_snd) (MeasurableSet.of_discrete (s := Set.Ioo lo hi))
  refine Measurable.prodMk ?_ (Measurable.of_eval fun y => ?_)
  · exact (measurable_fst.comp measurable_snd).add
      ((measurable_of_countable fun b : Bool => cond b (1 : ℤ) (-1)).comp hb)
  · simp only [Function.update_apply]
    exact Measurable.ite
      (measurableSet_eq_fun measurable_const (measurable_fst.comp measurable_snd))
      (hc.add_const 1) ((measurable_pi_apply y).comp (measurable_snd.comp measurable_snd))

theorem meas_walk (lo hi : ℤ) :
    Measurable fun p : Lists × (ℤ × (ℤ → ℕ)) => Av.walk lo hi p.1 p.2 := by
  have hit : ∀ n : ℕ,
      Measurable fun p : Lists × (ℤ × (ℤ → ℕ)) => (jump lo hi p.1)^[n] p.2 := by
    intro n
    induction n with
    | zero => exact measurable_snd
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact (meas_jump lo hi).comp (measurable_fst.prodMk ih)
  have hτ : Measurable fun p : Lists × (ℤ × (ℤ → ℕ)) => sInf (outTimes lo hi p.1 p.2) :=
    meas_sInf _ fun t =>
      (measurable_fst.comp (hit t)) (MeasurableSet.of_discrete (s := (Set.Ioo lo hi)ᶜ))
  have h : Measurable fun q : (Lists × (ℤ × (ℤ → ℕ))) × ℕ => (jump lo hi q.1.1)^[q.2] q.1.2 :=
    measurable_from_prod_countable_left hit
  exact h.comp (measurable_id.prodMk hτ)

theorem meas_walks (lo : ℤ) : ∀ ws : List (ℤ × ℤ),
    (∀ i : ℕ, Measurable fun p : Lists × (ℤ → ℕ) =>
      ((walks lo p.1 ws p.2).1[i]?).getD (0, fun _ => 0)) ∧
    Measurable fun p : Lists × (ℤ → ℕ) => (walks lo p.1 ws p.2).2
  | [] => by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [walks, List.getElem?_nil, Option.getD_none]
      exact measurable_const
    · simp only [walks]
      exact measurable_snd
  | w :: ws => by
    obtain ⟨ih1, ih2⟩ := meas_walks lo ws
    have he : Measurable fun p : Lists × (ℤ → ℕ) => Av.walk lo w.2 p.1 (w.1, p.2) :=
      (meas_walk lo w.2).comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have hr : Measurable fun p : Lists × (ℤ → ℕ) =>
        (p.1, (Av.walk lo w.2 p.1 (w.1, p.2)).2) :=
      measurable_fst.prodMk (measurable_snd.comp he)
    refine ⟨fun i => ?_, ?_⟩
    · cases i with
      | zero =>
        simp only [walks, List.getElem?_cons_zero, Option.getD_some]
        refine (measurable_fst.comp he).prodMk (Measurable.of_eval fun y => ?_)
        exact (measurable_of_countable fun q : ℕ × ℕ => q.1 - q.2).comp
          (((measurable_pi_apply y).comp (measurable_snd.comp he)).prodMk
            ((measurable_pi_apply y).comp measurable_snd))
      | succ i =>
        simp only [walks, List.getElem?_cons_succ]
        exact (ih1 i).comp hr
    · simp only [walks]
      exact ih2.comp hr

theorem meas_count (y : ℤ) (b : Bool) (m : Lists → ℕ) (hm : Measurable m) :
    Measurable fun l : Lists => ((Finset.range (m l)).filter fun k => l y k = b).card := by
  have h : Measurable fun q : Lists × ℕ =>
      ((Finset.range q.2).filter fun k => q.1 y k = b).card := by
    refine measurable_from_prod_countable_left fun j => ?_
    simp only [Finset.card_filter]
    refine Finset.measurable_sum _ fun k _ => Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_eq_fun ((measurable_pi_apply k).comp (measurable_pi_apply y))
      measurable_const
  exact h.comp (measurable_id.prodMk hm)

/-! ### The balance of particles -/

theorem count_step (l : Lists) (c : ℤ → ℕ) (p y : ℤ) (b : Bool) :
    ((Finset.range (Function.update c p (c p + 1) y)).filter fun k => l y k = b).card
      = ((Finset.range (c y)).filter fun k => l y k = b).card
        + if y = p ∧ l p (c p) = b then 1 else 0 := by
  by_cases h : y = p
  · subst h
    rw [Function.update_self, Finset.range_add_one, Finset.filter_insert]
    by_cases hb : l y (c y) = b
    · rw [ite_eq_left hb, Finset.card_insert_of_notMem (by simp), ite_eq_left ⟨rfl, hb⟩]
    · rw [ite_eq_right hb, ite_eq_right (fun h => hb h.2), add_zero]
  · rw [Function.update_of_ne h, ite_eq_right (fun h' => h h'.1), add_zero]

/-- `B` is what was put in from outside. -/
def Bal (l : Lists) (s : ℤ × (ℤ → ℕ)) (B : ℤ → ℤ) : Prop :=
  ∀ y, (s.2 y : ℤ) + (if s.1 = y then 1 else 0)
    = B y + rights l s.2 (y - 1) + lefts l s.2 (y + 1)

theorem bal_jump {lo hi : ℤ} {l : Lists} {s : ℤ × (ℤ → ℕ)} {B : ℤ → ℤ}
    (h : Bal l s B) : Bal l (jump lo hi l s) B := by
  unfold jump
  split_ifs with hs
  · intro y
    have hy := h y
    have hu : Function.update s.2 s.1 (s.2 s.1 + 1) y = s.2 y + if y = s.1 then 1 else 0 := by
      by_cases hys : y = s.1
      · subst hys
        simp
      · simp [hys]
    unfold rights lefts at hy ⊢
    simp only [count_step, hu]
    rcases hb : l s.1 (s.2 s.1) with _ | _
    all_goals
      simp only [Bool.cond_true, Bool.cond_false, Bool.false_eq_true, Bool.true_eq_false, and_false,
        and_true, ite_false, add_zero]
      push_cast
      split_ifs at hy ⊢ <;> omega
  · exact h

theorem bal_walk {lo hi : ℤ} {l : Lists} {s : ℤ × (ℤ → ℕ)} {B : ℤ → ℤ}
    (h : Bal l s B) : Bal l (Av.walk lo hi l s) B := by
  unfold Av.walk
  generalize sInf (outTimes lo hi l s) = n
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact bal_jump ih

theorem walk_supp (lo hi : ℤ) (l : Lists) (s : ℤ × (ℤ → ℕ)) (y : ℤ)
    (hy : ¬ (lo < y ∧ y < hi)) : (Av.walk lo hi l s).2 y = s.2 y := by
  unfold Av.walk
  generalize sInf (outTimes lo hi l s) = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize (jump lo hi l)^[n] s = r at ih ⊢
    unfold jump
    split_ifs with hs
    · have : y ≠ r.1 := fun h => hy (h ▸ hs)
      simp only [Function.update_of_ne this, ih]
    · exact ih

theorem walk_mono (lo hi : ℤ) (l : Lists) (s : ℤ × (ℤ → ℕ)) (y : ℤ) :
    s.2 y ≤ (Av.walk lo hi l s).2 y := by
  unfold Av.walk
  generalize sInf (outTimes lo hi l s) = n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize (jump lo hi l)^[n] s = r at ih ⊢
    refine ih.trans ?_
    unfold jump
    split_ifs with hs
    · simp only [Function.update_apply]
      split_ifs with h
      · rw [h]
        omega
      · exact le_rfl
    · exact le_rfl

theorem walks_length (lo : ℤ) (l : Lists) :
    ∀ (ws : List (ℤ × ℤ)) (c : ℤ → ℕ), (walks lo l ws c).1.length = ws.length
  | [], c => rfl
  | w :: ws, c => by
    simp only [walks, List.length_cons, walks_length lo l ws]

theorem walks_total (lo : ℤ) (l : Lists) (y : ℤ) :
    ∀ (ws : List (ℤ × ℤ)) (c : ℤ → ℕ),
      (walks lo l ws c).2 y = c y + ((walks lo l ws c).1.map fun e => e.2 y).sum
  | [], c => by simp [walks]
  | w :: ws, c => by
    have h := walk_mono lo w.2 l (w.1, c) y
    simp only at h
    simp only [walks, List.map_cons, List.sum_cons]
    rw [walks_total lo l y ws]
    omega

theorem walks_supp (lo v : ℤ) (l : Lists) (y : ℤ) (hy : ¬ (lo < y ∧ y < v)) :
    ∀ (t : ℕ) (c : ℤ → ℕ), (walks lo l (List.replicate t (v - 1, v)) c).2 y = c y
  | 0, c => rfl
  | t + 1, c => by
    simp only [List.replicate_succ, walks]
    rw [walks_supp lo v l y hy t]
    exact walk_supp lo v l _ y hy

theorem bal_walks (lo v : ℤ) (l : Lists) :
    ∀ (t k : ℕ) (c : ℤ → ℕ),
      (∀ y, (c y : ℤ) + (if y = v then (k : ℤ) else 0)
        = (if y = v - 1 then (k : ℤ) else 0) + rights l c (y - 1) + lefts l c (y + 1)) →
      (∀ e ∈ (walks lo l (List.replicate t (v - 1, v)) c).1, e.1 = v) →
      ∀ y, ((walks lo l (List.replicate t (v - 1, v)) c).2 y : ℤ)
          + (if y = v then (k : ℤ) + t else 0)
        = (if y = v - 1 then (k : ℤ) + t else 0)
          + rights l (walks lo l (List.replicate t (v - 1, v)) c).2 (y - 1)
          + lefts l (walks lo l (List.replicate t (v - 1, v)) c).2 (y + 1) := by
  intro t
  induction t with
  | zero =>
    intro k c hc _ y
    simpa [walks] using hc y
  | succ t ih =>
    intro k c hc hex y
    simp only [List.replicate_succ, walks] at hex ⊢
    have he1 := hex _ List.mem_cons_self
    change (Av.walk lo v l (v - 1, c)).1 = v at he1
    have hstart : Bal l (v - 1, c) (fun y =>
        (if y = v - 1 then (k : ℤ) + 1 else 0) - (if y = v then (k : ℤ) else 0)) := by
      intro z
      have hz := hc z
      dsimp only
      split_ifs at hz ⊢ <;> omega
    have hend := bal_walk (lo := lo) (hi := v) hstart
    have h := ih (k + 1) (Av.walk lo v l (v - 1, c)).2 (fun z => by
        have hz := hend z
        rw [he1] at hz
        dsimp only at hz
        push_cast
        split_ifs at hz ⊢ <;> omega)
      (fun e he => hex e (List.mem_cons_of_mem _ he)) y
    push_cast at h ⊢
    split_ifs at h ⊢ <;> omega

theorem inflow_zero (l : Lists) (c : ℤ → ℕ) (y : ℤ) (h : c y = 0) :
    rights l c y = 0 ∧ lefts l c y = 0 := by
  simp [rights, lefts, h]

/-! ### The `t` walks from `v - 1`, the departures and what is left of the lists -/

/-- The exit points and own departures of the walkers. -/
noncomputable def res (a v : ℤ) (t : ℕ) (r : Lists) :
    Fin (List.replicate t (v - 1, v)).length → ℤ × (ℤ → ℕ) :=
  fun i => (walks (a - 1) r (List.replicate t (v - 1, v)) fun _ => 0).1[i.1]?.getD (0, fun _ => 0)

/-- All the departures of the walkers. -/
noncomputable def dep (a v : ℤ) (t : ℕ) (r : Lists) : ℤ → ℕ :=
  (walks (a - 1) r (List.replicate t (v - 1, v)) fun _ => 0).2

noncomputable def both (a v : ℤ) (t : ℕ) (r : Lists) :
    (Fin (List.replicate t (v - 1, v)).length → ℤ × (ℤ → ℕ)) × Lists :=
  (res a v t r, unused r (dep a v t r))

/-- All walkers reach `v` and the departures have the parities `σ`. -/
def setA (a v : ℤ) (t : ℕ) (σ : Fin (v - a).toNat → Bool) :
    Set (Fin (List.replicate t (v - 1, v)).length → ℤ × (ℤ → ℕ)) :=
  {q | (∀ i, (q i).1 = v) ∧
    ∀ j : Fin (v - a).toNat, decide (Odd (∑ i, (q i).2 (a + j.1))) = σ j}

def setB {n : ℕ} (a v : ℤ) (η : Fin n → Bool) (L : Lists) (σ : Fin (v - a).toNat → Bool) :
    Set Lists :=
  {l | EventE a v η (splice a L l) σ}

theorem dep_supp (a v : ℤ) (t : ℕ) (r : Lists) (y : ℤ) (hy : ¬ (a - 1 < y ∧ y < v)) :
    dep a v t r y = 0 :=
  walks_supp (a - 1) v r y hy t _

private theorem sum_fin {α : Type*} (f : α → ℕ) (d : α) (q : List α) (N : ℕ)
    (h : q.length = N) : ∑ i : Fin N, f (q[i.1]?.getD d) = (q.map f).sum := by
  subst h
  rw [← Fin.sum_univ_fun_getElem q f]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getElem?_eq_getElem i.2, Option.getD_some]

private theorem all_fin {α : Type*} (P : α → Prop) (d : α) (q : List α) (N : ℕ)
    (h : q.length = N) : (∀ i : Fin N, P (q[i.1]?.getD d)) ↔ ∀ e ∈ q, P e := by
  subst h
  constructor
  · intro H e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have := H ⟨i, hi⟩
    rwa [List.getElem?_eq_getElem hi] at this
  · intro H i
    rw [List.getElem?_eq_getElem i.2]
    exact H _ (List.getElem_mem _)

theorem mem_setA (a v : ℤ) (t : ℕ) (r : Lists) (σ : Fin (v - a).toNat → Bool) :
    res a v t r ∈ setA a v t σ ↔
      (∀ e ∈ (walks (a - 1) r (List.replicate t (v - 1, v)) fun _ => 0).1, e.1 = v) ∧
        ∀ j : Fin (v - a).toNat, decide (Odd (dep a v t r (a + j.1))) = σ j := by
  have hlen := walks_length (a - 1) r (List.replicate t (v - 1, v)) fun _ => 0
  have hsum : ∀ y, ∑ i, (res a v t r i).2 y = dep a v t r y := by
    intro y
    unfold dep
    rw [walks_total (a - 1) r y, Nat.zero_add]
    exact sum_fin (fun e : ℤ × (ℤ → ℕ) => e.2 y) _ _ _ hlen
  have hall : (∀ i, (res a v t r i).1 = v) ↔
      ∀ e ∈ (walks (a - 1) r (List.replicate t (v - 1, v)) fun _ => 0).1, e.1 = v :=
    all_fin (fun e : ℤ × (ℤ → ℕ) => e.1 = v) _ _ _ hlen
  simp only [setA, Set.mem_ofPred_eq, hsum, hall]

theorem lam_eq (a v : ℤ) (t : ℕ) (σ : Fin (v - a).toNat → Bool) :
    fair.real {r | res a v t r ∈ setA a v t σ} = Lam a v t σ := by
  unfold Lam
  congr 1
  ext r
  exact mem_setA a v t r σ

/-! ### The unused lists -/

theorem meas_dep (a v : ℤ) (t : ℕ) : Measurable (dep a v t) :=
  (meas_walks (a - 1) (List.replicate t (v - 1, v))).2.comp
    (measurable_id.prodMk measurable_const)

theorem meas_both (a v : ℤ) (t : ℕ) : Measurable (both a v t) := by
  refine (Measurable.of_eval fun i => ?_).prodMk
    (Measurable.of_eval fun y => Measurable.of_eval fun k => ?_)
  · exact ((meas_walks (a - 1) (List.replicate t (v - 1, v))).1 i.1).comp
      (measurable_id.prodMk measurable_const)
  · have he : Measurable fun q : Lists × ℕ => q.1 y q.2 :=
      measurable_from_prod_countable_left fun j =>
        (measurable_pi_apply j).comp (measurable_pi_apply y)
    have hd : Measurable fun l => dep a v t l y := (measurable_pi_apply y).comp (meas_dep a v t)
    exact he.comp (measurable_id.prodMk (hd.add_const k))

theorem meas_setA (a v : ℤ) (t : ℕ) (σ : Fin (v - a).toNat → Bool) :
    MeasurableSet (setA a v t σ) := by
  have e : setA a v t σ = (⋂ i, {q | (q i).1 = v}) ∩
      ⋂ j : Fin (v - a).toNat, {q | decide (Odd (∑ i, (q i).2 (a + j.1))) = σ j} := by
    ext q
    simp only [setA, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  refine (MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.iInter fun j => ?_)
  · exact (measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton v)
  · have hs : Measurable fun q : Fin (List.replicate t (v - 1, v)).length → ℤ × (ℤ → ℕ) =>
        ∑ i, (q i).2 (a + j.1) :=
      Finset.measurable_sum _ fun i _ =>
        (measurable_pi_apply _).comp (measurable_snd.comp (measurable_pi_apply i))
    exact hs (MeasurableSet.of_discrete (s := {k : ℕ | decide (Odd k) = σ j}))

theorem countable_supp (s : Finset ℤ) : {w : ℤ → ℕ | ∀ y ∉ s, w y = 0}.Countable := by
  refine (Set.countable_range fun g : s → ℕ => fun y => if h : y ∈ s then g ⟨y, h⟩ else 0).mono ?_
  intro w hw
  refine ⟨fun y => w y.1, ?_⟩
  funext y
  by_cases h : y ∈ s
  · simp only [dite_eq_left h]
  · simp only [dite_eq_right h, hw y h]

theorem meas_inflow (N y : ℤ) (u : Lists → ℤ → ℕ) (hu : ∀ z, Measurable fun l => u l z) :
    Measurable fun l => inflow N l (u l) y := by
  unfold inflow rights lefts
  refine Measurable.add ?_ ?_
  · by_cases h : 1 ≤ y - 1 ∧ y - 1 ≤ N
    · simp only [ite_eq_left h]
      exact meas_count _ _ _ (hu _)
    · simp only [ite_eq_right h]
      exact measurable_const
  · by_cases h : 1 ≤ y + 1 ∧ y + 1 ≤ N
    · simp only [ite_eq_left h]
      exact meas_count _ _ _ (hu _)
    · simp only [ite_eq_right h]
      exact measurable_const

theorem meas_final {n : ℕ} (N y : ℤ) (η : Fin n → Bool) (w : ℤ → ℕ) :
    Measurable fun l => Av.final N η l w y := by
  unfold Av.final
  exact (measurable_const.add ((measurable_of_countable fun k : ℕ => (k : ℤ)).comp
    (meas_inflow N y (fun _ => w) fun _ => measurable_const))).sub measurable_const

theorem meas_eventE {n : ℕ} (a v : ℤ) (η : Fin n → Bool) (σ : Fin (v - a).toNat → Bool) :
    MeasurableSet {l : Lists | EventE a v η l σ} := by
  set W : Set (ℤ → ℕ) := {w | ∀ y ∉ Finset.Ico 1 v, w y = 0} with hW
  set P : (ℤ → ℕ) → Prop := fun w => (∀ y, 1 ≤ y → y < a → Even (w y)) ∧
    ∀ i : Fin (v - a).toNat, decide (Odd (w (a + i.1))) = σ i with hP
  have e : {l : Lists | EventE a v η l σ} = ⋃ w ∈ W, ({_l | P w} ∩
      ({l | rights l w (v - 1) = 0} ∩ ⋂ x, ⋂ (_ : 1 ≤ x), ⋂ (_ : x < v),
        {l | Av.final (v - 1) η l w x ≤ 1})) := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, exists_prop,
      hW, hP, Finset.mem_Ico]
    constructor
    · rintro ⟨w, h1, h2, h3, h4, h5⟩
      exact ⟨w, h1, ⟨h2, h3⟩, h4, h5⟩
    · rintro ⟨w, h1, ⟨h2, h3⟩, h4, h5⟩
      exact ⟨w, h1, h2, h3, h4, h5⟩
  rw [e]
  refine MeasurableSet.biUnion (countable_supp _) fun w _ =>
    (MeasurableSet.const _).inter (MeasurableSet.inter ?_ ?_)
  · exact (meas_count (v - 1) true _ measurable_const) (measurableSet_singleton 0)
  · exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      (meas_final (v - 1) x η w) (MeasurableSet.of_discrete (s := Set.Iic 1))

theorem meas_setB {n : ℕ} (a v : ℤ) (η : Fin n → Bool) (L : Lists)
    (σ : Fin (v - a).toNat → Bool) : MeasurableSet (setB a v η L σ) :=
  ((splice_meas a).comp (measurable_const.prodMk measurable_id)) (meas_eventE a v η σ)

/-- The walks and the unused lists are independent. -/
theorem term_eq (h2 : WalkFresh) {n : ℕ} (a v : ℤ) (t : ℕ) (hav : a < v) (η : Fin n → Bool)
    (L : Lists) (σ : Fin (v - a).toNat → Bool) :
    fair.real (both a v t ⁻¹' (setA a v t σ ×ˢ setB a v η L σ))
      = Lam a v t σ * eProb a v η L σ := by
  have hpos : ∀ z ∈ List.replicate t (v - 1, v), a - 1 < z.1 ∧ z.1 < z.2 := by
    intro z hz
    rw [List.eq_of_mem_replicate hz]
    exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  have hlaw : Measure.map (both a v t) fair
      = (Measure.pi fun i : Fin (List.replicate t (v - 1, v)).length =>
          Measure.map (fun l => Av.walk (a - 1) (List.replicate t (v - 1, v))[i].2 l
            ((List.replicate t (v - 1, v))[i].1, fun _ => 0)) fair).prod fair :=
    h2.2 (a - 1) _ hpos
  have hA := meas_setA a v t σ
  have hmarg : (Measure.pi fun i : Fin (List.replicate t (v - 1, v)).length =>
      Measure.map (fun l => Av.walk (a - 1) (List.replicate t (v - 1, v))[i].2 l
        ((List.replicate t (v - 1, v))[i].1, fun _ => 0)) fair) (setA a v t σ)
        = fair {r | res a v t r ∈ setA a v t σ} := by
    have h := Measure.map_apply (μ := fair) (meas_both a v t) (hA.prod MeasurableSet.univ)
    rw [hlaw, Measure.prod_prod, measure_univ, mul_one] at h
    rw [h]
    congr 1
    ext r
    simp only [both, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq]
  have heq : fair (both a v t ⁻¹' (setA a v t σ ×ˢ setB a v η L σ))
      = fair {r | res a v t r ∈ setA a v t σ} * fair (setB a v η L σ) := by
    rw [← Measure.map_apply (meas_both a v t) (hA.prod (meas_setB a v η L σ)), hlaw,
      Measure.prod_prod, hmarg]
  unfold Measure.real
  rw [heq, ENNReal.toReal_mul, ← lam_eq a v t σ]
  rfl

/-! ### With the lists left of `a` fixed -/

theorem walks_splice (a v : ℤ) (t : ℕ) (L r : Lists) :
    walks (a - 1) (splice a L r) (List.replicate t (v - 1, v)) (fun _ => 0)
      = walks (a - 1) r (List.replicate t (v - 1, v)) fun _ => 0 := by
  refine walks_congr _ (fun w _ y hy _ => ?_) _
  simp only [splice, ite_eq_right (show ¬ y < a by omega)]

theorem unused_splice (a v : ℤ) (t : ℕ) (L r : Lists) :
    splice a L (unused r (dep a v t r)) = unused (splice a L r) (dep a v t r) := by
  funext y k
  by_cases hy : y < a
  · have h0 : dep a v t r y = 0 := dep_supp a v t r y (by omega)
    simp only [splice, unused, ite_eq_left hy, h0, Nat.zero_add]
  · simp only [splice, unused, ite_eq_right hy]

theorem dep_splice (a v : ℤ) (t : ℕ) (L r : Lists) (y : ℤ) :
    rights (splice a L r) (dep a v t r) y = rights r (dep a v t r) y ∧
      lefts (splice a L r) (dep a v t r) y = lefts r (dep a v t r) y := by
  by_cases hy : y < a
  · have h0 : dep a v t r y = 0 := dep_supp a v t r y (by omega)
    rw [(inflow_zero (splice a L r) _ y h0).1, (inflow_zero (splice a L r) _ y h0).2,
      (inflow_zero r _ y h0).1, (inflow_zero r _ y h0).2]
    exact ⟨rfl, rfl⟩
  · have : splice a L r y = r y := by simp only [splice, ite_eq_right hy]
    simp only [rights, lefts, this, and_self]

theorem dep_bal (a v : ℤ) (t : ℕ) (r : Lists)
    (hex : ∀ e ∈ (walks (a - 1) r (List.replicate t (v - 1, v)) fun _ => 0).1, e.1 = v) (y : ℤ) :
    (dep a v t r y : ℤ) + (if y = v then (t : ℤ) else 0)
      = (if y = v - 1 then (t : ℤ) else 0) + rights r (dep a v t r) (y - 1)
        + lefts r (dep a v t r) (y + 1) := by
  have h := bal_walks (a - 1) v r t 0 (fun _ => 0) (fun z => by simp [rights, lefts]) hex y
  simpa only [Nat.cast_zero, zero_add, dep] using h

theorem count_split (l : Lists) (d u w : ℤ → ℕ) (y : ℤ) (h : u y = d y + w y) :
    rights l u y = rights l d y + rights (unused l d) w y ∧
      lefts l u y = lefts l d y + lefts (unused l d) w y := by
  have key : ∀ b : Bool, ((Finset.range (d y + w y)).filter fun k => l y k = b).card
      = ((Finset.range (d y)).filter fun k => l y k = b).card
        + ((Finset.range (w y)).filter fun k => unused l d y k = b).card := by
    intro b
    simp only [← Nat.count_eq_card_filter_range]
    exact Nat.count_add _ _ _
  unfold rights lefts
  rw [h]
  exact ⟨key true, key false⟩

/-- Departures `u` which are those of the walkers followed by `w`: the balance before `v`. -/
theorem final_eq {n : ℕ} (a v : ℤ) (t : ℕ) (η : Fin n → Bool) (L r : Lists) (u w : ℤ → ℕ)
    (ha : 2 ≤ a) (_hav : a < v) (hvn : v ≤ (n : ℤ))
    (hex : ∀ e ∈ (walks (a - 1) r (List.replicate t (v - 1, v)) fun _ => 0).1, e.1 = v)
    (hu : ∀ y, 1 ≤ y → y < v → u y = dep a v t r y + w y) (x : ℤ) (h1x : 1 ≤ x) (h2x : x < v) :
    Av.final n η (splice a L r) u x
      = Av.final (v - 1) η (unused (splice a L r) (dep a v t r)) w x
        + (if x = v - 1 then (lefts (splice a L r) u v : ℤ) - t else 0) := by
  set l := splice a L r with hl
  set d := dep a v t r with hd
  have hd0 : ∀ y, ¬ (a - 1 < y ∧ y < v) → d y = 0 := fun y hy => dep_supp a v t r y hy
  have hdl : ∀ y, rights l d y = rights r d y ∧ lefts l d y = lefts r d y := fun y =>
    dep_splice a v t L r y
  have hb : (d x : ℤ) + (if x = v then (t : ℤ) else 0)
      = (if x = v - 1 then (t : ℤ) else 0) + rights r d (x - 1) + lefts r d (x + 1) :=
    dep_bal a v t r hex x
  rw [ite_eq_right (show x ≠ v by omega)] at hb
  have hwx := hu x h1x h2x
  unfold Av.final inflow
  rw [ite_eq_left (show 1 ≤ x + 1 ∧ x + 1 ≤ (n : ℤ) by omega)]
  have hleft : ((if 1 ≤ x - 1 ∧ x - 1 ≤ (n : ℤ) then rights l u (x - 1) else 0 : ℕ))
      = rights r d (x - 1)
        + (if 1 ≤ x - 1 ∧ x - 1 ≤ v - 1 then rights (unused l d) w (x - 1) else 0) := by
    by_cases hx : 2 ≤ x
    · rw [ite_eq_left (show 1 ≤ x - 1 ∧ x - 1 ≤ (n : ℤ) by omega),
        ite_eq_left (show 1 ≤ x - 1 ∧ x - 1 ≤ v - 1 by omega),
        (count_split l d u w (x - 1) (hu (x - 1) (by omega) (by omega))).1, (hdl (x - 1)).1]
    · rw [ite_eq_right (show ¬ (1 ≤ x - 1 ∧ x - 1 ≤ (n : ℤ)) by omega),
        ite_eq_right (show ¬ (1 ≤ x - 1 ∧ x - 1 ≤ v - 1) by omega),
        (inflow_zero r d (x - 1) (hd0 (x - 1) (by omega))).1]
  rw [hleft]
  by_cases hx : x + 1 ≤ v - 1
  · rw [ite_eq_left (show 1 ≤ x + 1 ∧ x + 1 ≤ v - 1 by omega),
      ite_eq_right (show x ≠ v - 1 by omega)]
    have hs := (count_split l d u w (x + 1) (hu (x + 1) (by omega) (by omega))).2
    rw [(hdl (x + 1)).2] at hs
    rw [ite_eq_right (show x ≠ v - 1 by omega)] at hb
    omega
  · have hxv : x = v - 1 := by omega
    rw [ite_eq_right (show ¬ (1 ≤ x + 1 ∧ x + 1 ≤ v - 1) by omega), ite_eq_left hxv]
    have hv1 : d (x + 1) = 0 := hd0 (x + 1) (by omega)
    rw [ite_eq_left hxv, (inflow_zero r d (x + 1) hv1).2] at hb
    have hxv' : x + 1 = v := by omega
    rw [hxv']
    omega

/-- The jumps from `v - 1` to `v` are those of the walkers and those of `w`. -/
theorem right_exit (a v : ℤ) (t : ℕ) (L r : Lists) (u w : ℤ → ℕ) (_hav : a < v)
    (hex : ∀ e ∈ (walks (a - 1) r (List.replicate t (v - 1, v)) fun _ => 0).1, e.1 = v)
    (hu : u (v - 1) = dep a v t r (v - 1) + w (v - 1)) :
    rights (splice a L r) u (v - 1)
      = t + rights (unused (splice a L r) (dep a v t r)) w (v - 1) := by
  rw [(count_split (splice a L r) (dep a v t r) u w (v - 1) hu).1,
    (dep_splice a v t L r (v - 1)).1]
  have hb := dep_bal a v t r hex v
  have hv0 : dep a v t r v = 0 := dep_supp a v t r v (by omega)
  have hv1 : dep a v t r (v + 1) = 0 := dep_supp a v t r (v + 1) (by omega)
  rw [ite_eq_left rfl, ite_eq_right (show v ≠ v - 1 by omega),
    (inflow_zero r _ (v + 1) hv1).2, hv0] at hb
  omega

/-- The lists of the avalanche are fresh. -/
theorem ae_splice (a : ℤ) (p : Lists → Prop) (h : ∀ᵐ l ∂fair, p l) :
    ∀ᵐ L ∂fair, ∀ᵐ r ∂fair, p (splice a L r) := by
  rw [← splice_law a] at h
  exact Measure.ae_ae_of_ae_prod (ae_of_ae_map (splice_meas a).aemeasurable h)

end ArwPaired.Xc
