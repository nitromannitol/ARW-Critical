/-
The truncated stabilization run by a priority rule: at each step the eligible site of least rank is
used. For two marked sites, the first time at which they hold one particle together while one of
them is to be used. This event does not depend on the instruction which is read there.
-/
import ArwPoint.CapIndep

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwPoint

variable {d : ℕ} {V : Finset (Site d)} {K : ℕ} {rk : Site d → ℕ}

/-! ### The rule -/

/-- The site `a` is active after the uses `u` and has made fewer than `K` jumps. -/
def Elig (K : ℕ) (ω : Stacks d) (u : Site d → ℕ) (a : Site d) : Prop :=
  Act ω u a ∧ jumpsOut d ω a (u a) < K

/-- `z` is the eligible site of least rank after the list `w`. -/
def IsNext (V : Finset (Site d)) (K : ℕ) (rk : Site d → ℕ) (ω : Stacks d) (w : List (Site d))
    (z : Site d) : Prop :=
  z ∈ V ∧ Elig K ω (fun y => w.count y) z ∧
    ∀ a ∈ V, Elig K ω (fun y => w.count y) a → rk z ≤ rk a

/-- Every step of `w` follows the rule. -/
def Follows (V : Finset (Site d)) (K : ℕ) (rk : Site d → ℕ) (ω : Stacks d)
    (w : List (Site d)) : Prop :=
  ∀ (k : ℕ) (h : k < w.length), IsNext V K rk ω (w.take k) w[k]

lemma capLegal_snoc_elig {ω : Stacks d} {l : List (Site d)} (hl : CapLegal d V K ω l)
    (a : Site d) :
    CapLegal d V K ω (l ++ [a]) ↔ a ∈ V ∧ Elig K ω (fun y => l.count y) a := by
  rw [capLegal_snoc, active_iff hl.1]
  exact and_iff_right hl

lemma follows_snoc (ω : Stacks d) (w : List (Site d)) (a : Site d) :
    Follows V K rk ω (w ++ [a]) ↔ Follows V K rk ω w ∧ IsNext V K rk ω w a := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h k (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
    · have := h w.length (by simp)
      simpa using this
  · rintro ⟨h, ha⟩ k hk
    rw [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · rw [List.getElem_append_left hk', List.take_append_of_le_length hk'.le]
      exact h k hk'
    · simpa using ha

lemma Follows.capLegal {ω : Stacks d} {w : List (Site d)} (hw : Follows V K rk ω w) :
    CapLegal d V K ω w := by
  induction w using List.reverseRecOn with
  | nil => exact capLegal_nil _ _ _
  | append_singleton w a ih =>
    rw [follows_snoc] at hw
    have hl := ih hw.1
    exact (capLegal_snoc_elig hl a).2 ⟨hw.2.1, hw.2.2.1⟩

lemma isNext_unique (hrk : Set.InjOn rk V) {ω : Stacks d} {w : List (Site d)} {z z' : Site d}
    (h : IsNext V K rk ω w z) (h' : IsNext V K rk ω w z') : z = z' :=
  hrk h.1 h'.1 (le_antisymm (h.2.2 z' h'.1 h'.2.1) (h'.2.2 z h.1 h.2.1))

lemma exists_isNext {ω : Stacks d} {w : List (Site d)} {a : Site d} (ha : a ∈ V)
    (h : Elig K ω (fun y => w.count y) a) : ∃ z, IsNext V K rk ω w z := by
  classical
  obtain ⟨z, hz, hmin⟩ := (V.filter (Elig K ω fun y => w.count y)).exists_min_image rk
    ⟨a, Finset.mem_filter.2 ⟨ha, h⟩⟩
  rw [Finset.mem_filter] at hz
  exact ⟨z, hz.1, hz.2, fun b hb hbe => hmin b (Finset.mem_filter.2 ⟨hb, hbe⟩)⟩

lemma Follows.take {ω : Stacks d} {w : List (Site d)} (hw : Follows V K rk ω w) (n : ℕ) :
    Follows V K rk ω (w.take n) := fun k hk => by
  rw [List.length_take] at hk
  rw [List.getElem_take, List.take_take, min_eq_left (by omega)]
  exact hw k (by omega)

/-- The rule determines the list, up to its length. -/
lemma Follows.eq_take (hrk : Set.InjOn rk V) {ω : Stacks d} {w w' : List (Site d)}
    (hw : Follows V K rk ω w) (hw' : Follows V K rk ω w') (hle : w.length ≤ w'.length) :
    w = w'.take w.length := by
  have key : ∀ n ≤ w.length, w.take n = w'.take n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : n < w.length := by omega
      have h2 : n < w'.length := by omega
      have e := ih (by omega)
      have h3 := hw' n h2
      rw [← e] at h3
      rw [List.take_succ_eq_append_getElem h1, List.take_succ_eq_append_getElem h2, e,
        isNext_unique hrk (hw n h1) h3]
  have := key w.length le_rfl
  rwa [List.take_length] at this

lemma exists_maximal {h : Site d → ℕ} {ins : Site d → ℕ → Instr d}
    (hinf : ∀ y, {j | ins y j ≠ none}.Infinite) :
    ∃ w, Follows V K rk (h, ins) w ∧ ∀ z, ¬ IsNext V K rk (h, ins) w z := by
  choose N hN using fun x => exists_jumps (ω := (h, ins)) (hinf x) K
  set S : Set ℕ := {n | ∃ w, Follows V K rk (h, ins) w ∧ w.length = n} with hS
  have hne : S.Nonempty := ⟨0, [], fun k hk => by simp at hk, rfl⟩
  have hbd : BddAbove S := by
    refine ⟨∑ x ∈ V, N x, ?_⟩
    rintro n ⟨l, hl, rfl⟩
    rw [← Multiset.coe_card, ← Multiset.sum_count_eq_card (s := V)]
    · exact Finset.sum_le_sum fun x _ => by
        rw [Multiset.coe_count]
        exact cap_count_le hl.capLegal (hN x)
    · exact fun a ha => legal_mem hl.capLegal.1 a (Multiset.mem_coe.1 ha)
  obtain ⟨w, hw, hlen⟩ := Nat.sSup_mem hne hbd
  refine ⟨w, hw, fun z hz => ?_⟩
  have h1 : (w ++ [z]).length ∈ S := ⟨_, (follows_snoc _ _ _).2 ⟨hw, hz⟩, rfl⟩
  have := le_csSup hbd h1
  rw [List.length_append, List.length_singleton, ← hlen] at this
  omega

/-- After a list which follows the rule to the end, the uses are those of the stabilization. -/
lemma capCount_of_maximal {h : Site d → ℕ} {ins : Site d → ℕ → Instr d} {w : List (Site d)}
    (hw : Follows V K rk (h, ins) w) (hmax : ∀ z, ¬ IsNext V K rk (h, ins) w z) (x : Site d) :
    capCount d V K (h, ins) x = (w.count x : ℕ∞) := by
  refine capCount_of_stable hw.capLegal (fun a haV ha => ?_) x
  by_contra c
  obtain ⟨z, hz⟩ := exists_isNext (rk := rk) haV
    ⟨(active_iff hw.capLegal.1 a).1 ha, not_le.1 c⟩
  exact hmax z hz

/-! ### Dependence on the used instructions only -/

lemma elig_congr {h : Site d → ℕ} {ins ins' : Site d → ℕ → Instr d} {u : Site d → ℕ}
    (he : ∀ x i, i < u x → ins x i = ins' x i) (a : Site d) :
    Elig K (h, ins) u a ↔ Elig K (h, ins') u a := by
  have e : jumpsOut d (h, ins) a (u a) = jumpsOut d (h, ins') a (u a) := by
    unfold jumpsOut
    refine congrArg Finset.card (Finset.filter_congr fun j hj => ?_)
    rw [show (h, ins).2 a j = (h, ins').2 a j from he a j (Finset.mem_range.1 hj)]
  unfold Elig
  rw [act_congr he, e]

lemma isNext_congr {h : Site d → ℕ} {ins ins' : Site d → ℕ → Instr d} {w : List (Site d)}
    (he : ∀ x i, i < w.count x → ins x i = ins' x i) (z : Site d) :
    IsNext V K rk (h, ins) w z ↔ IsNext V K rk (h, ins') w z := by
  have e := fun a => elig_congr (K := K) (h := h) (u := fun y => w.count y) he a
  unfold IsNext
  simp only [e]

lemma agree_take {ins ins' : Site d → ℕ → Instr d} {w : List (Site d)}
    (he : ∀ x i, i < w.count x → ins x i = ins' x i) (n : ℕ) :
    ∀ x i, i < (w.take n).count x → ins x i = ins' x i := fun x i hi =>
  he x i (hi.trans_le ((List.take_sublist n w).count_le x))

lemma follows_congr {h : Site d → ℕ} {ins ins' : Site d → ℕ → Instr d} {w : List (Site d)}
    (he : ∀ x i, i < w.count x → ins x i = ins' x i) (hw : Follows V K rk (h, ins) w) :
    Follows V K rk (h, ins') w := fun k hk =>
  (isNext_congr (agree_take he k) _).1 (hw k hk)

/-! ### Two marked sites -/

/-- The number of particles at `x` and `y` together after the list `w`. -/
def pairCount (ω : Stacks d) (w : List (Site d)) (x y : Site d) : ℕ :=
  partCount d ω (fun a => w.count a) x + partCount d ω (fun a => w.count a) y

/-- After `w` the pair holds one particle and one of its sites is to be used. -/
def Hit (V : Finset (Site d)) (K : ℕ) (rk : Site d → ℕ) (ω : Stacks d) (x y : Site d)
    (w : List (Site d)) : Prop :=
  pairCount ω w x y = 1 ∧ ∃ z, (z = x ∨ z = y) ∧ IsNext V K rk ω w z

/-- `w` is the list at the first such time and `z` is the site to be used. -/
def FirstAt (V : Finset (Site d)) (K : ℕ) (rk : Site d → ℕ) (h : Site d → ℕ) (x y : Site d)
    (w : List (Site d)) (z : Site d) (ins : Site d → ℕ → Instr d) : Prop :=
  Follows V K rk (h, ins) w ∧ IsNext V K rk (h, ins) w z ∧ (z = x ∨ z = y) ∧
    pairCount (h, ins) w x y = 1 ∧
    ∀ k < w.length, ¬ Hit V K rk (h, ins) x y (w.take k)

lemma pairCount_congr {h : Site d → ℕ} {ins ins' : Site d → ℕ → Instr d} {w : List (Site d)}
    (he : ∀ x i, i < w.count x → ins x i = ins' x i) (x y : Site d) :
    pairCount (h, ins) w x y = pairCount (h, ins') w x y := by
  unfold pairCount
  rw [partCount_congr (u := fun a => w.count a) he, partCount_congr (u := fun a => w.count a) he]

lemma hit_congr {h : Site d → ℕ} {ins ins' : Site d → ℕ → Instr d} {w : List (Site d)}
    (he : ∀ x i, i < w.count x → ins x i = ins' x i) (x y : Site d) :
    Hit V K rk (h, ins) x y w ↔ Hit V K rk (h, ins') x y w := by
  unfold Hit
  simp only [pairCount_congr he, isNext_congr he]

/-- The event does not depend on the instruction which `z` reads next. -/
lemma FirstAt.congr {h : Site d → ℕ} {ins ins' : Site d → ℕ → Instr d} {x y z : Site d}
    {w : List (Site d)} (he : ∀ a i, ¬ (a = z ∧ i = w.count z) → ins a i = ins' a i)
    (hf : FirstAt V K rk h x y w z ins) : FirstAt V K rk h x y w z ins' := by
  have hag : ∀ a i, i < w.count a → ins a i = ins' a i := fun a i hi =>
    he a i fun ⟨ha, hi'⟩ => by subst ha hi'; omega
  obtain ⟨hw, hz, hzp, h1, hfirst⟩ := hf
  exact ⟨follows_congr hag hw, (isNext_congr hag z).1 hz, hzp, pairCount_congr hag x y ▸ h1,
    fun k hk hh => hfirst k hk ((hit_congr (agree_take hag k) x y).2 hh)⟩

/-- There is only one first time. -/
lemma FirstAt.unique (hrk : Set.InjOn rk V) {h : Site d → ℕ} {ins : Site d → ℕ → Instr d}
    {x y z z' : Site d} {w w' : List (Site d)} (hf : FirstAt V K rk h x y w z ins)
    (hf' : FirstAt V K rk h x y w' z' ins) : w = w' ∧ z = z' := by
  have key : ∀ {w w' : List (Site d)} {z z' : Site d}, FirstAt V K rk h x y w z ins →
      FirstAt V K rk h x y w' z' ins → w.length ≤ w'.length → w = w' ∧ z = z' := by
    intro w w' z z' hf hf' hle
    have e := hf.1.eq_take hrk hf'.1 hle
    have hlen : ¬ w.length < w'.length := fun hlt => by
      refine hf'.2.2.2.2 w.length hlt ?_
      rw [← e]
      exact ⟨hf.2.2.2.1, z, hf.2.2.1, hf.2.1⟩
    have ew : w = w' := by
      rw [e, List.take_of_length_le (not_lt.1 hlen)]
    subst ew
    exact ⟨rfl, isNext_unique hrk hf.2.1 hf'.2.1⟩
  rcases le_total w.length w'.length with hle | hle
  · exact key hf hf' hle
  · obtain ⟨e1, e2⟩ := key hf' hf hle
    exact ⟨e1.symm, e2.symm⟩

/-! ### Measurability -/

lemma measurable_isNext (h : Site d → ℕ) (w : List (Site d)) (z : Site d) :
    Measurable fun i : Site d → ℕ → Instr d => IsNext V K rk (h, i) w z := by
  have helig : ∀ a, Measurable fun i : Site d → ℕ → Instr d =>
      Elig K (h, i) (fun y => w.count y) a := fun a =>
    (measurableSet_setOfPred.1 (measurableSet_act h _ a)).and
      (measurableSet_setOfPred.1
        (measurableSet_lt (measurable_jumpsOut h a (w.count a)) measurable_const))
  exact measurable_const.and ((helig z).and (Measurable.forall fun a =>
    measurable_const.imp ((helig a).imp measurable_const)))

lemma measurable_pairCount_eq (h : Site d → ℕ) (w : List (Site d)) (x y : Site d) :
    Measurable fun i : Site d → ℕ → Instr d => pairCount (h, i) w x y = 1 :=
  measurableSet_setOfPred.1 (((measurable_partCount h _ x).add (measurable_partCount h _ y))
    (measurableSet_singleton 1))

lemma measurableSet_firstAt (h : Site d → ℕ) (x y : Site d) (w : List (Site d)) (z : Site d) :
    MeasurableSet {i : Site d → ℕ → Instr d | FirstAt V K rk h x y w z i} := by
  have hfol : Measurable fun i : Site d → ℕ → Instr d => Follows V K rk (h, i) w :=
    Measurable.forall fun k => Measurable.forall fun _ => measurable_isNext h _ _
  have hhit : ∀ v, Measurable fun i : Site d → ℕ → Instr d => Hit V K rk (h, i) x y v :=
    fun v => (measurable_pairCount_eq h v x y).and
      (Measurable.exists fun z => measurable_const.and (measurable_isNext h v z))
  exact measurableSet_setOfPred.2 (hfol.and ((measurable_isNext h w z).and (measurable_const.and
    ((measurable_pairCount_eq h w x y).and
      (Measurable.forall fun k => measurable_const.imp (hhit _).not)))))

end ArwPoint
