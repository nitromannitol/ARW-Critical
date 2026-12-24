/-
l.1807-1812: walkers that read the lists one after another are independent simple walks. The
comparison is between finite words of directions: a word that leads a walker out of the interval has
the same probability under the lists as under a sequence of fair coins.
-/
import PairedD1.Common.CoinHalf
import PairedD1.Parity.Statements

open MeasureTheory ProbabilityTheory ArwStacks
open scoped ENNReal Classical

namespace ArwPaired

open Av Parity

namespace BridgeProof

/-! ### Words of directions -/

/-- Positions of the walk from `x` with the directions `p`. -/
def pos (x : ℤ) (p : ℕ → Bool) : ℕ → ℤ
  | 0 => x
  | n + 1 => pos x p n + cond (p n) 1 (-1)

/-- The departures from each site before the time `n`. -/
def cnt (x : ℤ) (p : ℕ → Bool) (n : ℕ) (y : ℤ) : ℕ :=
  ((Finset.range n).filter fun m => pos x p m = y).card

/-- The walk leaves `(lo, hi)` at the time `T`. -/
def Exits (lo hi x : ℤ) (p : ℕ → Bool) (T : ℕ) : Prop :=
  (∀ n < T, lo < pos x p n ∧ pos x p n < hi) ∧ ¬ (lo < pos x p T ∧ pos x p T < hi)

lemma pos_congr {x : ℤ} {p p' : ℕ → Bool} :
    ∀ {n}, (∀ m < n, p m = p' m) → pos x p n = pos x p' n
  | 0, _ => rfl
  | n + 1, h => by
    rw [pos, pos, pos_congr fun m hm => h m (by omega), h n (by omega)]

lemma cnt_congr {x : ℤ} {p p' : ℕ → Bool} {n : ℕ} (h : ∀ m < n, p m = p' m) :
    cnt x p n = cnt x p' n := by
  funext y
  refine congrArg Finset.card (Finset.filter_congr fun m hm => ?_)
  have := Finset.mem_range.1 hm
  rw [pos_congr fun k hk => h k (by omega)]

lemma cnt_zero (x : ℤ) (p : ℕ → Bool) : cnt x p 0 = fun _ => 0 := rfl

lemma cnt_succ (x : ℤ) (p : ℕ → Bool) (n : ℕ) :
    cnt x p (n + 1) = Function.update (cnt x p n) (pos x p n) (cnt x p n (pos x p n) + 1) := by
  funext y
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : pos x p n = y
  · subst h
    rw [ite_eq_left rfl, Function.update_self, Finset.card_insert_of_notMem (by simp)]
  · rw [ite_eq_right h, Function.update_of_ne (Ne.symm h)]

lemma exits_unique {lo hi x : ℤ} {p : ℕ → Bool} {T T' : ℕ} (h : Exits lo hi x p T)
    (h' : Exits lo hi x p T') : T = T' := by
  rcases lt_trichotomy T T' with H | H | H
  · exact absurd (h'.1 T H) h.2
  · exact H
  · exact absurd (h.1 T' H) h'.2

lemma exits_congr {lo hi x : ℤ} {p p' : ℕ → Bool} {T : ℕ} (h : ∀ m < T, p m = p' m)
    (hp : Exits lo hi x p T) : Exits lo hi x p' T := by
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [← pos_congr fun m hm => h m (by omega)]
    exact hp.1 n hn
  · rw [← pos_congr h]
    exact hp.2

/-! ### The directions that a walker reads on the lists -/

/-- The direction that the walker reads at its jump number `n`. -/
def read (lo hi x : ℤ) (l : Lists) (n : ℕ) : Bool :=
  l ((jump lo hi l)^[n] (x, fun _ => 0)).1
    (((jump lo hi l)^[n] (x, fun _ => 0)).2 ((jump lo hi l)^[n] (x, fun _ => 0)).1)

lemma read_def (lo hi x : ℤ) (l : Lists) (n : ℕ) : read lo hi x l n
    = l ((jump lo hi l)^[n] (x, fun _ => 0)).1
      (((jump lo hi l)^[n] (x, fun _ => 0)).2 ((jump lo hi l)^[n] (x, fun _ => 0)).1) := rfl

lemma state_read (lo hi x : ℤ) (l : Lists) : ∀ n,
    (∀ m < n, lo < pos x (read lo hi x l) m ∧ pos x (read lo hi x l) m < hi) →
    (jump lo hi l)^[n] (x, fun _ => 0)
      = (pos x (read lo hi x l) n, cnt x (read lo hi x l) n)
  | 0, _ => rfl
  | n + 1, h => by
    have hs := state_read lo hi x l n fun m hm => h m (by omega)
    have hr : read lo hi x l n = l (pos x (read lo hi x l) n)
        (cnt x (read lo hi x l) n (pos x (read lo hi x l) n)) :=
      (read_def lo hi x l n).trans (by rw [hs])
    rw [Function.iterate_succ_apply', hs, jump, ite_eq_left (h n (by omega)), cnt_succ, pos, ← hr]

/-- The lists on which the walker follows the word `p` up to the time `T`. -/
def onLists (x : ℤ) (p : ℕ → Bool) (T : ℕ) : Set Lists :=
  {l | ∀ n < T, l (pos x p n) (cnt x p n (pos x p n)) = p n}

lemma mem_onLists {lo hi x : ℤ} {p : ℕ → Bool} {T : ℕ} (hp : Exits lo hi x p T) (l : Lists) :
    l ∈ onLists x p T ↔
      Exits lo hi x (read lo hi x l) T ∧ ∀ n < T, read lo hi x l n = p n := by
  -- the word read and `p` agree up to any time at which they have agreed so far
  have key : ∀ n < T, (∀ m < n, read lo hi x l m = p m) →
      read lo hi x l n = l (pos x p n) (cnt x p n (pos x p n)) := by
    intro n hn h
    have hs := state_read lo hi x l n fun m hm => by
      rw [pos_congr fun k hk => h k (by omega)]
      exact hp.1 m (by omega)
    rw [read_def, hs, pos_congr h, cnt_congr h]
  constructor
  · intro hl
    have agree : ∀ n < T, read lo hi x l n = p n := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        rw [key n hn fun m hm => ih m hm (by omega)]
        exact hl n hn
    exact ⟨exits_congr (fun m hm => (agree m hm).symm) hp, agree⟩
  · rintro ⟨_, agree⟩ n hn
    rw [← key n hn fun m hm => agree m (by omega)]
    exact agree n hn

lemma walk_of_exits {lo hi x : ℤ} {l : Lists} {T : ℕ} (h : Exits lo hi x (read lo hi x l) T) :
    (outTimes lo hi l (x, fun _ => 0)).Nonempty ∧
      Av.walk lo hi l (x, fun _ => 0)
        = (pos x (read lo hi x l) T, cnt x (read lo hi x l) T) := by
  have hs : ∀ n ≤ T, (jump lo hi l)^[n] (x, fun _ => 0)
      = (pos x (read lo hi x l) n, cnt x (read lo hi x l) n) := fun n hn =>
    state_read lo hi x l n fun m hm => h.1 m (by omega)
  have hT : T ∈ outTimes lo hi l (x, fun _ => 0) := by
    simp only [outTimes, Set.mem_ofPred_eq, hs T le_rfl]
    exact h.2
  have hinf : sInf (outTimes lo hi l (x, fun _ => 0)) = T := by
    refine le_antisymm (Nat.sInf_le hT) (le_csInf ⟨T, hT⟩ fun n hn => ?_)
    by_contra hlt
    simp only [outTimes, Set.mem_ofPred_eq, hs n (by omega)] at hn
    exact hn (h.1 n (by omega))
  exact ⟨⟨T, hT⟩, by rw [Av.walk, hinf, hs T le_rfl]⟩

lemma exits_of_nonempty {lo hi x : ℤ} {l : Lists}
    (h : (outTimes lo hi l (x, fun _ => 0)).Nonempty) :
    ∃ T, Exits lo hi x (read lo hi x l) T := by
  set T := sInf (outTimes lo hi l (x, fun _ => 0)) with hT
  have inside : ∀ n ≤ T, ∀ m < n,
      lo < pos x (read lo hi x l) m ∧ pos x (read lo hi x l) m < hi := by
    intro n
    induction n with
    | zero => intro _ m hm; omega
    | succ n ih =>
      intro hn m hm
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm' | rfl
      · exact ih (by omega) m hm'
      · have := Nat.notMem_of_lt_sInf (show m < sInf (outTimes lo hi l (x, fun _ => 0)) by omega)
        simp only [outTimes, Set.mem_ofPred_eq, not_not] at this
        rwa [state_read lo hi x l m (ih (by omega))] at this
  refine ⟨T, inside T le_rfl, ?_⟩
  have := Nat.sInf_mem h
  rw [← hT] at this
  simp only [outTimes, Set.mem_ofPred_eq] at this
  rwa [state_read lo hi x l T (inside T le_rfl)] at this

/-! ### The probability of a word -/

lemma word_prob {ι : Type*} (m : Measure Bool) [IsProbabilityMeasure m] (hm : ∀ b, m {b} = 2⁻¹)
    {T : ℕ} (j : Fin T → ι) (hj : Function.Injective j) (w : Fin T → Bool) :
    Measure.infinitePi (fun _ : ι => m) {f | ∀ n, f (j n) = w n} = 2⁻¹ ^ T := by
  set t : ι → Set Bool := fun i => {b | ∀ n, j n = i → b = w n} with ht
  have hset : {f : ι → Bool | ∀ n, f (j n) = w n} = Set.pi (Finset.univ.image j) t := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.forall_mem_range, ht]
    constructor
    · intro h n k hk
      rw [← hk]
      exact h k
    · intro h n
      exact h n n rfl
  have h1 : ∀ n, t (j n) = {w n} := by
    intro n
    ext b
    simp only [ht, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h => h n rfl, fun h k hk => by rw [hj hk]; exact h⟩
  rw [hset, Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete,
    Finset.prod_image fun a _ b _ h => hj h]
  simp [h1, hm]

lemma fairCoin_single (b : Bool) : fairCoin {b} = 2⁻¹ := by
  rw [fairCoin, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.uniformOfFintype_apply, Fintype.card_bool]
  norm_num

instance : IsProbabilityMeasure fairCoin := by unfold fairCoin; infer_instance
instance : IsProbabilityMeasure stepLaw := by unfold stepLaw; infer_instance
instance : IsProbabilityMeasure fair := by unfold fair; infer_instance

/-- The word `w`, continued by `false`. -/
def ext {T : ℕ} (w : Fin T → Bool) (n : ℕ) : Bool := if h : n < T then w ⟨n, h⟩ else false

lemma times_injective (x : ℤ) (p : ℕ → Bool) (T : ℕ) :
    Function.Injective fun n : Fin T => (pos x p n.1, cnt x p n.1 (pos x p n.1)) := by
  have lt : ∀ a b : ℕ, a < b → pos x p a = pos x p b →
      cnt x p a (pos x p a) < cnt x p b (pos x p b) := by
    intro a b hab h
    rw [← h]
    refine Finset.card_lt_card ?_
    refine (Finset.ssubset_iff_of_subset
      (Finset.filter_subset_filter _ (Finset.range_mono hab.le))).2 ⟨a, ?_, ?_⟩
    · simp [hab]
    · simp
  intro a b h
  simp only [Prod.mk.injEq] at h
  refine Fin.ext ?_
  rcases lt_trichotomy a.1 b.1 with H | H | H
  · have := lt _ _ H h.1
    omega
  · exact H
  · have := lt _ _ H h.1.symm
    omega

lemma onLists_eq (x : ℤ) {T : ℕ} (w : Fin T → Bool) :
    onLists x (ext w) T = {l : Lists | ∀ n : Fin T,
      l (pos x (ext w) n.1) (cnt x (ext w) n.1 (pos x (ext w) n.1)) = w n} := by
  ext l
  constructor
  · intro h n
    simpa [ext] using h n.1 n.2
  · intro h n hn
    simpa [ext, hn] using h ⟨n, hn⟩

lemma measurable_onLists (x : ℤ) {T : ℕ} (w : Fin T → Bool) :
    MeasurableSet (onLists x (ext w) T) := by
  rw [onLists_eq, Set.ofPred_forall]
  refine MeasurableSet.iInter fun n => ?_
  have h : ∀ (y : ℤ) (k : ℕ), Measurable fun l : Lists => l y k := fun y k =>
    (measurable_pi_apply k).comp (measurable_pi_apply y)
  exact h _ _ (measurableSet_singleton (w n))

lemma fair_onLists (x : ℤ) {T : ℕ} (w : Fin T → Bool) :
    fair (onLists x (ext w) T) = 2⁻¹ ^ T := by
  have h := Measure.infinitePi_map_curry (X := Bool)
    (fun (_ : ℤ) (_ : ℕ) => (coin (1 / 2)).toMeasure)
  rw [fair, ← h, MeasurableEquiv.map_apply, onLists_eq]
  exact word_prob _ coin_apply_half _ (times_injective x (ext w) T) w

lemma stepLaw_word {T : ℕ} (w : Fin T → Bool) :
    stepLaw {ω | ∀ n < T, ω n = ext w n} = 2⁻¹ ^ T := by
  have h : {ω : ℕ → Bool | ∀ n < T, ω n = ext w n} = {ω | ∀ n : Fin T, ω n.1 = w n} := by
    ext ω
    constructor
    · intro h n
      simpa [ext] using h n.1 n.2
    · intro h n hn
      simpa [ext, hn] using h ⟨n, hn⟩
  rw [h]
  exact word_prob _ fairCoin_single _ Fin.val_injective w

/-! ### The law of one walker -/

lemma map_pieces {Ω β ι : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Countable ι]
    (μ : Measure Ω) (f : Ω → β) (d : β) (A : ι → Set Ω) (out : ι → β)
    (hA : ∀ i, MeasurableSet (A i)) (hin : ∀ i, ∀ l ∈ A i, f l = out i)
    (hout : ∀ l, l ∉ ⋃ i, A i → f l = d) :
    Measurable f ∧ (μ (⋃ i, A i)ᶜ = 0 → ∀ S, MeasurableSet S →
      μ.map f S = μ (⋃ i : {i // out i ∈ S}, A i.1)) := by
  have pre : ∀ S : Set β, f ⁻¹' S
      = (⋃ i : {i // out i ∈ S}, A i.1) ∪ ((⋃ i, A i)ᶜ ∩ {_l | d ∈ S}) := by
    intro S
    ext l
    by_cases h : l ∈ ⋃ i, A i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
      constructor
      · intro hS
        refine Or.inl (Set.mem_iUnion.2 ⟨⟨i, ?_⟩, hi⟩)
        rwa [← hin i l hi]
      · rintro (h' | h')
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h'
          rw [Set.mem_preimage, hin j.1 l hj]
          exact j.2
        · exact absurd h h'.1
    · constructor
      · intro hS
        rw [Set.mem_preimage, hout l h] at hS
        exact Or.inr ⟨h, hS⟩
      · rintro (h' | h')
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h'
          exact absurd (Set.mem_iUnion.2 ⟨j.1, hj⟩) h
        · rw [Set.mem_preimage, hout l h]
          exact h'.2
  have hm : Measurable f := by
    intro S _
    rw [pre S]
    exact (MeasurableSet.iUnion fun i : {i // out i ∈ S} => hA i.1).union
      ((MeasurableSet.iUnion hA).compl.inter (MeasurableSet.const _))
  refine ⟨hm, fun h0 S hS => ?_⟩
  rw [Measure.map_apply hm hS, pre S]
  refine le_antisymm ((measure_union_le _ _).trans ?_) (measure_mono Set.subset_union_left)
  rw [measure_mono_null Set.inter_subset_left h0, add_zero]

/-- The end of the walk driven by `ω`, with its departures. -/
noncomputable def endState (lo hi x : ℤ) (ω : ℕ → Bool) : ℤ × (ℤ → ℕ) :=
  (pos x ω (sInf {T | Exits lo hi x ω T}), cnt x ω (sInf {T | Exits lo hi x ω T}))

lemma endState_of {lo hi x : ℤ} {ω : ℕ → Bool} {T : ℕ} (h : Exits lo hi x ω T) :
    endState lo hi x ω = (pos x ω T, cnt x ω T) := by
  have : sInf {T | Exits lo hi x ω T} = T :=
    exits_unique (Nat.sInf_mem (s := {T | Exits lo hi x ω T}) ⟨T, h⟩) h
  rw [endState, this]

lemma one_law (lo hi x : ℤ)
    (hae : ∀ᵐ l ∂fair, (outTimes lo hi l (x, fun _ => 0)).Nonempty) :
    Measure.map (fun l => Av.walk lo hi l (x, fun _ => 0)) fair
        = Measure.map (endState lo hi x) stepLaw ∧
      Measurable (endState lo hi x) ∧ ∀ᵐ ω ∂stepLaw, ∃ T, Exits lo hi x ω T := by
  let ι := Σ T : ℕ, {w : Fin T → Bool // Exits lo hi x (ext w) T}
  let A : ι → Set Lists := fun i => onLists x (ext i.2.1) i.1
  let B : ι → Set (ℕ → Bool) := fun i => {ω | ∀ n < i.1, ω n = ext i.2.1 n}
  let out : ι → ℤ × (ℤ → ℕ) := fun i => (pos x (ext i.2.1) i.1, cnt x (ext i.2.1) i.1)
  have hA : ∀ i, MeasurableSet (A i) := fun i => measurable_onLists x i.2.1
  have hB : ∀ i, MeasurableSet (B i) := fun i => by
    have : B i = ⋂ n, ⋂ _ : n < i.1, (fun ω : ℕ → Bool => ω n) ⁻¹' {ext i.2.1 n} := by
      ext ω
      simp [B]
    rw [this]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurable_pi_apply n (measurableSet_singleton _)
  have same : ∀ (p : ℕ → Bool) (i j : ι), Exits lo hi x p i.1 → Exits lo hi x p j.1 →
      (∀ n < i.1, p n = ext i.2.1 n) → (∀ n < j.1, p n = ext j.2.1 n) → i = j := by
    rintro p ⟨T, w, hw⟩ ⟨T', w', hw'⟩ h h' e e'
    obtain rfl : T = T' := exits_unique h h'
    have : w = w' := by
      funext n
      have h1 := (e n.1 n.2).symm.trans (e' n.1 n.2)
      simpa [ext] using h1
    subst this
    rfl
  have onA : ∀ i, ∀ l ∈ A i, Exits lo hi x (read lo hi x l) i.1 ∧
      ∀ n < i.1, read lo hi x l n = ext i.2.1 n := fun i l hl => (mem_onLists i.2.2 l).1 hl
  have dA : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    refine Set.disjoint_left.2 fun l hi' hj => hij ?_
    exact same _ i j (onA i l hi').1 (onA j l hj).1 (onA i l hi').2 (onA j l hj).2
  have dB : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    refine Set.disjoint_left.2 fun ω hi' hj => hij ?_
    exact same ω i j (exits_congr (fun m hm => (hi' m hm).symm) i.2.2)
      (exits_congr (fun m hm => (hj m hm).symm) j.2.2) hi' hj
  have word : ∀ (p : ℕ → Bool) (T : ℕ), Exits lo hi x p T →
      ∃ i : ι, i.1 = T ∧ ∀ n < i.1, p n = ext i.2.1 n := by
    intro p T h
    have e : ∀ n < T, p n = ext (fun k : Fin T => p k.1) n := fun n hn => by simp [ext, hn]
    exact ⟨⟨T, fun k => p k.1, exits_congr e h⟩, rfl, e⟩
  have walkA : ∀ i, ∀ l ∈ A i, Av.walk lo hi l (x, fun _ => 0) = out i := by
    intro i l hl
    obtain ⟨h1, h2⟩ := onA i l hl
    rw [(walk_of_exits h1).2, pos_congr h2, cnt_congr h2]
  have walkOut : ∀ l, l ∉ ⋃ i, A i → Av.walk lo hi l (x, fun _ => 0) = (x, fun _ => 0) := by
    intro l hl
    have : ¬ (outTimes lo hi l (x, fun _ => 0)).Nonempty := by
      intro h
      obtain ⟨T, hT⟩ := exits_of_nonempty h
      obtain ⟨i, hi', e⟩ := word _ T hT
      exact hl (Set.mem_iUnion.2 ⟨i, (mem_onLists i.2.2 l).2 ⟨hi' ▸ hT, e⟩⟩)
    rw [Av.walk, Set.not_nonempty_iff_eq_empty.1 this, Nat.sInf_empty]
    rfl
  have endB : ∀ i, ∀ ω ∈ B i, endState lo hi x ω = out i := by
    intro i ω hω
    rw [endState_of (exits_congr (fun m hm => (hω m hm).symm) i.2.2), pos_congr hω,
      cnt_congr hω]
  have endOut : ∀ ω, ω ∉ ⋃ i, B i → endState lo hi x ω = (x, fun _ => 0) := by
    intro ω hω
    have : {T | Exits lo hi x ω T} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun T hT => hω ?_
      obtain ⟨i, _, e⟩ := word ω T hT
      exact Set.mem_iUnion.2 ⟨i, e⟩
    rw [endState, this, Nat.sInf_empty]
    rfl
  have mA := map_pieces fair (fun l => Av.walk lo hi l (x, fun _ => 0)) _ A out hA walkA walkOut
  have mB := map_pieces stepLaw (endState lo hi x) _ B out hB endB endOut
  have prob : ∀ i, fair (A i) = stepLaw (B i) := fun i =>
    (fair_onLists x i.2.1).trans (stepLaw_word i.2.1).symm
  have union : ∀ (P : ι → Prop), 
      fair (⋃ i : {i // P i}, A i.1) = stepLaw (⋃ i : {i // P i}, B i.1) := by
    intro P
    rw [measure_iUnion (dA.comp_of_injective Subtype.coe_injective) fun i : {i // P i} => hA i.1,
      measure_iUnion (dB.comp_of_injective Subtype.coe_injective) fun i : {i // P i} => hB i.1]
    exact tsum_congr fun i => prob i.1
  have fullA : fair (⋃ i, A i)ᶜ = 0 := by
    have h0 := ae_iff.1 hae
    refine measure_mono_null (fun l hl => ?_) h0
    intro h
    refine absurd ?_ hl
    obtain ⟨T, hT⟩ := exits_of_nonempty h
    obtain ⟨i, hi', e⟩ := word _ T hT
    exact Set.mem_iUnion.2 ⟨i, (mem_onLists i.2.2 l).2 ⟨hi' ▸ hT, e⟩⟩
  have fullB : stepLaw (⋃ i, B i)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff (MeasurableSet.iUnion hB), measure_iUnion dB hB,
      ← tsum_congr prob, ← measure_iUnion dA hA,
      ← prob_compl_eq_zero_iff (MeasurableSet.iUnion hA)]
    exact fullA
  refine ⟨Measure.ext fun S hS => ?_, mB.1, ?_⟩
  · rw [mA.2 fullA S hS, mB.2 fullB S hS]
    exact union _
  · have sub : {ω | ¬ ∃ T, Exits lo hi x ω T} ⊆ (⋃ i, B i)ᶜ := by
      intro ω hω h
      obtain ⟨i, hi'⟩ := Set.mem_iUnion.1 h
      exact hω ⟨i.1, exits_congr (fun m hm => (hi' m hm).symm) i.2.2⟩
    exact ae_iff.2 (measure_mono_null sub fullB)

/-! ### Walkers one after another -/

lemma jump_count (lo hi : ℤ) (l : Lists) (s : ℤ × (ℤ → ℕ)) : s.2 ≤ (jump lo hi l s).2 := by
  unfold jump
  split_ifs
  · exact le_update_iff.2 ⟨Nat.le_succ _, fun _ _ => le_rfl⟩
  · exact le_rfl

lemma walk_count (lo hi : ℤ) (l : Lists) (s : ℤ × (ℤ → ℕ)) : s.2 ≤ (Av.walk lo hi l s).2 := by
  have : ∀ n, s.2 ≤ ((jump lo hi l)^[n] s).2 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (jump_count _ _ _ _)
  exact this _

lemma walks_length (lo : ℤ) (l : Lists) : ∀ (ws : List (ℤ × ℤ)) (c : ℤ → ℕ),
    (walks lo l ws c).1.length = ws.length
  | [], _ => rfl
  | w :: ws, c => by
    simp only [walks, List.length_cons, walks_length lo l ws]

lemma walks_total (lo : ℤ) (l : Lists) (y : ℤ) : ∀ (ws : List (ℤ × ℤ)) (c : ℤ → ℕ),
    (walks lo l ws c).2 y = c y + ((walks lo l ws c).1.map fun e => e.2 y).sum
  | [], _ => by simp [walks]
  | w :: ws, c => by
    have h : c y ≤ (Av.walk lo w.2 l (w.1, c)).2 y := walk_count lo w.2 l (w.1, c) y
    simp only [walks, List.map_cons, List.sum_cons]
    rw [walks_total lo l y ws]
    omega

lemma ofFn_getD {α : Type*} (L : List α) (d : α) {n : ℕ} (h : L.length = n) :
    List.ofFn (fun i : Fin n => L[i.1]?.getD d) = L := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  simp [h2]

lemma parity_iff (n : ℕ) (b : Bool) :
    (n : ZMod 2) = (if b then 1 else 0) ↔ decide (Odd n) = b := by
  cases b
  · simp [ZMod.natCast_eq_zero_iff_even]
  · simp [ZMod.natCast_eq_one_iff_odd]

lemma pos_walkPos (v : ℤ) (ω : ℕ → Bool) : ∀ n, pos (v - 1) ω n = v + walkPos ω n
  | 0 => by simp only [pos, walkPos]; omega
  | n + 1 => by
    rw [pos, walkPos, pos_walkPos v ω n]
    cases ω n <;> simp <;> omega

lemma exitsRight_iff {a v : ℤ} (hav : a < v) (ω : ℕ → Bool) (T : ℕ) :
    ExitsRightAt (v - a).toNat ω T ↔
      Exits (a - 1) v (v - 1) ω T ∧ pos (v - 1) ω T = v := by
  have hr : ((v - a).toNat : ℤ) = v - a := Int.toNat_of_nonneg (by omega)
  unfold ExitsRightAt Exits
  simp only [pos_walkPos, hr]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨⟨fun n hn => ?_, by omega⟩, by omega⟩
    have := h n hn
    omega
  · rintro ⟨⟨h, _⟩, h0⟩
    refine ⟨by omega, fun n hn => ?_⟩
    have := h n hn
    omega

lemma departures_eq (v : ℤ) (ω : ℕ → Bool) (T i : ℕ) :
    departures ω T i = cnt (v - 1) ω T (v - ((i : ℤ) + 1)) := by
  refine congrArg Finset.card (Finset.filter_congr fun n _ => ?_)
  rw [pos_walkPos]
  omega

end BridgeProof

open BridgeProof in
theorem BridgePiece_holds : BridgePiece := by
  intro hW a v t σ hav
  set ws : List (ℤ × ℤ) := List.replicate t (v - 1, v) with hws
  have hlen : ws.length = t := List.length_replicate
  have hmem : ∀ w ∈ ws, a - 1 < w.1 ∧ w.1 < w.2 := fun w hw => by
    rw [List.eq_of_mem_replicate hw]
    constructor <;> dsimp only <;> omega
  obtain ⟨hlaw, hGm, haeG⟩ :=
    one_law (a - 1) v (v - 1) (hW.1 (a - 1) (v - 1) v (by omega) (by omega)).1
  set μ := Measure.map (endState (a - 1) v (v - 1)) stepLaw with hμ
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hGm.aemeasurable).2 inferInstance
  set Φ : Lists → Fin ws.length → ℤ × (ℤ → ℕ) :=
    fun l i => (walks (a - 1) l ws fun _ => 0).1[i.1]?.getD (0, fun _ => 0) with hΦ
  set U : Lists → Lists := fun l => unused l (walks (a - 1) l ws fun _ => 0).2 with hU
  have hprod : Measure.map (fun l => (Φ l, U l)) fair
      = (Measure.pi fun _ : Fin ws.length => μ).prod fair := by
    refine (hW.2 (a - 1) ws hmem).trans ?_
    congr 2
    funext i
    have hi : ws[i] = (v - 1, v) := List.getElem_replicate ..
    rw [hi]
    exact hlaw
  -- if the pair were not measurable, its image would be a point mass, which the product is not
  have hΦU : AEMeasurable (fun l => (Φ l, U l)) fair := by
    by_contra h
    have h1 := hprod.symm.trans
      (Measure.map_of_not_aemeasurable_of_ne_zero h (IsProbabilityMeasure.ne_zero fair))
    have hS : MeasurableSet {l : Lists | l 0 0 = true} := by
      have m : Measurable fun l : Lists => l 0 0 :=
        (measurable_pi_apply (0 : ℕ)).comp (measurable_pi_apply (0 : ℤ))
      exact m (measurableSet_singleton true)
    have hS2 : fair {l : Lists | l 0 0 = true} = 2⁻¹ := by
      have h := fair_onLists 0 (T := 1) fun _ => true
      rw [onLists_eq] at h
      simpa [pos, cnt, Fin.forall_fin_one] using h
    have h2 := congrArg (fun m => m (Set.univ ×ˢ {l : Lists | l 0 0 = true})) h1
    simp only [Measure.prod_prod, measure_univ, one_mul, hS2] at h2
    rw [Measure.dirac_apply' _ (MeasurableSet.univ.prod hS), Set.indicator_apply] at h2
    split_ifs at h2 <;> simp at h2
  set E : Set (Fin ws.length → ℤ × (ℤ → ℕ)) :=
    {f | (∀ i, (f i).1 = v) ∧
      ∀ i : Fin (v - a).toNat, decide (Odd (∑ w, (f w).2 (a + i.1))) = σ i} with hE
  have hEm : MeasurableSet E := by
    rw [hE, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
    refine (MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.iInter fun i => ?_)
    · exact (measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton v)
    · have h : Measurable fun f : Fin ws.length → ℤ × (ℤ → ℕ) => ∑ w, (f w).2 (a + i.1) :=
        Finset.measurable_sum _ fun w _ =>
          (measurable_pi_apply _).comp (measurable_snd.comp (measurable_pi_apply w))
      exact h (MeasurableSet.of_discrete (s := {n : ℕ | decide (Odd n) = σ i}))
  have hLam : Lam a v t σ = fair.real (Φ ⁻¹' E) := by
    unfold Lam
    refine congrArg fair.real (Set.ext fun l => ?_)
    have hL : (walks (a - 1) l ws fun _ => 0).1 = List.ofFn (Φ l) :=
      (ofFn_getD _ _ (walks_length _ _ _ _)).symm
    have htot : ∀ y, (walks (a - 1) l ws fun _ => 0).2 y = ∑ w, (Φ l w).2 y := by
      intro y
      rw [walks_total, hL, List.map_ofFn, List.sum_ofFn, zero_add]
      rfl
    simp only [Set.mem_preimage, hE, Set.mem_ofPred_eq, ← hws, htot]
    rw [hL, List.forall_mem_ofFn_iff]
  have hfair : fair (Φ ⁻¹' E) = (Measure.pi fun _ : Fin ws.length => μ) E := by
    have h := Measure.map_apply₀ hΦU (hEm.prod MeasurableSet.univ).nullMeasurableSet
    rw [hprod, Measure.prod_prod, measure_univ, mul_one, Set.mk_preimage_prod,
      Set.preimage_univ, Set.inter_univ] at h
    exact h.symm
  have hpi : (Measure.pi fun _ : Fin ws.length => μ) E
      = (Measure.pi fun _ : Fin ws.length => stepLaw)
        ((fun ω w => endState (a - 1) v (v - 1) (ω w)) ⁻¹' E) := by
    rw [hμ, ← Measure.pi_map_pi fun _ => hGm.aemeasurable, Measure.map_apply _ hEm]
    exact Measurable.of_eval fun w => hGm.comp (measurable_pi_apply w)
  have hlaw' : parityLaw (v - a).toNat t (revPar σ)
      = parityLaw (v - a).toNat ws.length (revPar σ) := by rw [hlen]
  rw [hLam, measureReal_def, hfair, hpi, hlaw', parityLaw]
  refine congrArg ENNReal.toReal (measure_congr (Filter.eventuallyEqSet_iff.2 ?_))
  have hall : ∀ᵐ ω ∂(Measure.pi fun _ : Fin ws.length => stepLaw),
      ∀ w, ∃ T, Exits (a - 1) v (v - 1) (ω w) T :=
    ae_all_iff.2 fun w =>
      (measurePreserving_eval (fun _ => stepLaw) w).quasiMeasurePreserving.ae haeG
  filter_upwards [hall] with ω hω
  choose τ hτ using hω
  have hr : ((v - a).toNat : ℤ) = v - a := Int.toNat_of_nonneg (by omega)
  have hsite : ∀ i : Fin (v - a).toNat, v - ((i.1 : ℤ) + 1) = a + (i.rev.1 : ℤ) := by
    intro i
    have h1 := i.2
    rw [Fin.val_rev]
    omega
  simp only [Set.mem_preimage, hE, Set.mem_ofPred_eq, endState_of (hτ _)]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨τ, fun w => (exitsRight_iff hav _ _).2 ⟨hτ w, h1 w⟩, fun i => ?_⟩
    simp only [revPar, departures_eq v, hsite]
    exact (parity_iff _ _).2 (h2 i.rev)
  · rintro ⟨T, h1, h2⟩
    have hT : T = τ := funext fun w => exits_unique ((exitsRight_iff hav _ _).1 (h1 w)).1 (hτ w)
    subst hT
    refine ⟨fun w => ((exitsRight_iff hav _ _).1 (h1 w)).2, fun j => ?_⟩
    have := h2 j.rev
    simp only [revPar, departures_eq v, hsite, Fin.rev_rev] at this
    exact (parity_iff _ _).1 this

end ArwPaired

#print axioms ArwPaired.BridgePiece_holds
