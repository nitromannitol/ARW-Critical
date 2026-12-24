/-
The release by levels: what `localW` is, and every value of `localW` and of `levelW` is taken on a
measurable set, for any held set and any finite set of sites.

The release reads one instruction and one coin at a time and the states it passes through form a
countable set. Hence every step is a countable union of events about finitely many coordinates.
-/
import HighDimSeeded.Lower.Defs

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

/-- The next step may be chosen by the value so far, if there are countably many values. -/
lemma measurableSet_bind {K A B : Type} [MeasurableSpace K] [Countable A] {f : K → A}
    (hf : ∀ a, MeasurableSet {κ | f κ = a}) {g : A → K → B}
    (hg : ∀ a b, MeasurableSet {κ | g a κ = b}) (b : B) : MeasurableSet {κ | g (f κ) κ = b} := by
  have e : {κ | g (f κ) κ = b} = ⋃ a, {κ | f κ = a} ∩ {κ | g a κ = b} := by
    ext κ; simp
  rw [e]
  exact .iUnion fun a => (hf a).inter (hg a b)

section Release

variable {V : Type} [DecidableEq V] {d : ℕ} (nxt : V → Fin d × Bool → V)

/-! ## The number of instructions used by `localW` -/

lemma localW_spec (κ : KEnvV V d) (H : Set V) (y : V) (s : Conf V × (V → ℕ))
    (h : ∃ m, actives (((emitW nxt κ y)^[m] (s, [])).1.1 y) ≤ keepsW H y) :
    ∃ K, actives (((emitW nxt κ y)^[K] (s, [])).1.1 y) ≤ keepsW H y ∧
      (∀ k < K, ¬ actives (((emitW nxt κ y)^[k] (s, [])).1.1 y) ≤ keepsW H y) ∧
      localW nxt κ H y s = (emitW nxt κ y)^[K] (s, []) := by
  unfold localW
  rw [dite_eq_left h]
  refine ⟨_, ?_, ?_, rfl⟩
  · exact Nat.find_spec h
  · exact fun k hk => Nat.find_min h hk

lemma localW_eq (κ : KEnvV V d) (H : Set V) (y : V) (s : Conf V × (V → ℕ)) (K : ℕ)
    (hK : actives (((emitW nxt κ y)^[K] (s, [])).1.1 y) ≤ keepsW H y)
    (hmin : ∀ k < K, ¬ actives (((emitW nxt κ y)^[k] (s, [])).1.1 y) ≤ keepsW H y) :
    localW nxt κ H y s = (emitW nxt κ y)^[K] (s, []) := by
  obtain ⟨K', h1, h2, h3⟩ := localW_spec nxt κ H y s ⟨K, hK⟩
  have : K' = K := le_antisymm (not_lt.1 fun h => h2 K h hK) (not_lt.1 fun h => hmin K' h h1)
  rw [h3, this]

lemma localW_none (κ : KEnvV V d) (H : Set V) (y : V) (s : Conf V × (V → ℕ))
    (h : ¬ ∃ m, actives (((emitW nxt κ y)^[m] (s, [])).1.1 y) ≤ keepsW H y) :
    localW nxt κ H y s = (s, []) := by
  unfold localW
  rw [dite_eq_right h]

/-! ## Measurability -/

variable [Finite V]

omit [Finite V] in
private lemma meas_emit (y : V) (q : (Conf V × (V → ℕ)) × List V)
    (c : (Conf V × (V → ℕ)) × List V) :
    MeasurableSet {κ : KEnvV V d | emitW nxt κ y q = c} := by
  have : MeasurableSingletonClass (Instr d) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have mi : Measurable fun κ : KEnvV V d => κ.1.2 y (q.1.2 y) :=
    (measurable_pi_apply (q.1.2 y)).comp
      ((measurable_pi_apply y).comp (measurable_snd.comp measurable_fst))
  have mk : Measurable fun κ : KEnvV V d => κ.2 y (q.1.2 y) :=
    (measurable_pi_apply (q.1.2 y)).comp ((measurable_pi_apply y).comp measurable_snd)
  have hi : ∀ a, MeasurableSet {κ : KEnvV V d | κ.1.2 y (q.1.2 y) = a} := fun a =>
    mi (measurableSet_singleton a)
  have hk : ∀ b, MeasurableSet {κ : KEnvV V d | κ.2 y (q.1.2 y) = b} := fun b =>
    mk (measurableSet_singleton b)
  refine measurableSet_bind hi (g := fun (a : Instr d) (κ : KEnvV V d) =>
    match a with
    | none => ((attempt q.1.1 y, Function.update q.1.2 y (q.1.2 y + 1)), q.2)
    | some e => ((leave q.1.1 y, Function.update q.1.2 y (q.1.2 y + 1)),
        if κ.2 y (q.1.2 y) then q.2 ++ [nxt y e] else q.2)) (fun a c => ?_) c
  cases a with
  | none => exact MeasurableSet.const (_ = c)
  | some e =>
    exact measurableSet_bind hk (g := fun (b : Bool) (_ : KEnvV V d) =>
      ((leave q.1.1 y, Function.update q.1.2 y (q.1.2 y + 1)),
        if b then q.2 ++ [nxt y e] else q.2)) (fun _ _ => MeasurableSet.const _) c

private lemma meas_iter (y : V) (q : (Conf V × (V → ℕ)) × List V) (m : ℕ) :
    ∀ c, MeasurableSet {κ : KEnvV V d | (emitW nxt κ y)^[m] q = c} := by
  induction m with
  | zero => exact fun c => MeasurableSet.const (q = c)
  | succ m ih =>
    intro c
    simp only [Function.iterate_succ_apply']
    exact measurableSet_bind ih (g := fun a (κ : KEnvV V d) => emitW nxt κ y a)
      (fun a b => meas_emit nxt y a b) c

lemma measurableSet_localW (H : Set V) (y : V) (s : Conf V × (V → ℕ))
    (c : (Conf V × (V → ℕ)) × List V) :
    MeasurableSet {κ : KEnvV V d | localW nxt κ H y s = c} := by
  set P : ℕ → KEnvV V d → Prop := fun m κ =>
    actives (((emitW nxt κ y)^[m] (s, [])).1.1 y) ≤ keepsW H y with hPdef
  have hP : ∀ m, MeasurableSet {κ | P m κ} := fun m => by
    have e : {κ | P m κ} = ⋃ (q : (Conf V × (V → ℕ)) × List V)
        (_ : actives (q.1.1 y) ≤ keepsW H y), {κ | (emitW nxt κ y)^[m] (s, []) = q} := by
      ext κ; simp [hPdef]
    rw [e]
    exact .iUnion fun q => .iUnion fun _ => meas_iter nxt y (s, []) m q
  have e : {κ : KEnvV V d | localW nxt κ H y s = c} =
      (⋃ m, ({κ | P m κ} ∩ ⋂ (k : ℕ) (_ : k < m), {κ | P k κ}ᶜ)
          ∩ {κ | (emitW nxt κ y)^[m] (s, []) = c})
        ∪ ((⋃ m, {κ | P m κ})ᶜ ∩ {_κ | (s, []) = c}) := by
    ext κ
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff]
    by_cases h : ∃ m, P m κ
    · constructor
      · intro hc
        obtain ⟨K, h1, h2, h3⟩ := localW_spec nxt κ H y s h
        exact Or.inl ⟨K, ⟨h1, h2⟩, h3 ▸ hc⟩
      · rintro (⟨m, ⟨hm, hmin⟩, hc⟩ | ⟨hn, _⟩)
        · rw [localW_eq nxt κ H y s m hm hmin]
          exact hc
        · exact absurd h hn
    · rw [localW_none nxt κ H y s h]
      constructor
      · exact fun hc => Or.inr ⟨h, hc⟩
      · rintro (⟨m, ⟨hm, _⟩, _⟩ | ⟨_, hc⟩)
        · exact absurd ⟨m, hm⟩ h
        · exact hc
  rw [e]
  refine MeasurableSet.union (.iUnion fun m => ?_) ?_
  · exact ((hP m).inter (.iInter fun k => .iInter fun _ => (hP k).compl)).inter
      (meas_iter nxt y (s, []) m c)
  · exact (MeasurableSet.iUnion hP).compl.inter (MeasurableSet.const _)

/-- The deliveries of one generation. -/
lemma measurableSet_foldW (H : Set V) (l : List V) :
    ∀ q c : (Conf V × (V → ℕ)) × List V,
      MeasurableSet {κ : KEnvV V d | l.foldl (deliverW nxt κ H) q = c} := by
  induction l with
  | nil => exact fun q c => MeasurableSet.const (q = c)
  | cons y l ih =>
    intro q c
    have h : ∀ a, MeasurableSet {κ : KEnvV V d | deliverW nxt κ H q y = a} := fun a =>
      measurableSet_bind
        (measurableSet_localW nxt H y (Function.update q.1.1 y (arrive (q.1.1 y)), q.1.2))
        (g := fun t (_ : KEnvV V d) => (t.1, q.2 ++ t.2)) (fun _ _ => MeasurableSet.const _) a
    exact measurableSet_bind h (g := fun a (κ : KEnvV V d) => l.foldl (deliverW nxt κ H) a)
      ih c

lemma measurableSet_levelW (H : Set V) (j : V) (s : Conf V × (V → ℕ)) (k : ℕ) :
    ∀ c, MeasurableSet {κ : KEnvV V d | levelW nxt κ H j s k = c} := by
  induction k with
  | zero => exact measurableSet_localW nxt H j s
  | succ k ih =>
    exact measurableSet_bind ih
      (g := fun q (κ : KEnvV V d) => q.2.foldl (deliverW nxt κ H) (q.1, []))
      (fun q c => measurableSet_foldW nxt H q.2 (q.1, []) c)

end Release

end ArwHighDim.Seeded.Lower
