/-
Walks made one after another on the same direction lists. A walk reads the lists only below the
numbers of directions which it uses, so the lists from there on are again fair and independent of
the walk. Induction over the walkers gives independent walks and fresh unused lists.
-/
import PairedD1.Avalanche.WalkExit
import PairedD1.Avalanche.WalkCut
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory ArwStacks ArwPoint
open scoped Topology ENNReal Classical

namespace ArwPaired

open Av

namespace WalksLaw

/-! ### Independent sequences cut at a height read from the entries below it -/

section

variable {ι α : Type} [MeasurableSpace α] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]

/-- The law of independent sequences, the entries of the sequence at `i` having law `μ i`. -/
private noncomputable abbrev seqP : Measure (ι → ℕ → α) :=
  Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => μ i

/-- The sequences from the height `v` on. -/
private def cut (v : ι → ℕ) (X : ι → ℕ → α) : ι → ℕ → α := fun i k => X i (v i + k)

private lemma measurable_cut (v : ι → ℕ) : Measurable (cut (α := α) v) :=
  Measurable.of_eval fun i => Measurable.of_eval fun k =>
    (measurable_pi_apply (v i + k)).comp (measurable_pi_apply i)

/-- Cutting at a fixed height does not change the law. -/
private lemma cut_preserving (v : ι → ℕ) : MeasurePreserving (cut v) (seqP μ) (seqP μ) := by
  refine ⟨measurable_cut v, ?_⟩
  have h : ∀ i, Measurable fun (x : ℕ → α) (k : ℕ) => x (v i + k) := fun i =>
    Measurable.of_eval fun k => measurable_pi_apply _
  refine (Measure.infinitePi_map_pi (μ := fun i => Measure.infinitePi fun _ : ℕ => μ i) h).trans
    (congrArg Measure.infinitePi (funext fun i => ?_))
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ i)
    (f := fun k => v i + k) (add_right_injective _)

/-- All entries are independent. -/
private lemma iIndepFun_entries :
    iIndepFun (fun (p : ι × ℕ) (X : ι → ℕ → α) => X p.1 p.2) (seqP μ) :=
  iIndepFun_uncurry_infinitePi' (fun i (_ : ℕ) => μ i) (X := fun _ _ (a : α) => a)
    fun _ _ => measurable_id

/-- An event which reads only the entries below `v` is independent of the sequences from `v`
on. -/
private lemma fresh_indep (v : ι → ℕ) (A B : Set (ι → ℕ → α)) (hA : MeasurableSet A)
    (hB : MeasurableSet B)
    (hloc : ∀ X Y : ι → ℕ → α, (∀ i k, k < v i → X i k = Y i k) → X ∈ A → Y ∈ A) :
    seqP μ (A ∩ cut v ⁻¹' B) = seqP μ A * seqP μ (cut v ⁻¹' B) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨X₀, -⟩
  · simp
  set m : ι × ℕ → MeasurableSpace (ι → ℕ → α) := fun p =>
    MeasurableSpace.comap (fun X => X p.1 p.2) inferInstance
  have hle : ∀ p, m p ≤ MeasurableSpace.pi := fun p =>
    Measurable.comap_le (show Measurable fun X : ι → ℕ → α => X p.1 p.2 from
      (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
  have hind : iIndep m (seqP μ) :=
    (iIndepFun_iff_iIndep _ _ _).1 (iIndepFun_entries μ)
  set S : Set (ι × ℕ) := {p | p.2 < v p.1}
  have key := indep_iSup_of_disjoint hle hind (disjoint_compl_right (a := S))
  have entry : ∀ (T : Set (ι × ℕ)) (p : ι × ℕ), p ∈ T →
      Measurable[⨆ q ∈ T, m q] fun X : ι → ℕ → α => X p.1 p.2 := fun T p hp =>
    Measurable.of_comap_le (le_iSup₂ (f := fun q (_ : q ∈ T) => m q) p hp)
  set e : (ι → ℕ → α) → ι → ℕ → α :=
    fun X i k => if k < v i then X i k else X₀ i k
  have hem : Measurable[⨆ q ∈ S, m q] e := by
    refine @Measurable.of_eval _ _ _ (⨆ q ∈ S, m q) _ _ fun i =>
      @Measurable.of_eval _ _ _ (⨆ q ∈ S, m q) _ _ fun k => ?_
    by_cases hk : k < v i
    · have : (fun X => e X i k) = fun X => X i k := funext fun _ => ite_eq_left hk
      rw [this]
      exact entry S (i, k) hk
    · have : (fun X => e X i k) = fun _ => X₀ i k := funext fun _ => ite_eq_right hk
      rw [this]
      exact measurable_const
  have hsm : Measurable[⨆ q ∈ Sᶜ, m q] (cut v) := by
    refine @Measurable.of_eval _ _ _ (⨆ q ∈ Sᶜ, m q) _ _ fun i =>
      @Measurable.of_eval _ _ _ (⨆ q ∈ Sᶜ, m q) _ _ fun k => ?_
    refine entry Sᶜ (i, v i + k) ?_
    change ¬ v i + k < v i
    omega
  have eA : A = e ⁻¹' A := by
    ext X
    have h1 : ∀ i k, k < v i → X i k = e X i k := fun i k hk => (ite_eq_left hk).symm
    exact ⟨hloc X (e X) h1, hloc (e X) X fun i k hk => (h1 i k hk).symm⟩
  have mA : MeasurableSet[⨆ q ∈ S, m q] A := by
    rw [eA]
    exact hem hA
  exact (Indep_iff _ _ _).1 key A _ mA (hsm hB)

/-- A datum `f` which is read from the entries below the height `u (f X)` is independent of the
sequences from that height on, and these are fresh. -/
private lemma fresh [Countable ι] {γ : Type*} [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (f : (ι → ℕ → α) → γ) (u : γ → ι → ℕ) (hf : Measurable f) (hu : Measurable u)
    (hR : (Set.range f).Countable) (G : Set (ι → ℕ → α)) (hG : MeasurableSet G)
    (hae : ∀ᵐ X ∂seqP μ, X ∈ G)
    (hloc : ∀ X ∈ G, ∀ Y : ι → ℕ → α, (∀ i, ∀ k < u (f X) i, Y i k = X i k) → Y ∈ G ∧ f Y = f X) :
    MeasurePreserving (fun X => (f X, cut (u (f X)) X)) (seqP μ)
      (((seqP μ).map f).prod (seqP μ)) := by
  have := hR.to_subtype
  have hcut : Measurable fun X : ι → ℕ → α => cut (u (f X)) X := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
    have h1 : Measurable fun p : (ι → ℕ → α) × ℕ => p.1 i (p.2 + k) :=
      measurable_from_prod_countable_left fun n =>
        (measurable_pi_apply (n + k)).comp (measurable_pi_apply i)
    exact h1.comp (measurable_id.prodMk ((measurable_pi_apply i).comp (hu.comp hf)))
  have hF : Measurable fun X : ι → ℕ → α => (f X, cut (u (f X)) X) := hf.prodMk hcut
  refine ⟨hF, (Measure.prod_eq fun S B hS hB => ?_).symm⟩
  rw [Measure.map_apply hF (hS.prod hB), Measure.map_apply hf hS]
  change seqP μ (f ⁻¹' S ∩ (fun X => cut (u (f X)) X) ⁻¹' B) = _
  have split : ∀ C, MeasurableSet C →
      seqP μ C = ∑' v : Set.range f, seqP μ (G ∩ f ⁻¹' {v.1} ∩ C) := by
    intro C hC
    have e : G ∩ C = ⋃ v : Set.range f, G ∩ f ⁻¹' {v.1} ∩ C := by
      ext X
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨⟨f X, X, rfl⟩, ⟨h.1, rfl⟩, h.2⟩, fun ⟨_, ⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    have hd : Pairwise (Function.onFun Disjoint
        fun v : Set.range f => G ∩ f ⁻¹' {v.1} ∩ C) := by
      intro v w hvw
      refine Set.disjoint_left.2 fun X h1 h2 => hvw (Subtype.ext ?_)
      exact (show f X = v.1 from h1.1.2).symm.trans h2.1.2
    rw [← measure_iUnion hd fun v => (hG.inter (hf (measurableSet_singleton v.1))).inter hC,
      ← e, Measure.measure_inter_eq_of_ae hae]
  have each : ∀ v : Set.range f,
      seqP μ (G ∩ f ⁻¹' {v.1} ∩ (f ⁻¹' S ∩ (fun X => cut (u (f X)) X) ⁻¹' B))
        = seqP μ (G ∩ f ⁻¹' {v.1} ∩ f ⁻¹' S) * seqP μ B := by
    intro v
    have e : G ∩ f ⁻¹' {v.1} ∩ (f ⁻¹' S ∩ (fun X => cut (u (f X)) X) ⁻¹' B)
        = G ∩ f ⁻¹' {v.1} ∩ f ⁻¹' S ∩ cut (u v.1) ⁻¹' B := by
      ext X
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨⟨h1, h2⟩, h3⟩, by rwa [← h2]⟩
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨⟨h1, h2⟩, h3, by rwa [h2]⟩
    have hloc' : ∀ X Y : ι → ℕ → α, (∀ i k, k < u v.1 i → X i k = Y i k) →
        X ∈ G ∩ f ⁻¹' {v.1} ∩ f ⁻¹' S → Y ∈ G ∩ f ⁻¹' {v.1} ∩ f ⁻¹' S := by
      rintro X Y hXY ⟨⟨h1, h2⟩, h3⟩
      have h2' : f X = v.1 := h2
      obtain ⟨hY, hfY⟩ := hloc X h1 Y fun i k hk =>
        (hXY i k (by rw [← h2']; exact hk)).symm
      refine ⟨⟨hY, ?_⟩, ?_⟩
      · change f Y = v.1
        rw [hfY, h2']
      · change f Y ∈ S
        rw [hfY]
        exact h3
    rw [e, fresh_indep μ (u v.1) _ B ((hG.inter (hf (measurableSet_singleton _))).inter (hf hS))
      hB hloc', (cut_preserving μ (u v.1)).measure_preimage hB.nullMeasurableSet]
  rw [split _ ((hf hS).inter (hcut hB)), split _ (hf hS), tsum_congr each,
    ENNReal.tsum_mul_right]

end

/-! ### One walk -/

private def traj (lo hi : ℤ) (s : ℤ × (ℤ → ℕ)) (t : ℕ) (l : Lists) : ℤ × (ℤ → ℕ) :=
  (jump lo hi l)^[t] s

private lemma traj_succ (lo hi : ℤ) (s : ℤ × (ℤ → ℕ)) (t : ℕ) (l : Lists) :
    traj lo hi s (t + 1) l = jump lo hi l (traj lo hi s t l) :=
  Function.iterate_succ_apply' _ _ _

private lemma measurable_jump (lo hi : ℤ) (F : Lists → ℤ × (ℤ → ℕ)) (hF : Measurable F) :
    Measurable fun l => jump lo hi l (F l) := by
  have hp : Measurable fun l => (F l).1 := measurable_fst.comp hF
  have hc : ∀ y, Measurable fun l => (F l).2 y := fun y =>
    (measurable_pi_apply y).comp (measurable_snd.comp hF)
  have hcp : Measurable fun l => (F l).2 (F l).1 := by
    have h : Measurable fun q : ℤ × Lists => (F q.2).2 q.1 :=
      measurable_from_prod_countable_right fun y => hc y
    exact h.comp (hp.prodMk measurable_id)
  have hbit : Measurable fun l : Lists => l (F l).1 ((F l).2 (F l).1) := by
    have h : Measurable fun q : (ℤ × ℕ) × Lists => q.2 q.1.1 q.1.2 :=
      measurable_from_prod_countable_right fun q =>
        (measurable_pi_apply q.2).comp (measurable_pi_apply q.1)
    exact h.comp ((hp.prodMk hcp).prodMk measurable_id)
  unfold jump
  refine Measurable.ite ?_ (Measurable.prodMk ?_ ?_) hF
  · exact (measurableSet_lt measurable_const hp).inter (measurableSet_lt hp measurable_const)
  · exact hp.add ((Measurable.of_discrete (f := fun b : Bool => cond b (1 : ℤ) (-1))).comp hbit)
  · refine Measurable.of_eval fun y => ?_
    simp only [Function.update_apply]
    exact Measurable.ite (measurableSet_eq_fun measurable_const hp) (hcp.add_const 1) (hc y)

private lemma measurable_traj (lo hi : ℤ) (s : ℤ × (ℤ → ℕ)) (t : ℕ) :
    Measurable (traj lo hi s t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have e : traj lo hi s (t + 1) = fun l => jump lo hi l (traj lo hi s t l) :=
      funext (traj_succ lo hi s t)
    rw [e]
    exact measurable_jump lo hi _ ih

private lemma measurableSet_outTimes (lo hi : ℤ) (s : ℤ × (ℤ → ℕ)) (t : ℕ) :
    MeasurableSet {l : Lists | t ∈ outTimes lo hi l s} := by
  have hp : Measurable fun l => (traj lo hi s t l).1 :=
    measurable_fst.comp (measurable_traj lo hi s t)
  exact ((measurableSet_lt measurable_const hp).inter
    (measurableSet_lt hp measurable_const)).compl

private lemma measurable_exitTime (lo hi : ℤ) (s : ℤ × (ℤ → ℕ)) :
    Measurable fun l : Lists => sInf (outTimes lo hi l s) := by
  refine measurable_to_countable' fun n => ?_
  have e : (fun l : Lists => sInf (outTimes lo hi l s)) ⁻¹' {n}
      = ({l | n ∈ outTimes lo hi l s} ∩ ⋂ m, ⋂ (_ : m < n), {l | m ∈ outTimes lo hi l s}ᶜ)
        ∪ ({_l | n = 0} ∩ ⋂ m, {l | m ∈ outTimes lo hi l s}ᶜ) := by
    ext l
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
    rcases (outTimes lo hi l s).eq_empty_or_nonempty with h | h
    · simp [h, eq_comm]
    · constructor
      · rintro rfl
        exact Or.inl ⟨Nat.sInf_mem h, fun m hm => Nat.notMem_of_lt_sInf hm⟩
      · rintro (⟨h1, h2⟩ | ⟨-, h2⟩)
        · exact le_antisymm (Nat.sInf_le h1)
            (not_lt.1 fun hlt => h2 _ hlt (Nat.sInf_mem h))
        · obtain ⟨t, ht⟩ := h
          exact absurd ht (h2 t)
  rw [e]
  refine MeasurableSet.union ?_ ?_
  · exact (measurableSet_outTimes lo hi s n).inter (MeasurableSet.iInter fun m =>
      MeasurableSet.iInter fun _ => (measurableSet_outTimes lo hi s m).compl)
  · exact (MeasurableSet.const _).inter
      (MeasurableSet.iInter fun m => (measurableSet_outTimes lo hi s m).compl)

private lemma measurable_walk (lo hi : ℤ) (s : ℤ × (ℤ → ℕ)) :
    Measurable fun l : Lists => walk lo hi l s := by
  have h : Measurable fun q : ℕ × Lists => traj lo hi s q.1 q.2 :=
    measurable_from_prod_countable_right fun t => measurable_traj lo hi s t
  exact h.comp ((measurable_exitTime lo hi s).prodMk measurable_id)

private lemma counts_le_jump (lo hi : ℤ) (l : Lists) (s : ℤ × (ℤ → ℕ)) (y : ℤ) :
    s.2 y ≤ (jump lo hi l s).2 y := by
  unfold jump
  split_ifs
  · simp only [Function.update_apply]
    split_ifs with hy
    · rw [hy]
      omega
    · exact le_rfl
  · exact le_rfl

private lemma counts_zero (lo hi x : ℤ) (l : Lists) (t : ℕ) (y : ℤ) (hy : ¬ (lo < y ∧ y < hi)) :
    (traj lo hi (x, fun _ => 0) t l).2 y = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [traj_succ]
    unfold jump
    split_ifs with h
    · have hne : y ≠ (traj lo hi (x, fun _ => 0) t l).1 := by
        rintro rfl
        exact hy h
      simp only [Function.update_of_ne hne]
      exact ih
    · exact ih

private lemma countable_walk (lo hi x : ℤ) :
    (Set.range fun l : Lists => walk lo hi l (x, fun _ => 0)).Countable := by
  refine (Set.countable_range fun p : ℤ × (Finset.Ioo lo hi → ℕ) =>
    ((p.1, fun y => if h : y ∈ Finset.Ioo lo hi then p.2 ⟨y, h⟩ else 0) :
      ℤ × (ℤ → ℕ))).mono ?_
  rintro _ ⟨l, rfl⟩
  refine ⟨((walk lo hi l (x, fun _ => 0)).1,
    fun y => (walk lo hi l (x, fun _ => 0)).2 y.1), Prod.ext rfl (funext fun y => ?_)⟩
  by_cases h : y ∈ Finset.Ioo lo hi
  · simp only [dite_eq_left h]
  · simp only [dite_eq_right h]
    exact (counts_zero lo hi x l _ y (by simpa using h)).symm

/-- A walk which stops reads the lists only below the numbers of directions which it uses. -/
private lemma walk_local (lo hi x : ℤ) (X Y : Lists)
    (hX : (outTimes lo hi X (x, fun _ => 0)).Nonempty)
    (hXY : ∀ y, ∀ k < (walk lo hi X (x, fun _ => 0)).2 y, Y y k = X y k) :
    (outTimes lo hi Y (x, fun _ => 0)).Nonempty ∧
      walk lo hi Y (x, fun _ => 0) = walk lo hi X (x, fun _ => 0) := by
  set s : ℤ × (ℤ → ℕ) := (x, fun _ => 0) with hs
  set N := sInf (outTimes lo hi X s) with hN
  have hmono : ∀ y, Monotone fun t => (traj lo hi s t X).2 y := fun y =>
    monotone_nat_of_le_succ fun t => by
      rw [traj_succ]
      exact counts_le_jump _ _ _ _ _
  have heq : ∀ t ≤ N, traj lo hi s t Y = traj lo hi s t X := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [traj_succ, traj_succ, ih (by omega)]
      by_cases h : lo < (traj lo hi s t X).1 ∧ (traj lo hi s t X).1 < hi
      · have hlt : (traj lo hi s t X).2 (traj lo hi s t X).1
            < (walk lo hi X s).2 (traj lo hi s t X).1 := by
          have h1 := hmono (traj lo hi s t X).1 ht
          have h2 : (traj lo hi s (t + 1) X).2 (traj lo hi s t X).1
              = (traj lo hi s t X).2 (traj lo hi s t X).1 + 1 := by
            rw [traj_succ]
            unfold jump
            rw [ite_eq_left h]
            exact Function.update_self _ _ _
          simp only [h2] at h1
          exact h1
        unfold jump
        rw [ite_eq_left h, ite_eq_left h, hXY _ _ hlt]
      · unfold jump
        rw [ite_eq_right h, ite_eq_right h]
  have hmem : N ∈ outTimes lo hi Y s := by
    have := Nat.sInf_mem hX
    rw [← hN] at this
    change ¬ (lo < (traj lo hi s N Y).1 ∧ (traj lo hi s N Y).1 < hi)
    rw [heq N le_rfl]
    exact this
  have hY : sInf (outTimes lo hi Y s) = N := by
    refine le_antisymm (Nat.sInf_le hmem) (not_lt.1 fun hlt => ?_)
    have h1 := Nat.sInf_mem (show (outTimes lo hi Y s).Nonempty from ⟨N, hmem⟩)
    change ¬ (lo < (traj lo hi s _ Y).1 ∧ (traj lo hi s _ Y).1 < hi) at h1
    rw [heq _ hlt.le] at h1
    exact Nat.notMem_of_lt_sInf (hN ▸ hlt) h1
  refine ⟨⟨N, hmem⟩, ?_⟩
  change traj lo hi s (sInf (outTimes lo hi Y s)) Y = traj lo hi s N X
  rw [hY, heq N le_rfl]

/-! ### Walks from used lists -/

private lemma unused_add (l : Lists) (c c' : ℤ → ℕ) :
    unused (unused l c) c' = unused l (c + c') := by
  funext y k
  simp only [unused, Pi.add_apply, add_assoc]

private lemma walk_shift (lo hi x : ℤ) (l : Lists) (c : ℤ → ℕ) :
    walk lo hi l (x, c)
      = ((walk lo hi (unused l c) (x, fun _ => 0)).1,
          c + (walk lo hi (unused l c) (x, fun _ => 0)).2) := by
  have h : ∀ t, traj lo hi (x, c) t l
      = ((traj lo hi (x, fun _ => 0) t (unused l c)).1,
          c + (traj lo hi (x, fun _ => 0) t (unused l c)).2) := by
    intro t
    induction t with
    | zero => exact Prod.ext rfl (funext fun y => (add_zero (c y)).symm)
    | succ t ih => rw [traj_succ, traj_succ, ih, WalkExit_jump_shift]
  have e : outTimes lo hi l (x, c) = outTimes lo hi (unused l c) (x, fun _ => 0) := by
    ext t
    change (¬ (lo < (traj lo hi (x, c) t l).1 ∧ (traj lo hi (x, c) t l).1 < hi)) ↔ _
    rw [h t]
    rfl
  change traj lo hi (x, c) (sInf (outTimes lo hi l (x, c))) l = _
  rw [e, h]
  rfl

private lemma walks_shift (lo : ℤ) (ws : List (ℤ × ℤ)) :
    ∀ (l : Lists) (c : ℤ → ℕ), walks lo l ws c
      = ((walks lo (unused l c) ws fun _ => 0).1,
          c + (walks lo (unused l c) ws fun _ => 0).2) := by
  induction ws with
  | nil =>
    intro l c
    exact Prod.ext rfl (funext fun y => (add_zero (c y)).symm)
  | cons w ws ih =>
    intro l c
    set e := walk lo w.2 (unused l c) (w.1, fun _ => 0) with he
    have h1 : walk lo w.2 l (w.1, c) = (e.1, c + e.2) := walk_shift _ _ _ _ _
    have h2 := ih l (c + e.2)
    have h3 := ih (unused l c) e.2
    rw [unused_add] at h3
    simp only [walks, h1, ← he, h2, h3]
    refine Prod.ext ?_ ?_
    · refine congrArg₂ List.cons (Prod.ext rfl (funext fun y => ?_)) rfl
      simp only [Pi.add_apply]
      omega
    · exact add_assoc _ _ _

end WalksLaw

open WalksLaw in
theorem WalksLaw_holds : WalkExit → WalksLaw := by
  intro hexit lo ws hws
  have hfair : IsProbabilityMeasure fair := by
    unfold fair
    infer_instance
  have hlaw : ∀ w : ℤ × ℤ,
      IsProbabilityMeasure (Measure.map (fun l => walk lo w.2 l (w.1, fun _ => 0)) fair) :=
    fun _ => inferInstance
  suffices h : MeasurePreserving (fun l =>
      (fun i : Fin ws.length => (walks lo l ws fun _ => 0).1[i.1]?.getD (0, fun _ => 0),
        unused l (walks lo l ws fun _ => 0).2)) fair
      ((Measure.pi fun i : Fin ws.length =>
        Measure.map (fun l => walk lo ws[i].2 l (ws[i].1, fun _ => 0)) fair).prod fair) from
    h.map_eq
  induction ws with
  | nil =>
    have hm : Measurable fun l : Lists =>
        ((fun i : Fin ([] : List (ℤ × ℤ)).length =>
            (walks lo l [] fun _ => 0).1[i.1]?.getD (0, fun _ => 0)),
          unused l (walks lo l [] fun _ => 0).2) := by
      refine Measurable.prodMk (Measurable.of_eval fun i => i.elim0) ?_
      have e : (fun l : Lists => unused l (walks lo l [] fun _ => 0).2) = id := by
        funext l y k
        simp [walks, unused]
      rw [e]
      exact measurable_id
    refine ⟨hm, ?_⟩
    have : IsEmpty (Fin ([] : List (ℤ × ℤ)).length) := ⟨fun i => i.elim0⟩
    rw [Measure.pi_of_empty (x := fun i : Fin ([] : List (ℤ × ℤ)).length => i.elim0),
      Measure.dirac_prod]
    refine congrArg (fun g => Measure.map g fair) (funext fun l => Prod.ext ?_ ?_)
    · exact funext fun i => i.elim0
    · funext y k
      simp [walks, unused]
  | cons w ws ih =>
    have hw := hws w List.mem_cons_self
    have ih' := ih fun v hv => hws v (List.mem_cons_of_mem _ hv)
    set E : Lists → ℤ × (ℤ → ℕ) := fun l => walk lo w.2 l (w.1, fun _ => 0) with hE
    have h1 : MeasurePreserving (fun l => (E l, unused l (E l).2)) fair
        ((fair.map E).prod fair) := by
      refine fresh (fun _ : ℤ => (coin (1 / 2)).toMeasure) E Prod.snd (measurable_walk _ _ _)
        measurable_snd (countable_walk _ _ _)
        {l | (outTimes lo w.2 l (w.1, fun _ => 0)).Nonempty} ?_
        (hexit lo w.1 w.2 hw.1 hw.2).1 fun X hX Y hXY => walk_local lo w.2 w.1 X Y hX hXY
      have e : {l : Lists | (outTimes lo w.2 l (w.1, fun _ => 0)).Nonempty}
          = ⋃ t, {l | t ∈ outTimes lo w.2 l (w.1, fun _ => 0)} := by
        ext l
        simp [Set.Nonempty]
      rw [e]
      exact MeasurableSet.iUnion fun t => measurableSet_outTimes _ _ _ t
    set μ : Fin (w :: ws).length → Measure (ℤ × (ℤ → ℕ)) := fun i =>
      Measure.map (fun l => walk lo (w :: ws)[i].2 l ((w :: ws)[i].1, fun _ => 0)) fair with hμ
    have : ∀ i, IsProbabilityMeasure (μ i) := fun i => hlaw _
    have h2 := (MeasurePreserving.id (fair.map E)).prod ih'
    have hE1 : IsProbabilityMeasure (fair.map E) := hlaw w
    have h3 := (measurePreserving_prodAssoc (fair.map E)
      (Measure.pi fun i : Fin ws.length => μ i.succ) fair).symm MeasurableEquiv.prodAssoc
    have h4 : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (ws.length + 1) => ℤ × (ℤ → ℕ)) 0).symm
        ((μ (0 : Fin (ws.length + 1))).prod (Measure.pi fun i : Fin ws.length => μ i.succ))
        (Measure.pi μ) :=
      (measurePreserving_piFinSuccAbove (n := ws.length) μ 0).symm _
    have h5 := (h4.prod (MeasurePreserving.id fair)).comp (h3.comp (h2.comp h1))
    have hfun : (fun l : Lists =>
        ((fun i : Fin (w :: ws).length =>
            (walks lo l (w :: ws) fun _ => 0).1[i.1]?.getD (0, fun _ => 0)),
          unused l (walks lo l (w :: ws) fun _ => 0).2))
        = Prod.map (MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (ws.length + 1) => ℤ × (ℤ → ℕ)) 0).symm id
          ∘ MeasurableEquiv.prodAssoc.symm
          ∘ Prod.map id (fun l =>
              (fun i : Fin ws.length => (walks lo l ws fun _ => 0).1[i.1]?.getD (0, fun _ => 0),
                unused l (walks lo l ws fun _ => 0).2))
          ∘ fun l => (E l, unused l (E l).2) := by
      funext l
      have hs := walks_shift lo ws l (E l).2
      have hcons : walks lo l (w :: ws) (fun _ => 0)
          = (E l :: (walks lo (unused l (E l).2) ws fun _ => 0).1,
              (E l).2 + (walks lo (unused l (E l).2) ws fun _ => 0).2) := by
        simp only [walks]
        rw [show walk lo w.2 l (w.1, fun _ => 0) = E l from rfl, hs]
        rfl
      rw [hcons]
      refine Prod.ext (funext fun i => ?_) (unused_add _ _ _).symm
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl
    rw [hfun]
    exact h5

end ArwPaired
