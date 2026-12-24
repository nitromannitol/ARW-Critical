/-
Given the current bits, the past is independent of the forced experiment (l.465). The experiment
stops at nonnegative counts, so it reads only the current bits and the stacks at positive indices.
-/
import Hyperuniformity.RevPast
import Hyperuniformity.RestrictedCount
import Hyperuniformity.PushInverse

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower

namespace PastForced

section Generic

variable {V : Type} [Fintype V] [DecidableEq V] {A : V → Type}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

/-- Two environments with the same letters ahead and the same bits from zero on. -/
def Agree (ω ω' : Env A) : Prop :=
  (∀ i (k : ℤ), 0 < k → ω.1 i k = ω'.1 i k) ∧ ∀ i (k : ℤ), 0 ≤ k → ω.2 i k = ω'.2 i k

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
lemma dL_agree {ω ω' : Env A} (h : Agree ω ω') {z : V → ℤ} (hz : 0 ≤ z) :
    dL ω.2 z = dL ω'.2 z ∧ 0 ≤ dL ω.2 z := by
  refine ⟨?_, fun i => ?_⟩
  · funext i
    simp only [dL, dep, bit, Pi.sub_apply, Pi.zero_apply, h.2 i (z i) (hz i), h.2 i 0 le_rfl]
  · have h0 : 0 ≤ z i := hz i
    rcases h0.eq_or_lt with h1 | h1
    · simp [dL, dep, bit, ← h1]
    · simp only [dL, dep, bit, Pi.sub_apply, Pi.zero_apply]
      split_ifs <;> omega

lemma count_agree {α : Type*} {s s' : ℤ → α} (B : Set α) {l : ℤ} (hl : 0 ≤ l)
    (h : ∀ t, 0 < t → s t = s' t) : ArwStacks.count s B l = ArwStacks.count s' B l := by
  unfold ArwStacks.count
  rw [Finset.Ioc_eq_empty (by omega : ¬ l < (0 : ℤ))]
  simp only [Finset.sum_empty, sub_zero]
  exact Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_Ioc.1 hk).1]

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
lemma outCount_agree {ω ω' : Env A} (h : Agree ω ω') {z : V → ℤ} (hz : 0 ≤ z) (k : V) (a : A k) :
    outCount ω z k a = outCount ω' z k a := by
  obtain ⟨e, h0⟩ := dL_agree h hz
  unfold outCount
  rw [← e]
  exact count_agree _ (h0 k) (h.1 k)

omit [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
lemma H_agree (net : Net V A) {ω ω' : Env A} (h : Agree ω ω') {z : V → ℤ} (hz : 0 ≤ z) :
    net.H ω z = net.H ω' z := by
  obtain ⟨e, h0⟩ := dL_agree h hz
  unfold Net.H Net.arr
  rw [← e]
  funext j
  simp only [Pi.sub_apply]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => count_agree _ (h0 k) (h.1 k))

/-- The four clauses of the forced experiment at the letter `a` and the counts `z`. -/
def Body (net : Net V A) (mark : ∀ i, Finset (A i)) (i : V) (η : V → Bool) (l : ℤ) (a : A i)
    (ω : Env A) (z : V → ℤ) : Prop :=
  (∀ k, k ≠ i → ω.2 k (z k) = η k) ∧ η i = false ∧
    (∀ k b, net.head k b = some i → outCount ω z k b = 0) ∧
    (if a ∈ mark i then 1 else 0) + Net.marked mark ω z = l

omit [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
lemma body_agree (net : Net V A) (mark : ∀ i, Finset (A i)) (i : V) (η : V → Bool) (l : ℤ)
    (a : A i) {ω ω' : Env A} (h : Agree ω ω') {z : V → ℤ} (hz : 0 ≤ z) :
    Body net mark i η l a ω z ↔ Body net mark i η l a ω' z := by
  have e2 : ∀ k, ω.2 k (z k) = ω'.2 k (z k) := fun k => h.2 k _ (hz k)
  have em : Net.marked mark ω z = Net.marked mark ω' z := by
    unfold Net.marked
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ =>
      outCount_agree h hz k b
  unfold Body
  simp only [e2, outCount_agree h hz, em]

omit [DecidableEq V] in
lemma measurableSet_body (net : Net V A) (mark : ∀ i, Finset (A i)) (i : V) (η : V → Bool)
    (l : ℤ) (a : A i) {g : Env A → V → ℤ} (hg : Measurable g) :
    MeasurableSet {ω : Env A | Body net mark i η l a ω (g ω)} := by
  have hbits : ∀ k, Measurable fun ω : Env A => ω.2 k (g ω k) := fun k => by
    have h : Measurable fun p : ℤ × Env A => p.2.2 k p.1 :=
      measurable_from_prod_countable_right fun t =>
        (measurable_pi_apply t).comp ((measurable_pi_apply k).comp measurable_snd)
    exact h.comp (((measurable_pi_apply k).comp hg).prodMk measurable_id)
  unfold Body
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter (MeasurableSet.const _)
    (MeasurableSet.inter ?_ ?_))
  · exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      hbits k (measurableSet_singleton _)
  · exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun b =>
      MeasurableSet.iInter fun _ =>
        measurable_outCount_at hg k b (measurableSet_singleton 0)
  · exact ((measurable_marked_at mark hg).const_add _) (measurableSet_singleton l)

end Generic

/-! ### The experiment as a function of the future -/

variable (S : Sys) (i : S.V) (ξ : S.V → Bool)

open Restricted

/-- The least nonnegative counts of the rest after the letter at `i`. -/
noncomputable def Z (f : Fut S) : ↥(Finset.univ.erase i) → ℤ :=
  least {z | 0 ≤ z ∧ S.net.dest i (f.1 i 0)
    ≤ (S.net.restrict (Finset.univ.erase i)).H
        (restrictEnv (Finset.univ.erase i) (glue S (ξ, f))) z}

lemma measurable_glue_right : Measurable fun f : Fut S => glue S (ξ, f) :=
  (measurable_glue S).comp (measurable_const.prodMk measurable_id)

lemma measurable_letter : Measurable fun f : Fut S => f.1 i 0 :=
  (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_fst)

lemma measurable_Z : Measurable (Z S i ξ) := by
  refine AllMeas.measurable_least (fun (f : Fut S) z => 0 ≤ z ∧ S.net.dest i (f.1 i 0)
    ≤ (S.net.restrict (Finset.univ.erase i)).H
        (restrictEnv (Finset.univ.erase i) (glue S (ξ, f))) z) fun z => ?_
  have h : {f : Fut S | 0 ≤ z ∧ S.net.dest i (f.1 i 0)
      ≤ (S.net.restrict (Finset.univ.erase i)).H
          (restrictEnv (Finset.univ.erase i) (glue S (ξ, f))) z}
      = {_f | 0 ≤ z} ∩ ⋃ a : S.A i, ((fun f : Fut S => f.1 i 0) ⁻¹' {a}
        ∩ (fun f => restrictEnv (Finset.univ.erase i) (glue S (ξ, f))) ⁻¹'
          {η | S.net.dest i a ≤ (S.net.restrict (Finset.univ.erase i)).H η z}) := by
    ext f
    simp
  rw [h]
  exact (MeasurableSet.const _).inter <| MeasurableSet.iUnion fun a =>
    (measurable_letter S i (measurableSet_singleton a)).inter
      ((measurable_restrictEnv _).comp (measurable_glue_right S ξ)
        (measurableSet_le_H _ z))

/-- The forced experiment read on the future. -/
def Q (mark : ∀ i, Finset (S.A i)) (η : S.V → Bool) (l : ℤ) : Set (Fut S) :=
  {f | Body S.net mark i η l (f.1 i 0) (glue S (ξ, f)) (Net.ext0 i (Z S i ξ f))}

lemma measurableSet_Q (mark : ∀ i, Finset (S.A i)) (η : S.V → Bool) (l : ℤ) :
    MeasurableSet (Q S i ξ mark η l) := by
  have h : Q S i ξ mark η l = ⋃ a : S.A i, ((fun f : Fut S => f.1 i 0) ⁻¹' {a}
      ∩ (fun f => (glue S (ξ, f), Net.ext0 i (Z S i ξ f))) ⁻¹'
        {p | Body S.net mark i η l a p.1 p.2}) := by
    ext f
    simp [Q]
  have hb : ∀ a : S.A i, MeasurableSet
      {p : Env S.A × (S.V → ℤ) | Body S.net mark i η l a p.1 p.2} := fun a => by
    have e : {p : Env S.A × (S.V → ℤ) | Body S.net mark i η l a p.1 p.2}
        = ⋃ z : S.V → ℤ, {ω | Body S.net mark i η l a ω z} ×ˢ {z} := by
      ext p
      simp
    rw [e]
    exact MeasurableSet.iUnion fun z =>
      (measurableSet_body S.net mark i η l a measurable_const).prod (measurableSet_singleton z)
  rw [h]
  exact MeasurableSet.iUnion fun a => (measurable_letter S i (measurableSet_singleton a)).inter
    ((measurable_glue_right S ξ).prodMk
      ((measurable_of_countable (Net.ext0 i)).comp (measurable_Z S i ξ)) (hb a))

/-- Almost surely the forced experiment from the bits `ξ` is the one read on the future. -/
lemma ae_forced (mark : ∀ i, Finset (S.A i)) (η : S.V → Bool) (l : ℤ) :
    ∀ᵐ ω ∂S.law, bits0 ω = ξ → (S.net.Forced mark i η l ω ↔ fut S ω ∈ Q S i ξ mark η l) := by
  have hν : Stationary (iidBits S.s) := (BitLawsStationary_holds S.V).1 S.s
  have htr : (S.net.restrict (Finset.univ.erase i)).Transient :=
    RestrictTransient_holds S.net S.transient _
  have hex := ae_restrictEnv S.net _ hν (Finset.univ.erase i)
    (cond_absolutelyContinuous.ae_le (LeastExists_holds (S.net.restrict (Finset.univ.erase i))
      (restrictBits (Finset.univ.erase i) (iidBits S.s))
      (RestrictStationary_holds _ hν _) htr))
  have hGm : MeasurableSet S.net.Gev := (AllMeasurable_holds S.net).2.1
  have hG : ∀ᵐ ω ∂S.law, ω ∈ S.net.Gev := ae_cond_mem hGm
  filter_upwards [show ∀ᵐ ω ∂S.law, _ from hex, hG] with ω he hω hξ
  set R := S.net.restrict (Finset.univ.erase i) with hR
  set ωU := restrictEnv (Finset.univ.erase i) ω with hωU
  set t := S.net.dest i (ω.1 i 1) with ht
  have hag : Agree ω (glue S (ξ, fut S ω)) := by
    refine ⟨fun j k hk => ?_, fun j k hk => ?_⟩
    · have e : (((k.toNat - 1 : ℕ)) : ℤ) + 1 = k := by omega
      simp only [glue, fut, ite_eq_left hk, e]
    · rcases hk.eq_or_lt with h | h
      · subst h
        simp only [glue, ite_true]
        exact congrFun hξ j
      · have e : (((k.toNat - 1 : ℕ)) : ℤ) + 1 = k := by omega
        simp only [glue, fut, ite_eq_right h.ne', ite_eq_left h, e]
  have hagU : Agree ωU (restrictEnv (Finset.univ.erase i) (glue S (ξ, fut S ω))) :=
    ⟨fun j => hag.1 j.1, fun j => hag.2 j.1⟩
  have hex' : ∃ z, IsLeast {z | t ≤ R.H ωU z} z := (he t).2.2
  have hy : IsLeast {z | t ≤ R.H ωU z} (R.zL ωU t) := by
    unfold Net.zL least
    rw [dite_eq_left hex']
    exact hex'.choose_spec
  have h0 : 0 ≤ R.zL ωU t := by
    refine (ZeroAtZero_holds R ωU (Heredity_holds (net := S.net) _ ω hω)).2 ?_
    refine le_trans (fun j => ?_) (show t ≤ R.H ωU (R.zL ωU t) from hy.1)
    change (0 : ℤ) ≤ S.net.dest i (ω.1 i 1) j
    unfold Net.dest
    split <;> omega
  have hZ : Z S i ξ (fut S ω) = R.zL ωU t := by
    have hmin : IsLeast {z | 0 ≤ z ∧ t ≤ R.H
        (restrictEnv (Finset.univ.erase i) (glue S (ξ, fut S ω))) z} (R.zL ωU t) := by
      refine ⟨⟨h0, ?_⟩, fun z hz => hy.2 ?_⟩
      · rw [← H_agree R hagU h0]
        exact hy.1
      · change t ≤ _
        rw [H_agree R hagU hz.1]
        exact hz.2
    have hl : (fut S ω).1 i 0 = ω.1 i 1 := rfl
    have hex2 : ∃ x, IsLeast {z | 0 ≤ z ∧ t ≤ R.H
        (restrictEnv (Finset.univ.erase i) (glue S (ξ, fut S ω))) z} x := ⟨_, hmin⟩
    unfold Z least
    rw [hl, ← ht, ← hR, dite_eq_left hex2]
    exact hex2.choose_spec.unique hmin
  have hz : 0 ≤ Net.ext0 i (R.zL ωU t) := fun j => by
    unfold Net.ext0
    rw [Pi.zero_apply]
    split
    · exact h0 _
    · exact le_rfl
  have hl : (fut S ω).1 i 0 = ω.1 i 1 := rfl
  change Body S.net mark i η l (ω.1 i 1) ω (Net.ext0 i (R.zL ωU t))
    ↔ Body S.net mark i η l ((fut S ω).1 i 0) (glue S (ξ, fut S ω))
      (Net.ext0 i (Z S i ξ (fut S ω)))
  rw [hZ, hl]
  exact body_agree S.net mark i η l _ hag hz

end PastForced

open PastForced Restricted in
/-- U6, l.465. -/
theorem PieceU6_holds : PieceU6 := by
  intro _ re S mark i ξ η l E hE
  have hind : IndepFun (fut S) (past : Env S.A → _) S.law :=
    ((re S (iidBits S.s)).1 S.transient S.s).1
  set F : Set ((∀ i, ℕ → S.A i) × (S.V → ℕ → Bool)) := {p | (fun j => p.2 j 0) = ξ} with hFdef
  have hF : MeasurableSet F := by
    have h : Measurable fun (p : (∀ i, ℕ → S.A i) × (S.V → ℕ → Bool)) (j : S.V) => p.2 j 0 := by
      fun_prop
    exact h (measurableSet_singleton ξ)
  have hQ := measurableSet_Q S i ξ mark η l
  have hb : {ω : Env S.A | bits0 ω = ξ} = past ⁻¹' F := by
    ext ω
    change (fun j => ω.2 j 0) = ξ ↔ (fun j => ω.2 j (-((0 : ℕ) : ℤ))) = ξ
    simp
  have hEb : {ω : Env S.A | past ω ∈ E ∧ bits0 ω = ξ} = past ⁻¹' (E ∩ F) := by
    ext ω
    have := Set.ext_iff.1 hb ω
    exact and_congr_right' this
  have h1 : S.law {ω | past ω ∈ E ∧ bits0 ω = ξ ∧ S.net.Forced mark i η l ω}
      = S.law (fut S ⁻¹' Q S i ξ mark η l ∩ past ⁻¹' (E ∩ F)) := by
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [ae_forced S i ξ mark η l] with ω h
    have hF' : past ω ∈ F ↔ bits0 ω = ξ := (Set.ext_iff.1 hb ω).symm
    change (past ω ∈ E ∧ bits0 ω = ξ ∧ S.net.Forced mark i η l ω)
      ↔ fut S ω ∈ Q S i ξ mark η l ∧ past ω ∈ E ∧ past ω ∈ F
    rw [hF']
    exact ⟨fun ⟨a, b, c⟩ => ⟨(h b).1 c, a, b⟩, fun ⟨c, a, b⟩ => ⟨a, b, (h b).2 c⟩⟩
  have h2 : S.law {ω | bits0 ω = ξ ∧ S.net.Forced mark i η l ω}
      = S.law (fut S ⁻¹' Q S i ξ mark η l ∩ past ⁻¹' F) := by
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [ae_forced S i ξ mark η l] with ω h
    have hF' : past ω ∈ F ↔ bits0 ω = ξ := (Set.ext_iff.1 hb ω).symm
    change (bits0 ω = ξ ∧ S.net.Forced mark i η l ω)
      ↔ fut S ω ∈ Q S i ξ mark η l ∧ past ω ∈ F
    rw [hF']
    exact ⟨fun ⟨b, c⟩ => ⟨(h b).1 c, b⟩, fun ⟨c, b⟩ => ⟨b, (h b).2 c⟩⟩
  rw [h1, h2, hb, hEb, hind.measure_inter_preimage_eq_mul _ _ hQ (hE.inter hF),
    hind.measure_inter_preimage_eq_mul _ _ hQ hF]
  ring

end ArwLower
