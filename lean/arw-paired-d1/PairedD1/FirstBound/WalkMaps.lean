/-
The random walk translations `R^v` (lines 349-354 of the text): they preserve the tree law, and
on almost every environment they compose additively, with additive exit counts.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import PairedD1.FirstBound.WalkTranslation
import ArwStacks.ZeroBitTest
import ArwStacks.CountCocycle

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

private lemma P1_WalkMaps_measurable_walkQ (n : ℕ) (v : ℤ → ℤ) : Measurable (walkQ n v) :=
  (Lib_Walk_measurable_qsol n (Lib_Walk_src n v)).comp (LeastAE.measurable_restr 0 n)

private lemma P1_WalkMaps_measurable_walkAt (n : ℕ) (v : ℤ → ℤ) (x : ℤ) :
    Measurable fun ω => walkAt n v ω x := by
  unfold walkAt
  by_cases h : 1 ≤ x ∧ x ≤ (n : ℤ)
  · simp only [dite_eq_left h]
    exact (measurable_pi_apply _).comp (P1_WalkMaps_measurable_walkQ n v)
  · simp only [dite_eq_right h]
    exact measurable_const

private lemma P1_WalkMaps_measurable_walkR (n : ℕ) (v : ℤ → ℤ) : Measurable (walkR n v) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun k => ?_)
    (measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun k => ?_)
  · have h : Measurable fun p : ℤ × LineEnv => p.2.1 x (p.1 + k) :=
      measurable_from_prod_countable_right fun m =>
        (measurable_pi_apply (m + k)).comp ((measurable_pi_apply x).comp measurable_fst)
    exact h.comp ((P1_WalkMaps_measurable_walkAt n v x).prodMk measurable_id)
  · have h : Measurable fun p : ℤ × LineEnv => p.2.2 x (p.1 + k) :=
      measurable_from_prod_countable_right fun m =>
        (measurable_pi_apply (m + k)).comp ((measurable_pi_apply x).comp measurable_snd)
    exact h.comp ((P1_WalkMaps_measurable_walkAt n v x).prodMk measurable_id)

private lemma P1_WalkMaps_measurable_count (x : ℤ) (S : Set Bool) (f : LineEnv → ℤ)
    (hf : Measurable f) : Measurable fun ω : LineEnv => count (ω.1 x) S (f ω) := by
  have h1 : ∀ m : ℤ, Measurable fun ω : LineEnv => count (ω.1 x) S m := by
    intro m
    have hS : ∀ k : ℤ, MeasurableSet {ω : LineEnv | ω.1 x k ∈ S} := fun k =>
      S.toFinite.measurableSet.preimage
        ((measurable_pi_apply k).comp ((measurable_pi_apply x).comp measurable_fst))
    unfold count
    refine Measurable.sub ?_ ?_
    · refine Finset.measurable_fun_sum _ fun k _ => ?_
      exact Measurable.ite (hS k) measurable_const measurable_const
    · refine Finset.measurable_fun_sum _ fun k _ => ?_
      exact Measurable.ite (hS k) measurable_const measurable_const
  intro t ht
  have e : (fun ω : LineEnv => count (ω.1 x) S (f ω)) ⁻¹' t
      = ⋃ m : ℤ, f ⁻¹' {m} ∩ (fun ω : LineEnv => count (ω.1 x) S m) ⁻¹' t := by
    ext ω
    simp
  rw [e]
  exact MeasurableSet.iUnion fun m => (hf (measurableSet_singleton m)).inter (h1 m ht)

/-- `R^v` commutes with putting the interval and the other sites together. -/
private lemma P1_WalkMaps_walkR_join (n : ℕ) (v : ℤ → ℤ) (η : Env (fun _ : Fin n => Bool))
    (ω : LineEnv) :
    walkR n v (Lib_TreeMarginal_join n (η, ω))
      = Lib_TreeMarginal_join n ((lineZ n).R (Lib_Walk_src n v) η, ω) := by
  have hq : walkQ n v (Lib_TreeMarginal_join n (η, ω))
      = (lineZ n).qsol η.1 (Lib_Walk_src n v) := by
    unfold walkQ
    rw [Lib_Walk_restr_join]
    rfl
  refine Prod.ext (funext fun x => funext fun k => ?_) (funext fun x => funext fun k => ?_)
  all_goals
    by_cases hx : 1 ≤ x ∧ x ≤ (n : ℤ)
    · simp only [walkR, walkAt, dite_eq_left hx, hq]
      simp only [Lib_TreeMarginal_join, dite_eq_left hx]
      rfl
    · simp only [walkR, walkAt, Lib_TreeMarginal_join, dite_eq_right hx, zero_add]

private lemma P1_WalkMaps_preserve (lam : Model) (n : ℕ) (v : ℤ → ℤ) :
    MeasurePreserving (walkR n v) (lawTree lam n) (lawTree lam n) := by
  have hR := P1_WalkMaps_measurable_walkR n v
  have hj := Lib_TreeMarginal_measurable_join n
  have := Lib_TreeMarginal_prob lam n
  have hmu : (lawTree lam n).map (restr 0 n) = Lib_Walk_law lam n :=
    Lib_TreeMarginal_map_restr lam n
  have hjoin : ((Lib_Walk_law lam n).prod (lawLeft lam)).map (Lib_TreeMarginal_join n)
      = lawTree lam n := by
    rw [← hmu]
    exact Lib_TreeMarginal_join_law lam n
  have hprob : IsProbabilityMeasure (Lib_Walk_law lam n) :=
    hmu ▸ (Measure.isProbabilityMeasure_map_iff
      (LeastAE.measurable_restr 0 n).aemeasurable).2 inferInstance
  have hS := Lib_Walk_preserve lam n (Lib_Walk_src n v)
  have hP := hS.prod (MeasurePreserving.id (lawLeft lam))
  have hcomm : walkR n v ∘ Lib_TreeMarginal_join n
      = Lib_TreeMarginal_join n ∘ Prod.map (fun η => (lineZ n).R (Lib_Walk_src n v) η) id := by
    funext p
    exact P1_WalkMaps_walkR_join n v p.1 p.2
  refine ⟨hR, ?_⟩
  calc (lawTree lam n).map (walkR n v)
      = (((Lib_Walk_law lam n).prod (lawLeft lam)).map (Lib_TreeMarginal_join n)).map
          (walkR n v) := by rw [hjoin]
    _ = ((Lib_Walk_law lam n).prod (lawLeft lam)).map (walkR n v ∘ Lib_TreeMarginal_join n) :=
        Measure.map_map hR hj
    _ = (((Lib_Walk_law lam n).prod (lawLeft lam)).map
          (Prod.map (fun η => (lineZ n).R (Lib_Walk_src n v) η) id)).map
          (Lib_TreeMarginal_join n) := by
        rw [hcomm, Measure.map_map hj hP.measurable]
    _ = lawTree lam n := by rw [hP.map_eq, hjoin]

private lemma P1_WalkMaps_count_nonneg (s : ℤ → Bool) (S : Set Bool) (a : ℤ) (ha : 0 ≤ a) :
    0 ≤ count s S a := by
  unfold count
  rw [Finset.Ioc_eq_empty (not_lt.2 ha), Finset.sum_empty, sub_zero]
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num

private lemma P1_WalkMaps_add (lam : Model) (n : ℕ) :
    ∀ᵐ ω ∂lawTree lam n, ∀ v w : ℤ → ℤ,
      walkR n (v + w) ω = walkR n w (walkR n v ω) ∧
      exitsW n (v + w) ω = exitsW n v ω + exitsW n w (walkR n v ω) ∧
      ((∀ x, 0 ≤ v x) → 0 ≤ (exitsW n v ω).1 ∧ 0 ≤ (exitsW n v ω).2) := by
  have hae : ∀ᵐ η ∂Lib_Walk_law lam n, η ∈ (lineZ n).Fev ∧
      ∀ t : Fin n → ℤ, ∃ q, IsLeast {q | (lineZ n).Super0 η.1 t q} q := by
    filter_upwards [Lib_Walk_ae_Fev lam n, Lib_Walk_ae_exists lam n] with η h1 h2
    exact ⟨h1, fun t => (h2 t).2⟩
  filter_upwards [Lib_Walk_ae_tree lam n hae] with ω h v w
  obtain ⟨hF, hex⟩ := h
  set η := restr 0 n ω with hη
  set s := Lib_Walk_src n v with hs
  set s' := Lib_Walk_src n w with hs'
  obtain ⟨q, hq⟩ := hex s
  obtain ⟨r, hr⟩ := hex (s + s')
  have hsol := (LeastSolves_holds (net := lineZ n) η s q).2.1 hq
  have hqs : (lineZ n).qsol η.1 s = q := Ord.qsol_eq _ hq
  have hiff : ∀ x, (lineZ n).Super0 (shift q q η).1 s' x
      ↔ (lineZ n).Super0 η.1 (s + s') (q + x) := by
    intro x
    refine forall_congr' fun j => ?_
    have h1 := congrFun (Ord.arr_add (lineZ n) η.1 q x) j
    have h2 := hsol j
    have h3 : (shift q q η).1 = fun i k => η.1 i (q i + k) := rfl
    rw [h3]
    simp only [Pi.add_apply] at h1 ⊢
    constructor <;> intro h <;> omega
  have hL : IsLeast {x | (lineZ n).Super0 (shift q q η).1 s' x} (r - q) := by
    refine ⟨(hiff _).2 (by rw [add_sub_cancel]; exact hr.1), fun x hx => ?_⟩
    have := hr.2 ((hiff x).1 hx)
    exact fun j => by
      have h := this j
      simp only [Pi.add_apply, Pi.sub_apply] at h ⊢
      omega
  have hQ : walkQ n (v + w) ω = walkQ n v ω + walkQ n w (walkR n v ω) := by
    have h1 : walkQ n (v + w) ω = r := Ord.qsol_eq _ hr
    have h2 : walkQ n v ω = q := hqs
    have h3 : walkQ n w (walkR n v ω) = r - q := by
      have h4 : restr 0 n (walkR n v ω) = shift q q η := by
        rw [Lib_Walk_restr, ← hη, ← hs, Net.R, hqs]
      unfold walkQ
      rw [h4]
      exact Ord.qsol_eq _ hL
    rw [h1, h2, h3, add_sub_cancel]
  have hat : ∀ x, walkAt n (v + w) ω x = walkAt n v ω x + walkAt n w (walkR n v ω) x := by
    intro x
    unfold walkAt
    split_ifs
    · exact congrFun hQ _
    · simp
  refine ⟨?_, ?_, fun hv => ?_⟩
  · refine Prod.ext (funext fun x => funext fun k => ?_) (funext fun x => funext fun k => ?_)
    · change ω.1 x (walkAt n (v + w) ω x + k)
        = ω.1 x (walkAt n v ω x + (walkAt n w (walkR n v ω) x + k))
      rw [hat, add_assoc]
    · change ω.2 x (walkAt n (v + w) ω x + k)
        = ω.2 x (walkAt n v ω x + (walkAt n w (walkR n v ω) x + k))
      rw [hat, add_assoc]
  · refine Prod.ext ?_ ?_
    · change count (ω.1 1) {false} (walkAt n (v + w) ω 1)
        = count (ω.1 1) {false} (walkAt n v ω 1)
          + count ((walkR n v ω).1 1) {false} (walkAt n w (walkR n v ω) 1)
      rw [hat, CountCocycle_holds]
      rfl
    · change count (ω.1 n) {true} (walkAt n (v + w) ω n)
        = count (ω.1 n) {true} (walkAt n v ω n)
          + count ((walkR n v ω).1 n) {true} (walkAt n w (walkR n v ω) n)
      rw [hat, CountCocycle_holds]
      rfl
  · have h0 : IsLeast {x | (lineZ n).Super0 η.1 0 x} 0 :=
      (ZeroBitTest_holds (net := lineZ n) η.1 0 0 fun j => by simp [Net.arr, count]).2 hF
    have hq0 : 0 ≤ q := by
      refine h0.2 fun j => ?_
      have h1 := hq.1 j
      have h2 : 0 ≤ s j := hv _
      simp only [Pi.zero_apply]
      omega
    have hat0 : ∀ x, 0 ≤ walkAt n v ω x := by
      intro x
      unfold walkAt
      split_ifs
      · have h2 : walkQ n v ω = q := hqs
        rw [h2]
        exact hq0 _
      · exact le_rfl
    exact ⟨P1_WalkMaps_count_nonneg _ _ _ (hat0 _), P1_WalkMaps_count_nonneg _ _ _ (hat0 _)⟩

theorem P1_WalkMaps_holds (𝓜 : Set Model) : P1_WalkMaps 𝓜 := by
  intro _ _
  refine ⟨fun lam _ n v => ?_, fun lam _ n _ => P1_WalkMaps_add lam n⟩
  refine ⟨P1_WalkMaps_preserve lam n v, P1_WalkMaps_measurable_walkQ n v, ?_⟩
  exact (P1_WalkMaps_measurable_count 1 {false} _ (P1_WalkMaps_measurable_walkAt n v _)).prodMk
    (P1_WalkMaps_measurable_count n {true} _ (P1_WalkMaps_measurable_walkAt n v _))

end ArwHyper
