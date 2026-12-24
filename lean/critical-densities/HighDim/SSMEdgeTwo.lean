/-
The edge term of degree two of the stochastic sandpile is one: the piece `EdgeTwoSSM`. A
specification on one edge has an arrow in each direction, so only the whole edge carries one, and
the families with two slots are the single two-cycles.
-/
import HighDim.SSMPieces

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

private def e2E : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}

private theorem e2_mem (p q : Fin 2) (h : (p, q) ∈ e2E) :
    p = 0 ∧ q = 1 ∨ p = 1 ∧ q = 0 := by
  simpa [e2E] using h

private def e2S (k k' : Fin 3) : Finset (Slot (Fin 2) 2) := {(0, k, 1), (1, k', 0)}

private theorem e2_card (k k' : Fin 3) : (e2S k k').card = 2 :=
  Finset.card_pair (by simp)

private theorem e2_isSpec (k k' : Fin 3) : IsSpec (e2S k k') := by
  refine ⟨⟨(0, k, 1), by simp [e2S]⟩, (e2_card k k').le, ?_, ?_⟩
  · intro a ha b hb h1 _
    simp only [e2S, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first
        | rfl
        | exact absurd h1 (by simp)
  · intro u _ v _
    have h01 : Relation.ReflTransGen (fun p q => ∃ a ∈ e2S k k', a.1 = p ∧ a.2.2 = q) 0 1 :=
      .single ⟨(0, k, 1), by simp [e2S], rfl, rfl⟩
    have h10 : Relation.ReflTransGen (fun p q => ∃ a ∈ e2S k k', a.1 = p ∧ a.2.2 = q) 1 0 :=
      .single ⟨(1, k', 0), by simp [e2S], rfl, rfl⟩
    fin_cases u <;> fin_cases v
    exacts [.refl, h01, h10, .refl]

private def e2Spec (k k' : Fin 3) : Spec (Fin 2) 2 := ⟨e2S k k', e2_isSpec k k'⟩

/-- A specification on the edge is a two-cycle. -/
private theorem e2_eq (S : Spec (Fin 2) 2) (hS : ∀ a ∈ S.1, (a.1, a.2.2) ∈ e2E) :
    ∃ k k', S.1 = e2S k k' := by
  obtain ⟨a, ha⟩ := S.2.nonempty
  have hne : a.2.2 ≠ a.1 := by
    rcases e2_mem _ _ (hS a ha) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have h1 : a.2.2 ∈ sverts S.1 := Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
  have h2 : a.1 ∈ sverts S.1 := Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  obtain h | ⟨c, ⟨b, hb, hb1, _⟩, _⟩ := (S.2.strong _ h1 _ h2).cases_head
  · exact absurd h hne
  have key : ∀ x ∈ S.1, ∀ y ∈ S.1, x.1 = 0 → y.1 = 1 → ∃ k k', S.1 = e2S k k' := by
    intro x hx y hy hx0 hy1
    have ex : x = (0, x.2.1, 1) := by
      rcases e2_mem _ _ (hS x hx) with ⟨_, h⟩ | ⟨h, _⟩
      · exact Prod.ext hx0 (Prod.ext rfl h)
      · exact absurd (hx0.symm.trans h) (by decide)
    have ey : y = (1, y.2.1, 0) := by
      rcases e2_mem _ _ (hS y hy) with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd (hy1.symm.trans h) (by decide)
      · exact Prod.ext hy1 (Prod.ext rfl h)
    refine ⟨x.2.1, y.2.1, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro z hz
      simp only [e2S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · rwa [← ex]
      · rwa [← ey]
    · rw [e2_card]
      exact S.2.card_le
  rcases e2_mem _ _ (hS a ha) with ⟨h0, h⟩ | ⟨h0, h⟩
  · exact key a ha b hb h0 (hb1.trans h)
  · exact key b hb a ha (hb1.trans h) h0

private theorem e2_slots (k k' : Fin 3) : slots {e2Spec k k'} = e2S k k' := by
  simp [slots, e2Spec]

/-- One site: `r(1)` is `0` or `2`, according to the coin. -/
private theorem e2_P (t : ℝ) (k : Fin 3) :
    (ssmSite t {c | (k.val : ℤ) < cycleR c}).toReal
      = if k.val < 2 then 1 - tilt (1 / 2) t else 0 := by
  have hq : 0 ≤ tilt (1 / 2) t ∧ tilt (1 / 2) t ≤ 1 := tilt_mem (by norm_num) (by norm_num) t
  have hm : Measurable fun (h : Bool) (j : ℤ) => xor h (decide (Odd j)) := Measurable.of_discrete
  have hs : MeasurableSet {c : ℤ → Bool | (k.val : ℤ) < cycleR c} := by
    have h2 : Measurable fun c : ℤ → Bool => (c (-1), c 0) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    exact h2 (MeasurableSet.of_discrete (s := {p : Bool × Bool |
      (k.val : ℤ) < 1 + (if p.1 then 1 else 0) - (if p.2 then 1 else 0)}))
  have hpre : (fun (h : Bool) (j : ℤ) => xor h (decide (Odd j))) ⁻¹'
      {c : ℤ → Bool | (k.val : ℤ) < cycleR c} = if k.val < 2 then {false} else ∅ := by
    ext h
    have e1 : Odd (-1 : ℤ) := by decide
    cases h <;> fin_cases k <;> simp [cycleR, e1]
  rw [ssmSite, Measure.map_apply hm hs, hpre]
  split_ifs
  · rw [coin_toReal hq.1 hq.2]
    simp
  · simp

private theorem e2_bitP (k k' : Fin 3) (t : ℝ) :
    bitP ssmSite {e2Spec k k'} t
      = (ssmSite t {c | (k.val : ℤ) < cycleR c}).toReal
        * (ssmSite t {c | (k'.val : ℤ) < cycleR c}).toReal := by
  have h0 : nin (e2S k k') 0 = 1 := by
    simp [nin, e2S, Finset.filter_insert, Finset.filter_singleton]
  have h1 : nin (e2S k k') 1 = 1 := by
    simp [nin, e2S, Finset.filter_insert, Finset.filter_singleton]
  have hr : ∀ (b : Bits (Fin 2)) i, rr b i 1 = cycleR (b i) := fun b i => by simp [rr, cycleR]
  have hset : {b : Bits (Fin 2) | ∀ S ∈ ({e2Spec k k'} : Finset (Spec (Fin 2) 2)), ∀ a ∈ S.1,
        (a.2.1.val : ℤ) < rr b a.1 (nin S.1 a.1)}
      = Set.pi ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))
          (fun i => {c : ℤ → Bool | ((![k, k'] i).val : ℤ) < cycleR c}) := by
    ext b
    simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, Set.mem_pi, Finset.coe_univ,
      Set.mem_univ, true_implies, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    change (∀ a ∈ e2S k k', (a.2.1.val : ℤ) < rr b a.1 (nin (e2S k k') a.1)) ↔ _
    have hall : ∀ P : Slot (Fin 2) 2 → Prop,
        (∀ a ∈ e2S k k', P a) ↔ P (0, k, 1) ∧ P (1, k', 0) := fun P => by simp [e2S]
    rw [hall]
    dsimp only
    rw [h0, h1, hr, hr]
  unfold bitP bitsT
  rw [hset, Measure.infinitePi_pi, ENNReal.toReal_prod, Fin.prod_univ_two]
  · rfl
  intro i _
  have h2 : Measurable fun c : ℤ → Bool => (c (-1), c 0) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  exact h2 (MeasurableSet.of_discrete (s := {p : Bool × Bool |
    ((![k, k'] i).val : ℤ) < 1 + (if p.1 then 1 else 0) - (if p.2 then 1 else 0)}))

/-- A family of non-zero weight uses edges of `E` only, and each member does. -/
private theorem e2_spec_of (t : ℝ) (E : Finset (Fin 2 × Fin 2)) (F : Finset (Spec (Fin 2) 2))
    (h : cycleCo ssmSite t E F ≠ 0) :
    ∀ S ∈ F, ∀ a ∈ S.1, (a.1, a.2.2) ∈ E := by
  have h' : Consistent F ∧ usedEdges F ⊆ E := by
    by_contra hc
    exact h (by rw [cycleCo, edgeWt, ite_eq_right hc, mul_zero])
  intro S hS a ha
  exact h'.2 (Finset.mem_image.mpr ⟨a, Finset.mem_biUnion.mpr ⟨S, hS, ha⟩, rfl⟩)

private theorem e2_sub (F : Finset (Spec (Fin 2) 2)) (S : Spec (Fin 2) 2) (hS : S ∈ F) :
    S.1 ⊆ slots F := fun _ ha => Finset.mem_biUnion.mpr ⟨S, hS, ha⟩

private theorem e2_two (S : Spec (Fin 2) 2) (hS : ∀ a ∈ S.1, (a.1, a.2.2) ∈ e2E) :
    S.1.card = 2 := by
  obtain ⟨k, k', h⟩ := e2_eq S hS
  rw [h, e2_card]

private theorem e2_coef (t : ℝ) :
    coef (fun y => Real.log (Phic ssmSite 2 (ind e2E y) t)) 2
      = -(2 * (1 - tilt (1 / 2) t)) ^ 2 := by
  rw [cycle_leading ssmSite e2E t 2 (by decide)]
  swap
  · intro F hF h
    obtain ⟨S, hS⟩ := hF
    exact (e2_two S (e2_spec_of t e2E F h S hS)).ge.trans (Finset.card_le_card (e2_sub F S hS))
  have hco : ∀ k : Fin 3 × Fin 3,
      cycleCo ssmSite t e2E {e2Spec k.1 k.2} = -bitP ssmSite {e2Spec k.1 k.2} t := by
    intro k
    have hc : Consistent {e2Spec k.1 k.2} ∧ usedEdges {e2Spec k.1 k.2} ⊆ e2E := by
      constructor
      · intro a ha b hb h1 h2
        rw [e2_slots] at ha hb
        exact congrArg (fun a => a.2.2) ((e2_isSpec k.1 k.2).slot_inj a ha b hb h1 h2)
      · unfold usedEdges
        rw [e2_slots]
        simp [e2S, e2E]
    rw [cycleCo, edgeWt, ite_eq_left hc, Finset.card_singleton, pow_one, neg_one_mul]
  have hsum : ∑ F ∈ (Finset.univ : Finset (Spec (Fin 2) 2)).powerset.filter
        (fun F => (slots F).card = 2), cycleCo ssmSite t e2E F
      = ∑ k : Fin 3 × Fin 3, -bitP ssmSite {e2Spec k.1 k.2} t := by
    symm
    refine Finset.sum_of_injOn (fun k => {e2Spec k.1 k.2}) ?_ ?_ ?_ fun k _ => (hco k).symm
    · intro k _ j _ h
      have h1 : e2S k.1 k.2 = e2S j.1 j.2 := congrArg Subtype.val (Finset.singleton_injective h)
      have h2 : (0, k.1, 1) ∈ e2S j.1 j.2 := h1 ▸ by simp [e2S]
      have h3 : (1, k.2, 0) ∈ e2S j.1 j.2 := h1 ▸ by simp [e2S]
      simp [e2S] at h2 h3
      exact Prod.ext h2 h3
    · intro k _
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by rw [e2_slots, e2_card]⟩
    · intro F hF hnot
      by_contra h
      apply hnot
      have hc2 := (Finset.mem_filter.mp hF).2
      have h' := e2_spec_of t e2E F h
      have hne : F.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        simp [slots] at hc2
      obtain ⟨S, hS⟩ := hne
      have heq : ∀ T ∈ F, T.1 = slots F := fun T hT =>
        Finset.eq_of_subset_of_card_le (e2_sub F T hT) (by rw [hc2, e2_two T (h' T hT)])
      obtain ⟨k, k', hk⟩ := e2_eq S (h' S hS)
      refine ⟨(k, k'), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      have hSk : e2Spec k k' = S := Subtype.ext hk.symm
      show {e2Spec k k'} = F
      rw [hSk]
      symm
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hS, fun T hT => Subtype.ext ?_⟩
      rw [heq T hT, heq S hS]
  have hP : ∑ k : Fin 3, (ssmSite t {c | (k.val : ℤ) < cycleR c}).toReal
      = 2 * (1 - tilt (1 / 2) t) := by
    simp only [e2_P, Fin.sum_univ_three]
    simp
    ring
  rw [hsum, Finset.sum_neg_distrib, neg_inj, sq, ← hP, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  exact Finset.sum_congr rfl fun k _ => e2_bitP k.1 k.2 t

/-- A proper part of the edge carries no specification. -/
private theorem e2_proper (E' : Finset (Fin 2 × Fin 2)) (hE' : E' ⊆ e2E) (hne : E' ≠ e2E)
    (t : ℝ) : coef (fun y => Real.log (Phic ssmSite 2 (ind E' y) t)) 2 = 0 := by
  have h : ∀ F : Finset (Spec (Fin 2) 2), F.Nonempty → cycleCo ssmSite t E' F = 0 := by
    intro F hF
    by_contra hc
    obtain ⟨S, hS⟩ := hF
    have hmem := e2_spec_of t E' F hc S hS
    obtain ⟨k, k', hk⟩ := e2_eq S fun a ha => hE' (hmem a ha)
    have h01 : (0, 1) ∈ E' := hmem (0, k, 1) (by rw [hk]; simp [e2S])
    have h10 : (1, 0) ∈ E' := hmem (1, k', 0) (by rw [hk]; simp [e2S])
    refine hne (Finset.Subset.antisymm hE' ?_)
    exact Finset.insert_subset h01 (Finset.singleton_subset_iff.mpr h10)
  rw [cycle_leading ssmSite E' t 2 (by decide) fun F hF hc => absurd (h F hF) hc]
  refine Finset.sum_eq_zero fun F hF => h F ?_
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  simp [slots] at hF

theorem EdgeTwoSSM_holds : EdgeTwoSSM := by
  show kappaS 2 e2E = 1
  rw [kappaS, Finset.sum_eq_single e2E]
  rotate_left
  · intro E' hE' hne
    have h : (fun t => coef (fun y => Real.log (Phic ssmSite 2 (ind E' y) t)) 2)
        = fun _ => (0 : ℝ) :=
      funext fun t => e2_proper E' (Finset.mem_powerset.mp hE') hne t
    rw [h, deriv_const, mul_zero]
  · intro h
    exact absurd (Finset.mem_powerset_self _) h
  rw [Nat.sub_self, pow_zero, one_mul, funext e2_coef]
  have h0 := cycle_tilt_hasDerivAt (1 / 2)
  have hd := (((h0.const_sub 1).const_mul 2).pow 2).neg
  refine hd.deriv.trans ?_
  rw [tilt_zero]
  norm_num

end ArwHighDim
