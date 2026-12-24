import StoredChips.Claims.LeastSolutions
import StoredChips.PopComparison
import ArwStacks.LeastExists

/-!
Least solutions for states with heights.

Taken from `ArwStacks/LeastSolves.lean`, `LeastMonotone.lean`, `LeastExists.lean` and
`LeastRestrict.lean`. What changes: `z - b(z)` differs from `z` by at most the bound of the heights instead of `1`.
-/

open MeasureTheory ProbabilityTheory
open scoped Classical
open ArwStacks

namespace HeightStacks

universe u v

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht] [MeasurableSingletonClass Ht]
  {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

omit [Fintype V] [DecidableEq V] in
lemma bit_bounds (b : Bits Ht V) (z : V → ℤ) (i : V) :
    0 ≤ bit b z i ∧ bit b z i ≤ (topHgt Ht : ℤ) :=
  ⟨Int.natCast_nonneg _, Int.ofNat_le.2 (hgt_le _)⟩

variable (net : Net V A) (ν : Measure (Bits Ht V))

/-! ### Existence -/

/-- Supersolutions of `z = t + arr (f z)` for `f` monotone and within `M` of the identity. It
follows from the walk, `f = id`, with the sources `t + M` and `t - M`. -/
lemma least_of_bounded (h : net.Transient) {e : Dirs A} (he : Least.Freq net e) (t : V → ℤ)
    (f : (V → ℤ) → V → ℤ) (hf : Monotone f) (M : ℤ) (hlo : ∀ z i, z i - M ≤ f z i)
    (hhi : ∀ z i, f z i ≤ z i + M) :
    ∃ z, IsLeast {z | ∀ j, t j + net.arr e (f z) j ≤ z j} z := by
  have walk : ∀ s : V → ℤ, ∃ q, IsLeast {q | ∀ j, s j + net.arr e q j ≤ q j} q := fun s =>
    Least.least_of_freq net h he s id monotone_id fun z i => by simp
  obtain ⟨q1, hq1, -⟩ := walk fun j => t j + M
  obtain ⟨q0, -, hq0⟩ := walk fun j => t j - M
  refine Least.exists_isLeast (S := {z | ∀ j, t j + net.arr e (f z) j ≤ z j})
    ⟨fun j => q1 j - M, fun j => ?_⟩ (fun z hz w hw j => le_min ?_ ?_)
    (-∑ i, |q0 i + M|) fun z hz i => ?_
  · have h2 : f (fun j => q1 j - M) ≤ q1 := fun i =>
      (hhi _ i).trans_eq (sub_add_cancel _ _)
    have h3 : net.arr e (f fun j => q1 j - M) j ≤ net.arr e q1 j := Least.arr_mono net e h2 j
    have h4 : t j + M + net.arr e q1 j ≤ q1 j := hq1 j
    show t j + net.arr e (f fun j => q1 j - M) j ≤ q1 j - M
    omega
  · exact (add_le_add le_rfl (Least.arr_mono net e (hf inf_le_left) j)).trans (hz j)
  · exact (add_le_add le_rfl (Least.arr_mono net e (hf inf_le_right) j)).trans (hw j)
  · have hmem : (fun j => z j - M) ∈ {q | ∀ j, t j - M + net.arr e q j ≤ q j} := fun j => by
      have h2 : (fun j => z j - M) ≤ f z := fun i => hlo z i
      have h3 : net.arr e (fun j => z j - M) j ≤ net.arr e (f z) j := Least.arr_mono net e h2 j
      have h4 := hz j
      show t j - M + net.arr e (fun j => z j - M) j ≤ z j - M
      omega
    have h5 : q0 i ≤ z i - M := hq0 hmem i
    have h6 : |q0 i + M| ≤ ∑ i, |q0 i + M| :=
      Finset.single_le_sum (f := fun i => |q0 i + M|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h7 := neg_abs_le (q0 i + M)
    omega

theorem LeastExists_holds : LeastExists net ν := by
  intro hν h
  have : IsProbabilityMeasure ν := hν.prob
  have : IsProbabilityMeasure net.dirLaw := by
    unfold ArwStacks.Net.dirLaw
    infer_instance
  have hae : ∀ᵐ ω ∂Net.law net ν, Least.Freq net ω.1 :=
    Measure.quasiMeasurePreserving_fst.ae (Least.ae_freq net)
  filter_upwards [hae] with ω he t
  have hb := bit_bounds ω.2
  refine ⟨?_, ?_, ?_⟩
  · refine least_of_bounded net h he t (dep ω.2) (fun _ _ hz => dep_mono _ hz) (topHgt Ht)
      (fun z i => ?_) (fun z i => ?_)
    all_goals
      have := hb z i
      simp only [dep, Pi.sub_apply]
      omega
  · exact Least.least_of_freq net h he t id monotone_id fun z i => by simp
  · have hset : {z | t ≤ Net.H net ω z} = {z | ∀ j, t j + net.arr ω.1 (dL ω.2 z) j ≤ z j} := by
      ext z
      refine forall_congr' fun j => ?_
      simp only [Net.H, Pi.sub_apply]
      exact le_sub_iff_add_le
    rw [hset]
    refine least_of_bounded net h he t (dL ω.2)
      (fun _ _ hz => sub_le_sub_right (dep_mono _ hz) _) (topHgt Ht) (fun z i => ?_) (fun z i => ?_)
    all_goals
      have := hb z i
      have := hb 0 i
      simp only [dL, dep, Pi.sub_apply, Pi.zero_apply]
      omega

/-! ### A least supersolution is a solution -/

theorem LeastSolves_holds : LeastSolves Ht net := by
  intro ω t z
  refine ⟨fun hz j => ?_, fun hz j => ?_, fun hz => ?_⟩
  · have hw : (fun j => t j + net.arr ω.1 (dep ω.2 z) j) ≤ z := hz.1
    have hmem : Net.Super net ω t fun j => t j + net.arr ω.1 (dep ω.2 z) j := fun j =>
      add_le_add le_rfl (Least.arr_mono net _ (dep_mono _ hw) j)
    exact le_antisymm (hw j) (hz.2 hmem j)
  · have hw : (fun j => t j + net.arr ω.1 z j) ≤ z := hz.1
    have hmem : net.Super0 ω.1 t fun j => t j + net.arr ω.1 z j := fun j =>
      add_le_add le_rfl (Least.arr_mono net _ hw j)
    exact le_antisymm (hw j) (hz.2 hmem j)
  · set w : V → ℤ := fun j => t j + net.arr ω.1 (dL ω.2 z) j with hwdef
    have hw : w ≤ z := fun j => by
      have h := hz.1 j
      simp only [Net.H, Pi.sub_apply] at h
      simp only [hwdef]
      omega
    have hmem : t ≤ Net.H net ω w := fun j => by
      have hd : dL ω.2 w ≤ dL ω.2 z := sub_le_sub_right (dep_mono _ hw) _
      have h := Least.arr_mono net ω.1 hd j
      simp only [Net.H, Pi.sub_apply, hwdef] at h ⊢
      omega
    have he : z = w := le_antisymm (hz.2 hmem) hw
    funext j
    have h := congrFun he j
    simp only [hwdef] at h
    simp only [Net.H, Pi.sub_apply]
    omega

/-! ### Monotonicity in the source -/

theorem LeastMonotone_holds : LeastMonotone Ht net := by
  intro ω t t' z z' htt
  refine ⟨fun hz hz' => ?_, fun hz hz' => ?_, fun hz hz' => ?_⟩
  · have h : z ≤ z' := hz.2 fun j => (add_le_add (htt j) le_rfl).trans (hz'.1 j)
    exact ⟨h, dep_mono ω.2 h⟩
  · exact hz.2 fun j => (add_le_add (htt j) le_rfl).trans (hz'.1 j)
  · exact hz.2 (htt.trans hz'.1)

/-! ### Restriction to a set of sites -/

omit [Fintype V] [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
private lemma restrict_head (S : Finset V) (i j : S) (a : A i.1) :
    (Net.restrict net S).head i a = some j ↔ net.head i.1 a = some j.1 := by
  change (net.head i.1 a).bind (fun k => if h : k ∈ S then some (⟨k, h⟩ : S) else none) = some j ↔ _
  constructor
  · intro e
    obtain ⟨k, hk, hkj⟩ := Option.bind_eq_some_iff.1 e
    by_cases hks : k ∈ S
    · rw [dite_eq_left hks, Option.some_inj] at hkj
      rw [hk, ← hkj]
    · rw [dite_eq_right hks] at hkj
      exact absurd hkj (by simp)
  · intro e
    rw [e, Option.bind_some, dite_eq_left j.2]

private lemma arr_split (S : Finset V) (e : Dirs A) (y : V → ℤ) (j : S) :
    net.arr e y j.1 = (Net.restrict net S).arr (fun i : S => e i.1) (fun i : S => y i.1) j +
      ∑ i ∈ Sᶜ, count (e i) {a | net.head i a = some j.1} (y i) := by
  unfold ArwStacks.Net.arr
  rw [← Finset.sum_add_sum_compl S]
  congr 1
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : {a : A i.1 | (Net.restrict net S).head i a = some j}
      = {a : A i.1 | net.head i.1 a = some j.1} := by
    ext a
    exact restrict_head net S i j a
  exact (congrArg (fun s => count (e i.1) s (y i.1)) hs).symm

theorem LeastRestrict_holds : LeastRestrict Ht net := by
  intro S ω t z hz
  have hdep : ∀ w : S → ℤ, ∀ y : V → ℤ, (∀ i : S, y i.1 = w i) →
      (fun i : S => dep ω.2 y i.1) = dep (restrictEnv S ω).2 w := by
    intro w y h
    funext i
    simp only [dep, bit, Pi.sub_apply, h]
    rfl
  constructor
  · intro j
    have h := hz.1 j.1
    rw [arr_split net S, hdep (fun i => z i.1) z fun _ => rfl] at h
    change t j.1 + _ + (Net.restrict net S).arr (fun i : S => ω.1 i.1) _ j ≤ z j.1
    omega
  · intro w hw j
    set y : V → ℤ := fun i => if h : i ∈ S then min (w ⟨i, h⟩) (z i) else z i with hy
    have hyz : y ≤ z := fun i => by
      simp only [hy]
      split_ifs with h
      · exact min_le_right _ _
      · exact le_rfl
    have hmem : Net.Super net ω t y := by
      intro k
      have hmono : t k + net.arr ω.1 (dep ω.2 y) k ≤ z k :=
        (add_le_add le_rfl (Least.arr_mono net _ (dep_mono _ hyz) k)).trans (hz.1 k)
      by_cases hk : k ∈ S
      · have hyk : y k = min (w ⟨k, hk⟩) (z k) := by simp only [hy, dite_eq_left hk]
        rw [hyk]
        refine le_min ?_ hmono
        have h1 := hw ⟨k, hk⟩
        rw [arr_split net S ω.1 (dep ω.2 y) ⟨k, hk⟩,
          hdep (fun i => y i.1) y fun _ => rfl]
        have h2 : (Net.restrict net S).arr (fun i : S => ω.1 i.1)
              (dep (restrictEnv S ω).2 fun i => y i.1) ⟨k, hk⟩
            ≤ (Net.restrict net S).arr (fun i : S => ω.1 i.1)
              (dep (restrictEnv S ω).2 w) ⟨k, hk⟩ := by
          refine Least.arr_mono _ _ (dep_mono _ fun i => ?_) _
          simp only [hy, dite_eq_left i.2]
          exact min_le_left _ _
        have h3 : ∑ i ∈ Sᶜ, count (ω.1 i) {a | net.head i a = some k} (dep ω.2 y i)
            = ∑ i ∈ Sᶜ, count (ω.1 i) {a | net.head i a = some k} (dep ω.2 z i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hiS : i ∉ S := Finset.mem_compl.1 hi
          have hyi : y i = z i := by simp only [hy, dite_eq_right hiS]
          simp only [dep, bit, Pi.sub_apply, hyi]
        rw [h3]
        change t k + _ + (Net.restrict net S).arr (fun i : S => ω.1 i.1)
          (dep (restrictEnv S ω).2 w) ⟨k, hk⟩ ≤ w ⟨k, hk⟩ at h1
        change (_ : ℤ) ≤ w ⟨k, hk⟩
        dsimp only at *
        omega
      · have hyk : y k = z k := by simp only [hy, dite_eq_right hk]
        rw [hyk]
        exact hmono
    have h := hz.2 hmem j.1
    refine h.trans ?_
    simp only [hy, dite_eq_left j.2]
    exact min_le_left _ _

theorem T1b_holds : T1b := by
  intro Ht _ _ _ _ V _ _ A _ _ _ net
  exact ⟨PopCompare_holds net, LeastSolves_holds net, LeastMonotone_holds net,
    LeastRestrict_holds net, fun ν => LeastExists_holds net ν⟩

#print axioms T1b_holds

end HeightStacks
