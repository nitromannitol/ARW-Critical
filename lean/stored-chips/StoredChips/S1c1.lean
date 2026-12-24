import StoredChips.Network
import ArwStacks.S1c1
import StoredChips.S1c2

/-
Taken from `lean/arw-stacks/ArwStacks/S1c1.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
Departures close to `-m` in each direction near a subset `A` trap the departures on `A` between the departures of
the walk on `A` with the sources of `-(m + k)` and `-(m - k)` particles per exit.
-/

open MeasureTheory
open scoped Classical

open ArwMonotonicity ArwDensity

open ArwStacks

namespace HeightStacks

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

namespace Trap

open HeightStacks.Restriction
open ArwStacks.Restriction (sub equiv)
open ArwStacks.Trap (rev nbr_inj nbr_rev nbr_eq_iff adj_nbr mid exits_split)

variable {d : ℕ} {V A : Finset (Site d)}

variable [NeZero d]

lemma head_eq_some (W : Finset (Site d)) (i j : W) (a : Fin d × Bool) :
    (gridNet d W).head i a = some j ↔ nbr (i : Site d) a = j := by
  change (if hh : nbr (i : Site d) a ∈ W then some (⟨_, hh⟩ : W) else none) = some j ↔ _
  by_cases hh : nbr (i : Site d) a ∈ W
  · rw [dite_eq_left hh, Option.some_inj, Subtype.ext_iff]
  · rw [dite_eq_right hh]
    exact ⟨fun e => by simp at e, fun e => absurd (e ▸ j.2) hh⟩

variable (h : A ⊆ V)

lemma head_restrict (i j : sub A V) (a : Fin d × Bool) :
    ((gridNet d V).restrict (sub A V)).head i a = some j ↔
      (gridNet d A).head (equiv h i) a = some (equiv h j) := by
  rw [head_eq_some]
  change ((gridNet d V).head i.1 a).bind
      (fun k => if hk : k ∈ sub A V then some (⟨k, hk⟩ : sub A V) else none) = some j ↔
    nbr (i.1.1 : Site d) a = j.1.1
  constructor
  · intro e
    obtain ⟨k, hk, hkj⟩ := Option.bind_eq_some_iff.1 e
    by_cases hks : k ∈ sub A V
    · rw [dite_eq_left hks, Option.some_inj] at hkj
      rw [head_eq_some] at hk
      rw [hk, ← hkj]
    · rw [dite_eq_right hks] at hkj
      exact absurd hkj (by simp)
  · intro e
    have hk : (gridNet d V).head i.1 a = some j.1 := (head_eq_some V _ _ _).2 e
    rw [hk, Option.bind_some, dite_eq_left j.2]

lemma arr_relab (ω : GridEnv Ht d V) (y : sub A V → ℤ) (a : A) :
    (gridNet d A).arr (resEnv h ω).1 (fun x => y ((equiv h).symm x)) a
      = ((gridNet d V).restrict (sub A V)).arr (restrictEnv (sub A V) ω).1 y ((equiv h).symm a) := by
  unfold Net.arr
  refine (Fintype.sum_equiv (equiv h) _ _ fun i => ?_).symm
  have hs : {c : Fin d × Bool | ((gridNet d V).restrict (sub A V)).head i c
        = some ((equiv h).symm a)}
      = {c : Fin d × Bool | (gridNet d A).head (equiv h i) c = some a} := by
    ext c
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, head_restrict h, Equiv.apply_symm_apply]
  change count (ω.1 i.1) _ (y i) = count (ω.1 i.1) _ (y ((equiv h).symm (equiv h i)))
  rw [(equiv h).symm_apply_apply]
  exact congrArg (fun s => count _ s _) hs

lemma super_relab (ω : GridEnv Ht d V) (t w : sub A V → ℤ) :
    (gridNet d A).Super (resEnv h ω) (fun x => t ((equiv h).symm x))
        (fun x => w ((equiv h).symm x)) ↔
      ((gridNet d V).restrict (sub A V)).Super (restrictEnv (sub A V) ω) t w := by
  have e : ∀ a : A,
      (gridNet d A).arr (resEnv h ω).1 (dep (resEnv h ω).2 fun x => w ((equiv h).symm x)) a
        = ((gridNet d V).restrict (sub A V)).arr (restrictEnv (sub A V) ω).1
            (dep (restrictEnv (sub A V) ω).2 w) ((equiv h).symm a) := fun a =>
    arr_relab h ω (dep (restrictEnv (sub A V) ω).2 w) a
  unfold Net.Super
  constructor
  · intro H j
    have := H (equiv h j)
    rw [e, (equiv h).symm_apply_apply] at this
    exact this
  · intro H a
    rw [e]
    exact H _

lemma isLeast_relab (ω : GridEnv Ht d V) (t w : sub A V → ℤ)
    (H : IsLeast {w | ((gridNet d V).restrict (sub A V)).Super (restrictEnv (sub A V) ω) t w} w) :
    IsLeast {x | (gridNet d A).Super (resEnv h ω) (fun x => t ((equiv h).symm x)) x}
      (fun x => w ((equiv h).symm x)) := by
  refine ⟨(super_relab h ω t w).2 H.1, fun x hx a => ?_⟩
  have hx' : x = fun a => (fun i => x (equiv h i)) ((equiv h).symm a) := by
    funext a
    simp
  rw [Set.mem_ofPred_eq, hx', super_relab h ω t (fun i => x (equiv h i))] at hx
  have := H.2 hx ((equiv h).symm a)
  simpa using this

/-- The particles which arrive at `j` from outside `A` are a sum over the directions from `j`. -/
lemma inflow (ω : GridEnv Ht d V) (y : V → ℤ) (j : V) (hj : (j : Site d) ∈ A) (lo hi : ℤ)
    (hc : ∀ i ∈ nearSet V A, ∀ a : Fin d × Bool,
      lo ≤ count (ω.1 i) {a} (y i) ∧ count (ω.1 i) {a} (y i) ≤ hi) :
    (mid V A j.1).card * lo
        ≤ ∑ i ∈ (sub A V)ᶜ, count (ω.1 i) {a | (gridNet d V).head i a = some j} (y i) ∧
      ∑ i ∈ (sub A V)ᶜ, count (ω.1 i) {a | (gridNet d V).head i a = some j} (y i)
        ≤ (mid V A j.1).card * hi := by
  set g : V → ℤ := fun i => count (ω.1 i) {a | (gridNet d V).head i a = some j} (y i) with hg
  have hmem : ∀ b : mid V A j.1, nbr (j : Site d) b.1 ∈ V := fun b =>
    (Finset.mem_filter.1 b.2).2.1
  set f : mid V A j.1 → V := fun b => ⟨nbr (j : Site d) b.1, hmem b⟩ with hf
  have finj : Function.Injective f := fun b b' e =>
    Subtype.ext (nbr_inj _ (congrArg (fun v : V => (v : Site d)) e))
  have himg : ∑ i ∈ (sub A V)ᶜ, g i = ∑ b : mid V A j.1, g (f b) := by
    rw [← Finset.sum_image (f := g) (g := f) (s := Finset.univ) finj.injOn]
    symm
    refine Finset.sum_subset (fun i hi' => ?_) (fun i hi' hni => ?_)
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hi'
      rw [Finset.mem_compl]
      exact fun hs => (Finset.mem_filter.1 b.2).2.2 (Finset.mem_filter.1 hs).2
    · have he : {a : Fin d × Bool | (gridNet d V).head i a = some j} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun a ha => hni ?_
        rw [Set.mem_ofPred_eq, head_eq_some] at ha
        have hb : nbr (j : Site d) (rev a) = i := by rw [← ha]; exact nbr_rev _ _
        have hiA : (i : Site d) ∉ A := fun hA =>
          Finset.mem_compl.1 hi' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hA⟩)
        have hbm : rev a ∈ mid V A j.1 :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hb]; exact ⟨i.2, hiA⟩⟩
        exact Finset.mem_image.2 ⟨⟨rev a, hbm⟩, Finset.mem_univ _, Subtype.ext hb⟩
      simp only [hg, he]
      simp [ArwStacks.count]
  have hterm : ∀ b : mid V A j.1, lo ≤ g (f b) ∧ g (f b) ≤ hi := by
    intro b
    have hs : {a : Fin d × Bool | (gridNet d V).head (f b) a = some j} = {rev b.1} := by
      ext a
      rw [Set.mem_ofPred_eq, head_eq_some, Set.mem_singleton_iff]
      exact nbr_eq_iff _ _ _ _ rfl
    have hnear : f b ∈ nearSet V A := Or.inr ⟨j, hj, adj_nbr _ _⟩
    simp only [hg, hs]
    exact hc _ hnear _
  rw [himg]
  constructor
  · have := Finset.card_nsmul_le_sum Finset.univ (fun b => g (f b)) lo fun b _ => (hterm b).1
    simpa using this
  · have := Finset.sum_le_card_nsmul Finset.univ (fun b => g (f b)) hi fun b _ => (hterm b).2
    simpa using this

end Trap

open ArwStacks.Restriction (sub equiv) in
open ArwStacks.Trap (mid exits_split) in
open HeightStacks.Trap HeightStacks.Restriction in
theorem S1c1_holds
    (hRes : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), LeastRestrict Ht (gridNet d V))
    (hMono : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), LeastMonotone Ht (gridNet d V)) : S1c1 Ht := by
  intro d _ V A h ω ξ m k q z hex hz hc hq x
  have hc' : ∀ i ∈ nearSet V A, ∀ a : Fin d × Bool,
      -(m : ℤ) - k ≤ count (ω.1 i) {a} (dep ω.2 z i) ∧
        count (ω.1 i) {a} (dep ω.2 z i) ≤ -(m : ℤ) + k := by
    intro i hi a
    have h1 := abs_le.1 ((hc i hi a).trans hq)
    have h2 : -(k : ℤ) ≤ count (ω.1 i) {a} (dep ω.2 z i) + m := by exact_mod_cast h1.1
    have h3 : count (ω.1 i) {a} (dep ω.2 z i) + m ≤ (k : ℤ) := by exact_mod_cast h1.2
    constructor <;> omega
  have hL := isLeast_relab h ω _ _ (hRes d V (sub A V) ω (src V ξ m) z hz)
  set s : A → ℤ := fun a => src V ξ m ((equiv h).symm a).1 +
    ∑ i ∈ (sub A V)ᶜ, count (ω.1 i)
      {c | (gridNet d V).head i c = some ((equiv h).symm a).1} (dep ω.2 z i) with hs
  have hbounds : ∀ m' : ℤ, ∀ a : A,
      src A (fun x => ξ ⟨x, h x.2⟩) m' a
        = (hgt (ξ ⟨a.1, h a.2⟩) : ℤ) - m' * exits V ⟨a.1, h a.2⟩
            - m' * (mid V A a.1).card := by
    intro m' a
    unfold src
    rw [exits_split h a]
    push_cast
    ring
  have hsa : ∀ a : A,
      src A (fun x => ξ ⟨x, h x.2⟩) (m + k) a ≤ s a ∧
        s a ≤ src A (fun x => ξ ⟨x, h x.2⟩) (m - k) a := by
    intro a
    have hin := inflow (V := V) (A := A) ω (dep ω.2 z) ⟨a.1, h a.2⟩ a.2 _ _ hc'
    have e1 : s a = (hgt (ξ ⟨a.1, h a.2⟩) : ℤ) - (m : ℤ) * exits V ⟨a.1, h a.2⟩ +
        ∑ i ∈ (sub A V)ᶜ, count (ω.1 i)
          {c | (gridNet d V).head i c = some ⟨a.1, h a.2⟩} (dep ω.2 z i) := rfl
    have hke : (0 : ℤ) ≤ (k : ℤ) * exits V ⟨a.1, h a.2⟩ := by positivity
    rw [hbounds, hbounds, e1]
    constructor
    · nlinarith [hin.1]
    · nlinarith [hin.2]
  obtain ⟨wl, hwl⟩ := hex (src A (fun x => ξ ⟨x, h x.2⟩) (m + k))
  obtain ⟨wu, hwu⟩ := hex (src A (fun x => ξ ⟨x, h x.2⟩) (m - k))
  have hy : ∀ (t : A → ℤ) (w : A → ℤ),
      IsLeast {x | (gridNet d A).Super (resEnv h ω) t x} w →
        (gridNet d A).ysol (resEnv h ω) t = dep (resEnv h ω).2 w := by
    intro t w hw
    have hex' : ∃ z, IsLeast {x | (gridNet d A).Super (resEnv h ω) t x} z := ⟨w, hw⟩
    unfold Net.ysol Net.zsol least
    rw [dite_eq_left hex', hex'.choose_spec.unique hw]
  have hlow := (hMono d A (resEnv h ω) _ s wl _ (fun a => (hsa a).1)).1 hwl hL
  have hupp := (hMono d A (resEnv h ω) s _ _ wu (fun a => (hsa a).2)).1 hL hwu
  rw [hy _ _ hwl, hy _ _ hwu]
  exact ⟨hlow.2 x, hupp.2 x⟩

end HeightStacks
