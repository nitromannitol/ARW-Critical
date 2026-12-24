/-
The piece `Embeddings` (l.327-331 of driven.tex): the number of copies per site of a strongly
connected digraph in large cubes is a polynomial in `d` of degree at most half the number of edges.

Proof. In the limit one counts the copies which send a fixed vertex to `0`. Such a copy uses some
set of axes; the copies using a given set of `a` axes are as many as the copies into `ℤ^a` which
use all axes. Every used axis is crossed by two different edges, so `2a` is at most the number of
edges. Hence the count is `∑_{a ≤ |E|/2} C(d,a) N_a`.
-/
import HighDim.Pieces
import HighDim.Shared

open Filter ArwMonotonicity ArwDensity
open scoped Topology Classical

namespace ArwHighDim

namespace Embed

/-! ### Cubes: the boundary does not count -/

/-! ### Adjacency -/

theorem adj_sub {d : ℕ} (x a b : Site d) : Adj (a - x) (b - x) ↔ Adj a b := by
  simp [Adj]

theorem adj_add {d : ℕ} (x a b : Site d) : Adj (x + a) (x + b) ↔ Adj a b := by
  simp [Adj, add_sub_add_left_eq_sub]

theorem adj_abs_le {d : ℕ} {x y : Site d} (h : Adj x y) (j : Fin d) : |x j - y j| ≤ 1 := by
  have h1 : (x j - y j).natAbs ≤ 1 :=
    h ▸ Finset.single_le_sum (f := fun k => (x k - y k).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h1

/-- Two adjacent sites differ in at most one coordinate. -/
theorem adj_card_ne {d : ℕ} {x y : Site d} (h : Adj x y) :
    (Finset.univ.filter fun j => x j ≠ y j).card ≤ 1 := by
  rw [Finset.card_eq_sum_ones]
  refine le_trans (Finset.sum_le_sum (g := fun k => (x k - y k).natAbs) fun j hj => ?_)
    (le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) (le_of_eq h))
  have := (Finset.mem_filter.mp hj).2
  omega

/-! ### Copies which send a fixed vertex to `0` -/

section Copies
variable {k : ℕ} (E : Finset (Fin k × Fin k)) (v0 : Fin k) (B : ℕ)

def IsCopy {d : ℕ} (g : Fin k → Site d) : Prop :=
  Function.Injective g ∧ ∀ e ∈ E, Adj (g e.1) (g e.2)

/-- The copies with `v0` at `0`, inside the box of radius `B`. -/
noncomputable def rooted (d : ℕ) : Finset (Fin k → Site d) :=
  (Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(B : ℤ)) B).filter
    fun g => g v0 = 0 ∧ IsCopy E g

/-- Those which use every axis. -/
noncomputable def full (a : ℕ) : Finset (Fin k → Site a) :=
  (rooted E v0 B a).filter fun g => ∀ j, ∃ i, g i j ≠ 0

/-- The axes used by a copy. -/
noncomputable def supp {d : ℕ} (g : Fin k → Site d) : Finset (Fin d) :=
  Finset.univ.filter fun j => ∃ i, g i j ≠ 0

theorem mem_rooted {d : ℕ} {g : Fin k → Site d} :
    g ∈ rooted E v0 B d ↔ (∀ i j, |g i j| ≤ (B : ℤ)) ∧ g v0 = 0 ∧ IsCopy E g := by
  simp only [rooted, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

/-- A vertex reached from `v0` is at a distance which does not depend on the copy or on `d`. -/
theorem bound_of_reach {i : Fin k}
    (h : Relation.ReflTransGen (fun u v => (u, v) ∈ E) v0 i) :
    ∃ n : ℕ, ∀ (d : ℕ) (g : Fin k → Site d), (∀ e ∈ E, Adj (g e.1) (g e.2)) →
      ∀ j, |g i j - g v0 j| ≤ (n : ℤ) := by
  induction h with
  | refl => exact ⟨0, fun d g _ j => by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, fun d g hg j => ?_⟩
    have h1 := abs_le.mp (adj_abs_le (hg _ hbc) j)
    have h2 := abs_le.mp (hn d g hg j)
    simp only at h1
    rw [abs_le]
    omega

/-- The copies in a cube are the translates of the rooted copies. -/
theorem card_copies {d : ℕ} (w : ℕ)
    (hB : ∀ g : Fin k → Site d, g v0 = 0 → (∀ e ∈ E, Adj (g e.1) (g e.2)) →
      ∀ i j, |g i j| ≤ (B : ℤ)) :
    (Finset.univ.filter fun f : Fin k → cube d w =>
        Function.Injective f ∧ ∀ e ∈ E, Adj (f e.1 : Site d) (f e.2)).card
      = ∑ g ∈ rooted E v0 B d, ((cube d w).filter fun x => ∀ i, x + g i ∈ cube d w).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun f _ => ⟨fun i => (f i : Site d) - (f v0 : Site d), (f v0 : Site d)⟩) ?_ ?_ ?_
  · intro f hf
    obtain ⟨-, hinj, hadj⟩ := Finset.mem_filter.mp hf
    have hadj' : ∀ e ∈ E, Adj ((f e.1 : Site d) - (f v0 : Site d)) ((f e.2 : Site d) - (f v0 : Site d)) :=
      fun e he => (adj_sub _ _ _).mpr (hadj e he)
    rw [Finset.mem_sigma, mem_rooted, Finset.mem_filter]
    refine ⟨⟨hB _ (sub_self _) hadj', sub_self _, fun a b hab => ?_, hadj'⟩, (f v0).2, fun i => ?_⟩
    · exact hinj (Subtype.ext (sub_left_injective hab))
    · simp only [add_sub_cancel]; exact (f i).2
  · intro f _ f' _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    funext i
    have h1 := congrFun h.1 i
    rw [h.2] at h1
    exact Subtype.ext (sub_left_injective h1)
  · rintro ⟨g, x⟩ hgx
    rw [Finset.mem_sigma, mem_rooted, Finset.mem_filter] at hgx
    obtain ⟨⟨_, hg0, hinj, hadj⟩, _, hx⟩ := hgx
    dsimp only at hg0 hinj hadj hx
    refine ⟨fun i => ⟨x + g i, hx i⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun a b hab => hinj ?_, fun e he => ?_⟩
      · exact add_left_cancel (congrArg Subtype.val hab)
      · exact (adj_add _ _ _).mpr (hadj e he)
    · have h0 : x + g v0 = x := by rw [hg0, add_zero]
      simp only [h0, add_sub_cancel_left]

/-- The copies using a given set of `a` axes are the copies into `ℤ^a` using all axes. -/
theorem card_supp_eq (d : ℕ) (A : Finset (Fin d)) :
    ((rooted E v0 B d).filter fun g => supp g = A).card = (full E v0 B A.card).card := by
  set ι := A.orderEmbOfFin rfl with hι
  have hinj : Function.Injective ι := ι.injective
  have hrange : ∀ j : Fin d, j ∈ A ↔ ∃ t, ι t = j := fun j => by
    rw [← Finset.mem_coe, ← A.range_orderEmbOfFin rfl]; rfl
  let X : (Fin k → Site A.card) → (Fin k → Site d) := fun h i => Function.extend ι (h i) 0
  have hon : ∀ h i t, X h i (ι t) = h i t := fun h i t => hinj.extend_apply _ _ _
  have hoff : ∀ h i j, j ∉ A → X h i j = 0 := fun h i j hj =>
    Function.extend_apply' _ _ _ (fun hex => hj ((hrange j).mpr hex))
  have hadj : ∀ h a b, Adj (X h a) (X h b) ↔ Adj (h a) (h b) := by
    intro h a b
    have : ∑ t, (h a t - h b t).natAbs = ∑ j, (X h a j - X h b j).natAbs := by
      refine Fintype.sum_of_injective ι hinj _ _ (fun j hj => ?_) (fun t => ?_)
      · have hjA : j ∉ A := fun hjA => hj ((hrange j).mp hjA)
        simp [hoff h _ j hjA]
      · simp [hon]
    simp only [Adj, this]
  have hXinj : Function.Injective X := by
    intro h h' e
    funext i t
    have := congrFun (congrFun e i) (ι t)
    rwa [hon, hon] at this
  have hXcopy : ∀ h, IsCopy E (X h) ↔ IsCopy E h := by
    intro h
    have hI : Function.Injective (X h) ↔ Function.Injective h := by
      have : X h = (fun x : Site A.card => Function.extend ι x 0) ∘ h := rfl
      rw [this]
      refine ⟨Function.Injective.of_comp, fun hh => Function.Injective.comp ?_ hh⟩
      intro x y e
      funext t
      exact (hinj.extend_apply _ _ _).symm.trans ((congrFun e (ι t)).trans (hinj.extend_apply _ _ _))
    exact and_congr hI (forall₂_congr fun e _ => hadj h _ _)
  have hX0 : ∀ h, X h v0 = 0 ↔ h v0 = 0 := by
    intro h
    constructor
    · intro e; funext t; rw [← hon h v0 t, e]; rfl
    · intro e; funext j
      by_cases hj : j ∈ A
      · obtain ⟨t, rfl⟩ := (hrange j).mp hj
        rw [hon, e]; rfl
      · exact hoff h _ j hj
  have hXB : ∀ h, (∀ i j, |X h i j| ≤ (B : ℤ)) ↔ ∀ i t, |h i t| ≤ (B : ℤ) := by
    intro h
    constructor
    · intro H i t; rw [← hon h i t]; exact H i (ι t)
    · intro H i j
      by_cases hj : j ∈ A
      · obtain ⟨t, rfl⟩ := (hrange j).mp hj
        rw [hon]; exact H i t
      · rw [hoff h i j hj]; simp
  have hXsupp : ∀ h, supp (X h) = A ↔ ∀ t, ∃ i, h i t ≠ 0 := by
    intro h
    constructor
    · intro e t
      have : ι t ∈ supp (X h) := e.symm ▸ (hrange _).mpr ⟨t, rfl⟩
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp this).2
      exact ⟨i, by rwa [hon] at hi⟩
    · intro H
      ext j
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        by_contra hj
        exact hi (hoff h i j hj)
      · intro hj
        obtain ⟨t, rfl⟩ := (hrange j).mp hj
        obtain ⟨i, hi⟩ := H t
        exact ⟨i, by rwa [hon]⟩
  symm
  refine Finset.card_bij (fun h _ => X h) (fun h hh => ?_) (fun h _ h' _ e => hXinj e)
    (fun g hg => ?_)
  · rw [full, Finset.mem_filter, mem_rooted] at hh
    rw [Finset.mem_filter, mem_rooted, hXB, hX0, hXcopy, hXsupp]
    exact hh
  · rw [Finset.mem_filter, mem_rooted] at hg
    obtain ⟨h0, hh0⟩ : ∃ h0 : Fin k → Site A.card, ∀ i t, h0 i t = g i (ι t) :=
      ⟨fun i t => g i (ι t), fun _ _ => rfl⟩
    have hXg : X h0 = g := by
      funext i j
      by_cases hj : j ∈ A
      · obtain ⟨t, rfl⟩ := (hrange j).mp hj
        exact (hon h0 i t).trans (hh0 i t)
      · refine (hoff h0 i j hj).trans ?_
        by_contra hne
        exact hj (hg.2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Ne.symm hne⟩)
    refine ⟨h0, ?_, hXg⟩
    rw [full, Finset.mem_filter, mem_rooted, ← hXB h0, ← hX0 h0, ← hXcopy h0, ← hXsupp h0, hXg]
    exact hg

/-- In a strongly connected digraph a function which changes along one edge changes along
another one too. -/
theorem exists_second (hpath : ∀ a b, Relation.ReflTransGen (fun u v => (u, v) ∈ E) a b)
    (φ : Fin k → ℤ) {e : Fin k × Fin k} (he : φ e.1 ≠ φ e.2) :
    ∃ e' ∈ E, e' ≠ e ∧ φ e'.1 ≠ φ e'.2 := by
  by_contra hcon
  push Not at hcon
  have key : ∀ x, Relation.ReflTransGen (fun u v => (u, v) ∈ E) e.2 x → φ x = φ e.2 := by
    intro x hx
    induction hx with
    | refl => rfl
    | @tail b c _ hbc ih =>
      by_cases h : (b, c) = e
      · have hb : b = e.1 := congrArg Prod.fst h
        exact absurd (hb ▸ ih) he
      · exact (hcon (b, c) hbc h).symm.trans ih
  exact he (key _ (hpath _ _))

/-- Every used axis is crossed by two edges. -/
theorem two_mul_le_of_full (hpath : ∀ a b, Relation.ReflTransGen (fun u v => (u, v) ∈ E) a b)
    {a : ℕ} {g : Fin k → Site a} (hg : g ∈ full E v0 B a) : 2 * a ≤ E.card := by
  rw [full, Finset.mem_filter, mem_rooted] at hg
  obtain ⟨⟨_, hg0, _, hadj⟩, hfull⟩ := hg
  have htwo : ∀ j : Fin a, 2 ≤ (E.filter fun e => g e.1 j ≠ g e.2 j).card := by
    intro j
    have hfirst : ∃ e ∈ E, g e.1 j ≠ g e.2 j := by
      by_contra hcon
      push Not at hcon
      have key : ∀ x, Relation.ReflTransGen (fun u v => (u, v) ∈ E) v0 x → g x j = 0 := by
        intro x hx
        induction hx with
        | refl => simp [hg0]
        | @tail b c _ hbc ih => exact (hcon (b, c) hbc).symm.trans ih
      obtain ⟨i, hi⟩ := hfull j
      exact hi (key i (hpath _ _))
    obtain ⟨e, he, hne⟩ := hfirst
    obtain ⟨e', he', hee, hne'⟩ := exists_second E hpath (fun x => g x j) hne
    exact Finset.one_lt_card.mpr
      ⟨e', Finset.mem_filter.mpr ⟨he', hne'⟩, e, Finset.mem_filter.mpr ⟨he, hne⟩, hee⟩
  calc 2 * a = ∑ _j : Fin a, 2 := by simp [mul_comm]
    _ ≤ ∑ j : Fin a, (E.filter fun e => g e.1 j ≠ g e.2 j).card :=
        Finset.sum_le_sum fun j _ => htwo j
    _ = ∑ e ∈ E, (Finset.univ.filter fun j => g e.1 j ≠ g e.2 j).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
    _ ≤ ∑ _e ∈ E, 1 := Finset.sum_le_sum fun e he => adj_card_ne (hadj e he)
    _ = E.card := (Finset.card_eq_sum_ones E).symm

/-- The rooted copies, sorted by the set of axes used. -/
theorem card_rooted (d : ℕ) :
    (rooted E v0 B d).card
      = ∑ m ∈ Finset.range (d + 1), d.choose m * (full E v0 B m).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := supp) (t := Finset.univ.powerset)
    (fun g _ => Finset.mem_powerset.mpr (Finset.subset_univ _))]
  simp only [card_supp_eq]
  rw [Finset.sum_powerset_apply_card (fun m => (full E v0 B m).card), Finset.card_univ,
    Fintype.card_fin]
  simp only [smul_eq_mul]

end Copies

end Embed

open Embed in
theorem Embeddings_holds : Embeddings := by
  intro k E hne _ hstrong hverts
  obtain ⟨e0, _⟩ := hne
  set v0 := e0.1
  have hpath : ∀ a b, Relation.ReflTransGen (fun u v => (u, v) ∈ E) a b := fun a b =>
    hstrong a (by rw [hverts]; exact Finset.mem_univ _) b (by rw [hverts]; exact Finset.mem_univ _)
  choose n hn using fun i => bound_of_reach E v0 (hpath v0 i)
  set B := ∑ i, n i with hBdef
  have hB : ∀ (d : ℕ) (g : Fin k → Site d), g v0 = 0 → (∀ e ∈ E, Adj (g e.1) (g e.2)) →
      ∀ i j, |g i j| ≤ (B : ℤ) := by
    intro d g hg0 hadj i j
    have h := hn i d g hadj j
    rw [hg0] at h
    simp only [Pi.zero_apply, sub_zero] at h
    exact h.trans (by
      exact_mod_cast Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  set N : ℕ → ℕ := fun a => (full E v0 B a).card with hN
  have hN0 : ∀ a, E.card / 2 < a → N a = 0 := by
    intro a ha
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun g hg => ?_)
    have := two_mul_le_of_full E v0 B hpath hg
    omega
  set P : Polynomial ℝ := ∑ m ∈ Finset.range (E.card / 2 + 1),
    Polynomial.C ((N m : ℝ) / m.factorial) * descPochhammer ℝ m with hP
  refine ⟨P, ?_, fun d _ => ?_⟩
  · have : P.natDegree ≤ E.card / 2 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [descPochhammer_natDegree]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    omega
  have heval : P.eval (d : ℝ) = ((rooted E v0 B d).card : ℝ) := by
    have h1 : P.eval (d : ℝ) = ∑ m ∈ Finset.range (E.card / 2 + 1), (d.choose m : ℝ) * N m := by
      rw [hP, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose]
      have : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      push_cast
      field_simp
    have h2 : ((rooted E v0 B d).card : ℝ)
        = ∑ m ∈ Finset.range (d + 1), (d.choose m : ℝ) * N m := by
      rw [card_rooted]; push_cast; rfl
    rw [h1, h2]
    set M := max (E.card / 2) d
    rw [Finset.sum_subset (Finset.range_mono (show E.card / 2 + 1 ≤ M + 1 by omega)),
      Finset.sum_subset (Finset.range_mono (show d + 1 ≤ M + 1 by omega))]
    · intro m _ hm
      rw [Finset.mem_range] at hm
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · intro m _ hm
      rw [Finset.mem_range] at hm
      rw [hN0 m (by omega)]
      simp
  rw [heval]
  have hsum : Tendsto (fun w : ℕ => ∑ g ∈ rooted E v0 B d,
        (((cube d w).filter fun x => ∀ i, x + g i ∈ cube d w).card : ℝ) / (w : ℝ) ^ d)
      atTop (𝓝 (∑ _g ∈ rooted E v0 B d, (1 : ℝ))) :=
    tendsto_finsetSum _ fun g hg => by
      convert tendsto_translates g B ((mem_rooted E v0 B).mp hg).1
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  refine hsum.congr fun w => ?_
  rw [← Finset.sum_div, ← Nat.cast_sum, ← card_copies E v0 B w (hB d)]

end ArwHighDim
