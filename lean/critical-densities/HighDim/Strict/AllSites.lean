/-
The bound `eq:neg` as a finite sum, over all sites (l.232-237 of driven.tex).

The letters of one site after the other are replaced by independent coins of parameter `a`. A coin
belongs to one edge only, so its mean can be taken inside the factor of that edge: once the letters
of `i` are replaced, the indicator that `i` points to `j` is the number `a`.
-/
import HighDim.Strict.Pieces

open scoped Classical

namespace ArwHighDim.Strict

namespace AllSitesProof


variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty L]
  (head : V → L → Option V) (κ : ℝ) (T : Finset V) (f : V → L × L)

/-- The value of the end `i` of the edge towards `j`: the indicator that a letter at `i` points to
`j`, or `a` once the letters at `i` have been replaced. -/
noncomputable def w (i j : V) : ℝ :=
  if i ∈ T then hit (Fintype.card L)
  else if Points (A := fun _ => L) head f i j then 1 else 0

/-- The factor of one edge. -/
noncomputable def φ : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j => 1 - κ * (w head T f i j * w head T f j i), fun i j => by
    dsimp only
    rw [mul_comm (w head T f i j)]⟩

/-- The product over the edges which can be marked. -/
noncomputable def F : ℝ :=
  ∏ s ∈ (meetG (A := fun _ => L) head).edgeFinset, φ head κ T f s

lemma hit_mem : 0 ≤ hit (Fintype.card L) ∧ hit (Fintype.card L) ≤ 1 := by
  have h1 : (1 : ℝ) ≤ Fintype.card L := by exact_mod_cast Fintype.card_pos
  have h2 : 0 ≤ 1 / (Fintype.card L : ℝ) := by positivity
  have h3 : 1 / (Fintype.card L : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact h1
  have h4 : (1 - 1 / (Fintype.card L : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h5 := sq_nonneg (1 - 1 / (Fintype.card L : ℝ))
  unfold hit
  constructor <;> linarith

omit [Fintype V] in
lemma w_mem (i j : V) : 0 ≤ w head T f i j ∧ w head T f i j ≤ 1 := by
  unfold w
  split_ifs
  · exact hit_mem
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

omit [Fintype V] in
lemma φ_nonneg (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (s : Sym2 V) : 0 ≤ φ head κ T f s := by
  induction s using Sym2.ind with
  | _ i j =>
    change 0 ≤ 1 - κ * (w head T f i j * w head T f j i)
    have h1 := w_mem head T f i j
    have h2 := w_mem head T f j i
    have h3 : w head T f i j * w head T f j i ≤ 1 :=
      (mul_le_of_le_one_right h1.1 h2.2).trans h1.2
    have h4 : κ * (w head T f i j * w head T f j i) ≤ 1 :=
      (mul_le_of_le_one_right hκ0 h3).trans hκ1
    linarith

omit [Nonempty L] in
/-- Before any replacement the product is `(1 - κ) ^ M`. -/
lemma F_empty : F head κ ∅ f = (1 - κ) ^ marks (A := fun _ => L) head f := by
  have hsub : (markG (A := fun _ => L) head f).edgeFinset
      ⊆ (meetG (A := fun _ => L) head).edgeFinset := by
    rw [SimpleGraph.edgeFinset_subset_edgeFinset]
    intro i j h
    refine ⟨h.1, ?_, ?_⟩
    · rcases h.2.1 with h' | h' <;> exact ⟨_, h'⟩
    · rcases h.2.2 with h' | h' <;> exact ⟨_, h'⟩
  have hφ : ∀ s ∈ (meetG (A := fun _ => L) head).edgeFinset,
      φ head κ ∅ f s
        = if s ∈ (markG (A := fun _ => L) head f).edgeFinset then 1 - κ else 1 := by
    intro s
    induction s using Sym2.ind with
    | _ i j =>
      intro hs
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hs
      have hm : s(i, j) ∈ (markG (A := fun _ => L) head f).edgeFinset ↔
          Points (A := fun _ => L) head f i j ∧ Points (A := fun _ => L) head f j i := by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact and_iff_right hs.1
      change 1 - κ * (w head ∅ f i j * w head ∅ f j i) = _
      by_cases h1 : Points (A := fun _ => L) head f i j <;>
        by_cases h2 : Points (A := fun _ => L) head f j i <;>
        simp [w, hm, h1, h2]
  unfold F marks
  rw [Finset.prod_congr rfl hφ, Finset.prod_ite_mem, Finset.inter_eq_right.2 hsub,
    Finset.prod_const]

omit [Nonempty L] in
/-- After all replacements the product is the right side of `eq:neg`. -/
lemma F_univ : F head κ Finset.univ f
    = (1 - κ * hit (Fintype.card L) ^ 2) ^ (meetG (A := fun _ => L) head).edgeFinset.card := by
  unfold F
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun s _ => ?_
  induction s using Sym2.ind with
  | _ i j =>
    change 1 - κ * (w head Finset.univ f i j * w head Finset.univ f j i) = _
    simp [w, sq]

/-- One replacement, the letters of the other sites being fixed. -/
lemma step (h1 : OneSite)
    (hinj : ∀ i a b j, head i a = some j → head i b = some j → a = b)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (i : V) (hi : i ∉ T) :
    ∑ p : L × L, F head κ T (Function.update f i p)
      ≤ ∑ p : L × L, F head κ (insert i T) (Function.update f i p) := by
  set G := meetG (A := fun _ => L) head with hG
  set N := G.neighborFinset i with hN
  set ℓ : V → L := fun j =>
    if h : ∃ a, head i a = some j then h.choose else Classical.arbitrary L with hℓdef
  set c : L → ℝ := fun l => (head i l).elim 0 fun j => κ * w head T f j i with hcdef
  set a := hit (Fintype.card L) with ha
  set R := ∏ s ∈ G.edgeFinset.filter (fun s => i ∉ s), φ head κ T f s with hR
  have hadj : ∀ j ∈ N, G.Adj i j := fun j hj => (G.mem_neighborFinset i j).1 hj
  have hℓ : ∀ j ∈ N, head i (ℓ j) = some j := by
    intro j hj
    have h : ∃ a, head i a = some j := (hadj j hj).2.1
    simp only [hℓdef, dite_eq_left h]
    exact h.choose_spec
  have hℓinj : Set.InjOn ℓ N := by
    intro j hj k hk h
    have e := hℓ j hj
    rw [h, hℓ k hk] at e
    exact (Option.some.inj e).symm
  have hc : ∀ l, 0 ≤ c l ∧ c l ≤ 1 := by
    intro l
    simp only [hcdef]
    cases head i l with
    | none => exact ⟨le_rfl, zero_le_one⟩
    | some j =>
      have h := w_mem head T f j i
      exact ⟨mul_nonneg hκ0 h.1, (mul_le_of_le_one_right hκ0 h.2).trans hκ1⟩
  have hcℓ : ∀ j ∈ N, c (ℓ j) = κ * w head T f j i := by
    intro j hj
    simp only [hcdef, hℓ j hj, Option.elim_some]
  have himg : G.edgeFinset.filter (fun s => i ∈ s) = N.image fun j => s(i, j) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_image, hN, SimpleGraph.mem_neighborFinset,
      SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨hs, his⟩
      obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.1 his
      exact ⟨j, hs, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hj, Sym2.mem_mk_left i j⟩
  have hsplit : ∀ (U : Finset V) (g : V → L × L), F head κ U g
      = (∏ j ∈ N, φ head κ U g s(i, j))
        * ∏ s ∈ G.edgeFinset.filter (fun s => i ∉ s), φ head κ U g s := by
    intro U g
    unfold F
    rw [← hG, ← Finset.prod_filter_mul_prod_filter_not G.edgeFinset (fun s => i ∈ s), himg,
      Finset.prod_image fun j _ k _ h => Sym2.congr_right.1 h]
  -- the letters of another site are not changed
  have hw : ∀ (p : L × L) (j k : V), j ≠ i →
      w head T (Function.update f i p) j k = w head T f j k := by
    intro p j k hj
    by_cases h1 : j ∈ T <;>
      by_cases h2 : head j (f j).1 = some k ∨ head j (f j).2 = some k <;>
      simp [w, Points, Function.update_of_ne hj, h1, h2]
  have hw' : ∀ (p : L × L) (j k : V), j ≠ i →
      w head (insert i T) (Function.update f i p) j k = w head T f j k := by
    intro p j k hj
    by_cases h1 : j ∈ T <;>
      by_cases h2 : head j (f j).1 = some k ∨ head j (f j).2 = some k <;>
      simp [w, Points, h1, h2, hj]
  have hrest : ∀ (p : L × L), ∀ s ∈ G.edgeFinset.filter (fun s => i ∉ s),
      φ head κ T (Function.update f i p) s = φ head κ T f s ∧
      φ head κ (insert i T) (Function.update f i p) s = φ head κ T f s := by
    intro p s hs
    have his := (Finset.mem_filter.1 hs).2
    clear hs
    induction s using Sym2.ind with
    | _ j k =>
      have hj : j ≠ i := fun h => his (h ▸ Sym2.mem_mk_left j k)
      have hk : k ≠ i := fun h => his (h ▸ Sym2.mem_mk_right j k)
      constructor
      · change 1 - κ * (w head T _ j k * w head T _ k j) = 1 - κ * (w head T f j k * w head T f k j)
        rw [hw p j k hj, hw p k j hk]
      · change 1 - κ * (w head (insert i T) _ j k * w head (insert i T) _ k j)
          = 1 - κ * (w head T f j k * w head T f k j)
        rw [hw' p j k hj, hw' p k j hk]
  have hold : ∀ p : L × L, F head κ T (Function.update f i p)
      = (∏ j ∈ N, if p.1 = ℓ j ∨ p.2 = ℓ j then 1 - c (ℓ j) else 1) * R := by
    intro p
    rw [hsplit, hR]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := (hadj j hj).1.symm
      have hpt : Points (A := fun _ => L) head (Function.update f i p) i j
          ↔ p.1 = ℓ j ∨ p.2 = ℓ j := by
        simp only [Points, Function.update_self]
        constructor
        · rintro (h | h)
          · exact Or.inl (hinj i _ _ j h (hℓ j hj))
          · exact Or.inr (hinj i _ _ j h (hℓ j hj))
        · rintro (h | h)
          · exact Or.inl (h ▸ hℓ j hj)
          · exact Or.inr (h ▸ hℓ j hj)
      have hwi : w head T (Function.update f i p) i j
          = if p.1 = ℓ j ∨ p.2 = ℓ j then 1 else 0 := by
        simp only [w, ite_eq_right hi, hpt]
      change 1 - κ * (w head T _ i j * w head T _ j i) = _
      rw [hwi, hw p j i hji, hcℓ j hj]
      split_ifs <;> ring
    · exact Finset.prod_congr rfl fun s hs => (hrest p s hs).1
  have hnew : ∀ p : L × L, F head κ (insert i T) (Function.update f i p)
      = (∏ j ∈ N, (1 - c (ℓ j) * a)) * R := by
    intro p
    rw [hsplit, hR]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := (hadj j hj).1.symm
      have hwi : w head (insert i T) (Function.update f i p) i j = a := by
        simp only [w, Finset.mem_insert_self, ite_eq_left, ha]
      change 1 - κ * (w head (insert i T) _ i j * w head (insert i T) _ j i) = _
      rw [hwi, hw' p j i hji, hcℓ j hj]
      ring
    · exact Finset.prod_congr rfl fun s hs => (hrest p s hs).2
  have hR0 : 0 ≤ R := Finset.prod_nonneg fun s _ => φ_nonneg head κ T f hκ0 hκ1 s
  have hD : (0 : ℝ) < (Fintype.card L : ℝ) ^ 2 := by
    have : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
    positivity
  have hone := h1 L (N.image ℓ) c fun l _ => hc l
  rw [div_le_iff₀ hD, Finset.prod_image hℓinj] at hone
  simp only [Finset.prod_image hℓinj] at hone
  rw [Finset.sum_congr rfl fun p _ => hold p, Finset.sum_congr rfl fun p _ => hnew p,
    ← Finset.sum_mul, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right (hone.trans (le_of_eq ?_)) hR0
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, ha]
  push_cast
  ring

omit [Nonempty L] in
/-- The sum over all letters is the sum of the sums over the letters of one site. -/
lemma sum_update (g : (V → L × L) → ℝ) (i : V) :
    ∑ f, ∑ p : L × L, g (Function.update f i p) = (Fintype.card (L × L) : ℝ) * ∑ f, g f := by
  have hinv : Function.Involutive fun x : (V → L × L) × (L × L) =>
      (Function.update x.1 i x.2, x.1 i) := by
    intro x
    simp
  have h := Equiv.sum_comp (hinv.toPerm _) fun x : (V → L × L) × (L × L) => g x.1
  rw [← Fintype.sum_prod_type' fun f (p : L × L) => g (Function.update f i p)]
  refine h.trans ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  change ∑ _y : L × L, g f = _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end AllSitesProof

open AllSitesProof in
theorem AllSites_holds : AllSites := by
  intro h1 V L _ _ _ _ head hinj κ hκ0 hκ1
  have hstep : ∀ T : Finset V, ∑ f, F head κ ∅ f ≤ ∑ f, F head κ T f := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact le_rfl
    | insert i T hi ih =>
      refine ih.trans ?_
      have hc : (0 : ℝ) < (Fintype.card (L × L) : ℝ) := by exact_mod_cast Fintype.card_pos
      refine le_of_mul_le_mul_left ?_ hc
      rw [← sum_update (F head κ T) i, ← sum_update (F head κ (insert i T)) i]
      exact Finset.sum_le_sum fun f _ => step head κ T f h1 hinj hκ0 hκ1 i hi
  have h := hstep Finset.univ
  simp only [F_empty, F_univ] at h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_prod] at h
  have hD : (0 : ℝ) < ((Fintype.card L : ℝ) ^ 2) ^ Fintype.card V := by
    have : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
    positivity
  rw [div_le_iff₀ hD, mul_comm]
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

end ArwHighDim.Strict
