import HighDim.Pieces
import HighDim.Shared

/-!
The counting bound (`eq:count`, l.276-279). The connected tuples of families through a fixed site
with `n` slot occurrences have total walk weight at most a constant times `d` to the power
`-⌈n/2⌉`. The count: an adjacent tuple uses at most `n/2` axes, and its sites lie within `n` of
the fixed site in each of them.
-/

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

section
variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}

private theorem cnt_mem_tunion (τ : List (Finset (Spec V ℓ))) (S : Spec V ℓ) :
    S ∈ tunion τ ↔ ∃ F ∈ τ, S ∈ F := by
  induction τ with
  | nil => simp [tunion]
  | cons F τ ih =>
    have h : tunion (F :: τ) = F ∪ tunion τ := rfl
    rw [h, Finset.mem_union, ih]
    simp

private theorem cnt_slots_sub {τ : List (Finset (Spec V ℓ))} {F : Finset (Spec V ℓ)}
    (hF : F ∈ τ) : slots F ⊆ slots (tunion τ) := by
  intro a ha
  obtain ⟨S, hS, haS⟩ := (mem_slots F a).1 ha
  exact (mem_slots _ a).2 ⟨S, (cnt_mem_tunion τ S).2 ⟨F, hF, hS⟩, haS⟩

private theorem cnt_tslots_le {M : ℕ} {τ : List (Finset (Spec V ℓ))} (h : Bounded M τ) :
    tslots τ ≤ M * (M * ℓ) := by
  have h1 : ∀ x ∈ τ.map (fun F => (slots F).card), x ≤ M * ℓ := by
    intro x hx
    obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hx
    calc (slots F).card ≤ ∑ S ∈ F, S.1.card := Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ F, ℓ := Finset.sum_le_sum fun S _ => S.2.card_le
      _ = F.card * ℓ := by simp
      _ ≤ M * ℓ := Nat.mul_le_mul_right _ (h.2.1 F hF)
  have h2 := List.sum_le_length_nsmul _ _ h1
  rw [List.length_map, smul_eq_mul] at h2
  exact h2.trans (Nat.mul_le_mul_right _ h.1)

private theorem cnt_prod_pow (c : ℝ) (τ : List (Finset (Spec V ℓ))) :
    (τ.map fun F => c ^ (slots F).card).prod = c ^ tslots τ := by
  induction τ with
  | nil => simp [tslots]
  | cons F τ ih =>
    have h2 : tslots (F :: τ) = (slots F).card + tslots τ := by simp [tslots]
    rw [List.map_cons, List.prod_cons, ih, h2, pow_add]

private theorem cnt_mem_fverts (F : Finset (Spec V ℓ)) (w : V) :
    w ∈ fverts F ↔ ∃ S ∈ F, w ∈ sverts S.1 := by
  simp only [fverts, sverts, Finset.mem_union, Finset.mem_image, mem_slots]
  constructor
  · rintro (⟨a, ⟨S, hS, ha⟩, rfl⟩ | ⟨a, ⟨S, hS, ha⟩, rfl⟩)
    · exact ⟨S, hS, Or.inl ⟨a, ha, rfl⟩⟩
    · exact ⟨S, hS, Or.inr ⟨a, ha, rfl⟩⟩
  · rintro ⟨S, hS, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩⟩
    · exact Or.inl ⟨a, ⟨S, hS, ha⟩, rfl⟩
    · exact Or.inr ⟨a, ⟨S, hS, ha⟩, rfl⟩

/-- In a connected tuple, a property which no arrow changes spreads from one site to all. -/
private theorem cnt_closed {τ : List (Finset (Spec V ℓ))} (hc : TConn τ) (U : V → Prop)
    (hU : ∀ a ∈ slots (tunion τ), (U a.1 ↔ U a.2.2)) {v : V} (hv : v ∈ fverts (tunion τ))
    (hUv : U v) : ∀ w ∈ fverts (tunion τ), U w := by
  have hspec : ∀ S ∈ tunion τ, ∀ x ∈ sverts S.1, ∀ y ∈ sverts S.1, (U x ↔ U y) := by
    intro S hS x hx y hy
    have h := S.2.strong x hx y hy
    clear hy
    induction h with
    | refl => exact Iff.rfl
    | tail _ hbc ih =>
      obtain ⟨a, ha, rfl, rfl⟩ := hbc
      exact ih.trans (hU a ((mem_slots _ a).2 ⟨S, hS, ha⟩))
  obtain ⟨S0, hS0, hv0⟩ := (cnt_mem_fverts _ _).1 hv
  set I := (tunion τ).image fun S => sverts S.1 with hI
  set K := I.filter fun A => ∀ x ∈ A, U x with hK
  have hK0 : sverts S0.1 ∈ K :=
    Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hS0,
      fun x hx => (hspec S0 hS0 v hv0 x hx).1 hUv⟩
  have hall : I ⊆ K := by
    by_contra h
    have hss : K ⊂ I := ⟨Finset.filter_subset _ _, h⟩
    obtain ⟨A, hA, B, hB, hAB⟩ := hc K hss ⟨_, hK0⟩
    rw [Finset.mem_sdiff] at hB
    obtain ⟨x, hxA, hxB⟩ := Finset.not_disjoint_iff.1 hAB
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hB.1
    exact hB.2 (Finset.mem_filter.2 ⟨hB.1,
      fun y hy => (hspec S hS x hxB y hy).1 ((Finset.mem_filter.1 hA).2 x hxA)⟩)
  intro w hw
  obtain ⟨S, hS, hwS⟩ := (cnt_mem_fverts _ _).1 hw
  exact (Finset.mem_filter.1 (hall (Finset.mem_image_of_mem _ hS))).2 w hwS

end

private theorem cnt_adj_unique {d : ℕ} {x y : Site d} (h : Adj x y) {i j : Fin d}
    (hi : x i ≠ y i) (hj : x j ≠ y j) : i = j := by
  by_contra hij
  have h2 : (x i - y i).natAbs + (x j - y j).natAbs ≤ ∑ k, (x k - y k).natAbs := by
    rw [← Finset.sum_pair (f := fun k => (x k - y k).natAbs) hij]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  unfold Adj at h
  omega

private theorem cnt_adj_le {d : ℕ} {x y : Site d} (h : Adj x y) (k : Fin d) :
    (x k - y k).natAbs ≤ 1 := by
  unfold Adj at h
  rw [← h]
  exact Finset.single_le_sum (f := fun k => (x k - y k).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)

section
variable {d ℓ : ℕ} {V : Finset (Site d)}

/-- A coordinate of two sites of a connected adjacent tuple differs by at most its number of
slot occurrences. -/
private theorem cnt_dist {τ : List (Finset (Spec V ℓ))} (hc : TConn τ)
    (hadj : ∀ a ∈ slots (tunion τ), Adj (a.1 : Site d) (a.2.2 : Site d)) {v w : V}
    (hv : v ∈ fverts (tunion τ)) (hw : w ∈ fverts (tunion τ)) (k : Fin d) :
    ((w : Site d) k - (v : Site d) k).natAbs ≤ tslots τ := by
  set x := (v : Site d) k with hx
  set y := (w : Site d) k with hy
  have hsub : Finset.Ioc (min x y) (max x y) ⊆
      (slots (tunion τ)).image fun a => min ((a.1 : Site d) k) ((a.2.2 : Site d) k) + 1 := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    by_contra hno
    have hU := cnt_closed hc (fun u : V => ((u : Site d) k < m ↔ x < m)) (fun a ha => by
      have h1 := cnt_adj_le (hadj a ha) k
      have h2 : min ((a.1 : Site d) k) ((a.2.2 : Site d) k) + 1 ≠ m :=
        fun h => hno (Finset.mem_image.2 ⟨a, ha, h⟩)
      have h3 : ((a.1 : Site d) k < m ↔ (a.2.2 : Site d) k < m) := by omega
      simp only [h3]) hv Iff.rfl w hw
    rw [← hy] at hU
    omega
  have h := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (card_slots_tunion_le τ))
  rw [Int.card_Ioc] at h
  omega

/-- A connected adjacent tuple uses every one of its axes twice. -/
private theorem cnt_axes {τ : List (Finset (Spec V ℓ))}
    (hadj : ∀ a ∈ slots (tunion τ), Adj (a.1 : Site d) (a.2.2 : Site d)) :
    2 * (Finset.univ.filter fun k : Fin d =>
      ∃ a ∈ slots (tunion τ), (a.1 : Site d) k ≠ (a.2.2 : Site d) k).card ≤ tslots τ := by
  set Ax := Finset.univ.filter fun k : Fin d =>
    ∃ a ∈ slots (tunion τ), (a.1 : Site d) k ≠ (a.2.2 : Site d) k with hAx
  set E := (slots (tunion τ)).image fun a => (a.1, a.2.2) with hE
  set f := fun k : Fin d => E.filter fun e => (e.1 : Site d) k ≠ (e.2 : Site d) k with hf
  have h2 : ∀ k ∈ Ax, 2 ≤ (f k).card := by
    intro k hk
    obtain ⟨a, ha, hne⟩ := (Finset.mem_filter.1 hk).2
    obtain ⟨S, hS, haS⟩ := (mem_slots _ a).1 ha
    by_contra hlt
    have h1 : (f k).card ≤ 1 := by omega
    have hmem : ∀ b ∈ S.1, (b.1 : Site d) k ≠ (b.2.2 : Site d) k → (b.1, b.2.2) ∈ f k :=
      fun b hb hbne => Finset.mem_filter.2
        ⟨Finset.mem_image.2 ⟨b, (mem_slots _ b).2 ⟨S, hS, hb⟩, rfl⟩, hbne⟩
    have hpath : ∀ z, Relation.ReflTransGen (fun p q => ∃ b ∈ S.1, b.1 = p ∧ b.2.2 = q) a.2.2 z →
        (z : Site d) k = (a.2.2 : Site d) k := by
      intro z hz
      induction hz with
      | refl => rfl
      | tail _ hbc ih =>
        obtain ⟨b, hb, rfl, rfl⟩ := hbc
        by_cases hbne : (b.1 : Site d) k = (b.2.2 : Site d) k
        · rw [← hbne, ih]
        · have heq := Finset.card_le_one.1 h1 _ (hmem b hb hbne) _ (hmem a haS hne)
          have h3 : b.1 = a.1 := (Prod.ext_iff.1 heq).1
          rw [h3] at ih
          exact absurd ih hne
    have hm1 : a.2.2 ∈ sverts S.1 :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ haS)
    have hm2 : a.1 ∈ sverts S.1 := Finset.mem_union_left _ (Finset.mem_image_of_mem _ haS)
    exact hne (hpath _ (S.2.strong _ hm1 _ hm2))
  have hdis : (Ax : Set (Fin d)).PairwiseDisjoint f := by
    intro k _ k' _ hkk
    refine Finset.disjoint_left.2 fun e he he' => hkk ?_
    obtain ⟨he1, hne⟩ := Finset.mem_filter.1 he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 he1
    exact cnt_adj_unique (hadj b hb) hne (Finset.mem_filter.1 he').2
  calc 2 * Ax.card = ∑ _k ∈ Ax, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ k ∈ Ax, (f k).card := Finset.sum_le_sum h2
    _ = (Ax.biUnion f).card := (Finset.card_biUnion hdis).symm
    _ ≤ E.card := Finset.card_le_card
        (Finset.biUnion_subset.2 fun k _ => Finset.filter_subset _ _)
    _ ≤ (slots (tunion τ)).card := Finset.card_image_le
    _ ≤ tslots τ := card_slots_tunion_le τ

end

private theorem cnt_card_lists {α : Type*} (s : Finset α) (M : ℕ) (G : Finset (List α))
    (h : ∀ τ ∈ G, τ.length ≤ M ∧ ∀ F ∈ τ, F ∈ s) : G.card ≤ (s.card + 1) ^ M := by
  have h1 : G.card ≤ (Fintype.piFinset fun _ : Fin M => Finset.insertNone s).card := by
    refine Finset.card_le_card_of_injOn (fun τ i => τ[i.val]?) (fun τ hτ => ?_)
      (fun τ hτ σ hσ e => ?_)
    · simp only [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_insertNone]
      intro F hF
      exact (h τ hτ).2 F (List.mem_of_getElem? hF)
    · refine List.ext_getElem? fun i => ?_
      by_cases hi : i < M
      · exact congrFun e ⟨i, hi⟩
      · rw [List.getElem?_eq_none ((h τ hτ).1.trans (not_lt.1 hi)),
          List.getElem?_eq_none ((h σ hσ).1.trans (not_lt.1 hi))]
  simpa using h1

/-- The number of tuples of at most `M` families over `q` sites is at most this. -/
private def cntBound (ℓ M q : ℕ) : ℕ := (2 ^ (2 ^ (q * ((ℓ + 1) * q))) + 1) ^ M

private theorem cntBound_mono (ℓ M : ℕ) {q q' : ℕ} (h : q ≤ q') :
    cntBound ℓ M q ≤ cntBound ℓ M q' := by
  unfold cntBound
  gcongr

private theorem cnt_card_tuples {V : Type} [Fintype V] [DecidableEq V] {ℓ M : ℕ} (R : Finset V)
    (G : Finset (List (Finset (Spec V ℓ))))
    (h : ∀ τ ∈ G, τ.length ≤ M ∧ ∀ w ∈ fverts (tunion τ), w ∈ R) :
    G.card ≤ cntBound ℓ M R.card := by
  set P := Finset.univ.filter fun S : Spec V ℓ =>
    S.1 ⊆ R ×ˢ ((Finset.univ : Finset (Fin (ℓ + 1))) ×ˢ R) with hP
  have hPc : P.card ≤ 2 ^ (R.card * ((ℓ + 1) * R.card)) := by
    have h1 : P.card ≤ (R ×ˢ ((Finset.univ : Finset (Fin (ℓ + 1))) ×ˢ R)).powerset.card :=
      Finset.card_le_card_of_injOn (fun S => S.1)
        (fun S hS => Finset.mem_powerset.2 (Finset.mem_filter.1 hS).2)
        Subtype.val_injective.injOn
    simpa using h1
  have h2 := cnt_card_lists P.powerset M G fun τ hτ => by
    refine ⟨(h τ hτ).1, fun F hF => Finset.mem_powerset.2 fun S hS => ?_⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a ha => ?_⟩
    have hSu : S ∈ tunion τ := (cnt_mem_tunion τ S).2 ⟨F, hF, hS⟩
    have h1 : a.1 ∈ R := (h τ hτ).2 _ ((cnt_mem_fverts _ _).2
      ⟨S, hSu, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)⟩)
    have h2 : a.2.2 ∈ R := (h τ hτ).2 _ ((cnt_mem_fverts _ _).2
      ⟨S, hSu, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)⟩)
    exact Finset.mem_product.2 ⟨h1, Finset.mem_product.2 ⟨Finset.mem_univ _, h2⟩⟩
  refine h2.trans ?_
  unfold cntBound
  rw [Finset.card_powerset]
  gcongr

private theorem cnt_choose {d h : ℕ} (hd : 1 ≤ d) (A : Finset (Fin d)) (hA : A.card ≤ h) :
    ∃ ax : Fin h → Fin d, ∀ k ∈ A, ∃ c, ax c = k := by
  refine ⟨fun c => if hc : c.val < A.card then (A.equivFin.symm ⟨c.val, hc⟩).1 else ⟨0, hd⟩,
    fun k hk => ?_⟩
  refine ⟨⟨(A.equivFin ⟨k, hk⟩).val, lt_of_lt_of_le (A.equivFin ⟨k, hk⟩).isLt hA⟩, ?_⟩
  simp

/-- **A6** (`eq:count`, l.276-279). -/
theorem Counting_holds : Counting := by
  intro ℓ M
  set N := M * (M * ℓ) with hN
  refine ⟨(cntBound ℓ M ((2 * N + 1) ^ N) : ℝ), fun d hd V v n T hT => ?_⟩
  set G := T.filter fun τ : List (Finset (Spec V ℓ)) =>
    ∀ a ∈ slots (tunion τ), Adj (a.1 : Site d) (a.2.2 : Site d) with hG
  have hw : ∀ i j : V, walkM d V i j =
      if Adj (i : Site d) (j : Site d) then 1 / (2 * (d : ℝ)) else 0 := fun i j => rfl
  have hsum : (∑ τ ∈ T, (τ.map fun F => ∏ a ∈ slots F, walkM d V a.1 a.2.2).prod)
      = G.card * (1 / (2 * (d : ℝ))) ^ n := by
    rw [← Finset.sum_filter_add_sum_filter_not T
      (fun τ : List (Finset (Spec V ℓ)) =>
        ∀ a ∈ slots (tunion τ), Adj (a.1 : Site d) (a.2.2 : Site d))]
    have hgood : ∀ τ ∈ G, (τ.map fun F => ∏ a ∈ slots F, walkM d V a.1 a.2.2).prod
        = (1 / (2 * (d : ℝ))) ^ n := by
      intro τ hτ
      obtain ⟨hτT, hadj⟩ := Finset.mem_filter.1 hτ
      have h1 : (τ.map fun F => ∏ a ∈ slots F, walkM d V a.1 a.2.2)
          = τ.map fun F => (1 / (2 * (d : ℝ))) ^ (slots F).card := by
        refine List.map_congr_left fun F hF => ?_
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun a ha => ?_
        rw [hw, ite_eq_left (hadj a (cnt_slots_sub hF ha))]
      rw [h1, cnt_prod_pow, (hT τ hτT).2.2]
    have hbad : ∀ τ ∈ T.filter (fun τ : List (Finset (Spec V ℓ)) =>
        ¬ ∀ a ∈ slots (tunion τ), Adj (a.1 : Site d) (a.2.2 : Site d)),
        (τ.map fun F => ∏ a ∈ slots F, walkM d V a.1 a.2.2).prod = 0 := by
      intro τ hτ
      obtain ⟨-, hn⟩ := Finset.mem_filter.1 hτ
      push Not at hn
      obtain ⟨a, ha, hna⟩ := hn
      obtain ⟨S, hS, haS⟩ := (mem_slots _ a).1 ha
      obtain ⟨F, hF, hSF⟩ := (cnt_mem_tunion τ S).1 hS
      refine List.prod_eq_zero (List.mem_map.2 ⟨F, hF, ?_⟩)
      exact Finset.prod_eq_zero ((mem_slots F a).2 ⟨S, hSF, haS⟩) (by rw [hw, ite_eq_right hna])
    rw [Finset.sum_congr rfl hgood, Finset.sum_eq_zero hbad, add_zero, Finset.sum_const,
      nsmul_eq_mul]
  rw [hsum]
  rcases G.eq_empty_or_nonempty with h0 | ⟨τ0, hτ0⟩
  · rw [h0, Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  have hnN : n ≤ N := by
    have h1 := hT τ0 (Finset.mem_filter.1 hτ0).1
    rw [← h1.2.2]
    exact cnt_tslots_le h1.1
  set h := n / 2 with hh
  set code : (Fin h → Fin d) → (Fin h → Fin (2 * n + 1)) → Site d := fun ax z k =>
    if hk : ∃ c, ax c = k then (v : Site d) k + ((z hk.choose).val : ℤ) - n
    else (v : Site d) k with hcode
  set R : (Fin h → Fin d) → Finset V := fun ax =>
    Finset.univ.filter fun w : V => ∃ z, code ax z = (w : Site d) with hR
  set Gax : (Fin h → Fin d) → Finset (List (Finset (Spec V ℓ))) := fun ax =>
    G.filter fun τ => ∀ w ∈ fverts (tunion τ), w ∈ R ax with hGax
  have hcover : G ⊆ Finset.univ.biUnion Gax := by
    intro τ hτ
    obtain ⟨hτT, hadj⟩ := Finset.mem_filter.1 hτ
    obtain ⟨hbd, hvτ, hsl⟩ := hT τ hτT
    have hax := cnt_axes hadj
    obtain ⟨ax, hax'⟩ := cnt_choose hd (Finset.univ.filter fun k : Fin d =>
      ∃ a ∈ slots (tunion τ), (a.1 : Site d) k ≠ (a.2.2 : Site d) k) (h := h) (by omega)
    refine Finset.mem_biUnion.2 ⟨ax, Finset.mem_univ _, Finset.mem_filter.2 ⟨hτ, fun w hwτ => ?_⟩⟩
    have hdist : ∀ k, ((w : Site d) k - (v : Site d) k).natAbs ≤ n :=
      fun k => hsl ▸ cnt_dist hbd.2.2 hadj hvτ hwτ k
    have hz : ∀ c, ((w : Site d) (ax c) - (v : Site d) (ax c) + n).toNat < 2 * n + 1 := by
      intro c
      have := hdist (ax c)
      omega
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun c => ⟨_, hz c⟩, funext fun k => ?_⟩
    simp only [hcode]
    split_ifs with hk
    · have h1 := hk.choose_spec
      have h2 := hdist k
      simp only [h1]
      omega
    · by_contra hne
      have hex : ∃ a ∈ slots (tunion τ), (a.1 : Site d) k ≠ (a.2.2 : Site d) k := by
        by_contra hno
        push Not at hno
        have hU := cnt_closed hbd.2.2 (fun u : V => (u : Site d) k = (v : Site d) k)
          (fun a ha => by simp only [hno a ha]) hvτ rfl w hwτ
        exact hne hU.symm
      exact hk (hax' k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hex⟩))
  have hone : ∀ ax, (Gax ax).card ≤ cntBound ℓ M ((2 * N + 1) ^ N) := by
    intro ax
    have hRc : (R ax).card ≤ (2 * n + 1) ^ h := by
      have h1 : (R ax).card ≤ (Finset.univ.image (code ax)).card := by
        refine Finset.card_le_card_of_injOn (fun w => (w : Site d)) (fun w hwR => ?_)
          Subtype.val_injective.injOn
        obtain ⟨z, hz⟩ := (Finset.mem_filter.1 hwR).2
        exact Finset.mem_image.2 ⟨z, Finset.mem_univ _, hz⟩
      exact h1.trans (Finset.card_image_le.trans (by simp))
    refine (cnt_card_tuples (R ax) (Gax ax) fun τ hτ => ?_).trans (cntBound_mono ℓ M ?_)
    · obtain ⟨hτG, hτR⟩ := Finset.mem_filter.1 hτ
      exact ⟨(hT τ (Finset.mem_filter.1 hτG).1).1.1, hτR⟩
    · refine hRc.trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
  have hGc : G.card ≤ d ^ h * cntBound ℓ M ((2 * N + 1) ^ N) := by
    refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_sum fun ax _ => hone ax).trans (le_of_eq ?_)
    simp
  have hd0 : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set K := cntBound ℓ M ((2 * N + 1) ^ N) with hK
  have hG' : (G.card : ℝ) ≤ (2 * (d : ℝ)) ^ h * K := by
    have h1 : (G.card : ℝ) ≤ (d : ℝ) ^ h * K := by exact_mod_cast hGc
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) d]) _
  have hsplit : (2 * (d : ℝ)) ^ n = (2 * (d : ℝ)) ^ h * (2 * (d : ℝ)) ^ ((n + 1) / 2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hd0 _) (pow_pos hd0 _), hsplit]
  refine (mul_le_mul_of_nonneg_right hG' (pow_nonneg hd0.le _)).trans (le_of_eq ?_)
  ring

end ArwHighDim
