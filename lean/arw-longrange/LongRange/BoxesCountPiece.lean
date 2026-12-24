/-
Few long jumps among the unused ones: the exploration of the boxes does not read the categories of
level `n + 1` of the jumps which it does not use, so they can be drawn afresh.
-/
import LongRange.BoxTools
import LongRange.MarkLaws

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short
namespace BoxesCountProof

variable {d : ℕ} {sc : Scale} {ξ ξ' : Marks d} {n : ℕ}

/-! ### Drawing one coordinate afresh -/

section Resample

variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

private def Res (μ : Measure A) (ρ : Measure C) (R : A → C → A) : Prop :=
  MeasurePreserving (fun p : A × C => R p.1 p.2) (μ.prod ρ) μ

private lemma res_fst (α : Measure A) (β : Measure B) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] : Res (α.prod β) α (fun x c => (c, x.2)) := by
  have hm : Measurable fun p : (A × B) × A => (p.2, p.1.2) := by fun_prop
  refine ⟨hm, (Measure.prod_eq fun s t hs ht => ?_).symm⟩
  rw [Measure.map_apply hm (hs.prod ht)]
  have h : (fun p : (A × B) × A => (p.2, p.1.2)) ⁻¹' (s ×ˢ t) = (Set.univ ×ˢ t) ×ˢ s := by
    ext p
    simp [and_comm]
  rw [h, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, mul_comm]

private lemma res_snd {α : Measure A} {β : Measure B} {ρ : Measure C} [SFinite α] [SFinite β]
    [SFinite ρ] {R : B → C → B} (h : Res β ρ R) :
    Res (α.prod β) ρ (fun x c => (x.1, R x.2 c)) :=
  ((MeasurePreserving.id α).prod h).comp (measurePreserving_prodAssoc α β ρ)

private lemma res_left {α : Measure A} {β : Measure B} {ρ : Measure C} [SFinite α] [SFinite β]
    [SFinite ρ] {R : A → C → A} (h : Res α ρ R) :
    Res (α.prod β) ρ (fun x c => (R x.1 c, x.2)) :=
  (h.prod (MeasurePreserving.id β)).comp
    (((measurePreserving_prodAssoc α ρ β).symm _).comp
      (((MeasurePreserving.id α).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc α β ρ)))

private lemma res_pi {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)] {ρ : Measure C}
    [IsProbabilityMeasure ρ] (i : ι) {R : X i → C → X i} (h : Res (μ i) ρ R) :
    Res (Measure.infinitePi μ) ρ (fun ω c => Function.update ω i (R (ω i) c)) := by
  set U : (∀ i, X i) × X i → ∀ i, X i := fun p => Function.update p.1 i p.2 with hUdef
  have hUm : Measurable U := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [hUdef, Function.update_self]
      exact measurable_snd
    · simp only [hUdef, Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_fst
  have hU : MeasurePreserving U ((Measure.infinitePi μ).prod (μ i)) (Measure.infinitePi μ) := by
    refine ⟨hUm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
    rw [Measure.map_apply hUm (MeasurableSet.pi s.countable_toSet fun j _ => ht j)]
    by_cases hi : i ∈ s
    · have hp : U ⁻¹' Set.pi s t = (Set.pi (s.erase i) t) ×ˢ t i := by
        ext p
        simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, hUdef,
          Finset.mem_erase]
        constructor
        · intro hp
          refine ⟨fun j hj => ?_, ?_⟩
          · have := hp j hj.2
            rwa [Function.update_of_ne hj.1] at this
          · have := hp i hi
            rwa [Function.update_self] at this
        · intro hp j hj
          by_cases hji : j = i
          · subst hji
            rw [Function.update_self]
            exact hp.2
          · rw [Function.update_of_ne hji]
            exact hp.1 j ⟨hji, hj⟩
      rw [hp, Measure.prod_prod, Measure.infinitePi_pi μ fun j _ => ht j,
        Finset.prod_erase_mul s (fun j => μ j (t j)) hi]
    · have hp : U ⁻¹' Set.pi s t = (Set.pi s t) ×ˢ Set.univ := by
        ext p
        simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, hUdef,
          Set.mem_univ, and_true]
        refine forall_congr' fun j => forall_congr' fun hj => ?_
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
      rw [hp, Measure.prod_prod, Measure.infinitePi_pi μ fun j _ => ht j, measure_univ, mul_one]
  set f : (∀ i, X i) × C → ∀ i, X i := fun p => Function.update p.1 i (R (p.1 i) p.2) with hfdef
  have hfm : Measurable f :=
    hUm.comp (measurable_fst.prodMk (h.measurable.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)))
  have h1 := hU.prod (MeasurePreserving.id ρ)
  have h2 := hU.comp (((MeasurePreserving.id (Measure.infinitePi μ)).prod h).comp
    (measurePreserving_prodAssoc (Measure.infinitePi μ) (μ i) ρ))
  have h3 : f ∘ Prod.map U id = U ∘ (Prod.map id (fun p : X i × C => R p.1 p.2) ∘
      MeasurableEquiv.prodAssoc) := by
    funext p
    simp [hfdef, hUdef, MeasurableEquiv.prodAssoc]
  refine ⟨hfm, ?_⟩
  change Measure.map f _ = _
  rw [← h1.map_eq, Measure.map_map hfm h1.measurable, h3]
  exact h2.map_eq

end Resample

/-- The marks with the category of level `n + 1` of the jump `q` replaced. -/
private def setCat (n : ℕ) (q : Site d × ℕ) (ξ : Marks d) (c : Fin 3) : Marks d :=
  (ξ.1, Function.update ξ.2 q.1 (Function.update (ξ.2 q.1) q.2
    ((ξ.2 q.1 q.2).1, (Function.update (ξ.2 q.1 q.2).2.1 n (c, ((ξ.2 q.1 q.2).2.1 n).2),
      (ξ.2 q.1 q.2).2.2))))

private lemma res_setCat {lam : ℝ} (P : MarkLaws.Probs d lam sc) (n : ℕ) (q : Site d × ℕ) :
    Res (marksLaw d lam sc) (catLaw d sc (n + 1)) (setCat n q) := by
  have := P.coinS
  have := P.coinR
  have := P.catP n
  have := P.jump
  have hrest : IsProbabilityMeasure ((vLaw d sc (n + 1)).prod
      ((resLaw d sc (n + 1) (offset d sc (n + 1) q.1)).prod (zLaw d sc (n + 1)))) := by
    have := P.vP n
    have := P.resP n (offset d sc (n + 1) q.1)
    have := P.zP n
    infer_instance
  have := P.dP
  have := fun i => P.level i q.1
  have r1 : Res (levelLaw d sc (n + 1) q.1) (catLaw d sc (n + 1)) (fun p c => (c, p.2)) :=
    res_fst _ _
  have r2 := res_pi (μ := fun i => levelLaw d sc (i + 1) q.1) n r1
  have r3 := res_left (β := Measure.infinitePi fun N : ℕ => dLaw d sc N) r2
  have r4 := res_snd (α := coin (sOf lam)) r3
  have r5 := res_pi (μ := fun _ : ℕ => jumpLaw d lam sc q.1) q.2 r4
  have r6 := res_pi (μ := fun x : Site d => Measure.infinitePi fun _ : ℕ => jumpLaw d lam sc x)
    q.1 r5
  exact res_snd (α := Measure.infinitePi fun _ : Site d => coin (rOf lam)) r6

/-! ### What the exploration reads -/

/-- The two sets of marks differ only in categories of level `n + 1` of jumps in `W`. -/
private structure Same (n : ℕ) (W : List (Site d × ℕ)) (ξ ξ' : Marks d) : Prop where
  a : ξ'.1 = ξ.1
  s : ∀ x j, sigma ξ' x j = sigma ξ x j
  v : ∀ i q, vv ξ' i q = vv ξ i q
  z : ∀ i q, zz ξ' i q = zz ξ i q
  c : ∀ i q, 1 ≤ i → i ≤ n → cat ξ' i q = cat ξ i q
  top : ∀ q, q ∉ W → cat ξ' (n + 1) q = cat ξ (n + 1) q

private lemma Same.symm {W : List (Site d × ℕ)} (h : Same n W ξ ξ') : Same n W ξ' ξ :=
  ⟨h.a.symm, fun x j => (h.s x j).symm, fun i q => (h.v i q).symm, fun i q => (h.z i q).symm,
    fun i q h1 h2 => (h.c i q h1 h2).symm, fun q hq => (h.top q hq).symm⟩

private lemma setCat_apply (q q' : Site d × ℕ) (c : Fin 3) :
    (setCat n q ξ c).2 q'.1 q'.2 =
      if q' = q then ((ξ.2 q.1 q.2).1, (Function.update (ξ.2 q.1 q.2).2.1 n
        (c, ((ξ.2 q.1 q.2).2.1 n).2), (ξ.2 q.1 q.2).2.2))
      else ξ.2 q'.1 q'.2 := by
  obtain ⟨x, j⟩ := q
  obtain ⟨y, k⟩ := q'
  by_cases hx : y = x
  · subst hx
    by_cases hj : k = j
    · subst hj
      simp [setCat]
    · simp [setCat, hj]
  · simp [setCat, hx]

private lemma cat_setCat (q : Site d × ℕ) (c : Fin 3) : cat (setCat n q ξ c) (n + 1) q = c := by
  unfold cat
  rw [setCat_apply, ite_eq_left rfl]
  simp

private lemma same_setCat {W : List (Site d × ℕ)} {q : Site d × ℕ} (hq : q ∈ W) (c : Fin 3) :
    Same n W ξ (setCat n q ξ c) := by
  have hrest : ∀ i (q' : Site d × ℕ),
      (((setCat n q ξ c).2 q'.1 q'.2).2.1 i).2 = ((ξ.2 q'.1 q'.2).2.1 i).2 := by
    intro i q'
    rw [setCat_apply]
    split_ifs with h
    · subst h
      by_cases hi : i = n
      · subst hi
        simp
      · simp [Function.update_of_ne hi]
    · rfl
  have hcat : ∀ i (q' : Site d × ℕ), i ≠ n ∨ q' ≠ q →
      (((setCat n q ξ c).2 q'.1 q'.2).2.1 i).1 = ((ξ.2 q'.1 q'.2).2.1 i).1 := by
    intro i q' hne
    rw [setCat_apply]
    split_ifs with h
    · subst h
      have hi : i ≠ n := hne.resolve_right fun h => h rfl
      simp [Function.update_of_ne hi]
    · rfl
  refine ⟨rfl, fun x j => ?_, fun i q' => ?_, fun i q' => ?_, fun i q' h1 h2 => ?_,
    fun q' hq' => ?_⟩
  · unfold sigma
    rw [setCat_apply q (x, j)]
    split_ifs with h
    · subst h
      rfl
    · rfl
  · unfold vv
    rw [hrest]
  · unfold zz
    rw [hrest]
  · exact hcat _ _ (Or.inl (by omega))
  · exact hcat _ _ (Or.inr fun h => hq' (h ▸ hq))

private lemma emit_eq {W : List (Site d × ℕ)} (h : Same n W ξ ξ') (x : Site d) (γ : Bool) :
    emit ξ' x γ = emit ξ x γ := by
  unfold emit
  simp only [h.s]

private lemma run1_eq {W : List (Site d × ℕ)} (h : Same n W ξ ξ') (hn : 1 ≤ n) (e : Site d) :
    run1 sc ξ' e = run1 sc ξ e := by
  have hc : ∀ q, cat ξ' 1 q = cat ξ 1 q := fun q => h.c 1 q le_rfl hn
  have hs : step1 sc ξ' = step1 sc ξ := by
    funext s
    unfold step1
    simp only [h.a, h.v, emit_eq h, hc]
  unfold run1
  simp only [hs, emit_eq h, hc]

private lemma entrance_eq {W : List (Site d × ℕ)} (h : Same n W ξ ξ') (q : Site d × ℕ) (i : ℕ)
    (y : Site d) : entrance d sc ξ' q i y = entrance d sc ξ q i y := by
  induction i generalizing y with
  | zero => rfl
  | succ i ih => simp only [entrance, h.z, ih]

private lemma use_eq {W : List (Site d × ℕ)} (h : Same n W ξ ξ') {m : ℕ} {q : Site d × ℕ}
    (hc : cat ξ' (m + 1) q = cat ξ (m + 1) q) (child : Site d → Option (List (Site d × ℕ)))
    (t : List (Site d) × List (List (Site d × ℕ))) :
    useJump sc ξ' m child t q = useJump sc ξ m child t q := by
  unfold useJump
  simp only [hc, h.v, entrance_eq h]

private lemma trial_eq {W : List (Site d × ℕ)} (h : Same n W ξ ξ') (hn : 1 ≤ n) :
    ∀ l ≤ n, trial d sc ξ' l = trial d sc ξ l := by
  intro l
  induction l with
  | zero => exact fun _ => rfl
  | succ l ih =>
    intro hl
    funext y
    cases l with
    | zero =>
      show trial1 sc ξ' y = trial1 sc ξ y
      have hc : ∀ q, cat ξ' 1 q = cat ξ 1 q := fun q => h.c 1 q le_rfl hn
      unfold trial1 long1
      simp only [run1_eq h hn, hc]
    | succ l =>
      have hch := ih (by omega)
      have hc : ∀ q, cat ξ' (l + 1 + 1) q = cat ξ (l + 1 + 1) q := fun q =>
        h.c _ q (by omega) hl
      have hu : useJump sc ξ' (l + 1) (trial d sc ξ (l + 1)) =
          useJump sc ξ (l + 1) (trial d sc ξ (l + 1)) := by
        funext t q
        exact use_eq h (hc q) _ _
      have hrun : ∀ L₀, runUp sc ξ' (l + 1) (trial d sc ξ (l + 1)) y L₀ =
          runUp sc ξ (l + 1) (trial d sc ξ (l + 1)) y L₀ := by
        intro L₀
        have hst : stepUp sc ξ' (l + 1) (trial d sc ξ (l + 1)) =
            stepUp sc ξ (l + 1) (trial d sc ξ (l + 1)) := by
          funext s
          unfold stepUp
          simp only [hu]
        unfold runUp
        simp only [hu, hst]
      have hlong : ∀ s, longUp sc ξ' (l + 1) s = longUp sc ξ (l + 1) s := by
        intro s
        unfold longUp
        simp only [hc]
      show (trial d sc ξ' (l + 1) y).bind _ = (trial d sc ξ (l + 1) y).bind _
      rw [hch]
      congr 1
      funext L₀
      simp only [hrun, hlong]

private noncomputable def unused (d : ℕ) (sc : Scale) (n : ℕ) (s : StateUp d) : List (Site d × ℕ) :=
  s.done.flatMap fun L => L.drop (mOut d sc n / 2)

private lemma done_sub (child : Site d → Option (List (Site d × ℕ))) (s : StateUp d) :
    s.done ⊆ (stepUp sc ξ n child s).done := by
  unfold stepUp
  split_ifs
  · split
    · exact List.Subset.refl _
    · exact List.subset_append_left _ _
  · exact List.Subset.refl _

private lemma iter_done (child : Site d → Option (List (Site d × ℕ))) (s : StateUp d) {a b : ℕ}
    (h : a ≤ b) :
    ((stepUp sc ξ n child)^[a] s).done ⊆ ((stepUp sc ξ n child)^[b] s).done := by
  induction b, h using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ b _ ih =>
    rw [Function.iterate_succ_apply']
    exact List.Subset.trans ih (done_sub child _)

private lemma used {D : List (List (Site d × ℕ))} (hD : D.flatten.Nodup) {L : List (Site d × ℕ)}
    (hL : L ∈ D) {a h : ℕ} (ha : a ≤ h) {q : Site d × ℕ} (hq : q ∈ L.take a) :
    q ∉ D.flatMap fun L => L.drop h := by
  intro hmem
  obtain ⟨L', hL', hq'⟩ := List.mem_flatMap.1 hmem
  obtain ⟨h1, h2⟩ := List.nodup_flatten.1 hD
  by_cases hLL : L = L'
  · subst hLL
    exact List.disjoint_take_drop (h1 L hL) ha hq hq'
  · have : Std.Symm (List.Disjoint (α := Site d × ℕ)) := ⟨fun _ _ h => h.symm⟩
    exact h2.forall hL hL' hLL (List.mem_of_mem_take hq) (List.mem_of_mem_drop hq')

/-- The exploration does not see the categories of level `n + 1` of the unused jumps. -/
private lemma runUp_eq (hn : 1 ≤ n) {e : Site d} {L₀ : List (Site d × ℕ)} {s : StateUp d}
    (hk : sc.k ≤ mOut d sc n / 2) (hs : runUp sc ξ n (trial d sc ξ n) e L₀ = s)
    (hnd : s.done.flatten.Nodup) (h : Same n (unused d sc n s) ξ ξ') :
    runUp sc ξ' n (trial d sc ξ' n) e L₀ = s := by
  rw [trial_eq h hn n le_rfl]
  set child := trial d sc ξ n with hchild
  set t := (L₀.take (rootUse d sc n)).foldl (useJump sc ξ n child) ([boxAt d sc n e], [])
    with ht
  set s0 : StateUp d := ⟨t.1, t.2, [L₀]⟩ with hs0
  have hrun : s = (stepUp sc ξ n child)^[kn sc (n + 1)] s0 := by
    rw [← hs]
    rfl
  have hfold : ∀ (qs : List (Site d × ℕ)) (u : List (Site d) × List (List (Site d × ℕ))),
      (∀ q ∈ qs, q ∉ unused d sc n s) →
      qs.foldl (useJump sc ξ' n child) u = qs.foldl (useJump sc ξ n child) u :=
    fun qs u hqs => List.foldl_ext _ _ _ fun u q hq => use_eq h (h.top q (hqs q hq)) _ _
  have hL₀ : L₀ ∈ s.done := by
    rw [hrun]
    exact iter_done child s0 (Nat.zero_le _) (List.mem_singleton_self L₀)
  have hroot : (L₀.take (rootUse d sc n)).foldl (useJump sc ξ' n child) ([boxAt d sc n e], [])
      = t := hfold _ _ fun q hq => used hnd hL₀ (min_le_left _ _) hq
  have hiter : ∀ j ≤ kn sc (n + 1),
      (stepUp sc ξ' n child)^[j] s0 = (stepUp sc ξ n child)^[j] s0 := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hj
      have hsub := iter_done (sc := sc) (ξ := ξ) (n := n) child s0 hj
      rw [← hrun, Function.iterate_succ_apply'] at hsub
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      set u := (stepUp sc ξ n child)^[j] s0 with hu
      by_cases hK : u.done.length < kn sc (n + 1)
      swap
      · unfold stepUp
        rw [ite_eq_right hK, ite_eq_right hK]
      cases hq : u.queue with
      | nil =>
        unfold stepUp
        rw [ite_eq_left hK, ite_eq_left hK, hq]
      | cons L rest =>
        have hstep : (stepUp sc ξ n child u).done = u.done ++ [L] := by
          unfold stepUp
          rw [ite_eq_left hK, hq]
        have hL : L ∈ s.done :=
          hsub (by rw [hstep]; exact List.mem_append_right _ (List.mem_singleton_self L))
        have hf := hfold (L.take sc.k) (u.tried, rest) fun q hq' => used hnd hL hk hq'
        unfold stepUp
        rw [ite_eq_left hK, ite_eq_left hK, hq]
        simp only [hf]
  show (stepUp sc ξ' n child)^[kn sc (n + 1)]
    (⟨_, _, [L₀]⟩ : StateUp d) = s
  rw [hroot, hrun]
  exact hiter _ le_rfl

/-! ### The lists are distinct -/

/-- The lists handed up so far come from different tried boxes. -/
private def Clean (sc : Scale) (n : ℕ) (tried : List (Site d))
    (A : List (List (Site d × ℕ))) : Prop :=
  (∀ L ∈ A, L.length = mOut d sc n ∧ ∃ I ∈ tried, ∀ q ∈ L, boxAt d sc n q.1 = I) ∧
    A.flatten.Nodup

private lemma clean_use (hg : Good d sc ξ) (hloc : LocalClaim d sc n)
    (D : List (List (Site d × ℕ))) (t : List (Site d) × List (List (Site d × ℕ)))
    (q : Site d × ℕ) (h : Clean sc n t.1 (D ++ t.2)) :
    Clean sc n (useJump sc ξ n (trial d sc ξ n) t q).1
      (D ++ (useJump sc ξ n (trial d sc ξ n) t q).2) := by
  unfold useJump
  split_ifs with hc
  swap
  · exact h
  dsimp only
  split_ifs with hmem
  · exact h
  set I := boxAt d sc n q.1 + vv ξ (n + 1) q with hI
  set y := entrance d sc ξ q n I with hy
  have hzz : ∀ i, 1 ≤ i → zz ξ i q ∈ zBox d sc i := fun i hi => (((hg q.1).2 q.2).2 i hi).1
  obtain ⟨hyb, hyo⟩ : boxAt d sc n y = I ∧
      ∀ i, 1 ≤ i → i ≤ n → offset d sc i y = zz ξ i q := by
    rw [hy, BoxTools.entrance_eq]
    exact BoxTools.ent_spec sc _ n I fun i h1 _ => hzz i h1
  have hcent : Central d sc n y := fun i h1 h2 => by
    rw [hyo i h1 h2]
    exact hzz i h1
  have hold : ∀ L ∈ D ++ t.2, L.length = mOut d sc n ∧
      ∃ J ∈ I :: t.1, ∀ p ∈ L, boxAt d sc n p.1 = J := fun L hL => by
    obtain ⟨h1, J, hJ, h2⟩ := h.1 L hL
    exact ⟨h1, J, List.mem_cons_of_mem _ hJ, h2⟩
  dsimp only
  cases htr : trial d sc ξ n y with
  | none =>
    rw [Option.toList_none, List.append_nil]
    exact ⟨hold, h.2⟩
  | some L =>
    obtain ⟨hlen, hnd, hprop⟩ := (hloc y hcent ξ hg).2 L htr
    have hbox : ∀ p ∈ L, boxAt d sc n p.1 = I := fun p hp => ((hprop p hp).2.1).trans hyb
    rw [Option.toList_some, ← List.append_assoc]
    refine ⟨fun L' hL' => ?_, ?_⟩
    · rcases List.mem_append.1 hL' with h' | h'
      · exact hold L' h'
      · rw [List.mem_singleton.1 h']
        exact ⟨hlen, I, List.mem_cons_self, hbox⟩
    · rw [List.flatten_append, List.flatten_singleton, List.nodup_append]
      refine ⟨h.2, hnd, fun a ha b hb hab => ?_⟩
      obtain ⟨L', hL', haL⟩ := List.mem_flatten.1 ha
      obtain ⟨-, J, hJ, h2⟩ := h.1 L' hL'
      apply hmem
      rw [← hbox b hb, ← hab, h2 a haL]
      exact hJ

private lemma clean_fold (hg : Good d sc ξ) (hloc : LocalClaim d sc n)
    (D : List (List (Site d × ℕ))) (qs : List (Site d × ℕ)) :
    ∀ t : List (Site d) × List (List (Site d × ℕ)), Clean sc n t.1 (D ++ t.2) →
      Clean sc n (qs.foldl (useJump sc ξ n (trial d sc ξ n)) t).1
        (D ++ (qs.foldl (useJump sc ξ n (trial d sc ξ n)) t).2) := by
  induction qs with
  | nil => exact fun _ h => h
  | cons q qs ih => exact fun t h => ih _ (clean_use hg hloc D t q h)

private lemma clean_step (hg : Good d sc ξ) (hloc : LocalClaim d sc n) (s : StateUp d)
    (h : Clean sc n s.tried (s.done ++ s.queue)) :
    Clean sc n (stepUp sc ξ n (trial d sc ξ n) s).tried
      ((stepUp sc ξ n (trial d sc ξ n) s).done ++
        (stepUp sc ξ n (trial d sc ξ n) s).queue) := by
  unfold stepUp
  split_ifs
  swap
  · exact h
  split
  · exact h
  next L rest hq =>
    exact clean_fold hg hloc (s.done ++ [L]) _ (s.tried, rest) (by
      rw [hq] at h
      simpa using h)

private lemma clean_runUp (hg : Good d sc ξ) (hloc : LocalClaim d sc n) {e : Site d}
    (hc : Central d sc n e) {L₀ : List (Site d × ℕ)} (htr : trial d sc ξ n e = some L₀) :
    Clean sc n (runUp sc ξ n (trial d sc ξ n) e L₀).tried
      ((runUp sc ξ n (trial d sc ξ n) e L₀).done ++
        (runUp sc ξ n (trial d sc ξ n) e L₀).queue) := by
  obtain ⟨hlen, hnd, hprop⟩ := (hloc e hc ξ hg).2 L₀ htr
  have h0 : Clean sc n [boxAt d sc n e] ([L₀] ++ []) := by
    refine ⟨fun L hL => ?_, by simpa using hnd⟩
    rw [List.append_nil, List.mem_singleton] at hL
    subst hL
    exact ⟨hlen, _, List.mem_singleton_self _, fun q hq => (hprop q hq).2.1⟩
  have h1 := clean_fold hg hloc [L₀] (L₀.take (rootUse d sc n)) ([boxAt d sc n e], []) h0
  unfold runUp
  dsimp only
  generalize kn sc (n + 1) = k
  induction k with
  | zero => exact h1
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact clean_step hg hloc _ ih

/-! ### Measurability -/

private lemma fib_set {β : Type*} [Countable β] {f : Marks d → β} (hf : BoxTools.Fib f)
    (T : Set β) :
    MeasurableSet (f ⁻¹' T) := by
  have h : f ⁻¹' T = ⋃ b ∈ T, f ⁻¹' {b} := by
    ext ξ
    simp
  rw [h]
  exact MeasurableSet.biUnion T.to_countable fun b _ => hf b

/-! ### The count -/

private noncomputable def wt (c : Fin 3) : ℝ≥0∞ := if c = 1 then 2⁻¹ else 1

private noncomputable def prodW (n : ℕ) (U : List (Site d × ℕ)) (ξ : Marks d) : ℝ≥0∞ :=
  (U.map fun q => wt (cat ξ (n + 1) q)).prod

private lemma meas_wt (q : Site d × ℕ) : Measurable fun ξ : Marks d => wt (cat ξ (n + 1) q) :=
  (measurable_of_finite wt).comp (by unfold cat; fun_prop)

private lemma meas_prodW (U : List (Site d × ℕ)) : Measurable (prodW (d := d) n U) := by
  induction U with
  | nil => exact measurable_const
  | cons q U ih => exact (meas_wt q).mul ih

private lemma prodW_eq (U : List (Site d × ℕ)) (ξ : Marks d) :
    prodW n U ξ = (2⁻¹ : ℝ≥0∞) ^ (U.filter fun q => decide (cat ξ (n + 1) q = 1)).length := by
  induction U with
  | nil => simp [prodW]
  | cons q U ih =>
    have h : prodW n (q :: U) ξ = wt (cat ξ (n + 1) q) * prodW n U ξ := by simp [prodW]
    rw [h, ih]
    by_cases hc : cat ξ (n + 1) q = 1
    · rw [List.filter_cons_of_pos (by simpa using hc), List.length_cons, pow_succ']
      simp [wt, hc]
    · rw [List.filter_cons_of_neg (by simpa using hc)]
      simp [wt, hc]

private lemma int_wt {p ω : ℝ} (hp : 0 ≤ p) (hω : 0 ≤ ω) (h : p + ω ≤ 1) :
    ∫⁻ c, wt c ∂(ENNReal.ofReal p • Measure.dirac (0 : Fin 3)
        + ENNReal.ofReal ω • Measure.dirac 1 + ENNReal.ofReal (1 - p - ω) • Measure.dirac 2)
      = ENNReal.ofReal (1 - ω / 2) := by
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have e0 : wt 0 = 1 := by simp [wt]
  have e1 : wt 1 = 2⁻¹ := by simp [wt]
  have e2 : wt 2 = 1 := by
    unfold wt
    rw [ite_eq_right (by decide)]
  simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, e0, e1, e2,
    smul_eq_mul, mul_one]
  rw [h2, ← ENNReal.ofReal_mul hω, ← ENNReal.ofReal_add hp (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring

/-- A set which does not depend on the categories in `U` keeps them independent. -/
private lemma moment {ν : Measure (Marks d)} {ρ : Measure (Fin 3)} [SFinite ν] [SFinite ρ]
    (hres : ∀ q, Res ν ρ (setCat n q)) {U : List (Site d × ℕ)} {E : Set (Marks d)}
    (hE : MeasurableSet E) (hinv : ∀ ξ, ∀ q ∈ U, ∀ c, (setCat n q ξ c ∈ E ↔ ξ ∈ E)) :
    ∀ V : List (Site d × ℕ), V.Nodup → V ⊆ U →
      ∫⁻ ξ, E.indicator 1 ξ * prodW n V ξ ∂ν = ν E * (∫⁻ c, wt c ∂ρ) ^ V.length := by
  intro V
  induction V with
  | nil =>
    intro _ _
    simp [prodW, lintegral_indicator_one hE]
  | cons q V ih =>
    intro hnd hsub
    rw [List.nodup_cons] at hnd
    have hqU : q ∈ U := hsub List.mem_cons_self
    set g : Marks d → ℝ≥0∞ := fun ξ => E.indicator 1 ξ * prodW n V ξ with hg
    have hgm : Measurable g := (measurable_one.indicator hE).mul (meas_prodW V)
    have hginv : ∀ ξ c, g (setCat n q ξ c) = g ξ := by
      intro ξ c
      have h1 : E.indicator (1 : Marks d → ℝ≥0∞) (setCat n q ξ c) = E.indicator 1 ξ := by
        by_cases h : ξ ∈ E
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hinv ξ q hqU c).2 h)]
          rfl
        · rw [Set.indicator_of_notMem h,
            Set.indicator_of_notMem (mt (hinv ξ q hqU c).1 h)]
      have h2 : prodW n V (setCat n q ξ c) = prodW n V ξ := by
        unfold prodW
        congr 1
        refine List.map_congr_left fun p hp => ?_
        have hpq : p ≠ q := fun h => hnd.1 (h ▸ hp)
        rw [(same_setCat (W := [q]) (List.mem_singleton_self q) c).top p
          (by simpa using hpq)]
      simp only [hg, h1, h2]
    have hsplit : ∀ ξ, E.indicator 1 ξ * prodW n (q :: V) ξ = g ξ * wt (cat ξ (n + 1) q) := by
      intro ξ
      simp only [hg, prodW, List.map_cons, List.prod_cons]
      ring
    have hfm : Measurable fun ξ => g ξ * wt (cat ξ (n + 1) q) := hgm.mul (meas_wt q)
    have hkey : ∫⁻ ξ, g ξ * wt (cat ξ (n + 1) q) ∂ν = (∫⁻ ξ, g ξ ∂ν) * ∫⁻ c, wt c ∂ρ := by
      rw [← (hres q).lintegral_comp hfm,
        ← lintegral_prod_mul hgm.aemeasurable (measurable_of_finite wt).aemeasurable]
      refine lintegral_congr fun p => ?_
      rw [hginv, cat_setCat]
    simp only [hsplit]
    rw [hkey, ih hnd.2 (fun p hp => hsub (List.mem_cons_of_mem _ hp)), List.length_cons,
      pow_succ, mul_assoc]

private lemma numeric {N m M : ℕ} {ω X : ℝ} (h1 : ω ≤ 1) (hm : (m : ℝ) - 1 ≤ X / 4)
    (hN : X / 2 ≤ (N : ℝ) * ω) (hX : 0 ≤ X) (hM : M = m - 1) (hm1 : 1 ≤ m) :
    (2 : ℝ) ^ M * (1 - ω / 2) ^ N ≤ Real.exp (-(X / 16)) := by
  have h2 : (2 : ℝ) ^ M = Real.exp ((M : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  have h3 : (1 - ω / 2) ^ N ≤ Real.exp (-((N : ℝ) * ω / 2)) := by
    have h := Real.add_one_le_exp (-(ω / 2))
    have h' : 1 - ω / 2 ≤ Real.exp (-(ω / 2)) := by linarith
    refine (pow_le_pow_left₀ (by linarith) h' N).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hMr : (M : ℝ) = (m : ℝ) - 1 := by
    rw [hM, Nat.cast_sub hm1, Nat.cast_one]
  have hlog := Real.log_two_lt_d9
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h4 : (M : ℝ) * Real.log 2 ≤ X / 4 * 0.6931471808 :=
    mul_le_mul (by rw [hMr]; exact hm) hlog.le hlog0 (by linarith)
  calc (2 : ℝ) ^ M * (1 - ω / 2) ^ N
      ≤ Real.exp ((M : ℝ) * Real.log 2) * Real.exp (-((N : ℝ) * ω / 2)) := by
        rw [h2]
        exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = Real.exp ((M : ℝ) * Real.log 2 + -((N : ℝ) * ω / 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(X / 16)) := Real.exp_le_exp.2 (by linarith)

end BoxesCountProof

open BoxesCountProof in
theorem BoxesCountPiece_holds : BoxesCountPiece := by
  intro henv hsplit htm _ hgrow d lam c₀ C₀ α hs
  dsimp only
  intro hloc n hn e hc
  set sc := scaleOf d lam c₀ α with hsc
  have P := MarkLaws.probs_of_split hsplit hs
  rw [← hsc] at P
  have hsp := fun i (hi : 1 ≤ i) => hsplit d lam c₀ C₀ α hs i hi
  obtain ⟨hprob, -, -, hgood⟩ := henv hsplit d lam c₀ C₀ α hs 1
  rw [← hsc] at hprob hgood
  have := P.catP n
  set ν := marksLaw d lam sc with hν
  set ρ := catLaw d sc (n + 1) with hρ
  have hres : ∀ q : Site d × ℕ, Res ν ρ (setCat n q) := fun q =>
    res_setCat P n q
  obtain ⟨-, -, -, -, -, -, -, -, hω0, hpω, -⟩ := hsp (n + 1) (by omega)
  have hp0 : (0 : ℝ) ≤ pN d sc (n + 1) := by
    have h := (hsp (n + 1) (by omega)).2.2.2.2.2.2.1
    linarith
  set ω := omegaN d sc (n + 1) with hω
  have hω1 : ω ≤ 1 := by linarith
  have hint : ∫⁻ c, wt c ∂ρ = ENNReal.ofReal (1 - ω / 2) := int_wt hp0 hω0 hpω.le
  have hk : sc.k ≤ mOut d sc n / 2 := ((hgrow hsplit d lam c₀ C₀ α hs).2 n hn).2.1
  set m := mOut d sc n with hm
  set m' := mOut d sc (n + 1) with hm'
  set K := kn sc (n + 1) with hK
  have hm'eq : m' = ⌈(K : ℝ) * (m : ℝ) * ω / 4⌉₊ := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rfl
  set X : ℝ := (K : ℝ) * (m : ℝ) * ω with hX
  have hX0 : 0 ≤ X := by positivity
  rcases Nat.eq_zero_or_pos m' with h0 | h1
  · have hempty : ShortUp sc n e = (∅ : Set (Marks d)) := by
      refine Set.eq_empty_of_forall_notMem fun ξ hξ => ?_
      obtain ⟨_, _, _, h⟩ := hξ
      rw [← hm', h0] at h
      exact Nat.not_lt_zero _ h
    rw [hempty, measureReal_empty]
    exact mul_nonneg measureReal_nonneg (Real.exp_pos _).le
  set N := K * (m - m / 2) with hN
  set St : Marks d → Option (StateUp d) := fun ξ =>
    (trial d sc ξ n e).map fun L₀ => runUp sc ξ n (trial d sc ξ n) e L₀ with hSt
  have htm' : ∀ y, BoxTools.Fib (fun ξ : Marks d => trial d sc ξ n y) :=
    fun y o => htm d sc n y o
  have hStm : BoxTools.Fib St := by
    refine BoxTools.Fib.bind (htm' e) (g := fun o ξ => o.map fun L₀ =>
      runUp sc ξ n (trial d sc ξ n) e L₀) fun o => ?_
    cases o with
    | none => exact BoxTools.Fib.const none
    | some L₀ => exact (BoxTools.fib_runUp sc htm' e L₀).comp some
  set E : List (Site d × ℕ) → Set (Marks d) := fun U =>
    {ξ | ∃ s, St ξ = some s ∧ s.done.length = K ∧ s.done.flatten.Nodup ∧ unused d sc n s = U}
    with hE
  have hEm : ∀ U, MeasurableSet (E U) := fun U =>
    fib_set hStm {o | ∃ s, o = some s ∧ s.done.length = K ∧ s.done.flatten.Nodup ∧
      unused d sc n s = U}
  have hmove : ∀ U ξ ξ', Same n U ξ ξ' → ξ ∈ E U → ξ' ∈ E U := by
    rintro U ξ ξ' h ⟨s, h1, h2, h3, h4⟩
    refine ⟨s, ?_, h2, h3, h4⟩
    obtain ⟨L₀, htr, hrun⟩ := Option.map_eq_some_iff.1 h1
    have htr' : trial d sc ξ' n e = some L₀ := by rw [trial_eq h hn n le_rfl, htr]
    simp only [hSt, htr', Option.map_some]
    rw [runUp_eq hn (hm ▸ hk) hrun h3 (h4 ▸ h)]
  have hinv : ∀ U ξ, ∀ q ∈ U, ∀ c, (setCat n q ξ c ∈ E U ↔ ξ ∈ E U) := fun U ξ q hq c =>
    ⟨hmove U _ _ (same_setCat hq c).symm, hmove U _ _ (same_setCat hq c)⟩
  set C : ℝ≥0∞ := 2 ^ (m' - 1) * ENNReal.ofReal (1 - ω / 2) ^ N with hC
  set E' : List (Site d × ℕ) → Set (Marks d) := fun U => if N ≤ U.length then E U else ∅
    with hE'
  set F : List (Site d × ℕ) → Set (Marks d) := fun U =>
    E' U ∩ {ξ | (U.filter fun q => decide (cat ξ (n + 1) q = 1)).length ≤ m' - 1} with hF
  have hbound : ∀ U, ν (F U) ≤ C * ν (E' U) := by
    intro U
    by_cases hUN : N ≤ U.length
    swap
    · have : F U = ∅ := by simp [hF, hE', hUN]
      simp [this]
    have hE'U : E' U = E U := by simp [hE', hUN]
    by_cases hU : U.Nodup
    swap
    · have : E U = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ξ hξ => ?_
        obtain ⟨s, -, -, h3, h4⟩ := hξ
        refine hU (h4 ▸ h3.sublist ?_)
        unfold unused
        clear h3 h4
        induction s.done with
        | nil => exact List.Sublist.refl _
        | cons L D ih =>
          rw [List.flatMap_cons, List.flatten_cons]
          exact (List.drop_sublist _ _).append ih
      have : F U = ∅ := by simp [hF, hE'U, this]
      simp [this]
    set h : Marks d → ℝ≥0∞ := fun ξ => 2 ^ (m' - 1) * ((E U).indicator 1 ξ * prodW n U ξ)
      with hh
    have hhm : Measurable h :=
      ((measurable_one.indicator (hEm U)).mul (meas_prodW U)).const_mul _
    have hsub : F U ⊆ {ξ | 1 ≤ h ξ} := by
      rintro ξ ⟨hξ, hcount⟩
      rw [hE'U] at hξ
      show 1 ≤ h ξ
      simp only [hh, Set.indicator_of_mem hξ, Pi.one_apply, one_mul, prodW_eq]
      set c := (U.filter fun q => decide (cat ξ (n + 1) q = 1)).length with hcdef
      have h12 : (2 : ℝ≥0∞) ^ c * 2⁻¹ ^ c = 1 := by
        rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
      rw [← h12]
      gcongr
      · exact one_le_two
      · exact hcount
    calc ν (F U) ≤ ν {ξ | 1 ≤ h ξ} := measure_mono hsub
      _ ≤ ∫⁻ ξ, h ξ ∂ν := by
        have h' := mul_meas_ge_le_lintegral (μ := ν) hhm 1
        rwa [one_mul] at h'
      _ = 2 ^ (m' - 1) * (ν (E U) * ENNReal.ofReal (1 - ω / 2) ^ U.length) := by
        rw [lintegral_const_mul _ (show Measurable fun ξ => (E U).indicator 1 ξ * prodW n U ξ
            from (measurable_one.indicator (hEm U)).mul (meas_prodW U)),
          moment hres (hEm U) (hinv U) U hU (List.Subset.refl _), hint]
      _ ≤ C * ν (E' U) := by
        rw [hC, hE'U, mul_comm (ν (E U)), ← mul_assoc]
        refine mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
        exact pow_le_pow_of_le_one zero_le (ENNReal.ofReal_le_one.2 (by linarith)) hUN
  have hcover : ν (ShortUp sc n e) ≤ ν (⋃ U, F U) := by
    refine measure_mono_ae ?_
    filter_upwards [hgood] with ξ hξ hshort
    obtain ⟨L₀, htr, hlen, hfew⟩ := hshort
    set s := runUp sc ξ n (trial d sc ξ n) e L₀ with hsdef
    have hclean := clean_runUp hξ (hloc n hn) hc htr
    rw [← hsdef] at hclean
    have hnd : s.done.flatten.Nodup := by
      have h := hclean.2
      rw [List.flatten_append] at h
      exact (List.nodup_append.1 h).1
    have hUlen : (unused d sc n s).length = N := by
      unfold unused
      rw [List.length_flatMap, ← hm]
      have h : s.done.map (fun L => (L.drop (m / 2)).length) =
          List.replicate K (m - m / 2) := by
        refine List.eq_replicate_iff.2 ⟨by rw [List.length_map, hlen], fun x hx => ?_⟩
        obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hx
        rw [List.length_drop, (hclean.1 L (List.mem_append_left _ hL)).1]
      rw [h, List.sum_replicate, smul_eq_mul]
    refine Set.mem_iUnion.2 ⟨unused d sc n s, ?_, ?_⟩
    · show ξ ∈ E' (unused d sc n s)
      simp only [hE', hUlen, le_refl, ite_true]
      exact ⟨s, by simp only [hSt, htr, Option.map_some, ← hsdef], hlen, hnd, rfl⟩
    · show (List.filter _ (unused d sc n s)).length ≤ m' - 1
      have h : (List.filter (fun q => decide (cat ξ (n + 1) q = 1)) (unused d sc n s)).length
          < m' := hfew
      omega
  have hdisj : Pairwise (Function.onFun Disjoint E') := by
    intro U V hUV
    refine Set.disjoint_left.2 fun ξ h1 h2 => hUV ?_
    simp only [hE'] at h1 h2
    split_ifs at h1 h2 with hU hV
    · obtain ⟨s, a1, -, -, a4⟩ := h1
      obtain ⟨t, b1, -, -, b4⟩ := h2
      rw [a1] at b1
      rw [← a4, ← b4, Option.some.inj b1]
    all_goals simp at h1 h2
  have hE'm : ∀ U, MeasurableSet (E' U) := fun U => by
    simp only [hE']
    split_ifs
    · exact hEm U
    · exact MeasurableSet.empty
  have hsub : (⋃ U, E' U) ⊆ {ξ | (trial d sc ξ n e).isSome} := by
    refine Set.iUnion_subset fun U ξ h => ?_
    simp only [hE'] at h
    split_ifs at h
    · obtain ⟨s, h1, -⟩ := h
      obtain ⟨L₀, htr, -⟩ := Option.map_eq_some_iff.1 h1
      show (trial d sc ξ n e).isSome
      rw [htr]
      rfl
    · simp at h
  have htotal : ν (ShortUp sc n e) ≤ C * ν {ξ | (trial d sc ξ n e).isSome} :=
    calc ν (ShortUp sc n e) ≤ ν (⋃ U, F U) := hcover
      _ ≤ ∑' U, ν (F U) := measure_iUnion_le _
      _ ≤ ∑' U, C * ν (E' U) := ENNReal.tsum_le_tsum hbound
      _ = C * ν (⋃ U, E' U) := by rw [ENNReal.tsum_mul_left, measure_iUnion hdisj hE'm]
      _ ≤ C * ν {ξ | (trial d sc ξ n e).isSome} := by gcongr
  have hCtop : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hCtop (measure_ne_top ν _)) htotal
  rw [ENNReal.toReal_mul, hC, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofNat] at hreal
  have hmX : (m' : ℝ) - 1 ≤ X / 4 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ X / 4 by linarith)
    rw [← hm'eq] at h
    linarith
  have hNX : X / 2 ≤ (N : ℝ) * ω := by
    have h : m ≤ 2 * (m - m / 2) := by omega
    have h' : (m : ℝ) ≤ 2 * ((m - m / 2 : ℕ) : ℝ) := by exact_mod_cast h
    have hKω : (0 : ℝ) ≤ (K : ℝ) * ω := mul_nonneg (Nat.cast_nonneg _) hω0
    have h'' := mul_le_mul_of_nonneg_left h' hKω
    rw [hN, Nat.cast_mul, hX]
    linarith
  have hnum := numeric (N := N) (m := m') (M := m' - 1) hω1 hmX hNX hX0 rfl h1
  refine hreal.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hnum measureReal_nonneg

end Short
end ArwLongrange
