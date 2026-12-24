/-
One release commutes with a change of the vertex set which respects the steps and is injective on
the sites within reach (o.393: patterns up to renaming axes and signs).
-/
import HighDimSeeded.Lower.Cuts.Poly

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {V W : Type} [DecidableEq V] [DecidableEq W] {m m' b b₀ : ℕ}
  {nxt : V → Fin m × Bool → V} {nxt' : W → Fin m' × Bool → W}
  {g : Fin m × Bool → Fin m' × Bool} {φ : V → W} {T : Set V}

/-! ### Images of sets of sites within `T` -/

omit [DecidableEq V] in
private lemma mem_img (hφ : Set.InjOn φ T) {A : Finset V} (hA : ↑A ⊆ T) {x : V} (hx : x ∈ T) :
    φ x ∈ A.image φ ↔ x ∈ A := by
  rw [← Finset.mem_coe, Finset.coe_image, hφ.mem_image_iff hA hx, Finset.mem_coe]

private lemma img_sub (hφ : Set.InjOn φ T) {A B : Finset V} (hA : ↑A ⊆ T) (hB : ↑B ⊆ T) :
    A.image φ ⊆ B.image φ ↔ A ⊆ B :=
  Finset.image_subset_image_iff_of_injOn (s := A ∪ B)
    (hφ.mono (by rw [Finset.coe_union]; exact Set.union_subset hA hB))
    Finset.subset_union_left Finset.subset_union_right

private lemma img_eq (hφ : Set.InjOn φ T) {A B : Finset V} (hA : ↑A ⊆ T) (hB : ↑B ⊆ T) :
    A.image φ = B.image φ ↔ A = B :=
  Finset.image_eq_image_iff_of_injOn (s := A ∪ B)
    (hφ.mono (by rw [Finset.coe_union]; exact Set.union_subset hA hB))
    Finset.subset_union_left Finset.subset_union_right

private lemma img_sdiff (hφ : Set.InjOn φ T) {A B : Finset V} (hA : ↑A ⊆ T) (hB : ↑B ⊆ T) :
    A.image φ \ B.image φ = (A \ B).image φ := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    exact ⟨x, ⟨hx, fun hxB => h ⟨x, hxB, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxB⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, fun ⟨z, hz, e⟩ => hxB ?_⟩
    rwa [← hφ (hB hz) (hA hx) e]

private lemma img_disj (hφ : Set.InjOn φ T) {A B : Finset V} (hA : ↑A ⊆ T) (hB : ↑B ⊆ T) :
    Disjoint (A.image φ) (B.image φ) ↔ Disjoint A B := by
  rw [Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_iff_inter_eq_empty,
    ← Finset.image_inter_of_injOn _ _ (hφ.mono (Set.union_subset hA hB)), Finset.image_eq_empty]

omit [DecidableEq V] in
private lemma powerset_within {A : Finset V} (hA : ↑A ⊆ T) : ∀ B ∈ A.powerset, ↑B ⊆ T :=
  fun _ hB => (Finset.coe_subset.2 (Finset.mem_powerset.1 hB)).trans hA

/-! ### Addresses and reach -/

omit [DecidableEq V] [DecidableEq W] in
private lemma addrSite_map (h : ∀ x e, φ (nxt x e) = nxt' (φ x) (g e)) (σ : Steps m b) (j : V)
    (w : List (Fin 2)) :
    addrSite nxt' (fun i => g (σ i)) (φ j) w = φ (addrSite nxt σ j w) := by
  unfold addrSite
  refine List.foldl_hom φ fun x u => ?_
  by_cases hu : u.length ≤ b
  · simp only [dite_eq_left hu, h]
  · simp only [dite_eq_right hu]

omit [DecidableEq V] in
private lemma reach_mono {v : V} {R R' : ℕ} (h : R ≤ R') : reachV nxt v R ⊆ reachV nxt v R' :=
  fun _ ⟨l, hl, e⟩ => ⟨l, hl.trans h, e⟩

omit [DecidableEq V] in
private lemma addrSite_path (σ : Steps m b) (j : V) (w : List (Fin 2)) :
    ∃ l : List (Fin m × Bool), l.length ≤ min w.length b ∧ l.foldl nxt j = addrSite nxt σ j w := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], Nat.zero_le _, rfl⟩
  | append_singleton w a ih =>
    obtain ⟨l, hl, e⟩ := ih
    have hs : addrSite nxt σ j (w ++ [a])
        = if h : (w ++ [a]).length ≤ b then nxt (addrSite nxt σ j w) (σ ⟨w ++ [a], h⟩)
          else addrSite nxt σ j w := by
      have hne : w.inits ≠ [] := by cases w <;> simp
      have ht : (w ++ [a]).inits.tail = w.inits.tail ++ [w ++ [a]] := by
        rw [List.inits_append, List.tail_append_of_ne_nil hne]
        rfl
      unfold addrSite
      rw [ht, List.foldl_append]
      rfl
    rw [hs]
    simp only [List.length_append, List.length_singleton] at hl ⊢
    split
    next h =>
      refine ⟨l ++ [σ ⟨w ++ [a], by simpa using h⟩], ?_, by rw [List.foldl_append, e]; rfl⟩
      rw [List.length_append, List.length_singleton]
      omega
    next h => exact ⟨l, by omega, e⟩

omit [DecidableEq V] in
private lemma addrSite_reach (σ : Steps m b) {v j : V} {R : ℕ} (hj : j ∈ reachV nxt v R)
    (w : List (Fin 2)) : addrSite nxt σ j w ∈ reachV nxt v (R + b) := by
  obtain ⟨l₀, hl₀, rfl⟩ := hj
  obtain ⟨l, hl, e⟩ := addrSite_path (nxt := nxt) σ (l₀.foldl nxt v) w
  refine ⟨l₀ ++ l, ?_, by rw [List.foldl_append, e]⟩
  rw [List.length_append]
  omega

/-! ### The tree run over two vertex sets -/

/-- The same pending addresses, and states which agree on `T`. -/
private def Same (φ : V → W) (T : Set V) (q : Conf V × List (List (Fin 2)))
    (q' : Conf W × List (List (Fin 2))) : Prop :=
  q'.2 = q.2 ∧ ∀ x ∈ T, q'.1 (φ x) = q.1 x

private lemma upd_map (hφ : Set.InjOn φ T) {s : Conf V} {s' : Conf W}
    (h : ∀ x ∈ T, s' (φ x) = s x) {x y : V} (hx : x ∈ T) (hy : y ∈ T) (c : Option ℕ) :
    Function.update s' (φ y) c (φ x) = Function.update s y c x := by
  by_cases e : x = y
  · subst e; simp
  · rw [Function.update_of_ne (fun e' => e (hφ hx hy e')), Function.update_of_ne e, h x hx]

variable {π : List (Fin 2) → V} {π' : List (Fin 2) → W} {H : Finset V}

private lemma runDeliver_map (hφ : Set.InjOn φ T) (hπ : ∀ w, π' w = φ (π w)) (hT : ∀ w, π w ∈ T)
    (hH : ↑H ⊆ T) (D : List (Fin 2) → NodeDatum) {q q'} (h : Same φ T q q') (w : List (Fin 2)) :
    Same φ T (runDeliver π H D q w) (runDeliver π' (H.image φ) D q' w) := by
  have hmem : π' w ∈ H.image φ ↔ π w ∈ H := by rw [hπ]; exact mem_img hφ hH (hT w)
  have hq : q'.1 (π' w) = q.1 (π w) := by rw [hπ]; exact h.2 _ (hT w)
  unfold runDeliver
  by_cases hw : π w ∈ H
  · rw [ite_eq_left hw, ite_eq_left (hmem.2 hw)]
    refine ⟨by simp only [h.1, hq], fun x hx => ?_⟩
    simp only [hπ]
    exact upd_map hφ h.2 hx (hT w) _
  · rw [ite_eq_right hw, ite_eq_right (mt hmem.1 hw)]
    refine ⟨by simp only [h.1, hq], fun x hx => ?_⟩
    simp only [hπ]
    exact upd_map hφ h.2 hx (hT w) _

private lemma runLevels_map (hφ : Set.InjOn φ T) (hπ : ∀ w, π' w = φ (π w)) (hT : ∀ w, π w ∈ T)
    (hH : ↑H ⊆ T) (D : List (Fin 2) → NodeDatum) {st : Conf V} {st' : Conf W}
    (hst : ∀ x ∈ T, st' (φ x) = st x) (k : ℕ) :
    Same φ T (runLevels π H D st k) (runLevels π' (H.image φ) D st' k) := by
  induction k with
  | zero =>
    refine ⟨rfl, fun x hx => ?_⟩
    show Function.update st' (π' []) _ (φ x) = Function.update st (π []) _ x
    rw [hπ]
    exact upd_map hφ hst hx (hT _) _
  | succ k ih =>
    have fold : ∀ (l : List (List (Fin 2))) q q', Same φ T q q' →
        Same φ T (l.foldl (runDeliver π H D) q) (l.foldl (runDeliver π' (H.image φ) D) q') := by
      intro l
      induction l with
      | nil => exact fun _ _ h => h
      | cons w l ih' => exact fun _ _ h => ih' _ _ (runDeliver_map hφ hπ hT hH D h w)
    simp only [runLevels]
    rw [ih.1]
    exact fold _ _ _ ⟨rfl, ih.2⟩

/-- What `gG1` and `gG2` read agrees. -/
private def Seen (φ : V → W) (T : Set V) (R : Fin (b₀ + 1) → Conf V × List V)
    (R' : Fin (b₀ + 1) → Conf W × List W) : Prop :=
  ∀ k, (R' k).2 = (R k).2.map φ ∧ (∀ x ∈ (R k).2, x ∈ T) ∧ ∀ x ∈ T, (R' k).1 (φ x) = (R k).1 x

private lemma runSeen_map (hφ : Set.InjOn φ T) (hπ : ∀ w, π' w = φ (π w)) (hT : ∀ w, π w ∈ T)
    (hH : ↑H ⊆ T) (D : List (Fin 2) → NodeDatum) {st : Conf V} {st' : Conf W}
    (hst : ∀ x ∈ T, st' (φ x) = st x) :
    Seen φ T (runSeen π H D st b₀) (runSeen π' (H.image φ) D st' b₀) := by
  intro k
  have h := runLevels_map hφ hπ hT hH D hst k.val
  refine ⟨?_, fun x hx => ?_, h.2⟩
  · show (runLevels π' (H.image φ) D st' k).2.map π' = ((runLevels π H D st k).2.map π).map φ
    rw [h.1, List.map_map]
    exact List.map_congr_left fun w _ => hπ w
  · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
    exact hT w

omit [DecidableEq V] [DecidableEq W] in
private lemma pend_map (hφ : Set.InjOn φ T) {R : Fin (b₀ + 1) → Conf V × List V}
    {R' : Fin (b₀ + 1) → Conf W × List W} (h : Seen φ T R R') {i : V} (hi : i ∈ T) :
    (∃ k : Fin (b₀ + 1), k.val < b₀ ∧ φ i ∈ (R' k).2)
      ↔ ∃ k : Fin (b₀ + 1), k.val < b₀ ∧ i ∈ (R k).2 := by
  refine exists_congr fun k => and_congr_right fun _ => ?_
  rw [(h k).1, List.mem_map]
  refine ⟨fun ⟨y, hy, e⟩ => ?_, fun hy => ⟨i, hy, rfl⟩⟩
  rwa [← hφ ((h k).2.1 y hy) hi e]

/-! ### The coefficients of one release -/

private lemma gG1_map (hφ : Set.InjOn φ T) {F C E : Finset V} {j : V} (hF : ↑F ⊆ T)
    (hC : ↑C ⊆ T) (hE : ↑E ⊆ T) (hj : j ∈ T) {R : Fin (b₀ + 1) → Conf V × List V}
    {R' : Fin (b₀ + 1) → Conf W × List W} (h : Seen φ T R R') :
    gG1 b₀ (F.image φ) (C.image φ) (E.image φ) (φ j) R' = gG1 b₀ F C E j R := by
  classical
  unfold gG1
  refine if_congr (mem_img hφ hE hj) ?_ rfl
  rw [Finset.prod_image (hφ.mono hF), Finset.prod_image (hφ.mono hC)]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => ?_)
    (Finset.prod_congr rfl fun x hx => ?_)
  · refine if_congr ?_ rfl rfl
    rw [mem_img hφ hE (hF hi), pend_map hφ h (hF hi)]
  · have e : occW (R' (Fin.last b₀)).1 (φ x) = occW (R (Fin.last b₀)).1 x := by
      unfold occW
      rw [(h (Fin.last b₀)).2.2 x (hC hx)]
    rw [e]

private lemma gG2_map (hφ : Set.InjOn φ T) {F E : Finset V} {j : V} (hF : ↑F ⊆ T) (hE : ↑E ⊆ T)
    (hj : j ∈ T) {R : Fin (b₀ + 1) → Conf V × List V} {R' : Fin (b₀ + 1) → Conf W × List W}
    (h : Seen φ T R R') :
    gG2 b₀ (F.image φ) (E.image φ) (φ j) R' = gG2 b₀ F E j R := by
  classical
  unfold gG2
  refine if_congr (mem_img hφ hE hj) ?_ rfl
  rw [Finset.prod_image (hφ.mono hF), Finset.prod_image (hφ.mono hF)]
  refine congrArg₂ (· - ·) (Finset.prod_congr rfl fun i hi => ?_)
    (Finset.prod_congr rfl fun i hi => ?_)
  · refine if_congr ?_ rfl rfl
    rw [mem_img hφ hE (hF hi), pend_map hφ h (hF hi)]
  · exact if_congr (mem_img hφ hE (hF hi)) rfl rfl

private lemma nodePoly_map (hφ : Set.InjOn φ T) (hπ : ∀ w, π' w = φ (π w)) (hT : ∀ w, π w ∈ T)
    (lam : ℝ) {C C' E : Finset V} (hH : ↑H ⊆ T) (hC : ↑C ⊆ T) (hC' : ↑C' ⊆ T) (hE : ↑E ⊆ T)
    {G : (Fin (b₀ + 1) → Conf V × List V) → MvPolynomial (Fin 3) ℝ}
    {G' : (Fin (b₀ + 1) → Conf W × List W) → MvPolynomial (Fin 3) ℝ}
    (hG : ∀ R R', Seen φ T R R' → G' R' = G R) :
    nodePoly lam b₀ π' (H.image φ) (C.image φ) (C'.image φ) (E.image φ) G'
      = nodePoly lam b₀ π H C C' E G := by
  have hs : siteSet π' (b₀ + 1) (H.image φ) (C.image φ) (C'.image φ)
      = (siteSet π (b₀ + 1) H C C').image φ := by
    unfold siteSet
    simp only [Finset.image_union, Finset.image_image]
    congr 3
    exact Finset.image_congr fun w _ => hπ _
  have hsT : ↑(siteSet π (b₀ + 1) H C C') ⊆ T := by
    unfold siteSet
    simp only [Finset.coe_union, Finset.coe_image, Set.union_subset_iff]
    exact ⟨⟨⟨by rintro _ ⟨w, -, rfl⟩; exact hT _, hH⟩, hC⟩, hC'⟩
  have hC's : C' ⊆ siteSet π (b₀ + 1) H C C' := Finset.subset_union_right
  unfold nodePoly
  rw [hs, Finset.powerset_image, Finset.sum_image
      (Finset.image_injOn_powerset_of_injOn (hφ.mono hsT))]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hAT := powerset_within hsT A hA
  rw [img_sdiff hφ hsT hC', Finset.prod_image (hφ.mono (subset_trans
    (Finset.coe_subset.2 Finset.sdiff_subset) hsT)), Finset.prod_image (hφ.mono hC')]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (Finset.prod_congr rfl fun x hx => ?_)
    (Finset.prod_congr rfl fun x hx => ?_)) (Finset.sum_congr rfl fun D _ => ?_)
  · rw [decide_eq_decide.2 (mem_img hφ hAT (hsT (Finset.mem_sdiff.1 hx).1))]
  · exact if_congr (mem_img hφ hAT (hC' hx)) rfl rfl
  · refine congrArg (nodeWt lam D * ·) (hG _ _ (runSeen_map hφ hπ hT hH _ fun x hx => ?_))
    unfold hitV
    refine if_congr (mem_img hφ hE hx) rfl ?_
    simp only [decide_eq_true_eq]
    exact if_congr (mem_img hφ hAT hx) rfl rfl

/-- All sites of the term lie in `T`. -/
private def Within (T : Set V) (t : TermV V) : Prop := ↑t.1 ⊆ T ∧ ↑t.2.1 ⊆ T ∧ ↑t.2.2 ⊆ T

omit [DecidableEq V] in
private lemma sumE_map (hφ : Set.InjOn φ T) {S : Finset V} (hS : ↑S ⊆ T)
    {P : Finset V → MvPolynomial (Fin 3) ℝ} {P' : Finset W → MvPolynomial (Fin 3) ℝ}
    (h : ∀ E : Finset V, ↑E ⊆ T → P' (E.image φ) = P E) :
    ∑ E ∈ (S.image φ).powerset, MvPolynomial.C ((-1 : ℝ) ^ ((S.image φ).card - E.card)) * P' E
      = ∑ E ∈ S.powerset, MvPolynomial.C ((-1 : ℝ) ^ (S.card - E.card)) * P E := by
  rw [Finset.powerset_image,
    Finset.sum_image (Finset.image_injOn_powerset_of_injOn (hφ.mono hS))]
  refine Finset.sum_congr rfl fun E hE => ?_
  have hET := powerset_within hS E hE
  rw [Finset.card_image_of_injOn (hφ.mono hS), Finset.card_image_of_injOn (hφ.mono hET), h E hET]

private lemma nodeK1_map (hφ : Set.InjOn φ T) (hπ : ∀ w, π' w = φ (π w)) (hT : ∀ w, π w ∈ T)
    (lam : ℝ) {t t' : TermV V} {j : V} (ht : Within T t) (ht' : Within T t') (hj : j ∈ T) :
    nodeK1 lam b₀ π' (mapT φ t) (φ j) (mapT φ t') = nodeK1 lam b₀ π t j t' := by
  have hins : ↑(insert j t.1) ⊆ T := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hj ht.1
  unfold nodeK1 mapT
  dsimp only
  refine if_congr ?_ (sumE_map hφ ht'.2.1 fun E hE =>
    nodePoly_map hφ hπ hT lam ht.1 ht.2.2 ht'.2.2 hE fun R R' h =>
      gG1_map hφ ht.2.1 ht.2.2 hE hj h) rfl
  rw [← Finset.image_insert, img_eq hφ ht'.1 hins, img_sub hφ ht'.2.1 ht'.1,
    img_disj hφ ht'.2.2 ht'.1]

private lemma nodeK2_map (hφ : Set.InjOn φ T) (hπ : ∀ w, π' w = φ (π w)) (hT : ∀ w, π w ∈ T)
    (lam : ℝ) {t t' : TermV V} {j : V} (ht : Within T t) (ht' : Within T t') (hj : j ∈ T) :
    nodeK2 lam b₀ π' (mapT φ t) (φ j) (mapT φ t') = nodeK2 lam b₀ π t j t' := by
  have her : ↑(t.1.erase j) ⊆ T :=
    (Finset.coe_subset.2 (Finset.erase_subset _ _)).trans ht.1
  have e : (t.1.image φ).erase (φ j) = (t.1.erase j).image φ := by
    rw [Finset.erase_eq, Finset.erase_eq, ← Finset.image_singleton,
      img_sdiff hφ ht.1 (by simpa using hj)]
  unfold nodeK2 mapT
  dsimp only
  refine if_congr ?_ (sumE_map hφ ht'.2.1 fun E hE => ?_) rfl
  · rw [img_eq hφ ht'.1 ht.1, img_sub hφ ht'.2.1 ht'.1, img_disj hφ ht'.2.2 ht'.1]
  have h0 := nodePoly_map (b₀ := b₀) (C := ∅) (C' := t'.2.2) (E := E) hφ hπ hT lam her
    (by simp) ht'.2.2 hE (G := gG2 b₀ t.2.1 E j)
    (G' := gG2 b₀ (t.2.1.image φ) (E.image φ) (φ j)) fun R R' h => gG2_map hφ ht.2.1 hE hj h
  rwa [Finset.image_empty, ← e] at h0

/-! ### The free releases -/

private def mapX (φ : V → W) (x : Finset V × Finset V × V) : Finset W × Finset W × W :=
  (x.1.image φ, x.2.1.image φ, φ x.2.2)

/-- All sites of the release lie in `T`. -/
private def Inx (T : Set V) (x : Finset V × Finset V × V) : Prop :=
  ↑x.1 ⊆ T ∧ ↑x.2.1 ⊆ T ∧ x.2.2 ∈ T

private lemma pathV_eq (S E : Finset V) (x : Finset V × Finset V × V) :
    pathV S E x = (∑ j ∈ S \ E,
      ((if x = (S, E, j) then (1 : ℝ) else 0) + pathV (S.erase j) E x)) / (S \ E).card := by
  rw [pathV]
  exact congrArg (· / _) (Finset.sum_attach (S \ E) fun j =>
    (if x = (S, E, j) then (1 : ℝ) else 0) + pathV (S.erase j) E x)

private lemma pathV_map (hφ : Set.InjOn φ T) {E : Finset V} (hE : ↑E ⊆ T)
    {x : Finset V × Finset V × V} (hx : Inx T x) (S : Finset V) (hS : ↑S ⊆ T) :
    pathV (S.image φ) (E.image φ) (mapX φ x) = pathV S E x := by
  induction S using Finset.strongInduction with
  | H S ih =>
    have hd : ↑(S \ E) ⊆ T := (Finset.coe_subset.2 Finset.sdiff_subset).trans hS
    rw [pathV_eq, pathV_eq S, img_sdiff hφ hS hE, Finset.sum_image (hφ.mono hd),
      Finset.card_image_of_injOn (hφ.mono hd)]
    refine congrArg (· / _) (Finset.sum_congr rfl fun j hj => ?_)
    have hjS := (Finset.mem_sdiff.1 hj).1
    have her : ↑(S.erase j) ⊆ T := (Finset.coe_subset.2 (Finset.erase_subset _ _)).trans hS
    have e : (S.image φ).erase (φ j) = (S.erase j).image φ := by
      rw [Finset.erase_eq, Finset.erase_eq, ← Finset.image_singleton,
        img_sdiff hφ hS (by simpa using hS hjS)]
    rw [e, ih _ (Finset.erase_ssubset hjS) her]
    refine congrArg (· + _) (if_congr ?_ rfl rfl)
    unfold mapX
    rw [Prod.ext_iff, Prod.ext_iff, Prod.ext_iff (x := x), Prod.ext_iff (x := x.2)]
    exact and_congr (img_eq hφ hx.1 hS)
      (and_congr (img_eq hφ hx.2.1 hE) (hφ.eq_iff hx.2.2 (hS hjS)))

private lemma convV_eq (F : Finset V) (x : Finset V × Finset V × V) :
    convV F x = -∑ E ∈ F.ssubsets.filter (fun E => E.Nonempty),
      (-1 : ℝ) ^ (F.card - E.card) * (convV E x - pathV F E x) := by
  rw [convV]
  exact congrArg Neg.neg (Finset.sum_attach (F.ssubsets.filter fun E => E.Nonempty) fun E =>
    (-1 : ℝ) ^ (F.card - E.card) * (convV E x - pathV F E x))

private lemma convV_map (hφ : Set.InjOn φ T) {x : Finset V × Finset V × V} (hx : Inx T x)
    (F : Finset V) (hF : ↑F ⊆ T) : convV (F.image φ) (mapX φ x) = convV F x := by
  induction F using Finset.strongInduction with
  | H F ih =>
    have sub : ∀ E ∈ F.ssubsets.filter (fun E => E.Nonempty), ↑E ⊆ T := fun E hE =>
      (Finset.coe_subset.2 (Finset.mem_ssubsets.1 (Finset.mem_filter.1 hE).1).subset).trans hF
    have e : (F.image φ).ssubsets.filter (fun E => E.Nonempty)
        = (F.ssubsets.filter fun E => E.Nonempty).image (Finset.image φ) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_ssubsets]
      constructor
      · rintro ⟨hA, hne⟩
        obtain ⟨B, hB, rfl⟩ := Finset.subset_image_iff.1 hA.subset
        exact ⟨B, ⟨hB.ssubset_of_ne fun h => hA.ne (by rw [h]), Finset.image_nonempty.1 hne⟩, rfl⟩
      · rintro ⟨B, ⟨hB, hne⟩, rfl⟩
        have hBT : ↑B ⊆ T := (Finset.coe_subset.2 hB.subset).trans hF
        exact ⟨(Finset.image_subset_image hB.subset).ssubset_of_ne
          fun h => hB.ne ((img_eq hφ hBT hF).1 h), hne.image φ⟩
    have inj := (Finset.image_injOn_powerset_of_injOn (hφ.mono hF)).mono
      (s₁ := ↑(F.ssubsets.filter fun E => E.Nonempty)) fun E hE => Finset.mem_powerset.2
        (Finset.mem_ssubsets.1 (Finset.mem_filter.1 hE).1).subset
    rw [convV_eq, convV_eq F, e, Finset.sum_image inj]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun E hE => ?_)
    have hEF := Finset.mem_ssubsets.1 (Finset.mem_filter.1 hE).1
    rw [Finset.card_image_of_injOn (hφ.mono hF), Finset.card_image_of_injOn (hφ.mono (sub E hE)),
      ih E hEF (sub E hE), pathV_map hφ (sub E hE) hx F hF]

/-! ### One release of the recursion -/

private lemma candV_map (h : ∀ x e, φ (nxt x e) = nxt' (φ x) (g e)) (σ : Steps m (b₀ + 1))
    (t : TermV V) :
    candV nxt' b₀ (fun i => g (σ i)) (mapT φ t) = (candV nxt b₀ σ t).image (mapT φ) := by
  have hZ : (mapT φ t).1 ∪ (mapT φ t).2.1 ∪ (mapT φ t).2.2
      = (t.1 ∪ t.2.1 ∪ t.2.2).image φ := by
    simp only [mapT, Finset.image_union]
  have hW : ∀ Z : Finset V,
      Z.image φ ∪ (Z.image φ).biUnion (fun j => Finset.univ.image fun w : Node (b₀ + 1) =>
          addrSite nxt' (fun i => g (σ i)) j w.1)
        = (Z ∪ Z.biUnion fun j => Finset.univ.image fun w : Node (b₀ + 1) =>
            addrSite nxt σ j w.1).image φ := by
    intro Z
    rw [Finset.image_union, Finset.image_biUnion, Finset.biUnion_image]
    refine congrArg (Z.image φ ∪ ·) ?_
    refine Finset.biUnion_congr rfl fun j _ => ?_
    rw [Finset.image_image]
    exact Finset.image_congr fun w _ => addrSite_map h σ j w.1
  unfold candV
  dsimp only
  rw [hZ, hW, Finset.powerset_image, ← Finset.prodMap_image_product,
    ← Finset.prodMap_image_product]
  rfl

private lemma candV_reach {σ : Steps m (b₀ + 1)} {t t' : TermV V} {v : V} {R : ℕ}
    (ht : Within (reachV nxt v R) t) (h : t' ∈ candV nxt b₀ σ t) :
    Within (reachV nxt v (R + (b₀ + 1))) t' := by
  unfold candV at h
  simp only [Finset.mem_product, Finset.mem_powerset] at h
  have hZ : ∀ z ∈ t.1 ∪ t.2.1 ∪ t.2.2, z ∈ reachV nxt v R := by
    intro z hz
    simp only [Finset.mem_union] at hz
    rcases hz with (hz | hz) | hz
    exacts [ht.1 hz, ht.2.1 hz, ht.2.2 hz]
  have hW : ∀ x ∈ (t.1 ∪ t.2.1 ∪ t.2.2) ∪ (t.1 ∪ t.2.1 ∪ t.2.2).biUnion
      (fun j => Finset.univ.image fun w : Node (b₀ + 1) => addrSite nxt σ j w.1),
      x ∈ reachV nxt v (R + (b₀ + 1)) := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact reach_mono (Nat.le_add_right _ _) (hZ x hx)
    · obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hx
      exact addrSite_reach σ (hZ j hj) _
  exact ⟨fun x hx => hW x (h.1 hx), fun x hx => hW x (h.2.1 hx), fun x hx => hW x (h.2.2 hx)⟩

private lemma mapT_injOn (hφ : Set.InjOn φ T) {s : Finset (TermV V)} (hs : ∀ t ∈ s, Within T t) :
    Set.InjOn (mapT φ) ↑s := by
  intro a ha c hc e
  simp only [mapT, Prod.mk.injEq] at e
  exact Prod.ext ((img_eq hφ (hs a ha).1 (hs c hc).1).1 e.1)
    (Prod.ext ((img_eq hφ (hs a ha).2.1 (hs c hc).2.1).1 e.2.1)
      ((img_eq hφ (hs a ha).2.2 (hs c hc).2.2).1 e.2.2))

private lemma nextW_map (hφ : Set.InjOn φ T) (h : ∀ x e, φ (nxt x e) = nxt' (φ x) (g e))
    (lam : ℝ) (σ : Steps m (b₀ + 1)) {t t' : TermV V} (ht : Within T t) (ht' : Within T t')
    (hA : ∀ j ∈ t.1 ∪ t.2.1 ∪ t.2.2, j ∈ T ∧ ∀ w, addrSite nxt σ j w ∈ T) :
    nextW lam nxt' b₀ (fun i => g (σ i)) (mapT φ t) (mapT φ t')
      = nextW lam nxt b₀ σ t t' := by
  have hπ : ∀ j w, addrSite nxt' (fun i => g (σ i)) (φ j) w = φ (addrSite nxt σ j w) :=
    fun j w => addrSite_map h σ j w
  unfold nextW
  refine if_congr Finset.image_nonempty ?_ ?_
  · show MvPolynomial.C (((t.2.2.image φ).card : ℝ)⁻¹) * ∑ j ∈ t.2.2.image φ, _ = _
    rw [Finset.card_image_of_injOn (hφ.mono ht.2.2), Finset.sum_image (hφ.mono ht.2.2)]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun j hj => ?_)
    have hj' := hA j (Finset.mem_union_right _ hj)
    exact nodeK1_map hφ (hπ j) hj'.2 lam ht ht' hj'.1
  · have hU : ↑(t.1 ∪ t.2.1) ⊆ T := by
      rw [Finset.coe_union]
      exact Set.union_subset ht.1 ht.2.1
    have hx : ∀ x ∈ (t.1 ∪ t.2.1).powerset ×ˢ (t.1 ∪ t.2.1).powerset ×ˢ (t.1 ∪ t.2.1),
        Inx T x ∧ x.2.2 ∈ t.1 ∪ t.2.1 := by
      intro x hx
      simp only [Finset.mem_product] at hx
      exact ⟨⟨powerset_within hU _ hx.1, powerset_within hU _ hx.2.1, hU hx.2.2⟩, hx.2.2⟩
    have e : ((mapT φ t).1 ∪ (mapT φ t).2.1).powerset ×ˢ
          ((mapT φ t).1 ∪ (mapT φ t).2.1).powerset ×ˢ ((mapT φ t).1 ∪ (mapT φ t).2.1)
        = ((t.1 ∪ t.2.1).powerset ×ˢ (t.1 ∪ t.2.1).powerset ×ˢ (t.1 ∪ t.2.1)).image (mapX φ) := by
      simp only [mapT, ← Finset.image_union]
      rw [Finset.powerset_image, ← Finset.prodMap_image_product, ← Finset.prodMap_image_product]
      rfl
    have hinj : Set.InjOn (mapX φ)
        ↑((t.1 ∪ t.2.1).powerset ×ˢ (t.1 ∪ t.2.1).powerset ×ˢ (t.1 ∪ t.2.1)) := by
      intro a ha c hc eq
      simp only [mapX, Prod.mk.injEq] at eq
      have ha' := (hx a ha).1
      have hc' := (hx c hc).1
      exact Prod.ext ((img_eq hφ ha'.1 hc'.1).1 eq.1)
        (Prod.ext ((img_eq hφ ha'.2.1 hc'.2.1).1 eq.2.1) (hφ ha'.2.2 hc'.2.2 eq.2.2))
    rw [e, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun x hxm => ?_
    obtain ⟨hxT, hxU⟩ := hx x hxm
    have hj' := hA x.2.2 (Finset.mem_union_left _ hxU)
    have hf : freeV (mapT φ t).1 (mapT φ t).2.1 (mapX φ x) = freeV t.1 t.2.1 x := by
      show convV (t.2.1.image φ) (mapX φ x) - pathV (t.1.image φ) (t.2.1.image φ) (mapX φ x)
        = convV t.2.1 x - pathV t.1 t.2.1 x
      rw [convV_map hφ hxT _ ht.2.1, pathV_map hφ ht.2.1 hxT _ ht.1]
    have hs : Within T (x.1, x.2.1, ∅) := ⟨hxT.1, hxT.2.1, by simp⟩
    have hk := nodeK2_map (b₀ := b₀) hφ (hπ x.2.2) hj'.2 lam hs ht' hj'.1
    have hm : mapT φ (x.1, x.2.1, ∅) = ((mapX φ x).1, (mapX φ x).2.1, ∅) := by
      simp [mapT, mapX]
    rw [hm] at hk
    rw [hf]
    exact congrArg (_ * ·) hk

/-! ### The induction -/

private lemma phiW_reach (lam : ℝ) (v : V) (k : ℕ) (σ : Fin k → Steps m (b₀ + 1)) :
    ∀ t ∈ (phiW lam nxt b₀ v k σ).support, Within (reachV nxt v (k * (b₀ + 1))) t := by
  induction k with
  | zero =>
    intro t ht
    rw [phiW] at ht
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset ht)]
    refine ⟨by simp, by simp, ?_⟩
    rw [Finset.coe_singleton, Set.singleton_subset_iff]
    exact ⟨[], Nat.zero_le _, rfl⟩
  | succ k ih =>
    intro t' ht'
    rw [phiW] at ht'
    obtain ⟨t, ht, h1⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum ht')
    obtain ⟨s, hs, h2⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h1)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h2), Nat.succ_mul]
    exact candV_reach (ih _ t ht) hs

theorem TransportStmt_holds : TransportStmt := by
  intro V W _ _ m m' nxt nxt' g φ lam b₀ k v hφ h σ
  induction k with
  | zero => simp [phiW, mapT, Finsupp.mapDomain_single]
  | succ k ih =>
    have hle : reachV nxt v (k * (b₀ + 1)) ⊆ reachV nxt v ((k + 1) * (b₀ + 1)) :=
      reach_mono (Nat.mul_le_mul_right _ k.le_succ)
    have e := ih (hφ.mono hle) (Fin.init σ)
    have hi : Fin.init (fun i w => g (σ i w)) = fun i w => g (Fin.init σ i w) := rfl
    rw [phiW, phiW, hi, e, Finsupp.sum_mapDomain_index, Finsupp.mapDomain_sum]
    · refine Finsupp.sum_congr fun t ht => ?_
      have htR := phiW_reach lam v k (Fin.init σ) t ht
      have htR' : Within (reachV nxt v ((k + 1) * (b₀ + 1))) t :=
        ⟨htR.1.trans hle, htR.2.1.trans hle, htR.2.2.trans hle⟩
      have hcand : ∀ t' ∈ candV nxt b₀ (σ (Fin.last k)) t,
          Within (reachV nxt v ((k + 1) * (b₀ + 1))) t' := by
        intro t' ht'
        rw [Nat.succ_mul]
        exact candV_reach htR ht'
      rw [candV_map h, Finset.sum_image (mapT_injOn hφ hcand), Finsupp.mapDomain_finsetSum]
      refine Finset.sum_congr rfl fun t' ht' => ?_
      rw [Finsupp.mapDomain_single, nextW_map hφ h lam _ htR' (hcand t' ht')]
      intro j hj
      have hjR : j ∈ reachV nxt v (k * (b₀ + 1)) := by
        simp only [Finset.mem_union] at hj
        rcases hj with (hj | hj) | hj
        exacts [htR.1 hj, htR.2.1 hj, htR.2.2 hj]
      refine ⟨hle hjR, fun w => ?_⟩
      rw [Nat.succ_mul]
      exact addrSite_reach _ hjR w
    · exact fun _ => by simp
    · intro t c c'
      simp only [add_mul, Finsupp.single_add, Finset.sum_add_distrib]

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.TransportStmt_holds
