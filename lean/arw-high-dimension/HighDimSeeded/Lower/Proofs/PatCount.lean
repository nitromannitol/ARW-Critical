/-
`PatCountStmt` (o.382-384, o.393): finitely many patterns, up to the automorphisms, present every
set a fixed number of times.

The representatives are the patterns of the list with the axes on which all their points agree
removed (a placement of the removed axes can be absorbed into the translation; with them the number
of placements would grow with `d`). The number of placements of such a pattern onto the image of
another one is the number of isomorphisms of the two patterns, so it depends neither on `d` nor
on `n`.
-/
import HighDimSeeded.Lower.Pieces2
import HighDimSeeded.Lower.Proofs.PatAdj

set_option autoImplicit false

namespace ArwHighDim.Seeded.Lower

open LowerCut (site img_eq site_off)

variable {d n : ℕ}

/-! ## Signs -/

private def sg (b : Bool) (a : ℤ) : ℤ := if b then a else -a

private lemma sg_add (b : Bool) (a c : ℤ) : sg b (a + c) = sg b a + sg b c := by
  cases b <;> simp [sg, add_comm]

private lemma sg_sub (b : Bool) (a c : ℤ) : sg b (a - c) = sg b a - sg b c := by
  cases b <;> simp [sg, sub_eq_add_neg, add_comm]

private lemma sg_beq (b c : Bool) (a : ℤ) : sg (b == c) a = sg b (sg c a) := by
  cases b <;> cases c <;> simp [sg]

private lemma sg_bound {a : ℤ} {B : ℕ} (b : Bool) (h : |a| ≤ B) :
    -(B : ℤ) ≤ sg b a ∧ sg b a ≤ B := by
  have := abs_le.mp h
  cases b <;> simp [sg] <;> omega

private lemma sg_cancel {N : ℕ} (c : Bool) {a b : ℤ} (h : (sg c a : ZMod N) = sg c b) :
    (a : ZMod N) = b := by
  cases c <;> simpa [sg] using h

private lemma eq_of_cast {a b : ℤ} (h : (a : ZMod (2 * n + 2)) = b)
    (hab : |b - a| < ((2 * n + 2 : ℕ) : ℤ)) : a = b := by
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub a b (2 * n + 2)).mp h
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 hab
  omega

/-! ## The sites of a placement -/

private lemma site_at {P : Pattern} (e : Place P d n) (v : Fin P.m → ℤ) {k : Fin P.m} {i : Fin d}
    (h : e.1 k = i) : site e v i = e.2.2 i + (sg (e.2.1 k) (v k) : ZMod (2 * n + 2)) := by
  subst h
  unfold site
  simp [e.1.injective.eq_iff]
  rfl

/-! ## Patterns with no constant axis -/

private def Moving (P : Pattern) : Prop := ∀ k, ∃ u ∈ P.pts, ∃ v ∈ P.pts, u k ≠ v k

private def Small (B : ℕ) (P : Pattern) : Prop := ∀ v ∈ P.pts, ∀ k, |v k| ≤ (B : ℤ)

/-- An axis of the torus is used by a placement iff two of its sites differ there. -/
private lemma used_iff {P : Pattern} {B : ℕ} (hm : Moving P) (hb : Small B P)
    (hn : 4 * B < 2 * n + 2) (e : Place P d n) (i : Fin d) :
    (∃ k, e.1 k = i) ↔ ∃ a ∈ P.img e, ∃ b ∈ P.img e, a i ≠ b i := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨u, hu, v, hv, huv⟩ := hm k
    refine ⟨site e u, Finset.mem_image_of_mem _ hu, site e v, Finset.mem_image_of_mem _ hv, ?_⟩
    intro h
    rw [site_at e u hk, site_at e v hk] at h
    have h1 := sg_cancel _ (add_left_cancel h)
    have h2 := abs_le.mp (hb u hu k)
    have h3 := abs_le.mp (hb v hv k)
    exact huv (eq_of_cast h1 (abs_lt.mpr ⟨by omega, by omega⟩))
  · rintro ⟨a, ha, b, hb', hab⟩
    by_contra h
    rw [img_eq, Finset.mem_image] at ha hb'
    obtain ⟨u, _, rfl⟩ := ha
    obtain ⟨v, _, rfl⟩ := hb'
    have h' : ∀ k, e.1 k ≠ i := fun k hk => h ⟨k, hk⟩
    exact hab (by rw [site_off e u h', site_off e v h'])

/-! ## Isomorphisms of patterns -/

private def shiftMap {Q Q' : Pattern} (x : (Fin Q'.m ≃ Fin Q.m) × (Fin Q'.m → Bool))
    (t : Fin Q'.m → ℤ) (v : Fin Q.m → ℤ) : Fin Q'.m → ℤ :=
  fun k => t k + sg (x.2 k) (v (x.1 k))

open scoped Classical in
private noncomputable def isos (Q Q' : Pattern) :
    Finset ((Fin Q'.m ≃ Fin Q.m) × (Fin Q'.m → Bool)) :=
  Finset.univ.filter fun x => ∃ t, Q.pts.image (shiftMap x t) = Q'.pts

private lemma mem_isos {Q Q' : Pattern} {x : (Fin Q'.m ≃ Fin Q.m) × (Fin Q'.m → Bool)} :
    x ∈ isos Q Q' ↔ ∃ t, Q.pts.image (shiftMap x t) = Q'.pts := by
  simp [isos]

private lemma one_le_isos (Q : Pattern) : 1 ≤ (isos Q Q).card := by
  refine Finset.card_pos.mpr ⟨(Equiv.refl _, fun _ => true), mem_isos.mpr ⟨0, ?_⟩⟩
  have h : shiftMap (Q := Q) (Q' := Q) (Equiv.refl _, fun _ => true) 0 = id := by
    funext v k
    simp [shiftMap, sg]
  rw [h, Finset.image_id]

/-- The translation of an isomorphism is determined: compare the sums of the points. -/
private lemma shift_unique {Q Q' : Pattern} (x : (Fin Q'.m ≃ Fin Q.m) × (Fin Q'.m → Bool))
    {t t' : Fin Q'.m → ℤ} (h : Q.pts.image (shiftMap x t) = Q'.pts)
    (h' : Q.pts.image (shiftMap x t') = Q'.pts) : t = t' := by
  have inj : ∀ s, Set.InjOn (shiftMap (Q := Q) (Q' := Q') x s) Q.pts := by
    intro s u _ v _ huv
    funext k
    have := congrFun huv (x.1.symm k)
    simp only [shiftMap, Equiv.apply_symm_apply, add_right_inj] at this
    revert this
    cases x.2 (x.1.symm k) <;> simp [sg]
  funext k
  have hs : ∀ s, Q.pts.image (shiftMap x s) = Q'.pts →
      ∑ u ∈ Q'.pts, u k = (Q.pts.card : ℤ) * s k + ∑ v ∈ Q.pts, sg (x.2 k) (v (x.1 k)) := by
    intro s hs
    rw [← hs, Finset.sum_image (inj s)]
    simp [shiftMap, Finset.sum_add_distrib]
  have hc : (Q.pts.card : ℤ) ≠ 0 := by
    have := Q.two
    omega
  exact mul_left_cancel₀ hc (add_right_cancel ((hs t h).symm.trans (hs t' h')))

/-! ## The number of placements onto an image -/

private def move {Q Q' : Pattern} (e0 : Place Q' d n)
    (x : (Fin Q'.m ≃ Fin Q.m) × (Fin Q'.m → Bool)) (t : Fin Q'.m → ℤ) : Place Q d n :=
  (x.1.symm.toEmbedding.trans e0.1, fun j => e0.2.1 (x.1.symm j) == x.2 (x.1.symm j), site e0 t)

private lemma site_move {Q Q' : Pattern} (e0 : Place Q' d n)
    (x : (Fin Q'.m ≃ Fin Q.m) × (Fin Q'.m → Bool)) (t : Fin Q'.m → ℤ) (v : Fin Q.m → ℤ) :
    site (move e0 x t) v = site e0 (shiftMap x t v) := by
  funext i
  by_cases h : ∃ k, e0.1 k = i
  · obtain ⟨k, rfl⟩ := h
    have h1 : (move (Q := Q) e0 x t).1 (x.1 k) = e0.1 k := by simp [move]
    have h2 : (move (Q := Q) e0 x t).2.1 (x.1 k) = (e0.2.1 k == x.2 k) := by simp [move]
    have h3 : (move (Q := Q) e0 x t).2.2 (e0.1 k) = site e0 t (e0.1 k) := rfl
    rw [site_at (move e0 x t) v h1, h2, h3, site_at e0 t rfl, site_at e0 (shiftMap x t v) rfl,
      sg_beq]
    simp only [shiftMap, sg_add, Int.cast_add, add_assoc]
  · have h' : ∀ j, (move (Q := Q) e0 x t).1 j ≠ i := fun j hj => h ⟨x.1.symm j, hj⟩
    have h0 : ∀ k, e0.1 k ≠ i := fun k hk => h ⟨k, hk⟩
    rw [site_off _ v h', site_off e0 _ h0]
    exact site_off e0 t h0

private lemma card_fiber {Q Q' : Pattern} {B : ℕ} (hQ : Moving Q) (hQ' : Moving Q')
    (hb : Small B Q) (hb' : Small B Q') (hn : 4 * B < 2 * n + 2) (e0 : Place Q' d n) :
    (Finset.univ.filter fun e : Place Q d n => Q.img e = Q'.img e0).card = (isos Q Q').card := by
  symm
  refine Finset.card_bij (fun x hx => move e0 x (Classical.choose (mem_isos.mp hx))) ?_ ?_ ?_
  · intro x hx
    have ht := Classical.choose_spec (mem_isos.mp hx)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [img_eq, img_eq e0]
    conv_rhs => rw [← ht, Finset.image_image]
    exact Finset.image_congr fun v _ => site_move e0 x _ v
  · intro x _ y _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun e : Place Q d n => e.2.1) h
    have hπ : x.1 = y.1 := by
      have : x.1.symm = y.1.symm :=
        Equiv.ext fun j => e0.1.injective (by simpa [move] using DFunLike.congr_fun h1 j)
      simpa using congrArg Equiv.symm this
    refine Prod.ext hπ (funext fun k => ?_)
    have := congrFun h2 (x.1 k)
    simp only [move, Equiv.symm_apply_apply] at this
    rw [hπ, Equiv.symm_apply_apply] at this
    revert this
    cases e0.2.1 k <;> cases x.2 k <;> cases y.2 k <;> simp
  · intro e he
    have he : Q.img e = Q'.img e0 := (Finset.mem_filter.mp he).2
    have hr : Set.range e0.1 = Set.range e.1 := by
      ext i
      rw [Set.mem_range, Set.mem_range, used_iff hQ' hb' hn e0, used_iff hQ hb hn e, he]
    let π : Fin Q'.m ≃ Fin Q.m := (Equiv.ofInjective e0.1 e0.1.injective).trans
      ((Equiv.subtypeEquivRight fun x => by rw [hr]).trans
          (Equiv.ofInjective e.1 e.1.injective).symm)
    have hπ : ∀ k, e.1 (π k) = e0.1 k := fun k => by
      simp [π, Equiv.apply_ofInjective_symm]
    let δ : Fin Q'.m → Bool := fun k => e.2.1 (π k) == e0.2.1 k
    have hsg : ∀ k a, sg (e0.2.1 k) (sg (δ k) a) = sg (e.2.1 (π k)) a := fun k a => by
      simp only [δ]
      cases e.2.1 (π k) <;> cases e0.2.1 k <;> simp [sg]
    have hmeet : ∀ v u, site e v = site e0 u → ∀ k,
        e.2.2 (e0.1 k) + (sg (e.2.1 (π k)) (v (π k)) : ZMod (2 * n + 2))
          = e0.2.2 (e0.1 k) + (sg (e0.2.1 k) (u k) : ZMod (2 * n + 2)) := fun v u h k => by
      rw [← site_at e v (hπ k), ← site_at e0 u rfl, h]
    obtain ⟨v0, h0⟩ : Q.pts.Nonempty := Finset.card_pos.mp (by have := Q.two; omega)
    have hv0 : site e v0 ∈ Q'.img e0 := he ▸ Finset.mem_image_of_mem _ h0
    obtain ⟨u0, hu0, huv0⟩ := Finset.mem_image.mp (img_eq e0 ▸ hv0)
    let t : Fin Q'.m → ℤ := fun k => u0 k - sg (δ k) (v0 (π k))
    have key : ∀ v ∈ Q.pts, ∀ u ∈ Q'.pts, site e v = site e0 u → shiftMap (π, δ) t v = u := by
      intro v hv u hu h
      funext k
      have h1 := hmeet v u h k
      have h2 := hmeet v0 u0 huv0.symm k
      have h3 : ((sg (e.2.1 (π k)) (v (π k)) - sg (e.2.1 (π k)) (v0 (π k)) : ℤ) : ZMod (2 * n + 2))
          = ((sg (e0.2.1 k) (u k - u0 k) : ℤ) : ZMod (2 * n + 2)) := by
        rw [sg_sub (e0.2.1 k)]
        push_cast
        linear_combination h1 - h2
      rw [← hsg k, ← hsg k, ← sg_sub (e0.2.1 k)] at h3
      have h4 := sg_cancel _ h3
      have b1 := sg_bound (δ k) (hb v hv (π k))
      have b2 := sg_bound (δ k) (hb v0 h0 (π k))
      have b3 := abs_le.mp (hb' u hu k)
      have b4 := abs_le.mp (hb' u0 hu0 k)
      have h5 := eq_of_cast h4 (abs_lt.mpr ⟨by omega, by omega⟩)
      show u0 k - sg (δ k) (v0 (π k)) + sg (δ k) (v (π k)) = u k
      omega
    have himg : Q.pts.image (shiftMap (π, δ) t) = Q'.pts := by
      ext u
      constructor
      · intro hu
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
        have : site e v ∈ Q'.img e0 := he ▸ Finset.mem_image_of_mem _ hv
        obtain ⟨u, hu, h⟩ := Finset.mem_image.mp (img_eq e0 ▸ this)
        rw [key v hv u hu h.symm]
        exact hu
      · intro hu
        have : site e0 u ∈ Q.img e := he.symm ▸ Finset.mem_image_of_mem _ hu
        obtain ⟨v, hv, h⟩ := Finset.mem_image.mp (img_eq e ▸ this)
        exact Finset.mem_image.mpr ⟨v, hv, key v hv u hu h⟩
    have hx : (π, δ) ∈ isos Q Q' := mem_isos.mpr ⟨t, himg⟩
    refine ⟨(π, δ), hx, ?_⟩
    rw [shift_unique _ (Classical.choose_spec (mem_isos.mp hx)) himg]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext j : 1
      show e0.1 (π.symm j) = e.1 j
      rw [← hπ, Equiv.apply_symm_apply]
    · funext j
      show (e0.2.1 (π.symm j) == (e.2.1 (π (π.symm j)) == e0.2.1 (π.symm j))) = e.2.1 j
      rw [Equiv.apply_symm_apply]
      cases e.2.1 j <;> cases e0.2.1 (π.symm j) <;> rfl
    · funext i
      show site e0 t i = e.2.2 i
      by_cases h : ∃ k, e0.1 k = i
      · obtain ⟨k, rfl⟩ := h
        have h1 := hmeet v0 u0 huv0.symm k
        rw [← hsg k] at h1
        rw [site_at e0 t rfl]
        simp only [t, sg_sub, Int.cast_sub]
        linear_combination -h1
      · have h' : ∀ k, e0.1 k ≠ i := fun k hk => h ⟨k, hk⟩
        have h1 : ∀ j, e.1 j ≠ i := fun j hj => by
          have : i ∈ Set.range e.1 := ⟨j, hj⟩
          rw [← hr] at this
          exact h this
        have := congrFun huv0 i
        rw [site_off e0 u0 h', site_off e v0 h1] at this
        rw [site_off e0 t h', this]

/-! ## Removing the constant axes -/

private noncomputable def axes (P : Pattern) : Finset (Fin P.m) :=
  Finset.univ.filter fun k => ∃ u ∈ P.pts, ∃ v ∈ P.pts, u k ≠ v k

private noncomputable def kap (P : Pattern) : Fin (axes P).card ↪ Fin P.m :=
  (axes P).equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

private lemma kap_mem (P : Pattern) (j : Fin (axes P).card) : kap P j ∈ axes P :=
  ((axes P).equivFin.symm j).2

private lemma kap_equivFin (P : Pattern) {k : Fin P.m} (h : k ∈ axes P) :
    kap P ((axes P).equivFin ⟨k, h⟩) = k := by
  simp [kap]

private lemma const_off (P : Pattern) {k : Fin P.m} (h : k ∉ axes P) {u v : Fin P.m → ℤ}
    (hu : u ∈ P.pts) (hv : v ∈ P.pts) : u k = v k := by
  by_contra huv
  exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, v, hv, huv⟩)

private lemma restrict_injOn (P : Pattern) :
    Set.InjOn (fun (v : Fin P.m → ℤ) j => v (kap P j)) P.pts := by
  intro u hu v hv huv
  funext k
  by_cases h : k ∈ axes P
  · have := congrFun huv ((axes P).equivFin ⟨k, h⟩)
    simpa only [kap_equivFin P h] using this
  · exact const_off P h hu hv

private lemma red_moves (P : Pattern) (j : Fin (axes P).card) :
    ∃ u ∈ P.pts.image (fun v j => v (kap P j)), ∃ v ∈ P.pts.image (fun v j => v (kap P j)),
      u j ≠ v j := by
  obtain ⟨u, hu, v, hv, huv⟩ := (Finset.mem_filter.mp (kap_mem P j)).2
  exact ⟨_, Finset.mem_image_of_mem _ hu, _, Finset.mem_image_of_mem _ hv, huv⟩

private noncomputable def red (P : Pattern) : Pattern where
  m := (axes P).card
  pts := P.pts.image fun v j => v (kap P j)
  two := by
    rw [Finset.card_image_of_injOn (restrict_injOn P)]
    exact P.two
  full := fun j => by
    obtain ⟨u, hu, v, hv, huv⟩ := red_moves P j
    by_cases h : u j = 0
    · exact ⟨v, hv, fun h' => huv (h.trans h'.symm)⟩
    · exact ⟨u, hu, h⟩

private lemma red_moving (P : Pattern) : Moving (red P) := red_moves P

private lemma red_small {P : Pattern} {B : ℕ} (h : Small B P) : Small B (red P) := by
  intro w hw j
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  exact h v hv _

/-- The constant coordinates of the pattern, as a point. -/
private noncomputable def base (P : Pattern) (v0 : Fin P.m → ℤ) : Fin P.m → ℤ :=
  fun k => if k ∈ axes P then 0 else v0 k

private noncomputable def down (P : Pattern) (v0 : Fin P.m → ℤ) (e : Place P d n) :
    Place (red P) d n :=
  ((kap P).trans e.1, fun j => e.2.1 (kap P j), site e (base P v0))

private lemma img_down {P : Pattern} {v0 : Fin P.m → ℤ} (h0 : v0 ∈ P.pts) (e : Place P d n) :
    (red P).img (down P v0 e) = P.img e := by
  have key : ∀ v ∈ P.pts, site (down P v0 e) (fun j => v (kap P j)) = site e v := by
    intro v hv
    funext i
    have hw : (down P v0 e).2.2 i = site e (base P v0) i := rfl
    by_cases h : ∃ k, e.1 k = i
    · obtain ⟨k, rfl⟩ := h
      by_cases hk : k ∈ axes P
      · have h1 : (down P v0 e).1 ((axes P).equivFin ⟨k, hk⟩) = e.1 k := by
          change e.1 (kap P ((axes P).equivFin ⟨k, hk⟩)) = e.1 k
          rw [kap_equivFin P hk]
        rw [site_at (down P v0 e) _ h1, hw, site_at e (base P v0) rfl, site_at e v rfl]
        change _ + (sg (e.2.1 k) (base P v0 k) : ZMod (2 * n + 2))
          + (sg (e.2.1 (kap P ((axes P).equivFin ⟨k, hk⟩)))
              (v (kap P ((axes P).equivFin ⟨k, hk⟩))) : ZMod (2 * n + 2)) = _
        rw [kap_equivFin P hk]
        simp [base, hk, sg]
      · have h1 : ∀ j, (down P v0 e).1 j ≠ e.1 k := fun j hj => by
          have : kap P j = k := e.1.injective hj
          exact hk (this ▸ kap_mem P j)
        rw [site_off (down P v0 e) _ h1, hw, site_at e (base P v0) rfl, site_at e v rfl,
          const_off P hk hv h0]
        simp [base, hk]
    · have h' : ∀ k, e.1 k ≠ i := fun k hk => h ⟨k, hk⟩
      have h1 : ∀ j, (down P v0 e).1 j ≠ i := fun j hj => h' _ hj
      rw [site_off (down P v0 e) _ h1, hw, site_off e _ h', site_off e _ h']
  rw [img_eq, img_eq e]
  change (P.pts.image fun v j => v (kap P j)).image (site (down P v0 e)) = _
  exact Finset.image_image.trans (Finset.image_congr key)

private lemma down_surj {P : Pattern} (v0 : Fin P.m → ℤ) (h : P.m ≤ d) (f : Place (red P) d n) :
    ∃ e : Place P d n, down P v0 e = f := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun j => Fin.castLE h (kap P j)) (fun j => f.1 j)
    ((Fin.castLE_injective h).comp (kap P).injective) f.1.injective
  let ι : Fin P.m ↪ Fin d := (Fin.castLEEmb h).trans σ.toEmbedding
  have hι : ∀ j, ι (kap P j) = f.1 j := hσ
  let ε : Fin P.m → Bool := fun k =>
    if hk : k ∈ axes P then f.2.1 ((axes P).equivFin ⟨k, hk⟩) else true
  let w : Torus d n := fun i => f.2.2 i - site (P := P) (ι, ε, 0) (base P v0) i
  refine ⟨(ι, ε, w), ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext j : 1
    exact hι j
  · funext j
    change ε (kap P j) = f.2.1 j
    have hk := kap_mem P j
    simp only [ε, dite_eq_left hk]
    exact congrArg f.2.1 ((kap P).injective (kap_equivFin P hk))
  · funext i
    change site (P := P) (ι, ε, w) (base P v0) i = f.2.2 i
    have h : site (P := P) (ι, ε, w) (base P v0) i =
        w i + site (P := P) (ι, ε, 0) (base P v0) i := by
      exact congrArg (w i + ·) (zero_add _).symm
    rw [h]
    exact sub_add_cancel _ _

/-! ## The statement -/

theorem PatCountStmt_holds : PatCountStmt := by
  intro Pl
  let L : List Pattern := Pl.map red
  let B : ℕ := (Pl.map fun P => ∑ v ∈ P.pts, ∑ k, (v k).natAbs).sum
  let c : Pattern → ℕ := fun Q => (L.map fun Q' => (isos Q' Q).card).sum
  have hgood : ∀ Q ∈ L, Moving Q ∧ Small B Q := by
    intro Q hQ
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hQ
    refine ⟨red_moving P, red_small fun v hv k => ?_⟩
    have h1 : (v k).natAbs ≤ ∑ v ∈ P.pts, ∑ k, (v k).natAbs :=
      (Finset.single_le_sum (f := fun k => (v k).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ k)).trans (Finset.single_le_sum
          (f := fun v : Fin P.m → ℤ => ∑ k, (v k).natAbs) (fun _ _ => Nat.zero_le _) hv)
    have h2 : (∑ v ∈ P.pts, ∑ k, (v k).natAbs) ≤ B :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨P, hP, rfl⟩)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans h2
  refine ⟨L.map fun Q => (Q, c Q), (Pl.map Pattern.m).sum, fun d hd => ⟨2 * B, fun n hn => ?_⟩⟩
  have hn' : 4 * B < 2 * n + 2 := by omega
  have hm : ∀ P ∈ Pl, P.m ≤ d := fun P hP =>
    (List.le_sum_of_mem (List.mem_map.mpr ⟨P, hP, rfl⟩)).trans hd
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hx
    exact (one_le_isos Q).trans (List.le_sum_of_mem (List.mem_map.mpr ⟨Q, hQ, rfl⟩))
  · rintro A ⟨P, hP, e, rfl⟩
    obtain ⟨v0, h0⟩ : P.pts.Nonempty := Finset.card_pos.mp (by have := P.two; omega)
    have hQ0 : red P ∈ L := List.mem_map.mpr ⟨P, hP, rfl⟩
    let N : Pattern → ℕ := fun Q =>
      (Finset.univ.filter fun e' : Place Q d n => Q.img e' = P.img e).card
    have hN : ∀ Q ∈ L, N Q = (isos Q (red P)).card := by
      intro Q hQ
      have := card_fiber (hgood Q hQ).1 (hgood _ hQ0).1 (hgood Q hQ).2 (hgood _ hQ0).2 hn'
        (down P v0 e)
      rwa [img_down h0] at this
    have hS : 0 < (L.map N).sum := by
      have h1 : 1 ≤ N (red P) := (hN _ hQ0) ▸ one_le_isos _
      exact h1.trans (List.le_sum_of_mem (List.mem_map.mpr ⟨_, hQ0, rfl⟩))
    have hterm : ∀ Q ∈ L, (N Q : ℚ) / (c Q : ℚ) = (N Q : ℚ) / ((L.map N).sum : ℚ) := by
      intro Q hQ
      rcases Nat.eq_zero_or_pos (N Q) with h | h
      · simp [h]
      obtain ⟨e1, he1⟩ := Finset.card_pos.mp h
      have he1 : Q.img e1 = P.img e := (Finset.mem_filter.mp he1).2
      have : c Q = (L.map N).sum := by
        refine congrArg List.sum (List.map_congr_left fun Q' hQ' => ?_)
        have := card_fiber (hgood Q' hQ').1 (hgood Q hQ).1 (hgood Q' hQ').2 (hgood Q hQ).2 hn' e1
        rw [he1] at this
        exact this.symm
      rw [this]
    have hcast : (L.map fun Q => (N Q : ℚ)).sum = ((L.map N).sum : ℚ) := by
      rw [Nat.cast_list_sum]
      simp only [List.map_map]
      rfl
    rw [List.map_map]
    change (L.map fun Q => (N Q : ℚ) / (c Q : ℚ)).sum = 1
    rw [List.map_congr_left hterm]
    simp only [div_eq_mul_inv, List.sum_map_mul_right]
    rw [hcast]
    exact mul_inv_cancel₀ (by exact_mod_cast hS.ne')
  · intro A hA x hx e he
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hx
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hQ
    obtain ⟨v0, h0⟩ : P.pts.Nonempty := Finset.card_pos.mp (by have := P.two; omega)
    obtain ⟨e', rfl⟩ := down_surj v0 (hm P hP) e
    rw [img_down h0] at he
    exact hA ⟨P, hP, e', he⟩

end ArwHighDim.Seeded.Lower
