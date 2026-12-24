/-
`PatAdjStmt` (o.382-384): the adjacent pairs form one pattern, and on a large torus the number of
ordered adjacent pairs presenting a placement depends on the pattern only.
-/
import HighDimSeeded.Lower.Cuts.Pat

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-- The pattern of an adjacent pair: the points `0` and `1` of `ℤ`. -/
private abbrev pairPattern : Pattern where
  m := 1
  pts := {0, 1}
  two := (Finset.card_pair (zero_ne_one (α := Fin 1 → ℤ))).ge
  full := fun _ => ⟨1, by simp, by simp⟩

/-- A coordinate of a point of a pattern, with the sign of the placement. -/
private def signed {P : Pattern} (e : Place P d n) (v : Fin P.m → ℤ) (k : Fin P.m) : ℤ :=
  if e.2.1 k then v k else -v k

/-- The site of the torus at which the point `v` is placed. -/
def site {P : Pattern} (e : Place P d n) (v : Fin P.m → ℤ) : Torus d n :=
  fun i => e.2.2 i + ∑ k, if e.1 k = i then (signed e v k : ZMod (2 * n + 2)) else 0

lemma img_eq {P : Pattern} (e : Place P d n) : P.img e = P.pts.image (site e) := rfl

private lemma site_on {P : Pattern} (e : Place P d n) (v : Fin P.m → ℤ) (k : Fin P.m) :
    site e v (e.1 k) = e.2.2 (e.1 k) + (signed e v k : ZMod (2 * n + 2)) := by
  unfold site
  simp [e.1.injective.eq_iff]

lemma site_off {P : Pattern} (e : Place P d n) (v : Fin P.m → ℤ) {i : Fin d}
    (hi : ∀ k, e.1 k ≠ i) : site e v i = e.2.2 i := by
  unfold site
  simp [hi]

private lemma cast_eq_small {x y : ℤ} (h : (x : ZMod (2 * n + 2)) = (y : ZMod (2 * n + 2)))
    (hs : |y - x| < 2 * n + 2) : x = y := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have := Int.eq_zero_of_abs_lt_dvd h (by exact_mod_cast hs)
  omega

/-- The coordinates of the points are small against the side. -/
private def Small (P : Pattern) (n : ℕ) : Prop := ∀ v ∈ P.pts, ∀ k, |v k| ≤ (n : ℤ)

private lemma abs_signed {P : Pattern} (e : Place P d n) (v : Fin P.m → ℤ) (k : Fin P.m) :
    |signed e v k| = |v k| := by
  unfold signed
  split <;> simp

private lemma signed_inj {P : Pattern} (e : Place P d n) {v w : Fin P.m → ℤ} {k : Fin P.m} :
    signed e v k = signed e w k ↔ v k = w k := by
  unfold signed
  split <;> simp

private lemma coord_eq {P : Pattern} (hP : Small P n) (e : Place P d n) {a b : Fin P.m → ℤ}
    (ha : a ∈ P.pts) (hb : b ∈ P.pts) {k : Fin P.m}
    (h : site e a (e.1 k) = site e b (e.1 k)) : b k = a k := by
  rw [site_on, site_on] at h
  have h1 := (abs_le.1 ((abs_signed e a k).trans_le (hP a ha k)))
  have h2 := (abs_le.1 ((abs_signed e b k).trans_le (hP b hb k)))
  refine ((signed_inj e).1 (cast_eq_small (add_left_cancel h) ?_)).symm
  rw [abs_lt]
  omega

private lemma site_inj {P : Pattern} (hP : Small P n) (e : Place P d n) :
    Set.InjOn (site e) P.pts := fun _ ha _ hb h =>
  funext fun k => (coord_eq hP e ha hb (congrFun h (e.1 k))).symm

/-- A step from the site of `a` leads to the site of `b` exactly along the one coordinate in which
`a` and `b` differ, by one. -/
private lemma step_iff {P : Pattern} (hP : Small P n) (e : Place P d n) {a b : Fin P.m → ℤ}
    (ha : a ∈ P.pts) (hb : b ∈ P.pts) (i : Fin d) (s : Bool) :
    tstep (site e a) (i, s) = site e b ↔
      ∃ k₀, e.1 k₀ = i ∧ (∀ k, k ≠ k₀ → b k = a k) ∧
        signed e b k₀ - signed e a k₀ = if s then 1 else -1 := by
  have hs : ((if s then 1 else -1 : ℤ) : ZMod (2 * n + 2)) = if s then 1 else -1 := by
    split <;> simp
  constructor
  · intro h
    have hi := congrFun h i
    unfold tstep at hi
    rw [Function.update_self] at hi
    obtain ⟨k₀, hk₀⟩ : ∃ k, e.1 k = i := by
      by_contra hc
      rw [not_exists] at hc
      rw [site_off e a hc, site_off e b hc, ← hs] at hi
      have h0 : ((if s then 1 else -1 : ℤ) : ZMod (2 * n + 2)) = ((0 : ℤ) : ZMod (2 * n + 2)) := by
        rw [Int.cast_zero]
        exact add_left_cancel (hi.trans (add_zero _).symm)
      have := cast_eq_small h0 (by rw [abs_lt]; split <;> omega)
      split at this <;> omega
    refine ⟨k₀, hk₀, fun k hk => ?_, ?_⟩
    · refine coord_eq hP e ha hb ?_
      have hne : e.1 k ≠ i := fun hc => hk (e.1.injective (hc.trans hk₀.symm))
      have := congrFun h (e.1 k)
      unfold tstep at this
      rwa [Function.update_of_ne hne] at this
    · subst hk₀
      rw [site_on, site_on, add_assoc, ← hs] at hi
      have h1 := (abs_le.1 ((abs_signed e a k₀).trans_le (hP a ha k₀)))
      have h2 := (abs_le.1 ((abs_signed e b k₀).trans_le (hP b hb k₀)))
      have h3 := cast_eq_small (n := n) (x := signed e a k₀ + if s then 1 else -1)
        (y := signed e b k₀) (by rw [Int.cast_add]; exact add_left_cancel hi)
        (by rw [abs_lt]; split <;> omega)
      omega
  · rintro ⟨k₀, rfl, hsame, hdiff⟩
    funext j
    unfold tstep
    rcases eq_or_ne j (e.1 k₀) with rfl | hj
    · rw [Function.update_self, site_on, site_on, add_assoc, ← hs, ← Int.cast_add]
      congr 2
      omega
    · rw [Function.update_of_ne hj]
      by_cases hr : ∃ k, e.1 k = j
      · obtain ⟨k, rfl⟩ := hr
        have hk : k ≠ k₀ := fun hc => hj (hc ▸ rfl)
        rw [site_on, site_on, (signed_inj e).2 (hsame k hk)]
      · rw [not_exists] at hr
        rw [site_off e a hr, site_off e b hr]

/-- The two points of the pattern are neighbours. -/
private def Neighbours (P : Pattern) : Prop :=
  ∃ a b : Fin P.m → ℤ, P.pts = {a, b} ∧
    ∃ k₀, (∀ k, k ≠ k₀ → b k = a k) ∧ (b k₀ - a k₀ = 1 ∨ b k₀ - a k₀ = -1)

open Classical in
private lemma adjN_img {P : Pattern} (hP : Small P n) (e : Place P d n) :
    adjN (P.img e) = if Neighbours P then 2 else 0 := by
  unfold adjN
  split
  · rename_i h
    obtain ⟨a, b, hab, k₀, hsame, hone⟩ := h
    have ha : a ∈ P.pts := by simp [hab]
    have hb : b ∈ P.pts := by simp [hab]
    have himg : P.img e = {site e a, site e b} := by
      rw [img_eq, hab, Finset.image_insert, Finset.image_singleton]
    have hsg : signed e b k₀ - signed e a k₀ = 1 ∨ signed e b k₀ - signed e a k₀ = -1 := by
      unfold signed
      split <;> omega
    set s : Bool := decide (signed e b k₀ - signed e a k₀ = 1) with hs
    have hab' : tstep (site e a) (e.1 k₀, s) = site e b := by
      refine (step_iff hP e ha hb _ _).2 ⟨k₀, rfl, hsame, ?_⟩
      rcases hsg with h | h <;> simp [hs, h]
    have hba : tstep (site e b) (e.1 k₀, !s) = site e a := by
      refine (step_iff hP e hb ha _ _).2 ⟨k₀, rfl, fun k hk => (hsame k hk).symm, ?_⟩
      rcases hsg with h | h <;> simp [hs, h] <;> omega
    have hne : site e a ≠ site e b := fun h => pat_tstep_ne _ _ (hab'.trans h.symm)
    have huniq : ∀ a' b' : Fin P.m → ℤ, a' ∈ P.pts → b' ∈ P.pts → ∀ (i : Fin d) (t : Bool),
        b' k₀ ≠ a' k₀ → (∀ k, k ≠ k₀ → b' k = a' k) → tstep (site e a') (i, t) = site e b' →
        i = e.1 k₀ ∧ signed e b' k₀ - signed e a' k₀ = if t then 1 else -1 := by
      intro a' b' ha' hb' i t hd' hsame' h
      obtain ⟨k₁, hk₁, hs₁, hd₁⟩ := (step_iff hP e ha' hb' i t).1 h
      have : k₀ = k₁ := by
        by_contra hc
        exact hd' (hs₁ _ hc)
      subst this
      exact ⟨hk₁.symm, hd₁⟩
    have hk₀ : b k₀ ≠ a k₀ := by omega
    have heq : (Finset.univ.filter fun y : Torus d n × (Fin d × Bool) =>
        {y.1, tstep y.1 y.2} = P.img e)
        = {(site e a, (e.1 k₀, s)), (site e b, (e.1 k₀, !s))} := by
      ext ⟨y, i, t⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, himg]
      constructor
      · intro h
        rw [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, Set.pair_eq_pair_iff] at h
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · left
          obtain ⟨rfl, hd'⟩ := huniq a b ha hb i t hk₀ hsame h
          refine ⟨rfl, rfl, ?_⟩
          cases t <;> simp at hd' <;> simp [hs, hd']
        · right
          obtain ⟨rfl, hd'⟩ := huniq b a hb ha i t hk₀.symm (fun k hk => (hsame k hk).symm) h
          refine ⟨rfl, rfl, ?_⟩
          have h' : signed e b k₀ - signed e a k₀ = if t then -1 else 1 := by
            cases t <;> simp at hd' ⊢ <;> omega
          cases t <;> simp at h' <;> simp [hs, h']
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · rw [hab']
        · rw [hba, Finset.pair_comm]
    rw [heq, Finset.card_pair (fun h => hne (congrArg Prod.fst h))]
  · rename_i h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨y, i, t⟩ - hy
    have hmem : ∀ z ∈ ({y, tstep y (i, t)} : Finset (Torus d n)), ∃ v ∈ P.pts, site e v = z := by
      intro z hz
      rw [hy, img_eq] at hz
      exact Finset.mem_image.1 hz
    obtain ⟨a, ha, rfl⟩ := hmem y (Finset.mem_insert_self _ _)
    obtain ⟨b, hb, hb'⟩ := hmem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨k₀, -, hsame, hdiff⟩ := (step_iff hP e ha hb i t).1 hb'.symm
    refine h ⟨a, b, ?_, k₀, hsame, ?_⟩
    · refine Finset.Subset.antisymm (fun v hv => ?_) (by
        simp [Finset.insert_subset_iff, ha, hb])
      have : site e v ∈ ({site e a, tstep (site e a) (i, t)} : Finset (Torus d n)) := by
        rw [hy, img_eq]
        exact Finset.mem_image_of_mem _ hv
      rw [← hb', Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h
      · exact Finset.mem_insert.2 (Or.inl (site_inj hP e hv ha h))
      · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (site_inj hP e hv hb h)))
    · unfold signed at hdiff
      split at hdiff <;> split at hdiff <;> omega

theorem PatAdjStmt_holds : PatAdjStmt := by
  refine ⟨pairPattern, fun d n A hd hA => ?_, fun P => ?_⟩
  · unfold adjN at hA
    obtain ⟨⟨y, i, s⟩, hy⟩ := Finset.card_ne_zero.1 hA
    rw [← (Finset.mem_filter.1 hy).2]
    obtain ⟨emb, hemb⟩ : ∃ emb : Fin pairPattern.m ↪ Fin d, ∀ k, emb k = i :=
      ⟨⟨fun _ => i, fun a b _ => Subsingleton.elim (α := Fin 1) a b⟩, fun _ => rfl⟩
    refine ⟨(emb, fun _ => s, y), ?_⟩
    rw [img_eq]
    change Finset.image _ ({0, 1} : Finset (Fin 1 → ℤ)) = _
    rw [Finset.image_insert, Finset.image_singleton]
    congr 1
    · funext j
      simp [site, signed]
    · congr 1
      funext j
      unfold site signed tstep
      rw [Function.update_apply]
      simp only [hemb]
      change y j + ∑ _k : Fin 1, _ = _
      rw [Fin.sum_univ_one]
      by_cases hj : i = j
      · subst hj
        cases s <;> simp
      · cases s <;> simp [hj, Ne.symm hj]
  · classical
    set M : ℕ := ∑ v ∈ P.pts, ∑ k, (v k).natAbs with hM
    refine ⟨if Neighbours P then 2 else 0, 0, fun d _ => ⟨M, fun n hn e => ?_⟩⟩
    have hP : Small P n := by
      intro v hv k
      have h1 : (v k).natAbs ≤ ∑ k, (v k).natAbs :=
        Finset.single_le_sum (f := fun k => (v k).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ k)
      have h2 : ∑ k, (v k).natAbs ≤ M :=
        Finset.single_le_sum (f := fun v : Fin P.m → ℤ => ∑ k, (v k).natAbs)
          (fun _ _ => Nat.zero_le _) hv
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1.trans (h2.trans hn)
    refine ⟨?_, adjN_img hP e⟩
    rw [img_eq, Finset.card_image_of_injOn (site_inj hP e)]
    exact P.two

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.PatAdjStmt_holds
