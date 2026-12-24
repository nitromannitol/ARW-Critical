/-
The reward of the seeded exploration is a polynomial in the state (o.447-480).  Which placements
of a pattern lie near the recorded sites depends on the dimension only through the axes on which
all points of the pattern agree, so their number is a polynomial in `d`.  The kernel bound then
makes the coefficient divisible by the matching power of `τ`.
-/
import HighDimSeeded.Lower.Cuts.Local
import HighDimSeeded.Lower.Cuts.Propag

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold Filter
open scoped Topology Classical

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-! ## Positions as integer points -/

/-- A point of `ℤ^A` put on the first `A` axes of the torus. -/
private def emb {A : ℕ} (a : Fin A → ℤ) : Torus d n := fun i =>
  if h : i.val < A then ((a ⟨i.val, h⟩ : ℤ) : ZMod (2 * n + 2)) else 0

private lemma emb_add {A : ℕ} (a b : Fin A → ℤ) : (emb (a + b) : Torus d n) = emb a + emb b := by
  funext i
  simp only [emb, Pi.add_apply]
  split_ifs <;> simp

private lemma cast_inj {x y : ℤ} {R : ℕ} (hx : |x| ≤ R) (hy : |y| ≤ R) (hR : R < n + 1)
    (h : (x : ZMod (2 * n + 2)) = (y : ZMod (2 * n + 2))) : x = y := by
  have hdv := (ZMod.intCast_eq_intCast_iff_dvd_sub x y (2 * n + 2)).1 h
  have : y - x = 0 := Int.eq_zero_of_abs_lt_dvd hdv (by
    have := abs_sub y x
    push_cast
    omega)
  omega

private lemma emb_inj {A R : ℕ} (hA : A ≤ d) (hR : R < n + 1) {a b : Fin A → ℤ}
    (ha : ∀ i, |a i| ≤ R) (hb : ∀ i, |b i| ≤ R) (h : (emb a : Torus d n) = emb b) : a = b := by
  funext i
  have := congrFun h ⟨i.val, lt_of_lt_of_le i.isLt hA⟩
  simp only [emb, i.isLt, dite_eq_left] at this
  exact cast_inj (ha i) (hb i) hR this

private lemma fpos_bound {H : ℕ} (F : Forest H) : ∀ k i, |fpos F k i| ≤ (k : ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i
    cases k with
    | zero => simp [fpos]
    | succ k =>
      rw [fpos, Pi.add_apply]
      have hp : parent (k + 1) < k + 1 := by unfold parent; omega
      refine (abs_add_le _ _).trans ?_
      have h1 := ih _ hp i
      have h2 : |((F (k + 1)).elim 0 (fun m => unit m.step)) i| ≤ 1 := by
        cases F (k + 1) with
        | none => simp
        | some m =>
          simp only [Option.elim, ArwHighDim.Seeded.unit, Pi.single_apply]
          split_ifs <;> simp
      have : parent (k + 1) ≤ k := by unfold parent; omega
      push_cast
      omega

private def nearI (H L : ℕ) (t : RawState H) (B : Finset (Fin (2 ^ (H + 1)) → ℤ)) : Prop :=
  (∀ x ∈ B, ∃ k ∈ firstSet H t, fpos (ofState t) k = x) ∧
  (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∀ j ∈ firstSet H t, fpos (ofState t) j = x →
    ∀ k ∈ firstSet H t, fpos (ofState t) k = y → hdist j k ≤ L) ∧
  ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ ∃ j ∈ firstSet H t, fpos (ofState t) j = x ∧
    ∃ k ∈ firstSet H t, fpos (ofState t) k = y ∧ lcaGen j k = 0

private lemma first_bound {H : ℕ} (t : RawState H) {k : ℕ} (hk : k ∈ firstSet H t)
    (i : Fin (2 ^ (H + 1))) : |fpos (ofState t) k i| ≤ ((2 ^ H : ℕ) : ℤ) := by
  have h2 : k < 2 ^ H - 1 := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
  refine (fpos_bound (ofState t) k i).trans ?_
  exact_mod_cast (show k ≤ 2 ^ H by omega)

private lemma near_iff {H L R : ℕ} (t : RawState H) (hA : 2 ^ (H + 1) ≤ d) (hR : R < n + 1)
    (hB : 2 ^ H ≤ R) (B : Finset (Fin (2 ^ (H + 1)) → ℤ)) (hb : ∀ a ∈ B, ∀ i, |a i| ≤ (R : ℤ)) :
    nearH H L t (B.image (emb (d := d) (n := n))) ↔ nearI H L t B := by
  have hpos : ∀ k ∈ firstSet H t, ∀ a ∈ B,
      ((posH H t k : Torus d n) = emb a ↔ fpos (ofState t) k = a) := by
    intro k hk a ha
    constructor
    · intro h
      refine emb_inj hA hR (fun i => ?_) (hb a ha) h
      exact (first_bound t hk i).trans (by exact_mod_cast hB)
    · rintro rfl; rfl
  have hne : ∀ a ∈ B, ∀ b ∈ B, ((emb a : Torus d n) ≠ emb b ↔ a ≠ b) := fun a ha b hb' =>
    not_congr ⟨emb_inj hA hR (hb a ha) (hb b hb'), fun h => h ▸ rfl⟩
  unfold nearH nearI
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [Finset.forall_mem_image]
    exact forall₂_congr fun a ha => exists_congr fun k => and_congr_right fun hk => hpos k hk a ha
  · simp only [Finset.forall_mem_image]
    refine forall₂_congr fun a ha => forall₂_congr fun b hb' => imp_congr (hne a ha b hb') ?_
    exact forall₂_congr fun j hj => imp_congr (hpos j hj a ha)
      (forall₂_congr fun k hk => imp_congr (hpos k hk b hb') Iff.rfl)
  · simp only [Finset.exists_mem_image]
    exact exists_congr fun a => and_congr_right fun ha => exists_congr fun b =>
      and_congr_right fun hb' => and_congr (hne a ha b hb') (exists_congr fun j =>
        and_congr_right fun hj => and_congr (hpos j hj a ha) (exists_congr fun k =>
          and_congr_right fun hk => and_congr_left' (hpos k hk b hb')))

/-! ## Placements: the axes inside and outside the first `A` -/

private def typ {m : ℕ} (A : ℕ) (ι : Fin m ↪ Fin d) : Fin m → Option (Fin A) := fun k =>
  if h : (ι k).val < A then some ⟨(ι k).val, h⟩ else none

private def rho {m A : ℕ} (σ : Fin m → Bool) (θ : Fin m → Option (Fin A)) (w : Fin m → ℤ) :
    Fin A → ℤ := fun i => ∑ k, if θ k = some i then (if σ k then w k else -w k) else 0

private def shiftD {m : ℕ} (ι : Fin m ↪ Fin d) (σ : Fin m → Bool) (w : Fin m → ℤ) :
    Torus d n := fun i =>
  ∑ k, if ι k = i then (((if σ k then w k else -w k) : ℤ) : ZMod (2 * n + 2)) else 0

private lemma shiftD_add {m : ℕ} (ι : Fin m ↪ Fin d) (σ : Fin m → Bool) (v w : Fin m → ℤ) :
    (shiftD ι σ (v + w) : Torus d n) = shiftD ι σ v + shiftD ι σ w := by
  funext i
  simp only [shiftD, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> push_cast <;> ring

private lemma shiftD_emb {m A : ℕ} (ι : Fin m ↪ Fin d) (σ : Fin m → Bool) (w : Fin m → ℤ)
    (hw : ∀ k, typ A ι k = none → w k = 0) :
    (shiftD ι σ w : Torus d n) = emb (rho σ (typ A ι) w) := by
  funext i
  simp only [shiftD, emb]
  split_ifs with h
  · unfold rho
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ι k = i ↔ typ A ι k = some ⟨i.val, h⟩ := by
      unfold typ
      constructor
      · rintro rfl
        rw [dite_eq_left h]
      · intro hk
        split_ifs at hk
        exact Fin.ext (by simpa using hk)
    by_cases hk : ι k = i
    · rw [ite_eq_left hk, ite_eq_left (this.1 hk)]
    · rw [ite_eq_right hk, ite_eq_right (fun e => hk (this.2 e)), Int.cast_zero]
  · refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : ι k = i
    · have : typ A ι k = none := by unfold typ; rw [hk, dite_eq_right h]
      simp [hw k this]
    · rw [ite_eq_right hk]

private lemma card_typ {m A : ℕ} (hA : A ≤ d) (θ : Fin m → Option (Fin A))
    (hθ : ∀ k k' i, θ k = some i → θ k' = some i → k = k') :
    (Finset.univ.filter fun ι : Fin m ↪ Fin d => typ A ι = θ).card =
      (d - A).descFactorial (Finset.univ.filter fun k => θ k = none).card := by
  have hn : ∀ ι : Fin m ↪ Fin d, typ A ι = θ → ∀ k, θ k = none → A ≤ (ι k).val := by
    intro ι h k hk
    rw [← h] at hk
    unfold typ at hk
    split_ifs at hk
    omega
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  let f : {ι : Fin m ↪ Fin d // typ A ι = θ} → ({k // θ k = none} ↪ Fin (d - A)) := fun ι =>
    ⟨fun k => ⟨(ι.1 k.1).val - A, by
      have := hn ι.1 ι.2 k.1 k.2; have := (ι.1 k.1).isLt; omega⟩, fun k k' h => by
      have h1 := hn ι.1 ι.2 k.1 k.2
      have h2 := hn ι.1 ι.2 k'.1 k'.2
      simp only [Fin.mk.injEq] at h
      exact Subtype.ext (ι.1.injective (Fin.ext (by omega)))⟩
  have hs : ∀ ι : Fin m ↪ Fin d, typ A ι = θ → ∀ k i, θ k = some i → (ι k).val = i.val := by
    intro ι h k i hk
    rw [← h] at hk
    unfold typ at hk
    split_ifs at hk
    simp only [Option.some.injEq] at hk
    exact congrArg Fin.val hk
  have hf : Function.Bijective f := by
    constructor
    · intro ι ι' h
      apply Subtype.ext
      ext k : 1
      apply Fin.ext
      cases hk : θ k with
      | none =>
        have h1 := hn ι.1 ι.2 k hk
        have h2 := hn ι'.1 ι'.2 k hk
        have := congrArg (fun g : {k // θ k = none} ↪ Fin (d - A) => (g ⟨k, hk⟩).val) h
        change (ι.1 k).val - A = (ι'.1 k).val - A at this
        omega
      | some i => rw [hs ι.1 ι.2 k i hk, hs ι'.1 ι'.2 k i hk]
    · intro g
      let u : Fin m → Fin d := fun k =>
        if h : θ k = none then ⟨A + (g ⟨k, h⟩).val, by have := (g ⟨k, h⟩).isLt; omega⟩
        else ⟨((θ k).get (Option.isSome_iff_ne_none.2 h)).val, lt_of_lt_of_le (Fin.isLt _) hA⟩
      have hu1 : ∀ k (h : θ k = none), (u k).val = A + (g ⟨k, h⟩).val := by
        intro k h; simp only [u, dite_eq_left h]
      have hu2 : ∀ k i, θ k = some i → (u k).val = i.val := by
        intro k i h
        have h' : θ k ≠ none := by rw [h]; simp
        simp only [u, dite_eq_right h']
        simp [h]
      have huinj : Function.Injective u := by
        intro k k' h
        have h' := congrArg Fin.val h
        cases h1 : θ k with
        | none =>
          cases h2 : θ k' with
          | none =>
            rw [hu1 k h1, hu1 k' h2] at h'
            have := g.injective (a₁ := ⟨k, h1⟩) (a₂ := ⟨k', h2⟩) (Fin.ext (by omega))
            exact congrArg Subtype.val this
          | some j => rw [hu1 k h1, hu2 k' j h2] at h'; have := j.isLt; omega
        | some i =>
          cases h2 : θ k' with
          | none => rw [hu2 k i h1, hu1 k' h2] at h'; have := i.isLt; omega
          | some j =>
            rw [hu2 k i h1, hu2 k' j h2] at h'
            exact hθ k k' i h1 (by rw [h2, Fin.ext h'])
      refine ⟨⟨⟨u, huinj⟩, ?_⟩, ?_⟩
      · funext k
        unfold typ
        simp only [Function.Embedding.coeFn_mk]
        cases h : θ k with
        | none => rw [dite_eq_right (by rw [hu1 k h]; omega)]
        | some i =>
          have := hu2 k i h
          rw [dite_eq_left (by rw [this]; exact i.isLt)]
          exact congrArg some (Fin.ext this)
      · ext k : 1
        apply Fin.ext
        show (u k.1).val - A = _
        rw [hu1 k.1 k.2]
        simp
  rw [Fintype.card_of_bijective hf, Fintype.card_embedding_eq, Fintype.card_fin]

/-! ## The number of placements near the state is a polynomial in `τ` -/

private noncomputable def cnt (H L : ℕ) (t : RawState H) (P : Pattern) (d n : ℕ) : ℕ :=
  (Finset.univ.filter fun e : Place P d n => nearH H L t (P.img e)).card

private lemma count_poly (H L : ℕ) (t : RawState H) (P : Pattern) :
    ∃ (k : ℕ) (S : Polynomial ℝ),
      (∃ d₀ n₀, ∀ d n, d₀ ≤ d → n₀ ≤ n → (cnt H L t P d n : ℝ) * tauOf d ^ k = S.eval (tauOf d)) ∧
      (S = 0 ∧ k = 0 ∨ ∃ c : ℝ, 0 < c ∧ ∃ d₀ n₀, ∀ d n, d₀ ≤ d → n₀ ≤ n →
        c ≤ (cnt H L t P d n : ℝ) * tauOf d ^ k) ∧
      ((∀ j, ∃ v ∈ P.pts, ∃ w ∈ P.pts, v j ≠ w j) → k = 0 ∧ ∃ d₀ n₀, ∀ d n, d₀ ≤ d → n₀ ≤ n →
        cnt H L t P d n ≤
          2 ^ H * Fintype.card ((Fin P.m → Bool) × (Fin P.m → Option (Fin (2 ^ (H + 1)))))) := by
  obtain ⟨v₀, hv₀⟩ : P.pts.Nonempty := Finset.card_pos.1 (by have := P.two; omega)
  have h2H : 0 < 2 ^ H := Nat.two_pow_pos H
  set A := 2 ^ (H + 1) with hAdef
  set W : ℕ := ∑ v ∈ P.pts, ∑ k, (v k).natAbs with hW
  set R := 2 ^ H + 2 * W with hRdef
  have hW1 : ∀ v ∈ P.pts, ∑ k, |(v - v₀) k| ≤ ((2 * W : ℕ) : ℤ) := by
    intro v hv
    have h1 : ∀ u ∈ P.pts, ∑ k, |u k| ≤ (W : ℤ) := by
      intro u hu
      have := Finset.single_le_sum (f := fun v => ∑ k, (v k).natAbs) (fun _ _ => Nat.zero_le _) hu
      have h2 : ((∑ k, (u k).natAbs : ℕ) : ℤ) ≤ W := by exact_mod_cast this
      simpa [Int.natCast_natAbs] using h2
    calc ∑ k, |(v - v₀) k| ≤ ∑ k, (|v k| + |v₀ k|) :=
          Finset.sum_le_sum fun k _ => by rw [Pi.sub_apply]; exact abs_sub _ _
      _ ≤ _ := by
          rw [Finset.sum_add_distrib]
          have := h1 v hv
          have := h1 v₀ hv₀
          push_cast
          omega
  have hrho : ∀ (σ : Fin P.m → Bool) (θ : Fin P.m → Option (Fin A)), ∀ v ∈ P.pts, ∀ i,
      |rho σ θ (v - v₀) i| ≤ ((2 * W : ℕ) : ℤ) := by
    intro σ θ v hv i
    refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ => ?_).trans (hW1 v hv))
    split_ifs
    exacts [le_rfl, (abs_neg _).le, (abs_zero (α := ℤ)).le.trans (abs_nonneg _)]
  set Q : Finset (Fin A → ℤ) := (firstSet H t).image (fun k => fpos (ofState t) k) with hQ
  have hQb : ∀ a ∈ Q, ∀ i, |a i| ≤ ((2 ^ H : ℕ) : ℤ) := by
    intro a ha i
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
    exact first_bound t hk i
  set good : (Fin A → ℤ) × (Fin P.m → Bool) × (Fin P.m → Option (Fin A)) → Prop := fun x =>
    (∀ k k' i, x.2.2 k = some i → x.2.2 k' = some i → k = k') ∧
    (∀ k, x.2.2 k = none → ∀ v ∈ P.pts, (v - v₀) k = 0) ∧
    nearI H L t (P.pts.image fun v => x.1 + rho x.2.1 x.2.2 (v - v₀)) with hgood
  set G := (Q ×ˢ (Finset.univ : Finset ((Fin P.m → Bool) × (Fin P.m → Option (Fin A))))).filter good
    with hG
  set j : (Fin A → ℤ) × (Fin P.m → Bool) × (Fin P.m → Option (Fin A)) → ℕ := fun x =>
    (Finset.univ.filter fun k => x.2.2 k = none).card with hj
  have hjm : ∀ x, j x ≤ P.m := fun x => (Finset.card_le_univ _).trans (by simp)
  have hGq : ∀ x ∈ G, x.1 ∈ Q ∧ good x := by
    intro x hx
    rw [hG, Finset.mem_filter, Finset.mem_product] at hx
    exact ⟨hx.1.1, hx.2⟩
  have key : ∀ d n, A ≤ d → R ≤ n → cnt H L t P d n = ∑ x ∈ G, (d - A).descFactorial (j x) := by
    intro d n hd hn
    have hR : R < n + 1 := by omega
    have hbox : ∀ a ∈ Q, ∀ σ θ, ∀ b ∈ P.pts.image (fun v => a + rho σ θ (v - v₀)), ∀ i,
        |b i| ≤ (R : ℤ) := by
      intro a ha σ θ b hb i
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hb
      refine (abs_add_le _ _).trans ?_
      have := hQb a ha i
      have := hrho σ θ v hv i
      rw [hRdef, Nat.cast_add]
      omega
    have himg : ∀ (e : Place P d n) (a : Fin A → ℤ),
        e.2.2 + shiftD e.1 e.2.1 v₀ = emb a →
        (∀ k, typ A e.1 k = none → ∀ v ∈ P.pts, (v - v₀) k = 0) →
        P.img e = (P.pts.image fun v => a + rho e.2.1 (typ A e.1) (v - v₀)).image emb := by
      intro e a ha hc
      rw [Finset.image_image]
      refine Finset.image_congr fun v hv => ?_
      show e.2.2 + shiftD e.1 e.2.1 v = emb (a + rho e.2.1 (typ A e.1) (v - v₀))
      conv_lhs => rw [show v = v₀ + (v - v₀) by abel]
      rw [shiftD_add, ← add_assoc, ha, shiftD_emb (A := A) _ _ _ (fun k hk => hc k hk v hv),
        emb_add]
    have htyp : ∀ (ι : Fin P.m ↪ Fin d) k k' i, typ A ι k = some i → typ A ι k' = some i →
        k = k' := by
      intro ι k k' i h h'
      unfold typ at h h'
      split_ifs at h h'
      simp only [Option.some.injEq] at h h'
      have e := h.trans h'.symm
      simp only [Fin.mk.injEq] at e
      exact ι.injective (Fin.ext e)
    have hsig : cnt H L t P d n =
        (G.sigma fun x => Finset.univ.filter fun ι : Fin P.m ↪ Fin d => typ A ι = x.2.2).card := by
      symm
      refine Finset.card_bij (fun y _ => ((y.2, y.1.2.1, emb y.1.1 - shiftD y.2 y.1.2.1 v₀) :
        Place P d n)) ?_ ?_ ?_
      · rintro ⟨⟨a, σ, θ⟩, ι⟩ hy
        obtain ⟨hx, hθ⟩ := Finset.mem_sigma.1 hy
        replace hθ := (Finset.mem_filter.1 hθ).2
        obtain ⟨ha, -, hc, hnear⟩ := hGq _ hx
        dsimp only at hθ ha hc hnear ⊢
        subst hθ
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [himg (ι, σ, emb a - shiftD ι σ v₀) a (sub_add_cancel _ _) hc]
        exact (near_iff t hd hR (by omega) _ (hbox a ha _ _)).2 hnear
      · rintro ⟨⟨a, σ, θ⟩, ι⟩ hy ⟨⟨a', σ', θ'⟩, ι'⟩ hy' h
        obtain ⟨hx, hθ⟩ := Finset.mem_sigma.1 hy
        obtain ⟨hx', hθ'⟩ := Finset.mem_sigma.1 hy'
        replace hθ := (Finset.mem_filter.1 hθ).2
        replace hθ' := (Finset.mem_filter.1 hθ').2
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        dsimp only at hθ hθ'
        subst h1 h2 hθ hθ'
        have ha := (hGq _ hx).1
        have ha' := (hGq _ hx').1
        have : a = a' := emb_inj hd hR
          (fun i => (hQb a ha i).trans (by exact_mod_cast (show 2 ^ H ≤ R by omega)))
          (fun i => (hQb a' ha' i).trans (by exact_mod_cast (show 2 ^ H ≤ R by omega)))
          (sub_left_injective h3)
        subst this
        rfl
      · intro e he
        rw [Finset.mem_filter] at he
        have hnear := he.2
        have hin : ∀ v ∈ P.pts, ∃ b ∈ Q, e.2.2 + shiftD e.1 e.2.1 v = emb b := by
          intro v hv
          obtain ⟨k, hk, h⟩ := hnear.1 (e.2.2 + shiftD e.1 e.2.1 v)
            (Finset.mem_image.2 ⟨v, hv, rfl⟩)
          exact ⟨_, Finset.mem_image_of_mem _ hk, h.symm⟩
        obtain ⟨a, ha, h0⟩ := hin v₀ hv₀
        have hc : ∀ k, typ A e.1 k = none → ∀ v ∈ P.pts, (v - v₀) k = 0 := by
          intro k hk v hv
          obtain ⟨b, -, hb⟩ := hin v hv
          rw [show v = v₀ + (v - v₀) by abel, shiftD_add, ← add_assoc, h0] at hb
          have hout : ¬ (e.1 k).val < A := by
            intro h; unfold typ at hk; rw [dite_eq_left h] at hk; simp at hk
          have := congrFun hb (e.1 k)
          simp only [Pi.add_apply, emb, dite_eq_right hout, zero_add, shiftD] at this
          rw [Finset.sum_eq_single k (fun k' _ h => ite_eq_right fun e' => h (e.1.injective e'))
            (by simp), ite_eq_left rfl] at this
          have hsmall : |(v - v₀) k| ≤ ((2 * W : ℕ) : ℤ) :=
            (Finset.single_le_sum (f := fun k => |(v - v₀) k|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ k)).trans (hW1 v hv)
          have h1 := cast_inj (n := n) (R := 2 * W) (y := 0)
            (x := if e.2.1 k then (v - v₀) k else -(v - v₀) k)
            (by split_ifs; exacts [hsmall, (abs_neg _).le.trans hsmall])
                (by simp) (by omega) (by simpa using this)
          split_ifs at h1
          · exact h1
          · exact neg_eq_zero.1 h1
        refine ⟨⟨(a, e.2.1, typ A e.1), e.1⟩, ?_, ?_⟩
        · refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2
            ⟨ha, Finset.mem_univ _⟩, htyp e.1, hc, ?_⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
          refine (near_iff t hd hR (by omega) _ (hbox a ha _ _)).1 ?_
          rw [← himg e a h0 hc]
          exact hnear
        · exact Prod.ext rfl (Prod.ext rfl (by
            show emb a - shiftD e.1 e.2.1 v₀ = e.2.2
            rw [← h0, add_sub_cancel_right]))
    rw [hsig, Finset.card_sigma]
    exact Finset.sum_congr rfl fun x hx => card_typ hd _ (hGq x hx).2.1
  set k := G.sup j with hk
  have hkm : k ≤ P.m := Finset.sup_le fun x _ => hjm x
  set S : Polynomial ℝ := ∑ x ∈ G, Polynomial.X ^ (k - j x) *
    ∏ i ∈ Finset.range (j x), (Polynomial.C (1 / 2) - Polynomial.C ((A + i : ℕ) : ℝ) * Polynomial.X)
    with hS
  refine ⟨k, S, ⟨A + P.m + 1, R, fun d n hd hn => ?_⟩, ?_, fun hnc => ?_⟩
  · have hd0 : (d : ℝ) ≠ 0 := by
      have : 0 < d := by omega
      positivity
    rw [key d n (by omega) hn, hS, Polynomial.eval_finsetSum, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hjk : j x ≤ k := Finset.le_sup hx
    have hfac : ∀ i ∈ Finset.range (j x),
        (1 / 2 : ℝ) - ((A + i : ℕ) : ℝ) * tauOf d = tauOf d * ((d - A - i : ℕ) : ℝ) := by
      intro i hi
      have := Finset.mem_range.1 hi
      have := hjm x
      rw [Nat.sub_sub, Nat.cast_sub (show A + i ≤ d by omega)]
      unfold tauOf
      field_simp
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← mul_assoc, ← pow_add, Nat.sub_add_cancel hjk, Nat.descFactorial_eq_prod_range,
      Nat.cast_prod, mul_comm]
  · rcases G.eq_empty_or_nonempty with h | h
    · exact Or.inl ⟨by rw [hS, h, Finset.sum_empty], by rw [hk, h, Finset.sup_empty]; rfl⟩
    refine Or.inr ⟨(1 / 4) ^ P.m, by positivity, 2 * (A + P.m) + 2, R, fun d n hd hn => ?_⟩
    obtain ⟨x, hx, hxk⟩ := Finset.exists_mem_eq_sup G h j
    have h1 : (d - A + 1 - k) ^ k ≤ cnt H L t P d n := by
      rw [key d n (by omega) hn]
      refine (Nat.pow_sub_le_descFactorial _ _).trans ?_
      rw [hk, hxk]
      exact Finset.single_le_sum (f := fun x => (d - A).descFactorial (j x))
        (fun _ _ => Nat.zero_le _) hx
    have hd0 : (0 : ℝ) < d := by
      have : 0 < d := by omega
      exact_mod_cast this
    have h2 : (d : ℝ) / 2 ≤ ((d - A + 1 - k : ℕ) : ℝ) := by
      have : d ≤ 2 * (d - A + 1 - k) := by omega
      have : (d : ℝ) ≤ 2 * ((d - A + 1 - k : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have ht : (0 : ℝ) < tauOf d := by unfold tauOf; positivity
    calc (1 / 4 : ℝ) ^ P.m ≤ (1 / 4) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hkm
      _ = ((d : ℝ) / 2) ^ k * tauOf d ^ k := by
          rw [← mul_pow]; congr 1; unfold tauOf; field_simp; ring
      _ ≤ (cnt H L t P d n : ℝ) * tauOf d ^ k := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht.le _)
          exact (pow_le_pow_left₀ (by positivity) h2 k).trans (by exact_mod_cast h1)
  · have hj0 : ∀ x ∈ G, j x = 0 := by
      intro x hx
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hi => ?_)
      obtain ⟨v, hv, w, hw, hvw⟩ := hnc i
      have h1 := (hGq x hx).2.2.1 i hi v hv
      have h2 := (hGq x hx).2.2.1 i hi w hw
      rw [Pi.sub_apply, sub_eq_zero] at h1 h2
      exact hvw (h1.trans h2.symm)
    refine ⟨Nat.le_zero.1 (Finset.sup_le fun x hx => (hj0 x hx).le), A, R, fun d n hd hn => ?_⟩
    rw [key d n hd hn, Finset.sum_congr rfl (fun x hx => by
      rw [hj0 x hx, Nat.descFactorial_zero]), ← Finset.card_eq_sum_ones]
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Finset.card_univ]
    exact Nat.mul_le_mul_right _ (Finset.card_image_le.trans
      ((Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; exact Nat.sub_le _ _)))

/-! ## The kernel bound on all the placements -/

private lemma sum_swap {α β : Type*} (l : List α) (s : Finset β) (f : α → ℝ) (g : α → β → ℝ) :
    (l.map fun a => f a * ∑ b ∈ s, g a b).sum = ∑ b ∈ s, (l.map fun a => f a * g a b).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [List.map_cons, List.sum_cons]

private lemma ker_bound {lam : ℝ} {H L L₀ : ℕ} {Ps : List (Pattern × MvPolynomial (Fin 3) ℝ)}
    (hK : KerHyp lam L₀ Ps) {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, Large d₀ fun d n =>
      ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ t : RawState H,
        (Ps.map fun P => |ev P.2 (sOf lam + z * tauOf d) p (tauOf d)| *
          (cnt H L t P.1 d n : ℝ)).sum ≤ K * tauOf d ^ 3 := by
  obtain ⟨C, d₀, h⟩ := hK p₀ hp₀
  refine ⟨((2 ^ H : ℕ) : ℝ) ^ 2 * (max C 0 * L₀), by positivity, max d₀ 1, fun d hd => ?_⟩
  obtain ⟨n₀, hn₀⟩ := h d (le_trans (le_max_left _ _) hd)
  have hd1 : 0 < d := le_trans (le_max_right _ _) hd
  refine ⟨n₀, fun n hn z p hz hp t => ?_⟩
  set Sd : Finset (Torus d n) := (firstSet H t).image (posH H t) with hSd
  have ht : 0 ≤ tauOf d := by unfold tauOf; positivity
  have hcard : Sd.offDiag.card ≤ (2 ^ H) ^ 2 := by
    have h1 : Sd.card ≤ 2 ^ H := Finset.card_image_le.trans
      ((Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; exact Nat.sub_le _ _))
    rw [Finset.offDiag_card, pow_two]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul h1 h1)
  have hcnt : ∀ P : Pattern, (cnt H L t P d n : ℝ) ≤ ∑ q ∈ Sd.offDiag,
      ((Finset.univ.filter fun e : Place P d n => q.1 ∈ P.img e ∧ q.2 ∈ P.img e).card : ℝ) := by
    intro P
    rw [← Nat.cast_sum]
    refine Nat.cast_le.2 (le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le)
    intro e he
    obtain ⟨hmem, -, x, hx, y, hy, hxy, -⟩ := (Finset.mem_filter.1 he).2
    have hin : ∀ z ∈ P.img e, z ∈ Sd := fun z hz => by
      obtain ⟨k, hk, rfl⟩ := hmem z hz
      exact Finset.mem_image_of_mem _ hk
    exact Finset.mem_biUnion.2 ⟨(x, y), Finset.mem_offDiag.2 ⟨hin x hx, hin y hy, hxy⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, hy⟩⟩
  refine (List.sum_le_sum fun P _ =>
    mul_le_mul_of_nonneg_left (hcnt P.1) (abs_nonneg _)).trans ?_
  rw [sum_swap]
  have hq : ∀ q ∈ Sd.offDiag, patKer (sOf lam + z * tauOf d) p (tauOf d) Ps q.1 q.2 ≤
      max C 0 * L₀ * tauOf d ^ 3 := by
    intro q hq
    refine (hn₀ n hn z p hz hp q.1 q.2 (Finset.mem_offDiag.1 hq).2.2).trans ?_
    have h1 : ∑ ℓ ∈ Finset.Icc 1 L₀, (walkT d n ^ ℓ) q.1 q.2 ≤ L₀ := by
      refine (Finset.sum_le_card_nsmul _ _ 1 fun ℓ _ => ?_).trans (by simp)
      rw [← prop_walk_row (n := n) hd1 ℓ q.1]
      exact Finset.single_le_sum (fun y _ => prop_walk_nonneg ℓ q.1 y) (Finset.mem_univ q.2)
    have h0 : 0 ≤ ∑ ℓ ∈ Finset.Icc 1 L₀, (walkT d n ^ ℓ) q.1 q.2 :=
      Finset.sum_nonneg fun ℓ _ => prop_walk_nonneg ℓ q.1 q.2
    calc C * tauOf d ^ 3 * ∑ ℓ ∈ Finset.Icc 1 L₀, (walkT d n ^ ℓ) q.1 q.2
        ≤ max C 0 * tauOf d ^ 3 * L₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht _)) h1 h0
            (mul_nonneg (le_max_right _ _) (pow_nonneg ht _))
      _ = _ := by ring
  refine (Finset.sum_le_card_nsmul _ _ _ hq).trans ?_
  rw [nsmul_eq_mul, mul_assoc (((2 ^ H : ℕ) : ℝ) ^ 2)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
    (mul_nonneg (by positivity) (pow_nonneg ht _))

/-! ## Substitution of `r = s + zτ` and divisibility by a power of `τ` -/

private noncomputable def sub3 (lam : ℝ) :
    MvPolynomial (Fin 3) ℝ →+* Polynomial (MvPolynomial (Fin 2) ℝ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    ![Polynomial.C (MvPolynomial.C (sOf lam)) + Polynomial.C (MvPolynomial.X 0) * Polynomial.X,
      Polynomial.C (MvPolynomial.X 1), Polynomial.X]

private noncomputable def at2 (z p : ℝ) : Polynomial (MvPolynomial (Fin 2) ℝ) →+* Polynomial ℝ :=
  Polynomial.mapRingHom (MvPolynomial.eval ![z, p])

private noncomputable def three : Polynomial (MvPolynomial (Fin 2) ℝ) →+* MvPolynomial (Fin 3) ℝ :=
  Polynomial.eval₂RingHom (MvPolynomial.rename ![(0 : Fin 3), 1]).toRingHom (MvPolynomial.X 2)

private lemma sub3_eval (lam z p τ : ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    (at2 z p (sub3 lam P)).eval τ = ev P (sOf lam + z * τ) p τ := by
  have : (Polynomial.evalRingHom τ).comp ((at2 z p).comp (sub3 lam)) =
      MvPolynomial.eval ![sOf lam + z * τ, p, τ] := by
    refine MvPolynomial.ringHom_ext (fun a => by simp [sub3, at2]) (fun i => ?_)
    fin_cases i <;> simp [sub3, at2]
  exact DFunLike.congr_fun this P

private lemma three_eval (z p τ : ℝ) (G : Polynomial (MvPolynomial (Fin 2) ℝ)) :
    ev (three G) z p τ = (at2 z p G).eval τ := by
  have : (MvPolynomial.eval ![z, p, τ]).comp three = (Polynomial.evalRingHom τ).comp (at2 z p) := by
    refine Polynomial.ringHom_ext (fun a => ?_) (by simp [three, at2])
    have h : ![z, p, τ] ∘ ![(0 : Fin 3), 1] = ![z, p] := by
      funext i; fin_cases i <;> rfl
    simp [three, at2, MvPolynomial.eval_rename, h]
  exact DFunLike.congr_fun this G

private lemma dvd_of_small (G : Polynomial (MvPolynomial (Fin 2) ℝ)) (M : ℕ) (C : ℝ)
    (h : ∀ z ∈ Set.Icc (-2 : ℝ) 2, ∀ p ∈ Set.Ico (1 / 2 : ℝ) 1, ∀ᶠ d : ℕ in atTop,
      |(at2 z p G).eval (tauOf d)| ≤ C * tauOf d ^ M) :
    Polynomial.X ^ M ∣ G := by
  rw [Polynomial.X_pow_dvd_iff]
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    refine MvPolynomial.funext_set ![Set.Icc (-2 : ℝ) 2, Set.Ico (1 / 2 : ℝ) 1] (fun j => by
      fin_cases j
      exacts [Set.Icc_infinite (by norm_num), Set.Ico_infinite (by norm_num)]) (fun x hx => ?_)
    have hz : x 0 ∈ Set.Icc (-2 : ℝ) 2 := hx 0 (Set.mem_univ _)
    have hp : x 1 ∈ Set.Ico (1 / 2 : ℝ) 1 := hx 1 (Set.mem_univ _)
    have hx2 : x = ![x 0, x 1] := by funext j; fin_cases j <;> rfl
    rw [hx2, map_zero]
    set g := at2 (x 0) (x 1) G with hg
    have hgc : ∀ j, g.coeff j = MvPolynomial.eval ![x 0, x 1] (G.coeff j) := fun j => by
      simp [hg, at2]
    obtain ⟨q, hq⟩ : Polynomial.X ^ i ∣ g := Polynomial.X_pow_dvd_iff.2 fun j hj => by
      rw [hgc, ih j hj (hj.trans hi), map_zero]
    have hc : g.coeff i = q.eval 0 := by
      rw [hq, ← Polynomial.coeff_zero_eq_eval_zero]
      simpa using Polynomial.coeff_X_pow_mul q i 0
    rw [← hgc, hc]
    have htau : Tendsto (fun d => tauOf d) atTop (𝓝 0) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
      rw [mul_zero] at this
      refine this.congr fun d => ?_
      unfold tauOf; ring
    have h1 : Tendsto (fun d => q.eval (tauOf d)) atTop (𝓝 (q.eval 0)) :=
      (q.continuous.tendsto 0).comp htau
    have h2 : Tendsto (fun d => q.eval (tauOf d)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun d => C * tauOf d) ?_ (by simpa using htau.const_mul C)
      filter_upwards [h _ hz _ hp, eventually_ge_atTop 1] with d hd hd1
      have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      have ht : 0 < tauOf d := by unfold tauOf; positivity
      have ht1 : tauOf d ≤ 1 := by
        unfold tauOf; rw [div_le_one (by positivity)]; linarith
      rw [Real.norm_eq_abs]
      rw [← hg, hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, abs_mul,
        abs_pow, abs_of_pos ht] at hd
      have hC : 0 ≤ C := by
        have : 0 ≤ C * tauOf d ^ M := le_trans (by positivity) hd
        exact nonneg_of_mul_nonneg_left this (pow_pos ht _)
      have : tauOf d ^ i * |q.eval (tauOf d)| ≤ tauOf d ^ i * (C * tauOf d) := by
        refine hd.trans ?_
        rw [mul_left_comm, ← pow_succ]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 hi) hC
      exact le_of_mul_le_mul_left this (pow_pos ht i)
    exact tendsto_nhds_unique h1 h2

/-! ## The reward -/

private def adjP : Pattern where
  m := 1
  pts := {0, fun _ => 1}
  two := by
    rw [Finset.card_pair]
    intro h
    exact zero_ne_one (congrFun h 0)
  full := fun _ => ⟨fun _ => 1, by simp, one_ne_zero⟩

private lemma adj_card (H L : ℕ) (t : RawState H) (d n : ℕ) :
    (Finset.univ.filter fun x : Torus d n × (Fin d × Bool) =>
      nearH H L t {x.1, tstep x.1 x.2}).card = cnt H L t adjP d n := by
  let Φ : Torus d n × (Fin d × Bool) ≃ Place adjP d n :=
    { toFun := fun x => (⟨fun _ => x.2.1, fun a b _ => Subsingleton.elim (α := Fin 1) a b⟩,
        fun _ => x.2.2, x.1)
      invFun := fun e => (e.2.2, (e.1 (0 : Fin 1), e.2.1 (0 : Fin 1)))
      left_inv := fun x => rfl
      right_inv := fun e => by
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · refine DFunLike.ext _ _ fun k => ?_
          exact congrArg e.1 (Subsingleton.elim (α := Fin 1) 0 k)
        · funext k
          exact congrArg e.2.1 (Subsingleton.elim (α := Fin 1) 0 k) }
  have himg : ∀ x, adjP.img (Φ x) = {x.1, tstep x.1 x.2} := by
    intro x
    have h2 : ∀ F : (Fin adjP.m → ℤ) → Torus d n,
        adjP.pts.image F = {F 0, F fun _ => 1} := fun F => by
      show Finset.image F (insert 0 {fun _ => 1}) = _
      rw [Finset.image_insert, Finset.image_singleton]
    unfold Pattern.img
    rw [h2]
    congr 1
    · funext i
      refine Eq.trans (congrArg (x.1 i + ·) (Finset.sum_eq_zero fun k _ => ?_)) (add_zero _)
      split_ifs <;> simp
    · congr 1
      funext i
      show x.1 i + ∑ _k : Fin 1, (if x.2.1 = i then
        (((if x.2.2 then (1 : ℤ) else -1) : ℤ) : ZMod (2 * n + 2)) else 0) = tstep x.1 x.2 i
      rw [Fin.sum_univ_one]
      unfold tstep
      rw [Function.update_apply]
      by_cases h : i = x.2.1
      · subst h
        cases x.2.2 <;> simp
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), add_zero]
  unfold cnt
  exact Finset.card_equiv Φ fun x => by simp [himg]

theorem RewardCountStmt_holds : RewardCountStmt := by
  intro lam _ H L L₀ Ps hK
  have hfR : ∀ (d n : ℕ) (b r p τ : ℝ) (t : RawState H), fR d n H L Ps b r p τ t =
      b * (cnt H L t adjP d n : ℝ) +
          (Ps.map fun P => ev P.2 r p τ * (cnt H L t P.1 d n : ℝ)).sum := by
    intro d n b r p τ t
    unfold fR
    rw [adj_card]
    rfl
  have hadj : ∀ j : Fin adjP.m, ∃ v ∈ adjP.pts, ∃ w ∈ adjP.pts, v j ≠ w j := fun j =>
    ⟨0, Finset.mem_insert_self _ _, fun _ => 1,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _), zero_ne_one⟩
  refine ⟨fun t => ?_, fun p₀ hp₀ => ?_⟩
  · have hterm : ∀ P ∈ Ps, ∃ F : MvPolynomial (Fin 3) ℝ, ∃ d₀ : ℕ, Large d₀ fun d n =>
        ∀ z p : ℝ, ev P.2 (sOf lam + z * tauOf d) p (tauOf d) * (cnt H L t P.1 d n : ℝ) =
          tauOf d ^ 3 * ev F z p (tauOf d) := by
      intro P hP
      obtain ⟨k, S, ⟨d₁, n₁, heq⟩, hlow, -⟩ := count_poly H L t P.1
      rcases hlow with ⟨hS, hk⟩ | ⟨c, hc, d₂, n₂, hlow⟩
      · refine ⟨0, d₁, fun d hd => ⟨n₁, fun n hn z p => ?_⟩⟩
        have := heq d n hd hn
        rw [hS, hk, pow_zero, mul_one, Polynomial.eval_zero] at this
        simp [this, ev]
      obtain ⟨K, hK0, d₃, hker⟩ := ker_bound (H := H) (L := L) hK (p₀ := 1 / 2) (by norm_num)
      obtain ⟨G', hG'⟩ : Polynomial.X ^ (3 + k) ∣ sub3 lam P.2 := by
        refine dvd_of_small _ _ (K / c) fun z hz p hp => ?_
        filter_upwards [eventually_ge_atTop (max d₂ d₃), eventually_ge_atTop 1] with d hd hd1
        obtain ⟨n₃, hn₃⟩ := hker d (le_trans (le_max_right _ _) hd)
        have ht : 0 < tauOf d := by
          have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
          unfold tauOf; positivity
        have h1 := hn₃ (max n₂ n₃) (le_max_right _ _) z p (abs_le.2 hz) hp t
        have h2 := hlow d (max n₂ n₃) (le_trans (le_max_left _ _) hd) (le_max_left _ _)
        have h3 := List.single_le_sum (l := Ps.map fun P =>
            |ev P.2 (sOf lam + z * tauOf d) p (tauOf d)| * (cnt H L t P.1 d (max n₂ n₃) : ℝ))
          (fun a ha => by
            obtain ⟨Q, -, rfl⟩ := List.mem_map.1 ha
            positivity) _ (List.mem_map.2 ⟨P, hP, rfl⟩)
        rw [sub3_eval, div_mul_eq_mul_div, le_div_iff₀ hc]
        calc |ev P.2 (sOf lam + z * tauOf d) p (tauOf d)| * c
            ≤ |ev P.2 (sOf lam + z * tauOf d) p (tauOf d)| *
                ((cnt H L t P.1 d (max n₂ n₃) : ℝ) * tauOf d ^ k) :=
              mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
          _ = (|ev P.2 (sOf lam + z * tauOf d) p (tauOf d)| *
                (cnt H L t P.1 d (max n₂ n₃) : ℝ)) * tauOf d ^ k := by ring
          _ ≤ (K * tauOf d ^ 3) * tauOf d ^ k :=
              mul_le_mul_of_nonneg_right (h3.trans h1) (pow_nonneg ht.le _)
          _ = K * tauOf d ^ (3 + k) := by rw [pow_add]; ring
      refine ⟨three (G' * S.map MvPolynomial.C), d₁, fun d hd => ⟨n₁, fun n hn z p => ?_⟩⟩
      have hSm : at2 z p (S.map MvPolynomial.C) = S := by
        have : (MvPolynomial.eval ![z, p]).comp MvPolynomial.C = RingHom.id ℝ := by
          ext a; simp
        simp [at2, Polynomial.map_map, this]
      rw [← sub3_eval, three_eval, map_mul, hSm, hG', map_mul, map_pow,
        show at2 z p Polynomial.X = Polynomial.X by simp [at2], Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← heq d n hd hn]
      ring
    have hsum : ∀ l : List (Pattern × MvPolynomial (Fin 3) ℝ), (∀ P ∈ l, P ∈ Ps) →
        ∃ F : MvPolynomial (Fin 3) ℝ, ∃ d₀ : ℕ, Large d₀ fun d n => ∀ z p : ℝ,
          (l.map fun P => ev P.2 (sOf lam + z * tauOf d) p (tauOf d) *
            (cnt H L t P.1 d n : ℝ)).sum = tauOf d ^ 3 * ev F z p (tauOf d) := by
      intro l
      induction l with
      | nil => exact fun _ => ⟨0, 0, fun d _ => ⟨0, fun n _ z p => by simp [ev]⟩⟩
      | cons P l ih =>
        intro hl
        obtain ⟨F, d₁, h1⟩ := hterm P (hl P List.mem_cons_self)
        obtain ⟨F', d₂, h2⟩ := ih fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ)
        refine ⟨F + F', max d₁ d₂, fun d hd => ?_⟩
        obtain ⟨n₁, h1⟩ := h1 d (le_trans (le_max_left _ _) hd)
        obtain ⟨n₂, h2⟩ := h2 d (le_trans (le_max_right _ _) hd)
        refine ⟨max n₁ n₂, fun n hn z p => ?_⟩
        rw [List.map_cons, List.sum_cons, h1 n (le_trans (le_max_left _ _) hn),
          h2 n (le_trans (le_max_right _ _) hn)]
        simp only [ev, map_add]
        ring
    obtain ⟨F, d₁, h1⟩ := hsum Ps fun _ h => h
    obtain ⟨k, S, ⟨d₂, n₂, heq⟩, -, hk⟩ := count_poly H L t adjP
    obtain ⟨rfl, -⟩ := hk hadj
    set su := sOf lam * uOf lam with hsu
    set B : MvPolynomial (Fin 3) ℝ := MvPolynomial.C su * MvPolynomial.X 1 ^ 2 *
      (-MvPolynomial.X 0 + MvPolynomial.C su * MvPolynomial.X 1 +
        MvPolynomial.C su * MvPolynomial.X 1 ^ 2) with hB
    refine ⟨MvPolynomial.X 2 ^ 3 * (B * three (S.map MvPolynomial.C) + F), max d₁ d₂,
      fun d hd => ?_⟩
    obtain ⟨n₁, h1⟩ := h1 d (le_trans (le_max_left _ _) hd)
    refine ⟨max n₁ n₂, fun n hn z p => ?_⟩
    have hc := heq d n (le_trans (le_max_right _ _) hd) (le_trans (le_max_right _ _) hn)
    rw [pow_zero, mul_one] at hc
    have hSm : ev (three (S.map MvPolynomial.C)) z p (tauOf d) = S.eval (tauOf d) := by
      have : (MvPolynomial.eval ![z, p]).comp MvPolynomial.C = RingHom.id ℝ := by
        ext a; simp
      rw [three_eval]
      simp [at2, Polynomial.map_map, this]
    have hBe : ev B z p (tauOf d) = bCoef lam p z := by
      simp [ev, hB, bCoef, hsu]
    rw [hfR, h1 n (le_trans (le_max_left _ _) hn), hc, ← hSm, ← hBe]
    simp only [ev, map_add, map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val]
    ring
  · obtain ⟨K, hK0, d₁, hker⟩ := ker_bound (H := H) (L := L) hK hp₀
    set N := 2 ^ H * Fintype.card ((Fin adjP.m → Bool) ×
      (Fin adjP.m → Option (Fin (2 ^ (H + 1))))) with hN
    have hbd : ∀ t : RawState H, ∃ d₀ n₀, ∀ d n, d₀ ≤ d → n₀ ≤ n → cnt H L t adjP d n ≤ N := by
      intro t
      obtain ⟨k, S, -, -, hk⟩ := count_poly H L t adjP
      exact (hk hadj).2
    choose D M hDM using hbd
    set su := sOf lam * uOf lam with hsu
    set Cb := |su| * (2 + 2 * |su|) with hCb
    refine ⟨Cb * N + K, max d₁ (Finset.univ.sup D), fun d hd => ?_⟩
    obtain ⟨n₁, h1⟩ := hker d (le_trans (le_max_left _ _) hd)
    refine ⟨max n₁ (Finset.univ.sup M), fun n hn z p hz hp t => ?_⟩
    have hc := hDM t d n
      (le_trans (Finset.le_sup (Finset.mem_univ t)) (le_trans (le_max_right _ _) hd))
      (le_trans (Finset.le_sup (Finset.mem_univ t)) (le_trans (le_max_right _ _) hn))
    have ht : 0 ≤ tauOf d := by unfold tauOf; positivity
    have hb : |bCoef lam p z| ≤ Cb := by
      have hp0 : 0 ≤ p := le_trans hp₀.le hp.1
      have hp1 : p ≤ 1 := hp.2.le
      have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp0 hp1
      unfold bCoef
      rw [← hsu, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg p), hCb]
      refine mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hp2) ?_ (abs_nonneg _)
        (abs_nonneg _)
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add_left (abs_add_le _ _) _).trans ?_
      rw [abs_neg, abs_mul su, abs_mul su, abs_of_nonneg hp0, abs_of_nonneg (sq_nonneg p)]
      have h1 := mul_le_of_le_one_right (abs_nonneg su) hp1
      have h2 := mul_le_of_le_one_right (abs_nonneg su) hp2
      linarith
    have hsum : ∀ l : List (Pattern × MvPolynomial (Fin 3) ℝ),
        |(l.map fun P => ev P.2 (sOf lam + z * tauOf d) p (tauOf d) *
            (cnt H L t P.1 d n : ℝ)).sum| ≤
          (l.map fun P => |ev P.2 (sOf lam + z * tauOf d) p (tauOf d)| *
            (cnt H L t P.1 d n : ℝ)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons P l ih =>
        simp only [List.map_cons, List.sum_cons]
        refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) ih)
        rw [abs_mul, Nat.abs_cast]
    have hfirst : |bCoef lam p z * tauOf d ^ 3 * (cnt H L t adjP d n : ℝ)| ≤
        Cb * N * tauOf d ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht 3), Nat.abs_cast,
        mul_right_comm Cb]
      refine mul_le_mul (mul_le_mul_of_nonneg_right hb (pow_nonneg ht _)) (by exact_mod_cast hc)
        (Nat.cast_nonneg _) (mul_nonneg (by positivity) (pow_nonneg ht _))
    rw [hfR]
    refine (abs_add_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add hfirst ((hsum Ps).trans (h1 n (le_trans (le_max_left _ _) hn) z p hz hp t))

end ArwHighDim.Seeded.Lower.LowerCut
