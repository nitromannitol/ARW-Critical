/-
The overlap of a second path with a fixed one is the product, segment by segment, of the factors
of the followed steps.
-/
import Threshold.PathOverlapEdges

open ArwMonotonicity ArwDensity

namespace ArwThreshold

namespace Overlap

variable {b k : ℕ}

/-! ## All segments -/

/-- The steps of the fixed path. -/
def xletters {ℓ : ℕ} (L : List (Seg b k ℓ × Fin k × List (Fin b × Bool))) :
    List (Fin (b + k) × Bool) :=
  L.flatMap fun z => segLetters z.1

/-- The steps of the second path. -/
def yletters {ℓ : ℕ} (L : List (Seg b k ℓ × Fin k × List (Fin b × Bool))) :
    List (Fin (b + k) × Bool) :=
  L.flatMap fun z => letters z.2.2 z.2.1

lemma segLetters_eq {ℓ : ℕ} (s : Seg b k ℓ) :
    segLetters s = letters (List.ofFn s.1.2) s.2 := rfl

lemma le_ksum_of_mem {ℓ : ℕ} (L : List (Seg b k ℓ × Fin k × List (Fin b × Bool)))
    (B : Site b) (K : Fin k → ℤ) :
    ∀ e ∈ edgesFrom (Fin.append B K : Site (b + k)) (xletters L), ∑ j, K j ≤ ksum e.1 := by
  induction L generalizing B K with
  | nil => simp [xletters, edgesFrom]
  | cons z L ih =>
    intro e he
    have e1 : xletters (z :: L) = letters (List.ofFn z.1.1.2) z.1.2 ++ xletters L := rfl
    rw [e1, edgesFrom_append, List.mem_append, foldl_letters] at he
    rcases he with he | he
    · exact (ksum_of_mem_letters B K _ _ he).1.ge
    · have := ih _ _ e he
      rw [sum_add_single] at this
      omega

lemma le_ksum_of_mem_y {ℓ : ℕ} (L : List (Seg b k ℓ × Fin k × List (Fin b × Bool)))
    (B : Site b) (K : Fin k → ℤ) :
    ∀ e ∈ edgesFrom (Fin.append B K : Site (b + k)) (yletters L), ∑ j, K j ≤ ksum e.1 := by
  induction L generalizing B K with
  | nil => simp [yletters, edgesFrom]
  | cons z L ih =>
    intro e he
    have e1 : yletters (z :: L) = letters z.2.2 z.2.1 ++ yletters L := rfl
    rw [e1, edgesFrom_append, List.mem_append, foldl_letters] at he
    rcases he with he | he
    · exact (ksum_of_mem_letters B K _ _ he).1.ge
    · have := ih _ _ e he
      rw [sum_add_single] at this
      omega

/-! ## The product of the factors -/

/-- The factors of the second path, segment by segment. `e` is the difference of the counts of
the axes and `r` the difference of the positions in the first `b` coordinates. -/
noncomputable def product {ℓ : ℕ} (c : ℝ) :
    List (Seg b k ℓ × Fin k × List (Fin b × Bool)) → (Fin k → ℤ) → Site b → ℝ
  | [], _, _ => 1
  | (s, t, v) :: rest, e, r =>
    (open Classical in if e = 0 then
      ((edgesFrom r v).map (fac c (edgesFrom 0 (List.ofFn s.1.2)))).prod
        * (if v.foldl nbr r = pos s.1.2 s.1.1.1 ∧ t = s.2 then 1 + c else 1)
    else 1)
      * product c rest (e + Pi.single t 1 - Pi.single s.2 1) (v.foldl nbr r - pos s.1.2 s.1.1.1)

lemma prod_eq {ℓ : ℕ} (c : ℝ) (L : List (Seg b k ℓ × Fin k × List (Fin b × Bool))) :
    ∀ (BX BY : Site b) (KX KY : Fin k → ℤ), ∑ j, KX j = ∑ j, KY j →
      ((edgesFrom (Fin.append BY KY : Site (b + k)) (yletters L)).map
        (fac c (edgesFrom (Fin.append BX KX : Site (b + k)) (xletters L)))).prod
        = product c L (KY - KX) (BY - BX) := by
  induction L with
  | nil => intros; simp [yletters, edgesFrom, product]
  | cons z L ih =>
    obtain ⟨s, t, v⟩ := z
    intro BX BY KX KY hK
    classical
    set wl := List.ofFn s.1.2 with hwl
    have ex : xletters ((s, t, v) :: L) = letters wl s.2 ++ xletters L := rfl
    have ey : yletters ((s, t, v) :: L) = letters v t ++ yletters L := rfl
    have hpos : wl.foldl nbr 0 = pos s.1.2 s.1.1.1 := by
      rw [pos, ← hwl, List.take_of_length_le (by simp [hwl])]
    have hX : wl.foldl nbr BX = BX + pos s.1.2 s.1.1.1 := by
      rw [← hpos, ← foldl_add, add_zero]
    have hY : v.foldl nbr BY = BX + v.foldl nbr (BY - BX) := by
      rw [← foldl_add, add_sub_cancel]
    set SX := edgesFrom (Fin.append BX KX : Site (b + k)) (letters wl s.2) with hSX
    set RX := edgesFrom (Fin.append (wl.foldl nbr BX) (KX + Pi.single s.2 1) : Site (b + k))
      (xletters L) with hRX
    have hsplitX : edgesFrom (Fin.append BX KX : Site (b + k)) (xletters ((s, t, v) :: L))
        = SX ++ RX := by
      rw [ex, edgesFrom_append, foldl_letters]
    have hsplitY : edgesFrom (Fin.append BY KY : Site (b + k)) (yletters ((s, t, v) :: L))
        = edgesFrom (Fin.append BY KY) (letters v t)
          ++ edgesFrom (Fin.append (v.foldl nbr BY) (KY + Pi.single t 1)) (yletters L) := by
      rw [ey, edgesFrom_append, foldl_letters]
    have h1 : (edgesFrom (Fin.append BY KY : Site (b + k)) (letters v t)).map (fac c (SX ++ RX))
        = (edgesFrom (Fin.append BY KY : Site (b + k)) (letters v t)).map (fac c SX) := by
      refine List.map_congr_left fun e he => ?_
      have h2 := (ksum_of_mem_letters _ _ _ _ he).1
      have h3 : e ∉ RX := by
        intro h
        have := le_ksum_of_mem L _ _ e h
        rw [sum_add_single] at this
        omega
      simp [fac, h3]
    have h4 : (edgesFrom (Fin.append (v.foldl nbr BY) (KY + Pi.single t 1) : Site (b + k))
          (yletters L)).map (fac c (SX ++ RX))
        = (edgesFrom (Fin.append (v.foldl nbr BY) (KY + Pi.single t 1) : Site (b + k))
          (yletters L)).map (fac c RX) := by
      refine List.map_congr_left fun e he => ?_
      have h2 := le_ksum_of_mem_y L _ _ e he
      rw [sum_add_single] at h2
      have h3 : e ∉ SX := by
        intro h
        have := (ksum_of_mem_letters _ _ _ _ h).1
        omega
      simp [fac, h3]
    have h5 := ih (wl.foldl nbr BX) (v.foldl nbr BY) (KX + Pi.single s.2 1) (KY + Pi.single t 1)
      (by rw [sum_add_single, sum_add_single, hK])
    have h6 : KY + Pi.single t 1 - (KX + Pi.single s.2 1)
        = KY - KX + Pi.single t 1 - Pi.single s.2 1 := by abel
    have h7 : v.foldl nbr BY - wl.foldl nbr BX
        = v.foldl nbr (BY - BX) - pos s.1.2 s.1.1.1 := by
      rw [hY, hX]
      abel
    rw [hsplitX, hsplitY, List.map_append, List.prod_append, h1, h4, ← hRX.symm, h5, h6, h7,
      product]
    congr 1
    by_cases he : KY - KX = 0
    · have hKK : KY = KX := sub_eq_zero.1 he
      rw [ite_eq_left he, edgesFrom_letters, List.map_append, List.prod_append, List.map_map,
        List.map_singleton, List.prod_singleton]
      have hmemSX : ∀ x, x ∈ SX ↔
          x ∈ (edgesFrom BX wl).map (fun e => (Fin.append e.1 KX, emb k e.2))
            ∨ x = (Fin.append (wl.foldl nbr BX) KX, (Fin.natAdd b s.2, true)) := by
        intro x
        rw [hSX, edgesFrom_letters, List.mem_append, List.mem_singleton]
      have hb : ∀ (y : Site b) (p : Fin b × Bool),
          (Fin.append y KY, emb k p) ∈ SX ↔ (y - BX, p) ∈ edgesFrom 0 wl := by
        intro y p
        rw [hmemSX, List.mem_map, ← mem_edgesFrom_add BX, add_sub_cancel]
        constructor
        · rintro (⟨e, he', h⟩ | h)
          · obtain ⟨h8, h9⟩ := Prod.ext_iff.1 h
            have h10 := ((append_eq_iff _ _ _ _).1 h8).1
            obtain ⟨h11, h12⟩ := Prod.ext_iff.1 h9
            have : e = (y, p) :=
              Prod.ext h10 (Prod.ext (Fin.castAdd_injective _ _ h11) h12)
            rwa [this] at he'
          · exact absurd (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1 (castAdd_ne _ _)
        · exact fun h => Or.inl ⟨_, h, by rw [hKK]⟩
      have hax : (Fin.append (v.foldl nbr BY) KY, ((Fin.natAdd b t : Fin (b + k)), true)) ∈ SX
          ↔ v.foldl nbr (BY - BX) = pos s.1.2 s.1.1.1 ∧ t = s.2 := by
        rw [hmemSX, List.mem_map]
        constructor
        · rintro (⟨e, -, h⟩ | h)
          · exact absurd (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1 (castAdd_ne _ _)
          · obtain ⟨h8, h9⟩ := Prod.ext_iff.1 h
            have h10 := ((append_eq_iff _ _ _ _).1 h8).1
            refine ⟨?_, Fin.natAdd_injective _ _ (Prod.ext_iff.1 h9).1⟩
            rw [hY, hX] at h10
            exact add_left_cancel h10
        · rintro ⟨h8, rfl⟩
          exact Or.inr (by rw [hY, hX, h8, hKK])
      congr 1
      · have e1 : edgesFrom BY v
            = (edgesFrom (BY - BX) v).map fun e => (BX + e.1, e.2) := by
          rw [← edgesFrom_add, add_sub_cancel]
        rw [e1, List.map_map]
        congr 1
        refine List.map_congr_left fun x _ => ?_
        have h8 := hb (BX + x.1) x.2
        rw [add_sub_cancel_left] at h8
        exact fac_congr c h8
      · exact fac_eq c hax
    · rw [ite_eq_right he]
      refine List.prod_eq_one fun x hx => ?_
      obtain ⟨e, he', rfl⟩ := List.mem_map.1 hx
      have h8 : e ∉ SX := by
        intro h
        obtain ⟨-, z, hz⟩ := ksum_of_mem_letters _ _ _ _ he'
        obtain ⟨-, z', hz'⟩ := ksum_of_mem_letters _ _ _ _ h
        have := ((append_eq_iff _ _ _ _).1 (hz.symm.trans hz')).2
        exact he (sub_eq_zero.2 this)
      simp [fac, h8]

end Overlap

end ArwThreshold
