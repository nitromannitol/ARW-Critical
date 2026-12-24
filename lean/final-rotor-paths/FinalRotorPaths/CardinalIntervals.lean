import FinalRotorPaths.RowsCardinal

/-!
# One more site keeps rows and columns intervals (`rowC1a`)

The new site `y` breaks a row only if it lies beyond a gap of the old row. The case with the old row to the west is
closed by the closing segment (`rowT2`); the other three cases follow by a reflection and by the exchange of the two
coordinates (`rowC0`).
-/

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor

private theorem cint_adj (x y : Z2) : (zd 2).Adj x y ↔ (x 0 - y 0).natAbs + (x 1 - y 1).natAbs = 1 := by
  rw [zd_adj_iff, Fin.sum_univ_two]
  rcases abs_cases (x 0 - y 0) with a | a <;> rcases abs_cases (x 1 - y 1) with b | b <;> omega

private theorem cint_ext {x y : Z2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- The main case: the old row ends west of a gap before `d`, and nothing lies beyond `d` in its column. -/
private theorem cint_core (hT2 : rowT2) (f : Z2 → ℕ) (hfin : {x | 0 < f x}.Finite) (hC : CompConnected f)
    (b d : Z2) (s : ℤ) (hs : s = 1 ∨ s = -1) (hrow : b 1 = d 1) (hgap : b 0 + 2 ≤ d 0)
    (hb : 0 < f b) (hd : 0 < f d)
    (hE : ∀ z : Z2, z 1 = d 1 → b 0 < z 0 → z 0 ≠ d 0 → f z = 0)
    (hcol : ∀ z : Z2, z 0 = d 0 → (s = 1 ∧ z 1 < d 1) ∨ (s = -1 ∧ d 1 < z 1) → f z = 0) : False := by
  classical
  obtain ⟨e, he0, he1⟩ : ∃ e : Z2, e 0 = 1 ∧ e 1 = 0 := ⟨![1, 0], rfl, rfl⟩
  obtain ⟨ℓ, hℓ0, hℓ1⟩ : ∃ ℓ : Z2, ℓ 0 = d 0 - 1 ∧ ℓ 1 = d 1 := ⟨![d 0 - 1, d 1], rfl, rfl⟩
  obtain ⟨q, hq0, hq1, hqd⟩ : ∃ q : Z2, q 0 = d 0 - 1 ∧ q 1 = d 1 + s ∧ q = d + ![-1, s] := by
    refine ⟨d + ![-1, s], ?_, ?_, rfl⟩
    · simp only [Pi.add_apply, Matrix.cons_val_zero]; omega
    · simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hz : ∀ z : Z2, z 1 = d 1 → b 0 < z 0 → z 0 ≠ d 0 → f z = 0 := hE
  have hPc : NNConnected {x | f (x + e) < f x} := hC e
  have hNc : NNConnected {x | f x < f (x + e)} := by
    intro x hx y hy
    have hmem : ∀ w ∈ {x | f x < f (x + e)}, w + e ∈ {x | f (x + -e) < f x} := fun w hw => by
      show f (w + e + -e) < f (w + e)
      rw [add_neg_cancel_right]; exact hw
    have h := (hC (-e) (x + e) (hmem x hx) (y + e) (hmem y hy)).lift (fun z => z + -e)
      (p := fun a b => b ∈ {x | f x < f (x + e)} ∧ (zd 2).Adj a b) (fun a c hac => by
        refine ⟨?_, ?_⟩
        · show f (c + -e) < f (c + -e + e)
          rw [neg_add_cancel_right]; exact hac.1
        · have h2 := (cint_adj a c).1 hac.2
          rw [cint_adj]
          simp only [Pi.add_apply]
          omega)
    simpa only [Function.onFun, add_neg_cancel_right] using h
  have hℓ: f ℓ = 0 := hz ℓ hℓ1 (by omega) (by omega)
  have hℓe : ℓ + e = d := cint_ext (by simp only [Pi.add_apply]; omega) (by simp only [Pi.add_apply]; omega)
  have hℓN : ℓ ∈ {x | f x < f (x + e)} := by
    show f ℓ < f (ℓ + e)
    rw [hℓe, hℓ]; exact hd
  have hnb : ∀ w ∈ {x | f x < f (x + e)}, (zd 2).Adj ℓ w → w = q := by
    intro w hw hadj
    have hw' : f w < f (w + e) := hw
    rw [cint_adj] at hadj
    have h4 : (w 0 = d 0 ∧ w 1 = d 1) ∨ (w 0 = d 0 - 2 ∧ w 1 = d 1) ∨ (w 0 = d 0 - 1 ∧ w 1 = d 1 + s) ∨
        (w 0 = d 0 - 1 ∧ w 1 = d 1 - s) := by omega
    have hw0 : (w + e) 0 = w 0 + 1 := by simp only [Pi.add_apply]; omega
    have hw1 : (w + e) 1 = w 1 := by simp only [Pi.add_apply]; omega
    rcases h4 with h | h | h | h
    · have : f (w + e) = 0 := hz _ (by omega) (by omega) (by omega)
      omega
    · have : f (w + e) = 0 := hz _ (by omega) (by omega) (by omega)
      omega
    · exact cint_ext (by omega) (by omega)
    · have : f (w + e) = 0 := hcol _ (by omega) (by omega)
      omega
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image {x | 0 < f x} (fun z => z 0) hfin ⟨d, hd⟩
  obtain ⟨c, hc0, hce⟩ : ∃ c : Z2, c 0 = m 0 - 1 ∧ c + e = m := by
    refine ⟨m + -e, ?_, neg_add_cancel_right m e⟩
    simp only [Pi.add_apply, Pi.neg_apply]; omega
  have hcz : f c = 0 := by
    by_contra h
    have : m 0 ≤ c 0 := hmin c (show 0 < f c by omega)
    omega
  have hcN : c ∈ {x | f x < f (x + e)} := by
    show f c < f (c + e)
    rw [hce, hcz]; exact hm
  have hmb : m 0 ≤ b 0 := hmin b hb
  have hcℓ : c ≠ ℓ := fun h => by
    have := congrFun h 0
    omega
  have hqN : q ∈ {x | f x < f (x + e)} := by
    rcases (hNc ℓ hℓN c hcN).cases_head with h | ⟨w, ⟨hwN, hadj⟩, -⟩
    · exact absurd h.symm hcℓ
    · exact hnb w hwN hadj ▸ hwN
  have hqℓ : q ≠ ℓ := fun h => by
    have := congrFun h 1
    omega
  have hN'c : NNConnected ({x | f x < f (x + e)} \ {ℓ}) := by
    intro x hx y hy
    let r : Z2 → Z2 := fun z => if z = ℓ then q else z
    have hr : ∀ z, z ≠ ℓ → r z = z := fun z h => if_neg h
    have hrℓ : r ℓ = q := if_pos rfl
    have key : ∀ z, Relation.ReflTransGen (fun a b => b ∈ {x | f x < f (x + e)} ∧ (zd 2).Adj a b) x z →
        z ∈ {x | f x < f (x + e)} ∧
          Relation.ReflTransGen (fun a b => b ∈ {x | f x < f (x + e)} \ {ℓ} ∧ (zd 2).Adj a b) x (r z) := by
      intro z h
      induction h with
      | refl =>
        refine ⟨hx.1, ?_⟩
        rw [hr x hx.2]
      | @tail a c' _ hstep ih =>
        refine ⟨hstep.1, ?_⟩
        by_cases hc : c' = ℓ
        · have hsym : (zd 2).Adj ℓ a := by
            have h := hstep.2
            rw [hc, cint_adj] at h
            rw [cint_adj]
            omega
          have ha : a = q := hnb a ih.1 hsym
          have h := ih.2
          rw [hr a (ha ▸ hqℓ), ha] at h
          rw [hc, hrℓ]
          exact h
        · rw [hr c' hc]
          by_cases ha : a = ℓ
          · have hcq : c' = q := hnb c' hstep.1 (ha ▸ hstep.2)
            have h := ih.2
            rw [ha, hrℓ, ← hcq] at h
            exact h
          · have h := ih.2
            rw [hr a ha] at h
            exact h.tail ⟨⟨hstep.1, hc⟩, hstep.2⟩
    have h := (key y (hNc x hx.1 y hy.1)).2
    rwa [hr y hy.2] at h
  have hbP : f (b + e) < f b := by
    have h0 : (b + e) 0 = b 0 + 1 := by simp only [Pi.add_apply]; omega
    have h1 : (b + e) 1 = b 1 := by simp only [Pi.add_apply]; omega
    have : f (b + e) = 0 := hz _ (by omega) (by omega) (by omega)
    omega
  have hdP : f (d + e) < f d := by
    have h0 : (d + e) 0 = d 0 + 1 := by simp only [Pi.add_apply]; omega
    have h1 : (d + e) 1 = d 1 := by simp only [Pi.add_apply]; omega
    have : f (d + e) = 0 := hz _ (by omega) (by omega) (by omega)
    omega
  refine hT2 {x | f (x + e) < f x} ({x | f x < f (x + e)} \ {ℓ}) hPc hN'c ?_ b d q c s hs hbP hdP hrow hgap ?_ ?_ ?_
    hqd ⟨hqN, hqℓ⟩ ⟨hcN, hcℓ⟩ ?_
  · exact Set.disjoint_left.2 fun z h1 h2 => lt_asymm (show f (z + e) < f z from h1) h2.1
  · rintro z hzm h1 ⟨h2, h3⟩
    have hfz : f z = 0 := hz z h1 h2 (by omega)
    rcases hzm with hP | hN
    · have : f (z + e) < f z := hP
      omega
    · have h4 : f z < f (z + e) := hN.1
      have h0' : (z + e) 0 = z 0 + 1 := by simp only [Pi.add_apply]; omega
      have h1' : (z + e) 1 = z 1 := by simp only [Pi.add_apply]; omega
      by_cases h5 : z 0 + 1 = d 0
      · exact hN.2 (cint_ext (by omega) (by omega))
      · have : f (z + e) = 0 := hz _ (by omega) (by omega) (by omega)
        omega
  · intro z hzP hadj
    have hzpos : 0 < f z := lt_of_le_of_lt (Nat.zero_le _) (show f (z + e) < f z from hzP)
    rw [cint_adj] at hadj
    have h4 : (z 0 = d 0 + 1 ∧ z 1 = d 1) ∨ (z 0 = d 0 - 1 ∧ z 1 = d 1) ∨ (z 0 = d 0 ∧ z 1 = d 1 + s) ∨
        (z 0 = d 0 ∧ z 1 = d 1 - s) := by omega
    rcases h4 with h | h | h | h
    · have : f z = 0 := hz _ (by omega) (by omega) (by omega)
      omega
    · have : f z = 0 := hz _ (by omega) (by omega) (by omega)
      omega
    · refine cint_ext ?_ ?_
      · simp only [Pi.add_apply, Matrix.cons_val_zero]; omega
      · simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]; omega
    · have : f z = 0 := hcol _ (by omega) (by omega)
      omega
  · intro h hh hmem
    have hzpos : 0 < f (d - h • ![0, s]) := lt_of_le_of_lt (Nat.zero_le _) hmem
    have h0 : (d - h • ![0, s] : Z2) 0 = d 0 := by simp
    have h1 : (d - h • ![0, s] : Z2) 1 = d 1 - h * s := by simp
    have : f (d - h • ![0, s]) = 0 := by
      refine hcol _ h0 ?_
      rcases hs with hs | hs <;> rw [hs] at h1 ⊢
      · exact Or.inl ⟨rfl, by omega⟩
      · exact Or.inr ⟨rfl, by omega⟩
    omega
  · intro z hzP
    have hzpos : 0 < f z := lt_of_le_of_lt (Nat.zero_le _) (show f (z + e) < f z from hzP)
    have : m 0 ≤ z 0 := hmin z hzpos
    omega

private theorem cint_row {S : Set Z2} (hR : RowsIv S) (a z w : Z2) (ha : a ∈ S) (hz : z ∈ S) (h1 : a 1 = z 1)
    (h2 : w 1 = a 1) (h3 : a 0 ≤ w 0) (h4 : w 0 ≤ z 0) : w ∈ S := by
  have key : ∀ v : Z2, v 1 = a 1 → a 0 ≤ v 0 → a + (v 0 - a 0).toNat • step 0 = v := by
    intro v hv1 hv0
    refine cint_ext ?_ ?_
    · simp [step]; omega
    · simp [step]; omega
  have h := hR a ha (z 0 - a 0).toNat (by rw [key z h1.symm (by omega)]; exact hz) (w 0 - a 0).toNat (by omega)
  rwa [key w h2 h3] at h

private theorem cint_col {S : Set Z2} (hR : ColsIv S) (a z w : Z2) (ha : a ∈ S) (hz : z ∈ S) (h1 : a 0 = z 0)
    (h2 : w 0 = a 0) (h3 : a 1 ≤ w 1) (h4 : w 1 ≤ z 1) : w ∈ S := by
  have key : ∀ v : Z2, v 0 = a 0 → a 1 ≤ v 1 → a + (v 1 - a 1).toNat • step 1 = v := by
    intro v hv0 hv1
    refine cint_ext ?_ ?_
    · simp [step]; omega
    · simp [step]; omega
  have h := hR a ha (z 1 - a 1).toNat (by rw [key z h1.symm (by omega)]; exact hz) (w 1 - a 1).toNat (by omega)
  rwa [key w h2 h3] at h

private theorem cint_rowsIv {S : Set Z2}
    (h : ∀ a z w : Z2, a ∈ S → z ∈ S → a 1 = z 1 → w 1 = a 1 → a 0 ≤ w 0 → w 0 ≤ z 0 → w ∈ S) : RowsIv S := by
  intro x hx k hk j hj
  refine h x (x + k • step 0) _ hx hk ?_ ?_ ?_ ?_
  all_goals simp [step]
  omega

private theorem cint_colsIv {S : Set Z2}
    (h : ∀ a z w : Z2, a ∈ S → z ∈ S → a 0 = z 0 → w 0 = a 0 → a 1 ≤ w 1 → w 1 ≤ z 1 → w ∈ S) : ColsIv S := by
  intro x hx k hk j hj
  refine h x (x + k • step 1) _ hx hk ?_ ?_ ?_ ?_
  all_goals simp [step]
  omega

/-- The old row lies to the west of the new site, with a gap. -/
private theorem cint_west (hT2 : rowT2) {S : Set Z2} {y : Z2} {f : Z2 → ℕ} (hS : S.Finite) (hR : RowsIv S)
    (hCo : ColsIv S) (hy : y ∉ S) (hnb : ∃ d, y + step d ∈ S) (hf : {x | 0 < f x} = insert y S)
    (hC : CompConnected f) (b : Z2) (hbS : b ∈ S) (hbr : b 1 = y 1) (hbw : b 0 < y 0)
    (hgap : ∀ w : Z2, w 0 = y 0 - 1 → w 1 = y 1 → w ∉ S) : False := by
  have hfin : (S ∩ {z | z 1 = y 1 ∧ z 0 < y 0}).Finite := hS.inter_of_left _
  obtain ⟨a, ⟨haS, har, haw⟩, hmax⟩ := Set.exists_max_image _ (fun z : Z2 => z 0) hfin ⟨b, hbS, hbr, hbw⟩
  have hag : a 0 + 2 ≤ y 0 := by
    by_contra h
    exact hgap a (by omega) har haS
  have hmem : ∀ z : Z2, 0 < f z → z = y ∨ z ∈ S := fun z hz => by
    have h : z ∈ {x | 0 < f x} := hz
    rwa [hf] at h
  have hpos : ∀ z : Z2, z = y ∨ z ∈ S → 0 < f z := fun z hz => by
    have h : z ∈ insert y S := hz
    rwa [← hf] at h
  obtain ⟨s, hs, n, hnS, hn0, hn1⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∃ n ∈ S, n 0 = y 0 ∧ n 1 = y 1 + s := by
    obtain ⟨k, hk⟩ := hnb
    have hc : ∀ i : Fin 2, (y + step k) i = y i + step k i := fun _ => rfl
    fin_cases k
    · have h0 : (y + step 0) 0 = y 0 + 1 := by simp [step]
      have h1 : (y + step 0) 1 = y 1 := by simp [step]
      exact absurd (cint_row hR a (y + step 0) y haS hk (by omega) (by omega) (by omega) (by omega)) hy
    · exact ⟨1, Or.inl rfl, y + step 1, hk, by simp [step], by simp [step]⟩
    · have h0 : (y + step 2) 0 = y 0 - 1 := by simp [step]; omega
      have h1 : (y + step 2) 1 = y 1 := by simp [step]
      exact absurd hk (hgap _ h0 h1)
    · exact ⟨-1, Or.inr rfl, y + step 3, hk, by simp [step], by simp [step]⟩
  refine cint_core hT2 f (hf ▸ hS.insert y) hC a y s hs har hag (hpos a (Or.inr haS)) (hpos y (Or.inl rfl)) ?_ ?_
  · intro z h1 h2 h3
    by_contra h
    rcases hmem z (by omega) with rfl | hzS
    · exact h3 rfl
    by_cases h4 : z 0 < y 0
    · have : z 0 ≤ a 0 := hmax z ⟨hzS, h1, h4⟩
      omega
    · exact hy (cint_row hR a z y haS hzS (by omega) (by omega) (by omega) (by omega))
  · intro z h0 hside
    by_contra h
    rcases hmem z (by omega) with rfl | hzS
    · omega
    rcases hside with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩
    · exact hy (cint_col hCo z n y hzS hnS (by omega) (by omega) (by omega) (by omega))
    · exact hy (cint_col hCo n z y hnS hzS (by omega) (by omega) (by omega) (by omega))

private def cint_flip : Z2 ≃+ Z2 where
  toFun z := ![-(z 0), z 1]
  invFun z := ![-(z 0), z 1]
  left_inv z := cint_ext (by simp) (by simp)
  right_inv z := cint_ext (by simp) (by simp)
  map_add' a b := cint_ext (by simp [add_comm]) (by simp)

private def cint_swap : Z2 ≃+ Z2 where
  toFun z := ![z 1, z 0]
  invFun z := ![z 1, z 0]
  left_inv z := cint_ext (by simp) (by simp)
  right_inv z := cint_ext (by simp) (by simp)
  map_add' a b := cint_ext (by simp) (by simp)

private theorem cint_flip0 (z : Z2) : cint_flip z 0 = -(z 0) := rfl
private theorem cint_flip1 (z : Z2) : cint_flip z 1 = z 1 := rfl
private theorem cint_swap0 (z : Z2) : cint_swap z 0 = z 1 := rfl
private theorem cint_swap1 (z : Z2) : cint_swap z 1 = z 0 := rfl

/-- The hypotheses are carried along by an involution of the lattice which permutes the four steps. -/
private theorem cint_move (hC0 : rowC0) (σ : Z2 ≃+ Z2) (hσ : ∀ z, σ (σ z) = z)
    (hadj : ∀ a b, (zd 2).Adj (σ a) (σ b) ↔ (zd 2).Adj a b) (hstep : ∀ k : Fin 4, ∃ k', σ (step k') = step k)
    {S : Set Z2} {y : Z2} {f : Z2 → ℕ} (hS : S.Finite) (hy : y ∉ S) (hnb : ∃ d, y + step d ∈ S)
    (hf : {x | 0 < f x} = insert y S) (hC : CompConnected f) :
    (σ ⁻¹' S).Finite ∧ σ y ∉ σ ⁻¹' S ∧ (∃ d, σ y + step d ∈ σ ⁻¹' S) ∧
      {x | 0 < (f ∘ σ) x} = insert (σ y) (σ ⁻¹' S) ∧ CompConnected (f ∘ σ) := by
  refine ⟨hS.preimage σ.injective.injOn, ?_, ?_, ?_, hC0 σ hadj f hC⟩
  · show σ (σ y) ∉ S
    rwa [hσ]
  · obtain ⟨k, hk⟩ := hnb
    obtain ⟨k', hk'⟩ := hstep k
    refine ⟨k', ?_⟩
    show σ (σ y + step k') ∈ S
    rwa [map_add, hσ, hk']
  · ext x
    have h : σ x ∈ {x | 0 < f x} ↔ σ x = y ∨ σ x ∈ S := by rw [hf]; rfl
    refine h.trans (or_congr ⟨fun e => ?_, fun e => ?_⟩ Iff.rfl)
    · rw [← e, hσ]
    · rw [e, hσ]

private theorem cint_rows (hT2 : rowT2) (hC0 : rowC0) {S : Set Z2} {y : Z2} {f : Z2 → ℕ} (hS : S.Finite)
    (hR : RowsIv S) (hCo : ColsIv S) (hy : y ∉ S) (hnb : ∃ d, y + step d ∈ S)
    (hf : {x | 0 < f x} = insert y S) (hC : CompConnected f) : RowsIv (insert y S) := by
  have hwest : ∀ b ∈ S, b 1 = y 1 → b 0 < y 0 → ∃ w ∈ S, w 0 = y 0 - 1 ∧ w 1 = y 1 := by
    intro b hbS hbr hbw
    by_contra h
    exact cint_west hT2 hS hR hCo hy hnb hf hC b hbS hbr hbw fun w h0 h1 hw => h ⟨w, hw, h0, h1⟩
  have heast : ∀ b ∈ S, b 1 = y 1 → y 0 < b 0 → ∃ w ∈ S, w 0 = y 0 + 1 ∧ w 1 = y 1 := by
    intro b hbS hbr hbe
    have hσ : ∀ z, cint_flip (cint_flip z) = z := fun z => cint_flip.left_inv z
    have hadj : ∀ a c, (zd 2).Adj (cint_flip a) (cint_flip c) ↔ (zd 2).Adj a c := fun a c => by
      rw [cint_adj, cint_adj, cint_flip0, cint_flip1, cint_flip0, cint_flip1]
      omega
    have hstep : ∀ k : Fin 4, ∃ k', cint_flip (step k') = step k := by
      intro k
      fin_cases k
      · exact ⟨2, cint_ext (by rw [cint_flip0]; simp [step]) (by rw [cint_flip1]; simp [step])⟩
      · exact ⟨1, cint_ext (by rw [cint_flip0]; simp [step]) (by rw [cint_flip1]; simp [step])⟩
      · exact ⟨0, cint_ext (by rw [cint_flip0]; simp [step]) (by rw [cint_flip1]; simp [step])⟩
      · exact ⟨3, cint_ext (by rw [cint_flip0]; simp [step]) (by rw [cint_flip1]; simp [step])⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := cint_move hC0 cint_flip hσ hadj hstep hS hy hnb hf hC
    have hR' : RowsIv (cint_flip ⁻¹' S) := by
      refine cint_rowsIv fun a z w ha hz e1 e2 e3 e4 => ?_
      exact cint_row hR (cint_flip z) (cint_flip a) (cint_flip w) hz ha (by simp only [cint_flip1]; omega)
        (by simp only [cint_flip1]; omega) (by simp only [cint_flip0]; omega) (by simp only [cint_flip0]; omega)
    have hC' : ColsIv (cint_flip ⁻¹' S) := by
      refine cint_colsIv fun a z w ha hz e1 e2 e3 e4 => ?_
      exact cint_col hCo (cint_flip a) (cint_flip z) (cint_flip w) ha hz (by simp only [cint_flip0]; omega)
        (by simp only [cint_flip0]; omega) (by simp only [cint_flip1]; omega) (by simp only [cint_flip1]; omega)
    by_contra h
    refine cint_west hT2 h1 hR' hC' h2 h3 h4 h5 (cint_flip b) (show cint_flip (cint_flip b) ∈ S by rwa [hσ])
      (by simp only [cint_flip1]; omega) (by simp only [cint_flip0]; omega) fun w e0 e1 hw => h ?_
    rw [cint_flip0] at e0
    rw [cint_flip1] at e1
    exact ⟨cint_flip w, hw, by rw [cint_flip0]; omega, by rw [cint_flip1]; omega⟩
  refine cint_rowsIv fun a z w ha hz e1 e2 e3 e4 => ?_
  by_cases hw : w 0 = y 0 ∧ w 1 = y 1
  · exact Or.inl (cint_ext hw.1 hw.2)
  right
  rcases ha with ha | ha <;> rcases hz with hz | hz
  · subst ha hz
    omega
  · subst ha
    obtain ⟨v, hv, v0, v1⟩ := heast z hz (by omega) (by omega)
    exact cint_row hR v z w hv hz (by omega) (by omega) (by omega) e4
  · subst hz
    obtain ⟨v, hv, v0, v1⟩ := hwest a ha (by omega) (by omega)
    exact cint_row hR a v w ha hv (by omega) e2 e3 (by omega)
  · exact cint_row hR a z w ha hz e1 e2 e3 e4

/-- **C1a.** One more site keeps rows and columns intervals. -/
theorem rowC1a_of (hT2 : rowT2) (hC0 : rowC0) : rowC1a := by
  intro S y f hS hR hCo hy hnb hf hC
  refine ⟨cint_rows hT2 hC0 hS hR hCo hy hnb hf hC, ?_⟩
  have hσ : ∀ z, cint_swap (cint_swap z) = z := fun z => cint_swap.left_inv z
  have hadj : ∀ a c, (zd 2).Adj (cint_swap a) (cint_swap c) ↔ (zd 2).Adj a c := fun a c => by
    rw [cint_adj, cint_adj, cint_swap0, cint_swap1, cint_swap0, cint_swap1]
    omega
  have hstep : ∀ k : Fin 4, ∃ k', cint_swap (step k') = step k := by
    intro k
    fin_cases k
    · exact ⟨1, cint_ext (by rw [cint_swap0]; simp [step]) (by rw [cint_swap1]; simp [step])⟩
    · exact ⟨0, cint_ext (by rw [cint_swap0]; simp [step]) (by rw [cint_swap1]; simp [step])⟩
    · exact ⟨3, cint_ext (by rw [cint_swap0]; simp [step]) (by rw [cint_swap1]; simp [step])⟩
    · exact ⟨2, cint_ext (by rw [cint_swap0]; simp [step]) (by rw [cint_swap1]; simp [step])⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := cint_move hC0 cint_swap hσ hadj hstep hS hy hnb hf hC
  have hR' : RowsIv (cint_swap ⁻¹' S) := by
    refine cint_rowsIv fun a z w ha hz e1 e2 e3 e4 => ?_
    exact cint_col hCo (cint_swap a) (cint_swap z) (cint_swap w) ha hz (by simp only [cint_swap0]; omega)
      (by simp only [cint_swap0]; omega) (by simp only [cint_swap1]; omega) (by simp only [cint_swap1]; omega)
  have hC' : ColsIv (cint_swap ⁻¹' S) := by
    refine cint_colsIv fun a z w ha hz e1 e2 e3 e4 => ?_
    exact cint_row hR (cint_swap a) (cint_swap z) (cint_swap w) ha hz (by simp only [cint_swap1]; omega)
      (by simp only [cint_swap1]; omega) (by simp only [cint_swap0]; omega) (by simp only [cint_swap0]; omega)
  have h := cint_rows hT2 hC0 h1 hR' hC' h2 h3 h4 h5
  have hm : ∀ v, v ∈ insert y S → cint_swap v ∈ insert (cint_swap y) (cint_swap ⁻¹' S) := by
    rintro v (rfl | hv)
    · exact Or.inl rfl
    · exact Or.inr (show cint_swap (cint_swap v) ∈ S by rwa [hσ])
  refine cint_colsIv fun a z w ha hz e1 e2 e3 e4 => ?_
  have hw := cint_row h (cint_swap a) (cint_swap z) (cint_swap w) (hm a ha) (hm z hz)
    (by simp only [cint_swap1]; omega) (by simp only [cint_swap1]; omega) (by simp only [cint_swap0]; omega)
    (by simp only [cint_swap0]; omega)
  rcases hw with hw | hw
  · exact Or.inl (cint_swap.injective hw)
  · have hw' : cint_swap (cint_swap w) ∈ S := hw
    rw [hσ] at hw'
    exact Or.inr hw'

end FinalRotors

#print axioms FinalRotors.rowC1a_of
