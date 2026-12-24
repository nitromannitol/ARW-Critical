/-
`OLumpStmt`: summed over classes, the oriented mean offspring of a state is `matAt`; children of
states are states; and some state has a pending jump.

An oriented forest is a forest of `ℤ^d` whose steps are unit vectors. Its exploration is the one of
`InitLaw` with both retention bits equal to `true`, and `explore` on the class forest, whose axes
are numbered in the order of first appearance, gives the same expectations.
-/
import HighDimSeeded.Cuts.Oriented
import HighDimSeeded.Proofs.VLaw

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Matrix

namespace ArwHighDim.Seeded.OLumpAux

open ArwHighDim.Seeded ArwHighDim.Seeded.VLawAux

variable {d h : ℕ}

/-! ## The oriented forest on `ℤ^d` -/

/-- The forest on `ℤ^d` of an oriented forest. -/
def zf (G : OForest d) : Init.RForest d := fun k =>
  (G k).map fun n => (nbr (0 : Site d) n.1, n.2)

lemma rpos_zf (G : OForest d) (k : ℕ) : Init.rpos (zf G) k = opos G k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => rw [Init.rpos, opos]
    | succ k =>
      rw [Init.rpos, opos, ih _ (parent_lt (Nat.succ_ne_zero k))]
      congr 1
      unfold zf
      cases G (k + 1) <;> rfl

lemma rpending_zf (G : OForest d) (k : ℕ) : Init.rpending (zf G) k = oPending G k := by
  unfold Init.rpending oPending zf
  cases G (parent k) <;> rfl

/-- A direction, a fresh bit and a proposed old bit, with both children retained. -/
def full (c : (Fin d × Bool) × Bool × Bool) : Init.ADraw d := (c.1, c.2.1, c.2.2, true, true)

lemma zf_oAdd (G : OForest d) (k : ℕ) (c : (Fin d × Bool) × Bool × Bool) :
    zf (oAdd G k c) = Init.radd (zf G) k (Init.emb (full c)) := by
  classical
  have hsome : ∀ j, (zf G j).isSome = (G j).isSome := fun j => by
    unfold zf; cases G j <;> rfl
  have hold : ∀ j, (zf G j).elim false (fun n => n.2.2.1)
      = (G j).elim false (fun n => n.2.2.1) := fun j => by
    unfold zf; cases G j <;> rfl
  funext j
  unfold Init.radd
  simp only [hsome, hold, rpos_zf, Init.emb, full]
  unfold oAdd zf
  dsimp only
  by_cases hj : j = k
  · subst hj
    simp only [Function.update_self, Option.map_some, Init.rnode, Bool.true_and]
  · simp only [Function.update_of_ne hj]

lemma rexp_zf (s r : ℝ) (φ : Init.RForest d → ℝ) (lam : ℝ) (hs : s = sOf lam) :
    ∀ ks G, Init.rexp s r 1 φ ks (zf G) = gExplore oAdd lam r (fun G => φ (zf G)) ks G := by
  intro ks
  induction ks with
  | nil => intro G; rfl
  | cons k ks ih =>
    intro G
    rw [Init.rexp, gExplore, rpending_zf]
    split
    swap
    · exact ih G
    have e : ∀ c : (Fin d × Bool) × Bool × Bool,
        gExplore oAdd lam r (fun G => φ (zf G)) ks (oAdd G k c)
          = Init.rexp s r 1 φ ks (Init.radd (zf G) k (Init.emb (full c))) := fun c => by
      rw [← ih, zf_oAdd]
    simp only [e]
    subst hs
    simp only [Fintype.sum_prod_type (α₁ := Fin d × Bool)]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Init.wt, Init.Wb, Init.bw, oWeight, full,
      ite_true, Bool.false_eq_true, ite_false, sub_self, mul_zero, zero_mul, add_zero, mul_one,
      one_div]
    ring

/-! ## The classes of the axes -/

/-- The step of the vertex `i` of a forest on `ℤ^d`. -/
def stp (G : Init.RForest d) (i : ℕ) : Site d := (G i).elim 0 (fun m => m.1)

/-- The vertex `i` exists. -/
def Ex (G : Init.RForest d) (i : ℕ) : Prop := (G i).isSome = true

lemma ex_of {G : Init.RForest d} {i : ℕ} {m : Init.RNode d} (h : G i = some m) : Ex G i := by
  unfold Ex; rw [h]; rfl

lemma stp_of {G : Init.RForest d} {i : ℕ} {m : Init.RNode d} (h : G i = some m) :
    stp G i = m.1 := by unfold stp; rw [h]; rfl

lemma rcanon_pat (G : Init.RForest d) (j : Fin (2 ^ h - 1)) :
    Init.rcanon h G j
      = (G j.val).map fun nd => (pat (stp G) (Ex G) h j.val, nd.2) := by
  classical
  unfold Init.rcanon
  cases hG : G j.val with
  | none => rfl
  | some nd =>
    simp only [Option.map_some]
    congr 1
    unfold pat
    by_cases hj0 : j.val = 0
    · rw [ite_eq_left hj0, ite_eq_left hj0]
    rw [ite_eq_right hj0, ite_eq_right hj0]
    have hcand : ((Finset.range (j.val + 1)).filter fun i =>
          i ≠ 0 ∧ ∃ m, G i = some m ∧ (m.1 = nd.1 ∨ m.1 = -nd.1))
        = (Finset.range (j.val + 1)).filter fun i =>
          i ≠ 0 ∧ Ex G i ∧ same (stp G) i j.val := by
      refine Finset.filter_congr fun i _ => and_congr_right fun _ => ?_
      unfold same
      rw [stp_of hG]
      constructor
      · rintro ⟨m, hm, H⟩
        exact ⟨ex_of hm, by rwa [stp_of hm]⟩
      · rintro ⟨hx, H⟩
        obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hx
        exact ⟨m, hm, by rwa [stp_of hm] at H⟩
    have hi : (if hs : ((Finset.range (j.val + 1)).filter fun i =>
          i ≠ 0 ∧ ∃ m, G i = some m ∧ (m.1 = nd.1 ∨ m.1 = -nd.1)).Nonempty then
          ((Finset.range (j.val + 1)).filter fun i =>
            i ≠ 0 ∧ ∃ m, G i = some m ∧ (m.1 = nd.1 ∨ m.1 = -nd.1)).min' hs else j.val)
        = i0 (stp G) (Ex G) j.val := by
      unfold i0
      simp only [hcand]
    have hfst : ∀ m : ℕ, ((Finset.range m).filter fun i => i ≠ 0 ∧ (G i).isSome = true ∧
          ∀ i' < i, i' ≠ 0 → ∀ a b, G i' = some a → G i = some b →
            ¬ (a.1 = b.1 ∨ a.1 = -b.1)).card = cnt (stp G) (Ex G) m := by
      intro m
      unfold cnt
      congr 1
      refine Finset.filter_congr fun i _ => ?_
      unfold Fst same
      refine and_congr_right fun _ => and_congr_right fun hx => ?_
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hx
      constructor
      · intro H i' hi' h0 hx'
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hx'
        rw [stp_of ha, stp_of hb]
        exact H i' hi' h0 a b ha hb
      · intro H i' hi' h0 a b' ha hb'
        have := H i' hi' h0 (ex_of ha)
        rwa [stp_of ha, stp_of hb'] at this
    have hs := i0_spec (e := stp G) (ex := Ex G) hj0 (ex_of hG)
    obtain ⟨m0, hm0⟩ := Option.isSome_iff_exists.1 hs.1.2.1
    simp only [hi, hfst]
    rw [stp_of hG, stp_of hm0, hm0]
    refine Prod.ext (Prod.ext rfl ?_) rfl
    show decide (m0.1 = nd.1) = decide (nd.1 = m0.1)
    exact decide_eq_decide.2 eq_comm

/-- The class of an oriented state is the class of its forest on `ℤ^d`. -/
lemma oCanon_pat (t : OState d h) (j : Fin (2 ^ h - 1)) :
    oCanon t j = (t j).map fun n =>
      (pat (stp (zf (oForest t))) (Ex (zf (oForest t))) h j.val, n.2) := by
  classical
  unfold oCanon
  have hF : oForest t j.val = t j := by simp [oForest, j.isLt]
  cases ht : t j with
  | none => rfl
  | some n =>
    simp only [Option.map_some]
    congr 1
    unfold pat
    by_cases hj0 : j.val = 0
    · rw [ite_eq_left hj0, ite_eq_left hj0]
    rw [ite_eq_right hj0, ite_eq_right hj0]
    set G := zf (oForest t) with hGd
    have hG : ∀ i, G i = (oForest t i).map fun n => (nbr (0 : Site d) n.1, n.2) := fun _ => rfl
    have hGj : G j.val = some (nbr 0 n.1, n.2) := by rw [hG, hF, ht]; rfl
    have hsome : ∀ i, Ex G i ↔ (oForest t i).isSome = true := fun i => by
      unfold Ex; rw [hG]; cases oForest t i <;> simp
    have hsame : ∀ i i' a b, oForest t i = some a → oForest t i' = some b →
        (same (stp G) i i' ↔ a.1.1 = b.1.1) := by
      intro i i' a b ha hb
      unfold same
      rw [stp_of (show G i = some (nbr 0 a.1, a.2) by rw [hG, ha]; rfl),
        stp_of (show G i' = some (nbr 0 b.1, b.2) by rw [hG, hb]; rfl), nbr_same_iff]
    have hFj : oForest t j.val = some n := by rw [hF, ht]
    have hcand : ((Finset.range (j.val + 1)).filter fun i =>
          i ≠ 0 ∧ (oForest t i).elim false (fun m => decide (m.1.1 = n.1.1)) = true)
        = (Finset.range (j.val + 1)).filter fun i =>
          i ≠ 0 ∧ Ex G i ∧ same (stp G) i j.val := by
      refine Finset.filter_congr fun i _ => and_congr_right fun _ => ?_
      rw [hsome]
      cases hi : oForest t i with
      | none => simp
      | some a => simp [hsame i j.val a n hi hFj]
    have hi : (if hs : ((Finset.range (j.val + 1)).filter fun i =>
          i ≠ 0 ∧ (oForest t i).elim false (fun m => decide (m.1.1 = n.1.1)) = true).Nonempty then
          ((Finset.range (j.val + 1)).filter fun i =>
            i ≠ 0 ∧ (oForest t i).elim false (fun m => decide (m.1.1 = n.1.1)) = true).min' hs
          else j.val) = i0 (stp G) (Ex G) j.val := by
      unfold i0
      simp only [hcand]
    have hused : ∀ m : ℕ, (((Finset.range m).filter fun i => i ≠ 0).biUnion fun i =>
          (oForest t i).elim ∅ (fun a => {a.1.1})).card = cnt (stp G) (Ex G) m := by
      intro m
      set S := (Finset.range m).filter fun i => i ≠ 0 ∧ Ex G i with hS
      set f : ℕ → Option (Fin d) := fun i => (oForest t i).map (fun a => a.1.1) with hf
      have h1 : (Finset.range m).filter (fun i => Fst (stp G) (Ex G) i)
          = S.filter fun i => ∀ i' ∈ S, i' < i → f i' ≠ f i := by
        rw [hS, Finset.filter_filter]
        refine Finset.filter_congr fun i hi => ?_
        rw [Finset.mem_range] at hi
        unfold Fst
        rw [and_assoc]
        refine and_congr_right fun _ => and_congr_right fun hx => ?_
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ((hsome i).1 hx)
        constructor
        · intro H i' hi' hlt
          rw [Finset.mem_filter] at hi'
          obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ((hsome i').1 hi'.2.2)
          have := H i' hlt hi'.2.1 hi'.2.2
          rw [hsame i' i a b ha hb] at this
          simpa [hf, ha, hb] using this
        · intro H i' hlt h0 hx'
          obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ((hsome i').1 hx')
          have := H i' (by rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, h0, hx'⟩) hlt
          rw [hsame i' i a b ha hb]
          simpa [hf, ha, hb] using this
      have h2 : S.image f
          = (((Finset.range m).filter fun i => i ≠ 0).biUnion fun i =>
              (oForest t i).elim ∅ (fun a => {a.1.1})).image some := by
        ext o
        simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter, hS, hf]
        constructor
        · rintro ⟨i, ⟨hi, h0, hx⟩, rfl⟩
          obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ((hsome i).1 hx)
          exact ⟨a.1.1, ⟨i, ⟨hi, h0⟩, by simp [ha]⟩, by simp [ha]⟩
        · rintro ⟨b, ⟨i, ⟨hi, h0⟩, hb⟩, rfl⟩
          cases ha : oForest t i with
          | none => rw [ha] at hb; simp at hb
          | some a =>
            rw [ha] at hb
            simp only [Option.elim_some, Finset.mem_singleton] at hb
            exact ⟨i, ⟨hi, h0, (hsome i).2 (by rw [ha]; rfl)⟩, by simp [ha, hb]⟩
      unfold cnt
      rw [h1, Init.card_first, h2, Finset.card_image_of_injective _ (Option.some_injective _)]
    have hs := i0_spec (e := stp G) (ex := Ex G) hj0 (ex_of hGj)
    obtain ⟨m0, hm0⟩ := Option.isSome_iff_exists.1 ((hsome _).1 hs.1.2.1)
    have hax : m0.1.1 = n.1.1 := (hsame _ _ m0 n hm0 hFj).1 hs.2.2
    simp only [hi, hused]
    rw [hm0]
    refine Prod.ext (Prod.ext rfl ?_) rfl
    show decide (m0.1.2 = n.1.2) = decide (stp G j.val = stp G (i0 (stp G) (Ex G) j.val))
    rw [stp_of hGj, stp_of (show G (i0 (stp G) (Ex G) j.val) = some (nbr 0 m0.1, m0.2) by
      rw [hG, hm0]; rfl)]
    refine decide_eq_decide.2 ⟨fun H => ?_, fun H => ?_⟩
    · exact congrArg (nbr (0 : Site d)) (Prod.ext hax.symm H.symm)
    · exact (congrArg Prod.snd (Init.nbr_zero_injective H)).symm

lemma oCanon_eq (t : OState d h) : oCanon t = Init.rcanon h (zf (oForest t)) := by
  funext j
  rw [oCanon_pat, rcanon_pat]
  have : zf (oForest t) j.val = (t j).map fun n => (nbr (0 : Site d) n.1, n.2) := by
    simp [zf, oForest, j.isLt]
  rw [this, Option.map_map]
  rfl

/-- The number of the axis of a vertex of a state is smaller than the number of the vertex. -/
lemma pat_val_lt (G : Init.RForest d) {j : ℕ} (hj : j < 2 ^ h - 1) (hj0 : j ≠ 0) (hx : Ex G j) :
    (pat (stp G) (Ex G) h j).1.val = cnt (stp G) (Ex G) (i0 (stp G) (Ex G) j)
      ∧ cnt (stp G) (Ex G) (i0 (stp G) (Ex G) j) < j := by
  have hs := i0_spec (e := stp G) (ex := Ex G) hj0 hx
  have h0 : i0 (stp G) (Ex G) j ≠ 0 := hs.1.1
  have hc : cnt (stp G) (Ex G) (i0 (stp G) (Ex G) j) < i0 (stp G) (Ex G) j := by
    classical
    unfold cnt
    have : (Finset.range (i0 (stp G) (Ex G) j)).filter (fun i => Fst (stp G) (Ex G) i)
        ⊂ Finset.range (i0 (stp G) (Ex G) j) := by
      refine (Finset.filter_ssubset).2 ⟨0, Finset.mem_range.2 (Nat.pos_of_ne_zero h0), ?_⟩
      exact fun H => H.1 rfl
    simpa using Finset.card_lt_card this
  have hlt : cnt (stp G) (Ex G) (i0 (stp G) (Ex G) j) < j := lt_of_lt_of_le hc hs.2.1
  have h2 : (2 : ℕ) ^ h ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ h)
  refine ⟨?_, hlt⟩
  unfold pat
  rw [ite_eq_right hj0]
  show (Fin.ofNat (2 ^ (h + 1)) _).val = _
  rw [Fin.ofNat_eq_cast, Fin.val_natCast]
  exact Nat.mod_eq_of_lt (by omega)

/-! ## The state and its forest on `ℤ^d` -/

lemma rel_state (hd : 0 < d) (t : OState d h) :
    ∃ l δ, l < 2 ^ h ∧
      Init.Rel (ofState (oCanon t)) (zf (oForest t)) (2 ^ h - 1) l δ := by
  classical
  set G := zf (oForest t) with hGd
  set F : Forest h := ofState (oCanon t) with hFd
  set l := axesBefore F (2 ^ h - 1) with hl
  set δ : ℕ → Fin d × Bool := fun a =>
    if H : ∃ m, Fst (stp G) (Ex G) m ∧ cnt (stp G) (Ex G) m = a then
      (oForest t (Nat.find H)).elim (⟨0, hd⟩, true) (fun n => n.1)
    else (⟨0, hd⟩, true) with hδ
  have h2 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have hG : ∀ i, G i = (oForest t i).map fun n => (nbr (0 : Site d) n.1, n.2) := fun _ => rfl
  have hF : ∀ j (hj : j < 2 ^ h - 1), F j
      = (t ⟨j, hj⟩).map fun n => (pat (stp G) (Ex G) h j, n.2) := by
    intro j hj
    rw [hFd]
    unfold ofState
    rw [dite_eq_left hj, oCanon_pat]
  have hoF : ∀ j (hj : j < 2 ^ h - 1), oForest t j = t ⟨j, hj⟩ := fun j hj => by
    unfold oForest; rw [dite_eq_left hj]
  have hFn : ∀ j, ¬ j < 2 ^ h - 1 → F j = none ∧ oForest t j = none := fun j hj => by
    constructor
    · rw [hFd]; unfold ofState; rw [dite_eq_right hj]
    · unfold oForest; rw [dite_eq_right hj]
  -- a vertex of the state
  have hvert : ∀ j a, F j = some a → ∃ (hj : j < 2 ^ h - 1) (n : ONode d),
      t ⟨j, hj⟩ = some n ∧ a = (pat (stp G) (Ex G) h j, n.2) ∧
        G j = some (nbr 0 n.1, n.2) := by
    intro j a ha
    by_cases hj : j < 2 ^ h - 1
    swap
    · rw [(hFn j hj).1] at ha; simp at ha
    rw [hF j hj] at ha
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact ⟨hj, n, hn, rfl, by rw [hG, hoF j hj, hn]; rfl⟩
  have hax : ∀ j a, j ≠ 0 → F j = some a → a.1.1.val < l ∧
      a.1.1.val = cnt (stp G) (Ex G) (i0 (stp G) (Ex G) j) := by
    intro j a hj0 ha
    obtain ⟨hj, n, hn, rfl, hGj⟩ := hvert j a ha
    refine ⟨?_, (pat_val_lt G hj hj0 (ex_of hGj)).1⟩
    have hle := Finset.le_sup (s := Finset.range (2 ^ h - 1))
      (f := fun j => if j = 0 then 0 else (F j).elim 0 (fun n => n.step.1.val + 1))
      (Finset.mem_range.2 hj)
    rw [ite_eq_right hj0, ha] at hle
    rw [hl]
    exact Nat.lt_of_succ_le hle
  have hlk : l ≤ 2 ^ h - 1 := by
    rw [hl]
    refine Finset.sup_le fun j hj => ?_
    rw [Finset.mem_range] at hj
    split
    · exact Nat.zero_le _
    next hj0 =>
      cases ha : F j with
      | none => exact Nat.zero_le _
      | some a =>
        obtain ⟨_, n, _, rfl, hGj⟩ := hvert j a ha
        have hv := pat_val_lt (h := h) G hj hj0 (ex_of hGj)
        show (pat (stp G) (Ex G) h j).1.val + 1 ≤ 2 ^ h - 1
        rw [hv.1]; omega
  -- every axis has a first vertex
  have hfirst : ∀ a < l, ∃ m, Fst (stp G) (Ex G) m ∧ cnt (stp G) (Ex G) m = a := by
    intro a ha
    rw [hl] at ha
    obtain ⟨j, _, haj⟩ := Finset.lt_sup_iff.1 ha
    split at haj
    · omega
    next hj0 =>
      cases hb : F j with
      | none => rw [hb] at haj; simp at haj
      | some b =>
        rw [hb] at haj
        simp only [Option.elim_some] at haj
        have h1 : b.1.1.val = _ := (hax j b hj0 hb).2
        obtain ⟨_, n, _, rfl, hGj⟩ := hvert j b hb
        have hs := i0_spec (e := stp G) (ex := Ex G) hj0 (ex_of hGj)
        change a < (pat (stp G) (Ex G) h j).1.val + 1 at haj
        change (pat (stp G) (Ex G) h j).1.val = _ at h1
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 haj) with hlt | heq
        · rw [h1] at hlt
          obtain ⟨m, _, H⟩ := cnt_surj hlt
          exact ⟨m, H⟩
        · exact ⟨_, hs.1, by rw [heq, h1]⟩
  have hdir : ∀ m n, Fst (stp G) (Ex G) m → oForest t m = some n →
      δ (cnt (stp G) (Ex G) m) = n.1 := by
    intro m n hm hn
    have H : ∃ m', Fst (stp G) (Ex G) m' ∧ cnt (stp G) (Ex G) m' = cnt (stp G) (Ex G) m :=
      ⟨m, hm, rfl⟩
    have e : Nat.find H = m := by
      have hs := Nat.find_spec H
      rcases lt_trichotomy (Nat.find H) m with hlt | heq | hgt
      · have := cnt_lt hs.1 hlt
        omega
      · exact heq
      · have := cnt_lt hm hgt
        omega
    simp only [hδ]
    rw [dite_eq_left H, e, hn]
    rfl
  have hnode : ∀ m, Fst (stp G) (Ex G) m → ∃ n, oForest t m = some n ∧ stp G m = nbr 0 n.1 := by
    intro m hm
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hm.2.1
    rw [hG] at hb
    obtain ⟨n, hn, _⟩ := Option.map_eq_some_iff.1 hb
    exact ⟨n, hn, stp_of (show G m = some (nbr 0 n.1, n.2) by rw [hG, hn]; rfl)⟩
  refine ⟨l, δ, by omega, ?_⟩
  refine
    { axes := rfl
      le := hlk
      inj := ?_
      none := ?_
      rest := ?_
      step := ?_
      tail := fun j hj => (hFn j (by omega)).1 }
  · intro i j hi hj hij
    obtain ⟨m, hm, rfl⟩ := hfirst i hi
    obtain ⟨m', hm', rfl⟩ := hfirst j hj
    obtain ⟨n, hn, e1⟩ := hnode m hm
    obtain ⟨n', hn', e2⟩ := hnode m' hm'
    rw [hdir m n hm hn, hdir m' n' hm' hn'] at hij
    have : same (stp G) m m' := by
      unfold same
      rw [e1, e2]
      exact (nbr_same_iff _ _).2 hij
    rw [fst_unique hm hm' this]
  · intro j
    by_cases hj : j < 2 ^ h - 1
    · rw [hF j hj, hG, hoF j hj, Option.map_eq_none_iff, Option.map_eq_none_iff]
    · exact iff_of_true (hFn j hj).1 (by rw [hG, (hFn j hj).2]; rfl)
  · intro j a b ha hb
    obtain ⟨_, n, _, rfl, hGj⟩ := hvert j a ha
    rw [hGj] at hb
    obtain rfl := Option.some.inj hb
    rfl
  · intro j a b hj0 ha hb
    have h1 := hax j a hj0 ha
    refine ⟨h1.1, ?_⟩
    obtain ⟨_, n, _, rfl, hGj⟩ := hvert j a ha
    rw [hGj] at hb
    obtain rfl := Option.some.inj hb
    have hs := i0_spec (e := stp G) (ex := Ex G) hj0 (ex_of hGj)
    obtain ⟨n0, hn0, e0⟩ := hnode _ hs.1
    have h3 := hdir _ n0 hs.1 hn0
    have hsm : n0.1.1 = n.1.1 := by
      have := hs.2.2
      unfold same at this
      rw [e0, stp_of hGj] at this
      exact (nbr_same_iff _ _).1 this
    have h4 : (pat (stp G) (Ex G) h j).2 = decide (n.1 = n0.1) := by
      unfold pat
      rw [ite_eq_right hj0]
      show decide (stp G j = stp G (i0 (stp G) (Ex G) j)) = _
      rw [stp_of hGj, e0]
      exact decide_eq_decide.2
        ⟨fun H => Init.nbr_zero_injective H, fun H => congrArg (nbr (0 : Site d)) H⟩
    show nbr 0 n.1 = nbr 0 (Init.dirOf δ (pat (stp G) (Ex G) h j))
    congr 1
    unfold Init.dirOf
    rw [h1.2, h3, h4]
    refine Prod.ext hsm.symm ?_
    have : decide (n.1 = n0.1) = decide (n.1.2 = n0.1.2) :=
      decide_eq_decide.2 ⟨fun H => congrArg Prod.snd H, fun H => Prod.ext hsm.symm H⟩
    rw [this]
    cases n.1.2 <;> cases n0.1.2 <;> rfl

/-! ## The state of a child -/

/-- The vertices of the subtree of the child `w` of the root, through relative depth `h - 1`. -/
def shift {α : Type*} (h : ℕ) (F : ℕ → Option α) (w : ℕ) : ℕ → Option α := fun j =>
  if j < 2 ^ h - 1 then F (subIx w j) else none

lemma canon_shift (F : Forest h) (w : ℕ) : canon F (subIx w) = canon (shift h F w) id := by
  classical
  funext j
  have e : ∀ i ≤ j.val, shift h F w i = F (subIx w i) := fun i hi => by
    unfold shift
    rw [ite_eq_left (lt_of_le_of_lt hi j.isLt)]
  unfold canon
  simp only [id_eq]
  rw [e _ le_rfl]
  cases F (subIx w j.val) with
  | none => rfl
  | some a =>
    simp only [Option.map_some]
    congr 1
    split
    · rfl
    have hs : ((Finset.range (j.val + 1)).filter fun i => i ≠ 0 ∧
          (shift h F w i).elim false (fun m => decide (m.step.1 = a.step.1)) = true)
        = (Finset.range (j.val + 1)).filter fun i => i ≠ 0 ∧
          (F (subIx w i)).elim false (fun m => decide (m.step.1 = a.step.1)) = true := by
      refine Finset.filter_congr fun i hi => ?_
      rw [e i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    simp only [hs]
    set S := (Finset.range (j.val + 1)).filter fun i => i ≠ 0 ∧
      (F (subIx w i)).elim false (fun m => decide (m.step.1 = a.step.1)) = true with hS
    set i1 := (if H : S.Nonempty then S.min' H else j.val) with hi1
    have h1 : i1 ≤ j.val := by
      rw [hi1]
      split
      next H =>
        have := (Finset.mem_filter.1 (S.min'_mem H)).1
        exact Nat.lt_succ_iff.1 (Finset.mem_range.1 this)
      · exact le_rfl
    have hu : (((Finset.range i1).filter fun i => i ≠ 0).biUnion fun i =>
          (shift h F w i).elim ∅ (fun m => {m.step.1}))
        = ((Finset.range i1).filter fun i => i ≠ 0).biUnion fun i =>
          (F (subIx w i)).elim ∅ (fun m => {m.step.1}) := by
      refine Finset.biUnion_congr rfl fun i hi => ?_
      rw [e i (le_trans (le_of_lt (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)) h1)]
    rw [hu, e i1 h1]

lemma rel_shift {F : Forest h} {G : Init.RForest d} {k l : ℕ} {δ : ℕ → Fin d × Bool}
    (R : Init.Rel F G k l δ) (w : ℕ) :
    Init.Rel (shift h F w) (shift h G w) (2 ^ (h + 1))
      (axesBefore (shift h F w) (2 ^ (h + 1))) δ := by
  have h2 : (2 : ℕ) ^ h - 1 ≤ 2 ^ (h + 1) := by
    have := Nat.pow_le_pow_right two_pos (Nat.le_succ h)
    omega
  have hne : ∀ j, j ≠ 0 → subIx w j ≠ 0 := fun j hj => by unfold subIx; omega
  have hsub : ∀ j a, j ≠ 0 → shift h F w j = some a → a.1.1.val < l := by
    intro j a hj ha
    unfold shift at ha
    split_ifs at ha
    cases hG : G (subIx w j) with
    | none => rw [(R.none _).2 hG] at ha; simp at ha
    | some b => exact (R.step _ a b (hne j hj) ha hG).1
  have hle : axesBefore (shift h F w) (2 ^ (h + 1)) ≤ l := by
    refine Finset.sup_le fun j _ => ?_
    split
    · exact Nat.zero_le _
    next hj0 =>
      cases ha : shift h F w j with
      | none => exact Nat.zero_le _
      | some a => exact hsub j a hj0 ha
  refine
    { axes := rfl
      le := ?_
      inj := fun i j hi hj => R.inj i j (lt_of_lt_of_le hi hle) (lt_of_lt_of_le hj hle)
      none := fun j => ?_
      rest := fun j a b ha hb => ?_
      step := fun j a b hj0 ha hb => ?_
      tail := fun j hj => ?_ }
  · refine Finset.sup_le fun j _ => ?_
    split
    · exact Nat.zero_le _
    · cases shift h F w j with
      | none => exact Nat.zero_le _
      | some a => exact a.1.1.isLt
  · unfold shift
    split
    · exact R.none _
    · exact iff_of_true rfl rfl
  · unfold shift at ha hb
    split_ifs at ha hb
    exact R.rest _ a b ha hb
  · have hj : j < 2 ^ h - 1 := by
      by_contra hj
      unfold shift at ha
      rw [ite_eq_right hj] at ha
      simp at ha
    have hb' : G (subIx w j) = some b := by
      unfold shift at hb; rwa [ite_eq_left hj] at hb
    have ha' : F (subIx w j) = some a := by
      unfold shift at ha; rwa [ite_eq_left hj] at ha
    refine ⟨?_, (R.step _ a b (hne j hj0) ha' hb').2⟩
    have := Finset.le_sup (s := Finset.range (2 ^ (h + 1)))
      (f := fun j => if j = 0 then 0 else (shift h F w j).elim 0 (fun n => n.step.1.val + 1))
      (Finset.mem_range.2 (show j < 2 ^ (h + 1) by omega))
    rw [ite_eq_right hj0, ha] at this
    exact Nat.lt_of_succ_le this
  · unfold shift
    rw [ite_eq_right (by omega)]

lemma shift_zf (G : OForest d) (w : ℕ) :
    shift h (zf G) w = zf (oForest (fun j : Fin (2 ^ h - 1) => G (subIx w j.val))) := by
  funext j
  unfold shift zf oForest
  split_ifs <;> rfl

lemma isSome_rel {F : Forest h} {G : Init.RForest d} {k l : ℕ} {δ : ℕ → Fin d × Bool}
    (R : Init.Rel F G k l δ) (i : ℕ) : (F i).isSome = (G i).isSome := by
  have := R.none i
  cases hF : F i <;> cases hG : G i <;> simp_all

/-! ## Lumping -/

lemma lump (lam : ℝ) (hh : 4 ≤ h) (hd : 0 < d) (hhd : 2 ^ (h + 1) ≤ d) (r : ℝ)
    (f : State h → ℝ) (t : OState d h) (hc : IsState (oCanon t)) :
    (oMat d h lam r).mulVec (oV f) t
      = (matAt lam h r 1 (tauOf d)).mulVec f ⟨oCanon t, hc⟩ := by
  classical
  obtain ⟨l, δ, hl, R⟩ := rel_state hd t
  have h16 : 2 ^ 4 ≤ 2 ^ h := Nat.pow_le_pow_right two_pos hh
  have hp : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  set ks := List.range' (2 ^ h - 1) (2 ^ h) with hks
  -- one class at a time
  set φ : State h → Init.RForest d → ℝ := fun s G => ∑ w : Fin 2,
    if (G (w.val + 1)).isSome = true ∧ Init.rcanon h (shift h G w.val) = s.1 then 1 else 0
    with hφ
  have hmat : ∀ s, matAt lam h r 1 (tauOf d) ⟨oCanon t, hc⟩ s
      = gExplore oAdd lam r (fun G => φ s (zf G)) ks (oForest t) := by
    intro s
    change ev (explore lam (fun F => ∑ w : Fin 2,
          if (F (w.val + 1)).isSome = true ∧ canon F (subIx w.val) = s.1 then 1 else 0)
        ks (ofState (oCanon t))) r 1 (tauOf d) = _
    rw [← rexp_zf (sOf lam) r (φ s) lam rfl]
    refine (Init.rexp_eq_explore hd hhd lam r 1 _ (φ s) (fun F G k l δ R => ?_) _ _ (by omega)
      (by omega) _ _ l δ R (by omega)).symm
    rw [Init.ev_sum, hφ]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e1 : (F (w.val + 1)).isSome = (G (w.val + 1)).isSome := isSome_rel R _
    have e2 : canon F (subIx w.val) = Init.rcanon h (shift h G w.val) := by
      rw [canon_shift, Init.canon_eq (rel_shift R w.val)]
    rw [e1, e2]
    split_ifs <;> simp [ev]
  rw [oMat_mulVec]
  show _ = ∑ s, matAt lam h r 1 (tauOf d) ⟨oCanon t, hc⟩ s * f s
  simp only [hmat]
  rw [← gExplore_sum]
  congr 1
  funext G
  unfold oKids
  simp only [hφ, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hsome : (zf G (w.val + 1)).isSome = (G (w.val + 1)).isSome := by
    unfold zf; cases G (w.val + 1) <;> rfl
  have hcan : Init.rcanon h (shift h (zf G) w.val)
      = oCanon (fun j : Fin (2 ^ h - 1) => G (subIx w.val j.val)) := by
    rw [shift_zf, ← oCanon_eq]
  simp only [hsome, hcan, ite_and, ite_mul, one_mul, zero_mul]
  split
  swap
  · simp
  unfold oV
  split
  next H =>
    rw [Finset.sum_eq_single ⟨_, H⟩]
    · rw [ite_eq_left rfl]
    · intro s _ hs
      exact ite_eq_right fun e => hs (Subtype.ext e.symm)
    · exact fun H => absurd (Finset.mem_univ _) H
  next H =>
    symm
    refine Finset.sum_eq_zero fun s _ => ite_eq_right fun e => H ?_
    rw [e]; exact s.2

/-! ## Children of states are states -/

/-- The root exists and another vertex exists exactly when its parent has it. -/
def OClosed (t : OState d h) : Prop :=
  ∀ k : Fin (2 ^ h - 1), (t k).isSome =
    if k.val = 0 then true
    else (t ⟨parent k.val, lt_of_le_of_lt (by unfold parent; omega) k.isLt⟩).elim false
      (fun n => if childNo k.val = 0 then n.2.2.2.2.1 else n.2.2.2.2.2)

lemma closed_oCanon (t : OState d h) : Closed (oCanon t) ↔ OClosed t := by
  have h1 : ∀ k, (oCanon t k).isSome = (t k).isSome := fun k => by
    rw [oCanon_pat]; cases t k <;> rfl
  have h2 : ∀ (k : Fin (2 ^ h - 1)) (c : ℕ), (oCanon t k).elim false (fun n => n.kid c)
      = (t k).elim false (fun n => if c = 0 then n.2.2.2.2.1 else n.2.2.2.2.2) := fun k c => by
    rw [oCanon_pat]; cases t k <;> rfl
  unfold Closed OClosed
  refine forall_congr' fun k => ?_
  rw [h1, h2]

lemma isState_oCanon (t : OState d h) (ht : OClosed t) : IsState (oCanon t) := by
  refine ⟨(closed_oCanon t).2 ht, fun k n hn => ?_⟩
  have h2 : (2 : ℕ) ^ h - 1 < 2 ^ h := Nat.sub_lt (Nat.two_pow_pos h) one_pos
  rw [oCanon_pat] at hn
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hn
  show (pat _ _ h k.val).1.val < 2 ^ h
  by_cases hk0 : k.val = 0
  · unfold pat
    rw [ite_eq_left hk0]
    exact Nat.two_pow_pos h
  have hx : Ex (zf (oForest t)) k.val := by
    have : oForest t k.val = some a := by simp [oForest, k.isLt, ha]
    unfold Ex zf
    rw [this]; rfl
  have := pat_val_lt (h := h) (zf (oForest t)) k.isLt hk0 hx
  have := k.isLt
  omega

/-- The forest is explored below the vertex `n`. -/
def Inv (n : ℕ) (G : OForest d) : Prop :=
  (∀ k, n ≤ k → G k = none) ∧ ∀ k, k ≠ 0 → k < n → (G k).isSome = oPending G k

lemma inv_skip {n : ℕ} {G : OForest d} (hn : n ≠ 0) (I : Inv n G) (hp : oPending G n = false) :
    Inv (n + 1) G := by
  refine ⟨fun k hk => I.1 k (by omega), fun k hk0 hk => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
  · exact I.2 k hk0 h
  · rw [I.1 k le_rfl, hp]; rfl

lemma inv_add {n : ℕ} {G : OForest d} (hn : n ≠ 0) (I : Inv n G) (hp : oPending G n = true)
    (c : (Fin d × Bool) × Bool × Bool) : Inv (n + 1) (oAdd G n c) := by
  have hne : ∀ k, k ≠ n → oAdd G n c k = G k := fun k hk => by
    unfold oAdd; exact Function.update_of_ne hk _ _
  have hpar : ∀ k, k ≠ 0 → k ≤ n → oPending (oAdd G n c) k = oPending G k := by
    intro k hk0 hk
    unfold oPending
    rw [hne _ (ne_of_lt (lt_of_lt_of_le (parent_lt hk0) hk))]
  refine ⟨fun k hk => ?_, fun k hk0 hk => ?_⟩
  · rw [hne k (by omega)]; exact I.1 k (by omega)
  have hk' : k ≤ n := Nat.lt_succ_iff.1 hk
  rw [hpar k hk0 hk']
  rcases lt_or_eq_of_le hk' with h | rfl
  · rw [hne k (by omega)]; exact I.2 k hk0 h
  · rw [hp]
    unfold oAdd
    rw [Function.update_self]; rfl

/-- The root is kept by the exploration. -/
lemma root_add {n : ℕ} {G : OForest d} (hn : n ≠ 0) (c : (Fin d × Bool) × Bool × Bool) :
    oAdd G n c 0 = G 0 := by
  unfold oAdd; exact Function.update_of_ne hn.symm _ _

lemma gExplore_zero (lam r : ℝ) (Φ : OForest d → ℝ) (m : ℕ) : ∀ (n : ℕ) (G : OForest d),
    n ≠ 0 → (G 0).isSome = true → Inv n G →
    (∀ G', (G' 0).isSome = true → Inv (n + m) G' → Φ G' = 0) →
    gExplore oAdd lam r Φ (List.range' n m) G = 0 := by
  induction m with
  | zero => intro n G _ h0 I H; exact H G h0 I
  | succ m ih =>
    intro n G hn h0 I H
    rw [List.range'_succ, gExplore]
    have H' : ∀ G', (G' 0).isSome = true → Inv (n + 1 + m) G' → Φ G' = 0 := fun G' a b =>
      H G' a (by rwa [show n + (m + 1) = n + 1 + m by omega])
    split
    next hp =>
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [ih (n + 1) _ (by omega) (by rwa [root_add hn]) (inv_add hn I hp c) H', mul_zero]
    next hp =>
      exact ih (n + 1) G (by omega) h0 (inv_skip hn I (by simpa using hp)) H'

lemma children (lam r : ℝ) (hh : 4 ≤ h) (t t' : OState d h) (hc : IsState (oCanon t))
    (hne : oMat d h lam r t t' ≠ 0) : IsState (oCanon t') := by
  classical
  by_contra hbad
  refine hne ?_
  have h16 : 2 ^ 4 ≤ 2 ^ h := Nat.pow_le_pow_right two_pos hh
  have hp : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  have ht := (closed_oCanon t).1 hc.1
  have hoF : ∀ k (hk : k < 2 ^ h - 1), oForest t k = t ⟨k, hk⟩ := fun k hk => by
    unfold oForest; rw [dite_eq_left hk]
  unfold oMat
  rw [oExplore_eq_gExplore]
  refine gExplore_zero lam r _ (2 ^ h) (2 ^ h - 1) (oForest t) (by omega) ?_ ?_ ?_
  · rw [hoF 0 (by omega), ht ⟨0, by omega⟩, ite_eq_left rfl]
  · refine ⟨fun k hk => ?_, fun k hk0 hk => ?_⟩
    · unfold oForest; rw [dite_eq_right (by omega)]
    · rw [hoF k hk, ht ⟨k, hk⟩, ite_eq_right hk0]
      unfold oPending
      rw [hoF _ (lt_trans (parent_lt hk0) hk)]
  · intro G h0 I
    refine Finset.sum_eq_zero fun w _ => ite_eq_right fun ⟨hw, e⟩ => hbad ?_
    refine isState_oCanon t' fun k => ?_
    subst e
    dsimp only
    by_cases hk0 : k.val = 0
    · rw [ite_eq_left hk0, hk0]
      have : subIx w.val 0 = w.val + 1 := by simp [subIx, gen_zero]
      rw [this]; exact hw
    rw [ite_eq_right hk0]
    have hsub : ∀ i, subIx w.val i = sub (w.val + 1) i := fun _ => rfl
    have h0' : subIx w.val k.val ≠ 0 := by rw [hsub]; exact sub_ne_zero _ hk0
    have hlt : subIx w.val k.val < 2 ^ h - 1 + 2 ^ h := by
      have hg : gen (w.val + 1) = 1 := gen_eq (by omega) (by have := w.isLt; omega)
      have h1 := gen_sub hg k.val
      have h2 : gen k.val < h := by
        rw [gen_lt_iff]
        have := k.isLt
        omega
      have h3 : gen (sub (w.val + 1) k.val) < h + 1 := by omega
      rw [gen_lt_iff] at h3
      rw [hsub]; omega
    rw [I.2 _ h0' hlt]
    unfold oPending
    rw [hsub, parent_sub _ hk0, childNo_sub _ hk0]
    rfl

/-! ## A state with a pending jump -/

lemma some_state (hh : 4 ≤ h) (hd : 0 < d) :
    ∃ t : OState d h, IsState (oCanon t) ∧ 0 < oW t := by
  set n : ONode d := ((⟨0, hd⟩, true), false, false, false, true, true) with hn
  refine ⟨fun _ => some n, isState_oCanon _ fun k => ?_, ?_⟩
  · simp only [Option.isSome_some, Option.elim_some, hn]
    split
    · rfl
    · split <;> rfl
  have h16 : 2 ^ 4 ≤ 2 ^ h := Nat.pow_le_pow_right two_pos hh
  have hp : 2 ^ h = 2 * 2 ^ (h - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h1 : 1 ≤ 2 ^ (h - 1) := Nat.one_le_two_pow
  have hk : 2 ^ (h - 1) - 1 < 2 ^ h - 1 := by omega
  have hg : gen (2 ^ (h - 1) - 1) = h - 1 :=
    gen_eq (by omega) (by rw [pow_succ]; omega)
  unfold oW
  rw [Nat.cast_pos]
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨⟨_, hk⟩, Finset.mem_univ _, ?_⟩
  rw [ite_eq_left hg]
  simp [hn]

end ArwHighDim.Seeded.OLumpAux

namespace ArwHighDim.Seeded

open OLumpAux

theorem OLumpStmt_holds : OLumpStmt := by
  intro lam _ h hh d hd r
  have hd0 : 0 < d := lt_of_lt_of_le (Nat.two_pow_pos _) hd
  exact ⟨fun f t hc => lump lam hh hd0 hd r f t hc,
    fun t t' hc hne => children lam r hh t t' hc hne, some_state hh hd0⟩

end ArwHighDim.Seeded
